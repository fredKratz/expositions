import OMAStatements.S_mo_409278
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Mo409278

open Matrix OMA.S_mo_409278
open scoped BigOperators ContDiff

/-! ### Basic coordinate derivative calculus -/

private lemma cderiv_const (c : ℝ) (x : V) (i : Idx) :
    coordinateDerivative (fun _ => c) x i = 0 := by
  simp [coordinateDerivative]

private lemma cderiv_add {f₁ f₂ : V → ℝ} {x : V} (i : Idx)
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) :
    coordinateDerivative (fun y => f₁ y + f₂ y) x i =
      coordinateDerivative f₁ x i + coordinateDerivative f₂ x i := by
  change fderiv ℝ (f₁ + f₂) x (Pi.single i 1) = _
  rw [fderiv_add h₁ h₂]; rfl

private lemma cderiv_sub {f₁ f₂ : V → ℝ} {x : V} (i : Idx)
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) :
    coordinateDerivative (fun y => f₁ y - f₂ y) x i =
      coordinateDerivative f₁ x i - coordinateDerivative f₂ x i := by
  change fderiv ℝ (f₁ - f₂) x (Pi.single i 1) = _
  rw [fderiv_sub h₁ h₂]; rfl

private lemma cderiv_neg {f : V → ℝ} (x : V) (i : Idx) :
    coordinateDerivative (fun y => -f y) x i = -coordinateDerivative f x i := by
  change fderiv ℝ (-f) x (Pi.single i 1) = _
  rw [fderiv_neg]; rfl

private lemma cderiv_mul {f₁ f₂ : V → ℝ} {x : V} (i : Idx)
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) :
    coordinateDerivative (fun y => f₁ y * f₂ y) x i =
      coordinateDerivative f₁ x i * f₂ x + f₁ x * coordinateDerivative f₂ x i := by
  change fderiv ℝ (f₁ * f₂) x (Pi.single i 1) = _
  rw [fderiv_mul h₁ h₂]; change f₁ x * coordinateDerivative f₂ x i + f₂ x * coordinateDerivative f₁ x i = _; ring

private lemma cderiv_const_mul {f : V → ℝ} (c : ℝ) {x : V} (i : Idx)
    (h : DifferentiableAt ℝ f x) :
    coordinateDerivative (fun y => c * f y) x i = c * coordinateDerivative f x i := by
  rw [cderiv_mul i (differentiableAt_const c) h, cderiv_const, zero_mul, zero_add]

private lemma cderiv_sum {ι : Type*} (s : Finset ι) {f : ι → V → ℝ} {x : V} (i : Idx)
    (h : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    coordinateDerivative (fun y => ∑ k ∈ s, f k y) x i =
      ∑ k ∈ s, coordinateDerivative (f k) x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coordinateDerivative]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [cderiv_add i (h a (Finset.mem_insert_self a s))
      (DifferentiableAt.fun_sum fun k hk => h k (Finset.mem_insert_of_mem hk)),
      ih fun k hk => h k (Finset.mem_insert_of_mem hk)]

private lemma cderiv_sum_mul {f₁ f₂ : Idx → V → ℝ} {x : V} (i : Idx)
    (h₁ : ∀ k, DifferentiableAt ℝ (f₁ k) x) (h₂ : ∀ k, DifferentiableAt ℝ (f₂ k) x) :
    coordinateDerivative (fun y => ∑ k : Idx, f₁ k y * f₂ k y) x i =
      ∑ k : Idx, (coordinateDerivative (f₁ k) x i * f₂ k x +
        f₁ k x * coordinateDerivative (f₂ k) x i) := by
  rw [cderiv_sum Finset.univ i (f := fun k y => f₁ k y * f₂ k y) fun k _ => (h₁ k).mul (h₂ k)]
  exact Finset.sum_congr rfl fun k _ => cderiv_mul i (h₁ k) (h₂ k)

private lemma cderiv_sum_mul_const {f₁ : Idx → V → ℝ} (c : Idx → ℝ) {x : V} (i : Idx)
    (h₁ : ∀ k, DifferentiableAt ℝ (f₁ k) x) :
    coordinateDerivative (fun y => ∑ k : Idx, f₁ k y * c k) x i =
      ∑ k : Idx, coordinateDerivative (f₁ k) x i * c k := by
  simpa [cderiv_const] using cderiv_sum_mul i h₁ (fun k => differentiableAt_const (c k))

private lemma cderiv_congr {f₁ f₂ : V → ℝ} {x : V} (h : f₁ =ᶠ[nhds x] f₂) (i : Idx) :
    coordinateDerivative f₁ x i = coordinateDerivative f₂ x i := by
  simp only [coordinateDerivative, Filter.EventuallyEq.fderiv_eq h]

private lemma cderiv_smooth {f : V → ℝ} {U : Set V} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (i : Idx) :
    ContDiffOn ℝ ∞ (fun x => coordinateDerivative f x i) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private lemma diffAt_of_smooth {f : V → ℝ} {U : Set V} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {x : V} (hx : x ∈ U) :
    DifferentiableAt ℝ f x :=
  (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)

private lemma cderiv_comm {f : V → ℝ} {U : Set V} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {x : V} (hx : x ∈ U) (i j : Idx) :
    coordinateDerivative (fun y => coordinateDerivative f y j) x i =
      coordinateDerivative (fun y => coordinateDerivative f y i) x j := by
  have h2 : ContDiffAt ℝ 2 f x :=
    (hf.contDiffAt (hU.mem_nhds hx)).of_le (by decide)
  let ev (k : Idx) : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (((hf.fderiv_of_isOpen hU (m := ∞) (by simp)).differentiableOn (by simp))).differentiableAt (hU.mem_nhds hx)
  change fderiv ℝ (ev j ∘ fderiv ℝ f) x (Pi.single i 1) =
    fderiv ℝ (ev i ∘ fderiv ℝ f) x (Pi.single j 1)
  rw [fderiv_comp x (ev j).differentiableAt hd, fderiv_comp x (ev i).differentiableAt hd]
  simp only [ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, ev,
    ContinuousLinearMap.apply_apply]
  exact h2.isSymmSndFDerivAt (by simp) (Pi.single i 1) (Pi.single j 1)

private lemma cderiv_linear {f : V → ℝ} {x : V} (v : V) :
    ∑ i : Idx, v i * coordinateDerivative f x i = fderiv ℝ f x v := by
  have hv : v = ∑ i : Idx, v i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]; rfl

/-! ### Standard complex structure / symplectic matrices -/

private def S0 : Mat := !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]
private def S1 : Mat := !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0]
private def S2 : Mat := !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]

private lemma S0_sq : S0 * S0 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [S0, Matrix.mul_apply, Fin.sum_univ_four]

private lemma S0_transpose : S0ᵀ = -S0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [S0]

private lemma S0_trace : Matrix.trace S0 = 0 := by
  simp [S0, Matrix.trace, Matrix.diag, Fin.sum_univ_four]

/-! ### General 4D Hyperkähler + ASD Harmonic 2-form ⇒ Parallel `J` and Lichnerowicz Kernel -/

private def IsClosed2 (W : Field₂) (x : V) : Prop :=
  ∀ a b c, coordinateDerivative (fun y => W y b c) x a +
    coordinateDerivative (fun y => W y c a) x b +
    coordinateDerivative (fun y => W y a b) x c = 0

private structure HKData (U : Set V) where
  isOpen : IsOpen U
  g : Field₂
  gInv : Field₂
  J : Fin 3 → Field₂
  Ω : Field₂
  smooth_g : ∀ a b, ContDiffOn ℝ ∞ (fun x => g x a b) U
  smooth_gInv : ∀ a b, ContDiffOn ℝ ∞ (fun x => gInv x a b) U
  smooth_J : ∀ k a b, ContDiffOn ℝ ∞ (fun x => J k x a b) U
  smooth_Ω : ∀ a b, ContDiffOn ℝ ∞ (fun x => Ω x a b) U
  symm_g : ∀ x ∈ U, (g x)ᵀ = g x
  mul_inv : ∀ x ∈ U, g x * gInv x = 1
  pos_g : ∀ x ∈ U, ∀ v : V, v ≠ 0 → 0 < dotProduct v (g x *ᵥ v)
  J0_eq : ∀ x ∈ U, J 0 x = S0
  quat_mul : ∀ x ∈ U, J 0 x * J 1 x = J 2 x
  quat_sq : ∀ x ∈ U, ∀ k, J k x * J k x = -1
  herm : ∀ x ∈ U, ∀ k, (J k x)ᵀ * g x * J k x = g x
  closed_W : ∀ x ∈ U, ∀ k, IsClosed2 (fun y => g y * J k y) x
  skew_Ω : ∀ x ∈ U, (Ω x)ᵀ = -Ω x
  closed_Ω : ∀ x ∈ U, IsClosed2 Ω x
  asd_Ω : ∀ x ∈ U, ∀ k, (gInv x * Ω x) * J k x = J k x * (gInv x * Ω x)

section HKGeometry

variable {U : Set V} (D : HKData U)

private noncomputable def HKData.h : Field₂ := fun x => D.Ω x * D.J 0 x

private lemma HKData.inv_mul {x : V} (hx : x ∈ U) : D.gInv x * D.g x = 1 :=
  mul_eq_one_comm.mp (D.mul_inv x hx)

private lemma HKData.symm_gInv {x : V} (hx : x ∈ U) : (D.gInv x)ᵀ = D.gInv x := by
  have h1 : (D.g x * D.gInv x)ᵀ = (1 : Mat)ᵀ := congrArg transpose (D.mul_inv x hx)
  rw [transpose_mul, D.symm_g x hx, transpose_one] at h1
  calc (D.gInv x)ᵀ = (D.gInv x)ᵀ * (D.g x * D.gInv x) := by rw [D.mul_inv x hx, Matrix.mul_one]
    _ = ((D.gInv x)ᵀ * D.g x) * D.gInv x := (Matrix.mul_assoc _ _ _).symm
    _ = D.gInv x := by rw [h1, Matrix.one_mul]

private lemma HKData.g_symm {x : V} (hx : x ∈ U) (a b : Idx) : D.g x a b = D.g x b a := by
  simpa using congrFun (congrFun (D.symm_g x hx) b) a

private lemma HKData.gInv_symm {x : V} (hx : x ∈ U) (a b : Idx) :
    D.gInv x a b = D.gInv x b a := by
  simpa using congrFun (congrFun (D.symm_gInv hx) b) a

private lemma HKData.Ω_skew {x : V} (hx : x ∈ U) (a b : Idx) : D.Ω x a b = -D.Ω x b a := by
  simpa using congrFun (congrFun (D.skew_Ω x hx) b) a

private lemma HKData.J_skew {x : V} (hx : x ∈ U) (k : Fin 3) :
    (D.J k x)ᵀ * D.g x = -(D.g x * D.J k x) := by
  calc (D.J k x)ᵀ * D.g x
      = ((D.J k x)ᵀ * D.g x * D.J k x) * (-D.J k x) := by
        rw [Matrix.mul_assoc ((D.J k x)ᵀ * D.g x), mul_neg, D.quat_sq x hx k, neg_neg,
          Matrix.mul_one]
    _ = -(D.g x * D.J k x) := by rw [D.herm x hx k, mul_neg]

private lemma HKData.W_skew {x : V} (hx : x ∈ U) (k : Fin 3) (a b : Idx) :
    (D.g x * D.J k x) a b = -(D.g x * D.J k x) b a := by
  have : (D.g x * D.J k x)ᵀ = -(D.g x * D.J k x) := by
    rw [transpose_mul, D.symm_g x hx, D.J_skew hx k]
  simpa using congrFun (congrFun this b) a

private lemma quat_rels {J0 J1 J2 : Mat} (h0 : J0 * J0 = -1) (h1 : J1 * J1 = -1)
    (h2 : J2 * J2 = -1) (h01 : J0 * J1 = J2) :
    J1 * J0 = -J2 ∧ J1 * J2 = J0 ∧ J2 * J1 = -J0 ∧ J2 * J0 = J1 ∧ J0 * J2 = -J1 := by
  have h10 : J1 * J0 = -J2 := by
    calc J1 * J0 = -(J1 * J0 * (J2 * J2)) := by rw [h2]; noncomm_ring
      _ = -(J1 * (J0 * J0) * J1 * J2) := by rw [← h01]; noncomm_ring
      _ = (J1 * J1) * J2 := by rw [h0]; noncomm_ring
      _ = -J2 := by rw [h1]; noncomm_ring
  have h02 : J0 * J2 = -J1 := by rw [← h01, ← Matrix.mul_assoc, h0]; noncomm_ring
  have h21 : J2 * J1 = -J0 := by rw [← h01, Matrix.mul_assoc, h1]; noncomm_ring
  have h12 : J1 * J2 = J0 := by rw [← h01, ← Matrix.mul_assoc, h10, neg_mul, h21, neg_neg]
  have h20 : J2 * J0 = J1 := by rw [← h01, Matrix.mul_assoc, h10, mul_neg, h02, neg_neg]
  exact ⟨h10, h12, h21, h20, h02⟩

private lemma dot_transpose (A : Mat) (u w : V) :
    dotProduct (A *ᵥ u) w = dotProduct u (Aᵀ *ᵥ w) := by
  simp only [dotProduct, mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma ip_symm {g : Mat} (hgs : gᵀ = g) (u w : V) :
    dotProduct u (g *ᵥ w) = dotProduct w (g *ᵥ u) := by
  rw [dotProduct_comm, dot_transpose, hgs]

private lemma ip_J_skew {g J : Mat} (hgs : gᵀ = g) (hJ : Jᵀ * g = -(g * J)) (u : V) :
    dotProduct u (g *ᵥ (J *ᵥ u)) = 0 := by
  have hA : dotProduct (J *ᵥ u) (g *ᵥ u) = -dotProduct u (g *ᵥ (J *ᵥ u)) := by
    rw [dot_transpose, mulVec_mulVec, hJ, neg_mulVec, dotProduct_neg, mulVec_mulVec]
  linarith [ip_symm hgs (J *ᵥ u) u]

private lemma ip_J_iso {g J : Mat} (hJ : Jᵀ * g = -(g * J)) (hJ2 : J * J = -1) (u w : V) :
    dotProduct (J *ᵥ u) (g *ᵥ (J *ᵥ w)) = dotProduct u (g *ᵥ w) := by
  rw [dot_transpose, mulVec_mulVec, hJ, neg_mulVec, dotProduct_neg, ← mulVec_mulVec,
    show J *ᵥ (J *ᵥ w) = (J * J) *ᵥ w from mulVec_mulVec w J J,
    hJ2, neg_mulVec, one_mulVec, mulVec_neg, dotProduct_neg, neg_neg]

private lemma quat_onb {g gInv J0 J1 J2 : Mat}
    (hgs : gᵀ = g) (hgi : g * gInv = 1)
    (h0 : J0 * J0 = -1) (h1 : J1 * J1 = -1) (h2 : J2 * J2 = -1) (h01 : J0 * J1 = J2)
    (hk0 : J0ᵀ * g = -(g * J0)) (hk1 : J1ᵀ * g = -(g * J1)) (hk2 : J2ᵀ * g = -(g * J2))
    {e : V} (he : dotProduct e (g *ᵥ e) = 1) :
    let f : Fin 4 → V := ![e, J0 *ᵥ e, J1 *ᵥ e, J2 *ᵥ e]
    (∀ r s, dotProduct (f r) (g *ᵥ f s) = if r = s then 1 else 0) ∧
    (∀ a b, gInv a b = ∑ r : Fin 4, f r a * f r b) := by
  obtain ⟨h10, _, _, _, h02⟩ := quat_rels h0 h1 h2 h01
  intro f
  have h12' : dotProduct (J0 *ᵥ e) (g *ᵥ (J1 *ᵥ e)) = 0 := by
    have : J1 *ᵥ e = -(J0 *ᵥ (J2 *ᵥ e)) := by rw [mulVec_mulVec, h02, neg_mulVec, neg_neg]
    rw [this, mulVec_neg, dotProduct_neg, ip_J_iso hk0 h0, ip_J_skew hgs hk2, neg_zero]
  have h13' : dotProduct (J0 *ᵥ e) (g *ᵥ (J2 *ᵥ e)) = 0 := by
    rw [← h01, ← mulVec_mulVec, ip_J_iso hk0 h0, ip_J_skew hgs hk1]
  have h23' : dotProduct (J1 *ᵥ e) (g *ᵥ (J2 *ᵥ e)) = 0 := by
    have : J2 *ᵥ e = -(J1 *ᵥ (J0 *ᵥ e)) := by rw [mulVec_mulVec, h10, neg_mulVec, neg_neg]
    rw [this, mulVec_neg, dotProduct_neg, ip_J_iso hk1 h1, ip_J_skew hgs hk0, neg_zero]
  have hon : ∀ r s, dotProduct (f r) (g *ᵥ f s) = if r = s then 1 else 0 := by
    intro r s
    have hf0 : f 0 = e := rfl
    have hf1 : f 1 = J0 *ᵥ e := rfl
    have hf2 : f 2 = J1 *ᵥ e := rfl
    have hf3 : f 3 = J2 *ᵥ e := rfl
    fin_cases r <;> fin_cases s <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        hf0, hf1, hf2, hf3]
    · exact he
    · exact ip_J_skew hgs hk0 e
    · exact ip_J_skew hgs hk1 e
    · exact ip_J_skew hgs hk2 e
    · rw [ip_symm hgs]; exact ip_J_skew hgs hk0 e
    · rw [ip_J_iso hk0 h0]; exact he
    · exact h12'
    · exact h13'
    · rw [ip_symm hgs]; exact ip_J_skew hgs hk1 e
    · rw [ip_symm hgs]; exact h12'
    · rw [ip_J_iso hk1 h1]; exact he
    · exact h23'
    · rw [ip_symm hgs]; exact ip_J_skew hgs hk2 e
    · rw [ip_symm hgs]; exact h13'
    · rw [ip_symm hgs]; exact h23'
    · rw [ip_J_iso hk2 h2]; exact he
  refine ⟨hon, ?_⟩
  let F : Mat := Matrix.of fun a r => f r a
  have hFG : Fᵀ * (g * F) = 1 := by
    ext r s
    change dotProduct (f r) (g *ᵥ f s) = (1 : Mat) r s
    rw [hon r s, Matrix.one_apply]
  have hFF : F * Fᵀ = gInv := by
    have h1' : g * (F * Fᵀ) = 1 := by
      simpa [Matrix.mul_assoc] using mul_eq_one_comm.mp hFG
    calc F * Fᵀ = (gInv * g) * (F * Fᵀ) := by rw [mul_eq_one_comm.mp hgi, Matrix.one_mul]
      _ = gInv * (g * (F * Fᵀ)) := by simp [Matrix.mul_assoc]
      _ = gInv := by rw [h1', Matrix.mul_one]
  intro a b; rw [← hFF, Matrix.mul_apply]; rfl

private lemma exists_unit_scale {g : Mat} (hgp : ∀ v : V, v ≠ 0 → 0 < dotProduct v (g *ᵥ v))
    {v : V} (hv : v ≠ 0) :
    ∃ (t : ℝ) (e : V), 0 < t ∧ v = t • e ∧ dotProduct e (g *ᵥ e) = 1 := by
  have hp : 0 < dotProduct v (g *ᵥ v) := hgp v hv
  refine ⟨Real.sqrt (dotProduct v (g *ᵥ v)), (Real.sqrt (dotProduct v (g *ᵥ v)))⁻¹ • v,
    Real.sqrt_pos.mpr hp, ?_, ?_⟩
  · rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hp), one_smul]
  · rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']

/-- Fundamental ASD identity on `(e, J0 e, J1 e, J2 e)`: if `A` is skew and `A * J_k = -J_kᵀ * A`
(equivalently `gInv * A` commutes with `J_k`), then `A(f 1, f 0) = A(f 2, f 3)`, cyclic. -/
private lemma asd_frame {J0 J1 J2 A : Mat}
    (h0 : J0 * J0 = -1) (h1 : J1 * J1 = -1) (h2 : J2 * J2 = -1) (h01 : J0 * J1 = J2)
    (hc0 : A * J0 = -(J0ᵀ * A)) (hc1 : A * J1 = -(J1ᵀ * A)) (hc2 : A * J2 = -(J2ᵀ * A))
    (e : V) :
    let f : Fin 4 → V := ![e, J0 *ᵥ e, J1 *ᵥ e, J2 *ᵥ e]
    dotProduct (f 1) (A *ᵥ f 0) = dotProduct (f 2) (A *ᵥ f 3) ∧
    dotProduct (f 2) (A *ᵥ f 0) = dotProduct (f 3) (A *ᵥ f 1) ∧
    dotProduct (f 3) (A *ᵥ f 0) = dotProduct (f 1) (A *ᵥ f 2) := by
  obtain ⟨h10, _, h21, _, h02⟩ := quat_rels h0 h1 h2 h01
  have step : ∀ P Q R : Mat, P * Q = -R → A * P = -(Pᵀ * A) →
      dotProduct (R *ᵥ e) (A *ᵥ e) = dotProduct (Q *ᵥ e) (A *ᵥ (P *ᵥ e)) := by
    intro P Q R hPQ hcP
    calc dotProduct (R *ᵥ e) (A *ᵥ e)
        = dotProduct (-(P *ᵥ (Q *ᵥ e))) (A *ᵥ e) := by
          rw [mulVec_mulVec, hPQ, neg_mulVec, neg_neg]
      _ = -dotProduct (Q *ᵥ e) (Pᵀ *ᵥ (A *ᵥ e)) := by rw [neg_dotProduct, dot_transpose]
      _ = dotProduct (Q *ᵥ e) (A *ᵥ (P *ᵥ e)) := by
          rw [mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec, ← hcP, mulVec_mulVec]
  exact ⟨step J2 J1 J0 h21 hc2, step J0 J2 J1 h02 hc0, step J1 J0 J2 h10 hc1⟩

/-- Any `g`-skew endomorphism `M` anticommuting with `J0` and `J1` is a scalar multiple of `J2`. -/
private lemma skew_anticomm_eq_smul_J2 {g gInv J0 J1 J2 M : Mat}
    (hgs : gᵀ = g) (hgi : g * gInv = 1) (hgp : ∀ v : V, v ≠ 0 → 0 < dotProduct v (g *ᵥ v))
    (h0 : J0 * J0 = -1) (h1 : J1 * J1 = -1) (h2 : J2 * J2 = -1) (h01 : J0 * J1 = J2)
    (hk0 : J0ᵀ * g = -(g * J0)) (hk1 : J1ᵀ * g = -(g * J1)) (hk2 : J2ᵀ * g = -(g * J2))
    (hMs : (g * M)ᵀ = -(g * M)) (ha0 : M * J0 = -(J0 * M)) (ha1 : M * J1 = -(J1 * M)) :
    ∃ φ : ℝ, M = φ • J2 := by
  obtain ⟨_, h12, _, h20, h02⟩ := quat_rels h0 h1 h2 h01
  have ha2 : M * J2 = J2 * M := by
    rw [← h01, ← Matrix.mul_assoc, ha0, neg_mul, Matrix.mul_assoc, ha1, mul_neg, neg_neg,
      Matrix.mul_assoc]
  obtain ⟨_, e, _, _, he⟩ := exists_unit_scale hgp (show (Pi.single 0 1 : V) ≠ 0 by
    intro h; have := congrFun h 0; norm_num at this)
  obtain ⟨hon, hinv⟩ := quat_onb hgs hgi h0 h1 h2 h01 hk0 hk1 hk2 he
  let f : Fin 4 → V := ![e, J0 *ᵥ e, J1 *ᵥ e, J2 *ᵥ e]
  have skewM : ∀ u w, dotProduct u (g *ᵥ (M *ᵥ w)) = -dotProduct w (g *ᵥ (M *ᵥ u)) := by
    intro u w
    calc dotProduct u (g *ᵥ (M *ᵥ w)) = dotProduct u ((g * M) *ᵥ w) := by rw [mulVec_mulVec]
      _ = dotProduct w ((g * M)ᵀ *ᵥ u) := by
          rw [dotProduct_comm, dot_transpose]
      _ = -dotProduct w (g *ᵥ (M *ᵥ u)) := by rw [hMs, neg_mulVec, dotProduct_neg, mulVec_mulVec]
  have hz0 : dotProduct (f 0) (g *ᵥ (M *ᵥ e)) = 0 := by dsimp [f]; linarith [skewM e e]
  have hzJ : ∀ J : Mat, Jᵀ * g = -(g * J) → M * J = -(J * M) →
      dotProduct (J *ᵥ e) (g *ᵥ (M *ᵥ e)) = 0 := by
    intro J hkJ haJ
    have hA : dotProduct e (g *ᵥ (M *ᵥ (J *ᵥ e))) = dotProduct (J *ᵥ e) (g *ᵥ (M *ᵥ e)) := by
      rw [show M *ᵥ (J *ᵥ e) = (M * J) *ᵥ e from mulVec_mulVec e M J, haJ, neg_mulVec,
        mulVec_neg, dotProduct_neg, ip_symm hgs, dot_transpose, mulVec_mulVec, transpose_mul,
        Matrix.mul_assoc, hkJ, mul_neg, neg_mulVec, dotProduct_neg, neg_neg, ← mulVec_mulVec,
        ← dot_transpose, ip_symm hgs, ← mulVec_mulVec]
    linarith [skewM e (J *ᵥ e)]
  have hz1 : dotProduct (f 1) (g *ᵥ (M *ᵥ e)) = 0 := hzJ J0 hk0 ha0
  have hz2 : dotProduct (f 2) (g *ᵥ (M *ᵥ e)) = 0 := hzJ J1 hk1 ha1
  let φ : ℝ := dotProduct (f 3) (g *ᵥ (M *ᵥ e))
  have hMe : M *ᵥ e = φ • (J2 *ᵥ e) := by
    have hexp : ∀ w : V, w = ∑ r : Fin 4, dotProduct (f r) (g *ᵥ w) • f r := by
      intro w; ext a
      have hw : w = gInv *ᵥ (g *ᵥ w) := by
        rw [mulVec_mulVec, mul_eq_one_comm.mp hgi, one_mulVec]
      conv_lhs => rw [hw]
      simp only [mulVec, dotProduct, hinv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum]
      calc ∑ b, ∑ c, ∑ r : Fin 4, f r a * f r b * (g b c * w c)
          = ∑ b, ∑ r : Fin 4, ∑ c, f r b * (g b c * w c) * f r a :=
            Finset.sum_congr rfl fun b _ => by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ =>
                Finset.sum_congr rfl fun c _ => by ring
        _ = _ := Finset.sum_comm
    conv_lhs => rw [hexp (M *ᵥ e)]
    have hf0 : f 0 = e := rfl; have hf1 : f 1 = J0 *ᵥ e := rfl
    have hf2 : f 2 = J1 *ᵥ e := rfl; have hf3 : f 3 = J2 *ᵥ e := rfl
    rw [Fin.sum_univ_four, hz0, hz1, hz2, zero_smul, zero_smul, zero_smul]
    simp [φ, hf3]
  have hMf : ∀ r : Fin 4, M *ᵥ f r = (φ • J2) *ᵥ f r := by
    have h21 := (quat_rels h0 h1 h2 h01).2.2.1
    have hf0 : f 0 = e := rfl; have hf1 : f 1 = J0 *ᵥ e := rfl
    have hf2 : f 2 = J1 *ᵥ e := rfl; have hf3 : f 3 = J2 *ᵥ e := rfl
    have hsm : ∀ w, (φ • J2) *ᵥ w = φ • (J2 *ᵥ w) := fun w => by
      ext i; simp only [mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    intro r; fin_cases r <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, hf0, hf1, hf2, hf3, hsm]
    · exact hMe
    · rw [mulVec_mulVec, ha0, neg_mulVec, ← mulVec_mulVec, hMe, mulVec_smul,
        mulVec_mulVec, h02, neg_mulVec, smul_neg, neg_neg, mulVec_mulVec, h20]
    · rw [mulVec_mulVec, ha1, neg_mulVec, ← mulVec_mulVec, hMe, mulVec_smul,
        mulVec_mulVec, h12, mulVec_mulVec, h21, neg_mulVec, smul_neg]
    · rw [mulVec_mulVec, ha2, ← mulVec_mulVec, hMe, mulVec_smul]
  refine ⟨φ, ?_⟩
  have hId : ∀ A B : Mat, (∀ r, A *ᵥ f r = B *ᵥ f r) → A = B := by
    intro A B hAB
    have hmul : ∀ b, ∑ r : Fin 4, f r b • (A *ᵥ f r) = A *ᵥ (fun a => gInv a b) := by
      intro b; ext a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, hinv,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
    have hAg : A * gInv = B * gInv := by
      ext a b
      change (A *ᵥ fun c => gInv c b) a = (B *ᵥ fun c => gInv c b) a
      rw [← hmul b, ← show ∑ r : Fin 4, f r b • (B *ᵥ f r) = B *ᵥ fun c => gInv c b from by
        ext a'; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, hinv,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring]
      simp_rw [hAB]
    calc A = A * (gInv * g) := by rw [mul_eq_one_comm.mp hgi, Matrix.mul_one]
      _ = (A * gInv) * g := (Matrix.mul_assoc _ _ _).symm
      _ = (B * gInv) * g := by rw [hAg]
      _ = B := by rw [Matrix.mul_assoc, mul_eq_one_comm.mp hgi, Matrix.mul_one]
  exact hId M (φ • J2) hMf

/-! #### Basic Christoffel & covariant derivative identities -/

private lemma HKData.christoffel_symm {x : V} (hx : x ∈ U) (a b c : Idx) :
    christoffel D.g D.gInv x a b c = christoffel D.g D.gInv x a c b := by
  simp only [christoffel]; congr 1; exact Finset.sum_congr rfl fun d _ => by
    rw [cderiv_congr ((D.isOpen.eventually_mem hx).mono fun y hy => D.g_symm hy b c) d]; ring

private lemma HKData.christoffel_smooth (a b c : Idx) :
    ContDiffOn ℝ ∞ (fun x => christoffel D.g D.gInv x a b c) U := by
  refine contDiffOn_const.mul (ContDiffOn.sum fun d _ => (D.smooth_gInv a d).mul ?_)
  exact ((cderiv_smooth D.isOpen (D.smooth_g d c) b).add
    (cderiv_smooth D.isOpen (D.smooth_g d b) c)).sub
    (cderiv_smooth D.isOpen (D.smooth_g b c) d)

private lemma HKData.lower_christoffel {x : V} (hx : x ∈ U) (a b c : Idx) :
    ∑ e, D.g x a e * christoffel D.g D.gInv x e b c =
      (1 / 2) * (coordinateDerivative (fun y => D.g y a c) x b +
        coordinateDerivative (fun y => D.g y a b) x c -
        coordinateDerivative (fun y => D.g y b c) x a) := by
  simp only [christoffel, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  have h1 : ∀ d, ∑ e, D.g x a e * (1 / 2) * D.gInv x e d *
      (coordinateDerivative (fun y => D.g y d c) x b +
        coordinateDerivative (fun y => D.g y d b) x c -
        coordinateDerivative (fun y => D.g y b c) x d) =
      (1 / 2) * (D.g x * D.gInv x) a d *
        (coordinateDerivative (fun y => D.g y d c) x b +
          coordinateDerivative (fun y => D.g y d b) x c -
          coordinateDerivative (fun y => D.g y b c) x d) := by
    intro d; rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro e _; ring
  simp_rw [h1, D.mul_inv x hx, Matrix.one_apply]; simp

private lemma HKData.metric_compat {x : V} (hx : x ∈ U) (a b c : Idx) :
    coordinateDerivative (fun y => D.g y b c) x a =
      ∑ e, (christoffel D.g D.gInv x e a b * D.g x e c +
        christoffel D.g D.gInv x e a c * D.g x b e) := by
  have h1 := D.lower_christoffel hx c a b
  have h2 := D.lower_christoffel hx b a c
  have hs : ∀ p q i, coordinateDerivative (fun y => D.g y p q) x i =
      coordinateDerivative (fun y => D.g y q p) x i := fun p q i =>
    cderiv_congr ((D.isOpen.eventually_mem hx).mono fun y hy => D.g_symm hy p q) i
  have hsum : (∑ e, D.g x c e * christoffel D.g D.gInv x e a b) +
      (∑ e, D.g x b e * christoffel D.g D.gInv x e a c) =
      ∑ e, (christoffel D.g D.gInv x e a b * D.g x e c +
        christoffel D.g D.gInv x e a c * D.g x b e) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro e _
    rw [D.g_symm hx c e]; ring
  rw [← hsum, h1, h2, hs c b a, hs c a b, hs b a c]; ring

private lemma HKData.cderiv_gInv {x : V} (hx : x ∈ U) (a b c : Idx) :
    coordinateDerivative (fun y => D.gInv y a b) x c =
      -∑ e, (christoffel D.g D.gInv x a c e * D.gInv x e b +
        christoffel D.g D.gInv x b c e * D.gInv x a e) := by
  have hexp : ∀ p, ∑ q, D.g x p q * coordinateDerivative (fun y => D.gInv y q b) x c =
      -∑ q, coordinateDerivative (fun y => D.g y p q) x c * D.gInv x q b := by
    intro p
    have h0 : coordinateDerivative (fun y => ∑ q, D.g y p q * D.gInv y q b) x c = 0 := by
      rw [cderiv_congr ((D.isOpen.eventually_mem hx).mono fun y hy => by
        change (D.g y * D.gInv y) p b = (1 : Mat) p b; rw [D.mul_inv y hy]), cderiv_const]
    rw [cderiv_sum_mul (f₁ := fun q y => D.g y p q) (f₂ := fun q y => D.gInv y q b) c
      (fun q => diffAt_of_smooth D.isOpen (D.smooth_g p q) hx)
      (fun q => diffAt_of_smooth D.isOpen (D.smooth_gInv q b) hx), Finset.sum_add_distrib] at h0
    linarith
  have hgi_ap : ∀ u, ∑ p, D.gInv x a p * D.g x p u = if a = u then 1 else 0 := fun u => by
    change (D.gInv x * D.g x) a u = _; rw [D.inv_mul hx, Matrix.one_apply]
  have lhs : ∑ p, D.gInv x a p *
      (∑ q, D.g x p q * coordinateDerivative (fun y => D.gInv y q b) x c) =
      coordinateDerivative (fun y => D.gInv y a b) x c := by
    simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hgi_ap, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  rw [← lhs]
  have hmc : ∀ p q, coordinateDerivative (fun y => D.g y p q) x c = _ := D.metric_compat hx c
  simp only [hexp, mul_neg, Finset.sum_neg_distrib]; congr 1
  simp only [hmc]
  have t1 : ∑ p, D.gInv x a p * ∑ q, (∑ e, christoffel D.g D.gInv x e c p * D.g x e q) *
      D.gInv x q b = ∑ e, christoffel D.g D.gInv x b c e * D.gInv x a e := by
    have : ∀ p, ∑ q, (∑ e, christoffel D.g D.gInv x e c p * D.g x e q) * D.gInv x q b =
        christoffel D.g D.gInv x b c p := by
      intro p; simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Matrix.mul_apply, D.mul_inv x hx, Matrix.one_apply]; simp
    simp_rw [this]; apply Finset.sum_congr rfl; intro e _; ring
  have t2 : ∑ p, D.gInv x a p * ∑ q, (∑ u, christoffel D.g D.gInv x u c q * D.g x p u) *
      D.gInv x q b = ∑ u, christoffel D.g D.gInv x a c u * D.gInv x u b := by
    calc _ = ∑ q, (∑ u, (∑ p, D.gInv x a p * D.g x p u) * christoffel D.g D.gInv x u c q) *
          D.gInv x q b := by
          simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ =>
            Finset.sum_congr rfl fun p _ => by ring
      _ = ∑ u, christoffel D.g D.gInv x a c u * D.gInv x u b := by
          simp only [hgi_ap, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte]
  simp only [add_mul, mul_add, Finset.sum_add_distrib]; rw [t1, t2, add_comm]

private lemma HKData.nabla_closed {T : Field₂} {x : V} (hx : x ∈ U) (hsk : ∀ a b, T x a b = -T x b a)
    (hcl : IsClosed2 T x) (a b c : Idx) :
    nabla D.g D.gInv T x a b c + nabla D.g D.gInv T x b c a + nabla D.g D.gInv T x c a b = 0 := by
  have h0 := hcl a b c
  simp only [nabla]
  have hcanc : (∑ d, (christoffel D.g D.gInv x d a b * T x d c +
        christoffel D.g D.gInv x d a c * T x b d)) +
      (∑ d, (christoffel D.g D.gInv x d b c * T x d a +
        christoffel D.g D.gInv x d b a * T x c d)) +
      (∑ d, (christoffel D.g D.gInv x d c a * T x d b +
        christoffel D.g D.gInv x d c b * T x a d)) = 0 := by
    simp only [← Finset.sum_add_distrib]; apply Finset.sum_eq_zero; intro d _
    rw [D.christoffel_symm hx d b a, D.christoffel_symm hx d c a, D.christoffel_symm hx d c b,
      hsk c d, hsk a d, hsk b d]; ring
  linarith

private lemma HKData.nabla_skew {T : Field₂} {x : V} (hx : x ∈ U)
    (hsk : ∀ y ∈ U, ∀ a b, T y a b = -T y b a) (c a b : Idx) :
    nabla D.g D.gInv T x c a b = -nabla D.g D.gInv T x c b a := by
  simp only [nabla]
  rw [cderiv_congr ((D.isOpen.eventually_mem hx).mono fun y hy => hsk y hy a b), cderiv_neg]
  have : ∑ d, (christoffel D.g D.gInv x d c a * T x d b +
      christoffel D.g D.gInv x d c b * T x a d) =
      -∑ d, (christoffel D.g D.gInv x d c b * T x d a +
        christoffel D.g D.gInv x d c a * T x b d) := by
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro d _
    rw [hsk x hx d b, hsk x hx a d]; ring
  linarith

/-! #### Parallelism of `J 0`, `J 1`, `J 2` -/

private noncomputable def HKData.dJ (k : Fin 3) (x : V) (c : Idx) : Mat :=
  Matrix.of fun a b => coordinateDerivative (fun y => D.J k y a b) x c +
    ∑ d, (christoffel D.g D.gInv x a c d * D.J k x d b -
      D.J k x a d * christoffel D.g D.gInv x d c b)

private lemma HKData.nabla_W_eq {x : V} (hx : x ∈ U) (k : Fin 3) (c a b : Idx) :
    nabla D.g D.gInv (fun y => D.g y * D.J k y) x c a b = (D.g x * D.dJ k x c) a b := by
  simp only [nabla, Matrix.mul_apply, HKData.dJ, Matrix.of_apply]
  rw [cderiv_sum_mul c (fun e => diffAt_of_smooth D.isOpen (D.smooth_g a e) hx)
    (fun e => diffAt_of_smooth D.isOpen (D.smooth_J k e b) hx)]
  have hmc : ∀ e, coordinateDerivative (fun y => D.g y a e) x c = _ := D.metric_compat hx c a
  simp only [hmc, Finset.sum_mul, add_mul, mul_add, Finset.mul_sum, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have s1 : ∑ i, ∑ e, christoffel D.g D.gInv x e c a * D.g x e i * D.J k x i b =
      ∑ d, ∑ e, christoffel D.g D.gInv x d c a * (D.g x d e * D.J k x e b) := by
    rw [Finset.sum_comm]; simp_rw [mul_assoc]
  have s2 : ∑ i, ∑ e, christoffel D.g D.gInv x e c i * D.g x a e * D.J k x i b =
      ∑ e, ∑ i, D.g x a e * (christoffel D.g D.gInv x e c i * D.J k x i b) := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e _
    apply Finset.sum_congr rfl; intro d _; ring
  have s3 : ∑ d, ∑ e, christoffel D.g D.gInv x d c b * (D.g x a e * D.J k x e d) =
      ∑ e, ∑ d, D.g x a e * (D.J k x e d * christoffel D.g D.gInv x d c b) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e _; apply Finset.sum_congr rfl; intro d _; ring
  rw [s1, s2, s3]; ring

private lemma HKData.dJ_skew {x : V} (hx : x ∈ U) (k : Fin 3) (c : Idx) :
    (D.g x * D.dJ k x c)ᵀ = -(D.g x * D.dJ k x c) := by
  ext a b
  simp only [Matrix.transpose_apply, Matrix.neg_apply, ← D.nabla_W_eq hx k c]
  exact D.nabla_skew hx (fun y hy p q => D.W_skew hy k p q) c b a

private lemma HKData.dJ_prod {x : V} (hx : x ∈ U) (k l : Fin 3) (c : Idx) :
    D.dJ k x c * D.J l x + D.J k x * D.dJ l x c =
      Matrix.of fun a b => coordinateDerivative (fun y => (D.J k y * D.J l y) a b) x c +
        ∑ d, (christoffel D.g D.gInv x a c d * (D.J k x * D.J l x) d b -
          (D.J k x * D.J l x) a d * christoffel D.g D.gInv x d c b) := by
  ext a b
  simp only [Matrix.add_apply, Matrix.mul_apply, HKData.dJ, Matrix.of_apply]
  rw [cderiv_sum_mul c (fun e => diffAt_of_smooth D.isOpen (D.smooth_J k a e) hx)
    (fun e => diffAt_of_smooth D.isOpen (D.smooth_J l e b) hx)]
  simp_rw [add_mul, mul_add, Finset.sum_mul,
    Finset.mul_sum, sub_mul, mul_sub]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have m1 : ∑ e, ∑ d, christoffel D.g D.gInv x a c d * D.J k x d e * D.J l x e b =
      ∑ d, ∑ e, christoffel D.g D.gInv x a c d * (D.J k x d e * D.J l x e b) := by
    rw [Finset.sum_comm]; simp_rw [mul_assoc]
  have m2 : ∑ e, ∑ d, D.J k x a d * christoffel D.g D.gInv x d c e * D.J l x e b =
      ∑ e, ∑ d, D.J k x a e * (christoffel D.g D.gInv x e c d * D.J l x d b) := by
    rw [Finset.sum_comm]; simp_rw [mul_assoc]
  have m3 : ∑ e, ∑ d, D.J k x a e * (D.J l x e d * christoffel D.g D.gInv x d c b) =
      ∑ d, ∑ e, D.J k x a e * D.J l x e d * christoffel D.g D.gInv x d c b := by
    rw [Finset.sum_comm]; simp_rw [mul_assoc]
  rw [m1, m2, m3]; ring

private lemma HKData.parallel_J0 {x : V} (hx : x ∈ U) (c : Idx) :
    D.dJ 0 x c = 0 := by
  let W : Field₂ := fun y => D.g y * D.J 0 y
  let dw (i p q : Idx) : ℝ := coordinateDerivative (fun y => W y p q) x i
  have hcl : ∀ i p q, dw i p q + dw p q i + dw q i p = 0 := D.closed_W x hx 0
  have hsk : ∀ i p q, dw i p q = -dw i q p := fun i p q => by
    dsimp only [dw]
    rw [cderiv_congr ((D.isOpen.eventually_mem hx).mono fun y hy => D.W_skew hy 0 p q), cderiv_neg]
  have hdg : ∀ i p q, coordinateDerivative (fun y => D.g y p q) x i =
      -∑ r, dw i p r * S0 r q := fun i p q => by
    have heq : (fun y => D.g y p q) =ᶠ[nhds x] fun y => -∑ r, W y p r * S0 r q :=
      (D.isOpen.eventually_mem hx).mono fun y hy => by
        have hws : W y * S0 = -D.g y := by
          simp only [W, D.J0_eq y hy, Matrix.mul_assoc, S0_sq, mul_neg, Matrix.mul_one]
        dsimp only; have hh := congrFun (congrFun hws p) q; change ∑ r, W y p r * S0 r q = -D.g y p q at hh; linarith
    have hdW : ∀ r, DifferentiableAt ℝ (fun y => W y p r) x := fun r => by
      simp only [W, Matrix.mul_apply]
      exact DifferentiableAt.fun_sum fun s _ =>
        (diffAt_of_smooth D.isOpen (D.smooth_g p s) hx).mul
        (diffAt_of_smooth D.isOpen (D.smooth_J 0 s r) hx)
    rw [cderiv_congr heq, cderiv_neg, cderiv_sum_mul_const (fun r => S0 r q) i hdW]
  -- Symmetries of `dw`: `∑ r s, S0 r p * dw i r s * S0 s q = dw i p q` and `∑ r, S0 r p * dw i r q = -∑ r, dw i p r * S0 r q`
  have hanti : ∀ i p q, ∑ r, S0 p r * dw i r q = ∑ r, dw i p r * S0 r q := fun i p q => by
    have hsym : coordinateDerivative (fun y => D.g y p q) x i =
        coordinateDerivative (fun y => D.g y q p) x i :=
      cderiv_congr ((D.isOpen.eventually_mem hx).mono fun y hy => D.g_symm hy p q) i
    rw [hdg i p q, hdg i q p, neg_inj] at hsym
    rw [hsym]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hst : S0 r p = -S0 p r := by simpa using congrFun (congrFun S0_transpose p) r
    rw [hsk i q r, hst]; ring
  have hinv : ∀ i p q, ∑ r, ∑ s, S0 p r * dw i r s * S0 s q = -dw i p q := fun i p q => by
    calc ∑ r, ∑ s, S0 p r * dw i r s * S0 s q
        = ∑ s, (∑ r, S0 p r * dw i r s) * S0 s q := by
          rw [Finset.sum_comm]; simp only [Finset.sum_mul]
      _ = ∑ r, dw i p r * (S0 * S0) r q := by
          simp only [hanti, Finset.sum_mul, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
          rw [Finset.sum_comm]
      _ = -dw i p q := by simp [S0_sq, Matrix.one_apply]
  have hgdJ : D.g x * D.dJ 0 x c = 0 := by
    ext p q
    have hJ0c : ∀ a b, coordinateDerivative (fun y => D.J 0 y a b) x c = 0 := fun a b => by
      rw [cderiv_congr ((D.isOpen.eventually_mem hx).mono fun y hy => by rw [D.J0_eq y hy]),
        cderiv_const]
    have hgs0 : D.g x * S0 = S0 * D.g x := by
      have h1 := D.J_skew hx 0; rw [D.J0_eq x hx, S0_transpose, neg_mul, neg_inj] at h1
      exact h1.symm
    have hform : 2 * (D.g x * D.dJ 0 x c) p q =
        ∑ d, ((coordinateDerivative (fun y => D.g y p d) x c +
            coordinateDerivative (fun y => D.g y p c) x d -
            coordinateDerivative (fun y => D.g y c d) x p) * S0 d q -
          S0 p d * (coordinateDerivative (fun y => D.g y d q) x c +
            coordinateDerivative (fun y => D.g y d c) x q -
            coordinateDerivative (fun y => D.g y c q) x d)) := by
      have hsub : (D.g x * D.dJ 0 x c) p q =
          ∑ d, ((∑ e, D.g x p e * christoffel D.g D.gInv x e c d) * S0 d q -
            S0 p d * (∑ e, D.g x d e * christoffel D.g D.gInv x e c q)) := by
        simp only [Matrix.mul_apply, HKData.dJ, Matrix.of_apply, hJ0c, zero_add, D.J0_eq x hx,
          mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.sum_comm]; simp only [Finset.sum_mul, mul_assoc]
        · calc ∑ e, ∑ d, D.g x p e * (S0 e d * christoffel D.g D.gInv x d c q)
              = ∑ d, (D.g x * S0) p d * christoffel D.g D.gInv x d c q := by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun d _ => by
                  rw [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun e _ => by ring
            _ = ∑ d, ∑ e, S0 p d * (D.g x d e * christoffel D.g D.gInv x e c q) := by
                have hgs0' : ∀ d, (D.g x * S0) p d = ∑ e, S0 p e * D.g x e d := fun d => by
                  rw [hgs0, Matrix.mul_apply]
                simp only [hgs0', Finset.sum_mul, mul_assoc]
                exact Finset.sum_comm
      rw [hsub, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [D.lower_christoffel hx p c d, D.lower_christoffel hx d c q]; ring
    have h20 : 2 * (D.g x * D.dJ 0 x c) p q = 0 := by
      rw [hform]; simp only [hdg, sub_eq_add_neg, add_mul, mul_add, neg_mul, mul_neg, neg_neg,
        Finset.sum_add_distrib, Finset.sum_neg_distrib]
      have e1 : ∑ d, (∑ r, dw c p r * S0 r d) * S0 d q = -dw c p q := by
        calc _ = ∑ r, dw c p r * (S0 * S0) r q := by
              simp only [Finset.sum_mul, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
              rw [Finset.sum_comm]
          _ = -dw c p q := by simp [S0_sq, Matrix.one_apply]
      have e3 : ∑ d, (∑ r, dw p c r * S0 r d) * S0 d q = -dw p c q := by
        calc _ = ∑ r, dw p c r * (S0 * S0) r q := by
              simp only [Finset.sum_mul, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
              rw [Finset.sum_comm]
          _ = -dw p c q := by simp [S0_sq, Matrix.one_apply]
      have e4 : ∑ d, S0 p d * ∑ r, dw c d r * S0 r q = -dw c p q := by
        simpa only [Finset.mul_sum, mul_assoc] using hinv c p q
      have e5 : ∑ d, S0 p d * ∑ r, dw q d r * S0 r c = -dw q p c := by
        simpa only [Finset.mul_sum, mul_assoc] using hinv q p c
      -- Closedness twisted by S0: `∑ d r, S0 p d * S0 r q * (dw c d r + dw d r c + dw r c d) = 0`
      have etw : -dw c p q + (-∑ d, S0 p d * ∑ r, dw d c r * S0 r q) +
          (-∑ d, (∑ r, dw d p r * S0 r c) * S0 d q) = 0 := by
        have h0 : ∑ d, ∑ r, S0 p d * S0 r q * (dw c d r + dw d r c + dw r c d) = 0 := by
          simp only [hcl, mul_zero, Finset.sum_const_zero]
        simp only [mul_add, Finset.sum_add_distrib] at h0
        have k1 : ∑ d, ∑ r, S0 p d * S0 r q * dw c d r = -dw c p q := by
          rw [← hinv c p q]; exact Finset.sum_congr rfl fun d _ =>
            Finset.sum_congr rfl fun r _ => by ring
        have k2 : ∑ d, ∑ r, S0 p d * S0 r q * dw d r c =
            -∑ d, S0 p d * ∑ r, dw d c r * S0 r q := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
          rw [hsk d r c]; ring
        have k3 : ∑ d, ∑ r, S0 p d * S0 r q * dw r c d =
            -∑ r, (∑ d, dw r p d * S0 d c) * S0 r q := by
          rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
          have ha : ∑ d, S0 p d * dw r d c = ∑ d, dw r p d * S0 d c := hanti r p c
          calc ∑ d, S0 p d * S0 r q * dw r c d = -(∑ d, S0 p d * dw r d c) * S0 r q := by
                rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun d _ => by rw [hsk r c d]; ring
            _ = -((∑ d, dw r p d * S0 d c) * S0 r q) := by rw [ha, neg_mul]
        rw [k1, k2, k3] at h0; exact h0
      have hc0 := hcl c p q
      have hs1 := hsk p c q
      have hs2 := hsk q p c
      rw [e1, e3, e4, e5]; linarith
    rw [Matrix.zero_apply]; linarith
  calc D.dJ 0 x c = D.gInv x * (D.g x * D.dJ 0 x c) := by
        rw [← Matrix.mul_assoc, D.inv_mul hx, Matrix.one_mul]
    _ = 0 := by rw [hgdJ, Matrix.mul_zero]

private lemma HKData.parallel_J {x : V} (hx : x ∈ U) (k : Fin 3) (c : Idx) :
    D.dJ k x c = 0 := by
  have hdJ0 : ∀ i, D.dJ 0 x i = 0 := D.parallel_J0 hx
  have hsq : ∀ l i, D.dJ l x i * D.J l x + D.J l x * D.dJ l x i = 0 := fun l i => by
    rw [D.dJ_prod hx l l i]
    ext a b
    have heq : (fun y => (D.J l y * D.J l y) a b) =ᶠ[nhds x] fun _ => (-1 : Mat) a b :=
      (D.isOpen.eventually_mem hx).mono fun y hy => by dsimp only; rw [D.quat_sq y hy l]
    simp only [Matrix.of_apply, cderiv_congr heq, cderiv_const, D.quat_sq x hx l,
      Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply, zero_add]
    simp [Finset.sum_add_distrib]
  have hdJ2 : ∀ i, D.dJ 2 x i = D.J 0 x * D.dJ 1 x i := fun i => by
    have hp := D.dJ_prod hx 0 1 i
    rw [hdJ0 i, Matrix.zero_mul, zero_add] at hp
    rw [hp]; ext a b
    have heq : (fun y => (D.J 0 y * D.J 1 y) a b) =ᶠ[nhds x] fun y => D.J 2 y a b :=
      (D.isOpen.eventually_mem hx).mono fun y hy => by dsimp only; rw [D.quat_mul y hy]
    simp only [Matrix.of_apply, HKData.dJ, cderiv_congr heq, D.quat_mul x hx]
  have hanti0 : ∀ i, D.dJ 1 x i * D.J 0 x = -(D.J 0 x * D.dJ 1 x i) := fun i => by
    have hp := D.dJ_prod hx 1 0 i
    rw [hdJ0 i, Matrix.mul_zero, add_zero] at hp
    have h10 : ∀ y ∈ U, D.J 1 y * D.J 0 y = -D.J 2 y := fun y hy =>
      (quat_rels (D.quat_sq y hy 0) (D.quat_sq y hy 1) (D.quat_sq y hy 2) (D.quat_mul y hy)).1
    rw [hp, ← hdJ2 i]; ext a b
    have heq : (fun y => (D.J 1 y * D.J 0 y) a b) =ᶠ[nhds x] fun y => -D.J 2 y a b :=
      (D.isOpen.eventually_mem hx).mono fun y hy => by dsimp only; rw [h10 y hy, Matrix.neg_apply]
    simp only [Matrix.of_apply, HKData.dJ, Matrix.neg_apply, cderiv_congr heq, cderiv_neg,
      h10 x hx, mul_neg, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]; ring
  have hφ : ∀ i, ∃ φ : ℝ, D.dJ 1 x i = φ • D.J 2 x := fun i =>
    skew_anticomm_eq_smul_J2 (D.symm_g x hx) (D.mul_inv x hx) (D.pos_g x hx)
      (D.quat_sq x hx 0) (D.quat_sq x hx 1) (D.quat_sq x hx 2) (D.quat_mul x hx)
      (D.J_skew hx 0) (D.J_skew hx 1) (D.J_skew hx 2) (D.dJ_skew hx 1 i) (hanti0 i)
      (eq_neg_of_add_eq_zero_left (hsq 1 i))
  choose φ hφ using hφ
  have hφ2 : ∀ i, D.dJ 2 x i = (-φ i) • D.J 1 x := fun i => by
    rw [hdJ2 i, hφ i, Matrix.mul_smul,
      (quat_rels (D.quat_sq x hx 0) (D.quat_sq x hx 1) (D.quat_sq x hx 2) (D.quat_mul x hx)).2.2.2.2,
      smul_neg, neg_smul]
  -- Closedness of ω2 = g * J2 gives φ c • (g * J2) = -(∑ d, J0 d c * φ d) • (g * J1), hence φ c = 0
  have hrel : ∀ i, D.g x * D.dJ 1 x i = ∑ d, S0 d i • (D.g x * D.dJ 2 x d) := by
    intro i; ext a b
    have h20 : (D.g x * D.J 1 x) = (D.g x * D.J 2 x) * D.J 0 x := by
      rw [Matrix.mul_assoc, (quat_rels (D.quat_sq x hx 0) (D.quat_sq x hx 1)
        (D.quat_sq x hx 2) (D.quat_mul x hx)).2.2.2.1]
    have hnb : ∀ p q r, ∑ d, nabla D.g D.gInv (fun y => D.g y * D.J 2 y) x p q d * S0 d r =
        nabla D.g D.gInv (fun y => D.g y * D.J 1 y) x p q r := by
      intro p q r
      simp only [D.nabla_W_eq hx, hφ2, hφ, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
        neg_mul, mul_assoc]
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      have h10s : ∑ d, (D.g x * D.J 1 x) q d * S0 d r = -(D.g x * D.J 2 x) q r := by
        change ((D.g x * D.J 1 x) * S0) q r = _
        rw [h20, Matrix.mul_assoc, ← D.J0_eq x hx, D.quat_sq x hx 0, mul_neg, Matrix.mul_one,
          Matrix.neg_apply]
      rw [h10s]; ring
    have hcl2 : ∀ d, nabla D.g D.gInv (fun y => D.g y * D.J 2 y) x d a b +
        nabla D.g D.gInv (fun y => D.g y * D.J 2 y) x a b d +
        nabla D.g D.gInv (fun y => D.g y * D.J 2 y) x b d a = 0 := fun d =>
      D.nabla_closed hx (D.W_skew hx 2) (D.closed_W x hx 2) d a b
    have hsum : ∑ d, (nabla D.g D.gInv (fun y => D.g y * D.J 2 y) x d a b +
        nabla D.g D.gInv (fun y => D.g y * D.J 2 y) x a b d +
        nabla D.g D.gInv (fun y => D.g y * D.J 2 y) x b d a) * S0 d i = 0 := by
      simp_rw [hcl2, zero_mul, Finset.sum_const_zero]
    simp_rw [add_mul, Finset.sum_add_distrib] at hsum
    have ht2 : ∑ d, nabla D.g D.gInv (fun y => D.g y * D.J 2 y) x a b d * S0 d i =
        nabla D.g D.gInv (fun y => D.g y * D.J 1 y) x a b i := hnb a b i
    have ht3 : ∑ d, nabla D.g D.gInv (fun y => D.g y * D.J 2 y) x b d a * S0 d i =
        nabla D.g D.gInv (fun y => D.g y * D.J 1 y) x b i a := by
      have : ∀ d, nabla D.g D.gInv (fun y => D.g y * D.J 2 y) x b d a =
          -nabla D.g D.gInv (fun y => D.g y * D.J 2 y) x b a d := fun d =>
        D.nabla_skew hx (fun y hy u v => D.W_skew hy 2 u v) b d a
      simp_rw [this, neg_mul, Finset.sum_neg_distrib, hnb b a i]
      linarith [D.nabla_skew hx (fun y hy u v => D.W_skew hy 1 u v) b a i]
    have hcl1 := D.nabla_closed hx (D.W_skew hx 1) (D.closed_W x hx 1) i a b
    rw [ht2, ht3] at hsum
    have hsm_ap : (∑ d, S0 d i • (D.g x * D.dJ 2 x d)) a b =
        ∑ d, nabla D.g D.gInv (fun y => D.g y * D.J 2 y) x d a b * S0 d i := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← D.nabla_W_eq hx]
      exact Finset.sum_congr rfl fun d _ => mul_comm _ _
    rw [← D.nabla_W_eq hx 1 i a b, hsm_ap]; linarith
  have hφ0 : φ c = 0 := by
    have hr := hrel c
    simp_rw [hφ c, hφ2, Matrix.mul_smul, smul_smul, ← Finset.sum_smul] at hr
    have hr' : φ c • D.J 2 x = (∑ d, S0 d c * -φ d) • D.J 1 x := by
      have := congrArg (D.gInv x * ·) hr
      simpa [Matrix.mul_smul, ← Matrix.mul_assoc, D.inv_mul hx] using this
    have hr'' := congrArg (fun M => Matrix.trace (M * D.J 2 x)) hr'
    simp only [smul_mul_assoc, Matrix.trace_smul, D.quat_sq x hx 2,
      (quat_rels (D.quat_sq x hx 0) (D.quat_sq x hx 1) (D.quat_sq x hx 2) (D.quat_mul x hx)).2.1,
      D.J0_eq x hx, S0_trace, Matrix.trace_neg, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, mul_zero] at hr''
    norm_num at hr''; exact hr''
  fin_cases k
  · exact hdJ0 c
  · change D.dJ 1 x c = 0; rw [hφ c, hφ0, zero_smul]
  · change D.dJ 2 x c = 0; rw [hφ2 c, hφ0, neg_zero, zero_smul]

/-! #### Divergence of `Ω` vanishes -/

private lemma HKData.Ω_asd_skew {x : V} (hx : x ∈ U) (k : Fin 3) :
    D.Ω x * D.J k x = -((D.J k x)ᵀ * D.Ω x) := by
  have h1 := congrArg (D.g x * ·) (D.asd_Ω x hx k)
  simp only [← Matrix.mul_assoc, D.mul_inv x hx, Matrix.one_mul] at h1
  calc D.Ω x * D.J k x = (D.g x * D.J k x) * (D.gInv x * D.Ω x) := by simpa [Matrix.mul_assoc] using h1
  _ = -((D.J k x)ᵀ * (D.g x * D.gInv x) * D.Ω x) := by rw [← neg_eq_iff_eq_neg.mpr (D.J_skew hx k)]; simp [Matrix.mul_assoc]
  _ = -((D.J k x)ᵀ * D.Ω x) := by rw [D.mul_inv x hx, Matrix.mul_one]

private lemma HKData.nabla_Ω_asd {x : V} (hx : x ∈ U) (c : Idx) (k : Fin 3) :
    let N : Mat := Matrix.of fun a b => nabla D.g D.gInv D.Ω x c a b
    N * D.J k x = -((D.J k x)ᵀ * N) := by
  intro N; ext a b
  have hid : ∀ y ∈ U, (D.Ω y * D.J k y) a b + ((D.J k y)ᵀ * D.Ω y) a b = 0 := fun y hy => by
    rw [D.Ω_asd_skew hy k, Matrix.neg_apply, neg_add_cancel]
  have hd : coordinateDerivative
      (fun y => (D.Ω y * D.J k y) a b + ((D.J k y)ᵀ * D.Ω y) a b) x c = 0 := by
    rw [cderiv_congr ((D.isOpen.eventually_mem hx).mono hid), cderiv_const]
  have hdJ : ∀ p q, coordinateDerivative (fun y => D.J k y p q) x c =
      -∑ d, (christoffel D.g D.gInv x p c d * D.J k x d q -
        D.J k x p d * christoffel D.g D.gInv x d c q) := fun p q => by
    have : D.dJ k x c p q = 0 := by rw [D.parallel_J hx k c, Matrix.zero_apply]
    simp only [HKData.dJ, Matrix.of_apply] at this; linarith
  have hdiff1 : ∀ e, DifferentiableAt ℝ (fun y => D.Ω y a e * D.J k y e b) x := fun e =>
    (diffAt_of_smooth D.isOpen (D.smooth_Ω a e) hx).mul
    (diffAt_of_smooth D.isOpen (D.smooth_J k e b) hx)
  have hdiff2 : ∀ e, DifferentiableAt ℝ (fun y => D.J k y e a * D.Ω y e b) x := fun e =>
    (diffAt_of_smooth D.isOpen (D.smooth_J k e a) hx).mul
    (diffAt_of_smooth D.isOpen (D.smooth_Ω e b) hx)
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at hd
  rw [cderiv_add c (DifferentiableAt.fun_sum fun e _ => hdiff1 e)
      (DifferentiableAt.fun_sum fun e _ => hdiff2 e),
    cderiv_sum_mul c (fun e => diffAt_of_smooth D.isOpen (D.smooth_Ω a e) hx)
      (fun e => diffAt_of_smooth D.isOpen (D.smooth_J k e b) hx),
    cderiv_sum_mul c (fun e => diffAt_of_smooth D.isOpen (D.smooth_J k e a) hx)
      (fun e => diffAt_of_smooth D.isOpen (D.smooth_Ω e b) hx)] at hd
  simp only [hdJ] at hd
  have hsum : (N * D.J k x) a b + ((D.J k x)ᵀ * N) a b = 0 := by
    rw [← hd]
    simp only [N, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, nabla]
    simp only [sub_mul, mul_sub, mul_neg, neg_mul, Finset.sum_mul, Finset.mul_sum, add_mul,
      mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have t1 : ∑ e, ∑ d, christoffel D.g D.gInv x d c a * D.Ω x d e * D.J k x e b =
        ∑ d, christoffel D.g D.gInv x d c a * (D.Ω x * D.J k x) d b := by
      rw [Finset.sum_comm]; simp_rw [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    have t2 : ∑ d, christoffel D.g D.gInv x d c a * (D.Ω x * D.J k x) d b =
        -∑ e, ∑ d, D.J k x e d * christoffel D.g D.gInv x d c a * D.Ω x e b := by
      simp_rw [D.Ω_asd_skew hx k, Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply,
        mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro e _; apply Finset.sum_congr rfl; intro d _; ring
    have t3 : ∑ e, ∑ d, D.J k x e a * (christoffel D.g D.gInv x d c b * D.Ω x e d) =
        ∑ d, christoffel D.g D.gInv x d c b * ((D.J k x)ᵀ * D.Ω x) a d := by
      rw [Finset.sum_comm]; simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro d _; apply Finset.sum_congr rfl; intro e _; ring
    have t4 : ∑ d, christoffel D.g D.gInv x d c b * ((D.J k x)ᵀ * D.Ω x) a d =
        -∑ e, ∑ d, D.Ω x a e * (D.J k x e d * christoffel D.g D.gInv x d c b) := by
      have hk : (D.J k x)ᵀ * D.Ω x = -(D.Ω x * D.J k x) := by
        rw [D.Ω_asd_skew hx k, neg_neg]
      simp_rw [hk, Matrix.neg_apply, Matrix.mul_apply, mul_neg, Finset.sum_neg_distrib,
        Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro e _; apply Finset.sum_congr rfl; intro d _; ring
    have t5 : ∑ e, ∑ d, christoffel D.g D.gInv x d c e * D.Ω x a d * D.J k x e b =
        ∑ e, ∑ d, D.Ω x a e * (christoffel D.g D.gInv x e c d * D.J k x d b) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro e _; apply Finset.sum_congr rfl; intro d _; ring
    have t6 : ∑ e, ∑ d, D.J k x e a * (christoffel D.g D.gInv x d c e * D.Ω x d b) =
        ∑ e, ∑ d, christoffel D.g D.gInv x e c d * D.J k x d a * D.Ω x e b := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro e _; apply Finset.sum_congr rfl; intro d _; ring
    simp only [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul, mul_sub, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hd
    linarith
  simp only [Matrix.neg_apply]; linarith

private lemma HKData.div_Ω {x : V} (hx : x ∈ U) (c : Idx) :
    ∑ a, ∑ b, D.gInv x a b * nabla D.g D.gInv D.Ω x a b c = 0 := by
  let v : V := Pi.single c 1
  have hv : v ≠ 0 := by intro h; have := congrFun h c; simp [v] at this
  obtain ⟨t, e, ht, hve, he⟩ := exists_unit_scale (D.pos_g x hx) hv
  obtain ⟨_, hinv⟩ := quat_onb (D.symm_g x hx) (D.mul_inv x hx)
    (D.quat_sq x hx 0) (D.quat_sq x hx 1) (D.quat_sq x hx 2) (D.quat_mul x hx)
    (D.J_skew hx 0) (D.J_skew hx 1) (D.J_skew hx 2) he
  let f : Fin 4 → V := ![e, D.J 0 x *ᵥ e, D.J 1 x *ᵥ e, D.J 2 x *ᵥ e]
  let T (u w z : V) : ℝ := ∑ a, ∑ b, ∑ d, u a * w b * z d * nabla D.g D.gInv D.Ω x a b d
  have hTe : ∑ r : Fin 4, T (f r) (f r) (f 0) = 0 := by
    have hpair : ∀ u : V,
        let Nu : Mat := Matrix.of fun p q => ∑ a, u a * nabla D.g D.gInv D.Ω x a p q
        (∀ w z, dotProduct w (Nu *ᵥ z) = T u w z) ∧
        (∀ k, Nu * D.J k x = -((D.J k x)ᵀ * Nu)) ∧
        (∀ w, T u w w = 0) := by
      intro u Nu
      refine ⟨fun w z => ?_, fun k => ?_, fun w => ?_⟩
      · simp only [Nu, T, dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
        calc ∑ b, ∑ d, ∑ a, w b * (u a * nabla D.g D.gInv D.Ω x a b d * z d)
            = ∑ b, ∑ a, ∑ d, u a * w b * z d * nabla D.g D.gInv D.Ω x a b d :=
              Finset.sum_congr rfl fun b _ => by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ =>
                  Finset.sum_congr rfl fun d _ => by ring
          _ = _ := Finset.sum_comm
      · ext p q
        simp only [Nu, Matrix.mul_apply, Matrix.of_apply, Matrix.neg_apply, Matrix.transpose_apply,
          Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _
        have ha := congrFun (congrFun (D.nabla_Ω_asd hx a k) p) q
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.neg_apply, Matrix.transpose_apply] at ha
        have h1 : ∑ j, u a * nabla D.g D.gInv D.Ω x a p j * D.J k x j q =
            u a * ∑ j, nabla D.g D.gInv D.Ω x a p j * D.J k x j q := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        have h2 : ∑ j, -(D.J k x j p * (u a * nabla D.g D.gInv D.Ω x a j q)) =
            u a * -∑ j, D.J k x j p * nabla D.g D.gInv D.Ω x a j q := by
          simp only [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [h1, h2, ha]
      · have : T u w w = -T u w w := by
          simp only [T, ← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro a _
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _
          apply Finset.sum_congr rfl; intro d _
          rw [D.nabla_skew hx (fun y hy p q => D.Ω_skew hy p q) a d b]; ring
        linarith
    have hr0 : T (f 0) (f 0) (f 0) = 0 := (hpair (f 0)).2.2 (f 0)
    have hr1 : T (f 1) (f 1) (f 0) = T (f 1) (f 2) (f 3) := by
      obtain ⟨hA, hB, _⟩ := hpair (f 1)
      rw [← hA, ← hA]
      exact (asd_frame (D.quat_sq x hx 0) (D.quat_sq x hx 1) (D.quat_sq x hx 2)
        (D.quat_mul x hx) (hB 0) (hB 1) (hB 2) e).1
    have hr2 : T (f 2) (f 2) (f 0) = T (f 2) (f 3) (f 1) := by
      obtain ⟨hA, hB, _⟩ := hpair (f 2)
      rw [← hA, ← hA]
      exact (asd_frame (D.quat_sq x hx 0) (D.quat_sq x hx 1) (D.quat_sq x hx 2)
        (D.quat_mul x hx) (hB 0) (hB 1) (hB 2) e).2.1
    have hr3 : T (f 3) (f 3) (f 0) = T (f 3) (f 1) (f 2) := by
      obtain ⟨hA, hB, _⟩ := hpair (f 3)
      rw [← hA, ← hA]
      exact (asd_frame (D.quat_sq x hx 0) (D.quat_sq x hx 1) (D.quat_sq x hx 2)
        (D.quat_mul x hx) (hB 0) (hB 1) (hB 2) e).2.2
    rw [Fin.sum_univ_four, hr0, hr1, hr2, hr3, zero_add]
    simp only [T, ← Finset.sum_add_distrib]
    calc ∑ a, ∑ b, ∑ d, (f 1 a * f 2 b * f 3 d * nabla D.g D.gInv D.Ω x a b d +
          f 2 a * f 3 b * f 1 d * nabla D.g D.gInv D.Ω x a b d +
          f 3 a * f 1 b * f 2 d * nabla D.g D.gInv D.Ω x a b d)
        = (∑ a, ∑ b, ∑ d, f 1 a * f 2 b * f 3 d * nabla D.g D.gInv D.Ω x a b d) +
          (∑ a, ∑ b, ∑ d, f 1 a * f 2 b * f 3 d * nabla D.g D.gInv D.Ω x b d a) +
          (∑ a, ∑ b, ∑ d, f 1 a * f 2 b * f 3 d * nabla D.g D.gInv D.Ω x d a b) := by
          simp only [Finset.sum_add_distrib]; congr 1
          · congr 1
            calc ∑ b, ∑ d, ∑ a, f 2 b * f 3 d * f 1 a * nabla D.g D.gInv D.Ω x b d a
                = ∑ b, ∑ a, ∑ d, f 1 a * f 2 b * f 3 d * nabla D.g D.gInv D.Ω x b d a := by
                  apply Finset.sum_congr rfl; intro b _; rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl; intro a _
                  apply Finset.sum_congr rfl; intro d _; ring
              _ = ∑ a, ∑ b, ∑ d, f 1 a * f 2 b * f 3 d * nabla D.g D.gInv D.Ω x b d a :=
                  Finset.sum_comm
          · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _
            apply Finset.sum_congr rfl; intro d _; ring
      _ = ∑ a, ∑ b, ∑ d, f 1 a * f 2 b * f 3 d *
          (nabla D.g D.gInv D.Ω x a b d + nabla D.g D.gInv D.Ω x b d a +
            nabla D.g D.gInv D.Ω x d a b) := by
          simp only [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro d _; ring
      _ = 0 := by simp_rw [D.nabla_closed hx (D.Ω_skew hx) (D.closed_Ω x hx), mul_zero,
          Finset.sum_const_zero]
  have hrel : ∑ a, ∑ b, D.gInv x a b * nabla D.g D.gInv D.Ω x a b c =
      t * ∑ r : Fin 4, T (f r) (f r) (f 0) := by
    calc ∑ a, ∑ b, D.gInv x a b * nabla D.g D.gInv D.Ω x a b c
        = ∑ a, ∑ b, ∑ d, D.gInv x a b * v d * nabla D.g D.gInv D.Ω x a b d := by
          apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
          simp [v, Pi.single_apply]
      _ = t * ∑ r : Fin 4, T (f r) (f r) (f 0) := by
          simp only [T, hinv, hve, Pi.smul_apply, smul_eq_mul, f, Matrix.cons_val_zero,
            Finset.mul_sum, Finset.sum_mul]
          calc ∑ a, ∑ b, ∑ d, ∑ r, f r a * f r b * (t * e d) * nabla D.g D.gInv D.Ω x a b d
              = ∑ a, ∑ r, ∑ b, ∑ d, t * (f r a * f r b * e d * nabla D.g D.gInv D.Ω x a b d) :=
                Finset.sum_congr rfl fun a _ => by
                  calc ∑ b, ∑ d, ∑ r, f r a * f r b * (t * e d) * nabla D.g D.gInv D.Ω x a b d
                      = ∑ b, ∑ r, ∑ d, t * (f r a * f r b * e d * nabla D.g D.gInv D.Ω x a b d) :=
                        Finset.sum_congr rfl fun b _ => by
                          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ =>
                            Finset.sum_congr rfl fun d _ => by ring
                    _ = _ := Finset.sum_comm
            _ = _ := Finset.sum_comm
  rw [hrel, hTe, mul_zero]

/-! #### Curvature symmetries, Ricci-flatness, and Weitzenböck / Lichnerowicz kernel -/

private lemma HKData.curv_skew34 (x : V) (a b c d : Idx) :
    curvature D.g D.gInv x a b c d = -curvature D.g D.gInv x a b d c := by
  simp only [curvature, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro e _
  have : ∑ f, (christoffel D.g D.gInv x e c f * christoffel D.g D.gInv x f d b -
      christoffel D.g D.gInv x e d f * christoffel D.g D.gInv x f c b) =
      -∑ f, (christoffel D.g D.gInv x e d f * christoffel D.g D.gInv x f c b -
        christoffel D.g D.gInv x e c f * christoffel D.g D.gInv x f d b) := by
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro f _; ring
  rw [this]; ring

private lemma HKData.curv_bianchi1 {x : V} (hx : x ∈ U) (a b c d : Idx) :
    curvature D.g D.gInv x a b c d + curvature D.g D.gInv x a c d b +
      curvature D.g D.gInv x a d b c = 0 := by
  have _ := hx
  simp only [curvature, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero; intro e _
  have hs : ∀ p q i, coordinateDerivative (fun y => christoffel D.g D.gInv y e p q) x i =
      coordinateDerivative (fun y => christoffel D.g D.gInv y e q p) x i := fun p q i =>
    cderiv_congr ((D.isOpen.eventually_mem hx).mono fun y hy => D.christoffel_symm hy e p q) i
  have hq : (∑ f, (christoffel D.g D.gInv x e c f * christoffel D.g D.gInv x f d b -
        christoffel D.g D.gInv x e d f * christoffel D.g D.gInv x f c b)) +
      (∑ f, (christoffel D.g D.gInv x e d f * christoffel D.g D.gInv x f b c -
        christoffel D.g D.gInv x e b f * christoffel D.g D.gInv x f d c)) +
      (∑ f, (christoffel D.g D.gInv x e b f * christoffel D.g D.gInv x f c d -
        christoffel D.g D.gInv x e c f * christoffel D.g D.gInv x f b d)) = 0 := by
    simp only [← Finset.sum_add_distrib]; apply Finset.sum_eq_zero; intro f _
    rw [D.christoffel_symm hx f d b, D.christoffel_symm hx f c b, D.christoffel_symm hx f d c]; ring
  have hd : (coordinateDerivative (fun y => christoffel D.g D.gInv y e d b) x c -
        coordinateDerivative (fun y => christoffel D.g D.gInv y e c b) x d) +
      (coordinateDerivative (fun y => christoffel D.g D.gInv y e b c) x d -
        coordinateDerivative (fun y => christoffel D.g D.gInv y e d c) x b) +
      (coordinateDerivative (fun y => christoffel D.g D.gInv y e c d) x b -
        coordinateDerivative (fun y => christoffel D.g D.gInv y e b d) x c) = 0 := by
    rw [hs d b c, hs c b d, hs d c b]; ring
  have htot : (coordinateDerivative (fun y => christoffel D.g D.gInv y e d b) x c -
      coordinateDerivative (fun y => christoffel D.g D.gInv y e c b) x d +
      ∑ f, (christoffel D.g D.gInv x e c f * christoffel D.g D.gInv x f d b -
        christoffel D.g D.gInv x e d f * christoffel D.g D.gInv x f c b)) +
      (coordinateDerivative (fun y => christoffel D.g D.gInv y e b c) x d -
      coordinateDerivative (fun y => christoffel D.g D.gInv y e d c) x b +
      ∑ f, (christoffel D.g D.gInv x e d f * christoffel D.g D.gInv x f b c -
        christoffel D.g D.gInv x e b f * christoffel D.g D.gInv x f d c)) +
      (coordinateDerivative (fun y => christoffel D.g D.gInv y e c d) x b -
      coordinateDerivative (fun y => christoffel D.g D.gInv y e b d) x c +
      ∑ f, (christoffel D.g D.gInv x e b f * christoffel D.g D.gInv x f c d -
        christoffel D.g D.gInv x e c f * christoffel D.g D.gInv x f b d)) = 0 := by linarith
  have hh := congrArg (D.g x a e * ·) htot
  simp only [mul_zero, mul_add] at hh; linarith

private lemma HKData.curv_symm {x : V} (hx : x ∈ U) (a b c d : Idx) :
    curvature D.g D.gInv x a b c d = curvature D.g D.gInv x c d a b := by
  let Γ := christoffel D.g D.gInv
  let d2 (p q j i : Idx) : ℝ :=
    coordinateDerivative (fun y => coordinateDerivative (fun z => D.g z p q) y j) x i
  have hform : ∀ A B C E, curvature D.g D.gInv x A B C E =
      (1 / 2) * (d2 A E B C - d2 E B A C - d2 A C B E + d2 C B A E) -
      ∑ e, ∑ f, D.g x e f * (Γ x e E B * Γ x f C A - Γ x e C B * Γ x f E A) := by
    intro A B C E
    have hlow : ∀ p q i, ∑ e, D.g x A e * coordinateDerivative (fun y => Γ y e p q) x i =
        (1 / 2) * (d2 A q p i + d2 A p q i - d2 p q A i) -
        ∑ e, ∑ f, (Γ x f i A * D.g x f e * Γ x e p q + Γ x f i e * D.g x A f * Γ x e p q) := by
      intro p q i
      have hd : coordinateDerivative (fun y => ∑ e, D.g y A e * Γ y e p q) x i =
          coordinateDerivative (fun y => (1 / 2) *
            (coordinateDerivative (fun z => D.g z A q) y p +
              coordinateDerivative (fun z => D.g z A p) y q -
              coordinateDerivative (fun z => D.g z p q) y A)) x i :=
        cderiv_congr ((D.isOpen.eventually_mem hx).mono fun y hy => D.lower_christoffel hy A p q) i
      rw [cderiv_sum_mul (f₁ := fun e y => D.g y A e) (f₂ := fun e y => Γ y e p q) i
        (fun e => diffAt_of_smooth D.isOpen (D.smooth_g A e) hx)
        (fun e => diffAt_of_smooth D.isOpen (D.christoffel_smooth e p q) hx)] at hd
      have hmc : ∀ e, coordinateDerivative (fun y => D.g y A e) x i = _ := D.metric_compat hx i A
      simp only [hmc, Finset.sum_mul, add_mul, Finset.sum_add_distrib] at hd
      have hd2 : ∀ u v j,
          DifferentiableAt ℝ (fun y => coordinateDerivative (fun z => D.g z u v) y j) x :=
        fun u v j => diffAt_of_smooth D.isOpen (cderiv_smooth D.isOpen (D.smooth_g u v) j) hx
      rw [cderiv_const_mul (f := fun y =>
          coordinateDerivative (fun z => D.g z A q) y p +
            coordinateDerivative (fun z => D.g z A p) y q -
            coordinateDerivative (fun z => D.g z p q) y A) (1 / 2) i
          (((hd2 A q p).add (hd2 A p q)).sub (hd2 p q A)),
        cderiv_sub (f₁ := fun y => coordinateDerivative (fun z => D.g z A q) y p +
            coordinateDerivative (fun z => D.g z A p) y q)
          (f₂ := fun y => coordinateDerivative (fun z => D.g z p q) y A) i
          ((hd2 A q p).add (hd2 A p q)) (hd2 p q A),
        cderiv_add (f₁ := fun y => coordinateDerivative (fun z => D.g z A q) y p)
          (f₂ := fun y => coordinateDerivative (fun z => D.g z A p) y q) i
          (hd2 A q p) (hd2 A p q)] at hd
      simp only [d2, Finset.sum_add_distrib] at hd ⊢; linarith
    have h1 := hlow E B C
    have h2 := hlow C B E
    have hcm : d2 A B E C = d2 A B C E := cderiv_comm D.isOpen (D.smooth_g A B) hx C E
    have hq1 : ∀ i p, ∑ e, ∑ f, Γ x f i e * D.g x A f * Γ x e p B =
        ∑ e, ∑ f, D.g x A e * (Γ x e i f * Γ x f p B) := by
      intro i p; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro f _; apply Finset.sum_congr rfl; intro e _; ring
    have hq2 : ∀ i p, ∑ e, ∑ f, Γ x f i A * D.g x f e * Γ x e p B =
        ∑ e, ∑ f, D.g x e f * (Γ x e p B * Γ x f i A) := by
      intro i p; apply Finset.sum_congr rfl; intro e _; apply Finset.sum_congr rfl; intro f _
      rw [D.g_symm hx f e]; ring
    simp only [curvature, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.sum_sub_distrib]
    simp only [Finset.sum_add_distrib] at h1 h2
    rw [hq1 C E, hq2 C E] at h1; rw [hq1 E C, hq2 E C] at h2
    dsimp only [Γ] at h1 h2 ⊢; rw [h1, h2, hcm]; ring
  have d2_sym : ∀ p q j i, d2 p q j i = d2 q p j i := fun p q j i => by
    simp only [d2]; refine cderiv_congr ((D.isOpen.eventually_mem hx).mono fun y hy => ?_) i
    exact cderiv_congr ((D.isOpen.eventually_mem hy).mono fun z hz => D.g_symm hz p q) j
  have d2_cm : ∀ p q j i, d2 p q j i = d2 p q i j := fun p q j i =>
    cderiv_comm D.isOpen (D.smooth_g p q) hx i j
  rw [hform a b c d, hform c d a b]
  have hL : d2 a d b c - d2 d b a c - d2 a c b d + d2 c b a d =
      d2 c b d a - d2 b d c a - d2 c a d b + d2 a d c b := by
    rw [d2_cm a d b c, d2_sym d b a c, d2_cm b d a c, d2_sym a c b d, d2_cm c a b d,
      d2_cm c b a d]; ring
  have hQ : ∑ e, ∑ f, D.g x e f * (Γ x e d b * Γ x f c a - Γ x e c b * Γ x f d a) =
      ∑ e, ∑ f, D.g x e f * (Γ x e b d * Γ x f a c - Γ x e a d * Γ x f b c) := by
    have p1 : ∑ e, ∑ f, D.g x e f * (Γ x e d b * Γ x f c a) =
        ∑ e, ∑ f, D.g x e f * (Γ x e b d * Γ x f a c) := by
      apply Finset.sum_congr rfl; intro e _; apply Finset.sum_congr rfl; intro f _
      simp only [Γ, D.christoffel_symm hx e d b, D.christoffel_symm hx f c a]
    have p2 : ∑ e, ∑ f, D.g x e f * (Γ x e c b * Γ x f d a) =
        ∑ e, ∑ f, D.g x e f * (Γ x e a d * Γ x f b c) := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e _
      apply Finset.sum_congr rfl; intro f _
      rw [D.g_symm hx f e]; simp only [Γ, D.christoffel_symm hx f c b, D.christoffel_symm hx e d a]
      ring
    simp_rw [mul_sub, Finset.sum_sub_distrib]; rw [p1, p2]
  rw [hL, hQ]

/-- `[∇_c, ∇_d] (J k) = 0`: curvature commutes with `J 0, J 1, J 2`. -/
private lemma HKData.curv_J_comm {x : V} (hx : x ∈ U) (k : Fin 3) (a b c d : Idx) :
    ∑ u, curvature D.g D.gInv x a u c d * D.J k x u b =
      -∑ u, D.J k x u a * curvature D.g D.gInv x u b c d := by
  let Γ := christoffel D.g D.gInv
  have hdJ : ∀ y ∈ U, ∀ i p q, coordinateDerivative (fun z => D.J k z p q) y i =
      -∑ u, (Γ y p i u * D.J k y u q - D.J k y p u * Γ y u i q) := fun y hy i p q => by
    have : D.dJ k y i p q = 0 := by rw [D.parallel_J hy k i, Matrix.zero_apply]
    simp only [HKData.dJ, Matrix.of_apply] at this; linarith
  have hcomm_p : ∀ p, coordinateDerivative
      (fun y => -∑ u, (Γ y p d u * D.J k y u b - D.J k y p u * Γ y u d b)) x c =
      coordinateDerivative
      (fun y => -∑ u, (Γ y p c u * D.J k y u b - D.J k y p u * Γ y u c b)) x d := fun p => by
    rw [← cderiv_congr ((D.isOpen.eventually_mem hx).mono fun y hy => hdJ y hy d p b) c,
      ← cderiv_congr ((D.isOpen.eventually_mem hx).mono fun y hy => hdJ y hy c p b) d]
    exact cderiv_comm D.isOpen (D.smooth_J k p b) hx c d
  have hR : ∀ p, ∑ u, (coordinateDerivative (fun y => Γ y p d u) x c -
      coordinateDerivative (fun y => Γ y p c u) x d +
      ∑ f, (Γ x p c f * Γ x f d u - Γ x p d f * Γ x f c u)) * D.J k x u b =
      ∑ u, D.J k x p u * (coordinateDerivative (fun y => Γ y u d b) x c -
        coordinateDerivative (fun y => Γ y u c b) x d +
        ∑ f, (Γ x u c f * Γ x f d b - Γ x u d f * Γ x f c b)) := by
    intro p
    have hc := hcomm_p p
    have hdΓ : ∀ q i r, DifferentiableAt ℝ (fun y => Γ y q i r) x :=
      fun q i r => diffAt_of_smooth D.isOpen (D.christoffel_smooth q i r) hx
    have hdJk : ∀ q r, DifferentiableAt ℝ (fun y => D.J k y q r) x :=
      fun q r => diffAt_of_smooth D.isOpen (D.smooth_J k q r) hx
    have hexp : ∀ i j, coordinateDerivative
        (fun y => -∑ u, (Γ y p j u * D.J k y u b - D.J k y p u * Γ y u j b)) x i =
        -∑ u, ((coordinateDerivative (fun y => Γ y p j u) x i * D.J k x u b +
          Γ x p j u * (-∑ f, (Γ x u i f * D.J k x f b - D.J k x u f * Γ x f i b))) -
          ((-∑ f, (Γ x p i f * D.J k x f u - D.J k x p f * Γ x f i u)) * Γ x u j b +
          D.J k x p u * coordinateDerivative (fun y => Γ y u j b) x i)) := by
      intro i j
      rw [cderiv_neg]; congr 1
      have hss : (fun y : V => ∑ u, (Γ y p j u * D.J k y u b - D.J k y p u * Γ y u j b)) =
          fun y : V => (∑ u, Γ y p j u * D.J k y u b) - ∑ u, D.J k y p u * Γ y u j b := by
        ext y; exact Finset.sum_sub_distrib (f := fun u => Γ y p j u * D.J k y u b)
          (g := fun u => D.J k y p u * Γ y u j b)
      rw [hss, cderiv_sub i (f₁ := fun y => ∑ u, Γ y p j u * D.J k y u b)
          (f₂ := fun y => ∑ u, D.J k y p u * Γ y u j b) (DifferentiableAt.fun_sum fun u _ => (hdΓ p j u).mul (hdJk u b))
          (DifferentiableAt.fun_sum fun u _ => (hdJk p u).mul (hdΓ u j b)),
        cderiv_sum_mul (f₁ := fun u y => Γ y p j u) (f₂ := fun u y => D.J k y u b) i
          (fun u => hdΓ p j u) (fun u => hdJk u b),
        cderiv_sum_mul (f₁ := fun u y => D.J k y p u) (f₂ := fun u y => Γ y u j b) i
          (fun u => hdJk p u) (fun u => hdΓ u j b), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => by rw [hdJ x hx i u b, hdJ x hx i p u]
    rw [hexp c d, hexp d c] at hc
    have hswap1 : ∀ i j, ∑ u, ∑ f, Γ x p j u * (Γ x u i f * D.J k x f b) =
        ∑ u, ∑ f, Γ x p j f * Γ x f i u * D.J k x u b := fun i j => by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro f _; ring
    have hswap2 : ∀ i j, ∑ u, ∑ f, D.J k x p f * Γ x f i u * Γ x u j b =
        ∑ u, ∑ f, D.J k x p u * (Γ x u i f * Γ x f j b) := fun i j => by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro f _; ring
    have hswap3 : ∀ i j, ∑ u, ∑ f, Γ x p j u * (D.J k x u f * Γ x f i b) =
        ∑ u, ∑ f, Γ x p j f * D.J k x f u * Γ x u i b := fun i j => by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro f _; ring
    simp only [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul, mul_sub, sub_mul,
      add_mul, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      at hc ⊢
    rw [hswap1 c d, hswap1 d c, hswap2 c d, hswap2 d c, hswap3 c d, hswap3 d c] at hc
    have hsw : ∀ i j, ∑ u, ∑ f, Γ x p i f * D.J k x f u * Γ x u j b =
        ∑ f, ∑ u, Γ x p i f * D.J k x f u * Γ x u j b := fun _ _ => Finset.sum_comm
    rw [hsw c d, hsw d c] at hc
    linarith
  calc ∑ u, curvature D.g D.gInv x a u c d * D.J k x u b
      = ∑ p, D.g x a p * ∑ u, (coordinateDerivative (fun y => Γ y p d u) x c -
          coordinateDerivative (fun y => Γ y p c u) x d +
          ∑ f, (Γ x p c f * Γ x f d u - Γ x p d f * Γ x f c u)) * D.J k x u b := by
        simp only [curvature, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro u _; ring
    _ = ∑ u, (D.g x * D.J k x) a u * (coordinateDerivative (fun y => Γ y u d b) x c -
          coordinateDerivative (fun y => Γ y u c b) x d +
          ∑ f, (Γ x u c f * Γ x f d b - Γ x u d f * Γ x f c b)) := by
        simp_rw [hR, Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro p _; ring
    _ = -∑ u, D.J k x u a * curvature D.g D.gInv x u b c d := by
        have hk : ∀ u, (D.g x * D.J k x) a u = -∑ p, D.J k x p a * D.g x p u := fun u => by
          have h1 : D.g x * D.J k x = -((D.J k x)ᵀ * D.g x) := by rw [D.J_skew hx k, neg_neg]
          rw [h1]; simp [Matrix.mul_apply]
        simp only [hk, curvature, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
        simp only [Finset.mul_sum]
        congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
        exact Finset.sum_congr rfl fun u _ => by ring

/-- Hyperkähler 4-manifolds are Ricci-flat. -/
private lemma HKData.ricci_zero {x : V} (hx : x ∈ U) (f c : Idx) :
    ∑ a, ∑ b, D.gInv x a b * curvature D.g D.gInv x f a b c = 0 := by
  let v : V := Pi.single f 1
  have hv : v ≠ 0 := by intro h; have := congrFun h f; simp [v] at this
  obtain ⟨t, e, _, hve, he⟩ := exists_unit_scale (D.pos_g x hx) hv
  obtain ⟨_, hinv⟩ := quat_onb (D.symm_g x hx) (D.mul_inv x hx)
    (D.quat_sq x hx 0) (D.quat_sq x hx 1) (D.quat_sq x hx 2) (D.quat_mul x hx)
    (D.J_skew hx 0) (D.J_skew hx 1) (D.J_skew hx 2) he
  let fr : Fin 4 → V := ![e, D.J 0 x *ᵥ e, D.J 1 x *ᵥ e, D.J 2 x *ᵥ e]
  let T (u w z : V) : ℝ := ∑ p, ∑ q, ∑ r, u p * w q * z r * curvature D.g D.gInv x c p q r
  have hpair : ∀ u : V,
      let Ru : Mat := Matrix.of fun q r => ∑ p, u p * curvature D.g D.gInv x c p q r
      (∀ w z, dotProduct w (Ru *ᵥ z) = T u w z) ∧
      (∀ k, Ru * D.J k x = -((D.J k x)ᵀ * Ru)) := by
    intro u Ru; refine ⟨fun w z => ?_, fun k => ?_⟩
    · simp only [Ru, T, dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
      calc ∑ q, ∑ r, ∑ p, w q * (u p * curvature D.g D.gInv x c p q r * z r)
          = ∑ q, ∑ p, ∑ r, u p * w q * z r * curvature D.g D.gInv x c p q r :=
            Finset.sum_congr rfl fun q _ => by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ =>
                Finset.sum_congr rfl fun r _ => by ring
        _ = _ := Finset.sum_comm
    · ext q r
      simp only [Ru, Matrix.mul_apply, Matrix.of_apply, Matrix.neg_apply, Matrix.transpose_apply,
        Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      have hc : ∑ j, curvature D.g D.gInv x q j c p * D.J k x j r =
          -∑ j, D.J k x j q * curvature D.g D.gInv x j r c p := D.curv_J_comm hx k q r c p
      simp_rw [D.curv_symm hx _ _ c p] at hc
      have h1 : ∑ j, u p * curvature D.g D.gInv x c p q j * D.J k x j r =
          u p * ∑ j, curvature D.g D.gInv x c p q j * D.J k x j r := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      have h2 : ∑ j, -(D.J k x j q * (u p * curvature D.g D.gInv x c p j r)) =
          u p * -∑ j, D.J k x j q * curvature D.g D.gInv x c p j r := by
        simp only [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h1, h2, hc]
  have hTe : ∑ r : Fin 4, T (fr r) (fr r) (fr 0) = 0 := by
    have hr0 : T (fr 0) (fr 0) (fr 0) = 0 := by
      have : T (fr 0) (fr 0) (fr 0) = -T (fr 0) (fr 0) (fr 0) := by
        simp only [T, ← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro p _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro q _
        apply Finset.sum_congr rfl; intro r _; rw [D.curv_skew34 x c p r q]; ring
      linarith
    have hr1 : T (fr 1) (fr 1) (fr 0) = T (fr 1) (fr 2) (fr 3) := by
      obtain ⟨hA, hB⟩ := hpair (fr 1); rw [← hA, ← hA]
      exact (asd_frame (D.quat_sq x hx 0) (D.quat_sq x hx 1) (D.quat_sq x hx 2)
        (D.quat_mul x hx) (hB 0) (hB 1) (hB 2) e).1
    have hr2 : T (fr 2) (fr 2) (fr 0) = T (fr 2) (fr 3) (fr 1) := by
      obtain ⟨hA, hB⟩ := hpair (fr 2); rw [← hA, ← hA]
      exact (asd_frame (D.quat_sq x hx 0) (D.quat_sq x hx 1) (D.quat_sq x hx 2)
        (D.quat_mul x hx) (hB 0) (hB 1) (hB 2) e).2.1
    have hr3 : T (fr 3) (fr 3) (fr 0) = T (fr 3) (fr 1) (fr 2) := by
      obtain ⟨hA, hB⟩ := hpair (fr 3); rw [← hA, ← hA]
      exact (asd_frame (D.quat_sq x hx 0) (D.quat_sq x hx 1) (D.quat_sq x hx 2)
        (D.quat_mul x hx) (hB 0) (hB 1) (hB 2) e).2.2
    rw [Fin.sum_univ_four, hr0, hr1, hr2, hr3, zero_add]
    calc T (fr 1) (fr 2) (fr 3) + T (fr 2) (fr 3) (fr 1) + T (fr 3) (fr 1) (fr 2)
        = ∑ p, ∑ q, ∑ r, fr 1 p * fr 2 q * fr 3 r *
          (curvature D.g D.gInv x c p q r + curvature D.g D.gInv x c q r p +
            curvature D.g D.gInv x c r p q) := by
          simp only [T, mul_add, Finset.sum_add_distrib]; congr 1
          · congr 1
            calc ∑ q, ∑ r, ∑ p, fr 2 q * fr 3 r * fr 1 p * curvature D.g D.gInv x c q r p
                = ∑ q, ∑ p, ∑ r, fr 1 p * fr 2 q * fr 3 r * curvature D.g D.gInv x c q r p := by
                  apply Finset.sum_congr rfl; intro q _; rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl; intro p _
                  apply Finset.sum_congr rfl; intro r _; ring
              _ = ∑ p, ∑ q, ∑ r, fr 1 p * fr 2 q * fr 3 r * curvature D.g D.gInv x c q r p :=
                  Finset.sum_comm
          · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p _
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro q _
            apply Finset.sum_congr rfl; intro r _; ring
      _ = 0 := by simp_rw [D.curv_bianchi1 hx, mul_zero, Finset.sum_const_zero]
  have hrel : ∑ a, ∑ b, D.gInv x a b * curvature D.g D.gInv x f a b c =
      t * ∑ r : Fin 4, T (fr r) (fr r) (fr 0) := by
    have hrew : ∀ a b, curvature D.g D.gInv x f a b c = curvature D.g D.gInv x c b a f :=
      fun a b => by
        rw [D.curv_skew34 x f a b c, D.curv_symm hx f a c b, D.curv_skew34 x c b f a, neg_neg]
    calc ∑ a, ∑ b, D.gInv x a b * curvature D.g D.gInv x f a b c
        = ∑ r : Fin 4, ∑ b, ∑ a, ∑ d, t * (fr r b * fr r a * e d * curvature D.g D.gInv x c b a d) := by
          calc _ = ∑ a, ∑ b, ∑ d, ∑ r : Fin 4,
                fr r a * fr r b * (t * e d) * curvature D.g D.gInv x c b a d := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                have hvsum : ∀ z : Idx → ℝ, z f = ∑ d, v d * z d := fun z => by
                  simp [v, Pi.single_apply]
                rw [hrew, hinv, hvsum fun d => (∑ r : Fin 4, fr r a * fr r b) *
                  curvature D.g D.gInv x c b a d]
                refine Finset.sum_congr rfl fun d _ => ?_
                rw [hve]; simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun r _ => by ring
            _ = ∑ a, ∑ r : Fin 4, ∑ b, ∑ d,
                t * (fr r b * fr r a * e d * curvature D.g D.gInv x c b a d) :=
                Finset.sum_congr rfl fun a _ => by
                  calc ∑ b, ∑ d, ∑ r : Fin 4,
                        fr r a * fr r b * (t * e d) * curvature D.g D.gInv x c b a d
                      = ∑ b, ∑ r : Fin 4, ∑ d,
                        t * (fr r b * fr r a * e d * curvature D.g D.gInv x c b a d) :=
                        Finset.sum_congr rfl fun b _ => by
                          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ =>
                            Finset.sum_congr rfl fun d _ => by ring
                    _ = _ := Finset.sum_comm
            _ = _ := by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = t * ∑ r : Fin 4, T (fr r) (fr r) (fr 0) := by
          simp only [T, fr, Matrix.cons_val_zero, Finset.mul_sum]
  rw [hrel, hTe, mul_zero]

/-- Ricci identity for `(∇_a ∇_b - ∇_b ∇_a) Ω`. -/
private lemma HKData.ricci_id_Ω {x : V} (hx : x ∈ U) (a b c d : Idx) :
    nabla₂ D.g D.gInv D.Ω x a b c d - nabla₂ D.g D.gInv D.Ω x b a c d =
      -∑ e, ∑ f, D.gInv x e f *
        (curvature D.g D.gInv x f c a b * D.Ω x e d +
          curvature D.g D.gInv x f d a b * D.Ω x c e) := by
  let Γ := christoffel D.g D.gInv
  have hdΓ : ∀ p q r, DifferentiableAt ℝ (fun y => Γ y p q r) x :=
    fun p q r => diffAt_of_smooth D.isOpen (D.christoffel_smooth p q r) hx
  have hdΩ : ∀ p q, DifferentiableAt ℝ (fun y => D.Ω y p q) x :=
    fun p q => diffAt_of_smooth D.isOpen (D.smooth_Ω p q) hx
  have hexp : ∀ i j, coordinateDerivative (fun y => nabla D.g D.gInv D.Ω y j c d) x i =
      coordinateDerivative (fun y => coordinateDerivative (fun z => D.Ω z c d) y j) x i -
      ∑ e, (coordinateDerivative (fun y => Γ y e j c) x i * D.Ω x e d +
        Γ x e j c * coordinateDerivative (fun y => D.Ω y e d) x i +
        (coordinateDerivative (fun y => Γ y e j d) x i * D.Ω x c e +
          Γ x e j d * coordinateDerivative (fun y => D.Ω y c e) x i)) := by
    intro i j
    have hd1 : DifferentiableAt ℝ (fun y => coordinateDerivative (fun z => D.Ω z c d) y j) x :=
      diffAt_of_smooth D.isOpen (cderiv_smooth D.isOpen (D.smooth_Ω c d) j) hx
    have hd2 : ∀ e, DifferentiableAt ℝ (fun y => Γ y e j c * D.Ω y e d + Γ y e j d * D.Ω y c e) x :=
      fun e => ((hdΓ e j c).mul (hdΩ e d)).add ((hdΓ e j d).mul (hdΩ c e))
    have hsa : (fun y => nabla D.g D.gInv D.Ω y j c d) =
        fun y => coordinateDerivative (fun z => D.Ω z c d) y j -
          ((∑ e, Γ y e j c * D.Ω y e d) + ∑ e, Γ y e j d * D.Ω y c e) := by
      ext y; simp only [nabla, Γ, Finset.sum_add_distrib]
    rw [cderiv_congr (Filter.Eventually.of_forall fun y => congrFun hsa y),
      cderiv_sub i (f₁ := fun y => coordinateDerivative (fun z => D.Ω z c d) y j)
        (f₂ := fun y => (∑ e, Γ y e j c * D.Ω y e d) + ∑ e, Γ y e j d * D.Ω y c e) hd1
        ((DifferentiableAt.fun_sum fun e _ => (hdΓ e j c).mul (hdΩ e d)).add
        (DifferentiableAt.fun_sum fun e _ => (hdΓ e j d).mul (hdΩ c e))),
      cderiv_add (f₁ := fun y => ∑ e, Γ y e j c * D.Ω y e d)
        (f₂ := fun y => ∑ e, Γ y e j d * D.Ω y c e) i
        (DifferentiableAt.fun_sum fun e _ => (hdΓ e j c).mul (hdΩ e d))
        (DifferentiableAt.fun_sum fun e _ => (hdΓ e j d).mul (hdΩ c e)),
      cderiv_sum_mul (f₁ := fun e y => Γ y e j c) (f₂ := fun e y => D.Ω y e d) i
        (fun e => hdΓ e j c) (fun e => hdΩ e d),
      cderiv_sum_mul (f₁ := fun e y => Γ y e j d) (f₂ := fun e y => D.Ω y c e) i
        (fun e => hdΓ e j d) (fun e => hdΩ c e), ← Finset.sum_add_distrib]
  have hcurv : ∀ e p, ∑ f, D.gInv x e f * curvature D.g D.gInv x f p a b =
      coordinateDerivative (fun y => Γ y e b p) x a -
      coordinateDerivative (fun y => Γ y e a p) x b +
      ∑ f, (Γ x e a f * Γ x f b p - Γ x e b f * Γ x f a p) := by
    intro e p
    simp only [curvature, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    have hgi_ap : ∀ u, ∑ f, D.gInv x e f * D.g x f u = if e = u then 1 else 0 := fun u => by
      change (D.gInv x * D.g x) e u = _; rw [D.inv_mul hx, Matrix.one_apply]
    simp only [← Finset.sum_mul, hgi_ap, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]; rfl
  have hcm := cderiv_comm D.isOpen (D.smooth_Ω c d) hx a b
  have hsym : ∑ e, christoffel D.g D.gInv x e a b * nabla D.g D.gInv D.Ω x e c d =
      ∑ e, christoffel D.g D.gInv x e b a * nabla D.g D.gInv D.Ω x e c d :=
    Finset.sum_congr rfl fun e _ => by rw [D.christoffel_symm hx e a b]
  simp only [nabla₂, hexp a b, hexp b a, hcm, Finset.sum_add_distrib, hsym]
  simp only [nabla, mul_sub, Finset.mul_sum, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have hc1 : ∀ p (F : Idx → ℝ), ∑ e, ∑ f, D.gInv x e f * (curvature D.g D.gInv x f p a b * F e) =
      ∑ e, (coordinateDerivative (fun y => Γ y e b p) x a -
        coordinateDerivative (fun y => Γ y e a p) x b +
        ∑ f, (Γ x e a f * Γ x f b p - Γ x e b f * Γ x f a p)) * F e := fun p F =>
    Finset.sum_congr rfl fun e _ => by rw [← hcurv e p, Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring
  rw [hc1 c (fun e => D.Ω x e d), hc1 d (fun e => D.Ω x c e)]
  simp only [add_mul, sub_mul, Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    neg_add_rev, neg_sub]
  have sw : ∀ i j p (F : Idx → ℝ), ∑ f, ∑ e, Γ x f i p * (Γ x e j f * F e) =
      ∑ e, ∑ f, Γ x e j f * Γ x f i p * F e := fun i j p F => by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e _
    apply Finset.sum_congr rfl; intro f _; ring
  have sw2 : ∑ f, ∑ e, Γ x f a c * (Γ x e b d * D.Ω x f e) =
      ∑ f, ∑ e, Γ x f b d * (Γ x e a c * D.Ω x e f) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun f _ =>
      Finset.sum_congr rfl fun e _ => by ring
  have sw3 : ∑ f, ∑ e, Γ x f a d * (Γ x e b c * D.Ω x e f) =
      ∑ f, ∑ e, Γ x f b c * (Γ x e a d * D.Ω x f e) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun f _ =>
      Finset.sum_congr rfl fun e _ => by ring
  rw [sw a b c (fun e => D.Ω x e d), sw b a c (fun e => D.Ω x e d),
    sw a b d (fun e => D.Ω x c e), sw b a d (fun e => D.Ω x c e), sw2, sw3]
  ring

private lemma quad_swap_zero (P : Idx → Idx → ℝ) (Q : Idx → Idx → Idx → ℝ)
    (hQ : ∀ f, ∑ a, ∑ b, Q f a b = 0) :
    ∑ a, ∑ b, ∑ e, ∑ f, P e f * Q f a b = 0 := by
  have h1 : ∑ a, ∑ b, ∑ e, ∑ f, P e f * Q f a b =
      ∑ e, ∑ f, P e f * ∑ a, ∑ b, Q f a b := by
    simp only [Finset.mul_sum]
    calc ∑ a, ∑ b, ∑ e, ∑ f, P e f * Q f a b
        = ∑ a, ∑ e, ∑ b, ∑ f, P e f * Q f a b := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ e, ∑ a, ∑ f, ∑ b, P e f * Q f a b := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ e, ∑ f, ∑ a, ∑ b, P e f * Q f a b := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [h1]; simp only [hQ, mul_zero, Finset.sum_const_zero]

private lemma quad_rearrange (R G O : Idx → Idx → ℝ) :
    ∑ a, ∑ b, ∑ e, ∑ f, R b f * (G b a * O a e * G e f) =
    ∑ b, ∑ f, R b f * ∑ e, (∑ a, G b a * O a e) * G e f := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
  calc ∑ a, ∑ e, ∑ f, R b f * (G b a * O a e * G e f)
      = ∑ a, ∑ f, ∑ e, R b f * (G b a * O a e * G e f) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ f, ∑ a, ∑ e, R b f * (G b a * O a e * G e f) := Finset.sum_comm
    _ = ∑ f, R b f * ∑ e, (∑ a, G b a * O a e) * G e f :=
        Finset.sum_congr rfl fun f _ => by
          rw [Finset.sum_comm]; simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]

private lemma HKData.weitzenbock_aux {x : V} (hx : x ∈ U) (c d : Idx)
    (hcyc : ∀ b a, nabla₂ D.g D.gInv D.Ω x b a c d + nabla₂ D.g D.gInv D.Ω x b c d a +
      nabla₂ D.g D.gInv D.Ω x b d a c = 0)
    (hdiv2 : ∀ i p, ∑ a, ∑ b, D.gInv x a b * nabla₂ D.g D.gInv D.Ω x i b a p = 0) :
    (∑ a, ∑ b, D.gInv x a b * nabla₂ D.g D.gInv D.Ω x a b c d) +
      2 * (∑ a, ∑ b, curvature D.g D.gInv x c a d b *
        (D.gInv x * D.Ω x * D.gInv x) a b) = 0 := by
  have hterm : ∀ i p, ∑ a, ∑ b, D.gInv x a b * nabla₂ D.g D.gInv D.Ω x b i a p =
      -∑ u, ∑ v, curvature D.g D.gInv x i u p v * (D.gInv x * D.Ω x * D.gInv x) u v := by
    intro i p
    have hsplit : ∑ a, ∑ b, D.gInv x a b * nabla₂ D.g D.gInv D.Ω x b i a p =
        ∑ a, ∑ b, D.gInv x a b *
          (nabla₂ D.g D.gInv D.Ω x b i a p - nabla₂ D.g D.gInv D.Ω x i b a p) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hdiv2 i p, sub_zero]
    rw [hsplit]
    simp_rw [D.ricci_id_Ω hx _ i _ p, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, mul_add,
      Finset.sum_add_distrib]
    have hric0 : ∀ f, ∑ a, ∑ b, D.gInv x a b * curvature D.g D.gInv x f a b i = 0 :=
      fun f => D.ricci_zero hx f i
    have hcv : ∀ b f, curvature D.g D.gInv x f p b i = curvature D.g D.gInv x i b p f :=
      fun b f => by
        rw [D.curv_skew34 x f p b i, D.curv_symm hx f p i b, D.curv_skew34 x i b f p, neg_neg]
    have hgs : ∀ a b, D.gInv x a b = D.gInv x b a := fun a b => D.gInv_symm hx a b
    simp only [Matrix.mul_apply]
    generalize curvature D.g D.gInv x = R at hric0 hcv ⊢
    generalize D.gInv x = G at hric0 hgs ⊢
    generalize D.Ω x = O
    have hric : ∑ a, ∑ b, ∑ e, ∑ f, G a b * (G e f * (R f a b i * O e p)) = 0 :=
      Eq.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring)
        (quad_swap_zero (fun e f => G e f * O e p) (fun f a b => G a b * R f a b i) hric0)
    rw [hric, zero_add]; congr 1
    exact Eq.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by
        rw [hcv b f, hgs a b]; ring)
      (quad_rearrange (fun b f => R i b p f) G O)
  have h0 : ∑ a, ∑ b, D.gInv x a b *
      (nabla₂ D.g D.gInv D.Ω x b a c d + nabla₂ D.g D.gInv D.Ω x b c d a +
        nabla₂ D.g D.gInv D.Ω x b d a c) = 0 := by
    simp_rw [hcyc, mul_zero, Finset.sum_const_zero]
  simp_rw [mul_add, Finset.sum_add_distrib] at h0
  have ht1 : ∑ a, ∑ b, D.gInv x a b * nabla₂ D.g D.gInv D.Ω x b a c d =
      ∑ a, ∑ b, D.gInv x a b * nabla₂ D.g D.gInv D.Ω x a b c d := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _; rw [D.gInv_symm hx b a]
  have ht2 : ∑ a, ∑ b, D.gInv x a b * nabla₂ D.g D.gInv D.Ω x b c d a =
      ∑ u, ∑ v, curvature D.g D.gInv x c u d v * (D.gInv x * D.Ω x * D.gInv x) u v := by
    have hsk2 : ∀ b a, nabla₂ D.g D.gInv D.Ω x b c d a = -nabla₂ D.g D.gInv D.Ω x b c a d := by
      intro b a; simp only [nabla₂]
      rw [cderiv_congr ((D.isOpen.eventually_mem hx).mono fun y hy =>
        D.nabla_skew hy (fun z hz p q => D.Ω_skew hz p q) c d a), cderiv_neg]
      have : ∑ e, (christoffel D.g D.gInv x e b c * nabla D.g D.gInv D.Ω x e d a +
          christoffel D.g D.gInv x e b d * nabla D.g D.gInv D.Ω x c e a +
          christoffel D.g D.gInv x e b a * nabla D.g D.gInv D.Ω x c d e) =
          -∑ e, (christoffel D.g D.gInv x e b c * nabla D.g D.gInv D.Ω x e a d +
            christoffel D.g D.gInv x e b a * nabla D.g D.gInv D.Ω x c e d +
            christoffel D.g D.gInv x e b d * nabla D.g D.gInv D.Ω x c a e) := by
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro e _
        rw [D.nabla_skew hx (fun z hz p q => D.Ω_skew hz p q) e d a,
          D.nabla_skew hx (fun z hz p q => D.Ω_skew hz p q) c e a,
          D.nabla_skew hx (fun z hz p q => D.Ω_skew hz p q) c d e]; ring
      linarith
    simp_rw [hsk2, mul_neg, Finset.sum_neg_distrib, hterm c d, neg_neg]
  have ht3 : ∑ a, ∑ b, D.gInv x a b * nabla₂ D.g D.gInv D.Ω x b d a c =
      ∑ u, ∑ v, curvature D.g D.gInv x c u d v * (D.gInv x * D.Ω x * D.gInv x) u v := by
    rw [hterm d c, neg_eq_iff_eq_neg]; symm
    rw [← Finset.sum_neg_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hskΩ : (D.gInv x * D.Ω x * D.gInv x) u v = -(D.gInv x * D.Ω x * D.gInv x) v u := by
      have : (D.gInv x * D.Ω x * D.gInv x)ᵀ = -(D.gInv x * D.Ω x * D.gInv x) := by
        simp [transpose_mul, D.symm_gInv hx, D.skew_Ω x hx, Matrix.mul_assoc]
      simpa using congrFun (congrFun this v) u
    rw [D.curv_symm hx c u d v, hskΩ]; ring
  rw [ht1, ht2, ht3] at h0; linarith

/-- Weitzenböck identity for a closed ASD 2-form on a hyperkähler 4-manifold. -/
private lemma HKData.weitzenbock_Ω {x : V} (hx : x ∈ U) (c d : Idx) :
    (∑ a, ∑ b, D.gInv x a b * nabla₂ D.g D.gInv D.Ω x a b c d) +
      2 * (∑ a, ∑ b, curvature D.g D.gInv x c a d b *
        (D.gInv x * D.Ω x * D.gInv x) a b) = 0 := by
  have hd_nb : ∀ j p q, DifferentiableAt ℝ (fun y => nabla D.g D.gInv D.Ω y j p q) x := by
    intro j p q
    refine (diffAt_of_smooth D.isOpen (cderiv_smooth D.isOpen (D.smooth_Ω p q) j) hx).sub
      (DifferentiableAt.fun_sum fun e _ =>
        ((diffAt_of_smooth D.isOpen (D.christoffel_smooth e j p) hx).mul
          (diffAt_of_smooth D.isOpen (D.smooth_Ω e q) hx)).add
        ((diffAt_of_smooth D.isOpen (D.christoffel_smooth e j q) hx).mul
          (diffAt_of_smooth D.isOpen (D.smooth_Ω p e) hx)))
  -- Covariant derivative of cyclic identity `∇_a Ω_{cd} + ∇_c Ω_{da} + ∇_d Ω_{ac} = 0`
  have hcyc : ∀ b a, nabla₂ D.g D.gInv D.Ω x b a c d + nabla₂ D.g D.gInv D.Ω x b c d a +
      nabla₂ D.g D.gInv D.Ω x b d a c = 0 := by
    intro b a
    have hd0 : coordinateDerivative (fun y => nabla D.g D.gInv D.Ω y a c d +
        nabla D.g D.gInv D.Ω y c d a + nabla D.g D.gInv D.Ω y d a c) x b = 0 := by
      exact (cderiv_congr ((D.isOpen.eventually_mem hx).mono fun y hy =>
        D.nabla_closed hy (D.Ω_skew hy) (D.closed_Ω y hy) a c d) b).trans (cderiv_const 0 x b)
    rw [cderiv_add b (f₁ := fun y => nabla D.g D.gInv D.Ω y a c d + nabla D.g D.gInv D.Ω y c d a)
        (f₂ := fun y => nabla D.g D.gInv D.Ω y d a c) ((hd_nb a c d).add (hd_nb c d a))
        (hd_nb d a c),
      cderiv_add b (f₁ := fun y => nabla D.g D.gInv D.Ω y a c d)
        (f₂ := fun y => nabla D.g D.gInv D.Ω y c d a) (hd_nb a c d) (hd_nb c d a)] at hd0
    have he : ∀ e, (nabla D.g D.gInv D.Ω x e c d + nabla D.g D.gInv D.Ω x c d e +
        nabla D.g D.gInv D.Ω x d e c) = 0 ∧
      (nabla D.g D.gInv D.Ω x a e d + nabla D.g D.gInv D.Ω x e d a +
        nabla D.g D.gInv D.Ω x d a e) = 0 ∧
      (nabla D.g D.gInv D.Ω x a c e + nabla D.g D.gInv D.Ω x c e a +
        nabla D.g D.gInv D.Ω x e a c) = 0 := fun e =>
      ⟨D.nabla_closed hx (D.Ω_skew hx) (D.closed_Ω x hx) e c d,
       D.nabla_closed hx (D.Ω_skew hx) (D.closed_Ω x hx) a e d,
       D.nabla_closed hx (D.Ω_skew hx) (D.closed_Ω x hx) a c e⟩
    simp only [nabla₂]
    have hsum : (∑ e, (christoffel D.g D.gInv x e b a * nabla D.g D.gInv D.Ω x e c d +
          christoffel D.g D.gInv x e b c * nabla D.g D.gInv D.Ω x a e d +
          christoffel D.g D.gInv x e b d * nabla D.g D.gInv D.Ω x a c e)) +
        (∑ e, (christoffel D.g D.gInv x e b c * nabla D.g D.gInv D.Ω x e d a +
          christoffel D.g D.gInv x e b d * nabla D.g D.gInv D.Ω x c e a +
          christoffel D.g D.gInv x e b a * nabla D.g D.gInv D.Ω x c d e)) +
        (∑ e, (christoffel D.g D.gInv x e b d * nabla D.g D.gInv D.Ω x e a c +
          christoffel D.g D.gInv x e b a * nabla D.g D.gInv D.Ω x d e c +
          christoffel D.g D.gInv x e b c * nabla D.g D.gInv D.Ω x d a e)) = 0 := by
      simp only [← Finset.sum_add_distrib]; apply Finset.sum_eq_zero; intro e _
      obtain ⟨h1, h2, h3⟩ := he e
      calc _ = christoffel D.g D.gInv x e b a * (nabla D.g D.gInv D.Ω x e c d +
              nabla D.g D.gInv D.Ω x c d e + nabla D.g D.gInv D.Ω x d e c) +
            christoffel D.g D.gInv x e b c * (nabla D.g D.gInv D.Ω x a e d +
              nabla D.g D.gInv D.Ω x e d a + nabla D.g D.gInv D.Ω x d a e) +
            christoffel D.g D.gInv x e b d * (nabla D.g D.gInv D.Ω x a c e +
              nabla D.g D.gInv D.Ω x c e a + nabla D.g D.gInv D.Ω x e a c) := by ring
        _ = 0 := by rw [h1, h2, h3]; ring
    linarith
  -- Covariant derivative of `div Ω = 0` gives `∑ a b, gInv a b * nabla₂ i b a p = 0`
  have hdiv2 : ∀ i p, ∑ a, ∑ b, D.gInv x a b * nabla₂ D.g D.gInv D.Ω x i b a p = 0 := by
    intro i p
    have hd0 : coordinateDerivative
        (fun y => ∑ a, ∑ b, D.gInv y a b * nabla D.g D.gInv D.Ω y b a p) x i = 0 := by
      have hev : (fun y => ∑ a, ∑ b, D.gInv y a b * nabla D.g D.gInv D.Ω y b a p) =ᶠ[nhds x]
          fun _ => (0 : ℝ) := (D.isOpen.eventually_mem hx).mono fun y hy => by
        dsimp only; rw [← D.div_Ω hy p, Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [D.gInv_symm hy b a]
      rw [cderiv_congr hev, cderiv_const]
    have hdg : ∀ a b, DifferentiableAt ℝ (fun y => D.gInv y a b) x :=
      fun a b => diffAt_of_smooth D.isOpen (D.smooth_gInv a b) hx
    have hinner : ∀ a, coordinateDerivative
        (fun y => ∑ b, D.gInv y a b * nabla D.g D.gInv D.Ω y b a p) x i =
        ∑ b, (coordinateDerivative (fun y => D.gInv y a b) x i * nabla D.g D.gInv D.Ω x b a p +
          D.gInv x a b * coordinateDerivative (fun y => nabla D.g D.gInv D.Ω y b a p) x i) :=
      fun a => cderiv_sum_mul i (fun b => hdg a b) (fun b => hd_nb b a p)
    rw [cderiv_sum Finset.univ i (f := fun a y => ∑ b, D.gInv y a b * nabla D.g D.gInv D.Ω y b a p)
      fun a _ => DifferentiableAt.fun_sum fun b _ => (hdg a b).mul (hd_nb b a p)] at hd0
    have hci : ∀ a b, coordinateDerivative (fun y => D.gInv y a b) x i = _ :=
      fun a b => D.cderiv_gInv hx a b i
    simp only [hinner, hci] at hd0
    simp only [nabla₂, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_add,
      Finset.sum_add_distrib]
    simp only [neg_mul, Finset.sum_mul, add_mul, Finset.sum_add_distrib,
      Finset.sum_neg_distrib] at hd0
    have c1 : ∑ a, ∑ b, ∑ e, christoffel D.g D.gInv x a i e * D.gInv x e b *
        nabla D.g D.gInv D.Ω x b a p =
        ∑ a, ∑ b, ∑ e, D.gInv x a b *
          (christoffel D.g D.gInv x e i a * nabla D.g D.gInv D.Ω x b e p) := by
      calc _ = ∑ a, ∑ e, ∑ b, D.gInv x e b *
            (christoffel D.g D.gInv x a i e * nabla D.g D.gInv D.Ω x b a p) :=
            Finset.sum_congr rfl fun a _ => by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e _ =>
                Finset.sum_congr rfl fun b _ => by ring
        _ = _ := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e _ => Finset.sum_comm
    have c2 : ∑ a, ∑ b, ∑ e, christoffel D.g D.gInv x b i e * D.gInv x a e *
        nabla D.g D.gInv D.Ω x b a p =
        ∑ a, ∑ b, ∑ e, D.gInv x a b *
          (christoffel D.g D.gInv x e i b * nabla D.g D.gInv D.Ω x e a p) := by
      apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro e _; apply Finset.sum_congr rfl; intro b _; ring
    have c3 : ∑ a, ∑ b, ∑ e, D.gInv x a b *
        (christoffel D.g D.gInv x e i p * nabla D.g D.gInv D.Ω x b a e) = 0 := by
      calc ∑ a, ∑ b, ∑ e, D.gInv x a b *
            (christoffel D.g D.gInv x e i p * nabla D.g D.gInv D.Ω x b a e)
          = ∑ b, ∑ e, christoffel D.g D.gInv x e i p *
              ∑ a, D.gInv x b a * nabla D.g D.gInv D.Ω x b a e := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [D.gInv_symm hx a b]; ring
        _ = ∑ e, christoffel D.g D.gInv x e i p *
              ∑ b, ∑ a, D.gInv x b a * nabla D.g D.gInv D.Ω x b a e := by
            rw [Finset.sum_comm]; simp only [Finset.mul_sum]
        _ = 0 := by simp_rw [D.div_Ω hx, mul_zero, Finset.sum_const_zero]
    rw [c1, c2] at hd0; linarith
  exact D.weitzenbock_aux hx c d hcyc hdiv2

/-- Main geometric theorem: `h = Ω * J 0` is symmetric and lies in the Lichnerowicz kernel. -/
private lemma HKData.symm_h {x : V} (hx : x ∈ U) : (D.h x)ᵀ = D.h x := by
  rw [HKData.h, transpose_mul, D.skew_Ω x hx, mul_neg, ← D.Ω_asd_skew hx 0]

private lemma HKData.nabla_h_eq {x : V} (hx : x ∈ U) (a b c : Idx) :
    nabla D.g D.gInv D.h x a b c = ∑ u, nabla D.g D.gInv D.Ω x a b u * S0 u c := by
  have heq : (fun y => D.h y b c) =ᶠ[nhds x] fun y => ∑ u, D.Ω y b u * S0 u c :=
    (D.isOpen.eventually_mem hx).mono fun y hy => by
      simp [HKData.h, D.J0_eq y hy, Matrix.mul_apply]
  have hJ0p : ∀ u, ∑ d, S0 u d * christoffel D.g D.gInv x d a c =
      ∑ d, christoffel D.g D.gInv x u a d * S0 d c := fun u => by
    have h0 : D.dJ 0 x a u c = 0 := by rw [D.parallel_J hx 0 a, Matrix.zero_apply]
    have hc0 : coordinateDerivative (fun y => D.J 0 y u c) x a = 0 := by
      rw [cderiv_congr ((D.isOpen.eventually_mem hx).mono fun y hy => by rw [D.J0_eq y hy]),
        cderiv_const]
    simp only [HKData.dJ, Matrix.of_apply, hc0, zero_add, D.J0_eq x hx,
      Finset.sum_sub_distrib] at h0
    linarith
  simp only [nabla, cderiv_congr heq]
  rw [cderiv_sum_mul_const (fun u => S0 u c) a
    (fun u => diffAt_of_smooth D.isOpen (D.smooth_Ω b u) hx)]
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    HKData.h, D.J0_eq x hx, Matrix.mul_apply, Finset.mul_sum]
  congr 1; congr 1
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun d _ => by ring
  · calc ∑ d, ∑ u, christoffel D.g D.gInv x d a c * (D.Ω x b u * S0 u d)
        = ∑ u, D.Ω x b u * ∑ d, S0 u d * christoffel D.g D.gInv x d a c := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro u _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring
      _ = ∑ u, (∑ d, christoffel D.g D.gInv x d a u * D.Ω x b d) * S0 u c := by
          simp only [hJ0p, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun d _ => by ring

private lemma HKData.isKernel_h {x : V} (hx : x ∈ U) :
    IsKernelTensor D.g D.gInv D.h x := by
  refine ⟨?_, fun c => ?_, fun c d => ?_⟩
  · -- Trace zero: Tr(gInv * Ω * J0) = 0 since gInv * Ω * J0 is g-skew!
    have htr : ∑ a, ∑ b, D.gInv x a b * D.h x a b = Matrix.trace (D.gInv x * D.h x) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
      rw [D.gInv_symm hx a b, show D.h x a b = D.h x b a from by simpa using congrFun (congrFun (D.symm_h hx) b) a]
    have hcyc : Matrix.trace (D.gInv x * D.h x) = -Matrix.trace (D.gInv x * D.h x) := by
      calc Matrix.trace (D.gInv x * D.h x)
          = Matrix.trace ((D.gInv x * D.h x) * (D.J 1 x * (-D.J 1 x))) := by
            rw [mul_neg, D.quat_sq x hx 1, neg_neg, Matrix.mul_one]
        _ = Matrix.trace ((-D.J 1 x) * (D.gInv x * D.h x * D.J 1 x)) := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = -Matrix.trace (D.gInv x * D.h x) := by
            have hanti : (D.gInv x * D.h x) * D.J 1 x = -(D.J 1 x * (D.gInv x * D.h x)) := by
              have h10 := (quat_rels (D.quat_sq x hx 0) (D.quat_sq x hx 1)
                (D.quat_sq x hx 2) (D.quat_mul x hx)).1
              calc (D.gInv x * (D.Ω x * D.J 0 x)) * D.J 1 x
                  = (D.gInv x * D.Ω x) * (D.J 0 x * D.J 1 x) := by simp [Matrix.mul_assoc]
                _ = (D.gInv x * D.Ω x) * (-(D.J 1 x * D.J 0 x)) := by rw [h10, neg_neg, D.quat_mul x hx]
                _ = -(((D.gInv x * D.Ω x) * D.J 1 x) * D.J 0 x) := by simp only [mul_neg, Matrix.mul_assoc]
                _ = -(D.J 1 x * (D.gInv x * (D.Ω x * D.J 0 x))) := by
                    rw [D.asd_Ω x hx 1]; simp [Matrix.mul_assoc]
            rw [hanti]; simp [← Matrix.mul_assoc, D.quat_sq x hx 1]
    rw [htr]; linarith
  · -- Divergence zero
    simp_rw [D.nabla_h_eq hx, Finset.mul_sum]
    calc ∑ a, ∑ b, ∑ u, D.gInv x a b * (nabla D.g D.gInv D.Ω x a b u * S0 u c)
        = ∑ u, (∑ a, ∑ b, D.gInv x a b * nabla D.g D.gInv D.Ω x a b u) * S0 u c := by
          rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
          conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro u _
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _; ring
      _ = 0 := by simp_rw [D.div_Ω hx, zero_mul, Finset.sum_const_zero]
  · -- Lichnerowicz kernel: reduce directly to `weitzenbock_Ω`
    have hJ0p : ∀ i u, ∑ f, S0 u f * christoffel D.g D.gInv x f i d =
        ∑ f, christoffel D.g D.gInv x u i f * S0 f d := fun i u => by
      have h0 : D.dJ 0 x i u d = 0 := by rw [D.parallel_J hx 0 i, Matrix.zero_apply]
      have hc0 : coordinateDerivative (fun y => D.J 0 y u d) x i = 0 := by
        rw [cderiv_congr ((D.isOpen.eventually_mem hx).mono fun y hy => by rw [D.J0_eq y hy]),
          cderiv_const]
      simp only [HKData.dJ, Matrix.of_apply, hc0, zero_add, D.J0_eq x hx,
        Finset.sum_sub_distrib] at h0
      linarith
    have hn2 : ∀ a b, nabla₂ D.g D.gInv D.h x a b c d =
        ∑ u, nabla₂ D.g D.gInv D.Ω x a b c u * S0 u d := by
      intro a b
      have heq : (fun y => nabla D.g D.gInv D.h y b c d) =ᶠ[nhds x]
          fun y => ∑ u, nabla D.g D.gInv D.Ω y b c u * S0 u d :=
        (D.isOpen.eventually_mem hx).mono fun y hy => D.nabla_h_eq hy b c d
      have hd_nb : ∀ u, DifferentiableAt ℝ (fun y => nabla D.g D.gInv D.Ω y b c u) x := fun u =>
        (diffAt_of_smooth D.isOpen (cderiv_smooth D.isOpen (D.smooth_Ω c u) b) hx).sub
          (DifferentiableAt.fun_sum fun e _ =>
            ((diffAt_of_smooth D.isOpen (D.christoffel_smooth e b c) hx).mul
              (diffAt_of_smooth D.isOpen (D.smooth_Ω e u) hx)).add
            ((diffAt_of_smooth D.isOpen (D.christoffel_smooth e b u) hx).mul
              (diffAt_of_smooth D.isOpen (D.smooth_Ω c e) hx)))
      simp only [nabla₂, cderiv_congr heq]
      rw [cderiv_sum_mul_const (fun u => S0 u d) a hd_nb]
      simp only [D.nabla_h_eq hx, sub_mul, add_mul, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; congr 1
      · congr 1
        · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun e _ => by ring
        · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun e _ => by ring
      · calc ∑ e, ∑ u, christoffel D.g D.gInv x e a d * (nabla D.g D.gInv D.Ω x b c u * S0 u e)
            = ∑ u, nabla D.g D.gInv D.Ω x b c u * ∑ e, S0 u e * christoffel D.g D.gInv x e a d := by
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro u _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _; ring
          _ = ∑ u, (∑ e, christoffel D.g D.gInv x e a u * nabla D.g D.gInv D.Ω x b c e) * S0 u d := by
              simp only [hJ0p a, Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun u _ => by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun e _ => by ring
    have hJgi : D.J 0 x * D.gInv x = -(D.gInv x * (D.J 0 x)ᵀ) := by
      calc D.J 0 x * D.gInv x = D.gInv x * (D.g x * D.J 0 x) * D.gInv x := by
            rw [← Matrix.mul_assoc, D.inv_mul hx, Matrix.one_mul]
        _ = -(D.gInv x * (D.J 0 x)ᵀ * (D.g x * D.gInv x)) := by
            rw [← neg_eq_iff_eq_neg.mpr (D.J_skew hx 0)]; simp [Matrix.mul_assoc]
        _ = -(D.gInv x * (D.J 0 x)ᵀ) := by rw [D.mul_inv x hx, Matrix.mul_one]
    have hrm : ∑ a, ∑ b, curvature D.g D.gInv x c a d b * (D.gInv x * D.h x * D.gInv x) a b =
        ∑ u, (∑ a, ∑ v, curvature D.g D.gInv x c a u v *
          (D.gInv x * D.Ω x * D.gInv x) a v) * S0 u d := by
      let GΩ : Mat := D.gInv x * D.Ω x * D.gInv x
      have hhgi : ∀ a b, (D.gInv x * D.h x * D.gInv x) a b = -∑ v, GΩ a v * D.J 0 x b v := by
        intro a b
        have hm : D.gInv x * D.h x * D.gInv x = -(GΩ * (D.J 0 x)ᵀ) := by
          simp only [GΩ, HKData.h, Matrix.mul_assoc, hJgi, mul_neg]
        rw [hm]; simp [Matrix.mul_apply]
      calc ∑ a, ∑ b, curvature D.g D.gInv x c a d b * (D.gInv x * D.h x * D.gInv x) a b
          = -∑ a, ∑ v, GΩ a v * (∑ b, curvature D.g D.gInv x d b c a * D.J 0 x b v) := by
            simp only [hhgi, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]; congr 1
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ =>
              Finset.sum_congr rfl fun b _ => by rw [D.curv_symm hx c a d b]; ring
        _ = ∑ u, (∑ a, ∑ v, curvature D.g D.gInv x c a u v * GΩ a v) * S0 u d := by
            have hcj : ∀ a v, ∑ b, curvature D.g D.gInv x d b c a * D.J 0 x b v =
                -∑ u, S0 u d * curvature D.g D.gInv x u v c a := fun a v => by
              simpa only [D.J0_eq x hx] using D.curv_J_comm hx 0 d v c a
            simp only [hcj, mul_neg, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum, Finset.sum_mul]
            calc ∑ a, ∑ v, ∑ u, GΩ a v * (S0 u d * curvature D.g D.gInv x u v c a)
                = ∑ a, ∑ u, ∑ v, curvature D.g D.gInv x c a u v * GΩ a v * S0 u d :=
                  Finset.sum_congr rfl fun a _ => by
                    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ =>
                      Finset.sum_congr rfl fun v _ => by rw [D.curv_symm hx u v c a]; ring
              _ = _ := Finset.sum_comm
    have h1' : ∑ a, ∑ b, D.gInv x a b * nabla₂ D.g D.gInv D.h x a b c d =
        ∑ u, (∑ a, ∑ b, D.gInv x a b * nabla₂ D.g D.gInv D.Ω x a b c u) * S0 u d := by
      simp only [hn2, Finset.mul_sum]
      calc ∑ a, ∑ b, ∑ u, D.gInv x a b * (nabla₂ D.g D.gInv D.Ω x a b c u * S0 u d)
          = ∑ a, ∑ u, ∑ b, D.gInv x a b * (nabla₂ D.g D.gInv D.Ω x a b c u * S0 u d) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ u, (∑ a, ∑ b, D.gInv x a b * nabla₂ D.g D.gInv D.Ω x a b c u) * S0 u d := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => by
              simp only [Finset.sum_mul, mul_assoc]
    rw [h1', hrm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [show (∑ a, ∑ b, D.gInv x a b * nabla₂ D.g D.gInv D.Ω x a b c u) * S0 u d +
        2 * ((∑ a, ∑ v, curvature D.g D.gInv x c a u v *
          (D.gInv x * D.Ω x * D.gInv x) a v) * S0 u d) =
      ((∑ a, ∑ b, D.gInv x a b * nabla₂ D.g D.gInv D.Ω x a b c u) +
        2 * ∑ a, ∑ v, curvature D.g D.gInv x c a u v *
          (D.gInv x * D.Ω x * D.gInv x) a v) * S0 u d by ring,
      D.weitzenbock_Ω hx c u, zero_mul]

end HKGeometry


open Set

lemma HasFDerivAt_div {f g : V → ℝ} {df dg : V →L[ℝ] ℝ} {x : V}
    (hf : HasFDerivAt f df x) (hg : HasFDerivAt g dg x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y => f y / g y) ((g x ^ 2)⁻¹ • (g x • df - f x • dg)) x := by
  simp only [div_eq_mul_inv]
  refine (hf.mul ((hasDerivAt_inv hg0).comp_hasFDerivAt x hg)).congr_fderiv ?_
  ext v; simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, Function.comp_apply, smul_eq_mul]; field_simp; ring


lemma hasDerivAt_coord (x : V) (j : Idx) :
    HasFDerivAt (fun y : V => y j) (ContinuousLinearMap.proj (R := ℝ) j) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) j).hasFDerivAt

lemma cderiv_eq {f : V → ℝ} {x : V} {L : V →L[ℝ] ℝ} (h : HasFDerivAt f L x) (i : Idx) :
    coordinateDerivative f x i = L (Pi.single i 1) := by
  simp [coordinateDerivative, h.fderiv]

/-! ### Universal closedness for `chart1` Kähler `(1, 1)`-forms -/

def baseS (x : V) : ℝ := 1 + x 0 ^ 2 + x 1 ^ 2
def fibN (x : V) : ℝ := x 2 ^ 2 + x 3 ^ 2
def argT (x : V) : ℝ := fibN x * baseS x ^ 2

lemma baseS_pos (x : V) : 0 < baseS x := by unfold baseS; positivity
lemma argT_nonneg (x : V) : 0 ≤ argT x := by unfold argT fibN; positivity

lemma closed2_of_four {W : Field₂} {x : V}
    (hsk : ∀ a b i, coordinateDerivative (fun y => W y a b) x i =
      -coordinateDerivative (fun y => W y b a) x i)
    (h1 : coordinateDerivative (fun y => W y 1 2) x 0 +
      coordinateDerivative (fun y => W y 2 0) x 1 +
      coordinateDerivative (fun y => W y 0 1) x 2 = 0)
    (h2 : coordinateDerivative (fun y => W y 1 3) x 0 +
      coordinateDerivative (fun y => W y 3 0) x 1 +
      coordinateDerivative (fun y => W y 0 1) x 3 = 0)
    (h3 : coordinateDerivative (fun y => W y 2 3) x 0 +
      coordinateDerivative (fun y => W y 3 0) x 2 +
      coordinateDerivative (fun y => W y 0 2) x 3 = 0)
    (h4 : coordinateDerivative (fun y => W y 2 3) x 1 +
      coordinateDerivative (fun y => W y 3 1) x 2 +
      coordinateDerivative (fun y => W y 1 2) x 3 = 0) :
    IsClosed2 W x := by
  let d (i a b : Idx) : ℝ := coordinateDerivative (fun y => W y a b) x i
  change ∀ a b c, d a b c + d b c a + d c a b = 0
  have hd : ∀ p i, d i p p = 0 := fun p i => by linarith [hsk p p i]
  have hr : ∀ p q r, d p q r + d q r p + d r p q = 0 → d r q p + d q p r + d p r q = 0 :=
    fun p q r h => by linarith [hsk q r p, hsk r p q, hsk p q r]
  have r1 := hr 0 1 2 h1; have r2 := hr 0 1 3 h2; have r3 := hr 0 2 3 h3; have r4 := hr 1 2 3 h4
  intro a b c
  by_cases hab : a = b; · subst hab; linarith [hd a c, hsk a c a]
  by_cases hbc : b = c; · subst hbc; linarith [hd b a, hsk b a b]
  by_cases hca : c = a; · subst hca; linarith [hd c b, hsk c b c]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    (try contradiction) <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    linarith [h1, h2, h3, h4, r1, r2, r3, r4]

noncomputable def form1 (F Fp : ℝ → ℝ) (x : V) : Mat :=
  let S := baseS x
  let t := argT x
  let f := F t
  let fp := Fp t
  let a01 := f / S ^ 2 + 2 * fp * fibN x * (x 0 ^ 2 + x 1 ^ 2)
  let a23 := (1 / 2) * S ^ 2 * fp
  let p := S * fp * (x 2 * x 0 + x 3 * x 1)
  let q := S * fp * (x 3 * x 0 - x 2 * x 1)
  !![0, a01, -q, p; -a01, 0, -p, -q; q, p, 0, a23; -p, q, -a23, 0]

lemma form1_closed {F Fp Fpp : ℝ → ℝ} (x : V)
    (hF : HasDerivAt F (Fp (argT x)) (argT x))
    (hFp : HasDerivAt Fp (Fpp (argT x)) (argT x)) :
    IsClosed2 (form1 F Fp) x := by
  have hc : ∀ j : Idx, HasFDerivAt (fun y : V => y j) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) j) x :=
    fun j => hasDerivAt_coord x j
  have hS : HasFDerivAt baseS
      ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) (0 : Idx) + (2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) (1 : Idx)) x := by
    unfold baseS
    refine (((hasFDerivAt_const (1 : ℝ) x).add ((hc 0).pow 2)).add ((hc 1).pow 2)).congr_fderiv ?_
    ext v; simp; try ring
  have hN : HasFDerivAt fibN
      ((2 * x 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) (2 : Idx) + (2 * x 3) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) (3 : Idx)) x := by
    unfold fibN
    refine (((hc 2).pow 2).add ((hc 3).pow 2)).congr_fderiv ?_
    ext v; simp; try ring
  have hT : HasFDerivAt argT
      (baseS x ^ 2 • ((2 * x 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) (2 : Idx) +
          (2 * x 3) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) (3 : Idx)) +
        (fibN x * (2 * baseS x)) • ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) (0 : Idx) +
          (2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) (1 : Idx))) x := by
    unfold argT
    refine (hN.mul (hS.pow 2)).congr_fderiv ?_
    ext v; simp; try ring
  have hf : HasFDerivAt (fun y => F (argT y)) (Fp (argT x) • _) x := hF.comp_hasFDerivAt x hT
  have hfp : HasFDerivAt (fun y => Fp (argT y)) (Fpp (argT x) • _) x := hFp.comp_hasFDerivAt x hT
  have hS0 : baseS x ≠ 0 := (baseS_pos x).ne'
  have hS2 : baseS x ^ 2 ≠ 0 := pow_ne_zero 2 hS0
  have ha01 := ((HasFDerivAt_div hf (hS.pow 2) hS2).add
    ((((hfp.const_mul 2).mul hN).mul (((hc 0).pow 2).add ((hc 1).pow 2)))))
  have ha23 := ((hS.pow 2).const_mul (1 / 2)).mul hfp
  have hp := (hS.mul hfp).mul (((hc 2).mul (hc 0)).add ((hc 3).mul (hc 1)))
  have hq := (hS.mul hfp).mul (((hc 3).mul (hc 0)).sub ((hc 2).mul (hc 1)))
  have dT : ∀ i : Idx, (baseS x ^ 2 • ((2 * x 2) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) (2 : Idx) +
      (2 * x 3) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) (3 : Idx)) +
      (fibN x * (2 * baseS x)) • ((2 * x 0) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) (0 : Idx) +
      (2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) (1 : Idx)))
      (Pi.single i 1) =
      match i with
      | 0 => 4 * fibN x * baseS x * x 0
      | 1 => 4 * fibN x * baseS x * x 1
      | 2 => 2 * baseS x ^ 2 * x 2
      | 3 => 2 * baseS x ^ 2 * x 3 := by
    intro i; fin_cases i <;> simp <;> ring
  have hskew : ∀ a b i, coordinateDerivative (fun y => form1 F Fp y a b) x i =
      -coordinateDerivative (fun y => form1 F Fp y b a) x i := by
    intro a b i
    have : (fun y => form1 F Fp y a b) = fun y => -form1 F Fp y b a := by
      ext y; fin_cases a <;> fin_cases b <;> simp [form1]
    rw [this]; change fderiv ℝ (-(fun y => form1 F Fp y b a)) x _ = _; rw [fderiv_neg]; rfl
  have e01 : ∀ i, coordinateDerivative (fun y => form1 F Fp y 0 1) x i = _ := cderiv_eq ha01
  have e23 : ∀ i, coordinateDerivative (fun y => form1 F Fp y 2 3) x i = _ := cderiv_eq ha23
  have e03 : ∀ i, coordinateDerivative (fun y => form1 F Fp y 0 3) x i = _ := cderiv_eq hp
  have e21 : ∀ i, coordinateDerivative (fun y => form1 F Fp y 2 1) x i = _ := cderiv_eq hp
  have e20 : ∀ i, coordinateDerivative (fun y => form1 F Fp y 2 0) x i = _ := cderiv_eq hq
  have e31 : ∀ i, coordinateDerivative (fun y => form1 F Fp y 3 1) x i = _ := cderiv_eq hq
  have e12 : ∀ i, coordinateDerivative (fun y => form1 F Fp y 1 2) x i = _ := cderiv_eq hp.neg
  have e30 : ∀ i, coordinateDerivative (fun y => form1 F Fp y 3 0) x i = _ := cderiv_eq hp.neg
  have e02 : ∀ i, coordinateDerivative (fun y => form1 F Fp y 0 2) x i = _ := cderiv_eq hq.neg
  have e13 : ∀ i, coordinateDerivative (fun y => form1 F Fp y 1 3) x i = _ := cderiv_eq hq.neg
  refine closed2_of_four hskew ?_ ?_ ?_ ?_
  · rw [e12 0, e20 1, e01 2]; simp only [_root_.add_apply, _root_.sub_apply, _root_.neg_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply,
      _root_.smul_apply, smul_eq_mul, nsmul_eq_mul, ContinuousLinearMap.proj_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; dsimp only [baseS, fibN] at hS0 ⊢; field_simp [hS0]; ring
  · rw [e13 0, e30 1, e01 3]; simp only [_root_.add_apply, _root_.sub_apply, _root_.neg_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply,
      _root_.smul_apply, smul_eq_mul, nsmul_eq_mul, ContinuousLinearMap.proj_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; dsimp only [baseS, fibN] at hS0 ⊢; field_simp [hS0]; ring
  · rw [e23 0, e30 2, e02 3]; simp only [_root_.add_apply, _root_.sub_apply, _root_.neg_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply,
      _root_.smul_apply, smul_eq_mul, nsmul_eq_mul, ContinuousLinearMap.proj_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; unfold baseS fibN; ring
  · rw [e23 1, e31 2, e12 3]; simp only [_root_.add_apply, _root_.sub_apply, _root_.neg_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply,
      _root_.smul_apply, smul_eq_mul, nsmul_eq_mul, ContinuousLinearMap.proj_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; unfold baseS fibN; ring

/-! ### Universal closedness for `chartInf` radial Kähler `(1, 1)`-forms -/

def normSq (z : V) : ℝ := z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2

lemma normSq_eq_dot (z : V) : normSq z = dotProduct z z := by
  simp [normSq, dotProduct, Fin.sum_univ_four]; ring

def radialForm (F Fp : ℝ → ℝ) (z : V) : Mat :=
  let s := normSq z
  let w := S0 *ᵥ z
  F s • S0 + Fp s • Matrix.of fun i j => w i * z j - z i * w j

lemma radialForm_closed {F Fp Fpp : ℝ → ℝ} (z : V)
    (hF : HasDerivAt F (Fp (normSq z)) (normSq z))
    (hFp : HasDerivAt Fp (Fpp (normSq z)) (normSq z)) :
    IsClosed2 (radialForm F Fp) z := by
  have hc : ∀ j : Idx, HasFDerivAt (fun y : V => y j) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) j) z :=
    fun j => hasDerivAt_coord z j
  have hs : HasFDerivAt normSq
      ((2 * z 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) (0 : Idx) + (2 * z 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) (1 : Idx) +
        (2 * z 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) (2 : Idx) + (2 * z 3) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) (3 : Idx)) z := by
    unfold normSq
    refine (((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)).add ((hc 3).pow 2)).congr_fderiv ?_
    ext v; simp
  have hf := hF.comp_hasFDerivAt z hs
  have hfp := hFp.comp_hasFDerivAt z hs
  have hw : ∀ i : Idx, HasFDerivAt (fun y : V => (S0 *ᵥ y) i)
      (∑ k : Idx, S0 i k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) k) z := fun i => by
    have : (fun y : V => (S0 *ᵥ y) i) = fun y => ∑ k : Idx, S0 i k * y k := by
      ext y; simp [mulVec, dotProduct]
    rw [this]
    convert HasFDerivAt.fun_sum (u := Finset.univ)
      (fun k _ => (hc k).const_mul (S0 i k)) using 1
  have hentry : ∀ b c i, coordinateDerivative (fun y => radialForm F Fp y b c) z i =
      S0 b c * (Fp (normSq z) * (2 * z i)) +
      (Fp (normSq z) * ((S0 *ᵥ z) b * (if c = i then 1 else 0) + z c * S0 b i -
        (z b * S0 c i + (S0 *ᵥ z) c * (if b = i then 1 else 0))) +
       ((S0 *ᵥ z) b * z c - z b * (S0 *ᵥ z) c) * (Fpp (normSq z) * (2 * z i))) := by
    intro b c i
    have h1 : HasFDerivAt (fun y => radialForm F Fp y b c) _ z :=
      (hf.mul_const (S0 b c)).add (hfp.mul (((hw b).mul (hc c)).sub ((hc b).mul (hw c))))
    rw [cderiv_eq h1 i]
    fin_cases i <;> simp [Fin.sum_univ_four, Pi.single_apply, eq_comm]
  intro a b c
  rw [hentry b c a, hentry c a b, hentry a b c]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [S0, mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-! ### All-order ALE end decay for `chartInf` -/

noncomputable def invMap (y : V) : V := fun i => y i / normSq y

/-- Inductive class of smooth functions on `{1 < radius y}` decaying as `O(r^{-d})`, closed under
all coordinate derivatives: finite sums of `F (invMap y) * (∏ l, y l ^ e l) / normSq y ^ m` with
`F : V → ℝ` smooth on `Set.univ` and `(∑ l, e l) + d ≤ 2 * m`. -/
def DecayGen (d : ℕ) (f : V → ℝ) : Prop :=
  ∃ (F : V → ℝ) (e : Idx → ℕ) (m : ℕ),
    ContDiff ℝ ∞ F ∧ (∑ l, e l) + d ≤ 2 * m ∧
    ∀ y, 1 < normSq y → f y = F (invMap y) * (∏ l, y l ^ e l) / normSq y ^ m

def HasDecay (d : ℕ) : Set (V → ℝ) :=
  {f | ∃ (n : ℕ) (g : Fin n → V → ℝ), (∀ r, DecayGen d (g r)) ∧
    ∀ y, 1 < normSq y → f y = ∑ r, g r y}

lemma hasDecay_zero (d : ℕ) : (fun _ : V => (0 : ℝ)) ∈ HasDecay d :=
  ⟨0, Fin.elim0, fun r => r.elim0, fun _ _ => by simp⟩

lemma hasDecay_single {d : ℕ} {f : V → ℝ} (hf : DecayGen d f) : f ∈ HasDecay d :=
  ⟨1, fun _ => f, fun _ => hf, fun _ _ => by simp⟩

lemma hasDecay_add {d : ℕ} {f₁ f₂ : V → ℝ} (h₁ : f₁ ∈ HasDecay d) (h₂ : f₂ ∈ HasDecay d) :
    (fun y => f₁ y + f₂ y) ∈ HasDecay d := by
  rcases h₁ with ⟨n₁, g₁, hg₁, he₁⟩
  rcases h₂ with ⟨n₂, g₂, hg₂, he₂⟩
  refine ⟨n₁ + n₂, Fin.addCases g₁ g₂, fun r => ?_, fun y hy => ?_⟩
  · refine Fin.addCases (fun i => by simpa using hg₁ i) (fun j => by simpa using hg₂ j) r
  · dsimp only; rw [he₁ y hy, he₂ y hy, Fin.sum_univ_add]; simp

lemma hasDecay_cderiv {d : ℕ} {f : V → ℝ} (hf : f ∈ HasDecay d) (i : Idx) :
    (fun y => coordinateDerivative f y i) ∈ HasDecay (d + 1) := by
  have hgen : ∀ g, DecayGen d g → (fun y => coordinateDerivative g y i) ∈ HasDecay (d + 1) := by
    rintro g ⟨F, e, m, hF, hdeg, hge⟩
    have hopen : IsOpen {y : V | 1 < normSq y} :=
      isOpen_lt continuous_const (by unfold normSq; fun_prop)
    -- Term A (from `F (invMap y)`): sum over `r : Idx` of `∂_r F (invMap y)` * `(δ_{ir} s - 2 y_i y_r) / s^2`
    let tA1 : Idx → V → ℝ := fun r y =>
      (if r = i then coordinateDerivative F (invMap y) r else 0) *
        (∏ l, y l ^ e l) / normSq y ^ (m + 1)
    let tA2 : Idx → V → ℝ := fun r y =>
      (-2 * coordinateDerivative F (invMap y) r) *
        (∏ l, y l ^ (e l + (if l = i then 1 else 0) + (if l = r then 1 else 0))) /
        normSq y ^ (m + 2)
    -- Term B (from `∏ l, y l ^ e l`)
    let tB : V → ℝ := fun y =>
      (if e i = 0 then 0 else ((e i : ℝ) * F (invMap y))) *
        (∏ l, y l ^ (if l = i then e l - 1 else e l)) / normSq y ^ m
    -- Term C (from `1 / normSq y ^ m`)
    let tC : V → ℝ := fun y =>
      (-(2 * (m : ℝ)) * F (invMap y)) *
        (∏ l, y l ^ (e l + if l = i then 1 else 0)) / normSq y ^ (m + 1)
    have hFc : ∀ r, ContDiff ℝ ∞ (fun z => coordinateDerivative F z r) := fun r =>
      (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hA1 : ∀ r, DecayGen (d + 1) (tA1 r) := fun r => by
      refine ⟨fun z => if r = i then coordinateDerivative F z r else 0, e, m + 1, ?_, by omega,
        fun _ _ => rfl⟩
      by_cases hr : r = i; · subst hr; simpa using hFc r
      · simpa [hr] using contDiff_const
    have hA2 : ∀ r, DecayGen (d + 1) (tA2 r) := fun r => by
      refine ⟨fun z => -2 * coordinateDerivative F z r,
        fun l => e l + (if l = i then 1 else 0) + (if l = r then 1 else 0), m + 2,
        contDiff_const.mul (hFc r), ?_, fun _ _ => rfl⟩
      dsimp only; simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; omega
    have hB : DecayGen (d + 1) tB := by
      by_cases hei : e i = 0
      · refine ⟨0, 0, m + d + 1, contDiff_const, by simp; omega, fun y _ => by simp [tB, hei]⟩
      · refine ⟨fun z => (e i : ℝ) * F z, fun l => if l = i then e l - 1 else e l, m,
          contDiff_const.mul hF, ?_, fun y _ => by simp [tB, hei]⟩
        have hsum : (∑ l : Idx, if l = i then e l - 1 else e l) + 1 = ∑ l, e l := by
          have h1 := Finset.add_sum_erase Finset.univ e (Finset.mem_univ i)
          have h2 := Finset.add_sum_erase Finset.univ
            (fun l => if l = i then e l - 1 else e l) (Finset.mem_univ i)
          rw [show ∑ l ∈ Finset.univ.erase i, (if l = i then e l - 1 else e l) =
              ∑ l ∈ Finset.univ.erase i, e l from
            Finset.sum_congr rfl fun l hl => by simp [Finset.ne_of_mem_erase hl]] at h2
          simp only [↓reduceIte] at h2
          have hpos : 1 ≤ e i := Nat.pos_of_ne_zero hei
          omega
        dsimp only; linarith
    have hC : DecayGen (d + 1) tC := by
      refine ⟨fun z => -(2 * (m : ℝ)) * F z, fun l => e l + if l = i then 1 else 0, m + 1,
        contDiff_const.mul hF, ?_, fun _ _ => rfl⟩
      dsimp only; simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; omega
    have hsum_mem : (fun y => (∑ r : Idx, (tA1 r y + tA2 r y)) + tB y + tC y) ∈
        HasDecay (d + 1) := by
      have hAs : (fun y => ∑ r : Idx, (tA1 r y + tA2 r y)) ∈ HasDecay (d + 1) := by
        simpa only [Fin.sum_univ_four] using
          hasDecay_add (hasDecay_add (hasDecay_add
            (hasDecay_add (hasDecay_single (hA1 0)) (hasDecay_single (hA2 0)))
            (hasDecay_add (hasDecay_single (hA1 1)) (hasDecay_single (hA2 1))))
            (hasDecay_add (hasDecay_single (hA1 2)) (hasDecay_single (hA2 2))))
            (hasDecay_add (hasDecay_single (hA1 3)) (hasDecay_single (hA2 3)))
      exact hasDecay_add (hasDecay_add hAs (hasDecay_single hB)) (hasDecay_single hC)
    rcases hsum_mem with ⟨N, G, hG, hGe⟩
    refine ⟨N, G, hG, fun y hy => ?_⟩
    rw [← hGe y hy]
    have hs0 : normSq y ≠ 0 := by linarith
    have hsm : normSq y ^ m ≠ 0 := pow_ne_zero m hs0
    have hev : g =ᶠ[nhds y] fun z => F (invMap z) * (∏ l, z l ^ e l) / normSq z ^ m :=
      (hopen.eventually_mem hy).mono hge
    simp only [coordinateDerivative, Filter.EventuallyEq.fderiv_eq hev]
    have hc : ∀ j : Idx, HasFDerivAt (fun z : V => z j) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) j) y :=
      fun j => hasDerivAt_coord y j
    have hns : HasFDerivAt normSq (∑ k : Idx, (2 * y k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) k) y := by
      unfold normSq
      refine (((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)).add ((hc 3).pow 2)).congr_fderiv ?_
      ext v; simp [Fin.sum_univ_four, add_assoc]
    have hinv : HasFDerivAt invMap (ContinuousLinearMap.pi fun r =>
        (normSq y ^ 2)⁻¹ • (normSq y • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) r -
          y r • ∑ k : Idx, (2 * y k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) k)) y := by
      refine hasFDerivAt_pi.mpr fun r => ?_
      refine (HasFDerivAt_div (hc r) hns hs0).congr_fderiv ?_
      ext v; simp
    have hFi : HasFDerivAt (fun z => F (invMap z))
        ((fderiv ℝ F (invMap y)).comp _) y :=
      (hF.differentiable (by simp) (invMap y)).hasFDerivAt.comp y hinv
    have hpr : HasFDerivAt (fun z : V => ∏ l : Idx, z l ^ e l)
        (∑ k : Idx, ((∏ l ∈ Finset.univ.erase k, y l ^ e l) *
          (if e k = 0 then 0 else (e k : ℝ) * y k ^ (e k - 1))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) k) y := by
      have hpk : ∀ k : Idx, HasFDerivAt (fun z : V => z k ^ e k)
          ((if e k = 0 then 0 else (e k : ℝ) * y k ^ (e k - 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) k) y := by
        intro k; cases hk : e k with
        | zero => simpa using hasFDerivAt_const (1 : ℝ) y
        | succ n => simpa [Nat.succ_ne_zero] using (hc k).pow (n + 1)
      refine (HasFDerivAt.finsetProd (u := Finset.univ) (fun k _ => hpk k)).congr_fderiv ?_
      ext v; simp; refine Finset.sum_congr rfl fun k _ => by by_cases hk : e k = 0 <;> (simp [hk]; try ring)
    have htot : HasFDerivAt (fun z => F (invMap z) * (∏ l, z l ^ e l) / normSq z ^ m) _ y :=
      HasFDerivAt_div (hFi.mul hpr) (hns.pow m) hsm
    rw [htot.fderiv]
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul]
    have hlin : (fderiv ℝ F (invMap y)) (fun r =>
        (normSq y ^ 2)⁻¹ * (normSq y * (if i = r then 1 else 0) -
          y r * ∑ k : Idx, 2 * y k * if i = k then 1 else 0)) =
        ∑ r : Idx, ((if r = i then 1 else 0) / normSq y - 2 * y i * y r / normSq y ^ 2) *
          coordinateDerivative F (invMap y) r := by
      let w : V := fun r => (normSq y ^ 2)⁻¹ * (normSq y * (if i = r then 1 else 0) -
        y r * ∑ k : Idx, 2 * y k * if i = k then 1 else 0)
      have hw : w = ∑ r : Idx,
          ((if r = i then 1 else 0) / normSq y - 2 * y i * y r / normSq y ^ 2) •
          Pi.single r (1 : ℝ) := by
        ext r; fin_cases i <;> fin_cases r <;>
          simp [w, Pi.single_apply] <;> field_simp
      change fderiv ℝ F (invMap y) w = _
      rw [hw, map_sum]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_smul, smul_eq_mul]; rfl
    change _ = (∑ r : Idx, (tA1 r y + tA2 r y)) + tB y + tC y
    have hpi_eq : ((ContinuousLinearMap.pi fun r => (normSq y ^ 2)⁻¹ •
        (normSq y • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) r -
          y r • ∑ k : Idx, (2 * y k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) k))
        (Pi.single i 1)) = fun r => (normSq y ^ 2)⁻¹ * (normSq y * (if i = r then 1 else 0) -
          y r * ∑ k : Idx, 2 * y k * if i = k then 1 else 0) := by
      ext r; by_cases hr : i = r <;> simp [Pi.single_apply, hr]
    rw [hpi_eq, hlin]
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      ContinuousLinearMap.proj_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      nsmul_eq_mul]
    have hprod_i : ∀ r : Idx,
        ∏ l : Idx, y l ^ (e l + (if l = i then 1 else 0) + (if l = r then 1 else 0)) =
        (∏ l, y l ^ e l) * y i * y r := fun r => by
      simp only [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hprod_c : ∏ l : Idx, y l ^ (e l + if l = i then 1 else 0) =
        (∏ l, y l ^ e l) * y i := by
      simp only [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hprod_b : ∏ l : Idx, y l ^ (if l = i then e l - 1 else e l) =
        (∏ l ∈ Finset.univ.erase i, y l ^ e l) * y i ^ (e i - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
      simp only [↓reduceIte]; congr 1; exact Finset.prod_congr rfl fun l hl => by simp [Finset.ne_of_mem_erase hl]
    simp only [tA1, tA2, tB, tC, hprod_i, hprod_c, hprod_b, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    have hpow1 : normSq y ^ (m + 1) = normSq y ^ m * normSq y := pow_succ _ _
    have hpow2 : normSq y ^ (m + 2) = normSq y ^ m * normSq y ^ 2 := pow_add _ m 2
    simp only [hpow1, hpow2, div_eq_mul_inv, mul_inv]
    have hb_eq : (if e i = 0 then (0 : ℝ) else (e i : ℝ) * F (invMap y)) *
        ((∏ l ∈ Finset.univ.erase i, y l ^ e l) * y i ^ (e i - 1)) =
        F (invMap y) * if e i = 0 then 0 else
          (∏ l ∈ Finset.univ.erase i, y l ^ e l) * ((e i : ℝ) * y i ^ (e i - 1)) := by
      (by_cases he0 : e i = 0 <;> simp [he0]); ring
    simp only [← Finset.sum_mul, hb_eq]
    have hA_eq : (∏ l, y l ^ e l) *
        ∑ r : Idx, ((if r = i then (1 : ℝ) else 0) * (normSq y)⁻¹ -
          2 * y i * y r * (normSq y ^ 2)⁻¹) * coordinateDerivative F (invMap y) r =
        (∑ r : Idx, (if r = i then coordinateDerivative F (invMap y) r else 0) *
          (∏ l, y l ^ e l)) * (normSq y)⁻¹ +
        (∑ r : Idx, -2 * coordinateDerivative F (invMap y) r *
          ((∏ l, y l ^ e l) * y i * y r)) * (normSq y ^ 2)⁻¹ := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by by_cases hr : r = i <;> simp [hr] <;> ring
    rw [hA_eq]
    cases m with
    | zero =>
      simp only [pow_zero, CharP.cast_eq_zero, inv_one, one_mul, mul_one, zero_mul]
      simp only [Finset.sum_mul]; ring
    | succ n =>
      have hsn : normSq y ^ n ≠ 0 := pow_ne_zero n hs0
      simp only [Nat.add_sub_cancel, Nat.cast_succ]
      have hmpow : normSq y ^ (n + 1) = normSq y ^ n * normSq y := pow_succ _ _
      rw [hmpow, ← Finset.sum_mul]; field_simp [hs0, hsn]; ring
  rcases hf with ⟨n, g, hg, hfe⟩
  have hopen : IsOpen {y : V | 1 < normSq y} :=
    isOpen_lt continuous_const (by unfold normSq; fun_prop)
  have hmem : ∀ s : Finset (Fin n),
      (fun y => ∑ r ∈ s, coordinateDerivative (g r) y i) ∈ HasDecay (d + 1) := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using hasDecay_zero (d + 1)
    | @insert r s hr ih =>
      simpa only [Finset.sum_insert hr] using hasDecay_add (hgen (g r) (hg r)) ih
  rcases hmem Finset.univ with ⟨N, G, hG, hGe⟩
  refine ⟨N, G, hG, fun y hy => ?_⟩
  rw [← hGe y hy]
  have hev : f =ᶠ[nhds y] fun z => ∑ r, g r z := (hopen.eventually_mem hy).mono hfe
  simp only [coordinateDerivative, Filter.EventuallyEq.fderiv_eq hev]
  have hdg : ∀ r, DifferentiableAt ℝ (g r) y := fun r => by
    rcases hg r with ⟨F, e, m, hF, _, hgr⟩
    refine DifferentiableAt.congr_of_eventuallyEq ?_ ((hopen.eventually_mem hy).mono fun z hz => hgr z hz)
    have hns : DifferentiableAt ℝ normSq y := by unfold normSq; fun_prop
    have hi : DifferentiableAt ℝ invMap y :=
      differentiableAt_pi.mpr fun k => (HasFDerivAt_div (hasDerivAt_coord y k) hns.hasFDerivAt (by linarith : normSq y ≠ 0)).differentiableAt
    have hnum : DifferentiableAt ℝ (fun z => F (invMap z) * ∏ l, z l ^ e l) y :=
      ((hF.differentiable (by simp) _).comp y hi).mul
        (by fun_prop : DifferentiableAt ℝ (fun z : V => ∏ l : Idx, z l ^ e l) y)
    exact (HasFDerivAt_div hnum.hasFDerivAt (hns.pow m).hasFDerivAt
      (pow_ne_zero m (by linarith : normSq y ≠ 0))).differentiableAt
  change fderiv ℝ (fun z => ∑ r, g r z) y (Pi.single i 1) = _
  rw [fderiv_fun_sum fun r _ => hdg r]; simp

lemma hasDecay_bound {d : ℕ} {f : V → ℝ} (hf : f ∈ HasDecay d) :
    ∃ K : ℝ, 0 < K ∧ ∀ y, 1 < radius y → |f y| ≤ K * (radius y) ^ (-(d : ℝ)) := by
  have hgen : ∀ g, DecayGen d g →
      ∃ K : ℝ, 0 < K ∧ ∀ y, 1 < radius y → |g y| ≤ K * (radius y) ^ (-(d : ℝ)) := by
    rintro g ⟨F, e, m, hF, hdeg, hge⟩
    have hK : IsCompact (Metric.closedBall (0 : V) 1) := isCompact_closedBall 0 1
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuous.continuousOn
    refine ⟨max C 0 + 1, by positivity, fun y hy => ?_⟩
    have hr0 : 0 < radius y := lt_trans zero_lt_one hy
    have hns_eq : normSq y = radius y ^ 2 := by
      rw [radius, normSq_eq_dot, Real.sq_sqrt (by
        rw [← normSq_eq_dot]; unfold normSq; positivity)]
    have hns1 : 1 < normSq y := by rw [hns_eq]; nlinarith
    have hyi : ∀ l : Idx, |y l| ≤ radius y := fun l => by
      rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt
      rw [← normSq_eq_dot]; fin_cases l <;> simp only [normSq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
    have hinv_mem : invMap y ∈ Metric.closedBall (0 : V) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (zero_le_one' ℝ)]
      intro l; have hnp : 0 < normSq y := by linarith
      rw [Real.norm_eq_abs, invMap, abs_div, abs_of_pos hnp,
        div_le_one hnp, hns_eq]
      nlinarith [hyi l]
    have hFb : |F (invMap y)| ≤ max C 0 + 1 := by
      have := hC (invMap y) hinv_mem; rw [Real.norm_eq_abs] at this
      linarith [le_max_left C 0]
    have hpb : |∏ l, y l ^ e l| ≤ radius y ^ (∑ l, e l) := by
      rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun l _ => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hyi l) _
    have hpm : 0 < normSq y ^ m := pow_pos (by linarith) m
    rw [hge y hns1, abs_div, abs_mul, abs_of_pos hpm,
      hns_eq, ← pow_mul, div_eq_mul_inv]
    have hpow : radius y ^ (∑ l, e l) * (radius y ^ (2 * m))⁻¹ ≤ radius y ^ (-(d : ℝ)) := by
      have hex : ((∑ l, e l : ℕ) : ℝ) + -((2 * m : ℕ) : ℝ) ≤ -(d : ℝ) := by
        have : ((∑ l, e l : ℕ) : ℝ) + (d : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast hdeg
        linarith
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg hr0.le, ← Real.rpow_add hr0]
      exact Real.rpow_le_rpow_of_exponent_le hy.le hex
    calc |F (invMap y)| * |∏ l, y l ^ e l| * (radius y ^ (2 * m))⁻¹
        ≤ (max C 0 + 1) * (radius y ^ (∑ l, e l) * (radius y ^ (2 * m))⁻¹) := by
          rw [mul_assoc]; exact mul_le_mul hFb (mul_le_mul_of_nonneg_right hpb (by positivity))
            (by positivity) (by positivity)
      _ ≤ (max C 0 + 1) * radius y ^ (-(d : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  rcases hf with ⟨n, g, hg, hfe⟩
  choose K hKp hKb using fun r => hgen (g r) (hg r)
  refine ⟨(∑ r, K r) + 1, by
    have : 0 ≤ ∑ r, K r := Finset.sum_nonneg fun r _ => (hKp r).le; positivity, fun y hy => ?_⟩
  have hns1 : 1 < normSq y := by
    have : normSq y = radius y ^ 2 := by
      rw [radius, normSq_eq_dot, Real.sq_sqrt (by rw [← normSq_eq_dot]; unfold normSq; positivity)]
    rw [this]; nlinarith
  rw [hfe y hns1]
  calc |∑ r, g r y| ≤ ∑ r, |g r y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r, K r * radius y ^ (-(d : ℝ)) := Finset.sum_le_sum fun r _ => hKb r y hy
    _ = (∑ r, K r) * radius y ^ (-(d : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ ≤ ((∑ r, K r) + 1) * radius y ^ (-(d : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _)

noncomputable def iterCDeriv : ∀ k : ℕ, (Fin k → Idx) → (V → ℝ) → V → ℝ
  | 0, _, f => f
  | k + 1, α, f => coordinateDerivative (iterCDeriv k (Fin.tail α) f) (i := α 0)

lemma iteratedFDeriv_apply_basis {f : V → ℝ} {U : Set V} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) :
    ∀ (k : ℕ) (α : Fin k → Idx) {x : V}, x ∈ U →
      iteratedFDeriv ℝ k f x (fun j => Pi.single (α j) 1) = iterCDeriv k α f x
  | 0, _, x, _ => rfl
  | k + 1, α, x, hx => by
    rw [iteratedFDeriv_succ_apply_left]
    have hda : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) x :=
      ((hf.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right (m := (1 : ℕ∞)) (WithTop.coe_le_coe.mpr le_top)).differentiableAt one_ne_zero
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin k => V) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => V) ℝ (fun j => Pi.single (α j.succ) 1)
    have hcomp : fderiv ℝ (fun y => ev (iteratedFDeriv ℝ k f y)) x (Pi.single (α 0) 1) =
        ev (fderiv ℝ (iteratedFDeriv ℝ k f) x (Pi.single (α 0) 1)) := by
      change fderiv ℝ (ev ∘ iteratedFDeriv ℝ k f) x (Pi.single (α 0) 1) = _
      rw [fderiv_comp x ev.differentiableAt
        hda,
        ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
    have hev : (fun y => ev (iteratedFDeriv ℝ k f y)) =ᶠ[nhds x]
        iterCDeriv k (Fin.tail α) f :=
      (hU.eventually_mem hx).mono fun y hy =>
        iteratedFDeriv_apply_basis hU hf k (Fin.tail α) hy
    change ev (fderiv ℝ (iteratedFDeriv ℝ k f) x (Pi.single (α 0) 1)) =
      fderiv ℝ (iterCDeriv k (Fin.tail α) f) x (Pi.single (α 0) 1)
    rw [← hcomp, Filter.EventuallyEq.fderiv_eq hev]

lemma ale_iteratedFDeriv_bound {f : V → ℝ}
    (hf_sm : ContDiffOn ℝ ∞ f {y | 1 < radius y}) (hf_dec : f ∈ HasDecay 4) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x, 1 < radius x →
      ‖iteratedFDeriv ℝ k f x‖ ≤ K * (radius x) ^ (-(4 : ℝ) - k) := by
  have hiter : ∀ (m : ℕ) (α : Fin m → Idx), iterCDeriv m α f ∈ HasDecay (4 + m) := by
    intro m; induction m with
    | zero => intro _; exact hf_dec
    | succ m ih => intro α; exact hasDecay_cderiv (ih (Fin.tail α)) (α 0)
  choose K hKp hKb using fun α : Fin k → Idx => hasDecay_bound (hiter k α)
  have hU : IsOpen {y : V | 1 < radius y} := by
    have : {y : V | 1 < radius y} = {y : V | 1 < normSq y} := by
      ext y; change 1 < radius y ↔ 1 < normSq y; simp only [radius, ← normSq_eq_dot]
      have h0 : 0 ≤ normSq y := by unfold normSq; positivity
      exact ⟨fun h => by nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg (normSq y)],
        fun h => by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one h⟩
    rw [this]; exact isOpen_lt continuous_const (by unfold normSq; fun_prop)
  refine ⟨(∑ α : Fin k → Idx, K α) + 1, by
    have : 0 ≤ ∑ α, K α := Finset.sum_nonneg fun α _ => (hKp α).le; positivity, fun x hx => ?_⟩
  refine ContinuousMultilinearMap.opNorm_le_bound (by
    have : 0 ≤ ∑ α, K α := Finset.sum_nonneg fun α _ => (hKp α).le
    have : 0 ≤ radius x ^ (-(4 : ℝ) - k) := Real.rpow_nonneg (by linarith) _
    positivity) fun v => ?_
  have hexp : iteratedFDeriv ℝ k f x v =
      ∑ α : Fin k → Idx, (∏ j, v j (α j)) * iterCDeriv k α f x := by
    have hv : v = fun j => ∑ i : Idx, v j i • Pi.single i (1 : ℝ) := by
      ext j l; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [ContinuousMultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul,
      iteratedFDeriv_apply_basis hU hf_sm k α hx]
  rw [Real.norm_eq_abs, hexp]
  have hexp_eq : (-(4 + k : ℕ) : ℝ) = -(4 : ℝ) - k := by push_cast; ring
  calc |∑ α : Fin k → Idx, (∏ j, v j (α j)) * iterCDeriv k α f x|
      ≤ ∑ α : Fin k → Idx, |∏ j, v j (α j)| * |iterCDeriv k α f x| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun α _ => by rw [abs_mul])
    _ ≤ ∑ α : Fin k → Idx, (∏ j, ‖v j‖) * (K α * radius x ^ (-(4 : ℝ) - k)) := by
        refine Finset.sum_le_sum fun α _ => mul_le_mul ?_ ?_ (abs_nonneg _)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        · rw [Finset.abs_prod]
          exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => by
            rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (v j) (α j)
        · rw [← hexp_eq]; exact hKb α x hx
    _ ≤ ((∑ α, K α) + 1) * radius x ^ (-(4 : ℝ) - k) * ∏ j, ‖v j‖ := by
        have h1 : ∑ α : Fin k → Idx, (∏ j, ‖v j‖) * (K α * radius x ^ (-(4 : ℝ) - k)) =
            (∑ α, K α) * radius x ^ (-(4 : ℝ) - k) * ∏ j, ‖v j‖ := by
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun α _ => by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _))
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)


/-! ### Complex coordinates and projections into `Fin 9 → ℝ` -/

def c1 (x : V) : ℂ := ⟨x 0, x 1⟩
def c2 (x : V) : ℂ := ⟨x 2, x 3⟩
def ofC (u v : ℂ) : V := ![u.re, u.im, v.re, v.im]

lemma ofC_c1_c2 (x : V) : ofC (c1 x) (c2 x) = x := by
  ext i; fin_cases i <;> rfl

lemma c1_ofC (u v : ℂ) : c1 (ofC u v) = u := rfl
lemma c2_ofC (u v : ℂ) : c2 (ofC u v) = v := rfl
lemma c1_neg (x : V) : c1 (-x) = -c1 x := by apply Complex.ext <;> rfl
lemma c2_neg (x : V) : c2 (-x) = -c2 x := by apply Complex.ext <;> rfl

lemma normSq_c1 (x : V) : Complex.normSq (c1 x) = x 0 ^ 2 + x 1 ^ 2 := by
  simp [c1, Complex.normSq_apply, sq]

lemma normSq_c2 (x : V) : Complex.normSq (c2 x) = x 2 ^ 2 + x 3 ^ 2 := by
  simp [c2, Complex.normSq_apply, sq]

abbrev P9 := Fin 9 → ℝ

noncomputable def mkP9 (p0 p1 p2 : ℝ) (a b c : ℂ) : P9 :=
  ![p0, p1, p2, a.re, a.im, b.re, b.im, c.re, c.im]

def swapP9 (p : P9) : P9 :=
  ![p 0, -p 1, -p 2, p 5, p 6, p 3, p 4, -p 7, -p 8]

lemma swapP9_invol (p : P9) : swapP9 (swapP9 p) = p := by
  ext i; fin_cases i <;> simp [swapP9]

lemma swapP9_cont : Continuous swapP9 := by
  refine continuous_pi fun i => ?_; fin_cases i <;> simp [swapP9] <;> fun_prop

noncomputable def rawProj1 (x : V) : P9 :=
  let u := c1 x; let v := c2 x
  let nu4 := Complex.normSq u ^ 2
  let d := 1 + nu4
  mkP9 (2 * (u ^ 2).re / d) (2 * (u ^ 2).im / d) ((1 - nu4) / d)
    (v ^ 2) (u ^ 4 * v ^ 2) (u * v)

noncomputable def rawProj2 (x : V) : P9 := swapP9 (rawProj1 x)

noncomputable def rawProjInf (z : V) : P9 :=
  let z1 := c1 z; let z2 := c2 z
  let n1 := Complex.normSq z1 ^ 2; let n2 := Complex.normSq z2 ^ 2
  let d := n1 + n2
  let w := starRingEnd ℂ (z1 ^ 2) * z2 ^ 2
  mkP9 (2 * w.re / d) (2 * w.im / d) ((n1 - n2) / d)
    (z1 ^ 4) (z2 ^ 4) (z1 * z2)

noncomputable def phi12 (x : V) : V := ofC (c1 x)⁻¹ (-(c1 x ^ 2 * c2 x))
noncomputable def phiInf1 (z : V) : V := ofC (c2 z / c1 z) (c1 z ^ 2)
noncomputable def phiInf2 (z : V) : V := ofC (c1 z / c2 z) (-(c2 z ^ 2))

lemma rawProj1_cont : Continuous rawProj1 := by
  have hc1 : Continuous c1 := by
    have : c1 = fun x : V => (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := by
      ext x : 1; apply Complex.ext <;> simp [c1]
    rw [this]; fun_prop
  have hc2 : Continuous c2 := by
    have : c2 = fun x : V => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I := by
      ext x : 1; apply Complex.ext <;> simp [c2]
    rw [this]; fun_prop
  have hd : ∀ x : V, 1 + Complex.normSq (c1 x) ^ 2 ≠ 0 := fun x => by positivity
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [rawProj1, mkP9, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    fun_prop (disch := intro x; exact hd x)

lemma rawProj2_cont : Continuous rawProj2 := swapP9_cont.comp rawProj1_cont

lemma rawProj1_phi12 {x : V} (hu : c1 x ≠ 0) : rawProj2 (phi12 x) = rawProj1 x := by
  have hnu : Complex.normSq (c1 x) ≠ 0 := (Complex.normSq_pos.mpr hu).ne'
  have hd1 : 1 + Complex.normSq (c1 x) ^ 2 ≠ 0 := by positivity
  have hd2 : 1 + (Complex.normSq (c1 x))⁻¹ ^ 2 ≠ 0 := by positivity
  have hinv2 : ((c1 x)⁻¹ ^ 2).re = (c1 x ^ 2).re / Complex.normSq (c1 x) ^ 2 ∧
      ((c1 x)⁻¹ ^ 2).im = -(c1 x ^ 2).im / Complex.normSq (c1 x) ^ 2 := by
    rw [inv_pow, Complex.inv_re, Complex.inv_im, map_pow]
    exact ⟨rfl, rfl⟩
  have hc4 : c1 x ^ 4 ≠ 0 := pow_ne_zero 4 hu
  have h4 : (c1 x)⁻¹ ^ 4 * (-(c1 x ^ 2 * c2 x)) ^ 2 = c2 x ^ 2 := by
    rw [inv_pow]; field_simp [hc4]
  have h5 : (-(c1 x ^ 2 * c2 x)) ^ 2 = c1 x ^ 4 * c2 x ^ 2 := by ring
  have h6 : (c1 x)⁻¹ * -(c1 x ^ 2 * c2 x) = -(c1 x * c2 x) := by field_simp [hu]
  ext i
  simp only [rawProj2, swapP9, rawProj1, phi12, c1_ofC, c2_ofC, mkP9, map_inv₀, hinv2.1, hinv2.2,
    h5, h6]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Complex.neg_re, Complex.neg_im, neg_neg, inv_pow] <;>
    field_simp [hnu, hd1, hd2, hc4] <;> try ring

lemma rawProjInf_eq1 {z : V} (hz1 : c1 z ≠ 0) : rawProjInf z = rawProj1 (phiInf1 z) := by
  have hn1 : Complex.normSq (c1 z) ≠ 0 := (Complex.normSq_pos.mpr hz1).ne'
  have hq : (c2 z / c1 z) ^ 2 =
      starRingEnd ℂ (c1 z ^ 2) * c2 z ^ 2 / ((Complex.normSq (c1 z) ^ 2 : ℝ) : ℂ) := by
    rw [div_pow, Complex.ofReal_pow]
    have hcs : (Complex.normSq (c1 z) : ℂ) ^ 2 = c1 z ^ 2 * starRingEnd ℂ (c1 z ^ 2) := by
      rw [← Complex.mul_conj, mul_pow, map_pow]
    rw [hcs]
    have h12 : c1 z ^ 2 ≠ 0 := pow_ne_zero 2 hz1
    have hc12 : starRingEnd ℂ (c1 z ^ 2) ≠ 0 := star_ne_zero.mpr h12
    field_simp [h12, hc12]
  have h4 : (c2 z / c1 z) ^ 4 * c1 z ^ 4 = c2 z ^ 4 := by field_simp [hz1]
  have h5 : (c1 z ^ 2) ^ 2 = c1 z ^ 4 := by ring
  have h6 : (c2 z / c1 z) * c1 z ^ 2 = c1 z * c2 z := by field_simp [hz1]
  ext i
  simp only [rawProjInf, rawProj1, phiInf1, c1_ofC, c2_ofC, mkP9, map_div₀, hq, h5, h4, h6,
    Complex.div_ofReal_re, Complex.div_ofReal_im]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
    field_simp [hn1]

lemma rawProjInf_eq2 {z : V} (hz2 : c2 z ≠ 0) : rawProjInf z = rawProj2 (phiInf2 z) := by
  by_cases hz1 : c1 z = 0
  · have hn2 : Complex.normSq (c2 z) ≠ 0 := (Complex.normSq_pos.mpr hz2).ne'
    ext i; fin_cases i <;>
      simp [rawProjInf, rawProj2, swapP9, rawProj1, phiInf2, c1_ofC, c2_ofC, mkP9, hz1] <;>
      field_simp [hn2]
  · have h12 : phiInf2 z = phi12 (phiInf1 z) := by
      simp only [phiInf2, phiInf1, phi12, c1_ofC, c2_ofC]; congr 1 <;> field_simp [hz1, hz2]
    rw [rawProjInf_eq1 hz1, h12, rawProj1_phi12 (by simp [phiInf1, c1_ofC, div_ne_zero hz2 hz1])]

lemma rawProj1_eq_iff (x y : V) : rawProj1 x = rawProj1 y ↔ y = x ∨ y = -x := by
  constructor
  · intro h
    have hi : ∀ i, rawProj1 x i = rawProj1 y i := congrFun h
    have h2 := hi 2
    simp only [rawProj1, mkP9, Matrix.cons_val] at h2
    have hd1 : 0 < 1 + Complex.normSq (c1 x) ^ 2 := by positivity
    have hd2 : 0 < 1 + Complex.normSq (c1 y) ^ 2 := by positivity
    have hnu : Complex.normSq (c1 x) ^ 2 = Complex.normSq (c1 y) ^ 2 := by
      rw [div_eq_div_iff hd1.ne' hd2.ne'] at h2; linarith
    have hu2 : c1 x ^ 2 = c1 y ^ 2 := by
      have h0 := hi 0; have h1 := hi 1
      simp only [rawProj1, mkP9, Matrix.cons_val_zero, Matrix.cons_val_one, hnu] at h0 h1
      have hr : (c1 x ^ 2).re = (c1 y ^ 2).re := by linarith [(div_left_inj' hd2.ne').mp h0]
      have him : (c1 x ^ 2).im = (c1 y ^ 2).im := by linarith [(div_left_inj' hd2.ne').mp h1]
      exact Complex.ext hr him
    have hv2 : c2 x ^ 2 = c2 y ^ 2 := Complex.ext (hi 3) (hi 4)
    have huv : c1 x * c2 x = c1 y * c2 y := Complex.ext (hi 7) (hi 8)
    have hpair : (c1 y = c1 x ∧ c2 y = c2 x) ∨ (c1 y = -c1 x ∧ c2 y = -c2 x) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu2.symm with hu | hu <;>
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv2.symm with hv | hv
      · exact Or.inl ⟨hu, hv⟩
      · by_cases h0 : c2 x = 0
        · exact Or.inl ⟨hu, by simp [hv, h0]⟩
        · have : c1 x = 0 := by
            rw [hu, hv, mul_neg] at huv
            exact mul_eq_zero.mp (show (c1 x + c1 x) * c2 x = 0 by linear_combination huv)
              |>.resolve_right h0 |> fun hh => by linear_combination hh / 2
          exact Or.inr ⟨by simp [hu, this], hv⟩
      · by_cases h0 : c1 x = 0
        · exact Or.inl ⟨by simp [hu, h0], hv⟩
        · have : c2 x = 0 := by
            rw [hu, hv, neg_mul] at huv
            exact mul_eq_zero.mp (show c1 x * (c2 x + c2 x) = 0 by linear_combination huv)
              |>.resolve_left h0 |> fun hh => by linear_combination hh / 2
          exact Or.inr ⟨hu, by simp [hv, this]⟩
      · exact Or.inr ⟨hu, hv⟩
    rcases hpair with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · left; rw [← ofC_c1_c2 y, ← ofC_c1_c2 x, hu, hv]
    · right; rw [← ofC_c1_c2 y, ← ofC_c1_c2 (-x), c1_neg, c2_neg, hu, hv]
  · rintro (rfl | rfl)
    · rfl
    · simp only [rawProj1, c1_neg, c2_neg, Complex.normSq_neg, even_two.neg_pow,
        (show Even 4 by decide).neg_pow, neg_mul_neg]

/-! ### Cyclic orthogonal groups `G2 = {1, -1}` and `G4 = ⟨γ⟩` -/

def gammaMat : Mat := !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

lemma gamma_sq : gammaMat * gammaMat = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gammaMat, Matrix.mul_apply, Fin.sum_univ_four]

lemma gamma_orth : gammaMatᵀ * gammaMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gammaMat, Matrix.mul_apply, Fin.sum_univ_four]

def negOneUnit : Matˣ := ⟨-1, -1, by simp, by simp⟩
def gammaUnit : Matˣ := ⟨gammaMat, gammaMatᵀ,
  mul_eq_one_comm.mp gamma_orth, gamma_orth⟩

def G2 : Subgroup Matˣ := Subgroup.zpowers negOneUnit
def G4 : Subgroup Matˣ := Subgroup.zpowers gammaUnit

lemma gamma_pow_cases (n : ℤ) :
    (gammaUnit ^ n).val = 1 ∨ (gammaUnit ^ n).val = gammaMat ∨
    (gammaUnit ^ n).val = -1 ∨ (gammaUnit ^ n).val = -gammaMat := by
  have h2 : gammaUnit ^ (2 : ℕ) = negOneUnit := by
    apply Units.ext; simp [sq, gammaUnit, negOneUnit, gamma_sq]
  have h4 : gammaUnit ^ (4 : ℕ) = 1 := by
    have : gammaUnit ^ (4 : ℕ) = gammaUnit ^ (2 : ℕ) * gammaUnit ^ (2 : ℕ) := by
      simp [pow_succ, mul_assoc]
    rw [this, h2]; apply Units.ext; simp [negOneUnit]
  have hmod : gammaUnit ^ n = gammaUnit ^ (n % 4).toNat := by
    conv_lhs => rw [← Int.emod_add_mul_ediv n 4]
    rw [zpow_add, zpow_mul, show gammaUnit ^ (4 : ℤ) = 1 from by exact_mod_cast h4, one_zpow,
      mul_one]
    have hnn : 0 ≤ n % 4 := Int.emod_nonneg n (by norm_num)
    rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
  rw [hmod]
  have hlt : (n % 4).toNat < 4 := by
    have := Int.emod_lt_of_pos n (by norm_num : (0 : ℤ) < 4)
    have := Int.emod_nonneg n (by norm_num : (4 : ℤ) ≠ 0)
    omega
  interval_cases (n % 4).toNat
  · left; rfl
  · right; left; simp [gammaUnit]
  · right; right; left; rw [h2]; rfl
  · right; right; right; rw [pow_succ, h2]; simp [negOneUnit, gammaUnit]

lemma G2_cases (A : G2) : (A.val.val : Mat) = 1 ∨ (A.val.val : Mat) = -1 := by
  rcases Subgroup.mem_zpowers_iff.mp A.2 with ⟨n, hn⟩
  have : (negOneUnit ^ n).val = 1 ∨ (negOneUnit ^ n).val = -1 := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left; rw [← two_mul, zpow_mul]
      have : negOneUnit ^ (2 : ℤ) = 1 := by apply Units.ext; simp [negOneUnit, sq]
      rw [this, one_zpow]; rfl
    · right; rw [zpow_add, zpow_one, zpow_mul]
      have : negOneUnit ^ (2 : ℤ) = 1 := by apply Units.ext; simp [negOneUnit, sq]
      rw [this, one_zpow, one_mul]; rfl
  simpa [← hn] using this

lemma G2_finite : Finite G2 := by
  let S : Set Matˣ := {1, negOneUnit}
  have hf : Finite S := Set.toFinite S
  refine Finite.of_injective (β := S) (fun A : G2 => ⟨A.1, ?_⟩)
    (fun a b h => Subtype.ext (congrArg (fun u : S => u.1) h))
  rcases G2_cases A with h | h
  · left; exact Units.ext h
  · right; exact Units.ext h

lemma G4_finite : Finite G4 := by
  let S : Set Matˣ := {1, gammaUnit, negOneUnit, negOneUnit * gammaUnit}
  have hf : Finite S := Set.toFinite S
  refine Finite.of_injective (β := S) (fun A : G4 => ⟨A.1, ?_⟩)
    (fun a b h => Subtype.ext (congrArg (fun u : S => u.1) h))
  rcases Subgroup.mem_zpowers_iff.mp A.2 with ⟨n, hn⟩
  rcases gamma_pow_cases n with h | h | h | h <;> rw [← hn]
  · exact Or.inl (Units.ext h)
  · exact Or.inr (Or.inl (Units.ext h))
  · exact Or.inr (Or.inr (Or.inl (Units.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Units.ext (by simpa [negOneUnit, gammaUnit] using h))))

lemma G2_nontrivial : Nontrivial G2 := by
  refine ⟨⟨1, one_mem _⟩, ⟨negOneUnit, Subgroup.mem_zpowers _⟩, fun h => ?_⟩
  have h00 : (1 : Mat) 0 0 = (-1 : Mat) 0 0 :=
    congrFun (congrFun (congrArg (fun a : G2 => a.val.val) h) 0) 0
  simp at h00; norm_num at h00

lemma G4_free (A : G4) (x : V) (hx : x ≠ 0) (hfix : A.val.val *ᵥ x = x) : A = 1 := by
  apply Subtype.ext; apply Units.ext
  rcases Subgroup.mem_zpowers_iff.mp A.2 with ⟨n, hn⟩
  rcases gamma_pow_cases n with h | h | h | h <;> rw [← hn] at hfix ⊢
  · exact h
  · exfalso; apply hx; rw [h] at hfix
    have h0 := congrFun hfix 0; have h1 := congrFun hfix 1
    have h2 := congrFun hfix 2; have h3 := congrFun hfix 3
    simp [gammaMat, mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2 h3
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Pi.zero_apply] <;> linarith
  · exfalso; apply hx; rw [h, neg_mulVec, one_mulVec] at hfix
    ext i; have hi : -x i = x i := congrFun hfix i; simp only [Pi.zero_apply]; linarith
  · exfalso; apply hx; rw [h] at hfix
    have h0 := congrFun hfix 0; have h1 := congrFun hfix 1
    have h2 := congrFun hfix 2; have h3 := congrFun hfix 3
    simp [gammaMat, mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2 h3
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Pi.zero_apply] <;> linarith

lemma G2_free (A : G2) (x : V) (hx : x ≠ 0) (hfix : A.val.val *ᵥ x = x) : A = 1 := by
  apply Subtype.ext; apply Units.ext
  rcases G2_cases A with h | h
  · exact h
  · exfalso; apply hx; rw [h, neg_mulVec, one_mulVec] at hfix
    ext i; have hi : -x i = x i := congrFun hfix i; simp only [Pi.zero_apply]; linarith

lemma c1_gamma (z : V) : c1 (gammaMat *ᵥ z) = Complex.I * c1 z := by
  apply Complex.ext <;> simp [c1, gammaMat, mulVec, dotProduct, Fin.sum_univ_four]

lemma c2_gamma (z : V) : c2 (gammaMat *ᵥ z) = -Complex.I * c2 z := by
  apply Complex.ext <;> simp [c2, gammaMat, mulVec, dotProduct, Fin.sum_univ_four]

lemma rawProjInf_eq_iff (z w : V) :
    rawProjInf z = rawProjInf w ↔ ∃ A : G4, A.val.val *ᵥ z = w := by
  have hact : ∀ k : Fin 4, c1 ((gammaUnit ^ (k : ℕ)).val *ᵥ z) = Complex.I ^ (k : ℕ) * c1 z ∧
      c2 ((gammaUnit ^ (k : ℕ)).val *ᵥ z) = (-Complex.I) ^ (k : ℕ) * c2 z := by
    intro k; fin_cases k
    · simp
    · simp [gammaUnit, c1_gamma, c2_gamma]
    · have : (gammaUnit ^ (2 : ℕ)).val = (-1 : Mat) := by simp [sq, gammaUnit, gamma_sq]
      change c1 ((gammaUnit ^ (2 : ℕ)).val *ᵥ z) = Complex.I ^ 2 * c1 z ∧
        c2 ((gammaUnit ^ (2 : ℕ)).val *ᵥ z) = (-Complex.I) ^ 2 * c2 z
      rw [this, neg_mulVec, one_mulVec, c1_neg, c2_neg]; simp
    · have : (gammaUnit ^ (3 : ℕ)).val = -gammaMat := by simp [pow_succ, gammaUnit, gamma_sq]
      change c1 ((gammaUnit ^ (3 : ℕ)).val *ᵥ z) = Complex.I ^ 3 * c1 z ∧
        c2 ((gammaUnit ^ (3 : ℕ)).val *ᵥ z) = (-Complex.I) ^ 3 * c2 z
      rw [this, neg_mulVec, c1_neg, c2_neg, c1_gamma, c2_gamma]
      simp [pow_succ]
  have fourth : ∀ a b : ℂ, b ^ 4 = a ^ 4 → ∃ k : Fin 4, b = Complex.I ^ (k : ℕ) * a := by
    intro a b hab
    have hfac : (b ^ 2 - a ^ 2) * (b ^ 2 + a ^ 2) = 0 := by linear_combination hab
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h1) with h | h
      · exact ⟨0, by simpa using h⟩
      · exact ⟨2, by simpa using h⟩
    · have h2' : b ^ 2 = (Complex.I * a) ^ 2 := by
        rw [mul_pow, Complex.I_sq]; linear_combination h2
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2' with h | h
      · exact ⟨1, by simpa using h⟩
      · exact ⟨3, by simpa [pow_succ, neg_mul] using h⟩
  constructor
  · intro h
    have hi := congrFun h
    have hz14 : c1 w ^ 4 = c1 z ^ 4 := (Complex.ext (hi 3) (hi 4)).symm
    have hz24 : c2 w ^ 4 = c2 z ^ 4 := (Complex.ext (hi 5) (hi 6)).symm
    have hprod : c1 w * c2 w = c1 z * c2 z := (Complex.ext (hi 7) (hi 8)).symm
    obtain ⟨k, hk⟩ := fourth (c1 z) (c1 w) hz14
    obtain ⟨m, hm⟩ := fourth (c2 z) (c2 w) hz24
    by_cases h1 : c1 z = 0
    · let r : Fin 4 := -m
      refine ⟨⟨gammaUnit ^ (r : ℕ), pow_mem (Subgroup.mem_zpowers gammaUnit) (r : ℕ)⟩, ?_⟩
      rw [← ofC_c1_c2 (_ *ᵥ z), ← ofC_c1_c2 w, (hact r).1, (hact r).2, hk, hm, h1]
      congr 1; · simp
      · by_cases h2 : c2 z = 0
        · simp [h2]
        · congr 1; dsimp only [r]
          fin_cases m
          · rfl
          · change (-Complex.I) ^ 3 = Complex.I ^ 1; simp [pow_succ]
          · change (-Complex.I) ^ 2 = Complex.I ^ 2; simp
          · change (-Complex.I) ^ 1 = Complex.I ^ 3; simp [pow_succ]
    · refine ⟨⟨gammaUnit ^ (k : ℕ), pow_mem (Subgroup.mem_zpowers gammaUnit) (k : ℕ)⟩, ?_⟩
      rw [← ofC_c1_c2 (_ *ᵥ z), ← ofC_c1_c2 w, (hact k).1, (hact k).2, hk, hm]
      congr 1
      by_cases h2 : c2 z = 0
      · simp [h2]
      · have hkm : Complex.I ^ (k : ℕ) * Complex.I ^ (m : ℕ) = 1 := by
          have hnz : c1 z * c2 z ≠ 0 := mul_ne_zero h1 h2
          apply mul_right_cancel₀ hnz
          calc Complex.I ^ (k : ℕ) * Complex.I ^ (m : ℕ) * (c1 z * c2 z)
              = c1 w * c2 w := by rw [hk, hm]; ring
            _ = 1 * (c1 z * c2 z) := by rw [hprod, one_mul]
        congr 1
        fin_cases k <;> fin_cases m <;> simp [pow_succ, Complex.ext_iff] at hkm ⊢ <;>
          norm_num at hkm
  · rintro ⟨A, rfl⟩
    have hgam : ∀ u : V, rawProjInf (gammaMat *ᵥ u) = rawProjInf u := fun u => by
      have hconj : starRingEnd ℂ ((Complex.I * c1 u) ^ 2) * (-Complex.I * c2 u) ^ 2 =
          starRingEnd ℂ (c1 u ^ 2) * c2 u ^ 2 := by
        rw [mul_pow, mul_pow, Complex.I_sq, neg_sq, Complex.I_sq]; simp
      have h14 : (Complex.I * c1 u) ^ 4 = c1 u ^ 4 := by
        rw [mul_pow, show Complex.I ^ 4 = 1 from by simp [pow_succ], one_mul]
      have h24 : (-Complex.I * c2 u) ^ 4 = c2 u ^ 4 := by
        rw [mul_pow, show (-Complex.I) ^ 4 = 1 from by simp [pow_succ], one_mul]
      have h12 : (Complex.I * c1 u) * (-Complex.I * c2 u) = c1 u * c2 u := by
        calc _ = -(Complex.I ^ 2) * (c1 u * c2 u) := by ring
          _ = _ := by simp
      simp only [rawProjInf, c1_gamma, c2_gamma, map_mul, Complex.normSq_I, Complex.normSq_neg,
        one_mul, hconj, h14, h24, h12]
    rcases Subgroup.mem_zpowers_iff.mp A.2 with ⟨n, hn⟩
    rw [← hn]
    rcases gamma_pow_cases n with h | h | h | h <;> rw [h]
    · simp
    · exact (hgam z).symm
    · have := (hgam (gammaMat *ᵥ z)).trans (hgam z)
      rw [mulVec_mulVec, gamma_sq] at this; exact this.symm
    · have := (hgam (gammaMat *ᵥ (gammaMat *ᵥ z))).trans ((hgam (gammaMat *ᵥ z)).trans (hgam z))
      rw [mulVec_mulVec, mulVec_mulVec, gamma_sq, neg_mul, Matrix.one_mul] at this
      exact this.symm

/-! ### Orbifold topological space `M ⊂ Fin 9 → ℝ` and openness of chart projections -/

def MSet : Set P9 := Set.range rawProj1 ∪ Set.range rawProj2
abbrev M := {p : P9 // p ∈ MSet}

noncomputable def proj1 (x : V) : M := ⟨rawProj1 x, Or.inl ⟨x, rfl⟩⟩
noncomputable def proj2 (x : V) : M := ⟨rawProj2 x, Or.inr ⟨x, rfl⟩⟩
noncomputable def projInf (z : V) : M :=
  if h : 1 < radius z then
    ⟨rawProjInf z, by
      by_cases h1 : c1 z = 0
      · have h2 : c2 z ≠ 0 := by
          intro h2
          have : z = 0 := by rw [← ofC_c1_c2 z, h1, h2]; ext i; fin_cases i <;> rfl
          subst this; simp [radius, dotProduct] at h; linarith
        exact Or.inr ⟨phiInf2 z, (rawProjInf_eq2 h2).symm⟩
      · exact Or.inl ⟨phiInf1 z, (rawProjInf_eq1 h1).symm⟩⟩
  else proj1 0

instance : ConnectedSpace M := by
  have hconn : IsConnected MSet :=
    ⟨⟨rawProj1 0, Or.inl ⟨0, rfl⟩⟩,
      (isPreconnected_range rawProj1_cont).union'
        ⟨rawProj1 (ofC 1 0), ⟨ofC 1 0, rfl⟩,
          ⟨phi12 (ofC 1 0), rawProj1_phi12 (by simp [c1_ofC])⟩⟩
        (isPreconnected_range rawProj2_cont)⟩
  exact Subtype.connectedSpace hconn

lemma MSet_mem_range1 {p : P9} (hp : p ∈ MSet) (h2 : -1 < p 2) : ∃ x : V, rawProj1 x = p := by
  rcases hp with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact ⟨x, rfl⟩
  · have hy : c1 y ≠ 0 := by
      intro hy0; simp [rawProj2, swapP9, rawProj1, mkP9, hy0] at h2
    refine ⟨phi12 y, ?_⟩
    simpa only [rawProj2, swapP9_invol] using congrArg swapP9 (rawProj1_phi12 hy)

lemma openMap_proj1 : IsOpenMap (fun x : (Set.univ : Set V) => proj1 x.val) := by
  rw [isOpenMap_iff_nhds_le]
  rintro ⟨x, _⟩ s hs
  rw [Filter.mem_map] at hs
  obtain ⟨U, hUs, hUo, hxU⟩ := mem_nhds_iff.mp hs
  let W : Set V := {z | (⟨z, trivial⟩ : (Set.univ : Set V)) ∈ U}
  have hWo : IsOpen W := hUo.preimage (continuous_id.subtype_mk _)
  have hxW : x ∈ W := hxU
  -- Show `{q : M | q ∈ proj1 '' W}` is a neighborhood of `proj1 x` by compactness of preimages
  by_contra hnot
  rw [Metric.mem_nhds_iff] at hnot
  push Not at hnot
  have hseq : ∀ n : ℕ, ∃ q : M, dist q (proj1 x) < 1 / ((n : ℝ) + 1) ∧
      q ∉ (fun z : (Set.univ : Set V) => proj1 z.val) '' U := fun n => by
    obtain ⟨q, hqd, hqn⟩ := Set.not_subset.mp (hnot (1 / ((n : ℝ) + 1)) (by positivity))
    exact ⟨q, hqd, by rintro ⟨u, hu, rfl⟩; exact hqn (hUs hu)⟩
  choose q hqd hqn using hseq
  have hqt : Filter.Tendsto q Filter.atTop (nhds (proj1 x)) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ => dist_nonneg)
      (fun n => (hqd n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hp2x : -1 < (rawProj1 x) 2 := by
    have hd : 0 < 1 + Complex.normSq (c1 x) ^ 2 := by positivity
    change -1 < (1 - Complex.normSq (c1 x) ^ 2) / (1 + Complex.normSq (c1 x) ^ 2)
    rw [lt_div_iff₀ hd]; linarith
  let δ : ℝ := ((rawProj1 x) 2 + 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hq_coord : ∀ i : Fin 9, Filter.Tendsto (fun n => (q n).val i) Filter.atTop
      (nhds (rawProj1 x i)) := fun i =>
    ((continuous_apply i).comp continuous_subtype_val).continuousAt.tendsto.comp hqt
  have hev2 : ∀ᶠ n in Filter.atTop, -1 + δ < (q n).val 2 :=
    (hq_coord 2).eventually (Ioi_mem_nhds (by dsimp [δ]; linarith))
  have hev3 : ∀ᶠ n in Filter.atTop, |(q n).val 3| < |rawProj1 x 3| + 1 :=
    (hq_coord 3).abs.eventually (Iio_mem_nhds (by linarith))
  have hev4 : ∀ᶠ n in Filter.atTop, |(q n).val 4| < |rawProj1 x 4| + 1 :=
    (hq_coord 4).abs.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev2.and (hev3.and hev4))
  have hex : ∀ n, ∃ z : V, rawProj1 z = (q (n + N)).val := fun n =>
    MSet_mem_range1 (q (n + N)).2 (by linarith [(hN (n + N) (by omega)).1])
  choose z hz using hex
  let B : ℝ := Real.sqrt (2 / δ) + Real.sqrt (|rawProj1 x 3| + |rawProj1 x 4| + 2) + 1
  have hz_mem : ∀ n, z n ∈ Metric.closedBall (0 : V) B := fun n => by
    obtain ⟨h2n, h3n, h4n⟩ := hN (n + N) (by omega)
    rw [← hz n] at h2n h3n h4n
    have hd : 0 < 1 + Complex.normSq (c1 (z n)) ^ 2 := by positivity
    change -1 + δ < (1 - Complex.normSq (c1 (z n)) ^ 2) / (1 + Complex.normSq (c1 (z n)) ^ 2) at h2n
    rw [lt_div_iff₀ hd] at h2n
    have hnu4 : Complex.normSq (c1 (z n)) ^ 2 ≤ 2 / δ := by
      rw [le_div_iff₀ hδ]; nlinarith [Complex.normSq_nonneg (c1 (z n))]
    have hnu : Complex.normSq (c1 (z n)) ≤ 2 / δ + 1 := by
      nlinarith [sq_nonneg (Complex.normSq (c1 (z n)) - 1), hnu4]
    have hnv2 : Complex.normSq (c2 (z n)) ^ 2 ≤ (|rawProj1 x 3| + |rawProj1 x 4| + 2) ^ 2 := by
      have hr : (c2 (z n) ^ 2).re = rawProj1 (z n) 3 := rfl
      have hi : (c2 (z n) ^ 2).im = rawProj1 (z n) 4 := rfl
      rw [← map_pow, Complex.normSq_apply, hr, hi]
      nlinarith [abs_nonneg (rawProj1 (z n) 3), abs_nonneg (rawProj1 (z n) 4),
        sq_abs (rawProj1 (z n) 3), sq_abs (rawProj1 (z n) 4)]
    have hnv : Complex.normSq (c2 (z n)) ≤ |rawProj1 x 3| + |rawProj1 x 4| + 2 := by
      nlinarith [Complex.normSq_nonneg (c2 (z n)),
        abs_nonneg (rawProj1 x 3), abs_nonneg (rawProj1 x 4)]
    rw [normSq_c1] at hnu; rw [normSq_c2] at hnv
    have hB : 0 ≤ B := by positivity
    have hBu : 2 / δ + 1 ≤ B ^ 2 := by
      have : Real.sqrt (2 / δ) + 1 ≤ B := by dsimp [B]; linarith [Real.sqrt_nonneg (|rawProj1 x 3| + |rawProj1 x 4| + 2)]
      nlinarith [Real.sq_sqrt (show 0 ≤ 2 / δ by positivity), Real.sqrt_nonneg (2 / δ)]
    have hBv : |rawProj1 x 3| + |rawProj1 x 4| + 2 ≤ B ^ 2 := by
      have : Real.sqrt (|rawProj1 x 3| + |rawProj1 x 4| + 2) ≤ B := by
        dsimp [B]; linarith [Real.sqrt_nonneg (2 / δ)]
      nlinarith [Real.sq_sqrt (show 0 ≤ |rawProj1 x 3| + |rawProj1 x 4| + 2 by positivity),
        Real.sqrt_nonneg (|rawProj1 x 3| + |rawProj1 x 4| + 2)]
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hB]
    intro i; rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) hB, sq_abs]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      nlinarith [sq_nonneg (z n 0), sq_nonneg (z n 1), sq_nonneg (z n 2), sq_nonneg (z n 3)]
  obtain ⟨z0, _, φ, hφ, hzφ⟩ :=
    (isCompact_closedBall (0 : V) B).tendsto_subseq hz_mem
  have hpz0 : rawProj1 z0 = rawProj1 x := by
    have h1 : Filter.Tendsto (rawProj1 ∘ z ∘ φ) Filter.atTop (nhds (rawProj1 z0)) :=
      rawProj1_cont.continuousAt.tendsto.comp hzφ
    have h2 : Filter.Tendsto (rawProj1 ∘ z ∘ φ) Filter.atTop (nhds (rawProj1 x)) := by
      have heq : rawProj1 ∘ z ∘ φ = fun k => (q (φ k + N)).val := funext fun k => hz (φ k)
      rw [heq]
      exact ((Filter.tendsto_add_atTop_iff_nat N).mpr
        (continuous_subtype_val.continuousAt.tendsto.comp hqt)).comp hφ.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  let sgn : ℝ := if z0 = x then 1 else -1
  have hlim : Filter.Tendsto (fun k => sgn • z (φ k)) Filter.atTop (nhds x) := by
    by_cases hzx : z0 = x
    · simp only [sgn, hzx, ↓reduceIte, one_smul]; rw [← hzx]; exact hzφ
    · have hneg := ((rawProj1_eq_iff x z0).mp hpz0.symm).resolve_left hzx
      have hx0 : x = -z0 := by rw [hneg, neg_neg]
      simp only [sgn, hzx, ↓reduceIte, neg_one_smul]; rw [hx0]; exact hzφ.neg
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hlim.eventually (hWo.mem_nhds hxW))
  apply hqn (φ K + N)
  refine ⟨⟨sgn • z (φ K), trivial⟩, hK K le_rfl, Subtype.ext ?_⟩
  rw [← hz (φ K)]; change rawProj1 (sgn • z (φ K)) = rawProj1 (z (φ K))
  by_cases hs : z0 = x
  · simp [sgn, hs]
  · simp only [sgn, hs, ↓reduceIte, neg_one_smul]
    exact ((rawProj1_eq_iff (z (φ K)) (-z (φ K))).mpr (Or.inr rfl)).symm

lemma swapM_mem {p : P9} (hp : p ∈ MSet) : swapP9 p ∈ MSet := by
  rcases hp with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact Or.inr ⟨x, rfl⟩
  · exact Or.inl ⟨x, (swapP9_invol _).symm⟩

def swapHomeo : M ≃ₜ M where
  toFun q := ⟨swapP9 q.1, swapM_mem q.2⟩
  invFun q := ⟨swapP9 q.1, swapM_mem q.2⟩
  left_inv q := Subtype.ext (swapP9_invol q.1)
  right_inv q := Subtype.ext (swapP9_invol q.1)
  continuous_toFun := (swapP9_cont.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (swapP9_cont.comp continuous_subtype_val).subtype_mk _

lemma openMap_proj2 : IsOpenMap (fun x : (Set.univ : Set V) => proj2 x.val) :=
  swapHomeo.isOpenMap.comp openMap_proj1

lemma rawProjInf_norm_sum (z : V) :
    Real.sqrt (Real.sqrt (rawProjInf z 3 ^ 2 + rawProjInf z 4 ^ 2)) +
      Real.sqrt (Real.sqrt (rawProjInf z 5 ^ 2 + rawProjInf z 6 ^ 2)) =
    dotProduct z z := by
  have h1 : Real.sqrt (rawProjInf z 3 ^ 2 + rawProjInf z 4 ^ 2) = Complex.normSq (c1 z) ^ 2 := by
    have : rawProjInf z 3 ^ 2 + rawProjInf z 4 ^ 2 = Complex.normSq (c1 z ^ 4) := by
      simp [rawProjInf, mkP9, Complex.normSq_apply, sq]
    rw [this, map_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
      Real.sqrt_sq (by positivity)]
  have h2 : Real.sqrt (rawProjInf z 5 ^ 2 + rawProjInf z 6 ^ 2) = Complex.normSq (c2 z) ^ 2 := by
    have : rawProjInf z 5 ^ 2 + rawProjInf z 6 ^ 2 = Complex.normSq (c2 z ^ 4) := by
      simp [rawProjInf, mkP9, Complex.normSq_apply, sq]
    rw [this, map_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
      Real.sqrt_sq (by positivity)]
  rw [h1, h2, Real.sqrt_sq (Complex.normSq_nonneg _), Real.sqrt_sq (Complex.normSq_nonneg _),
    normSq_c1, normSq_c2]
  simp [dotProduct, Fin.sum_univ_four]; ring

lemma MSet_mem_rangeInf {p : P9} (hp : p ∈ MSet)
    (hr : 1 < Real.sqrt (Real.sqrt (p 3 ^ 2 + p 4 ^ 2)) +
      Real.sqrt (Real.sqrt (p 5 ^ 2 + p 6 ^ 2))) :
    ∃ z : V, 1 < radius z ∧ rawProjInf z = p := by
  have sqrtC : ∀ w : ℂ, ∃ s : ℂ, s ^ 2 = w := fun w => by
    let r := ‖w‖
    have hr2 : w.re ^ 2 + w.im ^ 2 = r ^ 2 := by
      simpa [r, Complex.normSq_apply, sq] using Complex.normSq_eq_norm_sq w
    have hr_ge : |w.re| ≤ r := by
      rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg w), sq_abs]; nlinarith [sq_nonneg w.im]
    have ha : 0 ≤ (r + w.re) / 2 := by linarith [(abs_le.mp hr_ge).1]
    have hb : 0 ≤ (r - w.re) / 2 := by linarith [(abs_le.mp hr_ge).2]
    let b := (if 0 ≤ w.im then (1 : ℝ) else -1) * Real.sqrt ((r - w.re) / 2)
    refine ⟨⟨Real.sqrt ((r + w.re) / 2), b⟩, Complex.ext ?_ ?_⟩
    · have hb2 : b ^ 2 = (r - w.re) / 2 := by
        dsimp [b]
        by_cases h : 0 ≤ w.im <;> simp only [h, ↓reduceIte, one_mul, neg_one_mul, neg_sq, Real.sq_sqrt hb]
      simp only [sq, Complex.mul_re]; nlinarith [Real.sq_sqrt ha, hb2]
    · simp only [sq, Complex.mul_im]
      have hab : Real.sqrt ((r + w.re) / 2) * Real.sqrt ((r - w.re) / 2) = |w.im| / 2 := by
        rw [← Real.sqrt_mul ha, show (r + w.re) / 2 * ((r - w.re) / 2) = (w.im / 2) ^ 2 by nlinarith,
          Real.sqrt_sq_eq_abs, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      dsimp [b]
      by_cases h : 0 ≤ w.im
      · simp only [h, ↓reduceIte, one_mul]; linarith [hab, abs_of_nonneg h]
      · simp only [h, ↓reduceIte, neg_one_mul]; push Not at h; linarith [hab, abs_of_neg h]
  have from1 : ∀ x : V, c2 x ≠ 0 → ∃ z : V, rawProjInf z = rawProj1 x := fun x hv => by
    obtain ⟨z1, hz1⟩ := sqrtC (c2 x)
    have hz10 : z1 ≠ 0 := fun h => hv (by rw [← hz1, h, zero_pow two_ne_zero])
    refine ⟨ofC z1 (c1 x * z1), ?_⟩
    rw [rawProjInf_eq1 (by simpa [c1_ofC] using hz10)]
    congr 1; simp [phiInf1, c1_ofC, c2_ofC, hz1, mul_div_cancel_right₀ _ hz10, ofC_c1_c2]
  have hv_of : ∀ x : V, rawProj1 x = p → c2 x ≠ 0 := fun x hx hv0 => by
    rw [← hx] at hr; simp [rawProj1, mkP9, hv0] at hr; linarith
  have hex : ∃ z : V, rawProjInf z = p := by
    rcases hp with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact from1 x (hv_of x rfl)
    · have hv0 : c2 y ≠ 0 := fun h0 => by simp [rawProj2, swapP9, rawProj1, mkP9, h0] at hr; linarith
      obtain ⟨z2, hz2⟩ := sqrtC (-c2 y)
      have hz20 : z2 ≠ 0 := fun h => hv0 (by
        have : -c2 y = 0 := by rw [← hz2, h, zero_pow two_ne_zero]
        exact neg_eq_zero.mp this)
      refine ⟨ofC (c1 y * z2) z2, ?_⟩
      rw [rawProjInf_eq2 (by simpa [c2_ofC] using hz20)]
      congr 1; simp [phiInf2, c1_ofC, c2_ofC, hz2, mul_div_cancel_right₀ _ hz20, ofC_c1_c2]
  rcases hex with ⟨z, rfl⟩
  refine ⟨z, ?_, rfl⟩
  rw [rawProjInf_norm_sum] at hr
  rw [radius, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hr

lemma openMap_projInf : IsOpenMap (fun z : {z : V | 1 < radius z} => projInf z.val) := by
  have hcont : ContinuousOn rawProjInf {z : V | 1 < radius z} := by
    have hc1 : Continuous c1 := by
      have : c1 = fun x : V => (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := by
        ext x : 1; apply Complex.ext <;> simp [c1]
      rw [this]; fun_prop
    have hc2 : Continuous c2 := by
      have : c2 = fun x : V => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I := by
        ext x : 1; apply Complex.ext <;> simp [c2]
      rw [this]; fun_prop
    have hd : ∀ z ∈ {z : V | 1 < radius z},
        Complex.normSq (c1 z) ^ 2 + Complex.normSq (c2 z) ^ 2 ≠ 0 := fun z hz => by
      have h1 : 1 < dotProduct z z := by
        have hnn : 0 ≤ dotProduct z z := Finset.sum_nonneg fun i _ => mul_self_nonneg _
        have : 1 < Real.sqrt (dotProduct z z) := hz
        nlinarith [Real.sq_sqrt hnn]
      have hsum : Complex.normSq (c1 z) + Complex.normSq (c2 z) = dotProduct z z := by
        rw [normSq_c1, normSq_c2]; simp [dotProduct, Fin.sum_univ_four]; ring
      intro h0
      nlinarith [sq_nonneg (Complex.normSq (c1 z)), sq_nonneg (Complex.normSq (c2 z)),
        sq_nonneg (Complex.normSq (c1 z) - Complex.normSq (c2 z))]
    refine continuousOn_pi.mpr fun i => ?_
    fin_cases i <;> simp only [rawProjInf, mkP9, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      fun_prop (disch := intro z hz; exact hd z hz)
  rw [isOpenMap_iff_nhds_le]
  rintro ⟨z, hz⟩ s hs
  rw [Filter.mem_map] at hs
  obtain ⟨U, hUs, hUo, hzU⟩ := mem_nhds_iff.mp hs
  have hDo : IsOpen {w : V | 1 < radius w} :=
    isOpen_lt continuous_const (Real.continuous_sqrt.comp (by
      have : (fun w : V => dotProduct w w) = fun w => ∑ i, w i * w i := rfl
      rw [this]; fun_prop))
  let W : Set V := {w | ∃ hw : 1 < radius w, (⟨w, hw⟩ : {w : V | 1 < radius w}) ∈ U}
  have hWo : IsOpen W := by
    obtain ⟨O, hOo, rfl⟩ := isOpen_induced_iff.mp hUo
    convert hDo.inter hOo using 1; ext w; simp [W]
  have hzW : z ∈ W := ⟨hz, hzU⟩
  by_contra hnot
  rw [Metric.mem_nhds_iff] at hnot; push Not at hnot
  have hseq : ∀ n : ℕ, ∃ q : M, dist q (projInf z) < 1 / ((n : ℝ) + 1) ∧
      q ∉ (fun w : {w : V | 1 < radius w} => projInf w.val) '' U := fun n => by
    obtain ⟨q, hqd, hqn⟩ := Set.not_subset.mp (hnot (1 / ((n : ℝ) + 1)) (by positivity))
    exact ⟨q, hqd, by rintro ⟨u, hu, rfl⟩; exact hqn (hUs hu)⟩
  choose q hqd hqn using hseq
  have hqt : Filter.Tendsto q Filter.atTop (nhds (projInf z)) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ => dist_nonneg)
      (fun n => (hqd n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  let radFn (p : P9) : ℝ :=
    Real.sqrt (Real.sqrt (p 3 ^ 2 + p 4 ^ 2)) + Real.sqrt (Real.sqrt (p 5 ^ 2 + p 6 ^ 2))
  have hrad_cont : Continuous radFn := by unfold radFn; fun_prop
  have hpz_val : (projInf z).val = rawProjInf z := by
    have hz' : 1 < radius z := hz; rw [projInf, dif_pos hz']
  have hrz : 1 < radFn (projInf z).val := by
    rw [hpz_val]; dsimp [radFn]; rw [rawProjInf_norm_sum]
    have hnn : 0 ≤ dotProduct z z := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have : 1 < Real.sqrt (dotProduct z z) := hz
    nlinarith [Real.sq_sqrt hnn]
  have hrad_t : Filter.Tendsto (fun n => radFn (q n).val) Filter.atTop
      (nhds (radFn (projInf z).val)) :=
    (hrad_cont.comp continuous_subtype_val).continuousAt.tendsto.comp hqt
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((hrad_t.eventually (Ioi_mem_nhds hrz)).and
      (hrad_t.eventually (Iio_mem_nhds (by linarith : radFn (projInf z).val < radFn (projInf z).val + 1))))
  have hex : ∀ n, ∃ w : V, 1 < radius w ∧ rawProjInf w = (q (n + N)).val := fun n =>
    MSet_mem_rangeInf (q (n + N)).2 (hN (n + N) (by omega)).1
  choose w hwr hwq using hex
  let B : ℝ := Real.sqrt (radFn (projInf z).val + 1) + 1
  have hw_mem : ∀ n, w n ∈ Metric.closedBall (0 : V) B := fun n => by
    have hlt := (hN (n + N) (by omega)).2
    rw [← hwq n] at hlt; dsimp [radFn] at hlt; rw [rawProjInf_norm_sum] at hlt
    have hB : 0 ≤ B := by
      have : 0 ≤ radFn (projInf z).val + 1 := by linarith
      positivity
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hB]
    intro i; rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) hB, sq_abs]
    have hwi : w n i ^ 2 ≤ dotProduct (w n) (w n) := by
      simp only [dotProduct, Fin.sum_univ_four]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
        nlinarith [sq_nonneg (w n 0), sq_nonneg (w n 1), sq_nonneg (w n 2), sq_nonneg (w n 3)]
    have hB2 : radFn (projInf z).val + 1 ≤ B ^ 2 := by
      have h0 : 0 ≤ radFn (projInf z).val + 1 := by linarith
      dsimp [B]; nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg (radFn (projInf z).val + 1)]
    linarith
  obtain ⟨w0, _, φ, hφ, hwφ⟩ := (isCompact_closedBall (0 : V) B).tendsto_subseq hw_mem
  have hw0r : 1 < radius w0 := by
    have hdt : Filter.Tendsto (fun k => dotProduct (w (φ k)) (w (φ k))) Filter.atTop
        (nhds (dotProduct w0 w0)) := by
      have hc : Continuous (fun u : V => dotProduct u u) := by
        change Continuous fun u : V => ∑ i, u i * u i; fun_prop
      exact hc.continuousAt.tendsto.comp hwφ
    have hdeq : (fun k => dotProduct (w (φ k)) (w (φ k))) = fun k => radFn (q (φ k + N)).val := by
      ext k; rw [← hwq (φ k)]; exact (rawProjInf_norm_sum _).symm
    rw [hdeq] at hdt
    have hd0 : dotProduct w0 w0 = radFn (projInf z).val :=
      tendsto_nhds_unique hdt (((Filter.tendsto_add_atTop_iff_nat N).mpr hrad_t).comp hφ.tendsto_atTop)
    rw [radius, hd0, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hrz
  have hpw0 : rawProjInf w0 = rawProjInf z := by
    have h1 := (hcont.continuousAt (hDo.mem_nhds hw0r)).tendsto.comp hwφ
    have h2 : Filter.Tendsto (rawProjInf ∘ w ∘ φ) Filter.atTop (nhds (rawProjInf z)) := by
      have heq : rawProjInf ∘ w ∘ φ = fun k => (q (φ k + N)).val := funext fun k => hwq (φ k)
      rw [heq, ← hpz_val]
      exact ((Filter.tendsto_add_atTop_iff_nat N).mpr
        (continuous_subtype_val.continuousAt.tendsto.comp hqt)).comp hφ.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  obtain ⟨A, hA⟩ := (rawProjInf_eq_iff w0 z).mp hpw0
  have hlim : Filter.Tendsto (fun k => A.val.val *ᵥ w (φ k)) Filter.atTop (nhds z) := by
    rw [← hA]
    have hc : Continuous (fun u : V => A.val.val *ᵥ u) := by
      refine continuous_pi fun i => ?_; simp only [mulVec, dotProduct]; fun_prop
    exact hc.continuousAt.tendsto.comp hwφ
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hlim.eventually (hWo.mem_nhds hzW))
  obtain ⟨hKr, hKU⟩ := hK K le_rfl
  apply hqn (φ K + N)
  refine ⟨⟨A.val.val *ᵥ w (φ K), hKr⟩, hKU, Subtype.ext ?_⟩
  simp only [projInf, hKr, ↓reduceDIte, ← hwq (φ K)]
  exact ((rawProjInf_eq_iff (w (φ K)) (A.val.val *ᵥ w (φ K))).mpr ⟨A, rfl⟩).symm


def tauMat : Mat := !![0, 0, 0, -1; 0, 0, 1, 0; 0, -1, 0, 0; 1, 0, 0, 0]

lemma radius_gt_one_iff (z : V) : 1 < radius z ↔ 1 < normSq z := by
  rw [radius, ← normSq_eq_dot]
  have h0 : 0 ≤ normSq z := by unfold normSq; positivity
  exact ⟨fun h => by nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg (normSq z)],
    fun h => by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one h⟩


/-! ### Concrete tensors on `C1`/`C2` -/

noncomputable def F1 (t : ℝ) : ℝ := Real.sqrt (1 + t)
noncomputable def Fp1 (t : ℝ) : ℝ := (2 * Real.sqrt (1 + t))⁻¹
noncomputable def Fpp1 (t : ℝ) : ℝ := -(4 * Real.sqrt (1 + t) ^ 3)⁻¹
noncomputable def G1 (t : ℝ) : ℝ := (Real.sqrt (1 + t))⁻¹
noncomputable def Gp1 (t : ℝ) : ℝ := -(2 * Real.sqrt (1 + t) ^ 3)⁻¹
noncomputable def Gpp1 (t : ℝ) : ℝ := 3 * (4 * Real.sqrt (1 + t) ^ 5)⁻¹

lemma hasDeriv_F1 {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt F1 (Fp1 t) t ∧ HasDerivAt Fp1 (Fpp1 t) t ∧
    HasDerivAt G1 (Gp1 t) t ∧ HasDerivAt Gp1 (Gpp1 t) t := by
  have h1 : 0 < 1 + t := by linarith
  have hs : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.mpr h1
  have hs0 : Real.sqrt (1 + t) ≠ 0 := hs.ne'
  have hd : HasDerivAt (fun r => Real.sqrt (1 + r)) (2 * Real.sqrt (1 + t))⁻¹ t := by
    simpa using ((hasDerivAt_id t).const_add 1).sqrt h1.ne'
  refine ⟨hd, ?_, ?_, ?_⟩
  · unfold Fp1 Fpp1
    refine ((hd.const_mul 2).inv (by positivity)).congr_deriv ?_
    field_simp [hs0]; ring
  · unfold G1 Gp1
    refine (hd.inv hs0).congr_deriv ?_
    field_simp [hs0]
  · unfold Gp1 Gpp1
    have hd3 : HasDerivAt (fun r => 2 * Real.sqrt (1 + r) ^ 3)
        (2 * (3 * Real.sqrt (1 + t) ^ 2 * (2 * Real.sqrt (1 + t))⁻¹)) t :=
      ((hd.pow 3).const_mul 2).congr_deriv (by ring)
    have h23 : 2 * Real.sqrt (1 + t) ^ 3 ≠ 0 := by positivity
    refine ((hd3.inv h23).neg).congr_deriv (by field_simp [hs0]; ring)

noncomputable def g1 (x : V) : Mat := form1 F1 Fp1 x * S0
noncomputable def Ω1 (x : V) : Mat := form1 G1 Gp1 x
noncomputable def h1 (x : V) : Mat := Ω1 x * S0

noncomputable def gInv1 (x : V) : Mat :=
  let S := baseS x
  let D := F1 (argT x)
  let al := 2 * (x 2 * x 0 + x 3 * x 1) / S
  let be := 2 * (x 3 * x 0 - x 2 * x 1) / S
  let ab := al ^ 2 + be ^ 2
  (S ^ 2 / D) • !![1, 0, -al, -be; 0, 1, be, -al; -al, be, ab, 0; -be, -al, 0, ab] +
    (4 * D / S ^ 2) • !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

noncomputable def J1 : Fin 3 → Field₂
  | 0 => fun _ => S0
  | 1 => fun x => gInv1 x * ((-(1 / 2 : ℝ)) • S1)
  | 2 => fun x => gInv1 x * ((-(1 / 2 : ℝ)) • S2)

lemma F1_pos (x : V) : 0 < F1 (argT x) :=
  Real.sqrt_pos.mpr (by linarith [argT_nonneg x])

lemma F1_sq (x : V) : F1 (argT x) ^ 2 = 1 + fibN x * baseS x ^ 2 :=
  Real.sq_sqrt (by linarith [argT_nonneg x])

lemma smooth_chart1 (a b : Idx) :
    ContDiff ℝ ∞ (fun x => g1 x a b) ∧ ContDiff ℝ ∞ (fun x => gInv1 x a b) ∧
    ContDiff ℝ ∞ (fun x => Ω1 x a b) ∧ ∀ k, ContDiff ℝ ∞ (fun x => J1 k x a b) := by
  have hS : ContDiff ℝ ∞ baseS := by unfold baseS; fun_prop
  have hN : ContDiff ℝ ∞ fibN := by unfold fibN; fun_prop
  have hT : ContDiff ℝ ∞ argT := by unfold argT; fun_prop
  have h1T : ∀ x, 1 + argT x ≠ 0 := fun x => by linarith [argT_nonneg x]
  have hD : ContDiff ℝ ∞ (fun x => F1 (argT x)) :=
    (contDiff_const.add hT).sqrt h1T
  have hD0 : ∀ x, F1 (argT x) ≠ 0 := fun x => (F1_pos x).ne'
  have hS0 : ∀ x, baseS x ≠ 0 := fun x => (baseS_pos x).ne'
  have hFp : ContDiff ℝ ∞ (fun x => Fp1 (argT x)) :=
    (contDiff_const.mul hD).inv fun x => mul_ne_zero two_ne_zero (hD0 x)
  have hG : ContDiff ℝ ∞ (fun x => G1 (argT x)) := hD.inv hD0
  have hGp : ContDiff ℝ ∞ (fun x => Gp1 (argT x)) :=
    ((contDiff_const.mul (hD.pow 3)).inv fun x => mul_ne_zero two_ne_zero (pow_ne_zero 3 (hD0 x))).neg
  have hform : ∀ {F Fp : ℝ → ℝ}, ContDiff ℝ ∞ (fun x => F (argT x)) →
      ContDiff ℝ ∞ (fun x => Fp (argT x)) → ∀ i j, ContDiff ℝ ∞ (fun x => form1 F Fp x i j) := by
    intro F Fp hF hFp' i j
    have hc : ∀ k : Idx, ContDiff ℝ ∞ (fun x : V => x k) := fun k => contDiff_apply ℝ ℝ k
    have hS2 : ∀ x, baseS x ^ 2 ≠ 0 := fun x => pow_ne_zero 2 (hS0 x)
    have ha01 : ContDiff ℝ ∞ (fun x =>
        F (argT x) / baseS x ^ 2 + 2 * Fp (argT x) * fibN x * (x 0 ^ 2 + x 1 ^ 2)) :=
      (hF.div (hS.pow 2) hS2).add
        ((((contDiff_const.mul hFp').mul hN).mul (((hc 0).pow 2).add ((hc 1).pow 2))))
    have ha23 : ContDiff ℝ ∞ (fun x => (1 / 2 : ℝ) * baseS x ^ 2 * Fp (argT x)) :=
      (contDiff_const.mul (hS.pow 2)).mul hFp'
    have hp : ContDiff ℝ ∞ (fun x => baseS x * Fp (argT x) * (x 2 * x 0 + x 3 * x 1)) :=
      (hS.mul hFp').mul (((hc 2).mul (hc 0)).add ((hc 3).mul (hc 1)))
    have hq : ContDiff ℝ ∞ (fun x => baseS x * Fp (argT x) * (x 3 * x 0 - x 2 * x 1)) :=
      (hS.mul hFp').mul (((hc 3).mul (hc 0)).sub ((hc 2).mul (hc 1)))
    fin_cases i <;> fin_cases j <;>
      first
      | exact contDiff_const
      | exact ha01
      | exact ha01.neg
      | exact ha23
      | exact ha23.neg
      | exact hp
      | exact hp.neg
      | exact hq
      | exact hq.neg
  have hg : ∀ i j, ContDiff ℝ ∞ (fun x => g1 x i j) := fun i j => by
    change ContDiff ℝ ∞ fun x => ∑ r, form1 F1 Fp1 x i r * S0 r j
    exact ContDiff.sum fun r _ => (hform hD hFp i r).mul contDiff_const
  have hgi : ∀ i j, ContDiff ℝ ∞ (fun x => gInv1 x i j) := fun i j => by
    have hc : ∀ k : Idx, ContDiff ℝ ∞ (fun x : V => x k) := fun k => contDiff_apply ℝ ℝ k
    have hS2 : ∀ x, baseS x ^ 2 ≠ 0 := fun x => pow_ne_zero 2 (hS0 x)
    have hal : ContDiff ℝ ∞ (fun x => 2 * (x 2 * x 0 + x 3 * x 1) / baseS x) :=
      (contDiff_const.mul (((hc 2).mul (hc 0)).add ((hc 3).mul (hc 1)))).div hS hS0
    have hbe : ContDiff ℝ ∞ (fun x => 2 * (x 3 * x 0 - x 2 * x 1) / baseS x) :=
      (contDiff_const.mul (((hc 3).mul (hc 0)).sub ((hc 2).mul (hc 1)))).div hS hS0
    have hc1 : ContDiff ℝ ∞ (fun x => baseS x ^ 2 / F1 (argT x)) := (hS.pow 2).div hD hD0
    have hc2 : ContDiff ℝ ∞ (fun x => 4 * F1 (argT x) / baseS x ^ 2) :=
      (contDiff_const.mul hD).div (hS.pow 2) hS2
    fin_cases i <;> fin_cases j <;>
      (refine (hc1.mul ?_).add (hc2.mul contDiff_const)
       first
       | exact contDiff_const
       | exact hal
       | exact hal.neg
       | exact hbe
       | exact hbe.neg
       | exact (hal.pow 2).add (hbe.pow 2))
  refine ⟨hg a b, hgi a b, hform hG hGp a b, fun k => ?_⟩
  fin_cases k
  · exact contDiff_const
  · change ContDiff ℝ ∞ fun x => ∑ r, gInv1 x a r * ((-(1 / 2 : ℝ)) • S1) r b
    exact ContDiff.sum fun r _ => (hgi a r).mul contDiff_const
  · change ContDiff ℝ ∞ fun x => ∑ r, gInv1 x a r * ((-(1 / 2 : ℝ)) • S2) r b
    exact ContDiff.sum fun r _ => (hgi a r).mul contDiff_const

def shearU (a b : ℝ) : Mat := !![1, 0, 0, 0; 0, 1, 0, 0; a, -b, 1, 0; b, a, 0, 1]
def diag22 (p q : ℝ) : Mat := !![p, 0, 0, 0; 0, p, 0, 0; 0, 0, q, 0; 0, 0, 0, q]

lemma shear_rels (a b p q : ℝ) :
    shearU a b * shearU (-a) (-b) = 1 ∧
    shearU (-a) (-b) * shearU a b = 1 ∧
    shearU a b * S0 = S0 * shearU a b ∧
    (shearU a b)ᵀ * S1 * shearU a b = S1 ∧
    diag22 p q * diag22 p⁻¹ q⁻¹ = (if p ≠ 0 ∧ q ≠ 0 then 1 else diag22 (p * p⁻¹) (q * q⁻¹)) ∧
    (diag22 p q * S1) * (diag22 p q * S1) = (-(p * q)) • (1 : Mat) ∧
    (diag22 1 (-1) * S0) * (diag22 p q * S1) = (diag22 p q * S1) * (diag22 1 (-1) * S0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [shearU, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [shearU, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [shearU, S0, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [shearU, S1, Matrix.mul_apply, Fin.sum_univ_four]
  · by_cases h : p ≠ 0 ∧ q ≠ 0
    · rw [if_pos h]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [diag22, Matrix.mul_apply, Fin.sum_univ_four, h.1, h.2]
    · rw [if_neg h]
      ext i j; fin_cases i <;> fin_cases j <;> simp [diag22, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      (simp [diag22, S1, Matrix.mul_apply, Fin.sum_univ_four]; try ring)
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [diag22, S0, S1, Matrix.mul_apply, Fin.sum_univ_four]

lemma chart1_factor (x : V) :
    let S := baseS x; let D := F1 (argT x)
    let a := 2 * (x 2 * x 0 + x 3 * x 1) / S
    let b := 2 * (x 3 * x 0 - x 2 * x 1) / S
    (∀ F Fp : ℝ → ℝ, form1 F Fp x * S0 =
      (shearU a b)ᵀ * diag22 (F (argT x) / S ^ 2) (S ^ 2 * Fp (argT x) / 2) * shearU a b) ∧
    gInv1 x = shearU (-a) (-b) * diag22 (S ^ 2 / D) (4 * D / S ^ 2) * (shearU (-a) (-b))ᵀ := by
  have hS : baseS x ≠ 0 := (baseS_pos x).ne'
  refine ⟨fun F Fp => ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      (simp [form1, S0, shearU, diag22, fibN, Matrix.mul_apply, Fin.sum_univ_four]
       try (field_simp [hS]; try ring))
  · ext i j; fin_cases i <;> fin_cases j <;>
      (simp [gInv1, shearU, diag22, Matrix.mul_apply, Fin.sum_univ_four]; try ring)

private lemma form1_mul_S0 (F Fp : ℝ → ℝ) (x : V) : form1 F Fp x * S0 = S0 * form1 F Fp x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [form1, S0, Matrix.mul_apply, Fin.sum_univ_four]

private lemma S012_props :
    S0 * S1 = S2 ∧ S1 * S0 = -S2 ∧ S0ᵀ = -S0 ∧ S1ᵀ = -S1 ∧ S2ᵀ = -S2 ∧ S0 * S0 = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [S0, S1, S2, Matrix.mul_apply, Fin.sum_univ_four])

lemma alg_chart1 (x : V) :
    (g1 x)ᵀ = g1 x ∧ g1 x * gInv1 x = 1 ∧
    (∀ v : V, v ≠ 0 → 0 < dotProduct v (g1 x *ᵥ v)) ∧
    J1 0 x * J1 1 x = J1 2 x ∧
    (∀ k, J1 k x * J1 k x = -1 ∧ (J1 k x)ᵀ * g1 x * J1 k x = g1 x) ∧
    (Ω1 x)ᵀ = -Ω1 x ∧
    (∀ k, (gInv1 x * Ω1 x) * J1 k x = J1 k x * (gInv1 x * Ω1 x)) := by
  have hS : baseS x ≠ 0 := (baseS_pos x).ne'
  have hD : F1 (argT x) ≠ 0 := (F1_pos x).ne'
  obtain ⟨hfac, hgifac⟩ := chart1_factor x
  let S := baseS x; let D := F1 (argT x)
  let a := 2 * (x 2 * x 0 + x 3 * x 1) / S
  let b := 2 * (x 3 * x 0 - x 2 * x 1) / S
  let p := D / S ^ 2; let q := S ^ 2 / (4 * D)
  have hp0 : p ≠ 0 := div_ne_zero hD (pow_ne_zero 2 hS)
  have hq0 : q ≠ 0 := div_ne_zero (pow_ne_zero 2 hS) (mul_ne_zero (by norm_num) hD)
  have hg_eq : g1 x = (shearU a b)ᵀ * diag22 p q * shearU a b := by
    rw [g1, hfac]; congr 2
    have hq_eq : S ^ 2 * Fp1 (argT x) / 2 = q := by
      change S ^ 2 * (2 * D)⁻¹ / 2 = S ^ 2 / (4 * D); field_simp [hD]; ring
    rw [hq_eq]
  have hgi_eq : gInv1 x = shearU (-a) (-b) * diag22 p⁻¹ q⁻¹ * (shearU (-a) (-b))ᵀ := by
    rw [hgifac]; congr 2
    have hp_eq : S ^ 2 / D = p⁻¹ := by dsimp [p]; rw [inv_div]
    have hq_eq : 4 * D / S ^ 2 = q⁻¹ := by dsimp [q]; rw [inv_div]
    rw [hp_eq, hq_eq]
  obtain ⟨hUU, hUiU, _, hUS1, hdd, _, _⟩ := shear_rels a b p q
  obtain ⟨_, _, hUiS0, hUiS1, _, hdS1, hdASD⟩ := shear_rels (-a) (-b) p⁻¹ q⁻¹
  rw [if_pos ⟨hp0, hq0⟩] at hdd
  have hUt : (shearU a b)ᵀ * (shearU (-a) (-b))ᵀ = 1 := by
    rw [← transpose_mul, hUiU, transpose_one]
  have hgs : (g1 x)ᵀ = g1 x := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [g1, form1, S0, Matrix.mul_apply, Fin.sum_univ_four]
  have hgi : g1 x * gInv1 x = 1 := by
    rw [hg_eq, hgi_eq]
    calc (shearU a b)ᵀ * diag22 p q * shearU a b *
          (shearU (-a) (-b) * diag22 p⁻¹ q⁻¹ * (shearU (-a) (-b))ᵀ)
        = (shearU a b)ᵀ * (diag22 p q * ((shearU a b * shearU (-a) (-b)) * diag22 p⁻¹ q⁻¹)) *
            (shearU (-a) (-b))ᵀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUU, Matrix.one_mul, hdd, Matrix.mul_one, hUt]
  have hJ1_eq : J1 1 x = shearU (-a) (-b) * ((-(1 / 2 : ℝ)) • (diag22 p⁻¹ q⁻¹ * S1)) *
      shearU a b := by
    have hS1U : (shearU (-a) (-b))ᵀ * S1 = S1 * shearU a b := by
      calc (shearU (-a) (-b))ᵀ * S1 = (shearU (-a) (-b))ᵀ * S1 *
            (shearU (-a) (-b) * shearU a b) := by rw [hUiU, Matrix.mul_one]
        _ = ((shearU (-a) (-b))ᵀ * S1 * shearU (-a) (-b)) * shearU a b := by
            simp only [Matrix.mul_assoc]
        _ = S1 * shearU a b := by rw [hUiS1]
    simp only [J1, hgi_eq, mul_smul_comm, smul_mul_assoc]
    congr 1
    calc shearU (-a) (-b) * diag22 p⁻¹ q⁻¹ * (shearU (-a) (-b))ᵀ * S1
        = shearU (-a) (-b) * diag22 p⁻¹ q⁻¹ * ((shearU (-a) (-b))ᵀ * S1) := by
          simp only [Matrix.mul_assoc]
      _ = shearU (-a) (-b) * (diag22 p⁻¹ q⁻¹ * S1) * shearU a b := by
          rw [hS1U]; simp only [Matrix.mul_assoc]
  have hJ1_sq : J1 1 x * J1 1 x = -1 := by
    have hpq : (-(1 / 2 : ℝ)) * (-(1 / 2 : ℝ)) * -(p⁻¹ * q⁻¹) = -1 := by
      have hS' : S ≠ 0 := hS; have hD' : D ≠ 0 := hD
      have : p⁻¹ * q⁻¹ = 4 := by dsimp only [p, q]; field_simp [hS', hD']
      rw [this]; norm_num
    rw [hJ1_eq]
    calc shearU (-a) (-b) * (-(1 / 2 : ℝ)) • (diag22 p⁻¹ q⁻¹ * S1) * shearU a b *
          (shearU (-a) (-b) * (-(1 / 2 : ℝ)) • (diag22 p⁻¹ q⁻¹ * S1) * shearU a b)
        = ((-(1 / 2 : ℝ)) * (-(1 / 2 : ℝ))) • (shearU (-a) (-b) *
            ((diag22 p⁻¹ q⁻¹ * S1) * ((shearU a b * shearU (-a) (-b)) *
              (diag22 p⁻¹ q⁻¹ * S1))) * shearU a b) := by
          simp only [mul_smul_comm, smul_mul_assoc, smul_smul, Matrix.mul_assoc]
      _ = -1 := by
          rw [hUU, Matrix.one_mul, hdS1, mul_smul_comm, smul_mul_assoc, Matrix.mul_one, hUiU,
            smul_smul, hpq, neg_one_smul]
  have hgΩ_eq : gInv1 x * Ω1 x =
      (-(D ^ 2)⁻¹) • (shearU (-a) (-b) * (diag22 1 (-1) * S0) * shearU a b) := by
    have hS0_sq : S0 * S0 = -1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S0, Matrix.mul_apply, Fin.sum_univ_four]
    have hΩ_f : Ω1 x = -((shearU a b)ᵀ * diag22 (1 / (S ^ 2 * D)) (-S ^ 2 / (4 * D ^ 3)) *
        shearU a b * S0) := by
      have : Ω1 x = -(Ω1 x * S0 * S0) := by rw [Matrix.mul_assoc, hS0_sq, mul_neg, Matrix.mul_one, neg_neg]
      rw [this, Ω1, hfac]; congr 3
      have e1 : G1 (argT x) / S ^ 2 = 1 / (S ^ 2 * D) := by
        change D⁻¹ / S ^ 2 = 1 / (S ^ 2 * D); field_simp [hS, hD]
      have e2 : S ^ 2 * Gp1 (argT x) / 2 = -S ^ 2 / (4 * D ^ 3) := by
        change S ^ 2 * -(2 * D ^ 3)⁻¹ / 2 = -S ^ 2 / (4 * D ^ 3); field_simp [hD]; ring
      rw [e1, e2]
    have hdd' : diag22 p⁻¹ q⁻¹ * diag22 (1 / (S ^ 2 * D)) (-S ^ 2 / (4 * D ^ 3)) =
        (D ^ 2)⁻¹ • diag22 1 (-1) := by
      have hS' : S ≠ 0 := hS; have hD' : D ≠ 0 := hD
      have e1 : p⁻¹ * (1 / (S ^ 2 * D)) = (D ^ 2)⁻¹ := by
        dsimp only [p]; field_simp [hS', hD']
      have e2 : q⁻¹ * (-S ^ 2 / (4 * D ^ 3)) = -(D ^ 2)⁻¹ := by
        dsimp only [q]; field_simp [hS', hD']
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [diag22, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
           Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
         try (simp only [add_zero, zero_add, mul_zero, zero_mul, mul_one, mul_neg, e1, e2]))
    have hU2 : (shearU (-a) (-b))ᵀ * (shearU a b)ᵀ = 1 := by
      rw [← transpose_mul, hUU, transpose_one]
    have hUS0 : shearU a b * S0 = S0 * shearU a b := (shear_rels a b 0 0).2.2.1
    rw [hgi_eq, hΩ_f, mul_neg]
    have hassoc : shearU (-a) (-b) * diag22 p⁻¹ q⁻¹ * (shearU (-a) (-b))ᵀ *
        ((shearU a b)ᵀ * diag22 (1 / (S ^ 2 * D)) (-S ^ 2 / (4 * D ^ 3)) * shearU a b * S0) =
        shearU (-a) (-b) * ((diag22 p⁻¹ q⁻¹ * (((shearU (-a) (-b))ᵀ * (shearU a b)ᵀ) *
          diag22 (1 / (S ^ 2 * D)) (-S ^ 2 / (4 * D ^ 3)))) * (shearU a b * S0)) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hU2, Matrix.one_mul, hdd', hUS0]
    simp only [smul_mul_assoc, mul_smul_comm, neg_smul, Matrix.mul_assoc]
  have hpos : ∀ v : V, v ≠ 0 → 0 < dotProduct v (g1 x *ᵥ v) := by
    intro v hv
    have hq : dotProduct v (g1 x *ᵥ v) =
        p * (v 0 ^ 2 + v 1 ^ 2) +
        q * ((v 2 + a * v 0 - b * v 1) ^ 2 + (v 3 + b * v 0 + a * v 1) ^ 2) := by
      have hgen : ∀ (a' b' p' q' : ℝ),
          dotProduct v (((shearU a' b')ᵀ * diag22 p' q' * shearU a' b') *ᵥ v) =
            p' * (v 0 ^ 2 + v 1 ^ 2) +
            q' * ((v 2 + a' * v 0 - b' * v 1) ^ 2 + (v 3 + b' * v 0 + a' * v 1) ^ 2) := by
        intro a' b' p' q'
        rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
          transpose_transpose, ← mulVec_mulVec]
        simp [shearU, diag22, mulVec, dotProduct, Fin.sum_univ_four]; ring
      rw [hg_eq, hgen]
    rw [hq]
    have hSp : 0 < S := baseS_pos x
    have hDp : 0 < D := F1_pos x
    have hc1 : 0 < p := by dsimp only [p]; positivity
    have hc2 : 0 < q := by dsimp only [q]; positivity
    by_contra hle
    have h1 : v 0 ^ 2 + v 1 ^ 2 = 0 := by
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1),
        sq_nonneg (v 2 + a * v 0 - b * v 1), sq_nonneg (v 3 + b * v 0 + a * v 1)]
    have hv0 : v 0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (v 1)]) (sq_nonneg _))
    have hv1 : v 1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (v 0)]) (sq_nonneg _))
    have h2 : v 2 ^ 2 + v 3 ^ 2 = 0 := by
      rw [hv0, hv1] at hle; simp only [mul_zero, add_zero, sub_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hle
      exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hc2) (by positivity)
    have hv2 : v 2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (v 3)]) (sq_nonneg _))
    have hv3 : v 3 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (v 2)]) (sq_nonneg _))
    apply hv; ext i; fin_cases i
    · exact hv0
    · exact hv1
    · exact hv2
    · exact hv3
  have hgis : (gInv1 x)ᵀ = gInv1 x := by
    have := congrArg transpose hgi
    rw [transpose_mul, hgs, transpose_one] at this
    calc (gInv1 x)ᵀ = (gInv1 x)ᵀ * (g1 x * gInv1 x) := by rw [hgi, Matrix.mul_one]
      _ = ((gInv1 x)ᵀ * g1 x) * gInv1 x := (Matrix.mul_assoc _ _ _).symm
      _ = gInv1 x := by rw [this, Matrix.one_mul]
  have hsg : S0 * gInv1 x = gInv1 x * S0 := by
    have hdS0 : S0 * diag22 p⁻¹ q⁻¹ = diag22 p⁻¹ q⁻¹ * S0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S0, diag22, Matrix.mul_apply, Fin.sum_univ_four]
    have hUiS0t : S0 * (shearU (-a) (-b))ᵀ = (shearU (-a) (-b))ᵀ * S0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S0, shearU, Matrix.mul_apply, Fin.sum_univ_four]
    calc S0 * gInv1 x = (S0 * shearU (-a) (-b)) * diag22 p⁻¹ q⁻¹ * (shearU (-a) (-b))ᵀ := by
          rw [hgi_eq]; simp only [Matrix.mul_assoc]
      _ = shearU (-a) (-b) * (S0 * diag22 p⁻¹ q⁻¹) * (shearU (-a) (-b))ᵀ := by
          rw [← hUiS0]; simp only [Matrix.mul_assoc]
      _ = shearU (-a) (-b) * diag22 p⁻¹ q⁻¹ * (S0 * (shearU (-a) (-b))ᵀ) := by
          rw [hdS0]; simp only [Matrix.mul_assoc]
      _ = gInv1 x * S0 := by rw [hUiS0t, hgi_eq]; simp only [Matrix.mul_assoc]
  obtain ⟨hs01, hs10, hs0t, hs1t, hs2t, hS0_sq⟩ := S012_props
  have hJ0_sq : J1 0 x * J1 0 x = -1 := hS0_sq
  have h01 : J1 0 x * J1 1 x = J1 2 x := by
    change S0 * (gInv1 x * (-(1 / 2 : ℝ)) • S1) = gInv1 x * (-(1 / 2 : ℝ)) • S2
    rw [mul_smul_comm, mul_smul_comm, ← Matrix.mul_assoc, hsg, Matrix.mul_assoc, hs01,
      ← mul_smul_comm]
  have hJ2_sq : J1 2 x * J1 2 x = -1 := by
    have hac : J1 1 x * J1 0 x = -(J1 0 x * J1 1 x) := by
      change gInv1 x * (-(1 / 2 : ℝ)) • S1 * S0 = -(S0 * (gInv1 x * (-(1 / 2 : ℝ)) • S1))
      rw [mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc, hs10, mul_neg, smul_neg, neg_inj,
        mul_smul_comm, ← Matrix.mul_assoc, hsg, Matrix.mul_assoc, hs01]
    rw [← h01, Matrix.mul_assoc, ← Matrix.mul_assoc (J1 1 x), hac, neg_mul, mul_neg,
      Matrix.mul_assoc, hJ1_sq, mul_neg, Matrix.mul_one, mul_neg, neg_neg, hJ0_sq]
  have hJk : ∀ k, J1 k x * J1 k x = -1 ∧ (J1 k x)ᵀ * g1 x * J1 k x = g1 x := by
    have hskew : ∀ k, (J1 k x)ᵀ * g1 x = -(g1 x * J1 k x) := fun k => by
      fin_cases k
      · change S0ᵀ * (form1 F1 Fp1 x * S0) = -(form1 F1 Fp1 x * S0 * S0)
        rw [hs0t, neg_mul, neg_inj, ← Matrix.mul_assoc, ← form1_mul_S0]
      · change (gInv1 x * (-(1 / 2 : ℝ)) • S1)ᵀ * g1 x = -(g1 x * (gInv1 x * (-(1 / 2 : ℝ)) • S1))
        rw [transpose_mul, hgis, Matrix.mul_assoc, mul_eq_one_comm.mp hgi, Matrix.mul_one,
          ← Matrix.mul_assoc, hgi, Matrix.one_mul, transpose_smul, hs1t, smul_neg]
      · change (gInv1 x * (-(1 / 2 : ℝ)) • S2)ᵀ * g1 x = -(g1 x * (gInv1 x * (-(1 / 2 : ℝ)) • S2))
        rw [transpose_mul, hgis, Matrix.mul_assoc, mul_eq_one_comm.mp hgi, Matrix.mul_one,
          ← Matrix.mul_assoc, hgi, Matrix.one_mul, transpose_smul, hs2t, smul_neg]
    intro k
    have hsq : J1 k x * J1 k x = -1 := by fin_cases k; exact hJ0_sq; exact hJ1_sq; exact hJ2_sq
    exact ⟨hsq, by rw [hskew k, neg_mul, Matrix.mul_assoc, hsq, mul_neg, Matrix.mul_one, neg_neg]⟩
  have hΩs : (Ω1 x)ᵀ = -Ω1 x := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ω1, form1]
  have hasd : ∀ k, (gInv1 x * Ω1 x) * J1 k x = J1 k x * (gInv1 x * Ω1 x) := by
    have h0 : (gInv1 x * Ω1 x) * J1 0 x = J1 0 x * (gInv1 x * Ω1 x) := by
      change gInv1 x * Ω1 x * S0 = S0 * (gInv1 x * Ω1 x)
      rw [Matrix.mul_assoc, Ω1, form1_mul_S0, ← Matrix.mul_assoc, ← hsg, Matrix.mul_assoc]
    have h1 : (gInv1 x * Ω1 x) * J1 1 x = J1 1 x * (gInv1 x * Ω1 x) := by
      rw [hgΩ_eq, hJ1_eq]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul,
        mul_comm (-(D ^ 2)⁻¹) (-(1 / 2 : ℝ))]
      congr 1
      calc shearU (-a) (-b) * (diag22 1 (-1) * S0) * shearU a b *
            (shearU (-a) (-b) * (diag22 p⁻¹ q⁻¹ * S1) * shearU a b)
          = shearU (-a) (-b) * ((diag22 1 (-1) * S0) *
              ((shearU a b * shearU (-a) (-b)) * (diag22 p⁻¹ q⁻¹ * S1))) * shearU a b := by
            simp only [Matrix.mul_assoc]
        _ = shearU (-a) (-b) * ((diag22 p⁻¹ q⁻¹ * S1) * (diag22 1 (-1) * S0)) * shearU a b := by
            rw [hUU, Matrix.one_mul, hdASD]
        _ = shearU (-a) (-b) * ((diag22 p⁻¹ q⁻¹ * S1) *
              ((shearU a b * shearU (-a) (-b)) * (diag22 1 (-1) * S0))) * shearU a b := by
            rw [hUU, Matrix.one_mul]
        _ = _ := by simp only [Matrix.mul_assoc]
    intro k; fin_cases k
    · exact h0
    · exact h1
    · simp only [Fin.reduceFinMk]
      rw [← h01, ← Matrix.mul_assoc, h0, Matrix.mul_assoc, h1, ← Matrix.mul_assoc]
  exact ⟨hgs, hgi, hpos, h01, hJk, hΩs, hasd⟩

lemma h1_zero : h1 0 0 0 = 1 := by
  simp [h1, Ω1, form1, G1, argT, fibN, baseS, S0, Matrix.mul_apply, Fin.sum_univ_four]

/-! ### Concrete tensors on `Cinf` -/

noncomputable def FI (s : ℝ) : ℝ := Real.sqrt (s ^ 2 + 1) / s
noncomputable def FpI (s : ℝ) : ℝ := -(s ^ 2 * Real.sqrt (s ^ 2 + 1))⁻¹
noncomputable def FppI (s : ℝ) : ℝ := (3 * s ^ 2 + 2) / (s ^ 3 * Real.sqrt (s ^ 2 + 1) ^ 3)
noncomputable def GI (s : ℝ) : ℝ := (s * Real.sqrt (s ^ 2 + 1))⁻¹
noncomputable def GpI (s : ℝ) : ℝ := -(2 * s ^ 2 + 1) / (s ^ 2 * Real.sqrt (s ^ 2 + 1) ^ 3)
noncomputable def GppI (s : ℝ) : ℝ :=
  (6 * s ^ 4 + 5 * s ^ 2 + 2) / (s ^ 3 * Real.sqrt (s ^ 2 + 1) ^ 5)

lemma hasDeriv_FI {s : ℝ} (hs : 1 < s) :
    HasDerivAt FI (FpI s) s ∧ HasDerivAt FpI (FppI s) s ∧
    HasDerivAt GI (GpI s) s ∧ HasDerivAt GpI (GppI s) s := by
  have hs0 : s ≠ 0 := by linarith
  have h1 : 0 < s ^ 2 + 1 := by positivity
  have hsq : Real.sqrt (s ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hsq2 : Real.sqrt (s ^ 2 + 1) ^ 2 = s ^ 2 + 1 := Real.sq_sqrt h1.le
  have hd : HasDerivAt (fun r => Real.sqrt (r ^ 2 + 1)) (s / Real.sqrt (s ^ 2 + 1)) s := by
    refine (((hasDerivAt_pow 2 s).add_const 1).sqrt h1.ne').congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one]; field_simp [hsq]; ring
  have hid : HasDerivAt (fun r : ℝ => r) 1 s := hasDerivAt_id s
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold FI FpI
    refine (hd.div hid hs0).congr_deriv ?_
    field_simp [hs0, hsq]; linarith [hsq2]
  · unfold FpI FppI
    have hden : HasDerivAt (fun r => r ^ 2 * Real.sqrt (r ^ 2 + 1))
        (2 * s * Real.sqrt (s ^ 2 + 1) + s ^ 2 * (s / Real.sqrt (s ^ 2 + 1))) s :=
      ((hid.pow 2).mul hd).congr_deriv (by
        change 2 * s ^ 1 * 1 * Real.sqrt (s ^ 2 + 1) + s ^ 2 * (s / Real.sqrt (s ^ 2 + 1)) = _
        ring)
    have hden0 : s ^ 2 * Real.sqrt (s ^ 2 + 1) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hs0) hsq
    refine ((hden.inv hden0).neg).congr_deriv ?_
    field_simp [hs0, hsq]; rw [hsq2]; ring
  · unfold GI GpI
    have hden : HasDerivAt (fun r => r * Real.sqrt (r ^ 2 + 1))
        (Real.sqrt (s ^ 2 + 1) + s * (s / Real.sqrt (s ^ 2 + 1))) s :=
      (hid.mul hd).congr_deriv (by change 1 * Real.sqrt (s ^ 2 + 1) + _ = _; ring)
    have hden0 : s * Real.sqrt (s ^ 2 + 1) ≠ 0 := mul_ne_zero hs0 hsq
    refine (hden.inv hden0).congr_deriv ?_
    field_simp [hs0, hsq]; rw [hsq2]; ring
  · unfold GpI GppI
    have hnum : HasDerivAt (fun r : ℝ => -(2 * r ^ 2 + 1)) (-4 * s) s :=
      ((((hid.pow 2).const_mul 2).add_const 1).neg).congr_deriv
        (by change -(2 * (2 * s ^ 1 * 1)) = _; ring)
    have hden : HasDerivAt (fun r : ℝ => r ^ 2 * Real.sqrt (r ^ 2 + 1) ^ 3)
        (2 * s * Real.sqrt (s ^ 2 + 1) ^ 3 + s ^ 2 * (3 * Real.sqrt (s ^ 2 + 1) ^ 2 *
          (s / Real.sqrt (s ^ 2 + 1)))) s :=
      ((hid.pow 2).mul (hd.pow 3)).congr_deriv (by
        change 2 * s ^ 1 * 1 * Real.sqrt (s ^ 2 + 1) ^ 3 +
          s ^ 2 * (3 * Real.sqrt (s ^ 2 + 1) ^ 2 * (s / Real.sqrt (s ^ 2 + 1))) = _
        ring)
    have hden0 : s ^ 2 * Real.sqrt (s ^ 2 + 1) ^ 3 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hs0) (pow_ne_zero 3 hsq)
    refine (hnum.div hden hden0).congr_deriv ?_
    generalize hr_gen : Real.sqrt (s ^ 2 + 1) = r at hsq hsq2 ⊢
    field_simp [hs0, hsq]; simp only [hsq2]; ring

def projMat (z : V) : Mat :=
  let w := S0 *ᵥ z
  Matrix.of fun i j => z i * z j + w i * w j

noncomputable def gI (z : V) : Mat := -(radialForm FI FpI z * S0)
noncomputable def ΩI (z : V) : Mat := -radialForm GI GpI z
noncomputable def hI (z : V) : Mat := ΩI z * S0
noncomputable def gInvI (z : V) : Mat :=
  let s := normSq z
  (s / Real.sqrt (s ^ 2 + 1)) • (1 : Mat) - FpI s • projMat z
noncomputable def JI : Fin 3 → Field₂
  | 0 => fun _ => S0
  | 1 => fun z => gInvI z * S1
  | 2 => fun z => gInvI z * S2

lemma radial_mul_S0 (F Fp : ℝ → ℝ) (z : V) :
    -(radialForm F Fp z * S0) = F (normSq z) • (1 : Mat) + Fp (normSq z) • projMat z := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [radialForm, projMat, S0, Matrix.neg_apply, Matrix.mul_apply, Matrix.add_apply,
       Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, mulVec, dotProduct,
       Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
       ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)

lemma gI_eq (z : V) : gI z = FI (normSq z) • (1 : Mat) + FpI (normSq z) • projMat z :=
  radial_mul_S0 FI FpI z

lemma hI_eq (z : V) : hI z = GI (normSq z) • (1 : Mat) + GpI (normSq z) • projMat z := by
  simp only [hI, ΩI, neg_mul, radial_mul_S0]

lemma projMat_rels (z : V) :
    projMat z * projMat z = normSq z • projMat z ∧
    projMat z * S0 = S0 * projMat z ∧
    projMat z * S1 * projMat z = 0 ∧
    projMat z * S1 + S1 * projMat z = normSq z • S1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [projMat, normSq, S0, S1, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
         Matrix.zero_apply, Matrix.of_apply, smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_four,
         Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
         Matrix.cons_val_one, Matrix.cons_val]; ring))

lemma asd_chartInf {z : V} (hs : 1 < normSq z) :
    ∀ k, (gInvI z * ΩI z) * JI k z = JI k z * (gInvI z * ΩI z) := by
  obtain ⟨hP2, hPS0, _, hS1P⟩ := projMat_rels z
  let s := normSq z
  let sq := Real.sqrt (s ^ 2 + 1)
  have hs0 : s ≠ 0 := by dsimp [s]; linarith
  have hsq0 : sq ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq2 : sq ^ 2 = s ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hS01 : S0 * S1 = S2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S0, S1, S2, Matrix.mul_apply, Fin.sum_univ_four]
  have hS10 : S1 * S0 = -S2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S0, S1, S2, Matrix.mul_apply, Fin.sum_univ_four]
  have hS0_sq : S0 * S0 = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S0, Matrix.mul_apply, Fin.sum_univ_four]
  have hΩ_eq : ΩI z = -(hI z * S0) := by
    simp only [hI, Matrix.mul_assoc, hS0_sq, mul_neg, Matrix.mul_one, neg_neg]
  have hgih : gInvI z * hI z = (sq ^ 2)⁻¹ • (1 : Mat) - (2 * (s * sq ^ 2)⁻¹) • projMat z := by
    rw [hI_eq]; change ((s / sq) • (1 : Mat) - FpI s • projMat z) *
      (GI s • (1 : Mat) + GpI s • projMat z) = _
    have hmul : ∀ (a b c d : ℝ), (a • (1 : Mat) - b • projMat z) * (c • (1 : Mat) + d • projMat z) =
        (a * c) • (1 : Mat) + (a * d - b * c - b * d * s) • projMat z := fun a b c d => by
      simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
        smul_smul, hP2]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hmul]
    have c1' : s / sq * GI s = (sq ^ 2)⁻¹ := by
      change s / sq * (s * sq)⁻¹ = (sq ^ 2)⁻¹; field_simp [hs0, hsq0]
    have c2' : s / sq * GpI s - FpI s * GI s - FpI s * GpI s * s = -(2 * (s * sq ^ 2)⁻¹) := by
      change s / sq * (-(2 * s ^ 2 + 1) / (s ^ 2 * sq ^ 3)) -
        -(s ^ 2 * sq)⁻¹ * (s * sq)⁻¹ -
        -(s ^ 2 * sq)⁻¹ * (-(2 * s ^ 2 + 1) / (s ^ 2 * sq ^ 3)) * s = -(2 * (s * sq ^ 2)⁻¹)
      have hsq0' : Real.sqrt (s ^ 2 + 1) ≠ 0 := hsq0
      have hsq2' : Real.sqrt (s ^ 2 + 1) ^ 2 = s ^ 2 + 1 := hsq2
      dsimp only [sq]; generalize Real.sqrt (s ^ 2 + 1) = r at hsq0' hsq2' ⊢
      field_simp [hs0, hsq0']; simp only [hsq2']; ring
    rw [c1', c2', neg_smul, ← sub_eq_add_neg]
  have hgΩ : gInvI z * ΩI z = -((sq ^ 2)⁻¹ • S0 - (2 * (s * sq ^ 2)⁻¹) • (projMat z * S0)) := by
    rw [hΩ_eq, mul_neg, ← Matrix.mul_assoc, hgih, sub_mul, smul_mul_assoc, smul_mul_assoc,
      Matrix.one_mul]
  have h0 : (gInvI z * ΩI z) * JI 0 z = JI 0 z * (gInvI z * ΩI z) := by
    rw [hgΩ]; change -_ * S0 = S0 * -_
    rw [neg_mul, mul_neg, neg_inj, sub_mul, mul_sub, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, mul_smul_comm, ← Matrix.mul_assoc S0, ← hPS0]
  have h1 : (gInvI z * ΩI z) * JI 1 z = JI 1 z * (gInvI z * ΩI z) := by
    have hcomm : gInvI z * ΩI z * S1 = S1 * (gInvI z * ΩI z) := by
      have hstep : ((sq ^ 2)⁻¹ • S0 - (2 * (s * sq ^ 2)⁻¹) • (projMat z * S0)) * S1 =
          S1 * ((sq ^ 2)⁻¹ • S0 - (2 * (s * sq ^ 2)⁻¹) • (projMat z * S0)) := by
        have hps : projMat z * S2 + S2 * projMat z = s • S2 := by
          have := congrArg (S0 * ·) hS1P
          rw [mul_add, ← Matrix.mul_assoc, ← hPS0, Matrix.mul_assoc, hS01, ← Matrix.mul_assoc,
            hS01, mul_smul_comm, hS01] at this
          exact this
        have hc : 2 * (s * sq ^ 2)⁻¹ * s = 2 * (sq ^ 2)⁻¹ := by field_simp [hs0]
        have hS1PS0 : S1 * (projMat z * S0) = -(S2 * projMat z) := by
          rw [hPS0, ← Matrix.mul_assoc, hS10, neg_mul]
        rw [sub_mul, mul_sub, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
          Matrix.mul_assoc (projMat z), hS01, hS10, hS1PS0]
        ext i j
        have hps' := congrFun (congrFun hps i) j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
          smul_eq_mul, smul_neg] at hps' ⊢
        have hq0 : sq ≠ 0 := hsq0
        have eq1 : (projMat z * S2) i j = s * S2 i j - (S2 * projMat z) i j := by linarith [hps']
        rw [eq1]; field_simp [hs0, hq0]; ring
      rw [hgΩ, neg_mul, mul_neg, hstep]
    have hgg : (gInvI z * ΩI z) * gInvI z = gInvI z * (gInvI z * ΩI z) := by
      have hPP : ∀ A B : ℝ, (A • S0 - B • (projMat z * S0)) * gInvI z =
          gInvI z * (A • S0 - B • (projMat z * S0)) := fun A B => by
        change (A • S0 - B • (projMat z * S0)) * ((s / sq) • (1 : Mat) - FpI s • projMat z) =
          ((s / sq) • (1 : Mat) - FpI s • projMat z) * (A • S0 - B • (projMat z * S0))
        have h1' : projMat z * S0 * projMat z = projMat z * (projMat z * S0) := by
          rw [Matrix.mul_assoc, hPS0, ← Matrix.mul_assoc]
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, h1', ← hPS0]
        ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hgΩ, neg_mul, mul_neg, hPP]
    change (gInvI z * ΩI z) * (gInvI z * S1) = (gInvI z * S1) * (gInvI z * ΩI z)
    rw [← Matrix.mul_assoc, hgg, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc]
  have h01 : JI 0 z * JI 1 z = JI 2 z := by
    have hgiS0 : S0 * gInvI z = gInvI z * S0 := by
      change S0 * ((s / sq) • (1 : Mat) - FpI s • projMat z) =
        ((s / sq) • (1 : Mat) - FpI s • projMat z) * S0
      rw [mul_sub, sub_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
        Matrix.mul_one, Matrix.one_mul, hPS0]
    change S0 * (gInvI z * S1) = gInvI z * S2
    rw [← Matrix.mul_assoc, hgiS0, Matrix.mul_assoc, hS01]
  intro k; fin_cases k
  · exact h0
  · exact h1
  · simp only [Fin.reduceFinMk, ← h01]
    rw [← Matrix.mul_assoc, h0, Matrix.mul_assoc, h1, ← Matrix.mul_assoc]

lemma alg_chartInf {z : V} (hz : 1 < radius z) :
    (gI z)ᵀ = gI z ∧ gI z * gInvI z = 1 ∧
    (∀ v : V, v ≠ 0 → 0 < dotProduct v (gI z *ᵥ v)) ∧
    JI 0 z * JI 1 z = JI 2 z ∧
    (∀ k, JI k z * JI k z = -1 ∧ (JI k z)ᵀ * gI z * JI k z = gI z) ∧
    (ΩI z)ᵀ = -ΩI z ∧
    (∀ k, (gInvI z * ΩI z) * JI k z = JI k z * (gInvI z * ΩI z)) := by
  have hs : 1 < normSq z := (radius_gt_one_iff z).mp hz
  obtain ⟨hP2, hPS0, hPS1, hS1P⟩ := projMat_rels z
  let s := normSq z
  have hs0 : s ≠ 0 := by dsimp [s]; linarith
  let sq := Real.sqrt (s ^ 2 + 1)
  have hsqp : 0 < sq := Real.sqrt_pos.mpr (by positivity)
  have hsq0 : sq ≠ 0 := hsqp.ne'
  have hsq2 : sq ^ 2 = s ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hPs : (projMat z)ᵀ = projMat z := by
    ext i j; simp [projMat, mul_comm]
  have hgs : (gI z)ᵀ = gI z := by
    rw [gI_eq, transpose_add, transpose_smul, transpose_smul, transpose_one, hPs]
  have hgi : gI z * gInvI z = 1 := by
    have hmul : ∀ (a b c d : ℝ), (a • (1 : Mat) + b • projMat z) * (c • (1 : Mat) - d • projMat z) =
        (a * c) • (1 : Mat) + (b * c - a * d - b * d * s) • projMat z := fun a b c d => by
      simp only [mul_sub, add_mul, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
        smul_smul, hP2]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [gI_eq]; change (FI s • (1 : Mat) + FpI s • projMat z) *
      ((s / sq) • (1 : Mat) - FpI s • projMat z) = 1
    rw [hmul]
    have hc1 : FI s * (s / sq) = 1 := by
      change sq / s * (s / sq) = 1; field_simp [hs0, hsq0]
    have hc2 : FpI s * (s / sq) - FI s * FpI s - FpI s * FpI s * s = 0 := by
      change -(s ^ 2 * sq)⁻¹ * (s / sq) -
        sq / s * -(s ^ 2 * sq)⁻¹ - -(s ^ 2 * sq)⁻¹ * -(s ^ 2 * sq)⁻¹ * s = 0
      have hsq0' : Real.sqrt (s ^ 2 + 1) ≠ 0 := hsq0
      have hsq2' : Real.sqrt (s ^ 2 + 1) ^ 2 = s ^ 2 + 1 := hsq2
      dsimp only [sq]; generalize Real.sqrt (s ^ 2 + 1) = r at hsq0' hsq2' ⊢
      field_simp [hs0, hsq0']; simp only [hsq2']; ring
    rw [hc1, hc2, one_smul, zero_smul, add_zero]
  have hpos : ∀ v : V, v ≠ 0 → 0 < dotProduct v (gI z *ᵥ v) := by
    intro v hv
    have hcs : dotProduct v (projMat z *ᵥ v) ≤ s * dotProduct v v := by
      have hid : s * dotProduct v v - dotProduct v (projMat z *ᵥ v) =
          (z 0 * v 2 - z 1 * v 3 - z 2 * v 0 + z 3 * v 1) ^ 2 +
          (z 0 * v 3 + z 1 * v 2 - z 2 * v 1 - z 3 * v 0) ^ 2 := by
        simp only [projMat, s, normSq, S0, mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_four,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      nlinarith [sq_nonneg (z 0 * v 2 - z 1 * v 3 - z 2 * v 0 + z 3 * v 1),
        sq_nonneg (z 0 * v 3 + z 1 * v 2 - z 2 * v 1 - z 3 * v 0)]
    have hexp : dotProduct v (gI z *ᵥ v) =
        FI s * dotProduct v v + FpI s * dotProduct v (projMat z *ᵥ v) := by
      rw [gI_eq, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hfp_neg : FpI s ≤ 0 := by
      unfold FpI; exact neg_nonpos.mpr (inv_nonneg.mpr (by positivity))
    have hsum : FI s + FpI s * s = s / sq := by
      change sq / s + -(s ^ 2 * sq)⁻¹ * s = s / sq
      have hsq0' : Real.sqrt (s ^ 2 + 1) ≠ 0 := hsq0
      have hsq2' : Real.sqrt (s ^ 2 + 1) ^ 2 = s ^ 2 + 1 := hsq2
      dsimp only [sq]; generalize Real.sqrt (s ^ 2 + 1) = r at hsq0' hsq2' ⊢
      field_simp [hs0, hsq0']; simp only [hsq2']; ring
    have hvv : 0 < dotProduct v v := by
      by_contra hle
      have h0 : dotProduct v v = 0 :=
        le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      simp only [dotProduct, Fin.sum_univ_four] at h0
      apply hv; ext i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Pi.zero_apply] <;>
        nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2),
          mul_self_nonneg (v 3)]
    have hcs2 : FpI s * (s * dotProduct v v) ≤ FpI s * dotProduct v (projMat z *ᵥ v) :=
      mul_le_mul_of_nonpos_left hcs hfp_neg
    have hpos2 : 0 < (s / sq) * dotProduct v v := mul_pos (by positivity) hvv
    linarith [show (s / sq) * dotProduct v v = FI s * dotProduct v v + FpI s * (s * dotProduct v v)
      by rw [← hsum]; ring]
  have hgis : (gInvI z)ᵀ = gInvI z := by
    dsimp only [gInvI]; rw [transpose_sub, transpose_smul, transpose_smul, transpose_one, hPs]
  have hS01 : S0 * S1 = S2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S0, S1, S2, Matrix.mul_apply, Fin.sum_univ_four]
  have hS10 : S1 * S0 = -S2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S0, S1, S2, Matrix.mul_apply, Fin.sum_univ_four]
  have hS0_sq : S0 * S0 = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S0, Matrix.mul_apply, Fin.sum_univ_four]
  have hS1_sq : S1 * S1 = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S1, Matrix.mul_apply, Fin.sum_univ_four]
  have hgiS0 : S0 * gInvI z = gInvI z * S0 := by
    change S0 * ((s / sq) • (1 : Mat) - FpI s • projMat z) =
      ((s / sq) • (1 : Mat) - FpI s • projMat z) * S0
    rw [mul_sub, sub_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      Matrix.mul_one, Matrix.one_mul, hPS0]
  have h01 : JI 0 z * JI 1 z = JI 2 z := by
    change S0 * (gInvI z * S1) = gInvI z * S2
    rw [← Matrix.mul_assoc, hgiS0, Matrix.mul_assoc, hS01]
  have hJ1_sq : JI 1 z * JI 1 z = -1 := by
    change (gInvI z * S1) * (gInvI z * S1) = -1
    have hmid : gInvI z * S1 * gInvI z = ((s / sq) ^ 2 - (s / sq) * FpI s * s) • S1 := by
      change ((s / sq) • (1 : Mat) - FpI s • projMat z) * S1 *
        ((s / sq) • (1 : Mat) - FpI s • projMat z) = _
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.one_mul,
        Matrix.mul_one, smul_smul, hPS1, smul_zero, sub_zero]
      ext i j
      have hsp := congrFun (congrFun hS1P i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hsp ⊢
      linear_combination -(s / sq) * FpI s * hsp
    have hcoef : (s / sq) ^ 2 - (s / sq) * FpI s * s = 1 := by
      change (s / sq) ^ 2 - s / sq * -(s ^ 2 * sq)⁻¹ * s = 1
      have hsq0' : Real.sqrt (s ^ 2 + 1) ≠ 0 := hsq0
      have hsq2' : Real.sqrt (s ^ 2 + 1) ^ 2 = s ^ 2 + 1 := hsq2
      dsimp only [sq]; generalize Real.sqrt (s ^ 2 + 1) = r at hsq0' hsq2' ⊢
      field_simp [hs0, hsq0']; simp only [hsq2']; ring
    rw [← Matrix.mul_assoc, hmid, smul_mul_assoc, hcoef, one_smul, hS1_sq]
  have hJ2_sq : JI 2 z * JI 2 z = -1 := by
    have hac : JI 1 z * JI 0 z = -(JI 0 z * JI 1 z) := by
      change gInvI z * S1 * S0 = -(S0 * (gInvI z * S1))
      rw [Matrix.mul_assoc, hS10, mul_neg, ← Matrix.mul_assoc, hgiS0, Matrix.mul_assoc, hS01]
    rw [← h01, Matrix.mul_assoc, ← Matrix.mul_assoc (JI 1 z), hac, neg_mul, mul_neg,
      Matrix.mul_assoc, hJ1_sq, mul_neg, Matrix.mul_one, mul_neg, neg_neg,
      show JI 0 z = S0 from rfl, hS0_sq]
  have hJk : ∀ k, JI k z * JI k z = -1 ∧ (JI k z)ᵀ * gI z * JI k z = gI z := by
    have hsk : ∀ k, (JI k z)ᵀ * gI z = -(gI z * JI k z) := fun k => by
      fin_cases k
      · rw [gI_eq]; change S0ᵀ * (FI s • (1 : Mat) + FpI s • projMat z) =
          -((FI s • (1 : Mat) + FpI s • projMat z) * S0)
        have hst : S0ᵀ = -S0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [S0]
        rw [hst, neg_mul, neg_inj, mul_add, add_mul, smul_mul_assoc, smul_mul_assoc,
          mul_smul_comm, mul_smul_comm, Matrix.mul_one, Matrix.one_mul, hPS0]
      · change (gInvI z * S1)ᵀ * gI z = -(gI z * (gInvI z * S1))
        rw [transpose_mul, hgis, Matrix.mul_assoc, mul_eq_one_comm.mp hgi, Matrix.mul_one,
          ← Matrix.mul_assoc, hgi, Matrix.one_mul]
        ext i j; fin_cases i <;> fin_cases j <;> simp [S1]
      · change (gInvI z * S2)ᵀ * gI z = -(gI z * (gInvI z * S2))
        rw [transpose_mul, hgis, Matrix.mul_assoc, mul_eq_one_comm.mp hgi, Matrix.mul_one,
          ← Matrix.mul_assoc, hgi, Matrix.one_mul]
        ext i j; fin_cases i <;> fin_cases j <;> simp [S2]
    intro k
    have hsq' : JI k z * JI k z = -1 := by
      fin_cases k; exact hS0_sq; exact hJ1_sq; exact hJ2_sq
    exact ⟨hsq', by rw [hsk k, neg_mul, Matrix.mul_assoc, hsq', mul_neg, Matrix.mul_one, neg_neg]⟩
  have hΩs : (ΩI z)ᵀ = -ΩI z := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [ΩI, radialForm, S0, Matrix.transpose_apply, Matrix.neg_apply, Matrix.add_apply,
         Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
         Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
       ring)
  exact ⟨hgs, hgi, hpos, h01, hJk, hΩs, asd_chartInf hs⟩

/-! ### Universal pullback & `J`-intertwining lemmas -/

noncomputable def toCLM (A : Mat) : V →L[ℝ] V := (Matrix.toLin' A).toContinuousLinearMap

@[simp] lemma toCLM_apply (A : Mat) (v : V) : toCLM A v = A *ᵥ v := rfl

lemma pullsBack_iff_mat (s t A : Mat) :
    PullsBack s t (toCLM A) ↔ Aᵀ * t * A = s := by
  have hid : ∀ u v : V, dotProduct (A *ᵥ u) (t *ᵥ (A *ᵥ v)) =
      dotProduct u ((Aᵀ * t * A) *ᵥ v) := fun u v => by
    rw [dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  constructor
  · intro h; ext i j
    have hij := (h (Pi.single i 1) (Pi.single j 1)).trans (hid _ _)
    simpa [mulVec, dotProduct, Pi.single_apply] using hij.symm
  · intro h u v; simp only [toCLM_apply, hid, h]

lemma intertwine_J_of_pullsBack {gA gB gInvB : Mat} {JA JB : Fin 3 → Mat} {A : Mat}
    (hg : Aᵀ * gB * A = gA) (hgiB : gB * gInvB = 1) (hdet : IsUnit A.det)
    (hJ0 : A * JA 0 = JB 0 * A)
    (hW1 : Aᵀ * (gB * JB 1) * A = gA * JA 1)
    (h01A : JA 0 * JA 1 = JA 2) (h01B : JB 0 * JB 1 = JB 2) :
    ∀ k v, toCLM A (JA k *ᵥ v) = JB k *ᵥ toCLM A v := by
  have hAt : IsUnit (Aᵀ).det := by rwa [det_transpose]
  have hJ1 : A * JA 1 = JB 1 * A := by
    have heq : Aᵀ * (gB * (A * JA 1)) = Aᵀ * (gB * (JB 1 * A)) := by
      calc Aᵀ * (gB * (A * JA 1)) = (Aᵀ * gB * A) * JA 1 := by simp only [Matrix.mul_assoc]
        _ = Aᵀ * (gB * JB 1) * A := by rw [hg, hW1]
        _ = Aᵀ * (gB * (JB 1 * A)) := by simp only [Matrix.mul_assoc]
    have hg1 : gB * (A * JA 1) = gB * (JB 1 * A) := by
      have := congrArg (Aᵀ⁻¹ * ·) heq
      simpa only [← Matrix.mul_assoc, nonsing_inv_mul _ hAt, Matrix.one_mul] using this
    calc A * JA 1 = gInvB * (gB * (A * JA 1)) := by
          rw [← Matrix.mul_assoc, mul_eq_one_comm.mp hgiB, Matrix.one_mul]
      _ = JB 1 * A := by
          rw [hg1, ← Matrix.mul_assoc, mul_eq_one_comm.mp hgiB, Matrix.one_mul]
  have hJ2 : A * JA 2 = JB 2 * A := by
    rw [← h01A, ← h01B, ← Matrix.mul_assoc, hJ0, Matrix.mul_assoc, hJ1, ← Matrix.mul_assoc]
  intro k v
  simp only [toCLM_apply, mulVec_mulVec]
  fin_cases k; exact congrArg (· *ᵥ v) hJ0; exact congrArg (· *ᵥ v) hJ1; exact congrArg (· *ᵥ v) hJ2

/-! ### Explicit Jacobian matrices and algebraic pullbacks for `phi12` and `phiInf1` -/

def cMulMat (w : ℂ) : Matrix (Fin 2) (Fin 2) ℝ := !![w.re, -w.im; w.im, w.re]

def blockMat (A B C D : Matrix (Fin 2) (Fin 2) ℝ) : Mat :=
  !![A 0 0, A 0 1, B 0 0, B 0 1;
     A 1 0, A 1 1, B 1 0, B 1 1;
     C 0 0, C 0 1, D 0 0, D 0 1;
     C 1 0, C 1 1, D 1 0, D 1 1]

noncomputable def jac12 (x : V) : Mat :=
  let u := c1 x; let v := c2 x
  blockMat (cMulMat (-(u ^ 2)⁻¹)) 0 (cMulMat (-(2 * u * v))) (cMulMat (-(u ^ 2)))

lemma hasFDerivAt_phi12 {x : V} (hx : c1 x ≠ 0) :
    HasFDerivAt phi12 (toCLM (jac12 x)) x := by
  have hnu : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
    have : 0 < Complex.normSq (c1 x) := Complex.normSq_pos.mpr hx
    simpa [c1, Complex.normSq_apply, sq] using this.ne'
  have hc : ∀ j : Idx, HasFDerivAt (fun y : V => y j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) j) x :=
    fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) j).hasFDerivAt
  have hd : HasFDerivAt (fun y : V => y 0 ^ 2 + y 1 ^ 2) _ x := ((hc 0).pow 2).add ((hc 1).pow 2)
  have hinv_eq : (-(c1 x ^ 2)⁻¹).re = (x 1 ^ 2 - x 0 ^ 2) / (x 0 ^ 2 + x 1 ^ 2) ^ 2 ∧
      (-(c1 x ^ 2)⁻¹).im = 2 * x 0 * x 1 / (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
    rw [Complex.neg_re, Complex.neg_im, Complex.inv_re, Complex.inv_im,
      show Complex.normSq (c1 x ^ 2) = Complex.normSq (c1 x) ^ 2 from map_pow Complex.normSq _ 2]
    simp [c1, Complex.normSq_apply, sq]; constructor <;> ring
  rw [show toCLM (jac12 x) =
    ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj (R := ℝ) i).comp (toCLM (jac12 x))
    from rfl, hasFDerivAt_pi]; intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have hfn : (fun y : V => phi12 y 0) = fun y => y 0 / (y 0 ^ 2 + y 1 ^ 2) := by
      ext y; simp [phi12, ofC, c1, Complex.inv_re, Complex.normSq_apply, sq]
    rw [hfn]; refine (HasFDerivAt_div (hc 0) hd hnu).congr_fderiv ?_
    ext w; change _ = (jac12 x *ᵥ w) 0; dsimp only [jac12]
    simp only [blockMat, cMulMat, hinv_eq.1, hinv_eq.2, Matrix.zero_apply, mulVec, dotProduct,
      Fin.sum_univ_four, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, _root_.add_apply, _root_.sub_apply,
      _root_.smul_apply, smul_eq_mul, nsmul_eq_mul, ContinuousLinearMap.proj_apply]
    field_simp [hnu]; ring
  · have hfn : (fun y : V => phi12 y 1) = fun y => -y 1 / (y 0 ^ 2 + y 1 ^ 2) := by
      ext y; simp [phi12, ofC, c1, Complex.inv_im, Complex.normSq_apply, sq]
    rw [hfn]; refine (HasFDerivAt_div (hc 1).neg hd hnu).congr_fderiv ?_
    ext w; change _ = (jac12 x *ᵥ w) 1; dsimp only [jac12]
    simp only [blockMat, cMulMat, hinv_eq.1, hinv_eq.2, Matrix.zero_apply, mulVec, dotProduct,
      Fin.sum_univ_four, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, _root_.add_apply, _root_.sub_apply,
      _root_.neg_apply, Pi.neg_apply, _root_.smul_apply,
      smul_eq_mul, nsmul_eq_mul, ContinuousLinearMap.proj_apply]
    field_simp [hnu]; ring
  · have hfn : (fun y : V => phi12 y 2) =
        fun y => -((y 0 ^ 2 - y 1 ^ 2) * y 2 - 2 * y 0 * y 1 * y 3) := by
      ext y; simp only [phi12, ofC, c1, c2, sq, Fin.isValue, Matrix.cons_val, Complex.neg_re, Complex.mul_re, Complex.mul_im]; ring
    rw [hfn]
    refine ((((((hc 0).pow 2).sub ((hc 1).pow 2)).mul (hc 2)).sub
      ((((hc 0).const_mul 2).mul (hc 1)).mul (hc 3))).neg).congr_fderiv ?_
    ext w; simp [jac12, blockMat, cMulMat, c1, c2, sq, toCLM_apply, dotProduct,
      Fin.sum_univ_four]; ring
  · have hfn : (fun y : V => phi12 y 3) =
        fun y => -((y 0 ^ 2 - y 1 ^ 2) * y 3 + 2 * y 0 * y 1 * y 2) := by
      ext y; simp only [phi12, ofC, c1, c2, sq, Fin.isValue, Matrix.cons_val, Complex.neg_im, Complex.mul_re, Complex.mul_im]; ring
    rw [hfn]
    refine ((((((hc 0).pow 2).sub ((hc 1).pow 2)).mul (hc 3)).add
      ((((hc 0).const_mul 2).mul (hc 1)).mul (hc 2))).neg).congr_fderiv ?_
    ext w; simp [jac12, blockMat, cMulMat, c1, c2, sq, toCLM_apply, dotProduct,
      Fin.sum_univ_four]; ring

/-- Rank-1 decomposition of `form1 F Fp x * S0` making pullback proofs instant. -/
lemma form1_mul_S0_quad (F Fp : ℝ → ℝ) (x w : V) :
    dotProduct w ((form1 F Fp x * S0) *ᵥ w) =
      (F (argT x) / baseS x ^ 2) * (w 0 ^ 2 + w 1 ^ 2) +
      (baseS x ^ 2 * Fp (argT x) / 2) *
        ((w 2 + 2 * (x 2 * x 0 + x 3 * x 1) / baseS x * w 0 -
            2 * (x 3 * x 0 - x 2 * x 1) / baseS x * w 1) ^ 2 +
         (w 3 + 2 * (x 3 * x 0 - x 2 * x 1) / baseS x * w 0 +
            2 * (x 2 * x 0 + x 3 * x 1) / baseS x * w 1) ^ 2) := by
  have hS : baseS x ≠ 0 := (baseS_pos x).ne'
  simp only [dotProduct, mulVec, form1, S0, fibN, Matrix.mul_apply, Matrix.of_apply,
    Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hS]; ring

lemma mat_eq_of_quad {P Q : Mat} (hP : Pᵀ = P) (hQ : Qᵀ = Q)
    (hq : ∀ w : V, dotProduct w (P *ᵥ w) = dotProduct w (Q *ᵥ w)) : P = Q := by
  have hbil : ∀ M : Mat, Mᵀ = M → ∀ u v : V,
      dotProduct (u + v) (M *ᵥ (u + v)) - dotProduct u (M *ᵥ u) - dotProduct v (M *ᵥ v) =
        2 * dotProduct u (M *ᵥ v) := fun M hM u v => by
    have hsym : dotProduct v (M *ᵥ u) = dotProduct u (M *ᵥ v) := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hM]
    simp only [mulVec_add, add_dotProduct, dotProduct_add, hsym]; ring
  ext i j
  have h1 : 2 * dotProduct (Pi.single i 1) (P *ᵥ Pi.single j 1) =
      2 * dotProduct (Pi.single i 1) (Q *ᵥ Pi.single j 1) := by
    rw [← hbil P hP, ← hbil Q hQ, hq, hq, hq]
  have h2 : dotProduct (Pi.single i 1) (P *ᵥ Pi.single j 1) =
      dotProduct (Pi.single i 1) (Q *ᵥ Pi.single j 1) := by linarith
  simpa [mulVec, dotProduct, Pi.single_apply] using h2

lemma jac12_pullback {x : V} (hx : c1 x ≠ 0) :
    (∀ F Fp : ℝ → ℝ, (jac12 x)ᵀ * (form1 F Fp (phi12 x) * S0) * jac12 x = form1 F Fp x * S0) ∧
    jac12 x * S0 = S0 * jac12 x ∧
    (jac12 x)ᵀ * S1 * jac12 x = S1 ∧
    IsUnit (jac12 x).det := by
  have hnu : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
    have : 0 < Complex.normSq (c1 x) := Complex.normSq_pos.mpr hx
    simpa [c1, Complex.normSq_apply, sq] using this.ne'
  have hinv_eq : (-(c1 x ^ 2)⁻¹).re = (x 1 ^ 2 - x 0 ^ 2) / (x 0 ^ 2 + x 1 ^ 2) ^ 2 ∧
      (-(c1 x ^ 2)⁻¹).im = 2 * x 0 * x 1 / (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
    rw [Complex.neg_re, Complex.neg_im, Complex.inv_re, Complex.inv_im,
      show Complex.normSq (c1 x ^ 2) = Complex.normSq (c1 x) ^ 2 from map_pow Complex.normSq _ 2]
    simp [c1, Complex.normSq_apply, sq]; constructor <;> ring
  have hphi : phi12 x 0 = x 0 / (x 0 ^ 2 + x 1 ^ 2) ∧
      phi12 x 1 = -x 1 / (x 0 ^ 2 + x 1 ^ 2) ∧
      phi12 x 2 = -((x 0 ^ 2 - x 1 ^ 2) * x 2 - 2 * x 0 * x 1 * x 3) ∧
      phi12 x 3 = -((x 0 ^ 2 - x 1 ^ 2) * x 3 + 2 * x 0 * x 1 * x 2) :=
    ⟨by simp [phi12, ofC, c1, Complex.inv_re, Complex.normSq_apply, sq],
     by simp [phi12, ofC, c1, Complex.inv_im, Complex.normSq_apply, sq],
     by simp only [phi12, ofC, c1, c2, sq, Fin.isValue, Matrix.cons_val, Complex.neg_re,
          Complex.mul_re, Complex.mul_im]; ring,
     by simp only [phi12, ofC, c1, c2, sq, Fin.isValue, Matrix.cons_val, Complex.neg_im,
          Complex.mul_im, Complex.mul_re]; ring⟩
  have hS : baseS (phi12 x) = baseS x / (x 0 ^ 2 + x 1 ^ 2) := by
    simp only [baseS, hphi.1, hphi.2.1]; field_simp [hnu]; ring
  have hN : fibN (phi12 x) = (x 0 ^ 2 + x 1 ^ 2) ^ 2 * fibN x := by
    simp only [fibN, hphi.2.2.1, hphi.2.2.2]; ring
  have hT : argT (phi12 x) = argT x := by
    simp only [argT, hS, hN]; field_simp [hnu]
  have hS0 : baseS x ≠ 0 := (baseS_pos x).ne'
  have hdet : IsUnit (jac12 x).det := by
    have hxp : c1 (phi12 x) ≠ 0 := inv_ne_zero hx
    have hinvol : ∀ y, c1 y ≠ 0 → phi12 (phi12 y) = y := fun y hy => by
      have h1 : (c1 y)⁻¹ ^ 2 = (c1 y ^ 2)⁻¹ := inv_pow _ _
      have h2 : -((c1 y ^ 2)⁻¹ * -(c1 y ^ 2 * c2 y)) = c2 y := by
        have := pow_ne_zero 2 hy; field_simp [this]
      have h3 : phi12 (phi12 y) = ofC (c1 y) (c2 y) := by
        change ofC ((c1 y)⁻¹)⁻¹ (-((c1 y)⁻¹ ^ 2 * -(c1 y ^ 2 * c2 y))) = _
        rw [inv_inv, h1, h2]
      rw [h3]; ext i; fin_cases i <;> rfl
    have hopen : IsOpen {y : V | c1 y ≠ 0} :=
      isOpen_compl_singleton.preimage (by
        have : c1 = fun y : V => (y 0 : ℂ) + (y 1 : ℂ) * Complex.I := by
          ext y : 1; apply Complex.ext <;> simp [c1]
        rw [this]; fun_prop)
    have hcomp := ((hasFDerivAt_phi12 hxp).comp x (hasFDerivAt_phi12 hx)).unique
      ((hasFDerivAt_id x).congr_of_eventuallyEq ((hopen.eventually_mem hx).mono hinvol))
    have hmul : jac12 (phi12 x) * jac12 x = 1 := by
      ext i j
      have := congrFun (DFunLike.congr_fun hcomp (Pi.single j 1)) i
      simpa [Matrix.mul_apply, mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using this
    exact isUnit_iff_exists_inv'.mpr ⟨(jac12 (phi12 x)).det, by rw [← det_mul, hmul, det_one]⟩
  have hfsym : ∀ F Fp y, (form1 F Fp y * S0)ᵀ = form1 F Fp y * S0 := fun F Fp y => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [form1, S0, Matrix.mul_apply, Fin.sum_univ_four]
  refine ⟨fun F Fp => ?_, ?_, ?_, hdet⟩
  · refine mat_eq_of_quad
      (by rw [transpose_mul, transpose_mul, hfsym, transpose_transpose, ← Matrix.mul_assoc])
      (hfsym F Fp x) fun w => ?_
    have hlhs : dotProduct w (((jac12 x)ᵀ * (form1 F Fp (phi12 x) * S0) * jac12 x) *ᵥ w) =
        dotProduct (jac12 x *ᵥ w) ((form1 F Fp (phi12 x) * S0) *ᵥ (jac12 x *ᵥ w)) :=
      (pullsBack_iff_mat _ _ _).mpr rfl w w
    rw [hlhs, form1_mul_S0_quad, form1_mul_S0_quad, hT, hS, hphi.1, hphi.2.1, hphi.2.2.1, hphi.2.2.2]
    have hjw : ∀ i : Idx, (jac12 x *ᵥ w) i = match i with
        | 0 => ((x 1 ^ 2 - x 0 ^ 2) * w 0 - 2 * x 0 * x 1 * w 1) / (x 0 ^ 2 + x 1 ^ 2) ^ 2
        | 1 => (2 * x 0 * x 1 * w 0 + (x 1 ^ 2 - x 0 ^ 2) * w 1) / (x 0 ^ 2 + x 1 ^ 2) ^ 2
        | 2 => -2 * (x 0 * x 2 - x 1 * x 3) * w 0 + 2 * (x 0 * x 3 + x 1 * x 2) * w 1 -
            (x 0 ^ 2 - x 1 ^ 2) * w 2 + 2 * x 0 * x 1 * w 3
        | 3 => -2 * (x 0 * x 3 + x 1 * x 2) * w 0 - 2 * (x 0 * x 2 - x 1 * x 3) * w 1 -
            2 * x 0 * x 1 * w 2 - (x 0 ^ 2 - x 1 ^ 2) * w 3 := fun i => by
      fin_cases i <;>
        (dsimp only [jac12, blockMat, cMulMat]; try rw [hinv_eq.1]; try rw [hinv_eq.2]
         simp [c1, c2, mulVec, dotProduct, Fin.sum_univ_four, sq]; field_simp [hnu]; try ring)
    simp only [hjw 0, hjw 1, hjw 2, hjw 3]
    have h1 : (((x 1 ^ 2 - x 0 ^ 2) * w 0 - 2 * x 0 * x 1 * w 1) / (x 0 ^ 2 + x 1 ^ 2) ^ 2) ^ 2 +
        ((2 * x 0 * x 1 * w 0 + (x 1 ^ 2 - x 0 ^ 2) * w 1) / (x 0 ^ 2 + x 1 ^ 2) ^ 2) ^ 2 =
        (w 0 ^ 2 + w 1 ^ 2) / (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by field_simp [hnu]; ring
    rw [h1]; congr 1
    · field_simp [hnu, hS0]
    · set L0 := w 2 + 2 * (x 2 * x 0 + x 3 * x 1) / baseS x * w 0 -
        2 * (x 3 * x 0 - x 2 * x 1) / baseS x * w 1
      set L1 := w 3 + 2 * (x 3 * x 0 - x 2 * x 1) / baseS x * w 0 +
        2 * (x 2 * x 0 + x 3 * x 1) / baseS x * w 1
      have l0 : -2 * (x 0 * x 2 - x 1 * x 3) * w 0 + 2 * (x 0 * x 3 + x 1 * x 2) * w 1 -
          (x 0 ^ 2 - x 1 ^ 2) * w 2 + 2 * x 0 * x 1 * w 3 +
          2 * (-((x 0 ^ 2 - x 1 ^ 2) * x 2 - 2 * x 0 * x 1 * x 3) * (x 0 / (x 0 ^ 2 + x 1 ^ 2)) +
            -((x 0 ^ 2 - x 1 ^ 2) * x 3 + 2 * x 0 * x 1 * x 2) * (-x 1 / (x 0 ^ 2 + x 1 ^ 2))) /
            (baseS x / (x 0 ^ 2 + x 1 ^ 2)) *
            (((x 1 ^ 2 - x 0 ^ 2) * w 0 - 2 * x 0 * x 1 * w 1) / (x 0 ^ 2 + x 1 ^ 2) ^ 2) -
          2 * (-((x 0 ^ 2 - x 1 ^ 2) * x 3 + 2 * x 0 * x 1 * x 2) * (x 0 / (x 0 ^ 2 + x 1 ^ 2)) -
            -((x 0 ^ 2 - x 1 ^ 2) * x 2 - 2 * x 0 * x 1 * x 3) * (-x 1 / (x 0 ^ 2 + x 1 ^ 2))) /
            (baseS x / (x 0 ^ 2 + x 1 ^ 2)) *
            ((2 * x 0 * x 1 * w 0 + (x 1 ^ 2 - x 0 ^ 2) * w 1) / (x 0 ^ 2 + x 1 ^ 2) ^ 2) =
          -(x 0 ^ 2 - x 1 ^ 2) * L0 + 2 * x 0 * x 1 * L1 := by
        simp only [L0, L1]; dsimp only [baseS] at hS0 ⊢; field_simp [hnu, hS0]; ring
      have l1 : -2 * (x 0 * x 3 + x 1 * x 2) * w 0 - 2 * (x 0 * x 2 - x 1 * x 3) * w 1 -
          2 * x 0 * x 1 * w 2 - (x 0 ^ 2 - x 1 ^ 2) * w 3 +
          2 * (-((x 0 ^ 2 - x 1 ^ 2) * x 3 + 2 * x 0 * x 1 * x 2) * (x 0 / (x 0 ^ 2 + x 1 ^ 2)) -
            -((x 0 ^ 2 - x 1 ^ 2) * x 2 - 2 * x 0 * x 1 * x 3) * (-x 1 / (x 0 ^ 2 + x 1 ^ 2))) /
            (baseS x / (x 0 ^ 2 + x 1 ^ 2)) *
            (((x 1 ^ 2 - x 0 ^ 2) * w 0 - 2 * x 0 * x 1 * w 1) / (x 0 ^ 2 + x 1 ^ 2) ^ 2) +
          2 * (-((x 0 ^ 2 - x 1 ^ 2) * x 2 - 2 * x 0 * x 1 * x 3) * (x 0 / (x 0 ^ 2 + x 1 ^ 2)) +
            -((x 0 ^ 2 - x 1 ^ 2) * x 3 + 2 * x 0 * x 1 * x 2) * (-x 1 / (x 0 ^ 2 + x 1 ^ 2))) /
            (baseS x / (x 0 ^ 2 + x 1 ^ 2)) *
            ((2 * x 0 * x 1 * w 0 + (x 1 ^ 2 - x 0 ^ 2) * w 1) / (x 0 ^ 2 + x 1 ^ 2) ^ 2) =
          -2 * x 0 * x 1 * L0 - (x 0 ^ 2 - x 1 ^ 2) * L1 := by
        simp only [L0, L1]; dsimp only [baseS] at hS0 ⊢; field_simp [hnu, hS0]; ring
      rw [l0, l1]; field_simp [hnu, hS0]; ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      (simp [jac12, blockMat, cMulMat, S0, Matrix.mul_apply, Fin.sum_univ_four]; try ring)
  · ext i j; fin_cases i <;> fin_cases j <;>
      (dsimp only [jac12, blockMat, cMulMat]; try rw [hinv_eq.1]; try rw [hinv_eq.2]
       simp [c1, c2, S1, Matrix.mul_apply, Fin.sum_univ_four, sq]
       try (field_simp [hnu]; try ring))

noncomputable def jacInf1 (z : V) : Mat :=
  let z1 := c1 z; let z2 := c2 z
  blockMat (cMulMat (-(z2 / z1 ^ 2))) (cMulMat z1⁻¹) (cMulMat (2 * z1)) 0

noncomputable def jacInf1Inv (z : V) : Mat :=
  let z1 := c1 z; let z2 := c2 z
  blockMat 0 (cMulMat (2 * z1)⁻¹) (cMulMat z1) (cMulMat (z2 / (2 * z1 ^ 2)))

lemma hasFDerivAt_phiInf1 {z : V} (hz : c1 z ≠ 0) :
    HasFDerivAt phiInf1 (toCLM (jacInf1 z)) z := by
  have hn1 : z 0 ^ 2 + z 1 ^ 2 ≠ 0 := by
    have : 0 < Complex.normSq (c1 z) := Complex.normSq_pos.mpr hz
    simpa [c1, Complex.normSq_apply, sq] using this.ne'
  have hc : ∀ j : Idx, HasFDerivAt (fun y : V => y j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) j) z :=
    fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) j).hasFDerivAt
  have hd : HasFDerivAt (fun y : V => y 0 ^ 2 + y 1 ^ 2) _ z := ((hc 0).pow 2).add ((hc 1).pow 2)
  rw [show toCLM (jacInf1 z) =
    ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj (R := ℝ) i).comp (toCLM (jacInf1 z))
    from rfl, hasFDerivAt_pi]; intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have hfn : (fun y : V => phiInf1 y 0) =
        fun y => (y 2 * y 0 + y 3 * y 1) / (y 0 ^ 2 + y 1 ^ 2) := by
      ext y; simp [phiInf1, ofC, c1, c2, Complex.div_re, Complex.normSq_apply, sq]; ring
    rw [hfn]
    refine (HasFDerivAt_div (((hc 2).mul (hc 0)).add ((hc 3).mul (hc 1))) hd hn1).congr_fderiv ?_
    ext w; change _ = (jacInf1 z *ᵥ w) _; dsimp only [jacInf1]
    have hqre : (-(c2 z / c1 z ^ 2)).re =
        -((z 2 * (z 0 ^ 2 - z 1 ^ 2) + 2 * z 0 * z 1 * z 3) / (z 0 ^ 2 + z 1 ^ 2) ^ 2) := by
      rw [Complex.neg_re, Complex.div_re,
        show Complex.normSq (c1 z ^ 2) = Complex.normSq (c1 z) ^ 2 from map_pow Complex.normSq _ 2]
      simp [c1, c2, Complex.normSq_apply, sq]; ring
    have hqim : (-(c2 z / c1 z ^ 2)).im =
        -((z 3 * (z 0 ^ 2 - z 1 ^ 2) - 2 * z 0 * z 1 * z 2) / (z 0 ^ 2 + z 1 ^ 2) ^ 2) := by
      rw [Complex.neg_im, Complex.div_im,
        show Complex.normSq (c1 z ^ 2) = Complex.normSq (c1 z) ^ 2 from map_pow Complex.normSq _ 2]
      simp [c1, c2, Complex.normSq_apply, sq]; ring
    simp only [blockMat, cMulMat, hqre, hqim, Complex.inv_re, Complex.inv_im,
      Complex.normSq_apply, Matrix.zero_apply, mulVec, dotProduct, Fin.sum_univ_four,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      _root_.add_apply, _root_.sub_apply, _root_.smul_apply, Pi.add_apply,
      Pi.mul_apply, smul_eq_mul, nsmul_eq_mul, ContinuousLinearMap.proj_apply]
    dsimp only [c1]
    rw [show z 0 * z 0 + z 1 * z 1 = z 0 ^ 2 + z 1 ^ 2 by ring]
    field_simp [hn1]; ring
  · have hfn : (fun y : V => phiInf1 y 1) =
        fun y => (y 3 * y 0 - y 2 * y 1) / (y 0 ^ 2 + y 1 ^ 2) := by
      ext y; simp [phiInf1, ofC, c1, c2, Complex.div_im, Complex.normSq_apply, sq]; ring
    rw [hfn]
    refine (HasFDerivAt_div (((hc 3).mul (hc 0)).sub ((hc 2).mul (hc 1))) hd hn1).congr_fderiv ?_
    ext w; change _ = (jacInf1 z *ᵥ w) _; dsimp only [jacInf1]
    have hqre : (-(c2 z / c1 z ^ 2)).re =
        -((z 2 * (z 0 ^ 2 - z 1 ^ 2) + 2 * z 0 * z 1 * z 3) / (z 0 ^ 2 + z 1 ^ 2) ^ 2) := by
      rw [Complex.neg_re, Complex.div_re,
        show Complex.normSq (c1 z ^ 2) = Complex.normSq (c1 z) ^ 2 from map_pow Complex.normSq _ 2]
      simp [c1, c2, Complex.normSq_apply, sq]; ring
    have hqim : (-(c2 z / c1 z ^ 2)).im =
        -((z 3 * (z 0 ^ 2 - z 1 ^ 2) - 2 * z 0 * z 1 * z 2) / (z 0 ^ 2 + z 1 ^ 2) ^ 2) := by
      rw [Complex.neg_im, Complex.div_im,
        show Complex.normSq (c1 z ^ 2) = Complex.normSq (c1 z) ^ 2 from map_pow Complex.normSq _ 2]
      simp [c1, c2, Complex.normSq_apply, sq]; ring
    simp only [blockMat, cMulMat, hqre, hqim, Complex.inv_re, Complex.inv_im,
      Complex.normSq_apply, Matrix.zero_apply, mulVec, dotProduct, Fin.sum_univ_four,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      _root_.add_apply, _root_.sub_apply, _root_.smul_apply, Pi.sub_apply,
      Pi.mul_apply, smul_eq_mul, nsmul_eq_mul, ContinuousLinearMap.proj_apply]
    dsimp only [c1]
    rw [show z 0 * z 0 + z 1 * z 1 = z 0 ^ 2 + z 1 ^ 2 by ring]
    field_simp [hn1]; ring
  · have hfn : (fun y : V => phiInf1 y 2) = fun y => y 0 ^ 2 - y 1 ^ 2 := by
      ext y; simp [phiInf1, ofC, c1, sq]
    rw [hfn]; refine (((hc 0).pow 2).sub ((hc 1).pow 2)).congr_fderiv ?_
    ext w; simp [jacInf1, blockMat, cMulMat, c1, toCLM_apply, dotProduct,
      Fin.sum_univ_four]; ring
  · have hfn : (fun y : V => phiInf1 y 3) = fun y => 2 * y 0 * y 1 := by
      ext y; simp [phiInf1, ofC, c1, sq]; ring
    rw [hfn]; refine ((((hc 0).const_mul 2).mul (hc 1))).congr_fderiv ?_
    ext w; simp [jacInf1, blockMat, cMulMat, c1, toCLM_apply, dotProduct,
      Fin.sum_univ_four]; ring

lemma cMulMat_mul (a b : ℂ) : cMulMat a * cMulMat b = cMulMat (a * b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cMulMat, Matrix.mul_apply] <;> ring

lemma jacInf1_inv {z : V} (hz : c1 z ≠ 0) :
    jacInf1 z * jacInf1Inv z = 1 ∧ jacInf1Inv z * jacInf1 z = 1 := by
  have block_mul : ∀ A B C D E F G H : Matrix (Fin 2) (Fin 2) ℝ,
      blockMat A B C D * blockMat E F G H =
        blockMat (A * E + B * G) (A * F + B * H) (C * E + D * G) (C * F + D * H) := by
    intro A B C D E F G H
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [blockMat, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  have cadd : ∀ a b, cMulMat a + cMulMat b = cMulMat (a + b) := fun a b => by
    ext i j; fin_cases i <;> fin_cases j <;> (simp [cMulMat]; try ring)
  have c0 : (0 : Matrix (Fin 2) (Fin 2) ℝ) = cMulMat 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [cMulMat]
  have c1m : blockMat (cMulMat 1) (cMulMat 0) (cMulMat 0) (cMulMat 1) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [blockMat, cMulMat]
  have h2z : 2 * c1 z ≠ 0 := mul_ne_zero two_ne_zero hz
  have h2z2 : 2 * c1 z ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hz)
  constructor <;>
    simp only [jacInf1, jacInf1Inv, c0, block_mul, cMulMat_mul, cadd, ← c1m]
  · congr 2 <;> (field_simp [hz, h2z, h2z2]; try ring)
  · congr 2 <;> (field_simp [hz, h2z, h2z2]; try ring)

lemma jacInf1_pullback {z : V} (hz : c1 z ≠ 0) (hs : 0 < normSq z) :
    (∀ (F Fp : ℝ → ℝ),
      (jacInf1 z)ᵀ * (form1 F Fp (phiInf1 z) * S0) * jacInf1 z =
        (F (argT (phiInf1 z)) / normSq z) • (1 : Mat) +
        ((2 * normSq z * Fp (argT (phiInf1 z)) - F (argT (phiInf1 z)) / normSq z) / normSq z) •
          projMat z) ∧
    argT (phiInf1 z) = normSq z ^ 2 ∧
    jacInf1 z * S0 = S0 * jacInf1 z ∧
    (jacInf1 z)ᵀ * ((-(1 / 2 : ℝ)) • S1) * jacInf1 z = S1 := by
  have hn1 : z 0 ^ 2 + z 1 ^ 2 ≠ 0 := by
    have : 0 < Complex.normSq (c1 z) := Complex.normSq_pos.mpr hz
    simpa [c1, Complex.normSq_apply, sq] using this.ne'
  have hs0 : normSq z ≠ 0 := hs.ne'
  have hq : (-(c2 z / c1 z ^ 2)).re =
        -((z 2 * (z 0 ^ 2 - z 1 ^ 2) + 2 * z 0 * z 1 * z 3) / (z 0 ^ 2 + z 1 ^ 2) ^ 2) ∧
      (-(c2 z / c1 z ^ 2)).im =
        -((z 3 * (z 0 ^ 2 - z 1 ^ 2) - 2 * z 0 * z 1 * z 2) / (z 0 ^ 2 + z 1 ^ 2) ^ 2) := by
    rw [Complex.neg_re, Complex.neg_im, Complex.div_re, Complex.div_im,
      show Complex.normSq (c1 z ^ 2) = Complex.normSq (c1 z) ^ 2 from map_pow Complex.normSq _ 2]
    simp [c1, c2, Complex.normSq_apply, sq]; constructor <;> ring
  have hphi : phiInf1 z 0 = (z 2 * z 0 + z 3 * z 1) / (z 0 ^ 2 + z 1 ^ 2) ∧
      phiInf1 z 1 = (z 3 * z 0 - z 2 * z 1) / (z 0 ^ 2 + z 1 ^ 2) ∧
      phiInf1 z 2 = z 0 ^ 2 - z 1 ^ 2 ∧
      phiInf1 z 3 = 2 * z 0 * z 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (simp [phiInf1, ofC, c1, c2, Complex.div_re, Complex.div_im, Complex.normSq_apply, sq]; try ring)
  have hS : baseS (phiInf1 z) = normSq z / (z 0 ^ 2 + z 1 ^ 2) := by
    simp only [baseS, normSq, hphi.1, hphi.2.1]; field_simp [hn1]; ring
  have hN : fibN (phiInf1 z) = (z 0 ^ 2 + z 1 ^ 2) ^ 2 := by
    simp only [fibN, hphi.2.2.1, hphi.2.2.2]; ring
  have hT : argT (phiInf1 z) = normSq z ^ 2 := by
    simp only [argT, hS, hN]; field_simp [hn1]
  have hfsym : ∀ F Fp y, (form1 F Fp y * S0)ᵀ = form1 F Fp y * S0 := fun F Fp y => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [form1, S0, Matrix.mul_apply, Fin.sum_univ_four]
  have hPs : (projMat z)ᵀ = projMat z := by ext i j; simp [projMat, mul_comm]
  have hqr : (-(c2 z / c1 z ^ 2)).re =
      -((z 2 * (z 0 ^ 2 - z 1 ^ 2) + 2 * z 0 * z 1 * z 3) / (z 0 ^ 2 + z 1 ^ 2) ^ 2) := hq.1
  have hqi : (-(c2 z / c1 z ^ 2)).im =
      -((z 3 * (z 0 ^ 2 - z 1 ^ 2) - 2 * z 0 * z 1 * z 2) / (z 0 ^ 2 + z 1 ^ 2) ^ 2) := hq.2
  have hjw0 : ∀ w : V, (jacInf1 z *ᵥ w) 0 =
      (-((z 2 * (z 0 ^ 2 - z 1 ^ 2) + 2 * z 0 * z 1 * z 3) * w 0) +
        (z 3 * (z 0 ^ 2 - z 1 ^ 2) - 2 * z 0 * z 1 * z 2) * w 1 +
        (z 0 ^ 2 + z 1 ^ 2) * (z 0 * w 2 + z 1 * w 3)) / (z 0 ^ 2 + z 1 ^ 2) ^ 2 := fun w => by
    dsimp only [jacInf1, blockMat, cMulMat]; rw [hqr, hqi]
    simp [c1, Complex.inv_re, Complex.normSq_apply, sq, mulVec, dotProduct, Fin.sum_univ_four]
    field_simp [hn1]; ring
  have hjw1 : ∀ w : V, (jacInf1 z *ᵥ w) 1 =
      (-((z 3 * (z 0 ^ 2 - z 1 ^ 2) - 2 * z 0 * z 1 * z 2) * w 0) -
        (z 2 * (z 0 ^ 2 - z 1 ^ 2) + 2 * z 0 * z 1 * z 3) * w 1 +
        (z 0 ^ 2 + z 1 ^ 2) * (z 0 * w 3 - z 1 * w 2)) / (z 0 ^ 2 + z 1 ^ 2) ^ 2 := fun w => by
    dsimp only [jacInf1, blockMat, cMulMat]; rw [hqr, hqi]
    simp [c1, Complex.inv_im, Complex.normSq_apply, sq, mulVec, dotProduct, Fin.sum_univ_four]
    field_simp [hn1]; ring
  refine ⟨fun F Fp => ?_, hT, ?_, ?_⟩
  · refine mat_eq_of_quad
      (by rw [transpose_mul, transpose_mul, hfsym, transpose_transpose, ← Matrix.mul_assoc])
      (by simp [transpose_add, transpose_smul, hPs]) fun w => ?_
    have hlhs : dotProduct w (((jacInf1 z)ᵀ * (form1 F Fp (phiInf1 z) * S0) * jacInf1 z) *ᵥ w) =
        dotProduct (jacInf1 z *ᵥ w) ((form1 F Fp (phiInf1 z) * S0) *ᵥ (jacInf1 z *ᵥ w)) :=
      (pullsBack_iff_mat _ _ _).mpr rfl w w
    rw [hlhs, form1_mul_S0_quad, hS, hphi.1, hphi.2.1, hphi.2.2.1, hphi.2.2.2]
    generalize F (argT (phiInf1 z)) = f; generalize Fp (argT (phiInf1 z)) = fp
    let d1 := z 0 ^ 2 + z 1 ^ 2
    have hd1 : d1 ≠ 0 := hn1
    have hjw01 : ((jacInf1 z *ᵥ w) 0) ^ 2 + ((jacInf1 z *ᵥ w) 1) ^ 2 =
        ((z 0 * w 2 - z 1 * w 3 - z 2 * w 0 + z 3 * w 1) ^ 2 +
         (z 0 * w 3 + z 1 * w 2 - z 2 * w 1 - z 3 * w 0) ^ 2) / d1 ^ 2 := by
      have h0 := hjw0 w; have h1 := hjw1 w
      rw [h0, h1]; dsimp only [d1] at hd1 ⊢; field_simp [hd1]; ring
    have hjw2 : (jacInf1 z *ᵥ w) 2 = 2 * (z 0 * w 0 - z 1 * w 1) := by
      simp [jacInf1, blockMat, cMulMat, c1, mulVec, dotProduct, Fin.sum_univ_four]; ring
    have hjw3 : (jacInf1 z *ᵥ w) 3 = 2 * (z 1 * w 0 + z 0 * w 1) := by
      simp [jacInf1, blockMat, cMulMat, c1, mulVec, dotProduct, Fin.sum_univ_four]; ring
    have hPquad : dotProduct w (projMat z *ᵥ w) =
        (z 0 * w 0 + z 1 * w 1 + z 2 * w 2 + z 3 * w 3) ^ 2 +
        (z 0 * w 1 - z 1 * w 0 + z 2 * w 3 - z 3 * w 2) ^ 2 := by
      simp [projMat, S0, mulVec, dotProduct, Fin.sum_univ_four]; ring
    have hlagr : ((jacInf1 z *ᵥ w) 0) ^ 2 + ((jacInf1 z *ᵥ w) 1) ^ 2 =
        (normSq z * dotProduct w w - dotProduct w (projMat z *ᵥ w)) / d1 ^ 2 := by
      rw [hjw01, hPquad]; simp only [normSq, dotProduct, Fin.sum_univ_four]; ring
    have hlam : ((jacInf1 z *ᵥ w) 2 +
          2 * ((z 0 ^ 2 - z 1 ^ 2) * ((z 2 * z 0 + z 3 * z 1) / d1) +
            2 * z 0 * z 1 * ((z 3 * z 0 - z 2 * z 1) / d1)) / (normSq z / d1) *
            (jacInf1 z *ᵥ w) 0 -
          2 * (2 * z 0 * z 1 * ((z 2 * z 0 + z 3 * z 1) / d1) -
            (z 0 ^ 2 - z 1 ^ 2) * ((z 3 * z 0 - z 2 * z 1) / d1)) / (normSq z / d1) *
            (jacInf1 z *ᵥ w) 1) ^ 2 +
        ((jacInf1 z *ᵥ w) 3 +
          2 * (2 * z 0 * z 1 * ((z 2 * z 0 + z 3 * z 1) / d1) -
            (z 0 ^ 2 - z 1 ^ 2) * ((z 3 * z 0 - z 2 * z 1) / d1)) / (normSq z / d1) *
            (jacInf1 z *ᵥ w) 0 +
          2 * ((z 0 ^ 2 - z 1 ^ 2) * ((z 2 * z 0 + z 3 * z 1) / d1) +
            2 * z 0 * z 1 * ((z 3 * z 0 - z 2 * z 1) / d1)) / (normSq z / d1) *
            (jacInf1 z *ᵥ w) 1) ^ 2 =
        4 * d1 ^ 2 / normSq z ^ 2 * dotProduct w (projMat z *ᵥ w) := by
      have e0 : (jacInf1 z *ᵥ w) 2 +
          2 * ((z 0 ^ 2 - z 1 ^ 2) * ((z 2 * z 0 + z 3 * z 1) / d1) +
            2 * z 0 * z 1 * ((z 3 * z 0 - z 2 * z 1) / d1)) / (normSq z / d1) *
            (jacInf1 z *ᵥ w) 0 -
          2 * (2 * z 0 * z 1 * ((z 2 * z 0 + z 3 * z 1) / d1) -
            (z 0 ^ 2 - z 1 ^ 2) * ((z 3 * z 0 - z 2 * z 1) / d1)) / (normSq z / d1) *
            (jacInf1 z *ᵥ w) 1 =
          2 / normSq z * ((z 0 ^ 2 - z 1 ^ 2) * (z 0 * w 0 + z 1 * w 1 + z 2 * w 2 + z 3 * w 3) -
            2 * z 0 * z 1 * (z 0 * w 1 - z 1 * w 0 + z 2 * w 3 - z 3 * w 2)) := by
        rw [hjw2, hjw0 w, hjw1 w]; dsimp only [d1, normSq] at hs0 hd1 ⊢
        field_simp [hd1, hs0]; ring
      have e1 : (jacInf1 z *ᵥ w) 3 +
          2 * (2 * z 0 * z 1 * ((z 2 * z 0 + z 3 * z 1) / d1) -
            (z 0 ^ 2 - z 1 ^ 2) * ((z 3 * z 0 - z 2 * z 1) / d1)) / (normSq z / d1) *
            (jacInf1 z *ᵥ w) 0 +
          2 * ((z 0 ^ 2 - z 1 ^ 2) * ((z 2 * z 0 + z 3 * z 1) / d1) +
            2 * z 0 * z 1 * ((z 3 * z 0 - z 2 * z 1) / d1)) / (normSq z / d1) *
            (jacInf1 z *ᵥ w) 1 =
          2 / normSq z * (2 * z 0 * z 1 * (z 0 * w 0 + z 1 * w 1 + z 2 * w 2 + z 3 * w 3) +
            (z 0 ^ 2 - z 1 ^ 2) * (z 0 * w 1 - z 1 * w 0 + z 2 * w 3 - z 3 * w 2)) := by
        rw [hjw3, hjw0 w, hjw1 w]; dsimp only [d1, normSq] at hs0 hd1 ⊢
        field_simp [hd1, hs0]; ring
      rw [e0, e1, hPquad]; dsimp only [d1]; field_simp [hs0]; ring
    rw [show z 0 ^ 2 + z 1 ^ 2 = d1 from rfl, hlagr, hlam, add_mulVec, smul_mulVec, smul_mulVec,
      one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    field_simp [hd1, hs0]; ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      (simp [jacInf1, blockMat, cMulMat, S0, Matrix.mul_apply, Fin.sum_univ_four]; try ring)
  · ext i j; fin_cases i <;> fin_cases j <;>
      (dsimp only [jacInf1, blockMat, cMulMat]; try rw [hqr]; try rw [hqi]
       simp [c1, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, sq, S1, Matrix.mul_apply,
         Fin.sum_univ_four]
       try (field_simp [hn1]; try ring))

lemma phiInf2_eq_comp (z : V) : phiInf2 z = phiInf1 (tauMat *ᵥ z) := by
  have hc1 : c1 (tauMat *ᵥ z) = Complex.I * c2 z := by
    apply Complex.ext <;> simp [c1, c2, tauMat, mulVec, dotProduct, Fin.sum_univ_four]
  have hc2 : c2 (tauMat *ᵥ z) = Complex.I * c1 z := by
    apply Complex.ext <;> simp [c1, c2, tauMat, mulVec, dotProduct, Fin.sum_univ_four]
  simp only [phiInf1, phiInf2, hc1, hc2, mul_pow, Complex.I_sq, neg_one_mul]
  rw [mul_div_mul_left _ _ Complex.I_ne_zero]

lemma orthogonal_preserves_Inf {A : Mat} (horth : Aᵀ * A = 1) (hS0 : A * S0 = S0 * A)
    (hS1 : Aᵀ * S1 * A = S1) (z : V) (hz : 1 < radius z) :
    normSq (A *ᵥ z) = normSq z ∧
    Aᵀ * gI (A *ᵥ z) * A = gI z ∧
    Aᵀ * hI (A *ᵥ z) * A = hI z ∧
    ∀ k v, toCLM A (JI k z *ᵥ v) = JI k (A *ᵥ z) *ᵥ toCLM A v := by
  have hns : normSq (A *ᵥ z) = normSq z := by
    rw [normSq_eq_dot, normSq_eq_dot, dotProduct_mulVec, vecMul_mulVec, horth, vecMul_one]
  have hP : Aᵀ * projMat (A *ᵥ z) * A = projMat z := by
    have hw : S0 *ᵥ (A *ᵥ z) = A *ᵥ (S0 *ᵥ z) := by
      rw [mulVec_mulVec, ← hS0, mulVec_mulVec]
    have hout : ∀ u : V, Aᵀ * (Matrix.of fun i j => (A *ᵥ u) i * (A *ᵥ u) j) * A =
        Matrix.of fun i j => u i * u j := fun u => by
      have h1 : ∀ p q, (Aᵀ * (Matrix.of fun i j => (A *ᵥ u) i * (A *ᵥ u) j) * A) p q =
          ((Aᵀ * A) *ᵥ u) p * ((Aᵀ * A) *ᵥ u) q := fun p q => by
        have hfac : ∀ p', ∑ i, A i p' * (A *ᵥ u) i = ((Aᵀ * A) *ᵥ u) p' := fun p' => by
          rw [← mulVec_mulVec]; simp [mulVec, dotProduct]
        calc (Aᵀ * (Matrix.of fun i j => (A *ᵥ u) i * (A *ᵥ u) j) * A) p q
            = (∑ i, A i p * (A *ᵥ u) i) * (∑ j, A j q * (A *ᵥ u) j) := by
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
                Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
          _ = _ := by rw [hfac p, hfac q]
      ext p q; rw [h1, horth, one_mulVec, Matrix.of_apply]
    have hsplit : projMat (A *ᵥ z) = (Matrix.of fun i j => (A *ᵥ z) i * (A *ᵥ z) j) +
        (Matrix.of fun i j => (A *ᵥ (S0 *ᵥ z)) i * (A *ᵥ (S0 *ᵥ z)) j) := by
      ext i j; simp [projMat, hw]
    rw [hsplit, mul_add, add_mul, hout z, hout (S0 *ᵥ z)]; rfl
  have hlin : ∀ F Fp : ℝ → ℝ, Aᵀ * (F (normSq (A *ᵥ z)) • (1 : Mat) +
      Fp (normSq (A *ᵥ z)) • projMat (A *ᵥ z)) * A =
      F (normSq z) • (1 : Mat) + Fp (normSq z) • projMat z := fun F Fp => by
    simp only [hns, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, horth, hP]
  have hg : Aᵀ * gI (A *ᵥ z) * A = gI z := by rw [gI_eq, gI_eq]; exact hlin FI FpI
  have hh : Aᵀ * hI (A *ᵥ z) * A = hI z := by rw [hI_eq, hI_eq]; exact hlin GI GpI
  have hAz : 1 < radius (A *ᵥ z) := by
    rw [radius_gt_one_iff, hns]; exact (radius_gt_one_iff z).mp hz
  obtain ⟨_, hgiA, _, h01A, _, _, _⟩ := alg_chartInf hAz
  obtain ⟨_, hgiZ, _, h01Z, _, _, _⟩ := alg_chartInf hz
  have hdet : IsUnit A.det :=
    isUnit_iff_exists_inv'.mpr ⟨(Aᵀ).det, by rw [← det_mul, horth, det_one]⟩
  refine ⟨hns, hg, hh, intertwine_J_of_pullsBack hg hgiA hdet hS0 ?_ h01Z h01A⟩
  change Aᵀ * (gI (A *ᵥ z) * (gInvI (A *ᵥ z) * S1)) * A = gI z * (gInvI z * S1)
  rw [← Matrix.mul_assoc (gI _), hgiA, Matrix.one_mul, ← Matrix.mul_assoc (gI z), hgiZ,
    Matrix.one_mul, hS1]

lemma gamma_props : gammaMatᵀ * gammaMat = 1 ∧ gammaMat * S0 = S0 * gammaMat ∧
    gammaMatᵀ * S1 * gammaMat = S1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [gammaMat, S0, S1, Matrix.mul_apply, Fin.sum_univ_four])

lemma tau_props : tauMatᵀ * tauMat = 1 ∧ tauMat * S0 = S0 * tauMat ∧
    tauMatᵀ * S1 * tauMat = S1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [tauMat, S0, S1, Matrix.mul_apply, Fin.sum_univ_four])

lemma neg_chart1 (x : V) :
    g1 (-x) = g1 x ∧ h1 (-x) = h1 x ∧ ∀ k, J1 k (-x) = J1 k x := by
  have hS : baseS (-x) = baseS x := by simp [baseS]
  have hN : fibN (-x) = fibN x := by simp [fibN]
  have hT : argT (-x) = argT x := by simp [argT, hS, hN]
  have hf : ∀ F Fp, form1 F Fp (-x) = form1 F Fp x := fun F Fp => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [form1, hS, hN, hT]
  have hgi : gInv1 (-x) = gInv1 x := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gInv1, hS, hT]
  exact ⟨by simp [g1, hf], by simp [h1, Ω1, hf], fun k => by fin_cases k <;> simp [J1, hgi]⟩

lemma hI_decay {z : V} (hz : 1 < radius z) (i j : Idx) :
    |hI z i j| ≤ 7 * (radius z) ^ (-(4 : ℝ)) := by
  have hs : 1 < normSq z := (radius_gt_one_iff z).mp hz
  let s := normSq z
  let sq := Real.sqrt (s ^ 2 + 1)
  have hsp : 0 < s := by linarith
  have hs_le_sq : s ≤ sq := by
    rw [← Real.sqrt_sq hsp.le]; exact Real.sqrt_le_sqrt (by linarith)
  have hsqp : 0 < sq := lt_of_lt_of_le hsp hs_le_sq
  have hG : |GI s| ≤ 1 / s ^ 2 := by
    unfold GI; change |(s * sq)⁻¹| ≤ 1 / s ^ 2
    rw [abs_of_pos (by positivity), one_div, inv_le_inv₀ (by positivity) (by positivity)]
    nlinarith
  have hGp : |GpI s| ≤ 3 / s ^ 3 := by
    unfold GpI; change |-(2 * s ^ 2 + 1) / (s ^ 2 * sq ^ 3)| ≤ 3 / s ^ 3
    rw [neg_div, abs_neg, abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq3 : s ^ 2 * s ^ 3 ≤ s ^ 2 * sq ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsp.le hs_le_sq 3) (sq_nonneg s)
    have hs5 : s ^ 3 ≤ s ^ 5 := pow_le_pow_right₀ hs.le (by decide)
    linarith
  have hcoord : ∀ a b : Idx, |z a * z b| ≤ s := fun a b => by
    have ha : z a ^ 2 + z b ^ 2 ≤ 2 * s := by
      have h1 : ∀ c : Idx, z c ^ 2 ≤ s := fun c => by
        fin_cases c <;> simp only [s, normSq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.isValue] <;> nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2),
          sq_nonneg (z 3)]
      linarith [h1 a, h1 b]
    rw [abs_mul]; nlinarith [sq_nonneg (|z a| - |z b|), sq_abs (z a), sq_abs (z b)]
  have hP : |projMat z i j| ≤ 2 * s := by
    have hw : ∀ a : Idx, |(S0 *ᵥ z) a| = |z (match a with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2)| := by
      intro a; fin_cases a <;> simp [S0, mulVec, dotProduct, Fin.sum_univ_four]
    dsimp only [projMat, Matrix.of_apply]
    refine (abs_add_le _ _).trans ?_
    have h2 : |(S0 *ᵥ z) i * (S0 *ᵥ z) j| ≤ s := by
      rw [abs_mul, hw i, hw j, ← abs_mul]; exact hcoord _ _
    linarith [hcoord i j]
  have h1 : |(1 : Mat) i j| ≤ 1 := by by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hrpow : (radius z) ^ (-(4 : ℝ)) = 1 / s ^ 2 := by
    have hrp : 0 < radius z := by linarith
    have hr2 : radius z ^ 2 = s := by
      simp only [radius, s, normSq_eq_dot]; exact Real.sq_sqrt (by linarith [normSq_eq_dot z])
    rw [show (-(4 : ℝ)) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hrp.le, Real.rpow_natCast,
      show radius z ^ 4 = (radius z ^ 2) ^ 2 by ring, hr2, one_div]
  rw [hI_eq, hrpow]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  calc |GI s * (1 : Mat) i j + GpI s * projMat z i j|
      ≤ |GI s| * |(1 : Mat) i j| + |GpI s| * |projMat z i j| := by
        simpa only [abs_mul] using abs_add_le (GI s * (1 : Mat) i j) (GpI s * projMat z i j)
    _ ≤ (1 / s ^ 2) * 1 + (3 / s ^ 3) * (2 * s) :=
        add_le_add (mul_le_mul hG h1 (abs_nonneg _) (by positivity))
          (mul_le_mul hGp hP (abs_nonneg _) (by positivity))
    _ = 7 * (1 / s ^ 2) := by field_simp [hsp.ne']; ring


lemma compat_symm {M : Type} [TopologicalSpace M] {C D : Chart M} (h : Compatible C D) :
    Compatible D C := by
  intro y hy x hx hyx
  obtain ⟨e, hxs, hex, hsc, htd, hce, hcs, hprop⟩ := h x hx y hy hyx.symm
  refine ⟨e.symm, hex ▸ e.map_source hxs, by rw [← hex, e.left_inv hxs], htd, hsc, hcs, hce, ?_⟩
  intro w hw
  have hzs : e.symm w ∈ e.source := e.map_target hw
  have hez : e (e.symm w) = w := e.right_inv hw
  obtain ⟨hp, hgm, hhm, hJm⟩ := hprop (e.symm w) hzs
  have hde : DifferentiableAt ℝ e (e.symm w) :=
    (hce.differentiableOn (by simp)).differentiableAt (e.open_source.mem_nhds hzs)
  have hds : DifferentiableAt ℝ e.symm w :=
    (hcs.differentiableOn (by simp)).differentiableAt (e.open_target.mem_nhds hw)
  have hcomp1 : (fderiv ℝ e (e.symm w)).comp (fderiv ℝ e.symm w) = ContinuousLinearMap.id ℝ V := by
    rw [← fderiv_comp w hde hds]
    exact (Filter.EventuallyEq.fderiv_eq
      ((e.open_target.eventually_mem hw).mono fun u hu => e.right_inv hu)).trans fderiv_fun_id
  have hcomp2 : (fderiv ℝ e.symm w).comp (fderiv ℝ e (e.symm w)) = ContinuousLinearMap.id ℝ V := by
    have hds' : DifferentiableAt ℝ e.symm (e (e.symm w)) := by rwa [hez]
    have h1 := fderiv_comp (e.symm w) hds' hde
    rw [hez] at h1; rw [← h1]
    exact (Filter.EventuallyEq.fderiv_eq
      ((e.open_source.eventually_mem hzs).mono fun u hu => e.left_inv hu)).trans fderiv_fun_id
  have hLR : ∀ u, fderiv ℝ e (e.symm w) (fderiv ℝ e.symm w u) = u :=
    fun u => DFunLike.congr_fun hcomp1 u
  have hRL : ∀ u, fderiv ℝ e.symm w (fderiv ℝ e (e.symm w) u) = u :=
    fun u => DFunLike.congr_fun hcomp2 u
  refine ⟨by rw [hp, hez], fun u v => ?_, fun u v => ?_, fun k v => ?_⟩
  · have := hgm (fderiv ℝ e.symm w u) (fderiv ℝ e.symm w v)
    rw [hLR, hLR, hez] at this; exact this.symm
  · have := hhm (fderiv ℝ e.symm w u) (fderiv ℝ e.symm w v)
    rw [hLR, hLR, hez] at this; exact this.symm
  · have := congrArg (fderiv ℝ e.symm w) (hJm k (fderiv ℝ e.symm w v))
    rw [hRL, hez, hLR] at this; exact this.symm

def orthOPH (U : Set V) (hU : IsOpen U) (A : Mat) (horth : Aᵀ * A = 1)
    (hinv : ∀ z ∈ U, A *ᵥ z ∈ U) (hinvT : ∀ z ∈ U, Aᵀ *ᵥ z ∈ U) :
    OpenPartialHomeomorph V V where
  toFun z := A *ᵥ z
  invFun z := Aᵀ *ᵥ z
  source := U
  target := U
  map_source' z hz := hinv z hz
  map_target' z hz := hinvT z hz
  left_inv' z _ := by rw [mulVec_mulVec, horth, one_mulVec]
  right_inv' z _ := by rw [mulVec_mulVec, mul_eq_one_comm.mp horth, one_mulVec]
  open_source := hU
  open_target := hU
  continuousOn_toFun := (continuous_pi fun i => by simp only [mulVec, dotProduct]; fun_prop).continuousOn
  continuousOn_invFun := (continuous_pi fun i => by simp only [mulVec, dotProduct]; fun_prop).continuousOn

/-! ### Explicit smooth branch of square root on slit plane and `phiInf1` local diffeomorphism -/


def slitSet : Set ℂ := {q | 0 < q.re ∨ q.im ≠ 0}

noncomputable def sqrtSlit (q : ℂ) : ℂ :=
  let a := Real.sqrt ((Real.sqrt (q.re ^ 2 + q.im ^ 2) + q.re) / 2)
  ⟨a, q.im / (2 * a)⟩

lemma slit_props :
    IsOpen slitSet ∧
    (∀ q ∈ slitSet, q.re ^ 2 + q.im ^ 2 ≠ 0 ∧
      0 < (Real.sqrt (q.re ^ 2 + q.im ^ 2) + q.re) / 2 ∧
      0 < (sqrtSlit q).re ∧ sqrtSlit q ^ 2 = q) ∧
    (∀ r : ℂ, 0 < r.re → r ^ 2 ∈ slitSet ∧ sqrtSlit (r ^ 2) = r) := by
  have hopen : IsOpen slitSet :=
    (isOpen_lt continuous_const Complex.continuous_re).union
      (isOpen_ne_fun Complex.continuous_im continuous_const)
  have hmain : ∀ q ∈ slitSet, q.re ^ 2 + q.im ^ 2 ≠ 0 ∧
      0 < (Real.sqrt (q.re ^ 2 + q.im ^ 2) + q.re) / 2 ∧
      0 < (sqrtSlit q).re ∧ sqrtSlit q ^ 2 = q := by
    intro q hq
    have hnz : q.re ^ 2 + q.im ^ 2 ≠ 0 := by
      rcases hq with h | h
      · positivity
      · have : 0 < q.im ^ 2 := sq_pos_of_ne_zero h; positivity
    let n := Real.sqrt (q.re ^ 2 + q.im ^ 2)
    have hn2 : n ^ 2 = q.re ^ 2 + q.im ^ 2 := Real.sq_sqrt (by positivity)
    have hpos : 0 < (n + q.re) / 2 := by
      have hn : 0 < n := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hnz.symm)
      rcases hq with h | h
      · positivity
      · have : -q.re < n := by
          by_cases hr : 0 ≤ -q.re
          · rw [← sq_lt_sq₀ hr hn.le]; nlinarith [sq_pos_of_ne_zero h]
          · linarith
        linarith
    have ha : 0 < (sqrtSlit q).re := Real.sqrt_pos.mpr hpos
    have ha2 : (sqrtSlit q).re ^ 2 = (n + q.re) / 2 := Real.sq_sqrt hpos.le
    have ha0 : (sqrtSlit q).re ≠ 0 := ha.ne'
    have hsq : sqrtSlit q ^ 2 = q := by
      apply Complex.ext
      · simp only [sq, Complex.mul_re]
        change (sqrtSlit q).re * (sqrtSlit q).re -
          (q.im / (2 * (sqrtSlit q).re)) * (q.im / (2 * (sqrtSlit q).re)) = q.re
        field_simp [ha0]
        rw [show (sqrtSlit q).re ^ 4 = ((sqrtSlit q).re ^ 2) ^ 2 by ring, ha2]; linarith [hn2]
      · simp only [sq, Complex.mul_im]
        change (sqrtSlit q).re * (q.im / (2 * (sqrtSlit q).re)) +
          q.im / (2 * (sqrtSlit q).re) * (sqrtSlit q).re = q.im
        field_simp [ha0]; ring
    exact ⟨hnz, hpos, ha, hsq⟩
  refine ⟨hopen, hmain, fun r hr => ?_⟩
  have hmem : r ^ 2 ∈ slitSet := by
    by_cases hi : r.im = 0
    · left; simp [sq, hi]; positivity
    · right; simp only [sq, Complex.mul_im]; intro h0
      exact mul_ne_zero hr.ne' hi (by linarith)
  refine ⟨hmem, ?_⟩
  obtain ⟨_, _, ha, hsq⟩ := hmain (r ^ 2) hmem
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · exfalso; have := congrArg Complex.re h; simp at this; linarith

noncomputable def phiInf1OPH (z : V) (hz : 1 < radius z) (hz1 : c1 z ≠ 0)
    (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    {e : OpenPartialHomeomorph V V //
      z ∈ e.source ∧ (∀ w, e w = sgn • phiInf1 w) ∧
      e.source ⊆ {w | 1 < radius w ∧ c1 w ≠ 0} ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target} := by
  obtain ⟨hslit_open, hslit, hslit_sq⟩ := slit_props
  let c0 : ℂ := starRingEnd ℂ (c1 z)
  have hc0 : c0 ≠ 0 := star_ne_zero.mpr hz1
  let invF (y : V) : V :=
    let z1 := sqrtSlit ((sgn : ℂ) * c0 ^ 2 * c2 y) / c0
    ofC z1 ((sgn : ℂ) * c1 y * z1)
  have hsgnC : (sgn : ℂ) ^ 2 = 1 := by exact_mod_cast hsgn
  have hsgn0 : (sgn : ℂ) ≠ 0 := fun h => by
    have : (1 : ℂ) = 0 := by rw [← hsgnC, h, zero_pow two_ne_zero]
    exact one_ne_zero this
  have hcoord : ∀ j : Idx, ContDiff ℝ ∞ (fun w : V => (w j : ℂ)) := fun j =>
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ j)
  have hc1_sm : ContDiff ℝ ∞ c1 := by
    have : c1 = fun w : V => (w 0 : ℂ) + (w 1 : ℂ) * Complex.I := by
      ext w : 1; apply Complex.ext <;> simp [c1]
    rw [this]; exact (hcoord 0).add ((hcoord 1).mul contDiff_const)
  have hc2_sm : ContDiff ℝ ∞ c2 := by
    have : c2 = fun w : V => (w 2 : ℂ) + (w 3 : ℂ) * Complex.I := by
      ext w : 1; apply Complex.ext <;> simp [c2]
    rw [this]; exact (hcoord 2).add ((hcoord 3).mul contDiff_const)
  have hrad_cont : Continuous radius :=
    Real.continuous_sqrt.comp (by change Continuous fun w : V => ∑ i, w i * w i; fun_prop)
  let src : Set V := {w | 1 < radius w ∧ 0 < (c0 * c1 w).re}
  have hsrc_open : IsOpen src :=
    (isOpen_lt continuous_const hrad_cont).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_const.mul hc1_sm.continuous)))
  have hsrc_ne : ∀ w ∈ src, c1 w ≠ 0 := fun w hw h0 => by
    have := hw.2; simp [h0] at this
  let qFn (y : V) : ℂ := (sgn : ℂ) * c0 ^ 2 * c2 y
  have hq_sm : ContDiff ℝ ∞ qFn := contDiff_const.mul hc2_sm
  have hinv_sm : ContDiffOn ℝ ∞ invF {y | qFn y ∈ slitSet} := by
    have hre : ContDiff ℝ ∞ (fun y => (qFn y).re) := Complex.reCLM.contDiff.comp hq_sm
    have him : ContDiff ℝ ∞ (fun y => (qFn y).im) := Complex.imCLM.contDiff.comp hq_sm
    have hnorm : ContDiffOn ℝ ∞ (fun y => Real.sqrt ((qFn y).re ^ 2 + (qFn y).im ^ 2))
        {y | qFn y ∈ slitSet} :=
      ((hre.pow 2).add (him.pow 2)).contDiffOn.sqrt fun y hy => (hslit _ hy).1
    have ha : ContDiffOn ℝ ∞ (fun y => (sqrtSlit (qFn y)).re) {y | qFn y ∈ slitSet} :=
      ((hnorm.add hre.contDiffOn).div_const 2).sqrt fun y hy => ((hslit _ hy).2.1).ne'
    have hb : ContDiffOn ℝ ∞ (fun y => (sqrtSlit (qFn y)).im) {y | qFn y ∈ slitSet} :=
      him.contDiffOn.div (contDiffOn_const.mul ha)
        fun y hy => mul_ne_zero two_ne_zero ((hslit _ hy).2.2.1).ne'
    have hsqC : ContDiffOn ℝ ∞ (fun y => sqrtSlit (qFn y)) {y | qFn y ∈ slitSet} := by
      have : (fun y => sqrtSlit (qFn y)) = fun y =>
          ((sqrtSlit (qFn y)).re : ℂ) + ((sqrtSlit (qFn y)).im : ℂ) * Complex.I := by
        ext y : 1; apply Complex.ext <;> simp
      rw [this]
      exact (Complex.ofRealCLM.contDiff.comp_contDiffOn ha).add
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn hb).mul contDiffOn_const)
    have hz1 : ContDiffOn ℝ ∞ (fun y => sqrtSlit (qFn y) / c0) {y | qFn y ∈ slitSet} :=
      hsqC.mul contDiffOn_const
    have hz2 : ContDiffOn ℝ ∞ (fun y => (sgn : ℂ) * c1 y * (sqrtSlit (qFn y) / c0))
        {y | qFn y ∈ slitSet} :=
      (contDiffOn_const.mul hc1_sm.contDiffOn).mul hz1
    refine contDiffOn_pi.mpr fun i => ?_
    fin_cases i
    · exact Complex.reCLM.contDiff.comp_contDiffOn hz1
    · exact Complex.imCLM.contDiff.comp_contDiffOn hz1
    · exact Complex.reCLM.contDiff.comp_contDiffOn hz2
    · exact Complex.imCLM.contDiff.comp_contDiffOn hz2
  let S1' : Set V := {y | qFn y ∈ slitSet}
  have hS1_open : IsOpen S1' := hslit_open.preimage hq_sm.continuous
  let tgt : Set V := {y ∈ S1' | 1 < radius (invF y)}
  have htgt_open : IsOpen tgt := by
    have : IsOpen ((fun y : S1' => radius (invF y.1)) ⁻¹' Set.Ioi 1) :=
      isOpen_Ioi.preimage (hrad_cont.comp (hinv_sm.continuousOn.domRestrict))
    obtain ⟨O, hOo, hOe⟩ := isOpen_induced_iff.mp this
    convert hS1_open.inter hOo using 1
    ext y; constructor
    · rintro ⟨hy1, hy2⟩
      have : (⟨y, hy1⟩ : S1') ∈ Subtype.val ⁻¹' O := by rw [hOe]; exact hy2
      exact ⟨hy1, this⟩
    · rintro ⟨hy1, hyO⟩
      have : (⟨y, hy1⟩ : S1') ∈ (fun u : S1' => radius (invF u.1)) ⁻¹' Set.Ioi 1 := by
        rw [← hOe]; exact hyO
      exact ⟨hy1, this⟩
  have hleft : ∀ w ∈ src, qFn (sgn • phiInf1 w) ∈ slitSet ∧ invF (sgn • phiInf1 w) = w := by
    intro w ⟨_, hpos⟩
    have hq_eq : qFn (sgn • phiInf1 w) = (c0 * c1 w) ^ 2 := by
      have hc2s : c2 (sgn • phiInf1 w) = (sgn : ℂ) * c1 w ^ 2 := by
        apply Complex.ext <;> simp [c2, phiInf1, ofC]
      dsimp only [qFn]; rw [hc2s]
      calc (sgn : ℂ) * c0 ^ 2 * ((sgn : ℂ) * c1 w ^ 2)
          = (sgn : ℂ) ^ 2 * (c0 * c1 w) ^ 2 := by ring
        _ = (c0 * c1 w) ^ 2 := by rw [hsgnC, one_mul]
    obtain ⟨hmem, hsq⟩ := hslit_sq (c0 * c1 w) hpos
    refine ⟨hq_eq ▸ hmem, ?_⟩
    have hz1_eq : sqrtSlit (qFn (sgn • phiInf1 w)) / c0 = c1 w := by
      rw [hq_eq, hsq, mul_div_cancel_left₀ _ hc0]
    have hc1s : c1 (sgn • phiInf1 w) = (sgn : ℂ) * (c2 w / c1 w) := by
      apply Complex.ext <;> simp [c1, phiInf1, ofC]
    have hw1 : c1 w ≠ 0 := fun h0 => by simp [h0] at hpos
    have hz2_eq : (sgn : ℂ) * c1 (sgn • phiInf1 w) * c1 w = c2 w := by
      rw [hc1s]
      calc (sgn : ℂ) * ((sgn : ℂ) * (c2 w / c1 w)) * c1 w
          = (sgn : ℂ) ^ 2 * (c2 w / c1 w * c1 w) := by ring
        _ = c2 w := by rw [hsgnC, one_mul, div_mul_cancel₀ _ hw1]
    change ofC (sqrtSlit (qFn (sgn • phiInf1 w)) / c0)
      ((sgn : ℂ) * c1 (sgn • phiInf1 w) * (sqrtSlit (qFn (sgn • phiInf1 w)) / c0)) = w
    rw [hz1_eq, hz2_eq]; ext i; fin_cases i <;> rfl
  have hright : ∀ y ∈ tgt, invF y ∈ src ∧ sgn • phiInf1 (invF y) = y := by
    intro y ⟨hy1, hyr⟩
    obtain ⟨_, _, ha, hsq⟩ := hslit _ hy1
    have hcz1 : c0 * c1 (invF y) = sqrtSlit (qFn y) := mul_div_cancel₀ _ hc0
    refine ⟨⟨hyr, by rw [hcz1]; exact ha⟩, ?_⟩
    have hz10 : sqrtSlit (qFn y) / c0 ≠ 0 :=
      div_ne_zero (fun h0 => by simp [h0] at ha) hc0
    have h1 : (sgn : ℂ) * (c2 (invF y) / c1 (invF y)) = c1 y := by
      change (sgn : ℂ) * ((sgn : ℂ) * c1 y * (sqrtSlit (qFn y) / c0) /
        (sqrtSlit (qFn y) / c0)) = c1 y
      rw [mul_div_cancel_right₀ _ hz10, ← mul_assoc, ← sq, hsgnC, one_mul]
    have h2 : (sgn : ℂ) * c1 (invF y) ^ 2 = c2 y := by
      change (sgn : ℂ) * (sqrtSlit (qFn y) / c0) ^ 2 = c2 y
      rw [div_pow, hsq]; dsimp only [qFn]
      have hc02 : c0 ^ 2 ≠ 0 := pow_ne_zero 2 hc0
      calc (sgn : ℂ) * ((sgn : ℂ) * c0 ^ 2 * c2 y / c0 ^ 2)
          = (sgn : ℂ) ^ 2 * (c0 ^ 2 * c2 y / c0 ^ 2) := by ring
        _ = c2 y := by rw [hsgnC, one_mul, mul_div_cancel_left₀ _ hc02]
    have hsm : ∀ u v : ℂ, sgn • ofC u v = ofC ((sgn : ℂ) * u) ((sgn : ℂ) * v) := fun u v => by
      ext i; fin_cases i <;> simp [ofC]
    change sgn • ofC (c2 (invF y) / c1 (invF y)) (c1 (invF y) ^ 2) = y
    rw [hsm, h1, h2]; ext i; fin_cases i <;> rfl
  have hto_sm : ContDiffOn ℝ ∞ (fun w => sgn • phiInf1 w) src := by
    have hd : ∀ w ∈ src, w 0 ^ 2 + w 1 ^ 2 ≠ 0 := fun w hw => by
      have : 0 < Complex.normSq (c1 w) := Complex.normSq_pos.mpr (hsrc_ne w hw)
      simpa [c1, Complex.normSq_apply, sq] using this.ne'
    have h0 : ContDiffOn ℝ ∞ (fun w : V => (w 2 * w 0 + w 3 * w 1) / (w 0 ^ 2 + w 1 ^ 2)) src := by
      fun_prop (disch := intro w hw; exact hd w hw)
    have h1 : ContDiffOn ℝ ∞ (fun w : V => (w 3 * w 0 - w 2 * w 1) / (w 0 ^ 2 + w 1 ^ 2)) src := by
      fun_prop (disch := intro w hw; exact hd w hw)
    have h2 : ContDiffOn ℝ ∞ (fun w : V => w 0 ^ 2 - w 1 ^ 2) src := by fun_prop
    have h3 : ContDiffOn ℝ ∞ (fun w : V => 2 * w 0 * w 1) src := by fun_prop
    refine ContDiffOn.const_smul sgn (contDiffOn_pi.mpr fun i => ?_)
    fin_cases i
    · simpa [phiInf1, ofC, c1, c2, Complex.div_re, Complex.normSq_apply, sq, add_div] using h0
    · simpa [phiInf1, ofC, c1, c2, Complex.div_im, Complex.normSq_apply, sq, sub_div] using h1
    · simpa [phiInf1, ofC, c1, sq] using h2
    · convert h3 using 1; ext w; simp [phiInf1, ofC, c1, sq]; ring
  let e : OpenPartialHomeomorph V V :=
    { toFun := fun w => sgn • phiInf1 w
      invFun := invF
      source := src
      target := tgt
      map_source' := fun w hw => ⟨(hleft w hw).1, by rw [(hleft w hw).2]; exact hw.1⟩
      map_target' := fun y hy => (hright y hy).1
      left_inv' := fun w hw => (hleft w hw).2
      right_inv' := fun y hy => (hright y hy).2
      open_source := hsrc_open
      open_target := htgt_open
      continuousOn_toFun := hto_sm.continuousOn
      continuousOn_invFun := (hinv_sm.mono fun _ hy => hy.1).continuousOn }
  have hzs : z ∈ src := ⟨hz, by
    have : c0 * c1 z = (Complex.normSq (c1 z) : ℂ) := by rw [mul_comm]; exact Complex.mul_conj (c1 z)
    rw [this, Complex.ofReal_re]; exact Complex.normSq_pos.mpr hz1⟩
  exact ⟨e, hzs, fun _ => rfl, fun w hw => ⟨hw.1, hsrc_ne w hw⟩, hto_sm,
    hinv_sm.mono fun _ hy => hy.1⟩



/-! ### Smoothness and all-order ALE decay for `chartInf`, compactness, charts, and disproof -/

private lemma smooth_chartInf (a b : Idx) :
    ContDiffOn ℝ ∞ (fun z => gI z a b) {z | 1 < radius z} ∧
    ContDiffOn ℝ ∞ (fun z => gInvI z a b) {z | 1 < radius z} ∧
    ContDiffOn ℝ ∞ (fun z => ΩI z a b) {z | 1 < radius z} ∧
    ∀ k, ContDiffOn ℝ ∞ (fun z => JI k z a b) {z | 1 < radius z} := by
  let U : Set V := {z | 1 < radius z}
  have hc : ∀ i : Idx, ContDiffOn ℝ ∞ (fun z : V => z i) U := fun i => contDiffOn_apply ℝ ℝ i U
  have hs : ContDiffOn ℝ ∞ normSq U :=
    ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)).add ((hc 3).pow 2)
  have hs_gt : ∀ z ∈ U, 1 < normSq z := fun z hz => (radius_gt_one_iff z).mp hz
  have hs0 : ∀ z ∈ U, normSq z ≠ 0 := fun z hz => by linarith [hs_gt z hz]
  have h1 : ∀ z ∈ U, normSq z ^ 2 + 1 ≠ 0 := fun z hz => by have := hs_gt z hz; positivity
  have hsq : ContDiffOn ℝ ∞ (fun z => Real.sqrt (normSq z ^ 2 + 1)) U :=
    ((hs.pow 2).add contDiffOn_const).sqrt h1
  have hsq0 : ∀ z ∈ U, Real.sqrt (normSq z ^ 2 + 1) ≠ 0 := fun z hz =>
    (Real.sqrt_pos.mpr (by have := hs_gt z hz; positivity)).ne'
  have hFI : ContDiffOn ℝ ∞ (fun z => FI (normSq z)) U := hsq.div hs hs0
  have hFpI : ContDiffOn ℝ ∞ (fun z => FpI (normSq z)) U :=
    (((hs.pow 2).mul hsq).inv fun z hz => mul_ne_zero (pow_ne_zero 2 (hs0 z hz)) (hsq0 z hz)).neg
  have hGI : ContDiffOn ℝ ∞ (fun z => GI (normSq z)) U :=
    (hs.mul hsq).inv fun z hz => mul_ne_zero (hs0 z hz) (hsq0 z hz)
  have hGpI : ContDiffOn ℝ ∞ (fun z => GpI (normSq z)) U :=
    (((contDiffOn_const.mul (hs.pow 2)).add contDiffOn_const).neg).div
      ((hs.pow 2).mul (hsq.pow 3))
      fun z hz => mul_ne_zero (pow_ne_zero 2 (hs0 z hz)) (pow_ne_zero 3 (hsq0 z hz))
  have hw : ∀ i : Idx, ContDiffOn ℝ ∞ (fun z : V => (S0 *ᵥ z) i) U := fun i =>
    ContDiffOn.sum (s := Finset.univ) fun r _ => contDiffOn_const.mul (hc r)
  have hP : ∀ i j, ContDiffOn ℝ ∞ (fun z => projMat z i j) U := fun i j =>
    ((hc i).mul (hc j)).add ((hw i).mul (hw j))
  have hg : ∀ i j, ContDiffOn ℝ ∞ (fun z => gI z i j) U := fun i j => by
    have : (fun z => gI z i j) =
        fun z => FI (normSq z) * (1 : Mat) i j + FpI (normSq z) * projMat z i j := by
      ext z; rw [gI_eq]; simp
    rw [this]; exact (hFI.mul contDiffOn_const).add (hFpI.mul (hP i j))
  have hgi : ∀ i j, ContDiffOn ℝ ∞ (fun z => gInvI z i j) U := fun i j =>
    ((hs.div hsq hsq0).mul contDiffOn_const).sub (hFpI.mul (hP i j))
  have hΩ : ∀ i j, ContDiffOn ℝ ∞ (fun z => ΩI z i j) U := fun i j =>
    ((hGI.mul contDiffOn_const).add
      (hGpI.mul (((hw i).mul (hc j)).sub ((hc i).mul (hw j))))).neg
  refine ⟨hg a b, hgi a b, hΩ a b, fun k => ?_⟩
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact contDiffOn_const
  · show ContDiffOn ℝ ∞ (fun z => ∑ r : Idx, gInvI z a r * S1 r b) U
    exact ContDiffOn.sum fun r _ => (hgi a r).mul contDiffOn_const
  · show ContDiffOn ℝ ∞ (fun z => ∑ r : Idx, gInvI z a r * S2 r b) U
    exact ContDiffOn.sum fun r _ => (hgi a r).mul contDiffOn_const

private lemma gI_sub_one_decay (i j : Idx) :
    (fun y => gI y i j - (1 : Mat) i j) ∈ HasDecay 4 := by
  have hns_sm : ContDiff ℝ ∞ normSq := by
    have hc : ∀ r : Idx, ContDiff ℝ ∞ (fun u : V => u r) := fun r => contDiff_apply ℝ ℝ r
    exact ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)).add ((hc 3).pow 2)
  have hsq_sm : ContDiff ℝ ∞ (fun u => Real.sqrt (1 + normSq u ^ 2)) :=
    (contDiff_const.add (hns_sm.pow 2)).sqrt fun u => by positivity
  have hinv_ns : ∀ y, 1 < normSq y → normSq (invMap y) = (normSq y)⁻¹ ∧
      Real.sqrt (normSq y ^ 2 + 1) = normSq y * Real.sqrt (1 + normSq (invMap y) ^ 2) := by
    intro y hy
    have hs : 0 < normSq y := by linarith
    have h1 : normSq (invMap y) = (normSq y)⁻¹ := by
      dsimp only [normSq, invMap] at hs ⊢; field_simp [hs.ne']
    refine ⟨h1, ?_⟩
    conv_rhs => rw [← Real.sqrt_sq hs.le]
    rw [h1, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; field_simp [hs.ne']
  have hd1 : DecayGen 4 (fun y => (FI (normSq y) - 1) * (1 : Mat) i j) := by
    refine ⟨fun u => (1 : Mat) i j * (Real.sqrt (1 + normSq u ^ 2) + 1)⁻¹, 0, 2,
      contDiff_const.mul ((hsq_sm.add contDiff_const).inv fun u => by positivity),
      by simp, fun y hy => ?_⟩
    obtain ⟨h1, h2⟩ := hinv_ns y hy
    have hs : 0 < normSq y := by linarith
    have hq : 0 < Real.sqrt (1 + normSq (invMap y) ^ 2) + 1 := by positivity
    have hq2 : Real.sqrt (1 + normSq (invMap y) ^ 2) ^ 2 = 1 + normSq (invMap y) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hfi : FI (normSq y) - 1 = (Real.sqrt (1 + normSq (invMap y) ^ 2) + 1)⁻¹ / normSq y ^ 2 := by
      unfold FI; rw [h2, mul_div_cancel_left₀ _ hs.ne']
      have : (Real.sqrt (1 + normSq (invMap y) ^ 2) - 1) *
          (Real.sqrt (1 + normSq (invMap y) ^ 2) + 1) = (normSq y ^ 2)⁻¹ := by
        calc _ = Real.sqrt (1 + normSq (invMap y) ^ 2) ^ 2 - 1 := by ring
          _ = (normSq y ^ 2)⁻¹ := by rw [hq2, h1, inv_pow]; ring
      field_simp [hs.ne', hq.ne']
      rw [this, inv_mul_cancel₀ (pow_ne_zero 2 hs.ne')]
    have hp0 : ∏ l : Idx, y l ^ ((0 : Idx → ℕ) l) = 1 := by simp
    dsimp only; rw [hfi, hp0]; ring
  have hmon : ∀ (c : ℝ) (a b : Idx),
      DecayGen 4 (fun y => FpI (normSq y) * (c * (y a * y b))) := fun c a b => by
    refine ⟨fun u => -(c * (Real.sqrt (1 + normSq u ^ 2))⁻¹),
      fun l => (if l = a then 1 else 0) + (if l = b then 1 else 0), 3,
      (contDiff_const.mul (hsq_sm.inv fun u => by positivity)).neg,
      by simp [Finset.sum_add_distrib], fun y hy => ?_⟩
    obtain ⟨_, h2⟩ := hinv_ns y hy
    have hs : 0 < normSq y := by linarith
    have hq : Real.sqrt (1 + normSq (invMap y) ^ 2) ≠ 0 := by positivity
    have hpr : ∏ l : Idx, y l ^ ((if l = a then 1 else 0) + (if l = b then 1 else 0)) =
        y a * y b := by
      simp only [pow_add, Finset.prod_mul_distrib]
      congr 1 <;> simp [pow_ite]
    dsimp only; rw [hpr]; unfold FpI; rw [h2]; field_simp [hs.ne', hq]
  let perm : Idx → Idx := ![1, 0, 3, 2]
  let sgn : Idx → ℝ := ![-1, 1, -1, 1]
  have hw : ∀ (y : V) (r : Idx), (S0 *ᵥ y) r = sgn r * y (perm r) := fun y r => by
    fin_cases r <;> simp [S0, perm, sgn, mulVec, dotProduct, Fin.sum_univ_four]
  obtain ⟨N, G, hG, hGe⟩ := hasDecay_add
    (hasDecay_add (hasDecay_single hd1) (hasDecay_single (hmon 1 i j)))
    (hasDecay_single (hmon (sgn i * sgn j) (perm i) (perm j)))
  refine ⟨N, G, hG, fun y hy => ?_⟩
  rw [← hGe y hy]; dsimp only; rw [gI_eq]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, projMat, Matrix.of_apply,
    hw y i, hw y j]
  ring

private lemma compact_compl_inf : IsCompact (projInf '' {z : V | 1 < radius z})ᶜ := by
  have hopen : IsOpen (projInf '' {z : V | 1 < radius z}) := by
    have heq : projInf '' {z : V | 1 < radius z} =
        Set.range (fun z : {z : V | 1 < radius z} => projInf z.1) := by
      ext q; simp
    rw [heq]; exact openMap_projInf.isOpen_range
  let B : Set V := Metric.closedBall 0 1
  have hp1_cont : Continuous proj1 := rawProj1_cont.subtype_mk _
  have hp2_cont : Continuous proj2 := rawProj2_cont.subtype_mk _
  have hK : IsCompact (proj1 '' B ∪ proj2 '' B) :=
    ((isCompact_closedBall (0 : V) 1).image hp1_cont).union
      ((isCompact_closedBall (0 : V) 1).image hp2_cont)
  have hmemB : ∀ u : V, Complex.normSq (c1 u) ≤ 1 → Complex.normSq (c2 u) ≤ 1 → u ∈ B := by
    intro u h1 h2
    rw [normSq_c1] at h1; rw [normSq_c2] at h2
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
  let radFn (p : P9) : ℝ :=
    Real.sqrt (Real.sqrt (p 3 ^ 2 + p 4 ^ 2)) + Real.sqrt (Real.sqrt (p 5 ^ 2 + p 6 ^ 2))
  have hfrom1 : ∀ x : V, radFn (rawProj1 x) ≤ 1 →
      (∃ u ∈ B, rawProj1 u = rawProj1 x) ∨ (∃ u ∈ B, rawProj2 u = rawProj1 x) := by
    intro x hle
    have hr1 : radFn (rawProj1 x) =
        Real.sqrt (Complex.normSq (c2 x)) * (1 + Complex.normSq (c1 x)) := by
      have e1 : rawProj1 x 3 ^ 2 + rawProj1 x 4 ^ 2 = Complex.normSq (c2 x) ^ 2 := by
        rw [← map_pow Complex.normSq (c2 x) 2]; simp [rawProj1, mkP9, Complex.normSq_apply, sq]
      have e2 : rawProj1 x 5 ^ 2 + rawProj1 x 6 ^ 2 =
          (Complex.normSq (c1 x) ^ 2 * Complex.normSq (c2 x)) ^ 2 := by
        have : Complex.normSq (c1 x ^ 4 * c2 x ^ 2) =
            Complex.normSq (c1 x) ^ 4 * Complex.normSq (c2 x) ^ 2 := by
          rw [map_mul, map_pow, map_pow]
        calc rawProj1 x 5 ^ 2 + rawProj1 x 6 ^ 2
            = Complex.normSq (c1 x ^ 4 * c2 x ^ 2) := by
              simp [rawProj1, mkP9, Complex.normSq_apply, sq]
          _ = _ := by rw [this]; ring
      dsimp only [radFn]
      have h1p : 0 ≤ Complex.normSq (c1 x) ^ 2 * Complex.normSq (c2 x) :=
        mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
      rw [e1, e2, Real.sqrt_sq (Complex.normSq_nonneg _), Real.sqrt_sq h1p,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Complex.normSq_nonneg _)]; ring
    rw [hr1] at hle
    by_cases hu : Complex.normSq (c1 x) ≤ 1
    · have hv : Real.sqrt (Complex.normSq (c2 x)) ≤ 1 := by
        nlinarith [Complex.normSq_nonneg (c1 x), Real.sqrt_nonneg (Complex.normSq (c2 x))]
      have hv2 : Complex.normSq (c2 x) ≤ 1 := by
        nlinarith [Real.sq_sqrt (Complex.normSq_nonneg (c2 x)),
          Real.sqrt_nonneg (Complex.normSq (c2 x))]
      exact Or.inl ⟨x, hmemB x hu hv2, rfl⟩
    · push Not at hu
      have hcx : c1 x ≠ 0 := fun h0 => by rw [h0, map_zero] at hu; linarith
      have hu' : Complex.normSq (c1 (phi12 x)) ≤ 1 := by
        change Complex.normSq (c1 x)⁻¹ ≤ 1; rw [map_inv₀]; exact inv_le_one_of_one_le₀ hu.le
      have hv' : Complex.normSq (c2 (phi12 x)) ≤ 1 := by
        have hmul : Real.sqrt (Complex.normSq (c2 x)) * Complex.normSq (c1 x) ≤ 1 := by
          nlinarith [Real.sqrt_nonneg (Complex.normSq (c2 x))]
        have h1 : Complex.normSq (c2 (phi12 x)) =
            (Real.sqrt (Complex.normSq (c2 x)) * Complex.normSq (c1 x)) ^ 2 := by
          change Complex.normSq (-(c1 x ^ 2 * c2 x)) = _
          rw [Complex.normSq_neg, map_mul, map_pow, mul_pow,
            Real.sq_sqrt (Complex.normSq_nonneg _), mul_comm]
        rw [h1]; nlinarith [show 0 ≤ Real.sqrt (Complex.normSq (c2 x)) * Complex.normSq (c1 x)
          by positivity]
      exact Or.inr ⟨phi12 x, hmemB _ hu' hv', rawProj1_phi12 hcx⟩
  refine hK.of_isClosed_subset hopen.isClosed_compl fun q hq => ?_
  have hle : radFn q.1 ≤ 1 := by
    by_contra hgt; push Not at hgt
    obtain ⟨z, hzr, hzp⟩ := MSet_mem_rangeInf q.2 hgt
    exact hq ⟨z, hzr, Subtype.ext (by simp only [projInf, dif_pos hzr, hzp])⟩
  rcases q with ⟨p, ⟨x, rfl⟩ | ⟨y, rfl⟩⟩
  · rcases hfrom1 x hle with ⟨u, hu, he⟩ | ⟨u, hu, he⟩
    · exact Or.inl ⟨u, hu, Subtype.ext he⟩
    · exact Or.inr ⟨u, hu, Subtype.ext he⟩
  · have hley : radFn (rawProj1 y) ≤ 1 := by
      have : radFn (rawProj2 y) = radFn (rawProj1 y) := by
        dsimp only [radFn, rawProj2, swapP9]; simp [add_comm]
      linarith
    rcases hfrom1 y hley with ⟨u, hu, he⟩ | ⟨u, hu, he⟩
    · exact Or.inr ⟨u, hu, Subtype.ext (congrArg swapP9 he)⟩
    · refine Or.inl ⟨u, hu, Subtype.ext ?_⟩
      change rawProj1 u = swapP9 (rawProj1 y)
      simpa only [rawProj2, swapP9_invol] using congrArg swapP9 he

/-! ### The three charts `chart1`, `chart2`, `chartInf` and main counterexample assembly -/

private noncomputable def mkChart12 (proj : V → M) (hcont : Continuous proj)
    (hopen : IsOpenMap (fun x : (Set.univ : Set V) => proj x.1))
    (horb : ∀ x y : V, proj x = proj y ↔ y = x ∨ y = -x) : Chart M where
  domain := Set.univ
  isOpen := isOpen_univ
  project := proj
  continuousProject := hcont.continuousOn
  openProject := hopen
  group := G2
  finiteGroup := G2_finite
  orthogonal A := by rcases G2_cases A with h | h <;> simp [h]
  invariantDomain _ _ _ := trivial
  orbitFibres x _ y _ := by
    rw [horb x y]; constructor
    · rintro (rfl | rfl)
      · exact ⟨1, by simp⟩
      · exact ⟨⟨negOneUnit, Subgroup.mem_zpowers _⟩, by
          ext i; fin_cases i <;> simp [negOneUnit, mulVec, dotProduct, Fin.sum_univ_four]⟩
    · rintro ⟨A, rfl⟩
      rcases G2_cases A with h | h
      · simp [h]
      · right; ext i; fin_cases i <;> simp [h, mulVec, dotProduct, Fin.sum_univ_four]
  freeAwayFromZero := G2_free
  metric := g1
  inverseMetric := gInv1
  deformation := h1
  J := J1

private noncomputable def chart1 : Chart M :=
  mkChart12 proj1 (rawProj1_cont.subtype_mk _) openMap_proj1 fun x y =>
    Subtype.ext_iff.trans (rawProj1_eq_iff x y)

private noncomputable def chart2 : Chart M :=
  mkChart12 proj2 (rawProj2_cont.subtype_mk _) openMap_proj2 fun x y => by
    rw [Subtype.ext_iff, ← rawProj1_eq_iff]
    exact ⟨fun h => by
        change rawProj2 x = rawProj2 y at h
        simpa only [rawProj2, swapP9_invol] using congrArg swapP9 h,
      fun h => congrArg swapP9 h⟩

private lemma G4_orth (A : G4) : (A.val.val : Mat)ᵀ * A.val.val = 1 := by
  rcases Subgroup.mem_zpowers_iff.mp A.2 with ⟨n, hn⟩
  rcases gamma_pow_cases n with h | h | h | h <;> rw [← hn, h] <;> simp [gamma_orth]

private noncomputable def chartInf : Chart M where
  domain := {z | 1 < radius z}
  isOpen := isOpen_lt continuous_const
    (Real.continuous_sqrt.comp (by change Continuous fun z : V => ∑ i, z i * z i; fun_prop))
  project := projInf
  continuousProject := by
    have hraw : ContinuousOn rawProjInf {z | 1 < radius z} := by
      have hc1 : Continuous c1 := by
        have : c1 = fun x : V => (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := by
          ext x : 1; apply Complex.ext <;> simp [c1]
        rw [this]; fun_prop
      have hc2 : Continuous c2 := by
        have : c2 = fun x : V => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I := by
          ext x : 1; apply Complex.ext <;> simp [c2]
        rw [this]; fun_prop
      have hd : ∀ z ∈ {z : V | 1 < radius z},
          Complex.normSq (c1 z) ^ 2 + Complex.normSq (c2 z) ^ 2 ≠ 0 := fun z hz => by
        have hs : 1 < normSq z := (radius_gt_one_iff z).mp hz
        have hsum : Complex.normSq (c1 z) + Complex.normSq (c2 z) = normSq z := by
          rw [normSq_c1, normSq_c2]; unfold normSq; ring
        intro h0
        nlinarith [sq_nonneg (Complex.normSq (c1 z)), sq_nonneg (Complex.normSq (c2 z)),
          sq_nonneg (Complex.normSq (c1 z) - Complex.normSq (c2 z))]
      refine continuousOn_pi.mpr fun i => ?_
      fin_cases i <;>
        simp only [rawProjInf, mkP9, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        fun_prop (disch := intro z hz; exact hd z hz)
    rw [continuousOn_iff_continuous_domRestrict]
    have hval : ∀ z : {z : V | 1 < radius z}, (projInf z.1).1 = rawProjInf z.1 := fun z => by
      have hz : 1 < radius z.1 := z.2; simp [projInf, dif_pos hz]
    have hmem : ∀ z : {z : V | 1 < radius z}, rawProjInf z.1 ∈ MSet := fun z =>
      hval z ▸ (projInf z.1).2
    have : Set.domRestrict {z : V | 1 < radius z} projInf =
        fun z => ⟨rawProjInf z.1, hmem z⟩ := by
      ext z i; exact congrFun (hval z) i
    rw [this]; exact (continuousOn_iff_continuous_domRestrict.mp hraw).subtype_mk hmem
  openProject := openMap_projInf
  group := G4
  finiteGroup := G4_finite
  orthogonal := G4_orth
  invariantDomain A z hz := by
    have h1 : 1 < radius z := hz
    change 1 < radius (A.val.val *ᵥ z)
    rw [radius, dotProduct_mulVec, vecMul_mulVec, G4_orth A, vecMul_one]; exact h1
  orbitFibres z hz w hw := by
    have hz' : 1 < radius z := hz; have hw' : 1 < radius w := hw
    simp only [projInf, dif_pos hz', dif_pos hw', Subtype.mk.injEq, rawProjInf_eq_iff]
  freeAwayFromZero := G4_free
  metric := gI
  inverseMetric := gInvI
  deformation := hI
  J := JI

private lemma isHK_of_HKData {C : Chart M} (D : HKData C.domain)
    (hg : C.metric = D.g) (hgi : C.inverseMetric = D.gInv)
    (hh : C.deformation = D.h) (hJ : C.J = D.J) :
    IsSmoothHyperkahlerTensor C := by
  refine ⟨fun a b => ?_, fun x hx => ?_⟩
  · rw [hg, hgi, hh, hJ]
    refine ⟨D.smooth_g a b, D.smooth_gInv a b, ?_, fun k => D.smooth_J k a b⟩
    exact ContDiffOn.sum (s := Finset.univ) fun r _ => (D.smooth_Ω a r).mul (D.smooth_J 0 r b)
  · rw [hg, hgi, hh, hJ]
    refine ⟨D.symm_g x hx, D.mul_inv x hx, D.pos_g x hx, D.symm_h hx, D.quat_mul x hx,
      fun k => ⟨D.quat_sq x hx k, D.herm x hx k, fun a b c => ?_⟩, D.isKernel_h hx⟩
    simpa [HKData.dJ] using congrFun (congrFun (D.parallel_J hx k c) a) b

private lemma closed_const (A : Mat) (x : V) : IsClosed2 (fun _ => A) x := by
  intro a b c; simp [cderiv_const]

private lemma isHK_mkChart12 (C : Chart M) (hdom : C.domain = Set.univ)
    (hg : C.metric = g1) (hgi : C.inverseMetric = gInv1)
    (hh : C.deformation = h1) (hJ : C.J = J1) :
    IsSmoothHyperkahlerTensor C := by
  let D : HKData C.domain :=
    { isOpen := hdom ▸ isOpen_univ
      g := g1, gInv := gInv1, J := J1, Ω := Ω1
      smooth_g := fun a b => (smooth_chart1 a b).1.contDiffOn
      smooth_gInv := fun a b => (smooth_chart1 a b).2.1.contDiffOn
      smooth_J := fun k a b => (smooth_chart1 a b).2.2.2 k |>.contDiffOn
      smooth_Ω := fun a b => (smooth_chart1 a b).2.2.1.contDiffOn
      symm_g := fun x _ => (alg_chart1 x).1
      mul_inv := fun x _ => (alg_chart1 x).2.1
      pos_g := fun x _ => (alg_chart1 x).2.2.1
      J0_eq := fun _ _ => rfl
      quat_mul := fun x _ => (alg_chart1 x).2.2.2.1
      quat_sq := fun x _ k => ((alg_chart1 x).2.2.2.2.1 k).1
      herm := fun x _ k => ((alg_chart1 x).2.2.2.2.1 k).2
      closed_W := fun x _ k => by
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · have heq : (fun y => g1 y * J1 0 y) = fun y => -form1 F1 Fp1 y := by
            ext y : 1; change form1 F1 Fp1 y * S0 * S0 = _
            rw [Matrix.mul_assoc, S0_sq, mul_neg, Matrix.mul_one]
          rw [heq]; intro a b c
          have hc := form1_closed (Fpp := Fpp1) x (hasDeriv_F1 (argT_nonneg x)).1
            (hasDeriv_F1 (argT_nonneg x)).2.1 a b c
          simp only [Matrix.neg_apply, cderiv_neg]; linarith
        · have heq : (fun y => g1 y * J1 1 y) = fun _ => (-(1 / 2 : ℝ)) • S1 := by
            ext y : 1; change g1 y * (gInv1 y * (-(1 / 2 : ℝ)) • S1) = _
            rw [← Matrix.mul_assoc, (alg_chart1 y).2.1, Matrix.one_mul]
          rw [heq]; exact closed_const _ x
        · have heq : (fun y => g1 y * J1 2 y) = fun _ => (-(1 / 2 : ℝ)) • S2 := by
            ext y : 1; change g1 y * (gInv1 y * (-(1 / 2 : ℝ)) • S2) = _
            rw [← Matrix.mul_assoc, (alg_chart1 y).2.1, Matrix.one_mul]
          rw [heq]; exact closed_const _ x
      skew_Ω := fun x _ => (alg_chart1 x).2.2.2.2.2.1
      closed_Ω := fun x _ => form1_closed (Fpp := Gpp1) x
        (hasDeriv_F1 (argT_nonneg x)).2.2.1 (hasDeriv_F1 (argT_nonneg x)).2.2.2
      asd_Ω := fun x _ => (alg_chart1 x).2.2.2.2.2.2 }
  exact isHK_of_HKData D hg hgi hh hJ

private lemma isHK_chartInf : IsSmoothHyperkahlerTensor chartInf := by
  let U : Set V := {z | 1 < radius z}
  have hUo : IsOpen U := chartInf.isOpen
  let D : HKData chartInf.domain :=
    { isOpen := hUo
      g := gI, gInv := gInvI, J := JI, Ω := ΩI
      smooth_g := fun a b => (smooth_chartInf a b).1
      smooth_gInv := fun a b => (smooth_chartInf a b).2.1
      smooth_J := fun k a b => (smooth_chartInf a b).2.2.2 k
      smooth_Ω := fun a b => (smooth_chartInf a b).2.2.1
      symm_g := fun z hz => (alg_chartInf hz).1
      mul_inv := fun z hz => (alg_chartInf hz).2.1
      pos_g := fun z hz => (alg_chartInf hz).2.2.1
      J0_eq := fun _ _ => rfl
      quat_mul := fun z hz => (alg_chartInf hz).2.2.2.1
      quat_sq := fun z hz k => ((alg_chartInf hz).2.2.2.2.1 k).1
      herm := fun z hz k => ((alg_chartInf hz).2.2.2.2.1 k).2
      closed_W := fun z hz k => by
        have hs : 1 < normSq z := (radius_gt_one_iff z).mp hz
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · have heq : (fun y => gI y * JI 0 y) = radialForm FI FpI := by
            ext y : 1; change -(radialForm FI FpI y * S0) * S0 = _
            rw [neg_mul, Matrix.mul_assoc, S0_sq, mul_neg, Matrix.mul_one, neg_neg]
          rw [heq]; exact radialForm_closed (Fpp := FppI) z (hasDeriv_FI hs).1 (hasDeriv_FI hs).2.1
        · have hev : ∀ a b, (fun y => (gI y * JI 1 y) a b) =ᶠ[nhds z] fun _ => S1 a b :=
            fun a b => (hUo.eventually_mem hz).mono fun y hy => by
              change (gI y * (gInvI y * S1)) a b = S1 a b
              rw [← Matrix.mul_assoc, (alg_chartInf hy).2.1, Matrix.one_mul]
          intro a b c; rw [cderiv_congr (hev b c), cderiv_congr (hev c a),
            cderiv_congr (hev a b)]; simp [cderiv_const]
        · have hev : ∀ a b, (fun y => (gI y * JI 2 y) a b) =ᶠ[nhds z] fun _ => S2 a b :=
            fun a b => (hUo.eventually_mem hz).mono fun y hy => by
              change (gI y * (gInvI y * S2)) a b = S2 a b
              rw [← Matrix.mul_assoc, (alg_chartInf hy).2.1, Matrix.one_mul]
          intro a b c; rw [cderiv_congr (hev b c), cderiv_congr (hev c a),
            cderiv_congr (hev a b)]; simp [cderiv_const]
      skew_Ω := fun z hz => (alg_chartInf hz).2.2.2.2.2.1
      closed_Ω := fun z hz => by
        have hs : 1 < normSq z := (radius_gt_one_iff z).mp hz
        have hc := radialForm_closed (Fpp := GppI) z (hasDeriv_FI hs).2.2.1 (hasDeriv_FI hs).2.2.2
        intro a b c; have := hc a b c; dsimp only [ΩI]
        simp only [Matrix.neg_apply, cderiv_neg]; linarith
      asd_Ω := fun z hz => (alg_chartInf hz).2.2.2.2.2.2 }
  exact isHK_of_HKData D rfl rfl rfl rfl

private lemma fderiv_mulVec (A : Mat) (z : V) : fderiv ℝ (fun w : V => A *ᵥ w) z = toCLM A :=
  (toCLM A).hasFDerivAt.fderiv

private lemma contDiff_mulVec (A : Mat) : ContDiff ℝ ∞ (fun w : V => A *ᵥ w) :=
  (toCLM A).contDiff

private lemma compat_self_12 (C : Chart M) (hdom : C.domain = Set.univ) (hG : C.group = G2)
    (hg : C.metric = g1) (hh : C.deformation = h1) (hJ : C.J = J1) :
    Compatible C C := by
  intro x hx y hy hxy
  obtain ⟨A, rfl⟩ := (C.orbitFibres x hx y hy).mp hxy
  have hinv : ∀ z ∈ C.domain, A.val.val *ᵥ z ∈ C.domain := fun z _ => hdom ▸ trivial
  have hinvT : ∀ z ∈ C.domain, (A.val.val : Mat)ᵀ *ᵥ z ∈ C.domain := fun z _ => hdom ▸ trivial
  let e := orthOPH C.domain C.isOpen A.val.val (C.orthogonal A) hinv hinvT
  refine ⟨e, hx, rfl, Subset.rfl, Subset.rfl, (contDiff_mulVec _).contDiffOn,
    (contDiff_mulVec _).contDiffOn, fun z hz => ?_⟩
  have hfd : fderiv ℝ e z = toCLM A.val.val := fderiv_mulVec _ z
  have hA : (A.val.val : Mat) = 1 ∨ (A.val.val : Mat) = -1 := G2_cases ⟨A.val, hG ▸ A.2⟩
  have hnmv : ∀ w : V, (-1 : Mat) *ᵥ w = -w := fun w => by
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four]
  have hez : e z = A.val.val *ᵥ z := rfl
  refine ⟨(C.orbitFibres z hz (A.val.val *ᵥ z) (hinv z hz)).mpr ⟨A, rfl⟩, ?_, ?_, ?_⟩
  · rw [hfd, hg, pullsBack_iff_mat, hez]
    rcases hA with h | h
    · simp [h]
    · rw [h, hnmv, transpose_neg, transpose_one, (neg_chart1 z).1]; simp
  · rw [hfd, hh, pullsBack_iff_mat, hez]
    rcases hA with h | h
    · simp [h]
    · rw [h, hnmv, transpose_neg, transpose_one, (neg_chart1 z).2.1]; simp
  · rw [hfd, hJ, hez]; intro k v
    rcases hA with h | h
    · simp [h]
    · simp only [toCLM_apply, h, hnmv, (neg_chart1 z).2.2 k, mulVec_neg]

private lemma compat_self_inf : Compatible chartInf chartInf := by
  intro x hx y hy hxy
  obtain ⟨A, rfl⟩ := (chartInf.orbitFibres x hx y hy).mp hxy
  have horth : (A.val.val : Mat)ᵀ * A.val.val = 1 := G4_orth A
  have hinv : ∀ z ∈ chartInf.domain, A.val.val *ᵥ z ∈ chartInf.domain := chartInf.invariantDomain A
  have hinvT : ∀ z ∈ chartInf.domain, (A.val.val : Mat)ᵀ *ᵥ z ∈ chartInf.domain := fun z hz => by
    have h1 : 1 < radius z := hz
    change 1 < radius ((A.val.val : Mat)ᵀ *ᵥ z)
    rw [radius, dotProduct_mulVec, vecMul_mulVec, transpose_transpose,
      mul_eq_one_comm.mp horth, vecMul_one]; exact h1
  let e := orthOPH chartInf.domain chartInf.isOpen A.val.val horth hinv hinvT
  have hAS : (A.val.val : Mat) * S0 = S0 * A.val.val ∧
      (A.val.val : Mat)ᵀ * S1 * A.val.val = S1 := by
    obtain ⟨_, hS0, hS1⟩ := gamma_props
    rcases Subgroup.mem_zpowers_iff.mp A.2 with ⟨n, hn⟩
    rcases gamma_pow_cases n with h | h | h | h <;> rw [← hn, h] <;> simp [hS0, hS1]
  refine ⟨e, hx, rfl, Subset.rfl, Subset.rfl, (contDiff_mulVec _).contDiffOn,
    (contDiff_mulVec _).contDiffOn, fun z hz => ?_⟩
  obtain ⟨_, hg, hh, hJ⟩ := orthogonal_preserves_Inf horth hAS.1 hAS.2 z hz
  have hfd : fderiv ℝ e z = toCLM A.val.val := fderiv_mulVec _ z
  exact ⟨(chartInf.orbitFibres z hz _ (hinv z hz)).mpr ⟨A, rfl⟩,
    hfd ▸ (pullsBack_iff_mat _ _ _).mpr hg,
    hfd ▸ (pullsBack_iff_mat _ _ _).mpr hh,
    fun k v => by rw [hfd]; exact hJ k v⟩

private lemma sgn_pullback {s t A : Mat} {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (h : Aᵀ * t * A = s) :
    (sgn • A)ᵀ * t * (sgn • A) = s := by
  simp only [transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, hsgn, one_smul, h]

private lemma compat_12 : Compatible chart1 chart2 := by
  intro x _ y _ hxy
  have hraw : rawProj1 x = rawProj2 y := congrArg Subtype.val hxy
  have hx1 : c1 x ≠ 0 := by
    intro h0
    have h2 := congrFun hraw 2
    simp only [rawProj1, rawProj2, swapP9, mkP9, h0, map_zero, Fin.isValue, Matrix.cons_val] at h2
    have hd : 0 < 1 + Complex.normSq (c1 y) ^ 2 := by positivity
    norm_num at h2
    rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero, div_eq_iff hd.ne'] at h2
    linarith
  have heq2 : rawProj1 (phi12 x) = rawProj1 y := by
    have := (rawProj1_phi12 hx1).trans hraw
    simpa only [rawProj2, swapP9_invol] using congrArg swapP9 this
  let sgn : ℝ := if y = phi12 x then 1 else -1
  have hsgn_cases : sgn = 1 ∨ sgn = -1 := by by_cases h : y = phi12 x <;> simp [sgn, h]
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn_cases with h | h <;> simp [h]
  have hxy_eq : sgn • phi12 x = y := by
    rcases (rawProj1_eq_iff (phi12 x) y).mp heq2 with h | h
    · simp [sgn, h]
    · by_cases h' : y = phi12 x
      · simp [sgn, h']
      · simp only [sgn, if_neg h', neg_smul, one_smul, h]
  let U : Set V := {z | c1 z ≠ 0}
  have hUo : IsOpen U := isOpen_compl_singleton.preimage (by
    have : c1 = fun z : V => (z 0 : ℂ) + (z 1 : ℂ) * Complex.I := by
      ext z : 1; apply Complex.ext <;> simp [c1]
    rw [this]; fun_prop)
  have hmap : ∀ z ∈ U, sgn • phi12 z ∈ U ∧ sgn • phi12 (sgn • phi12 z) = z := by
    intro z hz
    have hc1s : ∀ w, c1 (sgn • w) = (sgn : ℂ) * c1 w := fun w => by apply Complex.ext <;> simp [c1]
    have hc2s : ∀ w, c2 (sgn • w) = (sgn : ℂ) * c2 w := fun w => by apply Complex.ext <;> simp [c2]
    have hsgnC : (sgn : ℂ) ^ 2 = 1 := by exact_mod_cast hsgn2
    have hsgn0 : (sgn : ℂ) ≠ 0 := by rcases hsgn_cases with h | h <;> simp [h]
    have hmem : c1 (sgn • phi12 z) ≠ 0 := by
      rw [hc1s]; exact mul_ne_zero hsgn0 (inv_ne_zero hz)
    refine ⟨hmem, ?_⟩
    have hu : (sgn : ℂ) * ((sgn : ℂ) * (c1 z)⁻¹)⁻¹ = c1 z := by
      rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hsgn0, one_mul]
    have hv : (sgn : ℂ) * -(((sgn : ℂ) * (c1 z)⁻¹) ^ 2 *
        ((sgn : ℂ) * -(c1 z ^ 2 * c2 z))) = c2 z := by
      have hinv2 : ((c1 z)⁻¹) ^ 2 * c1 z ^ 2 = 1 := by
        rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hz)]
      calc (sgn : ℂ) * -(((sgn : ℂ) * (c1 z)⁻¹) ^ 2 * ((sgn : ℂ) * -(c1 z ^ 2 * c2 z)))
          = (sgn : ℂ) ^ 2 * ((sgn : ℂ) ^ 2 * (((c1 z)⁻¹) ^ 2 * c1 z ^ 2) * c2 z) := by ring
        _ = c2 z := by rw [hsgnC, hinv2]; ring
    have hsm : ∀ a b : ℂ, sgn • ofC a b = ofC ((sgn : ℂ) * a) ((sgn : ℂ) * b) := fun a b => by
      ext i; fin_cases i <;> simp [ofC]
    have hc1p : c1 (phi12 z) = (c1 z)⁻¹ := by apply Complex.ext <;> simp [phi12, c1, ofC]
    have hc2p : c2 (phi12 z) = -(c1 z ^ 2 * c2 z) := by apply Complex.ext <;> simp [phi12, c2, ofC]
    change sgn • ofC (c1 (sgn • phi12 z))⁻¹ (-(c1 (sgn • phi12 z) ^ 2 * c2 (sgn • phi12 z))) = z
    rw [hc1s, hc2s, hc1p, hc2p, hsm, hu, hv, ofC_c1_c2]
  have hsm : ContDiffOn ℝ ∞ (fun z => sgn • phi12 z) U := by
    have hd : ∀ z ∈ U, z 0 ^ 2 + z 1 ^ 2 ≠ 0 := fun z hz => by
      simpa [normSq_c1] using (Complex.normSq_pos.mpr hz).ne'
    have hc : ∀ i : Idx, ContDiffOn ℝ ∞ (fun z : V => z i) U := fun i => contDiffOn_apply ℝ ℝ i U
    have hden := ((hc 0).pow 2).add ((hc 1).pow 2)
    refine ContDiffOn.const_smul sgn (contDiffOn_pi.mpr fun i => ?_)
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have hf : (fun z : V => phi12 z 0) = fun z => z 0 / (z 0 ^ 2 + z 1 ^ 2) := by
        ext z; simp [phi12, ofC, c1, Complex.inv_re, Complex.normSq_apply, sq]
      rw [hf]; exact (hc 0).div hden hd
    · have hf : (fun z : V => phi12 z 1) = fun z => -z 1 / (z 0 ^ 2 + z 1 ^ 2) := by
        ext z; simp [phi12, ofC, c1, Complex.inv_im, Complex.normSq_apply, sq]
      rw [hf]; exact (hc 1).neg.div hden hd
    · have hf : (fun z : V => phi12 z 2) =
          fun z => -(((z 0 ^ 2 - z 1 ^ 2) * z 2) - (2 * z 0 * z 1 * z 3)) := by
        ext z; simp only [phi12, ofC, c1, c2, sq, Fin.isValue, Matrix.cons_val, Complex.neg_re,
          Complex.mul_re, Complex.mul_im]; ring
      rw [hf]; exact (((((hc 0).pow 2).sub ((hc 1).pow 2)).mul (hc 2)).sub
        ((((contDiffOn_const.mul (hc 0)).mul (hc 1)).mul (hc 3)))).neg
    · have hf : (fun z : V => phi12 z 3) =
          fun z => -(((z 0 ^ 2 - z 1 ^ 2) * z 3) + (2 * z 0 * z 1 * z 2)) := by
        ext z; simp only [phi12, ofC, c1, c2, sq, Fin.isValue, Matrix.cons_val, Complex.neg_im,
          Complex.mul_re, Complex.mul_im]; ring
      rw [hf]; exact (((((hc 0).pow 2).sub ((hc 1).pow 2)).mul (hc 3)).add
        ((((contDiffOn_const.mul (hc 0)).mul (hc 1)).mul (hc 2)))).neg
  let e : OpenPartialHomeomorph V V :=
    { toFun := fun z => sgn • phi12 z
      invFun := fun z => sgn • phi12 z
      source := U, target := U
      map_source' := fun z hz => (hmap z hz).1
      map_target' := fun z hz => (hmap z hz).1
      left_inv' := fun z hz => (hmap z hz).2
      right_inv' := fun z hz => (hmap z hz).2
      open_source := hUo, open_target := hUo
      continuousOn_toFun := hsm.continuousOn
      continuousOn_invFun := hsm.continuousOn }
  refine ⟨e, hx1, hxy_eq, fun _ _ => trivial, fun _ _ => trivial, hsm, hsm, fun z hz => ?_⟩
  have hfd : fderiv ℝ e z = toCLM (sgn • jac12 z) := by
    refine (((hasFDerivAt_phi12 hz).const_smul sgn).congr_fderiv ?_).fderiv
    ext v; simp [smul_mulVec]
  obtain ⟨hpb, hJ0, hS1, hdet⟩ := jac12_pullback hz
  have hge : g1 (e z) = g1 (phi12 z) := by
    rcases hsgn_cases with h | h <;> simp [e, h, (neg_chart1 _).1]
  have hhe : h1 (e z) = h1 (phi12 z) := by
    rcases hsgn_cases with h | h <;> simp [e, h, (neg_chart1 _).2.1]
  have hJe : ∀ k, J1 k (e z) = J1 k (phi12 z) := fun k => by
    rcases hsgn_cases with h | h <;> simp [e, h, (neg_chart1 _).2.2 k]
  have hproj : proj1 z = proj2 (e z) := Subtype.ext <| by
    change rawProj1 z = rawProj2 (e z)
    rw [← rawProj1_phi12 hz]
    change swapP9 (rawProj1 (phi12 z)) = swapP9 (rawProj1 (sgn • phi12 z))
    congr 1; rcases hsgn_cases with h | h
    · simp [h]
    · rw [h, neg_smul, one_smul]; exact (rawProj1_eq_iff (phi12 z) (-phi12 z)).mpr (Or.inr rfl)
  have hg' : (sgn • jac12 z)ᵀ * g1 (e z) * (sgn • jac12 z) = g1 z := by
    rw [hge]; exact sgn_pullback hsgn2 (hpb F1 Fp1)
  have hh' : (sgn • jac12 z)ᵀ * h1 (e z) * (sgn • jac12 z) = h1 z := by
    rw [hhe]; exact sgn_pullback hsgn2 (hpb G1 Gp1)
  have hdet' : IsUnit (sgn • jac12 z).det := by
    rw [det_smul, Fintype.card_fin, show sgn ^ 4 = (sgn ^ 2) ^ 2 by ring, hsgn2, one_pow, one_mul]
    exact hdet
  have hW1 : (sgn • jac12 z)ᵀ * (g1 (e z) * J1 1 (e z)) * (sgn • jac12 z) = g1 z * J1 1 z := by
    change _ * (g1 (e z) * (gInv1 (e z) * (-(1 / 2 : ℝ)) • S1)) * _ =
      g1 z * (gInv1 z * (-(1 / 2 : ℝ)) • S1)
    rw [← Matrix.mul_assoc (g1 (e z)), (alg_chart1 (e z)).2.1, Matrix.one_mul,
      ← Matrix.mul_assoc (g1 z), (alg_chart1 z).2.1, Matrix.one_mul]
    exact sgn_pullback hsgn2 (by rw [mul_smul_comm, smul_mul_assoc, hS1])
  refine ⟨hproj, ?_, ?_, fun k v => ?_⟩
  · change PullsBack (g1 z) (g1 (e z)) (fderiv ℝ e z); rw [hfd, pullsBack_iff_mat]; exact hg'
  · change PullsBack (h1 z) (h1 (e z)) (fderiv ℝ e z); rw [hfd, pullsBack_iff_mat]; exact hh'
  · change fderiv ℝ e z (J1 k z *ᵥ v) = J1 k (e z) *ᵥ fderiv ℝ e z v; rw [hfd]
    have hJ0' : (sgn • jac12 z) * J1 0 z = J1 0 (e z) * (sgn • jac12 z) := by
      change (sgn • jac12 z) * S0 = S0 * (sgn • jac12 z)
      rw [smul_mul_assoc, mul_smul_comm, hJ0]
    exact intertwine_J_of_pullsBack (JA := fun l => J1 l z) (JB := fun l => J1 l (e z))
      hg' (alg_chart1 (e z)).2.1 hdet' hJ0' hW1
      (alg_chart1 z).2.2.2.1 (alg_chart1 (e z)).2.2.2.1 k v

private lemma compat_inf1 : Compatible chartInf chart1 := by
  intro z hz x _ hzx
  have hz' : 1 < radius z := hz
  have hraw : rawProjInf z = rawProj1 x := by
    have h : (projInf z).1 = rawProj1 x := congrArg Subtype.val hzx
    simpa only [projInf, dif_pos hz'] using h
  have hz1 : c1 z ≠ 0 := by
    intro h0
    have hz2 : c2 z ≠ 0 := fun h2 => by
      have : z = 0 := by rw [← ofC_c1_c2 z, h0, h2]; ext i; fin_cases i <;> rfl
      subst this; simp [radius, dotProduct] at hz'; linarith
    have hn2 : Complex.normSq (c2 z) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.normSq_pos.mpr hz2).ne'
    have h2 := congrFun hraw 2
    simp only [rawProjInf, rawProj1, mkP9, h0, map_zero, Fin.isValue, Matrix.cons_val] at h2
    have h2' : (-1 : ℝ) = (1 - Complex.normSq (c1 x) ^ 2) / (1 + Complex.normSq (c1 x) ^ 2) := by
      rw [← h2]; field_simp [hn2]; ring
    have hd : 0 < 1 + Complex.normSq (c1 x) ^ 2 := by positivity
    rw [eq_div_iff hd.ne'] at h2'; linarith
  have heq1 : rawProj1 (phiInf1 z) = rawProj1 x := (rawProjInf_eq1 hz1).symm.trans hraw
  let sgn : ℝ := if x = phiInf1 z then 1 else -1
  have hsgn_cases : sgn = 1 ∨ sgn = -1 := by by_cases h : x = phiInf1 z <;> simp [sgn, h]
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn_cases with h | h <;> simp [h]
  have hzx_eq : sgn • phiInf1 z = x := by
    rcases (rawProj1_eq_iff (phiInf1 z) x).mp heq1 with h | h
    · simp [sgn, h]
    · by_cases h' : x = phiInf1 z
      · simp [sgn, h']
      · simp only [sgn, if_neg h', neg_smul, one_smul, h]
  obtain ⟨e, hzs, heval, hsub, hce, hcs⟩ := phiInf1OPH z hz' hz1 sgn hsgn2
  refine ⟨e, hzs, (heval z).trans hzx_eq, fun w hw => (hsub hw).1, fun _ _ => trivial,
    hce, hcs, fun w hw => ?_⟩
  obtain ⟨hwr, hw1⟩ := hsub hw
  have hws : 1 < normSq w := (radius_gt_one_iff w).mp hwr
  have hwsp : 0 < normSq w := by linarith
  have hfd : fderiv ℝ e w = toCLM (sgn • jacInf1 w) := by
    have heq : (e : V → V) = fun u => sgn • phiInf1 u := funext heval
    rw [heq]; refine (((hasFDerivAt_phiInf1 hw1).const_smul sgn).congr_fderiv ?_).fderiv
    ext v; simp [smul_mulVec]
  obtain ⟨hpb, hT, hJ0, hS1⟩ := jacInf1_pullback hw1 hwsp
  have hproj : projInf w = proj1 (e w) := Subtype.ext <| by
    simp only [projInf, dif_pos hwr, proj1, rawProjInf_eq1 hw1, heval w]
    rcases hsgn_cases with h | h <;>
      simp [h, (rawProj1_eq_iff (phiInf1 w) (-phiInf1 w)).mpr (Or.inr rfl)]
  have hge : g1 (e w) = g1 (phiInf1 w) := by
    rw [heval w]; rcases hsgn_cases with h | h <;> simp [h, (neg_chart1 _).1]
  have hhe : h1 (e w) = h1 (phiInf1 w) := by
    rw [heval w]; rcases hsgn_cases with h | h <;> simp [h, (neg_chart1 _).2.1]
  let s := normSq w; let sq := Real.sqrt (s ^ 2 + 1)
  have hsq0 : sq ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq2 : sq ^ 2 = s ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hF1_eq : F1 (s ^ 2) = sq := by unfold F1; dsimp only [sq]; rw [add_comm]
  have hg' : (sgn • jacInf1 w)ᵀ * g1 (e w) * (sgn • jacInf1 w) = gI w := by
    rw [hge]; unfold g1; rw [sgn_pullback hsgn2 (hpb F1 Fp1), gI_eq, hT]
    change (F1 (s ^ 2) / s) • (1 : Mat) + ((2 * s * Fp1 (s ^ 2) - F1 (s ^ 2) / s) / s) • projMat w =
      FI s • (1 : Mat) + FpI s • projMat w
    have c1' : F1 (s ^ 2) / s = FI s := by rw [hF1_eq]; rfl
    have c2' : (2 * s * Fp1 (s ^ 2) - F1 (s ^ 2) / s) / s = FpI s := by
      unfold Fp1 FpI; rw [show Real.sqrt (1 + s ^ 2) = sq from hF1_eq, hF1_eq]
      have h1 : Real.sqrt (s ^ 2 + 1) ≠ 0 := hsq0
      have h2 : Real.sqrt (s ^ 2 + 1) ^ 2 = s ^ 2 + 1 := hsq2
      dsimp only [sq]; generalize Real.sqrt (s ^ 2 + 1) = r at h1 h2 ⊢
      field_simp [hwsp.ne', h1]; simp only [h2]; ring
    rw [c2', c1']
  have hh' : (sgn • jacInf1 w)ᵀ * h1 (e w) * (sgn • jacInf1 w) = hI w := by
    rw [hhe]; unfold h1 Ω1; rw [sgn_pullback hsgn2 (hpb G1 Gp1), hI_eq, hT]
    change (G1 (s ^ 2) / s) • (1 : Mat) + ((2 * s * Gp1 (s ^ 2) - G1 (s ^ 2) / s) / s) • projMat w =
      GI s • (1 : Mat) + GpI s • projMat w
    have c1' : G1 (s ^ 2) / s = GI s := by
      unfold G1 GI; rw [show Real.sqrt (1 + s ^ 2) = sq from hF1_eq]
      change sq⁻¹ / s = (s * sq)⁻¹; field_simp [hwsp.ne', hsq0]
    have c2' : (2 * s * Gp1 (s ^ 2) - G1 (s ^ 2) / s) / s = GpI s := by
      unfold Gp1 G1 GpI; rw [show Real.sqrt (1 + s ^ 2) = sq from hF1_eq]
      have h1 : Real.sqrt (s ^ 2 + 1) ≠ 0 := hsq0
      have h2 : Real.sqrt (s ^ 2 + 1) ^ 2 = s ^ 2 + 1 := hsq2
      dsimp only [sq]; generalize Real.sqrt (s ^ 2 + 1) = r at h1 h2 ⊢
      field_simp [hwsp.ne', h1]; simp only [h2]; ring
    rw [c2', c1']
  have hdet' : IsUnit (sgn • jacInf1 w).det := by
    rw [det_smul, Fintype.card_fin, show sgn ^ 4 = (sgn ^ 2) ^ 2 by ring, hsgn2, one_pow, one_mul]
    exact isUnit_iff_exists_inv'.mpr ⟨(jacInf1Inv w).det,
      by rw [← det_mul, (jacInf1_inv hw1).2, det_one]⟩
  have hW1 : (sgn • jacInf1 w)ᵀ * (g1 (e w) * J1 1 (e w)) * (sgn • jacInf1 w) =
      gI w * JI 1 w := by
    change _ * (g1 (e w) * (gInv1 (e w) * (-(1 / 2 : ℝ)) • S1)) * _ = gI w * (gInvI w * S1)
    rw [← Matrix.mul_assoc (g1 (e w)), (alg_chart1 (e w)).2.1, Matrix.one_mul,
      ← Matrix.mul_assoc (gI w), (alg_chartInf hwr).2.1, Matrix.one_mul,
      sgn_pullback hsgn2 hS1]
  refine ⟨hproj, ?_, ?_, fun k v => ?_⟩
  · change PullsBack (gI w) (g1 (e w)) (fderiv ℝ e w); rw [hfd, pullsBack_iff_mat]; exact hg'
  · change PullsBack (hI w) (h1 (e w)) (fderiv ℝ e w); rw [hfd, pullsBack_iff_mat]; exact hh'
  · change fderiv ℝ e w (JI k w *ᵥ v) = J1 k (e w) *ᵥ fderiv ℝ e w v; rw [hfd]
    have hJ0' : (sgn • jacInf1 w) * JI 0 w = J1 0 (e w) * (sgn • jacInf1 w) := by
      change (sgn • jacInf1 w) * S0 = S0 * (sgn • jacInf1 w)
      rw [smul_mul_assoc, mul_smul_comm, hJ0]
    exact intertwine_J_of_pullsBack (JA := fun l => JI l w) (JB := fun l => J1 l (e w))
      hg' (alg_chart1 (e w)).2.1 hdet' hJ0' hW1
      (alg_chartInf hwr).2.2.2.1 (alg_chart1 (e w)).2.2.2.1 k v

private lemma rawProjInf_tau (w : V) : rawProjInf (tauMat *ᵥ w) = swapP9 (rawProjInf w) := by
    have hc1 : c1 (tauMat *ᵥ w) = Complex.I * c2 w := by
      apply Complex.ext <;> simp [c1, c2, tauMat, mulVec, dotProduct, Fin.sum_univ_four]
    have hc2 : c2 (tauMat *ᵥ w) = Complex.I * c1 w := by
      apply Complex.ext <;> simp [c1, c2, tauMat, mulVec, dotProduct, Fin.sum_univ_four]
    have h4 : ∀ u : ℂ, (Complex.I * u) ^ 4 = u ^ 4 := fun u => by
      rw [mul_pow, show Complex.I ^ 4 = 1 from by simp [pow_succ], one_mul]
    have hpr : (Complex.I * c2 w) * (Complex.I * c1 w) = -(c1 w * c2 w) := by
      calc _ = Complex.I ^ 2 * (c1 w * c2 w) := by ring
        _ = _ := by simp
    have hcj : starRingEnd ℂ ((Complex.I * c2 w) ^ 2) * (Complex.I * c1 w) ^ 2 =
        starRingEnd ℂ (starRingEnd ℂ (c1 w ^ 2) * c2 w ^ 2) := by
      rw [mul_pow, mul_pow, Complex.I_sq, map_mul, map_neg, map_one, map_mul,
        Complex.conj_conj]; ring
    have hre : (starRingEnd ℂ ((Complex.I * c2 w) ^ 2) * (Complex.I * c1 w) ^ 2).re =
        (starRingEnd ℂ (c1 w ^ 2) * c2 w ^ 2).re := by rw [hcj, Complex.conj_re]
    have him : (starRingEnd ℂ ((Complex.I * c2 w) ^ 2) * (Complex.I * c1 w) ^ 2).im =
        -(starRingEnd ℂ (c1 w ^ 2) * c2 w ^ 2).im := by rw [hcj, Complex.conj_im]
    ext i; fin_cases i
    · simp only [rawProjInf, swapP9, mkP9, hc1, hc2, map_mul, Complex.normSq_I, one_mul, hre,
        Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, add_comm (Complex.normSq (c2 w) ^ 2)]
    · simp only [rawProjInf, swapP9, mkP9, hc1, hc2, map_mul, Complex.normSq_I, one_mul, him,
        Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        add_comm (Complex.normSq (c2 w) ^ 2)]; ring
    · simp only [rawProjInf, swapP9, mkP9, hc1, hc2, map_mul, Complex.normSq_I, one_mul,
        Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]; ring
    all_goals
      simp only [rawProjInf, swapP9, mkP9, hc1, hc2, h4, hpr, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val, Complex.neg_re, Complex.neg_im]

private noncomputable def precompOrthOPH (e1 : OpenPartialHomeomorph V V) (T : Mat)
    (hT : Tᵀ * T = 1) : OpenPartialHomeomorph V V where
  toFun w := e1 (T *ᵥ w)
  invFun u := Tᵀ *ᵥ e1.symm u
  source := {w | T *ᵥ w ∈ e1.source}
  target := e1.target
  map_source' _ hw := e1.map_source hw
  map_target' u hu := by
    show T *ᵥ (Tᵀ *ᵥ e1.symm u) ∈ e1.source
    rw [mulVec_mulVec, mul_eq_one_comm.mp hT, one_mulVec]; exact e1.map_target hu
  left_inv' w hw := by
    show Tᵀ *ᵥ e1.symm (e1 (T *ᵥ w)) = w
    rw [e1.left_inv hw, mulVec_mulVec, hT, one_mulVec]
  right_inv' u hu := by
    show e1 (T *ᵥ (Tᵀ *ᵥ e1.symm u)) = u
    rw [mulVec_mulVec, mul_eq_one_comm.mp hT, one_mulVec, e1.right_inv hu]
  open_source := e1.open_source.preimage (contDiff_mulVec T).continuous
  open_target := e1.open_target
  continuousOn_toFun := e1.continuousOn.comp (contDiff_mulVec T).continuous.continuousOn
    fun _ hw => hw
  continuousOn_invFun := (contDiff_mulVec Tᵀ).continuous.continuousOn.comp
    e1.symm.continuousOn (Set.mapsTo_univ _ _)

private lemma compat_of_orth_conj {C D₁ D₂ : Chart M} (h1 : Compatible C D₁) (T : Mat)
    (hT : Tᵀ * T = 1)
    (hdom : ∀ w, T *ᵥ w ∈ C.domain ↔ w ∈ C.domain)
    (hdom1 : D₁.domain = Set.univ) (hdom2 : D₂.domain = Set.univ)
    (hp_to : ∀ w ∈ C.domain, ∀ y, C.project w = D₂.project y → C.project (T *ᵥ w) = D₁.project y)
    (hp_fr : ∀ w ∈ C.domain, ∀ y, C.project (T *ᵥ w) = D₁.project y → C.project w = D₂.project y)
    (hgm : D₂.metric = D₁.metric) (hhm : D₂.deformation = D₁.deformation) (hJm : D₂.J = D₁.J)
    (hgT : ∀ w ∈ C.domain, PullsBack (C.metric w) (C.metric (T *ᵥ w)) (toCLM T))
    (hhT : ∀ w ∈ C.domain, PullsBack (C.deformation w) (C.deformation (T *ᵥ w)) (toCLM T))
    (hJT : ∀ w ∈ C.domain, ∀ k v, toCLM T (C.J k w *ᵥ v) = C.J k (T *ᵥ w) *ᵥ toCLM T v) :
    Compatible C D₂ := by
  intro z hz y _ hzy
  have hy1 : y ∈ D₁.domain := hdom1.symm ▸ Set.mem_univ y
  obtain ⟨e1, hzs, he1, hsc, _, hce1, hcs1, hprop⟩ :=
    h1 (T *ᵥ z) ((hdom z).mpr hz) y hy1 (hp_to z hz y hzy)
  have hsc' : (precompOrthOPH e1 T hT).source ⊆ C.domain := fun w hw => (hdom w).mp (hsc hw)
  have htg' : (precompOrthOPH e1 T hT).target ⊆ D₂.domain := fun u _ => hdom2.symm ▸ Set.mem_univ u
  have hce' : ContDiffOn ℝ ∞ (precompOrthOPH e1 T hT) (precompOrthOPH e1 T hT).source :=
    hce1.comp (contDiff_mulVec T).contDiffOn fun _ hw => hw
  have hcs' : ContDiffOn ℝ ∞ (precompOrthOPH e1 T hT).symm (precompOrthOPH e1 T hT).target :=
    (contDiff_mulVec Tᵀ).contDiffOn.comp hcs1 (Set.mapsTo_univ _ _)
  refine ⟨precompOrthOPH e1 T hT, hzs, he1, hsc', htg', hce', hcs', fun w hw => ?_⟩
  have hwc : w ∈ C.domain := hsc' hw
  obtain ⟨hp1, hg1', hh1', hJ1'⟩ := hprop (T *ᵥ w) hw
  have hde1 : DifferentiableAt ℝ e1 (T *ᵥ w) :=
    (hce1.differentiableOn (by simp)).differentiableAt (e1.open_source.mem_nhds hw)
  have hfd : fderiv ℝ (precompOrthOPH e1 T hT) w = (fderiv ℝ e1 (T *ᵥ w)).comp (toCLM T) := by
    have hco : (precompOrthOPH e1 T hT : V → V) = e1 ∘ fun u => T *ᵥ u := rfl
    rw [hco, fderiv_comp w hde1 (toCLM T).differentiableAt, fderiv_mulVec]
  have hew : precompOrthOPH e1 T hT w = e1 (T *ᵥ w) := rfl
  refine ⟨hew ▸ hp_fr w hwc _ hp1, ?_, ?_, ?_⟩
  · rw [hfd, hgm, hew]; intro u v; simp only [ContinuousLinearMap.comp_apply]
    exact (hgT w hwc u v).trans (hg1' (toCLM T u) (toCLM T v))
  · rw [hfd, hhm, hew]; intro u v; simp only [ContinuousLinearMap.comp_apply]
    exact (hhT w hwc u v).trans (hh1' (toCLM T u) (toCLM T v))
  · rw [hfd, hJm, hew]; intro k v; simp only [ContinuousLinearMap.comp_apply]
    rw [hJT w hwc k v]; exact hJ1' k (toCLM T v)

private lemma projInf_eq_of_tau {w : V} (hw : 1 < radius w) (y : V) :
    (projInf w = proj2 y → projInf (tauMat *ᵥ w) = proj1 y) ∧
    (projInf (tauMat *ᵥ w) = proj1 y → projInf w = proj2 y) := by
  have hwt : 1 < radius (tauMat *ᵥ w) := by
    rwa [radius, dotProduct_mulVec, vecMul_mulVec, tau_props.1, vecMul_one]
  constructor <;> intro h <;> apply Subtype.ext
  · have h0 : (projInf w).1 = swapP9 (rawProj1 y) := congrArg Subtype.val h
    have h1 : rawProjInf w = swapP9 (rawProj1 y) := by simpa only [projInf, dif_pos hw] using h0
    change (projInf (tauMat *ᵥ w)).1 = rawProj1 y
    simp only [projInf, dif_pos hwt, rawProjInf_tau, h1, swapP9_invol]
  · have h0 : (projInf (tauMat *ᵥ w)).1 = rawProj1 y := congrArg Subtype.val h
    have h1 : rawProjInf (tauMat *ᵥ w) = rawProj1 y := by
      simpa only [projInf, dif_pos hwt] using h0
    rw [rawProjInf_tau] at h1
    have h2 : rawProjInf w = swapP9 (rawProj1 y) := by
      simpa only [swapP9_invol] using congrArg swapP9 h1
    change (projInf w).1 = swapP9 (rawProj1 y)
    simp only [projInf, dif_pos hw, h2]

private lemma compat_inf2 : Compatible chartInf chart2 := by
  obtain ⟨ht_orth, ht_S0, ht_S1⟩ := tau_props
  refine compat_of_orth_conj compat_inf1 tauMat ht_orth
    (fun w => by
      change 1 < radius (tauMat *ᵥ w) ↔ 1 < radius w
      rw [radius, radius, dotProduct_mulVec, vecMul_mulVec, ht_orth, vecMul_one])
    (rfl : chart1.domain = Set.univ) (rfl : chart2.domain = Set.univ)
    (fun _ hw y h => (projInf_eq_of_tau hw y).1 h)
    (fun _ hw y h => (projInf_eq_of_tau hw y).2 h)
    ((rfl : chart2.metric = g1).trans (rfl : g1 = chart1.metric))
    ((rfl : chart2.deformation = h1).trans (rfl : h1 = chart1.deformation))
    ((rfl : chart2.J = J1).trans (rfl : J1 = chart1.J))
    (fun w hw => (pullsBack_iff_mat _ _ _).mpr
      (orthogonal_preserves_Inf ht_orth ht_S0 ht_S1 w hw).2.1)
    (fun w hw => (pullsBack_iff_mat _ _ _).mpr
      (orthogonal_preserves_Inf ht_orth ht_S0 ht_S1 w hw).2.2.1)
    (fun w hw => (orthogonal_preserves_Inf ht_orth ht_S0 ht_S1 w hw).2.2.2)

private lemma isALEEnd_inf : IsALEEnd chartInf := by
  refine ⟨1, 4, 4, zero_lt_one, by norm_num, by norm_num, rfl, compact_compl_inf,
    fun k i j => ?_, 7, by norm_num, fun z hz i j => hI_decay hz i j⟩
  obtain ⟨K, hKp, hKb⟩ := ale_iteratedFDeriv_bound
    (((smooth_chartInf i j).1).sub contDiffOn_const) (gI_sub_one_decay i j) k
  exact ⟨K, hKp, fun z hz => hKb z hz⟩

end Mo409278

/-- Counterexample to MO 409278: the `ℤ₂`-quotient of the Eguchi–Hanson hyperkähler ALE 4-manifold
(with asymptotic group `ℤ₄` and two isolated `A₁` orbifold points) carries a smooth decaying
transverse-traceless Lichnerowicz kernel tensor taking a nonzero value at each orbifold point. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409278.main) := by
  intro hmain
  let atlas : Set (OMA.S_mo_409278.Chart Mo409278.M) :=
    {Mo409278.chart1, Mo409278.chart2, Mo409278.chartInf}
  have hcov : ∀ p : Mo409278.M, ∃ C ∈ atlas, p ∈ C.project '' C.domain := by
    rintro ⟨p, ⟨x, rfl⟩ | ⟨y, rfl⟩⟩
    · exact ⟨Mo409278.chart1, Or.inl rfl, x, trivial, rfl⟩
    · exact ⟨Mo409278.chart2, Or.inr (Or.inl rfl), y, trivial, rfl⟩
  have hhk : ∀ C ∈ atlas, OMA.S_mo_409278.IsSmoothHyperkahlerTensor C := by
    rintro C (rfl | rfl | rfl)
    · exact Mo409278.isHK_mkChart12 _ rfl rfl rfl rfl rfl
    · exact Mo409278.isHK_mkChart12 _ rfl rfl rfl rfl rfl
    · exact Mo409278.isHK_chartInf
  have hcomp : ∀ C ∈ atlas, ∀ D ∈ atlas, OMA.S_mo_409278.Compatible C D := by
    rintro C (rfl | rfl | rfl) D (rfl | rfl | rfl)
    · exact Mo409278.compat_self_12 _ rfl rfl rfl rfl rfl
    · exact Mo409278.compat_12
    · exact Mo409278.compat_symm Mo409278.compat_inf1
    · exact Mo409278.compat_symm Mo409278.compat_12
    · exact Mo409278.compat_self_12 _ rfl rfl rfl rfl rfl
    · exact Mo409278.compat_symm Mo409278.compat_inf2
    · exact Mo409278.compat_inf1
    · exact Mo409278.compat_inf2
    · exact Mo409278.compat_self_inf
  have hale : ∃ C ∈ atlas, OMA.S_mo_409278.IsALEEnd C :=
    ⟨Mo409278.chartInf, Or.inr (Or.inr rfl), Mo409278.isALEEnd_inf⟩
  have h0 := hmain Mo409278.M atlas hcov hhk hcomp hale Mo409278.chart1 (Or.inl rfl) trivial
    Mo409278.G2_nontrivial
  have h00 : Mo409278.h1 0 0 0 = 0 := congrFun (congrFun h0 0) 0
  rw [Mo409278.h1_zero] at h00
  exact one_ne_zero h00
