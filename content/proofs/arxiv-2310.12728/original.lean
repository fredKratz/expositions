import OMAStatements.S_arxiv_2310_12728
import Mathlib

open scoped TensorProduct
open Coalgebra TensorProduct
open OMA.S_arxiv_2310_12728

namespace OMA.Aux231012728

/-- The alternating group on four letters, as twelve labels: the unit quaternions
of the binary tetrahedral group up to sign. -/
def Tet : Type := Fin 12

instance : DecidableEq Tet := inferInstanceAs (DecidableEq (Fin 12))
instance : Fintype Tet := inferInstanceAs (Fintype (Fin 12))

def tb : Fin 12 → Fin 12 → Fin 12 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    ![1, 0, 3, 2, 9, 11, 8, 10, 6, 4, 7, 5],
    ![2, 3, 0, 1, 10, 6, 5, 9, 11, 7, 4, 8],
    ![3, 2, 1, 0, 7, 8, 11, 4, 5, 10, 9, 6],
    ![4, 10, 7, 9, 11, 2, 1, 5, 3, 8, 6, 0],
    ![5, 8, 11, 6, 1, 10, 7, 3, 4, 2, 0, 9],
    ![6, 11, 8, 5, 3, 4, 9, 1, 10, 0, 2, 7],
    ![7, 9, 4, 10, 6, 1, 2, 8, 0, 5, 11, 3],
    ![8, 5, 6, 11, 2, 9, 4, 0, 7, 1, 3, 10],
    ![9, 7, 10, 4, 5, 3, 0, 11, 2, 6, 8, 1],
    ![10, 4, 9, 7, 8, 0, 3, 6, 1, 11, 5, 2],
    ![11, 6, 5, 8, 0, 7, 10, 2, 9, 3, 1, 4]]

def tinv : Fin 12 → Fin 12 := ![0, 1, 2, 3, 11, 10, 9, 8, 7, 6, 5, 4]

instance : Mul Tet := ⟨fun a b => tb a b⟩
instance : One Tet := ⟨(0 : Fin 12)⟩
instance : Inv Tet := ⟨fun a => tinv a⟩

instance : Group Tet := Group.ofLeftAxioms
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Twice the corresponding unit quaternion. -/
def X : Fin 12 → Fin 4 → ℤ :=
  ![![2, 0, 0, 0],
    ![0, 2, 0, 0],
    ![0, 0, 2, 0],
    ![0, 0, 0, 2],
    ![1, 1, 1, 1],
    ![1, 1, 1, -1],
    ![1, 1, -1, 1],
    ![1, 1, -1, -1],
    ![1, -1, 1, 1],
    ![1, -1, 1, -1],
    ![1, -1, -1, 1],
    ![1, -1, -1, -1]]

def Xt (g : Tet) : Fin 4 → ℤ := X g

def B (g h : Tet) : ℤ := ∑ i, Xt g i * Xt h i

def lab (i : Fin 12) : Tet := i

theorem id_sum : ∀ i j : Fin 4, ∑ g : Tet, Xt g i * Xt g j = if i = j then 12 else 0 := by
  decide +kernel

/-- Matrix of left multiplication by a quaternion. -/
def Lq (a : Fin 4 → ℤ) : Fin 4 → Fin 4 → ℤ :=
  ![![a 0, -a 1, -a 2, -a 3], ![a 1, a 0, -a 3, a 2], ![a 2, a 3, a 0, -a 1],
    ![a 3, -a 2, a 1, a 0]]

theorem chk_one : ∀ (t g : Tet) (j : Fin 4), B (t * g) g * Xt (t * g) j =
    Xt t 0 * ∑ m, Lq (Xt t) j m * Xt g m := by
  intro t
  change Fin 12 at t
  fin_cases t <;> decide +kernel

theorem chk_two : ∀ (t l : Tet) (j : Fin 4), B l (t⁻¹ * l) * Xt (t⁻¹ * l) j =
    Xt t 0 * ∑ m, Xt l m * Lq (Xt t) m j := by
  intro t
  change Fin 12 at t
  fin_cases t <;> decide +kernel

theorem id_two (l t : Tet) (j : Fin 4) : 12 * (B l (t⁻¹ * l) * Xt (t⁻¹ * l) j) =
    ∑ g : Tet, B l (t * g) * B (t * g) g * Xt g j := by
  have h : ∀ g : Tet, B l (t * g) * B (t * g) g * Xt g j =
      ∑ m, ∑ i, Xt t 0 * Xt l i * Lq (Xt t) i m * (Xt g m * Xt g j) := by
    intro g
    calc _ = ∑ i, Xt l i * (B (t * g) g * Xt (t * g) i) * Xt g j := by
          rw [show B l (t * g) = ∑ i, Xt l i * Xt (t * g) i from rfl, Finset.sum_mul,
            Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [chk_one, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun m _ => by ring
  rw [Finset.sum_congr rfl fun g _ => h g, Finset.sum_comm, chk_two]
  have h2 : ∀ m, ∑ g : Tet, ∑ i, Xt t 0 * Xt l i * Lq (Xt t) i m * (Xt g m * Xt g j) =
      if m = j then 12 * ∑ i, Xt t 0 * Xt l i * Lq (Xt t) i m else 0 := by
    intro m
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, id_sum]
    split_ifs
    · rw [← Finset.sum_mul]; ring
    · simp
  rw [Finset.sum_congr rfl fun m _ => h2 m, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j),
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem id_three (t g : Tet) (j : Fin 4) : 12 * (B (t * g) g * Xt (t * g) j) =
    ∑ h : Tet, B (t * h) h * B h g * Xt (t * h) j := by
  have h : ∀ h : Tet, B (t * h) h * B h g * Xt (t * h) j =
      ∑ m, ∑ i, Xt t 0 * Lq (Xt t) j m * Xt g i * (Xt h m * Xt h i) := by
    intro h
    calc _ = B h g * (B (t * h) h * Xt (t * h) j) := by ring
      _ = _ := by
        rw [chk_one, show B h g = ∑ i, Xt h i * Xt g i from rfl]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl fun g _ => h g, Finset.sum_comm, chk_one, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, id_sum, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  ring

theorem B_self : ∀ g : Tet, B g g = 4 := by decide +kernel

noncomputable section
variable {k : Type} [Field k]

abbrev Vc (k : Type) := Fin 4 → k

def xk (k : Type) [Field k] (g : Tet) : Vc k := fun i => (Xt g i : k)

def fn (k : Type) [Field k] (g : Tet) : Vc k →ₗ[k] k :=
  ∑ i, (Xt g i : k) • LinearMap.proj i

theorem fn_apply (g : Tet) (v : Vc k) : fn k g v = ∑ i, (Xt g i : k) * v i := by
  simp [fn]

theorem fn_xk (g h : Tet) : fn k g (xk k h) = (B g h : k) := by
  simp [fn_apply, xk, B]

def Pg (k : Type) [Field k] (g : Tet) : Vc k →ₗ[k] Vc k :=
  (12⁻¹ : k) • (fn k g).smulRight (xk k g)

theorem Pg_apply (g : Tet) (v : Vc k) : Pg k g v = (12⁻¹ * fn k g v) • xk k g := by
  simp [Pg, smul_smul]

theorem Pg_sum [CharZero k] (v : Vc k) : ∑ g, Pg k g v = v := by
  have h12 : (12 : k) ≠ 0 := by norm_num
  funext j
  have key : ∀ i j : Fin 4, ∑ g : Tet, (Xt g i : k) * (Xt g j : k) = if i = j then 12 else 0 := by
    intro i j
    have := id_sum i j
    have h2 := congrArg (Int.cast : ℤ → k) this
    push_cast at h2
    simpa using h2
  simp only [Finset.sum_apply, Pg_apply, Pi.smul_apply, smul_eq_mul, fn_apply, xk]
  calc ∑ g : Tet, 12⁻¹ * (∑ i, (Xt g i : k) * v i) * (Xt g j : k)
      = ∑ g : Tet, ∑ i, 12⁻¹ * v i * ((Xt g i : k) * (Xt g j : k)) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, 12⁻¹ * v i * ∑ g : Tet, ((Xt g i : k) * (Xt g j : k)) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = v j := by
        simp only [key, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        field_simp

theorem P_two [CharZero k] (l t : Tet) (v : Vc k) :
    Pg k l (Pg k (t⁻¹ * l) v) = ∑ g, Pg k l (Pg k (t * g) (Pg k g v)) := by
  have h12 : (12 : k) ≠ 0 := by norm_num
  have key : 12 * ((B l (t⁻¹ * l) : k) * fn k (t⁻¹ * l) v) =
      ∑ g : Tet, (B l (t * g) : k) * (B (t * g) g : k) * fn k g v := by
    simp only [fn_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 := congrArg (Int.cast : ℤ → k) (id_two l t j)
    push_cast at h2
    calc _ = 12 * ((B l (t⁻¹ * l) : k) * (Xt (t⁻¹ * l) j : k)) * v j := by ring
      _ = _ := by
        rw [h2, Finset.sum_mul]
        exact Finset.sum_congr rfl fun g _ => by ring
  simp only [Pg_apply, map_smul, fn_xk, smul_eq_mul, smul_smul, ← Finset.sum_smul]
  congr 1
  calc _ = 12⁻¹ * 12⁻¹ * 12⁻¹ * (12 * ((B l (t⁻¹ * l) : k) * fn k (t⁻¹ * l) v)) := by
        field_simp
    _ = _ := by
        rw [key, Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ => by ring

theorem P_three [CharZero k] (t g : Tet) (v : Vc k) :
    Pg k (t * g) (Pg k g v) = ∑ h, Pg k (t * h) (Pg k h (Pg k g v)) := by
  have h12 : (12 : k) ≠ 0 := by norm_num
  funext j
  have h2 := congrArg (Int.cast : ℤ → k) (id_three t g j)
  push_cast at h2
  simp only [Finset.sum_apply, Pg_apply, map_smul, fn_xk, smul_eq_mul, smul_smul, Pi.smul_apply, xk]
  calc _ = 12⁻¹ * 12⁻¹ * 12⁻¹ * fn k g v * (12 * ((B (t * g) g : k) * (Xt (t * g) j : k))) := by
        field_simp
    _ = _ := by
        rw [h2, Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ => by ring

abbrev HG (k : Type) [Field k] := MonoidAlgebra k Tet

def sg (k : Type) [Field k] (g : Tet) : HG k := MonoidAlgebra.single g 1

def rho (k : Type) [Field k] : Vc k →ₗ[k] Vc k ⊗[k] HG k :=
  ∑ g, ((TensorProduct.mk k (Vc k) (HG k)).flip (sg k g)) ∘ₗ Pg k g

theorem rho_apply (v : Vc k) : rho k v = ∑ g, Pg k g v ⊗ₜ[k] sg k g := by
  simp [rho]

theorem counit_sg (g : Tet) : counit (R := k) (sg k g) = 1 := by simp [sg]
theorem comul_sg (g : Tet) : comul (R := k) (sg k g) = sg k g ⊗ₜ[k] sg k g := by
  simp [sg, MonoidAlgebra.comul_single]
theorem antipode_sg (g : Tet) : HopfAlgebra.antipode k (sg k g) = sg k g⁻¹ := by
  simp [sg, MonoidAlgebra.antipode_single]
theorem sg_mul (g h : Tet) : sg k g * sg k h = sg k (g * h) := by
  simp [sg, MonoidAlgebra.single_mul_single]

theorem twice_rho (v : Vc k) : twice (rho k) v =
    ∑ g, ∑ h, (Pg k h (Pg k g v) ⊗ₜ[k] sg k h) ⊗ₜ[k] sg k g := by
  simp only [twice, LinearMap.comp_apply, rho_apply, map_sum, LinearMap.rTensor_tmul,
    TensorProduct.sum_tmul]

theorem thrice_rho (v : Vc k) : thrice (rho k) v =
    ∑ g, ∑ h, ∑ l, ((Pg k l (Pg k h (Pg k g v)) ⊗ₜ[k] sg k l) ⊗ₜ[k] sg k h) ⊗ₜ[k] sg k g := by
  simp only [thrice, LinearMap.comp_apply, twice_rho, rho_apply, map_sum, LinearMap.rTensor_tmul,
    TensorProduct.sum_tmul]

theorem pl2 (g h : Tet) : partialLeft₂ (k := k) (sg k h ⊗ₜ[k] sg k g) =
    sg k h ⊗ₜ[k] sg k (h * g⁻¹) := by
  simp [partialLeft₂, comul_sg, antipode_sg, sg_mul]

theorem pl3 (g h : Tet) : partialLeft₃ (k := k) (sg k h ⊗ₜ[k] sg k g) =
    sg k (h * g⁻¹) ⊗ₜ[k] sg k g := by
  simp [partialLeft₃, comul_sg, antipode_sg, sg_mul]

theorem mulA (g h : Tet) : mulAntipode (k := k) (sg k h ⊗ₜ[k] sg k g) = sg k (h * g⁻¹) := by
  simp [mulAntipode, antipode_sg, sg_mul]

theorem reind (M : Type) [AddCommMonoid M] (l : Tet) (f : Tet → Tet → M) :
    ∑ g, f g (l * g⁻¹) = ∑ t, f (t⁻¹ * l) t := by
  refine Fintype.sum_equiv ((Equiv.inv Tet).trans (Equiv.mulLeft l)) _ _ fun g => ?_
  simp

theorem reind2 (M : Type) [AddCommMonoid M] (g : Tet) (f : Tet → Tet → M) :
    ∑ h, f h (h * g⁻¹) = ∑ t, f (t * g) t := by
  refine Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _ fun h => ?_
  simp

theorem rho_partial [CharZero k] : IsPartialCoaction (rho k) := by
  refine ⟨?_, ?_, ?_⟩
  · refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, rho_apply, map_sum, slice, LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe, TensorProduct.rid_tmul, counit_sg, one_smul, Pg_sum, LinearMap.id_apply]
  · refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, twice_rho, thrice_rho, map_sum, LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe, TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul, pl2, mulA]
    calc _ = ∑ l : Tet, ∑ t : Tet, (Pg k l (Pg k (t⁻¹ * l) v) ⊗ₜ[k] sg k l) ⊗ₜ[k] sg k t := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          exact reind _ l fun g t => (Pg k l (Pg k g v) ⊗ₜ[k] sg k l) ⊗ₜ[k] sg k t
      _ = ∑ l : Tet, ∑ t : Tet, ∑ g : Tet,
          (Pg k l (Pg k (t * g) (Pg k g v)) ⊗ₜ[k] sg k l) ⊗ₜ[k] sg k t := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun t _ => ?_
          rw [P_two]
          simp only [TensorProduct.sum_tmul]
      _ = ∑ l : Tet, ∑ g : Tet, ∑ h : Tet,
          (Pg k l (Pg k h (Pg k g v)) ⊗ₜ[k] sg k l) ⊗ₜ[k] sg k (h * g⁻¹) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => ?_
          exact (reind2 _ g fun h t =>
            (Pg k l (Pg k h (Pg k g v)) ⊗ₜ[k] sg k l) ⊗ₜ[k] sg k t).symm
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.sum_comm]
  · refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, twice_rho, thrice_rho, map_sum, LinearMap.lTensor_tmul,
      LinearMap.rTensor_tmul,
      LinearEquiv.coe_coe, TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul, pl3, mulA]
    refine Finset.sum_congr rfl fun g _ => ?_
    calc _ = ∑ t : Tet, Pg k (t * g) (Pg k g v) ⊗ₜ[k] (sg k t ⊗ₜ[k] sg k g) :=
          reind2 _ g fun h t => Pg k h (Pg k g v) ⊗ₜ[k] (sg k t ⊗ₜ[k] sg k g)
      _ = ∑ t : Tet, ∑ h : Tet, Pg k (t * h) (Pg k h (Pg k g v)) ⊗ₜ[k]
          (sg k t ⊗ₜ[k] sg k g) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [P_three]
          simp only [TensorProduct.sum_tmul]
      _ = ∑ h : Tet, ∑ t : Tet, Pg k (t * h) (Pg k h (Pg k g v)) ⊗ₜ[k]
          (sg k t ⊗ₜ[k] sg k g) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun h _ => ?_
          exact (reind2 _ h fun l t =>
            Pg k l (Pg k h (Pg k g v)) ⊗ₜ[k] (sg k t ⊗ₜ[k] sg k g)).symm

/-- coefficient functional -/
def cf (k : Type) [Field k] (g : Tet) : HG k →ₗ[k] k :=
  Finsupp.lapply g ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

theorem cf_sg (g h : Tet) : cf k g (sg k h) = if h = g then 1 else 0 := by
  simp [cf, sg, MonoidAlgebra.coeffLinearEquiv, Finsupp.single_apply]

theorem cf_sg_mul (g h : Tet) (e : HG k) : cf k g (sg k h * e) = cf k (h⁻¹ * g) e := by
  simp [cf, sg, MonoidAlgebra.coeffLinearEquiv, MonoidAlgebra.single_mul_apply]

theorem slice_rho (g : Tet) (v : Vc k) : slice (cf k g) (rho k v) = Pg k g v := by
  simp only [LinearMap.comp_apply, rho_apply, map_sum, slice, LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe, TensorProduct.rid_tmul, cf_sg, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem slice_range {M A : Type} [AddCommGroup M] [Module k M] [AddCommGroup A] [Module k A]
    (f : A →ₗ[k] k) (U : Submodule k M) (z : M ⊗[k] A)
    (hz : z ∈ LinearMap.range (U.subtype.rTensor A)) : slice f z ∈ U := by
  obtain ⟨y, rfl⟩ := hz
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul u a =>
    simp only [slice, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe, TensorProduct.rid_tmul]
    exact U.smul_mem _ u.2
  | add x y hx hy => rw [map_add, map_add]; exact U.add_mem hx hy

def coordLab : Fin 4 → Tet := ![lab 0, lab 1, lab 2, lab 3]

theorem Xt_coord : ∀ i j : Fin 4, Xt (coordLab i) j = if i = j then 2 else 0 := by decide
theorem Xt_four : ∀ j : Fin 4, Xt (lab 4) j = 1 := by decide

theorem Pg_coord [CharZero k] (i : Fin 4) (v : Vc k) :
    Pg k (coordLab i) v = (3⁻¹ * v i) • Pi.single i (1 : k) := by
  funext j
  simp only [Pg_apply, fn_apply, Xt_coord, xk, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  push_cast
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_ite, mul_zero,
    @eq_comm _ j i]
  split_ifs
  · field_simp; ring
  · rfl

theorem rho_simple [CharZero k] : IsSimpleCoaction (rho k) := by
  have h3 : (3 : k) ≠ 0 := by norm_num
  have h12 : (12 : k) ≠ 0 := by norm_num
  refine ⟨inferInstance, fun U hU => ?_⟩
  have hP : ∀ g, ∀ v ∈ U, Pg k g v ∈ U := fun g v hv => by
    rw [← slice_rho]; exact slice_range _ _ _ (hU v hv)
  have hs : ∀ i, ∀ v ∈ U, v i ≠ 0 → Pi.single i (1 : k) ∈ U := fun i v hv hi => by
    have := hP (coordLab i) v hv
    rw [Pg_coord] at this
    exact (U.smul_mem_iff (mul_ne_zero (inv_ne_zero h3) hi)).1 this
  by_cases h0 : U = ⊥
  · exact Or.inl h0
  right
  obtain ⟨v, hv, hv0⟩ := U.ne_bot_iff.1 h0
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv0 (funext hc)
  have h1 := hP (lab 4) _ (hs i v hv hi)
  have hall : ∀ j, Pi.single j (1 : k) ∈ U := fun j => by
    refine hs j _ h1 ?_
    rw [Pg_apply, fn_apply]
    simp [xk, Xt_four, Pi.single_apply]
  rw [eq_top_iff]
  intro w _
  have : w = ∑ j, w j • Pi.single j (1 : k) := by
    funext l
    simp [Finset.sum_apply, Pi.single_apply]
  rw [this]
  exact U.sum_mem fun j _ => U.smul_mem _ (hall j)

/-- A simple comodule over a quotient of a group algebra is a line. -/
theorem line_of_simple {Q W : Type} [AddCommGroup Q] [Module k Q] [Coalgebra k Q]
    [AddCommGroup W] [Module k W] (q : HG k →ₗc[k] Q) (hq : Function.Surjective q)
    (σ : W →ₗ[k] W ⊗[k] Q)
    (hc : slice (counit (R := k)) ∘ₗ σ = LinearMap.id)
    (ha : (TensorProduct.assoc k W Q Q).toLinearMap ∘ₗ σ.rTensor Q ∘ₗ σ =
          (comul (R := k) (A := Q)).lTensor W ∘ₗ σ)
    (hs : IsSimpleCoaction σ) : ∃ w : W, w ≠ 0 ∧ ∀ x, x ∈ Submodule.span k {w} := by
  classical
  have hspan : ⊤ ≤ Submodule.span k (Set.range fun g => q (sg k g)) := by
    intro y _
    obtain ⟨x, rfl⟩ := hq y
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ (ha trivial) (hb trivial)
    | single g r =>
      have : (MonoidAlgebra.single g r : HG k) = r • sg k g := by simp [sg]
      rw [this, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  let b := Module.Basis.ofSpan hspan
  have : Module.Finite k Q := ⟨⟨Finset.univ.image fun g => q (sg k g), by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact top_le_iff.1 hspan⟩⟩
  have := FiniteDimensional.fintypeBasisIndex b
  have hb : ∀ i, comul (R := k) (b i) = b i ⊗ₜ[k] b i := by
    intro i
    obtain ⟨g, hg⟩ := Module.Basis.ofSpan_subset hspan ⟨i, rfl⟩
    have hg' : q (sg k g) = b i := hg
    rw [← hg', ← CoalgHomClass.map_comp_comul_apply, comul_sg]
    rfl
  -- coefficient maps
  let co : _ → (W →ₗ[k] W) := fun i => slice (b.coord i) ∘ₗ σ
  -- slicing identity
  have hlin : ∀ i, ∀ z : W ⊗[k] Q,
      slice (M := W ⊗[k] Q) (b.coord i)
        ((TensorProduct.assoc k W Q Q).symm ((comul (R := k) (A := Q)).lTensor W z)) =
      slice (b.coord i) z ⊗ₜ[k] b i := by
    intro i z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, TensorProduct.add_tmul]
    | tmul w y =>
      have hy : y ∈ Submodule.span k (Set.range b) := by rw [b.span_eq]; trivial
      induction hy using Submodule.span_induction with
      | zero => simp
      | add x y _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy, TensorProduct.add_tmul]
      | smul c x _ hx =>
        rw [TensorProduct.tmul_smul, LinearMap.map_smul, LinearEquiv.map_smul, LinearMap.map_smul,
          hx, LinearMap.map_smul, TensorProduct.smul_tmul']
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        simp only [slice, LinearMap.comp_apply, LinearMap.lTensor_tmul, hb,
          TensorProduct.assoc_symm_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
          Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
        split_ifs with h
        · subst h; simp
        · simp
  have hlin2 : ∀ i, ∀ z : W ⊗[k] Q, slice (M := W ⊗[k] Q) (b.coord i) (σ.rTensor Q z) =
      σ (slice (b.coord i) z) := by
    intro i z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul w y =>
      simp only [slice, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
          LinearEquiv.coe_coe, TensorProduct.rid_tmul, map_smul]
  have hσ : ∀ i w, σ (co i w) = co i w ⊗ₜ[k] b i := by
    intro i w
    have h := LinearMap.congr_fun ha w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
    have h' := congrArg (TensorProduct.assoc k W Q Q).symm h
    rw [LinearEquiv.symm_apply_apply] at h'
    have h2 := congrArg (slice (M := W ⊗[k] Q) (b.coord i)) h'
    rw [hlin, hlin2] at h2
    exact h2
  obtain ⟨hnt, hs⟩ := hs
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨i, hi⟩ : ∃ i, co i w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hz : ∀ z : W ⊗[k] Q, (∀ i, slice (b.coord i) z = 0) → z = 0 := by
      intro z hz
      have : z = ∑ i, slice (b.coord i) z ⊗ₜ[k] b i := by
        clear hz
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy =>
          simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, ← hx, ← hy]
        | tmul w y =>
          simp only [slice, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
            TensorProduct.rid_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum,
            Module.Basis.coord_apply, Module.Basis.sum_repr]
      rw [this]
      exact Finset.sum_eq_zero fun i _ => by rw [hz, TensorProduct.zero_tmul]
    have : σ w = 0 := hz _ hcon
    have h := LinearMap.congr_fun hc w
    simp only [LinearMap.comp_apply, this, map_zero, LinearMap.id_apply] at h
    exact hw h.symm
  refine ⟨co i w, hi, fun x => ?_⟩
  have hinv : ∀ v ∈ Submodule.span k {co i w},
      σ v ∈ LinearMap.range ((Submodule.span k {co i w}).subtype.rTensor Q) := by
    intro v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [map_smul, hσ]
    refine Submodule.smul_mem _ _ ⟨⟨co i w, Submodule.mem_span_singleton_self _⟩ ⊗ₜ b i, ?_⟩
    simp
  rcases hs (Submodule.span k {co i w}) hinv with h | h
  · exact absurd (Submodule.span_singleton_eq_bot.1 h) hi
  · rw [h]; trivial

theorem signs [CharZero k] : ∀ s : Tet → k, (∀ g, s g ≠ 0) → ∀ a : Tet → k,
    (∀ h t, s h * a t = (B (h * t) h : k) * s (h * t)) → False := by
  intro s hs a h
  have hr : ∀ (x y z : Fin 12) (c : ℤ), lab x * lab y = lab z → B (lab z) (lab x) = c →
      s (lab x) * a (lab y) = (c : k) * s (lab z) := by
    intro x y z c h1 h2
    have := h (lab x) (lab y)
    rw [h1, h2] at this
    exact this
  have a4 := hr 0 4 4 (2) (by decide) (by decide)
  have a9 := hr 0 9 9 (2) (by decide) (by decide)
  have a10 := hr 0 10 10 (2) (by decide) (by decide)
  have a7 := hr 0 7 7 (2) (by decide) (by decide)
  have e1 := hr 1 4 9 (-2) (by decide) (by decide)
  have e2 := hr 1 9 4 (2) (by decide) (by decide)
  have e3 := hr 2 4 10 (-2) (by decide) (by decide)
  have e4 := hr 2 10 4 (2) (by decide) (by decide)
  have e5 := hr 3 4 7 (-2) (by decide) (by decide)
  have e6 := hr 3 7 4 (2) (by decide) (by decide)
  have e7 := hr 2 9 7 (-2) (by decide) (by decide)
  push_cast at a4 a9 a10 a7 e1 e2 e3 e4 e5 e6 e7
  have h2 : (2 : k) ≠ 0 := by norm_num
  have n0 := hs (lab 0)
  have n4 := hs (lab 4)
  generalize s (lab 0) = s0 at *
  generalize s (lab 1) = s1 at *
  generalize s (lab 2) = s2 at *
  generalize s (lab 3) = s3 at *
  generalize s (lab 4) = s4 at *
  generalize s (lab 7) = s7 at *
  generalize s (lab 9) = s9 at *
  generalize s (lab 10) = s10 at *
  generalize a (lab 4) = b4 at *
  generalize a (lab 7) = b7 at *
  generalize a (lab 9) = b9 at *
  generalize a (lab 10) = b10 at *
  have r1 : s1 * s4 = - s0 * s9 := by
    apply mul_left_cancel₀ h2; linear_combination s0 * e1 - s1 * a4
  have r2 : s1 * s9 = s0 * s4 := by
    apply mul_left_cancel₀ h2; linear_combination s0 * e2 - s1 * a9
  have r3 : s2 * s4 = - s0 * s10 := by
    apply mul_left_cancel₀ h2; linear_combination s0 * e3 - s2 * a4
  have r4 : s2 * s10 = s0 * s4 := by
    apply mul_left_cancel₀ h2; linear_combination s0 * e4 - s2 * a10
  have r5 : s3 * s4 = - s0 * s7 := by
    apply mul_left_cancel₀ h2; linear_combination s0 * e5 - s3 * a4
  have r6 : s3 * s7 = s0 * s4 := by
    apply mul_left_cancel₀ h2; linear_combination s0 * e6 - s3 * a7
  have r7 : s2 * s9 = - s0 * s7 := by
    apply mul_left_cancel₀ h2; linear_combination s0 * e7 - s2 * a9
  have q1 : s1 ^ 2 = - s0 ^ 2 := by
    apply mul_right_cancel₀ n4; linear_combination s1 * r1 - s0 * r2
  have q2 : s2 ^ 2 = - s0 ^ 2 := by
    apply mul_right_cancel₀ n4; linear_combination s2 * r3 - s0 * r4
  have q3 : s3 ^ 2 = - s0 ^ 2 := by
    apply mul_right_cancel₀ n4; linear_combination s3 * r5 - s0 * r6
  have q4 : s1 * s2 = - s0 * s3 := by
    apply mul_right_cancel₀ n4; linear_combination s2 * r1 - s0 * r7 + s0 * r5
  have : 2 * s0 ^ 4 = 0 := by
    linear_combination (s1 * s2 - s0 * s3) * q4 - s2 ^ 2 * q1 + s0 ^ 2 * q2 + s0 ^ 2 * q3
  exact mul_ne_zero h2 (pow_ne_zero 4 n0) this

theorem rho_not [CharZero k] : ¬ ComesFromCotensor (rho k) := by
  rintro ⟨e, A, he0, -, -, -, -, -, Q, iQ1, iQ2, iQ3, q, hq, -, W, iW1, iW2, σ, hc, ha, hs, F,
    hF, -, hFρ⟩
  obtain ⟨w, hw, hspan⟩ := line_of_simple q hq σ hc ha hs
  have hsp : Submodule.span k {w} = ⊤ := eq_top_iff.2 fun x _ => hspan x
  let φ : W ≃ₗ[k] k := ((LinearEquiv.toSpanNonzeroSingleton k W w hw).trans
    ((LinearEquiv.ofEq _ _ hsp).trans Submodule.topEquiv)).symm
  let Φ : W ⊗[k] HG k ≃ₗ[k] HG k := (φ.rTensor (HG k)).trans (TensorProduct.lid k (HG k))
  have hΦ : ∀ x y, Φ (x ⊗ₜ y) = φ x • y := fun x y => by simp [Φ]
  let f : Vc k →ₗ[k] HG k := Φ.toLinearMap ∘ₗ F
  have hf : Function.Injective f := Φ.injective.comp hF
  have key : ∀ g v, f (Pg k g v) = cf k g (f v) • (sg k g * e) := by
    intro g v
    have h := congrArg (fun z => Φ (slice (M := W ⊗[k] HG k) (cf k g) z)) (hFρ v)
    have hl : slice (M := W ⊗[k] HG k) (cf k g) (F.rTensor (HG k) (rho k v)) = F (Pg k g v) := by
      simp only [LinearMap.comp_apply, rho_apply, map_sum, slice, LinearMap.lTensor_tmul,
        LinearMap.rTensor_tmul,
        LinearEquiv.coe_coe, TensorProduct.rid_tmul, cf_sg, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hl] at h
    refine h.trans ?_
    change _ = cf k g (Φ (F v)) • _
    generalize F v = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, add_smul]
    | tmul x y =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb, add_smul]
      | single m r =>
        have : (MonoidAlgebra.single m r : HG k) = r • sg k m := by simp [sg]
        rw [this]
        simp only [TensorProduct.tmul_smul, map_smul, hΦ, LinearMap.lTensor_tmul,
          LinearMap.comp_apply, comul_sg, TensorProduct.map_tmul, LinearMap.id_apply, slice,
          TensorProduct.assoc_symm_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul, cf_sg,
          RightMultiply, LinearMap.flip_apply, LinearMap.mul_apply']
        split_ifs with hm
        · subst hm; simp [smul_smul]
        · simp
  have h12 : (12 : k) ≠ 0 := by norm_num
  -- main relation
  let s : Tet → k := fun g => cf k g (f (xk k g))
  have hPx : ∀ g, Pg k g (xk k g) = (3⁻¹ : k) • xk k g := fun g => by
    rw [Pg_apply, fn_xk, B_self]; congr 1; push_cast; norm_num
  have hx0 : ∀ g, xk k g ≠ 0 := fun g h => by
    have := fn_xk (k := k) g g
    rw [h, B_self, map_zero] at this
    push_cast at this
    norm_num at this
  have hy : ∀ g, f (xk k g) = (3 * s g) • (sg k g * e) := fun g => by
    have := key g (xk k g)
    rw [hPx, map_smul] at this
    rw [mul_smul, ← this, smul_smul]
    norm_num
  have hs0 : ∀ g, s g ≠ 0 := fun g h => by
    have := hy g
    rw [h, mul_zero, zero_smul] at this
    exact hx0 g (hf (this.trans (map_zero f).symm))
  have hE : ∀ g, sg k g * e ≠ 0 := fun g h => by
    have := hy g
    rw [h, smul_zero] at this
    exact hx0 g (hf (this.trans (map_zero f).symm))
  have hA : ∀ g v, cf k g (f v) = 12⁻¹ * fn k g v * (3 * s g) := fun g v => by
    have := key g v
    rw [Pg_apply, map_smul, hy, smul_smul] at this
    exact (smul_left_injective k (hE g) this).symm
  refine signs s hs0 (fun t => 12 * cf k t e) fun h t => ?_
  have h1 := hA (h * t) (xk k h)
  rw [hy, map_smul, cf_sg_mul, inv_mul_cancel_left, fn_xk, smul_eq_mul] at h1
  field_simp at h1
  linear_combination h1

end

end OMA.Aux231012728

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2310_12728.main) := by
  intro h
  exact OMA.Aux231012728.rho_not (k := ℂ)
    (h ℂ _ (MonoidAlgebra ℂ OMA.Aux231012728.Tet) _ _ (Fin 4 → ℂ) _ _ inferInstance
      (OMA.Aux231012728.rho ℂ) OMA.Aux231012728.rho_partial OMA.Aux231012728.rho_simple)
