/-
SPDX-License-Identifier: Apache-2.0
Formal statement by ssepic (upstream commit 041b8867d699e9f00aea8b468b37fbc6d8dd039f).
Proof from @shubhamphal (PR #185956, commit 9c2e330b103e529a566f9ff75c7205c0d934b47f).
Source: https://github.com/lefttosolve2/open-math-agents/blob/9c2e330b103e529a566f9ff75c7205c0d934b47f/proofs/mo-233102.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_233102

namespace Mathoverflow233102

open scoped Matrix
open Filter MeasureTheory Metric Pointwise Topology

/-! ### Public definitions and elementary properties of Kolmogorov widths -/

/-- The `n`-th Kolmogorov width of a bounded linear operator `T : X →L[𝕜] Y` between normed
spaces over `𝕜`. -/
noncomputable def kolmogorovWidth {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (n : ℕ) (T : X →L[𝕜] Y) :
    ℝ :=
  sInf {δ : ℝ | 0 < δ ∧ ∃ L : Submodule 𝕜 Y, Module.rank 𝕜 L ≤ n ∧
    T '' closedBall (0 : X) 1 ⊆ (δ : 𝕜) • closedBall (0 : Y) 1 + (L : Set Y)}

/-- The continuous `𝕜`-linear operator on `ℓ¹_m(𝕜)` induced by a real `m × m` matrix `A`. -/
noncomputable def l1MatrixOp (𝕜 : Type*) [RCLike 𝕜] {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    WithLp 1 (Fin m → 𝕜) →L[𝕜] WithLp 1 (Fin m → 𝕜) :=
  LinearMap.toContinuousLinearMap
    (((WithLp.linearEquiv 1 𝕜 (Fin m → 𝕜)).symm.toLinearMap).comp
      (((A.map (algebraMap ℝ 𝕜)).mulVecLin).comp
        (WithLp.linearEquiv 1 𝕜 (Fin m → 𝕜)).toLinearMap))

private def kwSet {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (n : ℕ) (T : X →L[𝕜] Y) : Set ℝ :=
  {δ : ℝ | 0 < δ ∧ ∃ L : Submodule 𝕜 Y, Module.rank 𝕜 L ≤ n ∧
    T '' closedBall (0 : X) 1 ⊆ (δ : 𝕜) • closedBall (0 : Y) 1 + (L : Set Y)}

private lemma kwSet_bddBelow {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (n : ℕ) (T : X →L[𝕜] Y) :
    BddBelow (kwSet n T) :=
  ⟨0, fun _ h => h.1.le⟩

private lemma kwSet_nonempty {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (n : ℕ) (T : X →L[𝕜] Y) :
    (kwSet n T).Nonempty := by
  refine ⟨‖T‖ + 1, by positivity, ⊥, by simp, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hpos : (0 : ℝ) < ‖T‖ + 1 := by positivity
  have hne : ((‖T‖ + 1 : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hpos.ne'
  refine ⟨((‖T‖ + 1 : ℝ) : 𝕜) • ((((‖T‖ + 1 : ℝ) : 𝕜)⁻¹) • T x), ?_, 0, by simp, ?_⟩
  · refine ⟨(((‖T‖ + 1 : ℝ) : 𝕜)⁻¹) • T x, ?_, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos]
    have hTx : ‖T x‖ ≤ ‖T‖ := by
      have hx' : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
      exact (T.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg T) hx')
    rw [inv_mul_le_iff₀ hpos]
    linarith
  · change ((‖T‖ + 1 : ℝ) : 𝕜) • (((‖T‖ + 1 : ℝ) : 𝕜)⁻¹ • T x) + 0 = T x
    rw [add_zero, smul_inv_smul₀ hne]

private lemma kolmogorovWidth_le_of_mem {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {n : ℕ} {T : X →L[𝕜] Y}
    {δ : ℝ} (hδ : δ ∈ kwSet n T) :
    kolmogorovWidth n T ≤ δ :=
  csInf_le (kwSet_bddBelow n T) hδ

private lemma le_kolmogorovWidth_of_forall {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {n : ℕ} {T : X →L[𝕜] Y}
    {c : ℝ} (hc : ∀ δ ∈ kwSet n T, c ≤ δ) :
    c ≤ kolmogorovWidth n T :=
  le_csInf (kwSet_nonempty n T) hc

private lemma kolmogorovWidth_anti {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {m n : ℕ} (hmn : m ≤ n)
    (T : X →L[𝕜] Y) :
    kolmogorovWidth n T ≤ kolmogorovWidth m T := by
  refine le_kolmogorovWidth_of_forall fun δ ⟨hδ, L, hL, hsub⟩ => ?_
  exact kolmogorovWidth_le_of_mem ⟨hδ, L, hL.trans (Nat.cast_le.mpr hmn), hsub⟩

private lemma kolmogorovWidth_smul_pos {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (n : ℕ) (T : X →L[ℝ] Y)
    {α : ℝ} (hα : 0 < α) :
    kolmogorovWidth n (α • T) = α * kolmogorovWidth n T := by
  apply le_antisymm
  · rw [← div_le_iff₀' hα]
    refine le_kolmogorovWidth_of_forall fun δ ⟨hδ, L, hL, hsub⟩ => ?_
    rw [div_le_iff₀' hα]
    refine kolmogorovWidth_le_of_mem ⟨mul_pos hα hδ, L, hL, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, l, hl, hEq⟩ := hsub ⟨x, hx, rfl⟩
    have hEq' : δ • y + l = T x := hEq
    refine ⟨(α * δ) • y, ⟨y, hy, rfl⟩, α • l, L.smul_mem _ hl, ?_⟩
    change (α * δ) • y + α • l = α • T x
    rw [← hEq', smul_add, smul_smul]
  · refine le_kolmogorovWidth_of_forall fun δ ⟨hδ, L, hL, hsub⟩ => ?_
    have hle : kolmogorovWidth n T ≤ δ / α := by
      refine kolmogorovWidth_le_of_mem ⟨div_pos hδ hα, L, hL, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨_, ⟨y, hy, rfl⟩, l, hl, hEq⟩ := hsub ⟨x, hx, rfl⟩
      have hEq' : δ • y + l = α • T x := hEq
      refine ⟨(δ / α) • y, ⟨y, hy, rfl⟩, α⁻¹ • l, L.smul_mem _ hl, ?_⟩
      change (δ / α) • y + α⁻¹ • l = T x
      have h2 : T x = α⁻¹ • (α • T x) := (inv_smul_smul₀ hα.ne' (T x)).symm
      rw [h2, ← hEq', smul_add, smul_smul, div_eq_inv_mul]
    exact (mul_le_mul_of_nonneg_left hle hα.le).trans_eq (mul_div_cancel₀ δ hα.ne')

private lemma kolmogorovWidth_comp_contraction {X₁ X₂ Y₁ Y₂ : Type}
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    (n : ℕ) (T : X₂ →L[ℝ] Y₁) (A : X₁ →L[ℝ] X₂) (B : Y₁ →L[ℝ] Y₂)
    (hA : ∀ x, ‖A x‖ ≤ ‖x‖) (hB : ∀ y, ‖B y‖ ≤ ‖y‖) :
    kolmogorovWidth n (B.comp (T.comp A)) ≤ kolmogorovWidth n T := by
  refine le_kolmogorovWidth_of_forall fun δ ⟨hδ, L, hL, hsub⟩ => ?_
  refine kolmogorovWidth_le_of_mem ⟨hδ, L.map B.toLinearMap,
    (rank_map_le B.toLinearMap L).trans hL, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hAx : A x ∈ closedBall (0 : X₂) 1 := by
    rw [mem_closedBall_zero_iff] at hx ⊢
    exact (hA x).trans hx
  obtain ⟨_, ⟨y, hy, rfl⟩, l, hl, hEq⟩ := hsub ⟨A x, hAx, rfl⟩
  have hEq' : δ • y + l = T (A x) := hEq
  have hBy : B y ∈ closedBall (0 : Y₂) 1 := by
    rw [mem_closedBall_zero_iff] at hy ⊢
    exact (hB y).trans hy
  refine ⟨δ • B y, ⟨B y, hBy, rfl⟩, B l, ⟨l, hl, rfl⟩, ?_⟩
  change δ • B y + B l = B (T (A x))
  rw [← hEq', map_add, map_smul]

/-! ### Cartesian-square collapse, complexification collapse, and `ℓ¹` matrix bounds -/

private lemma l1MatrixOp_apply (𝕜 : Type*) [RCLike 𝕜] {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (x : WithLp 1 (Fin m → 𝕜)) (i : Fin m) :
    l1MatrixOp 𝕜 A x i = ∑ j : Fin m, (algebraMap ℝ 𝕜 (A i j)) * x j := by
  simp [l1MatrixOp, Matrix.mulVec, dotProduct]

private lemma l1MatrixOp_sq_eq_neg_id (𝕜 : Type*) [RCLike 𝕜] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A * A = -1) :
    (l1MatrixOp 𝕜 A).comp (l1MatrixOp 𝕜 A) =
      -ContinuousLinearMap.id 𝕜 (WithLp 1 (Fin m → 𝕜)) := by
  ext x i
  have hAm : A.map (algebraMap ℝ 𝕜) * A.map (algebraMap ℝ 𝕜) = -1 := by
    rw [← Matrix.map_mul, hA]
    ext a b
    simp [Matrix.one_apply]
  have h1 : ((l1MatrixOp 𝕜 A).comp (l1MatrixOp 𝕜 A) x) i =
      ((A.map (algebraMap ℝ 𝕜)).mulVec ((A.map (algebraMap ℝ 𝕜)).mulVec x.ofLp)) i := rfl
  rw [h1, Matrix.mulVec_mulVec, hAm, Matrix.neg_mulVec, Matrix.one_mulVec]
  rfl

private lemma l1MatrixOp_opNorm_le {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hcol : ∀ j : Fin m, ∑ i : Fin m, |A i j| ≤ C) :
    ‖l1MatrixOp ℝ A‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
  calc
    ∑ i : Fin m, ‖l1MatrixOp ℝ A x i‖
        = ∑ i : Fin m, |∑ j : Fin m, A i j * x j| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Real.norm_eq_abs, l1MatrixOp_apply]
          simp
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, |A i j| * |x j| := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ => (abs_mul _ _).le)
    _ = ∑ j : Fin m, (∑ i : Fin m, |A i j|) * |x j| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ j : Fin m, C * |x j| :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (abs_nonneg _)
    _ = C * ∑ j : Fin m, ‖x j‖ := by
          rw [← Finset.mul_sum]
          simp [Real.norm_eq_abs]

private lemma l1MatrixOp_orth_opNorm_le {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : Aᵀ * A = 1) :
    ‖l1MatrixOp ℝ A‖ ≤ Real.sqrt (m : ℝ) := by
  refine l1MatrixOp_opNorm_le (Real.sqrt_nonneg _) fun j => ?_
  have hsq : (∑ i : Fin m, |A i j|) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, (A i j) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun _ => (1 : ℝ)) (fun i => |A i j|)
    simpa [sq_abs] using h
  have hcol : ∑ i : Fin m, (A i j) ^ 2 = 1 := by
    have h := congr_fun (congr_fun hA j) j
    simpa [Matrix.mul_apply, sq] using h
  rw [hcol, mul_one] at hsq
  exact Real.le_sqrt_of_sq_le hsq

private lemma kolmogorovWidth_prodMap_le_one {n : ℕ}
    {T : WithLp 1 (Fin (2 * n) → ℝ) →L[ℝ] WithLp 1 (Fin (2 * n) → ℝ)}
    (hT : T.comp T = -ContinuousLinearMap.id ℝ (WithLp 1 (Fin (2 * n) → ℝ))) :
    kolmogorovWidth (2 * n) (T.prodMap T) ≤ 1 := by
  let X := WithLp 1 (Fin (2 * n) → ℝ)
  let graphMap : X →ₗ[ℝ] X × X := LinearMap.prod LinearMap.id T.toLinearMap
  let W : Submodule ℝ (X × X) := LinearMap.range graphMap
  have hrankX : Module.rank ℝ X = (2 * n : ℕ) := by
    rw [← Module.finrank_eq_rank, LinearEquiv.finrank_eq (WithLp.linearEquiv 1 ℝ (Fin (2 * n) → ℝ)),
      Module.finrank_fin_fun]
  have hrank : Module.rank ℝ W ≤ (2 * n : ℕ) :=
    (rank_range_le graphMap).trans_eq hrankX
  refine kolmogorovWidth_le_of_mem ⟨one_pos, W, hrank, ?_⟩
  rintro _ ⟨⟨x₁, x₂⟩, hx, rfl⟩
  rw [mem_closedBall_zero_iff, Prod.norm_def, sup_le_iff] at hx
  have hT2 : ∀ x : X, T (T x) = -x := fun x =>
    DFunLike.congr_fun hT x
  let v : X := T x₁ + x₂
  refine ⟨((1 : ℝ) : ℝ) • (-x₂, x₁), ⟨(-x₂, x₁), ?_, rfl⟩, (v, T v), ⟨v, rfl⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, Prod.norm_def, norm_neg, sup_le_iff]
    exact ⟨hx.2, hx.1⟩
  · apply Prod.ext
    · change (1 : ℝ) • (-x₂) + (T x₁ + x₂) = T x₁
      simp
    · change (1 : ℝ) • x₁ + T (T x₁ + x₂) = T x₂
      rw [map_add, hT2]
      simp

private lemma kolmogorovWidth_complexification_le_one {n : ℕ}
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hA : A * A = -1) :
    kolmogorovWidth n (l1MatrixOp ℂ A) ≤ 1 := by
  let X := WithLp 1 (Fin (2 * n) → ℂ)
  let T : X →L[ℂ] X := l1MatrixOp ℂ A
  have hT2 : ∀ x : X, T (T x) = -x := fun x =>
    DFunLike.congr_fun (l1MatrixOp_sq_eq_neg_id ℂ hA) x
  let Lpos : Submodule ℂ X := LinearMap.ker (T.toLinearMap - Complex.I • LinearMap.id)
  let Lneg : Submodule ℂ X := LinearMap.ker (T.toLinearMap + Complex.I • LinearMap.id)
  let conjFun : X → X := fun x => WithLp.toLp 1 (fun i => starRingEnd ℂ (x i))
  have hconj_inv : ∀ x : X, conjFun (conjFun x) = x := fun x => by
    ext i; simp [conjFun]
  have hconj_add : ∀ x y : X, conjFun (x + y) = conjFun x + conjFun y := fun x y => by
    ext i; change starRingEnd ℂ (x i + y i) = starRingEnd ℂ (x i) + starRingEnd ℂ (y i); simp
  have hconj_smul : ∀ (c : ℂ) (x : X), conjFun (c • x) = (starRingEnd ℂ c) • conjFun x :=
    fun c x => by
      ext i; change starRingEnd ℂ (c * x i) = starRingEnd ℂ c * starRingEnd ℂ (x i); simp
  have hconjT : ∀ x : X, T (conjFun x) = conjFun (T x) := fun x => by
    ext i
    have h1 := l1MatrixOp_apply ℂ A (conjFun x) i
    have h2 := l1MatrixOp_apply ℂ A x i
    change (l1MatrixOp ℂ A (conjFun x)) i = starRingEnd ℂ ((l1MatrixOp ℂ A x) i)
    rw [h1, h2, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [conjFun]
  have hmemPos : ∀ x : X, x ∈ Lpos ↔ T x = Complex.I • x := fun x => by
    simp [Lpos, sub_eq_zero]
  have hmemNeg : ∀ x : X, x ∈ Lneg ↔ T x = (-Complex.I) • x := fun x => by
    simp [Lneg, add_eq_zero_iff_eq_neg]
  have hconjPos : ∀ x : X, x ∈ Lpos → conjFun x ∈ Lneg := fun x hx => by
    rw [hmemPos] at hx
    rw [hmemNeg, hconjT, hx, hconj_smul]
    simp
  have hconjNeg : ∀ x : X, x ∈ Lneg → conjFun x ∈ Lpos := fun x hx => by
    rw [hmemNeg] at hx
    rw [hmemPos, hconjT, hx, hconj_smul]
    simp
  have hfinEq : Module.finrank ℂ Lpos = Module.finrank ℂ Lneg := by
    have hle1 : Module.finrank ℂ Lpos ≤ Module.finrank ℂ Lneg := by
      let b := Module.finBasis ℂ Lpos
      let v : Fin (Module.finrank ℂ Lpos) → Lneg :=
        fun i => ⟨conjFun (b i).1, hconjPos (b i).1 (b i).2⟩
      have hli : LinearIndependent ℂ v := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hval : ∑ i, g i • conjFun (b i).1 = 0 := by
          have := congr_arg Subtype.val hg
          simpa [v] using this
        have hval2 : ∑ i, (starRingEnd ℂ (g i)) • (b i).1 = 0 := by
          have := congr_arg conjFun hval
          have hsum : ∀ s : Finset (Fin (Module.finrank ℂ Lpos)),
              conjFun (∑ i ∈ s, g i • conjFun (b i).1) =
                ∑ i ∈ s, (starRingEnd ℂ (g i)) • (b i).1 := fun s => by
            induction s using Finset.induction_on with
            | empty => ext k; simp [conjFun]
            | @insert a s ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha, hconj_add, ih,
                  hconj_smul, hconj_inv]
          rw [hsum] at this
          simpa [show conjFun 0 = 0 by ext k; simp [conjFun]] using this
        have hsub : ∑ i, (starRingEnd ℂ (g i)) • b i = 0 :=
          Subtype.ext (by simpa using hval2)
        intro i
        have hi := Fintype.linearIndependent_iff.mp b.linearIndependent _ hsub i
        simpa using congr_arg (starRingEnd ℂ) hi
      exact hli.fintype_card_le_finrank.trans_eq' (Fintype.card_fin _)
    have hle2 : Module.finrank ℂ Lneg ≤ Module.finrank ℂ Lpos := by
      let b := Module.finBasis ℂ Lneg
      let v : Fin (Module.finrank ℂ Lneg) → Lpos :=
        fun i => ⟨conjFun (b i).1, hconjNeg (b i).1 (b i).2⟩
      have hli : LinearIndependent ℂ v := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hval : ∑ i, g i • conjFun (b i).1 = 0 := by
          have := congr_arg Subtype.val hg
          simpa [v] using this
        have hval2 : ∑ i, (starRingEnd ℂ (g i)) • (b i).1 = 0 := by
          have := congr_arg conjFun hval
          have hsum : ∀ s : Finset (Fin (Module.finrank ℂ Lneg)),
              conjFun (∑ i ∈ s, g i • conjFun (b i).1) =
                ∑ i ∈ s, (starRingEnd ℂ (g i)) • (b i).1 := fun s => by
            induction s using Finset.induction_on with
            | empty => ext k; simp [conjFun]
            | @insert a s ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha, hconj_add, ih,
                  hconj_smul, hconj_inv]
          rw [hsum] at this
          simpa [show conjFun 0 = 0 by ext k; simp [conjFun]] using this
        have hsub : ∑ i, (starRingEnd ℂ (g i)) • b i = 0 :=
          Subtype.ext (by simpa using hval2)
        intro i
        have hi := Fintype.linearIndependent_iff.mp b.linearIndependent _ hsub i
        simpa using congr_arg (starRingEnd ℂ) hi
      exact hli.fintype_card_le_finrank.trans_eq' (Fintype.card_fin _)
    exact le_antisymm hle1 hle2
  have hdisj : Lpos ⊓ Lneg = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hp : T x = Complex.I • x := (hmemPos x).mp hx.1
    have hn : T x = (-Complex.I) • x := (hmemNeg x).mp hx.2
    have h2 : ((2 : ℂ) * Complex.I) • x = 0 := by
      have hsub : Complex.I • x - (-Complex.I) • x = 0 := by rw [← hp, ← hn, sub_self]
      rw [neg_smul, sub_neg_eq_add, ← add_smul, ← two_mul] at hsub
      exact hsub
    have hne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    exact (smul_eq_zero.mp h2).resolve_left hne
  have hfinX : Module.finrank ℂ X = 2 * n := by
    rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 1 ℂ (Fin (2 * n) → ℂ)), Module.finrank_fin_fun]
  have hsum : Module.finrank ℂ Lpos + Module.finrank ℂ Lneg ≤ 2 * n := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq Lpos Lneg
    rw [hdisj, finrank_bot, add_zero] at h1
    have h2 : Module.finrank ℂ ↥(Lpos ⊔ Lneg) ≤ Module.finrank ℂ X :=
      Submodule.finrank_le (Lpos ⊔ Lneg)
    omega
  have hfinLe : Module.finrank ℂ Lpos ≤ n := by omega
  have hrank : Module.rank ℂ Lpos ≤ (n : ℕ) := by
    rw [← Module.finrank_eq_rank]
    exact Nat.cast_le.mpr hfinLe
  refine kolmogorovWidth_le_of_mem ⟨one_pos, Lpos, hrank, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closedBall_zero_iff] at hx
  let y : X := (-Complex.I) • x
  let l : X := T x + Complex.I • x
  have hy : y ∈ closedBall (0 : X) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact hx
  have hl : l ∈ Lpos := by
    rw [hmemPos]
    simp only [l, map_add, map_smul, hT2, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
    abel
  refine ⟨((1 : ℝ) : ℂ) • y, ⟨y, hy, rfl⟩, l, hl, ?_⟩
  change ((1 : ℝ) : ℂ) • y + l = T x
  simp only [Complex.ofReal_one, one_smul, y, l, neg_smul]
  abel

/-! ### Frobenius inner product, spectral weighting, and Ky Fan lower bound -/

private def frobInner {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, A i j * B i j

private def frobNormSq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  frobInner A A

private noncomputable def frobNorm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  Real.sqrt (frobNormSq A)

private lemma frobInner_eq_trace {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    frobInner A B = (Aᵀ * B).trace := by
  rw [frobInner, Finset.sum_comm]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]

private lemma continuous_frobInner {α : Type*} [TopologicalSpace α] {m : ℕ}
    {f g : α → Matrix (Fin m) (Fin m) ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => frobInner (f x) (g x)) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (((continuous_apply j).comp ((continuous_apply i).comp hf)).mul
      ((continuous_apply j).comp ((continuous_apply i).comp hg)))

private lemma frobInner_comm {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    frobInner A B = frobInner B A := by
  simp only [frobInner, mul_comm]

private lemma frobInner_add_left {m : ℕ} (A B C : Matrix (Fin m) (Fin m) ℝ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  simp [frobInner, add_mul, Finset.sum_add_distrib]

private lemma frobInner_add_right {m : ℕ} (A B C : Matrix (Fin m) (Fin m) ℝ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  simp [frobInner, mul_add, Finset.sum_add_distrib]

private lemma frobInner_sub_left {m : ℕ} (A B C : Matrix (Fin m) (Fin m) ℝ) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  simp [frobInner, sub_mul, Finset.sum_sub_distrib]

private lemma frobInner_smul_left {m : ℕ} (c : ℝ) (A B : Matrix (Fin m) (Fin m) ℝ) :
    frobInner (c • A) B = c * frobInner A B := by
  simp [frobInner, mul_assoc, Finset.mul_sum]

private lemma frobInner_smul_right {m : ℕ} (c : ℝ) (A B : Matrix (Fin m) (Fin m) ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  rw [frobInner_comm, frobInner_smul_left, frobInner_comm]

private lemma frobInner_neg_left {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    frobInner (-A) B = -frobInner A B := by
  simp [frobInner]

private lemma frobInner_transpose {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    frobInner Aᵀ Bᵀ = frobInner A B := by
  unfold frobInner
  rw [Finset.sum_comm]
  rfl

private lemma frobInner_mul_left {m : ℕ} (U A B : Matrix (Fin m) (Fin m) ℝ) :
    frobInner (U * A) B = frobInner A (Uᵀ * B) := by
  rw [frobInner_eq_trace, frobInner_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc]

private lemma frobInner_mul_right {m : ℕ} (A B U : Matrix (Fin m) (Fin m) ℝ) :
    frobInner (A * U) B = frobInner A (B * Uᵀ) := by
  rw [frobInner_eq_trace, frobInner_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc,
    Matrix.trace_mul_comm Uᵀ, ← Matrix.mul_assoc]

private lemma frobNormSq_eq_sum {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    frobNormSq A = ∑ i : Fin m, ∑ j : Fin m, (A i j) ^ 2 := by
  simp [frobNormSq, frobInner, sq]

private lemma frobNormSq_eq_trace {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    frobNormSq A = (Aᵀ * A).trace :=
  frobInner_eq_trace A A

private lemma frobNormSq_nonneg {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    0 ≤ frobNormSq A := by
  rw [frobNormSq_eq_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma frobNorm_nonneg {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

private lemma sq_frobNorm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    frobNorm A ^ 2 = frobNormSq A :=
  Real.sq_sqrt (frobNormSq_nonneg A)

private lemma frobNormSq_transpose {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    frobNormSq Aᵀ = frobNormSq A :=
  frobInner_transpose A A

private lemma frobNorm_transpose {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    frobNorm Aᵀ = frobNorm A := by
  simp [frobNorm, frobNormSq_transpose]

private lemma frobNorm_neg {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    frobNorm (-A) = frobNorm A := by
  simp [frobNorm, frobNormSq_eq_sum]

private lemma frobNorm_sub_comm {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    frobNorm (A - B) = frobNorm (B - A) := by
  rw [← neg_sub, frobNorm_neg]

private lemma frobNorm_smul {m : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  have h : frobNormSq (c • A) = c ^ 2 * frobNormSq A := by
    simp [frobNormSq_eq_sum, mul_pow, Finset.mul_sum]
  rw [frobNorm, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  rfl

private lemma frobNormSq_orth_mul {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ} (hU : Uᵀ * U = 1)
    (A : Matrix (Fin m) (Fin m) ℝ) :
    frobNormSq (U * A) = frobNormSq A := by
  rw [frobNormSq_eq_trace, frobNormSq_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᵀ U A, hU, one_mul]

private lemma frobNormSq_mul_orth {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {U : Matrix (Fin m) (Fin m) ℝ} (hU : U * Uᵀ = 1) :
    frobNormSq (A * U) = frobNormSq A := by
  rw [← frobNormSq_transpose, Matrix.transpose_mul, frobNormSq_orth_mul, frobNormSq_transpose]
  simpa using hU

private lemma frobNorm_orth_mul {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ} (hU : Uᵀ * U = 1)
    (A : Matrix (Fin m) (Fin m) ℝ) :
    frobNorm (U * A) = frobNorm A := by
  simp [frobNorm, frobNormSq_orth_mul hU]

private lemma frobNorm_mul_orth {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {U : Matrix (Fin m) (Fin m) ℝ} (hU : U * Uᵀ = 1) :
    frobNorm (A * U) = frobNorm A := by
  simp [frobNorm, frobNormSq_mul_orth A hU]

private lemma sq_frobInner_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    frobInner A B ^ 2 ≤ frobNormSq A * frobNormSq B := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin m))
    (fun p => A p.1 p.2) (fun p => B p.1 p.2)
  simpa [frobInner, frobNormSq_eq_sum, Fintype.sum_prod_type] using h

private lemma abs_frobInner_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    |frobInner A B| ≤ frobNorm A * frobNorm B := by
  rw [← Real.sqrt_sq_eq_abs, frobNorm, frobNorm, ← Real.sqrt_mul (frobNormSq_nonneg A)]
  exact Real.sqrt_le_sqrt (sq_frobInner_le A B)

private lemma frobInner_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    frobInner A B ≤ frobNorm A * frobNorm B :=
  (le_abs_self _).trans (abs_frobInner_le A B)

private lemma frobNorm_add_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B), ?_⟩
  have h1 : frobNormSq (A + B) = frobNormSq A + 2 * frobInner A B + frobNormSq B := by
    simp only [frobNormSq, frobInner_add_left, frobInner_add_right, frobInner_comm B A]
    ring
  have h2 := frobInner_le A B
  rw [h1]
  nlinarith [sq_frobNorm A, sq_frobNorm B]

private lemma frobNorm_sub_le {m : ℕ} (A B C : Matrix (Fin m) (Fin m) ℝ) :
    frobNorm (A - C) ≤ frobNorm (A - B) + frobNorm (B - C) := by
  have h : A - C = (A - B) + (B - C) := by abel
  rw [h]
  exact frobNorm_add_le _ _

private lemma abs_frobNorm_sub_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    |frobNorm A - frobNorm B| ≤ frobNorm (A - B) := by
  rw [abs_sub_le_iff]
  constructor
  · have h := frobNorm_add_le (A - B) B
    rw [sub_add_cancel] at h
    linarith
  · have h := frobNorm_add_le (B - A) A
    rw [sub_add_cancel, frobNorm_sub_comm] at h
    linarith

private lemma frobNorm_eq_zero_iff {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} :
    frobNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hsq : frobNormSq A = 0 := by
      have := congr_arg (· ^ 2) h
      simpa [sq_frobNorm] using this
    rw [frobNormSq_eq_sum] at hsq
    have hsq' := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j))).mp hsq
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (A i j)).mp
      (hsq' i (Finset.mem_univ i))
    exact sq_eq_zero_iff.mp (hi j (Finset.mem_univ j))
  · rintro rfl
    simp [frobNorm, frobNormSq_eq_sum]

private lemma frobNorm_finset_sum_le {ι : Type*} {m : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin m) (Fin m) ℝ) :
    frobNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, frobNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobNorm, frobNormSq_eq_sum]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (frobNorm_add_le _ _).trans (add_le_add_right ih _)

private lemma frobNormSq_eq_sum_col {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    frobNormSq A = ∑ j : Fin m, dotProduct (fun i => A i j) (fun i => A i j) := by
  rw [frobNormSq_eq_sum, Finset.sum_comm]
  simp [dotProduct, sq]

private lemma frobNormSq_mul_contraction_left {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : ∀ x : Fin m → ℝ, dotProduct (P *ᵥ x) (P *ᵥ x) ≤ dotProduct x x)
    (A : Matrix (Fin m) (Fin m) ℝ) :
    frobNormSq (P * A) ≤ frobNormSq A := by
  rw [frobNormSq_eq_sum_col, frobNormSq_eq_sum_col]
  refine Finset.sum_le_sum fun j _ => ?_
  have hcol : (fun i => (P * A) i j) = P *ᵥ (fun i => A i j) := by
    ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol]
  exact hP _

private lemma frobNormSq_mul_contraction_right {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : ∀ x : Fin m → ℝ, dotProduct (Wᵀ *ᵥ x) (Wᵀ *ᵥ x) ≤ dotProduct x x) :
    frobNormSq (A * W) ≤ frobNormSq A := by
  rw [← frobNormSq_transpose, Matrix.transpose_mul, ← frobNormSq_transpose A]
  exact frobNormSq_mul_contraction_left hW Aᵀ

private lemma dotProduct_mulVec_left {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m → ℝ) :
    dotProduct (A *ᵥ x) y = dotProduct x (Aᵀ *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

private lemma orthProj_contraction {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hPsym : Pᵀ = P) (hPid : P * P = P) (x : Fin m → ℝ) :
    dotProduct (P *ᵥ x) (P *ᵥ x) ≤ dotProduct x x := by
  have hdecomp : dotProduct (P *ᵥ x) (P *ᵥ x) + dotProduct ((1 - P) *ᵥ x) ((1 - P) *ᵥ x) =
      dotProduct x x := by
    have h1 : dotProduct (P *ᵥ x) (P *ᵥ x) = dotProduct x (P *ᵥ x) := by
      rw [dotProduct_mulVec_left, hPsym, Matrix.mulVec_mulVec, hPid]
    have h1P : (1 - P)ᵀ = 1 - P := by rw [Matrix.transpose_sub, Matrix.transpose_one, hPsym]
    have h1Pid : (1 - P) * (1 - P) = 1 - P := by
      rw [sub_mul, one_mul, mul_sub, mul_one, hPid, sub_self, sub_zero]
    have h2 : dotProduct ((1 - P) *ᵥ x) ((1 - P) *ᵥ x) = dotProduct x ((1 - P) *ᵥ x) := by
      rw [dotProduct_mulVec_left, h1P, Matrix.mulVec_mulVec, h1Pid]
    rw [h1, h2, ← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
  have hnn : 0 ≤ dotProduct ((1 - P) *ᵥ x) ((1 - P) *ᵥ x) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  linarith

private lemma transpose_contraction {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ}
    (hK : ∀ x : Fin m → ℝ, dotProduct (K *ᵥ x) (K *ᵥ x) ≤ dotProduct x x)
    (y : Fin m → ℝ) :
    dotProduct (Kᵀ *ᵥ y) (Kᵀ *ᵥ y) ≤ dotProduct y y := by
  let z := Kᵀ *ᵥ y
  have h1 : dotProduct z z = dotProduct y (K *ᵥ z) := by
    change dotProduct (Kᵀ *ᵥ y) z = dotProduct y (K *ᵥ z)
    rw [dotProduct_mulVec_left, Matrix.transpose_transpose]
  have hcs : dotProduct y (K *ᵥ z) ^ 2 ≤ dotProduct y y * dotProduct (K *ᵥ z) (K *ᵥ z) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) y (K *ᵥ z)
    simpa only [dotProduct, sq] using h
  have hKz : dotProduct (K *ᵥ z) (K *ᵥ z) ≤ dotProduct z z := hK z
  have hzz : 0 ≤ dotProduct z z := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hyy : 0 ≤ dotProduct y y := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  by_cases hz : dotProduct z z = 0
  · linarith
  · have hpos : 0 < dotProduct z z := lt_of_le_of_ne hzz (Ne.symm hz)
    have hsq : dotProduct z z ^ 2 ≤ dotProduct y y * dotProduct z z :=
      (congr_arg (· ^ 2) h1).trans_le (hcs.trans (mul_le_mul_of_nonneg_left hKz hyy))
    nlinarith

private lemma hermitian_spectral_real {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.IsHermitian) :
    let Q : Matrix (Fin m) (Fin m) ℝ := (hS.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
    Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ S = Q * Matrix.diagonal hS.eigenvalues * Qᵀ := by
  intro Q
  have h1 : Qᵀ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hS.eigenvectorUnitary.2)
  have h2 : Q * Qᵀ = 1 := mul_eq_one_comm.mp h1
  have h3 : S = Q * Matrix.diagonal hS.eigenvalues * Qᵀ := by
    have hs := hS.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Function.comp_def] using hs
  exact ⟨h1, h2, h3⟩

/-- Spectral inverse square root `W = (I + J₀ᵀ J₀)^{-1/2}` with all required properties. -/
private lemma exists_invSqrt_one_add_gram {m : ℕ} (J₀ : Matrix (Fin m) (Fin m) ℝ) :
    ∃ W : Matrix (Fin m) (Fin m) ℝ,
      Wᵀ = W ∧
      W * (1 + J₀ᵀ * J₀) * W = 1 ∧
      (∀ x : Fin m → ℝ, dotProduct (W *ᵥ x) (W *ᵥ x) ≤ dotProduct x x) ∧
      (∀ x : Fin m → ℝ, dotProduct ((J₀ * W) *ᵥ x) ((J₀ * W) *ᵥ x) ≤ dotProduct x x) := by
  let S : Matrix (Fin m) (Fin m) ℝ := 1 + J₀ᵀ * J₀
  have hS : S.IsHermitian := by
    change Sᵀ = S
    simp [S, Matrix.transpose_add, Matrix.transpose_mul]
  let Q : Matrix (Fin m) (Fin m) ℝ := (hS.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  obtain ⟨hQtQ, hQQt, hspec⟩ := hermitian_spectral_real hS
  have hlam : ∀ i : Fin m, 1 ≤ hS.eigenvalues i := fun i => by
    let v : Fin m → ℝ := ⇑(hS.eigenvectorBasis i)
    have hv1 : dotProduct v v = 1 := by
      have h := hS.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq] at h
      have hsq := congr_arg (· ^ 2) h
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at hsq
      simpa [v, dotProduct, sq] using hsq
    have hSv : dotProduct v (S *ᵥ v) = hS.eigenvalues i := by
      rw [hS.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    have hge : dotProduct v v ≤ dotProduct v (S *ᵥ v) := by
      simp only [S, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec]
      have hJ : dotProduct v (J₀ᵀ *ᵥ (J₀ *ᵥ v)) = dotProduct (J₀ *ᵥ v) (J₀ *ᵥ v) :=
        (dotProduct_mulVec_left J₀ v (J₀ *ᵥ v)).symm
      rw [hJ]
      have hnn : 0 ≤ dotProduct (J₀ *ᵥ v) (J₀ *ᵥ v) :=
        Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      linarith
    linarith
  let d : Fin m → ℝ := fun i => (Real.sqrt (hS.eigenvalues i))⁻¹
  let W : Matrix (Fin m) (Fin m) ℝ := Q * Matrix.diagonal d * Qᵀ
  have hWsym : Wᵀ = W := by
    simp [W, Matrix.transpose_mul, Matrix.mul_assoc]
  have hWSW : W * S * W = 1 := by
    have hd : Matrix.diagonal d * Matrix.diagonal hS.eigenvalues * Matrix.diagonal d = 1 := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      ext i
      have hi : 0 < hS.eigenvalues i := lt_of_lt_of_le one_pos (hlam i)
      have hs : Real.sqrt (hS.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hi).ne'
      have hsq : Real.sqrt (hS.eigenvalues i) ^ 2 = hS.eigenvalues i := Real.sq_sqrt hi.le
      simp only [d]
      field_simp
      linarith
    calc
      W * S * W = Q * (Matrix.diagonal d * ((Qᵀ * Q) * (Matrix.diagonal hS.eigenvalues *
          ((Qᵀ * Q) * Matrix.diagonal d)))) * Qᵀ := by
            have hsp : S = Q * Matrix.diagonal hS.eigenvalues * Qᵀ := hspec
            dsimp only [W]; conv_lhs => rw [hsp]
            simp only [Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal d * Matrix.diagonal hS.eigenvalues * Matrix.diagonal d) * Qᵀ := by
            rw [hQtQ, one_mul, one_mul, Matrix.mul_assoc (Matrix.diagonal d)]
      _ = 1 := by rw [hd, mul_one, hQQt]
  have hWcon : ∀ x : Fin m → ℝ, dotProduct (W *ᵥ x) (W *ᵥ x) ≤ dotProduct x x := fun x => by
    let y : Fin m → ℝ := Qᵀ *ᵥ x
    have hy : dotProduct y y = dotProduct x x := by
      change dotProduct (Qᵀ *ᵥ x) (Qᵀ *ᵥ x) = dotProduct x x
      rw [dotProduct_mulVec_left, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
        hQQt, Matrix.one_mulVec]
    have hWx : dotProduct (W *ᵥ x) (W *ᵥ x) = ∑ i : Fin m, (d i) ^ 2 * (y i) ^ 2 := by
      have h1 : W * W = Q * Matrix.diagonal (fun i => (d i) ^ 2) * Qᵀ := by
        calc
          W * W = Q * (Matrix.diagonal d * ((Qᵀ * Q) * Matrix.diagonal d)) * Qᵀ := by
            simp only [W, Matrix.mul_assoc]
          _ = Q * Matrix.diagonal (fun i => (d i) ^ 2) * Qᵀ := by
            rw [hQtQ, one_mul, Matrix.diagonal_mul_diagonal]
            simp [sq]
      rw [dotProduct_mulVec_left, hWsym, Matrix.mulVec_mulVec, h1, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, ← Matrix.transpose_transpose Q, ← dotProduct_mulVec_left,
        Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
      change dotProduct y (Matrix.diagonal (fun i => (d i) ^ 2) *ᵥ y) = _
      simp [dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]
    rw [hWx, ← hy]
    refine Finset.sum_le_sum fun i _ => ?_
    have hdi : (d i) ^ 2 ≤ 1 := by
      have hi : 1 ≤ hS.eigenvalues i := hlam i
      simp only [d, inv_pow, Real.sq_sqrt (zero_le_one.trans hi)]
      exact inv_le_one_of_one_le₀ hi
    simpa [sq] using mul_le_mul_of_nonneg_right hdi (sq_nonneg (y i))
  have hJWcon : ∀ x : Fin m → ℝ,
      dotProduct ((J₀ * W) *ᵥ x) ((J₀ * W) *ᵥ x) ≤ dotProduct x x := fun x => by
    have hsum : dotProduct (W *ᵥ x) (W *ᵥ x) +
        dotProduct ((J₀ * W) *ᵥ x) ((J₀ * W) *ᵥ x) = dotProduct x x := by
      have h1 : dotProduct x ((W * S * W) *ᵥ x) = dotProduct x x := by
        rw [hWSW, Matrix.one_mulVec]
      rw [← h1]
      have hexp : W * S * W = Wᵀ * W + (J₀ * W)ᵀ * (J₀ * W) := by
        simp [S, hWsym, mul_add, add_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hexp, Matrix.add_mulVec, dotProduct_add,
        ← Matrix.mulVec_mulVec x Wᵀ W, ← Matrix.mulVec_mulVec x (J₀ * W)ᵀ (J₀ * W),
        ← dotProduct_mulVec_left, ← dotProduct_mulVec_left]
    have hnn : 0 ≤ dotProduct (W *ᵥ x) (W *ᵥ x) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    linarith
  exact ⟨W, hWsym, hWSW, hWcon, hJWcon⟩

/-- Rank-`q` orthogonal projections in `M_m(ℝ)`. -/
private def IsOrthProjRank (m q : ℕ) (P : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  Pᵀ = P ∧ P * P = P ∧ P.trace = (q : ℝ)

private lemma isOrthProjRank_nonempty {m q : ℕ} (hq : q ≤ m) :
    ∃ P : Matrix (Fin m) (Fin m) ℝ, IsOrthProjRank m q P := by
  let P : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun i : Fin m => if i.1 < q then 1 else 0
  refine ⟨P, Matrix.diagonal_transpose _, ?_, ?_⟩
  · rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; split_ifs <;> simp
  · simp only [P, Matrix.trace_diagonal]
    have hcard : (Finset.univ.filter (fun i : Fin m => i.1 < q)).card = q := by
      have heq : (Finset.univ.filter (fun i : Fin m => i.1 < q)) =
          (Finset.univ : Finset (Fin q)).map
            ⟨fun j => ⟨j.1, lt_of_lt_of_le j.2 hq⟩, fun a b h => Fin.ext (by simpa using h)⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hi => ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.2⟩
      rw [heq, Finset.card_map, Finset.card_fin]
    rw [← Finset.sum_filter]
    simp [hcard]

/-- Given a matrix `R : M_m(ℝ)` with Euclidean range dimension `≤ p` and `p + q = m`, there is a
rank-`q` orthogonal projection `P` with `P * R = 0`. -/
private lemma exists_orthProjRank_annihilating {m p q : ℕ} (hpq : p + q = m)
    {R : Matrix (Fin m) (Fin m) ℝ}
    (hrank : Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin R)) ≤ p) :
    ∃ P : Matrix (Fin m) (Fin m) ℝ, IsOrthProjRank m q P ∧ P * R = 0 := by
  let E := EuclideanSpace ℝ (Fin m)
  let S : Submodule ℝ E := LinearMap.range (Matrix.toEuclideanLin R)
  have hperp : q ≤ Module.finrank ℝ ↥(Sᗮ) := by
    have hsum : Module.finrank ℝ ↥S + Module.finrank ℝ ↥(Sᗮ) = m := by
      simpa [E, finrank_euclideanSpace_fin] using S.finrank_add_finrank_orthogonal
    have hr : Module.finrank ℝ ↥S ≤ p := hrank
    omega
  let bFull : OrthonormalBasis (Fin (Module.finrank ℝ (Sᗮ))) ℝ (Sᗮ) := stdOrthonormalBasis ℝ (Sᗮ)
  let emb : Fin q ↪ Fin (Module.finrank ℝ (Sᗮ)) :=
    ⟨fun r => ⟨r.1, lt_of_lt_of_le r.2 hperp⟩, fun a b h => Fin.ext (by simpa using h)⟩
  let u : Fin q → E := fun r => (bFull (emb r) : E)
  have hu_ortho : ∀ r s : Fin q, dotProduct (fun i => (u r) i) (fun i => (u s) i) =
      if r = s then 1 else 0 := fun r s => by
    have h := orthonormal_iff_ite.mp bFull.orthonormal (emb r) (emb s)
    have hsub : inner ℝ (bFull (emb r)) (bFull (emb s)) = inner ℝ (u r) (u s) := rfl
    rw [hsub] at h
    have h' : inner ℝ (u r) (u s) = if r = s then (1 : ℝ) else 0 := by
      by_cases hrs : r = s
      · subst hrs; simpa using h
      · have hne : emb r ≠ emb s := fun he => hrs (emb.injective he)
        simpa [hne, hrs] using h
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h'
    exact h'
  let P : Matrix (Fin m) (Fin m) ℝ := fun i j => ∑ r : Fin q, (u r) i * (u r) j
  have hPsym : Pᵀ = P := by
    ext i j
    change ∑ r : Fin q, (u r).ofLp j * (u r).ofLp i = ∑ r : Fin q, (u r).ofLp i * (u r).ofLp j
    exact Finset.sum_congr rfl fun r _ => mul_comm ((u r).ofLp j) ((u r).ofLp i)
  have hPid : P * P = P := by
    ext i j
    calc
      (P * P) i j = ∑ k : Fin m, (∑ r : Fin q, (u r) i * (u r) k) *
          (∑ s : Fin q, (u s) k * (u s) j) := rfl
      _ = ∑ r : Fin q, ∑ s : Fin q, (u r) i * (u s) j *
          dotProduct (fun k => (u r) k) (fun k => (u s) k) := by
            calc
              ∑ k : Fin m, (∑ r : Fin q, (u r) i * (u r) k) * (∑ s : Fin q, (u s) k * (u s) j)
                  = ∑ k : Fin m, ∑ r : Fin q, ∑ s : Fin q,
                      (u r) i * (u s) j * ((u r) k * (u s) k) :=
                    Finset.sum_congr rfl fun k _ => by
                      rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl fun r _ => ?_
                      rw [Finset.mul_sum]
                      exact Finset.sum_congr rfl fun s _ => by ring
              _ = ∑ r : Fin q, ∑ s : Fin q, ∑ k : Fin m,
                    (u r) i * (u s) j * ((u r) k * (u s) k) := by
                    rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
                    rw [← Finset.mul_sum]; rfl
      _ = P i j := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_eq_single r]
            · rw [hu_ortho r r, if_pos rfl, mul_one]
            · intro s _ hsr; rw [hu_ortho r s, if_neg hsr.symm, mul_zero]
            · intro hc; exact (hc (Finset.mem_univ r)).elim
  have hPtr : P.trace = (q : ℝ) := by
    calc
      P.trace = ∑ i : Fin m, ∑ r : Fin q, (u r) i * (u r) i := rfl
      _ = ∑ r : Fin q, dotProduct (fun i => (u r) i) (fun i => (u r) i) := Finset.sum_comm
      _ = (q : ℝ) := by simp [hu_ortho]
  have hPR : P * R = 0 := by
    ext i j
    let ej : E := WithLp.toLp 2 (Pi.single j (1 : ℝ))
    have hcol : Matrix.toEuclideanLin R ej ∈ S := ⟨ej, rfl⟩
    have horth : ∀ r : Fin q, ∑ k : Fin m, (u r) k * R k j = 0 := fun r => by
      have hur : u r ∈ Sᗮ := (bFull (emb r)).2
      have h0 : inner ℝ (Matrix.toEuclideanLin R ej) (u r) = 0 :=
        Submodule.inner_right_of_mem_orthogonal hcol hur
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h0
      have hRej : ∀ k : Fin m, (Matrix.toEuclideanLin R ej).ofLp k = R k j := fun k => by
        simp [Matrix.toLpLin_apply, ej]
      calc
        ∑ k : Fin m, (u r).ofLp k * R k j
            = ∑ k : Fin m, R k j * (u r).ofLp k :=
              Finset.sum_congr rfl fun k _ => mul_comm _ _
        _ = dotProduct (Matrix.toEuclideanLin R ej).ofLp (u r).ofLp := by
              simp only [dotProduct, hRej]
        _ = 0 := by rw [dotProduct_comm]; exact h0
    calc
      (P * R) i j = ∑ k : Fin m, (∑ r : Fin q, (u r) i * (u r) k) * R k j := rfl
      _ = ∑ r : Fin q, (u r) i * ∑ k : Fin m, (u r) k * R k j := by
            simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
            exact Finset.sum_comm
      _ = 0 := by simp [horth]
  exact ⟨P, ⟨hPsym, hPid, hPtr⟩, hPR⟩

/-- Ky Fan lower bound combined with Cauchy-Schwarz on the top `p = m - q` eigenvalues: for every
`M : M_m(ℝ)` and every rank-`q` orthogonal projection `P` (with `p + q = m`),
`frobNormSq (P * M) ≥ tr(Mᵀ M) - √(p · tr((Mᵀ M)²))`. -/
private lemma kyFan_frobNormSq_ge {m p q : ℕ} (hpq : p + q = m) (M : Matrix (Fin m) (Fin m) ℝ)
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : IsOrthProjRank m q P) :
    (Mᵀ * M).trace - Real.sqrt ((p : ℝ) * ((Mᵀ * M) * (Mᵀ * M)).trace) ≤
      frobNormSq (P * M) := by
  rcases hP with ⟨hPsym, hPid, hPtr⟩
  let B : Matrix (Fin m) (Fin m) ℝ := M * Mᵀ
  have hB : B.IsHermitian := by
    change Bᵀ = B
    simp [B, Matrix.transpose_mul]
  let Q : Matrix (Fin m) (Fin m) ℝ := (hB.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  obtain ⟨hQtQ, hQQt, hspec⟩ := hermitian_spectral_real hB
  have hlam_nn : ∀ i : Fin m, 0 ≤ hB.eigenvalues i := fun i => by
    let v : Fin m → ℝ := ⇑(hB.eigenvectorBasis i)
    have hv1 : dotProduct v v = 1 := by
      have h := hB.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq] at h
      have hsq := congr_arg (· ^ 2) h
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at hsq
      simpa [v, dotProduct, sq] using hsq
    have hBv : dotProduct v (B *ᵥ v) = hB.eigenvalues i := by
      rw [hB.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    rw [← hBv]
    change 0 ≤ dotProduct v ((M * Mᵀ) *ᵥ v)
    rw [← Matrix.mulVec_mulVec, ← Matrix.transpose_transpose M, ← dotProduct_mulVec_left,
      Matrix.transpose_transpose]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  let w : Fin m → ℝ := fun i => (Qᵀ * P * Q) i i
  have hQPQ : Qᵀ * P * Q = (P * Q)ᵀ * (P * Q) := by
    simp only [Matrix.transpose_mul, hPsym, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P Q, hPid]
  have hw0 : ∀ i : Fin m, 0 ≤ w i := fun i => by
    change 0 ≤ (Qᵀ * P * Q) i i
    rw [hQPQ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hw1 : ∀ i : Fin m, w i ≤ 1 := fun i => by
    let qi : Fin m → ℝ := fun k => Q k i
    have hwi : w i = dotProduct (P *ᵥ qi) (P *ᵥ qi) := by
      change (Qᵀ * P * Q) i i = _
      rw [hQPQ, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [qi, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hqi : dotProduct qi qi = 1 := by
      have h := congr_fun (congr_fun hQtQ i) i
      simpa only [qi, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
        Matrix.one_apply, ↓reduceIte] using h
    rw [hwi, ← hqi]
    exact orthProj_contraction hPsym hPid qi
  have hwsum : ∑ i : Fin m, w i = (q : ℝ) := by
    change (Qᵀ * P * Q).trace = (q : ℝ)
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQQt, one_mul, hPtr]
  have hfrob : frobNormSq (P * M) = ∑ i : Fin m, w i * hB.eigenvalues i := by
    calc
      frobNormSq (P * M) = ((P * M)ᵀ * (P * M)).trace := frobNormSq_eq_trace _
      _ = (P * B).trace := by
            simp only [B, Matrix.transpose_mul, hPsym]
            rw [← Matrix.mul_assoc (Mᵀ * P), Matrix.mul_assoc Mᵀ, hPid,
              Matrix.trace_mul_comm (Mᵀ * P), ← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = ((Qᵀ * P * Q) * Matrix.diagonal hB.eigenvalues).trace := by
            have hPB : P * B = (P * (Q * Matrix.diagonal hB.eigenvalues)) * Qᵀ := by
              have hsp : B = Q * Matrix.diagonal hB.eigenvalues * Qᵀ := hspec
              conv_lhs => rw [hsp]
              simp only [Matrix.mul_assoc]
            rw [hPB, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = ∑ i : Fin m, w i * hB.eigenvalues i := by
            simp [w, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  let σ : Fin (Fintype.card (Fin m)) ≃ Fin m :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  let e : Fin m ≃ Fin (Fintype.card (Fin m)) := (finCongr (Fintype.card_fin m)).symm
  let τe : Fin m ≃ Fin m := e.trans σ
  let lam : Fin m → ℝ := fun r => hB.eigenvalues₀ (e r)
  let wt : Fin m → ℝ := fun r => w (τe r)
  have hanti : Antitone lam := fun _ _ hrs => hB.eigenvalues₀_antitone hrs
  have hlam_eq : ∀ r : Fin m, hB.eigenvalues (τe r) = lam r := fun r => by
    simp only [lam, τe, σ, Equiv.trans_apply, Matrix.IsHermitian.eigenvalues,
      Equiv.symm_apply_apply]
  have hfrob' : frobNormSq (P * M) = ∑ r : Fin m, wt r * lam r := by
    rw [hfrob, ← Equiv.sum_comp τe]
    exact Finset.sum_congr rfl fun r _ => by rw [hlam_eq]
  have hwtsum : ∑ r : Fin m, wt r = (q : ℝ) := (Equiv.sum_comp τe w).trans hwsum
  let Sbot : Finset (Fin m) := Finset.univ.filter (fun r : Fin m => p ≤ r.1)
  let Stop : Finset (Fin m) := Finset.univ.filter (fun r : Fin m => r.1 < p)
  have hdisj : Disjoint Stop Sbot :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_le_of_gt h1 h2
  have hunion : Stop ∪ Sbot = Finset.univ := by
    ext r
    simp only [Stop, Sbot, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact lt_or_ge r.1 p
  have hcardTop : Stop.card = p := by
    have hp : p ≤ m := by omega
    have heq : Stop = (Finset.univ : Finset (Fin p)).map
        ⟨fun j => ⟨j.1, lt_of_lt_of_le j.2 hp⟩, fun a b h => Fin.ext (by simpa using h)⟩ := by
      ext r
      simp only [Stop, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hr => ⟨⟨r.1, hr⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.2⟩
    rw [heq, Finset.card_map, Finset.card_fin]
  have hcardBot : Sbot.card = q := by
    have h : Stop.card + Sbot.card = m := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
    omega
  have hky : ∑ r ∈ Sbot, lam r ≤ ∑ r : Fin m, wt r * lam r := by
    by_cases hpm : p < m
    · let τ : ℝ := lam ⟨p, hpm⟩
      have h1 : ∑ r : Fin m, wt r * lam r - ∑ r ∈ Sbot, lam r =
          ∑ r ∈ Stop, wt r * lam r - ∑ r ∈ Sbot, (1 - wt r) * lam r := by
        rw [← hunion, Finset.sum_union hdisj]
        have hb : ∑ r ∈ Sbot, wt r * lam r - ∑ r ∈ Sbot, lam r =
            -∑ r ∈ Sbot, (1 - wt r) * lam r := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
        linarith
      have htop_ge : ∑ r ∈ Stop, wt r * τ ≤ ∑ r ∈ Stop, wt r * lam r := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hrp : r ≤ ⟨p, hpm⟩ := Fin.le_def.mpr (le_of_lt (Finset.mem_filter.mp hr).2)
        exact mul_le_mul_of_nonneg_left (hanti hrp) (hw0 _)
      have hbot_le : ∑ r ∈ Sbot, (1 - wt r) * lam r ≤ ∑ r ∈ Sbot, (1 - wt r) * τ := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hrp : (⟨p, hpm⟩ : Fin m) ≤ r := Fin.le_def.mpr (Finset.mem_filter.mp hr).2
        have h1w : 0 ≤ 1 - wt r := sub_nonneg.mpr (hw1 _)
        exact mul_le_mul_of_nonneg_left (hanti hrp) h1w
      have hbal : ∑ r ∈ Stop, wt r * τ - ∑ r ∈ Sbot, (1 - wt r) * τ = 0 := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← sub_mul]
        have hs : ∑ r ∈ Stop, wt r - ∑ r ∈ Sbot, (1 - wt r) =
            (∑ r ∈ Stop, wt r + ∑ r ∈ Sbot, wt r) - ∑ _r ∈ Sbot, (1 : ℝ) := by
          rw [Finset.sum_sub_distrib]; ring
        rw [hs, ← Finset.sum_union hdisj, hunion, hwtsum, Finset.sum_const, nsmul_eq_mul,
          mul_one, hcardBot, sub_self, zero_mul]
      linarith
    · have hq0 : q = 0 := by omega
      have hempty : Sbot = ∅ := Finset.card_eq_zero.mp (hcardBot.trans hq0)
      rw [hempty, Finset.sum_empty]
      exact Finset.sum_nonneg fun r _ =>
        mul_nonneg (hw0 _) (by rw [← hlam_eq]; exact hlam_nn _)
  have htr1 : ∑ r : Fin m, lam r = (Mᵀ * M).trace := by
    calc
      ∑ r : Fin m, lam r = ∑ r : Fin m, hB.eigenvalues (τe r) :=
        Finset.sum_congr rfl fun r _ => (hlam_eq r).symm
      _ = ∑ i : Fin m, hB.eigenvalues i := Equiv.sum_comp τe hB.eigenvalues
      _ = B.trace := hB.trace_eq_sum_eigenvalues.symm
      _ = (Mᵀ * M).trace := Matrix.trace_mul_comm M Mᵀ
  have htr2 : ∑ r : Fin m, (lam r) ^ 2 = ((Mᵀ * M) * (Mᵀ * M)).trace := by
    have hB2 : (B * B).trace = ∑ i : Fin m, (hB.eigenvalues i) ^ 2 := by
      have hsq : B * B = Q * Matrix.diagonal (fun i => (hB.eigenvalues i) ^ 2) * Qᵀ := by
        calc
          B * B = Q * (Matrix.diagonal hB.eigenvalues * ((Qᵀ * Q) *
              Matrix.diagonal hB.eigenvalues)) * Qᵀ := by
                have hsp : B = Q * Matrix.diagonal hB.eigenvalues * Qᵀ := hspec
                conv_lhs => rw [hsp]
                simp only [Matrix.mul_assoc]
          _ = Q * Matrix.diagonal (fun i => (hB.eigenvalues i) ^ 2) * Qᵀ := by
                rw [hQtQ, one_mul, Matrix.diagonal_mul_diagonal]
                simp [sq]
      rw [hsq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQtQ, one_mul, Matrix.trace_diagonal]
    calc
      ∑ r : Fin m, (lam r) ^ 2 = ∑ r : Fin m, (hB.eigenvalues (τe r)) ^ 2 :=
        Finset.sum_congr rfl fun r _ => by rw [hlam_eq]
      _ = ∑ i : Fin m, (hB.eigenvalues i) ^ 2 :=
        Equiv.sum_comp τe (fun i => (hB.eigenvalues i) ^ 2)
      _ = (B * B).trace := hB2.symm
      _ = ((Mᵀ * M) * (Mᵀ * M)).trace := by
        simp only [B]
        rw [Matrix.mul_assoc M, Matrix.trace_mul_comm M, ← Matrix.mul_assoc, Matrix.mul_assoc]
  have hcs : ∑ r ∈ Stop, lam r ≤
      Real.sqrt ((p : ℝ) * ((Mᵀ * M) * (Mᵀ * M)).trace) := by
    refine Real.le_sqrt_of_sq_le ?_
    calc
      (∑ r ∈ Stop, lam r) ^ 2 ≤ (Stop.card : ℝ) * ∑ r ∈ Stop, (lam r) ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq Stop (fun _ => (1 : ℝ)) lam
      _ ≤ (p : ℝ) * ∑ r : Fin m, (lam r) ^ 2 := by
        rw [hcardTop]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_univ_sum_of_nonneg fun r => sq_nonneg (lam r)) (Nat.cast_nonneg p)
      _ = (p : ℝ) * ((Mᵀ * M) * (Mᵀ * M)).trace := by rw [htr2]
  have hsplit : ∑ r ∈ Stop, lam r + ∑ r ∈ Sbot, lam r = (Mᵀ * M).trace := by
    rw [← Finset.sum_union hdisj, hunion, htr1]
  linarith

/-! ### The compact special orthogonal group `SO(m)` and its Haar probability measure -/

private def SOGroup (m : ℕ) : Type :=
  {V : Matrix (Fin m) (Fin m) ℝ // Vᵀ * V = 1 ∧ V.det = 1}

private lemma soGroup_mul_transpose {m : ℕ} (V : SOGroup m) : V.1 * V.1ᵀ = 1 :=
  mul_eq_one_comm.mp V.2.1

private instance soGroupInstGroup (m : ℕ) : Group (SOGroup m) where
  one := ⟨1, by simp, Matrix.det_one⟩
  mul V W := ⟨V.1 * W.1,
    by rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V.1ᵀ, V.2.1, one_mul, W.2.1],
    by rw [Matrix.det_mul, V.2.2, W.2.2, one_mul]⟩
  inv V := ⟨V.1ᵀ, by rw [Matrix.transpose_transpose, soGroup_mul_transpose],
    by rw [Matrix.det_transpose, V.2.2]⟩
  mul_assoc _ _ _ := Subtype.ext (Matrix.mul_assoc _ _ _)
  one_mul _ := Subtype.ext (Matrix.one_mul _)
  mul_one _ := Subtype.ext (Matrix.mul_one _)
  inv_mul_cancel V := Subtype.ext V.2.1

private lemma soGroup_one_val (m : ℕ) : ((1 : SOGroup m).1) = 1 := rfl
private lemma soGroup_mul_val {m : ℕ} (V W : SOGroup m) : (V * W).1 = V.1 * W.1 := rfl
private lemma soGroup_inv_val {m : ℕ} (V : SOGroup m) : (V⁻¹).1 = V.1ᵀ := rfl

private instance matPseudoMetric (m : ℕ) : PseudoMetricSpace (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (PseudoMetricSpace (Fin m → Fin m → ℝ))

private instance matSecondCountable (m : ℕ) :
    SecondCountableTopology (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin m → Fin m → ℝ))

private instance soGroupPseudoMetric (m : ℕ) : PseudoMetricSpace (SOGroup m) :=
  Subtype.pseudoMetricSpace

private instance soGroupT2 (m : ℕ) : T2Space (SOGroup m) :=
  inferInstanceAs (T2Space {V : Matrix (Fin m) (Fin m) ℝ // Vᵀ * V = 1 ∧ V.det = 1})

private instance soGroupSecondCountable (m : ℕ) : SecondCountableTopology (SOGroup m) :=
  TopologicalSpace.Subtype.secondCountableTopology _

private instance matMeasSpace (m : ℕ) : MeasurableSpace (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (MeasurableSpace (Fin m → Fin m → ℝ))

private instance matBorel (m : ℕ) : BorelSpace (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (BorelSpace (Fin m → Fin m → ℝ))

private instance soGroupMeasSpace (m : ℕ) : MeasurableSpace (SOGroup m) :=
  Subtype.instMeasurableSpace

private instance soGroupBorel (m : ℕ) : BorelSpace (SOGroup m) :=
  Subtype.borelSpace _

private instance soGroupIsTopGroup (m : ℕ) : IsTopologicalGroup (SOGroup m) where
  continuous_mul := Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)) _
  continuous_inv := Continuous.subtype_mk continuous_subtype_val.matrix_transpose _

private instance soGroupCompact (m : ℕ) : CompactSpace (SOGroup m) := by
  refine isCompact_iff_compactSpace.mp ?_
  have hclosed : IsClosed {V : Matrix (Fin m) (Fin m) ℝ | Vᵀ * V = 1 ∧ V.det = 1} :=
    (isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const).inter
      (isClosed_eq continuous_id.matrix_det continuous_const)
  let box : Set (Matrix (Fin m) (Fin m) ℝ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : {V : Matrix (Fin m) (Fin m) ℝ | Vᵀ * V = 1 ∧ V.det = 1} ⊆ box := by
    intro V ⟨hV, _⟩ i _ j _
    have hcol : ∑ k : Fin m, (V k j) ^ 2 = 1 := by
      have h := congr_fun (congr_fun hV j) j
      simpa [Matrix.mul_apply, sq] using h
    have hle : (V i j) ^ 2 ≤ 1 := by
      rw [← hcol]
      exact Finset.single_le_sum (fun k _ => sq_nonneg (V k j)) (Finset.mem_univ i)
    exact abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hle))
  exact hbox.of_isClosed_subset hclosed hsub

private lemma soGroup_entry_sub_le_dist {m : ℕ} (V W : SOGroup m) (i j : Fin m) :
    |V.1 i j - W.1 i j| ≤ dist V W := by
  have hd : dist (V.1 : Fin m → Fin m → ℝ) W.1 = dist V W := rfl
  rw [← hd, ← Real.dist_eq]
  exact (dist_le_pi_dist (V.1 i) (W.1 i) j).trans
    (dist_le_pi_dist (V.1 : Fin m → Fin m → ℝ) W.1 i)

private noncomputable def soTopPosCompacts (m : ℕ) :
    TopologicalSpace.PositiveCompacts (SOGroup m) where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp only [interior_univ]; exact ⟨1, trivial⟩

private noncomputable def haarSO (m : ℕ) : Measure (SOGroup m) :=
  Measure.haarMeasure (soTopPosCompacts m)

private instance haarSO_isHaar (m : ℕ) : (haarSO m).IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure _

private instance haarSO_isMulLeft (m : ℕ) : (haarSO m).IsMulLeftInvariant :=
  inferInstance

private instance haarSO_isProb (m : ℕ) : IsProbabilityMeasure (haarSO m) where
  measure_univ := Measure.haarMeasure_self

private lemma haarSO_eq_of_isMulLeftInvariant {m : ℕ} (ν : Measure (SOGroup m))
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] :
    ν = haarSO m := by
  have h := Measure.haarMeasure_unique ν (soTopPosCompacts m)
  have h1 : ν (soTopPosCompacts m : Set (SOGroup m)) = 1 := measure_univ
  rw [h, h1, one_smul]
  rfl

private lemma haarSO_map_mul_right {m : ℕ} (g : SOGroup m) :
    (haarSO m).map (· * g) = haarSO m := by
  let ν : Measure (SOGroup m) := (haarSO m).map (· * g)
  have hmeas : Measurable (fun x : SOGroup m => x * g) := (continuous_mul_const g).measurable
  have hprob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hleft : ν.IsMulLeftInvariant :=
    ⟨fun h => by
      rw [Measure.map_map (continuous_const_mul h).measurable hmeas]
      have hcomp : ((fun x : SOGroup m => h * x) ∘ fun x => x * g) =
          ((fun x => x * g) ∘ fun x => h * x) := funext fun x => (mul_assoc h x g).symm
      rw [hcomp, ← Measure.map_map hmeas (continuous_const_mul h).measurable,
        map_mul_left_eq_self]⟩
  exact haarSO_eq_of_isMulLeftInvariant ν

private lemma integral_haarSO_mul_left {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : SOGroup m) (F : SOGroup m → E) :
    ∫ V, F (g * V) ∂haarSO m = ∫ V, F V ∂haarSO m := by
  have h : (haarSO m).map (g * ·) = haarSO m := map_mul_left_eq_self (haarSO m) g
  by_cases hF : AEStronglyMeasurable F (haarSO m)
  · conv_rhs => rw [← h]
    exact (integral_map (continuous_const_mul g).aemeasurable (by rwa [h])).symm
  · have hF' : ¬ Integrable (fun V => F (g * V)) (haarSO m) := fun hc => by
      have h1 : F = (fun V => F (g * V)) ∘ (g⁻¹ * ·) := by funext V; simp
      rw [h1] at hF
      exact hF (hc.1.comp_measurePreserving
        ⟨(continuous_const_mul g⁻¹).measurable, map_mul_left_eq_self (haarSO m) g⁻¹⟩)
    rw [integral_undef hF', integral_undef (fun hc => hF hc.1)]

private lemma integral_haarSO_mul_right {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : SOGroup m) (F : SOGroup m → E) :
    ∫ V, F (V * g) ∂haarSO m = ∫ V, F V ∂haarSO m := by
  have h := haarSO_map_mul_right g
  by_cases hF : AEStronglyMeasurable F (haarSO m)
  · conv_rhs => rw [← h]
    exact (integral_map (continuous_mul_const g).aemeasurable (by rwa [h])).symm
  · have hF' : ¬ Integrable (fun V => F (V * g)) (haarSO m) := fun hc => by
      have h1 : F = (fun V => F (V * g)) ∘ (· * g⁻¹) := by funext V; simp
      rw [h1] at hF
      exact hF (hc.1.comp_measurePreserving
        ⟨(continuous_mul_const g⁻¹).measurable, haarSO_map_mul_right g⁻¹⟩)
    rw [integral_undef hF', integral_undef (fun hc => hF hc.1)]

/-! ### Exact second moments on `SO(m)` -/

private def permMat {m : ℕ} (τ : Equiv.Perm (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  fun r s => if τ r = s then 1 else 0

private lemma permMat_orth {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    (permMat τ)ᵀ * permMat τ = 1 := by
  ext r s
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ.symm r)]
  · simp [permMat, Matrix.one_apply]
  · intro k _ hk
    have hne : τ k ≠ r := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
    simp [permMat, hne]
  · intro hc; exact (hc (Finset.mem_univ _)).elim

private lemma permMat_det {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    (permMat τ).det = ((Equiv.Perm.sign τ : ℤ) : ℝ) := by
  rw [Matrix.det_apply, Finset.sum_eq_single τ.symm]
  · have h1 : ∏ x : Fin m, permMat τ (τ.symm x) x = 1 :=
      Finset.prod_eq_one fun x _ => by simp [permMat]
    have hsi : Equiv.Perm.sign τ.symm = Equiv.Perm.sign τ := Equiv.Perm.sign_inv τ
    rw [h1, hsi, Units.smul_def, zsmul_eq_mul, mul_one]
  · intro σ _ hστ
    have hex : ∃ x : Fin m, τ (σ x) ≠ x := by
      by_contra hall
      apply hστ
      refine Equiv.ext fun x => ?_
      have hx : τ (σ x) = x := Classical.not_not.mp fun h => hall ⟨x, h⟩
      exact ((Equiv.symm_apply_eq τ).mpr hx.symm).symm
    obtain ⟨x, hx⟩ := hex
    have h0 : ∏ y : Fin m, permMat τ (σ y) y = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ x) (by simp [permMat, hx])
    rw [h0, smul_zero]
  · intro hc; exact (hc (Finset.mem_univ τ.symm)).elim

private lemma permMat_conj_apply {m : ℕ} (τ : Equiv.Perm (Fin m))
    (M : Matrix (Fin m) (Fin m) ℝ) (r s : Fin m) :
    (permMat τ * M * (permMat τ)ᵀ) r s = M (τ r) (τ s) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permMat]
  rw [Finset.sum_eq_single (τ s)]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (τ r)]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro hc; exact (hc (Finset.mem_univ _)).elim
  · intro k _ hk; simp [Ne.symm hk]
  · intro hc; exact (hc (Finset.mem_univ _)).elim

/-- For `m ≥ 4`, any skew-symmetric matrix `X ∈ M_m(ℝ)`, and any distinct `i, k : Fin m`,
`∫ A, ((Aᵀ X A) i k)² dμ(A) = ‖X‖_F² / (m (m - 1))`. -/
private lemma integral_conj_skew_entry_sq {m : ℕ} (hm : 4 ≤ m)
    {X : Matrix (Fin m) (Fin m) ℝ} (hX : Xᵀ = -X) {i k : Fin m} (hik : i ≠ k) :
    ∫ A : SOGroup m, ((A.1ᵀ * X * A.1) i k) ^ 2 ∂haarSO m =
      frobNormSq X / ((m : ℝ) * ((m : ℝ) - 1)) := by
  let f : Fin m → Fin m → ℝ := fun a b =>
    ∫ A : SOGroup m, ((A.1ᵀ * X * A.1) a b) ^ 2 ∂haarSO m
  have hdiag : ∀ a : Fin m, f a a = 0 := fun a => by
    have hskew : ∀ A : SOGroup m, (A.1ᵀ * X * A.1) a a = 0 := fun A => by
      have ht : (A.1ᵀ * X * A.1)ᵀ = -(A.1ᵀ * X * A.1) := by
        simp [Matrix.transpose_mul, hX, Matrix.mul_assoc]
      have ha := congr_fun (congr_fun ht a) a
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at ha
      linarith
    simp [f, hskew]
  have heq : ∀ a b : Fin m, a ≠ b → f a b = f i k := fun a b hab => by
    classical
    -- Build an even permutation mapping `i ↦ a` and `k ↦ b` using two spare elements (`m ≥ 4`).
    let σ₁ : Equiv.Perm (Fin m) := Equiv.swap i a
    let k' : Fin m := σ₁ k
    have hk'a : k' ≠ a :=
      fun h => hik (σ₁.injective (h.trans (Equiv.swap_apply_left i a).symm).symm)
    let σ₂ : Equiv.Perm (Fin m) := Equiv.swap k' b
    let τ₀ : Equiv.Perm (Fin m) := σ₂ * σ₁
    have hτi : τ₀ i = a := by
      simp only [τ₀, Equiv.Perm.mul_apply, σ₁, Equiv.swap_apply_left, σ₂]
      exact Equiv.swap_apply_of_ne_of_ne hk'a.symm hab
    have hτk : τ₀ k = b := by
      simp [τ₀, k', σ₂]
    have hrest : 2 ≤ (Finset.univ.erase b |>.erase a).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩),
        Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_fin]
      omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hrest
    rw [Finset.card_eq_two] at hScard
    obtain ⟨u, v, huv, rfl⟩ := hScard
    have hu : u ∈ (Finset.univ.erase b).erase a := hSsub (by simp)
    have hv : v ∈ (Finset.univ.erase b).erase a := hSsub (by simp)
    have hua : u ≠ a := (Finset.mem_erase.mp hu).1
    have hub : u ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
    have hva : v ≠ a := (Finset.mem_erase.mp hv).1
    have hvb : v ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    let τ : Equiv.Perm (Fin m) :=
      if Equiv.Perm.sign τ₀ = 1 then τ₀ else Equiv.swap u v * τ₀
    have hsign : Equiv.Perm.sign τ = 1 := by
      by_cases hs : Equiv.Perm.sign τ₀ = 1
      · simp [τ, hs]
      · have hs' : Equiv.Perm.sign τ₀ = -1 :=
          (Int.units_eq_one_or (Equiv.Perm.sign τ₀)).resolve_left hs
        dsimp only [τ]; rw [if_neg hs, map_mul, hs', Equiv.Perm.sign_swap huv]; norm_num
    have hτi' : τ i = a := by
      dsimp only [τ]
      by_cases hs : Equiv.Perm.sign τ₀ = 1
      · rw [if_pos hs, hτi]
      · rw [if_neg hs, Equiv.Perm.mul_apply, hτi,
          Equiv.swap_apply_of_ne_of_ne hua.symm hva.symm]
    have hτk' : τ k = b := by
      dsimp only [τ]
      by_cases hs : Equiv.Perm.sign τ₀ = 1
      · rw [if_pos hs, hτk]
      · rw [if_neg hs, Equiv.Perm.mul_apply, hτk,
          Equiv.swap_apply_of_ne_of_ne hub.symm hvb.symm]
    let P : Matrix (Fin m) (Fin m) ℝ := permMat τ
    have hPorth : Pᵀ * P = 1 := permMat_orth τ
    have hPdet : P.det = 1 := by rw [permMat_det, hsign]; simp
    let g : SOGroup m := ⟨Pᵀ, by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hPorth,
      by rw [Matrix.det_transpose, hPdet]⟩
    have hentry : ∀ A : SOGroup m,
        (((A * g).1)ᵀ * X * (A * g).1) i k = (A.1ᵀ * X * A.1) a b := fun A => by
      calc
        (((A * g).1)ᵀ * X * (A * g).1) i k = (P * (A.1ᵀ * X * A.1) * Pᵀ) i k := by
          change ((A.1 * Pᵀ)ᵀ * X * (A.1 * Pᵀ)) i k = _
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (A.1ᵀ * X * A.1) a b := by rw [permMat_conj_apply, hτi', hτk']
    calc
      f a b = ∫ A : SOGroup m, (((A * g).1ᵀ * X * (A * g).1) i k) ^ 2 ∂haarSO m := by
        simp only [f, hentry]
      _ = f i k := integral_haarSO_mul_right g (fun A : SOGroup m => ((A.1ᵀ * X * A.1) i k) ^ 2)
  have hsum : ∑ a : Fin m, ∑ b : Fin m, f a b = frobNormSq X := by
    have hint : ∀ a b : Fin m,
        Integrable (fun A : SOGroup m => ((A.1ᵀ * X * A.1) a b) ^ 2) (haarSO m) := fun a b => by
      have hc : Continuous (fun A : SOGroup m => ((A.1ᵀ * X * A.1) a b) ^ 2) := by
        fun_prop
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      ∑ a : Fin m, ∑ b : Fin m, f a b
          = ∫ A : SOGroup m, (∑ a : Fin m, ∑ b : Fin m, ((A.1ᵀ * X * A.1) a b) ^ 2) ∂haarSO m := by
            rw [integral_finsetSum _ fun a _ =>
              integrable_finsetSum _ fun b _ => hint a b]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [integral_finsetSum _ fun b _ => hint a b]
      _ = ∫ _A : SOGroup m, frobNormSq X ∂haarSO m := by
            refine integral_congr_ae (Eventually.of_forall fun A => ?_)
            change (∑ a : Fin m, ∑ b : Fin m, ((A.1ᵀ * X * A.1) a b) ^ 2) = frobNormSq X
            rw [← frobNormSq_eq_sum,
              frobNormSq_mul_orth _ (soGroup_mul_transpose A),
              frobNormSq_orth_mul
                (by rw [Matrix.transpose_transpose]; exact soGroup_mul_transpose A)]
      _ = frobNormSq X := by simp
  have hcount : ∑ a : Fin m, ∑ b : Fin m, f a b = ((m : ℝ) * ((m : ℝ) - 1)) * f i k := by
    have hinner : ∀ a : Fin m, ∑ b : Fin m, f a b = ((m : ℝ) - 1) * f i k := fun a => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hdiag a, zero_add]
      have hcongr : ∑ b ∈ Finset.univ.erase a, f a b =
          ∑ _b ∈ Finset.univ.erase a, f i k :=
        Finset.sum_congr rfl fun b hb => heq a b (Finset.ne_of_mem_erase hb).symm
      rw [hcongr, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
      have hm1 : 1 ≤ m := by omega
      rw [Nat.cast_sub hm1, Nat.cast_one]
    simp_rw [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc]
  have hdenom : (m : ℝ) * ((m : ℝ) - 1) ≠ 0 := by
    have hm' : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  rw [eq_div_iff hdenom, mul_comm]
  linarith

/-- Standard complex-structure matrix `Ω = [[0, -I_n], [I_n, 0]] ∈ M_{2n}(ℝ)`. -/
private def stdOmega (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  fun i j =>
    if i.1 + n = j.1 then -1
    else if j.1 + n = i.1 then 1
    else 0

private lemma stdOmega_transpose (n : ℕ) : (stdOmega n)ᵀ = -stdOmega n := by
  ext i j
  have hn0 : 0 < n := by have := i.2; omega
  simp only [stdOmega, Matrix.transpose_apply, Matrix.neg_apply]
  by_cases h1 : j.1 + n = i.1
  · have h2 : ¬ (i.1 + n = j.1) := by omega
    simp [h1, h2]
  · by_cases h2 : i.1 + n = j.1
    · simp [h1, h2]
    · simp [h1, h2]

private lemma stdOmega_sq (n : ℕ) : stdOmega n * stdOmega n = -1 := by
  ext i j
  simp only [Matrix.mul_apply, stdOmega, Matrix.neg_apply, Matrix.one_apply]
  by_cases hi : i.1 < n
  · let k : Fin (2 * n) := ⟨i.1 + n, by omega⟩
    rw [Finset.sum_eq_single k]
    · have hk1 : i.1 + n = k.1 := rfl
      have hk2 : ¬ (k.1 + n = j.1) := by have := j.2; change ¬ (i.1 + n + n = j.1); omega
      simp only [hk1, ↓reduceIte, hk2]
      by_cases hij : i = j
      · subst j; have hjk : i.1 + n = k.1 := rfl; simp [hjk]
      · have hne : ¬ (j.1 + n = k.1) := fun h =>
          hij (Fin.ext (by change j.1 + n = i.1 + n at h; omega))
        simp [hij, hne]
    · intro b _ hbk
      have h1 : ¬ (i.1 + n = b.1) := fun h => hbk (Fin.ext h.symm)
      have h2 : ¬ (b.1 + n = i.1) := by omega
      simp [h1, h2]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  · let k : Fin (2 * n) := ⟨i.1 - n, by omega⟩
    rw [Finset.sum_eq_single k]
    · have hk1 : ¬ (i.1 + n = k.1) := by change ¬ (i.1 + n = i.1 - n); omega
      have hk2 : k.1 + n = i.1 := by change i.1 - n + n = i.1; omega
      have hk3 : ¬ (j.1 + n = k.1) := by have := i.2; change ¬ (j.1 + n = i.1 - n); omega
      rw [if_neg hk1, if_pos hk2, one_mul, if_neg hk3]
      by_cases hij : i = j
      · subst j; rw [if_pos hk2, if_pos rfl]
      · have hne : ¬ (k.1 + n = j.1) := fun h => hij (Fin.ext (hk2.symm.trans h))
        rw [if_neg hne, if_neg hij, neg_zero]
    · intro b _ hbk
      have h1 : ¬ (i.1 + n = b.1) := by have := b.2; omega
      have h2 : ¬ (b.1 + n = i.1) := fun h =>
        hbk (Fin.ext (by change b.1 = i.1 - n; omega))
      simp [h1, h2]
    · intro hk; exact (hk (Finset.mem_univ k)).elim

private lemma stdOmega_orth (n : ℕ) : (stdOmega n)ᵀ * stdOmega n = 1 := by
  rw [stdOmega_transpose, neg_mul, stdOmega_sq, neg_neg]

private def conjOmega {n : ℕ} (V : SOGroup (2 * n)) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  V.1 * stdOmega n * V.1ᵀ

private lemma conjOmega_transpose {n : ℕ} (V : SOGroup (2 * n)) :
    (conjOmega V)ᵀ = -conjOmega V := by
  simp [conjOmega, Matrix.transpose_mul, stdOmega_transpose, Matrix.mul_assoc]

private lemma conjOmega_sq {n : ℕ} (V : SOGroup (2 * n)) :
    conjOmega V * conjOmega V = -1 := by
  calc
    conjOmega V * conjOmega V
        = V.1 * (stdOmega n * (V.1ᵀ * V.1) * stdOmega n) * V.1ᵀ := by
          simp [conjOmega, Matrix.mul_assoc]
    _ = -1 := by
          rw [V.2.1, mul_one, stdOmega_sq, mul_neg, mul_one, neg_mul, soGroup_mul_transpose]

private lemma conjOmega_orth {n : ℕ} (V : SOGroup (2 * n)) :
    (conjOmega V)ᵀ * conjOmega V = 1 := by
  rw [conjOmega_transpose, neg_mul, conjOmega_sq, neg_neg]

private lemma conjOmega_lipschitz {n : ℕ} (V₁ V₂ : SOGroup (2 * n)) :
    frobNorm (conjOmega V₁ - conjOmega V₂) ≤ 2 * frobNorm (V₁.1 - V₂.1) := by
  have hdecomp : conjOmega V₁ - conjOmega V₂ =
      (V₁.1 - V₂.1) * stdOmega n * V₁.1ᵀ + V₂.1 * stdOmega n * (V₁.1 - V₂.1)ᵀ := by
    simp [conjOmega, sub_mul, mul_sub, Matrix.transpose_sub, Matrix.mul_assoc]
  have hOmT : stdOmega n * (stdOmega n)ᵀ = 1 := mul_eq_one_comm.mp (stdOmega_orth n)
  have h1 : frobNorm ((V₁.1 - V₂.1) * stdOmega n * V₁.1ᵀ) = frobNorm (V₁.1 - V₂.1) := by
    rw [frobNorm_mul_orth _ (by simpa using V₁.2.1), frobNorm_mul_orth _ hOmT]
  have h2 : frobNorm (V₂.1 * stdOmega n * (V₁.1 - V₂.1)ᵀ) = frobNorm (V₁.1 - V₂.1) := by
    rw [Matrix.mul_assoc, frobNorm_orth_mul V₂.2.1, frobNorm_orth_mul (stdOmega_orth n),
      frobNorm_transpose]
  rw [hdecomp]
  exact (frobNorm_add_le _ _).trans_eq (by rw [h1, h2]; ring)

/-- First moment of `U(V) = V Ω Vᵀ` under Haar measure on `SO(2n)`: `𝔼[U_{ab}] = 0`. -/
private lemma doubleSignSO {m : ℕ} {t u : Fin m} (htu : t ≠ u) :
    ∃ Q : SOGroup m, Q.1 = Matrix.diagonal (fun r => if r = t ∨ r = u then (-1 : ℝ) else 1) := by
  let d : Fin m → ℝ := fun r => if r = t ∨ r = u then -1 else 1
  have horth : (Matrix.diagonal d)ᵀ * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext r; dsimp only [d]; split_ifs <;> norm_num
  have hdet : (Matrix.diagonal d).det = 1 := by
    rw [Matrix.det_diagonal]
    have hsub : ({t, u} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_subset hsub (fun r _ hr => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      simp [d, hr.1, hr.2]), Finset.prod_pair htu]
    simp [d]
  exact ⟨⟨Matrix.diagonal d, horth, hdet⟩, rfl⟩

private lemma integral_conjOmega_entry {n : ℕ} (hn : 2 ≤ n) (a b : Fin (2 * n)) :
    ∫ V : SOGroup (2 * n), conjOmega V a b ∂haarSO (2 * n) = 0 := by
  by_cases hab : a = b
  · subst hab
    have h0 : ∀ V : SOGroup (2 * n), conjOmega V a a = 0 := fun V => by
      have h := congr_fun (congr_fun (conjOmega_transpose V) a) a
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; linarith
    simp [h0]
  · have hex : ∃ u : Fin (2 * n), u ∉ ({a, b} : Finset (Fin (2 * n))) := by
      by_contra hall
      have hc1 : (Finset.univ : Finset (Fin (2 * n))).card ≤
          ({a, b} : Finset (Fin (2 * n))).card :=
        Finset.card_le_card fun u _ => Classical.not_not.mp fun hu => hall ⟨u, hu⟩
      have hc2 : ({a, b} : Finset (Fin (2 * n))).card ≤ 2 := Finset.card_le_two
      simp only [Finset.card_univ, Fintype.card_fin] at hc1; omega
    obtain ⟨u, hu⟩ := hex
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    obtain ⟨Q, hQ⟩ := doubleSignSO (Ne.symm hu.1)
    have hinv := integral_haarSO_mul_left Q (fun V => conjOmega V a b)
    have hflip : ∀ V : SOGroup (2 * n), conjOmega (Q * V) a b = -conjOmega V a b := fun V => by
      have hconj : conjOmega (Q * V) = Q.1 * (conjOmega V * Q.1ᵀ) := by
        dsimp only [conjOmega]
        simp only [soGroup_mul_val, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hconj, hQ, Matrix.diagonal_transpose]
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Ne.symm hab, Ne.symm hu.2]
    simp_rw [hflip, integral_neg] at hinv
    linarith

/-- Second moment of `U(V) = V Ω Vᵀ` under Haar measure on `SO(2n)` (`n ≥ 3`, where `2n ≥ 6`
eliminates the four-index Pfaffian term):
`𝔼[U_{ab} U_{cd}] = (δ_{ac} δ_{bd} - δ_{ad} δ_{bc}) / (2n - 1)`. -/
private lemma integral_conjOmega_entry_mul {n : ℕ} (hn : 3 ≤ n) (a b c d : Fin (2 * n)) :
    ∫ V : SOGroup (2 * n), conjOmega V a b * conjOmega V c d ∂haarSO (2 * n) =
      ((if a = c ∧ b = d then (1 : ℝ) else 0) - (if a = d ∧ b = c then (1 : ℝ) else 0)) /
        ((2 * (n : ℝ)) - 1) := by
  let g : Fin (2 * n) → Fin (2 * n) → Fin (2 * n) → Fin (2 * n) → ℝ := fun p q r s =>
    ∫ V : SOGroup (2 * n), conjOmega V p q * conjOmega V r s ∂haarSO (2 * n)
  have hdiagL : ∀ p r s, g p p r s = 0 := fun p r s => by
    have h0 : ∀ V : SOGroup (2 * n), conjOmega V p p = 0 := fun V => by
      have h := congr_fun (congr_fun (conjOmega_transpose V) p) p
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; linarith
    simp [g, h0]
  have hdiagR : ∀ p q r, g p q r r = 0 := fun p q r => by
    have h0 : ∀ V : SOGroup (2 * n), conjOmega V r r = 0 := fun V => by
      have h := congr_fun (congr_fun (conjOmega_transpose V) r) r
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; linarith
    simp [g, h0]
  have hsign : ∀ t : Fin (2 * n),
      ((if t = a then (-1 : ℝ) else 1) * (if t = b then -1 else 1) *
        (if t = c then -1 else 1) * (if t = d then -1 else 1) = -1) → g a b c d = 0 := by
    intro t ht
    let S4 : Finset (Fin (2 * n)) := {t, a, b, c, d}
    have hex : ∃ u : Fin (2 * n), u ∉ S4 := by
      by_contra hall
      have hc1 : (Finset.univ : Finset (Fin (2 * n))).card ≤ S4.card :=
        Finset.card_le_card fun u _ => Classical.not_not.mp fun hu => hall ⟨u, hu⟩
      have hc2 : S4.card ≤ 5 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
            (Nat.succ_le_succ Finset.card_le_two)))))
      simp only [Finset.card_univ, Fintype.card_fin] at hc1; omega
    obtain ⟨u, hu⟩ := hex
    simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    obtain ⟨Q, hQ⟩ := doubleSignSO (Ne.symm hu.1)
    have hinv := integral_haarSO_mul_left Q
      (fun V => conjOmega V a b * conjOmega V c d)
    have hflip : ∀ V : SOGroup (2 * n),
        conjOmega (Q * V) a b * conjOmega (Q * V) c d =
          -(conjOmega V a b * conjOmega V c d) := fun V => by
      have hconj : conjOmega (Q * V) = Q.1 * (conjOmega V * Q.1ᵀ) := by
        dsimp only [conjOmega]
        simp only [soGroup_mul_val, Matrix.transpose_mul, Matrix.mul_assoc]
      have hentry : ∀ p q : Fin (2 * n), p ≠ u → q ≠ u → (Q.1 * (conjOmega V * Q.1ᵀ)) p q =
          (if t = p then (-1 : ℝ) else 1) * (if t = q then -1 else 1) * conjOmega V p q := by
        intro p q hpu hqu
        rw [hQ, Matrix.diagonal_transpose]
        simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, hpu, hqu, or_false, eq_comm (a := t)]
        ring
      rw [hconj, hentry a b (Ne.symm hu.2.1) (Ne.symm hu.2.2.1),
        hentry c d (Ne.symm hu.2.2.2.1) (Ne.symm hu.2.2.2.2)]
      calc
        ((if t = a then (-1 : ℝ) else 1) * (if t = b then -1 else 1) * conjOmega V a b) *
            ((if t = c then -1 else 1) * (if t = d then -1 else 1) * conjOmega V c d)
            = ((if t = a then (-1 : ℝ) else 1) * (if t = b then -1 else 1) *
                (if t = c then -1 else 1) * (if t = d then -1 else 1)) *
                (conjOmega V a b * conjOmega V c d) := by ring
        _ = -(conjOmega V a b * conjOmega V c d) := by rw [ht, neg_one_mul]
    simp_rw [hflip, integral_neg] at hinv
    dsimp [g]; linarith
  have hsq : ∀ p q : Fin (2 * n), p ≠ q → g p q p q = 1 / ((2 * (n : ℝ)) - 1) := by
    intro p q hpq
    have hsame : ∀ r s : Fin (2 * n), r ≠ s → g r s r s = g p q p q := fun r s hrs => by
      classical
      let σ₁ : Equiv.Perm (Fin (2 * n)) := Equiv.swap p r
      let q' : Fin (2 * n) := σ₁ q
      have hq'r : q' ≠ r :=
        fun h => hpq (σ₁.injective (h.trans (Equiv.swap_apply_left p r).symm).symm)
      let τ : Equiv.Perm (Fin (2 * n)) := Equiv.swap q' s * σ₁
      have hτp : τ p = r := by
        simp only [τ, Equiv.Perm.mul_apply, σ₁, Equiv.swap_apply_left]
        exact Equiv.swap_apply_of_ne_of_ne hq'r.symm hrs
      have hτq : τ q = s := by simp [τ, q']
      have heven : ∃ τ' : Equiv.Perm (Fin (2 * n)),
          τ' p = r ∧ τ' q = s ∧ (permMat τ').det = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs1 | hs1
        · exact ⟨τ, hτp, hτq, by rw [permMat_det, hs1]; norm_num⟩
        · have hu1 : ∃ u : Fin (2 * n), u ∉ ({r, s} : Finset (Fin (2 * n))) := by
            by_contra hall
            have hc1 : (Finset.univ : Finset (Fin (2 * n))).card ≤
                ({r, s} : Finset (Fin (2 * n))).card :=
              Finset.card_le_card fun u _ => Classical.not_not.mp fun hu => hall ⟨u, hu⟩
            have hc2 : ({r, s} : Finset (Fin (2 * n))).card ≤ 2 := Finset.card_le_two
            simp only [Finset.card_univ, Fintype.card_fin] at hc1; omega
          obtain ⟨u, hu⟩ := hu1
          have hv1 : ∃ v : Fin (2 * n), v ∉ ({u, r, s} : Finset (Fin (2 * n))) := by
            by_contra hall
            have hc1 : (Finset.univ : Finset (Fin (2 * n))).card ≤
                ({u, r, s} : Finset (Fin (2 * n))).card :=
              Finset.card_le_card fun v _ => Classical.not_not.mp fun hv => hall ⟨v, hv⟩
            have hc2 : ({u, r, s} : Finset (Fin (2 * n))).card ≤ 3 :=
              (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
            simp only [Finset.card_univ, Fintype.card_fin] at hc1; omega
          obtain ⟨v, hv⟩ := hv1
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu hv
          refine ⟨Equiv.swap u v * τ, ?_, ?_, ?_⟩
          · simp only [Equiv.Perm.mul_apply, hτp]
            exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hu.1) (Ne.symm hv.2.1)
          · simp only [Equiv.Perm.mul_apply, hτq]
            exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hu.2) (Ne.symm hv.2.2)
          · rw [permMat_det, map_mul, Equiv.Perm.sign_swap (Ne.symm hv.1), hs1]; norm_num
      obtain ⟨τ', hτ'p, hτ'q, hτ'det⟩ := heven
      let Q : SOGroup (2 * n) := ⟨permMat τ', permMat_orth τ', hτ'det⟩
      have hinv := integral_haarSO_mul_left Q
        (fun V => conjOmega V p q * conjOmega V p q)
      have hentry : ∀ V : SOGroup (2 * n),
          conjOmega (Q * V) p q = conjOmega V r s := fun V => by
        have hconj : conjOmega (Q * V) = permMat τ' * conjOmega V * (permMat τ')ᵀ := by
          change (permMat τ' * V.1) * stdOmega n * (permMat τ' * V.1)ᵀ =
            permMat τ' * (V.1 * stdOmega n * V.1ᵀ) * (permMat τ')ᵀ
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        rw [hconj, permMat_conj_apply, hτ'p, hτ'q]
      simp_rw [hentry] at hinv
      exact hinv
    have hint : ∀ r s : Fin (2 * n),
        Integrable (fun V : SOGroup (2 * n) => conjOmega V r s * conjOmega V r s)
          (haarSO (2 * n)) := fun r s => by
      have hc : Continuous (fun V : SOGroup (2 * n) => conjOmega V r s * conjOmega V r s) := by
        simp only [conjOmega]; fun_prop
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have htot : ∑ r : Fin (2 * n), ∑ s : Fin (2 * n), g r s r s = 2 * (n : ℝ) := by
      calc
        ∑ r : Fin (2 * n), ∑ s : Fin (2 * n), g r s r s
            = ∫ V : SOGroup (2 * n),
                (∑ r : Fin (2 * n), ∑ s : Fin (2 * n), conjOmega V r s * conjOmega V r s)
                ∂haarSO (2 * n) := by
              rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hint r s]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [integral_finsetSum _ fun s _ => hint r s]
        _ = ∫ V : SOGroup (2 * n), ((conjOmega V)ᵀ * conjOmega V).trace ∂haarSO (2 * n) := by
              refine integral_congr_ae (Eventually.of_forall fun V => ?_)
              exact frobInner_eq_trace (conjOmega V) (conjOmega V)
        _ = 2 * (n : ℝ) := by
              simp_rw [conjOmega_orth, Matrix.trace_one, Fintype.card_fin]
              simp [Nat.cast_mul]
    have hcount : ∑ r : Fin (2 * n), ∑ s : Fin (2 * n), g r s r s =
        (2 * (n : ℝ)) * (2 * (n : ℝ) - 1) * g p q p q := by
      have hinner : ∀ r : Fin (2 * n),
          ∑ s : Fin (2 * n), g r s r s = (2 * (n : ℝ) - 1) * g p q p q := fun r => by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hdiagL r r r, zero_add]
        have hc : ∑ s ∈ Finset.univ.erase r, g r s r s =
            ∑ _s ∈ Finset.univ.erase r, g p q p q :=
          Finset.sum_congr rfl fun s hs => hsame r s (Finset.ne_of_mem_erase hs).symm
        rw [hc, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ r),
          Finset.card_fin]
        have h1 : 1 ≤ 2 * n := by omega
        rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      simp_rw [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_mul,
        Nat.cast_ofNat, ← mul_assoc]
    have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : (2 * (n : ℝ)) ≠ 0 := by linarith
    have h2 : (2 * (n : ℝ) - 1) ≠ 0 := by linarith
    rw [eq_div_iff h2]
    apply mul_left_cancel₀ h1
    linarith
  -- Case split on coincidences among `a, b, c, d`.
  change g a b c d = _
  by_cases hab : a = b
  · subst hab
    have heq : (if a = c ∧ a = d then (1 : ℝ) else 0) =
        (if a = d ∧ a = c then (1 : ℝ) else 0) := by
      by_cases h1 : a = c <;> by_cases h2 : a = d <;> simp [h1, h2]
    rw [hdiagL, heq, sub_self, zero_div]
  by_cases hcd : c = d
  · subst hcd
    have heq : (if a = c ∧ b = c then (1 : ℝ) else 0) =
        (if a = c ∧ b = c then (1 : ℝ) else 0) := rfl
    rw [hdiagR, sub_self, zero_div]
  by_cases hac : a = c
  · subst hac
    by_cases hbd : b = d
    · subst hbd
      have hnot : ¬ (a = b ∧ b = a) := fun h => hab h.1
      simp only [true_and, ↓reduceIte, hnot, sub_zero]
      exact hsq a b hab
    · rw [hsign b (by simp [Ne.symm hab, hbd])]
      have h1 : ¬ (a = d ∧ b = a) := fun h => hab h.2.symm
      simp [hbd, h1]
  · by_cases had : a = d
    · subst had
      by_cases hbc : b = c
      · subst hbc
        have hskew : ∀ V : SOGroup (2 * n), conjOmega V b a = -conjOmega V a b := fun V => by
          have h := congr_fun (congr_fun (conjOmega_transpose V) a) b
          simpa using h
        have hneg : g a b b a = -g a b a b := by
          change ∫ V, conjOmega V a b * conjOmega V b a ∂haarSO (2 * n) = _
          simp_rw [hskew, mul_neg, integral_neg]
          rfl
        simp only [hac, false_and, ↓reduceIte, true_and, zero_sub, neg_div]
        rw [← hsq a b hab, hneg]
      · rw [hsign b (by simp [Ne.symm hab, hbc])]; simp [hac, hbc]
    · rw [hsign a (by simp [hab, hac, had])]; simp [hac, had]

/-- Trace second-moment identity for `U(V) = V Ω Vᵀ`:
`𝔼[tr(U P Uᵀ Q)] = (tr(P) tr(Q) - tr(P Qᵀ)) / (2n - 1)` for all `P, Q ∈ M_{2n}(ℝ)`. -/
private lemma integral_trace_conjOmega_mul_transpose {n : ℕ} (hn : 3 ≤ n)
    (P Q : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    ∫ V : SOGroup (2 * n), (conjOmega V * P * (conjOmega V)ᵀ * Q).trace ∂haarSO (2 * n) =
      (P.trace * Q.trace - (P * Qᵀ).trace) / (2 * (n : ℝ) - 1) := by
  have hint : ∀ a b c d : Fin (2 * n),
      Integrable (fun V : SOGroup (2 * n) =>
        (P b c * Q d a) * (conjOmega V a b * conjOmega V d c)) (haarSO (2 * n)) := by
    intro a b c d
    have hc : Continuous (fun V : SOGroup (2 * n) =>
        (P b c * Q d a) * (conjOmega V a b * conjOmega V d c)) := by
      simp only [conjOmega]; fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hexp : ∀ V : SOGroup (2 * n),
      (conjOmega V * P * (conjOmega V)ᵀ * Q).trace =
        ∑ a, ∑ b, ∑ c, ∑ d, (P b c * Q d a) * (conjOmega V a b * conjOmega V d c) := fun V => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc
      ∑ d, ∑ c, ∑ b, conjOmega V a b * P b c * conjOmega V d c * Q d a
          = ∑ d, ∑ b, ∑ c, (P b c * Q d a) * (conjOmega V a b * conjOmega V d c) :=
            Finset.sum_congr rfl fun d _ => by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ b, ∑ c, ∑ d, (P b c * Q d a) * (conjOmega V a b * conjOmega V d c) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
  simp_rw [hexp]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => hint a b c d]
  simp_rw [integral_finsetSum _ fun b _ =>
    integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => hint _ b c d]
  simp_rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => hint _ _ c d]
  simp_rw [integral_finsetSum _ fun d _ => hint _ _ _ d]
  simp_rw [integral_const_mul, integral_conjOmega_entry_mul hn]
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  congr 1
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · calc
      ∑ a, ∑ b, ∑ c, ∑ d, P b c * Q d a * (if a = d ∧ b = c then (1 : ℝ) else 0)
          = ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), P b b * Q a a := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single a]
              · simp
              · intro d _ hda; simp [Ne.symm hda]
              · intro h; exact (h (Finset.mem_univ a)).elim
            · intro c _ hcb; simp [Ne.symm hcb]
            · intro h; exact (h (Finset.mem_univ b)).elim
      _ = P.trace * Q.trace := by
            simp only [Matrix.trace, Matrix.diag, Finset.sum_mul, Finset.mul_sum]
  · calc
      ∑ a, ∑ b, ∑ c, ∑ d, P b c * Q d a * (if a = c ∧ b = d then (1 : ℝ) else 0)
          = ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), P b a * Q b a := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single b]
              · simp
              · intro d _ hdb; simp [Ne.symm hdb]
              · intro h; exact (h (Finset.mem_univ b)).elim
            · intro c _ hca; simp [Ne.symm hca]
            · intro h; exact (h (Finset.mem_univ a)).elim
      _ = (P * Qᵀ).trace := Finset.sum_comm

/-! ### Weighted second-moment expectation lower bound -/

private noncomputable def weightedWidthFunc {n : ℕ} (q : ℕ)
    (J₀ W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (V : SOGroup (2 * n)) : ℝ :=
  sInf {r : ℝ | ∃ P : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ,
    IsOrthProjRank (2 * n) q P ∧ r = frobNorm (P * ((conjOmega V + J₀) * W))}

private lemma weightedWidthFunc_bddBelow {n q : ℕ}
    (J₀ W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (V : SOGroup (2 * n)) :
    BddBelow {r : ℝ | ∃ P : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ,
      IsOrthProjRank (2 * n) q P ∧ r = frobNorm (P * ((conjOmega V + J₀) * W))} :=
  ⟨0, fun _ ⟨_, _, hr⟩ => hr ▸ frobNorm_nonneg _⟩

private lemma weightedWidthFunc_nonneg {n q : ℕ}
    (J₀ W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (V : SOGroup (2 * n)) :
    0 ≤ weightedWidthFunc q J₀ W V := by
  by_cases hq : q ≤ 2 * n
  · obtain ⟨P₀, hP₀⟩ := isOrthProjRank_nonempty hq
    exact le_csInf ⟨_, P₀, hP₀, rfl⟩ fun _ ⟨_, _, hr⟩ => hr ▸ frobNorm_nonneg _
  · unfold weightedWidthFunc
    have hempty : {r : ℝ | ∃ P : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ,
        IsOrthProjRank (2 * n) q P ∧ r = frobNorm (P * ((conjOmega V + J₀) * W))} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨P, ⟨hPs, hPi, hPt⟩, _⟩
      have hle : P.trace ≤ (2 * (n : ℝ)) := by
        have h1 : ∀ i : Fin (2 * n), P i i ≤ 1 := fun i => by
          let ei : Fin (2 * n) → ℝ := Pi.single i 1
          have h2 := orthProj_contraction hPs hPi ei
          have h3 : dotProduct (P *ᵥ ei) (P *ᵥ ei) = P i i := by
            rw [dotProduct_mulVec_left, hPs, Matrix.mulVec_mulVec, hPi]
            simp [ei]
          have h4 : dotProduct ei ei = 1 := by simp [ei]
          linarith
        calc
          P.trace = ∑ i : Fin (2 * n), P i i := rfl
          _ ≤ ∑ _i : Fin (2 * n), (1 : ℝ) := Finset.sum_le_sum fun i _ => h1 i
          _ = 2 * (n : ℝ) := by simp [Nat.cast_mul]
      have hq' : (2 * (n : ℝ)) < (q : ℝ) := by
        have : 2 * n < q := by omega
        exact_mod_cast this
      linarith
    rw [hempty, Real.sInf_empty]

private lemma weightedWidthFunc_le_two_sqrt {n q : ℕ} (hqn : q ≤ n)
    (J₀ W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (_hWsym : Wᵀ = W)
    (hWcon : ∀ x, dotProduct (W *ᵥ x) (W *ᵥ x) ≤ dotProduct x x)
    (hJWcon : ∀ x, dotProduct ((J₀ * W) *ᵥ x) ((J₀ * W) *ᵥ x) ≤ dotProduct x x)
    (V : SOGroup (2 * n)) :
    weightedWidthFunc q J₀ W V ≤ 2 * Real.sqrt (n : ℝ) := by
  let P₀ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
    Matrix.diagonal fun i : Fin (2 * n) => if i.1 < q then 1 else 0
  have hq2 : q ≤ 2 * n := by omega
  have hcard : (Finset.univ.filter (fun i : Fin (2 * n) => i.1 < q)).card = q := by
    have heq : (Finset.univ.filter (fun i : Fin (2 * n) => i.1 < q)) =
        (Finset.univ : Finset (Fin q)).map
          ⟨fun j => ⟨j.1, lt_of_lt_of_le j.2 hq2⟩, fun a b h => Fin.ext (by simpa using h)⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hi => ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.2⟩
    rw [heq, Finset.card_map, Finset.card_fin]
  have hP₀ : IsOrthProjRank (2 * n) q P₀ := by
    refine ⟨Matrix.diagonal_transpose _, ?_, ?_⟩
    · rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> simp
    · simp only [P₀, Matrix.trace_diagonal, ← Finset.sum_filter]
      simp [hcard]
  have hle : weightedWidthFunc q J₀ W V ≤ frobNorm (P₀ * ((conjOmega V + J₀) * W)) :=
    csInf_le (weightedWidthFunc_bddBelow J₀ W V) ⟨P₀, hP₀, rfl⟩
  refine hle.trans ?_
  let M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := (conjOmega V + J₀) * W
  have hrow : ∀ i : Fin (2 * n), ∑ j : Fin (2 * n), (M i j) ^ 2 ≤ 4 := fun i => by
    let ei : Fin (2 * n) → ℝ := Pi.single i 1
    have hei : dotProduct ei ei = 1 := by simp [ei]
    let u : Fin (2 * n) → ℝ := (conjOmega V * W)ᵀ *ᵥ ei
    let v : Fin (2 * n) → ℝ := (J₀ * W)ᵀ *ᵥ ei
    have hMrow : (fun j => M i j) = u + v := by
      ext j
      change ((conjOmega V + J₀) * W) i j =
        ((conjOmega V * W)ᵀ *ᵥ ei) j + ((J₀ * W)ᵀ *ᵥ ei) j
      simp only [Matrix.mul_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply, ei, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hu : dotProduct u u ≤ 1 := by
      have hUW : ∀ x, dotProduct ((conjOmega V * W) *ᵥ x) ((conjOmega V * W) *ᵥ x) ≤
          dotProduct x x := fun x => by
        rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_left, Matrix.mulVec_mulVec,
          conjOmega_orth, Matrix.one_mulVec]
        exact hWcon x
      exact (transpose_contraction hUW ei).trans_eq hei
    have hv : dotProduct v v ≤ 1 := (transpose_contraction hJWcon ei).trans_eq hei
    have hcs : dotProduct u v ^ 2 ≤ dotProduct u u * dotProduct v v := by
      simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    have huv : dotProduct u v ≤ 1 := by
      have h1 : dotProduct u v ^ 2 ≤ 1 :=
        hcs.trans (mul_le_one₀ hu (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) hv)
      nlinarith
    calc
      ∑ j : Fin (2 * n), (M i j) ^ 2 = dotProduct (u + v) (u + v) := by
        rw [← hMrow]; simp [dotProduct, sq]
      _ = dotProduct u u + 2 * dotProduct u v + dotProduct v v := by
        simp [dotProduct_add, add_dotProduct, dotProduct_comm v u]; ring
      _ ≤ 4 := by linarith
  have hsq : frobNormSq (P₀ * M) ≤ 4 * (n : ℝ) := by
    rw [frobNormSq_eq_sum]
    calc
      ∑ i : Fin (2 * n), ∑ j : Fin (2 * n), ((P₀ * M) i j) ^ 2
          = ∑ i : Fin (2 * n), if i.1 < q then ∑ j : Fin (2 * n), (M i j) ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [P₀, Matrix.diagonal_mul]
            split_ifs <;> simp
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n) => i.1 < q),
            ∑ j : Fin (2 * n), (M i j) ^ 2 := (Finset.sum_filter _ _).symm
      _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 * n) => i.1 < q), (4 : ℝ) :=
            Finset.sum_le_sum fun i _ => hrow i
      _ = 4 * (q : ℝ) := by rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_comm]
      _ ≤ 4 * (n : ℝ) := by gcongr
  change Real.sqrt (frobNormSq (P₀ * M)) ≤ 2 * Real.sqrt (n : ℝ)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; linarith

private lemma weightedWidthFunc_lipschitz {n q : ℕ} (hq : q ≤ 2 * n)
    (J₀ W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (hWsym : Wᵀ = W)
    (hWcon : ∀ x, dotProduct (W *ᵥ x) (W *ᵥ x) ≤ dotProduct x x)
    (V₁ V₂ : SOGroup (2 * n)) :
    |weightedWidthFunc q J₀ W V₁ - weightedWidthFunc q J₀ W V₂| ≤
      2 * frobNorm (V₁.1 - V₂.1) := by
  have hhalf : ∀ A B : SOGroup (2 * n),
      weightedWidthFunc q J₀ W A - weightedWidthFunc q J₀ W B ≤ 2 * frobNorm (A.1 - B.1) := by
    intro A B
    obtain ⟨P₀, hP₀⟩ := isOrthProjRank_nonempty hq
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    refine le_csInf (s := {r : ℝ | ∃ P, IsOrthProjRank (2 * n) q P ∧
      r = frobNorm (P * ((conjOmega B + J₀) * W))}) ⟨_, P₀, hP₀, rfl⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    rw [sub_le_iff_le_add']
    have hA : weightedWidthFunc q J₀ W A ≤ frobNorm (P * ((conjOmega A + J₀) * W)) :=
      csInf_le (weightedWidthFunc_bddBelow J₀ W A) ⟨P, hP, rfl⟩
    have hdiff : frobNorm (P * ((conjOmega A + J₀) * W)) -
        frobNorm (P * ((conjOmega B + J₀) * W)) ≤ 2 * frobNorm (A.1 - B.1) := by
      have h1 := (le_abs_self _).trans
        (abs_frobNorm_sub_le (P * ((conjOmega A + J₀) * W)) (P * ((conjOmega B + J₀) * W)))
      have hsub : P * ((conjOmega A + J₀) * W) - P * ((conjOmega B + J₀) * W) =
          P * ((conjOmega A - conjOmega B) * W) := by
        rw [← mul_sub, ← sub_mul, add_sub_add_right_eq_sub]
      rw [hsub] at h1
      have h2 : frobNorm (P * ((conjOmega A - conjOmega B) * W)) ≤
          frobNorm ((conjOmega A - conjOmega B) * W) :=
        Real.sqrt_le_sqrt (frobNormSq_mul_contraction_left (orthProj_contraction hP.1 hP.2.1) _)
      have h3 : frobNorm ((conjOmega A - conjOmega B) * W) ≤
          frobNorm (conjOmega A - conjOmega B) :=
        Real.sqrt_le_sqrt (frobNormSq_mul_contraction_right _ (by simpa [hWsym] using hWcon))
      exact ((h1.trans h2).trans h3).trans (conjOmega_lipschitz A B)
    linarith
  rw [abs_sub_le_iff]
  exact ⟨hhalf V₁ V₂, (hhalf V₂ V₁).trans_eq (by rw [frobNorm_sub_comm])⟩

private lemma weightedWidthFunc_le_frobNorm_sub {n p q : ℕ} (hpq : p + q = 2 * n)
    (J₀ W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (hWsym : Wᵀ = W)
    (hWcon : ∀ x, dotProduct (W *ᵥ x) (W *ᵥ x) ≤ dotProduct x x)
    (V : SOGroup (2 * n)) {J R : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hR : conjOmega V + J = R)
    (hrank : Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin R)) ≤ p) :
    weightedWidthFunc q J₀ W V ≤ frobNorm (J - J₀) := by
  obtain ⟨P, hP, hPR⟩ := exists_orthProjRank_annihilating hpq hrank
  have h1 : weightedWidthFunc q J₀ W V ≤ frobNorm (P * ((conjOmega V + J₀) * W)) :=
    csInf_le (weightedWidthFunc_bddBelow J₀ W V) ⟨P, hP, rfl⟩
  have hid : P * ((conjOmega V + J₀) * W) = (P * (J₀ - J)) * W := by
    have hUJ : conjOmega V + J₀ = R + (J₀ - J) := by
      rw [← hR]; abel
    rw [← Matrix.mul_assoc, hUJ, mul_add, hPR, zero_add]
  rw [hid] at h1
  have h2 : frobNorm ((P * (J₀ - J)) * W) ≤ frobNorm (P * (J₀ - J)) :=
    Real.sqrt_le_sqrt (frobNormSq_mul_contraction_right _ (by simpa [hWsym] using hWcon))
  have h3 : frobNorm (P * (J₀ - J)) ≤ frobNorm (J₀ - J) :=
    Real.sqrt_le_sqrt (frobNormSq_mul_contraction_left (orthProj_contraction hP.1 hP.2.1) _)
  exact ((h1.trans h2).trans h3).trans_eq (frobNorm_sub_comm J₀ J)

/-- Uniform expectation lower bound: for all `n ≥ 20`, `p = n + n / 10`, `q = 2n - p`, and every
`J₀ ∈ M_{2n}(ℝ)`, the weighted singular-value functional satisfies `𝔼[f_{J₀}] ≥ √n / 16`. -/
private lemma integral_weightedWidthFunc_ge {n : ℕ} (hn : 20 ≤ n)
    (J₀ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    ∃ W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ,
      Wᵀ = W ∧
      (∀ x, dotProduct (W *ᵥ x) (W *ᵥ x) ≤ dotProduct x x) ∧
      Real.sqrt (n : ℝ) / 16 ≤
        ∫ V : SOGroup (2 * n), weightedWidthFunc (2 * n - (n + n / 10)) J₀ W V
          ∂haarSO (2 * n) := by
  obtain ⟨W, hWsym, hWSW, hWcon, hJWcon⟩ := exists_invSqrt_one_add_gram J₀
  refine ⟨W, hWsym, hWcon, ?_⟩
  let p : ℕ := n + n / 10
  let q : ℕ := 2 * n - p
  have hpq : p + q = 2 * n := by omega
  have hqn : q ≤ n := by omega
  have hq2 : q ≤ 2 * n := by omega
  have hn1 : 3 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  let f : SOGroup (2 * n) → ℝ := weightedWidthFunc q J₀ W
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro V₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    let m : ℕ := 2 * n
    have hm_pos : (0 : ℝ) < (2 * (m : ℝ) + 1) := by positivity
    refine ⟨ε / (2 * (m : ℝ) + 1), div_pos hε hm_pos, fun V hV => ?_⟩
    rw [Real.dist_eq]
    have hentry : ∀ i j : Fin (2 * n), |V.1 i j - V₀.1 i j| ≤ ε / (2 * (m : ℝ) + 1) := by
      intro i j
      exact (soGroup_entry_sub_le_dist V V₀ i j).trans hV.le
    have hfrob : frobNorm (V.1 - V₀.1) ≤ (m : ℝ) * (ε / (2 * (m : ℝ) + 1)) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [frobNormSq_eq_sum]
      calc
        ∑ i : Fin (2 * n), ∑ j : Fin (2 * n), (V.1 i j - V₀.1 i j) ^ 2
            ≤ ∑ _i : Fin (2 * n), ∑ _j : Fin (2 * n), (ε / (2 * (m : ℝ) + 1)) ^ 2 :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                have hij := hentry i j
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) hij 2
        _ = ((m : ℝ) * (ε / (2 * (m : ℝ) + 1))) ^ 2 := by
              simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, m, Nat.cast_mul,
                Nat.cast_ofNat]
              ring
    have hlip := (weightedWidthFunc_lipschitz hq2 J₀ W hWsym hWcon V V₀).trans
      (mul_le_mul_of_nonneg_left hfrob zero_le_two)
    have hlt : 2 * ((m : ℝ) * (ε / (2 * (m : ℝ) + 1))) < ε := by
      rw [← mul_assoc, mul_div_assoc', div_lt_iff₀ hm_pos]
      linarith
    exact lt_of_le_of_lt hlip hlt
  have hf_int : Integrable f (haarSO (2 * n)) :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf2_int : Integrable (fun V => (f V) ^ 2) (haarSO (2 * n)) :=
    (hf_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- Define `D(V) = A(V) - I = S(V) + S(V)ᵀ` with `S(V) = W J₀ᵀ U(V) W`.
  let X : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := W * J₀ᵀ
  let S : SOGroup (2 * n) → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
    fun V => X * conjOmega V * W
  let A : SOGroup (2 * n) → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
    fun V => (((conjOmega V + J₀) * W)ᵀ * ((conjOmega V + J₀) * W))
  have hA_eq : ∀ V : SOGroup (2 * n), A V = 1 + (S V + (S V)ᵀ) := fun V => by
    have hSt : (S V)ᵀ = W * (conjOmega V)ᵀ * J₀ * W := by
      simp only [S, X, Matrix.transpose_mul, Matrix.transpose_transpose, hWsym, Matrix.mul_assoc]
    calc
      A V = W * (1 + J₀ᵀ * J₀) * W + (S V + (S V)ᵀ) := by
            rw [← conjOmega_orth V, hSt]
            simp only [A, S, X, Matrix.transpose_mul, Matrix.transpose_add, hWsym,
              mul_add, add_mul, Matrix.mul_assoc]
            abel
      _ = 1 + (S V + (S V)ᵀ) := by rw [hWSW]
  have hE_trS : ∫ V : SOGroup (2 * n), (S V).trace ∂haarSO (2 * n) = 0 := by
    have hexp : ∀ V : SOGroup (2 * n),
        (S V).trace = ∑ a, ∑ b, (W * X) b a * conjOmega V a b := fun V => by
      rw [show S V = X * (conjOmega V * W) by simp [S, Matrix.mul_assoc],
        Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm (conjOmega V)]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [Finset.sum_comm]
    have hint : ∀ a b : Fin (2 * n),
        Integrable (fun V : SOGroup (2 * n) => (W * X) b a * conjOmega V a b)
          (haarSO (2 * n)) := fun a b => by
      have hc : Continuous (fun V : SOGroup (2 * n) => (W * X) b a * conjOmega V a b) := by
        simp only [conjOmega]; fun_prop
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp_rw [hexp]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b]
    simp_rw [integral_finsetSum _ fun b _ => hint _ b, integral_const_mul,
      integral_conjOmega_entry hn2, mul_zero, Finset.sum_const_zero]
  have htrA_int : Integrable (fun V => (A V).trace) (haarSO (2 * n)) := by
    have hc : Continuous (fun V => (A V).trace) := by simp only [A, conjOmega]; fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have htrA2_int : Integrable (fun V => (A V * A V).trace) (haarSO (2 * n)) := by
    have hc : Continuous (fun V => (A V * A V).trace) := by simp only [A, conjOmega]; fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hE_trA : ∫ V : SOGroup (2 * n), (A V).trace ∂haarSO (2 * n) = 2 * (n : ℝ) := by
    have h1 : ∀ V, (A V).trace = 2 * (n : ℝ) + 2 * (S V).trace := fun V => by
      rw [hA_eq V, Matrix.trace_add, Matrix.trace_add, Matrix.trace_transpose, Matrix.trace_one,
        Fintype.card_fin]
      simp [Nat.cast_mul]; ring
    have hSint : Integrable (fun V => (S V).trace) (haarSO (2 * n)) := by
      have hc : Continuous (fun V => (S V).trace) := by simp only [S, conjOmega]; fun_prop
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp_rw [h1]
    rw [integral_add (integrable_const _) (hSint.const_mul 2),
      integral_const_mul (2 : ℝ) (fun V => (S V).trace), hE_trS]
    simp
  -- Second moment: `𝔼[tr(A(V)²)] ≤ 3n + 2`.
  have hE_trA2 : ∫ V : SOGroup (2 * n), (A V * A V).trace ∂haarSO (2 * n) ≤
      3 * (n : ℝ) + 2 := by
    let P₁ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := W * W
    let Q₁ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := Xᵀ * X
    let P₂ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := W * X
    have hpoint : ∀ V, (A V * A V).trace =
        2 * (n : ℝ) + 4 * (S V).trace +
          2 * (conjOmega V * P₁ * (conjOmega V)ᵀ * Q₁).trace -
          2 * (conjOmega V * P₂ * (conjOmega V)ᵀ * P₂).trace := fun V => by
      have hA2 : (A V * A V).trace =
          (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ).trace + 4 * (S V).trace +
            2 * (S V * (S V)ᵀ).trace + 2 * (S V * S V).trace := by
        rw [hA_eq V]
        simp only [add_mul, mul_add, one_mul, mul_one, Matrix.trace_add, Matrix.trace_transpose]
        have hcomm : ((S V)ᵀ * S V).trace = (S V * (S V)ᵀ).trace := Matrix.trace_mul_comm _ _
        have hsqt : ((S V)ᵀ * (S V)ᵀ).trace = (S V * S V).trace := by
          rw [← Matrix.transpose_mul, Matrix.trace_transpose]
        linarith
      have h1 : (S V * (S V)ᵀ).trace = (conjOmega V * P₁ * (conjOmega V)ᵀ * Q₁).trace := by
        have ha : S V * (S V)ᵀ = X * (conjOmega V * P₁ * (conjOmega V)ᵀ * Xᵀ) := by
          simp only [S, P₁, Matrix.transpose_mul, hWsym, Matrix.mul_assoc]
        rw [ha, Matrix.trace_mul_comm]
        simp only [Q₁, Matrix.mul_assoc]
      have h2 : (S V * S V).trace = -(conjOmega V * P₂ * (conjOmega V)ᵀ * P₂).trace := by
        have hU : conjOmega V = -(conjOmega V)ᵀ := by
          rw [conjOmega_transpose, neg_neg]
        calc
          (S V * S V).trace = (conjOmega V * P₂ * conjOmega V * P₂).trace := by
            have ha : S V * S V = X * (conjOmega V * P₂ * conjOmega V * W) := by
              simp only [S, P₂, Matrix.mul_assoc]
            rw [ha, Matrix.trace_mul_comm]
            simp only [P₂, Matrix.mul_assoc]
          _ = -(conjOmega V * P₂ * (conjOmega V)ᵀ * P₂).trace := by
            conv_lhs => rw [show conjOmega V * P₂ * conjOmega V * P₂ =
              conjOmega V * P₂ * (-(conjOmega V)ᵀ) * P₂ by rw [← hU]]
            simp [mul_neg, neg_mul]
      have hone : (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ).trace = 2 * (n : ℝ) := by
        simp [Matrix.trace_one, Nat.cast_mul]
      linarith
    have hSint : Integrable (fun V => (S V).trace) (haarSO (2 * n)) := by
      have hc : Continuous (fun V => (S V).trace) := by simp only [S, conjOmega]; fun_prop
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hI1 : Integrable (fun V => (conjOmega V * P₁ * (conjOmega V)ᵀ * Q₁).trace)
        (haarSO (2 * n)) := by
      have hc : Continuous (fun V => (conjOmega V * P₁ * (conjOmega V)ᵀ * Q₁).trace) := by
        simp only [conjOmega]; fun_prop
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hI2 : Integrable (fun V => (conjOmega V * P₂ * (conjOmega V)ᵀ * P₂).trace)
        (haarSO (2 * n)) := by
      have hc : Continuous (fun V => (conjOmega V * P₂ * (conjOmega V)ᵀ * P₂).trace) := by
        simp only [conjOmega]; fun_prop
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have heval : ∫ V, (A V * A V).trace ∂haarSO (2 * n) =
        2 * (n : ℝ) + (2 / (2 * (n : ℝ) - 1)) *
          (P₁.trace * Q₁.trace - (P₁ * Q₁ᵀ).trace + (P₂ * P₂ᵀ).trace - P₂.trace ^ 2) := by
      have h12 : Integrable (fun V => 2 * (n : ℝ) + 4 * (S V).trace) (haarSO (2 * n)) :=
        (integrable_const _).add (hSint.const_mul 4)
      have h123 : Integrable (fun V => 2 * (n : ℝ) + 4 * (S V).trace +
          2 * (conjOmega V * P₁ * (conjOmega V)ᵀ * Q₁).trace) (haarSO (2 * n)) :=
        h12.add (hI1.const_mul 2)
      simp_rw [hpoint]
      rw [integral_sub h123 (hI2.const_mul 2), integral_add h12 (hI1.const_mul 2),
        integral_add (integrable_const _) (hSint.const_mul 4),
        integral_const_mul (4 : ℝ) _, hE_trS]
      rw [show (∫ a, 2 * (conjOmega a * P₁ * (conjOmega a)ᵀ * Q₁).trace ∂haarSO (2 * n)) =
            2 * ∫ a, (conjOmega a * P₁ * (conjOmega a)ᵀ * Q₁).trace ∂haarSO (2 * n) from
            integral_const_mul 2 _,
          show (∫ a, 2 * (conjOmega a * P₂ * (conjOmega a)ᵀ * P₂).trace ∂haarSO (2 * n)) =
            2 * ∫ a, (conjOmega a * P₂ * (conjOmega a)ᵀ * P₂).trace ∂haarSO (2 * n) from
            integral_const_mul 2 _,
          integral_trace_conjOmega_mul_transpose hn1 P₁ Q₁,
          integral_trace_conjOmega_mul_transpose hn1 P₂ P₂]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      ring
    -- Elementary trace inequalities:
    -- (1) `P₁.trace + Q₁.trace = 2n`, so `P₁.trace * Q₁.trace ≤ n²`;
    -- (2) `(P₁ * Q₁ᵀ).trace = ‖W J₀ᵀ W‖_F² ≥ 0`;
    -- (3) `(P₂ * P₂ᵀ).trace = tr(W² - W⁴) ≤ (2n) / 4 = n / 2`.
    have hsumPQ : P₁.trace + Q₁.trace = 2 * (n : ℝ) := by
      have h1 : Q₁.trace = (W * (J₀ᵀ * J₀) * W).trace := by
        have ha : Q₁ = (J₀ * W) * (W * J₀ᵀ) := by
          simp only [Q₁, X, Matrix.transpose_mul, Matrix.transpose_transpose, hWsym,
            Matrix.mul_assoc]
        rw [ha, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      rw [h1, ← Matrix.trace_add]
      have h2 : P₁ + W * (J₀ᵀ * J₀) * W = W * (1 + J₀ᵀ * J₀) * W := by
        simp [P₁, mul_add, add_mul, Matrix.mul_assoc]
      rw [h2, hWSW, Matrix.trace_one, Fintype.card_fin]
      simp [Nat.cast_mul]
    have hprodPQ : P₁.trace * Q₁.trace ≤ (n : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (P₁.trace - Q₁.trace)]
    have hPQ_nn : 0 ≤ (P₁ * Q₁ᵀ).trace := by
      let B : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := W * J₀ᵀ * W
      have h1 : (P₁ * Q₁ᵀ).trace = frobNormSq B := by
        rw [frobNormSq_eq_trace]
        have hQt : Q₁ᵀ = Q₁ := by
          simp only [Q₁, Matrix.transpose_mul, Matrix.transpose_transpose]
        have ha : P₁ * Q₁ = W * (W * (J₀ * (W * (W * J₀ᵀ)))) := by
          simp only [P₁, Q₁, X, Matrix.transpose_mul, Matrix.transpose_transpose, hWsym,
            Matrix.mul_assoc]
        rw [hQt, ha, Matrix.trace_mul_comm]
        simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, hWsym, Matrix.mul_assoc]
      rw [h1]
      exact frobNormSq_nonneg B
    have hP2_le : (P₂ * P₂ᵀ).trace ≤ (n : ℝ) / 2 := by
      have hP1sym : P₁.IsHermitian := by
        change P₁ᵀ = P₁
        simp [P₁, Matrix.transpose_mul, hWsym]
      have hid : (P₂ * P₂ᵀ).trace = (P₁ - P₁ * P₁).trace := by
        have hWJ : W * (J₀ᵀ * J₀) * W = 1 - P₁ := by
          have h : P₁ + W * (J₀ᵀ * J₀) * W = 1 := by
            rw [← hWSW]; simp [P₁, mul_add, add_mul, Matrix.mul_assoc]
          exact eq_sub_of_add_eq' h
        have h1 : (P₂ * P₂ᵀ).trace = (W * (W * (J₀ᵀ * J₀) * W) * W).trace := by
          simp only [P₂, X, Matrix.transpose_mul, Matrix.transpose_transpose, hWsym,
            Matrix.mul_assoc]
        rw [h1, hWJ]
        simp [P₁, mul_sub, sub_mul, Matrix.mul_assoc]
      let U₁ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := hP1sym.eigenvectorUnitary
      obtain ⟨hU1, _, hsp⟩ := hermitian_spectral_real hP1sym
      have hsq : (P₁ * P₁).trace = ∑ i : Fin (2 * n), (hP1sym.eigenvalues i) ^ 2 := by
        have h2 : P₁ * P₁ =
            U₁ * Matrix.diagonal (fun i => (hP1sym.eigenvalues i) ^ 2) * U₁ᵀ := by
          have hsp' : P₁ = U₁ * Matrix.diagonal hP1sym.eigenvalues * U₁ᵀ := hsp
          calc
            P₁ * P₁ = U₁ * (Matrix.diagonal hP1sym.eigenvalues * ((U₁ᵀ * U₁) *
                Matrix.diagonal hP1sym.eigenvalues)) * U₁ᵀ := by
                  conv_lhs => rw [hsp']
                  simp only [Matrix.mul_assoc]
            _ = _ := by rw [hU1, one_mul, Matrix.diagonal_mul_diagonal]; simp [sq]
        rw [h2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU1, one_mul, Matrix.trace_diagonal]
      rw [hid, Matrix.trace_sub, hP1sym.trace_eq_sum_eigenvalues, hsq, ← Finset.sum_sub_distrib]
      calc
        ∑ i : Fin (2 * n), (hP1sym.eigenvalues i - (hP1sym.eigenvalues i) ^ 2)
            ≤ ∑ _i : Fin (2 * n), (1 / 4 : ℝ) :=
              Finset.sum_le_sum fun i _ => by
                nlinarith [sq_nonneg (hP1sym.eigenvalues i - 1 / 2)]
        _ = (n : ℝ) / 2 := by simp [Nat.cast_mul]; ring
    have hn' : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hden : 0 < 2 * (n : ℝ) - 1 := by linarith
    have hcoeff : 0 ≤ 2 / (2 * (n : ℝ) - 1) := by positivity
    have hinner : P₁.trace * Q₁.trace - (P₁ * Q₁ᵀ).trace + (P₂ * P₂ᵀ).trace - P₂.trace ^ 2 ≤
        (n : ℝ) ^ 2 + (n : ℝ) / 2 := by
      nlinarith [sq_nonneg P₂.trace]
    have hstep : ∫ V, (A V * A V).trace ∂haarSO (2 * n) ≤
        2 * (n : ℝ) + (2 / (2 * (n : ℝ) - 1)) * ((n : ℝ) ^ 2 + (n : ℝ) / 2) := by
      rw [heval]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hinner hcoeff) _
    refine hstep.trans ?_
    have hq : (2 / (2 * (n : ℝ) - 1)) * ((n : ℝ) ^ 2 + (n : ℝ) / 2) ≤ (n : ℝ) + 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]; nlinarith
    linarith
  -- Apply Ky Fan + Cauchy-Schwarz + Jensen to deduce `𝔼[f²] ≥ n / 8`, hence `𝔼[f] ≥ √n / 16`.
  have hpoint_ky : ∀ V : SOGroup (2 * n),
      (A V).trace - Real.sqrt ((p : ℝ) * (A V * A V).trace) ≤ (f V) ^ 2 := fun V => by
    by_cases hpos : 0 ≤ (A V).trace - Real.sqrt ((p : ℝ) * (A V * A V).trace)
    · have hle : Real.sqrt ((A V).trace - Real.sqrt ((p : ℝ) * (A V * A V).trace)) ≤ f V := by
        obtain ⟨P₀, hP₀⟩ := isOrthProjRank_nonempty hq2
        refine le_csInf ⟨_, P₀, hP₀, rfl⟩ ?_
        rintro _ ⟨P, hP, rfl⟩
        exact Real.sqrt_le_sqrt (kyFan_frobNormSq_ge hpq ((conjOmega V + J₀) * W) hP)
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      rwa [Real.sq_sqrt hpos] at hsq
    · exact (le_of_lt (lt_of_not_ge hpos)).trans (sq_nonneg (f V))
  have hsqrt_int : Integrable (fun V => Real.sqrt ((p : ℝ) * (A V * A V).trace))
      (haarSO (2 * n)) := by
    have hc : Continuous (fun V => Real.sqrt ((p : ℝ) * (A V * A V).trace)) := by
      simp only [A, conjOmega]; fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hjensen : ∫ V, Real.sqrt ((p : ℝ) * (A V * A V).trace) ∂haarSO (2 * n) ≤
      Real.sqrt ((p : ℝ) * ∫ V, (A V * A V).trace ∂haarSO (2 * n)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : (∫ V, Real.sqrt ((p : ℝ) * (A V * A V).trace) ∂haarSO (2 * n)) ^ 2 ≤
        ∫ V, (Real.sqrt ((p : ℝ) * (A V * A V).trace)) ^ 2 ∂haarSO (2 * n) := by
      have hvar : 0 ≤ ∫ V, (Real.sqrt ((p : ℝ) * (A V * A V).trace) -
          ∫ U, Real.sqrt ((p : ℝ) * (A U * A U).trace) ∂haarSO (2 * n)) ^ 2 ∂haarSO (2 * n) :=
        integral_nonneg fun _ => sq_nonneg _
      let c : ℝ := ∫ U, Real.sqrt ((p : ℝ) * (A U * A U).trace) ∂haarSO (2 * n)
      have hsq_int : Integrable (fun V => (Real.sqrt ((p : ℝ) * (A V * A V).trace)) ^ 2)
          (haarSO (2 * n)) := by
        have hc : Continuous (fun V => (Real.sqrt ((p : ℝ) * (A V * A V).trace)) ^ 2) := by
          simp only [A, conjOmega]; fun_prop
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hexp : ∫ V, (Real.sqrt ((p : ℝ) * (A V * A V).trace) - c) ^ 2 ∂haarSO (2 * n) =
          (∫ V, (Real.sqrt ((p : ℝ) * (A V * A V).trace)) ^ 2 ∂haarSO (2 * n)) - c ^ 2 := by
        have hsub : ∀ V, (Real.sqrt ((p : ℝ) * (A V * A V).trace) - c) ^ 2 =
            (Real.sqrt ((p : ℝ) * (A V * A V).trace)) ^ 2 -
              (2 * c) * Real.sqrt ((p : ℝ) * (A V * A V).trace) + c ^ 2 := fun _ => by ring
        have h12 : Integrable (fun V => (Real.sqrt ((p : ℝ) * (A V * A V).trace)) ^ 2 -
            (2 * c) * Real.sqrt ((p : ℝ) * (A V * A V).trace)) (haarSO (2 * n)) :=
          hsq_int.sub (hsqrt_int.const_mul _)
        simp_rw [hsub]
        rw [integral_add h12 (integrable_const _),
          integral_sub hsq_int (hsqrt_int.const_mul _),
          integral_const_mul (2 * c) (fun V => Real.sqrt ((p : ℝ) * (A V * A V).trace))]
        simp only [c, integral_const, probReal_univ, smul_eq_mul, one_mul]
        ring
      change c ^ 2 ≤ _
      linarith
    refine h1.trans ?_
    have hnn : ∀ V, 0 ≤ (p : ℝ) * (A V * A V).trace := fun V => by
      refine mul_nonneg (Nat.cast_nonneg p) ?_
      have hsym : (A V)ᵀ = A V := by simp [A, Matrix.transpose_mul]
      have htr : (A V * A V).trace = frobNormSq (A V) := by
        rw [frobNormSq_eq_trace, hsym]
      rw [htr]; exact frobNormSq_nonneg _
    have h2 : ∫ V, (Real.sqrt ((p : ℝ) * (A V * A V).trace)) ^ 2 ∂haarSO (2 * n) =
        (p : ℝ) * ∫ V, (A V * A V).trace ∂haarSO (2 * n) := by
      simp_rw [Real.sq_sqrt (hnn _)]
      exact integral_const_mul _ _
    exact h2.le
  have hEf2 : (n : ℝ) / 8 ≤ ∫ V, (f V) ^ 2 ∂haarSO (2 * n) := by
    have h1 : (∫ V, (A V).trace - Real.sqrt ((p : ℝ) * (A V * A V).trace) ∂haarSO (2 * n)) ≤
        ∫ V, (f V) ^ 2 ∂haarSO (2 * n) :=
      integral_mono_ae (htrA_int.sub hsqrt_int) hf2_int (Eventually.of_forall hpoint_ky)
    rw [integral_sub htrA_int hsqrt_int, hE_trA] at h1
    have hp_le : (p : ℝ) ≤ (11 / 10 : ℝ) * (n : ℝ) := by
      have hnat : 10 * p ≤ 11 * n := by omega
      have hreal : (10 : ℝ) * (p : ℝ) ≤ 11 * (n : ℝ) := by exact_mod_cast hnat
      linarith
    have hn' : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsqrt_le : Real.sqrt ((p : ℝ) * ∫ V, (A V * A V).trace ∂haarSO (2 * n)) ≤
        (15 / 8 : ℝ) * (n : ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hmul : (p : ℝ) * ∫ V, (A V * A V).trace ∂haarSO (2 * n) ≤
          ((11 / 10 : ℝ) * (n : ℝ)) * (3 * (n : ℝ) + 2) := by
        have h32 : 0 ≤ 3 * (n : ℝ) + 2 := by linarith
        exact (mul_le_mul_of_nonneg_left hE_trA2 (Nat.cast_nonneg p)).trans
          (mul_le_mul_of_nonneg_right hp_le h32)
      refine hmul.trans ?_
      nlinarith
    linarith [hjensen]
  have hEf : (2 * Real.sqrt (n : ℝ)) * ∫ V, f V ∂haarSO (2 * n) ≥
      ∫ V, (f V) ^ 2 ∂haarSO (2 * n) := by
    rw [← integral_const_mul]
    refine integral_mono_ae hf2_int (hf_int.const_mul _) (Eventually.of_forall fun V => ?_)
    have hnn : 0 ≤ f V := weightedWidthFunc_nonneg J₀ W V
    have hub : f V ≤ 2 * Real.sqrt (n : ℝ) :=
      weightedWidthFunc_le_two_sqrt hqn J₀ W hWsym hWcon hJWcon V
    change f V ^ 2 ≤ (2 * Real.sqrt (n : ℝ)) * f V
    rw [sq]; exact mul_le_mul_of_nonneg_right hub hnn
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hn_eq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
    (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
  nlinarith

/-! ### Self-contained Haar concentration on `SO(m)` (`m ≥ 4`) -/

/-- Predicate asserting that `g : SO(m) → ℝ` is continuous and has continuous skew-symmetric
left-invariant Lie-algebra gradient `D : SO(m) → M_m(ℝ)`. -/
private def HasSOGrad {m : ℕ} (g : SOGroup m → ℝ)
    (D : SOGroup m → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  Continuous g ∧
  Continuous D ∧
  (∀ V : SOGroup m, (D V)ᵀ = -D V) ∧
  ∀ (γ : ℝ → SOGroup m) (t₀ : ℝ) (X : Matrix (Fin m) (Fin m) ℝ),
    Xᵀ = -X →
    (∀ i j : Fin m, HasDerivAt (fun t => (γ t).1 i j) ((X * (γ t₀).1) i j) t₀) →
    HasDerivAt (fun t => g (γ t)) (frobInner (D (γ t₀)) X) t₀

private lemma hasSOGrad_sub_const {m : ℕ} {g : SOGroup m → ℝ}
    {D : SOGroup m → Matrix (Fin m) (Fin m) ℝ} (hg : HasSOGrad g D) (c : ℝ) :
    HasSOGrad (fun V => g V - c) D :=
  ⟨hg.1.sub continuous_const, hg.2.1, hg.2.2.1,
    fun γ t₀ X hX hγ => (hg.2.2.2 γ t₀ X hX hγ).sub_const c⟩

private lemma hasSOGrad_finset_sum {m : ℕ} {N : ℕ} {g : ℕ → SOGroup m → ℝ}
    {D : ℕ → SOGroup m → Matrix (Fin m) (Fin m) ℝ}
    (hg : ∀ k < N, HasSOGrad (g k) (D k)) :
    HasSOGrad (fun V => ∑ k ∈ Finset.range N, g k V)
      (fun V => ∑ k ∈ Finset.range N, D k V) := by
  induction N with
  | zero =>
      refine ⟨continuous_const, continuous_const, fun _ => by simp, fun _ _ _ _ _ => ?_⟩
      simpa [frobInner] using hasDerivAt_const _ (0 : ℝ)
  | succ N ih =>
      have hprev := ih (fun k hk => hg k (Nat.lt_succ_of_lt hk))
      have hlast := hg N (Nat.lt_succ_self N)
      simp_rw [Finset.sum_range_succ]
      refine ⟨hprev.1.add hlast.1, hprev.2.1.add hlast.2.1, fun V => ?_, fun γ t₀ X hX hγ => ?_⟩
      · rw [Matrix.transpose_add, hprev.2.2.1 V, hlast.2.2.1 V, neg_add]
      · rw [frobInner_add_left]
        exact (hprev.2.2.2 γ t₀ X hX hγ).add (hlast.2.2.2 γ t₀ X hX hγ)

/-- Elementary skew-symmetric generator `E_{ij} - E_{ji}` of Givens rotations in `SO(m)`. -/
private def skewGen {m : ℕ} (i j : Fin m) : Matrix (Fin m) (Fin m) ℝ :=
  fun a b => (if a = i ∧ b = j then 1 else 0) - (if a = j ∧ b = i then 1 else 0)

private lemma skewGen_transpose {m : ℕ} (i j : Fin m) :
    (skewGen i j)ᵀ = -skewGen i j := by
  ext a b; simp [skewGen, and_comm]

private lemma frobNormSq_skewGen {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    frobNormSq (skewGen i j) = 2 := by
  rw [frobNormSq_eq_sum]
  have hrow : ∀ a : Fin m, ∑ b : Fin m, (skewGen i j a b) ^ 2 =
      (if a = i then 1 else 0) + (if a = j then 1 else 0) := fun a => by
    by_cases hai : a = i
    · subst hai
      rw [Finset.sum_eq_single j]
      · simp [skewGen, hij, Ne.symm hij]
      · intro b _ hbj; simp [skewGen, hij, hbj]
      · intro h; exact (h (Finset.mem_univ j)).elim
    · by_cases haj : a = j
      · subst haj
        rw [Finset.sum_eq_single i]
        · simp [skewGen, hij, Ne.symm hij]
        · intro b _ hbi; simp [skewGen, Ne.symm hij, hbi]
        · intro h; exact (h (Finset.mem_univ i)).elim
      · simp [skewGen, hai, haj]
  simp_rw [hrow, Finset.sum_add_distrib]
  simp
  norm_num

/-- Givens rotation in the `(i, j)`-plane (`i ≠ j`) by angle `θ`. -/
private noncomputable def givensMat {m : ℕ} (i j : Fin m) (θ : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun a b =>
    if a = i ∧ b = i then Real.cos θ
    else if a = j ∧ b = j then Real.cos θ
    else if a = i ∧ b = j then -Real.sin θ
    else if a = j ∧ b = i then Real.sin θ
    else if a = b then 1
    else 0

private lemma givensMat_zero {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    givensMat i j 0 = 1 := by
  ext a b
  simp only [givensMat, Real.cos_zero, Real.sin_zero, neg_zero, Matrix.one_apply]
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    by_cases hbi : b = i <;> by_cases hbj : b = j <;>
    by_cases hab : a = b <;> simp_all

private lemma givensMat_transpose {m : ℕ} {i j : Fin m} (hij : i ≠ j) (θ : ℝ) :
    (givensMat i j θ)ᵀ = givensMat i j (-θ) := by
  ext a b
  simp only [Matrix.transpose_apply, givensMat, Real.cos_neg, Real.sin_neg, neg_neg]
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    by_cases hbi : b = i <;> by_cases hbj : b = j <;>
    by_cases hab : a = b <;> simp_all [eq_comm]

private lemma givensMat_add {m : ℕ} {i j : Fin m} (hij : i ≠ j) (θ φ : ℝ) :
    givensMat i j θ * givensMat i j φ = givensMat i j (θ + φ) := by
  ext a b
  rw [Matrix.mul_apply]
  have hpair : ({i, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
  by_cases ha : a = i ∨ a = j
  · have hzero : ∀ k : Fin m, k ∉ ({i, j} : Finset (Fin m)) →
        givensMat i j θ a k * givensMat i j φ k b = 0 := fun k hk => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rcases ha with rfl | rfl <;>
        simp [givensMat, hij, Ne.symm hij, hk.1, hk.2, Ne.symm hk.1, Ne.symm hk.2]
    rw [← Finset.sum_subset hpair (fun k _ hk => hzero k hk), Finset.sum_pair hij]
    rcases ha with rfl | rfl
    · by_cases hbi : b = a
      · subst hbi; simp [givensMat, hij, Ne.symm hij, Real.cos_add]; ring
      · by_cases hbj : b = j
        · subst hbj; simp [givensMat, hij, Ne.symm hij, Real.sin_add]
        · simp only [givensMat, hbi, hbj, Ne.symm hbi, Ne.symm hbj, hij, hij.symm,
            and_self, and_false, false_and, ↓reduceIte, mul_zero, add_zero]
    · by_cases hbi : b = i
      · subst hbi; simp [givensMat, hij, Ne.symm hij, Real.sin_add]
      · by_cases hbj : b = a
        · subst hbj; simp [givensMat, hij, Ne.symm hij, Real.cos_add]; ring
        · simp only [givensMat, hbi, hbj, Ne.symm hbi, Ne.symm hbj, hij, hij.symm,
            and_self, and_false, false_and, ↓reduceIte, mul_zero, add_zero]
  · simp only [not_or] at ha
    rw [Finset.sum_eq_single a]
    · by_cases hbi : b = i
      · subst b; simp [givensMat, ha.1, ha.2]
      · by_cases hbj : b = j
        · subst b; simp [givensMat, ha.1, ha.2]
        · simp [givensMat, ha.1, ha.2, hbi, hbj]
    · intro k _ hka
      simp [givensMat, ha.1, ha.2, Ne.symm hka]
    · intro h; exact (h (Finset.mem_univ a)).elim

private lemma givensMat_orth {m : ℕ} {i j : Fin m} (hij : i ≠ j) (θ : ℝ) :
    (givensMat i j θ)ᵀ * givensMat i j θ = 1 := by
  rw [givensMat_transpose hij, givensMat_add hij, neg_add_cancel, givensMat_zero hij]

private lemma givensMat_det {m : ℕ} {i j : Fin m} (hij : i ≠ j) (θ : ℝ) :
    (givensMat i j θ).det = 1 := by
  have hsq : ∀ φ : ℝ, (givensMat i j φ).det = 1 ∨ (givensMat i j φ).det = -1 := fun φ => by
    have h := congr_arg Matrix.det (givensMat_orth hij φ)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact mul_self_eq_one_iff.mp h
  have hhalf : givensMat i j θ = givensMat i j (θ / 2) * givensMat i j (θ / 2) := by
    rw [givensMat_add hij, add_halves]
  rw [hhalf, Matrix.det_mul]
  rcases hsq (θ / 2) with h | h <;> rw [h] <;> norm_num

private noncomputable def givensSO {m : ℕ} (i j : Fin m) (hij : i ≠ j) (θ : ℝ) : SOGroup m :=
  ⟨givensMat i j θ, givensMat_orth hij θ, givensMat_det hij θ⟩

private lemma hasDerivAt_givensMat {m : ℕ} {i j : Fin m} (hij : i ≠ j) (θ : ℝ) (a b : Fin m) :
    HasDerivAt (fun t => givensMat i j t a b) ((-skewGen i j * givensMat i j θ) a b) θ := by
  have hrhs : (-skewGen i j * givensMat i j θ) a b =
      if a = i ∧ b = i then -Real.sin θ
      else if a = j ∧ b = j then -Real.sin θ
      else if a = i ∧ b = j then -Real.cos θ
      else if a = j ∧ b = i then Real.cos θ
      else 0 := by
    rw [Matrix.mul_apply]
    by_cases hai : a = i
    · rw [hai, Finset.sum_eq_single j]
      · by_cases hbi : b = i
        · rw [hbi]; simp [skewGen, givensMat, hij, Ne.symm hij]
        · by_cases hbj : b = j
          · rw [hbj]; simp [skewGen, givensMat, hij, Ne.symm hij]
          · simp [skewGen, givensMat, hij, Ne.symm hij, hbi, hbj, Ne.symm hbj]
      · intro k _ hkj; simp [skewGen, hij, hkj]
      · intro h; exact (h (Finset.mem_univ j)).elim
    · by_cases haj : a = j
      · rw [haj, Finset.sum_eq_single i]
        · by_cases hbi : b = i
          · rw [hbi]; simp [skewGen, givensMat, hij, Ne.symm hij]
          · by_cases hbj : b = j
            · rw [hbj]; simp [skewGen, givensMat, hij, Ne.symm hij]
            · simp [skewGen, givensMat, hij, Ne.symm hij, hbi, hbj, Ne.symm hbi]
        · intro k _ hki; simp [skewGen, Ne.symm hij, hki]
        · intro h; exact (h (Finset.mem_univ i)).elim
      · simp [skewGen, hai, haj]
  rw [hrhs]
  by_cases h1 : a = i ∧ b = i
  · rw [if_pos h1]
    simpa [givensMat, h1.1, h1.2] using Real.hasDerivAt_cos θ
  · by_cases h2 : a = j ∧ b = j
    · rw [if_neg h1, if_pos h2]
      simpa [givensMat, h2.1, h2.2, hij.symm] using Real.hasDerivAt_cos θ
    · by_cases h3 : a = i ∧ b = j
      · rw [if_neg h1, if_neg h2, if_pos h3]
        have hfn : (fun t => givensMat i j t a b) = fun t => -Real.sin t := by
          ext t; simp [givensMat, h3.1, h3.2, hij, hij.symm]
        rw [hfn]; exact (Real.hasDerivAt_sin θ).neg
      · by_cases h4 : a = j ∧ b = i
        · rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
          simpa [givensMat, h4.1, h4.2, hij, hij.symm] using Real.hasDerivAt_sin θ
        · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
          have hfn : (fun t => givensMat i j t a b) = fun _ => if a = b then (1 : ℝ) else 0 := by
            ext t; unfold givensMat
            rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
          rw [hfn]; exact hasDerivAt_const θ _

/-- Increment of a function with `HasSOGrad` along a single Givens rotation. -/
private lemma abs_sub_givensSO_le {m : ℕ} {h : SOGroup m → ℝ}
    {D : SOGroup m → Matrix (Fin m) (Fin m) ℝ} (hh : HasSOGrad h D) {K : ℝ} (_hK : 0 ≤ K)
    (hDK : ∀ V, frobNorm (D V) ≤ K) {i j : Fin m} (hij : i ≠ j) (θ : ℝ) (W : SOGroup m) :
    |h (givensSO i j hij θ * W) - h W| ≤ Real.sqrt 2 * |θ| * K := by
  let J : Matrix (Fin m) (Fin m) ℝ := -skewGen i j
  have hJskew : Jᵀ = -J := by simp [J, skewGen_transpose]
  have hJnorm : frobNorm J = Real.sqrt 2 := by
    rw [frobNorm_neg]; simp [frobNorm, frobNormSq_skewGen hij]
  let γ : ℝ → SOGroup m := fun u => givensSO i j hij (u * θ) * W
  have hderiv : ∀ u : ℝ,
      HasDerivAt (fun t => h (γ t)) (frobInner (D (γ u)) (θ • J)) u := fun u => by
    refine hh.2.2.2 γ u (θ • J) (by simp [hJskew]) fun a b => ?_
    have hmul_eq : ∀ t, (γ t).1 a b = ∑ k : Fin m, givensMat i j (t * θ) a k * W.1 k b :=
      fun _ => rfl
    simp_rw [hmul_eq]
    have hsum : HasDerivAt (fun t => ∑ k : Fin m, givensMat i j (t * θ) a k * W.1 k b)
        (∑ k : Fin m, ((J * givensMat i j (u * θ)) a k * θ) * W.1 k b) u := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      have h1 : HasDerivAt (fun t : ℝ => t * θ) θ u := by
        simpa using (hasDerivAt_id' u).mul_const θ
      exact ((hasDerivAt_givensMat hij (u * θ) a k).comp u h1).mul_const (W.1 k b)
    convert hsum using 1
    have hmat : θ • J * (γ u).1 = θ • ((J * givensMat i j (u * θ)) * W.1) := by
      change θ • J * (givensMat i j (u * θ) * W.1) = _
      simp only [Matrix.smul_mul, Matrix.mul_assoc]
    rw [hmat, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hcont : Continuous (fun u : ℝ => frobInner (D (γ u)) (θ • J)) := by
    have hγc : Continuous γ := by
      refine Continuous.mul ?_ continuous_const
      refine Continuous.subtype_mk (continuous_pi fun a => continuous_pi fun b => ?_) _
      simp only [givensMat]
      split_ifs <;> fun_prop
    have hDc : Continuous (fun u => D (γ u)) := hh.2.1.comp hγc
    simp only [frobInner]
    exact continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ =>
      (((continuous_apply q).comp ((continuous_apply p).comp hDc)).mul continuous_const)
  have hftc : h (γ 1) - h (γ 0) =
      ∫ u in (0 : ℝ)..1, frobInner (D (γ u)) (θ • J) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
      (hcont.intervalIntegrable _ _)).symm
  have hγ1 : γ 1 = givensSO i j hij θ * W := by simp [γ]
  have hγ0 : γ 0 = W := by
    apply Subtype.ext
    change givensMat i j (0 * θ) * W.1 = W.1
    rw [zero_mul, givensMat_zero hij, one_mul]
  rw [← hγ1, ← hγ0, hftc]
  have hbound : ∀ u : ℝ, ‖frobInner (D (γ u)) (θ • J)‖ ≤ Real.sqrt 2 * |θ| * K := fun u => by
    rw [Real.norm_eq_abs]
    calc
      |frobInner (D (γ u)) (θ • J)| ≤ frobNorm (D (γ u)) * frobNorm (θ • J) :=
        abs_frobInner_le _ _
      _ = frobNorm (D (γ u)) * (|θ| * Real.sqrt 2) := by rw [frobNorm_smul, hJnorm]
      _ ≤ K * (|θ| * Real.sqrt 2) := mul_le_mul_of_nonneg_right (hDK _) (by positivity)
      _ = Real.sqrt 2 * |θ| * K := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := Real.sqrt 2 * |θ| * K) (fun u _ => hbound u)
  simpa [Real.norm_eq_abs] using hint

/-- Givens factorization in `SO(m)`: every `V ∈ SO(m)` satisfies
`|h(V) - h(1)| ≤ (m² / 2) √2 π K` for every `h` with `HasSOGrad h D` and `‖D‖_F ≤ K`. -/
private lemma abs_sub_one_le_of_hasSOGrad {m : ℕ} {h : SOGroup m → ℝ}
    {D : SOGroup m → Matrix (Fin m) (Fin m) ℝ} (hh : HasSOGrad h D) {K : ℝ} (hK : 0 ≤ K)
    (hDK : ∀ V, frobNorm (D V) ≤ K) (V : SOGroup m) :
    |h V - h 1| ≤ (m : ℝ) ^ 2 * Real.sqrt 2 * Real.pi * K := by
  -- Induct on the number `k ≤ m` of potentially nontrivial leading columns of `V`.
  have hind : ∀ k : ℕ, k ≤ m → ∀ W : SOGroup m,
      (∀ r : Fin m, k ≤ r.1 → ∀ s : Fin m, W.1 s r = (1 : Matrix (Fin m) (Fin m) ℝ) s r) →
      |h W - h 1| ≤ ((k : ℝ) * (m : ℝ)) * Real.sqrt 2 * Real.pi * K := by
    intro k
    induction k with
    | zero =>
        intro _ W hW
        have hW1 : W = 1 := by
          apply Subtype.ext; ext s r; exact hW r (Nat.zero_le _) s
        rw [hW1, sub_self, abs_zero]; positivity
    | succ k ih =>
        intro hkm W hW
        by_cases hk0 : k = 0
        · -- `k = 0`: columns `≥ 1` are standard basis vectors; deduce `W = 1`.
          subst hk0
          have hm1 : 0 < m := hkm
          let z0 : Fin m := ⟨0, hm1⟩
          have hW1 : W = 1 := by
            apply Subtype.ext; ext s r
            by_cases hr : 1 ≤ r.1
            · exact hW r hr s
            · have hr0 : r = z0 := Fin.ext (by dsimp [z0]; omega)
              subst hr0
              by_cases hs : 1 ≤ s.1
              · have horth := congr_fun (congr_fun W.2.1 z0) s
                rw [Matrix.mul_apply, Finset.sum_eq_single s] at horth
                · have hne : z0 ≠ s := fun he => by
                    have := congr_arg Fin.val he; dsimp [z0] at this; omega
                  have h0 : W.1 s z0 = 0 := by
                    simpa [Matrix.transpose_apply, Matrix.one_apply, hW s hs s, hne] using horth
                  change W.1 s z0 = (1 : Matrix (Fin m) (Fin m) ℝ) s z0
                  rw [h0, Matrix.one_apply, if_neg (Ne.symm hne)]
                · intro t _ hts
                  simp [hW s hs t, hts]
                · intro hc; exact (hc (Finset.mem_univ s)).elim
              · have hs0 : s = z0 := Fin.ext (by dsimp [z0]; omega)
                subst hs0
                have hupper : W.1.BlockTriangular id := by
                  intro a b hab
                  have ha1 : 1 ≤ a.1 := by
                    change b.1 < a.1 at hab; omega
                  by_cases hb1 : 1 ≤ b.1
                  · have hne : a ≠ b := (ne_of_lt hab).symm
                    rw [hW b hb1 a, Matrix.one_apply, if_neg hne]
                  · have hb0 : b = z0 := Fin.ext (by dsimp [z0]; omega)
                    subst hb0
                    have horth := congr_fun (congr_fun W.2.1 z0) a
                    rw [Matrix.mul_apply, Finset.sum_eq_single a] at horth
                    · have hne : z0 ≠ a := ne_of_lt hab
                      simpa [Matrix.transpose_apply, Matrix.one_apply, hW a ha1 a, hne] using horth
                    · intro t _ hta; simp [hW a ha1 t, hta]
                    · intro hc; exact (hc (Finset.mem_univ a)).elim
                have hdet : W.1.det = ∏ a : Fin m, W.1 a a := Matrix.det_of_isUpperTriangular hupper
                rw [W.2.2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ z0)] at hdet
                have hrest : ∏ a ∈ Finset.univ.erase z0, W.1 a a = 1 := by
                  refine Finset.prod_eq_one fun a ha => ?_
                  have ha0 : a ≠ z0 := Finset.ne_of_mem_erase ha
                  have ha1 : 1 ≤ a.1 := by
                    have : a.1 ≠ 0 := fun h => ha0 (Fin.ext h)
                    omega
                  rw [hW a ha1 a, Matrix.one_apply, if_pos rfl]
                rw [hrest, mul_one] at hdet
                change W.1 z0 z0 = (1 : Matrix (Fin m) (Fin m) ℝ) z0 z0
                rw [← hdet, Matrix.one_apply, if_pos rfl]
          rw [hW1, sub_self, abs_zero]; positivity
        · -- `k ≥ 1`: zero out entries `0, 1, ..., k - 1` of column `k` via `k` Givens rotations.
          let ck : Fin m := ⟨k, hkm⟩
          have hstep : ∀ j : ℕ, j ≤ k → ∃ U : SOGroup m,
              (∀ r : Fin m, k + 1 ≤ r.1 → ∀ s : Fin m,
                U.1 s r = (1 : Matrix (Fin m) (Fin m) ℝ) s r) ∧
              (∀ s : Fin m, s.1 < j → U.1 s ck = 0) ∧
              (1 ≤ j → 0 ≤ U.1 ck ck) ∧
              |h W - h U| ≤ (j : ℝ) * (Real.sqrt 2 * Real.pi * K) := by
            intro j
            induction j with
            | zero =>
                intro _
                exact ⟨W, hW, fun s hs => (Nat.not_lt_zero _ hs).elim,
                  fun hj => (by omega : False).elim, by simp⟩
            | succ j ihj =>
                intro hjk
                obtain ⟨U, hUfix, hUzero, hUnn, hUdist⟩ := ihj (Nat.le_of_succ_le hjk)
                let cj : Fin m := ⟨j, by omega⟩
                have hne : cj ≠ ck := fun he => by
                  have := congr_arg Fin.val he; dsimp [cj, ck] at this; omega
                let a : ℝ := U.1 cj ck
                let b : ℝ := U.1 ck ck
                let rad : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
                let φ : ℝ :=
                  if rad = 0 then 0
                  else if 0 ≤ a then Real.arccos (b / rad) else -Real.arccos (b / rad)
                have hφ_le : |φ| ≤ Real.pi := by
                  by_cases hr : rad = 0
                  · simp [φ, hr, Real.pi_nonneg]
                  · have hnn : 0 ≤ Real.arccos (b / rad) := Real.arccos_nonneg _
                    have hpi : Real.arccos (b / rad) ≤ Real.pi := Real.arccos_le_pi _
                    by_cases ha : 0 ≤ a <;>
                      simp [φ, hr, ha, abs_of_nonneg hnn, hpi]
                have hrot : Real.cos φ * a - Real.sin φ * b = 0 ∧
                    Real.sin φ * a + Real.cos φ * b = rad := by
                  by_cases hr : rad = 0
                  · have hab0 : a ^ 2 + b ^ 2 = 0 := by
                      have := congr_arg (· ^ 2) hr
                      simpa [rad, Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + b ^ 2)] using this
                    have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
                    have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
                    simp [ha0, hb0, hr]
                  · have hrpos : 0 < rad :=
                      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
                    have hbr : |b / rad| ≤ 1 := by
                      rw [abs_div, abs_of_pos hrpos, div_le_one hrpos]
                      exact Real.abs_le_sqrt (by linarith [sq_nonneg a])
                    have hbr1 : -1 ≤ b / rad := (abs_le.mp hbr).1
                    have hbr2 : b / rad ≤ 1 := (abs_le.mp hbr).2
                    have hcos : Real.cos φ = b / rad := by
                      by_cases ha : 0 ≤ a <;>
                        simp [φ, hr, ha, Real.cos_arccos hbr1 hbr2]
                    have hsin_arc : Real.sin (Real.arccos (b / rad)) = |a| / rad := by
                      rw [Real.sin_arccos, div_pow,
                        Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + b ^ 2)]
                      have h1 : 1 - b ^ 2 / (a ^ 2 + b ^ 2) = a ^ 2 / (a ^ 2 + b ^ 2) := by
                        have hne2 : a ^ 2 + b ^ 2 ≠ 0 := by
                          intro h0; exact hr (by simp [rad, h0])
                        field_simp; ring
                      rw [h1, Real.sqrt_div (sq_nonneg a), Real.sqrt_sq_eq_abs]
                    have hsin : Real.sin φ = a / rad := by
                      by_cases ha : 0 ≤ a
                      · simp [φ, hr, ha, hsin_arc, abs_of_nonneg ha]
                      · have han : a < 0 := lt_of_not_ge ha
                        simp [φ, hr, ha, hsin_arc, abs_of_neg han, neg_div]
                    have hrsq : rad ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
                    constructor
                    · rw [hcos, hsin]; field_simp; ring
                    · rw [hcos, hsin]; field_simp; linarith
                let U' : SOGroup m := givensSO cj ck hne φ * U
                have hmul_row : ∀ s r : Fin m,
                    U'.1 s r =
                      if s = cj then Real.cos φ * U.1 cj r - Real.sin φ * U.1 ck r
                      else if s = ck then Real.sin φ * U.1 cj r + Real.cos φ * U.1 ck r
                      else U.1 s r := fun s r => by
                  change (givensMat cj ck φ * U.1) s r = _
                  rw [Matrix.mul_apply]
                  by_cases hsj : s = cj
                  · subst hsj
                    have hsub : ({cj, ck} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
                    rw [← Finset.sum_subset hsub, Finset.sum_pair hne]
                    · simp [givensMat, hne, Ne.symm hne]; ring
                    · intro t _ ht
                      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
                      simp [givensMat, hne, ht.1, ht.2, Ne.symm ht.1]
                  · by_cases hsk : s = ck
                    · subst hsk
                      have hsub : ({cj, ck} : Finset (Fin m)) ⊆ Finset.univ :=
                        Finset.subset_univ _
                      rw [← Finset.sum_subset hsub, Finset.sum_pair hne]
                      · simp [givensMat, hne, Ne.symm hne]
                      · intro t _ ht
                        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
                        simp [givensMat, Ne.symm hne, ht.1, ht.2, Ne.symm ht.2]
                    · rw [Finset.sum_eq_single s]
                      · simp [givensMat, hsj, hsk]
                      · intro t _ hts; simp [givensMat, hsj, hsk, Ne.symm hts]
                      · intro hc; exact (hc (Finset.mem_univ s)).elim
                refine ⟨U', ?_, ?_, ?_, ?_⟩
                · intro r hr s
                  have hrj : cj ≠ r := fun he => by
                    have := congr_arg Fin.val he; dsimp [cj] at this; omega
                  have hrk : ck ≠ r := fun he => by
                    have := congr_arg Fin.val he; dsimp [ck] at this; omega
                  rw [hmul_row]
                  split_ifs with hsj hsk
                  · subst hsj
                    simp [hUfix r hr cj, hUfix r hr ck, hrj, hrk]
                  · subst hsk
                    simp [hUfix r hr cj, hUfix r hr ck, hrj, hrk]
                  · exact hUfix r hr s
                · intro s hs
                  rw [hmul_row]
                  have hsk : s ≠ ck := fun he => by
                    have := congr_arg Fin.val he; dsimp [ck] at this; omega
                  by_cases hsj : s = cj
                  · rw [if_pos hsj]; exact hrot.1
                  · have hs' : s.1 < j := by
                      have : s.1 ≠ j := fun he => hsj (Fin.ext he)
                      omega
                    simp [hsj, hsk, hUzero s hs']
                · intro _
                  rw [hmul_row]
                  rw [if_neg (Ne.symm hne), if_pos rfl, hrot.2]
                  exact Real.sqrt_nonneg _
                · have hstep_d : |h U' - h U| ≤ Real.sqrt 2 * Real.pi * K :=
                    (abs_sub_givensSO_le hh hK hDK hne φ U).trans
                      (mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left hφ_le (Real.sqrt_nonneg 2)) hK)
                  have htri : |h W - h U'| ≤ |h W - h U| + |h U' - h U| := by
                    rw [abs_sub_comm (h U') (h U)]
                    exact abs_sub_le (h W) (h U) (h U')
                  rw [Nat.cast_succ, add_mul, one_mul]
                  linarith
          obtain ⟨U, hUfix, hUzero, hUnn, hUdist⟩ := hstep k le_rfl
          have hUcol : ∀ r : Fin m, k ≤ r.1 → ∀ s : Fin m,
              U.1 s r = (1 : Matrix (Fin m) (Fin m) ℝ) s r := by
            intro r hr s
            by_cases hr1 : k + 1 ≤ r.1
            · exact hUfix r hr1 s
            · have hrk : r = ck := Fin.ext (by dsimp [ck]; omega)
              subst hrk
              have habove : ∀ t : Fin m, k + 1 ≤ t.1 → U.1 t ck = 0 := fun t ht => by
                have horth := congr_fun (congr_fun U.2.1 ck) t
                rw [Matrix.mul_apply, Finset.sum_eq_single t] at horth
                · have hne : ck ≠ t := fun he => by
                    have := congr_arg Fin.val he; dsimp [ck] at this; omega
                  simpa [Matrix.transpose_apply, Matrix.one_apply, hUfix t ht t, hne] using horth
                · intro x _ hxt; simp [hUfix t ht x, hxt]
                · intro hc; exact (hc (Finset.mem_univ t)).elim
              by_cases hsk : s = ck
              · subst hsk
                have hnorm := congr_fun (congr_fun U.2.1 ck) ck
                rw [Matrix.mul_apply, Finset.sum_eq_single ck] at hnorm
                · have hnn : 0 ≤ U.1 ck ck := hUnn (by omega)
                  have h1 : U.1 ck ck = 1 := by
                    have hnorm' : U.1 ck ck * U.1 ck ck = 1 := by simpa using hnorm
                    rcases mul_self_eq_one_iff.mp hnorm' with h | h
                    · exact h
                    · linarith
                  simpa [Matrix.one_apply] using h1
                · intro t _ htk
                  by_cases htl : t.1 < k
                  · simp [hUzero t htl]
                  · have htg : k + 1 ≤ t.1 := by
                      have : t.1 ≠ k := fun he => htk (Fin.ext he)
                      omega
                    simp [habove t htg]
                · intro hc; exact (hc (Finset.mem_univ ck)).elim
              · by_cases hsl : s.1 < k
                · simp [hUzero s hsl, hsk]
                · have hsg : k + 1 ≤ s.1 := by
                    have : s.1 ≠ k := fun he => hsk (Fin.ext he)
                    omega
                  simp [habove s hsg, hsk]
          have hU1 := ih (by omega) U hUcol
          have htri : |h W - h 1| ≤ |h W - h U| + |h U - h 1| := abs_sub_le _ _ _
          have hkm' : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k ≤ m)
          have hstep' : (k : ℝ) * (Real.sqrt 2 * Real.pi * K) ≤
              (m : ℝ) * (Real.sqrt 2 * Real.pi * K) :=
            mul_le_mul_of_nonneg_right hkm' (by positivity)
          have hgoal : ((k : ℝ) * (m : ℝ)) * Real.sqrt 2 * Real.pi * K +
              (m : ℝ) * (Real.sqrt 2 * Real.pi * K) =
              (((k + 1 : ℕ) : ℝ) * (m : ℝ)) * Real.sqrt 2 * Real.pi * K := by
            rw [Nat.cast_succ]; ring
          linarith
  have h := hind m le_rfl V (fun r hr => (not_lt_of_ge hr r.2).elim)
  simpa [sq] using h

private lemma abs_le_of_hasSOGrad_mean_zero {m : ℕ} {h : SOGroup m → ℝ}
    {D : SOGroup m → Matrix (Fin m) (Fin m) ℝ} (hh : HasSOGrad h D)
    (hmean : ∫ V, h V ∂haarSO m = 0) {K : ℝ} (hK : 0 ≤ K)
    (hDK : ∀ V, frobNorm (D V) ≤ K) (V : SOGroup m) :
    |h V| ≤ 2 * (m : ℝ) ^ 2 * Real.sqrt 2 * Real.pi * K := by
  have hint : Integrable h (haarSO m) :=
    hh.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrep : h V = ∫ W, (h V - h W) ∂haarSO m := by
    rw [integral_sub (integrable_const _) hint, hmean]
    simp
  rw [hrep]
  have h1 := norm_integral_le_integral_norm (μ := haarSO m) (fun W : SOGroup m => h V - h W)
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ?_
  have hpw : ∀ W : SOGroup m, ‖h V - h W‖ ≤ 2 * (m : ℝ) ^ 2 * Real.sqrt 2 * Real.pi * K :=
    fun W => by
      rw [Real.norm_eq_abs]
      have htri : |h V - h W| ≤ |h V - h 1| + |h W - h 1| := by
        rw [abs_sub_comm (h W) (h 1)]
        exact abs_sub_le (h V) (h 1) (h W)
      have hV := abs_sub_one_le_of_hasSOGrad hh hK hDK V
      have hW := abs_sub_one_le_of_hasSOGrad hh hK hDK W
      linarith
  have hint' : Integrable (fun W : SOGroup m => ‖h V - h W‖) (haarSO m) :=
    ((continuous_const.sub hh.1).norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    ∫ W, ‖h V - h W‖ ∂haarSO m
        ≤ ∫ _W : SOGroup m, (2 * (m : ℝ) ^ 2 * Real.sqrt 2 * Real.pi * K) ∂haarSO m :=
          integral_mono_ae hint' (integrable_const _) (Eventually.of_forall hpw)
    _ = 2 * (m : ℝ) ^ 2 * Real.sqrt 2 * Real.pi * K := by simp

/-- Cayley curve `s ↦ (1 + (s/2) X) (1 - (s/2) X)⁻¹` in `SO(m)` for skew-symmetric `X`. -/
private lemma exists_cayley_curve {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hX : Xᵀ = -X) :
    ∃ γ : ℝ → SOGroup m,
      γ 0 = 1 ∧
      ∀ i j : Fin m, HasDerivAt (fun s => (γ s).1 i j) (X i j) 0 := by
  have hunit : ∀ s : ℝ, IsUnit (1 - (s / 2) • X) := fun s => by
    let B : Matrix (Fin m) (Fin m) ℝ := 1 - (s / 2) • X
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv0, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hdot : dotProduct v (B *ᵥ v) = dotProduct v v := by
      simp only [B, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      have hskew : dotProduct v (X *ᵥ v) = 0 := by
        have h1 : dotProduct v (X *ᵥ v) = -dotProduct v (X *ᵥ v) := by
          conv_lhs => rw [dotProduct_comm, dotProduct_mulVec_left, hX,
            Matrix.neg_mulVec, dotProduct_neg]
        linarith
      rw [hskew, mul_zero, sub_zero]
    rw [hBv, dotProduct_zero] at hdot
    have hsum : ∑ i : Fin m, (v i) ^ 2 = 0 := by simpa [dotProduct, sq] using hdot.symm
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at hsum
    exact hv0 (funext fun i => sq_eq_zero_iff.mp (hsum i (Finset.mem_univ i)))
  let A : ℝ → Matrix (Fin m) (Fin m) ℝ := fun s => 1 + (s / 2) • X
  let B : ℝ → Matrix (Fin m) (Fin m) ℝ := fun s => 1 - (s / 2) • X
  let C : ℝ → Matrix (Fin m) (Fin m) ℝ := fun s => A s * (B s)⁻¹
  have hBinv : ∀ s, B s * (B s)⁻¹ = 1 ∧ (B s)⁻¹ * B s = 1 := fun s => by
    have hd : IsUnit (B s).det := (Matrix.isUnit_iff_isUnit_det _).mp (hunit s)
    exact ⟨Matrix.mul_nonsing_inv _ hd, Matrix.nonsing_inv_mul _ hd⟩
  have hAB : ∀ s, A s * B s = B s * A s := fun s => by
    simp only [A, B, mul_sub, sub_mul, add_mul, mul_add, one_mul, mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]; abel
  have hCorth : ∀ s, (C s)ᵀ * C s = 1 := fun s => by
    have hAt : (A s)ᵀ = B s := by
      simp [A, B, Matrix.transpose_add, Matrix.transpose_smul, hX, sub_eq_add_neg]
    have hBt : (B s)ᵀ = A s := by
      simp [A, B, Matrix.transpose_smul, hX, sub_eq_add_neg]
    have hBinvt : ((B s)⁻¹)ᵀ * A s = 1 := by
      have h := congr_arg Matrix.transpose (hBinv s).1
      simpa [Matrix.transpose_mul, hBt] using h
    have hcomm : A s * (B s)⁻¹ = (B s)⁻¹ * A s := by
      calc
        A s * (B s)⁻¹ = ((B s)⁻¹ * B s) * (A s * (B s)⁻¹) := by rw [(hBinv s).2, one_mul]
        _ = (B s)⁻¹ * (B s * A s) * (B s)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = (B s)⁻¹ * (A s * B s) * (B s)⁻¹ := by rw [hAB s]
        _ = (B s)⁻¹ * (A s * (B s * (B s)⁻¹)) := by simp only [Matrix.mul_assoc]
        _ = (B s)⁻¹ * A s := by rw [(hBinv s).1, mul_one]
    calc
      (C s)ᵀ * C s = ((B s)⁻¹)ᵀ * (B s * ((B s)⁻¹ * A s)) := by
        dsimp only [C]
        rw [Matrix.transpose_mul, hAt, Matrix.mul_assoc, hcomm]
      _ = ((B s)⁻¹)ᵀ * A s := by rw [← Matrix.mul_assoc (B s), (hBinv s).1, one_mul]
      _ = 1 := hBinvt
  have hCdet : ∀ s, (C s).det = 1 := fun s => by
    have hBt : (B s)ᵀ = A s := by
      simp [A, B, Matrix.transpose_smul, hX, sub_eq_add_neg]
    have hdetAB : (A s).det = (B s).det := by rw [← hBt, Matrix.det_transpose]
    have h := congr_arg Matrix.det (hBinv s).1
    rw [Matrix.det_mul, Matrix.det_one] at h
    rw [Matrix.det_mul, hdetAB, h]
  let γ : ℝ → SOGroup m := fun s => ⟨C s, hCorth s, hCdet s⟩
  have hγ0 : γ 0 = 1 := by
    apply Subtype.ext; change A 0 * (B 0)⁻¹ = 1; simp [A, B]
  -- Continuity of `s ↦ (B s)⁻¹` at `0` via `C s` bounded (orthogonal!) and difference identity.
  have hBinv_cont0 : ContinuousAt (fun s => (B s)⁻¹) 0 := by
    have hdet_cont : Continuous (fun s => (B s).det) := by
      have hBc : Continuous B := by simp only [B]; fun_prop
      exact hBc.matrix_det
    have hdet0 : (B 0).det = 1 := by simp [B]
    have hadj_cont : Continuous (fun s => (B s).adjugate) := by
      have hBc : Continuous B := by simp only [B]; fun_prop
      refine continuous_pi fun i => continuous_pi fun j => ?_
      simp_rw [Matrix.adjugate_apply]
      have hupd : Continuous (fun s => (B s).updateRow j (Pi.single i 1)) :=
        continuous_pi fun a => continuous_pi fun b => by
          simp only [Matrix.updateRow_apply]
          by_cases haj : a = j
          · simp only [haj, ↓reduceIte]; exact continuous_const
          · simp only [haj, ↓reduceIte]
            exact (continuous_apply b).comp ((continuous_apply a).comp hBc)
      exact hupd.matrix_det
    have hinv_eq : ∀ s, (B s)⁻¹ = ((B s).det)⁻¹ • (B s).adjugate := fun s => by
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    simp_rw [hinv_eq]
    exact (hdet_cont.continuousAt.inv₀ (by rw [hdet0]; exact one_ne_zero)).smul
      hadj_cont.continuousAt
  have hderiv : ∀ i j : Fin m, HasDerivAt (fun s => C s i j) (X i j) 0 := fun i j => by
    -- `(C s - 1) = s • (X * (B s)⁻¹)`, so `(C s i j - C 0 i j) / s = (X * (B s)⁻¹) i j → X i j`.
    have hdiff : ∀ s : ℝ, C s - 1 = s • (X * (B s)⁻¹) := fun s => by
      calc
        C s - 1 = (A s - B s) * (B s)⁻¹ := by
          rw [sub_mul, (hBinv s).1]
        _ = s • (X * (B s)⁻¹) := by
          have hsub : A s - B s = s • X := by
            ext a b; simp [A, B]; ring
          rw [hsub, Matrix.smul_mul]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hC0 : C 0 = 1 := by simp [C, A, B]
    have hsl : (fun s : ℝ => s⁻¹ • (C (0 + s) i j - C 0 i j)) =ᶠ[𝓝[≠] 0]
        (fun s : ℝ => (X * (B s)⁻¹) i j) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have h := congr_fun (congr_fun (hdiff s) i) j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h
      simp only [zero_add, smul_eq_mul, hC0]
      rw [h, inv_mul_cancel_left₀ hs]
    refine Tendsto.congr' (Filter.EventuallyEq.symm hsl) ?_
    have hlim : ContinuousAt (fun s => (X * (B s)⁻¹) i j) 0 := by
      simp only [Matrix.mul_apply]
      refine tendsto_finsetSum _ fun k _ => ContinuousAt.mul continuousAt_const ?_
      exact (continuous_apply j).continuousAt.comp ((continuous_apply k).continuousAt.comp
        hBinv_cont0)
    have hval : (X * (B 0)⁻¹) i j = X i j := by simp [B]
    rw [← hval]
    exact hlim.tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨γ, hγ0, hderiv⟩

/-! ### Reversible random planar-rotation Markov operator and gradient contraction -/

private noncomputable def uRot {m : ℕ} (hm : 4 ≤ m) (θ : ℝ) (A : SOGroup m) : SOGroup m :=
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  A * givensSO i0 i1 (fun h => by have := congr_arg Fin.val h; norm_num at this) θ * A⁻¹

private noncomputable def markovRot {m : ℕ} (hm : 4 ≤ m) (θ : ℝ) (g : SOGroup m → ℝ)
    (V : SOGroup m) : ℝ :=
  ∫ A : SOGroup m, g (uRot hm θ A * V) ∂haarSO m

private lemma markovRot_mean {m : ℕ} (hm : 4 ≤ m) (θ : ℝ) {g : SOGroup m → ℝ}
    (hg : Continuous g) :
    ∫ V : SOGroup m, markovRot hm θ g V ∂haarSO m = ∫ V : SOGroup m, g V ∂haarSO m := by
  have hprod : Continuous (fun p : SOGroup m × SOGroup m => g (uRot hm θ p.2 * p.1)) := by
    have hu : Continuous (uRot hm θ) := by
      exact (continuous_id.mul continuous_const).mul continuous_id.inv
    exact hg.comp ((hu.comp continuous_snd).mul continuous_fst)
  have hint : Integrable (Function.uncurry fun V A : SOGroup m => g (uRot hm θ A * V))
      ((haarSO m).prod (haarSO m)) :=
    hprod.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold markovRot
  rw [integral_integral_swap hint]
  simp_rw [integral_haarSO_mul_left]
  simp [probReal_univ]

/-- Reversibility of `markovRot` (`m ≥ 4`): `(V, uRot θ A * V)` and `(uRot θ A * V, V)` have the
same joint law under `μ × μ`. -/
private lemma integral_uRot_swap {m : ℕ} (hm : 4 ≤ m) (θ : ℝ)
    {F : SOGroup m → SOGroup m → ℝ}
    (hF : Continuous (fun p : SOGroup m × SOGroup m => F p.1 p.2)) :
    ∫ V : SOGroup m, (∫ A : SOGroup m, F (uRot hm θ A * V) V ∂haarSO m) ∂haarSO m =
      ∫ V : SOGroup m, (∫ A : SOGroup m, F V (uRot hm θ A * V) ∂haarSO m) ∂haarSO m := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let i2 : Fin m := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := fun h => by have := congr_arg Fin.val h; norm_num at this
  -- Element `Q₀ = diag(1, -1, -1, 1, ..., 1) ∈ SO(m)` conjugates `R(-θ)` to `R(θ)`.
  let Qmat : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.diagonal fun r => if r = i1 ∨ r = i2 then -1 else 1
  have hQorth : Qmatᵀ * Qmat = 1 := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext r; split_ifs <;> simp
  have hQdet : Qmat.det = 1 := by
    rw [Matrix.det_diagonal]
    have h12 : i1 ≠ i2 := fun h => by have := congr_arg Fin.val h; norm_num at this
    have hsub : ({i1, i2} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_sdiff hsub, Finset.prod_pair h12]
    have hrest : ∏ x ∈ Finset.univ \ {i1, i2},
        (if x = i1 ∨ x = i2 then (-1 : ℝ) else 1) = 1 := by
      refine Finset.prod_eq_one fun x hx => ?_
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [if_neg hx.2]
    rw [hrest]; simp
  let Q₀ : SOGroup m := ⟨Qmat, hQorth, hQdet⟩
  have hQinv : Q₀⁻¹ = Q₀ := Subtype.ext (Matrix.diagonal_transpose _)
  have hconjR : Q₀ * givensSO i0 i1 h01 θ * Q₀⁻¹ = givensSO i0 i1 h01 (-θ) := by
    apply Subtype.ext
    rw [hQinv]
    change Qmat * givensMat i0 i1 θ * Qmat = givensMat i0 i1 (-θ)
    ext a b
    simp only [Qmat, Matrix.diagonal_mul, Matrix.mul_diagonal, givensMat,
      Real.cos_neg, Real.sin_neg, neg_neg]
    have h02 : i0 ≠ i2 := fun h => by have := congr_arg Fin.val h; norm_num at this
    have h12 : i1 ≠ i2 := fun h => by have := congr_arg Fin.val h; norm_num at this
    have h10 : i1 ≠ i0 := h01.symm
    by_cases ha : a = i0
    · rw [ha]; by_cases hb : b = i0
      · rw [hb]; simp [h01, h02]
      · by_cases hb1 : b = i1
        · rw [hb1]; simp [h01, h10, h02, h12]
        · simp [h01, h02, hb, hb1, Ne.symm hb]
    · by_cases ha1 : a = i1
      · rw [ha1]; by_cases hb : b = i0
        · rw [hb]; simp [h01, h10, h02, h12]
        · by_cases hb1 : b = i1
          · rw [hb1]; simp [h10, h12]
          · simp [h10, h12, hb, hb1, Ne.symm hb1]
      · by_cases hb : b = i0
        · rw [hb]; simp [ha, ha1]
        · by_cases hb1 : b = i1
          · rw [hb1]; simp [ha, ha1]
          · by_cases hab : a = b
            · rw [← hab]; by_cases ha2 : a = i2
              · rw [ha2]; simp [h02.symm, h12.symm]
              · simp [ha, ha1, ha2]
            · simp [ha, ha1, hb, hb1, hab]
  have huInv : ∀ A : SOGroup m, (uRot hm θ A)⁻¹ = uRot hm θ (A * Q₀) := fun A => by
    have hRinv : (givensSO i0 i1 h01 θ)⁻¹ = givensSO i0 i1 h01 (-θ) :=
      Subtype.ext (givensMat_transpose h01 θ)
    calc
      (uRot hm θ A)⁻¹ = A * (givensSO i0 i1 h01 θ)⁻¹ * A⁻¹ := by
        change (A * givensSO i0 i1 h01 θ * A⁻¹)⁻¹ = _
        simp [mul_inv_rev, mul_assoc]
      _ = A * (Q₀ * givensSO i0 i1 h01 θ * Q₀⁻¹) * A⁻¹ := by rw [hRinv, ← hconjR]
      _ = uRot hm θ (A * Q₀) := by
        change _ = (A * Q₀) * givensSO i0 i1 h01 θ * (A * Q₀)⁻¹
        simp [mul_inv_rev, mul_assoc]
  have hu : Continuous (uRot hm θ) := by
    exact (continuous_id.mul continuous_const).mul continuous_id.inv
  have hint1 : Integrable (Function.uncurry fun V A : SOGroup m => F (uRot hm θ A * V) V)
      ((haarSO m).prod (haarSO m)) := by
    have hc : Continuous (fun p : SOGroup m × SOGroup m => F (uRot hm θ p.2 * p.1) p.1) :=
      hF.comp (((hu.comp continuous_snd).mul continuous_fst).prodMk continuous_fst)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (Function.uncurry fun V A : SOGroup m => F V (uRot hm θ A * V))
      ((haarSO m).prod (haarSO m)) := by
    have hc : Continuous (fun p : SOGroup m × SOGroup m => F p.1 (uRot hm θ p.2 * p.1)) :=
      hF.comp (continuous_fst.prodMk ((hu.comp continuous_snd).mul continuous_fst))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_integral_swap hint1]
  have hshiftV : ∀ A : SOGroup m,
      ∫ V : SOGroup m, F (uRot hm θ A * V) V ∂haarSO m =
        ∫ V : SOGroup m, F V (uRot hm θ (A * Q₀) * V) ∂haarSO m := fun A => by
    rw [← integral_haarSO_mul_left (uRot hm θ A)⁻¹
      (fun V => F (uRot hm θ A * V) V)]
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    dsimp only; rw [mul_inv_cancel_left, huInv]
  simp_rw [hshiftV]
  rw [integral_haarSO_mul_right Q₀
    (fun A => ∫ V : SOGroup m, F V (uRot hm θ A * V) ∂haarSO m)]
  exact (integral_integral_swap hint2).symm

/-- Exact commutator Frobenius norm identity for a planar rotation `R = givensMat 0 1 θ` and a
skew-symmetric matrix `Y ∈ M_m(ℝ)` (`m ≥ 4`):
`‖R Y - Y R‖_F² = 4 (1 - cos θ) ∑_{j ∉ {0, 1}} ((Y j 0)² + (Y j 1)²)`. -/
private lemma frobNormSq_comm_givens01 {m : ℕ} (hm : 4 ≤ m) (θ : ℝ)
    {Y : Matrix (Fin m) (Fin m) ℝ} (hY : Yᵀ = -Y) :
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    let R : Matrix (Fin m) (Fin m) ℝ := givensMat i0 i1 θ
    frobNormSq (R * Y - Y * R) =
      4 * (1 - Real.cos θ) *
        ∑ j ∈ (Finset.univ.erase i1).erase i0, ((Y j i0) ^ 2 + (Y j i1) ^ 2) := by
  intro i0 i1 R
  have h01 : i0 ≠ i1 := fun h => by have := congr_arg Fin.val h; norm_num at this
  have hYskew : ∀ a b : Fin m, Y b a = -Y a b := fun a b => by
    have h := congr_fun (congr_fun hY a) b
    simpa using h
  have hYdiag : ∀ a : Fin m, Y a a = 0 := fun a => by linarith [hYskew a a]
  let S : Finset (Fin m) := (Finset.univ.erase i1).erase i0
  have hmemS : ∀ j : Fin m, j ∈ S ↔ j ≠ i0 ∧ j ≠ i1 := fun j => by
    simp [S]
  have hleft : ∀ a b : Fin m, (R * Y) a b =
      if a = i0 then Real.cos θ * Y i0 b - Real.sin θ * Y i1 b
      else if a = i1 then Real.sin θ * Y i0 b + Real.cos θ * Y i1 b
      else Y a b := fun a b => by
    rw [Matrix.mul_apply]
    have hsub : ({i0, i1} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    by_cases ha0 : a = i0
    · subst ha0
      rw [← Finset.sum_subset hsub, Finset.sum_pair h01]
      · simp [R, givensMat, h01, Ne.symm h01]; ring
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [R, givensMat, h01, hk.1, hk.2, Ne.symm hk.1]
    · by_cases ha1 : a = i1
      · subst ha1
        rw [← Finset.sum_subset hsub, Finset.sum_pair h01]
        · simp [R, givensMat, h01, Ne.symm h01]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [R, givensMat, Ne.symm h01, hk.1, hk.2, Ne.symm hk.2]
      · rw [Finset.sum_eq_single a]
        · simp [R, givensMat, ha0, ha1]
        · intro k _ hka; simp [R, givensMat, ha0, ha1, Ne.symm hka]
        · intro hc; exact (hc (Finset.mem_univ a)).elim
  have hright : ∀ a b : Fin m, (Y * R) a b =
      if b = i0 then Real.cos θ * Y a i0 + Real.sin θ * Y a i1
      else if b = i1 then -Real.sin θ * Y a i0 + Real.cos θ * Y a i1
      else Y a b := fun a b => by
    rw [Matrix.mul_apply]
    have hsub : ({i0, i1} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    by_cases hb0 : b = i0
    · subst hb0
      rw [← Finset.sum_subset hsub, Finset.sum_pair h01]
      · simp [R, givensMat, h01, Ne.symm h01]; ring
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [R, givensMat, h01, hk.1, hk.2]
    · by_cases hb1 : b = i1
      · subst hb1
        rw [← Finset.sum_subset hsub, Finset.sum_pair h01]
        · simp [R, givensMat, h01, Ne.symm h01]; ring
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [R, givensMat, Ne.symm h01, hk.1, hk.2]
      · rw [Finset.sum_eq_single b]
        · simp [R, givensMat, hb0, hb1]
        · intro k _ hkb; simp [R, givensMat, hb0, hb1, hkb]
        · intro hc; exact (hc (Finset.mem_univ b)).elim
  have htrig : ∀ u v : ℝ,
      ((Real.cos θ - 1) * u - Real.sin θ * v) ^ 2 +
        (Real.sin θ * u + (Real.cos θ - 1) * v) ^ 2 =
        2 * (1 - Real.cos θ) * (u ^ 2 + v ^ 2) := fun u v => by
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hblock00 : ∀ a ∈ ({i0, i1} : Finset (Fin m)), ∀ b ∈ ({i0, i1} : Finset (Fin m)),
      ((R * Y - Y * R) a b) ^ 2 = 0 := by
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp only [Matrix.sub_apply, hleft, hright, ↓reduceIte, hYdiag, hYskew i1 i0]; ring
    · simp only [Matrix.sub_apply, hleft, hright, ↓reduceIte, Ne.symm h01, hYdiag]; ring
    · simp only [Matrix.sub_apply, hleft, hright, ↓reduceIte, Ne.symm h01, hYdiag]; ring
    · simp only [Matrix.sub_apply, hleft, hright, ↓reduceIte, Ne.symm h01, hYdiag,
        hYskew i1 i0]; ring
  have hrowS : ∀ j ∈ S, ∑ b : Fin m, ((R * Y - Y * R) j b) ^ 2 =
      2 * (1 - Real.cos θ) * ((Y j i0) ^ 2 + (Y j i1) ^ 2) := fun j hj => by
    obtain ⟨hj0, hj1⟩ := (hmemS j).mp hj
    have hsub : ({i0, i1} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub, Finset.sum_pair h01]
    · simp only [Matrix.sub_apply, hleft, hright, hj0, hj1, Ne.symm h01, ↓reduceIte]
      have h1 : (Y j i0 - (Real.cos θ * Y j i0 + Real.sin θ * Y j i1)) ^ 2 +
          (Y j i1 - (-Real.sin θ * Y j i0 + Real.cos θ * Y j i1)) ^ 2 =
          ((Real.cos θ - 1) * Y j i0 - Real.sin θ * Y j i1) ^ 2 +
            (Real.sin θ * Y j i0 + (Real.cos θ - 1) * Y j i1) ^ 2 := by ring
      rw [h1, htrig]
    · intro b _ hb
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      simp [Matrix.sub_apply, hleft, hright, hj0, hj1, hb.1, hb.2]
  have hsum01 : ∑ b : Fin m, (((R * Y - Y * R) i0 b) ^ 2 + ((R * Y - Y * R) i1 b) ^ 2) =
      2 * (1 - Real.cos θ) * ∑ j ∈ S, ((Y j i0) ^ 2 + (Y j i1) ^ 2) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨hj0, hj1⟩ := (hmemS j).mp hj
      simp only [Matrix.sub_apply, hleft, hright, hj0, hj1, Ne.symm h01, ↓reduceIte]
      have hy0 : Y i0 j = -Y j i0 := hYskew j i0
      have hy1 : Y i1 j = -Y j i1 := hYskew j i1
      rw [hy0, hy1]
      have h1 : (Real.cos θ * -Y j i0 - Real.sin θ * -Y j i1 - -Y j i0) ^ 2 +
          (Real.sin θ * -Y j i0 + Real.cos θ * -Y j i1 - -Y j i1) ^ 2 =
          ((Real.cos θ - 1) * Y j i0 - Real.sin θ * Y j i1) ^ 2 +
            (Real.sin θ * Y j i0 + (Real.cos θ - 1) * Y j i1) ^ 2 := by ring
      rw [h1, htrig]
    · intro b _ hb
      have hb' : b = i0 ∨ b = i1 := by
        rw [hmemS] at hb; tauto
      rcases hb' with rfl | rfl
      · rw [hblock00 i0 (by simp) i0 (by simp), hblock00 i1 (by simp) i0 (by simp), add_zero]
      · rw [hblock00 i0 (by simp) i1 (by simp), hblock00 i1 (by simp) i1 (by simp), add_zero]
  rw [frobNormSq_eq_sum]
  have hsplit : ∀ f : Fin m → ℝ,
      ∑ a : Fin m, f a = f i0 + f i1 + ∑ j ∈ S, f j := fun f => by
    have h0mem : i0 ∈ Finset.univ.erase i1 := Finset.mem_erase.mpr ⟨h01, Finset.mem_univ i0⟩
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ i1),
      ← Finset.add_sum_erase _ f h0mem]
    change f i1 + (f i0 + ∑ j ∈ S, f j) = _
    ring
  rw [hsplit, ← Finset.sum_add_distrib, hsum01, Finset.sum_congr rfl hrowS, ← Finset.mul_sum]
  ring

/-- Gradient contraction for `markovRot`: if `HasSOGrad g D` with `‖D‖_F ≤ K` and `θ ∈ (0, π)`,
then `markovRot θ g` admits a gradient `D'` with
`‖D'‖_F ≤ (1 - ((m - 2) / (m (m - 1))) (1 - cos θ)) K`. -/
private lemma continuous_integral_haarSO {m : ℕ} {F : SOGroup m × SOGroup m → ℝ}
    (hF : Continuous F) :
    Continuous (fun V : SOGroup m => ∫ A : SOGroup m, F (V, A) ∂haarSO m) := by
  have huc := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hF)
  rw [continuous_iff_continuousAt]
  intro V₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun V hV => ?_⟩
  rw [Real.dist_eq]
  have hint : ∀ U : SOGroup m, Integrable (fun A => F (U, A)) (haarSO m) := fun U =>
    (hF.comp (Continuous.prodMk_right U)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub (hint V) (hint V₀)]
  have hle := norm_integral_le_integral_norm (μ := haarSO m) (fun A => F (V, A) - F (V₀, A))
  rw [Real.norm_eq_abs] at hle
  have hpw : ∀ A : SOGroup m, ‖F (V, A) - F (V₀, A)‖ ≤ ε / 2 := fun A => by
    have hd : dist (V, A) (V₀, A) < δ := by simpa [Prod.dist_eq] using hV
    exact (hclose hd).le
  have h2 : ∫ A : SOGroup m, ‖F (V, A) - F (V₀, A)‖ ∂haarSO m ≤ ε / 2 :=
    (integral_mono_ae ((hint V).sub (hint V₀)).norm (integrable_const _)
      (Eventually.of_forall hpw)).trans_eq (by simp)
  linarith

private lemma hasSOGrad_markovRot {m : ℕ} (hm : 4 ≤ m) {θ : ℝ} (hθ0 : 0 < θ)
    (hθpi : θ < Real.pi) {g : SOGroup m → ℝ}
    {D : SOGroup m → Matrix (Fin m) (Fin m) ℝ} (hg : HasSOGrad g D) {K : ℝ} (hK : 0 ≤ K)
    (hDK : ∀ V, frobNorm (D V) ≤ K) :
    ∃ D' : SOGroup m → Matrix (Fin m) (Fin m) ℝ,
      HasSOGrad (markovRot hm θ g) D' ∧
      ∀ V : SOGroup m, frobNorm (D' V) ≤
        (1 - (((m : ℝ) - 2) / ((m : ℝ) * ((m : ℝ) - 1))) * (1 - Real.cos θ)) * K := by
  have hu : Continuous (uRot hm θ) := by
    exact (continuous_id.mul continuous_const).mul continuous_id.inv
  let ker : SOGroup m → SOGroup m → Matrix (Fin m) (Fin m) ℝ := fun V A =>
    (1 / 2 : ℝ) • (D (uRot hm θ A * V) + (uRot hm θ A).1ᵀ * D (uRot hm θ A * V) * (uRot hm θ A).1)
  let D' : SOGroup m → Matrix (Fin m) (Fin m) ℝ := fun V =>
    fun i j => ∫ A : SOGroup m, ker V A i j ∂haarSO m
  have hker_cont : Continuous (fun p : SOGroup m × SOGroup m => ker p.1 p.2) := by
    have hDcomp : Continuous (fun p : SOGroup m × SOGroup m => D (uRot hm θ p.2 * p.1)) :=
      hg.2.1.comp ((hu.comp continuous_snd).mul continuous_fst)
    have hucomp : Continuous (fun p : SOGroup m × SOGroup m => (uRot hm θ p.2).1) :=
      continuous_subtype_val.comp (hu.comp continuous_snd)
    exact (continuous_const : Continuous fun _ : SOGroup m × SOGroup m => (1 / 2 : ℝ)).smul
      (hDcomp.add ((hucomp.matrix_transpose.matrix_mul hDcomp).matrix_mul hucomp))
  have hPg_cont : Continuous (markovRot hm θ g) :=
    continuous_integral_haarSO (hg.1.comp ((hu.comp continuous_snd).mul continuous_fst))
  have hD'_cont : Continuous D' :=
    continuous_pi fun i => continuous_pi fun j =>
      continuous_integral_haarSO ((continuous_apply j).comp ((continuous_apply i).comp hker_cont))
  have hD'_skew : ∀ V, (D' V)ᵀ = -D' V := fun V => by
    ext i j
    have hsk : ∀ A, ker V A j i = -ker V A i j := fun A => by
      have ht : (ker V A)ᵀ = -ker V A := by
        dsimp only [ker]
        rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul,
          Matrix.transpose_mul, Matrix.transpose_transpose, hg.2.2.1 (uRot hm θ A * V),
          Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, ← neg_add, smul_neg]
      have h := congr_fun (congr_fun ht i) j
      simpa using h
    change ∫ A, ker V A j i ∂haarSO m = -∫ A, ker V A i j ∂haarSO m
    simp_rw [hsk, integral_neg]
  have hfrob_D' : ∀ (V : SOGroup m) (X : Matrix (Fin m) (Fin m) ℝ),
      frobInner (D' V) X =
        ∫ A : SOGroup m, frobInner (D (uRot hm θ A * V))
          ((1 / 2 : ℝ) • (X + (uRot hm θ A).1 * X * (uRot hm θ A).1ᵀ)) ∂haarSO m := by
    intro V X
    have hint : ∀ i j : Fin m, Integrable (fun A => ker V A i j * X i j) (haarSO m) :=
      fun i j => by
        have hc : Continuous (fun A => ker V A i j * X i j) :=
          (((continuous_apply j).comp ((continuous_apply i).comp
            (hker_cont.comp (Continuous.prodMk_right V)))).mul continuous_const)
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      frobInner (D' V) X = ∑ i, ∑ j, (∫ A, ker V A i j * X i j ∂haarSO m) := by
        simp only [frobInner, D', ← integral_mul_const]
      _ = ∫ A, frobInner (ker V A) X ∂haarSO m := by
        simp_rw [← integral_finsetSum _ fun j _ => hint _ j]
        rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
        rfl
      _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun A => ?_)
        simp only [ker, frobInner_smul_left, frobInner_smul_right, frobInner_add_left,
          frobInner_add_right]
        have h1 : frobInner ((uRot hm θ A).1ᵀ * D (uRot hm θ A * V) * (uRot hm θ A).1) X =
            frobInner (D (uRot hm θ A * V)) ((uRot hm θ A).1 * X * (uRot hm θ A).1ᵀ) := by
          rw [frobInner_mul_right, frobInner_mul_left, Matrix.transpose_transpose,
            ← Matrix.mul_assoc]
        rw [h1]
  -- Verify curve derivative via left-shift `A ↦ C(t - t₀) * A` and `h` finite difference.
  have hD'_deriv : ∀ (γ : ℝ → SOGroup m) (t₀ : ℝ) (X : Matrix (Fin m) (Fin m) ℝ),
      Xᵀ = -X →
      (∀ i j : Fin m, HasDerivAt (fun t => (γ t).1 i j) ((X * (γ t₀).1) i j) t₀) →
      HasDerivAt (fun t => markovRot hm θ g (γ t)) (frobInner (D' (γ t₀)) X) t₀ := by
    intro γ t₀ X hX hγ
    obtain ⟨C, hC0, hCderiv⟩ := exists_cayley_curve (X := (1 / 2 : ℝ) • X)
      (by simp [Matrix.transpose_smul, hX])
    -- Define `η A t = C (t - t₀) * uRot θ A * (C (t - t₀))⁻¹ * γ t`.
    let η : SOGroup m → ℝ → SOGroup m := fun A t =>
      C (t - t₀) * uRot hm θ A * (C (t - t₀))⁻¹ * γ t
    have hshift : ∀ t : ℝ, markovRot hm θ g (γ t) =
        ∫ A : SOGroup m, g (η A t) ∂haarSO m := fun t => by
      unfold markovRot
      rw [← integral_haarSO_mul_left (C (t - t₀)) (fun A => g (uRot hm θ A * γ t))]
      refine integral_congr_ae (Eventually.of_forall fun A => ?_)
      have huC : uRot hm θ (C (t - t₀) * A) =
          C (t - t₀) * uRot hm θ A * (C (t - t₀))⁻¹ := by
        dsimp only [uRot]; simp [mul_inv_rev, mul_assoc]
      simp [η, huC, mul_assoc]
    -- For each `A`, compute `d/dt g(η A t)|_{t = t₀}` and verify uniform difference-quotient
    -- convergence using the uniform continuity of `D` and boundedness of `d/dt C`.
    -- Actually, apply `tendsto_integral_of_dominated_convergence` directly to the slope!
    let Y : SOGroup m → Matrix (Fin m) (Fin m) ℝ := fun A =>
      (1 / 2 : ℝ) • (X + (uRot hm θ A).1 * X * (uRot hm θ A).1ᵀ)
    have hYskew : ∀ A, (Y A)ᵀ = -Y A := fun A => by
      dsimp only [Y]
      rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, hX,
        Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, ← neg_add, smul_neg]
    have hη0 : ∀ A, η A t₀ = uRot hm θ A * γ t₀ := fun A => by
      simp [η, hC0]
    have hC' : ∀ i j, HasDerivAt (fun t => (C (t - t₀)).1 i j) (((1 / 2 : ℝ) • X) i j) t₀ :=
      fun i j => by
        have h1 : HasDerivAt (fun t : ℝ => t - t₀) 1 t₀ := (hasDerivAt_id' t₀).sub_const t₀
        have h0 : HasDerivAt (fun s : ℝ => (C s).1 i j) (((1 / 2 : ℝ) • X) i j) (t₀ - t₀) := by
          rw [sub_self]; exact hCderiv i j
        let subf : ℝ → ℝ := fun t => t - t₀
        have h1' : HasDerivAt subf 1 t₀ := h1
        have h0' : HasDerivAt (fun s : ℝ => (C s).1 i j) (((1 / 2 : ℝ) • X) i j) (subf t₀) := h0
        have hc := h0'.comp t₀ h1'
        rwa [mul_one] at hc
    have hCt' : ∀ i j, HasDerivAt (fun t => (C (t - t₀)).1ᵀ i j)
        ((-((1 / 2 : ℝ) • X)) i j) t₀ := fun i j => by
      have h := hC' j i
      have hsk : ((1 / 2 : ℝ) • X) j i = (-((1 / 2 : ℝ) • X)) i j := by
        have hx := congr_fun (congr_fun hX i) j
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at hx
        simp [hx]
      rwa [hsk] at h
    have hmul_deriv : ∀ (M₁ M₂ : ℝ → Matrix (Fin m) (Fin m) ℝ)
        (M₁' M₂' : Matrix (Fin m) (Fin m) ℝ),
        (∀ i j, HasDerivAt (fun t => M₁ t i j) (M₁' i j) t₀) →
        (∀ i j, HasDerivAt (fun t => M₂ t i j) (M₂' i j) t₀) →
        ∀ i j, HasDerivAt (fun t => (M₁ t * M₂ t) i j)
          ((M₁' * M₂ t₀ + M₁ t₀ * M₂') i j) t₀ := by
      intro M₁ M₂ M₁' M₂' h1 h2 i j
      simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
      simpa using HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => (h1 i k).mul (h2 k j)
    have hη_deriv : ∀ A i j, HasDerivAt (fun t => (η A t).1 i j)
        ((Y A * (η A t₀).1) i j) t₀ := fun A => by
      let U := (uRot hm θ A).1
      have h1 := hmul_deriv (fun t => (C (t - t₀)).1) (fun _ => U)
        ((1 / 2 : ℝ) • X) 0 hC' (fun _ _ => hasDerivAt_const _ _)
      rw [sub_self] at h1
      have h2 := hmul_deriv (fun t => (C (t - t₀)).1 * U) (fun t => (C (t - t₀)).1ᵀ)
        (((1 / 2 : ℝ) • X) * U + (C 0).1 * 0) (-((1 / 2 : ℝ) • X)) h1 hCt'
      rw [sub_self] at h2
      have h3 := hmul_deriv (fun t => (C (t - t₀)).1 * U * (C (t - t₀)).1ᵀ)
        (fun t => (γ t).1)
        ((((1 / 2 : ℝ) • X) * U + (C 0).1 * 0) * (C 0).1ᵀ +
          ((C 0).1 * U) * (-((1 / 2 : ℝ) • X)))
        (X * (γ t₀).1) h2 hγ
      rw [sub_self] at h3
      intro i j
      have hfn_η : (fun t => (η A t).1 i j) =
          fun t => ((C (t - t₀)).1 * U * (C (t - t₀)).1ᵀ * (γ t).1) i j := rfl
      rw [hfn_η]
      have hC0m : (C 0).1 = 1 := by rw [hC0]; rfl
      have hUtU : Uᵀ * U = 1 := (uRot hm θ A).2.1
      have halg : (((1 / 2 : ℝ) • X * U + (1 : Matrix (Fin m) (Fin m) ℝ) * 0) *
              (1 : Matrix (Fin m) (Fin m) ℝ)ᵀ +
            1 * U * -((1 / 2 : ℝ) • X)) * (γ t₀).1 +
          1 * U * (1 : Matrix (Fin m) (Fin m) ℝ)ᵀ * (X * (γ t₀).1) =
          Y A * (U * (γ t₀).1) := by
        have hUtU' : Uᵀ * (U * (γ t₀).1) = (γ t₀).1 := by
          rw [← Matrix.mul_assoc Uᵀ U, hUtU, one_mul]
        have hUdef : (uRot hm θ A).1 = U := rfl
        simp only [Y, hUdef, mul_zero, add_zero, Matrix.transpose_one, mul_one, one_mul, mul_neg,
          Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, add_mul, smul_add, Matrix.mul_assoc]
        rw [hUtU']
        ext a b
        simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have hηval : (η A t₀).1 = U * (γ t₀).1 := by rw [hη0 A]; rfl
      have hval : (((((1 / 2 : ℝ) • X * U + (C 0).1 * 0) * (C 0).1ᵀ +
              (C 0).1 * U * -((1 / 2 : ℝ) • X)) * (γ t₀).1 +
            (C 0).1 * U * (C 0).1ᵀ * (X * (γ t₀).1)) : Matrix (Fin m) (Fin m) ℝ) i j =
          (Y A * (η A t₀).1) i j := by
        rw [hηval, hC0m]; exact congr_fun (congr_fun halg i) j
      have h3ij := h3 i j
      rwa [hval] at h3ij
    have hpw_deriv : ∀ A, HasDerivAt (fun t => g (η A t))
        (frobInner (D (uRot hm θ A * γ t₀)) (Y A)) t₀ := fun A => by
      have h := hg.2.2.2 (η A) t₀ (Y A) (hYskew A) (hη_deriv A)
      rwa [hη0 A] at h
    -- Uniform Lipschitz bound on `s⁻¹ (g (η A (t₀ + s)) - g (η A t₀))` for small `s ≠ 0`
    -- using the fact that `g` is globally Lipschitz on `SO(m)` (from Givens + Cayley; even
    -- simpler: prove `|g V - g W| ≤ C_g * frobNorm (V.1 - W.1)` for small `V - W`, or use `B`
    -- from a sequence `s_n → 0`).
    have hlip_eta : ∃ M₀ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ s : ℝ, |s| < δ → s ≠ 0 →
        ∀ A : SOGroup m, |s⁻¹ * (g (η A (t₀ + s)) - g (η A t₀))| ≤ M₀ := by
      -- For fixed `s`, `η A (t₀ + s) = (C s * U * C s⁻¹ * H s * U⁻¹) * (U * γ t₀)` with
      -- `frobNorm (η A (t₀ + s) - η A t₀) ≤ M₁ * |s|` uniformly in `A`!
      -- Express `W * V⁻¹` near `1` via inverse Cayley `Z = 2 (Q - 1)(Q + 1)⁻¹ ∈ so(m)`!
      have hdiffC : ∃ δ₁ > (0 : ℝ), ∃ B₁ > (0 : ℝ), ∀ s : ℝ, |s| < δ₁ →
          frobNorm ((C s).1 - 1) ≤ B₁ * |s| := by
        have hpos : ∀ i j : Fin m, ∃ d > (0 : ℝ), ∀ s : ℝ, |s| < d → s ≠ 0 →
            |s⁻¹ * ((C s).1 i j - (C 0).1 i j)| ≤ |((1 / 2 : ℝ) • X) i j| + 1 := fun i j => by
          have ht := hasDerivAt_iff_tendsto_slope_zero.mp (hCderiv i j)
          rw [Metric.tendsto_nhdsWithin_nhds] at ht
          obtain ⟨d, hd, hcl⟩ := ht 1 one_pos
          refine ⟨d, hd, fun s hs hne => ?_⟩
          have hc := hcl hne (by simpa [Real.dist_eq] using hs)
          rw [Real.dist_eq, smul_eq_mul] at hc
          have hle1 : |s⁻¹ * ((C s).1 i j - (C 0).1 i j)| ≤ |((1 / 2 : ℝ) • X) i j| + 1 := by
            have h1 := abs_sub_abs_le_abs_sub (s⁻¹ * ((C s).1 i j - (C 0).1 i j))
              (((1 / 2 : ℝ) • X) i j)
            have h2 : |s⁻¹ * ((C s).1 i j - (C 0).1 i j) - ((1 / 2 : ℝ) • X) i j| < 1 := by
              simpa only [zero_add] using hc
            linarith
          have hmul := mul_le_mul_of_nonneg_right hle1 (abs_nonneg s)
          rwa [← abs_mul, mul_comm, mul_inv_cancel_left₀ hne, hC0] at hmul
        let Mij : ℝ := (m : ℝ) * (frobNorm X + 1) + 1
        have hfin : ∃ d > (0 : ℝ), ∀ i j : Fin m, ∀ s : ℝ, |s| < d → s ≠ 0 →
            |(C s).1 i j - (1 : Matrix (Fin m) (Fin m) ℝ) i j| ≤
              (|((1 / 2 : ℝ) • X) i j| + 1) * |s| := by
          choose d hd hbd using hpos
          let Sfin : Finset ℝ := Finset.univ.image (fun p : Fin m × Fin m => d p.1 p.2)
          have hneS : Sfin.Nonempty :=
            ⟨d ⟨0, by omega⟩ ⟨0, by omega⟩,
            Finset.mem_image.mpr ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _, rfl⟩⟩
          refine ⟨Sfin.min' hneS, ?_, fun i j s hs hne => ?_⟩
          · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (Finset.min'_mem Sfin hneS)
            rw [← hp]; exact hd p.1 p.2
          · have hle : Sfin.min' hneS ≤ d i j :=
              Finset.min'_le Sfin _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
            have h1 := hbd i j s (lt_of_lt_of_le hs hle) hne
            rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hne), mul_comm] at h1
            rwa [hC0] at h1
        obtain ⟨d, hd, hbd⟩ := hfin
        have hMij_pos : 0 < Mij := by
          have := frobNorm_nonneg X; simp only [Mij]; positivity
        refine ⟨d, hd, Mij, hMij_pos, fun s hs => ?_⟩
        by_cases hne : s = 0
        · subst hne; simp [hC0, soGroup_one_val, frobNorm, frobNormSq_eq_sum]
        · refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hMij_pos.le (abs_nonneg s), ?_⟩
          rw [frobNormSq_eq_sum]
          have hle_entry : ∀ i j : Fin m, |((1 / 2 : ℝ) • X) i j| ≤ frobNorm X := fun i j => by
            have hsq : (X i j) ^ 2 ≤ frobNormSq X := by
              rw [frobNormSq_eq_sum]
              exact (Finset.single_le_sum (fun b _ => sq_nonneg (X i b)) (Finset.mem_univ j)).trans
                (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg (X a b))
                  (Finset.mem_univ i))
            have h1 : |X i j| ≤ frobNorm X := Real.abs_le_sqrt hsq
            have hfx : 0 ≤ frobNorm X := frobNorm_nonneg X
            change |(1 / 2 : ℝ) * X i j| ≤ frobNorm X
            rw [abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]; linarith
          calc
            ∑ i : Fin m, ∑ j : Fin m, ((C s).1 i j - (1 : Matrix (Fin m) (Fin m) ℝ) i j) ^ 2
                ≤ ∑ _i : Fin m, ∑ _j : Fin m, ((frobNorm X + 1) * |s|) ^ 2 :=
                  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                    rw [← sq_abs]
                    have he : |((1 / 2 : ℝ) • X) i j| + 1 ≤ frobNorm X + 1 := by
                      have h2 : |((1 / 2 : ℝ) • X) i j| = (1 / 2 : ℝ) * |X i j| := by
                        simp [Matrix.smul_apply, abs_mul]
                      linarith [hle_entry i j, abs_nonneg (X i j)]
                    have h1 := (hbd i j s hs hne).trans
                      (mul_le_mul_of_nonneg_right he (abs_nonneg s))
                    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
            _ ≤ (Mij * |s|) ^ 2 := by
                  have hfx : 0 ≤ frobNorm X := frobNorm_nonneg X
                  have hnn : 0 ≤ (m : ℝ) * (frobNorm X + 1) :=
                    mul_nonneg (Nat.cast_nonneg m) (by linarith)
                  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Mij]
                  rw [mul_pow, mul_pow, sq_abs]
                  have hm2 : (m : ℝ) * ((m : ℝ) * (frobNorm X + 1) ^ 2) ≤
                      ((m : ℝ) * (frobNorm X + 1) + 1) ^ 2 := by nlinarith
                  nlinarith [sq_nonneg s]
      have hdiffγ : ∃ δ₂ > (0 : ℝ), ∃ B₂ > (0 : ℝ), ∀ s : ℝ, |s| < δ₂ →
          frobNorm ((γ (t₀ + s)).1 - (γ t₀).1) ≤ B₂ * |s| := by
        have hpos : ∀ i j : Fin m, ∃ d > (0 : ℝ), ∀ s : ℝ, |s| < d → s ≠ 0 →
            |(γ (t₀ + s)).1 i j - (γ t₀).1 i j| ≤ (|(X * (γ t₀).1) i j| + 1) * |s| :=
          fun i j => by
            have ht := hasDerivAt_iff_tendsto_slope_zero.mp (hγ i j)
            rw [Metric.tendsto_nhdsWithin_nhds] at ht
            obtain ⟨d, hd, hcl⟩ := ht 1 one_pos
            refine ⟨d, hd, fun s hs hne => ?_⟩
            have hc := hcl hne (by simpa [Real.dist_eq] using hs)
            rw [Real.dist_eq, smul_eq_mul] at hc
            have h1 : |s⁻¹ * ((γ (t₀ + s)).1 i j - (γ t₀).1 i j)| ≤
                |(X * (γ t₀).1) i j| + 1 := by
              linarith [abs_sub_abs_le_abs_sub (s⁻¹ * ((γ (t₀ + s)).1 i j - (γ t₀).1 i j))
                ((X * (γ t₀).1) i j)]
            rwa [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hne), mul_comm] at h1
        choose d hd hbd using hpos
        let Sfin : Finset ℝ := Finset.univ.image (fun p : Fin m × Fin m => d p.1 p.2)
        have hneS : Sfin.Nonempty :=
          ⟨d ⟨0, by omega⟩ ⟨0, by omega⟩,
            Finset.mem_image.mpr ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _, rfl⟩⟩
        let B₂ : ℝ := (m : ℝ) * (frobNorm (X * (γ t₀).1) + 1) + 1
        have hB2_pos : 0 < B₂ := by
          have := frobNorm_nonneg (X * (γ t₀).1); simp only [B₂]; positivity
        refine ⟨Sfin.min' hneS, ?_, B₂, hB2_pos, fun s hs => ?_⟩
        · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (Finset.min'_mem Sfin hneS)
          rw [← hp]; exact hd p.1 p.2
        · by_cases hne : s = 0
          · subst hne; simp [frobNorm, frobNormSq_eq_sum]
          · refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hB2_pos.le (abs_nonneg s), ?_⟩
            rw [frobNormSq_eq_sum]
            calc
              ∑ i : Fin m, ∑ j : Fin m, ((γ (t₀ + s)).1 i j - (γ t₀).1 i j) ^ 2
                  ≤ ∑ _i : Fin m, ∑ _j : Fin m, ((frobNorm (X * (γ t₀).1) + 1) * |s|) ^ 2 :=
                    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                      have hle : Sfin.min' hneS ≤ d i j :=
                        Finset.min'_le Sfin _
                          (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
                      have hij : |(X * (γ t₀).1) i j| ≤ frobNorm (X * (γ t₀).1) :=
                        Real.abs_le_sqrt (by
                          rw [frobNormSq_eq_sum]
                          exact (Finset.single_le_sum (fun b _ => sq_nonneg _)
                            (Finset.mem_univ j)).trans (Finset.single_le_sum
                            (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _)
                            (Finset.mem_univ i)))
                      have h1 := (hbd i j s (lt_of_lt_of_le hs hle) hne).trans
                        (mul_le_mul_of_nonneg_right (add_le_add_left hij 1) (abs_nonneg s))
                      rw [← sq_abs]
                      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
              _ ≤ (B₂ * |s|) ^ 2 := by
                    have hfx := frobNorm_nonneg (X * (γ t₀).1)
                    have hnn : 0 ≤ (m : ℝ) * (frobNorm (X * (γ t₀).1) + 1) :=
                      mul_nonneg (Nat.cast_nonneg m) (by linarith)
                    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, B₂]
                    rw [mul_pow, mul_pow, sq_abs]
                    have hm2 : (m : ℝ) * ((m : ℝ) * (frobNorm (X * (γ t₀).1) + 1) ^ 2) ≤
                        ((m : ℝ) * (frobNorm (X * (γ t₀).1) + 1) + 1) ^ 2 := by nlinarith
                    nlinarith [sq_nonneg s]
      obtain ⟨δ₁, hδ₁, B₁, hB₁, hCbd⟩ := hdiffC
      obtain ⟨δ₂, hδ₂, B₂, hB₂, hγbd⟩ := hdiffγ
      let Btot : ℝ := 2 * B₁ + B₂
      have hBtot : 0 < Btot := by positivity
      -- Local Lipschitzness of `g` via inverse Cayley when `frobNorm (W - V) ≤ 1`:
      -- `Q = W * V⁻¹` has `‖Q - 1‖_F ≤ 1`, so `1 + Q` is invertible with `‖(1+Q)⁻¹ v‖₂ ≤ ‖v‖₂`,
      -- `Z = 2 (Q - 1)(1 + Q)⁻¹` is skew-symmetric with `‖Z‖_F ≤ 2 ‖Q - 1‖_F`, and the Cayley
      -- curve `u ∈ [0, 1] ↦ (1 + (u/2) Z)(1 - (u/2) Z)⁻¹ * V` connects `V` to `W` with speed
      -- `≤ 2 ‖Z‖_F ≤ 4 ‖W - V‖_F`, giving `|g W - g V| ≤ 4 K ‖W - V‖_F`!
      have hloc_lip : ∀ W V : SOGroup m, frobNorm (W.1 - V.1) ≤ 1 →
          |g W - g V| ≤ 4 * (K + 1) * frobNorm (W.1 - V.1) := by
        intro W V hWV
        let Q : Matrix (Fin m) (Fin m) ℝ := W.1 * V.1ᵀ
        have hQorth : Qᵀ * Q = 1 := (W * V⁻¹).2.1
        have hQorth' : Q * Qᵀ = 1 := soGroup_mul_transpose (W * V⁻¹)
        have hQ1 : frobNorm (Q - 1) = frobNorm (W.1 - V.1) := by
          have h : Q - 1 = (W.1 - V.1) * V.1ᵀ := by
            simp [Q, sub_mul, soGroup_mul_transpose V]
          rw [h, frobNorm_mul_orth _ (by simpa using V.2.1)]
        have hQle : frobNorm (Q - 1) ≤ 1 := hQ1.trans_le hWV
        -- Lower bound `‖(1 + Q) v‖₂ ≥ ‖v‖₂` (since `‖(1 + Q) v‖₂ = ‖2v + (Q - 1) v‖₂ ≥ ‖v‖₂`).
        have h1Q_lb : ∀ v : Fin m → ℝ,
            dotProduct v v ≤ dotProduct ((1 + Q) *ᵥ v) ((1 + Q) *ᵥ v) := fun v => by
          have hmv : ∀ x, dotProduct ((Q - 1) *ᵥ x) ((Q - 1) *ᵥ x) ≤ dotProduct x x := fun x => by
            have hcs : ∀ i : Fin m, (((Q - 1) *ᵥ x) i) ^ 2 ≤
                (∑ j : Fin m, ((Q - 1) i j) ^ 2) * dotProduct x x := fun i => by
              simpa [Matrix.mulVec, dotProduct, sq] using
                Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => (Q - 1) i j) x
            calc
              dotProduct ((Q - 1) *ᵥ x) ((Q - 1) *ᵥ x)
                  = ∑ i : Fin m, (((Q - 1) *ᵥ x) i) ^ 2 := by simp [dotProduct, sq]
              _ ≤ (∑ i : Fin m, ∑ j : Fin m, ((Q - 1) i j) ^ 2) * dotProduct x x := by
                    rw [Finset.sum_mul]
                    exact Finset.sum_le_sum fun i _ => hcs i
              _ = frobNormSq (Q - 1) * dotProduct x x := by rw [frobNormSq_eq_sum]
              _ ≤ 1 * dotProduct x x := by
                    refine mul_le_mul_of_nonneg_right ?_
                      (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
                    have := pow_le_pow_left₀ (frobNorm_nonneg _) hQle 2
                    rwa [sq_frobNorm, one_pow] at this
              _ = dotProduct x x := one_mul _
          have hexp : (1 + Q) *ᵥ v = (2 : ℝ) • v + (Q - 1) *ᵥ v := by
            ext i; simp [Matrix.add_mulVec, Matrix.sub_mulVec]; ring
          have hcs : dotProduct v ((Q - 1) *ᵥ v) ^ 2 ≤
              dotProduct v v * dotProduct ((Q - 1) *ᵥ v) ((Q - 1) *ᵥ v) := by
            simpa only [dotProduct, sq] using
              Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) v ((Q - 1) *ᵥ v)
          have hvv : 0 ≤ dotProduct v v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
          have hbd : -dotProduct v v ≤ dotProduct v ((Q - 1) *ᵥ v) := by
            have h1 : dotProduct v ((Q - 1) *ᵥ v) ^ 2 ≤ (dotProduct v v) ^ 2 := by
              calc dotProduct v ((Q - 1) *ᵥ v) ^ 2 ≤ dotProduct v v * dotProduct v v :=
                  hcs.trans (mul_le_mul_of_nonneg_left (hmv v) hvv)
                _ = (dotProduct v v) ^ 2 := (sq _).symm
            nlinarith
          have hnorm : dotProduct ((1 + Q) *ᵥ v) ((1 + Q) *ᵥ v) =
              4 * dotProduct v v + 4 * dotProduct v ((Q - 1) *ᵥ v) +
                dotProduct ((Q - 1) *ᵥ v) ((Q - 1) *ᵥ v) := by
            rw [hexp]
            simp [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
              smul_eq_mul, dotProduct_comm ((Q - 1) *ᵥ v) v]
            ring
          have hcs2 : dotProduct v ((Q - 1) *ᵥ v) ^ 2 ≤
              dotProduct v v * dotProduct ((Q - 1) *ᵥ v) ((Q - 1) *ᵥ v) := hcs
          have hnn : 0 ≤ dotProduct ((Q - 1) *ᵥ v) ((Q - 1) *ᵥ v) :=
            Finset.sum_nonneg fun _ _ => mul_self_nonneg _
          by_cases hvv0 : dotProduct v v = 0
          · linarith
          · have hvvp : 0 < dotProduct v v := lt_of_le_of_ne hvv (Ne.symm hvv0)
            nlinarith [sq_nonneg (dotProduct v v + dotProduct v ((Q - 1) *ᵥ v)),
              sq_nonneg (2 * dotProduct v v + dotProduct v ((Q - 1) *ᵥ v))]
        have h1Q_det : IsUnit (1 + Q).det := by
          rw [isUnit_iff_ne_zero]
          intro hd
          obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
          have h := h1Q_lb v
          rw [hv, dotProduct_zero] at h
          have h0 : ∑ i : Fin m, (v i) ^ 2 = 0 :=
            le_antisymm (by simpa [dotProduct, sq] using h)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h0
          exact hv0 (funext fun i => sq_eq_zero_iff.mp (h0 i (Finset.mem_univ i)))
        have h1Q_inv : (1 + Q) * (1 + Q)⁻¹ = 1 ∧ (1 + Q)⁻¹ * (1 + Q) = 1 :=
          ⟨Matrix.mul_nonsing_inv _ h1Q_det, Matrix.nonsing_inv_mul _ h1Q_det⟩
        have h1Q_con : ∀ y, dotProduct ((1 + Q)⁻¹ *ᵥ y) ((1 + Q)⁻¹ *ᵥ y) ≤ dotProduct y y := by
          intro y
          have h := h1Q_lb ((1 + Q)⁻¹ *ᵥ y)
          rwa [Matrix.mulVec_mulVec, h1Q_inv.1, Matrix.one_mulVec] at h
        let Z : Matrix (Fin m) (Fin m) ℝ := (2 : ℝ) • ((Q - 1) * (1 + Q)⁻¹)
        have hZskew : Zᵀ = -Z := by
          have hcomm : (1 + Q)ᵀ * (Q - 1) = -((Q - 1)ᵀ * (1 + Q)) := by
            simp [Matrix.transpose_add, Matrix.transpose_sub, mul_sub, sub_mul, add_mul,
              mul_add, hQorth]
            abel
          have hinvt : ((1 + Q)⁻¹)ᵀ * (1 + Q)ᵀ = 1 := by
            have := congr_arg Matrix.transpose h1Q_inv.1
            simpa [Matrix.transpose_mul] using this
          have h1 : ((Q - 1) * (1 + Q)⁻¹)ᵀ = -((Q - 1) * (1 + Q)⁻¹) := by
            calc
              ((Q - 1) * (1 + Q)⁻¹)ᵀ
                  = ((1 + Q)⁻¹)ᵀ * ((Q - 1)ᵀ * (1 + Q)) * (1 + Q)⁻¹ := by
                    simp [Matrix.transpose_mul, Matrix.mul_assoc, h1Q_inv.1]
              _ = -(((1 + Q)⁻¹)ᵀ * (1 + Q)ᵀ * (Q - 1) * (1 + Q)⁻¹) := by
                    have hcomm' : (Q - 1)ᵀ * (1 + Q) = -((1 + Q)ᵀ * (Q - 1)) := by
                      rw [hcomm, neg_neg]
                    rw [hcomm']; simp [mul_neg, neg_mul, Matrix.mul_assoc]
              _ = -((Q - 1) * (1 + Q)⁻¹) := by rw [hinvt, one_mul]
          simp [Z, Matrix.transpose_smul, h1]
        have hZnorm : frobNorm Z ≤ 2 * frobNorm (W.1 - V.1) := by
          rw [frobNorm_smul, show |(2 : ℝ)| = 2 by norm_num, ← hQ1]
          refine mul_le_mul_of_nonneg_left ?_ zero_le_two
          exact Real.sqrt_le_sqrt
            (frobNormSq_mul_contraction_right _ (transpose_contraction h1Q_con))
        -- Smooth Cayley path `ξ u = (1 + (u/2) Z)(1 - (u/2) Z)⁻¹ * V` from `V` to `W`.
        let Au : ℝ → Matrix (Fin m) (Fin m) ℝ := fun u => 1 + (u / 2) • Z
        let Bu : ℝ → Matrix (Fin m) (Fin m) ℝ := fun u => 1 - (u / 2) • Z
        have hBu_lb : ∀ u x, dotProduct x x ≤ dotProduct (Bu u *ᵥ x) (Bu u *ᵥ x) := fun u x => by
          have hZx : dotProduct x (Z *ᵥ x) = 0 := by
            have h1 : dotProduct x (Z *ᵥ x) = -dotProduct x (Z *ᵥ x) := by
              conv_lhs => rw [dotProduct_comm, dotProduct_mulVec_left,
                hZskew, Matrix.neg_mulVec, dotProduct_neg]
            linarith
          have hexp : dotProduct (Bu u *ᵥ x) (Bu u *ᵥ x) =
              dotProduct x x + (u / 2) ^ 2 * dotProduct (Z *ᵥ x) (Z *ᵥ x) := by
            simp only [Bu, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
              dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
              hZx, dotProduct_comm (Z *ᵥ x) x]
            ring
          rw [hexp]
          have hnn : 0 ≤ dotProduct (Z *ᵥ x) (Z *ᵥ x) :=
            Finset.sum_nonneg fun _ _ => mul_self_nonneg _
          nlinarith [sq_nonneg (u / 2)]
        have hBu_det : ∀ u, IsUnit (Bu u).det := fun u => by
          rw [isUnit_iff_ne_zero]; intro hd
          obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
          have h := hBu_lb u x
          rw [hx, dotProduct_zero] at h
          have h0 : ∑ i : Fin m, (x i) ^ 2 = 0 :=
            le_antisymm (by simpa [dotProduct, sq] using h)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h0
          exact hx0 (funext fun i => sq_eq_zero_iff.mp (h0 i (Finset.mem_univ i)))
        have hBu_inv : ∀ u, Bu u * (Bu u)⁻¹ = 1 ∧ (Bu u)⁻¹ * Bu u = 1 := fun u =>
          ⟨Matrix.mul_nonsing_inv _ (hBu_det u), Matrix.nonsing_inv_mul _ (hBu_det u)⟩
        have hBu_con : ∀ u y,
            dotProduct ((Bu u)⁻¹ *ᵥ y) ((Bu u)⁻¹ *ᵥ y) ≤ dotProduct y y := fun u y => by
          have h := hBu_lb u ((Bu u)⁻¹ *ᵥ y)
          rwa [Matrix.mulVec_mulVec, (hBu_inv u).1, Matrix.one_mulVec] at h
        have hBu_comm : ∀ u, Au u * (Bu u)⁻¹ = (Bu u)⁻¹ * Au u := fun u => by
          have hAB : Au u * Bu u = Bu u * Au u := by
            simp only [Au, Bu, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
              Matrix.smul_mul, Matrix.mul_smul, smul_smul]; abel
          calc
            Au u * (Bu u)⁻¹ = ((Bu u)⁻¹ * Bu u) * (Au u * (Bu u)⁻¹) := by
              rw [(hBu_inv u).2, one_mul]
            _ = (Bu u)⁻¹ * (Bu u * Au u) * (Bu u)⁻¹ := by simp only [Matrix.mul_assoc]
            _ = (Bu u)⁻¹ * (Au u * (Bu u * (Bu u)⁻¹)) := by
              rw [← hAB]; simp only [Matrix.mul_assoc]
            _ = (Bu u)⁻¹ * Au u := by rw [(hBu_inv u).1, mul_one]
        let Cu : ℝ → SOGroup m := fun u =>
          ⟨Au u * (Bu u)⁻¹,
            by
              have hAt : (Au u)ᵀ = Bu u := by
                simp [Au, Bu, Matrix.transpose_add, Matrix.transpose_smul, hZskew, sub_eq_add_neg]
              have hBt : (Bu u)ᵀ = Au u := by
                simp [Au, Bu, Matrix.transpose_smul, hZskew, sub_eq_add_neg]
              have ht : ((Bu u)⁻¹)ᵀ * Au u = 1 := by
                have := congr_arg Matrix.transpose (hBu_inv u).1
                simpa [Matrix.transpose_mul, hBt] using this
              rw [Matrix.transpose_mul, hAt, hBu_comm u, Matrix.mul_assoc,
                ← Matrix.mul_assoc (Bu u), (hBu_inv u).1, one_mul, ht],
            by
              have hBt : (Bu u)ᵀ = Au u := by
                simp [Au, Bu, Matrix.transpose_smul, hZskew, sub_eq_add_neg]
              have h := congr_arg Matrix.det (hBu_inv u).1
              rw [Matrix.det_mul, Matrix.det_one] at h
              rw [Matrix.det_mul, ← hBt, Matrix.det_transpose, h]⟩
        let ξ : ℝ → SOGroup m := fun u => Cu u * V
        have hξ0 : ξ 0 = V := by
          apply Subtype.ext; change Au 0 * (Bu 0)⁻¹ * V.1 = V.1; simp [Au, Bu]
        have hξ1 : ξ 1 = W := by
          apply Subtype.ext
          have hB1 : Bu 1 = (2 : ℝ) • (1 + Q)⁻¹ := by
            have h : Bu 1 * (1 + Q) = (2 : ℝ) • 1 := by
              simp only [Bu, Z, sub_mul, one_mul, Matrix.smul_mul, smul_smul]
              norm_num
              rw [Matrix.mul_assoc, h1Q_inv.2, mul_one]
              ext i j; simp [Matrix.smul_apply]; ring
            calc
              Bu 1 = Bu 1 * (1 + Q) * (1 + Q)⁻¹ := by simp [Matrix.mul_assoc, h1Q_inv.1]
              _ = (2 : ℝ) • (1 + Q)⁻¹ := by rw [h, Matrix.smul_mul, one_mul]
          have hA1 : Au 1 = Q * Bu 1 := by
            have h : Au 1 * (1 + Q) = (2 : ℝ) • Q := by
              simp only [Au, Z, add_mul, one_mul, Matrix.smul_mul, smul_smul]
              norm_num
              rw [Matrix.mul_assoc, h1Q_inv.2, mul_one]
              ext i j; simp [Matrix.smul_apply]; ring
            calc
              Au 1 = Au 1 * (1 + Q) * (1 + Q)⁻¹ := by simp [Matrix.mul_assoc, h1Q_inv.1]
              _ = Q * Bu 1 := by rw [h, hB1, Matrix.smul_mul, Matrix.mul_smul]
          change Au 1 * (Bu 1)⁻¹ * V.1 = W.1
          rw [hA1, Matrix.mul_assoc Q, (hBu_inv 1).1, mul_one]
          simp [Q, Matrix.mul_assoc, V.2.1]
        have hBu_cont : Continuous (fun u => (Bu u)⁻¹) := by
          have hBc : Continuous Bu := by simp only [Bu]; fun_prop
          have hinv_eq : ∀ u, (Bu u)⁻¹ = ((Bu u).det)⁻¹ • (Bu u).adjugate := fun u => by
            rw [Matrix.inv_def, Ring.inverse_eq_inv']
          simp_rw [hinv_eq]
          refine (Continuous.inv₀ hBc.matrix_det fun u => (hBu_det u).ne_zero).smul ?_
          refine continuous_pi fun i => continuous_pi fun j => ?_
          simp_rw [Matrix.adjugate_apply]
          have hupd : Continuous (fun u => (Bu u).updateRow j (Pi.single i 1)) :=
            continuous_pi fun a => continuous_pi fun b => by
              simp only [Matrix.updateRow_apply]
              by_cases haj : a = j
              · simp only [haj, ↓reduceIte]; exact continuous_const
              · simp only [haj, ↓reduceIte]
                exact (continuous_apply b).comp ((continuous_apply a).comp hBc)
          exact hupd.matrix_det
        let Zu : ℝ → Matrix (Fin m) (Fin m) ℝ := fun u => (Bu u)⁻¹ * Z * ((Bu u)⁻¹)ᵀ
        have hZu_skew : ∀ u, (Zu u)ᵀ = -Zu u := fun u => by
          simp [Zu, Matrix.transpose_mul, hZskew, Matrix.mul_assoc]
        have hZu_norm : ∀ u, frobNorm (Zu u) ≤ frobNorm Z := fun u => by
          have h1 : frobNormSq (Zu u) ≤ frobNormSq ((Bu u)⁻¹ * Z) :=
            frobNormSq_mul_contraction_right _ (by simpa using hBu_con u)
          have h2 : frobNormSq ((Bu u)⁻¹ * Z) ≤ frobNormSq Z :=
            frobNormSq_mul_contraction_left (hBu_con u) Z
          exact Real.sqrt_le_sqrt (h1.trans h2)
        have hξ_deriv : ∀ u : ℝ, HasDerivAt (fun t => g (ξ t))
            (frobInner (D (ξ u)) (Zu u)) u := fun u => by
          refine hg.2.2.2 ξ u (Zu u) (hZu_skew u) fun i j => ?_
          -- `Cu (u + s) - Cu u = s • ((Bu u)⁻¹ * Z * (Bu (u + s))⁻¹)`!
          have hdiff : ∀ s : ℝ, (Cu (u + s)).1 - (Cu u).1 =
              s • ((Bu u)⁻¹ * Z * (Bu (u + s))⁻¹) := fun s => by
            have h1 : (Cu (u + s)).1 - (Cu u).1 =
                (Bu u)⁻¹ * (Bu u * Au (u + s) - Au u * Bu (u + s)) * (Bu (u + s))⁻¹ := by
              have ht1 : (Bu u)⁻¹ * (Bu u * Au (u + s)) * (Bu (u + s))⁻¹ = (Cu (u + s)).1 := by
                rw [← Matrix.mul_assoc (Bu u)⁻¹ (Bu u), (hBu_inv u).2, one_mul]
              have ht2 : (Bu u)⁻¹ * (Au u * Bu (u + s)) * (Bu (u + s))⁻¹ = (Cu u).1 := by
                rw [Matrix.mul_assoc (Bu u)⁻¹, Matrix.mul_assoc (Au u), (hBu_inv (u + s)).1,
                  mul_one, ← hBu_comm u]
              rw [Matrix.mul_sub (Bu u)⁻¹, Matrix.sub_mul, ht1, ht2]
            have h2 : Bu u * Au (u + s) - Au u * Bu (u + s) = s • Z := by
              simp only [Au, Bu, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
                Matrix.smul_mul, Matrix.mul_smul, smul_smul]
              ext a b; simp [Matrix.smul_apply]; ring
            rw [h1, h2, Matrix.mul_smul, Matrix.smul_mul]
          have hZuC : Zu u * (Cu u).1 = (Bu u)⁻¹ * Z * (Bu u)⁻¹ := by
            have hBt : (Bu u)ᵀ = Au u := by
              simp [Au, Bu, Matrix.transpose_smul, hZskew, sub_eq_add_neg]
            have ht : ((Bu u)⁻¹)ᵀ * Au u = 1 := by
              have := congr_arg Matrix.transpose (hBu_inv u).1
              simpa [Matrix.transpose_mul, hBt] using this
            simp only [Zu, Cu, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc ((Bu u)⁻¹)ᵀ (Au u), ht, one_mul]
          rw [hasDerivAt_iff_tendsto_slope_zero]
          have hsl : ∀ᶠ s : ℝ in 𝓝[≠] 0,
              s⁻¹ • ((ξ (u + s)).1 i j - (ξ u).1 i j) =
                ((Bu u)⁻¹ * Z * (Bu (u + s))⁻¹ * V.1) i j := by
            filter_upwards [self_mem_nhdsWithin] with s hs
            have hmat : (Cu (u + s)).1 * V.1 - (Cu u).1 * V.1 =
                s • ((Bu u)⁻¹ * Z * (Bu (u + s))⁻¹ * V.1) := by
              rw [← sub_mul, hdiff s, Matrix.smul_mul]
            have h := congr_fun (congr_fun hmat i) j
            change s⁻¹ * (((Cu (u + s)).1 * V.1 - (Cu u).1 * V.1) i j) = _
            rw [h, Matrix.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hs]
          refine Tendsto.congr' (Filter.EventuallyEq.symm hsl) ?_
          have hc : Continuous (fun s => ((Bu u)⁻¹ * Z * (Bu (u + s))⁻¹ * V.1) i j) := by
            have hm1 : Continuous (fun s => (Bu u)⁻¹ * Z * (Bu (u + s))⁻¹ * V.1) :=
              ((continuous_const.matrix_mul
                (hBu_cont.comp (continuous_const.add continuous_id))).matrix_mul continuous_const)
            exact (continuous_apply j).comp ((continuous_apply i).comp hm1)
          have h0 : ((Bu u)⁻¹ * Z * (Bu (u + 0))⁻¹ * V.1) i j = (Zu u * (ξ u).1) i j := by
            change ((Bu u)⁻¹ * Z * (Bu (u + 0))⁻¹ * V.1) i j = (Zu u * ((Cu u).1 * V.1)) i j
            rw [add_zero, ← Matrix.mul_assoc (Zu u), hZuC]
          rw [← h0]
          exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hcont_int : Continuous (fun u => frobInner (D (ξ u)) (Zu u)) := by
          have hCu_c : Continuous Cu :=
            Continuous.subtype_mk ((by simp only [Au]; fun_prop : Continuous Au).matrix_mul
              hBu_cont) _
          have hDc : Continuous (fun u => D (ξ u)) := hg.2.1.comp (hCu_c.mul continuous_const)
          have hZc : Continuous Zu :=
            (hBu_cont.matrix_mul continuous_const).matrix_mul hBu_cont.matrix_transpose
          exact continuous_frobInner hDc hZc
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
          (fun u _ => hξ_deriv u) (hcont_int.intervalIntegrable 0 1)
        rw [hξ1, hξ0] at hftc
        rw [← hftc]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
          (C := 4 * (K + 1) * frobNorm (W.1 - V.1)) fun u _ => by
            rw [Real.norm_eq_abs]
            have h1 := (abs_frobInner_le (D (ξ u)) (Zu u)).trans
              (mul_le_mul (hDK (ξ u)) ((hZu_norm u).trans hZnorm)
                (frobNorm_nonneg _) hK)
            nlinarith [frobNorm_nonneg (W.1 - V.1)]
        simpa [Real.norm_eq_abs] using hbd
      let δ : ℝ := min (min δ₁ δ₂) (1 / (Btot + 1))
      have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (by positivity)
      refine ⟨4 * (K + 1) * Btot, by positivity, δ, hδ, fun s hs hne A => ?_⟩
      have hs1 : |s| < δ₁ := lt_of_lt_of_le hs ((min_le_left _ _).trans (min_le_left _ _))
      have hs2 : |s| < δ₂ := lt_of_lt_of_le hs ((min_le_left _ _).trans (min_le_right _ _))
      have hs3 : |s| < 1 / (Btot + 1) := lt_of_lt_of_le hs (min_le_right _ _)
      have heta_frob : frobNorm ((η A (t₀ + s)).1 - (η A t₀).1) ≤ Btot * |s| := by
        let U := (uRot hm θ A).1
        have hU1 : Uᵀ * U = 1 := (uRot hm θ A).2.1
        have hU2 : U * Uᵀ = 1 := soGroup_mul_transpose (uRot hm θ A)
        have hadd : t₀ + s - t₀ = s := by ring
        have hdecomp : (η A (t₀ + s)).1 - (η A t₀).1 =
            ((C s).1 - 1) * U * (C s).1ᵀ * (γ (t₀ + s)).1 +
              U * ((C s).1 - 1)ᵀ * (γ (t₀ + s)).1 +
              U * ((γ (t₀ + s)).1 - (γ t₀).1) := by
          simp only [η, hadd, sub_self, hC0, soGroup_mul_val, soGroup_inv_val, soGroup_one_val,
            one_mul, Matrix.transpose_one, mul_one, U]
          simp [sub_mul, mul_sub, Matrix.transpose_sub, Matrix.mul_assoc]
        rw [hdecomp]
        have ht1 : frobNorm (((C s).1 - 1) * U * (C s).1ᵀ * (γ (t₀ + s)).1) =
            frobNorm ((C s).1 - 1) := by
          rw [frobNorm_mul_orth _ (soGroup_mul_transpose _),
            frobNorm_mul_orth _ (by simpa using (C s).2.1), frobNorm_mul_orth _ hU2]
        have ht2 : frobNorm (U * ((C s).1 - 1)ᵀ * (γ (t₀ + s)).1) =
            frobNorm ((C s).1 - 1) := by
          rw [frobNorm_mul_orth _ (soGroup_mul_transpose _), frobNorm_orth_mul hU1,
            frobNorm_transpose]
        have ht3 : frobNorm (U * ((γ (t₀ + s)).1 - (γ t₀).1)) =
            frobNorm ((γ (t₀ + s)).1 - (γ t₀).1) := frobNorm_orth_mul hU1 _
        let T1 := ((C s).1 - 1) * U * (C s).1ᵀ * (γ (t₀ + s)).1
        let T2 := U * ((C s).1 - 1)ᵀ * (γ (t₀ + s)).1
        let T3 := U * ((γ (t₀ + s)).1 - (γ t₀).1)
        have htri : frobNorm (T1 + T2 + T3) ≤ frobNorm T1 + frobNorm T2 + frobNorm T3 :=
          (frobNorm_add_le (T1 + T2) T3).trans (add_le_add_left (frobNorm_add_le T1 T2) _)
        rw [ht1, ht2, ht3] at htri
        have hC := hCbd s hs1
        have hG := hγbd s hs2
        exact htri.trans (by simp only [Btot]; linarith)
      have hle1 : frobNorm ((η A (t₀ + s)).1 - (η A t₀).1) ≤ 1 := by
        refine heta_frob.trans ?_
        have h1 : |s| * (Btot + 1) ≤ 1 := ((lt_div_iff₀ (by positivity)).mp hs3).le
        nlinarith [abs_nonneg s]
      have hglip := (hloc_lip (η A (t₀ + s)) (η A t₀) hle1).trans
        (mul_le_mul_of_nonneg_left heta_frob (by positivity))
      rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hne)]
      linarith
    obtain ⟨M₀, _, δ, hδ, hdom⟩ := hlip_eta
    rw [hasDerivAt_iff_tendsto_slope_zero, hfrob_D']
    have hsl_eq : ∀ s : ℝ,
        s⁻¹ • (markovRot hm θ g (γ (t₀ + s)) - markovRot hm θ g (γ t₀)) =
          ∫ A : SOGroup m, s⁻¹ * (g (η A (t₀ + s)) - g (η A t₀)) ∂haarSO m := fun s => by
      have hint_t : ∀ r : ℝ, Integrable (fun A => g (η A r)) (haarSO m) := fun r => by
        have hc : Continuous (fun A => g (η A r)) :=
          hg.1.comp ((((continuous_const.mul hu).mul continuous_const).mul continuous_const))
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [hshift (t₀ + s), hshift t₀, smul_eq_mul, ← integral_sub (hint_t _) (hint_t _),
        ← integral_const_mul]
    simp_rw [hsl_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M₀) ?_ ?_
      (integrable_const M₀) ?_
    · refine Eventually.of_forall fun s => ?_
      have hc : Continuous (fun A => s⁻¹ * (g (η A (t₀ + s)) - g (η A t₀))) :=
        continuous_const.mul
          ((hg.1.comp (((continuous_const.mul hu).mul continuous_const).mul continuous_const)).sub
            (hg.1.comp (((continuous_const.mul hu).mul continuous_const).mul continuous_const)))
      exact hc.aestronglyMeasurable
    · have hmem : {s : ℝ | |s| < δ ∧ s ≠ 0} ∈ 𝓝[≠] (0 : ℝ) := by
        rw [mem_nhdsWithin]
        refine ⟨Metric.ball 0 δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, fun s hs => ?_⟩
        exact ⟨by simpa [Real.dist_eq] using hs.1, hs.2⟩
      filter_upwards [hmem] with s hs
      exact Eventually.of_forall fun A => by
        rw [Real.norm_eq_abs]; exact hdom s hs.1 hs.2 A
    · exact Eventually.of_forall fun A =>
        hasDerivAt_iff_tendsto_slope_zero.mp (hpw_deriv A)
  refine ⟨D', ⟨hPg_cont, hD'_cont, hD'_skew, hD'_deriv⟩, fun V => ?_⟩
  -- Bound `frobNorm (D' V)` by testing against unit skew-symmetric `X`.
  let rθ : ℝ := 1 - (((m : ℝ) - 2) / ((m : ℝ) * ((m : ℝ) - 1))) * (1 - Real.cos θ)
  have hm' : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcos1 : 0 < 1 - Real.cos θ := by
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθpi.le hθ0
    rw [Real.cos_zero] at hlt; linarith
  have hcos2 : 1 - Real.cos θ < 2 := by
    have hgt : -1 < Real.cos θ := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi hθ0.le le_rfl hθpi
      rwa [Real.cos_pi] at this
    linarith
  have hfrac_pos : 0 < ((m : ℝ) - 2) / ((m : ℝ) * ((m : ℝ) - 1)) := by
    apply div_pos <;> nlinarith
  have hfrac_le : 2 * (((m : ℝ) - 2) / ((m : ℝ) * ((m : ℝ) - 1))) * (1 - Real.cos θ) < 1 := by
    have hden : 0 < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
    rw [show 2 * (((m : ℝ) - 2) / ((m : ℝ) * ((m : ℝ) - 1))) * (1 - Real.cos θ) =
      (2 * ((m : ℝ) - 2) * (1 - Real.cos θ)) / ((m : ℝ) * ((m : ℝ) - 1)) by ring,
      div_lt_one hden]
    nlinarith
  have hrθ_nn : 0 ≤ rθ := by
    change 0 ≤ 1 - _
    linarith
  by_cases hD0 : frobNorm (D' V) = 0
  · rw [hD0]; exact mul_nonneg hrθ_nn hK
  · have hDpos : 0 < frobNorm (D' V) := lt_of_le_of_ne (frobNorm_nonneg _) (Ne.symm hD0)
    let X : Matrix (Fin m) (Fin m) ℝ := (frobNorm (D' V))⁻¹ • D' V
    have hXskew : Xᵀ = -X := by simp [X, Matrix.transpose_smul, hD'_skew V]
    have hXnorm : frobNormSq X = 1 := by
      rw [← sq_frobNorm, frobNorm_smul, abs_of_pos (inv_pos.mpr hDpos),
        inv_mul_cancel₀ hDpos.ne', one_pow]
    have hpair : frobInner (D' V) X = frobNorm (D' V) := by
      rw [frobInner_smul_right, ← frobNormSq, ← sq_frobNorm, sq,
        inv_mul_cancel_left₀ hDpos.ne']
    rw [← hpair, hfrob_D']
    let φ : SOGroup m → ℝ := fun A =>
      frobNorm ((1 / 2 : ℝ) • (X + (uRot hm θ A).1 * X * (uRot hm θ A).1ᵀ))
    have hφ_cont : Continuous φ := by
      simp only [φ, frobNorm, frobNormSq, frobInner]
      have hu1 : Continuous (fun A => (uRot hm θ A).1) := continuous_subtype_val.comp hu
      have hmat : Continuous (fun A =>
          (1 / 2 : ℝ) • (X + (uRot hm θ A).1 * X * (uRot hm θ A).1ᵀ)) :=
        (continuous_const : Continuous fun _ : SOGroup m => (1 / 2 : ℝ)).smul
          (continuous_const.add
            ((hu1.matrix_mul continuous_const).matrix_mul hu1.matrix_transpose))
      refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun j _ => ?_)
      have hij : Continuous (fun A =>
          ((1 / 2 : ℝ) • (X + (uRot hm θ A).1 * X * (uRot hm θ A).1ᵀ)) i j) :=
        (continuous_apply j).comp ((continuous_apply i).comp hmat)
      exact hij.mul hij
    have hint_lhs : Integrable (fun A => frobInner (D (uRot hm θ A * V))
        ((1 / 2 : ℝ) • (X + (uRot hm θ A).1 * X * (uRot hm θ A).1ᵀ))) (haarSO m) := by
      have hDc : Continuous (fun A => D (uRot hm θ A * V)) :=
        hg.2.1.comp (hu.mul continuous_const)
      have hu1 : Continuous (fun A => (uRot hm θ A).1) := continuous_subtype_val.comp hu
      have hMc : Continuous (fun A =>
          (1 / 2 : ℝ) • (X + (uRot hm θ A).1 * X * (uRot hm θ A).1ᵀ)) :=
        (continuous_const : Continuous fun _ : SOGroup m => (1 / 2 : ℝ)).smul
          (continuous_const.add
            ((hu1.matrix_mul continuous_const).matrix_mul hu1.matrix_transpose))
      have hc : Continuous (fun A => frobInner (D (uRot hm θ A * V))
          ((1 / 2 : ℝ) • (X + (uRot hm θ A).1 * X * (uRot hm θ A).1ᵀ))) := by
        simp only [frobInner]
        refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
        exact (((continuous_apply j).comp ((continuous_apply i).comp hDc)).mul
          ((continuous_apply j).comp ((continuous_apply i).comp hMc)))
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hφ_int : Integrable φ (haarSO m) :=
      hφ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hφ2_int : Integrable (fun A => (φ A) ^ 2) (haarSO m) :=
      (hφ_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hstep1 : ∫ A, frobInner (D (uRot hm θ A * V))
        ((1 / 2 : ℝ) • (X + (uRot hm θ A).1 * X * (uRot hm θ A).1ᵀ)) ∂haarSO m ≤
        K * ∫ A, φ A ∂haarSO m := by
      rw [← integral_const_mul]
      refine integral_mono_ae hint_lhs (hφ_int.const_mul K) (Eventually.of_forall fun A => ?_)
      exact (frobInner_le _ _).trans (mul_le_mul_of_nonneg_right (hDK _) (frobNorm_nonneg _))
    have hcs : ∫ A, φ A ∂haarSO m ≤ Real.sqrt (∫ A, (φ A) ^ 2 ∂haarSO m) := by
      refine Real.le_sqrt_of_sq_le ?_
      let c : ℝ := ∫ A, φ A ∂haarSO m
      have hvar : 0 ≤ ∫ A, (φ A - c) ^ 2 ∂haarSO m := integral_nonneg fun _ => sq_nonneg _
      have hexp : ∫ A, (φ A - c) ^ 2 ∂haarSO m = (∫ A, (φ A) ^ 2 ∂haarSO m) - c ^ 2 := by
        have hsub : ∀ A, (φ A - c) ^ 2 = (φ A) ^ 2 - (2 * c) * φ A + c ^ 2 := fun _ => by ring
        simp_rw [hsub]
        have h12 : Integrable (fun A => (φ A) ^ 2 - (2 * c) * φ A) (haarSO m) :=
          hφ2_int.sub (hφ_int.const_mul (2 * c))
        rw [integral_add h12 (integrable_const (c ^ 2)),
          integral_sub hφ2_int (hφ_int.const_mul (2 * c)), integral_const_mul]
        simp only [c, integral_const, probReal_univ, one_smul]; ring
      change c ^ 2 ≤ _
      linarith
    -- Compute `∫ (φ A)² dμ(A)` exactly.
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := fun h => by have := congr_arg Fin.val h; norm_num at this
    let S : Finset (Fin m) := (Finset.univ.erase i1).erase i0
    have hφ2_eq : ∀ A : SOGroup m, (φ A) ^ 2 =
        1 - (1 - Real.cos θ) *
          ∑ j ∈ S, (((A.1ᵀ * X * A.1) j i0) ^ 2 + ((A.1ᵀ * X * A.1) j i1) ^ 2) := fun A => by
      let Y : Matrix (Fin m) (Fin m) ℝ := A.1ᵀ * X * A.1
      let R : Matrix (Fin m) (Fin m) ℝ := givensMat i0 i1 θ
      have hYskew : Yᵀ = -Y := by simp [Y, Matrix.transpose_mul, hXskew, Matrix.mul_assoc]
      have hYnorm : frobNormSq Y = 1 := by
        rw [frobNormSq_mul_orth _ (soGroup_mul_transpose A),
          frobNormSq_orth_mul
            (by rw [Matrix.transpose_transpose]; exact soGroup_mul_transpose A), hXnorm]
      have hRorth : R * Rᵀ = 1 := mul_eq_one_comm.mp (givensMat_orth h01 θ)
      have hconj : X + (uRot hm θ A).1 * X * (uRot hm θ A).1ᵀ =
          A.1 * (Y * R + R * Y) * Rᵀ * A.1ᵀ := by
        have hAAt : A.1 * A.1ᵀ = 1 := soGroup_mul_transpose A
        have hu1 : (uRot hm θ A).1 = A.1 * R * A.1ᵀ := rfl
        rw [hu1]
        simp only [Y, Matrix.transpose_mul, Matrix.transpose_transpose, mul_add, add_mul,
          Matrix.mul_assoc]
        have ht1 : A.1 * (A.1ᵀ * (X * (A.1 * (R * (Rᵀ * A.1ᵀ))))) = X := by
          rw [← Matrix.mul_assoc R Rᵀ, hRorth, one_mul, hAAt, mul_one,
            ← Matrix.mul_assoc A.1 A.1ᵀ, hAAt, one_mul]
        have ht2 : A.1 * (R * (A.1ᵀ * (X * (A.1 * (A.1ᵀ * (R * (A.1ᵀ * A.1))))))) =
            A.1 * (R * (A.1ᵀ * (X * (A.1 * (A.1ᵀ * (R * (A.1ᵀ * A.1))))))) := rfl
        clear ht2
        have hrhs2 : A.1 * (R * (A.1ᵀ * (X * (A.1 * (Rᵀ * A.1ᵀ))))) =
            A.1 * (R * (A.1ᵀ * (X * (A.1 * (Rᵀ * A.1ᵀ))))) := rfl
        clear hrhs2
        rw [ht1]
      have hpara : frobNormSq (Y * R + R * Y) + frobNormSq (R * Y - Y * R) =
          2 * frobNormSq (Y * R) + 2 * frobNormSq (R * Y) := by
        have hnr : ∀ M N : Matrix (Fin m) (Fin m) ℝ, frobInner M (-N) = -frobInner M N :=
          fun M N => by rw [frobInner_comm, frobInner_neg_left, frobInner_comm]
        simp only [frobNormSq, sub_eq_add_neg, frobInner_add_left, frobInner_add_right,
          frobInner_neg_left, hnr, frobInner_comm (R * Y) (Y * R)]
        ring
      have hYR : frobNormSq (Y * R) = 1 := by rw [frobNormSq_mul_orth _ hRorth, hYnorm]
      have hRY : frobNormSq (R * Y) = 1 := by
        rw [frobNormSq_orth_mul (givensMat_orth h01 θ), hYnorm]
      change frobNorm ((1 / 2 : ℝ) • _) ^ 2 = _
      rw [frobNorm_smul, mul_pow, sq_abs, sq_frobNorm, hconj,
        frobNormSq_mul_orth _ (by simpa using A.2.1),
        frobNormSq_mul_orth _ (by simpa using givensMat_orth h01 θ),
        frobNormSq_orth_mul A.2.1]
      have hcomm := frobNormSq_comm_givens01 hm θ hYskew
      change frobNormSq (R * Y - Y * R) = 4 * (1 - Real.cos θ) * _ at hcomm
      linarith
    have hEφ2 : ∫ A, (φ A) ^ 2 ∂haarSO m =
        1 - 2 * (((m : ℝ) - 2) / ((m : ℝ) * ((m : ℝ) - 1))) * (1 - Real.cos θ) := by
      have hint_j : ∀ j : Fin m, Integrable
          (fun A : SOGroup m => ((A.1ᵀ * X * A.1) j i0) ^ 2 + ((A.1ᵀ * X * A.1) j i1) ^ 2)
          (haarSO m) := fun j => by
        have hc : Continuous (fun A : SOGroup m =>
            ((A.1ᵀ * X * A.1) j i0) ^ 2 + ((A.1ᵀ * X * A.1) j i1) ^ 2) := by fun_prop
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_q : ∀ (j k : Fin m), Integrable
          (fun A : SOGroup m => ((A.1ᵀ * X * A.1) j k) ^ 2) (haarSO m) := fun j k => by
        have hc : Continuous (fun A : SOGroup m => ((A.1ᵀ * X * A.1) j k) ^ 2) := by fun_prop
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simp_rw [hφ2_eq]
      rw [integral_sub (integrable_const _)
          ((integrable_finsetSum S fun j _ => hint_j j).const_mul _),
        integral_const_mul, integral_finsetSum S fun j _ => hint_j j]
      have hsumS : ∑ j ∈ S, ∫ A : SOGroup m,
          (((A.1ᵀ * X * A.1) j i0) ^ 2 + ((A.1ᵀ * X * A.1) j i1) ^ 2) ∂haarSO m =
          2 * ((m : ℝ) - 2) / ((m : ℝ) * ((m : ℝ) - 1)) := by
        have hterm : ∀ j ∈ S, ∫ A : SOGroup m,
            (((A.1ᵀ * X * A.1) j i0) ^ 2 + ((A.1ᵀ * X * A.1) j i1) ^ 2) ∂haarSO m =
            2 / ((m : ℝ) * ((m : ℝ) - 1)) := fun j hj => by
          have hj0 : j ≠ i0 := (Finset.mem_erase.mp hj).1
          have hj1 : j ≠ i1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          rw [integral_add (hint_q j i0) (hint_q j i1),
            integral_conj_skew_entry_sq hm hXskew hj0,
            integral_conj_skew_entry_sq hm hXskew hj1, hXnorm]
          ring
        have hScard : (S.card : ℝ) = (m : ℝ) - 2 := by
          have h0m : i0 ∈ Finset.univ.erase i1 := Finset.mem_erase.mpr ⟨h01, Finset.mem_univ i0⟩
          rw [Finset.card_erase_of_mem h0m, Finset.card_erase_of_mem (Finset.mem_univ i1),
            Finset.card_fin]
          have : 2 ≤ m := by omega
          have h2 : 2 ≤ m := by omega
          have hsub : m - 1 - 1 = m - 2 := rfl
          rw [hsub, Nat.cast_sub h2]; norm_num
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hScard]
        ring
      rw [hsumS]
      simp only [integral_const, probReal_univ, one_smul]
      ring
    have hsqrt_le : Real.sqrt (∫ A, (φ A) ^ 2 ∂haarSO m) ≤ rθ := by
      rw [hEφ2]
      refine Real.sqrt_le_iff.mpr ⟨hrθ_nn, ?_⟩
      simp only [rθ]; nlinarith [sq_nonneg
        ((((m : ℝ) - 2) / ((m : ℝ) * ((m : ℝ) - 1))) * (1 - Real.cos θ))]
    exact hstep1.trans ((mul_le_mul_of_nonneg_left (hcs.trans hsqrt_le) hK).trans_eq
      (mul_comm K rθ))

/-- Elementary exponential mean-value inequality: `|e^x - e^y| ≤ (1/2) |x - y| (e^x + e^y)`. -/
private lemma abs_exp_sub_le_half (x y : ℝ) :
    |Real.exp x - Real.exp y| ≤ (1 / 2 : ℝ) * |x - y| * (Real.exp x + Real.exp y) := by
  have haux : ∀ z : ℝ, 0 ≤ z → Real.exp z - 1 ≤ (1 / 2 : ℝ) * z * (Real.exp z + 1) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0; simp
    · have hzpos : 0 < z := lt_of_le_of_ne hz (Ne.symm hz0)
      have hconv := convexOn_exp
      have hpw : ∀ u ∈ Set.uIcc (0 : ℝ) z,
          Real.exp u ≤ (1 - u / z) * 1 + (u / z) * Real.exp z := fun u hu => by
        rw [Set.uIcc_of_le hz] at hu
        have hu0 : 0 ≤ u / z := div_nonneg hu.1 hz
        have hu1 : 0 ≤ 1 - u / z := sub_nonneg.mpr ((div_le_one hzpos).mpr hu.2)
        have hcomb := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ z) hu1 hu0 (by ring)
        simpa [div_mul_cancel₀ _ hzpos.ne'] using hcomb
      have haff_c : Continuous (fun u : ℝ => (1 - u / z) * 1 + (u / z) * Real.exp z) := by
        fun_prop
      have hint := intervalIntegral.integral_mono_on (μ := volume) hz
        (Real.continuous_exp.intervalIntegrable _ _)
        (haff_c.intervalIntegrable _ _)
        (fun u hu => hpw u (by rwa [Set.uIcc_of_le hz]))
      have hlexp : ∫ u in (0 : ℝ)..z, Real.exp u = Real.exp z - 1 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => Real.hasDerivAt_exp u)
          (Real.continuous_exp.intervalIntegrable _ _), Real.exp_zero]
      rw [hlexp] at hint
      have hrhs : ∫ u in (0 : ℝ)..z, ((1 - u / z) * 1 + (u / z) * Real.exp z) =
          (1 / 2 : ℝ) * z * (Real.exp z + 1) := by
        have hd : ∀ u : ℝ, HasDerivAt
            (fun t => t - t ^ 2 / (2 * z) + (t ^ 2 / (2 * z)) * Real.exp z)
            ((1 - u / z) * 1 + (u / z) * Real.exp z) u := fun u => by
          have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / (2 * z)) (u / z) u := by
            have h0 := (hasDerivAt_pow 2 u).div_const (2 * z)
            have he : ((2 : ℕ) : ℝ) * u ^ (2 - 1) / (2 * z) = u / z := by
              have hzne : z ≠ 0 := hzpos.ne'
              norm_num; field_simp
            rwa [he] at h0
          have h0 := ((hasDerivAt_id' u).sub h1).add (h1.mul_const (Real.exp z))
          have he : 1 - u / z + u / z * Real.exp z = (1 - u / z) * 1 + u / z * Real.exp z := by
            ring
          rwa [he] at h0
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
          (haff_c.intervalIntegrable _ _)]
        field_simp; ring
      linarith
  wlog hle : y ≤ x generalizing x y
  · have h := this y x (le_of_not_ge hle)
    rwa [abs_sub_comm (Real.exp y), abs_sub_comm y, add_comm (Real.exp y)] at h
  have h1 := mul_le_mul_of_nonneg_right (haux (x - y) (sub_nonneg.mpr hle)) (Real.exp_pos y).le
  have hexp : (Real.exp (x - y) - 1) * Real.exp y = Real.exp x - Real.exp y := by
    rw [sub_mul, one_mul, ← Real.exp_add, sub_add_cancel]
  have hrhs : (1 / 2 : ℝ) * (x - y) * (Real.exp (x - y) + 1) * Real.exp y =
      (1 / 2 : ℝ) * (x - y) * (Real.exp x + Real.exp y) := by
    rw [mul_assoc ((1 / 2 : ℝ) * (x - y)), add_mul, one_mul, ← Real.exp_add, sub_add_cancel]
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hle)),
    abs_of_nonneg (sub_nonneg.mpr hle)]
  linarith

/-- Sub-Gaussian MGF bound on `SO(m)` (`m ≥ 4`) for smooth mean-zero `g₀` with `‖D g₀‖_F ≤ L`:
`∫ exp(lam * g₀ V) dμ(V) ≤ exp((2 L² / (m - 2)) lam²)` for all `lam ≥ 0`. -/
private lemma dirichlet_uRot_slice_le {m : ℕ} (hm : 4 ≤ m) {g₀ : SOGroup m → ℝ}
    {L s θ u : ℝ} (hg₀c : Continuous g₀)
    {Dh : SOGroup m → Matrix (Fin m) (Fin m) ℝ} {K : ℝ}
    (hDhc : Continuous Dh) (hDhsk : ∀ W, (Dh W)ᵀ = -Dh W)
    (hDK : ∀ V, frobNorm (Dh V) ≤ K)
    {i0 i1 : Fin m} (h01 : i0 ≠ i1)
    (hexp_shift : ∀ (A V : SOGroup m),
      Real.exp (s * g₀ V) ≤
        Real.exp (Real.sqrt 2 * s * L * θ) * Real.exp (s * g₀ (uRot hm (u * θ) A * V))) :
    ∫ V : SOGroup m, (∫ A : SOGroup m,
      (frobInner (Dh (uRot hm (u * θ) A * V)) (A.1 * (-skewGen i0 i1) * A.1ᵀ)) ^ 2 *
        Real.exp (s * g₀ V) ∂haarSO m) ∂haarSO m ≤
      (4 * Real.exp (Real.sqrt 2 * s * L * θ) / ((m : ℝ) * ((m : ℝ) - 1))) * K ^ 2 *
        (∫ V : SOGroup m, Real.exp (s * g₀ V) ∂haarSO m) := by
  have hm' : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let J : Matrix (Fin m) (Fin m) ℝ := -skewGen i0 i1
  let M : ℝ → ℝ := fun r => ∫ V : SOGroup m, Real.exp (r * g₀ V) ∂haarSO m
  let ψ : SOGroup m → SOGroup m → ℝ := fun A V =>
    (frobInner (Dh (uRot hm (u * θ) A * V)) (A.1 * J * A.1ᵀ)) ^ 2
  have hcu : Continuous (fun p : SOGroup m × SOGroup m => ψ p.2 p.1) := by
    have hu' : Continuous (uRot hm (u * θ)) :=
      (continuous_id.mul continuous_const).mul continuous_id.inv
    have h1 : Continuous (fun p : SOGroup m × SOGroup m => Dh (uRot hm (u * θ) p.2 * p.1)) :=
      hDhc.comp ((hu'.comp continuous_snd).mul continuous_fst)
    have ha : Continuous (fun p : SOGroup m × SOGroup m => p.2.1) :=
      continuous_subtype_val.comp continuous_snd
    have h2 : Continuous (fun p : SOGroup m × SOGroup m => p.2.1 * J * p.2.1ᵀ) :=
      (ha.matrix_mul continuous_const).matrix_mul ha.matrix_transpose
    exact (continuous_frobInner h1 h2).pow 2
  let cexp : ℝ := Real.exp (Real.sqrt 2 * s * L * θ)
  have hcg : Continuous (fun V : SOGroup m => Real.exp (s * g₀ V)) :=
    Real.continuous_exp.comp (continuous_const.mul hg₀c)
  have hstep1 : ∫ V, (∫ A, ψ A V * Real.exp (s * g₀ V) ∂haarSO m) ∂haarSO m ≤
      cexp * ∫ V, (∫ A, ψ A V *
        Real.exp (s * g₀ (uRot hm (u * θ) A * V)) ∂haarSO m) ∂haarSO m := by
    have hc1 : Continuous (fun p : SOGroup m × SOGroup m =>
        ψ p.2 p.1 * Real.exp (s * g₀ p.1)) := hcu.mul (hcg.comp continuous_fst)
    have hu' : Continuous (uRot hm (u * θ)) :=
      (continuous_id.mul continuous_const).mul continuous_id.inv
    have hc2 : Continuous (fun p : SOGroup m × SOGroup m =>
        cexp * (ψ p.2 p.1 * Real.exp (s * g₀ (uRot hm (u * θ) p.2 * p.1)))) :=
      continuous_const.mul
        (hcu.mul (hcg.comp ((hu'.comp continuous_snd).mul continuous_fst)))
    rw [← integral_const_mul]
    refine integral_mono_ae
      ((hc1.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integral_prod_left)
      (((hcu.mul (hcg.comp ((hu'.comp continuous_snd).mul continuous_fst)))
        |>.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integral_prod_left.const_mul cexp)
      (Eventually.of_forall fun V => ?_)
    dsimp only; rw [← integral_const_mul]
    refine integral_mono_ae
      ((hc1.comp (Continuous.prodMk_right V)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((hc2.comp (Continuous.prodMk_right V)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall fun A => ?_)
    have h1 := mul_le_mul_of_nonneg_left (hexp_shift A V)
      (sq_nonneg (frobInner (Dh (uRot hm (u * θ) A * V)) (A.1 * J * A.1ᵀ)))
    linarith
  -- Fubini + left-invariance `W = uRot (u * θ) A * V` + Fubini + `integral_conj_skew_entry_sq`!
  have heval : ∫ V, (∫ A, ψ A V *
      Real.exp (s * g₀ (uRot hm (u * θ) A * V)) ∂haarSO m) ∂haarSO m =
      (4 / ((m : ℝ) * ((m : ℝ) - 1))) *
        ∫ W : SOGroup m, frobNormSq (Dh W) * Real.exp (s * g₀ W) ∂haarSO m := by
    have hu' : Continuous (uRot hm (u * θ)) :=
      (continuous_id.mul continuous_const).mul continuous_id.inv
    have hint1 : Integrable (Function.uncurry fun V A : SOGroup m =>
        ψ A V * Real.exp (s * g₀ (uRot hm (u * θ) A * V)))
        ((haarSO m).prod (haarSO m)) :=
      (hcu.mul (hcg.comp ((hu'.comp continuous_snd).mul continuous_fst)))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (Function.uncurry fun A W : SOGroup m =>
        (frobInner (Dh W) (A.1 * J * A.1ᵀ)) ^ 2 * Real.exp (s * g₀ W))
        ((haarSO m).prod (haarSO m)) := by
      have hcA : Continuous (fun p : SOGroup m × SOGroup m => p.1.1 * J * p.1.1ᵀ) :=
        ((continuous_subtype_val.comp continuous_fst).matrix_mul continuous_const).matrix_mul
          (continuous_subtype_val.comp continuous_fst).matrix_transpose
      have hcD : Continuous (fun p : SOGroup m × SOGroup m => Dh p.2) :=
        hDhc.comp continuous_snd
      have hcf : Continuous (fun p : SOGroup m × SOGroup m =>
          (frobInner (Dh p.2) (p.1.1 * J * p.1.1ᵀ)) ^ 2 * Real.exp (s * g₀ p.2)) := by
        refine (Continuous.pow ?_ 2).mul (hcg.comp continuous_snd)
        simp only [frobInner]
        refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          (((continuous_apply j).comp ((continuous_apply i).comp hcD)).mul
            ((continuous_apply j).comp ((continuous_apply i).comp hcA)))
      exact hcf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_integral_swap hint1]
    have hsh : ∀ A : SOGroup m,
        ∫ V : SOGroup m, ψ A V * Real.exp (s * g₀ (uRot hm (u * θ) A * V)) ∂haarSO m =
          ∫ W : SOGroup m, (frobInner (Dh W) (A.1 * J * A.1ᵀ)) ^ 2 *
            Real.exp (s * g₀ W) ∂haarSO m := fun A =>
      integral_haarSO_mul_left (uRot hm (u * θ) A)
        (fun W => (frobInner (Dh W) (A.1 * J * A.1ᵀ)) ^ 2 * Real.exp (s * g₀ W))
    simp_rw [hsh]
    rw [integral_integral_swap hint2]
    have hinner : ∀ W : SOGroup m,
        ∫ A : SOGroup m, (frobInner (Dh W) (A.1 * J * A.1ᵀ)) ^ 2 *
          Real.exp (s * g₀ W) ∂haarSO m =
          (4 / ((m : ℝ) * ((m : ℝ) - 1))) *
            (frobNormSq (Dh W) * Real.exp (s * g₀ W)) := fun W => by
      have hpair : ∀ A : SOGroup m,
          (frobInner (Dh W) (A.1 * J * A.1ᵀ)) ^ 2 =
            4 * ((A.1ᵀ * Dh W * A.1) i0 i1) ^ 2 := fun A => by
        have h1 : frobInner (Dh W) (A.1 * J * A.1ᵀ) =
            frobInner (A.1ᵀ * Dh W * A.1) J := by
          rw [frobInner_comm, frobInner_mul_right, frobInner_mul_left,
            Matrix.transpose_transpose, frobInner_comm, Matrix.mul_assoc]
        have hsk : ∀ a b, (A.1ᵀ * Dh W * A.1) b a = -(A.1ᵀ * Dh W * A.1) a b :=
          fun a b => by
            have ht : (A.1ᵀ * Dh W * A.1)ᵀ = -(A.1ᵀ * Dh W * A.1) := by
              simp [Matrix.transpose_mul, hDhsk W, Matrix.mul_assoc]
            have := congr_fun (congr_fun ht a) b
            simpa using this
        have h2 : frobInner (A.1ᵀ * Dh W * A.1) J =
            -2 * (A.1ᵀ * Dh W * A.1) i0 i1 := by
          simp only [frobInner, J, skewGen, Matrix.neg_apply, mul_neg, mul_sub,
            Finset.sum_neg_distrib, Finset.sum_sub_distrib]
          have hs : ∀ p q : Fin m,
              ∑ a : Fin m, ∑ b : Fin m,
                (A.1ᵀ * Dh W * A.1) a b * (if a = p ∧ b = q then (1 : ℝ) else 0) =
                (A.1ᵀ * Dh W * A.1) p q := fun p q => by
            rw [Finset.sum_eq_single p]
            · rw [Finset.sum_eq_single q]
              · simp
              · intro b _ hbq; simp [hbq]
              · intro hc; exact (hc (Finset.mem_univ q)).elim
            · intro a _ hap; simp [hap]
            · intro hc; exact (hc (Finset.mem_univ p)).elim
          rw [hs i0 i1, hs i1 i0, hsk i0 i1]; ring
        rw [h1, h2]; ring
      rw [integral_mul_const]
      simp_rw [hpair, integral_const_mul,
        integral_conj_skew_entry_sq hm (hDhsk W) h01]
      ring
    simp_rw [hinner, integral_const_mul]
  rw [heval] at hstep1
  refine hstep1.trans ?_
  have hDbd : ∫ W, frobNormSq (Dh W) * Real.exp (s * g₀ W) ∂haarSO m ≤ K ^ 2 * M s := by
    have hc1 : Continuous (fun W => frobNormSq (Dh W) * Real.exp (s * g₀ W)) := by
      refine (Continuous.mul ?_ hcg)
      simp only [frobNormSq, frobInner]
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      have hij := (continuous_apply j).comp ((continuous_apply i).comp hDhc)
      exact hij.mul hij
    rw [show K ^ 2 * M s = ∫ W, K ^ 2 * Real.exp (s * g₀ W) ∂haarSO m by
      exact (integral_const_mul _ _).symm]
    refine integral_mono_ae
      (hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hcg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)
      (Eventually.of_forall fun W => ?_)
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [← sq_frobNorm]
    exact pow_le_pow_left₀ (frobNorm_nonneg _) (hDK W) 2
  have hcoef_nn : 0 ≤ cexp * (4 / ((m : ℝ) * ((m : ℝ) - 1))) :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg (by norm_num) (by nlinarith))
  have h1 := mul_le_mul_of_nonneg_left hDbd hcoef_nn
  calc
    cexp * ((4 / ((m : ℝ) * ((m : ℝ) - 1))) *
        ∫ W, frobNormSq (Dh W) * Real.exp (s * g₀ W) ∂haarSO m)
        = (cexp * (4 / ((m : ℝ) * ((m : ℝ) - 1)))) *
            ∫ W, frobNormSq (Dh W) * Real.exp (s * g₀ W) ∂haarSO m := by ring
    _ ≤ (cexp * (4 / ((m : ℝ) * ((m : ℝ) - 1)))) * (K ^ 2 * M s) := h1
    _ = (4 * cexp / ((m : ℝ) * ((m : ℝ) - 1))) * K ^ 2 * M s := by ring

private lemma haarSO_double_integral_le_of_interval {m : ℕ}
    {Φ : SOGroup m → SOGroup m → ℝ} {Ψ : ℝ → SOGroup m → SOGroup m → ℝ} {c B : ℝ}
    (hΦc : Continuous (fun p : SOGroup m × SOGroup m => Φ p.2 p.1))
    (hΨc : Continuous (fun q : ℝ × (SOGroup m × SOGroup m) => Ψ q.1 q.2.2 q.2.1))
    (hc : 0 ≤ c) (_hB : 0 ≤ B)
    (hpw : ∀ A V : SOGroup m, Φ A V ≤ c * ∫ u in (0 : ℝ)..1, Ψ u A V)
    (hslice : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∫ V : SOGroup m, (∫ A : SOGroup m, Ψ u A V ∂haarSO m) ∂haarSO m ≤ B) :
    ∫ V : SOGroup m, (∫ A : SOGroup m, Φ A V ∂haarSO m) ∂haarSO m ≤ c * B := by
  let ν : Measure (SOGroup m × SOGroup m) := (haarSO m).prod (haarSO m)
  let μI : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod (isCompact_univ :
    IsCompact (Set.univ : Set (SOGroup m × SOGroup m)))).exists_bound_of_continuousOn
    hΨc.continuousOn
  have hint3 : Integrable (fun q : ℝ × (SOGroup m × SOGroup m) => Ψ q.1 q.2.2 q.2.1)
      (μI.prod ν) := by
    refine (integrable_const (|M₀| + 1)).mono' hΨc.aestronglyMeasurable ?_
    have hae : ∀ᵐ q ∂μI.prod ν, q.1 ∈ Set.Ioc (0 : ℝ) 1 :=
      MeasureTheory.Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae] with q hq
    have hb := hM₀ q ⟨Set.Ioc_subset_Icc_self hq, Set.mem_univ _⟩
    linarith [le_abs_self M₀]
  have hintΦ : Integrable (fun p : SOGroup m × SOGroup m => Φ p.2 p.1) ν :=
    hΦc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hintR : Integrable (fun p : SOGroup m × SOGroup m => ∫ u, Ψ u p.2 p.1 ∂μI) ν :=
    hint3.integral_prod_right
  have h1 : ∫ p, Φ p.2 p.1 ∂ν ≤ c * ∫ p, (∫ u, Ψ u p.2 p.1 ∂μI) ∂ν := by
    rw [← integral_const_mul]
    refine integral_mono_ae hintΦ (hintR.const_mul c) (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact hpw p.2 p.1
  have h2 : ∫ p, (∫ u, Ψ u p.2 p.1 ∂μI) ∂ν = ∫ u, (∫ p, Ψ u p.2 p.1 ∂ν) ∂μI :=
    (integral_integral_swap hint3).symm
  have h3 : ∀ u : ℝ, ∫ p, Ψ u p.2 p.1 ∂ν =
      ∫ V, (∫ A, Ψ u A V ∂haarSO m) ∂haarSO m := fun u =>
    integral_prod _ ((hΨc.comp (Continuous.prodMk_right u)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have h4 : ∫ u, (∫ p, Ψ u p.2 p.1 ∂ν) ∂μI ≤ B := by
    have hae : ∀ᵐ u ∂μI, ∫ p, Ψ u p.2 p.1 ∂ν ≤ B :=
      (ae_restrict_mem measurableSet_Ioc).mono fun u hu => by
        rw [h3 u]; exact hslice u (Set.Ioc_subset_Icc_self hu)
    refine (integral_mono_ae hint3.integral_prod_left (integrable_const B) hae).trans_eq ?_
    simp [μI, Measure.real]
  rw [← integral_prod _ hintΦ]
  refine h1.trans ?_
  rw [h2]
  exact mul_le_mul_of_nonneg_left h4 hc

private lemma dirichlet_uRot_le {m : ℕ} (hm : 4 ≤ m) {g₀ : SOGroup m → ℝ}
    {D₀ : SOGroup m → Matrix (Fin m) (Fin m) ℝ} {L : ℝ} (hg₀ : HasSOGrad g₀ D₀)
    (hL : 0 < L) (hDL : ∀ V : SOGroup m, frobNorm (D₀ V) ≤ L)
    {s : ℝ} (hs : 0 ≤ s) {θ : ℝ} (hθ : 0 < θ)
    {h : SOGroup m → ℝ} {Dh : SOGroup m → Matrix (Fin m) (Fin m) ℝ} {K : ℝ}
    (hh : HasSOGrad h Dh) (_hK : 0 ≤ K) (hDK : ∀ V : SOGroup m, frobNorm (Dh V) ≤ K) :
    ∫ V : SOGroup m, (∫ A : SOGroup m,
      (h (uRot hm θ A * V) - h V) ^ 2 * Real.exp (s * g₀ V) ∂haarSO m) ∂haarSO m ≤
      (4 * θ ^ 2 * Real.exp (Real.sqrt 2 * s * L * θ) /
        ((m : ℝ) * ((m : ℝ) - 1))) * K ^ 2 *
        (∫ V : SOGroup m, Real.exp (s * g₀ V) ∂haarSO m) := by
  let M : ℝ → ℝ := fun r => ∫ V : SOGroup m, Real.exp (r * g₀ V) ∂haarSO m
  have hm' : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hMpos : ∀ r : ℝ, 0 < M r := fun r => by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hg₀.1.continuousOn
    have hlow : ∀ V : SOGroup m, Real.exp (-(|r| * |B|)) ≤ Real.exp (r * g₀ V) := fun V => by
      apply Real.exp_le_exp.mpr
      have hgV0 : |g₀ V| ≤ B := by simpa [Real.norm_eq_abs] using hB V (Set.mem_univ V)
      have hgV : |g₀ V| ≤ |B| := hgV0.trans (le_abs_self B)
      exact neg_le_of_abs_le ((abs_mul r (g₀ V)).trans_le
        (mul_le_mul_of_nonneg_left hgV (abs_nonneg r)))
    have hint : Integrable (fun V => Real.exp (r * g₀ V)) (haarSO m) :=
      (Real.continuous_exp.comp (continuous_const.mul hg₀.1)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hle := integral_mono_ae (integrable_const (μ := haarSO m) _) hint
      (Eventually.of_forall hlow)
    simp only [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (Real.exp_pos _) hle
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h => by have := congr_arg Fin.val h; norm_num at this
  let J : Matrix (Fin m) (Fin m) ℝ := -skewGen i0 i1
  have hJskew : Jᵀ = -J := by simp [J, skewGen_transpose]
  -- Pointwise FTC + Cauchy-Schwarz on `[0, 1]`.
  let ψ : ℝ → SOGroup m → SOGroup m → ℝ := fun u A V =>
    (frobInner (Dh (uRot hm (u * θ) A * V)) (A.1 * J * A.1ᵀ)) ^ 2
  have hψ_cont : Continuous (fun q : ℝ × SOGroup m × SOGroup m => ψ q.1 q.2.1 q.2.2) := by
    have hR : Continuous (fun q : ℝ × SOGroup m × SOGroup m =>
        givensSO i0 i1 h01 (q.1 * θ)) := by
      refine Continuous.subtype_mk (continuous_pi fun a => continuous_pi fun b => ?_) _
      simp only [givensMat]; split_ifs <;> fun_prop
    have huq : Continuous (fun q : ℝ × SOGroup m × SOGroup m =>
        uRot hm (q.1 * θ) q.2.1 * q.2.2) :=
      (((continuous_fst.comp continuous_snd).mul hR).mul
        (continuous_fst.comp continuous_snd).inv).mul (continuous_snd.comp continuous_snd)
    have hAq : Continuous (fun q : ℝ × SOGroup m × SOGroup m =>
        (q.2.1).1 * J * (q.2.1).1ᵀ) := by
      have ha : Continuous (fun q : ℝ × SOGroup m × SOGroup m => (q.2.1).1) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
      exact (ha.matrix_mul continuous_const).matrix_mul ha.matrix_transpose
    refine Continuous.pow ?_ 2
    simp only [frobInner]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact (((continuous_apply j).comp ((continuous_apply i).comp (hh.2.1.comp huq))).mul
      ((continuous_apply j).comp ((continuous_apply i).comp hAq)))
  have hpw_h : ∀ (A V : SOGroup m),
      (h (uRot hm θ A * V) - h V) ^ 2 ≤
        θ ^ 2 * ∫ u in (0 : ℝ)..1, ψ u A V := fun A V => by
    let γ : ℝ → SOGroup m := fun u => uRot hm (u * θ) A * V
    have hderiv : ∀ u : ℝ, HasDerivAt (fun t => h (γ t))
        (θ * frobInner (Dh (γ u)) (A.1 * J * A.1ᵀ)) u := fun u => by
      have hd := hh.2.2.2 γ u (θ • (A.1 * J * A.1ᵀ))
        (by simp [Matrix.transpose_smul, Matrix.transpose_mul, hJskew, Matrix.mul_assoc])
        fun a b => by
          have h1 : ∀ t, (γ t).1 a b =
              ∑ p : Fin m, ∑ q : Fin m,
                A.1 a p * givensMat i0 i1 (t * θ) p q * (A.1ᵀ * V.1) q b := fun t => by
            have hmat : (γ t).1 = A.1 * givensMat i0 i1 (t * θ) * (A.1ᵀ * V.1) := by
              change A.1 * givensMat i0 i1 (t * θ) * A.1ᵀ * V.1 = _
              simp only [Matrix.mul_assoc]
            rw [hmat]
            simp only [Matrix.mul_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
          simp_rw [h1]
          have hs1 : HasDerivAt (fun t =>
              ∑ p : Fin m, ∑ q : Fin m,
                A.1 a p * givensMat i0 i1 (t * θ) p q * (A.1ᵀ * V.1) q b)
              (∑ p : Fin m, ∑ q : Fin m,
                A.1 a p * ((J * givensMat i0 i1 (u * θ)) p q * θ) * (A.1ᵀ * V.1) q b) u := by
            refine HasDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) => ?_
            exact HasDerivAt.fun_sum fun q (_ : q ∈ Finset.univ) => by
              have ht : HasDerivAt (fun t => t * θ) θ u := by
                simpa using (hasDerivAt_id' u).mul_const θ
              exact (((hasDerivAt_givensMat h01 (u * θ) p q).comp u ht).const_mul
                (A.1 a p)).mul_const _
          convert hs1 using 1
          have hmat : θ • (A.1 * J * A.1ᵀ) * (γ u).1 =
              θ • (A.1 * (J * givensMat i0 i1 (u * θ)) * (A.1ᵀ * V.1)) := by
            change θ • (A.1 * J * A.1ᵀ) * (A.1 * givensMat i0 i1 (u * θ) * A.1ᵀ * V.1) = _
            simp only [Matrix.smul_mul, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc A.1ᵀ A.1, A.2.1, one_mul]
          rw [hmat]
          let M2 : Matrix (Fin m) (Fin m) ℝ := A.1ᵀ * V.1
          change (θ • (A.1 * (J * givensMat i0 i1 (u * θ)) * M2)) a b =
            ∑ p, ∑ q, A.1 a p * ((J * givensMat i0 i1 (u * θ)) p q * θ) * M2 q b
          let M1 : Matrix (Fin m) (Fin m) ℝ := J * givensMat i0 i1 (u * θ)
          change θ * ∑ q, (∑ p, A.1 a p * M1 p q) * M2 q b =
            ∑ p, ∑ q, A.1 a p * (M1 p q * θ) * M2 q b
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      simpa [frobInner_smul_right] using hd
    let φu : ℝ → ℝ := fun u => frobInner (Dh (γ u)) (A.1 * J * A.1ᵀ)
    have hφc : Continuous φu := by
      have h1 : Continuous (fun u : ℝ =>
          frobInner (Dh (uRot hm (u * θ) A * V)) (A.1 * J * A.1ᵀ)) := by
        have hR : Continuous (fun u : ℝ => givensSO i0 i1 h01 (u * θ)) := by
          refine Continuous.subtype_mk (continuous_pi fun a => continuous_pi fun b => ?_) _
          simp only [givensMat]; split_ifs <;> fun_prop
        have hDc : Continuous (fun u : ℝ => Dh (uRot hm (u * θ) A * V)) :=
          hh.2.1.comp (((continuous_const.mul hR).mul continuous_const).mul continuous_const)
        exact continuous_frobInner hDc continuous_const
      exact h1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun u _ => hderiv u) ((hφc.const_mul θ).intervalIntegrable 0 1)
    have hγ1 : γ 1 = uRot hm θ A * V := by simp [γ]
    have hγ0 : γ 0 = V := by
      apply Subtype.ext
      change A.1 * givensMat i0 i1 (0 * θ) * A.1ᵀ * V.1 = V.1
      rw [zero_mul, givensMat_zero h01, mul_one, soGroup_mul_transpose A, one_mul]
    rw [hγ1, hγ0] at hftc
    rw [← hftc, intervalIntegral.integral_const_mul, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg θ)
    let c : ℝ := ∫ u in (0 : ℝ)..1, φu u
    have hnn : 0 ≤ ∫ u in (0 : ℝ)..1, (φu u - c) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    have hexp : ∫ u in (0 : ℝ)..1, (φu u - c) ^ 2 =
        (∫ u in (0 : ℝ)..1, (φu u) ^ 2) - c ^ 2 := by
      have hsub : ∀ u, (φu u - c) ^ 2 = (φu u) ^ 2 - (2 * c) * φu u + c ^ 2 :=
        fun _ => by ring
      simp_rw [hsub]
      have hi1 : IntervalIntegrable (fun u => (φu u) ^ 2) volume 0 1 :=
        (hφc.pow 2).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable (fun u => (2 * c) * φu u) volume 0 1 :=
        (hφc.const_mul (2 * c)).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add (hi1.sub hi2) intervalIntegrable_const,
        intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp only [c, sub_zero, one_smul]; ring
    change c ^ 2 ≤ ∫ u in (0 : ℝ)..1, (φu u) ^ 2
    linarith
  have hpw_g : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ A V : SOGroup m,
      Real.exp (s * g₀ V) ≤
        Real.exp (Real.sqrt 2 * s * L * θ) * Real.exp (s * g₀ (uRot hm (u * θ) A * V)) := by
    intro u hu A V
    -- Left-shift `g₀` by `A` and apply the single-Givens increment bound.
    let gA : SOGroup m → ℝ := fun W => g₀ (A * W)
    let DA : SOGroup m → Matrix (Fin m) (Fin m) ℝ := fun W => A.1ᵀ * D₀ (A * W) * A.1
    have hgA : HasSOGrad gA DA := by
      refine ⟨hg₀.1.comp (continuous_const.mul continuous_id),
        ((continuous_const.matrix_mul (hg₀.2.1.comp (continuous_const.mul continuous_id)))
          |>.matrix_mul continuous_const),
        fun W => by simp [DA, Matrix.transpose_mul, hg₀.2.2.1, Matrix.mul_assoc],
        fun γ t₀ X hX hγ => ?_⟩
      have hd := hg₀.2.2.2 (fun t => A * γ t) t₀ (A.1 * X * A.1ᵀ)
        (by simp [Matrix.transpose_mul, hX, Matrix.mul_assoc]) fun a b => by
          have h1 : HasDerivAt (fun t => (A * γ t).1 a b)
              (∑ k : Fin m, A.1 a k * (X * (γ t₀).1) k b) t₀ :=
            HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) =>
              (hγ k b).const_mul (A.1 a k)
          convert h1 using 1
          have hm1 : A.1 * X * A.1ᵀ * (A.1 * (γ t₀).1) = A.1 * (X * (γ t₀).1) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc A.1ᵀ A.1, A.2.1, one_mul]
          change (A.1 * X * A.1ᵀ * (A.1 * (γ t₀).1)) a b = _
          rw [hm1, Matrix.mul_apply]
      have hfi : frobInner (DA (γ t₀)) X =
          frobInner (D₀ (A * γ t₀)) (A.1 * X * A.1ᵀ) := by
        simp only [DA]
        rw [frobInner_mul_right, frobInner_mul_left, Matrix.transpose_transpose, Matrix.mul_assoc]
      rwa [hfi]
    have hDA : ∀ W, frobNorm (DA W) ≤ L := fun W => by
      change frobNorm (A.1ᵀ * D₀ (A * W) * A.1) ≤ L
      rw [frobNorm_mul_orth _ (soGroup_mul_transpose A),
        frobNorm_orth_mul
          (by rw [Matrix.transpose_transpose]; exact soGroup_mul_transpose A)]
      exact hDL _
    have hdiff := abs_sub_givensSO_le hgA hL.le hDA h01 (u * θ) (A⁻¹ * V)
    have heq1 : gA (givensSO i0 i1 h01 (u * θ) * (A⁻¹ * V)) =
        g₀ (uRot hm (u * θ) A * V) := by
      change g₀ (A * (givensSO i0 i1 h01 (u * θ) * (A⁻¹ * V))) =
        g₀ (A * givensSO i0 i1 h01 (u * θ) * A⁻¹ * V)
      simp only [mul_assoc]
    have heq2 : gA (A⁻¹ * V) = g₀ V := by simp [gA, mul_inv_cancel_left]
    rw [heq1, heq2, abs_sub_comm] at hdiff
    have huth : |u * θ| ≤ θ := by
      rw [abs_of_nonneg (mul_nonneg hu.1 hθ.le)]
      exact mul_le_of_le_one_left hθ.le hu.2
    have hle1 : g₀ V - g₀ (uRot hm (u * θ) A * V) ≤ Real.sqrt 2 * θ * L :=
      ((le_abs_self _).trans hdiff).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left huth (Real.sqrt_nonneg 2)) hL.le)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hle1 hs
    linarith
  have hslice : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∫ V : SOGroup m, (∫ A : SOGroup m, ψ u A V * Real.exp (s * g₀ V) ∂haarSO m) ∂haarSO m ≤
        (4 * Real.exp (Real.sqrt 2 * s * L * θ) / ((m : ℝ) * ((m : ℝ) - 1))) * K ^ 2 * M s :=
    fun u hu => dirichlet_uRot_slice_le hm hg₀.1 hh.2.1 hh.2.2.1 hDK h01 (hpw_g u hu)
  have hcg : Continuous (fun V : SOGroup m => Real.exp (s * g₀ V)) :=
    Real.continuous_exp.comp (continuous_const.mul hg₀.1)
  have hu : Continuous (uRot hm θ) :=
    (continuous_id.mul continuous_const).mul continuous_id.inv
  have hΦc : Continuous (fun p : SOGroup m × SOGroup m =>
      (h (uRot hm θ p.2 * p.1) - h p.1) ^ 2 * Real.exp (s * g₀ p.1)) :=
    (((hh.1.comp ((hu.comp continuous_snd).mul continuous_fst)).sub
      (hh.1.comp continuous_fst)).pow 2).mul (hcg.comp continuous_fst)
  have hΨc : Continuous (fun q : ℝ × (SOGroup m × SOGroup m) =>
      ψ q.1 q.2.2 q.2.1 * Real.exp (s * g₀ q.2.1)) :=
    (hψ_cont.comp (continuous_fst.prodMk
      ((continuous_snd.comp continuous_snd).prodMk
        (continuous_fst.comp continuous_snd)))).mul
      (hcg.comp (continuous_fst.comp continuous_snd))
  have hBnn : 0 ≤ (4 * Real.exp (Real.sqrt 2 * s * L * θ) /
      ((m : ℝ) * ((m : ℝ) - 1))) * K ^ 2 * M s :=
    mul_nonneg (mul_nonneg (div_nonneg (by positivity) (by nlinarith)) (sq_nonneg K))
      (hMpos s).le
  refine (haarSO_double_integral_le_of_interval hΦc hΨc (sq_nonneg θ) hBnn
    (fun A V => ?_) hslice).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_right (hpw_h A V) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, intervalIntegral.integral_mul_const]

private lemma poisson_main_term_le {m : ℕ} (hm : 4 ≤ m) {g₀ : SOGroup m → ℝ}
    {D₀ : SOGroup m → Matrix (Fin m) (Fin m) ℝ} {L : ℝ} (hg₀ : HasSOGrad g₀ D₀)
    (hL : 0 < L) (hDL : ∀ V, frobNorm (D₀ V) ≤ L)
    {s : ℝ} (hs : 0 ≤ s) {θ : ℝ} (hθ0 : 0 < θ) (hcos1 : 0 < 1 - Real.cos θ)
    {G : SOGroup m → ℝ} {DG : SOGroup m → Matrix (Fin m) (Fin m) ℝ} (hG : HasSOGrad G DG)
    (hDG : ∀ V, frobNorm (DG V) ≤
      L / ((((m : ℝ) - 2) / ((m : ℝ) * ((m : ℝ) - 1))) * (1 - Real.cos θ))) :
    ∫ V : SOGroup m, (G V - markovRot hm θ G V) * Real.exp (s * g₀ V) ∂haarSO m ≤
      (2 * θ ^ 2 / (1 - Real.cos θ)) * Real.exp (Real.sqrt 2 * s * L * θ) *
        (L ^ 2 / ((m : ℝ) - 2)) * s *
        (∫ V : SOGroup m, Real.exp (s * g₀ V) ∂haarSO m) := by
  have hm' : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let M : ℝ → ℝ := fun r => ∫ V : SOGroup m, Real.exp (r * g₀ V) ∂haarSO m
  let rθ : ℝ := 1 - (((m : ℝ) - 2) / ((m : ℝ) * ((m : ℝ) - 1))) * (1 - Real.cos θ)
  have h1mr : 1 - rθ = (((m : ℝ) - 2) / ((m : ℝ) * ((m : ℝ) - 1))) * (1 - Real.cos θ) := by
    simp [rθ]
  have h1mr_pos : 0 < 1 - rθ := by
    rw [h1mr]; exact mul_pos (div_pos (by linarith) (by nlinarith)) hcos1
  let KG : ℝ := L / (1 - rθ)
  have hKG_nn : 0 ≤ KG := div_nonneg hL.le h1mr_pos.le
  have hDG' : ∀ V, frobNorm (DG V) ≤ KG := fun V => by
    rw [show KG = L / (1 - rθ) from rfl, h1mr]; exact hDG V
  have hcg : Continuous (fun V : SOGroup m => Real.exp (s * g₀ V)) :=
    Real.continuous_exp.comp (continuous_const.mul hg₀.1)
  have hdirichlet : ∀ (h : SOGroup m → ℝ) (Dh : SOGroup m → Matrix (Fin m) (Fin m) ℝ) (K : ℝ),
      HasSOGrad h Dh → 0 ≤ K → (∀ V, frobNorm (Dh V) ≤ K) →
      ∫ V : SOGroup m, (∫ A : SOGroup m,
        (h (uRot hm θ A * V) - h V) ^ 2 * Real.exp (s * g₀ V) ∂haarSO m) ∂haarSO m ≤
        (4 * θ ^ 2 * Real.exp (Real.sqrt 2 * s * L * θ) /
          ((m : ℝ) * ((m : ℝ) - 1))) * K ^ 2 * M s :=
    fun _ _ _ hh hK hDK => dirichlet_uRot_le hm hg₀ hL hDL hs hθ0 hh hK hDK
  have hu : Continuous (uRot hm θ) :=
    (continuous_id.mul continuous_const).mul continuous_id.inv
  have hrep1 : ∫ V, (G V - markovRot hm θ G V) * Real.exp (s * g₀ V) ∂haarSO m =
      ∫ V, (∫ A, (G V - G (uRot hm θ A * V)) *
        Real.exp (s * g₀ V) ∂haarSO m) ∂haarSO m := by
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    dsimp only
    have hintA : Integrable (fun A => G (uRot hm θ A * V)) (haarSO m) :=
      (hG.1.comp (hu.mul continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_mul_const, integral_sub (integrable_const _) hintA]
    simp [markovRot]
  have hsym : ∫ V, (∫ A, (G V - G (uRot hm θ A * V)) *
      Real.exp (s * g₀ V) ∂haarSO m) ∂haarSO m =
      (1 / 2 : ℝ) * ∫ V, (∫ A, (G V - G (uRot hm θ A * V)) *
        (Real.exp (s * g₀ V) - Real.exp (s * g₀ (uRot hm θ A * V)))
        ∂haarSO m) ∂haarSO m := by
    have hswap := integral_uRot_swap hm θ
      (F := fun W V => (G W - G V) * Real.exp (s * g₀ W))
      (((hG.1.comp continuous_fst).sub (hG.1.comp continuous_snd)).mul
        (hcg.comp continuous_fst))
    have hneg : ∫ V, (∫ A, (G (uRot hm θ A * V) - G V) *
        Real.exp (s * g₀ (uRot hm θ A * V)) ∂haarSO m) ∂haarSO m =
        -∫ V, (∫ A, (G V - G (uRot hm θ A * V)) *
          Real.exp (s * g₀ (uRot hm θ A * V)) ∂haarSO m) ∂haarSO m := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun V => ?_)
      dsimp only; rw [← integral_neg]
      exact integral_congr_ae (Eventually.of_forall fun A => by ring)
    have hcomb : ∫ V, (∫ A, (G V - G (uRot hm θ A * V)) *
        (Real.exp (s * g₀ V) - Real.exp (s * g₀ (uRot hm θ A * V)))
        ∂haarSO m) ∂haarSO m =
        (∫ V, (∫ A, (G V - G (uRot hm θ A * V)) *
          Real.exp (s * g₀ V) ∂haarSO m) ∂haarSO m) -
        (∫ V, (∫ A, (G V - G (uRot hm θ A * V)) *
          Real.exp (s * g₀ (uRot hm θ A * V)) ∂haarSO m) ∂haarSO m) := by
      have hc1 : Continuous (fun p : SOGroup m × SOGroup m =>
          (G p.1 - G (uRot hm θ p.2 * p.1)) * Real.exp (s * g₀ p.1)) :=
        ((hG.1.comp continuous_fst).sub
          (hG.1.comp ((hu.comp continuous_snd).mul continuous_fst))).mul
          (hcg.comp continuous_fst)
      have hc2 : Continuous (fun p : SOGroup m × SOGroup m =>
          (G p.1 - G (uRot hm θ p.2 * p.1)) *
            Real.exp (s * g₀ (uRot hm θ p.2 * p.1))) :=
        ((hG.1.comp continuous_fst).sub
          (hG.1.comp ((hu.comp continuous_snd).mul continuous_fst))).mul
          (hcg.comp ((hu.comp continuous_snd).mul continuous_fst))
      rw [← integral_sub
        ((hc1.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integral_prod_left)
        ((hc2.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integral_prod_left)]
      refine integral_congr_ae (Eventually.of_forall fun V => ?_)
      have hi1 : Integrable
          (fun A => (G V - G (uRot hm θ A * V)) * Real.exp (s * g₀ V)) (haarSO m) :=
        (hc1.comp (Continuous.prodMk_right V)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable
          (fun A => (G V - G (uRot hm θ A * V)) * Real.exp (s * g₀ (uRot hm θ A * V)))
          (haarSO m) :=
        (hc2.comp (Continuous.prodMk_right V)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      dsimp only
      rw [← integral_sub hi1 hi2]
      exact integral_congr_ae (Eventually.of_forall fun A => by ring)
    linarith
  have hstep_abs : (1 / 2 : ℝ) * ∫ V, (∫ A, (G V - G (uRot hm θ A * V)) *
      (Real.exp (s * g₀ V) - Real.exp (s * g₀ (uRot hm θ A * V)))
      ∂haarSO m) ∂haarSO m ≤
      (s / 2) * ∫ V, (∫ A, |G (uRot hm θ A * V) - G V| *
        |g₀ (uRot hm θ A * V) - g₀ V| * Real.exp (s * g₀ V) ∂haarSO m) ∂haarSO m := by
    let H : SOGroup m → SOGroup m → ℝ := fun W V =>
      |G W - G V| * |g₀ W - g₀ V| * Real.exp (s * g₀ V)
    have hHc : Continuous (fun p : SOGroup m × SOGroup m => H p.1 p.2) :=
      (((hG.1.comp continuous_fst).sub (hG.1.comp continuous_snd)).abs.mul
        ((hg₀.1.comp continuous_fst).sub (hg₀.1.comp continuous_snd)).abs).mul
        (hcg.comp continuous_snd)
    have hHswap : ∫ V, (∫ A, H V (uRot hm θ A * V) ∂haarSO m) ∂haarSO m =
        ∫ V, (∫ A, H (uRot hm θ A * V) V ∂haarSO m) ∂haarSO m := by
      have h1 := integral_uRot_swap hm θ (F := fun W V => H V W)
        (hHc.comp (continuous_snd.prodMk continuous_fst))
      exact h1
    have hpw : ∀ V A : SOGroup m,
        (G V - G (uRot hm θ A * V)) *
          (Real.exp (s * g₀ V) - Real.exp (s * g₀ (uRot hm θ A * V))) ≤
          (s / 2) * H (uRot hm θ A * V) V + (s / 2) * H V (uRot hm θ A * V) := by
      intro V A
      let W := uRot hm θ A * V
      have h1 := (le_abs_self _).trans
        (abs_mul (G V - G W) (Real.exp (s * g₀ V) - Real.exp (s * g₀ W))).le
      have h2 := abs_exp_sub_le_half (s * g₀ V) (s * g₀ W)
      have h3 : |s * g₀ V - s * g₀ W| = s * |g₀ W - g₀ V| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hs, abs_sub_comm]
      rw [h3] at h2
      have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      rw [abs_sub_comm (G V) (G W)] at h4
      have h5 : |G W - G V| * ((1 / 2 : ℝ) * (s * |g₀ W - g₀ V|) *
          (Real.exp (s * g₀ V) + Real.exp (s * g₀ W))) =
          (s / 2) * H W V + (s / 2) * H V W := by
        dsimp only [H]; rw [abs_sub_comm (G V) (G W), abs_sub_comm (g₀ V) (g₀ W)]; ring
      rwa [h5] at h4
    have hcl : Continuous (fun p : SOGroup m × SOGroup m =>
        (G p.1 - G (uRot hm θ p.2 * p.1)) *
          (Real.exp (s * g₀ p.1) - Real.exp (s * g₀ (uRot hm θ p.2 * p.1)))) :=
      ((hG.1.comp continuous_fst).sub
        (hG.1.comp ((hu.comp continuous_snd).mul continuous_fst))).mul
        ((hcg.comp continuous_fst).sub
          (hcg.comp ((hu.comp continuous_snd).mul continuous_fst)))
    have hcr1 : Continuous (fun p : SOGroup m × SOGroup m =>
        H (uRot hm θ p.2 * p.1) p.1) :=
      hHc.comp (((hu.comp continuous_snd).mul continuous_fst).prodMk continuous_fst)
    have hcr2 : Continuous (fun p : SOGroup m × SOGroup m =>
        H p.1 (uRot hm θ p.2 * p.1)) :=
      hHc.comp (continuous_fst.prodMk ((hu.comp continuous_snd).mul continuous_fst))
    have hint_mono : ∫ V, (∫ A, (G V - G (uRot hm θ A * V)) *
        (Real.exp (s * g₀ V) - Real.exp (s * g₀ (uRot hm θ A * V)))
        ∂haarSO m) ∂haarSO m ≤
        (s / 2) * (∫ V, (∫ A, H (uRot hm θ A * V) V ∂haarSO m) ∂haarSO m) +
          (s / 2) * (∫ V, (∫ A, H V (uRot hm θ A * V) ∂haarSO m) ∂haarSO m) := by
      have hi1 : Integrable (fun V => ∫ A, H (uRot hm θ A * V) V ∂haarSO m) (haarSO m) :=
        (hcr1.integrable_of_hasCompactSupport (μ := (haarSO m).prod (haarSO m))
          (HasCompactSupport.of_compactSpace _)).integral_prod_left
      have hi2 : Integrable (fun V => ∫ A, H V (uRot hm θ A * V) ∂haarSO m) (haarSO m) :=
        (hcr2.integrable_of_hasCompactSupport (μ := (haarSO m).prod (haarSO m))
          (HasCompactSupport.of_compactSpace _)).integral_prod_left
      have he1 : (s / 2) * ∫ V, (∫ A, H (uRot hm θ A * V) V ∂haarSO m) ∂haarSO m =
          ∫ V, (s / 2) * (∫ A, H (uRot hm θ A * V) V ∂haarSO m) ∂haarSO m :=
        (integral_const_mul (μ := haarSO m) (s / 2)
          (fun V => ∫ A, H (uRot hm θ A * V) V ∂haarSO m)).symm
      have he2 : (s / 2) * ∫ V, (∫ A, H V (uRot hm θ A * V) ∂haarSO m) ∂haarSO m =
          ∫ V, (s / 2) * (∫ A, H V (uRot hm θ A * V) ∂haarSO m) ∂haarSO m :=
        (integral_const_mul (μ := haarSO m) (s / 2)
          (fun V => ∫ A, H V (uRot hm θ A * V) ∂haarSO m)).symm
      rw [he1, he2, ← integral_add (hi1.const_mul (s / 2)) (hi2.const_mul (s / 2))]
      refine integral_mono_ae
        ((hcl.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integral_prod_left)
        ((hi1.const_mul _).add (hi2.const_mul _))
        (Eventually.of_forall fun V => ?_)
      dsimp only
      have hi1V : Integrable (fun A => H (uRot hm θ A * V) V) (haarSO m) :=
        (hcr1.comp (Continuous.prodMk_right V)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2V : Integrable (fun A => H V (uRot hm θ A * V)) (haarSO m) :=
        (hcr2.comp (Continuous.prodMk_right V)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have he1V : (s / 2) * ∫ A, H (uRot hm θ A * V) V ∂haarSO m =
          ∫ A, (s / 2) * H (uRot hm θ A * V) V ∂haarSO m :=
        (integral_const_mul (μ := haarSO m) (s / 2) _).symm
      have he2V : (s / 2) * ∫ A, H V (uRot hm θ A * V) ∂haarSO m =
          ∫ A, (s / 2) * H V (uRot hm θ A * V) ∂haarSO m :=
        (integral_const_mul (μ := haarSO m) (s / 2) _).symm
      rw [he1V, he2V, ← integral_add (hi1V.const_mul (s / 2)) (hi2V.const_mul (s / 2))]
      exact integral_mono_ae
        ((hcl.comp (Continuous.prodMk_right V)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((hi1V.const_mul _).add (hi2V.const_mul _))
        (Eventually.of_forall fun A => hpw V A)
    rw [hHswap] at hint_mono
    linarith
  -- Weighted AM-GM (`a b ≤ (t/2) a² + (1/(2t)) b²` at `t = L / KG = 1 - rθ`) avoids
  -- even square roots!
  let t : ℝ := 1 - rθ
  have ht_pos : 0 < t := h1mr_pos
  have hamgm : ∫ V, (∫ A, |G (uRot hm θ A * V) - G V| *
      |g₀ (uRot hm θ A * V) - g₀ V| * Real.exp (s * g₀ V) ∂haarSO m) ∂haarSO m ≤
      (t / 2) * (∫ V, (∫ A, (G (uRot hm θ A * V) - G V) ^ 2 *
        Real.exp (s * g₀ V) ∂haarSO m) ∂haarSO m) +
      (1 / (2 * t)) * (∫ V, (∫ A, (g₀ (uRot hm θ A * V) - g₀ V) ^ 2 *
        Real.exp (s * g₀ V) ∂haarSO m) ∂haarSO m) := by
    have hpw : ∀ V A : SOGroup m,
        |G (uRot hm θ A * V) - G V| * |g₀ (uRot hm θ A * V) - g₀ V| *
          Real.exp (s * g₀ V) ≤
          (t / 2) * ((G (uRot hm θ A * V) - G V) ^ 2 * Real.exp (s * g₀ V)) +
          (1 / (2 * t)) * ((g₀ (uRot hm θ A * V) - g₀ V) ^ 2 * Real.exp (s * g₀ V)) := by
      intro V A
      let a := |G (uRot hm θ A * V) - G V|
      let b := |g₀ (uRot hm θ A * V) - g₀ V|
      have hab : a * b ≤ (t / 2) * a ^ 2 + (1 / (2 * t)) * b ^ 2 := by
        have hsq : 0 ≤ (t * a - b) ^ 2 := sq_nonneg _
        have h1 : 2 * t * (a * b) ≤ t ^ 2 * a ^ 2 + b ^ 2 := by nlinarith
        have h2 : (2 * t) * (a * b) ≤ (2 * t) * ((t / 2) * a ^ 2 +
            (1 / (2 * t)) * b ^ 2) := by
          have hr : (2 * t) * ((t / 2) * a ^ 2 + (1 / (2 * t)) * b ^ 2) =
              t ^ 2 * a ^ 2 + b ^ 2 := by field_simp
          rwa [hr]
        exact le_of_mul_le_mul_left h2 (by positivity)
      have hmul := mul_le_mul_of_nonneg_right hab (Real.exp_pos (s * g₀ V)).le
      simpa [a, b, sq_abs, add_mul, mul_assoc] using hmul
    have hcl : Continuous (fun p : SOGroup m × SOGroup m =>
        |G (uRot hm θ p.2 * p.1) - G p.1| *
          |g₀ (uRot hm θ p.2 * p.1) - g₀ p.1| * Real.exp (s * g₀ p.1)) :=
      (((hG.1.comp ((hu.comp continuous_snd).mul continuous_fst)).sub
        (hG.1.comp continuous_fst)).abs.mul
        ((hg₀.1.comp ((hu.comp continuous_snd).mul continuous_fst)).sub
          (hg₀.1.comp continuous_fst)).abs).mul (hcg.comp continuous_fst)
    have hc1 : Continuous (fun p : SOGroup m × SOGroup m =>
        (G (uRot hm θ p.2 * p.1) - G p.1) ^ 2 * Real.exp (s * g₀ p.1)) :=
      (((hG.1.comp ((hu.comp continuous_snd).mul continuous_fst)).sub
        (hG.1.comp continuous_fst)).pow 2).mul (hcg.comp continuous_fst)
    have hc2 : Continuous (fun p : SOGroup m × SOGroup m =>
        (g₀ (uRot hm θ p.2 * p.1) - g₀ p.1) ^ 2 * Real.exp (s * g₀ p.1)) :=
      (((hg₀.1.comp ((hu.comp continuous_snd).mul continuous_fst)).sub
        (hg₀.1.comp continuous_fst)).pow 2).mul (hcg.comp continuous_fst)
    have hi1 : Integrable
        (fun V => ∫ A, (G (uRot hm θ A * V) - G V) ^ 2 * Real.exp (s * g₀ V) ∂haarSO m)
        (haarSO m) :=
      (hc1.integrable_of_hasCompactSupport (μ := (haarSO m).prod (haarSO m))
        (HasCompactSupport.of_compactSpace _)).integral_prod_left
    have hi2 : Integrable
        (fun V => ∫ A, (g₀ (uRot hm θ A * V) - g₀ V) ^ 2 * Real.exp (s * g₀ V) ∂haarSO m)
        (haarSO m) :=
      (hc2.integrable_of_hasCompactSupport (μ := (haarSO m).prod (haarSO m))
        (HasCompactSupport.of_compactSpace _)).integral_prod_left
    have he1 : (t / 2) * ∫ V, (∫ A, (G (uRot hm θ A * V) - G V) ^ 2 *
        Real.exp (s * g₀ V) ∂haarSO m) ∂haarSO m =
        ∫ V, (t / 2) * (∫ A, (G (uRot hm θ A * V) - G V) ^ 2 *
          Real.exp (s * g₀ V) ∂haarSO m) ∂haarSO m :=
      (integral_const_mul (μ := haarSO m) (t / 2) _).symm
    have he2 : (1 / (2 * t)) * ∫ V, (∫ A, (g₀ (uRot hm θ A * V) - g₀ V) ^ 2 *
        Real.exp (s * g₀ V) ∂haarSO m) ∂haarSO m =
        ∫ V, (1 / (2 * t)) * (∫ A, (g₀ (uRot hm θ A * V) - g₀ V) ^ 2 *
          Real.exp (s * g₀ V) ∂haarSO m) ∂haarSO m :=
      (integral_const_mul (μ := haarSO m) (1 / (2 * t)) _).symm
    rw [he1, he2, ← integral_add (hi1.const_mul (t / 2)) (hi2.const_mul (1 / (2 * t)))]
    refine integral_mono_ae
      ((hcl.integrable_of_hasCompactSupport (μ := (haarSO m).prod (haarSO m))
        (HasCompactSupport.of_compactSpace _)).integral_prod_left)
      ((hi1.const_mul (t / 2)).add (hi2.const_mul (1 / (2 * t))))
      (Eventually.of_forall fun V => ?_)
    dsimp only
    have hi1V : Integrable
        (fun A => (G (uRot hm θ A * V) - G V) ^ 2 * Real.exp (s * g₀ V)) (haarSO m) :=
      (hc1.comp (Continuous.prodMk_right V)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2V : Integrable
        (fun A => (g₀ (uRot hm θ A * V) - g₀ V) ^ 2 * Real.exp (s * g₀ V)) (haarSO m) :=
      (hc2.comp (Continuous.prodMk_right V)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have he1V : (t / 2) * ∫ A, (G (uRot hm θ A * V) - G V) ^ 2 *
        Real.exp (s * g₀ V) ∂haarSO m =
        ∫ A, (t / 2) * ((G (uRot hm θ A * V) - G V) ^ 2 *
          Real.exp (s * g₀ V)) ∂haarSO m :=
      (integral_const_mul (μ := haarSO m) (t / 2) _).symm
    have he2V : (1 / (2 * t)) * ∫ A, (g₀ (uRot hm θ A * V) - g₀ V) ^ 2 *
        Real.exp (s * g₀ V) ∂haarSO m =
        ∫ A, (1 / (2 * t)) * ((g₀ (uRot hm θ A * V) - g₀ V) ^ 2 *
          Real.exp (s * g₀ V)) ∂haarSO m :=
      (integral_const_mul (μ := haarSO m) (1 / (2 * t)) _).symm
    rw [he1V, he2V, ← integral_add (hi1V.const_mul (t / 2)) (hi2V.const_mul (1 / (2 * t)))]
    exact integral_mono_ae
      ((hcl.comp (Continuous.prodMk_right V)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((hi1V.const_mul _).add (hi2V.const_mul _))
      (Eventually.of_forall fun A => hpw V A)
  have hdG := hdirichlet G DG KG hG hKG_nn hDG'
  have hdg := hdirichlet g₀ D₀ L hg₀ hL.le hDL
  have hcomb := (mul_le_mul_of_nonneg_left hamgm ((div_nonneg hs zero_le_two))).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hdG (by positivity))
        (mul_le_mul_of_nonneg_left hdg (by positivity))) ((div_nonneg hs zero_le_two)))
  have halg : (s / 2) * ((t / 2) *
      ((4 * θ ^ 2 * Real.exp (Real.sqrt 2 * s * L * θ) /
        ((m : ℝ) * ((m : ℝ) - 1))) * KG ^ 2 * M s) +
      (1 / (2 * t)) *
      ((4 * θ ^ 2 * Real.exp (Real.sqrt 2 * s * L * θ) /
        ((m : ℝ) * ((m : ℝ) - 1))) * L ^ 2 * M s)) =
      (2 * θ ^ 2 / (1 - Real.cos θ)) * Real.exp (Real.sqrt 2 * s * L * θ) *
        (L ^ 2 / ((m : ℝ) - 2)) * s * M s := by
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have hm2 : (m : ℝ) - 2 ≠ 0 := by linarith
    have hmm : (m : ℝ) * ((m : ℝ) - 1) ≠ 0 := by nlinarith
    have hcs_ne : 1 - Real.cos θ ≠ 0 := hcos1.ne'
    simp only [KG]
    have ht_val : t = (((m : ℝ) - 2) / ((m : ℝ) * ((m : ℝ) - 1))) *
        (1 - Real.cos θ) := h1mr
    have hKGt : (t / 2) * (L / t) ^ 2 + (1 / (2 * t)) * L ^ 2 = L ^ 2 / t := by
      field_simp; ring
    calc
      _ = (s / 2) * (4 * θ ^ 2 * Real.exp (Real.sqrt 2 * s * L * θ) /
            ((m : ℝ) * ((m : ℝ) - 1))) * M s *
            ((t / 2) * (L / t) ^ 2 + (1 / (2 * t)) * L ^ 2) := by ring
      _ = (s / 2) * (4 * θ ^ 2 * Real.exp (Real.sqrt 2 * s * L * θ) /
            ((m : ℝ) * ((m : ℝ) - 1))) * M s * (L ^ 2 / t) := by rw [hKGt]
      _ = _ := by
            have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
            have hm2 : (m : ℝ) - 2 ≠ 0 := by linarith
            have hm0 : (m : ℝ) ≠ 0 := by linarith
            have hc1 : 1 - Real.cos θ ≠ 0 := hcos1.ne'
            rw [ht_val]; field_simp; ring
  rw [hrep1, hsym]
  exact hstep_abs.trans (hcomb.trans_eq halg)

private lemma mgf_le_of_hasSOGrad {m : ℕ} (hm : 4 ≤ m) {g₀ : SOGroup m → ℝ}
    {D₀ : SOGroup m → Matrix (Fin m) (Fin m) ℝ} (hg₀ : HasSOGrad g₀ D₀)
    (hmean : ∫ V, g₀ V ∂haarSO m = 0) {L : ℝ} (hL : 0 < L)
    (hDL : ∀ V, frobNorm (D₀ V) ≤ L) (lam : ℝ) (hlam : 0 ≤ lam) :
    ∫ V : SOGroup m, Real.exp (lam * g₀ V) ∂haarSO m ≤
      Real.exp ((2 * L ^ 2 / ((m : ℝ) - 2)) * lam ^ 2) := by
  let M : ℝ → ℝ := fun s => ∫ V : SOGroup m, Real.exp (s * g₀ V) ∂haarSO m
  have hMpos : ∀ s : ℝ, 0 < M s := fun s => by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hg₀.1.continuousOn
    have hlow : ∀ V : SOGroup m, Real.exp (-(|s| * |B|)) ≤ Real.exp (s * g₀ V) := fun V => by
      apply Real.exp_le_exp.mpr
      have h1 : |s * g₀ V| ≤ |s| * |B| := by
        rw [abs_mul]
        have hgV0 : |g₀ V| ≤ B := by simpa [Real.norm_eq_abs] using hB V (Set.mem_univ V)
        have hgV : |g₀ V| ≤ |B| := hgV0.trans (le_abs_self B)
        exact mul_le_mul_of_nonneg_left hgV (abs_nonneg s)
      exact neg_le_of_abs_le h1
    have hint : Integrable (fun V => Real.exp (s * g₀ V)) (haarSO m) :=
      (Real.continuous_exp.comp (continuous_const.mul hg₀.1)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hle := integral_mono_ae (integrable_const _) hint (Eventually.of_forall hlow)
    simp only [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (Real.exp_pos _) hle
  have hMderiv : ∀ s : ℝ,
      HasDerivAt M (∫ V : SOGroup m, g₀ V * Real.exp (s * g₀ V) ∂haarSO m) s := fun s => by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hg₀.1.continuousOn
    let Cbd : ℝ := (|B| + 1) * Real.exp ((|s| + 1) * (|B| + 1))
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t V => Real.exp (t * g₀ V))
      (F' := fun t V => g₀ V * Real.exp (t * g₀ V))
      (s := Metric.ball s 1) (Metric.ball_mem_nhds s one_pos)
      (Eventually.of_forall fun t =>
        (Real.continuous_exp.comp (continuous_const.mul hg₀.1)).aestronglyMeasurable)
      ((Real.continuous_exp.comp (continuous_const.mul hg₀.1)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (by
        have hc : Continuous (fun V : SOGroup m => g₀ V * Real.exp (s * g₀ V)) :=
          hg₀.1.mul (Real.continuous_exp.comp (continuous_const.mul hg₀.1))
        exact hc.aestronglyMeasurable)
      (Eventually.of_forall fun V t ht => ?_)
      (integrable_const Cbd)
      (Eventually.of_forall fun V t _ => ?_)).2
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hgV : |g₀ V| ≤ |B| + 1 := by
        have := hB V trivial; rw [Real.norm_eq_abs] at this
        linarith [le_abs_self B]
      have ht' : |t| ≤ |s| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at ht
        linarith [abs_sub_abs_le_abs_sub t s]
      have hexp : t * g₀ V ≤ (|s| + 1) * (|B| + 1) :=
        (le_abs_self _).trans ((abs_mul t (g₀ V)).trans_le
          (mul_le_mul ht' hgV (abs_nonneg _) (by positivity)))
      exact mul_le_mul hgV (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (by positivity)
    · have h1 : HasDerivAt (fun r : ℝ => r * g₀ V) (g₀ V) t := by
        have h0 := (hasDerivAt_id' t).mul_const (g₀ V)
        rwa [one_mul] at h0
      have h2 := (Real.hasDerivAt_exp (t * g₀ V)).comp t h1
      rwa [mul_comm] at h2
  -- Key differential inequality: `M'(s) ≤ (4 L² / (m - 2)) * s * M(s)` for all `s ≥ 0`.
  have hMdiff_le : ∀ s : ℝ, 0 ≤ s →
      (∫ V : SOGroup m, g₀ V * Real.exp (s * g₀ V) ∂haarSO m) ≤
        (4 * L ^ 2 / ((m : ℝ) - 2)) * s * M s := by
    intro s hs
    have hm' : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    -- For each `θ ∈ (0, π / 2)`, iterate `markovRot hm θ` and take the finite Poisson sum `N → ∞`.
    have hfor_theta : ∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 →
        (∫ V, g₀ V * Real.exp (s * g₀ V) ∂haarSO m) ≤
          (2 * L ^ 2 / ((m : ℝ) - 2)) * (θ ^ 2 / (1 - Real.cos θ)) *
            Real.exp (Real.sqrt 2 * s * L * θ) * s * M s := by
      intro θ hθ0 hθ2
      have hθpi : θ < Real.pi := by linarith [Real.pi_pos]
      let rθ : ℝ := 1 - (((m : ℝ) - 2) / ((m : ℝ) * ((m : ℝ) - 1))) * (1 - Real.cos θ)
      have hcos1 : 0 < 1 - Real.cos θ := by
        have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθpi.le hθ0
        rw [Real.cos_zero] at this; linarith
      have h1mr : 1 - rθ = (((m : ℝ) - 2) / ((m : ℝ) * ((m : ℝ) - 1))) * (1 - Real.cos θ) := by
        simp [rθ]
      have h1mr_pos : 0 < 1 - rθ := by
        rw [h1mr]; exact mul_pos (div_pos (by nlinarith) (by nlinarith)) hcos1
      have hrθ_lt : rθ < 1 := by linarith
      have hrθ_nn : 0 ≤ rθ := by
        have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [Real.pi_pos], hθ2.le⟩
        have hle1 : 1 - Real.cos θ ≤ 1 := by linarith
        have hfr : ((m : ℝ) - 2) / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 1 := by
          rw [div_le_one (by nlinarith)]; nlinarith
        have : (((m : ℝ) - 2) / ((m : ℝ) * ((m : ℝ) - 1))) * (1 - Real.cos θ) ≤ 1 :=
          mul_le_one₀ hfr (by linarith) hle1
        simp only [rθ]; linarith
      let gk : ℕ → SOGroup m → ℝ := fun k => (markovRot hm θ)^[k] g₀
      have hgk : ∀ k : ℕ, (∫ V, gk k V ∂haarSO m = 0) ∧
          ∃ Dk : SOGroup m → Matrix (Fin m) (Fin m) ℝ,
            HasSOGrad (gk k) Dk ∧ ∀ V, frobNorm (Dk V) ≤ rθ ^ k * L := by
        intro k
        induction k with
        | zero =>
            refine ⟨hmean, D₀, hg₀, fun V => by simpa using hDL V⟩
        | succ k ih =>
            obtain ⟨hmk, Dk, hgk', hDk⟩ := ih
            have hnext : gk (k + 1) = markovRot hm θ (gk k) :=
              Function.iterate_succ_apply' (markovRot hm θ) k g₀
            rw [hnext]
            obtain ⟨Dk', hgk1, hDk1⟩ := hasSOGrad_markovRot hm hθ0 hθpi hgk'
              (mul_nonneg (pow_nonneg hrθ_nn k) hL.le) hDk
            refine ⟨(markovRot_mean hm θ hgk'.1).trans hmk, Dk', hgk1, fun V => ?_⟩
            exact (hDk1 V).trans_eq (by change rθ * (rθ ^ k * L) = _; rw [pow_succ']; ring)
      choose Dk hgk_grad hDk_le using fun k => (hgk k).2
      let KG : ℝ := L / (1 - rθ)
      have hKG_nn : 0 ≤ KG := div_nonneg hL.le h1mr_pos.le
      let Bθ : ℝ := (2 * L ^ 2 / ((m : ℝ) - 2)) * (θ ^ 2 / (1 - Real.cos θ)) *
        Real.exp (Real.sqrt 2 * s * L * θ) * s * M s
      let Cdiam : ℝ := 2 * (m : ℝ) ^ 2 * Real.sqrt 2 * Real.pi * L * M s
      have hfor_N : ∀ N : ℕ,
          (∫ V, g₀ V * Real.exp (s * g₀ V) ∂haarSO m) ≤ Bθ + Cdiam * rθ ^ N := by
        intro N
        let G : SOGroup m → ℝ := fun V => ∑ k ∈ Finset.range N, gk k V
        let DG : SOGroup m → Matrix (Fin m) (Fin m) ℝ := fun V =>
          ∑ k ∈ Finset.range N, Dk k V
        have hG : HasSOGrad G DG := hasSOGrad_finset_sum fun k _ => hgk_grad k
        have hDG : ∀ V, frobNorm (DG V) ≤ KG := fun V => by
          refine (frobNorm_finset_sum_le _ _).trans ?_
          calc
            ∑ k ∈ Finset.range N, frobNorm (Dk k V)
                ≤ ∑ k ∈ Finset.range N, rθ ^ k * L :=
                  Finset.sum_le_sum fun k _ => hDk_le k V
            _ = (∑ k ∈ Finset.range N, rθ ^ k) * L := (Finset.sum_mul _ _ _).symm
            _ ≤ (1 / (1 - rθ)) * L := by
                  refine mul_le_mul_of_nonneg_right ?_ hL.le
                  rw [geom_sum_eq hrθ_lt.ne,
                    show (rθ ^ N - 1) / (rθ - 1) = (1 - rθ ^ N) / (1 - rθ) by
                      rw [← neg_div_neg_eq, neg_sub, neg_sub]]
                  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hrθ_nn N])
                    h1mr_pos.le
            _ = KG := by simp [KG, div_eq_mul_inv, mul_comm]
        have htele : ∀ V : SOGroup m, g₀ V = (G V - markovRot hm θ G V) + gk N V := fun V => by
          have hu : Continuous (uRot hm θ) :=
            (continuous_id.mul continuous_const).mul continuous_id.inv
          have hPG : markovRot hm θ G V = ∑ k ∈ Finset.range N, gk (k + 1) V := by
            unfold markovRot
            dsimp only [G]
            have hki : ∀ k ∈ Finset.range N,
                Integrable (fun A => gk k (uRot hm θ A * V)) (haarSO m) := fun k _ =>
              ((hgk_grad k).1.comp (hu.mul continuous_const)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
            rw [integral_finsetSum (Finset.range N) hki]
            refine Finset.sum_congr rfl fun k _ => ?_
            change markovRot hm θ (gk k) V = ((markovRot hm θ)^[k + 1] g₀) V
            rw [Function.iterate_succ_apply' (markovRot hm θ) k g₀]
          rw [hPG]
          have hsub : ∀ R : ℕ,
              (∑ k ∈ Finset.range R, gk k V) - (∑ k ∈ Finset.range R, gk (k + 1) V) =
                gk 0 V - gk R V := fun R => by
            induction R with
            | zero => simp
            | succ n ihn =>
                have h1 : ∑ k ∈ Finset.range (n + 1), gk k V =
                    (∑ k ∈ Finset.range n, gk k V) + gk n V := Finset.sum_range_succ _ n
                have h2 : ∑ k ∈ Finset.range (n + 1), gk (k + 1) V =
                    (∑ k ∈ Finset.range n, gk (k + 1) V) + gk (n + 1) V :=
                  Finset.sum_range_succ (fun k => gk (k + 1) V) n
                rw [h1, h2]
                calc
                  ((∑ k ∈ Finset.range n, gk k V) + gk n V) -
                      ((∑ k ∈ Finset.range n, gk (k + 1) V) + gk (n + 1) V)
                      = ((∑ k ∈ Finset.range n, gk k V) -
                          (∑ k ∈ Finset.range n, gk (k + 1) V)) +
                          gk n V - gk (n + 1) V := by ring
                  _ = gk 0 V - gk (n + 1) V := by rw [ihn]; ring
          simp only [G]; rw [hsub N]; change g₀ V = g₀ V - gk N V + gk N V; ring
        have hcg : Continuous (fun V => Real.exp (s * g₀ V)) :=
          Real.continuous_exp.comp (continuous_const.mul hg₀.1)
        obtain ⟨DPG, hPGg, _⟩ := hasSOGrad_markovRot hm hθ0 hθpi hG hKG_nn hDG
        have hsplit : ∫ V, g₀ V * Real.exp (s * g₀ V) ∂haarSO m =
            (∫ V, (G V - markovRot hm θ G V) * Real.exp (s * g₀ V) ∂haarSO m) +
              (∫ V, gk N V * Real.exp (s * g₀ V) ∂haarSO m) := by
          have h1 : ∀ V, g₀ V * Real.exp (s * g₀ V) =
              (G V - markovRot hm θ G V) * Real.exp (s * g₀ V) +
                gk N V * Real.exp (s * g₀ V) := fun V => by
            rw [htele V, add_mul]
          simp_rw [h1]
          exact integral_add
            (((hG.1.sub hPGg.1).mul hcg).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            (((hgk_grad N).1.mul hcg).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
        -- Bound remainder term `∫ gk N V * exp(s g₀ V)`.
        have hrem : ∫ V, gk N V * Real.exp (s * g₀ V) ∂haarSO m ≤ Cdiam * rθ ^ N := by
          have hsup : ∀ V, gk N V ≤
              2 * (m : ℝ) ^ 2 * Real.sqrt 2 * Real.pi * (rθ ^ N * L) := fun V =>
            (le_abs_self _).trans (abs_le_of_hasSOGrad_mean_zero (hgk_grad N) (hgk N).1
              (mul_nonneg (pow_nonneg hrθ_nn N) hL.le) (hDk_le N) V)
          have h1 := integral_mono_ae
            (((hgk_grad N).1.mul hcg).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            ((hcg.integrable_of_hasCompactSupport (μ := haarSO m)
              (HasCompactSupport.of_compactSpace _)).const_mul
              (2 * (m : ℝ) ^ 2 * Real.sqrt 2 * Real.pi * (rθ ^ N * L)))
            (Eventually.of_forall fun V =>
              mul_le_mul_of_nonneg_right (hsup V) (Real.exp_pos _).le)
          rw [integral_const_mul] at h1
          exact h1.trans_eq (by simp only [Cdiam, M]; ring)
        have hmain : ∫ V, (G V - markovRot hm θ G V) * Real.exp (s * g₀ V) ∂haarSO m ≤ Bθ :=
          (poisson_main_term_le hm hg₀ hL hDL hs hθ0 hcos1 hG
            (fun V => by simpa only [KG, h1mr] using hDG V)).trans_eq (by simp only [Bθ, M]; ring)
        rw [hsplit]
        linarith
      -- Let `N → ∞`: `rθ ^ N → 0` since `0 ≤ rθ < 1`.
      have htend : Tendsto (fun N : ℕ => Bθ + Cdiam * rθ ^ N) atTop (𝓝 Bθ) := by
        simpa using tendsto_const_nhds.add
          ((tendsto_pow_atTop_nhds_zero_of_lt_one hrθ_nn hrθ_lt).const_mul Cdiam)
      exact ge_of_tendsto htend (Eventually.of_forall hfor_N)
    -- Let `θ → 0⁺` along `θ_k = 1 / (k + 2)`: `θ² / (1 - cos θ) → 2`!
    -- Elementary bound: `1 - cos θ ≥ θ² / 2 - θ⁴ / 24` (from `cos θ ≤ 1 - θ² / 2 + θ⁴ / 24`).
    have hcos_lb : ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
        θ ^ 2 / 2 * (1 - θ ^ 2 / 12) ≤ 1 - Real.cos θ := by
      intro θ hθ _
      -- Integrate `sin u ≤ u` -> `1 - cos u ≤ u² / 2` -> `sin u ≥ u - u³ / 6` ->
      -- `1 - cos θ ≥ θ² / 2 - θ⁴ / 24`.
      have hint_sin : ∀ u : ℝ, ∫ t in (0 : ℝ)..u, Real.sin t = 1 - Real.cos u := fun u => by
        have hd : ∀ t : ℝ, HasDerivAt (fun r : ℝ => -Real.cos r) (Real.sin t) t := fun t => by
          have h := (Real.hasDerivAt_cos t).neg
          rwa [neg_neg] at h
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
          (Real.continuous_sin.intervalIntegrable _ _), Real.cos_zero]; ring
      have h0 : ∀ u : ℝ, 0 ≤ u → Real.sin u ≤ u := fun u hu => by
        have hi := intervalIntegral.integral_mono_on (μ := volume) hu
          (Real.continuous_cos.intervalIntegrable _ _) (intervalIntegrable_const)
          fun t _ => Real.cos_le_one t
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Real.hasDerivAt_sin t)
          (Real.continuous_cos.intervalIntegrable _ _), Real.sin_zero, sub_zero,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hi
        exact hi
      have h1 : ∀ u : ℝ, 0 ≤ u → 1 - Real.cos u ≤ u ^ 2 / 2 := fun u hu => by
        have hi := intervalIntegral.integral_mono_on (μ := volume) hu
          (Real.continuous_sin.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _)
          fun t ht => h0 t ht.1
        have hr : ∫ t in (0 : ℝ)..u, t = u ^ 2 / 2 := by
          have hd : ∀ t : ℝ, HasDerivAt (fun r : ℝ => r ^ 2 / 2) t t := fun t => by
            have h := (hasDerivAt_pow 2 t).div_const 2
            have he : ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 = t := by norm_num
            rwa [he] at h
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
            (continuous_id.intervalIntegrable _ _)]; ring
        rw [hint_sin u] at hi; exact hi.trans_eq hr
      have h2 : ∀ u : ℝ, 0 ≤ u → u - u ^ 3 / 6 ≤ Real.sin u := fun u hu => by
        have hcp : Continuous (fun t : ℝ => 1 - t ^ 2 / 2) := by fun_prop
        have hi := intervalIntegral.integral_mono_on (μ := volume) hu
          (hcp.intervalIntegrable _ _) (Real.continuous_cos.intervalIntegrable _ _)
          fun t ht => by linarith [h1 t ht.1]
        have hl : ∫ t in (0 : ℝ)..u, (1 - t ^ 2 / 2) = u - u ^ 3 / 6 := by
          have hd : ∀ t : ℝ, HasDerivAt (fun r : ℝ => r - r ^ 3 / 6) (1 - t ^ 2 / 2) t :=
            fun t => by
              have h := (hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)
              have he : (1 : ℝ) - ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 6 = 1 - t ^ 2 / 2 := by
                norm_num; ring
              rwa [he] at h
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
            (hcp.intervalIntegrable _ _)]; ring
        have hr : ∫ t in (0 : ℝ)..u, Real.cos t = Real.sin u := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Real.hasDerivAt_sin t)
            (Real.continuous_cos.intervalIntegrable _ _), Real.sin_zero, sub_zero]
        linarith
      have hcp3 : Continuous (fun t : ℝ => t - t ^ 3 / 6) := by fun_prop
      have h3 := intervalIntegral.integral_mono_on (μ := volume) hθ.le
        (hcp3.intervalIntegrable _ _) (Real.continuous_sin.intervalIntegrable _ _)
        fun t ht => h2 t ht.1
      have hl : ∫ t in (0 : ℝ)..θ, (t - t ^ 3 / 6) = θ ^ 2 / 2 - θ ^ 4 / 24 := by
        have hd : ∀ t : ℝ, HasDerivAt (fun r : ℝ => r ^ 2 / 2 - r ^ 4 / 24) (t - t ^ 3 / 6) t :=
          fun t => by
            have h := ((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_pow 4 t).div_const 24)
            have he : ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 - ((4 : ℕ) : ℝ) * t ^ (4 - 1) / 24 =
                t - t ^ 3 / 6 := by norm_num; ring
            rwa [he] at h
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
          (hcp3.intervalIntegrable _ _)]; ring
      have hr := hint_sin θ
      nlinarith
    let θseq : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
    have hθseq_tend : Tendsto θseq atTop (𝓝 0) := by
      have h1 : θseq = fun k : ℕ => 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
        funext k; simp only [θseq]; push_cast; ring
      rw [h1]
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    let rhs : ℕ → ℝ := fun k =>
      (2 * L ^ 2 / ((m : ℝ) - 2)) * (2 / (1 - (θseq k) ^ 2 / 12)) *
        Real.exp (Real.sqrt 2 * s * L * θseq k) * s * M s
    have hle_seq : ∀ k : ℕ,
        (∫ V, g₀ V * Real.exp (s * g₀ V) ∂haarSO m) ≤ rhs k := fun k => by
      have hθ0 : 0 < θseq k := by simp only [θseq]; positivity
      have hθ1 : θseq k ≤ 1 := by
        simp only [θseq]; exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
          (by positivity)
      have hθpi2 : θseq k < Real.pi / 2 := by
        have hhalf : θseq k ≤ 1 / 2 := by
          simp only [θseq]
          rw [one_div_le_one_div (by positivity) (by norm_num)]
          linarith [Nat.cast_nonneg (α := ℝ) k]
        linarith [Real.two_le_pi]
      have h12 : 0 < 1 - (θseq k) ^ 2 / 12 := by nlinarith [sq_nonneg (θseq k)]
      have hlb := hcos_lb (θseq k) hθ0 hθ1
      have hrat : (θseq k) ^ 2 / (1 - Real.cos (θseq k)) ≤ 2 / (1 - (θseq k) ^ 2 / 12) := by
        have hcpos : 0 < 1 - Real.cos (θseq k) := lt_of_lt_of_le (by positivity) hlb
        rw [div_le_div_iff₀ hcpos h12]
        nlinarith
      refine (hfor_theta (θseq k) hθ0 hθpi2).trans ?_
      have hnn1 : 0 ≤ 2 * L ^ 2 / ((m : ℝ) - 2) := div_nonneg (by positivity) (by linarith)
      have hnn2 : 0 ≤ Real.exp (Real.sqrt 2 * s * L * θseq k) * s * M s :=
        mul_nonneg (mul_nonneg (Real.exp_pos _).le hs) (hMpos s).le
      simp only [rhs, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hrat (by simpa [mul_assoc] using hnn2)) hnn1
    have hrhs_tend : Tendsto rhs atTop (𝓝 ((4 * L ^ 2 / ((m : ℝ) - 2)) * s * M s)) := by
      have h1 : Tendsto (fun k => 2 / (1 - (θseq k) ^ 2 / 12)) atTop (𝓝 (2 / (1 - 0 ^ 2 / 12))) :=
        tendsto_const_nhds.div
          (tendsto_const_nhds.sub ((hθseq_tend.pow 2).div_const 12)) (by norm_num)
      have h2 : Tendsto (fun k => Real.exp (Real.sqrt 2 * s * L * θseq k)) atTop
          (𝓝 (Real.exp (Real.sqrt 2 * s * L * 0))) :=
        (Real.continuous_exp.tendsto _).comp (hθseq_tend.const_mul _)
      have h3 := (((h1.const_mul (2 * L ^ 2 / ((m : ℝ) - 2))).mul h2).mul_const s).mul_const (M s)
      have hval : (2 * L ^ 2 / ((m : ℝ) - 2)) * (2 / (1 - (0 : ℝ) ^ 2 / 12)) *
          Real.exp (Real.sqrt 2 * s * L * 0) * s * M s =
          (4 * L ^ 2 / ((m : ℝ) - 2)) * s * M s := by
        rw [mul_zero, Real.exp_zero]; ring
      rwa [hval] at h3
    exact ge_of_tendsto hrhs_tend (Eventually.of_forall hle_seq)
  -- Grönwall integration of `M'(s) ≤ (2 c) s M(s)` with `c = 2 L² / (m - 2)`.
  let c : ℝ := 2 * L ^ 2 / ((m : ℝ) - 2)
  let Φ : ℝ → ℝ := fun s => M s * Real.exp (-(c * s ^ 2))
  have hΦderiv : ∀ s : ℝ, HasDerivAt Φ
      (((∫ V, g₀ V * Real.exp (s * g₀ V) ∂haarSO m) - (2 * c * s) * M s) *
        Real.exp (-(c * s ^ 2))) s := fun s => by
    have he : HasDerivAt (fun r => Real.exp (-(c * r ^ 2)))
        (Real.exp (-(c * s ^ 2)) * (-(2 * c * s))) s := by
      have h1 : HasDerivAt (fun r : ℝ => -(c * r ^ 2)) (-(2 * c * s)) s := by
        have h0 := ((hasDerivAt_pow 2 s).const_mul c).neg
        have he : -(c * (((2 : ℕ) : ℝ) * s ^ (2 - 1))) = -(2 * c * s) := by norm_num; ring
        rwa [he] at h0
      exact (Real.hasDerivAt_exp _).comp s h1
    have h0 := (hMderiv s).mul he
    have he2 : (∫ V, g₀ V * Real.exp (s * g₀ V) ∂haarSO m) * Real.exp (-(c * s ^ 2)) +
        M s * (Real.exp (-(c * s ^ 2)) * -(2 * c * s)) =
        (((∫ V, g₀ V * Real.exp (s * g₀ V) ∂haarSO m) - (2 * c * s) * M s) *
          Real.exp (-(c * s ^ 2))) := by ring
    rwa [he2] at h0
  let Φ' : ℝ → ℝ := fun s =>
    ((∫ V, g₀ V * Real.exp (s * g₀ V) ∂haarSO m) - (2 * c * s) * M s) *
      Real.exp (-(c * s ^ 2))
  have hΦ'_np : ∀ s : ℝ, 0 ≤ s → Φ' s ≤ 0 := fun s hs => by
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
    have h2c : 2 * c * s = (4 * L ^ 2 / ((m : ℝ) - 2)) * s := by simp only [c]; ring
    rw [h2c]; linarith [hMdiff_le s hs]
  have hΦ'_cont : Continuous Φ' := by
    have hMc : Continuous M := continuous_iff_continuousAt.mpr fun s =>
      (hMderiv s).continuousAt
    have hM'c : Continuous (fun s : ℝ => ∫ V, g₀ V * Real.exp (s * g₀ V) ∂haarSO m) := by
      obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hg₀.1.continuousOn
      rw [continuous_iff_continuousAt]; intro s₀
      refine MeasureTheory.continuousAt_of_dominated
        (bound := fun _ => (|B| + 1) * Real.exp ((|s₀| + 1) * (|B| + 1)))
        (Eventually.of_forall fun s =>
          (hg₀.1.mul (Real.continuous_exp.comp (continuous_const.mul hg₀.1))).aestronglyMeasurable)
        (Filter.Eventually.mono (Metric.ball_mem_nhds s₀ one_pos) fun s hs =>
          Eventually.of_forall fun V => by
            have hs' : |s| ≤ |s₀| + 1 := by
              have h1 : |s - s₀| < 1 := by simpa [Real.dist_eq] using hs
              linarith [abs_sub_abs_le_abs_sub s s₀]
            have hg0 : |g₀ V| ≤ B := by simpa [Real.norm_eq_abs] using hB V (Set.mem_univ V)
            have hgV : |g₀ V| ≤ |B| + 1 := by linarith [le_abs_self B]
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            refine mul_le_mul hgV (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
            exact (le_abs_self _).trans ((abs_mul s (g₀ V)).trans_le
              (mul_le_mul hs' hgV (abs_nonneg _) (by positivity))))
        (integrable_const _)
        (Eventually.of_forall fun V => by fun_prop)
    exact (hM'c.sub ((by fun_prop : Continuous fun s : ℝ => 2 * c * s).mul hMc)).mul
      (by fun_prop)
  have hΦle : Φ lam ≤ Φ 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := lam)
      (fun s _ => hΦderiv s) (hΦ'_cont.intervalIntegrable _ _)
    have hnp : ∫ s in (0 : ℝ)..lam, Φ' s ≤ ∫ _s in (0 : ℝ)..lam, (0 : ℝ) :=
      intervalIntegral.integral_mono_on (μ := volume) hlam
        (hΦ'_cont.intervalIntegrable _ _) intervalIntegrable_const
        (fun s hs => hΦ'_np s hs.1)
    rw [intervalIntegral.integral_zero, hftc] at hnp
    linarith
  have hΦ0 : Φ 0 = 1 := by simp [Φ, M]
  rw [hΦ0] at hΦle
  have hmul := mul_le_mul_of_nonneg_right hΦle (Real.exp_pos (c * lam ^ 2)).le
  simpa [Φ, M, c, mul_assoc, ← Real.exp_add] using hmul

/-- Haar sub-Gaussian lower-tail concentration on `SO(m)` (`m ≥ 4`) for Frobenius `L`-Lipschitz
functions (`L > 0`), obtained by Frobenius heat-type smoothing and `mgf_le_of_hasSOGrad`. -/
private lemma haarSO_lower_tail_le {m : ℕ} (hm : 4 ≤ m) {f : SOGroup m → ℝ} {L : ℝ}
    (hL : 0 < L) (hlip : ∀ V₁ V₂ : SOGroup m, |f V₁ - f V₂| ≤ L * frobNorm (V₁.1 - V₂.1))
    (t : ℝ) (ht : 0 ≤ t) :
    ((haarSO m) {V : SOGroup m | f V ≤ (∫ U, f U ∂haarSO m) - t}).toReal ≤
      Real.exp (-(((m : ℝ) - 2) * t ^ 2 / (8 * L ^ 2))) := by
  -- Work with `h = -f`, which is `L`-Lipschitz, and bound its upper tail via smoothing `h_β`.
  let h : SOGroup m → ℝ := fun V => -f V
  have hhlip : ∀ V₁ V₂ : SOGroup m, |h V₁ - h V₂| ≤ L * frobNorm (V₁.1 - V₂.1) :=
    fun V₁ V₂ => by dsimp only [h]; rw [neg_sub_neg, abs_sub_comm]; exact hlip V₁ V₂
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro V₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hden : (0 : ℝ) < L * (m : ℝ) + 1 := by positivity
    refine ⟨ε / (L * (m : ℝ) + 1), div_pos hε hden, fun V hV => ?_⟩
    rw [Real.dist_eq]
    have hfrob : frobNorm (V.1 - V₀.1) ≤ (m : ℝ) * (ε / (L * (m : ℝ) + 1)) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [frobNormSq_eq_sum]
      calc
        ∑ i : Fin m, ∑ j : Fin m, (V.1 i j - V₀.1 i j) ^ 2
            ≤ ∑ _i : Fin m, ∑ _j : Fin m, (ε / (L * (m : ℝ) + 1)) ^ 2 :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                have hij : |V.1 i j - V₀.1 i j| ≤ ε / (L * (m : ℝ) + 1) :=
                  (soGroup_entry_sub_le_dist V V₀ i j).trans hV.le
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hij 2
        _ = ((m : ℝ) * (ε / (L * (m : ℝ) + 1))) ^ 2 := by
              simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    have h1 := (hlip V V₀).trans (mul_le_mul_of_nonneg_left hfrob hL.le)
    have h2 : L * ((m : ℝ) * (ε / (L * (m : ℝ) + 1))) < ε := by
      rw [← mul_assoc, mul_div_assoc', div_lt_iff₀ hden]; linarith
    exact lt_of_le_of_lt h1 h2
  have hh_cont : Continuous h := hf_cont.neg
  -- Smooth `h` by `hβ β V = Zβ⁻¹ ∫ W, h W * exp(2 β frobInner W.1 V.1) dμ(W)` (`β > 0`).
  let Z : ℝ → ℝ := fun β =>
    ∫ U : SOGroup m, Real.exp (2 * β * frobInner U.1 1) ∂haarSO m
  let hsm : ℝ → SOGroup m → ℝ := fun β V =>
    (Z β)⁻¹ * ∫ W : SOGroup m, h W * Real.exp (2 * β * frobInner W.1 V.1) ∂haarSO m
  have hZ_pos : ∀ β : ℝ, 0 < Z β := fun β => by
    have hlow : ∀ U : SOGroup m,
        Real.exp (-(2 * |β| * (m : ℝ))) ≤ Real.exp (2 * β * frobInner U.1 1) := fun U => by
      apply Real.exp_le_exp.mpr
      have hfn : frobNorm U.1 = Real.sqrt (m : ℝ) := by
        simp [frobNorm, frobNormSq_eq_trace, U.2.1, Matrix.trace_one]
      have h1n : frobNorm (1 : Matrix (Fin m) (Fin m) ℝ) = Real.sqrt (m : ℝ) := by
        simp [frobNorm, frobNormSq_eq_trace, Matrix.trace_one]
      have hcs : |frobInner U.1 1| ≤ (m : ℝ) := by
        have := abs_frobInner_le U.1 1
        rwa [hfn, h1n, Real.mul_self_sqrt (Nat.cast_nonneg m)] at this
      have habs : |2 * β * frobInner U.1 1| ≤ 2 * |β| * (m : ℝ) := by
        rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
        exact mul_le_mul_of_nonneg_left hcs (by positivity)
      exact neg_le_of_abs_le habs
    have hce : Continuous (fun U : SOGroup m => Real.exp (2 * β * frobInner U.1 1)) :=
        Real.continuous_exp.comp (continuous_const.mul
          (continuous_frobInner continuous_subtype_val continuous_const))
    have hle := integral_mono_ae (integrable_const (μ := haarSO m) _)
      (hce.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall hlow)
    simp only [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (Real.exp_pos _) hle
  have hZ_eq : ∀ (β : ℝ) (V : SOGroup m),
      ∫ W : SOGroup m, Real.exp (2 * β * frobInner W.1 V.1) ∂haarSO m = Z β := fun β V => by
    rw [← integral_haarSO_mul_right V
      (fun W => Real.exp (2 * β * frobInner W.1 V.1))]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    change Real.exp (2 * β * frobInner (U.1 * V.1) V.1) = _
    rw [frobInner_mul_right, soGroup_mul_transpose V]
  have hhsm_shift : ∀ (β : ℝ) (V : SOGroup m),
      hsm β V = (Z β)⁻¹ *
        ∫ U : SOGroup m, h (U * V) * Real.exp (2 * β * frobInner U.1 1) ∂haarSO m :=
    fun β V => by
      simp only [hsm]
      congr 1
      rw [← integral_haarSO_mul_right V
        (fun W => h W * Real.exp (2 * β * frobInner W.1 V.1))]
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      change h (U * V) * Real.exp (2 * β * frobInner (U.1 * V.1) V.1) = _
      rw [frobInner_mul_right, soGroup_mul_transpose V]
  have hhsm_lip : ∀ β : ℝ, ∀ V₁ V₂ : SOGroup m,
      |hsm β V₁ - hsm β V₂| ≤ L * frobNorm (V₁.1 - V₂.1) := fun β V₁ V₂ => by
    rw [hhsm_shift β V₁, hhsm_shift β V₂, ← mul_sub]
    have hint : ∀ V : SOGroup m, Integrable
        (fun U : SOGroup m => h (U * V) * Real.exp (2 * β * frobInner U.1 1)) (haarSO m) :=
      fun V => by
        have hc : Continuous (fun U : SOGroup m =>
            h (U * V) * Real.exp (2 * β * frobInner U.1 1)) := by
          refine (hh_cont.comp (continuous_id.mul continuous_const)).mul ?_
          exact Real.continuous_exp.comp (continuous_const.mul
            (continuous_frobInner continuous_subtype_val continuous_const))
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub (hint V₁) (hint V₂), abs_mul,
      abs_of_pos (inv_pos.mpr (hZ_pos β))]
    have h1 := norm_integral_le_integral_norm (μ := haarSO m)
      (fun U : SOGroup m => h (U * V₁) * Real.exp (2 * β * frobInner U.1 1) -
        h (U * V₂) * Real.exp (2 * β * frobInner U.1 1))
    rw [Real.norm_eq_abs] at h1
    have hce : Integrable (fun U : SOGroup m => Real.exp (2 * β * frobInner U.1 1))
        (haarSO m) := by
      have hc : Continuous (fun U : SOGroup m => Real.exp (2 * β * frobInner U.1 1)) :=
        Real.continuous_exp.comp (continuous_const.mul
          (continuous_frobInner continuous_subtype_val continuous_const))
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h2 : ∫ U, ‖h (U * V₁) * Real.exp (2 * β * frobInner U.1 1) -
        h (U * V₂) * Real.exp (2 * β * frobInner U.1 1)‖ ∂haarSO m ≤
        (L * frobNorm (V₁.1 - V₂.1)) * Z β := by
      rw [show (L * frobNorm (V₁.1 - V₂.1)) * Z β =
        ∫ U, (L * frobNorm (V₁.1 - V₂.1)) * Real.exp (2 * β * frobInner U.1 1) ∂haarSO m by
        exact (integral_const_mul _ _).symm]
      refine integral_mono_ae ((hint V₁).sub (hint V₂)).norm (hce.const_mul _)
        (Eventually.of_forall fun U => ?_)
      dsimp only; rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hl := hhlip (U * V₁) (U * V₂)
      have hf : frobNorm ((U * V₁).1 - (U * V₂).1) = frobNorm (V₁.1 - V₂.1) := by
        change frobNorm (U.1 * V₁.1 - U.1 * V₂.1) = _
        rw [← mul_sub, frobNorm_orth_mul U.2.1]
      rwa [hf] at hl
    calc
      (Z β)⁻¹ * |∫ U, _ ∂haarSO m| ≤ (Z β)⁻¹ * ((L * frobNorm (V₁.1 - V₂.1)) * Z β) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr (hZ_pos β).le)
      _ = L * frobNorm (V₁.1 - V₂.1) := by
        rw [mul_comm (L * _), inv_mul_cancel_left₀ (hZ_pos β).ne']
  have hhsm_grad : ∀ β : ℝ, ∃ Dβ : SOGroup m → Matrix (Fin m) (Fin m) ℝ,
      HasSOGrad (hsm β) Dβ ∧ ∀ V, frobNorm (Dβ V) ≤ L := fun β => by
    let ker : SOGroup m → SOGroup m → Matrix (Fin m) (Fin m) ℝ := fun V W =>
      (h W * Real.exp (2 * β * frobInner W.1 V.1) * β) • (W.1 * V.1ᵀ - V.1 * W.1ᵀ)
    let Dβ : SOGroup m → Matrix (Fin m) (Fin m) ℝ := fun V i j =>
      (Z β)⁻¹ * ∫ W : SOGroup m, ker V W i j ∂haarSO m
    have hhsm_c : Continuous (hsm β) := by
      rw [continuous_iff_continuousAt]; intro V₀; rw [Metric.continuousAt_iff]; intro ε hε
      have hden : (0 : ℝ) < L * (m : ℝ) + 1 := by positivity
      refine ⟨ε / (L * (m : ℝ) + 1), div_pos hε hden, fun V hV => ?_⟩
      rw [Real.dist_eq]
      have hfr : frobNorm (V.1 - V₀.1) ≤ (m : ℝ) * (ε / (L * (m : ℝ) + 1)) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [frobNormSq_eq_sum]
        calc
          ∑ i : Fin m, ∑ j : Fin m, (V.1 i j - V₀.1 i j) ^ 2
              ≤ ∑ _i : Fin m, ∑ _j : Fin m, (ε / (L * (m : ℝ) + 1)) ^ 2 :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                  have hij : |V.1 i j - V₀.1 i j| ≤ ε / (L * (m : ℝ) + 1) :=
                    (soGroup_entry_sub_le_dist V V₀ i j).trans hV.le
                  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hij 2
          _ = ((m : ℝ) * (ε / (L * (m : ℝ) + 1))) ^ 2 := by
                simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      have h1 := (hhsm_lip β V V₀).trans (mul_le_mul_of_nonneg_left hfr hL.le)
      have h2 : L * ((m : ℝ) * (ε / (L * (m : ℝ) + 1))) < ε := by
        rw [← mul_assoc, mul_div_assoc', div_lt_iff₀ hden]; linarith
      exact lt_of_le_of_lt h1 h2
    have hker_c : Continuous (fun p : SOGroup m × SOGroup m => ker p.1 p.2) := by
      have hv : Continuous (fun p : SOGroup m × SOGroup m => p.1.1) :=
        continuous_subtype_val.comp continuous_fst
      have hw : Continuous (fun p : SOGroup m × SOGroup m => p.2.1) :=
        continuous_subtype_val.comp continuous_snd
      have hfi : Continuous (fun p : SOGroup m × SOGroup m => frobInner p.2.1 p.1.1) := by
        simp only [frobInner]
        exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          (((continuous_apply j).comp ((continuous_apply i).comp hw)).mul
            ((continuous_apply j).comp ((continuous_apply i).comp hv)))
      exact (((hh_cont.comp continuous_snd).mul
        (Real.continuous_exp.comp (continuous_const.mul hfi))).mul continuous_const).smul
        ((hw.matrix_mul hv.matrix_transpose).sub (hv.matrix_mul hw.matrix_transpose))
    have hDβ_c : Continuous Dβ :=
      continuous_pi fun i => continuous_pi fun j => continuous_const.mul
        (continuous_integral_haarSO
          ((continuous_apply j).comp ((continuous_apply i).comp hker_c)))
    have hDβ_sk : ∀ V, (Dβ V)ᵀ = -Dβ V := fun V => by
      ext i j
      have hsk : ∀ W, ker V W j i = -ker V W i j := fun W => by
        have ht : (ker V W)ᵀ = -ker V W := by
          dsimp only [ker]
          rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
            Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
            ← neg_sub, smul_neg]
        simpa using congr_fun (congr_fun ht i) j
      change (Z β)⁻¹ * (∫ W, ker V W j i ∂haarSO m) = -((Z β)⁻¹ * ∫ W, ker V W i j ∂haarSO m)
      simp_rw [hsk, integral_neg, mul_neg]
    have hDβ_deriv : ∀ (γ : ℝ → SOGroup m) (t₀ : ℝ) (X : Matrix (Fin m) (Fin m) ℝ),
        Xᵀ = -X →
        (∀ i j, HasDerivAt (fun t => (γ t).1 i j) ((X * (γ t₀).1) i j) t₀) →
        HasDerivAt (fun t => hsm β (γ t)) (frobInner (Dβ (γ t₀)) X) t₀ := by
      intro γ t₀ X hX hγ
      -- Differentiate `t ↦ ∫ W, h W * exp(2 β frobInner W.1 (γ t).1)` at `t₀` via
      -- `tendsto_integral_filter_of_dominated_convergence`.
      have hpw : ∀ W : SOGroup m,
          HasDerivAt (fun t => h W * Real.exp (2 * β * frobInner W.1 (γ t).1))
            (frobInner (ker (γ t₀) W) X) t₀ := fun W => by
        have hfi : HasDerivAt (fun t => frobInner W.1 (γ t).1)
            (frobInner W.1 (X * (γ t₀).1)) t₀ := by
          unfold frobInner
          refine HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => ?_
          exact HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => (hγ i j).const_mul (W.1 i j)
        have hexp := ((Real.hasDerivAt_exp _).comp t₀ (hfi.const_mul (2 * β))).const_mul (h W)
        have hskew_id : 2 * frobInner W.1 (X * (γ t₀).1) =
            frobInner (W.1 * (γ t₀).1ᵀ - (γ t₀).1 * W.1ᵀ) X := by
          rw [frobInner_sub_left]
          have h1 : frobInner (W.1 * (γ t₀).1ᵀ) X = frobInner W.1 (X * (γ t₀).1) := by
            rw [frobInner_mul_right, Matrix.transpose_transpose]
          have h2 : frobInner ((γ t₀).1 * W.1ᵀ) X = -frobInner W.1 (X * (γ t₀).1) := by
            rw [← frobInner_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
              hX, frobInner_comm, frobInner_neg_left, frobInner_comm, h1]
          linarith
        have hker_eq : h W * (Real.exp (2 * β * frobInner W.1 (γ t₀).1) *
            (2 * β * frobInner W.1 (X * (γ t₀).1))) = frobInner (ker (γ t₀) W) X := by
          simp only [ker, frobInner_smul_left, ← hskew_id]; ring
        rwa [hker_eq] at hexp
      -- Uniform slope bound on a small ball around `t₀`.
      obtain ⟨Bh, hBh⟩ := isCompact_univ.exists_bound_of_continuousOn hh_cont.continuousOn
      have hγ_bd : ∃ δ > (0 : ℝ), ∃ B₁ > (0 : ℝ), ∀ s : ℝ, |s| < δ → s ≠ 0 →
          ∀ i j : Fin m, |s⁻¹ * ((γ (t₀ + s)).1 i j - (γ t₀).1 i j)| ≤ B₁ := by
        have hij : ∀ i j : Fin m, ∃ d > (0 : ℝ), ∀ s : ℝ, |s| < d → s ≠ 0 →
            |s⁻¹ * ((γ (t₀ + s)).1 i j - (γ t₀).1 i j)| ≤ |(X * (γ t₀).1) i j| + 1 :=
          fun i j => by
            obtain ⟨d, hd, hcl⟩ := Metric.tendsto_nhdsWithin_nhds.mp
              (hasDerivAt_iff_tendsto_slope_zero.mp (hγ i j)) 1 one_pos
            refine ⟨d, hd, fun s hs hne => ?_⟩
            have hc := hcl hne (by simpa [Real.dist_eq] using hs)
            rw [Real.dist_eq, smul_eq_mul] at hc
            linarith [abs_sub_abs_le_abs_sub (s⁻¹ * ((γ (t₀ + s)).1 i j - (γ t₀).1 i j))
              ((X * (γ t₀).1) i j)]
        choose d hd hcl using hij
        let Sfin : Finset ℝ := Finset.univ.image (fun p : Fin m × Fin m => d p.1 p.2)
        have hneS : Sfin.Nonempty :=
          ⟨d ⟨0, by omega⟩ ⟨0, by omega⟩,
            Finset.mem_image.mpr ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _, rfl⟩⟩
        have hB1_pos : 0 < frobNorm (X * (γ t₀).1) + 1 := by
          linarith [frobNorm_nonneg (X * (γ t₀).1)]
        refine ⟨Sfin.min' hneS, ?_, frobNorm (X * (γ t₀).1) + 1, hB1_pos,
          fun s hs hne i j => ?_⟩
        · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (Finset.min'_mem Sfin hneS)
          rw [← hp]; exact hd p.1 p.2
        · have hle : Sfin.min' hneS ≤ d i j :=
            Finset.min'_le Sfin _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
          have h1 : |(X * (γ t₀).1) i j| ≤ frobNorm (X * (γ t₀).1) :=
            Real.abs_le_sqrt (by
              rw [frobNormSq_eq_sum]
              exact (Finset.single_le_sum (fun b _ => sq_nonneg _) (Finset.mem_univ j)).trans
                (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _)
                  (Finset.mem_univ i)))
          exact (hcl i j s (lt_of_lt_of_le hs hle) hne).trans (by linarith)
      obtain ⟨δ, hδ, B₁, hB₁, hγslope⟩ := hγ_bd
      let Mdom : ℝ := (|Bh| + 1) * (2 * |β| * (m : ℝ) ^ 2 * B₁) *
        Real.exp (2 * |β| * (m : ℝ))
      have hint_deriv : HasDerivAt
          (fun t => ∫ W : SOGroup m, h W * Real.exp (2 * β * frobInner W.1 (γ t).1) ∂haarSO m)
          (∫ W : SOGroup m, frobInner (ker (γ t₀) W) X ∂haarSO m) t₀ := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have hsl : ∀ s : ℝ,
            s⁻¹ • ((∫ W, h W * Real.exp (2 * β * frobInner W.1 (γ (t₀ + s)).1) ∂haarSO m) -
              (∫ W, h W * Real.exp (2 * β * frobInner W.1 (γ t₀).1) ∂haarSO m)) =
              ∫ W, s⁻¹ * (h W * Real.exp (2 * β * frobInner W.1 (γ (t₀ + s)).1) -
                h W * Real.exp (2 * β * frobInner W.1 (γ t₀).1)) ∂haarSO m := fun s => by
          have hi : ∀ r : ℝ, Integrable
              (fun W : SOGroup m => h W * Real.exp (2 * β * frobInner W.1 (γ r).1))
              (haarSO m) := fun r => by
            have hc : Continuous (fun W : SOGroup m =>
                h W * Real.exp (2 * β * frobInner W.1 (γ r).1)) := by
              exact hh_cont.mul (Real.continuous_exp.comp (continuous_const.mul
                (continuous_frobInner continuous_subtype_val continuous_const)))
            exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          rw [smul_eq_mul, ← integral_sub (hi _) (hi _), ← integral_const_mul]
        simp_rw [hsl]
        refine tendsto_integral_filter_of_dominated_convergence (fun _ => Mdom) ?_ ?_
          (integrable_const Mdom) ?_
        · refine Eventually.of_forall fun s => ?_
          have hc : Continuous (fun W : SOGroup m =>
              s⁻¹ * (h W * Real.exp (2 * β * frobInner W.1 (γ (t₀ + s)).1) -
                h W * Real.exp (2 * β * frobInner W.1 (γ t₀).1))) := by
            exact continuous_const.mul
              ((hh_cont.mul (Real.continuous_exp.comp (continuous_const.mul
                (continuous_frobInner continuous_subtype_val continuous_const)))).sub
              (hh_cont.mul (Real.continuous_exp.comp (continuous_const.mul
                (continuous_frobInner continuous_subtype_val continuous_const)))))
          exact hc.aestronglyMeasurable
        · have hmem : {s : ℝ | |s| < δ ∧ s ≠ 0} ∈ 𝓝[≠] (0 : ℝ) := by
            rw [mem_nhdsWithin]
            refine ⟨Metric.ball 0 δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, fun s hs =>
              ⟨by simpa [Real.dist_eq] using hs.1, hs.2⟩⟩
          filter_upwards [hmem] with s hs
          refine Eventually.of_forall fun W => ?_
          rw [Real.norm_eq_abs, ← mul_sub, ← mul_assoc, mul_comm s⁻¹, mul_assoc,
            abs_mul, abs_mul, abs_inv]
          have hhW : |h W| ≤ |Bh| + 1 := by
            have := hBh W trivial; rw [Real.norm_eq_abs] at this
            linarith [le_abs_self Bh]
          have hfi_le : ∀ V : SOGroup m, 2 * β * frobInner W.1 V.1 ≤ 2 * |β| * (m : ℝ) :=
            fun V => by
              have hcs := abs_frobInner_le W.1 V.1
              have hW1 : frobNorm W.1 = Real.sqrt (m : ℝ) := by
                simp [frobNorm, frobNormSq_eq_trace, W.2.1, Matrix.trace_one]
              have hV1 : frobNorm V.1 = Real.sqrt (m : ℝ) := by
                simp [frobNorm, frobNormSq_eq_trace, V.2.1, Matrix.trace_one]
              rw [hW1, hV1, Real.mul_self_sqrt (Nat.cast_nonneg m)] at hcs
              exact (le_abs_self _).trans (by
                rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
                exact mul_le_mul_of_nonneg_left hcs (by positivity))
          have hexp_d := (abs_exp_sub_le_half (2 * β * frobInner W.1 (γ (t₀ + s)).1)
            (2 * β * frobInner W.1 (γ t₀).1)).trans
            (mul_le_mul_of_nonneg_left
              (add_le_add (Real.exp_le_exp.mpr (hfi_le _)) (Real.exp_le_exp.mpr (hfi_le _)))
              (by positivity))
          have harg : |s|⁻¹ * |2 * β * frobInner W.1 (γ (t₀ + s)).1 -
              2 * β * frobInner W.1 (γ t₀).1| ≤ 2 * |β| * (m : ℝ) ^ 2 * B₁ := by
            rw [← mul_sub, frobInner_comm W.1, frobInner_comm W.1 (γ t₀).1, ← frobInner_sub_left,
              abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
            have hsum : |s|⁻¹ * |frobInner ((γ (t₀ + s)).1 - (γ t₀).1) W.1| ≤
                (m : ℝ) ^ 2 * B₁ := by
              have hWle : ∀ i j : Fin m, |W.1 i j| ≤ 1 := fun i j => by
                have hc := congr_fun (congr_fun W.2.1 j) j
                have hsq : (W.1 i j) ^ 2 ≤ 1 := by
                  have h1 : ∑ k : Fin m, (W.1 k j) ^ 2 = 1 := by
                    simpa [Matrix.mul_apply, sq] using hc
                  exact (Finset.single_le_sum (fun k _ => sq_nonneg (W.1 k j))
                    (Finset.mem_univ i)).trans_eq h1
                exact abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hsq)
              calc
                |s|⁻¹ * |frobInner ((γ (t₀ + s)).1 - (γ t₀).1) W.1|
                    ≤ ∑ i : Fin m, ∑ j : Fin m,
                        |s⁻¹ * ((γ (t₀ + s)).1 i j - (γ t₀).1 i j)| * |W.1 i j| := by
                      simp only [frobInner]
                      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                        (inv_nonneg.mpr (abs_nonneg s))).trans ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_le_sum fun i _ => ?_
                      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                        (inv_nonneg.mpr (abs_nonneg s))).trans ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_le_sum fun j _ => ?_
                      rw [abs_mul, abs_mul, abs_inv, mul_assoc]; exact le_rfl
                _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, B₁ :=
                      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                        (mul_le_of_le_one_right hB₁.le (hWle i j)).trans'
                          (mul_le_mul_of_nonneg_right (hγslope s hs.1 hs.2 i j) (abs_nonneg _))
                _ = (m : ℝ) ^ 2 * B₁ := by
                      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
            calc
              |s|⁻¹ * (2 * |β| * |frobInner ((γ (t₀ + s)).1 - (γ t₀).1) W.1|)
                  = 2 * |β| * (|s|⁻¹ * |frobInner ((γ (t₀ + s)).1 - (γ t₀).1) W.1|) := by ring
              _ ≤ 2 * |β| * ((m : ℝ) ^ 2 * B₁) :=
                  mul_le_mul_of_nonneg_left hsum (by positivity)
              _ = 2 * |β| * (m : ℝ) ^ 2 * B₁ := by ring
          have h1 : |s|⁻¹ * |Real.exp (2 * β * frobInner W.1 (γ (t₀ + s)).1) -
              Real.exp (2 * β * frobInner W.1 (γ t₀).1)| ≤
              (2 * |β| * (m : ℝ) ^ 2 * B₁) * Real.exp (2 * |β| * (m : ℝ)) := by
            calc
              _ ≤ |s|⁻¹ * ((1 / 2 : ℝ) * |2 * β * frobInner W.1 (γ (t₀ + s)).1 -
                    2 * β * frobInner W.1 (γ t₀).1| *
                    (Real.exp (2 * |β| * (m : ℝ)) + Real.exp (2 * |β| * (m : ℝ)))) :=
                  mul_le_mul_of_nonneg_left hexp_d (by positivity)
              _ = (|s|⁻¹ * |2 * β * frobInner W.1 (γ (t₀ + s)).1 -
                    2 * β * frobInner W.1 (γ t₀).1|) * Real.exp (2 * |β| * (m : ℝ)) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right harg (Real.exp_pos _).le
          exact (mul_le_mul hhW h1 (by positivity) (by positivity)).trans_eq
            (by simp only [Mdom, mul_assoc])
        · exact Eventually.of_forall fun W => by
            simpa [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp (hpw W)
      have hcd := hint_deriv.const_mul (Z β)⁻¹
      have hval_eq : frobInner (Dβ (γ t₀)) X =
          (Z β)⁻¹ * ∫ W, frobInner (ker (γ t₀) W) X ∂haarSO m := by
        have hint_ij : ∀ i j : Fin m, Integrable (fun W => ker (γ t₀) W i j * X i j) (haarSO m) :=
        fun i j =>
          (((continuous_apply j).comp ((continuous_apply i).comp
            (hker_c.comp (Continuous.prodMk_right (γ t₀))))).mul continuous_const)
            |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        calc
          frobInner (Dβ (γ t₀)) X
              = (Z β)⁻¹ * ∑ i : Fin m, ∑ j : Fin m,
                  ∫ W, ker (γ t₀) W i j * X i j ∂haarSO m := by
                simp only [frobInner, Dβ, mul_assoc, Finset.mul_sum, ← integral_mul_const]
          _ = (Z β)⁻¹ * ∫ W, frobInner (ker (γ t₀) W) X ∂haarSO m := by
                congr 1
                simp_rw [← integral_finsetSum _ fun j _ => hint_ij _ j]
                rw [← integral_finsetSum _ fun i _ =>
                  integrable_finsetSum _ fun j _ => hint_ij i j]
                rfl
      rwa [← hval_eq] at hcd
    -- Bound `frobNorm (Dβ V) ≤ L` from `L`-Lipschitzness of `hsm β` along Cayley curves!
    have hDβ_le : ∀ V, frobNorm (Dβ V) ≤ L := fun V => by
      by_cases h0 : frobNorm (Dβ V) = 0
      · rw [h0]; exact hL.le
      · have hpos : 0 < frobNorm (Dβ V) := lt_of_le_of_ne (frobNorm_nonneg _) (Ne.symm h0)
        let X : Matrix (Fin m) (Fin m) ℝ := (frobNorm (Dβ V))⁻¹ • Dβ V
        have hXsk : Xᵀ = -X := by simp [X, Matrix.transpose_smul, hDβ_sk V]
        have hXn : frobNorm X = 1 := by
          rw [frobNorm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
        obtain ⟨C, hC0, hCd⟩ := exists_cayley_curve hXsk
        let γ : ℝ → SOGroup m := fun s => C s * V
        have hγ0 : γ 0 = V := by simp [γ, hC0]
        have hγd : ∀ i j, HasDerivAt (fun s => (γ s).1 i j) ((X * (γ 0).1) i j) 0 :=
          fun i j => by
            have hs : HasDerivAt (fun s => ∑ k : Fin m, (C s).1 i k * V.1 k j)
                (∑ k : Fin m, X i k * V.1 k j) 0 := by
              simpa using HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) =>
                (hCd i k).mul_const (V.1 k j)
            rw [hγ0]; exact hs
        have hd := hDβ_deriv γ 0 X hXsk hγd
        have hpair : frobInner (Dβ (γ 0)) X = frobNorm (Dβ V) := by
          rw [hγ0, frobInner_smul_right, ← frobNormSq, ← sq_frobNorm, sq,
            inv_mul_cancel_left₀ hpos.ne']
        rw [hpair] at hd
        have hsl_tend : Tendsto (fun k : ℕ =>
            ((1 / ((k : ℝ) + 1))⁻¹ * (hsm β (γ (1 / ((k : ℝ) + 1))) - hsm β (γ 0))))
            atTop (𝓝 (frobNorm (Dβ V))) := by
          have ht := hasDerivAt_iff_tendsto_slope_zero.mp hd
          have hseq : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1))) atTop (𝓝[≠] 0) :=
            tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
              Eventually.of_forall fun k => ne_of_gt (by positivity)⟩
          simpa only [Function.comp_def, smul_eq_mul, zero_add] using ht.comp hseq
        -- Match the rewritten form cleanly.
        have hfn_tend' : Tendsto (fun k : ℕ =>
            L * Real.sqrt (∑ i : Fin m, ∑ j : Fin m,
              ((1 / ((k : ℝ) + 1))⁻¹ *
                ((C (1 / ((k : ℝ) + 1))).1 i j - (C 0).1 i j)) ^ 2))
            atTop (𝓝 L) := by
          have hseq : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1))) atTop (𝓝[≠] 0) :=
            tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
              Eventually.of_forall fun k => ne_of_gt (by positivity)⟩
          have hsum : Tendsto (fun k : ℕ => ∑ i : Fin m, ∑ j : Fin m,
              ((1 / ((k : ℝ) + 1))⁻¹ *
                ((C (1 / ((k : ℝ) + 1))).1 i j - (C 0).1 i j)) ^ 2)
              atTop (𝓝 (frobNormSq X)) := by
            rw [frobNormSq_eq_sum]
            refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
            have hij : Tendsto (fun k : ℕ =>
                (1 / ((k : ℝ) + 1))⁻¹ * ((C (1 / ((k : ℝ) + 1))).1 i j - (C 0).1 i j))
                atTop (𝓝 (X i j)) := by
              simpa only [Function.comp_def, smul_eq_mul, zero_add] using
                (hasDerivAt_iff_tendsto_slope_zero.mp (hCd i j)).comp hseq
            exact hij.pow 2
          have ht := ((Real.continuous_sqrt.tendsto _).comp hsum).const_mul L
          change Tendsto _ atTop (𝓝 (L * frobNorm X)) at ht
          rwa [hXn, mul_one] at ht
        have hle_k : ∀ k : ℕ,
            (1 / ((k : ℝ) + 1))⁻¹ * (hsm β (γ (1 / ((k : ℝ) + 1))) - hsm β (γ 0)) ≤
              L * Real.sqrt (∑ i : Fin m, ∑ j : Fin m,
                ((1 / ((k : ℝ) + 1))⁻¹ *
                  ((C (1 / ((k : ℝ) + 1))).1 i j - (C 0).1 i j)) ^ 2) := fun k => by
          let sk : ℝ := 1 / ((k : ℝ) + 1)
          have hsk : 0 < sk := by simp only [sk]; positivity
          have h1 := (le_abs_self _).trans (hhsm_lip β (γ sk) (γ 0))
          have hfr : frobNorm ((γ sk).1 - (γ 0).1) = frobNorm ((C sk).1 - (C 0).1) := by
            simp only [γ, soGroup_mul_val, ← sub_mul, frobNorm_mul_orth _ (soGroup_mul_transpose V)]
          rw [hfr] at h1
          have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hsk.le)
          refine h2.trans_eq ?_
          have hsqrt : sk⁻¹ * frobNorm ((C sk).1 - (C 0).1) =
              Real.sqrt (∑ i : Fin m, ∑ j : Fin m,
                (sk⁻¹ * ((C sk).1 i j - (C 0).1 i j)) ^ 2) := by
            rw [← Real.sqrt_sq (inv_nonneg.mpr hsk.le), frobNorm,
              ← Real.sqrt_mul (sq_nonneg _), frobNormSq_eq_sum, Finset.mul_sum]
            refine congr_arg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            have hd : ((C sk).1 - (C 0).1) i j = (C sk).1 i j - (C 0).1 i j := rfl
            rw [hd, mul_pow, Real.sq_sqrt (sq_nonneg _)]
          rw [← mul_assoc, mul_comm sk⁻¹ L, mul_assoc, hsqrt]
        exact le_of_tendsto_of_tendsto hsl_tend hfn_tend' (Eventually.of_forall hle_k)
    exact ⟨Dβ, ⟨hhsm_c, hDβ_c, hDβ_sk, hDβ_deriv⟩, hDβ_le⟩
  -- Uniform convergence `sup_V |hsm β V - h V| → 0` as `β → ∞`.
  have hhsm_unif : ∀ ε > (0 : ℝ), ∃ β > (0 : ℝ), ∀ V : SOGroup m, |hsm β V - h V| ≤ ε := by
    intro ε hε
    let δ : ℝ := ε / (2 * L)
    have hδ : 0 < δ := div_pos hε (mul_pos two_pos hL)
    let ball1 : Set (SOGroup m) := {U : SOGroup m | frobNorm (U.1 - 1) < δ / 2}
    have hopen : IsOpen ball1 := by
      have hc : Continuous (fun U : SOGroup m => frobNorm (U.1 - 1)) :=
        Real.continuous_sqrt.comp (continuous_frobInner
          (continuous_subtype_val.sub continuous_const)
          (continuous_subtype_val.sub continuous_const))
      exact isOpen_lt hc continuous_const
    have h1mem : (1 : SOGroup m) ∈ ball1 := by
      change frobNorm ((1 : Matrix (Fin m) (Fin m) ℝ) - 1) < δ / 2
      simp [frobNorm, frobNormSq_eq_sum, half_pos hδ]
    have hp_pos : 0 < ((haarSO m) ball1).toReal :=
      ENNReal.toReal_pos (hopen.measure_ne_zero (haarSO m) ⟨1, h1mem⟩) (measure_ne_top _ _)
    let p : ℝ := ((haarSO m) ball1).toReal
    -- Choose `β > 0` large enough that `(L * 2√m / p) * exp(-3 β δ² / 4) ≤ ε / 2`.
    let Ctail : ℝ := (2 * L * Real.sqrt (m : ℝ) + 1) / p
    have hCtail : 0 < Ctail := by positivity
    let β : ℝ := (4 / (3 * δ ^ 2)) * (|Real.log (2 * Ctail / ε)| + 1)
    have hβ : 0 < β := by positivity
    have htail_small : Ctail * Real.exp (-(3 * β * δ ^ 2 / 4)) ≤ ε / 2 := by
      have hexp_arg : -(3 * β * δ ^ 2 / 4) ≤ -Real.log (2 * Ctail / ε) := by
        have h1 : 3 * β * δ ^ 2 / 4 = |Real.log (2 * Ctail / ε)| + 1 := by
          simp only [β]; have : δ ^ 2 ≠ 0 := (sq_pos_of_pos hδ).ne'; field_simp
        rw [h1]; linarith [le_abs_self (Real.log (2 * Ctail / ε))]
      calc
        Ctail * Real.exp (-(3 * β * δ ^ 2 / 4))
            ≤ Ctail * Real.exp (-Real.log (2 * Ctail / ε)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hCtail.le
        _ = Ctail * (2 * Ctail / ε)⁻¹ := by
              rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = ε / 2 := by field_simp
    refine ⟨β, hβ, fun V => ?_⟩
    have hZ_lb : p * Real.exp (β * (2 * (m : ℝ) - δ ^ 2 / 4)) ≤ Z β := by
      have hce : Continuous (fun U : SOGroup m => Real.exp (2 * β * frobInner U.1 1)) :=
        Real.continuous_exp.comp (continuous_const.mul
          (continuous_frobInner continuous_subtype_val continuous_const))
      have hpw : ∀ U : SOGroup m,
          ball1.indicator (fun _ => Real.exp (β * (2 * (m : ℝ) - δ ^ 2 / 4))) U ≤
            Real.exp (2 * β * frobInner U.1 1) := fun U => by
        by_cases hU : U ∈ ball1
        · rw [Set.indicator_of_mem hU]
          apply Real.exp_le_exp.mpr
          have hsq : frobNormSq (U.1 - 1) = 2 * (m : ℝ) - 2 * frobInner U.1 1 := by
            have hex : frobNormSq (U.1 - 1) =
                frobInner U.1 U.1 - 2 * frobInner U.1 1 +
                  frobInner (1 : Matrix (Fin m) (Fin m) ℝ) 1 := by
              unfold frobNormSq
              rw [frobInner_sub_left, frobInner_comm U.1, frobInner_sub_left,
                frobInner_comm (1 : Matrix (Fin m) (Fin m) ℝ) (U.1 - 1), frobInner_sub_left,
                frobInner_comm (1 : Matrix (Fin m) (Fin m) ℝ) U.1]
              ring
            have hU1 : frobInner U.1 U.1 = (m : ℝ) := by
              rw [frobInner_eq_trace, U.2.1, Matrix.trace_one, Fintype.card_fin]
            have h11 : frobInner (1 : Matrix (Fin m) (Fin m) ℝ) 1 = (m : ℝ) := by
              rw [frobInner_eq_trace, Matrix.transpose_one, one_mul, Matrix.trace_one,
                Fintype.card_fin]
            linarith
          have hlt : frobNormSq (U.1 - 1) ≤ δ ^ 2 / 4 := by
            have h1 : frobNorm (U.1 - 1) < δ / 2 := hU
            have h2 := pow_le_pow_left₀ (frobNorm_nonneg _) h1.le 2
            rw [sq_frobNorm] at h2; linarith
          nlinarith
        · rw [Set.indicator_of_notMem hU]; exact (Real.exp_pos _).le
      have hle := integral_mono_ae
        ((integrable_const (μ := haarSO m) _).indicator hopen.measurableSet)
        (hce.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (Eventually.of_forall hpw)
      rw [integral_indicator_const _ hopen.measurableSet] at hle
      simpa [p, smul_eq_mul, Measure.real] using hle
    have hdiff : hsm β V - h V = (Z β)⁻¹ *
        ∫ U : SOGroup m, (h (U * V) - h V) * Real.exp (2 * β * frobInner U.1 1) ∂haarSO m := by
      rw [hhsm_shift β V]
      have h1 : h V = (Z β)⁻¹ *
          ∫ U : SOGroup m, h V * Real.exp (2 * β * frobInner U.1 1) ∂haarSO m := by
        rw [integral_const_mul]; change h V = (Z β)⁻¹ * (h V * Z β)
        rw [mul_comm (h V), inv_mul_cancel_left₀ (hZ_pos β).ne']
      have hrw : (Z β)⁻¹ * (∫ U, h (U * V) * Real.exp (2 * β * frobInner U.1 1) ∂haarSO m) - h V =
          (Z β)⁻¹ * ((∫ U, h (U * V) * Real.exp (2 * β * frobInner U.1 1) ∂haarSO m) -
            ∫ U, h V * Real.exp (2 * β * frobInner U.1 1) ∂haarSO m) := by
        conv_lhs => rhs; rw [h1]
        rw [← mul_sub]
      rw [hrw]
      congr 1
      have hce : Continuous (fun U : SOGroup m => Real.exp (2 * β * frobInner U.1 1)) :=
        Real.continuous_exp.comp (continuous_const.mul
          (continuous_frobInner continuous_subtype_val continuous_const))
      have hi1 : Integrable
          (fun U => h (U * V) * Real.exp (2 * β * frobInner U.1 1)) (haarSO m) :=
        ((hh_cont.comp (continuous_id.mul continuous_const)).mul hce)
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable
          (fun U => h V * Real.exp (2 * β * frobInner U.1 1)) (haarSO m) :=
        (hce.const_mul (h V)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [← integral_sub hi1 hi2]
      exact integral_congr_ae (Eventually.of_forall fun U => by ring)
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr (hZ_pos β))]
    have hpw : ∀ U : SOGroup m,
        ‖(h (U * V) - h V) * Real.exp (2 * β * frobInner U.1 1)‖ ≤
          (ε / 2) * Real.exp (2 * β * frobInner U.1 1) +
            (2 * L * Real.sqrt (m : ℝ) + 1) * Real.exp (β * (2 * (m : ℝ) - δ ^ 2)) := fun U => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hl : |h (U * V) - h V| ≤ L * frobNorm (U.1 - 1) := by
        have h1 := hhlip (U * V) V
        have h2 : frobNorm ((U * V).1 - V.1) = frobNorm (U.1 - 1) := by
          have : (U * V).1 - V.1 = (U.1 - 1) * V.1 := by change U.1 * V.1 - V.1 = _; simp [sub_mul]
          rw [this, frobNorm_mul_orth _ (soGroup_mul_transpose V)]
        rwa [h2] at h1
      by_cases hclose : frobNorm (U.1 - 1) ≤ δ
      · have hle1 : L * frobNorm (U.1 - 1) ≤ ε / 2 := by
          calc
            L * frobNorm (U.1 - 1) ≤ L * δ := mul_le_mul_of_nonneg_left hclose hL.le
            _ = ε / 2 := by simp only [δ]; field_simp
        have h1 := mul_le_mul_of_nonneg_right (hl.trans hle1)
          (Real.exp_pos (2 * β * frobInner U.1 1)).le
        linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * L * Real.sqrt (m : ℝ) + 1)
          (Real.exp_pos (β * (2 * (m : ℝ) - δ ^ 2))).le]
      · have hfar : δ < frobNorm (U.1 - 1) := lt_of_not_ge hclose
        have hdiam : frobNorm (U.1 - 1) ≤ 2 * Real.sqrt (m : ℝ) := by
          have hU1 : frobNorm U.1 = Real.sqrt (m : ℝ) := by
            simp [frobNorm, frobNormSq_eq_trace, U.2.1, Matrix.trace_one]
          have h11 : frobNorm (1 : Matrix (Fin m) (Fin m) ℝ) = Real.sqrt (m : ℝ) := by
            simp [frobNorm, frobNormSq_eq_trace, Matrix.trace_one]
          have ht := frobNorm_add_le U.1 (-1)
          rw [← sub_eq_add_neg, frobNorm_neg, hU1, h11] at ht
          linarith
        have hsq : 2 * frobInner U.1 1 ≤ 2 * (m : ℝ) - δ ^ 2 := by
          have hid : frobNormSq (U.1 - 1) = 2 * (m : ℝ) - 2 * frobInner U.1 1 := by
            have hex : frobNormSq (U.1 - 1) =
                frobInner U.1 U.1 - 2 * frobInner U.1 1 +
                  frobInner (1 : Matrix (Fin m) (Fin m) ℝ) 1 := by
              unfold frobNormSq
              rw [frobInner_sub_left, frobInner_comm U.1, frobInner_sub_left,
                frobInner_comm (1 : Matrix (Fin m) (Fin m) ℝ) (U.1 - 1), frobInner_sub_left,
                frobInner_comm (1 : Matrix (Fin m) (Fin m) ℝ) U.1]
              ring
            have hU1 : frobInner U.1 U.1 = (m : ℝ) := by
              rw [frobInner_eq_trace, U.2.1, Matrix.trace_one, Fintype.card_fin]
            have h11 : frobInner (1 : Matrix (Fin m) (Fin m) ℝ) 1 = (m : ℝ) := by
              rw [frobInner_eq_trace, Matrix.transpose_one, one_mul, Matrix.trace_one,
                Fintype.card_fin]
            linarith
          have hgt : δ ^ 2 ≤ frobNormSq (U.1 - 1) := by
            have := pow_le_pow_left₀ hδ.le hfar.le 2
            rwa [sq_frobNorm] at this
          linarith
        have h1 : |h (U * V) - h V| * Real.exp (2 * β * frobInner U.1 1) ≤
            (2 * L * Real.sqrt (m : ℝ) + 1) * Real.exp (β * (2 * (m : ℝ) - δ ^ 2)) := by
          refine mul_le_mul ?_ (Real.exp_le_exp.mpr (by nlinarith))
            (Real.exp_pos _).le (by positivity)
          linarith [hl.trans (mul_le_mul_of_nonneg_left hdiam hL.le)]
        linarith [mul_nonneg (half_pos hε).le (Real.exp_pos (2 * β * frobInner U.1 1)).le]
    have hce : Continuous (fun U : SOGroup m => Real.exp (2 * β * frobInner U.1 1)) :=
        Real.continuous_exp.comp (continuous_const.mul
          (continuous_frobInner continuous_subtype_val continuous_const))
    have hintL : Integrable
        (fun U => ‖(h (U * V) - h V) * Real.exp (2 * β * frobInner U.1 1)‖) (haarSO m) :=
      (((hh_cont.comp (continuous_id.mul continuous_const)).sub continuous_const).mul
        hce).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hintE : Integrable (fun U => Real.exp (2 * β * frobInner U.1 1)) (haarSO m) :=
      hce.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let Cfar : ℝ :=
      (2 * L * Real.sqrt (m : ℝ) + 1) * Real.exp (β * (2 * (m : ℝ) - δ ^ 2))
    have hintR : Integrable
        (fun U : SOGroup m => (ε / 2) * Real.exp (2 * β * frobInner U.1 1) + Cfar)
        (haarSO m) :=
      Integrable.add (hintE.const_mul (ε / 2)) (integrable_const Cfar)
    have h1 := (norm_integral_le_integral_norm (μ := haarSO m) _).trans
      (integral_mono_ae hintL hintR (Eventually.of_forall hpw))
    have hintEq :
        (∫ U : SOGroup m, (ε / 2) * Real.exp (2 * β * frobInner U.1 1) + Cfar ∂haarSO m) =
          (ε / 2) * (∫ U : SOGroup m, Real.exp (2 * β * frobInner U.1 1) ∂haarSO m) +
            ∫ _U : SOGroup m, Cfar ∂haarSO m := by
      rw [integral_add (hintE.const_mul (ε / 2)) (integrable_const Cfar),
        integral_const_mul]
    rw [Real.norm_eq_abs, hintEq] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (hZ_pos β).le)
    change (Z β)⁻¹ * |∫ U, _ ∂haarSO m| ≤
      (Z β)⁻¹ * (ε / 2 * Z β + (2 * L * Real.sqrt (m : ℝ) + 1) *
        Real.exp (β * (2 * (m : ℝ) - δ ^ 2))) at h2
    have hrat : (Z β)⁻¹ * ((2 * L * Real.sqrt (m : ℝ) + 1) *
        Real.exp (β * (2 * (m : ℝ) - δ ^ 2))) ≤ ε / 2 := by
      have hinv : (Z β)⁻¹ ≤ (p * Real.exp (β * (2 * (m : ℝ) - δ ^ 2 / 4)))⁻¹ :=
        inv_anti₀ (by positivity) hZ_lb
      refine (mul_le_mul_of_nonneg_right hinv (by positivity)).trans ?_
      have heq : (p * Real.exp (β * (2 * (m : ℝ) - δ ^ 2 / 4)))⁻¹ *
          ((2 * L * Real.sqrt (m : ℝ) + 1) * Real.exp (β * (2 * (m : ℝ) - δ ^ 2))) =
          Ctail * Real.exp (-(3 * β * δ ^ 2 / 4)) := by
        rw [mul_inv, ← Real.exp_neg]
        simp only [Ctail, div_eq_mul_inv]
        have he : Real.exp (-(β * (2 * (m : ℝ) - δ ^ 2 / 4))) *
            Real.exp (β * (2 * (m : ℝ) - δ ^ 2)) = Real.exp (-(3 * β * δ ^ 2 / 4)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc
          p⁻¹ * Real.exp (-(β * (2 * (m : ℝ) - δ ^ 2 / 4))) *
              ((2 * L * Real.sqrt (m : ℝ) + 1) * Real.exp (β * (2 * (m : ℝ) - δ ^ 2)))
              = (2 * L * Real.sqrt (m : ℝ) + 1) * p⁻¹ *
                (Real.exp (-(β * (2 * (m : ℝ) - δ ^ 2 / 4))) *
                  Real.exp (β * (2 * (m : ℝ) - δ ^ 2))) := by ring
          _ = Ctail * Real.exp (-(3 * β * δ ^ 2 / 4)) := by rw [he]; rfl
      rw [heq]; exact htail_small
    have hsimpl : (Z β)⁻¹ * (ε / 2 * Z β + (2 * L * Real.sqrt (m : ℝ) + 1) *
        Real.exp (β * (2 * (m : ℝ) - δ ^ 2))) =
        ε / 2 + (Z β)⁻¹ * ((2 * L * Real.sqrt (m : ℝ) + 1) *
          Real.exp (β * (2 * (m : ℝ) - δ ^ 2))) := by
      rw [mul_add, mul_comm (ε / 2), inv_mul_cancel_left₀ (hZ_pos β).ne']
    linarith
  -- Pass `mgf_le_of_hasSOGrad` from `hsm β - ∫ hsm β` to `h - ∫ h` by letting `ε → 0⁺`.
  let h₀ : SOGroup m → ℝ := fun V => h V - ∫ U, h U ∂haarSO m
  have hmgf_h : ∀ lam : ℝ, 0 ≤ lam →
      ∫ V : SOGroup m, Real.exp (lam * h₀ V) ∂haarSO m ≤
        Real.exp ((2 * L ^ 2 / ((m : ℝ) - 2)) * lam ^ 2) := fun lam hlam => by
    have hfor_eps : ∀ ε > (0 : ℝ),
        ∫ V : SOGroup m, Real.exp (lam * h₀ V) ∂haarSO m ≤
          Real.exp (2 * lam * ε) * Real.exp ((2 * L ^ 2 / ((m : ℝ) - 2)) * lam ^ 2) := by
      intro ε hε
      obtain ⟨β, _, hclose⟩ := hhsm_unif ε hε
      obtain ⟨Dβ, hβg, hDβ⟩ := hhsm_grad β
      let gβ : SOGroup m → ℝ := fun V => hsm β V - ∫ U, hsm β U ∂haarSO m
      have hgβ : HasSOGrad gβ Dβ := hasSOGrad_sub_const hβg _
      have hgβ_mean : ∫ V, gβ V ∂haarSO m = 0 := by
        rw [integral_sub
          (hβg.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (integrable_const _)]
        simp
      have hmean_close : |(∫ U, hsm β U ∂haarSO m) - (∫ U, h U ∂haarSO m)| ≤ ε := by
        rw [← integral_sub
          (hβg.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (hh_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
        have h1 := norm_integral_le_integral_norm (μ := haarSO m) (fun U => hsm β U - h U)
        rw [Real.norm_eq_abs] at h1
        exact h1.trans ((integral_mono_ae
          ((hβg.1.sub hh_cont).norm.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (integrable_const ε)
          (Eventually.of_forall fun U => by
            dsimp only; rw [Real.norm_eq_abs]; exact hclose U)).trans_eq
          (by simp))
      have hpw : ∀ V : SOGroup m,
          Real.exp (lam * h₀ V) ≤ Real.exp (2 * lam * ε) * Real.exp (lam * gβ V) := fun V => by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have hd : h₀ V - gβ V ≤ 2 * ε := by
          have h1 : h V - hsm β V ≤ ε := by
            have hcV := hclose V; rw [abs_sub_comm] at hcV; exact (le_abs_self _).trans hcV
          have h2 : (∫ U, hsm β U ∂haarSO m) - (∫ U, h U ∂haarSO m) ≤ ε :=
            (le_abs_self _).trans hmean_close
          simp only [h₀, gβ]; linarith
        nlinarith [mul_le_mul_of_nonneg_left hd hlam, mul_assoc lam 2 ε]
      have hle := integral_mono_ae (μ := haarSO m)
        ((Real.continuous_exp.comp (continuous_const.mul
          (hh_cont.sub continuous_const))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (((Real.continuous_exp.comp (continuous_const.mul hgβ.1)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).const_mul (Real.exp (2 * lam * ε)))
        (Eventually.of_forall hpw)
      rw [integral_const_mul] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left
        (mgf_le_of_hasSOGrad hm hgβ hgβ_mean hL hDβ lam hlam) (Real.exp_pos _).le)
    have htend : Tendsto (fun k : ℕ =>
        Real.exp (2 * lam * (1 / ((k : ℝ) + 1))) *
          Real.exp ((2 * L ^ 2 / ((m : ℝ) - 2)) * lam ^ 2))
        atTop (𝓝 (Real.exp ((2 * L ^ 2 / ((m : ℝ) - 2)) * lam ^ 2))) := by
      have h1 := ((Real.continuous_exp.tendsto (2 * lam * 0)).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * lam))).mul_const
        (Real.exp ((2 * L ^ 2 / ((m : ℝ) - 2)) * lam ^ 2))
      simpa using h1
    exact ge_of_tendsto htend (Eventually.of_forall fun k =>
      hfor_eps (1 / ((k : ℝ) + 1)) (by positivity))
  -- Chernoff-Markov optimization at `lam = (m - 2) t / (4 L²)`.
  have hm' : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let lam : ℝ := ((m : ℝ) - 2) * t / (4 * L ^ 2)
  have hlam : 0 ≤ lam := div_nonneg (mul_nonneg (by linarith) ht) (by positivity)
  let E : Set (SOGroup m) := {V : SOGroup m | f V ≤ (∫ U, f U ∂haarSO m) - t}
  have hE_meas : MeasurableSet E := (isClosed_le hf_cont continuous_const).measurableSet
  have hmarkov : Real.exp (lam * t) * ((haarSO m) E).toReal ≤
      ∫ V : SOGroup m, Real.exp (lam * h₀ V) ∂haarSO m := by
    have hpw : ∀ V : SOGroup m,
        E.indicator (fun _ => Real.exp (lam * t)) V ≤ Real.exp (lam * h₀ V) := fun V => by
      by_cases hV : V ∈ E
      · rw [Set.indicator_of_mem hV]
        apply Real.exp_le_exp.mpr
        have ht_le : t ≤ h₀ V := by
          have hfV : f V ≤ (∫ U, f U ∂haarSO m) - t := hV
          have hint_h : ∫ U, h U ∂haarSO m = -∫ U, f U ∂haarSO m := integral_neg f
          simp only [h₀, h, hint_h]; linarith
        exact mul_le_mul_of_nonneg_left ht_le hlam
      · rw [Set.indicator_of_notMem hV]; exact (Real.exp_pos _).le
    have hle := integral_mono_ae
      ((integrable_const (μ := haarSO m) _).indicator hE_meas)
      ((Real.continuous_exp.comp (continuous_const.mul
        (hh_cont.sub continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall hpw)
    rw [integral_indicator_const _ hE_meas, Measure.real, smul_eq_mul, mul_comm] at hle
    exact hle
  have hcomb := hmarkov.trans (hmgf_h lam hlam)
  have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos (-(lam * t))).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
    ← Real.exp_add] at hmul
  have heq_exp : -(lam * t) + 2 * L ^ 2 / ((m : ℝ) - 2) * lam ^ 2 =
      -(((m : ℝ) - 2) * t ^ 2 / (8 * L ^ 2)) := by
    have hLne : L ^ 2 ≠ 0 := (sq_pos_of_pos hL).ne'
    have hm2 : (m : ℝ) - 2 ≠ 0 := by linarith
    simp only [lam]; field_simp; ring
  rw [heq_exp] at hmul
  simpa only [Measure.real] using hmul

/-! ### Maurey empirical Frobenius net and probabilistic existence on `SO(2n)` -/

/-- Maurey's empirical `ℓ²`-net for the columnwise `ℓ¹`-ball of radius `δ ≥ 0` in `M_m(ℝ)`: for
every `k ≥ 1`, there is a finite set `net ⊆ M_m(ℝ)` of cardinality at most `(2m + 1)^{m k}` such
that every `J ∈ M_m(ℝ)` with `max_j ∑_i |J i j| ≤ δ` satisfies `frobNormSq (J - J₀) ≤ m δ² / k`
for some `J₀ ∈ net`. -/
private lemma exists_maurey_frob_net (m k : ℕ) (hk : 1 ≤ k) (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ net : Finset (Matrix (Fin m) (Fin m) ℝ),
      net.card ≤ (2 * m + 1) ^ (m * k) ∧
      ∀ J : Matrix (Fin m) (Fin m) ℝ,
        (∀ j : Fin m, ∑ i : Fin m, |J i j| ≤ δ) →
        ∃ J₀ ∈ net, frobNormSq (J - J₀) ≤ (m : ℝ) * δ ^ 2 / (k : ℝ) := by
  classical
  -- Single-column empirical approximation from the `2m + 1` vertices `{0} ∪ {±δ e_i}`.
  let Atom : Type := Option (Bool × Fin m)
  have hcardAtom : Fintype.card Atom = 2 * m + 1 := by
    simp [Atom, Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  let atomVec : Atom → Fin m → ℝ
    | none => 0
    | some (true, i) => Pi.single i δ
    | some (false, i) => Pi.single i (-δ)
  have hatom_sq : ∀ a : Atom, ∑ i : Fin m, (atomVec a i) ^ 2 ≤ δ ^ 2 := by
    rintro (_ | ⟨_ | _, i⟩)
    · simpa [atomVec] using sq_nonneg δ
    · rw [Finset.sum_eq_single i]
      · simp [atomVec]
      · intro r _ hri; simp [atomVec, hri]
      · intro hc; exact (hc (Finset.mem_univ i)).elim
    · rw [Finset.sum_eq_single i]
      · simp [atomVec]
      · intro r _ hri; simp [atomVec, hri]
      · intro hc; exact (hc (Finset.mem_univ i)).elim
  let colAvg : (Fin k → Atom) → Fin m → ℝ := fun ω i =>
    ((k : ℝ)⁻¹) * ∑ t : Fin k, atomVec (ω t) i
  have hcol_approx : ∀ v : Fin m → ℝ, ∑ i : Fin m, |v i| ≤ δ →
      ∃ ω : Fin k → Atom, ∑ i : Fin m, (v i - colAvg ω i) ^ 2 ≤ δ ^ 2 / (k : ℝ) := by
    intro v hv
    by_cases hδ0 : δ = 0
    · subst hδ0
      have hv0 : ∀ i : Fin m, v i = 0 := fun i => by
        have hle : |v i| ≤ 0 :=
          (Finset.single_le_sum (fun r _ => abs_nonneg (v r)) (Finset.mem_univ i)).trans hv
        exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
      refine ⟨fun _ => none, ?_⟩
      simp [hv0, colAvg, atomVec]
    · have hδpos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
      let p : Atom → ℝ
        | none => 1 - (∑ i : Fin m, |v i|) / δ
        | some (true, i) => max (v i) 0 / δ
        | some (false, i) => max (-v i) 0 / δ
      have hp_nn : ∀ a : Atom, 0 ≤ p a := by
        rintro (_ | ⟨_ | _, i⟩)
        · simp only [p, sub_nonneg]; exact (div_le_one hδpos).mpr hv
        · simp only [p]; exact div_nonneg (le_max_right _ _) hδ
        · simp only [p]; exact div_nonneg (le_max_right _ _) hδ
      have hmax_add : ∀ x : ℝ, max x 0 + max (-x) 0 = |x| := fun x => by
        rcases le_total 0 x with hx | hx
        · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), abs_of_nonneg hx]
        · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), abs_of_nonpos hx]
      have hmax_sub : ∀ x : ℝ, max x 0 - max (-x) 0 = x := fun x => by
        rcases le_total 0 x with hx | hx
        · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
        · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
      have hp_sum : ∑ a : Atom, p a = 1 := by
        simp only [Atom, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, p]
        rw [← Finset.sum_add_distrib]
        have hpair : ∑ i : Fin m, (max (v i) 0 / δ + max (-v i) 0 / δ) =
            (∑ i : Fin m, |v i|) / δ := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by rw [← add_div, hmax_add]
        rw [hpair]
        ring
      have hp_mean : ∀ i : Fin m, ∑ a : Atom, p a * atomVec a i = v i := fun i => by
        simp only [Atom, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, p, atomVec,
          Pi.zero_apply, mul_zero, zero_add]
        rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
        · simp only [Pi.single_eq_same, div_mul_cancel₀ _ hδpos.ne', mul_neg]
          linarith [hmax_sub (v i)]
        · intro r _ hri; simp [Pi.single_eq_of_ne (Ne.symm hri)]
        · intro hc; exact (hc (Finset.mem_univ i)).elim
      -- Product probability weights `P ω = ∏ t, p (ω t)` over `Fin k → Atom`.
      let P : (Fin k → Atom) → ℝ := fun ω => ∏ t : Fin k, p (ω t)
      have hP_nn : ∀ ω, 0 ≤ P ω := fun ω => Finset.prod_nonneg fun t _ => hp_nn (ω t)
      have hP_sum : ∑ ω : Fin k → Atom, P ω = 1 := by
        simpa [P, hp_sum] using (Fintype.sum_pow p k).symm
      have hmarg1 : ∀ (t : Fin k) (f : Atom → ℝ),
          ∑ ω : Fin k → Atom, P ω * f (ω t) = ∑ a : Atom, p a * f a := fun t f => by
        have h1 : ∀ ω : Fin k → Atom,
            P ω * f (ω t) = ∏ s : Fin k, (if s = t then p (ω s) * f (ω s) else p (ω s)) :=
          fun ω => by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t), if_pos rfl]
            have hrest : ∏ s ∈ Finset.univ.erase t,
                (if s = t then p (ω s) * f (ω s) else p (ω s)) =
                ∏ s ∈ Finset.univ.erase t, p (ω s) :=
              Finset.prod_congr rfl fun s hs => if_neg (Finset.ne_of_mem_erase hs)
            rw [hrest, mul_right_comm,
              Finset.mul_prod_erase Finset.univ (fun s => p (ω s)) (Finset.mem_univ t)]
        simp_rw [h1]
        exact (Fintype.prod_sum (fun s a => if s = t then p a * f a else p a)).symm.trans (by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t)]
          have hr : ∏ s ∈ Finset.univ.erase t,
              (∑ a : Atom, if s = t then p a * f a else p a) = 1 :=
            Finset.prod_eq_one fun s hs => by simp [Finset.ne_of_mem_erase hs, hp_sum]
          rw [hr, mul_one]; simp)
      have hmarg2 : ∀ (t₁ t₂ : Fin k), t₁ ≠ t₂ → ∀ (f₁ f₂ : Atom → ℝ),
          ∑ ω : Fin k → Atom, P ω * (f₁ (ω t₁) * f₂ (ω t₂)) =
            (∑ a : Atom, p a * f₁ a) * (∑ a : Atom, p a * f₂ a) :=
        fun t₁ t₂ hne f₁ f₂ => by
          let g : Fin k → Atom → ℝ := fun s a =>
            if s = t₁ then p a * f₁ a else if s = t₂ then p a * f₂ a else p a
          have h1 : ∀ ω : Fin k → Atom,
              P ω * (f₁ (ω t₁) * f₂ (ω t₂)) = ∏ s : Fin k, g s (ω s) := fun ω => by
            have ht2 : t₂ ∈ Finset.univ.erase t₁ :=
              Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ t₂⟩
            rw [← Finset.mul_prod_erase _ (fun s => g s (ω s)) (Finset.mem_univ t₁),
              ← Finset.mul_prod_erase _ (fun s => g s (ω s)) ht2]
            have hr : ∏ s ∈ (Finset.univ.erase t₁).erase t₂, g s (ω s) =
                ∏ s ∈ (Finset.univ.erase t₁).erase t₂, p (ω s) :=
              Finset.prod_congr rfl fun s hs => by
                have hs2 : s ≠ t₂ := (Finset.mem_erase.mp hs).1
                have hs1 : s ≠ t₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
                simp [g, hs1, hs2]
            simp only [g, ↓reduceIte, if_neg hne.symm, hr]
            have hPsplit : P ω = p (ω t₁) * (p (ω t₂) *
                ∏ s ∈ (Finset.univ.erase t₁).erase t₂, p (ω s)) := by
              simp only [P]
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₁),
                ← Finset.mul_prod_erase _ _ ht2]
            rw [hPsplit]; ring
          simp_rw [h1, ← Fintype.prod_sum]
          have ht2 : t₂ ∈ Finset.univ.erase t₁ :=
            Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ t₂⟩
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₁),
            ← Finset.mul_prod_erase _ _ ht2]
          have hr : ∏ s ∈ (Finset.univ.erase t₁).erase t₂, ∑ a : Atom, g s a = 1 :=
            Finset.prod_eq_one fun s hs => by
              have hs2 : s ≠ t₂ := (Finset.mem_erase.mp hs).1
              have hs1 : s ≠ t₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
              simp [g, hs1, hs2, hp_sum]
          rw [hr, mul_one]; simp [g, hne.symm]
      have hvar_i : ∀ i : Fin m,
          ∑ ω : Fin k → Atom, P ω * (v i - colAvg ω i) ^ 2 =
            ((k : ℝ)⁻¹) * ((∑ a : Atom, p a * (atomVec a i) ^ 2) - (v i) ^ 2) := fun i => by
        let d : Atom → ℝ := fun a => atomVec a i - v i
        have hd_mean : ∑ a : Atom, p a * d a = 0 := by
          simp only [d, mul_sub, Finset.sum_sub_distrib, hp_mean i, ← Finset.sum_mul,
            hp_sum, one_mul, sub_self]
        have hd_sq : ∑ a : Atom, p a * (d a) ^ 2 =
            (∑ a : Atom, p a * (atomVec a i) ^ 2) - (v i) ^ 2 := by
          have hexp : ∀ a, p a * (d a) ^ 2 =
              p a * (atomVec a i) ^ 2 - (2 * v i) * (p a * atomVec a i) + p a * (v i) ^ 2 :=
            fun a => by simp only [d]; ring
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul, hp_mean i, hp_sum]
          ring
        have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
        have hrew : ∀ ω : Fin k → Atom,
            (v i - colAvg ω i) ^ 2 =
              ((k : ℝ)⁻¹) ^ 2 * ∑ t₁ : Fin k, ∑ t₂ : Fin k, d (ω t₁) * d (ω t₂) := fun ω => by
          have h1 : colAvg ω i - v i = ((k : ℝ)⁻¹) * ∑ t : Fin k, d (ω t) := by
            simp only [colAvg, d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
              nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hk_ne]
          have h2 : (v i - colAvg ω i) ^ 2 = (colAvg ω i - v i) ^ 2 := by ring
          rw [h2, h1, mul_pow]
          congr 1
          simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
        have hpull : ∑ ω : Fin k → Atom, P ω * (v i - colAvg ω i) ^ 2 =
            ((k : ℝ)⁻¹) ^ 2 * ∑ t₁ : Fin k, ∑ ω : Fin k → Atom,
              ∑ t₂ : Fin k, P ω * (d (ω t₁) * d (ω t₂)) := by
          simp_rw [hrew, ← mul_assoc, mul_comm (P _) (((k : ℝ)⁻¹) ^ 2), mul_assoc]
          rw [← Finset.mul_sum]
          congr 1
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
        rw [hpull]
        have hdouble : ∑ t₁ : Fin k, ∑ ω : Fin k → Atom,
            ∑ t₂ : Fin k, P ω * (d (ω t₁) * d (ω t₂)) =
            (k : ℝ) * ∑ a : Atom, p a * (d a) ^ 2 := by
          have hinner : ∀ t₁ : Fin k,
              ∑ ω : Fin k → Atom, ∑ t₂ : Fin k, P ω * (d (ω t₁) * d (ω t₂)) =
                ∑ a : Atom, p a * (d a) ^ 2 := fun t₁ => by
            rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ t₁)]
            have hdiag : ∑ ω : Fin k → Atom, P ω * (d (ω t₁) * d (ω t₁)) =
                ∑ a : Atom, p a * (d a) ^ 2 := by
              simpa only [← sq] using hmarg1 t₁ (fun a => (d a) ^ 2)
            have hoff : ∑ t₂ ∈ Finset.univ.erase t₁,
                ∑ ω : Fin k → Atom, P ω * (d (ω t₁) * d (ω t₂)) = 0 :=
              Finset.sum_eq_zero fun t₂ ht₂ => by
                rw [hmarg2 t₁ t₂ (Finset.ne_of_mem_erase ht₂).symm d d, hd_mean, zero_mul]
            rw [hdiag, hoff, add_zero]
          simp_rw [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        rw [hdouble, hd_sq]
        field_simp
      have hexpect : ∑ ω : Fin k → Atom, P ω * (∑ i : Fin m, (v i - colAvg ω i) ^ 2) ≤
          δ ^ 2 / (k : ℝ) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        simp_rw [hvar_i, ← Finset.mul_sum]
        rw [div_eq_inv_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : ∑ i : Fin m, ((∑ a : Atom, p a * (atomVec a i) ^ 2) - (v i) ^ 2) ≤
            ∑ a : Atom, p a * (∑ i : Fin m, (atomVec a i) ^ 2) := by
          rw [Finset.sum_sub_distrib, Finset.sum_comm]
          simp_rw [← Finset.mul_sum]
          linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (v i)]
        refine h1.trans ?_
        calc
          ∑ a : Atom, p a * (∑ i : Fin m, (atomVec a i) ^ 2)
              ≤ ∑ a : Atom, p a * δ ^ 2 :=
                Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hatom_sq a) (hp_nn a)
          _ = δ ^ 2 := by rw [← Finset.sum_mul, hp_sum, one_mul]
      by_contra hno
      have hgt : ∀ ω : Fin k → Atom,
          P ω * (δ ^ 2 / (k : ℝ)) ≤ P ω * (∑ i : Fin m, (v i - colAvg ω i) ^ 2) ∧
            (0 < P ω → P ω * (δ ^ 2 / (k : ℝ)) <
              P ω * (∑ i : Fin m, (v i - colAvg ω i) ^ 2)) := fun ω => by
        have hlt : δ ^ 2 / (k : ℝ) < ∑ i : Fin m, (v i - colAvg ω i) ^ 2 :=
          lt_of_not_ge fun hle => hno ⟨ω, hle⟩
        exact ⟨mul_le_mul_of_nonneg_left hlt.le (hP_nn ω),
          fun hpos => mul_lt_mul_of_pos_left hlt hpos⟩
      obtain ⟨ω₀, _, hω₀⟩ : ∃ ω₀ ∈ (Finset.univ : Finset (Fin k → Atom)), 0 < P ω₀ := by
        by_contra hall
        have h0 : ∑ ω : Fin k → Atom, P ω = 0 :=
          Finset.sum_eq_zero fun ω _ =>
            le_antisymm (le_of_not_gt fun hp => hall ⟨ω, Finset.mem_univ ω, hp⟩) (hP_nn ω)
        linarith
      have hstrict : ∑ ω : Fin k → Atom, P ω * (δ ^ 2 / (k : ℝ)) <
          ∑ ω : Fin k → Atom, P ω * (∑ i : Fin m, (v i - colAvg ω i) ^ 2) :=
        Finset.sum_lt_sum (fun ω _ => (hgt ω).1) ⟨ω₀, Finset.mem_univ ω₀, (hgt ω₀).2 hω₀⟩
      rw [← Finset.sum_mul, hP_sum, one_mul] at hstrict
      linarith
  -- Assemble all `m` columns into the matrix net.
  let matOf : (Fin m → Fin k → Atom) → Matrix (Fin m) (Fin m) ℝ :=
    fun Ω i j => colAvg (Ω j) i
  let net : Finset (Matrix (Fin m) (Fin m) ℝ) := Finset.univ.image matOf
  have hcard : net.card ≤ (2 * m + 1) ^ (m * k) := by
    refine Finset.card_image_le.trans_eq ?_
    simp [Finset.card_univ, Fintype.card_pi, hcardAtom, pow_mul, mul_comm m k]
  refine ⟨net, hcard, fun J hJ => ?_⟩
  choose Ω hΩ using fun j : Fin m => hcol_approx (fun i => J i j) (hJ j)
  refine ⟨matOf Ω, Finset.mem_image_of_mem matOf (Finset.mem_univ Ω), ?_⟩
  rw [frobNormSq_eq_sum, Finset.sum_comm]
  calc
    ∑ j : Fin m, ∑ i : Fin m, ((J - matOf Ω) i j) ^ 2
        ≤ ∑ _j : Fin m, (δ ^ 2 / (k : ℝ)) := Finset.sum_le_sum fun j _ => hΩ j
    _ = (m : ℝ) * δ ^ 2 / (k : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]

/-- Quantitative high-dimensional existence theorem: for every `n ≥ 32000000`, there exists a
skew-symmetric real `2n × 2n` matrix `A` with `A² = -1` and
`(1 / 16384) * √(n / log(4n + 1)) ≤ kolmogorovWidth (n + n / 10) (l1MatrixOp ℝ A)`. -/
private lemma exists_skewOrth_matrix_gap_large {n : ℕ} (hn : 32000000 ≤ n) :
    ∃ A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ,
      Aᵀ = -A ∧
      A * A = -1 ∧
      (1 / 16384 : ℝ) * Real.sqrt ((n : ℝ) / Real.log (4 * (n : ℝ) + 1)) ≤
        kolmogorovWidth (n + n / 10) (l1MatrixOp ℝ A) := by
  classical
  have hn' : (32000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log (4 * (n : ℝ) + 1) := Real.log_pos (by linarith)
  let δ : ℝ := (1 / 16384 : ℝ) * Real.sqrt ((n : ℝ) / Real.log (4 * (n : ℝ) + 1))
  have hδ_pos : 0 < δ := by positivity
  let k : ℕ := Nat.floor (2048 * δ ^ 2) + 1
  have hk1 : 1 ≤ k := Nat.succ_pos _
  have hk_gt : 2048 * δ ^ 2 < (k : ℝ) := by
    simp only [k, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hk_le : (k : ℝ) ≤ 2048 * δ ^ 2 + 1 := by
    simp only [k, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) 1
  obtain ⟨net, hnet_card, hnet_approx⟩ := exists_maurey_frob_net (2 * n) k hk1 δ hδ_pos.le
  let p : ℕ := n + n / 10
  let q : ℕ := 2 * n - p
  have hpq : p + q = 2 * n := by omega
  have hq2 : q ≤ 2 * n := by omega
  have hn20 : 20 ≤ n := by omega
  have hm4 : 4 ≤ 2 * n := by omega
  choose W hWsym hWcon hEf using fun J₀ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ =>
    integral_weightedWidthFunc_ge hn20 J₀
  let bad : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ → Set (SOGroup (2 * n)) := fun J₀ =>
    {V : SOGroup (2 * n) | weightedWidthFunc q J₀ (W J₀) V ≤ Real.sqrt (n : ℝ) / 32}
  -- Concentration tail bound for every `J₀`.
  have hbad_tail : ∀ J₀ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ,
      ((haarSO (2 * n)) (bad J₀)).toReal ≤
        Real.exp (-((n : ℝ) * ((n : ℝ) - 1) / 16384)) := fun J₀ => by
    let f : SOGroup (2 * n) → ℝ := weightedWidthFunc q J₀ (W J₀)
    let t : ℝ := Real.sqrt (n : ℝ) / 32
    have ht : 0 ≤ t := by positivity
    have hsub : bad J₀ ⊆ {V : SOGroup (2 * n) | f V ≤ (∫ U, f U ∂haarSO (2 * n)) - t} := by
      intro V hV
      change f V ≤ Real.sqrt (n : ℝ) / 32 at hV
      have hE : Real.sqrt (n : ℝ) / 16 ≤ ∫ U, f U ∂haarSO (2 * n) := hEf J₀
      simp only [Set.mem_ofPred_eq, t]; linarith
    have hmono : ((haarSO (2 * n)) (bad J₀)).toReal ≤
        ((haarSO (2 * n)) {V | f V ≤ (∫ U, f U ∂haarSO (2 * n)) - t}).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have hconc := haarSO_lower_tail_le hm4 two_pos
      (weightedWidthFunc_lipschitz hq2 J₀ (W J₀) (hWsym J₀) (hWcon J₀)) t ht
    refine (hmono.trans hconc).trans_eq ?_
    congr 1
    simp only [t, Nat.cast_mul, Nat.cast_ofNat, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  -- Elementary exponent bound: `(4n + 1)^{2nk} * exp(-n(n - 1)/16384) < 1`.
  have hlog_small : Real.log (4 * (n : ℝ) + 1) ≤ (n : ℝ) / 65536 := by
    let r : ℝ := (4 * (n : ℝ) + 1) ^ ((1 / 4 : ℝ))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (by linarith) _
    have hr4 : r ^ 4 = 4 * (n : ℝ) + 1 := by
      simp only [r, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ 4 * (n : ℝ) + 1)]
      norm_num
    have hlog_r : Real.log (4 * (n : ℝ) + 1) ≤ 4 * r := by
      have h1 : Real.log (4 * (n : ℝ) + 1) = 4 * Real.log r := by
        rw [← hr4, Real.log_pow]; norm_num
      have h2 : Real.log r ≤ r := (Real.log_le_sub_one_of_pos hr_pos).trans (by linarith)
      linarith
    have hr_le : r ≤ (n : ℝ) / 262144 := by
      have h4 : r ^ 4 ≤ ((n : ℝ) / 262144) ^ 4 := by
        rw [hr4]
        have hn122 : (122 : ℝ) ≤ (n : ℝ) / 262144 := by linarith
        have h122 : (122 : ℝ) ^ 3 * ((n : ℝ) / 262144) ≤ ((n : ℝ) / 262144) ^ 4 := by
          have : (122 : ℝ) ^ 3 ≤ ((n : ℝ) / 262144) ^ 3 :=
            pow_le_pow_left₀ (by norm_num) hn122 3
          nlinarith
        linarith
      by_contra hgt
      have hlt : (n : ℝ) / 262144 < r := lt_of_not_ge hgt
      have h4' : ((n : ℝ) / 262144) ^ 4 < r ^ 4 :=
        pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
      linarith
    linarith
  have hexp_lt : (2 * (n : ℝ) * (k : ℝ)) * Real.log (4 * (n : ℝ) + 1) <
      (n : ℝ) * ((n : ℝ) - 1) / 16384 := by
    have hδ2 : 2048 * δ ^ 2 = (n : ℝ) / (131072 * Real.log (4 * (n : ℝ) + 1)) := by
      simp only [δ, mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg n) hlog_pos.le)]
      ring
    have h1 : (2 * (n : ℝ) * (k : ℝ)) * Real.log (4 * (n : ℝ) + 1) ≤
        (2 * (n : ℝ) * (2048 * δ ^ 2 + 1)) * Real.log (4 * (n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hk_le (by positivity)) hlog_pos.le
    have h2 : (2 * (n : ℝ) * (2048 * δ ^ 2 + 1)) * Real.log (4 * (n : ℝ) + 1) =
        (n : ℝ) ^ 2 / 65536 + 2 * (n : ℝ) * Real.log (4 * (n : ℝ) + 1) := by
      rw [hδ2]
      have hne : Real.log (4 * (n : ℝ) + 1) ≠ 0 := hlog_pos.ne'
      rw [mul_add, add_mul, mul_one]
      congr 1
      calc
        2 * (n : ℝ) * ((n : ℝ) / (131072 * Real.log (4 * (n : ℝ) + 1))) *
            Real.log (4 * (n : ℝ) + 1)
            = ((n : ℝ) ^ 2 / 65536) *
                (Real.log (4 * (n : ℝ) + 1) / Real.log (4 * (n : ℝ) + 1)) := by ring
        _ = (n : ℝ) ^ 2 / 65536 := by rw [div_self hne, mul_one]
    have h3 : 2 * (n : ℝ) * Real.log (4 * (n : ℝ) + 1) ≤ 2 * (n : ℝ) * ((n : ℝ) / 65536) :=
      mul_le_mul_of_nonneg_left hlog_small (by positivity)
    nlinarith
  have hunion_lt : ((haarSO (2 * n)) (⋃ J₀ ∈ net, bad J₀)).toReal < 1 := by
    have hle_enn : (haarSO (2 * n)) (⋃ J₀ ∈ net, bad J₀) ≤
        ∑ J₀ ∈ net, (haarSO (2 * n)) (bad J₀) := measure_biUnion_finset_le net bad
    have hfin : ∑ J₀ ∈ net, (haarSO (2 * n)) (bad J₀) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun J₀ _ => measure_ne_top _ _
    have h1 : ((haarSO (2 * n)) (⋃ J₀ ∈ net, bad J₀)).toReal ≤
        ∑ J₀ ∈ net, ((haarSO (2 * n)) (bad J₀)).toReal :=
      (ENNReal.toReal_mono hfin hle_enn).trans_eq
        (ENNReal.toReal_sum fun J₀ _ => measure_ne_top _ _)
    have h2 : ∑ J₀ ∈ net, ((haarSO (2 * n)) (bad J₀)).toReal ≤
        (net.card : ℝ) * Real.exp (-((n : ℝ) * ((n : ℝ) - 1) / 16384)) :=
      (Finset.sum_le_sum fun J₀ _ => hbad_tail J₀).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    have hcard_exp : (net.card : ℝ) ≤
        Real.exp ((2 * (n : ℝ) * (k : ℝ)) * Real.log (4 * (n : ℝ) + 1)) := by
      have hc : (net.card : ℝ) ≤ (4 * (n : ℝ) + 1) ^ (2 * n * k) := by
        have : net.card ≤ (4 * n + 1) ^ (2 * n * k) := by
          simpa [show 2 * (2 * n) = 4 * n by ring] using hnet_card
        exact_mod_cast this
      refine hc.trans_eq ?_
      have hpos : 0 < 4 * (n : ℝ) + 1 := by linarith
      rw [← Real.exp_log (pow_pos hpos (2 * n * k)), Real.log_pow]
      simp only [Nat.cast_mul, Nat.cast_ofNat]
    have h3 : (net.card : ℝ) * Real.exp (-((n : ℝ) * ((n : ℝ) - 1) / 16384)) < 1 := by
      calc
        (net.card : ℝ) * Real.exp (-((n : ℝ) * ((n : ℝ) - 1) / 16384))
            ≤ Real.exp ((2 * (n : ℝ) * (k : ℝ)) * Real.log (4 * (n : ℝ) + 1)) *
                Real.exp (-((n : ℝ) * ((n : ℝ) - 1) / 16384)) :=
              mul_le_mul_of_nonneg_right hcard_exp (Real.exp_pos _).le
        _ = Real.exp ((2 * (n : ℝ) * (k : ℝ)) * Real.log (4 * (n : ℝ) + 1) -
              (n : ℝ) * ((n : ℝ) - 1) / 16384) := by
              rw [← Real.exp_add]; rfl
        _ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact lt_of_le_of_lt (h1.trans h2) h3
  -- Pick `V₀ ∈ SO(2n)` outside the bad union.
  have hexistsV : ∃ V₀ : SOGroup (2 * n), V₀ ∉ ⋃ J₀ ∈ net, bad J₀ := by
    by_contra hall
    have huniv : (⋃ J₀ ∈ net, bad J₀) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun V => by_contra fun hV => hall ⟨V, hV⟩
    rw [huniv, measure_univ, ENNReal.toReal_one] at hunion_lt
    exact lt_irrefl 1 hunion_lt
  obtain ⟨V₀, hV₀⟩ := hexistsV
  refine ⟨conjOmega V₀, conjOmega_transpose V₀, conjOmega_sq V₀, ?_⟩
  -- Prove `δ ≤ kolmogorovWidth p (l1MatrixOp ℝ (conjOmega V₀))`.
  refine le_kolmogorovWidth_of_forall fun δ' ⟨hδ'pos, L, hLrank, hsub⟩ => ?_
  by_contra hlt
  have hδ'le : δ' ≤ δ := (lt_of_not_ge hlt).le
  -- Extract columnwise splitting `conjOmega V₀ + J = R` with column `ℓ¹`-norm `≤ δ` and rank `≤ p`.
  let X1 := WithLp 1 (Fin (2 * n) → ℝ)
  let T : X1 →L[ℝ] X1 := l1MatrixOp ℝ (conjOmega V₀)
  have hcol_mem : ∀ j : Fin (2 * n),
      ∃ (b : X1) (l : X1), ‖b‖ ≤ 1 ∧ l ∈ L ∧
        T (WithLp.toLp 1 (Pi.single j (1 : ℝ))) = δ' • b + l := fun j => by
    let ej : X1 := WithLp.toLp 1 (Pi.single j (1 : ℝ))
    have hej : ej ∈ closedBall (0 : X1) 1 := by
      rw [mem_closedBall_zero_iff, PiLp.norm_eq_of_L1]
      rw [Finset.sum_eq_single j]
      · simp [ej]
      · intro i _ hij; simp [ej, hij]
      · intro hc; exact (hc (Finset.mem_univ j)).elim
    obtain ⟨_, ⟨b, hb, rfl⟩, l, hl, hEq⟩ := hsub ⟨ej, hej, rfl⟩
    exact ⟨b, l, mem_closedBall_zero_iff.mp hb, hl, hEq.symm⟩
  choose b l hb hl hEq using hcol_mem
  let J : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := fun i j => -(δ' * b j i)
  let R : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := fun i j => l j i
  have hUJR : conjOmega V₀ + J = R := by
    ext i j
    have h := congr_fun (congr_arg WithLp.ofLp (hEq j)) i
    have hTej : T (WithLp.toLp 1 (Pi.single j (1 : ℝ))) i = conjOmega V₀ i j := by
      rw [l1MatrixOp_apply]; simp [Pi.single_apply]
    change conjOmega V₀ i j + -(δ' * b j i) = l j i
    rw [← hTej]
    have h' : T (WithLp.toLp 1 (Pi.single j (1 : ℝ))) i = δ' * b j i + l j i := h
    linarith
  have hJcol : ∀ j : Fin (2 * n), ∑ i : Fin (2 * n), |J i j| ≤ δ := fun j => by
    have hb1 : ∑ i : Fin (2 * n), |b j i| ≤ 1 := by
      have := hb j; rw [PiLp.norm_eq_of_L1] at this
      simpa [Real.norm_eq_abs] using this
    calc
      ∑ i : Fin (2 * n), |J i j| = δ' * ∑ i : Fin (2 * n), |b j i| := by
        simp [J, abs_mul, abs_of_pos hδ'pos, ← Finset.mul_sum]
      _ ≤ δ' * 1 := mul_le_mul_of_nonneg_left hb1 hδ'pos.le
      _ ≤ δ := by linarith
  have hRrank : Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin R)) ≤ p := by
    let e12 : X1 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
      (WithLp.linearEquiv 1 ℝ (Fin (2 * n) → ℝ)).trans
        (WithLp.linearEquiv 2 ℝ (Fin (2 * n) → ℝ)).symm
    let L2 : Submodule ℝ (EuclideanSpace ℝ (Fin (2 * n))) := L.map e12.toLinearMap
    have hrange : LinearMap.range (Matrix.toEuclideanLin R) ≤ L2 := by
      rintro _ ⟨v, rfl⟩
      refine ⟨∑ j : Fin (2 * n), v j • l j,
        Submodule.sum_mem L fun j _ => L.smul_mem (v j) (hl j), ?_⟩
      ext i
      symm; change (R *ᵥ v.ofLp) i = (∑ j : Fin (2 * n), v.ofLp j • l j).ofLp i
      have hrhs : (∑ j : Fin (2 * n), v.ofLp j • l j).ofLp i =
          ∑ j : Fin (2 * n), v.ofLp j * (l j).ofLp i := by
        change (WithLp.linearEquiv 1 ℝ (Fin (2 * n) → ℝ) (∑ j, v.ofLp j • l j)) i = _
        simp [map_sum]
      rw [hrhs]
      simp [Matrix.mulVec, dotProduct, R, mul_comm]
    have hfinL : Module.finrank ℝ L ≤ p := by
      have hr : (Module.finrank ℝ L : Cardinal) ≤ (p : Cardinal) := by
        rwa [Module.finrank_eq_rank]
      exact Nat.cast_le.mp hr
    have hfinL2 : Module.finrank ℝ L2 = Module.finrank ℝ L :=
      LinearEquiv.finrank_map_eq e12 L
    exact (Submodule.finrank_mono hrange).trans (hfinL2.trans_le hfinL)
  obtain ⟨J₀, hJ₀mem, hJ₀dist⟩ := hnet_approx J hJcol
  have hf_le : weightedWidthFunc q J₀ (W J₀) V₀ ≤ Real.sqrt (n : ℝ) / 32 := by
    refine (weightedWidthFunc_le_frobNorm_sub hpq J₀ (W J₀) (hWsym J₀) (hWcon J₀) V₀
      hUJR hRrank).trans ?_
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    refine hJ₀dist.trans ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n), Nat.cast_mul, Nat.cast_ofNat,
      div_le_div_iff₀ hk_pos (by norm_num)]
    nlinarith [hk_gt]
  exact hV₀ (Set.mem_iUnion₂.mpr ⟨J₀, hJ₀mem, hf_le⟩)

/-- Elementary `1 / √2` lower bound on `kolmogorovWidth n (l1MatrixOp ℝ A)` for every `n ≥ 1` and
every orthogonal `2n × 2n` matrix `A`. -/
private lemma kolmogorovWidth_orth_ge_half {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hA : Aᵀ * A = 1) :
    (1 / 2 : ℝ) ≤ kolmogorovWidth n (l1MatrixOp ℝ A) := by
  refine le_kolmogorovWidth_of_forall fun δ' ⟨hδ'pos, L, hLrank, hsub⟩ => ?_
  let X1 := WithLp 1 (Fin (2 * n) → ℝ)
  let T : X1 →L[ℝ] X1 := l1MatrixOp ℝ A
  have hcol : ∀ j : Fin (2 * n),
      ∃ (b l : X1), ‖b‖ ≤ 1 ∧ l ∈ L ∧
        T (WithLp.toLp 1 (Pi.single j (1 : ℝ))) = δ' • b + l := fun j => by
    let ej : X1 := WithLp.toLp 1 (Pi.single j (1 : ℝ))
    have hej : ej ∈ closedBall (0 : X1) 1 := by
      rw [mem_closedBall_zero_iff, PiLp.norm_eq_of_L1, Finset.sum_eq_single j]
      · simp [ej]
      · intro i _ hij; simp [ej, hij]
      · intro hc; exact (hc (Finset.mem_univ j)).elim
    obtain ⟨_, ⟨b, hb, rfl⟩, l, hl, hEq⟩ := hsub ⟨ej, hej, rfl⟩
    exact ⟨b, l, mem_closedBall_zero_iff.mp hb, hl, hEq.symm⟩
  choose b l hb hl hEq using hcol
  let J : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := fun i j => -(δ' * b j i)
  let R : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := fun i j => l j i
  have hAJR : A = R - J := by
    ext i j
    have h := congr_fun (congr_arg WithLp.ofLp (hEq j)) i
    have hTej : T (WithLp.toLp 1 (Pi.single j (1 : ℝ))) i = A i j := by
      rw [l1MatrixOp_apply]; simp [Pi.single_apply]
    change A i j = l j i - -(δ' * b j i)
    have h' : T (WithLp.toLp 1 (Pi.single j (1 : ℝ))) i = δ' * b j i + l j i := h
    linarith
  have hRrank : Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin R)) ≤ n := by
    let e12 : X1 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
      (WithLp.linearEquiv 1 ℝ (Fin (2 * n) → ℝ)).trans
        (WithLp.linearEquiv 2 ℝ (Fin (2 * n) → ℝ)).symm
    let L2 : Submodule ℝ (EuclideanSpace ℝ (Fin (2 * n))) := L.map e12.toLinearMap
    have hrange : LinearMap.range (Matrix.toEuclideanLin R) ≤ L2 := by
      rintro _ ⟨v, rfl⟩
      refine ⟨∑ j : Fin (2 * n), v j • l j,
        Submodule.sum_mem L fun j _ => L.smul_mem (v j) (hl j), ?_⟩
      ext i
      symm; change (R *ᵥ v.ofLp) i = (∑ j : Fin (2 * n), v.ofLp j • l j).ofLp i
      have hrhs : (∑ j : Fin (2 * n), v.ofLp j • l j).ofLp i =
          ∑ j : Fin (2 * n), v.ofLp j * (l j).ofLp i := by
        change (WithLp.linearEquiv 1 ℝ (Fin (2 * n) → ℝ) (∑ j, v.ofLp j • l j)) i = _
        simp [map_sum]
      rw [hrhs]
      simp [Matrix.mulVec, dotProduct, R, mul_comm]
    have hfinL : Module.finrank ℝ L ≤ n :=
      Nat.cast_le.mp (by rwa [Module.finrank_eq_rank])
    exact (Submodule.finrank_mono hrange).trans
      ((LinearEquiv.finrank_map_eq e12 L).trans_le hfinL)
  obtain ⟨P, ⟨hPs, hPi, hPt⟩, hPR⟩ :=
    exists_orthProjRank_annihilating (q := n) (by omega : n + n = 2 * n) hRrank
  have hPA : frobNormSq (P * A) = (n : ℝ) := by
    have hAAt : A * Aᵀ = 1 := mul_eq_one_comm.mp hA
    rw [frobNormSq_eq_trace, Matrix.transpose_mul, hPs, ← Matrix.mul_assoc (Aᵀ * P),
      Matrix.mul_assoc Aᵀ, hPi, Matrix.trace_mul_comm (Aᵀ * P), ← Matrix.mul_assoc,
      Matrix.trace_mul_comm, hAAt, mul_one, hPt]
  have hPJ : frobNormSq (P * A) ≤ frobNormSq J := by
    have h1 : P * A = -(P * J) := by rw [hAJR, mul_sub, hPR, zero_sub]
    rw [h1, ← sq_frobNorm, frobNorm_neg, sq_frobNorm]
    exact frobNormSq_mul_contraction_left (orthProj_contraction hPs hPi) J
  have hJsq : frobNormSq J ≤ 2 * (n : ℝ) * δ' ^ 2 := by
    rw [frobNormSq_eq_sum, Finset.sum_comm]
    calc
      ∑ j : Fin (2 * n), ∑ i : Fin (2 * n), (J i j) ^ 2
          ≤ ∑ j : Fin (2 * n), (∑ i : Fin (2 * n), |J i j|) ^ 2 :=
            Finset.sum_le_sum fun j _ => by
              have h1 : ∑ i : Fin (2 * n), |J i j| ^ 2 ≤ (∑ i : Fin (2 * n), |J i j|) ^ 2 :=
                Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _
              simpa [sq_abs] using h1
      _ ≤ ∑ _j : Fin (2 * n), δ' ^ 2 := Finset.sum_le_sum fun j _ => by
            have hb1 : ∑ i : Fin (2 * n), |b j i| ≤ 1 := by
              have := hb j; rw [PiLp.norm_eq_of_L1] at this
              simpa [Real.norm_eq_abs] using this
            have hcol1 : ∑ i : Fin (2 * n), |J i j| ≤ δ' := by
              simp only [J, abs_neg, abs_mul, abs_of_pos hδ'pos, ← Finset.mul_sum]
              exact mul_le_of_le_one_right hδ'pos.le hb1
            exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hcol1 2
      _ = 2 * (n : ℝ) * δ' ^ 2 := by simp [Nat.cast_mul, mul_assoc]
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcomb : (n : ℝ) ≤ 2 * (n : ℝ) * δ' ^ 2 := (hPA ▸ hPJ).trans hJsq
  have hδ2 : (1 / 4 : ℝ) ≤ δ' ^ 2 := by nlinarith
  nlinarith

/-- Unified quantitative matrix family for all `n ≥ 1`. -/
private lemma exists_skewOrth_matrix_gap_all :
    ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ,
          Aᵀ = -A ∧
          A * A = -1 ∧
          c * Real.sqrt ((n : ℝ) / Real.log ((n : ℝ) + 1)) ≤
            kolmogorovWidth n (l1MatrixOp ℝ A) := by
  let c : ℝ := min ((1 / 16384 : ℝ) / 2) ((1 / 2 : ℝ) * Real.sqrt (Real.log 2 / 32000000))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
  refine ⟨c, hc_pos, fun n hn => ?_⟩
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hlarge : 32000000 ≤ n
  · obtain ⟨A, hAt, hAsq, hkw⟩ := exists_skewOrth_matrix_gap_large hlarge
    refine ⟨A, hAt, hAsq, ?_⟩
    have hlog_le : Real.log (4 * (n : ℝ) + 1) ≤ 4 * Real.log ((n : ℝ) + 1) := by
      have h1 : 4 * (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 4 := by nlinarith [sq_nonneg (n : ℝ)]
      calc
        Real.log (4 * (n : ℝ) + 1) ≤ Real.log (((n : ℝ) + 1) ^ 4) :=
          Real.log_le_log (by linarith) h1
        _ = 4 * Real.log ((n : ℝ) + 1) := by rw [Real.log_pow]; norm_num
    have hlog1 : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
    have hlog4 : 0 < Real.log (4 * (n : ℝ) + 1) := Real.log_pos (by linarith)
    have hsqrt : (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) / Real.log ((n : ℝ) + 1)) ≤
        Real.sqrt ((n : ℝ) / Real.log (4 * (n : ℝ) + 1)) := by
      have hdiv : (n : ℝ) / (4 * Real.log ((n : ℝ) + 1)) ≤
          (n : ℝ) / Real.log (4 * (n : ℝ) + 1) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg n) hlog4 hlog_le
      have heq : (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) / Real.log ((n : ℝ) + 1)) =
          Real.sqrt ((n : ℝ) / (4 * Real.log ((n : ℝ) + 1))) := by
        rw [show (n : ℝ) / (4 * Real.log ((n : ℝ) + 1)) =
          (1 / 4 : ℝ) * ((n : ℝ) / Real.log ((n : ℝ) + 1)) by ring,
          Real.sqrt_mul (by norm_num)]
        have hs4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
          rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [hs4]
      rw [heq]; exact Real.sqrt_le_sqrt hdiv
    have hcle : c ≤ (1 / 16384 : ℝ) / 2 := min_le_left _ _
    calc
      c * Real.sqrt ((n : ℝ) / Real.log ((n : ℝ) + 1))
          ≤ ((1 / 16384 : ℝ) / 2) * Real.sqrt ((n : ℝ) / Real.log ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hcle (Real.sqrt_nonneg _)
      _ ≤ (1 / 16384 : ℝ) * Real.sqrt ((n : ℝ) / Real.log (4 * (n : ℝ) + 1)) := by linarith
      _ ≤ kolmogorovWidth (n + n / 10) (l1MatrixOp ℝ A) := hkw
      _ ≤ kolmogorovWidth n (l1MatrixOp ℝ A) := kolmogorovWidth_anti (Nat.le_add_right _ _) _
  · refine ⟨stdOmega n, stdOmega_transpose n, stdOmega_sq n, ?_⟩
    have hn_lt : (n : ℝ) ≤ 32000000 := by exact_mod_cast (by omega : n ≤ 32000000)
    have hlog_ge : Real.log 2 ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log zero_lt_two (by linarith)
    have hcle : c ≤ (1 / 2 : ℝ) * Real.sqrt (Real.log 2 / 32000000) := min_le_right _ _
    have hprod : Real.sqrt (Real.log 2 / 32000000) *
        Real.sqrt ((n : ℝ) / Real.log ((n : ℝ) + 1)) ≤ 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_one.mpr ?_
      have hlog1 : 0 < Real.log ((n : ℝ) + 1) := lt_of_lt_of_le hlog2 hlog_ge
      rw [div_mul_div_comm, div_le_one (by positivity)]
      rw [mul_comm (Real.log 2)]
      exact mul_le_mul hn_lt hlog_ge hlog2.le (by norm_num)
    calc
      c * Real.sqrt ((n : ℝ) / Real.log ((n : ℝ) + 1))
          ≤ (1 / 2 : ℝ) * (Real.sqrt (Real.log 2 / 32000000) *
              Real.sqrt ((n : ℝ) / Real.log ((n : ℝ) + 1))) := by
            have := mul_le_mul_of_nonneg_right hcle
              (Real.sqrt_nonneg ((n : ℝ) / Real.log ((n : ℝ) + 1)))
            linarith
      _ ≤ 1 / 2 := by linarith
      _ ≤ kolmogorovWidth n (l1MatrixOp ℝ (stdOmega n)) :=
            kolmogorovWidth_orth_ge_half hn (stdOmega_orth n)

/-! ### Block-diagonal compact operator on `ℓ¹(ℕ, ℝ)` -/

private lemma exists_large_block_dim (M k : ℕ) :
    ∃ n : ℕ, 32000000 ≤ n ∧ 10 * M ≤ n ∧
      4 * ((k : ℝ) + 1) ≤
        (1 / 16384 : ℝ) * Real.sqrt ((n : ℝ) / Real.log (4 * (n : ℝ) + 1)) := by
  -- Use `log(4n + 1) ≤ 4 (4n + 1)^{1/4} ≤ 8 n^{1/4}`, so `n / log(4n + 1) ≥ n^{3/4} / 8`
  -- and choose `n` with `n ≥ max 32000000 (max (10 * M) (⌈(8 * (65536 * (k + 1))²)^2⌉ + 1))`!
  let B : ℝ := 65536 * ((k : ℝ) + 1)
  let n : ℕ := max (max 32000000 (10 * M)) (Nat.ceil (64 * B ^ 4) + 1)
  refine ⟨n, (le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  have hn1 : (32000000 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (le_max_left 32000000 (10 * M)).trans (le_max_left _ _)
  have hnB : 64 * B ^ 4 ≤ (n : ℝ) := by
    have hnat : Nat.ceil (64 * B ^ 4) ≤ n :=
      (Nat.le_succ _).trans (le_max_right _ _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
  have hlog_pos : 0 < Real.log (4 * (n : ℝ) + 1) := Real.log_pos (by linarith)
  have hlog_le : Real.log (4 * (n : ℝ) + 1) ≤ 2 * (8 * (n : ℝ)) ^ (1 / 2 : ℝ) := by
    have hr_pos : 0 < (4 * (n : ℝ) + 1) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have h1 : Real.log (4 * (n : ℝ) + 1) = 2 * Real.log ((4 * (n : ℝ) + 1) ^ (1 / 2 : ℝ)) := by
      rw [Real.log_rpow (by linarith)]; ring
    have h2 : Real.log ((4 * (n : ℝ) + 1) ^ (1 / 2 : ℝ)) ≤ (4 * (n : ℝ) + 1) ^ (1 / 2 : ℝ) :=
      (Real.log_le_sub_one_of_pos hr_pos).trans (by linarith)
    have h3 : (4 * (n : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ (8 * (n : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    linarith
  have hratio : B ^ 2 ≤ (n : ℝ) / Real.log (4 * (n : ℝ) + 1) := by
    rw [le_div_iff₀ hlog_pos]
    have h1 : B ^ 2 * Real.log (4 * (n : ℝ) + 1) ≤
        B ^ 2 * (2 * Real.sqrt (8 * (n : ℝ))) := by
      rw [← Real.sqrt_eq_rpow] at hlog_le
      exact mul_le_mul_of_nonneg_left hlog_le (sq_nonneg B)
    refine h1.trans ?_
    have hsq : (B ^ 2 * (2 * Real.sqrt (8 * (n : ℝ)))) ^ 2 ≤ (n : ℝ) ^ 2 := by
      have hs8 : (Real.sqrt (8 * (n : ℝ))) ^ 2 = 8 * (n : ℝ) := Real.sq_sqrt (by linarith)
      have hlhs : (B ^ 2 * (2 * Real.sqrt (8 * (n : ℝ)))) ^ 2 =
          32 * B ^ 4 * (n : ℝ) := by
        calc
          (B ^ 2 * (2 * Real.sqrt (8 * (n : ℝ)))) ^ 2
              = B ^ 4 * 4 * (Real.sqrt (8 * (n : ℝ))) ^ 2 := by ring
          _ = 32 * B ^ 4 * (n : ℝ) := by rw [hs8]; ring
      rw [hlhs]
      nlinarith [hnB, sq_nonneg (B ^ 2)]
    exact le_of_sq_le_sq hsq (by linarith)
  have hsqrt : B ≤ Real.sqrt ((n : ℝ) / Real.log (4 * (n : ℝ) + 1)) :=
    Real.le_sqrt_of_sq_le hratio
  have hgoal : 4 * ((k : ℝ) + 1) = (1 / 16384 : ℝ) * B := by simp only [B]; ring
  rw [hgoal]
  exact mul_le_mul_of_nonneg_left hsqrt (by norm_num)

/-- Block restriction `lp 1 →L[ℝ] ℓ¹_m(ℝ)` starting at offset `M`. -/
private noncomputable def lpBlockProj (M m : ℕ) :
    lp (fun _ : ℕ => ℝ) 1 →L[ℝ] WithLp 1 (Fin m → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun x => WithLp.toLp 1 (fun i : Fin m => x (M + i.1))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun x => by
      rw [one_mul, PiLp.norm_eq_of_L1, lp.norm_eq_tsum_rpow one_pos]
      simp only [ENNReal.toReal_one, Real.rpow_one, one_div_one]
      let emb : Fin m ↪ ℕ := ⟨fun i => M + i.1, fun a b h => Fin.ext (Nat.add_left_cancel h)⟩
      change ∑ i : Fin m, ‖x (M + i.1)‖ ≤ ∑' r : ℕ, ‖x r‖
      have hsum : ∑ i : Fin m, ‖x (M + i.1)‖ = ∑ r ∈ Finset.univ.map emb, ‖x r‖ := by
        rw [Finset.sum_map]; rfl
      rw [hsum]
      have hsumm : Summable (fun r : ℕ => ‖x r‖) := by
        simpa using (lp.memℓp x).summable one_pos
      exact hsumm.sum_le_tsum _ fun _ _ => norm_nonneg _)

/-- Block zero-extension `ℓ¹_m(ℝ) →L[ℝ] lp 1` starting at offset `M`. -/
private noncomputable def lpBlockEmbed (M m : ℕ) :
    WithLp 1 (Fin m → ℝ) →L[ℝ] lp (fun _ : ℕ => ℝ) 1 :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        ⟨fun r : ℕ => if h : M ≤ r ∧ r < M + m then u ⟨r - M, by omega⟩ else 0, by
          refine memℓp_gen ?_
          simp only [ENNReal.toReal_one, Real.rpow_one]
          refine summable_of_ne_finset_zero (s := Finset.Ico M (M + m)) fun r hr => ?_
          rw [Finset.mem_Ico] at hr
          simp [hr]⟩
      map_add' := fun u v => Subtype.ext (funext fun r => by
        change (if h : M ≤ r ∧ r < M + m then (u + v).ofLp ⟨r - M, by omega⟩ else 0) =
          (if h : M ≤ r ∧ r < M + m then u.ofLp ⟨r - M, by omega⟩ else 0) +
            (if h : M ≤ r ∧ r < M + m then v.ofLp ⟨r - M, by omega⟩ else 0)
        split_ifs <;> simp)
      map_smul' := fun c u => Subtype.ext (funext fun r => by
        change (if h : M ≤ r ∧ r < M + m then (c • u).ofLp ⟨r - M, by omega⟩ else 0) =
          c * (if h : M ≤ r ∧ r < M + m then u.ofLp ⟨r - M, by omega⟩ else 0)
        split_ifs <;> simp) }
    1
    (fun u => by
      rw [one_mul, lp.norm_eq_tsum_rpow one_pos, PiLp.norm_eq_of_L1]
      simp only [ENNReal.toReal_one, Real.rpow_one, one_div_one]
      let f : ℕ → ℝ := fun r =>
        ‖if h : M ≤ r ∧ r < M + m then u ⟨r - M, by omega⟩ else (0 : ℝ)‖
      change ∑' r : ℕ, f r ≤ ∑ i : Fin m, ‖u i‖
      rw [tsum_eq_sum (s := Finset.Ico M (M + m)) fun r hr => by
        rw [Finset.mem_Ico] at hr; simp [f, hr]]
      have heq : ∑ r ∈ Finset.Ico M (M + m), f r = ∑ i : Fin m, ‖u i‖ := by
        refine Finset.sum_bij (fun r hr => (⟨r - M, by rw [Finset.mem_Ico] at hr; omega⟩ : Fin m))
          (fun _ _ => Finset.mem_univ _)
          (fun r₁ hr₁ r₂ hr₂ h => by
            rw [Finset.mem_Ico] at hr₁ hr₂
            have := congr_arg Fin.val h; dsimp at this; omega)
          (fun i _ => ⟨M + i.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
            Fin.ext (by dsimp; omega)⟩)
          (fun r hr => by
            rw [Finset.mem_Ico] at hr
            simp [f, hr])
      exact heq.le)

private lemma lpBlockProj_norm_le (M m : ℕ) (x : lp (fun _ : ℕ => ℝ) 1) :
    ‖lpBlockProj M m x‖ ≤ ‖x‖ := by
  have h : ‖lpBlockProj M m‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact ((lpBlockProj M m).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) h)

private lemma lpBlockEmbed_norm_le (M m : ℕ) (u : WithLp 1 (Fin m → ℝ)) :
    ‖lpBlockEmbed M m u‖ ≤ ‖u‖ := by
  have h : ‖lpBlockEmbed M m‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact ((lpBlockEmbed M m).le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg u) h)

private lemma lpBlockProj_comp_embed (M m : ℕ) :
    (lpBlockProj M m).comp (lpBlockEmbed M m) =
      ContinuousLinearMap.id ℝ (WithLp 1 (Fin m → ℝ)) := by
  ext u i
  change (if h : M ≤ M + i.1 ∧ M + i.1 < M + m then u ⟨M + i.1 - M, by omega⟩ else 0) = u i
  have hi : M ≤ M + i.1 ∧ M + i.1 < M + m := ⟨by omega, by omega⟩
  rw [dif_pos hi]
  exact congr_arg u.ofLp (Fin.ext (by dsimp; omega))

private lemma lpBlockProj_comp_embed_disjoint {M₁ m₁ M₂ m₂ : ℕ}
    (hdisj : M₁ + m₁ ≤ M₂ ∨ M₂ + m₂ ≤ M₁) :
    (lpBlockProj M₁ m₁).comp (lpBlockEmbed M₂ m₂) = 0 := by
  ext u i
  change (if h : M₂ ≤ M₁ + i.1 ∧ M₁ + i.1 < M₂ + m₂ then
    u ⟨M₁ + i.1 - M₂, by omega⟩ else 0) = 0
  have hno : ¬ (M₂ ≤ M₁ + i.1 ∧ M₁ + i.1 < M₂ + m₂) := by have := i.2; omega
  rw [dif_neg hno]

private lemma isCompactOperator_singleBlock (M m : ℕ)
    (S : WithLp 1 (Fin m → ℝ) →L[ℝ] WithLp 1 (Fin m → ℝ)) :
    IsCompactOperator ((lpBlockEmbed M m).comp (S.comp (lpBlockProj M m))) := by
  have hc : IsCompactOperator (lpBlockEmbed M m) := by
    exact ⟨(lpBlockEmbed M m) '' Metric.closedBall 0 1,
      (isCompact_closedBall (0 : WithLp 1 (Fin m → ℝ)) 1).image (lpBlockEmbed M m).continuous,
      Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 one_pos)
        (Set.subset_preimage_image _ _)⟩
  exact hc.comp_clm (S.comp (lpBlockProj M m))

/-! ### Main exported theorems -/

/-- There exists an absolute constant `c > 0` such that for every `n ≥ 1`, some bounded real-linear
operator `T` on `ℓ¹_{2n}(ℝ)` with `T² = -I` and `‖T‖ ≤ √(2n)` satisfies `δ_{2n}(T × T) ≤ 1` and
`δ_n(T) ≥ c √(n / log(n + 1))`. -/
theorem exists_l1_kolmogorovWidth_product_gap :
    ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ T : WithLp 1 (Fin (2 * n) → ℝ) →L[ℝ] WithLp 1 (Fin (2 * n) → ℝ),
          T.comp T = -ContinuousLinearMap.id ℝ (WithLp 1 (Fin (2 * n) → ℝ)) ∧
          ‖T‖ ≤ Real.sqrt (2 * (n : ℝ)) ∧
          kolmogorovWidth (2 * n) (T.prodMap T) ≤ 1 ∧
          c * Real.sqrt ((n : ℝ) / Real.log ((n : ℝ) + 1)) ≤ kolmogorovWidth n T := by
  obtain ⟨c, hc, hall⟩ := exists_skewOrth_matrix_gap_all
  refine ⟨c, hc, fun n hn => ?_⟩
  obtain ⟨A, hAt, hAsq, hkw⟩ := hall n hn
  have hAorth : Aᵀ * A = 1 := by rw [hAt, neg_mul, hAsq, neg_neg]
  have hTsq := l1MatrixOp_sq_eq_neg_id ℝ hAsq
  refine ⟨l1MatrixOp ℝ A, hTsq, ?_, kolmogorovWidth_prodMap_le_one hTsq, hkw⟩
  simpa [Nat.cast_mul] using l1MatrixOp_orth_opNorm_le hAorth

/-- There exists an absolute constant `c > 0` such that for every `n ≥ 1`, some real `2n × 2n`
matrix `A` with `A² = -I` satisfies `δ_n(A_ℂ) ≤ 1` on `ℓ¹_{2n}(ℂ)` while
`δ_n(A_ℝ) ≥ c √(n / log(n + 1))` on `ℓ¹_{2n}(ℝ)`. -/
theorem exists_l1_complexification_kolmogorovWidth_gap :
    ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ,
          A * A = -1 ∧
          kolmogorovWidth n (l1MatrixOp ℂ A) ≤ 1 ∧
          c * Real.sqrt ((n : ℝ) / Real.log ((n : ℝ) + 1)) ≤
            kolmogorovWidth n (l1MatrixOp ℝ A) := by
  obtain ⟨c, hc, hall⟩ := exists_skewOrth_matrix_gap_all
  refine ⟨c, hc, fun n hn => ?_⟩
  obtain ⟨A, _, hAsq, hkw⟩ := hall n hn
  exact ⟨A, hAsq, kolmogorovWidth_complexification_le_one hAsq, hkw⟩

/-- There exists a compact linear operator `T` on the real Banach space `ℓ¹(ℕ, ℝ)` for which no
constant `c > 0` satisfies `c · δ_n(T) ≤ δ_{2n}(T × T)` for all `n : ℕ`. -/
theorem exists_compact_l1_kolmogorovWidth_product_unbounded :
    ∃ T : lp (fun _ : ℕ => ℝ) 1 →L[ℝ] lp (fun _ : ℕ => ℝ) 1,
      IsCompactOperator T ∧
      ∀ c : ℝ, 0 < c →
        ∃ n : ℕ, kolmogorovWidth (2 * n) (T.prodMap T) < c * kolmogorovWidth n T := by
  -- Recursively choose block sizes `nk k` and offsets `Mk k = ∑_{j < k} 2 * nk j` with
  -- `10 * Mk k ≤ nk k` and `δ_{nk k + nk k / 10}(T_k) ≥ 4 * (k + 1)`.
  have hseq : ∃ (Mk nk : ℕ → ℕ),
      (∀ k : ℕ, Mk (k + 1) = Mk k + 2 * nk k) ∧
      (∀ k : ℕ, 32000000 ≤ nk k ∧ 10 * Mk k ≤ nk k ∧
        4 * ((k : ℝ) + 1) ≤
          (1 / 16384 : ℝ) * Real.sqrt ((nk k : ℝ) / Real.log (4 * (nk k : ℝ) + 1))) := by
    let Mk0 : ℕ → ℕ := fun k =>
      Nat.rec 0 (fun j Mprev => Mprev + 2 * Classical.choose (exists_large_block_dim Mprev j)) k
    exact ⟨Mk0, fun k => Classical.choose (exists_large_block_dim (Mk0 k) k),
      fun _ => rfl, fun k => Classical.choose_spec (exists_large_block_dim (Mk0 k) k)⟩
  obtain ⟨Mk, nk, hMk_succ, hnk_spec⟩ := hseq
  have hMk_mono : StrictMono Mk := strictMono_nat_of_lt_succ fun k => by
    rw [hMk_succ]; have := (hnk_spec k).1; omega
  -- Choose skew-orthogonal `Ak k : M_{2 nk k}(ℝ)` for each block `k`.
  choose Ak hAk_t hAk_sq hAk_kw using fun k : ℕ =>
    exists_skewOrth_matrix_gap_large (hnk_spec k).1
  let Tk : ∀ k : ℕ, WithLp 1 (Fin (2 * nk k) → ℝ) →L[ℝ] WithLp 1 (Fin (2 * nk k) → ℝ) :=
    fun k => l1MatrixOp ℝ (Ak k)
  have hTk_norm : ∀ k : ℕ, ‖Tk k‖ ≤ Real.sqrt (2 * (nk k : ℝ)) := fun k => by
    have horth : (Ak k)ᵀ * Ak k = 1 := by rw [hAk_t k, neg_mul, hAk_sq k, neg_neg]
    simpa [Tk, Nat.cast_mul] using l1MatrixOp_orth_opNorm_le horth
  -- Rapidly decaying weights `αk 0 = 1`, `αk (k + 1) = αk k / (4 * √(2 * nk (k + 1)))`.
  have hα_ex : ∃ αk : ℕ → ℝ, αk 0 = 1 ∧
      ∀ m : ℕ, αk (m + 1) = αk m / (4 * Real.sqrt (2 * (nk (m + 1) : ℝ))) :=
    ⟨fun k => Nat.rec 1 (fun j prev => prev / (4 * Real.sqrt (2 * (nk (j + 1) : ℝ)))) k,
      rfl, fun _ => rfl⟩
  obtain ⟨αk, hα_zero, hα_succ⟩ := hα_ex
  have hα_pos : ∀ k : ℕ, 0 < αk k := fun k => by
    induction k with
    | zero => rw [hα_zero]; exact one_pos
    | succ j ih =>
        rw [hα_succ j]
        have hnj : 0 < nk (j + 1) := by have := (hnk_spec (j + 1)).1; omega
        positivity
  let βk : ℕ → ℝ := fun k => αk k * Real.sqrt (2 * (nk k : ℝ))
  have hsqrt_ge1 : ∀ k : ℕ, 1 ≤ Real.sqrt (2 * (nk k : ℝ)) := fun k => by
    refine Real.one_le_sqrt.mpr ?_
    have : (1 : ℝ) ≤ (nk k : ℝ) := by exact_mod_cast (by have := (hnk_spec k).1; omega : 1 ≤ nk k)
    linarith
  have hβ_succ : ∀ m : ℕ, βk (m + 1) = αk m / 4 := fun m => by
    have hne : Real.sqrt (2 * (nk (m + 1) : ℝ)) ≠ 0 :=
      (lt_of_lt_of_le one_pos (hsqrt_ge1 (m + 1))).ne'
    dsimp only [βk]; rw [hα_succ m, div_mul_eq_mul_div, mul_div_mul_right _ _ hne]
  have hβ_decay : ∀ k j : ℕ, βk (k + (j + 1)) ≤ αk k * (1 / 4 : ℝ) ^ (j + 1) := by
    intro k j
    induction j with
    | zero =>
        rw [show k + (0 + 1) = k + 1 from rfl, hβ_succ k, pow_one]; linarith
    | succ j ih =>
        have hle_β : αk (k + (j + 1)) ≤ βk (k + (j + 1)) :=
          le_mul_of_one_le_right (hα_pos _).le (hsqrt_ge1 _)
        calc
          βk (k + (j + 1 + 1)) = βk ((k + (j + 1)) + 1) := by congr 1
          _ = αk (k + (j + 1)) / 4 := hβ_succ (k + (j + 1))
          _ ≤ βk (k + (j + 1)) / 4 := by linarith
          _ ≤ (αk k * (1 / 4 : ℝ) ^ (j + 1)) / 4 := by linarith
          _ = αk k * (1 / 4 : ℝ) ^ (j + 1 + 1) := by rw [pow_succ]; ring
  -- Summability of the single-block operators `Bk k = αk k • (embed_k ∘ Tk k ∘ proj_k)`.
  let X := lp (fun _ : ℕ => ℝ) 1
  let Bk : ℕ → X →L[ℝ] X := fun k =>
    αk k • ((lpBlockEmbed (Mk k) (2 * nk k)).comp
      ((Tk k).comp (lpBlockProj (Mk k) (2 * nk k))))
  have hBk_norm : ∀ k : ℕ, ‖Bk k‖ ≤ βk k := fun k => by
    have hβnn : 0 ≤ βk k := mul_nonneg (hα_pos k).le (Real.sqrt_nonneg _)
    refine ContinuousLinearMap.opNorm_le_bound _ hβnn fun x => ?_
    simp only [Bk, smul_apply, ContinuousLinearMap.comp_apply,
      norm_smul, Real.norm_eq_abs, abs_of_pos (hα_pos k)]
    let px := lpBlockProj (Mk k) (2 * nk k) x
    have h1 : ‖lpBlockEmbed (Mk k) (2 * nk k) (Tk k px)‖ ≤ ‖Tk k‖ * ‖px‖ :=
      (lpBlockEmbed_norm_le (Mk k) (2 * nk k) (Tk k px)).trans ((Tk k).le_opNorm px)
    have h2 : ‖lpBlockEmbed (Mk k) (2 * nk k) (Tk k px)‖ ≤ Real.sqrt (2 * (nk k : ℝ)) * ‖x‖ :=
      h1.trans (mul_le_mul (hTk_norm k) (lpBlockProj_norm_le (Mk k) (2 * nk k) x)
        (norm_nonneg px) (Real.sqrt_nonneg _))
    calc
      αk k * ‖lpBlockEmbed (Mk k) (2 * nk k) (Tk k (lpBlockProj (Mk k) (2 * nk k) x))‖
          ≤ αk k * (Real.sqrt (2 * (nk k : ℝ)) * ‖x‖) :=
            mul_le_mul_of_nonneg_left h2 (hα_pos k).le
      _ = βk k * ‖x‖ := by simp only [βk, mul_assoc]
  have hβ_summ : Summable βk := by
    rw [← summable_nat_add_iff 1]
    have hgeom : Summable (fun j : ℕ => αk 0 * (1 / 4 : ℝ) ^ (j + 1)) :=
      ((summable_geometric_of_lt_one (by norm_num)
        (by norm_num : (1 / 4 : ℝ) < 1)).mul_left (αk 0 * (1 / 4 : ℝ))).congr
        fun j => by rw [pow_succ]; ring
    exact Summable.of_nonneg_of_le
      (fun j => mul_nonneg (hα_pos (j + 1)).le (Real.sqrt_nonneg _))
      (fun j => by simpa only [zero_add] using hβ_decay 0 j) hgeom
  have hBk_summ : Summable Bk :=
    Summable.of_norm_bounded hβ_summ hBk_norm
  let T : X →L[ℝ] X := ∑' k : ℕ, Bk k
  -- (1) `T` is compact as the operator-norm limit of its finite-rank partial sums.
  have hT_compact : IsCompactOperator T := by
    have htend : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, Bk k) atTop (𝓝 T) :=
      hBk_summ.hasSum.tendsto_sum_nat
    refine isCompactOperator_of_tendsto htend (Eventually.of_forall fun K => ?_)
    induction K with
    | zero => simpa using isCompactOperator_zero (M₁ := X) (M₂ := X)
    | succ K ih =>
        rw [Finset.sum_range_succ]
        exact ih.add ((isCompactOperator_singleBlock (Mk K) (2 * nk K) (Tk K)).smul (αk K))
  -- (2) Tail norm bound `‖∑'_{j ≥ 1} Bk (k + j)‖ ≤ αk k / 2`.
  have htail_norm : ∀ k : ℕ,
      ‖∑' j : ℕ, Bk (k + (j + 1))‖ ≤ αk k / 2 := fun k => by
    have hs2 : Summable (fun j : ℕ => αk k * (1 / 4 : ℝ) ^ (j + 1)) :=
      ((summable_geometric_of_lt_one (by norm_num)
        (by norm_num : (1 / 4 : ℝ) < 1)).mul_left (αk k * (1 / 4 : ℝ))).congr
        fun j => by rw [pow_succ]; ring
    have hs1n : Summable (fun j : ℕ => ‖Bk (k + (j + 1))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun j => (hBk_norm _).trans (hβ_decay k j)) hs2
    have h1 : ‖∑' j : ℕ, Bk (k + (j + 1))‖ ≤ ∑' j : ℕ, ‖Bk (k + (j + 1))‖ :=
      norm_tsum_le_tsum_norm hs1n
    have h2 : ∑' j : ℕ, ‖Bk (k + (j + 1))‖ ≤ ∑' j : ℕ, αk k * (1 / 4 : ℝ) ^ (j + 1) :=
      Summable.tsum_le_tsum (fun j => (hBk_norm _).trans (hβ_decay k j)) hs1n hs2
    have h3 : ∑' j : ℕ, αk k * (1 / 4 : ℝ) ^ (j + 1) = αk k / 3 := by
      have hrw : (fun j : ℕ => αk k * (1 / 4 : ℝ) ^ (j + 1)) =
          fun j : ℕ => (αk k * (1 / 4 : ℝ)) * (1 / 4 : ℝ) ^ j := by
        funext j; rw [pow_succ]; ring
      rw [hrw, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    linarith [hα_pos k]
  -- (3) Disjointness of blocks implies `proj_k ∘ T ∘ embed_k = αk k • Tk k`.
  have hblock_disj : ∀ j k : ℕ, j ≠ k →
      Mk k + 2 * nk k ≤ Mk j ∨ Mk j + 2 * nk j ≤ Mk k := fun j k hjk => by
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · right
      rw [← hMk_succ j]
      exact (Nat.succ_le_of_lt hlt).eq_or_lt.elim (fun h => h ▸ le_rfl)
        (fun h => (hMk_mono h).le)
    · left
      rw [← hMk_succ k]
      exact (Nat.succ_le_of_lt hgt).eq_or_lt.elim (fun h => h ▸ le_rfl)
        (fun h => (hMk_mono h).le)
  have hcomp_block : ∀ k : ℕ,
      (lpBlockProj (Mk k) (2 * nk k)).comp (T.comp (lpBlockEmbed (Mk k) (2 * nk k))) =
        αk k • Tk k := fun k => by
    ext u i
    have hsum_app : T (lpBlockEmbed (Mk k) (2 * nk k) u) =
        ∑' j : ℕ, Bk j (lpBlockEmbed (Mk k) (2 * nk k) u) :=
      ((ContinuousLinearMap.apply ℝ X _).map_tsum hBk_summ)
    have hterm : ∀ j : ℕ, j ≠ k → Bk j (lpBlockEmbed (Mk k) (2 * nk k) u) = 0 :=
      fun j hjk => by
        have h0 : lpBlockProj (Mk j) (2 * nk j) (lpBlockEmbed (Mk k) (2 * nk k) u) = 0 := by
          have := DFunLike.congr_fun
            (lpBlockProj_comp_embed_disjoint (hblock_disj k j hjk.symm)) u
          simpa using this
        simp [Bk, h0]
    have hsingle : T (lpBlockEmbed (Mk k) (2 * nk k) u) =
        Bk k (lpBlockEmbed (Mk k) (2 * nk k) u) := by
      rw [hsum_app, tsum_eq_single k hterm]
    change lpBlockProj (Mk k) (2 * nk k) (T (lpBlockEmbed (Mk k) (2 * nk k) u)) i = _
    rw [hsingle]
    have hid1 : lpBlockProj (Mk k) (2 * nk k) (lpBlockEmbed (Mk k) (2 * nk k) u) = u :=
      DFunLike.congr_fun (lpBlockProj_comp_embed (Mk k) (2 * nk k)) u
    have hid2 : ∀ w, lpBlockProj (Mk k) (2 * nk k) (lpBlockEmbed (Mk k) (2 * nk k) w) = w :=
      DFunLike.congr_fun (lpBlockProj_comp_embed (Mk k) (2 * nk k))
    simp [Bk, hid1, hid2]
  -- (4) At `Nk k = Mk k + nk k`:
  --     `kolmogorovWidth (Nk k) T ≥ 4 * (k + 1) * αk k` and
  --     `kolmogorovWidth (2 * Nk k) (T.prodMap T) ≤ 2 * αk k`.
  let Nk : ℕ → ℕ := fun k => Mk k + nk k
  have hkw_lower : ∀ k : ℕ, 4 * ((k : ℝ) + 1) * αk k ≤ kolmogorovWidth (Nk k) T := fun k => by
    have hNk_le : Nk k ≤ nk k + nk k / 10 := by
      have := (hnk_spec k).2; simp only [Nk]; omega
    have h1 := kolmogorovWidth_comp_contraction (Nk k) T
      (lpBlockEmbed (Mk k) (2 * nk k)) (lpBlockProj (Mk k) (2 * nk k))
      (lpBlockEmbed_norm_le _ _) (lpBlockProj_norm_le _ _)
    rw [hcomp_block k, kolmogorovWidth_smul_pos _ _ (hα_pos k)] at h1
    have h2 : 4 * ((k : ℝ) + 1) ≤ kolmogorovWidth (Nk k) (Tk k) :=
      ((hnk_spec k).2.2.trans (hAk_kw k)).trans (kolmogorovWidth_anti hNk_le (Tk k))
    have h3 := mul_le_mul_of_nonneg_left h2 (hα_pos k).le
    linarith
  have hkw_upper : ∀ k : ℕ,
      kolmogorovWidth (2 * Nk k) (T.prodMap T) ≤ 2 * αk k := fun k => by
    -- Split `T = Sinit + Bk k + Stail` where `Sinit = ∑_{j < k} Bk j` lands in `embed 0 (Mk k)`.
    let Sinit : X →L[ℝ] X := ∑ j ∈ Finset.range k, Bk j
    let Stail : X →L[ℝ] X := ∑' j : ℕ, Bk (k + (j + 1))
    have hT_split : T = Sinit + Bk k + Stail := by
      have h1 := (hBk_summ.sum_add_tsum_nat_add (k + 1)).symm
      rw [Finset.sum_range_succ] at h1
      have h2 : (fun j : ℕ => Bk (j + (k + 1))) = fun j : ℕ => Bk (k + (j + 1)) := by
        funext j; congr 1; omega
      rw [h2] at h1
      exact h1
    have hSinit_supp : ∀ x : X,
        Sinit x = lpBlockEmbed 0 (Mk k) (lpBlockProj 0 (Mk k) (Sinit x)) := fun x => by
      have hvanish : ∀ r : ℕ, Mk k ≤ r → (Sinit x) r = 0 := fun r hr => by
        have hsum_r : (Sinit x) r = ∑ j ∈ Finset.range k, (Bk j x) r := by
          have haux : ∀ s : Finset ℕ, ((∑ j ∈ s, Bk j) x) r = ∑ j ∈ s, (Bk j x) r := by
            intro s; classical
            refine Finset.induction_on s rfl fun a t hat ih => ?_
            rw [Finset.sum_insert hat, Finset.sum_insert hat,
              add_apply, lp.coeFn_add, Pi.add_apply, ih]
          exact haux (Finset.range k)
        rw [hsum_r]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hj_end : Mk j + 2 * nk j ≤ Mk k := by
          rw [← hMk_succ j]
          exact (Nat.succ_le_of_lt hj).eq_or_lt.elim (fun h => h ▸ le_rfl)
            (fun h => (hMk_mono h).le)
        have h0 : (lpBlockEmbed (Mk j) (2 * nk j)
            (Tk j (lpBlockProj (Mk j) (2 * nk j) x))) r = 0 := by
          change (if h : Mk j ≤ r ∧ r < Mk j + 2 * nk j then _ else 0) = 0
          rw [dif_neg (by omega)]
        change αk j * (lpBlockEmbed (Mk j) (2 * nk j)
          (Tk j (lpBlockProj (Mk j) (2 * nk j) x))) r = 0
        rw [h0, mul_zero]
      ext r
      by_cases hr : r < Mk k
      · have h0r : 0 ≤ r ∧ r < 0 + Mk k := ⟨Nat.zero_le r, by omega⟩
        change (Sinit x) r = if h : 0 ≤ r ∧ r < 0 + Mk k then
          (Sinit x) (0 + (r - 0)) else 0
        rw [dif_pos h0r]; simp
      · have hge : Mk k ≤ r := by omega
        change (Sinit x) r = if h : 0 ≤ r ∧ r < 0 + Mk k then _ else 0
        rw [hvanish r hge, dif_neg (by omega)]
    -- Build the `2 * Nk k`-dimensional subspace `W ≤ X × X`.
    let Dom := (WithLp 1 (Fin (Mk k) → ℝ) × WithLp 1 (Fin (Mk k) → ℝ)) ×
      WithLp 1 (Fin (2 * nk k) → ℝ)
    let Einit := (lpBlockEmbed 0 (Mk k)).toLinearMap
    let Ek := (lpBlockEmbed (Mk k) (2 * nk k)).toLinearMap
    let Φ : Dom →ₗ[ℝ] X × X :=
      { toFun := fun p =>
          (Einit p.1.1 + Ek p.2, Einit p.1.2 + Ek (Tk k p.2))
        map_add' := fun p q => by
          apply Prod.ext
          · change Einit (p.1.1 + q.1.1) + Ek (p.2 + q.2) =
              (Einit p.1.1 + Ek p.2) + (Einit q.1.1 + Ek q.2)
            simp only [map_add]; abel
          · change Einit (p.1.2 + q.1.2) + Ek (Tk k (p.2 + q.2)) =
              (Einit p.1.2 + Ek (Tk k p.2)) + (Einit q.1.2 + Ek (Tk k q.2))
            simp only [map_add]; abel
        map_smul' := fun c p => by
          apply Prod.ext
          · change Einit (c • p.1.1) + Ek (c • p.2) = c • (Einit p.1.1 + Ek p.2)
            simp only [map_smul, smul_add]
          · change Einit (c • p.1.2) + Ek (Tk k (c • p.2)) =
              c • (Einit p.1.2 + Ek (Tk k p.2))
            simp only [map_smul, smul_add] }
    let Wsub : Submodule ℝ (X × X) := LinearMap.range Φ
    have hDom_fin : Module.finrank ℝ Dom = 2 * Nk k := by
      have hf : ∀ m : ℕ, Module.finrank ℝ (WithLp 1 (Fin m → ℝ)) = m := fun m => by
        rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 1 ℝ (Fin m → ℝ)), Module.finrank_fin_fun]
      simp only [Dom, Module.finrank_prod, hf, Nk]; omega
    have hW_rank : Module.rank ℝ Wsub ≤ (2 * Nk k : ℕ) := by
      refine (rank_range_le Φ).trans ?_
      rw [← Module.finrank_eq_rank, hDom_fin]
    refine kolmogorovWidth_le_of_mem ⟨by linarith [hα_pos k], Wsub, hW_rank, ?_⟩
    rintro _ ⟨⟨x₁, x₂⟩, hx, rfl⟩
    rw [mem_closedBall_zero_iff, Prod.norm_def, sup_le_iff] at hx
    let u₁ := lpBlockProj (Mk k) (2 * nk k) x₁
    let u₂ := lpBlockProj (Mk k) (2 * nk k) x₂
    have hu₁ : ‖u₁‖ ≤ 1 := (lpBlockProj_norm_le _ _ x₁).trans hx.1
    have hu₂ : ‖u₂‖ ≤ 1 := (lpBlockProj_norm_le _ _ x₂).trans hx.2
    let v := αk k • (Tk k u₁ + u₂)
    let w : X × X := Φ ((lpBlockProj 0 (Mk k) (Sinit x₁),
      lpBlockProj 0 (Mk k) (Sinit x₂)), v)
    let r₁ : X := -(αk k • lpBlockEmbed (Mk k) (2 * nk k) u₂) + Stail x₁
    let r₂ : X := αk k • lpBlockEmbed (Mk k) (2 * nk k) u₁ + Stail x₂
    have hTk2 : ∀ u, Tk k (Tk k u) = -u := fun u => by
      have := DFunLike.congr_fun (l1MatrixOp_sq_eq_neg_id ℝ (hAk_sq k)) u
      simpa [Tk] using this
    have hdecomp1 : T x₁ = r₁ + w.1 := by
      have h1 : T x₁ = Sinit x₁ + Bk k x₁ + Stail x₁ := by
        rw [hT_split]; rfl
      rw [h1, hSinit_supp x₁]
      simp only [r₁, w, Φ, v, Bk, Einit, Ek, LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousLinearMap.coe_coe, smul_apply,
        ContinuousLinearMap.comp_apply, map_smul, map_add, smul_add, u₁, u₂]
      abel
    have hdecomp2 : T x₂ = r₂ + w.2 := by
      have h1 : T x₂ = Sinit x₂ + Bk k x₂ + Stail x₂ := by
        rw [hT_split]; rfl
      rw [h1, hSinit_supp x₂]
      simp only [r₂, w, Φ, v, Bk, Einit, Ek, LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousLinearMap.coe_coe, smul_apply,
        ContinuousLinearMap.comp_apply, map_smul, map_add, smul_add, hTk2, map_neg,
        smul_neg, u₁, u₂]
      abel
    have hr₁_norm : ‖r₁‖ ≤ 2 * αk k := by
      have h1 : ‖-(αk k • lpBlockEmbed (Mk k) (2 * nk k) u₂)‖ ≤ αk k := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (hα_pos k)]
        exact mul_le_of_le_one_right (hα_pos k).le ((lpBlockEmbed_norm_le _ _ u₂).trans hu₂)
      have h2 : ‖Stail x₁‖ ≤ αk k / 2 :=
        (Stail.le_opNorm x₁).trans
          ((mul_le_of_le_one_right (norm_nonneg Stail) hx.1).trans (htail_norm k))
      have h3 : ‖r₁‖ ≤ ‖-(αk k • lpBlockEmbed (Mk k) (2 * nk k) u₂)‖ + ‖Stail x₁‖ :=
        norm_add_le _ _
      linarith [hα_pos k]
    have hr₂_norm : ‖r₂‖ ≤ 2 * αk k := by
      have h1 : ‖αk k • lpBlockEmbed (Mk k) (2 * nk k) u₁‖ ≤ αk k := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hα_pos k)]
        exact mul_le_of_le_one_right (hα_pos k).le ((lpBlockEmbed_norm_le _ _ u₁).trans hu₁)
      have h2 : ‖Stail x₂‖ ≤ αk k / 2 :=
        (Stail.le_opNorm x₂).trans
          ((mul_le_of_le_one_right (norm_nonneg Stail) hx.2).trans (htail_norm k))
      have h3 : ‖r₂‖ ≤ ‖αk k • lpBlockEmbed (Mk k) (2 * nk k) u₁‖ + ‖Stail x₂‖ :=
        norm_add_le _ _
      linarith [hα_pos k]
    have h2α : 0 < 2 * αk k := by linarith [hα_pos k]
    let y : X × X := ((2 * αk k)⁻¹ • r₁, (2 * αk k)⁻¹ • r₂)
    have hy : y ∈ closedBall (0 : X × X) 1 := by
      rw [mem_closedBall_zero_iff, Prod.norm_def, sup_le_iff]
      constructor <;>
        (rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h2α), inv_mul_le_iff₀ h2α,
          mul_one]; assumption)
    refine ⟨(2 * αk k) • y, ⟨y, hy, rfl⟩, w, ⟨_, rfl⟩, ?_⟩
    apply Prod.ext
    · change (2 * αk k) • ((2 * αk k)⁻¹ • r₁) + w.1 = T x₁
      rw [smul_inv_smul₀ h2α.ne', hdecomp1]
    · change (2 * αk k) • ((2 * αk k)⁻¹ • r₂) + w.2 = T x₂
      rw [smul_inv_smul₀ h2α.ne', hdecomp2]
  refine ⟨T, hT_compact, fun c hc => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (2 * c))
  refine ⟨Nk k, ?_⟩
  have hlt : (2 : ℝ) < c * (4 * ((k : ℝ) + 1)) := by
    have h1 : 1 < (k : ℝ) * (2 * c) := (div_lt_iff₀ (mul_pos zero_lt_two hc)).mp hk
    nlinarith
  have hmul : 2 * αk k < c * (4 * ((k : ℝ) + 1) * αk k) := by
    have := mul_lt_mul_of_pos_right hlt (hα_pos k)
    linarith
  exact (hkw_upper k).trans_lt
    (hmul.trans_le (mul_le_mul_of_nonneg_left (hkw_lower k) hc.le))

/-- Disproof of Wengenroth's question (MathOverflow #233102): there is no universal constant
`c > 0` satisfying `c · δ_n(T) ≤ δ_{2n}(T × T)` for all Banach spaces `X`, `Y` (real or complex),
all bounded linear operators `T : X →L[𝕜] Y`, and all `n : ℕ`. -/
theorem mathoverflow_233102 :
    ¬ (∃ c : ℝ, 0 < c ∧
      ∀ (𝕜 X Y : Type) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
        [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] (T : X →L[𝕜] Y) (n : ℕ),
        c * kolmogorovWidth n T ≤ kolmogorovWidth (2 * n) (T.prodMap T)) := by
  rintro ⟨c, hc, huniv⟩
  obtain ⟨T, _, hT⟩ := exists_compact_l1_kolmogorovWidth_product_unbounded
  obtain ⟨n, hn⟩ := hT c hc
  have hle := huniv ℝ (lp (fun _ : ℕ => ℝ) 1) (lp (fun _ : ℕ => ℝ) 1) T n
  exact not_le_of_gt hn hle

end Mathoverflow233102

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233102.main) :=
  Mathoverflow233102.mathoverflow_233102
