/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @joewolly (upstream commit aefd039d96b38613643f5fb9042dfd2de9fd0d92).
Proof from @MattGaiser (PR #188818, commit 6248ad4f149f8ec3fef5ae2a75653b5acdf6a04d).
Source: https://github.com/MattGaiser/open-math-agents/blob/6248ad4f149f8ec3fef5ae2a75653b5acdf6a04d/proofs/arxiv-2208.06502.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_arxiv_2208_06502
import Mathlib


/- Copyright (c) Meta Platforms, Inc. and affiliates. Adapted under the Apache License, Version 2.0, from Deicyde/atlas-lean, MathlibExt/Algebra/Lie/LeviDecomposition.lean, revision 035e1808. -/

namespace X1Lssa

open LieAlgebra

local instance (priority := 100) atlasRingLie (R : Type*) [Ring R] : LieRing R := LieRing.ofAssociativeRing

private theorem levi_sum_repr
    {K V ι : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    [Fintype ι] (b : Module.Basis ι K V) (x : V) :
    ∑ i, b.repr x i • b i = x := by
  apply b.repr.injective
  ext j
  simp

private theorem levi_repr_eq_dual
    {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Finite ι] [DecidableEq ι] {B : LinearMap.BilinForm K V}
    (hB : B.Nondegenerate) (b : Module.Basis ι K V) (x : V) (i : ι) :
    b.repr x i = B (B.dualBasis hB b i) x := by
  let _ := Fintype.ofFinite ι
  conv_rhs => rw [← levi_sum_repr b x]
  rw [map_sum]
  simp_rw [map_smul]
  simp_rw [LinearMap.BilinForm.apply_dualBasis_left hB b]
  simp

private noncomputable def leviTraceKernel
    {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [Module.Finite K M] : LieIdeal K L where
  __ := LinearMap.ker (LieModule.traceForm K L M)
  lie_mem := by
    intro x y hy
    change LieModule.traceForm K L M ⁅x, y⁆ = 0
    ext z
    rw [LieModule.traceForm_apply_lie_apply']
    have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hy) (⁅x, z⁆ : L)
    simpa using h

private theorem leviTraceKernel_isSolvable
    {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M] [Module.Finite K M] [LieModule.IsFaithful K L M] :
    LieAlgebra.IsSolvable (leviTraceKernel (K := K) (L := L) (M := M)) := by
  let I := leviTraceKernel (K := K) (L := L) (M := M)
  change LieAlgebra.IsSolvable I
  have htf : LieModule.traceForm K I M = 0 := by
    ext x y
    change LieModule.traceForm K L M x.1 y.1 = 0
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp x.2) y
  let D' := LieAlgebra.derivedSeries K I 1
  have hnil : LieModule.IsNilpotent D' M :=
    LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero htf
  let D : LieIdeal K L := ⁅I, I⁆
  have hnil' (x : D) : IsNilpotent (LieModule.toEnd K D M x) := by
    have hxI : x.1 ∈ I := LieSubmodule.lie_le_left I I x.2
    have hxD' : (⟨x.1, hxI⟩ : I) ∈ LieAlgebra.derivedSeries K I 1 := by
      rw [LieIdeal.derivedSeries_eq_derivedSeriesOfIdeal_comap]
      exact x.2
    let x' : D' := ⟨⟨x.1, hxI⟩, hxD'⟩
    have hx := (LieModule.isNilpotent_iff_forall' (R := K)).mp hnil x'
    change IsNilpotent (LieModule.toEnd K L M x.1)
    change IsNilpotent (LieModule.toEnd K L M x'.1.1) at hx
    simpa [x'] using hx
  let φ := LieModule.toEnd K D M
  have hrange : LieRing.IsNilpotent φ.range := by
    rw [LieAlgebra.isNilpotent_iff_forall (R := K) (L := φ.range)]
    rintro ⟨_, ⟨x, rfl⟩⟩
    apply LieAlgebra.isNilpotent_ad_of_isNilpotent
    exact hnil' x
  let _ : LieRing.IsNilpotent φ.range := hrange
  have hφ : Function.Injective φ.rangeRestrict := by
    intro x y hxy
    apply Subtype.ext
    apply LieModule.IsFaithful.injective_toEnd (R := K) (L := L) (M := M)
    exact congr_arg Subtype.val hxy
  have hD : LieRing.IsNilpotent D := hφ.lieAlgebra_isNilpotent
  let _ : LieRing.IsNilpotent D := hD
  let _ : LieAlgebra.IsSolvable D := inferInstance
  obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable K D
  rw [LieIdeal.derivedSeries_eq_bot_iff (R := K) (L := L) D] at hk
  change LieAlgebra.derivedSeriesOfIdeal K L k ⁅I, I⁆ = ⊥ at hk
  refine LieAlgebra.IsSolvable.mk (R := K) (L := I) (k := k + 1) ?_
  rw [LieIdeal.derivedSeries_eq_bot_iff (R := K) (L := L) I]
  rwa [LieAlgebra.derivedSeriesOfIdeal_add, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero]

private theorem levi_traceForm_nondegenerate
    {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] [LieAlgebra.IsSemisimple K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [Module.Finite K M] [LieModule.IsFaithful K L M] :
    (LieModule.traceForm K L M).Nondegenerate := by
  let I := leviTraceKernel (K := K) (L := L) (M := M)
  have hsolv : LieAlgebra.IsSolvable I := leviTraceKernel_isSolvable
  let _ : LieAlgebra.IsSolvable I := hsolv
  have hI : I = ⊥ := LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable I
  rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot]
  change (I : Submodule K L) = ⊥
  exact congr_arg LieSubmodule.toSubmodule hI

private noncomputable def leviCasimir
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M] [Module.Free K M] [Module.Finite K M]
    (hβ : (LieModule.traceForm K L M).Nondegenerate) : Module.End K M := by
  classical
  let b := Module.Free.chooseBasis K L
  exact ∑ i, LieModule.toEnd K L M (b i) *
    LieModule.toEnd K L M ((LieModule.traceForm K L M).dualBasis hβ b i)

private theorem levi_trace_casimir
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M] [Module.Free K M] [Module.Finite K M]
    (hβ : (LieModule.traceForm K L M).Nondegenerate) :
    LinearMap.trace K M (leviCasimir hβ) = (Module.finrank K L : K) := by
  classical
  let b := Module.Free.chooseBasis K L
  change LinearMap.trace K M (∑ i, LieModule.toEnd K L M (b i) *
    LieModule.toEnd K L M ((LieModule.traceForm K L M).dualBasis hβ b i)) = _
  rw [map_sum]
  simp_rw [Module.End.mul_eq_comp]
  simp_rw [← LieModule.traceForm_apply_apply]
  simp_rw [LinearMap.BilinForm.apply_dualBasis_right hβ
    (LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm K L M)) b]
  simp [Module.finrank_eq_card_basis b]

private theorem levi_lie_dualBasis
    {K L M ι : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [Fintype ι] [DecidableEq ι]
    (hβ : (LieModule.traceForm K L M).Nondegenerate)
    (b : Module.Basis ι K L) (x : L) (i : ι) :
    ⁅x, (LieModule.traceForm K L M).dualBasis hβ b i⁆ =
      -∑ j, b.repr ⁅x, b j⁆ i •
        (LieModule.traceForm K L M).dualBasis hβ b j := by
  let d := (LieModule.traceForm K L M).dualBasis hβ b
  apply d.repr.injective
  ext j
  rw [LinearMap.BilinForm.dualBasis_repr_apply]
  rw [LieModule.traceForm_apply_lie_apply']
  rw [← levi_repr_eq_dual hβ b ⁅x, b j⁆ i]
  simp [d, Finsupp.single_apply]

private theorem levi_casimir_commute
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M] [Module.Free K M] [Module.Finite K M]
    (hβ : (LieModule.traceForm K L M).Nondegenerate) (x : L) :
    Commute (leviCasimir hβ) (LieModule.toEnd K L M x) := by
  classical
  let b := Module.Free.chooseBasis K L
  let d := (LieModule.traceForm K L M).dualBasis hβ b
  let ρ := LieModule.toEnd K L M
  change Commute (∑ i, ρ (b i) * ρ (d i)) (ρ x)
  rw [commute_iff_eq]
  rw [← sub_eq_zero]
  calc
    (∑ i, ρ (b i) * ρ (d i)) * ρ x - ρ x * (∑ i, ρ (b i) * ρ (d i)) =
        -(∑ i, (ρ ⁅x, b i⁆ * ρ (d i) + ρ (b i) * ρ ⁅x, d i⁆)) := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
            ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [LieHom.map_lie ρ, LieHom.map_lie ρ, Ring.lie_def, Ring.lie_def]
          noncomm_ring
    _ = 0 := by
      have hxb (i) : ρ ⁅x, b i⁆ =
          ∑ j, b.repr ⁅x, b i⁆ j • ρ (b j) := by
        conv_lhs => rw [← levi_sum_repr b ⁅x, b i⁆]
        rw [map_sum]
        simp_rw [map_smul]
      have hxd (i) : ρ ⁅x, d i⁆ =
          -∑ j, b.repr ⁅x, b j⁆ i • ρ (d j) := by
        rw [levi_lie_dualBasis hβ b x i]
        rw [map_neg, map_sum]
        simp_rw [map_smul]
        rfl
      rw [Finset.sum_add_distrib]
      simp_rw [hxb, hxd]
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
        mul_neg, Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      simp

private theorem levi_casimir_range_le
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M] [Module.Free K M] [Module.Finite K M]
    (hβ : (LieModule.traceForm K L M).Nondegenerate) (W : Submodule K M)
    (hW : ∀ (x : L) (m : M), LieModule.toEnd K L M x m ∈ W) :
    LinearMap.range (leviCasimir hβ) ≤ W := by
  classical
  rintro _ ⟨m, rfl⟩
  let b := Module.Free.chooseBasis K L
  let d := (LieModule.traceForm K L M).dualBasis hβ b
  change (∑ i, LieModule.toEnd K L M (b i) * LieModule.toEnd K L M (d i)) m ∈ W
  rw [LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i _
  rw [Module.End.mul_apply]
  exact hW (b i) _

private theorem levi_isKilling_killingCompl
    {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] [LieAlgebra.IsSemisimple K L] (I : LieIdeal K L) :
    LieAlgebra.IsKilling K I.killingCompl := by
  let _ : LieAlgebra.IsKilling K L := inferInstance
  let H := I.killingCompl
  have hcompl : IsCompl I H := I.isCompl_killingCompl
  have hB := LieAlgebra.IsKilling.killingForm_nondegenerate K L
  have hrefl := (LieModule.traceForm_isSymm K L L).isRefl
  have horth : (killingForm K L).orthogonal H.toSubmodule = I.toSubmodule := by
    change (killingForm K L).orthogonal
      ((killingForm K L).orthogonal I.toSubmodule) = I.toSubmodule
    exact LinearMap.BilinForm.orthogonal_orthogonal hB hrefl I.toSubmodule
  have hdisj : Disjoint H.toSubmodule
      ((killingForm K L).orthogonal H.toSubmodule) := by
    rw [horth]
    exact LieSubmodule.disjoint_toSubmodule.mpr hcompl.disjoint.symm
  have hres : ((killingForm K L).restrict H.toSubmodule).Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_restrict_of_disjoint_orthogonal
      (killingForm K L) hrefl hdisj
  have hk : (killingForm K H).Nondegenerate := by
    rw [LieIdeal.killingForm_eq]
    exact hres
  refine LieAlgebra.IsKilling.mk ?_
  rw [eq_bot_iff]
  intro x hx
  rw [LieSubmodule.mem_bot]
  apply hk.2 x
  intro y
  exact (LieIdeal.mem_killingCompl K H ⊤).mp hx y (LieSubmodule.mem_top y)

private theorem levi_isFaithful_killingCompl_ker
    {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] [LieAlgebra.IsSemisimple K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] :
    LieModule.IsFaithful K (LieModule.ker K L M).killingCompl M := by
  let I := LieModule.ker K L M
  let H := I.killingCompl
  let _ : LieAlgebra.IsKilling K L := inferInstance
  have hcompl : IsCompl I H := I.isCompl_killingCompl
  refine ⟨?_⟩
  intro x y hxy
  apply Subtype.ext
  change LieModule.toEnd K L M x.1 = LieModule.toEnd K L M y.1 at hxy
  have hker : x.1 - y.1 ∈ I := by
    change LieModule.toEnd K L M (x.1 - y.1) = 0
    rw [map_sub, sub_eq_zero]
    exact hxy
  have hH : x.1 - y.1 ∈ H := H.sub_mem x.2 y.2
  have hz : x.1 - y.1 ∈ I ⊓ H := ⟨hker, hH⟩
  rw [hcompl.inf_eq_bot] at hz
  change x.1 - y.1 = 0 at hz
  exact sub_eq_zero.mp hz

private theorem levi_lie_top_eq_top
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [LieAlgebra.IsSemisimple K L] :
    ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ = ⊤ := by
  apply top_unique
  calc
    (⊤ : LieIdeal K L) = sSup {I : LieIdeal K L | IsAtom I} :=
      LieAlgebra.IsSemisimple.sSup_atoms_eq_top.symm
    _ ≤ ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ := by
      apply sSup_le
      intro I hI
      rw [← lie_eq_self_of_isAtom_of_nonabelian I hI
        (LieAlgebra.IsSemisimple.non_abelian_of_isAtom I hI)]
      exact LieSubmodule.mono_lie le_top le_top

private theorem levi_codim_one_action_mem
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieAlgebra.IsSemisimple K L] [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] [Module.Finite K M]
    (W : LieSubmodule K L M) (hW : Module.finrank K (M ⧸ W) = 1) :
    ∀ (x : L) (m : M), ⁅x, m⁆ ∈ W := by
  let Q := M ⧸ W
  have hendcomm (f g : Module.End K Q) : Commute f g := by
    obtain ⟨a, ha, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hW f
    obtain ⟨b, hb, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hW g
    rw [ha, hb]
    ext q
    simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
    rw [mul_comm]
  have hbracket (x y : L) : LieModule.toEnd K L Q ⁅x, y⁆ = 0 := by
    rw [LieHom.map_lie, Ring.lie_def, (hendcomm _ _).eq, sub_self]
  have hle : ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ ≤ LieModule.ker K L Q := by
    rw [LieSubmodule.lie_le_iff]
    intro x _ y _
    change LieModule.toEnd K L Q ⁅x, y⁆ = 0
    exact hbracket x y
  have hker : LieModule.ker K L Q = ⊤ := by
    apply top_unique
    rw [← levi_lie_top_eq_top]
    exact hle
  intro x m
  apply (LieSubmodule.Quotient.mk_eq_zero W).mp
  rw [LieModuleHom.map_lie]
  have hx : x ∈ LieModule.ker K L Q := by
    rw [hker]
    exact LieSubmodule.mem_top x
  change LieModule.toEnd K L Q x ((LieSubmodule.Quotient.mk' W) m) = 0
  change LieModule.toEnd K L Q x = 0 at hx
  rw [hx]
  rfl

private theorem levi_exists_isCompl_of_trivial_action
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (htriv : ∀ (x : L) (m : M), ⁅x, m⁆ = 0) (W : LieSubmodule K L M) :
    ∃ U : LieSubmodule K L M, IsCompl W U := by
  obtain ⟨U, hU⟩ := W.toSubmodule.exists_isCompl
  let U' : LieSubmodule K L M :=
    { __ := U
      lie_mem := by
        intro x m _
        rw [htriv]
        exact zero_mem U }
  exact ⟨U', LieSubmodule.isCompl_toSubmodule.mp hU⟩

private def leviZeroFitting
    {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (c : Module.End K M)
    (hc : ∀ x : L, Commute c (LieModule.toEnd K L M x)) : LieSubmodule K L M where
  __ := c.maxGenEigenspace 0
  lie_mem := by
    intro x m hm
    exact Module.End.mapsTo_maxGenEigenspace_of_comm (hc x) 0 hm

private theorem levi_finrank_quotient_comap
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [Module.Finite K M] (V W : LieSubmodule K L M) (hVW : V ⊔ W = ⊤) :
    Module.finrank K (V ⧸ W.comap V.incl) = Module.finrank K (M ⧸ W) := by
  change Module.finrank K (V ⧸ (W.comap V.incl).toSubmodule) =
    Module.finrank K (M ⧸ W.toSubmodule)
  let f : V →ₗ[K] M ⧸ W := W.toSubmodule.mkQ.comp V.toSubmodule.subtype
  have hker : LinearMap.ker f = (W.comap V.incl).toSubmodule := by
    ext v
    simp [f]
  have hsurj : Function.Surjective f := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ m =>
      have hm : m ∈ V ⊔ W := by
        rw [hVW]
        exact LieSubmodule.mem_top m
      rw [LieSubmodule.mem_sup] at hm
      obtain ⟨v, hv, w, hw, rfl⟩ := hm
      refine ⟨⟨v, hv⟩, ?_⟩
      change LieSubmodule.Quotient.mk (N := W) v =
        LieSubmodule.Quotient.mk (N := W) (v + w)
      apply (Submodule.Quotient.eq W.toSubmodule).2
      have hw' : w ∈ W.toSubmodule := hw
      simpa only [sub_add_cancel_left, neg_mem_iff] using hw'
  calc
    Module.finrank K (V ⧸ (W.comap V.incl).toSubmodule) =
        Module.finrank K (V ⧸ LinearMap.ker f) := by rw [hker]
    _ = Module.finrank K (LinearMap.range f) := f.quotKerEquivRange.finrank_eq
    _ = Module.finrank K (M ⧸ W) := by
      exact (LinearEquiv.ofTop (LinearMap.range f)
        (LinearMap.range_eq_top.mpr hsurj)).finrank_eq

private theorem levi_isCompl_map_of_isCompl_comap
    {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (V W : LieSubmodule K L M) (hVW : V ⊔ W = ⊤)
    (U : LieSubmodule K L V) (hU : IsCompl (W.comap V.incl) U) :
    IsCompl W (U.map V.incl) := by
  constructor
  · rw [disjoint_iff]
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hxW, hxU⟩ := hx
    change x ∈ U.toSubmodule.map V.toSubmodule.subtype at hxU
    rw [Submodule.mem_map] at hxU
    obtain ⟨u, hu, rfl⟩ := hxU
    have huW : u ∈ W.comap V.incl := hxW
    have hu0 : u ∈ (W.comap V.incl) ⊓ U := ⟨huW, hu⟩
    rw [hU.inf_eq_bot] at hu0
    change u = 0 at hu0
    change (u.1 : M) = 0
    exact congr_arg Subtype.val hu0
  · rw [codisjoint_iff]
    apply top_unique
    intro x _
    have hx : x ∈ V ⊔ W := by
      rw [hVW]
      exact LieSubmodule.mem_top x
    rw [LieSubmodule.mem_sup] at hx
    obtain ⟨v, hv, w, hw, rfl⟩ := hx
    let v' : V := ⟨v, hv⟩
    have hv' : v' ∈ (W.comap V.incl) ⊔ U := by
      rw [hU.sup_eq_top]
      exact LieSubmodule.mem_top v'
    rw [LieSubmodule.mem_sup] at hv'
    obtain ⟨a, ha, b, hb, hab⟩ := hv'
    rw [LieSubmodule.mem_sup]
    refine ⟨a.1 + w, W.add_mem ha hw, b.1, ?_, ?_⟩
    · exact LieSubmodule.mem_map_of_mem hb
    · apply_fun Subtype.val at hab
      dsimp [v'] at hab
      rw [← hab]
      abel

private theorem levi_codim_one_complement_aux
    (n : ℕ) {K L M : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [Module.Finite K L] [LieAlgebra.IsSemisimple K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [Module.Finite K M] (W : LieSubmodule K L M)
    (hquot : Module.finrank K (M ⧸ W) = 1) (_hlt : Module.finrank K W < n) :
    ∃ U : LieSubmodule K L M, IsCompl W U := by
  classical
  let I := LieModule.ker K L M
  let H := I.killingCompl
  let _ : LieAlgebra.IsKilling K L := inferInstance
  have hcompl : IsCompl I H := I.isCompl_killingCompl
  have hHkilling : LieAlgebra.IsKilling K H := levi_isKilling_killingCompl I
  let _ : LieAlgebra.IsKilling K H := hHkilling
  let _ : LieAlgebra.IsSemisimple K H := inferInstance
  by_cases hH0 : Module.finrank K H = 0
  · have hHbot : H = ⊥ := by
      rw [← LieSubmodule.toSubmodule_inj]
      exact Submodule.finrank_eq_zero.mp hH0
    have hItop : I = ⊤ := by
      have hs := hcompl.sup_eq_top
      rwa [hHbot, sup_bot_eq] at hs
    apply levi_exists_isCompl_of_trivial_action (W := W)
    intro x m
    have hx : x ∈ I := by
      rw [hItop]
      exact LieSubmodule.mem_top x
    change LieModule.toEnd K L M x = 0 at hx
    change LieModule.toEnd K L M x m = 0
    rw [hx]
    rfl
  · have hfaithful : LieModule.IsFaithful K H M :=
      levi_isFaithful_killingCompl_ker
    let _ : LieModule.IsFaithful K H M := hfaithful
    have hβ : (LieModule.traceForm K H M).Nondegenerate :=
      levi_traceForm_nondegenerate
    let c := leviCasimir hβ
    have hcL (x : L) : Commute c (LieModule.toEnd K L M x) := by
      have hx : x ∈ I ⊔ H := by
        rw [hcompl.sup_eq_top]
        exact LieSubmodule.mem_top x
      rw [LieSubmodule.mem_sup] at hx
      obtain ⟨i, hi, h, hh, rfl⟩ := hx
      have hi0 : LieModule.toEnd K L M i = 0 := by
        exact hi
      have hch := levi_casimir_commute hβ (⟨h, hh⟩ : H)
      change Commute c (LieModule.toEnd K L M h) at hch
      rw [map_add, hi0, zero_add]
      exact hch
    let V := leviZeroFitting c hcL
    let P := ⨅ k : ℕ, LinearMap.range (c ^ k)
    have hV : V.toSubmodule = ⨆ k : ℕ, LinearMap.ker (c ^ k) := by
      change c.maxGenEigenspace 0 = _
      rw [← Module.End.iSup_genEigenspace_eq]
      simp_rw [Module.End.genEigenspace_zero_nat]
    have hVP : IsCompl V.toSubmodule P := by
      rw [hV]
      exact LinearMap.isCompl_iSup_ker_pow_iInf_range_pow c
    have haction := levi_codim_one_action_mem W hquot
    have hcW : LinearMap.range c ≤ W.toSubmodule := by
      apply levi_casimir_range_le hβ W.toSubmodule
      intro x m
      exact haction x.1 m
    have hPW : P ≤ W.toSubmodule := by
      calc
        P ≤ LinearMap.range (c ^ 1) := iInf_le _ 1
        _ = LinearMap.range c := by rw [pow_one]
        _ ≤ W.toSubmodule := hcW
    have hPne : P ≠ ⊥ := by
      intro hP
      have hVtop : V.toSubmodule = ⊤ := by
        have hs := hVP.sup_eq_top
        rwa [hP, sup_bot_eq] at hs
      have hpoint : ∀ m : M, ∃ k : ℕ, (c ^ k) m = 0 := by
        intro m
        have hm : m ∈ c.maxGenEigenspace 0 := by
          change m ∈ V.toSubmodule
          rw [hVtop]
          exact Submodule.mem_top
        simpa using (Module.End.mem_maxGenEigenspace c 0 m).mp hm
      have hnil : IsNilpotent c :=
        ((LinearMap.charpoly_nilpotent_tfae c).out 2 0).mp hpoint
      have htrace0 : LinearMap.trace K M c = 0 :=
        (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
      rw [levi_trace_casimir hβ] at htrace0
      exact (Nat.cast_ne_zero.mpr hH0) htrace0
    have hVWsub : V.toSubmodule ⊔ W.toSubmodule = ⊤ := by
      apply top_unique
      rw [← hVP.sup_eq_top]
      exact sup_le_sup le_rfl hPW
    have hVW : V ⊔ W = ⊤ := by
      rw [← LieSubmodule.toSubmodule_inj]
      exact hVWsub
    have hInfLt : V.toSubmodule ⊓ W.toSubmodule < W.toSubmodule := by
      refine lt_of_le_of_ne inf_le_right ?_
      intro heq
      have hWV : W.toSubmodule ≤ V.toSubmodule := by
        rw [← heq]
        exact inf_le_left
      have hPV : P ≤ V.toSubmodule := hPW.trans hWV
      apply hPne
      rw [← le_bot_iff, ← hVP.inf_eq_bot]
      exact le_inf hPV le_rfl
    let W' := W.comap V.incl
    have hmapW' : W'.map V.incl = V ⊓ W := by
      ext x
      constructor
      · intro hx
        rw [LieSubmodule.mem_map] at hx
        obtain ⟨w, hw, rfl⟩ := hx
        exact ⟨w.2, hw⟩
      · rintro ⟨hxV, hxW⟩
        exact LieSubmodule.mem_map_of_mem (m := (⟨x, hxV⟩ : V)) hxW
    have hfinW' : Module.finrank K W' = Module.finrank K ↑(V ⊓ W) := by
      rw [← hmapW']
      exact (LieSubmodule.equivMapOfInjective W' V.injective_incl).toLinearEquiv.finrank_eq
    have hlt' : Module.finrank K W' < Module.finrank K W := by
      rw [hfinW']
      exact Submodule.finrank_lt_finrank_of_lt hInfLt
    have hquot' : Module.finrank K (V ⧸ W') = 1 := by
      rw [levi_finrank_quotient_comap V W hVW]
      exact hquot
    obtain ⟨U, hU⟩ := levi_codim_one_complement_aux (Module.finrank K W) W' hquot' hlt'
    exact ⟨U.map V.incl, levi_isCompl_map_of_isCompl_comap V W hVW U hU⟩
termination_by n
decreasing_by exact _hlt

theorem codim_one_complement
    {K L M : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [Module.Finite K L] [LieAlgebra.IsSemisimple K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [Module.Finite K M] (W : LieSubmodule K L M)
    (hquot : Module.finrank K (M ⧸ W) = 1) :
    ∃ U : LieSubmodule K L M, IsCompl W U :=
  levi_codim_one_complement_aux (Module.finrank K W + 1) W hquot (Nat.lt_succ_self _)


end X1Lssa

namespace X1Lssa

open LieAlgebra LinearMap Module

local instance (priority := 100) affineRingLie (R : Type*) [Ring R] : LieRing R := LieRing.ofAssociativeRing

noncomputable def affine_action {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V]
    (r : L →ₗ[ℂ] Module.End ℂ V) (f : L →ₗ[ℂ] V)
    (hr : ∀ x y, r ⁅x,y⁆ = r x * r y - r y * r x)
    (hf : ∀ x y, f ⁅x,y⁆ = r x (f y) - r y (f x)) :
    L →ₗ⁅ℂ⁆ Module.End ℂ (V × ℂ) where
  toFun x := (((r x).comp (fst ℂ V ℂ) + (snd ℂ V ℂ).smulRight (f x)).prod 0)
  map_add' x y := by ext z <;> simp [smul_add]
  map_smul' c x := by ext z <;> simp [smul_comm]
  map_lie' {x y} := by
    ext z <;> simp [Ring.lie_def,hr,hf,smul_sub]

theorem whitehead {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [IsSemisimple ℂ L] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (r : L →ₗ[ℂ] Module.End ℂ V) (f : L →ₗ[ℂ] V)
    (hr : ∀ x y, r ⁅x,y⁆ = r x * r y - r y * r x)
    (hf : ∀ x y, f ⁅x,y⁆ = r x (f y) - r y (f x)) : ∃ u : V, ∀ x, r x u = f x := by
  classical
  let A := affine_action r f hr hf
  let := LieRingModule.compLieHom (V × ℂ) A
  let := LieModule.compLieHom (V × ℂ) A
  let W : LieSubmodule ℂ L (V × ℂ) := {
    __ := (snd ℂ V ℂ).ker
    lie_mem := by intro x y hy; rfl }
  have one : finrank ℂ ((V × ℂ) ⧸ W) = 1 := by
    have H := ((snd ℂ V ℂ).quotKerEquivOfSurjective (fun t => ⟨(0,t),rfl⟩)).finrank_eq
    change finrank ℂ ((V × ℂ) ⧸ (snd ℂ V ℂ).ker) = 1
    simpa using H
  obtain ⟨U,hU⟩ := codim_one_complement W one
  have top : W.toSubmodule ⊔ U.toSubmodule = ⊤ := by
    rw [← LieSubmodule.sup_toSubmodule,hU.sup_eq_top]; rfl
  have full : ((0 : V), (1 : ℂ)) ∈ W.toSubmodule ⊔ U.toSubmodule := by rw [top]; trivial
  obtain ⟨w,hw,u,hu,ww⟩ := Submodule.mem_sup.mp full
  have wz : w.2 = 0 := hw
  have uz : u.2 = 1 := by simpa [wz] using congrArg Prod.snd ww
  refine ⟨-u.1,fun x => ?_⟩
  have hWU : ⁅x,u⁆ ∈ W ⊓ U := ⟨rfl,U.lie_mem hu⟩
  rw [hU.inf_eq_bot] at hWU
  have zero : ⁅x,u⁆ = 0 := hWU
  have H := congrArg Prod.fst zero
  change r x u.1 + u.2 • f x = 0 at H
  rw [uz,one_smul] at H
  rw [map_neg]
  exact neg_eq_of_add_eq_zero_left ((add_comm _ _).trans H)

end X1Lssa

namespace X1Lssa

open LieAlgebra LieAlgebra.SpecialLinear LinearMap Module Matrix

local instance (priority := 100) matrixRingLie (R : Type*) [Ring R] : LieRing R := LieRing.ofAssociativeRing

theorem sl_killing (n : ℕ) (hn : 0 < n) : IsKilling ℂ (sl (Fin n) ℂ) := by
  classical
  let N := Fin n → ℂ
  let S := sl (Fin n) ℂ
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have equiv (x : S) : LieModule.toEnd ℂ S N x = Matrix.toLin' x.val := by ext v; rfl
  let : LieModule.IsFaithful ℂ S N := by
    constructor
    intro x y h
    apply Subtype.ext
    apply Matrix.toLin'.injective
    rwa [← equiv,← equiv]
  let : LieModule.IsIrreducible ℂ S N := by
    apply LieModule.IsIrreducible.mk
    intro U hu
    obtain ⟨v,hv,hv0⟩ := (Submodule.ne_bot_iff U.toSubmodule).1 (fun e => hu (LieSubmodule.toSubmodule_injective e))
    obtain ⟨i,hi⟩ : ∃ i : Fin n, v i ≠ 0 := by
      by_contra! hz
      apply hv0
      ext j
      exact hz j
    apply top_unique
    intro z _
    let M : Matrix (Fin n) (Fin n) ℂ := fun a b => if b = i then z a / v i else 0
    let c : ℂ := M.trace / (n : ℂ)
    have nc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have ht : (M - c • 1).trace = 0 := by simp [c, Matrix.trace_one]; field_simp ; ring
    let X : S := ⟨M - c • 1,ht⟩
    have hX : (M - c • 1) *ᵥ v ∈ U := U.lie_mem (x := X) hv
    have hZ : M *ᵥ v = z := by
      ext j
      simp [Matrix.mulVec,dotProduct,M,ite_mul,hi]
    rw [sub_mulVec,smul_mulVec,one_mulVec,hZ] at hX
    simpa using U.add_mem hX (U.smul_mem c hv)
  let : HasTrivialRadical ℂ S := hasTrivialRadical_of_isIrreducible_of_isFaithful ℂ S N (by
    intro x
    rw [equiv,Matrix.trace_toLin'_eq]
    exact x.property)
  infer_instance

theorem killing_prod {A B : Type*} [LieRing A] [LieAlgebra ℂ A] [FiniteDimensional ℂ A]
    [LieRing B] [LieAlgebra ℂ B] [FiniteDimensional ℂ B] [IsKilling ℂ A] [IsKilling ℂ B] :
    IsKilling ℂ (A × B) := by
  have form (a c : A) (b d : B) : killingForm ℂ (A × B) (a,b) (c,d) =
      killingForm ℂ A a c + killingForm ℂ B b d := by
    simp only [killingForm,LieModule.traceForm_apply_apply]
    exact LinearMap.trace_prodMap' ((ad ℂ A a).comp (ad ℂ A c)) ((ad ℂ B b).comp (ad ℂ B d))
  constructor
  apply eq_bot_iff.mpr
  rintro ⟨a,b⟩ hx
  have H := (LieIdeal.mem_killingCompl ℂ _ ⊤).1 hx
  have ha : a = 0 := (IsKilling.killingForm_nondegenerate ℂ A).2 a fun c => by
    simpa [form] using H (c,0) (LieSubmodule.mem_top _)
  have hb : b = 0 := (IsKilling.killingForm_nondegenerate ℂ B).2 b fun d => by
    simpa [form] using H (0,d) (LieSubmodule.mem_top _)
  simp [ha,hb]

end X1Lssa

namespace X1Lssa

open LinearMap Module Polynomial

variable {E O : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup O] [Module ℂ O] [FiniteDimensional ℂ O]

omit [FiniteDimensional ℂ E] in
theorem trace_recurrence (L R A : Module.End ℂ E) (j : ℕ) :
    trace ℂ E ((L * R - R * A) * R ^ j) = trace ℂ E ((L - A) * R ^ (j+1)) := by
  rw [sub_mul,sub_mul,map_sub,map_sub]
  congr 1
  · rw [mul_assoc,← pow_succ']
  · rw [mul_assoc,trace_mul_comm ℂ R, mul_assoc,← pow_succ]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ O] in
theorem equal_trace_powers {I : Type*} (prod : I → I → I)
    (l r : I → Module.End ℂ E) (l' r' : I → Module.End ℂ O)
    (he : ∀ x v, r (prod x v) = l x * r v - r v * (l x - r x))
    (ho : ∀ x v, r' (prod x v) = l' x * r' v - r' v * (l' x - r' x))
    (h : ∀ x, trace ℂ E (r x) = trace ℂ O (r' x)) (v : I) (k : ℕ) :
    trace ℂ E (r v ^ (k+1)) = trace ℂ O (r' v ^ (k+1)) := by
  have aux (j : ℕ) (x : I) : trace ℂ E (r x * r v ^ j) = trace ℂ O (r' x * r' v ^ j) := by
    induction j generalizing x with
    | zero => simpa using h x
    | succ j ih =>
      have H := ih (prod x v)
      rwa [he,ho,trace_recurrence,trace_recurrence,sub_sub_cancel,sub_sub_cancel] at H
  simpa [pow_succ'] using aux k v

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ O] in
theorem trace_poly_times (A : Module.End ℂ E) (B : Module.End ℂ O)
    (h : ∀ k : ℕ, trace ℂ E (A ^ (k+1)) = trace ℂ O (B ^ (k+1))) (p : ℂ[X]) :
    trace ℂ E (aeval A p * A) = trace ℂ O (aeval B p * B) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_mul,hp,hq]
  | monomial n c =>
    simp only [aeval_monomial,← Algebra.smul_def,smul_mul_assoc,← pow_succ,map_smul]
    rw [h]

theorem poly_idp {V : Type*} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V)
    (F p : ℂ[X]) (hdiv : F ∣ p*p-p) (hf : aeval T F = 0) : IsIdempotentElem (aeval T p) := by
  obtain ⟨u,hu⟩ := hdiv
  have HH := congrArg (aeval T) hu
  change aeval T p * aeval T p = aeval T p
  simpa [hf,sub_eq_zero] using HH

set_option maxHeartbeats 600000 in
theorem fixing_dimension (A : Module.End ℂ E) (B : Module.End ℂ O)
    (h : ∀ k : ℕ, trace ℂ E (A ^ (k+1)) = trace ℂ O (B ^ (k+1)))
    (S : Submodule ℂ E) (hS : ∀ x ∈ S, A x = x) : finrank ℂ S ≤ finrank ℂ O := by
  classical
  let F : ℂ[X] := A.charpoly * B.charpoly * (X - 1)
  have hF : F ≠ 0 := mul_ne_zero (mul_ne_zero A.charpoly_monic.ne_zero B.charpoly_monic.ne_zero) (by simpa using X_sub_C_ne_zero (1 : ℂ))
  let k := F.rootMultiplicity 0
  obtain ⟨g,hg,hg'⟩ := F.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hF 0
  change F = (X - C 0) ^ k * g at hg
  simp only [map_zero,sub_zero] at hg hg'
  have hone : g.eval 1 = 0 := by
    have H := congrArg (eval 1) hg
    simpa [F] using H.symm
  have cop : IsCoprime ((X : ℂ[X]) ^ (k+1)) g :=
    (irreducible_X.coprime_iff_not_dvd.mpr hg').pow_left
  obtain ⟨a,b,hab⟩ := cop
  let p : ℂ[X] := a * X ^ (k+1)
  have hp : p + b*g = 1 := hab
  have hp1 : p.eval 1 = 1 := by simpa [hone] using congrArg (eval 1) hp
  have hdiv : F ∣ p*p-p := by
    refine ⟨-(a*b*X),?_⟩
    calc
      p*p-p = p*(p-1) := by ring
      _ = p*(-(b*g)) := by rw [show p - 1 = -(b*g) by linear_combination hp]
      _ = _ := by rw [hg]; dsimp [p]; rw [pow_succ]; ring
  have hA : IsIdempotentElem (aeval A p) := poly_idp A F p hdiv (by simp [F,LinearMap.aeval_self_charpoly])
  have hB : IsIdempotentElem (aeval B p) := poly_idp B F p hdiv (by simp [F,LinearMap.aeval_self_charpoly])
  have tr : trace ℂ E (aeval A p) = trace ℂ O (aeval B p) := by
    have ht := trace_poly_times A B h (a * X ^ k)
    simp only [map_mul,map_pow,aeval_X] at ht
    simpa only [p,map_mul,map_pow,aeval_X,pow_succ,mul_assoc] using ht
  rw [hA.isProj_range.trace,hB.isProj_range.trace] at tr
  have same : finrank ℂ (range (aeval A p)) = finrank ℂ (range (aeval B p)) := by exact_mod_cast tr
  have sub : S ≤ range (aeval A p) := by
    intro x hx
    refine ⟨x,?_⟩
    have xx : A x = (1 : ℂ) • x := by simpa using hS x hx
    simpa [hp1] using (Module.End.aeval_apply_of_mem_apply_eq_smul (p := p) xx)
  exact (Submodule.finrank_mono sub).trans (same.trans_le (Submodule.finrank_le _))

end X1Lssa

namespace X1Lssa

open OMA.S_arxiv_2208_06502 Matrix LinearMap Module
open scoped BigOperators

abbrev Mat (a b : ℕ) := Matrix (Fin a) (Fin b) ℂ

def gradeSubmodule (m n : ℕ) (a : ZMod 2) : Submodule ℂ (SpecialLinear m n) where
  carrier := {x | Homogeneous a x.val}
  zero_mem' := by intro i j h; rfl
  add_mem' {x y} hx hy := by
    intro i j h
    change x.val i j + y.val i j = 0
    rw [hx i j h,hy i j h,add_zero]
  smul_mem' r x hx := by
    intro i j h
    change r * x.val i j = 0
    rw [hx i j h,mul_zero]

def graded (m n : ℕ) (a : ZMod 2) : Type := gradeSubmodule m n a

instance (m n : ℕ) (a : ZMod 2) : AddCommGroup (graded m n a) :=
  inferInstanceAs (AddCommGroup (gradeSubmodule m n a))

instance (m n : ℕ) (a : ZMod 2) : Module ℂ (graded m n a) :=
  inferInstanceAs (Module ℂ (gradeSubmodule m n a))

instance (m n : ℕ) (a : ZMod 2) : Module.Finite ℂ (graded m n a) :=
  inferInstanceAs (Module.Finite ℂ (gradeSubmodule m n a))

abbrev Even (m n : ℕ) := graded m n 0
abbrev Odd (m n : ℕ) := graded m n 1

variable {m n : ℕ}

theorem even_blocks (x : Even m n) :
    Matrix.fromBlocks x.val.val.toBlocks₁₁ 0 0 x.val.val.toBlocks₂₂ = x.val.val := by
  ext (i|i) (j|j)
  · rfl
  · exact (x.property (.inl i) (.inr j) (by dsimp only [indexParity]; decide)).symm
  · exact (x.property (.inr i) (.inl j) (by dsimp only [indexParity]; decide)).symm
  · rfl

theorem odd_blocks (x : Odd m n) :
    Matrix.fromBlocks 0 x.val.val.toBlocks₁₂ x.val.val.toBlocks₂₁ 0 = x.val.val := by
  ext (i|i) (j|j)
  · exact (x.property (.inl i) (.inl j) (by dsimp only [indexParity]; decide)).symm
  · rfl
  · rfl
  · exact (x.property (.inr i) (.inr j) (by dsimp only [indexParity]; decide)).symm

theorem supertrace_fromBlocks (A : Mat m m) (B : Mat m n) (C : Mat n m) (D : Mat n n) :
    supertrace m n (fromBlocks A B C D) = A.trace - D.trace := rfl

def diagonal (A : Mat m m) (D : Mat n n) (h : A.trace = D.trace) : Even m n :=
  ⟨⟨fromBlocks A 0 0 D,by change A.trace - D.trace = 0; exact sub_eq_zero.mpr h⟩,by
    intro i j h
    rcases i with i|i <;> rcases j with j|j
    · exact (h (by rfl)).elim
    · rfl
    · rfl
    · exact (h (by dsimp only [indexParity]; decide)).elim⟩

def offdiag (B : Mat m n) (C : Mat n m) : Odd m n :=
  ⟨⟨fromBlocks 0 B C 0,by change (0 : Mat m m).trace - (0 : Mat n n).trace = 0; simp⟩,by
    intro i j h
    rcases i with i|i <;> rcases j with j|j
    · rfl
    · exact (h (by rfl)).elim
    · exact (h (by rfl)).elim
    · rfl⟩

structure GProduct (m n : ℕ) where
  op : SpecialLinear m n →ₗ[ℂ] SpecialLinear m n →ₗ[ℂ] SpecialLinear m n
  closed (a b : ZMod 2) (x y : SpecialLinear m n) (hx : Homogeneous a x.val)
      (hy : Homogeneous b y.val) : Homogeneous (a+b) (op x y).val
  skew (a b : ZMod 2) (x y : SpecialLinear m n) (hx : Homogeneous a x.val)
      (hy : Homogeneous b y.val) : (op x y).val - superSign a b • (op y x).val =
        x.val*y.val - superSign a b • (y.val*x.val)
  assoc (a b c : ZMod 2) (x y z : SpecialLinear m n) (hx : Homogeneous a x.val)
      (hy : Homogeneous b y.val) (hz : Homogeneous c z.val) :
      op (op x y) z - op x (op y z) = superSign a b • (op (op y x) z - op y (op x z))

def productOfWitness (P : SpecialLinear m n →ₗ[ℂ] SpecialLinear m n →ₗ[ℂ] SpecialLinear m n)
    (h : ∀ (a b : ZMod 2) (x y : SpecialLinear m n), Homogeneous a x.val → Homogeneous b y.val →
      Homogeneous (a+b) (P x y).val ∧ (P x y).val - superSign a b • (P y x).val =
      x.val*y.val - superSign a b • (y.val*x.val))
    (ha : ∀ (a b c : ZMod 2) (x y z : SpecialLinear m n), Homogeneous a x.val →
       Homogeneous b y.val → Homogeneous c z.val → P (P x y) z - P x (P y z) =
       superSign a b • (P (P y x) z - P y (P x z))) : GProduct m n :=
  ⟨P,fun a b x y hx hy => (h a b x y hx hy).1,fun a b x y hx hy => (h a b x y hx hy).2,ha⟩

end X1Lssa

namespace X1Lssa

open OMA.S_arxiv_2208_06502 Matrix LinearMap Module LieAlgebra LieAlgebra.SpecialLinear

local instance (priority := 100) inclusionRingLie (R : Type*) [Ring R] : LieRing R := LieRing.ofAssociativeRing

abbrev Levi (m n : ℕ) := sl (Fin m) ℂ × sl (Fin n) ℂ

def inclusion (m n : ℕ) : Levi m n →ₗ[ℂ] Even m n where
  toFun x := diagonal x.1.val x.2.val (x.1.property.trans x.2.property.symm)
  map_add' x y := by
    apply Subtype.ext
    apply Subtype.ext
    change fromBlocks (x.1.val+y.1.val) 0 0 (x.2.val+y.2.val) =
      fromBlocks x.1.val 0 0 x.2.val + fromBlocks y.1.val 0 0 y.2.val
    rw [fromBlocks_add]; simp
  map_smul' c x := by
    apply Subtype.ext
    apply Subtype.ext
    change fromBlocks (c • x.1.val) 0 0 (c • x.2.val) = c • fromBlocks x.1.val 0 0 x.2.val
    rw [fromBlocks_smul]; simp

theorem inclusion_inj (m n : ℕ) : Function.Injective (inclusion m n) := by
  intro x y h
  exact Prod.ext (Subtype.ext (congrArg (fun v : Even m n => v.val.val.toBlocks₁₁) h))
    (Subtype.ext (congrArg (fun v : Even m n => v.val.val.toBlocks₂₂) h))

theorem inclusion_lie {m n : ℕ} (x y : Levi m n) :
    ((inclusion m n) ⁅x,y⁆).val.val =
    ((inclusion m n) x).val.val * ((inclusion m n) y).val.val -
    ((inclusion m n) y).val.val * ((inclusion m n) x).val.val := by
  change fromBlocks (x.1.val*y.1.val-y.1.val*x.1.val) 0 0 (x.2.val*y.2.val-y.2.val*x.2.val) =
    fromBlocks x.1.val 0 0 x.2.val * fromBlocks y.1.val 0 0 y.2.val -
    fromBlocks y.1.val 0 0 y.2.val * fromBlocks x.1.val 0 0 x.2.val
  simp only [fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]
  ext (i|i) (j|j) <;> simp [fromBlocks]

def oddRead (m n : ℕ) : Odd m n →ₗ[ℂ] Mat m n × Mat n m where
  toFun x := (x.val.val.toBlocks₁₂,x.val.val.toBlocks₂₁)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem oddRead_inj (m n : ℕ) : Function.Injective (oddRead m n) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  rw [← odd_blocks x,← odd_blocks y]
  rw [show x.val.val.toBlocks₁₂ = y.val.val.toBlocks₁₂ from congrArg Prod.fst h,
    show x.val.val.toBlocks₂₁ = y.val.val.toBlocks₂₁ from congrArg Prod.snd h]

theorem rank_odd_le (m n : ℕ) : finrank ℂ (Odd m n) ≤ 2*m*n := by
  have h := LinearMap.finrank_le_finrank_of_injective (oddRead_inj m n)
  simp [Mat,Module.finrank_prod,Module.finrank_matrix] at h
  nlinarith

theorem sl_rank (n : ℕ) (hn : 0 < n) : 1 + finrank ℂ (sl (Fin n) ℂ) = n*n := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let f := Matrix.traceLinearMap (Fin n) ℂ ℂ
  have ht : range f = ⊤ := LinearMap.range_eq_top.mpr (Matrix.trace_surjective (n := Fin n) (R := ℂ))
  have h := f.finrank_range_add_finrank_ker
  rw [ht] at h
  change 1 + finrank ℂ f.ker = n*n
  simpa [Module.finrank_matrix] using h

theorem rank_levi {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    finrank ℂ (Levi m n) + 2 = m*m + n*n := by
  rw [show finrank ℂ (Levi m n) = finrank ℂ (sl (Fin m) ℂ) + finrank ℂ (sl (Fin n) ℂ)
    from Module.finrank_prod]
  have hm' := sl_rank m hm
  have hn' := sl_rank n hn
  omega

end X1Lssa

namespace X1Lssa


open OMA.S_arxiv_2208_06502 Matrix LinearMap Module

variable {m n : ℕ} (p : GProduct m n)

def GProduct.opMap (a b c : ZMod 2) (hc : a+b=c) :
    graded m n a →ₗ[ℂ] graded m n b →ₗ[ℂ] graded m n c :=
  LinearMap.mk₂ ℂ (fun x y => ⟨p.op x.val y.val,hc ▸ p.closed a b x.val y.val x.property y.property⟩)
    (by intro x y z; apply Subtype.ext; exact LinearMap.congr_fun (p.op.map_add x.val y.val) z.val)
    (by intro r x z; apply Subtype.ext; exact LinearMap.congr_fun (p.op.map_smul r x.val) z.val)
    (by intro x y z; apply Subtype.ext; exact (p.op x.val).map_add y.val z.val)
    (by intro r x z; apply Subtype.ext; exact (p.op x.val).map_smul r z.val)

def GProduct.adMap (a b c : ZMod 2) (h : a+b=c) :
    graded m n a →ₗ[ℂ] graded m n b →ₗ[ℂ] graded m n c :=
  p.opMap a b c h - superSign a b • (p.opMap b a c ((add_comm b a).trans h)).flip

theorem GProduct.adMat (a b c : ZMod 2) (h : a+b=c)
    (x : graded m n a) (y : graded m n b) :
    (p.adMap a b c h x y).val.val =
      x.val.val * y.val.val - superSign a b • (y.val.val * x.val.val) :=
  p.skew a b x.val y.val x.property y.property

abbrev GProduct.leftE (t : ZMod 2) := p.opMap 0 t t (zero_add t)
abbrev GProduct.rightE (t : ZMod 2) := (p.opMap t 0 t (add_zero t)).flip
abbrev GProduct.adE (t : ZMod 2) := p.adMap 0 t t (zero_add t)

theorem GProduct.adE_eq (t : ZMod 2) (x : Even m n) :
    p.adE t x = p.leftE t x - p.rightE t x := by
  simp [GProduct.adE,GProduct.leftE,GProduct.rightE,GProduct.adMap,superSign]

theorem GProduct.recur (t : ZMod 2) (x v : Even m n) :
    p.rightE t (p.leftE 0 x v) =
      p.leftE t x * p.rightE t v - p.rightE t v * (p.leftE t x - p.rightE t x) := by
  ext1 y
  apply Subtype.ext
  change p.op y.val (p.op x.val v.val) = p.op x.val (p.op y.val v.val) -
    p.op (p.op x.val y.val - p.op y.val x.val) v.val
  have H := p.assoc 0 t 0 x.val y.val v.val x.property y.property v.property
  rw [show superSign 0 t = 1 by simp [superSign],one_smul] at H
  rw [map_sub,LinearMap.sub_apply]
  linear_combination (norm := abel) H

def GProduct.oddBracket (x y : Odd m n) : Even m n :=
  p.opMap 1 1 0 (by decide) x y + p.opMap 1 1 0 (by decide) y x

theorem GProduct.oddBracket_mat (x y : Odd m n) :
    (p.oddBracket x y).val.val = x.val.val*y.val.val + y.val.val*x.val.val := by
  change (p.op x.val y.val).val + (p.op y.val x.val).val = _
  simpa [superSign,sub_neg_eq_add] using p.skew 1 1 x.val y.val x.property y.property

theorem GProduct.oddBracket_left (t u : ZMod 2) (h : 1+t=u) (k : 1+u=t)
    (x y : Odd m n) :
    p.leftE t (p.oddBracket x y) =
      (p.opMap 1 u t k x).comp (p.opMap 1 t u h y) +
      (p.opMap 1 u t k y).comp (p.opMap 1 t u h x) := by
  ext1 z
  apply Subtype.ext
  change p.op (p.op x.val y.val + p.op y.val x.val) z.val =
    p.op x.val (p.op y.val z.val) + p.op y.val (p.op x.val z.val)
  rw [map_add,LinearMap.add_apply]
  have H := p.assoc 1 1 t x.val y.val z.val x.property y.property z.property
  have negone (w : SpecialLinear m n) : (-1 : ℂ) • w = -w := by
    apply Subtype.ext
    ext i j
    change (-1 : ℂ) * w.val i j = -(w.val i j)
    ring
  rw [show superSign 1 1 = -1 by simp [superSign],negone] at H
  linear_combination (norm := abel) H

theorem GProduct.oddBracket_ad (t u : ZMod 2) (h : 1+t=u) (k : 1+u=t)
    (hs : superSign 1 t * superSign 1 u = -1) (opp : superSign 1 u = -superSign 1 t)
    (x y : Odd m n) :
    p.adE t (p.oddBracket x y) =
      (p.adMap 1 u t k x).comp (p.adMap 1 t u h y) +
      (p.adMap 1 u t k y).comp (p.adMap 1 t u h x) := by
  ext1 z
  apply Subtype.ext
  apply Subtype.ext
  change (p.adMap 0 t t _ _ _).val.val =
    (p.adMap 1 u t _ x (p.adMap 1 t u _ y z)).val.val +
    (p.adMap 1 u t _ y (p.adMap 1 t u _ x z)).val.val
  simp only [GProduct.adMat,GProduct.oddBracket_mat]
  have hs' : superSign 1 u * superSign 1 t = -1 := (mul_comm _ _).trans hs
  have hsign : superSign 0 t = 1 := by simp [superSign]
  rw [hsign,one_smul]
  simp only [add_mul,mul_add,sub_mul,mul_sub,smul_sub,smul_mul_assoc,mul_smul_comm,
    smul_smul,hs',neg_one_smul,Matrix.mul_assoc]
  simp only [opp,neg_smul]
  abel

theorem GProduct.trace_bracket (x y : Odd m n) :
    trace ℂ (Even m n) (p.rightE 0 (p.oddBracket x y)) =
      trace ℂ (Odd m n) (p.rightE 1 (p.oddBracket x y)) := by
  have cyc {E O : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
      [AddCommGroup O] [Module ℂ O] [FiniteDimensional ℂ O]
      (a b : E →ₗ[ℂ] O) (c d : O →ₗ[ℂ] E) :
      trace ℂ E (c.comp b + d.comp a) = trace ℂ O (a.comp d + b.comp c) := by
    rw [map_add,map_add,trace_comp_comm' b c,trace_comp_comm' a d,add_comm]
  let z := p.oddBracket x y
  have leq : trace ℂ (Even m n) (p.leftE 0 z) = trace ℂ (Odd m n) (p.leftE 1 z) := by
    rw [p.oddBracket_left 0 1 (by decide) (by decide),p.oddBracket_left 1 0 (by decide) (by decide)]
    apply cyc
  have aeq : trace ℂ (Even m n) (p.adE 0 z) = trace ℂ (Odd m n) (p.adE 1 z) := by
    rw [p.oddBracket_ad 0 1 (by decide) (by decide) (by norm_num [superSign]) (by norm_num [superSign]),
      p.oddBracket_ad 1 0 (by decide) (by decide) (by norm_num [superSign]) (by norm_num [superSign])]
    apply cyc
  rw [p.adE_eq,p.adE_eq,map_sub,map_sub] at aeq
  change trace ℂ (Even m n) (p.rightE 0 z) = trace ℂ (Odd m n) (p.rightE 1 z)
  linear_combination leq - aeq

end X1Lssa

namespace X1Lssa

open OMA.S_arxiv_2208_06502 Matrix LinearMap Module

variable {m n : ℕ}

def upperDiag (k : Fin n) : Mat m m →ₗ[ℂ] Even m n where
  toFun A := diagonal A (Matrix.single k k A.trace) (Matrix.trace_single_eq_same _ _).symm
  map_add' A B := by
    apply Subtype.ext
    apply Subtype.ext
    change fromBlocks (A+B) 0 0 (Matrix.single k k (A+B).trace) = _ + _
    rw [Matrix.trace_add,Matrix.single_add]
    ext (i|i) (j|j) <;> simp [diagonal,fromBlocks,Matrix.single]
  map_smul' r A := by
    apply Subtype.ext
    apply Subtype.ext
    change fromBlocks (r • A) 0 0 (Matrix.single k k (r • A).trace) = r • _
    rw [Matrix.trace_smul,← Matrix.smul_single]
    ext (i|i) (j|j) <;> simp [diagonal,fromBlocks,Matrix.single, mul_ite]

def lowerDiag (k : Fin m) : Mat n n →ₗ[ℂ] Even m n where
  toFun D := diagonal (Matrix.single k k D.trace) D (Matrix.trace_single_eq_same _ _)
  map_add' A B := by
    apply Subtype.ext
    apply Subtype.ext
    change fromBlocks (Matrix.single k k (A+B).trace) 0 0 (A+B) = _ + _
    rw [Matrix.trace_add,Matrix.single_add]
    ext (i|i) (j|j) <;> simp [diagonal,fromBlocks,Matrix.single]
  map_smul' r A := by
    apply Subtype.ext
    apply Subtype.ext
    change fromBlocks (Matrix.single k k (r • A).trace) 0 0 (r • A) = r • _
    rw [Matrix.trace_smul,← Matrix.smul_single]
    ext (i|i) (j|j) <;> simp [diagonal,fromBlocks,Matrix.single, mul_ite]

theorem odd_brackets_span (i0 : Fin m) (k0 : Fin n) (br : Odd m n → Odd m n → Even m n)
    (hb : ∀ x y, (br x y).val.val = x.val.val*y.val.val + y.val.val*x.val.val)
    (f : Even m n →ₗ[ℂ] ℂ) (hf : ∀ x y, f (br x y) = 0) (z : Even m n) : f z = 0 := by
  have upper (A : Mat m m) : f (upperDiag k0 A) = 0 := by
    induction A using Matrix.induction_on' with
    | h_zero => simp
    | h_add A B hA hB => simp [hA,hB]
    | h_std_basis i j a =>
      let x := offdiag (Matrix.single i k0 a) 0
      let y := offdiag 0 (Matrix.single k0 j 1)
      suffices hh : upperDiag k0 (Matrix.single i j a) = br x y by rw [hh,hf]
      apply Subtype.ext
      apply Subtype.ext
      rw [hb]
      change fromBlocks (Matrix.single i j a) 0 0 (Matrix.single k0 k0 (Matrix.single i j a).trace) =
        fromBlocks 0 (Matrix.single i k0 a) 0 0 * fromBlocks 0 0 (Matrix.single k0 j 1) 0 +
        fromBlocks 0 0 (Matrix.single k0 j 1) 0 * fromBlocks 0 (Matrix.single i k0 a) 0 0
      by_cases e : i = j
      · subst j
        simp [fromBlocks_multiply,fromBlocks_add]
      · simp [fromBlocks_multiply,e,Ne.symm e]
  have lower (D : Mat n n) : f (lowerDiag i0 D) = 0 := by
    induction D using Matrix.induction_on' with
    | h_zero => simp
    | h_add A B hA hB => simp [hA,hB]
    | h_std_basis i j a =>
      let x := offdiag 0 (Matrix.single i i0 a)
      let y := offdiag (Matrix.single i0 j 1) 0
      suffices hh : lowerDiag i0 (Matrix.single i j a) = br x y by rw [hh,hf]
      apply Subtype.ext
      apply Subtype.ext
      rw [hb]
      change fromBlocks (Matrix.single i0 i0 (Matrix.single i j a).trace) 0 0 (Matrix.single i j a) =
        fromBlocks 0 0 (Matrix.single i i0 a) 0 * fromBlocks 0 (Matrix.single i0 j 1) 0 0 +
        fromBlocks 0 (Matrix.single i0 j 1) 0 0 * fromBlocks 0 0 (Matrix.single i i0 a) 0
      by_cases e : i = j
      · subst j
        simp [fromBlocks_multiply,fromBlocks_add]
      · simp [fromBlocks_multiply,e,Ne.symm e]
  let A := z.val.val.toBlocks₁₁
  let D := z.val.val.toBlocks₂₂
  have ht : A.trace = D.trace := by
    apply sub_eq_zero.mp
    exact z.val.property
  let C := Matrix.single k0 k0 A.trace
  have tc : (D-C).trace = 0 := by simp [C,ht]
  have eq : z = upperDiag k0 A + lowerDiag i0 (D-C) := by
    apply Subtype.ext
    apply Subtype.ext
    calc
      z.val.val = fromBlocks A 0 0 D := (even_blocks z).symm
      _ = fromBlocks A 0 0 C + fromBlocks (Matrix.single i0 i0 (D-C).trace) 0 0 (D-C) := by
        rw [tc,fromBlocks_add]
        simp
  rw [eq,map_add,upper,lower,add_zero]

end X1Lssa

namespace X1Lssa

open Module LinearMap

theorem GProduct.trace_right {m n : ℕ} (p : GProduct m n) (hm : 0 < m) (hn : 0 < n) (z : Even m n) :
    LinearMap.trace ℂ (Even m n) (p.rightE 0 z) = LinearMap.trace ℂ (Odd m n) (p.rightE 1 z) := by
  let f : Even m n →ₗ[ℂ] ℂ :=
    (LinearMap.trace ℂ (Even m n)).comp (p.rightE 0) - (LinearMap.trace ℂ (Odd m n)).comp (p.rightE 1)
  have H := odd_brackets_span (⟨0,hm⟩ : Fin m) (⟨0,hn⟩ : Fin n) p.oddBracket p.oddBracket_mat f
    (fun x y => sub_eq_zero.mpr (p.trace_bracket x y)) z
  exact sub_eq_zero.mp H

end X1Lssa

namespace X1Lssa

open OMA.S_arxiv_2208_06502 Module LinearMap LieAlgebra

local instance (priority := 100) obstructionRingLie (R : Type*) [Ring R] : LieRing R := LieRing.ofAssociativeRing

theorem GProduct.negative {m n : ℕ} (p : GProduct m n) (hn : 1 ≤ n) (hmn : n < m) : m = n+1 := by
  classical
  have hm : 0 < m := by omega
  have hn' : 0 < n := hn
  let := sl_killing m hm
  let := sl_killing n hn'
  let : IsKilling ℂ (Levi m n) := killing_prod
  let f := inclusion m n
  let r : Levi m n →ₗ[ℂ] Module.End ℂ (Even m n) := (p.leftE 0).comp f
  have hf (x y : Levi m n) : f ⁅x,y⁆ = r x (f y) - r y (f x) := by
    apply Subtype.ext
    apply Subtype.ext
    change ((inclusion m n) ⁅x,y⁆).val.val = (p.op (f x).val (f y).val).val -
      (p.op (f y).val (f x).val).val
    rw [inclusion_lie]
    simpa [f,superSign] using
      (p.skew 0 0 (f x).val (f y).val (f x).property (f y).property).symm
  have hr (x y : Levi m n) : r ⁅x,y⁆ = r x * r y - r y * r x := by
    ext1 z
    change p.leftE 0 (f ⁅x,y⁆) z = _
    rw [hf,map_sub,LinearMap.sub_apply]
    apply Subtype.ext
    change p.op (p.op (f x).val (f y).val) z.val - p.op (p.op (f y).val (f x).val) z.val =
      p.op (f x).val (p.op (f y).val z.val) - p.op (f y).val (p.op (f x).val z.val)
    have H := p.assoc 0 0 0 (f x).val (f y).val z.val (f x).property (f y).property z.property
    rw [show superSign 0 0 = 1 by simp [superSign],one_smul] at H
    linear_combination (norm := abel) H
  obtain ⟨v,hv⟩ := whitehead r f hr hf
  have poweq := equal_trace_powers (fun x y : Even m n => p.leftE 0 x y) (p.leftE 0) (p.rightE 0) (p.leftE 1) (p.rightE 1)
    (p.recur 0) (p.recur 1) (p.trace_right hm hn') v
  have dim := fixing_dimension (p.rightE 0 v) (p.rightE 1 v) poweq (LinearMap.range f) (by
    rintro _ ⟨x,rfl⟩
    exact hv x)
  rw [finrank_range_of_inj (inclusion_inj m n)] at dim
  have bound := dim.trans (rank_odd_le m n)
  have ranks := rank_levi hm hn'
  by_contra ne
  have gap : 2 ≤ m-n := by omega
  have eq : m = n+(m-n) := by omega
  have low : 4 ≤ (m-n)*(m-n) := Nat.mul_le_mul gap gap
  nlinarith [Nat.sub_add_cancel hmn.le,congrArg (fun k : ℕ => k*k) eq]

theorem necessity {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m) (h : AdmitsLSSA m n) : m = n+1 := by
  obtain ⟨P,hh,ha⟩ := h
  exact (productOfWitness P hh ha).negative hn hmn

end X1Lssa

namespace X1Lssa

open OMA.S_arxiv_2208_06502 Matrix LinearMap

variable {m n : ℕ}

theorem parity_cases (a : ZMod 2) : a=0 ∨ a=1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl
theorem parity_two : (1 : ZMod 2)+1=0 := by decide

theorem sign_sym (a b : ZMod 2) : superSign a b = superSign b a := by simp [superSign,and_comm]
theorem sign_sq (a b : ZMod 2) : superSign a b * superSign a b = 1 := by
  unfold superSign; split <;> norm_num

def turn (m n : ℕ) : BlockMatrix m n →ₗ[ℂ] BlockMatrix m n where
  toFun M i j := superSign (indexParity i) (indexParity j) * M j i
  map_add' M N := by ext i j; exact mul_add _ _ _
  map_smul' c M := by ext i j; change _ * (c * _) = c * (_ * _); ring

theorem turn_apply (M : BlockMatrix m n) (i j) :
    turn m n M i j = superSign (indexParity i) (indexParity j) * M j i := rfl

@[simp] theorem turn_turn (M : BlockMatrix m n) : turn m n (turn m n M) = M := by
  ext i j
  rw [turn_apply,turn_apply,← mul_assoc,sign_sym (indexParity j) (indexParity i),sign_sq,one_mul]

def leg (X M : BlockMatrix m n) := turn m n (X * turn m n M)

theorem leg_twice (X Y M : BlockMatrix m n) : leg X (leg Y M) = leg (X*Y) M := by
  simp [leg,Matrix.mul_assoc]

def tensorAct (m n : ℕ) : BlockMatrix m n →ₗ[ℂ] BlockMatrix m n →ₗ[ℂ] BlockMatrix m n :=
  LinearMap.mk₂ ℂ (fun X M => X*M + leg X M)
    (by intro X Y M; simp [leg,add_mul]; abel)
    (by intro c X M; simp [leg,smul_add])
    (by intro X M N; simp [leg,mul_add]; abel)
    (by intro c X M; simp [leg,smul_add])

theorem tensorAct_apply (X M : BlockMatrix m n) : tensorAct m n X M = X*M + leg X M := rfl

theorem turn_act (X M : BlockMatrix m n) : turn m n (tensorAct m n X M) = tensorAct m n X (turn m n M) := by
  simp [tensorAct_apply,leg,add_comm]

def wedgeSpace (m n : ℕ) : Submodule ℂ (BlockMatrix m n) :=
  (turn m n + LinearMap.id).ker

def Wedge (m n : ℕ) : Type := wedgeSpace m n
instance (m n : ℕ) : AddCommGroup (Wedge m n) := inferInstanceAs (AddCommGroup (wedgeSpace m n))
instance (m n : ℕ) : Module ℂ (Wedge m n) := inferInstanceAs (Module ℂ (wedgeSpace m n))
instance (m n : ℕ) : Module.Finite ℂ (Wedge m n) := inferInstanceAs (Module.Finite ℂ (wedgeSpace m n))

theorem wedge_iff (M : BlockMatrix m n) : M ∈ wedgeSpace m n ↔ turn m n M = -M := by
  change turn m n M + M = 0 ↔ _
  exact add_eq_zero_iff_eq_neg

theorem wedge_turn (w : Wedge m n) : turn m n w.val = -w.val := (wedge_iff w.val).mp w.property

def wedgeAct (m n : ℕ) : BlockMatrix m n →ₗ[ℂ] Wedge m n →ₗ[ℂ] Wedge m n :=
  LinearMap.mk₂ ℂ (fun X w => ⟨tensorAct m n X w.val,(wedge_iff _).mpr (by
    rw [turn_act,wedge_turn,map_neg])⟩)
    (by intro X Y w; apply Subtype.ext; exact LinearMap.congr_fun ((tensorAct m n).map_add X Y) w.val)
    (by intro c X w; apply Subtype.ext; exact LinearMap.congr_fun ((tensorAct m n).map_smul c X) w.val)
    (by intro X w v; apply Subtype.ext; exact (tensorAct m n X).map_add w.val v.val)
    (by intro c X w; apply Subtype.ext; exact (tensorAct m n X).map_smul c w.val)

def rowDiag (m n : ℕ) (b : ZMod 2) : BlockMatrix m n :=
  Matrix.diagonal (fun i : BlockIndex m n => superSign (indexParity i) b)

theorem leg_formula {b : ZMod 2} (Y M : BlockMatrix m n) (hy : Homogeneous b Y) :
    leg Y M = (rowDiag m n b * M) * Y.transpose := by
  ext i j
  change superSign (indexParity i) (indexParity j) * (Y * turn m n M) j i = _
  rw [Matrix.mul_apply,Finset.mul_sum,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [turn_apply,Matrix.transpose_apply]
  simp only [rowDiag,Matrix.diagonal_mul]
  by_cases hk : indexParity j + indexParity k = b
  · subst b
    rcases i with i|i <;> rcases j with j|j <;> rcases k with k|k <;>
      simp [indexParity,superSign,parity_two] <;> ring
  · rw [hy j k hk]; simp

theorem commute_row {a b : ZMod 2} (X : BlockMatrix m n) (hx : Homogeneous a X) :
    X * rowDiag m n b = superSign a b • (rowDiag m n b * X) := by
  ext i j
  simp only [rowDiag,Matrix.smul_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,smul_eq_mul]
  by_cases h : indexParity i + indexParity j = a
  · subst a
    rcases parity_cases b with rfl|rfl <;> cases i <;> cases j <;> simp [indexParity,superSign,parity_two]
  · rw [hx i j h]; simp

theorem cross_legs {a b : ZMod 2} (X Y M : BlockMatrix m n) (hx : Homogeneous a X) (hy : Homogeneous b Y) :
    X * leg Y M = superSign a b • leg Y (X*M) := by
  rw [leg_formula Y _ hy,leg_formula Y _ hy]
  simp only [← Matrix.mul_assoc,commute_row X hx,smul_mul_assoc]

theorem tensor_lie {a b : ZMod 2} (X Y M : BlockMatrix m n) (hx : Homogeneous a X) (hy : Homogeneous b Y) :
    tensorAct m n (X*Y - superSign a b • (Y*X)) M =
      tensorAct m n X (tensorAct m n Y M) - superSign a b • tensorAct m n Y (tensorAct m n X M) := by
  let s := superSign a b
  have h1 : X * leg Y M = s • leg Y (X*M) := cross_legs X Y M hx hy
  have h2 : s • (Y * leg X M) = leg X (Y*M) := by
    rw [cross_legs Y X M hy hx,sign_sym b a,smul_smul]
    change (superSign a b * superSign a b) • _ = _
    rw [sign_sq,one_smul]
  have la (U V N : BlockMatrix m n) : leg (U-V) N = leg U N - leg V N := by simp [leg,sub_mul]
  have ls (U N : BlockMatrix m n) : leg (s • U) N = s • leg U N := by simp [leg]
  have ra (U V N : BlockMatrix m n) : leg U (V+N) = leg U V + leg U N := by simp [leg,mul_add]
  change tensorAct m n (X*Y - s • (Y*X)) M = tensorAct m n X (tensorAct m n Y M) -
    s • tensorAct m n Y (tensorAct m n X M)
  simp only [tensorAct_apply,mul_add,sub_mul,smul_mul_assoc,la,ls,ra,leg_twice,smul_add,h1,h2,Matrix.mul_assoc]
  abel

theorem homogeneous_add {a : ZMod 2} {X Y : BlockMatrix m n} (hx : Homogeneous a X) (hy : Homogeneous a Y) :
    Homogeneous a (X+Y) := by intro i j h; simp [hx i j h,hy i j h]

theorem homogeneous_turn {a : ZMod 2} {X : BlockMatrix m n} (hx : Homogeneous a X) :
    Homogeneous a (turn m n X) := by
  intro i j h
  rw [turn_apply,hx j i (by simpa [add_comm] using h),mul_zero]

theorem homogeneous_mul {a b : ZMod 2} {X Y : BlockMatrix m n} (hx : Homogeneous a X) (hy : Homogeneous b Y) :
    Homogeneous (a+b) (X*Y) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h1 : indexParity i + indexParity k = a
  · have h2 : indexParity k + indexParity j ≠ b := by
      intro eq
      apply h
      rw [← h1,← eq]
      have kk : indexParity k + indexParity k = 0 := by
        cases k <;> simp [indexParity,parity_two]
      linear_combination (norm := abel) -kk
    rw [hy k j h2,mul_zero]
  · rw [hx i k h1,zero_mul]

theorem tensor_graded {a b : ZMod 2} {X M : BlockMatrix m n} (hx : Homogeneous a X) (hm : Homogeneous b M) :
    Homogeneous (a+b) (tensorAct m n X M) :=
  homogeneous_add (homogeneous_mul hx hm) (homogeneous_turn (homogeneous_mul hx (homogeneous_turn hm)))

end X1Lssa

namespace X1Lssa

open OMA.S_arxiv_2208_06502 Matrix LinearMap Module

abbrev PairW (n : ℕ) := Wedge (n+1) n × Wedge (n+1) n

def orderIndex {n : ℕ} : BlockIndex (n+1) n → ℕ
  | .inl i => i.val
  | .inr i => n+1+i.val

theorem orderIndex_inj (n : ℕ) : Function.Injective (orderIndex (n := n)) := by
  rintro (i|i) (j|j) h <;> simp only [orderIndex] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · have := i.isLt; omega
  · have := j.isLt; omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

def coordinate {m n : ℕ} (i j : BlockIndex m n) : Wedge m n →ₗ[ℂ] ℂ where
  toFun w := w.val i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coordinate_apply {m n : ℕ} (i j : BlockIndex m n) (w : Wedge m n) :
    coordinate i j w = w.val i j := rfl

def packDiag {n : ℕ} (i : BlockIndex (n+1) n) : PairW n →ₗ[ℂ] ℂ :=
  let a (j : Fin n) := (coordinate (Sum.inr j) (.inr j)).comp (LinearMap.fst ℂ (Wedge (n+1) n) _)
  let b (j : Fin n) := (coordinate (Sum.inr j) (.inr j)).comp (LinearMap.snd ℂ _ (Wedge (n+1) n))
  match i with
  | .inl t => Fin.lastCases ((∑ j, a j) - ∑ j, b j) b t
  | .inr j => a j

def packEntry {n : ℕ} (i j : BlockIndex (n+1) n) : PairW n →ₗ[ℂ] ℂ :=
  if orderIndex i < orderIndex j then (coordinate i j).comp (LinearMap.fst ℂ _ _)
  else if orderIndex j < orderIndex i then (coordinate j i).comp (LinearMap.snd ℂ _ _)
  else packDiag i

def packMat (n : ℕ) : PairW n →ₗ[ℂ] BlockMatrix (n+1) n where
  toFun w i j := packEntry i j w
  map_add' w v := by ext i j; exact (packEntry i j).map_add w v
  map_smul' c w := by ext i j; exact (packEntry i j).map_smul c w

def packing (n : ℕ) : PairW n →ₗ[ℂ] SpecialLinear (n+1) n :=
  (packMat n).codRestrict _ (by
    intro w
    change (∑ i : Fin (n+1), packEntry (.inl i) (.inl i) w) -
      (∑ j : Fin n, packEntry (.inr j) (.inr j) w) = 0
    rw [Fin.sum_univ_castSucc]
    simp [packEntry,packDiag,LinearMap.sum_apply])

theorem wedge_entry {m n : ℕ} (w : Wedge m n) (i j : BlockIndex m n) :
    superSign (indexParity j) (indexParity i) * w.val i j = -w.val j i :=
  congrArg (fun M : BlockMatrix m n => M j i) (wedge_turn w)

theorem wedge_even_diag {m n : ℕ} (w : Wedge m n) (i : Fin m) : w.val (.inl i) (.inl i)=0 := by
  have H := wedge_entry w (.inl i) (.inl i)
  simp [indexParity,superSign] at H
  linear_combination (1/2 : ℂ) * H

theorem wedge_unique {n : ℕ} {w v : Wedge (n+1) n}
    (off : ∀ i j, orderIndex i < orderIndex j → w.val i j = v.val i j)
    (diag : ∀ k : Fin n, w.val (.inr k) (.inr k) = v.val (.inr k) (.inr k)) : w=v := by
  apply Subtype.ext
  ext i j
  rcases lt_trichotomy (orderIndex i) (orderIndex j) with h|h|h
  · exact off i j h
  · have e := orderIndex_inj n h
    subst j
    cases i with
    | inl a => rw [wedge_even_diag,wedge_even_diag]
    | inr a => exact diag a
  · have H := wedge_entry w j i
    have K := wedge_entry v j i
    rw [off j i h] at H
    exact neg_injective (H.symm.trans K)

theorem packing_inj (n : ℕ) : Function.Injective (packing n) := by
  intro x y h
  have get (i j : BlockIndex (n+1) n) : packEntry i j x = packEntry i j y :=
    congrArg (fun M : SpecialLinear (n+1) n => M.val i j) h
  apply Prod.ext
  · apply wedge_unique
    · intro i j hij
      simpa [packEntry,hij] using get i j
    · intro k
      simpa [packEntry,packDiag] using get (.inr k) (.inr k)
  · apply wedge_unique
    · intro i j hij
      simpa [packEntry,hij,not_lt.mpr hij.le] using get j i
    · intro k
      simpa [packEntry,packDiag] using get (.inl k.castSucc) (.inl k.castSucc)

end X1Lssa

namespace X1Lssa

open Matrix OMA.S_arxiv_2208_06502

theorem scalar_of_shift {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (shift : ∀ i j : Fin n, A i.castSucc j.castSucc = A i.succ j.succ)
    (top : ∀ j : Fin n, A 0 j.succ = 0)
    (bottom : ∀ j : Fin n, A (Fin.last n) j.castSucc = 0) :
    A = A 0 0 • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) := by
  have upper (k : ℕ) : ∀ i j : Fin (n+1), i.val = k → i.val ≤ j.val →
      A i j = if i=j then A 0 0 else 0 := by
    induction k with
    | zero =>
      intro i j hi _
      have ei : i = 0 := Fin.ext hi
      subst i
      refine Fin.cases (by simp) (fun l => ?_) j
      rw [if_neg (Ne.symm (Fin.succ_ne_zero l))]
      exact top l
    | succ k ih =>
      intro i j hi hij
      let a : Fin n := ⟨i.val-1,by have := i.isLt; omega⟩
      let b : Fin n := ⟨j.val-1,by have := j.isLt; omega⟩
      have ea : a.succ=i := Fin.ext (by change i.val-1+1=i.val; omega)
      have eb : b.succ=j := Fin.ext (by change j.val-1+1=j.val; omega)
      rw [← ea,← eb,← shift]
      have H := ih a.castSucc b.castSucc (by change i.val-1=k; omega)
        (by change i.val-1 ≤ j.val-1; omega)
      simpa [Fin.ext_iff] using H
  have lower (k : ℕ) : ∀ i j : Fin (n+1), n-i.val=k → j.val < i.val → A i j=0 := by
    induction k with
    | zero =>
      intro i j h hj
      have ei : i=Fin.last n := Fin.ext (by change i.val=n; have := i.isLt; omega)
      let a : Fin n := ⟨j.val,by have := i.isLt; omega⟩
      have ea : a.castSucc=j := Fin.ext rfl
      rw [ei,← ea,bottom]
    | succ k ih =>
      intro i j h hj
      let a : Fin n := ⟨i.val,by omega⟩
      let b : Fin n := ⟨j.val,by omega⟩
      have ea : a.castSucc=i := Fin.ext rfl
      have eb : b.castSucc=j := Fin.ext rfl
      rw [← ea,← eb,shift]
      exact ih a.succ b.succ (by change n-(i.val+1)=k; omega)
        (by change j.val+1 < i.val+1; omega)
  ext i j
  simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
  by_cases h : i.val ≤ j.val
  · exact upper _ i j rfl h
  · have ne : i≠j := fun H => h (H ▸ le_rfl)
    rw [if_neg ne]
    exact lower _ i j rfl (by omega)

theorem upper_rect_zero {n : ℕ} (B : Matrix (Fin (n+1)) (Fin n) ℂ)
    (sym0 : ∀ i j : Fin n, B i.castSucc j = B j.castSucc i)
    (sym1 : ∀ i j : Fin n, B i.succ j = B j.succ i)
    (top : ∀ j, B 0 j=0) (bottom : ∀ j, B (Fin.last n) j=0) : B=0 := by
  have aux (k : ℕ) : ∀ (i : Fin (n+1)) (j : Fin n), i.val=k → B i j=0 := by
    induction k with
    | zero =>
      intro i j hi
      rw [show i=0 from Fin.ext hi,top]
    | succ k ih =>
      intro i j hi
      let a : Fin n := ⟨k,by have := i.isLt; omega⟩
      have ea : a.succ=i := Fin.ext hi.symm
      rw [← ea,sym1]
      by_cases hj : j.val+1=n
      · have e : j.succ=Fin.last n := Fin.ext hj
        rw [e,bottom]
      · let b : Fin n := ⟨j.val+1,by have := j.isLt; omega⟩
        have e : b.castSucc=j.succ := Fin.ext rfl
        rw [← e,sym0]
        exact ih a.castSucc b rfl
  exact Matrix.ext (fun i j => aux _ i j rfl)

def centerDist (i j : ℕ) := (2*i+1-2*j)+(2*j-(2*i+1))

theorem lower_rect_zero {n : ℕ} (C : Matrix (Fin n) (Fin (n+1)) ℂ)
    (anti0 : ∀ i j : Fin n, C i j.castSucc = -C j i.castSucc)
    (anti1 : ∀ i j : Fin n, C i j.succ = -C j i.succ) : C=0 := by
  have aux (k : ℕ) : ∀ (i : Fin n) (j : Fin (n+1)), centerDist i.val j.val=k → C i j=0 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i j hk
      by_cases h : j.val ≤ i.val
      · let a : Fin n := ⟨j.val,by have := i.isLt; omega⟩
        have ea : a.castSucc=j := Fin.ext rfl
        have H := anti0 i a
        rw [ea] at H
        by_cases eq : j.val=i.val
        · have e : a=i := Fin.ext eq
          have u : i.castSucc=j := e ▸ ea
          rw [e,u] at H
          linear_combination (1/2 : ℂ) * H
        · have hk' : centerDist a.val i.castSucc.val < k := by
            rw [← hk]
            change centerDist j.val i.val < centerDist i.val j.val
            unfold centerDist
            omega
          rw [H,ih _ hk' a i.castSucc rfl,neg_zero]
      · let a : Fin n := ⟨j.val-1,by have := j.isLt; omega⟩
        have ea : a.succ=j := Fin.ext (by change j.val-1+1=j.val; omega)
        have H := anti1 i a
        rw [ea] at H
        by_cases eq : j.val=i.val+1
        · have e : a=i := Fin.ext (by change j.val-1=i.val; omega)
          have u : i.succ=j := e ▸ ea
          rw [e,u] at H
          linear_combination (1/2 : ℂ) * H
        · have hk' : centerDist a.val i.succ.val < k := by
            rw [← hk]
            change centerDist (j.val-1) (i.val+1) < centerDist i.val j.val
            unfold centerDist
            omega
          rw [H,ih _ hk' a i.succ rfl,neg_zero]
  exact Matrix.ext (fun i j => aux _ i j rfl)

end X1Lssa

namespace X1Lssa

open OMA.S_arxiv_2208_06502 Matrix LinearMap Module

variable {m n : ℕ}

def frameMat (f : Fin n → Fin (n+1)) : Mat (n+1) n := fun i j => if i=f j then 1 else 0

theorem frame_right (f : Fin n → Fin (n+1)) (M : Mat m (n+1)) (i j) :
    (M * frameMat f) i j = M i (f j) := by simp [Matrix.mul_apply,frameMat,mul_ite]

theorem frame_left (f : Fin n → Fin (n+1)) (hf : Function.Injective f) (M : Mat n m) (i j) :
    (frameMat f * M) (f i) j = M i j := by
  simp [Matrix.mul_apply,frameMat,hf.eq_iff,ite_mul]

theorem frame_left_off (f : Fin n → Fin (n+1)) (M : Mat n m) (i j) (hi : ∀ k, i ≠ f k) :
    (frameMat f * M) i j = 0 := by simp [Matrix.mul_apply,frameMat,hi]

theorem frame_rightT (f : Fin n → Fin (n+1)) (hf : Function.Injective f) (M : Mat m n) (i j) :
    (M * (frameMat f).transpose) i (f j) = M i j := by
  simp [Matrix.mul_apply,frameMat,hf.eq_iff,mul_ite]

theorem frame_rightT_off (f : Fin n → Fin (n+1)) (M : Mat m n) (i j) (hj : ∀ k, j ≠ f k) :
    (M * (frameMat f).transpose) i j = 0 := by simp [Matrix.mul_apply,frameMat,hj]

theorem turn_blocks (A : Mat m m) (B : Mat m n) (C : Mat n m) (D : Mat n n) :
    turn m n (fromBlocks A B C D) = fromBlocks A.transpose C.transpose B.transpose (-D.transpose) := by
  ext (i|i) (j|j) <;> simp [turn_apply,fromBlocks,indexParity,superSign]

def seed (J : Mat m n) : Wedge m n :=
  ⟨fromBlocks 0 J (-J.transpose) 0,(wedge_iff _).mpr (by
    rw [turn_blocks]
    ext (i|i) (j|j) <;> simp [fromBlocks])⟩

theorem seed_odd (J : Mat m n) : Homogeneous 1 (seed J).val :=
  (offdiag J (-J.transpose)).property

def evalAt (J : Mat m n) : SpecialLinear m n →ₗ[ℂ] Wedge m n :=
  ((wedgeAct m n).flip (seed J)).comp (supertrace m n).ker.subtype

def evaluation (n : ℕ) : SpecialLinear (n+1) n →ₗ[ℂ] Wedge (n+1) n × Wedge (n+1) n :=
  (evalAt (frameMat Fin.castSucc)).prod (evalAt (frameMat Fin.succ))

theorem kernel_blocks (A : Mat m m) (B : Mat m n) (C : Mat n m) (D : Mat n n) (J : Mat m n)
    (h : tensorAct m n (fromBlocks A B C D) (seed J).val = 0) :
    A*J = -(J*D.transpose) ∧ B*J.transpose = (B*J.transpose).transpose ∧
      C*J = -(C*J).transpose := by
  let X := fromBlocks A B C D
  have eq : X*(seed J).val = turn m n (X*(seed J).val) := by
    apply sub_eq_zero.mp
    simpa only [tensorAct_apply,leg,wedge_turn,Matrix.mul_neg,map_neg,sub_eq_add_neg] using h
  change fromBlocks A B C D * fromBlocks 0 J (-J.transpose) 0 =
    turn m n (fromBlocks A B C D * fromBlocks 0 J (-J.transpose) 0) at eq
  simp only [fromBlocks_multiply,Matrix.mul_zero,add_zero,zero_add,Matrix.mul_neg,
    turn_blocks,Matrix.transpose_neg,Matrix.transpose_mul,Matrix.transpose_transpose] at eq
  refine ⟨?_,?_,?_⟩
  · exact congrArg Matrix.toBlocks₁₂ eq
  · have H := congrArg Matrix.toBlocks₁₁ eq
    change -(B*J.transpose) = -(J*B.transpose) at H
    simpa [Matrix.transpose_mul] using neg_injective H
  · rw [Matrix.transpose_mul]
    exact congrArg Matrix.toBlocks₂₂ eq

theorem frame_equations (A : Mat (n+1) (n+1)) (B : Mat (n+1) n) (C : Mat n (n+1)) (D : Mat n n)
    (f : Fin n → Fin (n+1)) (hf : Function.Injective f) (outside : Fin (n+1)) (ho : ∀ i, outside ≠ f i)
    (h : tensorAct (n+1) n (fromBlocks A B C D) (seed (frameMat f)).val = 0) :
    (∀ i j, A (f i) (f j) = -D j i) ∧ (∀ j, A outside (f j) = 0) ∧
    (∀ i j, B (f i) j = B (f j) i) ∧ (∀ j, B outside j = 0) ∧
    (∀ i j, C i (f j) = -C j (f i)) := by
  obtain ⟨a,b,c⟩ := kernel_blocks A B C D _ h
  refine ⟨fun i j => ?_,fun j => ?_,fun i j => ?_,fun j => ?_,fun i j => ?_⟩
  · simpa only [Matrix.neg_apply,frame_right,frame_left f hf,Matrix.transpose_apply] using
      congrFun (congrFun a (f i)) j
  · simpa only [Matrix.neg_apply,frame_right,frame_left_off f _ outside j ho,neg_zero] using
      congrFun (congrFun a outside) j
  · simpa only [Matrix.transpose_apply,frame_rightT f hf] using congrFun (congrFun b (f i)) (f j)
  · simpa only [Matrix.transpose_apply,frame_rightT f hf,frame_rightT_off f _ (f j) outside ho] using
      congrFun (congrFun b outside) (f j)
  · simpa only [Matrix.neg_apply,Matrix.transpose_apply,frame_right] using congrFun (congrFun c i) j

theorem evaluation_inj (n : ℕ) : Function.Injective (evaluation n) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro X hx
  change evaluation n X = 0 at hx
  let A := X.val.toBlocks₁₁
  let B := X.val.toBlocks₁₂
  let C := X.val.toBlocks₂₁
  let D := X.val.toBlocks₂₂
  have eq : fromBlocks A B C D = X.val := Matrix.fromBlocks_toBlocks _
  have H0 : tensorAct (n+1) n (fromBlocks A B C D) (seed (frameMat Fin.castSucc)).val = 0 := by
    rw [eq]
    exact congrArg (fun w : Wedge (n+1) n × Wedge (n+1) n => w.1.val) hx
  have H1 : tensorAct (n+1) n (fromBlocks A B C D) (seed (frameMat Fin.succ)).val = 0 := by
    rw [eq]
    exact congrArg (fun w : Wedge (n+1) n × Wedge (n+1) n => w.2.val) hx
  obtain ⟨a0,t0,b0,q0,c0⟩ := frame_equations A B C D Fin.castSucc (Fin.castSucc_injective _)
    (Fin.last n) (fun i => (Fin.castSucc_ne_last i).symm) H0
  obtain ⟨a1,t1,b1,q1,c1⟩ := frame_equations A B C D Fin.succ (Fin.succ_injective _)
    0 (fun i => (Fin.succ_ne_zero i).symm) H1
  have hB := upper_rect_zero B b0 b1 q1 q0
  have hC := lower_rect_zero C c0 c1
  let d := A 0 0
  have hA : A = d • 1 := scalar_of_shift A (fun i j => (a0 i j).trans (a1 i j).symm) t1 t0
  have hD : D = (-d) • 1 := by
    ext i j
    have H := a0 j i
    rw [hA] at H
    by_cases h : i=j
    · subst j
      simpa [Matrix.one_apply] using (neg_eq_iff_eq_neg.mpr H).symm
    · have hv : j.val ≠ i.val := fun e => h (Fin.ext e.symm)
      simpa [Matrix.one_apply,h,Ne.symm h,Fin.ext_iff,hv] using congrArg Neg.neg H.symm
  have tr : A.trace = D.trace := sub_eq_zero.mp X.property
  rw [hA,hD] at tr
  simp [Matrix.trace_smul,Matrix.trace_one] at tr
  have hz : d=0 := by
    have nz : (2*(n:ℂ)+1) ≠ 0 := by exact_mod_cast (by omega : 2*n+1 ≠ 0)
    apply (mul_eq_zero.mp (show d*(2*(n:ℂ)+1)=0 from by linear_combination tr)).resolve_right nz
  change X=0
  apply Subtype.ext
  rw [← eq,hA,hB,hC,hD,hz]
  simp

end X1Lssa

namespace X1Lssa

open OMA.S_arxiv_2208_06502 Matrix LinearMap Module

variable {m n : ℕ}

theorem supertrace_weight (X : BlockMatrix m n) :
    supertrace m n X = ∑ i, superSign 1 (indexParity i) * X i i := by
  simp [supertrace,Fintype.sum_sum_type,superSign,indexParity,sub_eq_add_neg]

theorem bracket_trace {a b : ZMod 2} (X Y : BlockMatrix m n) (hx : Homogeneous a X) (hy : Homogeneous b Y) :
    supertrace m n (X*Y-superSign a b • (Y*X))=0 := by
  rw [map_sub,map_smul,sub_eq_zero]
  change supertrace m n (X*Y) = superSign a b * supertrace m n (Y*X)
  simp only [supertrace_weight,Matrix.mul_apply,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h1 : indexParity i + indexParity j = a
  · by_cases h2 : indexParity j + indexParity i = b
    · subst a; subst b
      rcases i with i|i <;> rcases j with j|j <;> simp [superSign,indexParity,parity_two] <;> ring
    · rw [hy j i h2]; simp
  · rw [hx i j h1]; simp

def matrixBracket {a b : ZMod 2} (X Y : SpecialLinear m n)
    (hx : Homogeneous a X.val) (hy : Homogeneous b Y.val) : SpecialLinear m n :=
  ⟨X.val*Y.val-superSign a b • (Y.val*X.val),bracket_trace _ _ hx hy⟩

def evenSplit (x : SpecialLinear m n) : Even m n :=
  diagonal x.val.toBlocks₁₁ x.val.toBlocks₂₂ (sub_eq_zero.mp x.property)

def oddSplit (x : SpecialLinear m n) : Odd m n :=
  offdiag x.val.toBlocks₁₂ x.val.toBlocks₂₁

theorem split_sum (x : SpecialLinear m n) : (evenSplit x).val + (oddSplit x).val = x := by
  apply Subtype.ext
  change fromBlocks x.val.toBlocks₁₁ 0 0 x.val.toBlocks₂₂ + fromBlocks 0 x.val.toBlocks₁₂ x.val.toBlocks₂₁ 0 = x.val
  simp only [fromBlocks_add,add_zero,zero_add]
  exact Matrix.fromBlocks_toBlocks _

def pairAct (m n : ℕ) (X : BlockMatrix m n) :
    (Wedge m n × Wedge m n) →ₗ[ℂ] (Wedge m n × Wedge m n) :=
  (wedgeAct m n X).prodMap (wedgeAct m n X)

theorem pair_add_left (X Y : BlockMatrix m n) (w : Wedge m n × Wedge m n) :
    pairAct m n (X+Y) w = pairAct m n X w + pairAct m n Y w := by
  apply Prod.ext <;> exact LinearMap.congr_fun ((wedgeAct m n).map_add X Y) _

theorem pair_smul_left (c : ℂ) (X : BlockMatrix m n) (w : Wedge m n × Wedge m n) :
    pairAct m n (c • X) w = c • pairAct m n X w := by
  apply Prod.ext <;> exact LinearMap.congr_fun ((wedgeAct m n).map_smul c X) _

def pairHom (a : ZMod 2) (w : Wedge m n × Wedge m n) :=
  Homogeneous a w.1.val ∧ Homogeneous a w.2.val

theorem pairAct_hom {a b : ZMod 2} {X : BlockMatrix m n} {w : Wedge m n × Wedge m n}
    (hx : Homogeneous a X) (hw : pairHom b w) : pairHom (a+b) (pairAct m n X w) :=
  ⟨tensor_graded hx hw.1,tensor_graded hx hw.2⟩

theorem pairAct_lie {a b : ZMod 2} (X Y : BlockMatrix m n) (hx : Homogeneous a X) (hy : Homogeneous b Y)
    (w : Wedge m n × Wedge m n) :
    pairAct m n (X*Y-superSign a b • (Y*X)) w =
      pairAct m n X (pairAct m n Y w) - superSign a b • pairAct m n Y (pairAct m n X w) := by
  apply Prod.ext <;> apply Subtype.ext <;> exact tensor_lie X Y _ hx hy

theorem homogeneous_separate {a b : ZMod 2} (ne : a≠b) {V W : BlockMatrix m n}
    (hv : Homogeneous a V) (hw : Homogeneous b W) (hs : Homogeneous a (V+W)) : W=0 := by
  ext i j
  by_cases h : indexParity i+indexParity j=a
  · exact hw i j (h ▸ ne)
  · have H := hs i j h
    simpa [hv i j h] using H

theorem pair_separate {a b : ZMod 2} (ne : a≠b) {v w : Wedge m n × Wedge m n}
    (hv : pairHom a v) (hw : pairHom b w) (hs : pairHom a (v+w)) : w=0 := by
  apply Prod.ext <;> apply Subtype.ext
  · exact homogeneous_separate ne hv.1 hw.1 hs.1
  · exact homogeneous_separate ne hv.2 hw.2 hs.2

theorem grade_reflect (e : SpecialLinear m n →ₗ[ℂ] Wedge m n × Wedge m n)
    (inj : Function.Injective e)
    (gradedMap : ∀ a (x : SpecialLinear m n), Homogeneous a x.val → pairHom (a+1) (e x))
    (a : ZMod 2) (x : SpecialLinear m n) (h : pairHom (a+1) (e x)) : Homogeneous a x.val := by
  let v := evenSplit x
  let w := oddSplit x
  have he : pairHom 1 (e v.val) := by simpa using gradedMap 0 v.val v.property
  have ho : pairHom 0 (e w.val) := by simpa only [parity_two] using gradedMap 1 w.val w.property
  have hd : v.val + w.val = x := split_sum x
  have P : e v.val + e w.val = e x := by rw [← map_add,hd]
  rcases parity_cases a with rfl|rfl
  · have H := pair_separate (by decide : (1 : ZMod 2)≠0) he ho (by rw [P]; simpa using h)
    have eq : w.val=0 := inj (H.trans e.map_zero.symm)
    have vv : v.val = x := by simpa [eq] using hd
    rw [← vv]
    exact v.property
  · have H := pair_separate (by decide : (0 : ZMod 2)≠1) ho he (by rw [add_comm,P]; simpa only [parity_two] using h)
    have eq : v.val=0 := inj (H.trans e.map_zero.symm)
    have ww : w.val=x := by simpa [eq] using hd
    rw [← ww]
    exact w.property

end X1Lssa

namespace X1Lssa

open OMA.S_arxiv_2208_06502 Matrix LinearMap Module

variable {n : ℕ}

theorem evaluation_graded (a : ZMod 2) (x : SpecialLinear (n+1) n) (hx : Homogeneous a x.val) :
    pairHom (a+1) (evaluation n x) :=
  ⟨tensor_graded hx (seed_odd _),tensor_graded hx (seed_odd _)⟩

theorem evaluation_cocycle {a b : ZMod 2} (x y : SpecialLinear (n+1) n)
    (hx : Homogeneous a x.val) (hy : Homogeneous b y.val) :
    evaluation n (matrixBracket x y hx hy) =
      pairAct (n+1) n x.val (evaluation n y) -
      superSign a b • pairAct (n+1) n y.val (evaluation n x) := by
  apply Prod.ext <;> apply Subtype.ext <;> exact tensor_lie x.val y.val _ hx hy

noncomputable def evaluationEquiv (n : ℕ) : SpecialLinear (n+1) n ≃ₗ[ℂ] PairW n :=
  LinearEquiv.ofBijective (evaluation n) ⟨evaluation_inj n,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm (LinearMap.finrank_le_finrank_of_injective (evaluation_inj n))
        (LinearMap.finrank_le_finrank_of_injective (packing_inj n)))).mp (evaluation_inj n)⟩

noncomputable def compatible (n : ℕ) :
    SpecialLinear (n+1) n →ₗ[ℂ] SpecialLinear (n+1) n →ₗ[ℂ] SpecialLinear (n+1) n :=
  LinearMap.mk₂ ℂ (fun x y => (evaluationEquiv n).symm (pairAct (n+1) n x.val (evaluation n y)))
    (by intro x y z; change (evaluationEquiv n).symm (pairAct (n+1) n (x.val+y.val) _) = _; rw [pair_add_left,map_add])
    (by intro c x y; change (evaluationEquiv n).symm (pairAct (n+1) n (c • x.val) _) = _; rw [pair_smul_left,map_smul])
    (by intro x y z; rw [map_add,map_add,map_add])
    (by intro c x y; rw [map_smul,map_smul,map_smul])

theorem eval_compat (x y : SpecialLinear (n+1) n) :
    evaluation n (compatible n x y) = pairAct (n+1) n x.val (evaluation n y) :=
  (evaluationEquiv n).apply_symm_apply _

theorem compatible_bracket {a b : ZMod 2} (x y : SpecialLinear (n+1) n)
    (hx : Homogeneous a x.val) (hy : Homogeneous b y.val) :
    compatible n x y - superSign a b • compatible n y x = matrixBracket x y hx hy := by
  apply evaluation_inj n
  rw [map_sub,map_smul,eval_compat,eval_compat,evaluation_cocycle]

theorem compatible_rep {a b : ZMod 2} (x y z : SpecialLinear (n+1) n)
    (hx : Homogeneous a x.val) (hy : Homogeneous b y.val) :
    compatible n (matrixBracket x y hx hy) z = compatible n x (compatible n y z) -
      superSign a b • compatible n y (compatible n x z) := by
  apply evaluation_inj n
  rw [map_sub,map_smul]
  simp only [eval_compat]
  exact pairAct_lie x.val y.val hx hy _

theorem existence (n : ℕ) : AdmitsLSSA (n+1) n := by
  refine ⟨compatible n,?_,?_⟩
  · intro a b x y hx hy
    constructor
    · apply grade_reflect (evaluation n) (evaluation_inj n) evaluation_graded
      rw [eval_compat]
      simpa only [add_assoc] using pairAct_hom hx (evaluation_graded b y hy)
    · exact congrArg Subtype.val (compatible_bracket x y hx hy)
  · intro a b c x y z hx hy hz
    have H := compatible_rep x y z hx hy
    rw [← compatible_bracket x y hx hy,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply] at H
    rw [smul_sub]
    linear_combination (norm := abel) H

end X1Lssa

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_06502.main := by
  intro m n hn hmn
  constructor
  · exact X1Lssa.necessity hn hmn
  · rintro rfl
    exact X1Lssa.existence n
