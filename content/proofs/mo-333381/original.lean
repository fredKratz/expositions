/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Synthia Cipher (upstream commit 5b4fc79a5f48b217f5c02a916ffd00fe4a4ee029).
Proof from @shubhamphal (PR #184186, commit c49e65d1b5d07841593e1cd968897c8f3ef474aa).
Source: https://github.com/lefttosolve2/open-math-agents/blob/c49e65d1b5d07841593e1cd968897c8f3ef474aa/proofs/mo-333381.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_333381
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
/-!
# Omega-Periodic Modules over Connected Representation-Infinite Self-Injective Algebras

Source: https://mathoverflow.net/questions/333381
(Rene Marczinzik, *"$\Omega$-periodic modules in selfinjective algebras"*, June 2019)

We prove unconditionally that over any field `K` (of arbitrary characteristic, not assumed
algebraically closed), every connected representation-infinite finite-dimensional self-injective
`K`-algebra `A` (not assumed symmetric, weakly symmetric, or of finite Nakayama order) admitting a
finitely generated indecomposable `Ω`-periodic left `A`-module admits infinitely many pairwise
non-isomorphic finitely generated indecomposable `Ω`-periodic left `A`-modules. We also establish
the full representation-type dichotomy: for any connected finite-dimensional self-injective
`K`-algebra `A` possessing a finitely generated indecomposable `Ω`-periodic module, either `A` is
representation-finite (in which case every non-projective finitely generated indecomposable left
`A`-module is `Ω`-periodic) or `A` admits infinitely many pairwise non-isomorphic finitely
generated indecomposable `Ω`-periodic modules.

## Proof Overview

1. **Fitting's lemma, Krull-Schmidt, and minimal projective covers**: Viewing finitely generated
   left `A`-modules as finite-dimensional `K`-vector spaces, every indecomposable module has a
   local endomorphism ring, finite direct-sum decompositions into indecomposables are unique up to
   permutation and isomorphism, and characteristic-free idempotent lifting (`3 f^2 - 2 f^3`) across
   the nilpotent Jacobson radical `J(A)` produces unique minimal projective covers with superfluous
   kernels.
2. **Self-injectivity and the Heller syzygy operator `Ω`**: Comparing the finite sets of simple
   tops and simple essential socles of the indecomposable projective-injective summands of `A`
   shows that every finitely generated left `A`-module embeds into a finitely generated free
   module, so projective and injective coincide in `mod-A`. On indecomposable non-projective
   modules, `Ω` preserves indecomposability and non-projectivity, is injective on isomorphism
   classes, and characterizes `Ω`-periodicity via `Ω^d(M) ≃ₗ[A] M` for some `d ≥ 1`.
3. **Almost split sequences and syzygy invariance**: Using the exact Nakayama duality pairing
   `D(Hom_A(P, Z)) ≃ₗ[K] Hom_A(Z, D(Hom_A(P, A)))`, we construct unique almost split sequences
   ending and starting at any indecomposable non-projective module, as well as the standard almost
   split sequence `0 → J P → (J P / soc P) × P → P / soc P → 0` for every non-simple indecomposable
   projective `P`. Applying the Horseshoe construction proves that `Ω` sends almost split sequences
   to almost split sequences while acting as `Ω` on the non-projective middle summands.
4. **Component closure and Auslander's finiteness theorem**: Let `InPerClass A X` hold for
   indecomposable `Ω`-periodic modules and for indecomposable projective modules `P` with `J P`
   `Ω`-periodic. If `Ω^d(N) ≃ₗ[A] N`, then `Ω^d` fixes the endpoints and induces a finite-order
   permutation on the isomorphism classes of non-projective indecomposable summands of the middle
   term of the almost split sequences adjacent to `N`, while any projective middle summand `P`
   satisfies `J P ≃ₗ[A] τ N` and has `P / soc P` `Ω`-periodic via the standard sequence (without
   any weak-symmetry assumption). Thus `InPerClass` is closed under all almost split steps. If
   only finitely many isomorphism classes of indecomposable `Ω`-periodic modules existed, then
   `InPerClass` would have bounded `K`-dimension `b`; iterating almost split factorizations
   `2^b - 1` times and applying the Harada-Sai lemma would yield central idempotent splitting of
   `A`, forcing all indecomposable modules into `InPerClass` by connectedness and contradicting
   `IsRepInfinite A`.
-/

namespace Mathoverflow333381

universe u

/-- A ring `A` is connected if it is nontrivial and has no nontrivial central idempotents. -/
def IsConnectedRing (A : Type u) [Ring A] : Prop :=
  Nontrivial A ∧ ∀ e : A, e * e = e → (∀ a : A, e * a = a * e) → e = 0 ∨ e = 1

/-- A module `M` is indecomposable if it is nontrivial and has no nontrivial direct-sum
decomposition. -/
def IsIndecomposable (A : Type u) [Ring A] (M : Type u) [AddCommGroup M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ P Q : Submodule A M, IsCompl P Q → P = ⊥ ∨ Q = ⊥

/-- `A` is representation-infinite: there exist infinitely many pairwise non-isomorphic finitely
generated indecomposable left `A`-modules. -/
def IsRepInfinite (A : Type u) [Ring A] : Prop :=
  ∃ (Ms : ℕ → Type u) (_ : ∀ i, AddCommGroup (Ms i))
    (_ : ∀ i, Module A (Ms i)) (_ : ∀ i, Module.Finite A (Ms i)),
    (∀ i, IsIndecomposable A (Ms i)) ∧
    ∀ i j, i ≠ j → IsEmpty (Ms i ≃ₗ[A] Ms j)

/-- A finitely generated non-projective `A`-module `M` is `Ω`-periodic if `Ω^d(M) ≃ₗ[A] M` for
some `d ≥ 1`, witnessed by a periodic finitely generated projective resolution of length `d`. -/
def IsOmegaPeriodic (A : Type u) [Ring A] (M : Type u) [AddCommGroup M] [Module A M] : Prop :=
  ¬ Module.Projective A M ∧
  ∃ (d : ℕ) (_ : 0 < d)
    (K : Fin (d + 1) → Type u) (_ : ∀ i, AddCommGroup (K i))
    (_ : ∀ i, Module A (K i)) (_ : ∀ i, Module.Finite A (K i))
    (P : Fin d → Type u) (_ : ∀ i, AddCommGroup (P i))
    (_ : ∀ i, Module A (P i)) (_ : ∀ i, Module.Finite A (P i))
    (_ : ∀ i, Module.Projective A (P i))
    (ι : ∀ i : Fin d, K i.succ →ₗ[A] P i)
    (π : ∀ i : Fin d, P i →ₗ[A] K i.castSucc),
    Nonempty (K 0 ≃ₗ[A] M) ∧
    Nonempty (K (Fin.last d) ≃ₗ[A] M) ∧
    ∀ i : Fin d, Function.Injective (ι i) ∧ Function.Surjective (π i) ∧
      LinearMap.ker (π i) = LinearMap.range (ι i)

end Mathoverflow333381

namespace Mathoverflow333381

universe u

/-! ### Section 1: Finite `K`-dimension and Fitting's lemma -/

section KDim

variable (K : Type u) [Field K] (A : Type u) [Ring A] [Algebra K A]

/-- Restricted `K`-vector space structure on any left `A`-module. -/
abbrev kMod (M : Type u) [AddCommGroup M] [Module A M] : Module K M :=
  Module.compHom M (algebraMap K A)

lemma kMod_isScalarTower (M : Type u) [AddCommGroup M] [Module A M] :
    @IsScalarTower K A M _ _ (kMod K A M).toSMul := by
  let _ : Module K M := kMod K A M
  refine ⟨fun c a m => ?_⟩
  change (c • a) • m = algebraMap K A c • (a • m)
  rw [Algebra.smul_def, mul_smul]

lemma kMod_finite [Module.Finite K A] (M : Type u) [AddCommGroup M] [Module A M]
    [Module.Finite A M] : @Module.Finite K M _ _ (kMod K A M) := by
  let _ : Module K M := kMod K A M
  have _ : IsScalarTower K A M := kMod_isScalarTower K A M
  exact Module.Finite.trans A M

/-- `K`-vector space dimension of a left `A`-module. -/
noncomputable def kdim (M : Type u) [AddCommGroup M] [Module A M] : ℕ :=
  @Module.finrank K M _ _ (kMod K A M)

/-- Restriction of an `A`-submodule to a `K`-subspace. -/
def toKSub {M : Type u} [AddCommGroup M] [Module A M] (S : Submodule A M) :
    @Submodule K M _ _ (kMod K A M) := by
  letI := kMod K A M
  exact
    { carrier := S
      add_mem' := S.add_mem
      zero_mem' := S.zero_mem
      smul_mem' := fun c _ hx => S.smul_mem (algebraMap K A c) hx }

/-- Restriction of an `A`-linear map to a `K`-linear map. -/
def toKLin {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (f : M →ₗ[A] N) :
    @LinearMap K K _ _ (RingHom.id K) M N _ _ (kMod K A M) (kMod K A N) := by
  letI := kMod K A M
  letI := kMod K A N
  exact
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun c x => f.map_smul (algebraMap K A c) x }

/-- Restriction of an `A`-linear equivalence to a `K`-linear equivalence. -/
def toKEquiv {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N) :
    @LinearEquiv K K _ _ (RingHom.id K) (RingHom.id K) _ _ M N _ _ (kMod K A M) (kMod K A N) := by
  letI := kMod K A M
  letI := kMod K A N
  exact
    { toLinearMap := toKLin K A e.toLinearMap
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv }

lemma kdim_congr {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N) : kdim K A M = kdim K A N := by
  let _ := kMod K A M
  let _ := kMod K A N
  exact LinearEquiv.finrank_eq (toKEquiv K A e)

variable [Module.Finite K A]

include K in
lemma finite_sub (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]
    (S : Submodule A M) : Module.Finite A S := by
  let _ : Module K M := kMod K A M
  let _ : Module K S := kMod K A S
  have _ : IsScalarTower K A S := kMod_isScalarTower K A S
  have _ : Module.Finite K M := kMod_finite K A M
  have _ : Module.Finite K S := show Module.Finite K (toKSub K A S) from inferInstance
  exact Module.Finite.of_restrictScalars_finite K A S

lemma kdim_pos_iff (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    0 < kdim K A M ↔ Nontrivial M := by
  let _ := kMod K A M
  have _ := kMod_finite K A M
  exact Module.finrank_pos_iff

lemma kdim_eq_zero_iff (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    kdim K A M = 0 ↔ Subsingleton M := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, kdim_pos_iff, not_subsingleton_iff_nontrivial]

lemma kdim_prod (M N : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]
    [AddCommGroup N] [Module A N] [Module.Finite A N] :
    kdim K A (M × N) = kdim K A M + kdim K A N := by
  let _ := kMod K A M
  let _ := kMod K A N
  have _ := kMod_finite K A M
  have _ := kMod_finite K A N
  exact Module.finrank_prod

lemma kdim_sub_le {M : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (S : Submodule A M) : kdim K A S ≤ kdim K A M := by
  let _ := kMod K A M
  have _ := kMod_finite K A M
  exact Submodule.finrank_le (toKSub K A S)

lemma kdim_mono {M : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]
    {S T : Submodule A M} (h : S ≤ T) : kdim K A S ≤ kdim K A T := by
  let _ := kMod K A M
  have _ := kMod_finite K A M
  exact Submodule.finrank_mono (show toKSub K A S ≤ toKSub K A T from h)

lemma eq_of_le_of_kdim_eq {M : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]
    {S T : Submodule A M} (h : S ≤ T) (hd : kdim K A S = kdim K A T) : S = T := by
  let _ := kMod K A M
  have _ := kMod_finite K A M
  have hK : toKSub K A S = toKSub K A T := Submodule.eq_of_le_of_finrank_eq h hd
  ext x
  exact SetLike.ext_iff.mp hK x

lemma eq_top_of_kdim_eq {M : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]
    {S : Submodule A M} (hd : kdim K A S = kdim K A M) : S = ⊤ := by
  let _ := kMod K A M
  have _ := kMod_finite K A M
  have hK : toKSub K A S = ⊤ := Submodule.eq_top_of_finrank_eq hd
  ext x
  exact SetLike.ext_iff.mp hK x

lemma kdim_lt_of_lt {M : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]
    {S T : Submodule A M} (h : S < T) : kdim K A S < kdim K A T :=
  lt_of_le_of_ne (kdim_mono K A h.le) (fun he => h.ne (eq_of_le_of_kdim_eq K A h.le he))

lemma kdim_sup_add_inf {M : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (S T : Submodule A M) :
    kdim K A (S ⊔ T : Submodule A M) + kdim K A (S ⊓ T : Submodule A M) =
      kdim K A S + kdim K A T := by
  let _ := kMod K A M
  have _ := kMod_finite K A M
  have hsup : toKSub K A (S ⊔ T) = toKSub K A S ⊔ toKSub K A T := by
    apply le_antisymm
    · intro x hx
      rcases Submodule.mem_sup.mp hx with ⟨y, hy, z, hz, rfl⟩
      exact Submodule.mem_sup.mpr ⟨y, hy, z, hz, rfl⟩
    · exact sup_le (fun _ hx => Submodule.mem_sup_left hx) (fun _ hx => Submodule.mem_sup_right hx)
  have hinf : toKSub K A (S ⊓ T) = toKSub K A S ⊓ toKSub K A T := rfl
  change Module.finrank K (toKSub K A (S ⊔ T)) + Module.finrank K (toKSub K A (S ⊓ T)) =
    Module.finrank K (toKSub K A S) + Module.finrank K (toKSub K A T)
  rw [hsup, hinf]
  exact Submodule.finrank_sup_add_finrank_inf_eq (toKSub K A S) (toKSub K A T)

lemma kdim_range_add_ker {M N : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]
    [AddCommGroup N] [Module A N] (f : M →ₗ[A] N) :
    kdim K A (LinearMap.range f) + kdim K A (LinearMap.ker f) = kdim K A M := by
  let _ := kMod K A M
  let _ := kMod K A N
  have _ := kMod_finite K A M
  exact LinearMap.finrank_range_add_finrank_ker (toKLin K A f)

lemma kdim_range_le_dom {M N : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]
    [AddCommGroup N] [Module A N] (f : M →ₗ[A] N) :
    kdim K A (LinearMap.range f) ≤ kdim K A M := by
  have h := kdim_range_add_ker K A f
  omega

lemma bijective_of_injective_of_kdim_eq {M N : Type u} [AddCommGroup M] [Module A M]
    [Module.Finite A M] [AddCommGroup N] [Module A N] [Module.Finite A N]
    {f : M →ₗ[A] N} (hinj : Function.Injective f) (hd : kdim K A M = kdim K A N) :
    Function.Bijective f := by
  refine ⟨hinj, ?_⟩
  have hker : kdim K A (LinearMap.ker f) = 0 := by
    have _ : Module.Finite A (LinearMap.ker f) := finite_sub K A M _
    rw [kdim_eq_zero_iff]
    exact ⟨fun a b => Subtype.ext (hinj (by rw [a.2, b.2]))⟩
  have hr : kdim K A (LinearMap.range f) = kdim K A N := by
    have := kdim_range_add_ker K A f
    omega
  exact LinearMap.range_eq_top.mp (eq_top_of_kdim_eq K A hr)

lemma bijective_of_surjective_of_kdim_eq {M N : Type u} [AddCommGroup M] [Module A M]
    [Module.Finite A M] [AddCommGroup N] [Module A N] [Module.Finite A N]
    {f : M →ₗ[A] N} (hsurj : Function.Surjective f) (hd : kdim K A M = kdim K A N) :
    Function.Bijective f := by
  refine ⟨?_, hsurj⟩
  have hr : kdim K A (LinearMap.range f) = kdim K A N := by
    rw [LinearMap.range_eq_top.mpr hsurj]
    exact kdim_congr K A Submodule.topEquiv
  have hker : kdim K A (LinearMap.ker f) = 0 := by
    have := kdim_range_add_ker K A f
    omega
  have _ : Module.Finite A (LinearMap.ker f) := finite_sub K A M _
  have _ : Subsingleton (LinearMap.ker f) := (kdim_eq_zero_iff K A _).mp hker
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.eq_bot_of_subsingleton

lemma isCompl_of_disjoint_of_kdim {M : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]
    {S T : Submodule A M} (hdisj : S ⊓ T = ⊥) (hd : kdim K A S + kdim K A T = kdim K A M) :
    IsCompl S T := by
  refine ⟨disjoint_iff.mpr hdisj, codisjoint_iff.mpr ?_⟩
  have h0 : kdim K A (S ⊓ T : Submodule A M) = 0 := by
    rw [hdisj]
    have _ : Module.Finite A (⊥ : Submodule A M) := finite_sub K A M _
    exact (kdim_eq_zero_iff K A _).mpr inferInstance
  have hsup := kdim_sup_add_inf K A S T
  exact eq_top_of_kdim_eq K A (by omega)

lemma kdim_exact {L E N : Type u} [AddCommGroup L] [Module A L] [Module.Finite A L]
    [AddCommGroup E] [Module A E] [Module.Finite A E]
    [AddCommGroup N] [Module A N] [Module.Finite A N]
    {f : L →ₗ[A] E} {g : E →ₗ[A] N}
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.ker g = LinearMap.range f) :
    kdim K A E = kdim K A L + kdim K A N := by
  have hr : kdim K A (LinearMap.range g) = kdim K A N := by
    rw [LinearMap.range_eq_top.mpr hg]
    exact kdim_congr K A Submodule.topEquiv
  have hk : kdim K A (LinearMap.ker g) = kdim K A L := by
    rw [hfg]
    exact (kdim_congr K A (LinearEquiv.ofInjective f hf)).symm
  have := kdim_range_add_ker K A g
  omega

/-- Descending chains of `A`-submodules in a finite-dimensional module stabilize by `kdim M`. -/
lemma antitone_sub_stabilizes {M : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (F : ℕ → Submodule A M) (hF : Antitone F) :
    ∃ k ≤ kdim K A M, F (k + 1) = F k := by
  by_contra! h
  have hlt : ∀ k ≤ kdim K A M, kdim K A (F (k + 1)) < kdim K A (F k) := fun k hk =>
    kdim_lt_of_lt K A (lt_of_le_of_ne (hF (Nat.le_succ k)) (h k hk))
  have hbound : ∀ k ≤ kdim K A M + 1, kdim K A (F k) + k ≤ kdim K A (F 0) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have ih' := ih (by omega)
      have hs := hlt k (by omega)
      omega
  have := hbound (kdim K A M + 1) le_rfl
  have := kdim_sub_le K A (F 0)
  omega

include K in
/-- Fitting decomposition for an endomorphism of a finitely generated `A`-module. -/
lemma fitting_decomp {M : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (f : Module.End A M) :
    ∃ m : ℕ, 0 < m ∧ IsCompl (LinearMap.ker (f ^ m)) (LinearMap.range (f ^ m)) := by
  have hanti : Antitone (fun k : ℕ => LinearMap.range (f ^ k)) := by
    refine antitone_nat_of_succ_le fun k => ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, by rw [pow_succ, Module.End.mul_apply]⟩
  obtain ⟨k, _, hstab⟩ := antitone_sub_stabilizes K A _ hanti
  let m := k + 1
  have hpow : ∀ t : ℕ, LinearMap.range (f ^ (m + t)) = LinearMap.range (f ^ m) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      apply le_antisymm (hanti (by omega))
      rintro _ ⟨x, rfl⟩
      have hx : (f ^ k) (f x) ∈ LinearMap.range (f ^ (k + 1)) := by
        rw [hstab]; exact ⟨f x, rfl⟩
      rcases hx with ⟨y, hy⟩
      have : (f ^ m) x ∈ LinearMap.range (f ^ (m + t)) := ih.symm ▸ ⟨x, rfl⟩
      rcases this with ⟨z, hz⟩
      have hz' : (f ^ k) z ∈ LinearMap.range (f ^ (k + 1)) := by
        rw [hstab]; exact ⟨z, rfl⟩
      rcases hz' with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      calc (f ^ (m + (t + 1))) w = (f ^ (t + 1)) ((f ^ (k + 1)) w) := by
            rw [show m + (t + 1) = (t + 1) + (k + 1) by omega, pow_add, Module.End.mul_apply]
        _ = (f ^ (t + 1)) ((f ^ k) z) := by rw [hw]
        _ = (f ^ (m + t)) z := by
            rw [← Module.End.mul_apply, ← pow_add, show t + 1 + k = m + t by omega]
        _ = (f ^ m) x := hz
  have h2m : LinearMap.range (f ^ (m + m)) = LinearMap.range (f ^ m) := hpow m
  refine ⟨m, Nat.succ_pos k, isCompl_of_disjoint_of_kdim K A ?_ ?_⟩
  · rw [eq_bot_iff]
    rintro y ⟨hyk, z, rfl⟩
    let g : LinearMap.range (f ^ m) →ₗ[A] LinearMap.range (f ^ m) :=
      LinearMap.restrict (f ^ m) (fun x (hx : x ∈ LinearMap.range (f ^ m)) => by
        rcases hx with ⟨u, rfl⟩
        exact ⟨(f ^ m) u, rfl⟩)
    have hres : g ⟨(f ^ m) z, ⟨z, rfl⟩⟩ = 0 := Subtype.ext hyk
    have hgsurj : Function.Surjective g := by
      rintro ⟨w, hw⟩
      rw [← h2m] at hw
      rcases hw with ⟨u, rfl⟩
      exact ⟨⟨(f ^ m) u, ⟨u, rfl⟩⟩,
        Subtype.ext (by change (f ^ m) ((f ^ m) u) = _; rw [← Module.End.mul_apply, ← pow_add])⟩
    have _ : Module.Finite A (LinearMap.range (f ^ m)) := finite_sub K A M _
    have hgbij := bijective_of_surjective_of_kdim_eq K A hgsurj rfl
    have := hgbij.1 (show g ⟨(f ^ m) z, ⟨z, rfl⟩⟩ = g 0 by rw [map_zero]; exact hres)
    exact congr_arg Subtype.val this
  · rw [add_comm]
    exact kdim_range_add_ker K A (f ^ m)

omit [Field K] [Algebra K A] [Module.Finite K A] in
lemma isUnit_end_iff {M : Type u} [AddCommGroup M] [Module A M] (f : Module.End A M) :
    IsUnit f ↔ Function.Bijective f := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨fun x y h => ?_, fun y => ⟨u.inv y, ?_⟩⟩
    · have := congr_arg u.inv h
      simpa [← Module.End.mul_apply] using this
    · simp [← Module.End.mul_apply]
  · intro hb
    let e := LinearEquiv.ofBijective f hb
    exact ⟨⟨e.toLinearMap, e.symm.toLinearMap,
      LinearMap.ext e.right_inv, LinearMap.ext e.left_inv⟩, rfl⟩

include K in
lemma isUnit_or_nilpotent_of_indecomp {M : Type u} [AddCommGroup M] [Module A M]
    [Module.Finite A M] (hM : IsIndecomposable A M) (f : Module.End A M) :
    IsUnit f ∨ ∃ m : ℕ, f ^ m = 0 := by
  obtain ⟨m, hm, hcompl⟩ := fitting_decomp K A f
  rcases hM.2 _ _ hcompl with hker | hran
  · left
    rw [isUnit_end_iff]
    refine bijective_of_injective_of_kdim_eq K A (fun x y hxy => ?_) rfl
    have hsub : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hpow : (f ^ m) (x - y) = 0 := by
      rcases Nat.exists_eq_succ_of_ne_zero hm.ne' with ⟨k, rfl⟩
      rw [pow_succ, Module.End.mul_apply, hsub, map_zero]
    have : x - y ∈ (⊥ : Submodule A M) := hker ▸ hpow
    exact sub_eq_zero.mp this
  · right
    exact ⟨m, LinearMap.range_eq_bot.mp hran⟩

omit [Field K] [Ring A] [Algebra K A] [Module.Finite K A] in
lemma isUnit_one_sub_of_pow_eq_zero {R : Type*} [Ring R] {x : R} {m : ℕ} (hx : x ^ m = 0) :
    IsUnit (1 - x) := by
  have h1 : ∀ t : ℕ, (1 - x) * (∑ k ∈ Finset.range t, x ^ k) = 1 - x ^ t := fun t => by
    induction t with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, pow_succ']
      abel
  have h2 : ∀ t : ℕ, (∑ k ∈ Finset.range t, x ^ k) * (1 - x) = 1 - x ^ t := fun t => by
    induction t with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, pow_succ]
      abel
  refine ⟨⟨1 - x, ∑ k ∈ Finset.range m, x ^ k, ?_, ?_⟩, rfl⟩
  · rw [h1 m, hx, sub_zero]
  · rw [h2 m, hx, sub_zero]

include K in
/-- Fitting's lemma: for any endomorphism `f` of a finitely generated indecomposable `A`-module,
either `f` or `1 - f` is a unit (i.e. `Module.End A M` is a local ring). -/
lemma isUnit_or_isUnit_one_sub_end {M : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hM : IsIndecomposable A M) (f : Module.End A M) :
    IsUnit f ∨ IsUnit (1 - f) := by
  rcases isUnit_or_nilpotent_of_indecomp K A hM f with hu | ⟨m, hm⟩
  · exact Or.inl hu
  · exact Or.inr (isUnit_one_sub_of_pow_eq_zero hm)

include K in
lemma exists_isUnit_of_sum_eq_one {M : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hM : IsIndecomposable A M) {n : ℕ} (a : Fin n → Module.End A M)
    (h : ∑ i : Fin n, a i = 1) : ∃ i : Fin n, IsUnit (a i) := by
  have _ : Nontrivial M := hM.1
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at h
    exact absurd h.symm one_ne_zero
  | succ n ih =>
    rw [Fin.sum_univ_castSucc] at h
    have hsub : ∑ i : Fin n, a i.castSucc = 1 - a (Fin.last n) := eq_sub_of_add_eq h
    rcases isUnit_or_isUnit_one_sub_end K A hM (a (Fin.last n)) with hu | hu
    · exact ⟨Fin.last n, hu⟩
    · rcases hu with ⟨u, hu'⟩
      have hsum' : ∑ i : Fin n, (↑u⁻¹ : Module.End A M) * a i.castSucc = 1 := by
        rw [← Finset.mul_sum, hsub, ← hu', Units.inv_mul]
      obtain ⟨i, hi⟩ := ih _ hsum'
      refine ⟨i.castSucc, ?_⟩
      have : a i.castSucc = (u : Module.End A M) * ((↑u⁻¹ : Module.End A M) * a i.castSucc) := by
        simp [← mul_assoc]
      rw [this]
      exact u.isUnit.mul hi

omit [Field K] [Algebra K A] [Module.Finite K A] in
lemma idempotent_end_of_indecomp {M : Type u} [AddCommGroup M] [Module A M]
    (hM : IsIndecomposable A M) {e : Module.End A M} (he : e * e = e) : e = 0 ∨ e = 1 := by
  have hcompl : IsCompl (LinearMap.ker e) (LinearMap.range e) := by
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · rw [eq_bot_iff]
      rintro y ⟨hy, x, rfl⟩
      have : (e * e) x = 0 := hy
      rw [he] at this
      exact this
    · rw [eq_top_iff]
      intro x _
      refine Submodule.mem_sup.mpr ⟨x - e x, ?_, e x, ⟨x, rfl⟩, sub_add_cancel x (e x)⟩
      change e (x - e x) = 0
      rw [map_sub, ← Module.End.mul_apply, he, sub_self]
  rcases hM.2 _ _ hcompl with hker | hran
  · right
    ext x
    have hx : x - e x ∈ LinearMap.ker e := by
      change e (x - e x) = 0
      rw [map_sub, ← Module.End.mul_apply, he, sub_self]
    rw [hker] at hx
    exact (sub_eq_zero.mp hx).symm
  · left
    exact LinearMap.range_eq_bot.mp hran

omit [Field K] [Algebra K A] [Module.Finite K A] in
lemma isIndecomposable_of_idempotent_end {M : Type u} [AddCommGroup M] [Module A M]
    [Nontrivial M] (h : ∀ e : Module.End A M, e * e = e → e = 0 ∨ e = 1) :
    IsIndecomposable A M := by
  refine ⟨inferInstance, fun P Q hPQ => ?_⟩
  let p := P.projectionOnto Q hPQ
  let e : Module.End A M := P.subtype.comp p
  have he : e * e = e := by
    ext x
    change (p (p x : M) : M) = (p x : M)
    rw [Submodule.projectionOnto_apply_left]
  rcases h e he with h0 | h1
  · left
    rw [eq_bot_iff]
    intro x hx
    have hzero : e x = 0 := by rw [h0]; rfl
    have hpx : (p x : M) = x := congr_arg Subtype.val
      (Submodule.projectionOnto_apply_left (p := P) (q := Q) hPQ (⟨x, hx⟩ : P))
    exact hpx.symm.trans hzero
  · right
    rw [eq_bot_iff]
    intro x hx
    have hone : e x = x := by rw [h1]; rfl
    have hpx : p x = 0 := Submodule.projectionOnto_apply_right (p := P) (q := Q) hPQ (⟨x, hx⟩ : Q)
    rw [← hone]
    change (p x : M) = 0
    rw [hpx, Submodule.coe_zero]

omit [Field K] [Algebra K A] [Module.Finite K A] in
lemma isIndecomposable_of_equiv {M N : Type u} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) (hM : IsIndecomposable A M) :
    IsIndecomposable A N := by
  have _ : Nontrivial M := hM.1
  have _ : Nontrivial N := e.symm.toEquiv.nontrivial
  refine isIndecomposable_of_idempotent_end A fun f hf => ?_
  let g : Module.End A M := e.symm.toLinearMap.comp (f.comp e.toLinearMap)
  have hg : g * g = g := by
    ext x
    have := LinearMap.congr_fun hf (e x)
    simpa [g, Module.End.mul_apply] using congr_arg e.symm this
  rcases idempotent_end_of_indecomp A hM hg with h0 | h1
  · left
    ext y
    have := LinearMap.congr_fun h0 (e.symm y)
    simpa [g] using congr_arg e this
  · right
    ext y
    have := LinearMap.congr_fun h1 (e.symm y)
    simpa [g] using congr_arg e this

omit [Field K] [Algebra K A] [Module.Finite K A] in
lemma equiv_of_retract_indecomp {M N : Type u} [AddCommGroup M] [Module A M] [Nontrivial M]
    [AddCommGroup N] [Module A N] (hN : IsIndecomposable A N)
    {i : M →ₗ[A] N} {r : N →ₗ[A] M} (h : r.comp i = LinearMap.id) :
    Function.Bijective i := by
  let e : Module.End A N := i.comp r
  have he : e * e = e := by
    ext y
    have := LinearMap.congr_fun h (r y)
    simpa [e, Module.End.mul_apply] using congr_arg i this
  have hinj : Function.Injective i := Function.LeftInverse.injective (LinearMap.congr_fun h)
  rcases idempotent_end_of_indecomp A hN he with h0 | h1
  · exfalso
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    have : i x = 0 := by
      have hrx : r (i x) = x := LinearMap.congr_fun h x
      have := LinearMap.congr_fun h0 (i x)
      simpa [e, hrx] using this
    exact hx (hinj (by rw [this, map_zero]))
  · refine ⟨hinj, fun y => ⟨r y, LinearMap.congr_fun h1 y⟩⟩

end KDim

/-! ### Section 2: Krull-Schmidt, Jacobson radical, and minimal projective covers -/

section KrullSchmidt

variable (K : Type u) [Field K] (A : Type u) [Ring A] [Algebra K A] [Module.Finite K A]

/-- Concatenate two finite module families via `finSumFinEquiv`. -/
abbrev addFam {r t : ℕ} (Y : Fin r → Type u) (Q : Fin t → Type u) (k : Fin (r + t)) : Type u :=
  Sum.elim Y Q (finSumFinEquiv.symm k)

/-- Combine `AddCommGroup` instances across `addFam`. -/
abbrev addCasesACG {r t : ℕ} {Y : Fin r → Type u} {Q : Fin t → Type u}
    (gY : ∀ i, AddCommGroup (Y i)) (gQ : ∀ j, AddCommGroup (Q j)) (k : Fin (r + t)) :
    AddCommGroup (addFam Y Q k) :=
  Sum.casesOn (motive := fun s => AddCommGroup (Sum.elim Y Q s)) (finSumFinEquiv.symm k) gY gQ

/-- Combine `Module A` instances across `addFam`. -/
abbrev addCasesMod {r t : ℕ} {Y : Fin r → Type u} {Q : Fin t → Type u}
    (gY : ∀ i, AddCommGroup (Y i)) (gQ : ∀ j, AddCommGroup (Q j))
    (mY : ∀ i, Module A (Y i)) (mQ : ∀ j, Module A (Q j)) (k : Fin (r + t)) :
    @Module A (addFam Y Q k) _ (addCasesACG gY gQ k).toAddCommMonoid :=
  Sum.casesOn (motive := fun s =>
    @Module A (Sum.elim Y Q s) _
      (Sum.casesOn (motive := fun s => AddCommGroup (Sum.elim Y Q s)) s gY gQ).toAddCommMonoid)
    (finSumFinEquiv.symm k) mY mQ

omit [Field K] [Algebra K A] [Module.Finite K A] in
lemma addCasesFin {r t : ℕ} {Y : Fin r → Type u} {Q : Fin t → Type u}
    (gY : ∀ i, AddCommGroup (Y i)) (gQ : ∀ j, AddCommGroup (Q j))
    (mY : ∀ i, Module A (Y i)) (mQ : ∀ j, Module A (Q j))
    (fY : ∀ i, Module.Finite A (Y i)) (fQ : ∀ j, Module.Finite A (Q j)) (k : Fin (r + t)) :
    @Module.Finite A (addFam Y Q k) _ (addCasesACG gY gQ k).toAddCommMonoid
      (addCasesMod A gY gQ mY mQ k) := by
  unfold addFam addCasesACG addCasesMod
  cases finSumFinEquiv.symm k with
  | inl i => exact fY i
  | inr j => exact fQ j

omit [Field K] [Algebra K A] [Module.Finite K A] in
lemma addCasesInd {r t : ℕ} {Y : Fin r → Type u} {Q : Fin t → Type u}
    (gY : ∀ i, AddCommGroup (Y i)) (gQ : ∀ j, AddCommGroup (Q j))
    (mY : ∀ i, Module A (Y i)) (mQ : ∀ j, Module A (Q j))
    (hY : ∀ i, IsIndecomposable A (Y i)) (hQ : ∀ j, IsIndecomposable A (Q j)) (k : Fin (r + t)) :
    @IsIndecomposable A _ (addFam Y Q k) (addCasesACG gY gQ k)
      (addCasesMod A gY gQ mY mQ k) := by
  unfold addFam addCasesACG addCasesMod
  cases finSumFinEquiv.symm k with
  | inl i => exact hY i
  | inr j => exact hQ j

/-- Pack `(∀ i : Fin r, Y i) × (∀ j : Fin t, Q j)` as a single finite product over `Fin (r + t)`. -/
def prodPiEquiv {r t : ℕ} (Y : Fin r → Type u) [gY : ∀ i, AddCommGroup (Y i)]
    [mY : ∀ i, Module A (Y i)] (Q : Fin t → Type u) [gQ : ∀ j, AddCommGroup (Q j)]
    [mQ : ∀ j, Module A (Q j)] :
    letI := addCasesACG gY gQ
    letI := addCasesMod A gY gQ mY mQ
    ((∀ i, Y i) × (∀ j, Q j)) ≃ₗ[A] (∀ k : Fin (r + t), addFam Y Q k) := by
  letI := addCasesACG gY gQ
  letI := addCasesMod A gY gQ mY mQ
  exact
    { toFun := fun pq k =>
        Sum.casesOn (motive := fun s => Sum.elim Y Q s) (finSumFinEquiv.symm k) pq.1 pq.2
      invFun := fun f =>
        (fun i =>
           cast (congr_arg (Sum.elim Y Q) (finSumFinEquiv.symm_apply_apply (Sum.inl i)))
             (f (finSumFinEquiv (Sum.inl i))),
         fun j =>
           cast (congr_arg (Sum.elim Y Q) (finSumFinEquiv.symm_apply_apply (Sum.inr j)))
             (f (finSumFinEquiv (Sum.inr j))))
      map_add' := fun p q => by
        funext k
        let hstep : ∀ s : Fin r ⊕ Fin t,
            Sum.casesOn (motive := fun s => Sum.elim Y Q s) s (p + q).1 (p + q).2 =
            @HAdd.hAdd _ _ _
              (@instHAdd _ (Sum.casesOn (motive := fun s => AddCommGroup (Sum.elim Y Q s))
                s gY gQ).toAdd)
              (Sum.casesOn (motive := fun s => Sum.elim Y Q s) s p.1 p.2)
              (Sum.casesOn (motive := fun s => Sum.elim Y Q s) s q.1 q.2) := fun s => by
          cases s <;> rfl
        exact hstep (finSumFinEquiv.symm k)
      map_smul' := fun c p => by
        funext k
        let hstep : ∀ s : Fin r ⊕ Fin t,
            Sum.casesOn (motive := fun s => Sum.elim Y Q s) s (c • p).1 (c • p).2 =
            @HSMul.hSMul _ _ _ (@instHSMul _ _ (Sum.casesOn (motive := fun s =>
              @Module A (Sum.elim Y Q s) _
                (Sum.casesOn (motive := fun s => AddCommGroup (Sum.elim Y Q s))
                  s gY gQ).toAddCommMonoid) s mY mQ).toSMul) c
              (Sum.casesOn (motive := fun s => Sum.elim Y Q s) s p.1 p.2) := fun s => by
          cases s <;> rfl
        exact hstep (finSumFinEquiv.symm k)
      left_inv := fun pq => by
        have hinl : ∀ i : Fin r,
            cast (congr_arg (Sum.elim Y Q) (finSumFinEquiv.symm_apply_apply (Sum.inl i)))
              (Sum.casesOn (motive := fun s => Sum.elim Y Q s)
                (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) pq.1 pq.2) = pq.1 i :=
          fun i => by
          generalize finSumFinEquiv.symm_apply_apply (Sum.inl i : Fin r ⊕ Fin t) = h
          generalize finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i : Fin r ⊕ Fin t)) = s at h
          cases h; rfl
        have hinr : ∀ j : Fin t,
            cast (congr_arg (Sum.elim Y Q) (finSumFinEquiv.symm_apply_apply (Sum.inr j)))
              (Sum.casesOn (motive := fun s => Sum.elim Y Q s)
                (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) pq.1 pq.2) = pq.2 j :=
          fun j => by
          generalize finSumFinEquiv.symm_apply_apply (Sum.inr j : Fin r ⊕ Fin t) = h
          generalize finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j : Fin r ⊕ Fin t)) = s at h
          cases h; rfl
        exact Prod.ext (funext hinl) (funext hinr)
      right_inv := fun f => by
        funext k
        dsimp only
        have h : ∀ (s : Fin r ⊕ Fin t) (hs : finSumFinEquiv.symm k = s),
            Sum.casesOn (motive := fun s => Sum.elim Y Q s) s
              (fun i => cast
                (congr_arg (Sum.elim Y Q) (finSumFinEquiv.symm_apply_apply (Sum.inl i)))
                (f (finSumFinEquiv (Sum.inl i))))
              (fun j => cast
                (congr_arg (Sum.elim Y Q) (finSumFinEquiv.symm_apply_apply (Sum.inr j)))
                (f (finSumFinEquiv (Sum.inr j)))) =
            cast (congr_arg (Sum.elim Y Q) hs) (f k) := fun s hs => by
          have hk : k = finSumFinEquiv s := (Equiv.symm_apply_eq finSumFinEquiv).mp hs
          subst hk; cases s <;> rfl
        exact h (finSumFinEquiv.symm k) rfl }

omit [Field K] [Algebra K A] [Module.Finite K A] in
lemma addFam_inl_equiv {r t : ℕ} {Y : Fin r → Type u} {Q : Fin t → Type u}
    (gY : ∀ i, AddCommGroup (Y i)) (gQ : ∀ j, AddCommGroup (Q j))
    (mY : ∀ i, Module A (Y i)) (mQ : ∀ j, Module A (Q j)) (i : Fin r) :
    letI := addCasesACG gY gQ
    letI := addCasesMod A gY gQ mY mQ
    Nonempty (addFam Y Q (finSumFinEquiv (Sum.inl i)) ≃ₗ[A] Y i) := by
  let _ := addCasesACG gY gQ
  let _ := addCasesMod A gY gQ mY mQ
  have h : finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i : Fin r ⊕ Fin t)) = Sum.inl i :=
    finSumFinEquiv.symm_apply_apply _
  unfold addFam addCasesACG addCasesMod
  generalize finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i : Fin r ⊕ Fin t)) = s at h ⊢
  subst h
  exact ⟨LinearEquiv.refl A (Y i)⟩

omit [Field K] [Algebra K A] [Module.Finite K A] in
lemma addFam_inr_equiv {r t : ℕ} {Y : Fin r → Type u} {Q : Fin t → Type u}
    (gY : ∀ i, AddCommGroup (Y i)) (gQ : ∀ j, AddCommGroup (Q j))
    (mY : ∀ i, Module A (Y i)) (mQ : ∀ j, Module A (Q j)) (j : Fin t) :
    letI := addCasesACG gY gQ
    letI := addCasesMod A gY gQ mY mQ
    Nonempty (addFam Y Q (finSumFinEquiv (Sum.inr j)) ≃ₗ[A] Q j) := by
  let _ := addCasesACG gY gQ
  let _ := addCasesMod A gY gQ mY mQ
  have h : finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j : Fin r ⊕ Fin t)) = Sum.inr j :=
    finSumFinEquiv.symm_apply_apply _
  unfold addFam addCasesACG addCasesMod
  generalize finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j : Fin r ⊕ Fin t)) = s at h ⊢
  subst h
  exact ⟨LinearEquiv.refl A (Q j)⟩

include K in
/-- Every finitely generated left `A`-module decomposes as a finite product of finitely generated
indecomposable modules. -/
lemma exists_indecomp_decomp (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    ∃ (r : ℕ) (Y : Fin r → Type u) (_ : ∀ i, AddCommGroup (Y i))
      (_ : ∀ i, Module A (Y i)) (_ : ∀ i, Module.Finite A (Y i)),
      (∀ i, IsIndecomposable A (Y i)) ∧ Nonempty (M ≃ₗ[A] ∀ i, Y i) := by
  suffices ∀ n : ℕ, ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M],
      kdim K A M ≤ n →
      ∃ (r : ℕ) (Y : Fin r → Type u) (_ : ∀ i, AddCommGroup (Y i))
        (_ : ∀ i, Module A (Y i)) (_ : ∀ i, Module.Finite A (Y i)),
        (∀ i, IsIndecomposable A (Y i)) ∧ Nonempty (M ≃ₗ[A] ∀ i, Y i) from
    this (kdim K A M) M le_rfl
  intro n
  induction n with
  | zero =>
    intro M _ _ _ h0
    have _ : Subsingleton M := (kdim_eq_zero_iff K A M).mp (Nat.eq_zero_of_le_zero h0)
    refine ⟨0, fun _ => PUnit.{u + 1}, fun _ => inferInstance, fun _ => inferInstance,
      fun _ => inferInstance, fun i => Fin.elim0 i,
      ⟨{ toFun := fun _ i => Fin.elim0 i
         invFun := fun _ => 0
         map_add' := fun _ _ => funext fun i => Fin.elim0 i
         map_smul' := fun _ _ => funext fun i => Fin.elim0 i
         left_inv := fun x => Subsingleton.elim _ x
         right_inv := fun f => funext fun i => Fin.elim0 i }⟩⟩
  | succ n ih =>
    intro M _ _ _ hle
    by_cases hsub : Subsingleton M
    · exact ih M (by rw [(kdim_eq_zero_iff K A M).mpr hsub]; exact Nat.zero_le n)
    · have hnt : Nontrivial M := not_subsingleton_iff_nontrivial.mp hsub
      by_cases hind : IsIndecomposable A M
      · refine ⟨1, fun _ => M, fun _ => inferInstance, fun _ => inferInstance,
          fun _ => inferInstance, fun _ => hind,
          ⟨(LinearEquiv.funUnique (Fin 1) A M).symm⟩⟩
      · have hsplit : ∃ P Q : Submodule A M, IsCompl P Q ∧ P ≠ ⊥ ∧ Q ≠ ⊥ := by
          by_contra! h
          exact hind ⟨hnt, fun P Q hPQ => by
            by_cases hP : P = ⊥
            · exact Or.inl hP
            · exact Or.inr (h P Q hPQ hP)⟩
        obtain ⟨P, Q, hPQ, hP, hQ⟩ := hsplit
        have _ : Module.Finite A P := finite_sub K A M P
        have _ : Module.Finite A Q := finite_sub K A M Q
        have hPpos : 0 < kdim K A P :=
          (kdim_pos_iff K A P).mpr (Submodule.nontrivial_iff_ne_bot.mpr hP)
        have hQpos : 0 < kdim K A Q :=
          (kdim_pos_iff K A Q).mpr (Submodule.nontrivial_iff_ne_bot.mpr hQ)
        have ePQ : (P × Q) ≃ₗ[A] M := Submodule.prodEquivOfIsCompl P Q hPQ
        have hdPQ : kdim K A P + kdim K A Q = kdim K A M := by
          rw [← kdim_prod K A P Q, kdim_congr K A ePQ]
        obtain ⟨r₁, Y₁, g₁, m₁, f₁, hi₁, ⟨e₁⟩⟩ := ih P (by omega)
        obtain ⟨r₂, Y₂, g₂, m₂, f₂, hi₂, ⟨e₂⟩⟩ := ih Q (by omega)
        let _ := addCasesACG g₁ g₂
        let _ := addCasesMod A g₁ g₂ m₁ m₂
        exact ⟨r₁ + r₂, addFam Y₁ Y₂, addCasesACG g₁ g₂, addCasesMod A g₁ g₂ m₁ m₂,
          addCasesFin A g₁ g₂ m₁ m₂ f₁ f₂, addCasesInd A g₁ g₂ m₁ m₂ hi₁ hi₂,
          ⟨(ePQ.symm.trans (e₁.prodCongr e₂)).trans (prodPiEquiv A Y₁ Y₂)⟩⟩

/-- Single-coordinate inclusion into a finite product of `A`-modules. -/
def piSingle {ι : Type*} [DecidableEq ι] (Y : ι → Type u) [∀ i, AddCommGroup (Y i)]
    [∀ i, Module A (Y i)] (i : ι) : Y i →ₗ[A] ∀ j, Y j :=
  LinearMap.single A Y i

/-- Single-coordinate projection from a finite product of `A`-modules. -/
def piProj {ι : Type*} (Y : ι → Type u) [∀ i, AddCommGroup (Y i)]
    [∀ i, Module A (Y i)] (i : ι) : (∀ j, Y j) →ₗ[A] Y i :=
  LinearMap.proj i

include K in
/-- The Krull-Schmidt theorem for finitely generated left `A`-modules. -/
lemma krull_schmidt :
    ∀ {r s : ℕ} {Y : Fin r → Type u} [∀ i, AddCommGroup (Y i)] [∀ i, Module A (Y i)]
      [∀ i, Module.Finite A (Y i)] {Z : Fin s → Type u} [∀ j, AddCommGroup (Z j)]
      [∀ j, Module A (Z j)] [∀ j, Module.Finite A (Z j)],
      (∀ i, IsIndecomposable A (Y i)) → (∀ j, IsIndecomposable A (Z j)) →
      Nonempty ((∀ i, Y i) ≃ₗ[A] (∀ j, Z j)) →
      ∃ σ : Fin r ≃ Fin s, ∀ i, Nonempty (Y i ≃ₗ[A] Z (σ i))
  | 0, s, Y, _, _, _, Z, _, _, _, _, hZ, ⟨e⟩ => by
    cases s with
    | zero => exact ⟨Equiv.refl (Fin 0), fun i => Fin.elim0 i⟩
    | succ s' =>
      exfalso
      have _ : Nontrivial (Z 0) := (hZ 0).1
      obtain ⟨z, hz⟩ := exists_ne (0 : Z 0)
      have hsub : Subsingleton (∀ i : Fin 0, Y i) := ⟨fun f g => funext fun i => Fin.elim0 i⟩
      have : e.symm (Pi.single 0 z) = 0 := Subsingleton.elim _ _
      have := congr_fun (congr_arg e this) 0
      apply hz
      simpa using this
  | r + 1, s, Y, _, _, _, Z, _, _, _, hY, hZ, ⟨e⟩ => by
    let ι₀ : Y 0 →ₗ[A] ∀ i, Y i := piSingle A Y 0
    let p₀ : (∀ i, Y i) →ₗ[A] Y 0 := piProj A Y 0
    let a : Fin s → Module.End A (Y 0) := fun j =>
      p₀.comp (e.symm.toLinearMap.comp ((piSingle A Z j).comp ((piProj A Z j).comp
        (e.toLinearMap.comp ι₀))))
    have hsum : ∑ j : Fin s, a j = 1 := by
      ext y
      rw [LinearMap.sum_apply, Module.End.one_apply]
      have hterm : ∀ j : Fin s, a j y = p₀ (e.symm (Pi.single j (e (ι₀ y) j))) := fun _ => rfl
      simp_rw [hterm, ← map_sum]
      rw [Finset.univ_sum_single (e (ι₀ y)), e.symm_apply_apply]
      simp [p₀, ι₀, piProj, piSingle]
    obtain ⟨j₀, hj₀⟩ := exists_isUnit_of_sum_eq_one K A (hY 0) a hsum
    rcases hj₀ with ⟨u, hu⟩
    let φ : Y 0 →ₗ[A] Z j₀ := (piProj A Z j₀).comp (e.toLinearMap.comp ι₀)
    let ψ : Z j₀ →ₗ[A] Y 0 :=
      u.inv.comp (p₀.comp (e.symm.toLinearMap.comp (piSingle A Z j₀)))
    have hψφ : ψ.comp φ = LinearMap.id := by
      ext y
      have : (u.inv * a j₀) y = y := by rw [← hu, u.inv_val, Module.End.one_apply]
      simpa [ψ, φ, a, Module.End.mul_apply] using this
    have _ : Nontrivial (Y 0) := (hY 0).1
    have hφbij : Function.Bijective φ := equiv_of_retract_indecomp A (hZ j₀) hψφ
    let α : Y 0 ≃ₗ[A] Z j₀ := LinearEquiv.ofBijective φ hφbij
    let q : (∀ i, Y i) →ₗ[A] Z j₀ := (piProj A Z j₀).comp e.toLinearMap
    let W := LinearMap.ker q
    let eWY : (∀ i : Fin r, Y i.succ) ≃ₗ[A] W :=
      { toFun := fun f =>
          let x : ∀ i : Fin (r + 1), Y i := Fin.cons 0 f
          ⟨x - ι₀ (α.symm (q x)), by
            change q (x - ι₀ (α.symm (q x))) = 0
            rw [map_sub]
            have : q (ι₀ (α.symm (q x))) = α (α.symm (q x)) := rfl
            rw [this, α.apply_symm_apply, sub_self]⟩
        invFun := fun w i => w.1 i.succ
        map_add' := fun f g => by
          apply Subtype.ext
          have hcons : (Fin.cons (0 : Y 0) (f + g) : ∀ i, Y i) = Fin.cons 0 f + Fin.cons 0 g := by
            ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
          change Fin.cons (0 : Y 0) (f + g) - ι₀ (α.symm (q (Fin.cons 0 (f + g)))) =
            (Fin.cons 0 f - ι₀ (α.symm (q (Fin.cons 0 f)))) +
              (Fin.cons 0 g - ι₀ (α.symm (q (Fin.cons 0 g))))
          simp only [hcons, map_add]
          abel
        map_smul' := fun c f => by
          apply Subtype.ext
          have hcons : (Fin.cons (0 : Y 0) (c • f) : ∀ i, Y i) = c • Fin.cons 0 f := by
            ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
          change Fin.cons (0 : Y 0) (c • f) - ι₀ (α.symm (q (Fin.cons 0 (c • f)))) =
            c • (Fin.cons 0 f - ι₀ (α.symm (q (Fin.cons 0 f))))
          simp [hcons, smul_sub]
        left_inv := fun f => by
          ext i
          simp [ι₀, piSingle]
        right_inv := fun w => by
          apply Subtype.ext
          have hsplit : (Fin.cons (0 : Y 0) (fun i : Fin r => w.1 i.succ) : ∀ i, Y i) =
              w.1 - ι₀ (w.1 0) := by
            ext i
            refine Fin.cases ?_ (fun i => ?_) i <;> simp [ι₀, piSingle]
          have hqw : q w.1 = 0 := w.2
          have hqι : q (ι₀ (w.1 0)) = α (w.1 0) := rfl
          change Fin.cons (0 : Y 0) (fun i : Fin r => w.1 i.succ) -
            ι₀ (α.symm (q (Fin.cons 0 (fun i : Fin r => w.1 i.succ)))) = w.1
          simp only [hsplit, map_sub, hqw, zero_sub, hqι, map_neg, α.symm_apply_apply]
          abel }
    rcases s with _ | s'
    · exact Fin.elim0 j₀
    let τ : Fin s' ↪ Fin (s' + 1) := j₀.succAboveEmb
    let eWZ : W ≃ₗ[A] (∀ k : Fin s', Z (τ k)) :=
      { toFun := fun w k => e w.1 (τ k)
        invFun := fun g =>
          let z : ∀ j : Fin (s' + 1), Z j := fun j =>
            if h : j = j₀ then 0
            else
              have hk := Classical.choose_spec (Fin.exists_succAbove_eq h)
              hk ▸ g (Classical.choose (Fin.exists_succAbove_eq h))
          ⟨e.symm z, by change (e (e.symm z)) j₀ = 0; simp [z]⟩
        map_add' := fun w₁ w₂ => by ext k; simp
        map_smul' := fun c w => by ext k; simp
        left_inv := fun w => by
          apply Subtype.ext
          apply e.injective
          rw [e.apply_symm_apply]
          ext j
          by_cases h : j = j₀
          · subst h
            have hqw : e w.1 j = 0 := w.2
            simp [hqw]
          · simp only [dif_neg h]
            generalize Classical.choose (Fin.exists_succAbove_eq h) = k,
              Classical.choose_spec (Fin.exists_succAbove_eq h) = hk
            subst hk; rfl
        right_inv := fun g => by
          ext k
          simp only [e.apply_symm_apply]
          have hne : τ k ≠ j₀ := Fin.succAbove_ne j₀ k
          simp only [dif_neg hne]
          have hstep : ∀ (k' : Fin s') (hk : j₀.succAbove k' = τ k),
              hk ▸ g k' = g k := fun k' hk => by
            have : k' = k := Fin.succAbove_right_injective hk
            subst this; rfl
          exact hstep _ (Classical.choose_spec (Fin.exists_succAbove_eq hne)) }
    have _ : Module.Finite A W := finite_sub K A _ W
    obtain ⟨σ', hσ'⟩ := krull_schmidt (fun i => hY i.succ) (fun k => hZ (τ k))
      ⟨eWY.trans eWZ⟩
    let σ : Fin (r + 1) ≃ Fin (s' + 1) :=
      { toFun := Fin.cases j₀ (fun i => j₀.succAbove (σ' i))
        invFun := fun j =>
          if h : j = j₀ then 0
          else (σ'.symm (Classical.choose (Fin.exists_succAbove_eq h))).succ
        left_inv := fun i => by
          refine Fin.cases ?_ (fun i' => ?_) i
          · dsimp only [Fin.cases_zero]; rw [dif_pos rfl]
          · dsimp only [Fin.cases_succ]
            have hne : j₀.succAbove (σ' i') ≠ j₀ := Fin.succAbove_ne j₀ (σ' i')
            rw [dif_neg hne]
            have hk := Classical.choose_spec (Fin.exists_succAbove_eq hne)
            have heq : Classical.choose (Fin.exists_succAbove_eq hne) = σ' i' :=
              Fin.succAbove_right_injective hk
            rw [heq, σ'.symm_apply_apply]
        right_inv := fun j => by
          by_cases h : j = j₀
          · subst h; dsimp only; rw [dif_pos rfl]; rfl
          · simp only [dif_neg h, Fin.cases_succ, σ'.apply_symm_apply]
            exact Classical.choose_spec (Fin.exists_succAbove_eq h) }
    refine ⟨σ, fun i => Fin.cases ⟨α⟩ (fun i' => hσ' i') i⟩

omit [Field K] [Algebra K A] [Module.Finite K A] in
lemma injective_of_equiv {M N : Type u} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) (hM : Module.Injective A M) :
    Module.Injective A N :=
  { out := fun X Y _ _ _ _ f hf g => by
      obtain ⟨h, hh⟩ := hM.out f hf (e.symm.toLinearMap.comp g)
      exact ⟨e.toLinearMap.comp h, fun x => by
        simpa using congr_arg e (hh x)⟩ }

include K in
/-- Krull-Schmidt cancellation of projective summands: non-projective indecomposable factors match
up to bijection and isomorphism. -/
lemma krull_schmidt_nonproj {r s : ℕ}
    {Y : Fin r → Type u} [gY : ∀ i, AddCommGroup (Y i)] [mY : ∀ i, Module A (Y i)]
    [fY : ∀ i, Module.Finite A (Y i)]
    {Z : Fin s → Type u} [gZ : ∀ j, AddCommGroup (Z j)] [mZ : ∀ j, Module A (Z j)]
    [fZ : ∀ j, Module.Finite A (Z j)]
    {Q₁ Q₂ : Type u} [AddCommGroup Q₁] [Module A Q₁] [Module.Finite A Q₁] [Module.Projective A Q₁]
    [AddCommGroup Q₂] [Module A Q₂] [Module.Finite A Q₂] [Module.Projective A Q₂]
    (hYi : ∀ i, IsIndecomposable A (Y i)) (hYnp : ∀ i, ¬ Module.Projective A (Y i))
    (hZi : ∀ j, IsIndecomposable A (Z j)) (hZnp : ∀ j, ¬ Module.Projective A (Z j))
    (e : ((∀ i, Y i) × Q₁) ≃ₗ[A] ((∀ j, Z j) × Q₂)) :
    ∃ σ : Fin r ≃ Fin s, ∀ i, Nonempty (Y i ≃ₗ[A] Z (σ i)) := by
  obtain ⟨t₁, P₁, gP₁, mP₁, fP₁, hP₁i, ⟨e₁⟩⟩ := exists_indecomp_decomp K A Q₁
  obtain ⟨t₂, P₂, gP₂, mP₂, fP₂, hP₂i, ⟨e₂⟩⟩ := exists_indecomp_decomp K A Q₂
  have hP₁p : ∀ k, Module.Projective A (P₁ k) := fun k =>
    Module.Projective.of_lifting_property fun {E F} _ _ _ _ f g hg => by
      have hQ₁p : Module.Projective A (∀ l, P₁ l) := Module.Projective.of_equiv e₁
      obtain ⟨h, hh⟩ := Module.projective_lifting_property f (g.comp (piProj A P₁ k)) hg
      exact ⟨h.comp (piSingle A P₁ k), by
        ext x; have := LinearMap.congr_fun hh (piSingle A P₁ k x)
        simpa [piProj, piSingle] using this⟩
  have hP₂p : ∀ k, Module.Projective A (P₂ k) := fun k =>
    Module.Projective.of_lifting_property fun {E F} _ _ _ _ f g hg => by
      have hQ₂p : Module.Projective A (∀ l, P₂ l) := Module.Projective.of_equiv e₂
      obtain ⟨h, hh⟩ := Module.projective_lifting_property f (g.comp (piProj A P₂ k)) hg
      exact ⟨h.comp (piSingle A P₂ k), by
        ext x; have := LinearMap.congr_fun hh (piSingle A P₂ k x)
        simpa [piProj, piSingle] using this⟩
  let _ := addCasesACG gY gP₁
  let _ := addCasesMod A gY gP₁ mY mP₁
  have _ := addCasesFin A gY gP₁ mY mP₁ fY fP₁
  let _ := addCasesACG gZ gP₂
  let _ := addCasesMod A gZ gP₂ mZ mP₂
  have _ := addCasesFin A gZ gP₂ mZ mP₂ fZ fP₂
  have hLi := addCasesInd A gY gP₁ mY mP₁ hYi hP₁i
  have hRi := addCasesInd A gZ gP₂ mZ mP₂ hZi hP₂i
  let eBig : (∀ k, addFam Y P₁ k) ≃ₗ[A] (∀ k, addFam Z P₂ k) :=
    (prodPiEquiv A Y P₁).symm.trans
      (((LinearEquiv.refl A _).prodCongr e₁.symm).trans
        (e.trans (((LinearEquiv.refl A _).prodCongr e₂).trans (prodPiEquiv A Z P₂))))
  obtain ⟨τ, hτ⟩ := @krull_schmidt K _ A _ _ _ _ _ (addFam Y P₁)
    (addCasesACG gY gP₁) (addCasesMod A gY gP₁ mY mP₁) (addCasesFin A gY gP₁ mY mP₁ fY fP₁)
    (addFam Z P₂)
    (addCasesACG gZ gP₂) (addCasesMod A gZ gP₂ mZ mP₂) (addCasesFin A gZ gP₂ mZ mP₂ fZ fP₂)
    hLi hRi ⟨eBig⟩
  have hfwd : ∀ i : Fin r, (τ (Fin.castAdd t₁ i)).1 < s := fun i => by
    by_contra hlt
    have hge : s ≤ (τ (Fin.castAdd t₁ i)).1 := not_lt.mp hlt
    let k₂ : Fin t₂ := ⟨(τ (Fin.castAdd t₁ i)).1 - s, by omega⟩
    have hk : τ (Fin.castAdd t₁ i) = finSumFinEquiv (Sum.inr k₂) := Fin.ext (by simp [k₂]; omega)
    obtain ⟨φ⟩ := hτ (finSumFinEquiv (Sum.inl i))
    have hki : finSumFinEquiv (Sum.inl i : Fin r ⊕ Fin t₁) = Fin.castAdd t₁ i := rfl
    obtain ⟨eL⟩ := addFam_inl_equiv A gY gP₁ mY mP₁ i
    obtain ⟨eR⟩ := addFam_inr_equiv A gZ gP₂ mZ mP₂ k₂
    have hφ' : addFam Y P₁ (finSumFinEquiv (Sum.inl i)) ≃ₗ[A]
        addFam Z P₂ (finSumFinEquiv (Sum.inr k₂)) := (hki.symm ▸ hk) ▸ φ
    exact hYnp i (Module.Projective.of_equiv (eL.symm.trans (hφ'.trans eR)).symm)
  have hbwd : ∀ j : Fin s, (τ.symm (Fin.castAdd t₂ j)).1 < r := fun j => by
    by_contra hlt
    have hge : r ≤ (τ.symm (Fin.castAdd t₂ j)).1 := not_lt.mp hlt
    let k₁ : Fin t₁ := ⟨(τ.symm (Fin.castAdd t₂ j)).1 - r, by omega⟩
    have hk : τ.symm (Fin.castAdd t₂ j) = finSumFinEquiv (Sum.inr k₁) :=
      Fin.ext (by simp [k₁]; omega)
    obtain ⟨φ⟩ := hτ (finSumFinEquiv (Sum.inr k₁))
    have hht : τ (finSumFinEquiv (Sum.inr k₁)) = finSumFinEquiv (Sum.inl j) := by
      rw [← hk, τ.apply_symm_apply]; rfl
    obtain ⟨eL⟩ := addFam_inr_equiv A gY gP₁ mY mP₁ k₁
    obtain ⟨eR⟩ := addFam_inl_equiv A gZ gP₂ mZ mP₂ j
    have hφ' : addFam Y P₁ (finSumFinEquiv (Sum.inr k₁)) ≃ₗ[A]
        addFam Z P₂ (finSumFinEquiv (Sum.inl j)) := hht ▸ φ
    exact hZnp j (Module.Projective.of_equiv (eL.symm.trans (hφ'.trans eR)))
  refine ⟨{ toFun := fun i => ⟨(τ (Fin.castAdd t₁ i)).1, hfwd i⟩
            invFun := fun j => ⟨(τ.symm (Fin.castAdd t₂ j)).1, hbwd j⟩
            left_inv := fun i => by
              apply Fin.ext
              have h1 : Fin.castAdd t₂ (⟨(τ (Fin.castAdd t₁ i)).1, hfwd i⟩ : Fin s) =
                  τ (Fin.castAdd t₁ i) := Fin.ext rfl
              change (τ.symm (Fin.castAdd t₂ ⟨(τ (Fin.castAdd t₁ i)).1, hfwd i⟩)).1 = i.1
              rw [h1, τ.symm_apply_apply]; rfl
            right_inv := fun j => by
              apply Fin.ext
              have h1 : Fin.castAdd t₁ (⟨(τ.symm (Fin.castAdd t₂ j)).1, hbwd j⟩ : Fin r) =
                  τ.symm (Fin.castAdd t₂ j) := Fin.ext rfl
              change (τ (Fin.castAdd t₁ ⟨(τ.symm (Fin.castAdd t₂ j)).1, hbwd j⟩)).1 = j.1
              rw [h1, τ.apply_symm_apply]; rfl }, fun i => ?_⟩
  let j : Fin s := ⟨(τ (Fin.castAdd t₁ i)).1, hfwd i⟩
  have hj : τ (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl j) := Fin.ext rfl
  obtain ⟨φ⟩ := hτ (finSumFinEquiv (Sum.inl i))
  obtain ⟨eL⟩ := addFam_inl_equiv A gY gP₁ mY mP₁ i
  obtain ⟨eR⟩ := addFam_inl_equiv A gZ gP₂ mZ mP₂ j
  exact ⟨eL.symm.trans ((hj ▸ φ).trans eR)⟩

include K in
/-- Every finitely generated projective module is a direct summand of `Fin n → A` for some `n`. -/
lemma exists_retract_free_of_fg_proj (P : Type u) [AddCommGroup P] [Module A P] [Module.Finite A P]
    [Module.Projective A P] :
    ∃ (n : ℕ) (Q : Type u) (_ : AddCommGroup Q) (_ : Module A Q) (_ : Module.Finite A Q),
      Nonempty ((P × Q) ≃ₗ[A] (Fin n → A)) := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' A P
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  refine ⟨n, LinearMap.ker π, inferInstance, inferInstance, finite_sub K A _ _, ?_⟩
  exact
    ⟨{ toFun := fun pq => s pq.1 + pq.2.1
       invFun := fun f => (π f, ⟨f - s (π f), by
         change π (f - s (π f)) = 0
         have : π (s (π f)) = π f := LinearMap.congr_fun hs (π f)
         rw [map_sub, this, sub_self]⟩)
       map_add' := fun p q => by simp; abel
       map_smul' := fun c p => by simp
       left_inv := fun pq => by
         have h1 : π (s pq.1) = pq.1 := LinearMap.congr_fun hs pq.1
         have h2 : π pq.2.1 = 0 := pq.2.2
         ext <;> simp [h1, h2]
       right_inv := fun f => by simp }⟩

include K in
/-- Every finitely generated indecomposable projective `A`-module is isomorphic to one of the
finitely many indecomposable direct summands of `A`. -/
lemma finite_indecomp_proj_isoclasses :
    ∃ (m : ℕ) (P : Fin m → Type u) (_ : ∀ i, AddCommGroup (P i))
      (_ : ∀ i, Module A (P i)) (_ : ∀ i, Module.Finite A (P i)),
      (∀ i, IsIndecomposable A (P i)) ∧ (∀ i, Module.Projective A (P i)) ∧
      Nonempty (A ≃ₗ[A] ∀ i, P i) ∧
      ∀ (X : Type u) [AddCommGroup X] [Module A X] [Module.Finite A X] [Module.Projective A X],
        IsIndecomposable A X → ∃ i : Fin m, Nonempty (X ≃ₗ[A] P i) := by
  obtain ⟨m, P, gP, mP, fP, hPi, ⟨eA⟩⟩ := exists_indecomp_decomp K A A
  have hPp : ∀ i, Module.Projective A (P i) := fun i =>
    Module.Projective.of_lifting_property fun {E F} _ _ _ _ f g hg => by
      have _ : Module.Projective A (∀ j, P j) := Module.Projective.of_equiv eA
      obtain ⟨h, hh⟩ := Module.projective_lifting_property f (g.comp (piProj A P i)) hg
      exact ⟨h.comp (piSingle A P i), by
        ext x; have := LinearMap.congr_fun hh (piSingle A P i x)
        simpa [piProj, piSingle] using this⟩
  refine ⟨m, P, gP, mP, fP, hPi, hPp, ⟨eA⟩, fun X _ _ _ _ hXi => ?_⟩
  obtain ⟨n, Q, gQ, mQ, fQ, ⟨ePQ⟩⟩ := exists_retract_free_of_fg_proj K A X
  obtain ⟨t, Z, gZ, mZ, fZ, hZi, ⟨eQ⟩⟩ := exists_indecomp_decomp K A Q
  let X₁ : Fin 1 → Type u := fun _ => X
  let gX₁ : ∀ i, AddCommGroup (X₁ i) := fun _ => inferInstance
  let mX₁ : ∀ i, Module A (X₁ i) := fun _ => inferInstance
  let fX₁ : ∀ i, Module.Finite A (X₁ i) := fun _ => inferInstance
  let _ := addCasesACG gX₁ gZ
  let _ := addCasesMod A gX₁ gZ mX₁ mZ
  have _ := addCasesFin A gX₁ gZ mX₁ mZ fX₁ fZ
  have hYi := addCasesInd A gX₁ gZ mX₁ mZ (fun _ => hXi) hZi
  let eFree : (Fin n → A) ≃ₗ[A] (∀ l : Fin (n * m), P (finProdFinEquiv.symm l).2) :=
    { toFun := fun f l => eA (f (finProdFinEquiv.symm l).1) (finProdFinEquiv.symm l).2
      invFun := fun g a => eA.symm (fun b =>
        cast (congr_arg (fun p : Fin n × Fin m => P p.2) (finProdFinEquiv.symm_apply_apply (a, b)))
          (g (finProdFinEquiv (a, b))))
      map_add' := fun f₁ f₂ => by ext l; simp
      map_smul' := fun c f => by
        ext l
        change eA (c • f (finProdFinEquiv.symm l).1) (finProdFinEquiv.symm l).2 = _
        rw [eA.map_smul]; rfl
      left_inv := fun f => by
        ext a
        have hfn : (fun b : Fin m =>
            cast (congr_arg (fun p : Fin n × Fin m => P p.2)
              (finProdFinEquiv.symm_apply_apply (a, b)))
              (eA (f (finProdFinEquiv.symm (finProdFinEquiv (a, b))).1)
                (finProdFinEquiv.symm (finProdFinEquiv (a, b))).2)) = eA (f a) := by
          ext b
          generalize finProdFinEquiv.symm_apply_apply (a, b) = h
          generalize finProdFinEquiv.symm (finProdFinEquiv (a, b)) = p at h
          cases h; rfl
        change eA.symm _ = f a; rw [hfn, eA.symm_apply_apply]
      right_inv := fun g => by
        ext l
        have hstep : ∀ (p : Fin n × Fin m) (hp : finProdFinEquiv.symm l = p),
            eA (eA.symm (fun b =>
              cast (congr_arg (fun q : Fin n × Fin m => P q.2)
                (finProdFinEquiv.symm_apply_apply (p.1, b)))
                (g (finProdFinEquiv (p.1, b))))) p.2 =
            cast (congr_arg (fun q : Fin n × Fin m => P q.2) hp) (g l) := fun p hp => by
          rw [eA.apply_symm_apply]
          have hl : l = finProdFinEquiv p := (Equiv.symm_apply_eq finProdFinEquiv).mp hp
          rcases p with ⟨a, b⟩; subst hl; rfl
        exact hstep (finProdFinEquiv.symm l) rfl }
  let eL : (∀ k, addFam X₁ Z k) ≃ₗ[A] (X × Q) :=
    (prodPiEquiv A X₁ Z).symm.trans
      ((LinearEquiv.funUnique (Fin 1) A X).prodCongr eQ.symm)
  obtain ⟨σ, hσ⟩ := @krull_schmidt K _ A _ _ _ _ _ (addFam X₁ Z)
    (addCasesACG gX₁ gZ) (addCasesMod A gX₁ gZ mX₁ mZ) (addCasesFin A gX₁ gZ mX₁ mZ fX₁ fZ)
    (fun l => P (finProdFinEquiv.symm l).2) _ _ _
    hYi (fun l => hPi (finProdFinEquiv.symm l).2) ⟨eL.trans (ePQ.trans eFree)⟩
  let k₀ : Fin (1 + t) := finSumFinEquiv (Sum.inl 0)
  obtain ⟨φ⟩ := hσ k₀
  obtain ⟨e0⟩ := addFam_inl_equiv A gX₁ gZ mX₁ mZ 0
  exact ⟨(finProdFinEquiv.symm (σ k₀)).2, ⟨e0.symm.trans φ⟩⟩

include K in
/-- Every nontrivial finitely generated module has a maximal proper submodule. -/
lemma exists_maximal_sub (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Nontrivial M] : ∃ U : Submodule A M, U < ⊤ ∧ IsSimpleModule A (M ⧸ U) := by
  let S : Set ℕ := {d | ∃ U : Submodule A M, U < ⊤ ∧ kdim K A M - 1 - kdim K A U = d}
  have hne : S.Nonempty := ⟨_, ⊥, bot_lt_top, rfl⟩
  classical
  obtain ⟨U, hU, hd⟩ := Nat.find_spec hne
  have hUmax : ∀ V : Submodule A M, U < V → V = ⊤ := fun V hUV => by
    by_contra hV
    have hVlt : V < ⊤ := lt_top_iff_ne_top.mpr hV
    have hlt := kdim_lt_of_lt K A hUV
    have hle : kdim K A V < kdim K A M := by
      have := kdim_lt_of_lt K A hVlt
      rwa [kdim_congr K A Submodule.topEquiv] at this
    have hmin := Nat.find_min' hne ⟨V, hVlt, rfl⟩
    omega
  have hnt : Nontrivial (M ⧸ U) := Submodule.Quotient.nontrivial_iff.mpr hU.ne
  refine ⟨U, hU, { eq_bot_or_eq_top := fun W => ?_ }⟩
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    let V : Submodule A M := W.comap U.mkQ
    have hUV : U < V := by
      refine lt_of_le_of_ne (fun x hx => by
        have h0 : U.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hx
        change U.mkQ x ∈ W; rw [h0]; exact W.zero_mem) ?_
      intro heq
      apply hW
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective U y
      have hxV : x ∈ V := hy
      rw [← heq] at hxV
      exact (Submodule.Quotient.mk_eq_zero U).mpr hxV
    have hVtop := hUmax V hUV
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective U y
    have : x ∈ V := hVtop ▸ Submodule.mem_top
    exact this

include K in
/-- Every nontrivial finitely generated module has a simple submodule. -/
lemma exists_simple_sub (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Nontrivial M] : ∃ S : Submodule A M, IsSimpleModule A S := by
  let T : Set ℕ := {d | ∃ S : Submodule A M, S ≠ ⊥ ∧ kdim K A S = d}
  have hne : T.Nonempty := ⟨_, ⊤, top_ne_bot, kdim_congr K A Submodule.topEquiv⟩
  classical
  obtain ⟨S, hS, hd⟩ := Nat.find_spec hne
  have _ : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS
  refine ⟨S, { eq_bot_or_eq_top := fun W => ?_ }⟩
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    let W' : Submodule A M := W.map S.subtype
    have hW'le : W' ≤ S := by rintro _ ⟨x, _, rfl⟩; exact x.2
    have hW'ne : W' ≠ ⊥ := by
      intro hb
      apply hW
      rw [eq_bot_iff]
      intro x hx
      have : (x : M) ∈ W' := ⟨x, hx, rfl⟩
      rw [hb] at this
      exact Subtype.ext this
    have hmin := Nat.find_min' hne ⟨W', hW'ne, rfl⟩
    have heq : W' = S :=
      eq_of_le_of_kdim_eq K A hW'le (le_antisymm (kdim_mono K A hW'le) (hd ▸ hmin))
    rw [eq_top_iff]
    intro x _
    have : (x : M) ∈ W' := heq.symm ▸ x.2
    rcases this with ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext hyx
    exact this ▸ hy

/-- The Jacobson radical of `A`, defined as the intersection of annihilators of all simple left
`A`-modules in `Type u`. -/
def jac : Submodule A A where
  carrier := {a : A | ∀ (S : Type u) [AddCommGroup S] [Module A S] [IsSimpleModule A S] (x : S),
    a • x = 0}
  add_mem' ha hb S _ _ _ x := by rw [add_smul, ha S x, hb S x, add_zero]
  zero_mem' S _ _ _ x := zero_smul A x
  smul_mem' r a ha S _ _ _ x := by change (r * a) • x = 0; rw [mul_smul, ha S x, smul_zero]

omit [Field K] [Algebra K A] [Module.Finite K A] in
lemma jac_mul_right {a : A} (ha : a ∈ jac A) (b : A) : a * b ∈ jac A :=
  fun S _ _ _ x => by rw [mul_smul]; exact ha S (b • x)

/-- The radical submodule `J(A) • M` of a left `A`-module `M`. -/
def jacSub (M : Type u) [AddCommGroup M] [Module A M] : Submodule A M :=
  Submodule.span A {y : M | ∃ a ∈ jac A, ∃ x : M, y = a • x}

omit [Field K] [Algebra K A] [Module.Finite K A] in
lemma smul_mem_jacSub {M : Type u} [AddCommGroup M] [Module A M] {a : A} (ha : a ∈ jac A)
    (x : M) : a • x ∈ jacSub A M :=
  Submodule.subset_span ⟨a, ha, x, rfl⟩

omit [Field K] [Algebra K A] [Module.Finite K A] in
lemma map_jacSub_le {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (f : M →ₗ[A] N) : (jacSub A M).map f ≤ jacSub A N := by
  rw [Submodule.map_le_iff_le_comap]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, ha, x, rfl⟩
  change f (a • x) ∈ jacSub A N
  rw [map_smul]
  exact smul_mem_jacSub A ha (f x)

include K in
/-- Nakayama's lemma: `J(A) M < M` for every nontrivial finitely generated `A`-module `M`. -/
lemma jacSub_lt_top (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Nontrivial M] : jacSub A M < ⊤ := by
  obtain ⟨U, hU, hS⟩ := exists_maximal_sub K A M
  refine lt_of_le_of_lt (Submodule.span_le.mpr ?_) hU
  rintro _ ⟨a, ha, x, rfl⟩
  have h0 : U.mkQ (a • x) = 0 := by rw [map_smul]; exact ha (M ⧸ U) (U.mkQ x)
  exact (Submodule.Quotient.mk_eq_zero U).mp h0

include K in
/-- Superfluity of `J(A) M`: if `U ⊔ J(A) M = ⊤`, then `U = ⊤`. -/
lemma eq_top_of_sup_jacSub {M : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]
    {U : Submodule A M} (h : U ⊔ jacSub A M = ⊤) : U = ⊤ := by
  by_contra hne
  have _ : Nontrivial (M ⧸ U) := Submodule.Quotient.nontrivial_iff.mpr hne
  have htop : jacSub A (M ⧸ U) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective U y
    have hx : x ∈ U ⊔ jacSub A M := h ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hx with ⟨u, hu, z, hz, rfl⟩
    have hq : U.mkQ (u + z) = U.mkQ z := by
      rw [map_add, show U.mkQ u = 0 from (Submodule.Quotient.mk_eq_zero U).mpr hu, zero_add]
    change U.mkQ (u + z) ∈ jacSub A (M ⧸ U)
    rw [hq]
    exact map_jacSub_le A U.mkQ ⟨z, hz, rfl⟩
  exact (jacSub_lt_top K A (M ⧸ U)).ne htop

/-- Powers `J(A)^k` of the Jacobson radical as left ideals of `A`. -/
def jacPow : ℕ → Submodule A A
  | 0 => ⊤
  | k + 1 => jacSub A (jacPow k) |>.map (jacPow k).subtype

omit [Field K] [Algebra K A] [Module.Finite K A] in
lemma jacPow_antitone : Antitone (jacPow A) :=
  antitone_nat_of_succ_le fun k => by rintro _ ⟨x, _, rfl⟩; exact x.2

include K in
/-- The Jacobson radical of a finite-dimensional `K`-algebra is nilpotent. -/
lemma exists_jacPow_eq_bot : ∃ n : ℕ, jacPow A n = ⊥ := by
  obtain ⟨n, _, hstab⟩ := antitone_sub_stabilizes K A (jacPow A) (jacPow_antitone A)
  refine ⟨n, ?_⟩
  by_contra hne
  have _ : Module.Finite A (jacPow A n) := finite_sub K A A _
  have _ : Nontrivial (jacPow A n) := Submodule.nontrivial_iff_ne_bot.mpr hne
  have htop : jacSub A (jacPow A n) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : (x : A) ∈ jacPow A (n + 1) := hstab.symm ▸ x.2
    rcases hx with ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext hyx
    exact this ▸ hy
  exact (jacSub_lt_top K A (jacPow A n)).ne htop

/-- Iterated radical submodules `J(A)^k M`, defined recursively by `J(A) • (J(A)^k M)`. -/
def jacPowSub (M : Type u) [AddCommGroup M] [Module A M] : ℕ → Submodule A M
  | 0 => ⊤
  | k + 1 => (jacSub A (jacPowSub M k)).map (jacPowSub M k).subtype

include K in
/-- For every finitely generated `A`-module `M`, `J(A)^n M = ⊥` for some `n`. -/
lemma exists_jacPowSub_eq_bot (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    ∃ n : ℕ, jacPowSub A M n = ⊥ := by
  have hanti : Antitone (jacPowSub A M) :=
    antitone_nat_of_succ_le fun k => by rintro _ ⟨x, _, rfl⟩; exact x.2
  obtain ⟨n, _, hstab⟩ := antitone_sub_stabilizes K A (jacPowSub A M) hanti
  refine ⟨n, ?_⟩
  by_contra hne
  have _ : Module.Finite A (jacPowSub A M n) := finite_sub K A M _
  have _ : Nontrivial (jacPowSub A M n) := Submodule.nontrivial_iff_ne_bot.mpr hne
  have htop : jacSub A (jacPowSub A M n) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : (x : M) ∈ jacPowSub A M (n + 1) := hstab.symm ▸ x.2
    rcases hx with ⟨y, hy, hyx⟩
    exact (show y = x from Subtype.ext hyx) ▸ hy
  exact (jacSub_lt_top K A (jacPowSub A M n)).ne htop

omit [Field K] [Algebra K A] [Module.Finite K A] in
lemma map_jacPowSub_le {M : Type u} [AddCommGroup M] [Module A M] (g : Module.End A M) (k : ℕ) :
    (jacPowSub A M k).map g ≤ jacPowSub A M k := by
  induction k with
  | zero => exact le_top
  | succ k ih =>
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    let g' : jacPowSub A M k →ₗ[A] jacPowSub A M k :=
      LinearMap.restrict g (fun x hx => ih ⟨x, hx, rfl⟩)
    exact ⟨g' z, map_jacSub_le A g' ⟨z, hz, rfl⟩, rfl⟩

omit [Field K] [Algebra K A] [Module.Finite K A] in
lemma end_pow_eq_zero_of_range_le_jacSub {M : Type u} [AddCommGroup M] [Module A M]
    {h : Module.End A M} (hh : ∀ x, h x ∈ jacSub A M) {n : ℕ} (hn : jacPowSub A M n = ⊥) :
    h ^ n = 0 := by
  have hmem : ∀ (k : ℕ) (x : M), (h ^ k) x ∈ jacPowSub A M k := fun k => by
    induction k with
    | zero => intro _; exact Submodule.mem_top
    | succ k ih =>
      intro x
      rw [pow_succ, Module.End.mul_apply]
      refine Submodule.span_induction (p := fun y _ => (h ^ k) y ∈ jacPowSub A M (k + 1))
        ?_ (by simp)
        (fun u v _ _ hu hv => by rw [map_add]; exact add_mem hu hv)
        (fun r u _ hu => by rw [map_smul]; exact Submodule.smul_mem _ r hu) (hh x)
      rintro _ ⟨a, ha, y, rfl⟩
      rw [map_smul]
      let z : jacPowSub A M k := ⟨(h ^ k) y, ih y⟩
      exact ⟨a • z, smul_mem_jacSub A ha z, rfl⟩
  ext x
  have : (h ^ n) x ∈ (⊥ : Submodule A M) := hn ▸ hmem n x
  exact this

include K in
/-- Characteristic-free idempotent lifting (`g = 3 f^2 - 2 f^3`) for endomorphisms modulo
`jacSub A M`. -/
lemma lift_idempotent_mod_jacSub {M : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (f : Module.End A M) (hf : ∀ x, (f * f - f) x ∈ jacSub A M) :
    ∃ e : Module.End A M, e * e = e ∧ ∀ x, (e - f) x ∈ jacSub A M := by
  obtain ⟨n, hn⟩ := exists_jacPowSub_eq_bot K A M
  have hnil : (f * f - f) ^ n = 0 := end_pow_eq_zero_of_range_le_jacSub A hf hn
  suffices ∀ (k : ℕ) (f₀ : Module.End A M),
      (∀ x, (f₀ * f₀ - f₀) x ∈ jacSub A M) → (f₀ * f₀ - f₀) ^ k = 0 →
      ∃ e : Module.End A M, e * e = e ∧ ∀ x, (e - f₀) x ∈ jacSub A M from
    this n f hf hnil
  intro k
  induction k with
  | zero =>
    intro f₀ _ h0
    have h0' : (1 : Module.End A M) = 0 := by simpa using h0
    refine ⟨0, zero_mul 0, fun x => ?_⟩
    have hfx : (0 - f₀) x = (1 : Module.End A M) ((0 - f₀) x) := rfl
    rw [hfx, h0']; exact zero_mem _
  | succ k ih =>
    intro f₀ hf₀ hk
    by_cases hk0 : k = 0
    · subst hk0
      have hk' : f₀ * f₀ - f₀ = 0 := by rwa [pow_one] at hk
      exact ⟨f₀, sub_eq_zero.mp hk', fun x => by
        have : (f₀ - f₀) x = 0 := by rw [sub_self]; rfl
        rw [this]; exact zero_mem _⟩
    · let g : Module.End A M := 3 • (f₀ * f₀) - 2 • (f₀ * f₀ * f₀)
      have hgf : g - f₀ = (1 - 2 • f₀) * (f₀ * f₀ - f₀) := by
        dsimp only [g]; noncomm_ring
      have hgg : g * g - g = (4 • (f₀ * f₀) - 4 • f₀ - 3) * ((f₀ * f₀ - f₀) ^ 2) := by
        dsimp only [g]; noncomm_ring
      have hcomm : Commute (4 • (f₀ * f₀) - 4 • f₀ - 3) ((f₀ * f₀ - f₀) ^ 2) := by
        change (4 • (f₀ * f₀) - 4 • f₀ - 3) * ((f₀ * f₀ - f₀) ^ 2) =
          ((f₀ * f₀ - f₀) ^ 2) * (4 • (f₀ * f₀) - 4 • f₀ - 3)
        noncomm_ring
      have hgjac : ∀ x, (g * g - g) x ∈ jacSub A M := fun x => by
        rw [hgg, sq, ← mul_assoc, Module.End.mul_apply]
        exact map_jacSub_le A _ ⟨_, hf₀ x, rfl⟩
      have hgpow : (g * g - g) ^ k = 0 := by
        rw [hgg, hcomm.mul_pow, ← pow_mul]
        have hle : k + 1 ≤ 2 * k := by omega
        rcases Nat.exists_eq_add_of_le hle with ⟨d, hd⟩
        rw [hd, pow_add, hk, zero_mul, mul_zero]
      obtain ⟨e, he, heg⟩ := ih g hgjac hgpow
      refine ⟨e, he, fun x => ?_⟩
      have h1 : (e - f₀) x = (e - g) x + (g - f₀) x := by
        change e x - f₀ x = (e x - g x) + (g x - f₀ x); abel
      rw [h1]
      refine add_mem (heg x) ?_
      rw [hgf, Module.End.mul_apply]
      exact map_jacSub_le A _ ⟨_, hf₀ x, rfl⟩

include K in
/-- `A / J(A)` embeds into a finite product of simple left `A`-modules. -/
lemma exists_embed_semisimple :
    ∃ (t : ℕ) (S : Fin t → Type u) (_ : ∀ i, AddCommGroup (S i))
      (_ : ∀ i, Module A (S i)) (_ : ∀ i, IsSimpleModule A (S i))
      (φ : A →ₗ[A] ∀ i, S i), LinearMap.ker φ = jac A := by
  let P : Set ℕ := {d | ∃ (t : ℕ) (S : Fin t → Type u) (_ : ∀ i, AddCommGroup (S i))
    (_ : ∀ i, Module A (S i)) (_ : ∀ i, IsSimpleModule A (S i))
    (φ : A →ₗ[A] ∀ i, S i), kdim K A (LinearMap.ker φ) = d}
  have hne : P.Nonempty :=
    ⟨_, 0, fun _ => PUnit.{u + 1}, fun _ => inferInstance, fun _ => inferInstance,
      fun i => Fin.elim0 i,
      { toFun := fun _ i => Fin.elim0 i
        map_add' := fun _ _ => funext fun i => Fin.elim0 i
        map_smul' := fun _ _ => funext fun i => Fin.elim0 i }, rfl⟩
  classical
  obtain ⟨t, S, gS, mS, hS, φ, hd⟩ := Nat.find_spec hne
  refine ⟨t, S, gS, mS, hS, φ, le_antisymm ?_ ?_⟩
  · intro a ha T gT mT hTs x
    by_contra hax
    let ψ : A →ₗ[A] T :=
      { toFun := fun b => b • x
        map_add' := fun b c => add_smul b c x
        map_smul' := fun b c => mul_smul b c x }
    let T₁ : Fin 1 → Type u := fun _ => T
    let gT₁ : ∀ i, AddCommGroup (T₁ i) := fun _ => gT
    let mT₁ : ∀ i, Module A (T₁ i) := fun _ => mT
    let S' : Fin (1 + t) → Type u := addFam T₁ S
    let gS' : ∀ k, AddCommGroup (S' k) := addCasesACG gT₁ gS
    let mS' : ∀ k, Module A (S' k) := addCasesMod A gT₁ gS mT₁ mS
    have hS' : ∀ k, IsSimpleModule A (S' k) := fun k => by
      change @IsSimpleModule A _ (addFam T₁ S k) (addCasesACG gT₁ gS k)
        (addCasesMod A gT₁ gS mT₁ mS k)
      unfold addFam addCasesACG addCasesMod
      cases finSumFinEquiv.symm k with
      | inl _ => exact hTs
      | inr j => exact hS j
    let baseMap : A →ₗ[A] (Fin 1 → T) × (∀ j, S j) :=
      { toFun := fun b => (fun _ => ψ b, φ b)
        map_add' := fun b c => Prod.ext (funext fun _ => ψ.map_add b c) (φ.map_add b c)
        map_smul' := fun b c => Prod.ext (funext fun _ => ψ.map_smul b c) (φ.map_smul b c) }
    let φ' : A →ₗ[A] ∀ k, S' k := (prodPiEquiv A T₁ S).toLinearMap.comp baseMap
    have hlt : LinearMap.ker φ' < LinearMap.ker φ := by
      refine lt_of_le_of_ne (fun b hb => funext fun j => ?_) fun heq => hax ?_
      · have hinv := congr_fun
          (congr_arg Prod.snd ((prodPiEquiv A T₁ S).left_inv (fun _ => ψ b, φ b))) j
        have hzero : ((prodPiEquiv A T₁ S).symm (φ' b)).2 j = 0 := by
          have : φ' b = 0 := hb; rw [this, map_zero]; rfl
        exact hinv.symm.trans hzero
      · have ha' : φ' a = 0 := by
          change a ∈ LinearMap.ker φ'; rwa [heq]
        have hinv := congr_fun
          (congr_arg Prod.fst ((prodPiEquiv A T₁ S).left_inv (fun _ => ψ a, φ a))) 0
        have hzero : ((prodPiEquiv A T₁ S).symm (φ' a)).1 0 = 0 := by rw [ha', map_zero]; rfl
        exact hinv.symm.trans hzero
    have hkl := kdim_lt_of_lt K A hlt
    have hmin := Nat.find_min' hne ⟨1 + t, S', gS', mS', hS', φ', rfl⟩
    omega
  · intro a ha
    change φ a = 0
    ext i
    have h1 : φ a = a • φ 1 := by simpa using φ.map_smul a 1
    change φ a i = 0
    rw [h1]; exact ha (S i) (φ 1 i)

include K in
/-- Every finitely generated module annihilated by `J(A)` is semisimple (complemented lattice of
submodules). -/
lemma exists_isCompl_of_jacSub_eq_bot {M : Type u} [AddCommGroup M] [Module A M]
    [Module.Finite A M] (hJ : jacSub A M = ⊥) (U : Submodule A M) :
    ∃ V : Submodule A M, IsCompl U V := by
  obtain ⟨t, S, gS, mS, hS, φ, hker⟩ := exists_embed_semisimple K A
  have hsum_simple : ∀ x : M, x ∈ ⨆ (T : Submodule A M) (_ : IsSimpleModule A T), T := fun x => by
    let evx : A →ₗ[A] M :=
      { toFun := fun a => a • x
        map_add' := fun a b => add_smul a b x
        map_smul' := fun a b => mul_smul a b x }
    have hk : LinearMap.ker φ ≤ LinearMap.ker evx := by
      rw [hker]
      intro a ha
      change a • x = 0
      have : a • x ∈ (⊥ : Submodule A M) := hJ ▸ smul_mem_jacSub A ha x
      exact this
    let R := LinearMap.range φ
    have _ : ∀ i, Module.Finite A (S i) := fun i => by
      have _ := (hS i).nontrivial
      obtain ⟨s, hs⟩ := exists_ne (0 : S i)
      let evs : A →ₗ[A] S i :=
        { toFun := fun a : A => a • s
          map_add' := fun a b => add_smul a b s
          map_smul' := fun a b => mul_smul a b s }
      refine Module.Finite.of_surjective evs ?_
      rw [← LinearMap.range_eq_top]
      rcases eq_bot_or_eq_top (LinearMap.range evs) with hb | ht
      · exfalso; apply hs
        have hmem : (1 : A) • s ∈ (⊥ : Submodule A (S i)) := hb ▸ ⟨1, rfl⟩
        simpa using hmem
      · exact ht
    have _ : Module.Finite A R := finite_sub K A (∀ i, S i) R
    have hcomp_R : ∃ W : Submodule A (∀ i, S i), IsCompl R W := by
      let Q : Set ℕ := {d | ∃ W : Submodule A (∀ i, S i), R ⊓ W = ⊥ ∧
        kdim K A (∀ i, S i) - kdim K A W = d}
      have hQne : Q.Nonempty := ⟨_, ⊥, inf_bot_eq R, rfl⟩
      classical
      obtain ⟨W, hRW, hdW⟩ := Nat.find_spec hQne
      refine ⟨W, ⟨disjoint_iff.mpr hRW, codisjoint_iff.mpr ?_⟩⟩
      rw [eq_top_iff]
      intro f _
      have hfsum : ∑ i : Fin t, piSingle A S i (f i) = f := Finset.univ_sum_single f
      rw [← hfsum]
      refine Submodule.sum_mem _ fun i _ => ?_
      let Ti := LinearMap.range (piSingle A S i)
      have hTi_eq : S i ≃ₗ[A] Ti := LinearEquiv.ofInjective (piSingle A S i) fun u v huv => by
        have := congr_fun huv i; simpa [piSingle] using this
      have _ : IsSimpleModule A (S i) := hS i
      have hTi_s : IsSimpleModule A Ti := IsSimpleModule.congr hTi_eq.symm
      by_cases hle : Ti ≤ R ⊔ W
      · exact hle ⟨f i, rfl⟩
      · exfalso
        have hinf : Ti ⊓ (R ⊔ W) = ⊥ := by
          let L : Submodule A Ti := (R ⊔ W).comap Ti.subtype
          rcases eq_bot_or_eq_top L with hb | ht
          · rw [eq_bot_iff]; intro y ⟨hyT, hyRW⟩
            have : (⟨y, hyT⟩ : Ti) ∈ L := hyRW
            rw [hb] at this; exact congr_arg Subtype.val this
          · exfalso; apply hle; intro y hyT
            have : (⟨y, hyT⟩ : Ti) ∈ L := ht ▸ Submodule.mem_top
            exact this
        let W' := W ⊔ Ti
        have hRW' : R ⊓ W' = ⊥ := by
          rw [eq_bot_iff]; intro y ⟨hyR, hyW'⟩
          rcases Submodule.mem_sup.mp hyW' with ⟨w, hw, z, hz, rfl⟩
          have hzM : z ∈ Ti ⊓ (R ⊔ W) := ⟨hz, by
            have : z = (w + z) - w := by abel
            rw [this]; exact sub_mem (Submodule.mem_sup_left hyR) (Submodule.mem_sup_right hw)⟩
          rw [hinf] at hzM; subst hzM; rw [add_zero] at hyR ⊢
          have : w ∈ R ⊓ W := ⟨hyR, hw⟩
          rw [hRW] at this; exact this
        have hWW' : W < W' := lt_of_le_of_ne le_sup_left fun heq => hle
          (le_trans le_sup_right (le_trans heq.symm.le le_sup_right))
        have hlt := kdim_lt_of_lt K A hWW'
        have hle' := kdim_sub_le K A W'
        have hmin := Nat.find_min' hQne ⟨W', hRW', rfl⟩
        omega
    obtain ⟨W, hRW⟩ := hcomp_R
    let liftR : R →ₗ[A] M :=
      { toFun := fun r => evx (Classical.choose r.2)
        map_add' := fun r₁ r₂ => by
          have h1 := Classical.choose_spec r₁.2
          have h2 := Classical.choose_spec r₂.2
          have h3 := Classical.choose_spec (r₁ + r₂).2
          have : Classical.choose (r₁ + r₂).2 - (Classical.choose r₁.2 + Classical.choose r₂.2) ∈
              LinearMap.ker φ := by
            change φ _ = 0; rw [map_sub, map_add, h1, h2, h3]; exact sub_self _
          have hke : evx (Classical.choose (r₁ + r₂).2 -
              (Classical.choose r₁.2 + Classical.choose r₂.2)) = 0 := hk this
          rw [map_sub, map_add] at hke
          exact sub_eq_zero.mp hke
        map_smul' := fun c r => by
          have h1 := Classical.choose_spec r.2
          have h2 := Classical.choose_spec (c • r).2
          have : Classical.choose (c • r).2 - c • Classical.choose r.2 ∈ LinearMap.ker φ := by
            change φ _ = 0; rw [map_sub, map_smul, h1, h2]; exact sub_self _
          have hke : evx (Classical.choose (c • r).2 - c • Classical.choose r.2) = 0 := hk this
          rw [map_sub, map_smul] at hke
          simpa using sub_eq_zero.mp hke }
    let ψ : (∀ i, S i) →ₗ[A] M := liftR.comp (R.projectionOnto W hRW)
    have hψ1 : ψ (φ 1) = x := by
      have hp : R.projectionOnto W hRW (φ 1) = ⟨φ 1, ⟨1, rfl⟩⟩ :=
        R.projectionOnto_apply_left hRW ⟨φ 1, ⟨1, rfl⟩⟩
      change liftR (R.projectionOnto W hRW (φ 1)) = x
      rw [hp]
      have h1 := Classical.choose_spec (⟨1, rfl⟩ : φ 1 ∈ R)
      have : Classical.choose (⟨1, rfl⟩ : φ 1 ∈ R) - 1 ∈ LinearMap.ker φ := by
        change φ _ = 0; rw [map_sub, h1, sub_self]
      have hke : evx (Classical.choose (⟨1, rfl⟩ : φ 1 ∈ R) - 1) = 0 := hk this
      rw [map_sub] at hke
      change evx _ = x; rw [sub_eq_zero.mp hke]; exact one_smul A x
    have hsum1 : ∑ i : Fin t, piSingle A S i (φ 1 i) = φ 1 := Finset.univ_sum_single (φ 1)
    rw [← hψ1, ← hsum1, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    let _ : IsSimpleModule A (S i) := hS i
    let gi : S i →ₗ[A] M := ψ.comp (piSingle A S i)
    rcases eq_bot_or_eq_top (LinearMap.ker gi) with hkb | hkt
    · have hgi : Function.Injective gi := LinearMap.ker_eq_bot.mp hkb
      have hsi : IsSimpleModule A (LinearMap.range gi) :=
        IsSimpleModule.congr (LinearEquiv.ofInjective gi hgi).symm
      exact Submodule.mem_iSup_of_mem (LinearMap.range gi)
        (Submodule.mem_iSup_of_mem hsi ⟨φ 1 i, rfl⟩)
    · have h0 : gi (φ 1 i) = 0 := by
        change φ 1 i ∈ LinearMap.ker gi; rw [hkt]; exact Submodule.mem_top
      change gi (φ 1 i) ∈ _; rw [h0]; exact zero_mem _
  let Q : Set ℕ := {d | ∃ V : Submodule A M, U ⊓ V = ⊥ ∧ kdim K A M - kdim K A V = d}
  have hQne : Q.Nonempty := ⟨_, ⊥, inf_bot_eq U, rfl⟩
  classical
  obtain ⟨V, hUV, hdV⟩ := Nat.find_spec hQne
  refine ⟨V, ⟨disjoint_iff.mpr hUV, codisjoint_iff.mpr ?_⟩⟩
  by_contra hne
  have hex : ∃ (T : Submodule A M), IsSimpleModule A T ∧ ¬ T ≤ U ⊔ V := by
    by_contra! hall
    apply hne
    rw [eq_top_iff]
    intro x _
    exact (iSup₂_le hall) (hsum_simple x)
  obtain ⟨T, hTs, hTle⟩ := hex
  have hinf : T ⊓ (U ⊔ V) = ⊥ := by
    rcases eq_bot_or_eq_top ((U ⊔ V).comap T.subtype) with hb | ht
    · rw [eq_bot_iff]; intro y ⟨hyT, hyUV⟩
      have : (⟨y, hyT⟩ : T) ∈ (U ⊔ V).comap T.subtype := hyUV
      rw [hb] at this; exact congr_arg Subtype.val this
    · exfalso; apply hTle; intro y hyT
      have : (⟨y, hyT⟩ : T) ∈ (U ⊔ V).comap T.subtype := ht ▸ Submodule.mem_top
      exact this
  let V' := V ⊔ T
  have hUV' : U ⊓ V' = ⊥ := by
    rw [eq_bot_iff]; intro y ⟨hyU, hyV'⟩
    rcases Submodule.mem_sup.mp hyV' with ⟨v, hv, z, hz, rfl⟩
    have hzM : z ∈ T ⊓ (U ⊔ V) := ⟨hz, by
      have : z = (v + z) - v := by abel
      rw [this]; exact sub_mem (Submodule.mem_sup_left hyU) (Submodule.mem_sup_right hv)⟩
    rw [hinf] at hzM; subst hzM; rw [add_zero] at hyU ⊢
    have : v ∈ U ⊓ V := ⟨hyU, hv⟩
    rw [hUV] at this; exact this
  have hVV' : V < V' := lt_of_le_of_ne le_sup_left fun heq => hTle
    (le_trans le_sup_right (le_trans heq.symm.le le_sup_right))
  have hlt := kdim_lt_of_lt K A hVV'
  have hle' := kdim_sub_le K A V'
  have hmin := Nat.find_min' hQne ⟨V', hUV', rfl⟩
  omega

omit [Field K] [Algebra K A] [Module.Finite K A] in
lemma jacSub_quot_jacSub (M : Type u) [AddCommGroup M] [Module A M] :
    jacSub A (M ⧸ jacSub A M) = ⊥ := by
  rw [eq_bot_iff]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, ha, y, rfl⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (jacSub A M) y
  change (jacSub A M).mkQ (a • x) = 0
  exact (Submodule.Quotient.mk_eq_zero _).mpr (smul_mem_jacSub A ha x)

include K in
/-- Existence of minimal projective covers with kernel contained in `J(A) P`. -/
lemma exists_projCover (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module A P) (_ : Module.Finite A P)
      (_ : Module.Projective A P) (π : P →ₗ[A] M),
      Function.Surjective π ∧ LinearMap.ker π ≤ jacSub A P := by
  let S : Set ℕ := {d | ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module A P)
    (_ : Module.Finite A P) (_ : Module.Projective A P) (π : P →ₗ[A] M),
    Function.Surjective π ∧ kdim K A P = d}
  have hne : S.Nonempty := by
    obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' A M
    exact ⟨_, Fin n → A, inferInstance, inferInstance, inferInstance, inferInstance, π, hπ, rfl⟩
  classical
  obtain ⟨P, gP, mP, fP, pP, π, hπ, hd⟩ := Nat.find_spec hne
  refine ⟨P, gP, mP, fP, pP, π, hπ, ?_⟩
  by_contra hle
  let q : P →ₗ[A] P ⧸ jacSub A P := (jacSub A P).mkQ
  let Kbar : Submodule A (P ⧸ jacSub A P) := (LinearMap.ker π).map q
  have hKne : Kbar ≠ ⊥ := fun hb => hle fun x hx => by
    have : q x ∈ Kbar := ⟨x, hx, rfl⟩
    rw [hb] at this
    exact (Submodule.Quotient.mk_eq_zero _).mp this
  obtain ⟨Wbar, hKW⟩ := exists_isCompl_of_jacSub_eq_bot K A (jacSub_quot_jacSub A P) Kbar
  let ebar : Module.End A (P ⧸ jacSub A P) := Wbar.subtype.comp (Wbar.projectionOnto Kbar hKW.symm)
  obtain ⟨f₀, hf₀⟩ := Module.projective_lifting_property q (ebar.comp q)
    (Submodule.Quotient.mk_surjective _)
  have hf₀_id : ∀ x : P, (f₀ * f₀ - f₀) x ∈ jacSub A P := fun x => by
    rw [← Submodule.Quotient.mk_eq_zero]
    change q (f₀ (f₀ x) - f₀ x) = 0
    have h1 : q (f₀ (f₀ x)) = ebar (q (f₀ x)) := LinearMap.congr_fun hf₀ (f₀ x)
    have h2 : q (f₀ x) = ebar (q x) := LinearMap.congr_fun hf₀ x
    have h3 : ebar (ebar (q x)) = ebar (q x) := by
      let pw := Wbar.projectionOnto Kbar hKW.symm
      change (pw (pw (q x) : P ⧸ jacSub A P) : P ⧸ jacSub A P) = (pw (q x) : P ⧸ jacSub A P)
      rw [Submodule.projectionOnto_apply_left]
    rw [map_sub, h1, h2, h3, sub_self]
  obtain ⟨e, he, hef⟩ := lift_idempotent_mod_jacSub K A f₀ hf₀_id
  have hqe : ∀ x : P, q (e x) = ebar (q x) := fun x => by
    have hsub : q (e x) - q (f₀ x) = 0 := by
      rw [← map_sub]; exact (Submodule.Quotient.mk_eq_zero _).mpr (hef x)
    rw [sub_eq_zero.mp hsub]
    exact LinearMap.congr_fun hf₀ x
  let P' := LinearMap.range e
  have _ : Module.Finite A P' := finite_sub K A P P'
  have _ : Module.Projective A P' :=
    Module.Projective.of_lifting_property fun {E F} _ _ _ _ u v hu => by
      let er : P →ₗ[A] P' := LinearMap.rangeRestrict e
      obtain ⟨w, hw⟩ := Module.projective_lifting_property u (v.comp er) hu
      refine ⟨w.comp P'.subtype, ?_⟩
      ext ⟨_, y, rfl⟩
      have hre : er (e y) = ⟨e y, y, rfl⟩ := Subtype.ext (LinearMap.congr_fun he y)
      have := LinearMap.congr_fun hw (e y)
      simpa [hre] using this
  have hsup : P' ⊔ LinearMap.ker π = ⊤ := by
    refine eq_top_of_sup_jacSub K A ?_
    rw [eq_top_iff]
    intro x _
    have hqx : q x - q (e x) ∈ Kbar := by
      rw [hqe x]
      have htop' : q x ∈ Kbar ⊔ Wbar := hKW.codisjoint.eq_top ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp htop' with ⟨a, ha, b, hb, hab⟩
      have heb : ebar (q x) = b := by
        rw [← hab, map_add]
        have ha0 : Wbar.projectionOnto Kbar hKW.symm (⟨a, ha⟩ : Kbar) = 0 :=
          Submodule.projectionOnto_apply_right hKW.symm ⟨a, ha⟩
        have hb1 : Wbar.projectionOnto Kbar hKW.symm (⟨b, hb⟩ : Wbar) = ⟨b, hb⟩ :=
          Submodule.projectionOnto_apply_left hKW.symm ⟨b, hb⟩
        change (Wbar.projectionOnto Kbar hKW.symm a : P ⧸ jacSub A P) +
          (Wbar.projectionOnto Kbar hKW.symm b : P ⧸ jacSub A P) = b
        rw [ha0, hb1, Submodule.coe_zero, zero_add]
      have : q x - ebar (q x) = a := by rw [heb, ← hab]; abel
      rw [this]; exact ha
    rcases hqx with ⟨k, hk, hkq⟩
    have hj : x - e x - k ∈ jacSub A P := (Submodule.Quotient.mk_eq_zero _).mp (by
      change q (x - e x - k) = 0; rw [map_sub, map_sub, hkq, sub_self])
    have hsplit : x = (e x + k) + (x - e x - k) := by abel
    rw [hsplit]
    exact Submodule.mem_sup.mpr ⟨e x + k,
      Submodule.mem_sup.mpr ⟨e x, ⟨x, rfl⟩, k, hk, rfl⟩, _, hj, rfl⟩
  have hπ' : Function.Surjective (π.comp P'.subtype) := fun m => by
    obtain ⟨x, rfl⟩ := hπ m
    have hx : x ∈ P' ⊔ LinearMap.ker π := hsup ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hx with ⟨p', hp', k, hk, rfl⟩
    refine ⟨⟨p', hp'⟩, ?_⟩
    change π p' = π (p' + k)
    rw [map_add, show π k = 0 from hk, add_zero]
  have hlt : P' < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop => hKne ?_
    rw [eq_bot_iff]
    rintro _ ⟨k, hk, rfl⟩
    have hkP' : k ∈ P' := htop ▸ Submodule.mem_top
    rcases hkP' with ⟨y, rfl⟩
    have hey : e (e y) = e y := LinearMap.congr_fun he y
    have h1 : q (e y) = ebar (q (e y)) := by rw [← hqe, hey]
    have h2 : ebar (q (e y)) = 0 := by
      have hmem : q (e y) ∈ Kbar := ⟨e y, hk, rfl⟩
      change (Wbar.projectionOnto Kbar hKW.symm (⟨q (e y), hmem⟩ : Kbar) : P ⧸ jacSub A P) = 0
      rw [Submodule.projectionOnto_apply_right, Submodule.coe_zero]
    rw [h1, h2]; exact zero_mem _
  have hkl : kdim K A P' < kdim K A P := by
    have := kdim_lt_of_lt K A hlt
    rwa [kdim_congr K A Submodule.topEquiv] at this
  have hmin := Nat.find_min' hne ⟨P', inferInstance, inferInstance, inferInstance, inferInstance,
    π.comp P'.subtype, hπ', rfl⟩
  omega

include K in
/-- Every indecomposable projective module `P` has `jacSub A P` as its unique maximal submodule:
`P / jacSub A P` is simple and every proper submodule lies in `jacSub A P`. -/
lemma indecomp_proj_jacSub {P : Type u} [AddCommGroup P] [Module A P] [Module.Finite A P]
    [Module.Projective A P] (hP : IsIndecomposable A P) :
    IsSimpleModule A (P ⧸ jacSub A P) ∧ ∀ U : Submodule A P, U < ⊤ → U ≤ jacSub A P := by
  have _ : Nontrivial P := hP.1
  have hlt : jacSub A P < ⊤ := jacSub_lt_top K A P
  have _ : Nontrivial (P ⧸ jacSub A P) := Submodule.Quotient.nontrivial_iff.mpr hlt.ne
  have hsimp : IsSimpleModule A (P ⧸ jacSub A P) := by
    refine { eq_bot_or_eq_top := fun W => ?_ }
    obtain ⟨V, hWV⟩ := exists_isCompl_of_jacSub_eq_bot K A (jacSub_quot_jacSub A P) W
    let q := (jacSub A P).mkQ
    let ebar : Module.End A (P ⧸ jacSub A P) := W.subtype.comp (W.projectionOnto V hWV)
    obtain ⟨f₀, hf₀⟩ := Module.projective_lifting_property q (ebar.comp q)
      (Submodule.Quotient.mk_surjective _)
    have hf₀_id : ∀ x, (f₀ * f₀ - f₀) x ∈ jacSub A P := fun x => by
      rw [← Submodule.Quotient.mk_eq_zero]
      have h1 : q (f₀ (f₀ x)) = ebar (q (f₀ x)) := LinearMap.congr_fun hf₀ (f₀ x)
      have h2 : q (f₀ x) = ebar (q x) := LinearMap.congr_fun hf₀ x
      have h3 : ebar (ebar (q x)) = ebar (q x) := by
        let pw := W.projectionOnto V hWV
        change (pw (pw (q x) : P ⧸ jacSub A P) : P ⧸ jacSub A P) = (pw (q x) : P ⧸ jacSub A P)
        rw [Submodule.projectionOnto_apply_left]
      change q (f₀ (f₀ x) - f₀ x) = 0
      rw [map_sub, h1, h2, h3, sub_self]
    obtain ⟨e, he, hef⟩ := lift_idempotent_mod_jacSub K A f₀ hf₀_id
    have hqe : ∀ x, q (e x) = ebar (q x) := fun x => by
      have hsub : q (e x) - q (f₀ x) = 0 := by
        rw [← map_sub]; exact (Submodule.Quotient.mk_eq_zero _).mpr (hef x)
      rw [sub_eq_zero.mp hsub]; exact LinearMap.congr_fun hf₀ x
    rcases idempotent_end_of_indecomp A hP he with h0 | h1
    · left; rw [eq_bot_iff]; intro y hy
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      have hq0 : ebar (q x) = 0 := by rw [← hqe, h0]; simp
      have hpw : ebar (q x) = q x := congr_arg Subtype.val
        (W.projectionOnto_apply_left hWV ⟨q x, hy⟩)
      exact hpw.symm.trans hq0
    · right; rw [eq_top_iff]; intro y _
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      have hq1 : ebar (q x) = q x := by rw [← hqe, h1]; rfl
      change q x ∈ W; rw [← hq1]; exact (W.projectionOnto V hWV (q x)).2
  refine ⟨hsimp, fun U hU => ?_⟩
  by_contra hle
  rcases eq_bot_or_eq_top (U.map (jacSub A P).mkQ) with hb | ht
  · apply hle; intro u hu
    have : (jacSub A P).mkQ u ∈ U.map (jacSub A P).mkQ := ⟨u, hu, rfl⟩
    rw [hb] at this
    exact (Submodule.Quotient.mk_eq_zero _).mp this
  · refine hU.ne (eq_top_of_sup_jacSub K A ?_)
    rw [eq_top_iff]; intro x _
    have : (jacSub A P).mkQ x ∈ U.map (jacSub A P).mkQ := ht ▸ Submodule.mem_top
    rcases this with ⟨u, hu, hux⟩
    have hj : x - u ∈ jacSub A P := (Submodule.Quotient.mk_eq_zero _).mp (by
      change (jacSub A P).mkQ (x - u) = 0; rw [map_sub, hux, sub_self])
    exact Submodule.mem_sup.mpr ⟨u, hu, x - u, hj, add_sub_cancel u x⟩

include K in
/-- Uniqueness of minimal projective covers up to isomorphism (preserving the kernels). -/
lemma projCover_unique {M P₁ P₂ : Type u} [AddCommGroup M] [Module A M]
    [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁] [Module.Projective A P₁]
    [AddCommGroup P₂] [Module A P₂] [Module.Finite A P₂] [Module.Projective A P₂]
    {π₁ : P₁ →ₗ[A] M} {π₂ : P₂ →ₗ[A] M}
    (hπ₁ : Function.Surjective π₁) (hk₁ : LinearMap.ker π₁ ≤ jacSub A P₁)
    (hπ₂ : Function.Surjective π₂) (hk₂ : LinearMap.ker π₂ ≤ jacSub A P₂) :
    ∃ e : P₁ ≃ₗ[A] P₂, π₂.comp e.toLinearMap = π₁ := by
  obtain ⟨u, hu⟩ := Module.projective_lifting_property π₂ π₁ hπ₂
  have huf : ∀ x, π₂ (u x) = π₁ x := LinearMap.congr_fun hu
  have husurj : Function.Surjective u := by
    rw [← LinearMap.range_eq_top]
    refine eq_top_of_sup_jacSub K A ?_
    rw [eq_top_iff]; intro y _
    obtain ⟨x, hx⟩ := hπ₁ (π₂ y)
    have hk : y - u x ∈ LinearMap.ker π₂ := by
      change π₂ (y - u x) = 0; rw [map_sub, huf x, hx, sub_self]
    exact Submodule.mem_sup.mpr ⟨u x, ⟨x, rfl⟩, y - u x, hk₂ hk, add_sub_cancel (u x) y⟩
  obtain ⟨v, hv⟩ := Module.projective_lifting_property u LinearMap.id husurj
  have hvf : ∀ y, u (v y) = y := LinearMap.congr_fun hv
  have htop : LinearMap.range v = ⊤ := by
    refine eq_top_of_sup_jacSub K A ?_
    rw [eq_top_iff]; intro x _
    have hk : x - v (u x) ∈ LinearMap.ker π₁ := by
      change π₁ (x - v (u x)) = 0
      rw [map_sub, ← huf x, ← huf (v (u x)), hvf (u x), sub_self]
    exact Submodule.mem_sup.mpr ⟨v (u x), ⟨u x, rfl⟩, x - v (u x), hk₁ hk,
      add_sub_cancel (v (u x)) x⟩
  have huinj : Function.Injective u := fun x y hxy => by
    obtain ⟨a, rfl⟩ := LinearMap.range_eq_top.mp htop x
    obtain ⟨b, rfl⟩ := LinearMap.range_eq_top.mp htop y
    rw [hvf a, hvf b] at hxy; rw [hxy]
  exact ⟨LinearEquiv.ofBijective u ⟨huinj, husurj⟩, hu⟩

include K in
/-- Generalized Schanuel splitting: any surjective map `q : Q →ₗ[A] M` from a finitely generated
projective module splits through any minimal projective cover `π : P →ₗ[A] M`, yielding
`LinearMap.ker q ≃ₗ[A] LinearMap.ker π × R` for a finitely generated projective `R`. -/
lemma projCover_ker_split {M P Q : Type u} [AddCommGroup M] [Module A M]
    [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P]
    [AddCommGroup Q] [Module A Q] [Module.Finite A Q] [Module.Projective A Q]
    {π : P →ₗ[A] M} {q : Q →ₗ[A] M}
    (hπ : Function.Surjective π) (hk : LinearMap.ker π ≤ jacSub A P)
    (hq : Function.Surjective q) :
    ∃ (R : Type u) (_ : AddCommGroup R) (_ : Module A R) (_ : Module.Finite A R)
      (_ : Module.Projective A R),
      Nonempty (Q ≃ₗ[A] P × R) ∧ Nonempty (LinearMap.ker q ≃ₗ[A] LinearMap.ker π × R) := by
  obtain ⟨u, hu⟩ := Module.projective_lifting_property π q hπ
  have huf : ∀ x, π (u x) = q x := LinearMap.congr_fun hu
  have husurj : Function.Surjective u := by
    rw [← LinearMap.range_eq_top]
    refine eq_top_of_sup_jacSub K A ?_
    rw [eq_top_iff]; intro y _
    obtain ⟨x, hx⟩ := hq (π y)
    have hker : y - u x ∈ LinearMap.ker π := by
      change π (y - u x) = 0; rw [map_sub, huf x, hx, sub_self]
    exact Submodule.mem_sup.mpr ⟨u x, ⟨x, rfl⟩, y - u x, hk hker, add_sub_cancel (u x) y⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property u LinearMap.id husurj
  have hsf : ∀ y, u (s y) = y := LinearMap.congr_fun hs
  let R := LinearMap.ker u
  have _ : Module.Finite A R := finite_sub K A Q R
  have hRp : Module.Projective A R :=
    Module.Projective.of_lifting_property fun {E F} _ _ _ _ f g hf => by
      let projR : Q →ₗ[A] R :=
        { toFun := fun x => ⟨x - s (u x), by
            change u (x - s (u x)) = 0; rw [map_sub, hsf (u x), sub_self]⟩
          map_add' := fun x y => by apply Subtype.ext; simp; abel
          map_smul' := fun c x => by apply Subtype.ext; simp [smul_sub] }
      obtain ⟨w, hw⟩ := Module.projective_lifting_property f (g.comp projR) hf
      refine ⟨w.comp R.subtype, ?_⟩
      ext r
      have hr : projR r.1 = r := Subtype.ext (by
        change r.1 - s (u r.1) = r.1; rw [show u r.1 = 0 from r.2, map_zero, sub_zero])
      have := LinearMap.congr_fun hw r.1
      simpa [hr] using this
  have eQ : Q ≃ₗ[A] P × R :=
    { toFun := fun x => (u x, ⟨x - s (u x), by
        change u (x - s (u x)) = 0; rw [map_sub, hsf (u x), sub_self]⟩)
      invFun := fun pr => s pr.1 + pr.2.1
      map_add' := fun x y => by ext <;> simp; abel
      map_smul' := fun c x => by ext <;> simp [smul_sub]
      left_inv := fun x => by simp
      right_inv := fun pr => by
        have h1 : u (s pr.1) = pr.1 := hsf pr.1
        have h2 : u pr.2.1 = 0 := pr.2.2
        ext <;> simp [h1, h2] }
  have eK : LinearMap.ker q ≃ₗ[A] LinearMap.ker π × R :=
    { toFun := fun x =>
        (⟨u x.1, by change π (u x.1) = 0; rw [huf x.1]; exact x.2⟩,
         ⟨x.1 - s (u x.1), by
           change u (x.1 - s (u x.1)) = 0; rw [map_sub, hsf (u x.1), sub_self]⟩)
      invFun := fun kr =>
        ⟨s kr.1.1 + kr.2.1, by
          change q (s kr.1.1 + kr.2.1) = 0
          rw [map_add, ← huf (s kr.1.1), ← huf kr.2.1, hsf kr.1.1,
            show π kr.1.1 = 0 from kr.1.2, show u kr.2.1 = 0 from kr.2.2, map_zero, add_zero]⟩
      map_add' := fun x y => by ext <;> simp; abel
      map_smul' := fun c x => by ext <;> simp [smul_sub]
      left_inv := fun x => by apply Subtype.ext; simp
      right_inv := fun kr => by
        have h1 : u (s kr.1.1) = kr.1.1 := hsf kr.1.1
        have h2 : u kr.2.1 = 0 := kr.2.2
        ext <;> simp [h1, h2] }
  exact ⟨R, inferInstance, inferInstance, inferInstance, hRp, ⟨eQ⟩, ⟨eK⟩⟩

end KrullSchmidt

/-! ### Section 3: Self-injectivity and the Heller syzygy operator `Ω` -/

section SelfInjective

variable (K : Type u) [Field K] (A : Type u) [Ring A] [Algebra K A] [Module.Finite K A]
  [Module.Injective A A]

omit [Field K] [Algebra K A] [Module.Finite K A] [Module.Injective A A] in
lemma injective_prod {M N : Type u} [AddCommGroup M] [Module A M] [hM : Module.Injective A M]
    [AddCommGroup N] [Module A N] [hN : Module.Injective A N] : Module.Injective A (M × N) :=
  { out := fun X Y _ _ _ _ f hf g => by
      obtain ⟨h₁, hh₁⟩ := hM.out f hf ((LinearMap.fst A M N).comp g)
      obtain ⟨h₂, hh₂⟩ := hN.out f hf ((LinearMap.snd A M N).comp g)
      exact ⟨LinearMap.prod h₁ h₂, fun x => Prod.ext (hh₁ x) (hh₂ x)⟩ }

omit [Field K] [Algebra K A] [Module.Finite K A] [Module.Injective A A] in
lemma injective_pi {ι : Type} (Y : ι → Type u) [∀ i, AddCommGroup (Y i)]
    [∀ i, Module A (Y i)] [hY : ∀ i, Module.Injective A (Y i)] :
    Module.Injective A (∀ i, Y i) :=
  { out := fun X Z _ _ _ _ f hf g => by
      choose h hh using fun i => (hY i).out f hf
        ({ toFun := fun x => g x i
           map_add' := fun a b => by rw [map_add]; rfl
           map_smul' := fun c a => by rw [map_smul]; rfl })
      exact ⟨{ toFun := fun z i => h i z
               map_add' := fun z₁ z₂ => funext fun i => (h i).map_add z₁ z₂
               map_smul' := fun c z => funext fun i => (h i).map_smul c z },
        fun x => funext fun i => hh i x⟩ }

omit [Field K] [Algebra K A] [Module.Finite K A] [Module.Injective A A] in
lemma injective_of_retract {M N : Type u} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [hN : Module.Injective A N]
    {i : M →ₗ[A] N} {r : N →ₗ[A] M} (h : r.comp i = LinearMap.id) :
    Module.Injective A M :=
  { out := fun X Y _ _ _ _ f hf g => by
      obtain ⟨w, hw⟩ := hN.out f hf (i.comp g)
      exact ⟨r.comp w, fun x => by
        change r (w (f x)) = g x; rw [hw x]; exact LinearMap.congr_fun h (g x)⟩ }

include K in
/-- Every finitely generated projective `A`-module is injective. -/
lemma injective_of_fg_proj (P : Type u) [AddCommGroup P] [Module A P] [Module.Finite A P]
    [Module.Projective A P] : Module.Injective A P := by
  obtain ⟨n, Q, _, _, _, ⟨e⟩⟩ := exists_retract_free_of_fg_proj K A P
  have _ : Module.Injective A (Fin n → A) := injective_pi A (fun _ : Fin n => A)
  have _ : Module.Injective A (P × Q) := injective_of_equiv A e.symm inferInstance
  exact injective_of_retract A (i := LinearMap.inl A P Q) (r := LinearMap.fst A P Q)
    (by ext; rfl)

omit [Module.Injective A A] in
include K in
/-- Every simple submodule of a finitely generated indecomposable injective module is essential
(hence is its unique simple submodule, the socle). -/
lemma essential_simple_of_indecomp_inj {I : Type u} [AddCommGroup I] [Module A I]
    [Module.Finite A I] [hIinj : Module.Injective A I] (hI : IsIndecomposable A I)
    {S : Submodule A I} (hS : IsSimpleModule A S) (N : Submodule A I) (hN : N ≠ ⊥) :
    S ≤ N := by
  by_contra hle
  have hdisj : S ⊓ N = ⊥ := by
    rcases eq_bot_or_eq_top (N.comap S.subtype) with hb | ht
    · rw [eq_bot_iff]; intro x ⟨hxS, hxN⟩
      have : (⟨x, hxS⟩ : S) ∈ N.comap S.subtype := hxN
      rw [hb] at this; exact congr_arg Subtype.val this
    · exfalso; apply hle; intro x hxS
      have : (⟨x, hxS⟩ : S) ∈ N.comap S.subtype := ht ▸ Submodule.mem_top
      exact this
  let T : Set ℕ := {d | ∃ M : Submodule A I, N ≤ M ∧ S ⊓ M = ⊥ ∧ kdim K A I - kdim K A M = d}
  have hTne : T.Nonempty := ⟨_, N, le_rfl, hdisj, rfl⟩
  classical
  obtain ⟨M, hNM, hSM, hdM⟩ := Nat.find_spec hTne
  let ιS : S →ₗ[A] I ⧸ M := M.mkQ.comp S.subtype
  have hιinj : Function.Injective ιS := fun a b hab => by
    have hm : (a - b : S).1 ∈ M := (Submodule.Quotient.mk_eq_zero M).mp (by
      change ιS a - ιS b = 0; rw [hab, sub_self])
    have : (a - b : S).1 ∈ S ⊓ M := ⟨(a - b).2, hm⟩
    rw [hSM] at this
    exact sub_eq_zero.mp (Subtype.ext this)
  obtain ⟨g, hg⟩ := hIinj.out ιS hιinj S.subtype
  -- Check `g` is injective via maximality of `M`:
  have hginj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hkne
    let M' : Submodule A I := (LinearMap.ker g).comap M.mkQ
    have hMM' : M < M' := by
      refine lt_of_le_of_ne (fun x hx => by
        change g (M.mkQ x) = 0
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero M).mpr hx, map_zero])
        fun heq => hkne ?_
      rw [eq_bot_iff]; intro y hy
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective M y
      have hxM' : x ∈ M' := hy
      rw [← heq] at hxM'
      exact (Submodule.Quotient.mk_eq_zero M).mpr hxM'
    have hSM' : S ⊓ M' = ⊥ := by
      rw [eq_bot_iff]; intro x ⟨hxS, hxM'⟩
      have hgx : g (ιS ⟨x, hxS⟩) = x := hg ⟨x, hxS⟩
      have hg0 : g (ιS ⟨x, hxS⟩) = 0 := hxM'
      exact hgx.symm.trans hg0
    have hlt := kdim_lt_of_lt K A hMM'
    have hle' := kdim_sub_le K A M'
    have hmin := Nat.find_min' hTne ⟨M', le_trans hNM hMM'.le, hSM', rfl⟩
    omega
  -- Now `g ∘ M.mkQ ∈ End A I` is identity on `S ≠ ⊥`, hence not nilpotent, hence bijective!
  let φ : Module.End A I := g.comp M.mkQ
  have hφS : ∀ s : S, φ s.1 = s.1 := fun s => hg s
  rcases isUnit_or_nilpotent_of_indecomp K A hI φ with hu | ⟨k, hk⟩
  · have hbij := (isUnit_end_iff A φ).mp hu
    have hMinj : Function.Injective M.mkQ := fun x y hxy =>
      hbij.1 (show g (M.mkQ x) = g (M.mkQ y) by rw [hxy])
    apply hN
    rw [eq_bot_iff]; intro x hx
    exact hMinj (by
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero M).mpr (hNM hx), map_zero])
  · have _ : Nontrivial S := hS.nontrivial
    obtain ⟨s, hs⟩ := exists_ne (0 : S)
    have hpow : ∀ t : ℕ, (φ ^ t) s.1 = s.1 := fun t => by
      induction t with
      | zero => rfl
      | succ t ih => rw [pow_succ', Module.End.mul_apply, ih, hφS]
    have h0 : (φ ^ k) s.1 = 0 := by rw [hk]; rfl
    exact hs (Subtype.ext ((hpow k).symm.trans h0))

omit [Module.Injective A A] in
include K in
/-- Two finitely generated indecomposable injective modules with isomorphic simple submodules are
isomorphic. -/
lemma indecomp_inj_equiv_of_simple {I₁ I₂ : Type u} [AddCommGroup I₁] [Module A I₁]
    [Module.Finite A I₁] [hI₁ : Module.Injective A I₁]
    [AddCommGroup I₂] [Module A I₂] [Module.Finite A I₂] [hI₂ : Module.Injective A I₂]
    (hi₁ : IsIndecomposable A I₁) (hi₂ : IsIndecomposable A I₂)
    {S₁ : Submodule A I₁} {S₂ : Submodule A I₂}
    (hs₁ : IsSimpleModule A S₁) (eS : S₁ ≃ₗ[A] S₂) : Nonempty (I₁ ≃ₗ[A] I₂) := by
  obtain ⟨g, hg⟩ := hI₂.out S₁.subtype Subtype.val_injective (S₂.subtype.comp eS.toLinearMap)
  have hginj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hne
    have hle := essential_simple_of_indecomp_inj K A hi₁ hs₁ (LinearMap.ker g) hne
    have _ : Nontrivial S₁ := hs₁.nontrivial
    obtain ⟨s, hs⟩ := exists_ne (0 : S₁)
    have hg0 : g s.1 = 0 := hle s.2
    have hgs : g s.1 = (eS s).1 := hg s
    have h0 : (eS s).1 = (eS 0).1 := by rw [map_zero]; exact hgs.symm.trans hg0
    exact hs (eS.injective (Subtype.ext h0))
  obtain ⟨r, hr⟩ := hI₁.out g hginj LinearMap.id
  have _ : Nontrivial I₁ := hi₁.1
  exact ⟨LinearEquiv.ofBijective g
    (equiv_of_retract_indecomp A hi₂ (LinearMap.ext hr))⟩

omit [Module.Injective A A] in
include K in
/-- Two finitely generated indecomposable projective modules with isomorphic simple tops are
isomorphic. -/
lemma indecomp_proj_equiv_of_top {P₁ P₂ : Type u} [AddCommGroup P₁] [Module A P₁]
    [Module.Finite A P₁] [Module.Projective A P₁]
    [AddCommGroup P₂] [Module A P₂] [Module.Finite A P₂] [Module.Projective A P₂]
    (eT : (P₁ ⧸ jacSub A P₁) ≃ₗ[A] (P₂ ⧸ jacSub A P₂)) : Nonempty (P₁ ≃ₗ[A] P₂) := by
  have hq₁ : Function.Surjective (eT.toLinearMap.comp (jacSub A P₁).mkQ) :=
    eT.surjective.comp (Submodule.Quotient.mk_surjective _)
  have hk₁ : LinearMap.ker (eT.toLinearMap.comp (jacSub A P₁).mkQ) ≤ jacSub A P₁ := fun x hx => by
    have : (jacSub A P₁).mkQ x = 0 := eT.injective (by simpa using hx)
    exact (Submodule.Quotient.mk_eq_zero _).mp this
  have hq₂ : Function.Surjective (jacSub A P₂).mkQ := Submodule.Quotient.mk_surjective _
  have hk₂ : LinearMap.ker (jacSub A P₂).mkQ ≤ jacSub A P₂ := fun x hx =>
    (Submodule.Quotient.mk_eq_zero _).mp hx
  obtain ⟨e, _⟩ := projCover_unique K A hq₁ hk₁ hq₂ hk₂
  exact ⟨e⟩

include K in
/-- Over a finite-dimensional left self-injective `K`-algebra, every simple left `A`-module embeds
into `A` (by pigeonhole between simple tops and simple socles of indecomposable projective summands
of `A`). -/
lemma simple_embeds_in_self (S : Type u) [AddCommGroup S] [Module A S] [hSs : IsSimpleModule A S] :
    ∃ f : S →ₗ[A] A, Function.Injective f := by
  classical
  obtain ⟨m, P, gP, mP, fP, hPi, hPp, ⟨eA⟩, _⟩ := finite_indecomp_proj_isoclasses K A
  have hPinj : ∀ i, Module.Injective A (P i) := fun i => injective_of_fg_proj K A (P i)
  have hPnt : ∀ i, Nontrivial (P i) := fun i => (hPi i).1
  choose soc hsoc using fun i => exists_simple_sub K A (P i)
  have htop : ∀ i, IsSimpleModule A (P i ⧸ jacSub A (P i)) := fun i =>
    (indecomp_proj_jacSub K A (hPi i)).1
  -- Deduplicate isomorphism classes of `P i` into a `Finset (Fin m)`.
  let rep : Fin m → Fin m := fun i =>
    have hex : ∃ j : ℕ, ∃ hj : j < m, Nonempty (P i ≃ₗ[A] P ⟨j, hj⟩) :=
      ⟨i.1, i.2, ⟨LinearEquiv.refl A (P i)⟩⟩
    ⟨Nat.find hex, (Nat.find_spec hex).1⟩
  have hrep_spec : ∀ i : Fin m, Nonempty (P i ≃ₗ[A] P (rep i)) ∧
      ∀ k : Fin m, Nonempty (P i ≃ₗ[A] P k) → rep i ≤ k := fun i => by
    have hex : ∃ j : ℕ, ∃ hj : j < m, Nonempty (P i ≃ₗ[A] P ⟨j, hj⟩) :=
      ⟨i.1, i.2, ⟨LinearEquiv.refl A (P i)⟩⟩
    exact ⟨(Nat.find_spec hex).2, fun k hk => Nat.find_min' hex ⟨k.2, hk⟩⟩
  let R : Finset (Fin m) := Finset.univ.image rep
  have hR_disj : ∀ a ∈ R, ∀ b ∈ R, Nonempty (P a ≃ₗ[A] P b) → a = b := fun a ha b hb ⟨eij⟩ => by
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
    exact le_antisymm
      ((hrep_spec i).2 (rep j) ⟨(hrep_spec i).1.some.trans eij⟩)
      ((hrep_spec j).2 (rep i) ⟨(hrep_spec j).1.some.trans eij.symm⟩)
  -- Every simple module `T` is isomorphic to `P a ⧸ jacSub A (P a)` for a unique `a ∈ R`.
  have hex_top : ∀ (T : Type u) [AddCommGroup T] [Module A T] [IsSimpleModule A T],
      ∃ a ∈ R, Nonempty (T ≃ₗ[A] (P a ⧸ jacSub A (P a))) := fun T _ _ hTs => by
    have _ := hTs.nontrivial
    obtain ⟨t, ht⟩ := exists_ne (0 : T)
    let evt : A →ₗ[A] T :=
      { toFun := fun a => a • t, map_add' := fun a b => add_smul a b t,
        map_smul' := fun a b => mul_smul a b t }
    have hex_i : ∃ i : Fin m, evt.comp (eA.symm.toLinearMap.comp (piSingle A P i)) ≠ 0 := by
      by_contra! hall
      apply ht
      have h1 : evt 1 = t := one_smul A t
      rw [← h1, ← eA.symm_apply_apply 1, ← Finset.univ_sum_single (eA 1), map_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      exact LinearMap.congr_fun (hall i) (eA 1 i)
    obtain ⟨i, hi⟩ := hex_i
    obtain ⟨ei⟩ := (hrep_spec i).1
    let a := rep i
    have haR : a ∈ R := Finset.mem_image_of_mem rep (Finset.mem_univ i)
    let ψ : P a →ₗ[A] T :=
      evt.comp (eA.symm.toLinearMap.comp ((piSingle A P i).comp ei.symm.toLinearMap))
    have hψne : ψ ≠ 0 := fun h0 => hi (by
      ext x; have := LinearMap.congr_fun h0 (ei x); simpa [ψ] using this)
    have hψsurj : Function.Surjective ψ := by
      rw [← LinearMap.range_eq_top]
      rcases eq_bot_or_eq_top (LinearMap.range ψ) with hb | htop'
      · exact absurd (LinearMap.range_eq_bot.mp hb) hψne
      · exact htop'
    have hker_lt : LinearMap.ker ψ < ⊤ := lt_top_iff_ne_top.mpr fun ht' =>
      hψne (LinearMap.ker_eq_top.mp ht')
    have hker_le : LinearMap.ker ψ ≤ jacSub A (P a) :=
      (indecomp_proj_jacSub K A (hPi a)).2 _ hker_lt
    have hker_eq : LinearMap.ker ψ = jacSub A (P a) := by
      by_contra hne
      have hlt : LinearMap.ker ψ < jacSub A (P a) := lt_of_le_of_ne hker_le hne
      obtain ⟨x, hxJ, hxK⟩ := SetLike.exists_of_lt hlt
      have hsub : Submodule.map ψ (jacSub A (P a)) ≠ ⊥ := fun hb => hxK (by
        have : ψ x ∈ Submodule.map ψ (jacSub A (P a)) := ⟨x, hxJ, rfl⟩
        rwa [hb] at this)
      have hsub_le := map_jacSub_le A ψ
      have hJT : jacSub A T = ⊥ := by
        rw [eq_bot_iff]; refine Submodule.span_le.mpr ?_
        rintro _ ⟨r, hr, y, rfl⟩; exact hr T y
      exact hsub (eq_bot_iff.mpr (hJT ▸ hsub_le))
    let bar : (P a ⧸ jacSub A (P a)) →ₗ[A] T :=
      Submodule.liftQ (jacSub A (P a)) ψ hker_eq.ge
    have hbij : Function.Bijective bar :=
      ⟨fun u v huv => by
         obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
         obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
         have : x - y ∈ LinearMap.ker ψ := by
           have hxy : ψ x = ψ y := huv
           change ψ (x - y) = 0; rw [map_sub]; exact sub_eq_zero.mpr hxy
         rw [hker_eq] at this
         exact sub_eq_zero.mp ((Submodule.Quotient.mk_eq_zero _).mpr this),
       fun y => by obtain ⟨x, rfl⟩ := hψsurj y; exact ⟨Submodule.Quotient.mk x, rfl⟩⟩
    exact ⟨a, haR, ⟨(LinearEquiv.ofBijective bar hbij).symm⟩⟩
  -- Map `φ : R → R` sending `b ∈ R` to the unique `a ∈ R` with `soc b ≃ top a`.
  let φ : {b // b ∈ R} → {a // a ∈ R} := fun b =>
    let _ := hsoc b.1
    ⟨Classical.choose (hex_top (soc b.1)), (Classical.choose_spec (hex_top (soc b.1))).1⟩
  have hφinj : Function.Injective φ := fun b₁ b₂ h => by
    have _ := hsoc b₁.1
    have _ := hsoc b₂.1
    obtain ⟨e₁⟩ := (Classical.choose_spec (hex_top (soc b₁.1))).2
    obtain ⟨e₂⟩ := (Classical.choose_spec (hex_top (soc b₂.1))).2
    have ha : (φ b₁).1 = (φ b₂).1 := congr_arg Subtype.val h
    have e₂' : soc b₂.1 ≃ₗ[A] (P (φ b₁).1 ⧸ jacSub A (P (φ b₁).1)) := ha ▸ e₂
    obtain ⟨eP⟩ := indecomp_inj_equiv_of_simple K A (hPi b₁.1) (hPi b₂.1) (hsoc b₁.1)
      (e₁.trans e₂'.symm)
    exact Subtype.ext (hR_disj b₁.1 b₁.2 b₂.1 b₂.2 ⟨eP⟩)
  have hφsurj : Function.Surjective φ := Finite.injective_iff_surjective.mp hφinj
  obtain ⟨a, haR, ⟨eS⟩⟩ := hex_top S
  obtain ⟨⟨b, hbR⟩, hba⟩ := hφsurj ⟨a, haR⟩
  have _ := hsoc b
  obtain ⟨eb⟩ := (Classical.choose_spec (hex_top (soc b))).2
  have hba' : (φ ⟨b, hbR⟩).1 = a := congr_arg Subtype.val hba
  have eb' : soc b ≃ₗ[A] (P a ⧸ jacSub A (P a)) := hba' ▸ eb
  let emb : S →ₗ[A] A :=
    eA.symm.toLinearMap.comp ((piSingle A P b).comp
      ((soc b).subtype.comp (eS.trans eb'.symm).toLinearMap))
  have hpi : Function.Injective (piSingle A P b) := fun u v huv => by
    simpa [piSingle] using congr_fun huv b
  exact ⟨emb, eA.symm.injective.comp
    (hpi.comp (Subtype.val_injective.comp (eS.trans eb'.symm).injective))⟩

include K in
/-- Every finitely generated left `A`-module embeds into a finitely generated free module
`Fin k → A`. -/
lemma exists_embed_free (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    ∃ (k : ℕ) (ι : M →ₗ[A] Fin k → A), Function.Injective ι := by
  let S : Set ℕ := {d | ∃ (k : ℕ) (ι : M →ₗ[A] Fin k → A), kdim K A (LinearMap.ker ι) = d}
  have hne : S.Nonempty := ⟨_, 0,
    { toFun := fun _ i => Fin.elim0 i
      map_add' := fun _ _ => funext fun i => Fin.elim0 i
      map_smul' := fun _ _ => funext fun i => Fin.elim0 i }, rfl⟩
  classical
  obtain ⟨k, ι, hd⟩ := Nat.find_spec hne
  refine ⟨k, ι, ?_⟩
  rw [← LinearMap.ker_eq_bot]
  by_contra hkne
  have _ : Module.Finite A (LinearMap.ker ι) := finite_sub K A M _
  have _ : Nontrivial (LinearMap.ker ι) := Submodule.nontrivial_iff_ne_bot.mpr hkne
  obtain ⟨T, hTs⟩ := exists_simple_sub K A (LinearMap.ker ι)
  obtain ⟨f₀, hf₀⟩ := simple_embeds_in_self K A T
  let sub : T →ₗ[A] M := (LinearMap.ker ι).subtype.comp T.subtype
  have hsub : Function.Injective sub := Subtype.val_injective.comp Subtype.val_injective
  obtain ⟨g, hg⟩ := (inferInstance : Module.Injective A A).out sub hsub f₀
  let ι' : M →ₗ[A] Fin (k + 1) → A :=
    { toFun := fun x => Fin.cases (g x) (ι x)
      map_add' := fun x y => funext fun i => Fin.cases (g.map_add x y)
        (fun j => congr_fun (ι.map_add x y) j) i
      map_smul' := fun c x => funext fun i => Fin.cases (g.map_smul c x)
        (fun j => congr_fun (ι.map_smul c x) j) i }
  have hlt : LinearMap.ker ι' < LinearMap.ker ι := by
    refine lt_of_le_of_ne (fun x hx => funext fun j => congr_fun hx j.succ) fun heq => ?_
    have _ := hTs.nontrivial
    obtain ⟨t, ht⟩ := exists_ne (0 : T)
    have hmem : sub t ∈ LinearMap.ker ι' := heq.symm ▸ t.1.2
    have hg0 : g (sub t) = 0 := congr_fun hmem 0
    exact ht (hf₀ (by rw [← hg t, hg0, map_zero]))
  have hkl := kdim_lt_of_lt K A hlt
  have hmin := Nat.find_min' hne ⟨k + 1, ι', rfl⟩
  omega

include K in
/-- Over a finite-dimensional left self-injective `K`-algebra, every finitely generated injective
left `A`-module is projective. -/
lemma projective_of_fg_inj (I : Type u) [AddCommGroup I] [Module A I] [Module.Finite A I]
    [hI : Module.Injective A I] : Module.Projective A I := by
  obtain ⟨k, ι, hι⟩ := exists_embed_free K A I
  obtain ⟨r, hr⟩ := hI.out ι hι LinearMap.id
  exact Module.Projective.of_lifting_property fun {E F} _ _ _ _ f g hf => by
    obtain ⟨w, hw⟩ := Module.projective_lifting_property f (g.comp r) hf
    exact ⟨w.comp ι, LinearMap.ext fun x => by
      have := LinearMap.congr_fun hw (ι x)
      simpa [hr x] using this⟩

include K in
/-- Existence of a minimal injective hull (essential embedding into a finitely generated
injective = projective module) for every finitely generated left `A`-module. -/
lemma exists_injHull (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module A E) (_ : Module.Finite A E)
      (_ : Module.Injective A E) (ι : M →ₗ[A] E),
      Function.Injective ι ∧ ∀ N : Submodule A E, N ≠ ⊥ → LinearMap.range ι ⊓ N ≠ ⊥ := by
  let S : Set ℕ := {d | ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module A E)
    (_ : Module.Finite A E) (_ : Module.Injective A E) (ι : M →ₗ[A] E),
    Function.Injective ι ∧ kdim K A E = d}
  have hne : S.Nonempty := by
    obtain ⟨k, ι, hι⟩ := exists_embed_free K A M
    exact ⟨_, Fin k → A, inferInstance, inferInstance, inferInstance,
      injective_pi A (fun _ : Fin k => A), ι, hι, rfl⟩
  classical
  obtain ⟨E, gE, mE, fE, iE, ι, hι, hd⟩ := Nat.find_spec hne
  refine ⟨E, gE, mE, fE, iE, ι, hι, fun N hN hdisj => ?_⟩
  let T : Set ℕ := {d | ∃ L : Submodule A E, N ≤ L ∧ LinearMap.range ι ⊓ L = ⊥ ∧
    kdim K A E - kdim K A L = d}
  have hTne : T.Nonempty := ⟨_, N, le_rfl, hdisj, rfl⟩
  obtain ⟨L, hNL, hRL, hdL⟩ := Nat.find_spec hTne
  let ι' : M →ₗ[A] E ⧸ L := L.mkQ.comp ι
  have hι' : Function.Injective ι' := fun x y hxy => by
    have hL : ι (x - y) ∈ L := (Submodule.Quotient.mk_eq_zero L).mp (by
      rw [map_sub, ← Submodule.mkQ_apply, map_sub]; exact sub_eq_zero.mpr hxy)
    have : ι (x - y) ∈ LinearMap.range ι ⊓ L := ⟨⟨x - y, rfl⟩, hL⟩
    rw [hRL] at this
    exact sub_eq_zero.mp (hι (by rwa [map_zero]))
  obtain ⟨g, hg⟩ := iE.out ι' hι' ι
  have hginj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hkne
    let L' : Submodule A E := (LinearMap.ker g).comap L.mkQ
    have hLL' : L < L' := by
      refine lt_of_le_of_ne (fun x hx => by
        change g (L.mkQ x) = 0
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr hx, map_zero])
        fun heq => hkne ?_
      rw [eq_bot_iff]; intro y hy
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective L y
      have hxL' : x ∈ L' := hy; rw [← heq] at hxL'
      exact (Submodule.Quotient.mk_eq_zero L).mpr hxL'
    have hRL' : LinearMap.range ι ⊓ L' = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨⟨x, rfl⟩, hxL'⟩
      have h1 : g (ι' x) = ι x := hg x
      have h2 : g (ι' x) = 0 := hxL'
      exact h1.symm.trans h2
    have hlt := kdim_lt_of_lt K A hLL'
    have hle := kdim_sub_le K A L'
    have hmin := Nat.find_min' hTne ⟨L', le_trans hNL hLL'.le, hRL', rfl⟩
    omega
  have hess : ∀ U : Submodule A (E ⧸ L), U ≠ ⊥ → LinearMap.range ι' ⊓ U ≠ ⊥ := fun U hU hU0 => by
    let L' := U.comap L.mkQ
    have hLL' : L < L' := by
      refine lt_of_le_of_ne (fun x hx => by
        change L.mkQ x ∈ U
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr hx]; exact U.zero_mem)
        fun heq => hU ?_
      rw [eq_bot_iff]; intro y hy
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective L y
      have : x ∈ L' := hy; rw [← heq] at this
      exact (Submodule.Quotient.mk_eq_zero L).mpr this
    have hRL' : LinearMap.range ι ⊓ L' = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨⟨x, rfl⟩, hxL'⟩
      have hmem : ι' x ∈ LinearMap.range ι' ⊓ U := ⟨⟨x, rfl⟩, hxL'⟩
      rw [hU0] at hmem
      have hx0 : x = 0 := hι' (by rw [map_zero]; exact hmem)
      rw [hx0, map_zero]; exact Submodule.zero_mem ⊥
    have hlt := kdim_lt_of_lt K A hLL'
    have hle := kdim_sub_le K A L'
    have hmin := Nat.find_min' hTne ⟨L', le_trans hNL hLL'.le, hRL', rfl⟩
    omega
  let Vset : Set ℕ := {d | ∃ V : Submodule A E, LinearMap.range g ≤ V ∧
    (∀ U : Submodule A E, U ≤ V → U ≠ ⊥ → LinearMap.range g ⊓ U ≠ ⊥) ∧
    kdim K A E - kdim K A V = d}
  have hVne : Vset.Nonempty := ⟨_, LinearMap.range g, le_rfl,
    fun U hU hU0 => by rwa [inf_eq_right.mpr hU], rfl⟩
  obtain ⟨V, hgV, hVess, hdV⟩ := Nat.find_spec hVne
  let Wset : Set ℕ := {d | ∃ W : Submodule A E, V ⊓ W = ⊥ ∧ kdim K A E - kdim K A W = d}
  have hWne : Wset.Nonempty := ⟨_, ⊥, inf_bot_eq V, rfl⟩
  obtain ⟨W, hVW, hdW⟩ := Nat.find_spec hWne
  let jV : V →ₗ[A] E ⧸ W := W.mkQ.comp V.subtype
  have hjV : Function.Injective jV := fun a b hab => by
    have hw : (a - b : V).1 ∈ W := (Submodule.Quotient.mk_eq_zero W).mp (by
      rw [← Submodule.mkQ_apply]; change jV (a - b) = 0; rw [map_sub]; exact sub_eq_zero.mpr hab)
    have : (a - b : V).1 ∈ V ⊓ W := ⟨(a - b).2, hw⟩
    rw [hVW] at this; exact sub_eq_zero.mp (Subtype.ext this)
  obtain ⟨ψ, hψ⟩ := iE.out jV hjV V.subtype
  have hψess : ∀ U : Submodule A E, U ≤ LinearMap.range ψ → U ≠ ⊥ → LinearMap.range g ⊓ U ≠ ⊥ :=
    fun U hU hU0 => by
      let U₀ : Submodule A (E ⧸ W) := U.comap ψ
      have hU₀ : U₀ ≠ ⊥ := fun hb => hU0 (by
        rw [eq_bot_iff]; intro x hx; rcases hU hx with ⟨y, rfl⟩
        have hy0 : y ∈ U₀ := hx; rw [hb] at hy0
        have : y = 0 := hy0; rw [this, map_zero]; exact Submodule.zero_mem ⊥)
      have hjVU : LinearMap.range jV ⊓ U₀ ≠ ⊥ := fun hb => by
        let W' := U₀.comap W.mkQ
        have hWW' : W < W' := by
          refine lt_of_le_of_ne (fun x hx => by
            change W.mkQ x ∈ U₀
            rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hx]; exact U₀.zero_mem)
            fun heq => hU₀ ?_
          rw [eq_bot_iff]; intro y hy; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective W y
          have : x ∈ W' := hy; rw [← heq] at this; exact (Submodule.Quotient.mk_eq_zero W).mpr this
        have hVW' : V ⊓ W' = ⊥ := by
          rw [eq_bot_iff]; intro x ⟨hxV, hxW'⟩
          have hm : jV ⟨x, hxV⟩ ∈ LinearMap.range jV ⊓ U₀ := ⟨⟨⟨x, hxV⟩, rfl⟩, hxW'⟩
          rw [hb] at hm
          have hx0 : x = 0 := congr_arg Subtype.val (hjV (show jV ⟨x, hxV⟩ = jV 0 by
            rw [map_zero]; exact hm))
          rw [hx0]; exact Submodule.zero_mem ⊥
        have hlt := kdim_lt_of_lt K A hWW'
        have hle := kdim_sub_le K A W'
        have hmin := Nat.find_min' hWne ⟨W', hVW', rfl⟩
        omega
      let U₁ : Submodule A E := V ⊓ U
      have hU₁ : U₁ ≠ ⊥ := fun hb => hjVU (by
        rw [eq_bot_iff]; rintro _ ⟨⟨v, rfl⟩, hvU⟩
        have hψv : ψ (jV v) = v.1 := hψ v
        have hv1 : v.1 ∈ U₁ := ⟨v.2, hψv ▸ hvU⟩
        rw [hb] at hv1
        have : v = 0 := Subtype.ext hv1
        rw [this, map_zero]; exact Submodule.zero_mem ⊥)
      have h1 := hVess U₁ inf_le_left hU₁
      intro h2; apply h1
      rw [eq_bot_iff]; intro x ⟨hxg, _, hxU⟩
      have : x ∈ LinearMap.range g ⊓ U := ⟨hxg, hxU⟩
      rwa [h2] at this
  have hVle : V ≤ LinearMap.range ψ := fun x hx => ⟨jV ⟨x, hx⟩, hψ ⟨x, hx⟩⟩
  have hVeq : V = LinearMap.range ψ := by
    by_contra hne
    have hlt := kdim_lt_of_lt K A (lt_of_le_of_ne hVle hne)
    have hle := kdim_sub_le K A (LinearMap.range ψ)
    have hmin := Nat.find_min' hVne ⟨LinearMap.range ψ, le_trans hgV hVle, hψess, rfl⟩
    omega
  let rV : E →ₗ[A] V :=
    { toFun := fun x => ⟨ψ (W.mkQ x), hVeq.symm ▸ ⟨W.mkQ x, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (by simp)
      map_smul' := fun c x => Subtype.ext (by simp) }
  have hVinj : Module.Injective A V :=
    injective_of_retract A (i := V.subtype) (r := rV) (LinearMap.ext fun v => Subtype.ext (hψ v))
  have _ : Module.Finite A V := finite_sub K A E V
  have hVN : LinearMap.range g ⊓ N ≠ ⊥ := by
    by_cases hVtop : V = ⊤
    · exact hVess N (hVtop ▸ le_top) hN
    · have hkl : kdim K A V < kdim K A E := by
        have := kdim_lt_of_lt K A (lt_top_iff_ne_top.mpr hVtop)
        rwa [kdim_congr K A Submodule.topEquiv] at this
      let ιV : M →ₗ[A] V :=
        { toFun := fun x => ⟨ι x, hgV ⟨ι' x, hg x⟩⟩
          map_add' := fun x y => Subtype.ext (ι.map_add x y)
          map_smul' := fun c x => Subtype.ext (ι.map_smul c x) }
      have hιV : Function.Injective ιV := fun x y hxy => hι (congr_arg Subtype.val hxy)
      have hmin := Nat.find_min' hne ⟨V, inferInstance, inferInstance, inferInstance, hVinj,
        ιV, hιV, rfl⟩
      omega
  let U : Submodule A (E ⧸ L) := N.comap g
  have hUne : U ≠ ⊥ := fun hb => hVN (by
    rw [eq_bot_iff]; rintro _ ⟨⟨y, rfl⟩, hyN⟩
    have hy0 : y ∈ U := hyN; rw [hb] at hy0
    have : y = 0 := hy0; rw [this, map_zero]; exact Submodule.zero_mem ⊥)
  refine hess U hUne ?_
  rw [eq_bot_iff]; rintro _ ⟨⟨x, rfl⟩, hxU⟩
  have hgx : g (ι' x) = ι x := hg x
  have hm : ι x ∈ LinearMap.range ι ⊓ N := ⟨⟨x, rfl⟩, hgx ▸ hxU⟩
  rw [hdisj] at hm
  have hx0 : x = 0 := hι (by rw [map_zero]; exact hm)
  rw [hx0, map_zero]; exact Submodule.zero_mem ⊥

omit [Module.Injective A A] in
/-- Chosen minimal projective cover carrier of a finitely generated left `A`-module `M`. -/
noncomputable def projCov (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] : Type u :=
  Classical.choose (exists_projCover K A M)

omit [Module.Injective A A] in
noncomputable instance projCovACG (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    AddCommGroup (projCov K A M) :=
  Classical.choose (Classical.choose_spec (exists_projCover K A M))

omit [Module.Injective A A] in
noncomputable instance projCovMod (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    Module A (projCov K A M) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_projCover K A M)))

omit [Module.Injective A A] in
lemma projCovFin (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    Module.Finite A (projCov K A M) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_projCover K A M))))

omit [Module.Injective A A] in
lemma projCovProj (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    Module.Projective A (projCov K A M) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_projCover K A M)))))

omit [Module.Injective A A] in
/-- Chosen minimal projective cover map `projCov K A M →ₗ[A] M`. -/
noncomputable def projCovMap (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    projCov K A M →ₗ[A] M :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (exists_projCover K A M))))))

omit [Module.Injective A A] in
lemma projCovMap_surj (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    Function.Surjective (projCovMap K A M) :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (exists_projCover K A M))))))).1

omit [Module.Injective A A] in
lemma projCovMap_ker_le (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    LinearMap.ker (projCovMap K A M) ≤ jacSub A (projCov K A M) :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (exists_projCover K A M))))))).2

omit [Module.Injective A A] in
/-- The Heller syzygy `Ω(M) = ker(projCovMap K A M)`. -/
abbrev omega (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] : Type u :=
  LinearMap.ker (projCovMap K A M)

omit [Module.Injective A A] in
noncomputable instance omegaACG (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    AddCommGroup (omega K A M) :=
  inferInstanceAs (AddCommGroup (LinearMap.ker (projCovMap K A M)))

omit [Module.Injective A A] in
noncomputable instance omegaMod (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    Module A (omega K A M) :=
  inferInstanceAs (Module A (LinearMap.ker (projCovMap K A M)))

omit [Module.Injective A A] in
lemma omegaFin (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    Module.Finite A (omega K A M) := by
  have _ := projCovFin K A M
  exact finite_sub K A (projCov K A M) (LinearMap.ker (projCovMap K A M))

omit [Module.Injective A A] in
/-- Canonical inclusion `omega K A M →ₗ[A] projCov K A M`. -/
noncomputable def omegaSub (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    omega K A M →ₗ[A] projCov K A M :=
  (LinearMap.ker (projCovMap K A M)).subtype

omit [Module.Injective A A] in
lemma omega_congr {M N : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]
    [AddCommGroup N] [Module A N] [Module.Finite A N] (e : M ≃ₗ[A] N) :
    Nonempty (omega K A M ≃ₗ[A] omega K A N) := by
  have _ := projCovFin K A M; have _ := projCovProj K A M
  have _ := projCovFin K A N; have _ := projCovProj K A N
  have hsurj : Function.Surjective (e.toLinearMap.comp (projCovMap K A M)) :=
    e.surjective.comp (projCovMap_surj K A M)
  have hker : LinearMap.ker (e.toLinearMap.comp (projCovMap K A M)) ≤ jacSub A (projCov K A M) :=
    fun x hx => projCovMap_ker_le K A M (e.injective (by rw [map_zero]; exact hx))
  obtain ⟨eP, heP⟩ := projCover_unique K A hsurj hker (projCovMap_surj K A N)
    (projCovMap_ker_le K A N)
  refine ⟨{ toFun := fun x => ⟨eP x.1, by
              change (projCovMap K A N).comp eP.toLinearMap x.1 = 0
              rw [heP]
              change e (projCovMap K A M x.1) = 0; rw [x.2, map_zero]⟩
            invFun := fun y => ⟨eP.symm y.1, by
              apply e.injective; rw [map_zero]
              have := LinearMap.congr_fun heP (eP.symm y.1)
              change (e.toLinearMap.comp (projCovMap K A M)) (eP.symm y.1) = 0
              rw [← this]; change projCovMap K A N (eP (eP.symm y.1)) = 0
              rw [eP.apply_symm_apply]; exact y.2⟩
            map_add' := fun x y => Subtype.ext (eP.map_add x.1 y.1)
            map_smul' := fun c x => Subtype.ext (eP.map_smul c x.1)
            left_inv := fun x => Subtype.ext (eP.symm_apply_apply x.1)
            right_inv := fun y => Subtype.ext (eP.apply_symm_apply y.1) }⟩

lemma omega_not_proj {M : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hnp : ¬ Module.Projective A M) : ¬ Module.Projective A (omega K A M) := fun hp => by
  have _ := projCovFin K A M; have _ := projCovProj K A M
  have _ := omegaFin K A M
  have hinj : Module.Injective A (omega K A M) := injective_of_fg_proj K A (omega K A M)
  obtain ⟨r, hr⟩ := hinj.out (omegaSub K A M) Subtype.val_injective LinearMap.id
  have htop : LinearMap.ker r = ⊤ := by
    refine eq_top_of_sup_jacSub K A ?_
    rw [eq_top_iff]; intro x _
    have hk : x - (x - (omegaSub K A M) (r x)) ∈ jacSub A (projCov K A M) := by
      have : x - (x - (omegaSub K A M) (r x)) = (omegaSub K A M) (r x) := by abel
      rw [this]; exact projCovMap_ker_le K A M (r x).2
    have hkr : x - (omegaSub K A M) (r x) ∈ LinearMap.ker r := by
      have hrr : r ((omegaSub K A M) (r x)) = r x := hr (r x)
      change r (x - (omegaSub K A M) (r x)) = 0
      rw [map_sub, hrr, sub_self]
    exact Submodule.mem_sup.mpr ⟨x - (omegaSub K A M) (r x), hkr,
      (omegaSub K A M) (r x), projCovMap_ker_le K A M (r x).2, sub_add_cancel _ _⟩
  have hker0 : LinearMap.ker (projCovMap K A M) = ⊥ := by
    rw [eq_bot_iff]; intro x hx
    have hr0 : r x = 0 := by change x ∈ LinearMap.ker r; rw [htop]; exact Submodule.mem_top
    have : r ((omegaSub K A M) ⟨x, hx⟩) = ⟨x, hx⟩ := hr ⟨x, hx⟩
    exact congr_arg Subtype.val (this.symm.trans hr0)
  have e : projCov K A M ≃ₗ[A] M :=
    LinearEquiv.ofBijective (projCovMap K A M)
      ⟨LinearMap.ker_eq_bot.mp hker0, projCovMap_surj K A M⟩
  exact hnp (Module.Projective.of_equiv e)

/-- For an indecomposable non-projective module `M`, `Ω(M)` is essential in `projCov K A M`. -/
lemma omega_essential {M : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hM : IsIndecomposable A M) (hnp : ¬ Module.Projective A M)
    (N : Submodule A (projCov K A M)) (hN : N ≠ ⊥) :
    LinearMap.ker (projCovMap K A M) ⊓ N ≠ ⊥ := fun hdisj => by
  have _ := projCovFin K A M; have _ := projCovProj K A M
  have _ := omegaFin K A M
  have _ : Module.Injective A (projCov K A M) := injective_of_fg_proj K A _
  obtain ⟨E, gE, mE, fE, iE, j, hj, hess⟩ := exists_injHull K A (omega K A M)
  obtain ⟨g, hg⟩ := (inferInstance : Module.Injective A (projCov K A M)).out j hj (omegaSub K A M)
  have hginj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot]; by_contra hkne
    refine hess (LinearMap.ker g) hkne ?_
    rw [eq_bot_iff]; rintro _ ⟨⟨x, rfl⟩, hxg⟩
    have h1 : g (j x) = x.1 := hg x
    have hx0 : x = 0 := Subtype.ext (h1.symm.trans (show g (j x) = 0 from hxg))
    rw [hx0, map_zero]; exact Submodule.zero_mem ⊥
  obtain ⟨r, hr⟩ := iE.out g hginj LinearMap.id
  let U := LinearMap.range g
  let V := LinearMap.ker r
  have hUV : IsCompl U V := by
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · rw [eq_bot_iff]; rintro _ ⟨⟨y, rfl⟩, hy⟩
      have : y = 0 := (show r (g y) = y from hr y).symm.trans hy
      rw [this, map_zero]; exact Submodule.zero_mem ⊥
    · rw [eq_top_iff]; intro x _
      have hrr : r (g (r x)) = r x := hr (r x)
      exact Submodule.mem_sup.mpr ⟨g (r x), ⟨r x, rfl⟩, x - g (r x), by
        change r (x - g (r x)) = 0; rw [map_sub, hrr, sub_self], add_sub_cancel _ _⟩
  have hKU : LinearMap.ker (projCovMap K A M) ≤ U := fun x hx => ⟨j ⟨x, hx⟩, hg ⟨x, hx⟩⟩
  let π := projCovMap K A M
  have hmap_compl : IsCompl (U.map π) (V.map π) := by
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · rw [eq_bot_iff]; intro m ⟨⟨u, hu, hum⟩, ⟨v, hv, hvm⟩⟩
      have hk : u - v ∈ LinearMap.ker π := by
        change π (u - v) = 0; rw [map_sub, hum, hvm, sub_self]
      have hvU : v ∈ U := by
        have : v = u - (u - v) := by abel
        rw [this]; exact sub_mem hu (hKU hk)
      have hv0 : v ∈ U ⊓ V := ⟨hvU, hv⟩
      rw [hUV.disjoint.eq_bot] at hv0
      have hvz : v = 0 := hv0
      rw [← hvm, hvz, map_zero]; exact Submodule.zero_mem ⊥
    · rw [eq_top_iff]; intro m _
      obtain ⟨x, rfl⟩ := projCovMap_surj K A M m
      have hx : x ∈ U ⊔ V := hUV.codisjoint.eq_top ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
      rw [map_add]
      exact Submodule.mem_sup.mpr ⟨π u, ⟨u, hu, rfl⟩, π v, ⟨v, hv, rfl⟩, rfl⟩
  rcases hM.2 _ _ hmap_compl with hUb | hVb
  · have hUK : U ≤ LinearMap.ker π := fun u hu => by
      have : π u ∈ U.map π := ⟨u, hu, rfl⟩
      rwa [hUb] at this
    have heq : LinearMap.ker π = U := le_antisymm hKU hUK
    have eK : E ≃ₗ[A] omega K A M :=
      (LinearEquiv.ofInjective g hginj).trans (LinearEquiv.ofEq U (LinearMap.ker π) heq.symm)
    have hKproj : Module.Projective A (omega K A M) :=
      projective_of_fg_inj K A (omega K A M) (hI := injective_of_equiv A eK iE)
    exact omega_not_proj K A hnp hKproj
  · have hVK : V ≤ LinearMap.ker π := fun v hv => by
      have : π v ∈ V.map π := ⟨v, hv, rfl⟩
      rwa [hVb] at this
    have hV0 : V = ⊥ := by
      rw [eq_bot_iff]; intro v hv
      have : v ∈ U ⊓ V := ⟨hKU (hVK hv), hv⟩
      rwa [hUV.disjoint.eq_bot] at this
    have hUtop : U = ⊤ := by simpa [hV0] using hUV.codisjoint.eq_top
    let N₀ : Submodule A E := N.comap g
    have hN₀ : N₀ ≠ ⊥ := fun hb => hN (by
      rw [eq_bot_iff]; intro x hx
      have hxU : x ∈ U := hUtop ▸ Submodule.mem_top
      rcases hxU with ⟨y, rfl⟩
      have hy0 : y ∈ N₀ := hx; rw [hb] at hy0
      have : y = 0 := hy0; rw [this, map_zero]; exact Submodule.zero_mem ⊥)
    refine hess N₀ hN₀ ?_
    rw [eq_bot_iff]; rintro _ ⟨⟨x, rfl⟩, hxN⟩
    have hgx : g (j x) = x.1 := hg x
    have hm : x.1 ∈ LinearMap.ker π ⊓ N := ⟨x.2, hgx ▸ hxN⟩
    rw [hdisj] at hm
    have hx0 : x = 0 := Subtype.ext hm
    rw [hx0, map_zero]; exact Submodule.zero_mem ⊥

/-- For an indecomposable non-projective module `M`, `Ω(M)` is indecomposable. -/
lemma omega_indecomp {M : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hM : IsIndecomposable A M) (hnp : ¬ Module.Projective A M) :
    IsIndecomposable A (omega K A M) := by
  have _ := projCovFin K A M; have _ := projCovProj K A M
  have _ := omegaFin K A M
  have _ : Module.Injective A (projCov K A M) := injective_of_fg_proj K A _
  have hnt : Nontrivial (omega K A M) := by
    by_contra hsub
    have hs : Subsingleton (omega K A M) := not_nontrivial_iff_subsingleton.mp hsub
    have hker0 : LinearMap.ker (projCovMap K A M) = ⊥ := by
      rw [eq_bot_iff]; intro x hx
      exact congr_arg Subtype.val (@Subsingleton.elim (omega K A M) hs ⟨x, hx⟩ 0)
    exact hnp (Module.Projective.of_equiv
      (LinearEquiv.ofBijective (projCovMap K A M)
        ⟨LinearMap.ker_eq_bot.mp hker0, projCovMap_surj K A M⟩))
  refine ⟨hnt, fun S₁ S₂ hS => ?_⟩
  by_contra! hboth
  rcases hboth with ⟨hS₁, hS₂⟩
  have _ : Module.Finite A S₁ := finite_sub K A (omega K A M) S₁
  have _ : Module.Finite A S₂ := finite_sub K A (omega K A M) S₂
  obtain ⟨E₁, _, _, fE₁, iE₁, j₁, hj₁, hess₁⟩ := exists_injHull K A S₁
  obtain ⟨E₂, _, _, fE₂, iE₂, j₂, hj₂, hess₂⟩ := exists_injHull K A S₂
  let eS : (S₁ × S₂) ≃ₗ[A] omega K A M := Submodule.prodEquivOfIsCompl S₁ S₂ hS
  let jP : (S₁ × S₂) →ₗ[A] (E₁ × E₂) := j₁.prodMap j₂
  have hjP : Function.Injective jP := fun a b h =>
    Prod.ext (hj₁ (congr_arg Prod.fst h)) (hj₂ (congr_arg Prod.snd h))
  obtain ⟨g, hg⟩ := (inferInstance : Module.Injective A (projCov K A M)).out jP hjP
    ((omegaSub K A M).comp eS.toLinearMap)
  have hginj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot]; by_contra hkne
    obtain ⟨⟨y₁, y₂⟩, hyk, hyne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkne
    by_cases hy₁ : y₁ = 0
    · subst hy₁
      have hy₂ : y₂ ≠ 0 := fun h => hyne (Prod.ext rfl h)
      let N₂ : Submodule A E₂ := (LinearMap.ker g).comap (LinearMap.inr A E₁ E₂)
      have hN₂ : N₂ ≠ ⊥ := fun hb => hy₂ (by
        have : y₂ ∈ N₂ := hyk; rwa [hb] at this)
      refine hess₂ N₂ hN₂ ?_
      rw [eq_bot_iff]; rintro _ ⟨⟨s₂, rfl⟩, hs₂⟩
      have h1 : g (0, j₂ s₂) = (eS (0, s₂)).1 := by
        have h0 := hg (0, s₂); change g (j₁ 0, j₂ s₂) = (eS (0, s₂)).1 at h0
        rwa [map_zero] at h0
      have h2 : g (0, j₂ s₂) = 0 := hs₂
      have h3 : (eS (0, s₂)).1 = (eS 0).1 := by rw [map_zero]; exact h1.symm.trans h2
      have hs0 : s₂ = 0 := congr_arg Prod.snd (eS.injective (Subtype.ext h3))
      rw [hs0, map_zero]; exact Submodule.zero_mem ⊥
    · let P₁ : Submodule A E₁ := (LinearMap.ker g).map (LinearMap.fst A E₁ E₂)
      have hP₁ : P₁ ≠ ⊥ := fun hb => hy₁ (by
        have : y₁ ∈ P₁ := ⟨(y₁, y₂), hyk, rfl⟩; rwa [hb] at this)
      have hne₁ := hess₁ P₁ hP₁
      obtain ⟨_, ⟨⟨s₁, rfl⟩, ⟨z₁, z₂⟩, hzk, hz₁⟩, hsne⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot hne₁
      change z₁ = j₁ s₁ at hz₁; subst hz₁
      by_cases hz₂ : z₂ = 0
      · subst hz₂
        have h1 : g (j₁ s₁, 0) = (eS (s₁, 0)).1 := by
          have h0 := hg (s₁, 0); change g (j₁ s₁, j₂ 0) = (eS (s₁, 0)).1 at h0
          rwa [map_zero] at h0
        have h2 : g (j₁ s₁, 0) = 0 := hzk
        have h3 : (eS (s₁, 0)).1 = (eS 0).1 := by rw [map_zero]; exact h1.symm.trans h2
        have hs0 : s₁ = 0 := congr_arg Prod.fst (eS.injective (Subtype.ext h3))
        exact hsne (by rw [hs0, map_zero])
      · let N₂' : Submodule A E₂ :=
          { carrier := {w | ∃ s₁' : S₁, g (j₁ s₁', w) = 0}
            zero_mem' := ⟨0, by rw [map_zero]; exact map_zero g⟩
            add_mem' := fun {w₁ w₂} ⟨a₁, ha₁⟩ ⟨b₁, hb₁⟩ => ⟨a₁ + b₁, by
              have hsp : (j₁ (a₁ + b₁), w₁ + w₂) = (j₁ a₁, w₁) + (j₁ b₁, w₂) :=
                Prod.ext (j₁.map_add a₁ b₁) rfl
              rw [hsp, map_add, ha₁, hb₁, add_zero]⟩
            smul_mem' := fun c w ⟨a₁, ha₁⟩ => ⟨c • a₁, by
              have hsp : (j₁ (c • a₁), c • w) = c • (j₁ a₁, w) :=
                Prod.ext (j₁.map_smul c a₁) rfl
              rw [hsp, map_smul, ha₁, smul_zero]⟩ }
        have hN₂' : N₂' ≠ ⊥ := fun hb => hz₂ (by
          have : z₂ ∈ N₂' := ⟨s₁, hzk⟩; rwa [hb] at this)
        obtain ⟨_, ⟨⟨t₂, rfl⟩, t₁, ht⟩, htne⟩ :=
          Submodule.exists_mem_ne_zero_of_ne_bot (hess₂ N₂' hN₂')
        have h1 : g (j₁ t₁, j₂ t₂) = (eS (t₁, t₂)).1 := hg (t₁, t₂)
        have h3 : (eS (t₁, t₂)).1 = (eS 0).1 := by rw [map_zero]; exact h1.symm.trans ht
        have ht0 : t₂ = 0 := congr_arg Prod.snd (eS.injective (Subtype.ext h3))
        exact htne (by rw [ht0, map_zero])
  have hE₁₂inj : Module.Injective A (E₁ × E₂) := injective_prod A
  obtain ⟨r, hr⟩ := hE₁₂inj.out g hginj LinearMap.id
  have hrker : LinearMap.ker r = ⊥ := by
    by_contra hne
    refine omega_essential K A hM hnp (LinearMap.ker r) hne ?_
    rw [eq_bot_iff]; intro x ⟨hxK, hxr⟩
    let q := eS.symm ⟨x, hxK⟩
    have hxU : x = g (jP q) := by
      have h0 : g (jP q) = (eS q).1 := hg q
      rw [eS.apply_symm_apply] at h0; exact h0.symm
    have h0 : jP q = 0 := by
      have h1 : r (g (jP q)) = jP q := hr (jP q)
      rw [← h1, ← hxU]; exact hxr
    rw [hxU, h0, map_zero]; exact Submodule.zero_mem ⊥
  let g₁ : Submodule A (projCov K A M) := LinearMap.range (g.comp (LinearMap.inl A E₁ E₂))
  let g₂ : Submodule A (projCov K A M) := LinearMap.range (g.comp (LinearMap.inr A E₁ E₂))
  let π := projCovMap K A M
  have hcompl : IsCompl (g₁.map π) (g₂.map π) := by
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · rw [eq_bot_iff]; intro m ⟨⟨_, ⟨u₁, rfl⟩, hu₁⟩, ⟨_, ⟨u₂, rfl⟩, hu₂⟩⟩
      have hk : g (u₁, -u₂) ∈ LinearMap.ker π := by
        change π (g (u₁, -u₂)) = 0
        have : (u₁, -u₂) = (u₁, (0 : E₂)) - ((0 : E₁), u₂) := by ext <;> simp
        rw [this, map_sub, map_sub]; exact sub_eq_zero.mpr (hu₁.trans hu₂.symm)
      let p := eS.symm ⟨g (u₁, -u₂), hk⟩
      have hp : g (j₁ p.1, j₂ p.2) = g (u₁, -u₂) := by
        have h0 : g (j₁ p.1, j₂ p.2) = (eS p).1 := hg p
        rwa [eS.apply_symm_apply] at h0
      have hu₁eq : u₁ = j₁ p.1 := (congr_arg Prod.fst (hginj hp)).symm
      have h1 : g (u₁, 0) = (eS (p.1, 0)).1 := by
        rw [hu₁eq]; have h0 := hg (p.1, 0)
        change g (j₁ p.1, j₂ 0) = (eS (p.1, 0)).1 at h0; rwa [map_zero] at h0
      rw [← hu₁]; change π (g (u₁, 0)) = 0; rw [h1]; exact (eS (p.1, 0)).2
    · rw [eq_top_iff]; intro m _
      obtain ⟨x, rfl⟩ := projCovMap_surj K A M m
      have hx : x = g (r x) := by
        have hrr : r (g (r x)) = r x := hr (r x)
        have hmem : x - g (r x) ∈ LinearMap.ker r := by
          change r (x - g (r x)) = 0; rw [map_sub, hrr, sub_self]
        rw [hrker] at hmem; exact sub_eq_zero.mp hmem
      have hsp : g (r x) = g ((r x).1, 0) + g (0, (r x).2) := by rw [← map_add]; simp
      rw [hx, hsp, map_add]
      exact Submodule.mem_sup.mpr ⟨_, ⟨_, ⟨(r x).1, rfl⟩, rfl⟩, _, ⟨_, ⟨(r x).2, rfl⟩, rfl⟩, rfl⟩
  rcases hM.2 _ _ hcompl with hb₁ | hb₂
  · have hj₁surj : Function.Surjective j₁ := fun u₁ => by
      have h0 : π (g (u₁, 0)) = 0 := by
        have : π (g (u₁, 0)) ∈ g₁.map π := ⟨g (u₁, 0), ⟨u₁, rfl⟩, rfl⟩
        rwa [hb₁] at this
      let p := eS.symm ⟨g (u₁, 0), h0⟩
      have hp : g (j₁ p.1, j₂ p.2) = g (u₁, 0) := by
        have h0' : g (j₁ p.1, j₂ p.2) = (eS p).1 := hg p
        rwa [eS.apply_symm_apply] at h0'
      exact ⟨p.1, congr_arg Prod.fst (hginj hp)⟩
    have hS₁inj : Module.Injective A S₁ :=
      injective_of_equiv A (LinearEquiv.ofBijective j₁ ⟨hj₁, hj₁surj⟩).symm iE₁
    let ι₁ : S₁ →ₗ[A] projCov K A M := (omegaSub K A M).comp S₁.subtype
    obtain ⟨q₁, hq₁⟩ :=
      hS₁inj.out ι₁ (Subtype.val_injective.comp Subtype.val_injective) LinearMap.id
    have hqtop : LinearMap.ker q₁ = ⊤ := by
      refine eq_top_of_sup_jacSub K A ?_
      rw [eq_top_iff]; intro x _
      have hqq : q₁ (ι₁ (q₁ x)) = q₁ x := hq₁ (q₁ x)
      exact Submodule.mem_sup.mpr ⟨x - ι₁ (q₁ x), by
        change q₁ (x - ι₁ (q₁ x)) = 0; rw [map_sub, hqq, sub_self],
        ι₁ (q₁ x), projCovMap_ker_le K A M (q₁ x).1.2, sub_add_cancel _ _⟩
    apply hS₁; rw [eq_bot_iff]; intro y hy
    have h1 : q₁ (ι₁ ⟨y, hy⟩) = ⟨y, hy⟩ := hq₁ ⟨y, hy⟩
    have h2 : q₁ (ι₁ ⟨y, hy⟩) = 0 := by
      change ι₁ ⟨y, hy⟩ ∈ LinearMap.ker q₁; rw [hqtop]; exact Submodule.mem_top
    exact congr_arg Subtype.val (h1.symm.trans h2)
  · have hj₂surj : Function.Surjective j₂ := fun u₂ => by
      have h0 : π (g (0, u₂)) = 0 := by
        have : π (g (0, u₂)) ∈ g₂.map π := ⟨g (0, u₂), ⟨u₂, rfl⟩, rfl⟩
        rwa [hb₂] at this
      let p := eS.symm ⟨g (0, u₂), h0⟩
      have hp : g (j₁ p.1, j₂ p.2) = g (0, u₂) := by
        have h0' : g (j₁ p.1, j₂ p.2) = (eS p).1 := hg p
        rwa [eS.apply_symm_apply] at h0'
      exact ⟨p.2, congr_arg Prod.snd (hginj hp)⟩
    have hS₂inj : Module.Injective A S₂ :=
      injective_of_equiv A (LinearEquiv.ofBijective j₂ ⟨hj₂, hj₂surj⟩).symm iE₂
    let ι₂ : S₂ →ₗ[A] projCov K A M := (omegaSub K A M).comp S₂.subtype
    obtain ⟨q₂, hq₂⟩ :=
      hS₂inj.out ι₂ (Subtype.val_injective.comp Subtype.val_injective) LinearMap.id
    have hqtop : LinearMap.ker q₂ = ⊤ := by
      refine eq_top_of_sup_jacSub K A ?_
      rw [eq_top_iff]; intro x _
      have hqq : q₂ (ι₂ (q₂ x)) = q₂ x := hq₂ (q₂ x)
      exact Submodule.mem_sup.mpr ⟨x - ι₂ (q₂ x), by
        change q₂ (x - ι₂ (q₂ x)) = 0; rw [map_sub, hqq, sub_self],
        ι₂ (q₂ x), projCovMap_ker_le K A M (q₂ x).1.2, sub_add_cancel _ _⟩
    apply hS₂; rw [eq_bot_iff]; intro y hy
    have h1 : q₂ (ι₂ ⟨y, hy⟩) = ⟨y, hy⟩ := hq₂ ⟨y, hy⟩
    have h2 : q₂ (ι₂ ⟨y, hy⟩) = 0 := by
      change ι₂ ⟨y, hy⟩ ∈ LinearMap.ker q₂; rw [hqtop]; exact Submodule.mem_top
    exact congr_arg Subtype.val (h1.symm.trans h2)

/-- `Ω` is injective on isomorphism classes of indecomposable non-projective modules. -/
lemma equiv_of_omega_equiv {M N : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]
    [AddCommGroup N] [Module A N] [Module.Finite A N]
    (hM : IsIndecomposable A M) (hMnp : ¬ Module.Projective A M)
    (hN : IsIndecomposable A N) (hNnp : ¬ Module.Projective A N)
    (e : omega K A M ≃ₗ[A] omega K A N) : Nonempty (M ≃ₗ[A] N) := by
  have _ := projCovFin K A M; have _ := projCovProj K A M
  have _ := projCovFin K A N; have _ := projCovProj K A N
  have _ : Module.Injective A (projCov K A M) := injective_of_fg_proj K A _
  have _ : Module.Injective A (projCov K A N) := injective_of_fg_proj K A _
  obtain ⟨u, hu⟩ := (inferInstance : Module.Injective A (projCov K A N)).out
    (omegaSub K A M) Subtype.val_injective ((omegaSub K A N).comp e.toLinearMap)
  have huinj : Function.Injective u := by
    rw [← LinearMap.ker_eq_bot]; by_contra hkne
    refine omega_essential K A hM hMnp (LinearMap.ker u) hkne ?_
    rw [eq_bot_iff]; intro x ⟨hxK, hxu⟩
    have h1 : u x = (e ⟨x, hxK⟩).1 := hu ⟨x, hxK⟩
    have h3 : (e ⟨x, hxK⟩).1 = (e 0).1 := by rw [map_zero]; exact h1.symm.trans hxu
    have hx0 : (⟨x, hxK⟩ : omega K A M) = 0 := e.injective (Subtype.ext h3)
    exact congr_arg Subtype.val hx0
  obtain ⟨r, hr⟩ := (inferInstance : Module.Injective A (projCov K A M)).out u huinj LinearMap.id
  have hrker : LinearMap.ker r = ⊥ := by
    by_contra hkne
    refine omega_essential K A hN hNnp (LinearMap.ker r) hkne ?_
    rw [eq_bot_iff]; intro y ⟨hyK, hyr⟩
    let q := e.symm ⟨y, hyK⟩
    have hyu : y = u q.1 := by
      have h0 : u q.1 = (e q).1 := hu q
      rw [e.apply_symm_apply] at h0; exact h0.symm
    have h0 : q.1 = 0 := by
      have h1 : r (u q.1) = q.1 := hr q.1
      rw [← h1, ← hyu]; exact hyr
    rw [hyu, h0, map_zero]; exact Submodule.zero_mem ⊥
  have husurj : Function.Surjective u := fun y => by
    have hrr : r (u (r y)) = r y := hr (r y)
    have hmem : y - u (r y) ∈ LinearMap.ker r := by
      change r (y - u (r y)) = 0; rw [map_sub, hrr, sub_self]
    rw [hrker] at hmem
    exact ⟨r y, (sub_eq_zero.mp hmem).symm⟩
  let eP : projCov K A M ≃ₗ[A] projCov K A N := LinearEquiv.ofBijective u ⟨huinj, husurj⟩
  have hker_iff : ∀ x : projCov K A M,
      x ∈ LinearMap.ker (projCovMap K A M) ↔ eP x ∈ LinearMap.ker (projCovMap K A N) := fun x => by
    constructor
    · intro hx; have : eP x = (e ⟨x, hx⟩).1 := hu ⟨x, hx⟩
      rw [this]; exact (e ⟨x, hx⟩).2
    · intro hy
      let z := e.symm ⟨eP x, hy⟩
      have hz : eP z.1 = eP x := by
        have h0 : eP z.1 = (e z).1 := hu z
        rwa [e.apply_symm_apply] at h0
      rw [← eP.injective hz]; exact z.2
  let φ : M →ₗ[A] N :=
    { toFun := fun m =>
        projCovMap K A N (eP (Classical.choose (projCovMap_surj K A M m)))
      map_add' := fun m₁ m₂ => by
        have h1 := Classical.choose_spec (projCovMap_surj K A M m₁)
        have h2 := Classical.choose_spec (projCovMap_surj K A M m₂)
        have h3 := Classical.choose_spec (projCovMap_surj K A M (m₁ + m₂))
        have hk : Classical.choose (projCovMap_surj K A M (m₁ + m₂)) -
            (Classical.choose (projCovMap_surj K A M m₁) +
              Classical.choose (projCovMap_surj K A M m₂)) ∈
            LinearMap.ker (projCovMap K A M) := by
          change projCovMap K A M _ = 0; rw [map_sub, map_add, h1, h2, h3, sub_self]
        have hk' : projCovMap K A N (eP _) = 0 := (hker_iff _).mp hk
        rw [map_sub, map_sub, map_add, map_add] at hk'
        exact sub_eq_zero.mp hk'
      map_smul' := fun c m => by
        have h1 := Classical.choose_spec (projCovMap_surj K A M m)
        have h2 := Classical.choose_spec (projCovMap_surj K A M (c • m))
        have hk : Classical.choose (projCovMap_surj K A M (c • m)) -
            c • Classical.choose (projCovMap_surj K A M m) ∈
            LinearMap.ker (projCovMap K A M) := by
          change projCovMap K A M _ = 0; rw [map_sub, map_smul, h1, h2, sub_self]
        have hk' : projCovMap K A N (eP _) = 0 := (hker_iff _).mp hk
        rw [map_sub, map_sub, map_smul, map_smul] at hk'
        exact sub_eq_zero.mp hk' }
  have hφeq : ∀ x : projCov K A M, φ (projCovMap K A M x) = projCovMap K A N (eP x) := fun x => by
    have h1 := Classical.choose_spec (projCovMap_surj K A M (projCovMap K A M x))
    have hk : Classical.choose (projCovMap_surj K A M (projCovMap K A M x)) - x ∈
        LinearMap.ker (projCovMap K A M) := by
      change projCovMap K A M _ = 0; rw [map_sub, h1, sub_self]
    have hk' : projCovMap K A N (eP _) = 0 := (hker_iff _).mp hk
    rw [map_sub, map_sub] at hk'; exact sub_eq_zero.mp hk'
  refine ⟨LinearEquiv.ofBijective φ ⟨fun m₁ m₂ h => ?_, fun n => ?_⟩⟩
  · obtain ⟨x₁, rfl⟩ := projCovMap_surj K A M m₁
    obtain ⟨x₂, rfl⟩ := projCovMap_surj K A M m₂
    rw [hφeq, hφeq] at h
    have hk' : eP (x₁ - x₂) ∈ LinearMap.ker (projCovMap K A N) := by
      change projCovMap K A N (eP (x₁ - x₂)) = 0; rw [map_sub, map_sub]; exact sub_eq_zero.mpr h
    have hk : projCovMap K A M (x₁ - x₂) = 0 := (hker_iff _).mpr hk'
    rw [map_sub] at hk; exact sub_eq_zero.mp hk
  · obtain ⟨y, rfl⟩ := projCovMap_surj K A N n
    exact ⟨projCovMap K A M (eP.symm y), by rw [hφeq, eP.apply_symm_apply]⟩

/-- Packaged finitely generated module for clean iteration of the Heller syzygy `Ω`. -/
structure FGMod where
  carrier : Type u
  [acg : AddCommGroup carrier]
  [mod : Module A carrier]
  [fin : Module.Finite A carrier]

instance instFGModACG (X : FGMod A) : AddCommGroup X.carrier := X.acg
instance instFGModMod (X : FGMod A) : Module A X.carrier := X.mod
instance instFGModFin (X : FGMod A) : Module.Finite A X.carrier := X.fin

omit [Module.Injective A A] in
/-- One-step Heller syzygy on `FGMod`. -/
noncomputable def omegaFG (X : FGMod A) : FGMod A :=
  { carrier := omega K A X.carrier
    acg := omegaACG K A X.carrier
    mod := omegaMod K A X.carrier
    fin := omegaFin K A X.carrier }

omit [Module.Injective A A] in
/-- Iterated Heller syzygy `Ω^d(M)` as an `FGMod`, defined so `Ω^(d+1)(M) = Ω(Ω^d(M))` is
definitional. -/
noncomputable def omegaIter : (d : ℕ) → (M : Type u) → [AddCommGroup M] → [Module A M] →
    [Module.Finite A M] → FGMod A
  | 0, M, _, _, _ => ⟨M⟩
  | d + 1, M, _, _, _ => omegaFG K A (omegaIter d M)

lemma omegaIter_indecomp_nonproj (d : ℕ) {M : Type u} [AddCommGroup M] [Module A M]
    [Module.Finite A M] (hM : IsIndecomposable A M) (hnp : ¬ Module.Projective A M) :
    IsIndecomposable A (omegaIter K A d M).carrier ∧
      ¬ Module.Projective A (omegaIter K A d M).carrier := by
  induction d with
  | zero => exact ⟨hM, hnp⟩
  | succ d ih => exact ⟨omega_indecomp K A ih.1 ih.2, omega_not_proj K A ih.2⟩

omit [Module.Injective A A] in
lemma omegaIter_congr (d : ℕ) {M N : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]
    [AddCommGroup N] [Module A N] [Module.Finite A N] (e : M ≃ₗ[A] N) :
    Nonempty ((omegaIter K A d M).carrier ≃ₗ[A] (omegaIter K A d N).carrier) := by
  induction d with
  | zero => exact ⟨e⟩
  | succ d ih =>
    obtain ⟨ed⟩ := ih
    exact omega_congr K A ed

omit [Module.Injective A A] in
lemma omegaIter_add (d₁ d₂ : ℕ) (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    Nonempty ((omegaIter K A (d₁ + d₂) M).carrier ≃ₗ[A]
      (omegaIter K A d₁ (omegaIter K A d₂ M).carrier).carrier) := by
  induction d₁ with
  | zero => rw [zero_add]; exact ⟨LinearEquiv.refl A _⟩
  | succ d₁ ih =>
    obtain ⟨ed⟩ := ih
    rw [Nat.succ_add]
    exact omega_congr K A ed

lemma equiv_of_omegaIter_equiv (d : ℕ) {M N : Type u} [AddCommGroup M] [Module A M]
    [Module.Finite A M] [AddCommGroup N] [Module A N] [Module.Finite A N]
    (hM : IsIndecomposable A M) (hMnp : ¬ Module.Projective A M)
    (hN : IsIndecomposable A N) (hNnp : ¬ Module.Projective A N)
    (e : (omegaIter K A d M).carrier ≃ₗ[A] (omegaIter K A d N).carrier) :
    Nonempty (M ≃ₗ[A] N) := by
  induction d with
  | zero => exact ⟨e⟩
  | succ d ih =>
    have hMd := omegaIter_indecomp_nonproj K A d hM hMnp
    have hNd := omegaIter_indecomp_nonproj K A d hN hNnp
    obtain ⟨ed⟩ := equiv_of_omega_equiv K A hMd.1 hMd.2 hNd.1 hNd.2 e
    exact ih ed

omit [Module.Injective A A] in
/-- For an exact sequence `0 → K₁ → P₀ → K₀ → 0` with `P₀` f.g. projective and `K₀ ≃ X × Q₀` (`Q₀`
f.g. projective), we have `K₁ ≃ Ω(X) × Q₁` for some f.g. projective `Q₁`. -/
lemma syzygy_step_split {K₁ P₀ K₀ X Q₀ : Type u}
    [AddCommGroup K₁] [Module A K₁] [Module.Finite A K₁]
    [AddCommGroup P₀] [Module A P₀] [Module.Finite A P₀] [Module.Projective A P₀]
    [AddCommGroup K₀] [Module A K₀] [Module.Finite A K₀]
    [AddCommGroup X] [Module A X] [Module.Finite A X]
    [AddCommGroup Q₀] [Module A Q₀] [Module.Finite A Q₀] [Module.Projective A Q₀]
    {ι : K₁ →ₗ[A] P₀} {π : P₀ →ₗ[A] K₀}
    (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (hex : LinearMap.ker π = LinearMap.range ι)
    (e₀ : K₀ ≃ₗ[A] (X × Q₀)) :
    ∃ (Q₁ : Type u) (_ : AddCommGroup Q₁) (_ : Module A Q₁) (_ : Module.Finite A Q₁)
      (_ : Module.Projective A Q₁), Nonempty (K₁ ≃ₗ[A] (omega K A X × Q₁)) := by
  have _ := projCovFin K A X; have _ := projCovProj K A X
  let q : P₀ →ₗ[A] (X × Q₀) := e₀.toLinearMap.comp π
  have hq : Function.Surjective q := e₀.surjective.comp hπ
  obtain ⟨sQ, hsQ⟩ := Module.projective_lifting_property
    ((LinearMap.snd A X Q₀).comp q) LinearMap.id (Prod.snd_surjective.comp hq)
  let qX : P₀ →ₗ[A] X := (LinearMap.fst A X Q₀).comp q
  let P' := LinearMap.ker ((LinearMap.snd A X Q₀).comp q)
  have _ : Module.Finite A P' := finite_sub K A P₀ P'
  have _ : Module.Projective A P' :=
    Module.Projective.of_lifting_property fun {E F} _ _ _ _ f g hf => by
      let pr : P₀ →ₗ[A] P' :=
        { toFun := fun p => ⟨p - sQ ((q p).2), by
            change (q (p - sQ (q p).2)).2 = 0
            have : (q (sQ (q p).2)).2 = (q p).2 := LinearMap.congr_fun hsQ (q p).2
            rw [map_sub]; exact sub_eq_zero.mpr this.symm⟩
          map_add' := fun a b => Subtype.ext (by simp; abel)
          map_smul' := fun c a => Subtype.ext (by simp [smul_sub]) }
      obtain ⟨w, hw⟩ := Module.projective_lifting_property f (g.comp pr) hf
      refine ⟨w.comp P'.subtype, LinearMap.ext fun p => ?_⟩
      have hp : pr p.1 = p := Subtype.ext (by
        change p.1 - sQ (q p.1).2 = p.1
        rw [show (q p.1).2 = 0 from p.2, map_zero, sub_zero])
      simpa [hp] using LinearMap.congr_fun hw p.1
  have hqX' : Function.Surjective (qX.comp P'.subtype) := fun x => by
    obtain ⟨p, hp⟩ := hq (x, 0)
    exact ⟨⟨p, by change (q p).2 = 0; rw [hp]⟩, by change (q p).1 = x; rw [hp]⟩
  obtain ⟨R, gR, mR, fR, pR, _, ⟨eK⟩⟩ := projCover_ker_split K A (projCovMap_surj K A X)
    (projCovMap_ker_le K A X) hqX'
  have hzmem : ∀ z : LinearMap.ker (qX.comp P'.subtype), z.1.1 ∈ LinearMap.range ι := fun z => by
    rw [← hex]; change π z.1.1 = 0
    apply e₀.injective; rw [map_zero]
    exact Prod.ext z.2 z.1.2
  have eK₁ : K₁ ≃ₗ[A] LinearMap.ker (qX.comp P'.subtype) :=
    { toFun := fun k =>
        ⟨⟨ι k, by
          have hk : π (ι k) = 0 := by change ι k ∈ LinearMap.ker π; rw [hex]; exact ⟨k, rfl⟩
          change (e₀ (π (ι k))).2 = 0; rw [hk, map_zero]; rfl⟩,
         by
          have hk : π (ι k) = 0 := by change ι k ∈ LinearMap.ker π; rw [hex]; exact ⟨k, rfl⟩
          change (e₀ (π (ι k))).1 = 0; rw [hk, map_zero]; rfl⟩
      invFun := fun z => Classical.choose (hzmem z)
      map_add' := fun a b => Subtype.ext (Subtype.ext (ι.map_add a b))
      map_smul' := fun c a => Subtype.ext (Subtype.ext (ι.map_smul c a))
      left_inv := fun k => hι (Classical.choose_spec (⟨k, rfl⟩ : ι k ∈ LinearMap.range ι))
      right_inv := fun z => Subtype.ext (Subtype.ext (Classical.choose_spec (hzmem z))) }
  exact ⟨R, gR, mR, fR, pR, ⟨eK₁.trans eK⟩⟩

/-- Characterization of `IsOmegaPeriodic A M` for indecomposable modules via `omegaIter`. -/
lemma isOmegaPeriodic_iff {M : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hM : IsIndecomposable A M) :
    IsOmegaPeriodic A M ↔
      ¬ Module.Projective A M ∧
        ∃ d : ℕ, 0 < d ∧ Nonempty ((omegaIter K A d M).carrier ≃ₗ[A] M) := by
  constructor
  · rintro ⟨hnp, d, hd, Ks, gK, mK, fK, Ps, gP, mP, fP, pP, ι, π, ⟨e0⟩, ⟨elast⟩, hex⟩
    refine ⟨hnp, d, hd, ?_⟩
    have hstep : ∀ j : Fin (d + 1),
        ∃ (Q : Type u) (_ : AddCommGroup Q) (_ : Module A Q) (_ : Module.Finite A Q)
          (_ : Module.Projective A Q),
          Nonempty (Ks j ≃ₗ[A] ((omegaIter K A j.1 M).carrier × Q)) := fun j => by
      refine Fin.induction ?_ (fun i ih => ?_) j
      · exact ⟨PUnit.{u + 1}, inferInstance, inferInstance, inferInstance,
          Module.Projective.of_lifting_property (fun {E F} _ _ _ _ f g _ =>
            ⟨0, LinearMap.ext fun x => by
              have hx : x = 0 := Subsingleton.elim _ _; rw [hx, map_zero, map_zero]⟩),
          ⟨e0.trans (LinearEquiv.prodUnique (M := M) (M₂ := PUnit.{u + 1})).symm⟩⟩
      · obtain ⟨Q₀, _, _, _, _, ⟨ei⟩⟩ := ih
        obtain ⟨Q₁, gQ₁, mQ₁, fQ₁, pQ₁, ⟨ei'⟩⟩ :=
          syzygy_step_split K A (hex i).1 (hex i).2.1 (hex i).2.2 ei
        exact ⟨Q₁, gQ₁, mQ₁, fQ₁, pQ₁, ⟨ei'⟩⟩
    obtain ⟨Q, _, _, _, _, ⟨ed⟩⟩ := hstep (Fin.last d)
    let eM : ((omegaIter K A d M).carrier × Q) ≃ₗ[A] M := ed.symm.trans elast
    have hMd := omegaIter_indecomp_nonproj K A d hM hnp
    have _ : Nontrivial (omegaIter K A d M).carrier := hMd.1.1
    let inl : (omegaIter K A d M).carrier →ₗ[A] M :=
      eM.toLinearMap.comp (LinearMap.inl A _ Q)
    let fst : M →ₗ[A] (omegaIter K A d M).carrier :=
      (LinearMap.fst A _ Q).comp eM.symm.toLinearMap
    have hbij := equiv_of_retract_indecomp A hM (i := inl) (r := fst)
      (LinearMap.ext fun x => by simp [inl, fst])
    exact ⟨LinearEquiv.ofBijective inl hbij⟩
  · rintro ⟨hnp, d, hd, ⟨ed⟩⟩
    refine ⟨hnp, d, hd,
      fun j => (omegaIter K A j.1 M).carrier,
      fun j => (omegaIter K A j.1 M).acg,
      fun j => (omegaIter K A j.1 M).mod,
      fun j => (omegaIter K A j.1 M).fin,
      fun i => projCov K A (omegaIter K A i.1 M).carrier,
      fun i => projCovACG K A (omegaIter K A i.1 M).carrier,
      fun i => projCovMod K A (omegaIter K A i.1 M).carrier,
      fun i => projCovFin K A (omegaIter K A i.1 M).carrier,
      fun i => projCovProj K A (omegaIter K A i.1 M).carrier,
      fun i => omegaSub K A (omegaIter K A i.1 M).carrier,
      fun i => projCovMap K A (omegaIter K A i.1 M).carrier,
      ⟨LinearEquiv.refl A M⟩, ⟨ed⟩, fun i => ?_⟩
    exact ⟨Subtype.val_injective, projCovMap_surj K A _, (Submodule.range_subtype _).symm⟩

end SelfInjective

/-! ### Section 4: Almost split sequences over arbitrary fields -/

section AlmostSplit

variable (K : Type u) [Field K] (A : Type u) [Ring A] [Algebra K A] [Module.Finite K A]

omit [Field K] [Algebra K A] [Module.Finite K A] in
lemma finite_prod (M N : Type u) [AddCommGroup M] [Module A M] [hM : Module.Finite A M]
    [AddCommGroup N] [Module A N] [hN : Module.Finite A N] : Module.Finite A (M × N) := by
  classical
  rcases hM.fg_top with ⟨sM, hsM⟩
  rcases hN.fg_top with ⟨sN, hsN⟩
  let S : Finset (M × N) := sM.image (fun m => (m, (0 : N))) ∪ sN.image (fun n => ((0 : M), n))
  refine ⟨⟨S, ?_⟩⟩
  rw [eq_top_iff]; rintro ⟨m, n⟩ _
  have hm : (m, (0 : N)) ∈ Submodule.span A (S : Set (M × N)) := by
    have : m ∈ Submodule.span A (sM : Set M) := hsM ▸ Submodule.mem_top
    refine Submodule.span_induction
      (fun x hx => Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))))
      (zero_mem _)
      (fun a b _ _ ha hb => by
        have : (a + b, (0 : N)) = (a, 0) + (b, 0) := by ext <;> simp
        rw [this]; exact add_mem ha hb)
      (fun c a _ ha => by
        have : (c • a, (0 : N)) = c • (a, 0) := by ext <;> simp
        rw [this]; exact Submodule.smul_mem _ c ha) this
  have hn : ((0 : M), n) ∈ Submodule.span A (S : Set (M × N)) := by
    have : n ∈ Submodule.span A (sN : Set N) := hsN ▸ Submodule.mem_top
    refine Submodule.span_induction
      (fun y hy => Submodule.subset_span (by
        exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))))
      (zero_mem _)
      (fun a b _ _ ha hb => by
        have : ((0 : M), a + b) = (0, a) + (0, b) := by ext <;> simp
        rw [this]; exact add_mem ha hb)
      (fun c a _ ha => by
        have : ((0 : M), c • a) = c • (0, a) := by ext <;> simp
        rw [this]; exact Submodule.smul_mem _ c ha) this
  have hsp : (m, n) = (m, (0 : N)) + ((0 : M), n) := by ext <;> simp
  rw [hsp]; exact add_mem hm hn

omit [Field K] [Algebra K A] [Module.Finite K A] in
lemma lift_range {X Y Z : Type u} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
    [AddCommGroup Z] [Module A Z] {f : X →ₗ[A] Y} (hf : Function.Injective f) (t : Z →ₗ[A] Y)
    (ht : ∀ z : Z, t z ∈ LinearMap.range f) :
    ∃ w : Z →ₗ[A] X, f.comp w = t := by
  classical
  let w0 : Z → X := fun z => Classical.choose (ht z)
  have hw0 : ∀ z : Z, f (w0 z) = t z := fun z => Classical.choose_spec (ht z)
  exact ⟨{ toFun := w0
           map_add' := fun a b => hf (by rw [map_add, hw0, hw0, hw0, map_add])
           map_smul' := fun c a => hf (by
             dsimp only [RingHom.id_apply]; rw [map_smul, hw0, hw0, map_smul]) },
    LinearMap.ext hw0⟩

omit [Ring A] [Algebra K A] [Module.Finite K A] in
lemma exists_kDual_extend {V : Type u} [AddCommGroup V] [Module K V]
    (W : Submodule K V) (f : W →ₗ[K] K) :
    ∃ g : V →ₗ[K] K, g.comp W.subtype = f := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl W
  exact ⟨f.comp (W.projectionOnto C hC),
    LinearMap.ext fun w => congr_arg f (Submodule.projectionOnto_apply_left hC w)⟩

omit [Ring A] [Algebra K A] [Module.Finite K A] in
lemma exists_kDual_ne_zero {V : Type u} [AddCommGroup V] [Module K V] {v : V} (hv : v ≠ 0) :
    ∃ g : V →ₗ[K] K, g v ≠ 0 := by
  let W : Submodule K V := Submodule.span K {v}
  have hmem : ∀ w : W, ∃ c : K, c • v = w.1 := fun w => by
    rcases Submodule.mem_span_singleton.mp w.2 with ⟨c, hc⟩
    exact ⟨c, hc⟩
  have huniq : ∀ c₁ c₂ : K, c₁ • v = c₂ • v → c₁ = c₂ := fun c₁ c₂ h => by
    by_contra hne
    have h0 : (c₁ - c₂) • v = 0 := by rw [sub_smul]; exact sub_eq_zero.mpr h
    exact hv ((smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne))
  classical
  let f : W →ₗ[K] K :=
    { toFun := fun w => Classical.choose (hmem w)
      map_add' := fun w₁ w₂ => huniq _ _ (by
        rw [Classical.choose_spec (hmem (w₁ + w₂)), add_smul,
          Classical.choose_spec (hmem w₁), Classical.choose_spec (hmem w₂)]; rfl)
      map_smul' := fun c w => huniq _ _ (by
        rw [Classical.choose_spec (hmem (c • w))]
        change c • w.1 = (c * Classical.choose (hmem w)) • v
        rw [mul_smul, Classical.choose_spec (hmem w)]) }
  obtain ⟨g, hg⟩ := exists_kDual_extend K W f
  have hvW : v ∈ W := Submodule.subset_span rfl
  have hgv : g v = f ⟨v, hvW⟩ := LinearMap.congr_fun hg ⟨v, hvW⟩
  have hf1 : f ⟨v, hvW⟩ = 1 := huniq _ _ (by
    rw [one_smul]; exact Classical.choose_spec (hmem ⟨v, hvW⟩))
  exact ⟨g, by rw [hgv, hf1]; exact one_ne_zero⟩

omit [Ring A] [Algebra K A] [Module.Finite K A] in
lemma exists_kDual_factor {U V : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] (p : U →ₗ[K] V) (Λ : U →ₗ[K] K)
    (hker : LinearMap.ker p ≤ LinearMap.ker Λ) :
    ∃ μ : V →ₗ[K] K, μ.comp p = Λ := by
  classical
  let W := LinearMap.range p
  let f : W →ₗ[K] K :=
    { toFun := fun w => Λ (Classical.choose w.2)
      map_add' := fun w₁ w₂ => by
        have h1 := Classical.choose_spec w₁.2
        have h2 := Classical.choose_spec w₂.2
        have h3 := Classical.choose_spec (w₁ + w₂).2
        have hk : Classical.choose (w₁ + w₂).2 -
            (Classical.choose w₁.2 + Classical.choose w₂.2) ∈ LinearMap.ker p := by
          change p _ = 0; rw [map_sub, map_add, h1, h2, h3]; exact sub_self _
        have h0 : Λ _ = 0 := hker hk
        rw [map_sub, map_add] at h0; exact sub_eq_zero.mp h0
      map_smul' := fun c w => by
        have h1 := Classical.choose_spec w.2
        have h2 := Classical.choose_spec (c • w).2
        have hk : Classical.choose (c • w).2 - c • Classical.choose w.2 ∈ LinearMap.ker p := by
          change p _ = 0; rw [map_sub, map_smul, h1, h2]; exact sub_self _
        have h0 : Λ _ = 0 := hker hk
        rw [map_sub, map_smul] at h0; exact sub_eq_zero.mp h0 }
  obtain ⟨μ, hμ⟩ := exists_kDual_extend K W f
  refine ⟨μ, LinearMap.ext fun u => ?_⟩
  have h1 : μ (p u) = f ⟨p u, ⟨u, rfl⟩⟩ := LinearMap.congr_fun hμ ⟨p u, ⟨u, rfl⟩⟩
  change μ (p u) = Λ u; rw [h1]
  have hk : Classical.choose (⟨u, rfl⟩ : p u ∈ W) - u ∈ LinearMap.ker p := by
    change p _ = 0; rw [map_sub, Classical.choose_spec (⟨u, rfl⟩ : p u ∈ W), sub_self]
  have h0 : Λ _ = 0 := hker hk
  rw [map_sub] at h0; exact sub_eq_zero.mp h0

/-- The `K`-linear dual `Hom_K(M, K)` of a left `A`-module `M`, viewed as a left `Aᵐᵒᵖ`-module. -/
structure KDual (M : Type u) [AddCommGroup M] [Module A M] where
  val : @Module.Dual K M _ _ (kMod K A M)

section KDualInst
variable {K A}
variable {M : Type u} [AddCommGroup M] [Module A M]

omit [Module.Finite K A] in
lemma KDual.ext {φ ψ : KDual K A M} (h : ∀ m, φ.val m = ψ.val m) : φ = ψ := by
  let _ : Module K M := kMod K A M
  cases φ; cases ψ; congr 1; exact LinearMap.ext h

instance : AddCommGroup (KDual K A M) :=
  letI : Module K M := kMod K A M
  { zero := ⟨0⟩
    add := fun φ ψ => ⟨φ.val + ψ.val⟩
    neg := fun φ => ⟨-φ.val⟩
    sub := fun φ ψ => ⟨φ.val - ψ.val⟩
    nsmul := fun n φ => ⟨n • φ.val⟩
    zsmul := fun z φ => ⟨z • φ.val⟩
    add_assoc := fun _ _ _ => KDual.ext fun _ => add_assoc _ _ _
    zero_add := fun _ => KDual.ext fun _ => zero_add _
    add_zero := fun _ => KDual.ext fun _ => add_zero _
    neg_add_cancel := fun _ => KDual.ext fun _ => neg_add_cancel _
    add_comm := fun _ _ => KDual.ext fun _ => add_comm _ _
    sub_eq_add_neg := fun _ _ => KDual.ext fun _ => sub_eq_add_neg _ _
    nsmul_zero := fun _ => KDual.ext fun _ => zero_smul ℕ _
    nsmul_succ := fun n _ => KDual.ext fun _ => succ_nsmul _ n
    zsmul_zero' := fun _ => KDual.ext fun _ => zero_smul ℤ _
    zsmul_succ' := fun n φ => KDual.ext fun m => SubNegMonoid.zsmul_succ' n (φ.val m)
    zsmul_neg' := fun n φ => KDual.ext fun m => SubNegMonoid.zsmul_neg' n (φ.val m) }

instance : Module Aᵐᵒᵖ (KDual K A M) :=
  letI : Module K M := kMod K A M
  { smul := fun r φ =>
      ⟨{ toFun := fun m => φ.val (r.unop • m)
         map_add' := fun m₁ m₂ => by rw [smul_add, φ.val.map_add]
         map_smul' := fun c m => by
           change φ.val (r.unop • (algebraMap K A c • m)) = c • φ.val (r.unop • m)
           rw [smul_smul, ← Algebra.commutes, ← smul_smul]
           exact φ.val.map_smul c (r.unop • m) }⟩
    one_smul := fun φ => KDual.ext fun m => by change φ.val ((1 : A) • m) = _; rw [one_smul]
    mul_smul := fun r₁ r₂ φ => KDual.ext fun m => by
      change φ.val ((r₂.unop * r₁.unop) • m) = φ.val (r₂.unop • (r₁.unop • m))
      rw [mul_smul]
    smul_zero := fun _ => KDual.ext fun _ => rfl
    smul_add := fun _ _ _ => KDual.ext fun _ => rfl
    add_smul := fun r₁ r₂ φ => KDual.ext fun m => by
      change φ.val ((r₁.unop + r₂.unop) • m) = φ.val (r₁.unop • m) + φ.val (r₂.unop • m)
      rw [add_smul, φ.val.map_add]
    zero_smul := fun φ => KDual.ext fun m => by
      change φ.val ((0 : A) • m) = 0; rw [zero_smul, φ.val.map_zero] }

end KDualInst

/-- Contravariant action of `KDual K A` on `A`-linear maps. -/
def kDualMap {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (f : M →ₗ[A] N) : KDual K A N →ₗ[Aᵐᵒᵖ] KDual K A M :=
  letI : Module K M := kMod K A M
  letI : Module K N := kMod K A N
  { toFun := fun φ => ⟨φ.val.comp (toKLin K A f)⟩
    map_add' := fun _ _ => KDual.ext fun _ => rfl
    map_smul' := fun r φ => KDual.ext fun m => congr_arg φ.val (f.map_smul r.unop m).symm }

/-- `K`-linear equivalence between `KDual K A M` and `Module.Dual K M`. -/
def kDualKEquiv (M : Type u) [AddCommGroup M] [Module A M] :
    letI := kMod K A M
    letI := kMod K Aᵐᵒᵖ (KDual K A M)
    KDual K A M ≃ₗ[K] Module.Dual K M :=
  letI := kMod K A M
  letI := kMod K Aᵐᵒᵖ (KDual K A M)
  { toFun := fun φ => φ.val
    invFun := fun φ => ⟨φ⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun c φ => LinearMap.ext fun m => φ.val.map_smul c m
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

lemma kDual_finite (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    Module.Finite Aᵐᵒᵖ (KDual K A M) := by
  let _ : Module K M := kMod K A M
  have _ : Module.Finite K M := kMod_finite K A M
  let _ : Module K (KDual K A M) := kMod K Aᵐᵒᵖ (KDual K A M)
  have _ : IsScalarTower K Aᵐᵒᵖ (KDual K A M) := kMod_isScalarTower K Aᵐᵒᵖ (KDual K A M)
  have _ : Module.Finite K (KDual K A M) :=
    Module.Finite.equiv (kDualKEquiv K A M).symm
  exact Module.Finite.of_restrictScalars_finite K Aᵐᵒᵖ (KDual K A M)

lemma kdim_kDual (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    kdim K Aᵐᵒᵖ (KDual K A M) = kdim K A M := by
  let _ : Module K M := kMod K A M
  have _ : Module.Finite K M := kMod_finite K A M
  let _ : Module K (KDual K A M) := kMod K Aᵐᵒᵖ (KDual K A M)
  exact (LinearEquiv.finrank_eq (kDualKEquiv K A M)).trans Subspace.dual_finrank_eq

/-- The `K`-linear dual `Hom_K(R, K)` of a left `Aᵐᵒᵖ`-module `R`, viewed as a left `A`-module. -/
structure OpDual (R : Type u) [AddCommGroup R] [Module Aᵐᵒᵖ R] where
  val : @Module.Dual K R _ _ (kMod K Aᵐᵒᵖ R)

section OpDualInst
variable {K A}
variable {R : Type u} [AddCommGroup R] [Module Aᵐᵒᵖ R]

omit [Module.Finite K A] in
lemma OpDual.ext {φ ψ : OpDual K A R} (h : ∀ r, φ.val r = ψ.val r) : φ = ψ := by
  let _ : Module K R := kMod K Aᵐᵒᵖ R
  cases φ; cases ψ; congr 1; exact LinearMap.ext h

instance : AddCommGroup (OpDual K A R) :=
  letI : Module K R := kMod K Aᵐᵒᵖ R
  { zero := ⟨0⟩
    add := fun φ ψ => ⟨φ.val + ψ.val⟩
    neg := fun φ => ⟨-φ.val⟩
    sub := fun φ ψ => ⟨φ.val - ψ.val⟩
    nsmul := fun n φ => ⟨n • φ.val⟩
    zsmul := fun z φ => ⟨z • φ.val⟩
    add_assoc := fun _ _ _ => OpDual.ext fun _ => add_assoc _ _ _
    zero_add := fun _ => OpDual.ext fun _ => zero_add _
    add_zero := fun _ => OpDual.ext fun _ => add_zero _
    neg_add_cancel := fun _ => OpDual.ext fun _ => neg_add_cancel _
    add_comm := fun _ _ => OpDual.ext fun _ => add_comm _ _
    sub_eq_add_neg := fun _ _ => OpDual.ext fun _ => sub_eq_add_neg _ _
    nsmul_zero := fun _ => OpDual.ext fun _ => zero_smul ℕ _
    nsmul_succ := fun n _ => OpDual.ext fun _ => succ_nsmul _ n
    zsmul_zero' := fun _ => OpDual.ext fun _ => zero_smul ℤ _
    zsmul_succ' := fun n φ => OpDual.ext fun r => SubNegMonoid.zsmul_succ' n (φ.val r)
    zsmul_neg' := fun n φ => OpDual.ext fun r => SubNegMonoid.zsmul_neg' n (φ.val r) }

instance : Module A (OpDual K A R) :=
  letI : Module K R := kMod K Aᵐᵒᵖ R
  { smul := fun a φ =>
      ⟨{ toFun := fun r => φ.val (MulOpposite.op a • r)
         map_add' := fun r₁ r₂ => by rw [smul_add, φ.val.map_add]
         map_smul' := fun c r => by
           change φ.val (MulOpposite.op a • (algebraMap K Aᵐᵒᵖ c • r)) =
             c • φ.val (MulOpposite.op a • r)
           rw [smul_smul, ← Algebra.commutes, ← smul_smul]
           exact φ.val.map_smul c (MulOpposite.op a • r) }⟩
    one_smul := fun φ => OpDual.ext fun r => by
      change φ.val ((1 : Aᵐᵒᵖ) • r) = _; rw [one_smul]
    mul_smul := fun a b φ => OpDual.ext fun r => by
      change φ.val ((MulOpposite.op b * MulOpposite.op a) • r) =
        φ.val (MulOpposite.op b • (MulOpposite.op a • r))
      rw [mul_smul]
    smul_zero := fun _ => OpDual.ext fun _ => rfl
    smul_add := fun _ _ _ => OpDual.ext fun _ => rfl
    add_smul := fun a b φ => OpDual.ext fun r => by
      change φ.val ((MulOpposite.op a + MulOpposite.op b) • r) =
        φ.val (MulOpposite.op a • r) + φ.val (MulOpposite.op b • r)
      rw [add_smul, φ.val.map_add]
    zero_smul := fun φ => OpDual.ext fun r => by
      change φ.val ((0 : Aᵐᵒᵖ) • r) = 0; rw [zero_smul, φ.val.map_zero] }

end OpDualInst

/-- Contravariant action of `OpDual K A` on `Aᵐᵒᵖ`-linear maps. -/
def opDualMap {R S : Type u} [AddCommGroup R] [Module Aᵐᵒᵖ R] [AddCommGroup S] [Module Aᵐᵒᵖ S]
    (f : R →ₗ[Aᵐᵒᵖ] S) : OpDual K A S →ₗ[A] OpDual K A R :=
  letI : Module K R := kMod K Aᵐᵒᵖ R
  letI : Module K S := kMod K Aᵐᵒᵖ S
  { toFun := fun φ => ⟨φ.val.comp (toKLin K Aᵐᵒᵖ f)⟩
    map_add' := fun _ _ => OpDual.ext fun _ => rfl
    map_smul' := fun a φ => OpDual.ext fun r =>
      congr_arg φ.val (f.map_smul (MulOpposite.op a) r).symm }

def opDualKEquiv (R : Type u) [AddCommGroup R] [Module Aᵐᵒᵖ R] :
    letI := kMod K Aᵐᵒᵖ R
    letI := kMod K A (OpDual K A R)
    OpDual K A R ≃ₗ[K] Module.Dual K R :=
  letI := kMod K Aᵐᵒᵖ R
  letI := kMod K A (OpDual K A R)
  { toFun := fun φ => φ.val
    invFun := fun φ => ⟨φ⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun c φ => LinearMap.ext fun r => φ.val.map_smul c r
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

lemma opDual_finite (R : Type u) [AddCommGroup R] [Module Aᵐᵒᵖ R] [Module.Finite Aᵐᵒᵖ R] :
    Module.Finite A (OpDual K A R) := by
  let _ : Module K R := kMod K Aᵐᵒᵖ R
  have _ : Module.Finite K Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv K)
  have _ : Module.Finite K R := kMod_finite K Aᵐᵒᵖ R
  let _ : Module K (OpDual K A R) := kMod K A (OpDual K A R)
  have _ : IsScalarTower K A (OpDual K A R) := kMod_isScalarTower K A (OpDual K A R)
  have _ : Module.Finite K (OpDual K A R) :=
    Module.Finite.equiv (opDualKEquiv K A R).symm
  exact Module.Finite.of_restrictScalars_finite K A (OpDual K A R)

lemma kdim_opDual (R : Type u) [AddCommGroup R] [Module Aᵐᵒᵖ R] [Module.Finite Aᵐᵒᵖ R] :
    kdim K A (OpDual K A R) = kdim K Aᵐᵒᵖ R := by
  let _ : Module K R := kMod K Aᵐᵒᵖ R
  have _ : Module.Finite K Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv K)
  have _ : Module.Finite K R := kMod_finite K Aᵐᵒᵖ R
  let _ : Module K (OpDual K A R) := kMod K A (OpDual K A R)
  exact (LinearEquiv.finrank_eq (opDualKEquiv K A R)).trans Subspace.dual_finrank_eq

/-- Double `K`-dual evaluation isomorphism `M ≃ₗ[A] OpDual K A (KDual K A M)`. -/
noncomputable def evalEquiv (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    M ≃ₗ[A] OpDual K A (KDual K A M) := by
  have _ := kDual_finite K A M
  have _ := opDual_finite K A (KDual K A M)
  let ev : M →ₗ[A] OpDual K A (KDual K A M) :=
    letI := kMod K A M
    letI := kMod K Aᵐᵒᵖ (KDual K A M)
    { toFun := fun m =>
        ⟨{ toFun := fun φ => φ.val m
           map_add' := fun _ _ => rfl
           map_smul' := fun c φ => φ.val.map_smul c m }⟩
      map_add' := fun m₁ m₂ => OpDual.ext fun φ => φ.val.map_add m₁ m₂
      map_smul' := fun _ _ => OpDual.ext fun _ => rfl }
  have hinj : Function.Injective ev := fun m₁ m₂ h => by
    by_contra hne
    let _ := kMod K A M
    obtain ⟨g, hg⟩ := exists_kDual_ne_zero K (sub_ne_zero.mpr hne)
    apply hg
    have h1 : (ev m₁).val ⟨g⟩ = (ev m₂).val ⟨g⟩ := by rw [h]
    change g (m₁ - m₂) = 0; rw [map_sub]; exact sub_eq_zero.mpr h1
  exact LinearEquiv.ofBijective ev
    (bijective_of_injective_of_kdim_eq K A hinj (by rw [kdim_opDual, kdim_kDual]))

/-- Double `K`-dual evaluation isomorphism `R ≃ₗ[Aᵐᵒᵖ] KDual K A (OpDual K A R)`. -/
noncomputable def evalEquivOp (R : Type u) [AddCommGroup R] [Module Aᵐᵒᵖ R] [Module.Finite Aᵐᵒᵖ R] :
    R ≃ₗ[Aᵐᵒᵖ] KDual K A (OpDual K A R) := by
  have _ : Module.Finite K Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv K)
  have _ := opDual_finite K A R
  have _ := kDual_finite K A (OpDual K A R)
  let ev : R →ₗ[Aᵐᵒᵖ] KDual K A (OpDual K A R) :=
    letI := kMod K Aᵐᵒᵖ R
    letI := kMod K A (OpDual K A R)
    { toFun := fun r =>
        ⟨{ toFun := fun φ => φ.val r
           map_add' := fun _ _ => rfl
           map_smul' := fun c φ => φ.val.map_smul c r }⟩
      map_add' := fun r₁ r₂ => KDual.ext fun φ => φ.val.map_add r₁ r₂
      map_smul' := fun _ _ => KDual.ext fun _ => rfl }
  have hinj : Function.Injective ev := fun r₁ r₂ h => by
    by_contra hne
    let _ := kMod K Aᵐᵒᵖ R
    obtain ⟨g, hg⟩ := exists_kDual_ne_zero K (sub_ne_zero.mpr hne)
    apply hg
    have h1 : (ev r₁).val ⟨g⟩ = (ev r₂).val ⟨g⟩ := by rw [h]
    change g (r₁ - r₂) = 0; rw [map_sub]; exact sub_eq_zero.mpr h1
  exact LinearEquiv.ofBijective ev
    (bijective_of_injective_of_kdim_eq K Aᵐᵒᵖ hinj (by rw [kdim_kDual, kdim_opDual]))

omit [Module.Finite K A] in
lemma opDual_exact {R₁ R₂ R₃ : Type u}
    [AddCommGroup R₁] [Module Aᵐᵒᵖ R₁]
    [AddCommGroup R₂] [Module Aᵐᵒᵖ R₂]
    [AddCommGroup R₃] [Module Aᵐᵒᵖ R₃]
    {α : R₁ →ₗ[Aᵐᵒᵖ] R₂} {β : R₂ →ₗ[Aᵐᵒᵖ] R₃}
    (hα : Function.Injective α) (hβ : Function.Surjective β)
    (hex : LinearMap.ker β = LinearMap.range α) :
    Function.Injective (opDualMap K A β) ∧
      Function.Surjective (opDualMap K A α) ∧
      LinearMap.ker (opDualMap K A α) = LinearMap.range (opDualMap K A β) := by
  let _ := kMod K Aᵐᵒᵖ R₁; let _ := kMod K Aᵐᵒᵖ R₂; let _ := kMod K Aᵐᵒᵖ R₃
  refine ⟨fun φ₁ φ₂ h => OpDual.ext fun r₃ => ?_, fun ψ => ?_, le_antisymm ?_ ?_⟩
  · obtain ⟨r₂, rfl⟩ := hβ r₃
    exact congr_arg (fun ξ : OpDual K A R₂ => ξ.val r₂) h
  · obtain ⟨f, hf⟩ := lift_range K (f := toKLin K Aᵐᵒᵖ α) hα
      (LinearMap.range (toKLin K Aᵐᵒᵖ α)).subtype (fun w => w.2)
    obtain ⟨g, hg⟩ := exists_kDual_extend K (LinearMap.range (toKLin K Aᵐᵒᵖ α)) (ψ.val.comp f)
    refine ⟨⟨g⟩, OpDual.ext fun r₁ => ?_⟩
    have h1 := LinearMap.congr_fun hg ⟨α r₁, ⟨r₁, rfl⟩⟩
    have h2 : f ⟨α r₁, ⟨r₁, rfl⟩⟩ = r₁ := hα (LinearMap.congr_fun hf ⟨α r₁, ⟨r₁, rfl⟩⟩)
    change g (α r₁) = ψ.val r₁
    exact h1.trans (congr_arg ψ.val h2)
  · intro φ hφ
    have hker : LinearMap.ker (toKLin K Aᵐᵒᵖ β) ≤ LinearMap.ker φ.val := fun r₂ hr₂ => by
      have : r₂ ∈ LinearMap.range α := hex ▸ hr₂
      rcases this with ⟨r₁, rfl⟩
      exact congr_arg (fun ξ : OpDual K A R₁ => ξ.val r₁) hφ
    obtain ⟨μ, hμ⟩ := exists_kDual_factor K (toKLin K Aᵐᵒᵖ β) φ.val hker
    exact ⟨⟨μ⟩, OpDual.ext fun r₂ => LinearMap.congr_fun hμ r₂⟩
  · rintro _ ⟨μ, rfl⟩
    refine OpDual.ext fun r₁ => ?_
    have h0 : β (α r₁) = 0 := by change α r₁ ∈ LinearMap.ker β; rw [hex]; exact ⟨r₁, rfl⟩
    change μ.val (β (α r₁)) = 0; rw [h0, map_zero]

lemma kDual_indecomp {M : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hM : IsIndecomposable A M) : IsIndecomposable Aᵐᵒᵖ (KDual K A M) := by
  have _ : Module.Finite K Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv K)
  have _ := kDual_finite K A M
  have _ : Nontrivial (KDual K A M) := by
    rw [← kdim_pos_iff K Aᵐᵒᵖ, kdim_kDual, kdim_pos_iff K A]
    exact hM.1
  refine isIndecomposable_of_idempotent_end Aᵐᵒᵖ fun e he => ?_
  let ev := evalEquiv K A M
  let u : Module.End A M := ev.symm.toLinearMap.comp ((opDualMap K A e).comp ev.toLinearMap)
  have hu : u * u = u := LinearMap.ext fun m => by
    change ev.symm (opDualMap K A e (ev (ev.symm (opDualMap K A e (ev m))))) =
      ev.symm (opDualMap K A e (ev m))
    rw [ev.apply_symm_apply]
    apply congr_arg ev.symm; apply OpDual.ext; intro φ
    change (e (e φ)).val m = (e φ).val m
    rw [show e (e φ) = (e * e) φ from rfl, he]
  rcases idempotent_end_of_indecomp A hM hu with hu0 | hu1
  · left; ext φ; refine KDual.ext fun m => ?_
    have h1 : ev (u m) = 0 := by rw [hu0]; simp
    have h2 : opDualMap K A e (ev m) = 0 := by
      simpa [u] using h1
    exact congr_arg (fun ξ : OpDual K A (KDual K A M) => ξ.val φ) h2
  · right; ext φ; refine KDual.ext fun m => ?_
    have h1 : ev (u m) = ev m := by rw [hu1]; rfl
    have h2 : opDualMap K A e (ev m) = ev m := by simpa [u] using h1
    exact congr_arg (fun ξ : OpDual K A (KDual K A M) => ξ.val φ) h2

lemma opDual_indecomp {R : Type u} [AddCommGroup R] [Module Aᵐᵒᵖ R] [Module.Finite Aᵐᵒᵖ R]
    (hR : IsIndecomposable Aᵐᵒᵖ R) : IsIndecomposable A (OpDual K A R) := by
  have _ : Module.Finite K Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv K)
  have _ := opDual_finite K A R
  have _ : Nontrivial (OpDual K A R) := by
    rw [← kdim_pos_iff K A, kdim_opDual, kdim_pos_iff K Aᵐᵒᵖ]
    exact hR.1
  refine isIndecomposable_of_idempotent_end A fun e he => ?_
  let ev := evalEquivOp K A R
  let u : Module.End Aᵐᵒᵖ R := ev.symm.toLinearMap.comp ((kDualMap K A e).comp ev.toLinearMap)
  have hu : u * u = u := LinearMap.ext fun r => by
    change ev.symm (kDualMap K A e (ev (ev.symm (kDualMap K A e (ev r))))) =
      ev.symm (kDualMap K A e (ev r))
    rw [ev.apply_symm_apply]
    apply congr_arg ev.symm; apply KDual.ext; intro φ
    change (e (e φ)).val r = (e φ).val r
    rw [show e (e φ) = (e * e) φ from rfl, he]
  rcases idempotent_end_of_indecomp Aᵐᵒᵖ hR hu with hu0 | hu1
  · left; ext φ; refine OpDual.ext fun r => ?_
    have h1 : ev (u r) = 0 := by rw [hu0]; simp
    have h2 : kDualMap K A e (ev r) = 0 := by simpa [u] using h1
    exact congr_arg (fun ξ : KDual K A (OpDual K A R) => ξ.val φ) h2
  · right; ext φ; refine OpDual.ext fun r => ?_
    have h1 : ev (u r) = ev r := by rw [hu1]; rfl
    have h2 : kDualMap K A e (ev r) = ev r := by simpa [u] using h1
    exact congr_arg (fun ξ : KDual K A (OpDual K A R) => ξ.val φ) h2

omit [Module.Finite K A] in
/-- Coinduction `OpDual K A Aᵐᵒᵖ = Hom_K(A, K)` is an injective left `A`-module. -/
lemma opDual_self_injective : Module.Injective A (OpDual K A Aᵐᵒᵖ) :=
  { out := fun X Y _ _ _ _ f hf g => by
      let _ : Module K X := kMod K A X
      let _ : Module K Y := kMod K A Y
      let _ : Module K Aᵐᵒᵖ := kMod K Aᵐᵒᵖ Aᵐᵒᵖ
      let g₀ : X →ₗ[K] K :=
        { toFun := fun x => (g x).val 1
          map_add' := fun x₁ x₂ => by rw [g.map_add]; rfl
          map_smul' := fun c x => by
            change (g (algebraMap K A c • x)).val 1 = c • (g x).val 1
            rw [g.map_smul]
            change (g x).val (MulOpposite.op (algebraMap K A c) • (1 : Aᵐᵒᵖ)) = _
            exact (g x).val.map_smul c 1 }
      obtain ⟨fW, hfW⟩ := lift_range K (f := toKLin K A f) hf
        (LinearMap.range (toKLin K A f)).subtype (fun w => w.2)
      obtain ⟨h₀, hh₀⟩ := exists_kDual_extend K (LinearMap.range (toKLin K A f)) (g₀.comp fW)
      have hfg : ∀ x : X, h₀ (f x) = g₀ x := fun x =>
        (LinearMap.congr_fun hh₀ ⟨f x, ⟨x, rfl⟩⟩).trans
          (congr_arg g₀ (hf (LinearMap.congr_fun hfW ⟨f x, ⟨x, rfl⟩⟩)))
      refine ⟨{ toFun := fun y =>
                  ⟨{ toFun := fun r => h₀ (r.unop • y)
                     map_add' := fun r₁ r₂ => by
                       change h₀ ((r₁.unop + r₂.unop) • y) = _; rw [add_smul, h₀.map_add]
                     map_smul' := fun c r => by
                       change h₀ ((r.unop * algebraMap K A c) • y) = c • h₀ (r.unop • y)
                       rw [← Algebra.commutes, mul_smul]; exact h₀.map_smul c (r.unop • y) }⟩
                map_add' := fun y₁ y₂ => OpDual.ext fun r => by
                  change h₀ (r.unop • (y₁ + y₂)) = h₀ (r.unop • y₁) + h₀ (r.unop • y₂)
                  rw [smul_add, h₀.map_add]
                map_smul' := fun a y => OpDual.ext fun r => by
                  change h₀ (r.unop • (a • y)) = h₀ ((MulOpposite.op a * r).unop • y)
                  rw [smul_smul]; rfl },
        fun x => OpDual.ext fun r => ?_⟩
      change h₀ (r.unop • f x) = (g x).val r
      rw [← f.map_smul, hfg]
      change (g (r.unop • x)).val 1 = (g x).val r
      rw [g.map_smul]
      change (g x).val (MulOpposite.op r.unop * 1) = (g x).val r
      rw [mul_one, MulOpposite.op_unop] }

lemma opDual_proj_injective (Q : Type u) [AddCommGroup Q] [Module Aᵐᵒᵖ Q]
    [Module.Finite Aᵐᵒᵖ Q] [Module.Projective Aᵐᵒᵖ Q] :
    Module.Injective A (OpDual K A Q) := by
  have _ : Module.Finite K Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv K)
  obtain ⟨n, R, _, _, _, ⟨e⟩⟩ := exists_retract_free_of_fg_proj K Aᵐᵒᵖ Q
  have _ : Module.Injective A (OpDual K A Aᵐᵒᵖ) := opDual_self_injective K A
  have _ : Module.Injective A (Fin n → OpDual K A Aᵐᵒᵖ) :=
    injective_pi A (fun _ : Fin n => OpDual K A Aᵐᵒᵖ)
  let eF : OpDual K A (Fin n → Aᵐᵒᵖ) ≃ₗ[A] (Fin n → OpDual K A Aᵐᵒᵖ) :=
    { toFun := fun φ k => opDualMap K A (piSingle Aᵐᵒᵖ (fun _ : Fin n => Aᵐᵒᵖ) k) φ
      invFun := fun v =>
        letI := kMod K Aᵐᵒᵖ (Fin n → Aᵐᵒᵖ)
        ⟨{ toFun := fun x => ∑ k : Fin n, (v k).val (x k)
           map_add' := fun x y => by
             simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
           map_smul' := fun c x => by
             change (∑ k : Fin n, (v k).val (algebraMap K Aᵐᵒᵖ c • x k)) =
               c * ∑ k : Fin n, (v k).val (x k)
             rw [Finset.mul_sum]
             exact Finset.sum_congr rfl fun k _ =>
               let _ := kMod K Aᵐᵒᵖ Aᵐᵒᵖ
               (v k).val.map_smul c (x k) }⟩
      map_add' := fun a b => funext fun k => map_add _ a b
      map_smul' := fun c a => funext fun k => map_smul _ c a
      left_inv := fun φ => OpDual.ext fun x => by
        let _ := kMod K Aᵐᵒᵖ (Fin n → Aᵐᵒᵖ)
        change (∑ k : Fin n, φ.val (Pi.single k (x k))) = φ.val x
        rw [← map_sum φ.val, Finset.univ_sum_single]
      right_inv := fun v => funext fun k => OpDual.ext fun r => by
        change (∑ j : Fin n, (v j).val (Pi.single (M := fun _ : Fin n => Aᵐᵒᵖ) k r j)) =
          (v k).val r
        rw [Finset.sum_eq_single k (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero])
          (fun hk => absurd (Finset.mem_univ k) hk), Pi.single_eq_same] }
  have hFinj : Module.Injective A (OpDual K A (Fin n → Aᵐᵒᵖ)) :=
    injective_of_equiv A eF.symm inferInstance
  let ι : OpDual K A Q →ₗ[A] OpDual K A (Fin n → Aᵐᵒᵖ) :=
    opDualMap K A ((LinearMap.fst Aᵐᵒᵖ Q R).comp e.symm.toLinearMap)
  let π : OpDual K A (Fin n → Aᵐᵒᵖ) →ₗ[A] OpDual K A Q :=
    opDualMap K A (e.toLinearMap.comp (LinearMap.inl Aᵐᵒᵖ Q R))
  exact injective_of_retract A (hN := hFinj) (i := ι) (r := π)
    (LinearMap.ext fun φ => OpDual.ext fun q => by
      change φ.val ((e.symm (e (q, 0))).1) = φ.val q; rw [e.symm_apply_apply])

omit [Field K] [Algebra K A] [Module.Finite K A] in
/-- The `K`-vector space `P →ₗ[A] Z` for left `A`-modules `P, Z`. -/
structure HomK (P Z : Type u) [AddCommGroup P] [Module A P] [AddCommGroup Z] [Module A Z] where
  val : P →ₗ[A] Z

section HomKInst
variable {K A}
variable {P Z : Type u} [AddCommGroup P] [Module A P] [AddCommGroup Z] [Module A Z]

lemma HomK.ext {α β : HomK A P Z} (h : ∀ p, α.val p = β.val p) : α = β := by
  cases α; cases β; congr 1; exact LinearMap.ext h

instance : AddCommGroup (HomK A P Z) where
  zero := ⟨0⟩
  add α β := ⟨α.val + β.val⟩
  neg α := ⟨-α.val⟩
  sub α β := ⟨α.val - β.val⟩
  nsmul n α := ⟨n • α.val⟩
  zsmul z α := ⟨z • α.val⟩
  add_assoc _ _ _ := HomK.ext fun _ => add_assoc _ _ _
  zero_add _ := HomK.ext fun _ => zero_add _
  add_zero _ := HomK.ext fun _ => add_zero _
  neg_add_cancel _ := HomK.ext fun _ => neg_add_cancel _
  add_comm _ _ := HomK.ext fun _ => add_comm _ _
  sub_eq_add_neg _ _ := HomK.ext fun _ => sub_eq_add_neg _ _
  nsmul_zero _ := HomK.ext fun _ => zero_smul ℕ _
  nsmul_succ n _ := HomK.ext fun _ => succ_nsmul _ n
  zsmul_zero' _ := HomK.ext fun _ => zero_smul ℤ _
  zsmul_succ' n α := HomK.ext fun p => SubNegMonoid.zsmul_succ' n (α.val p)
  zsmul_neg' n α := HomK.ext fun p => SubNegMonoid.zsmul_neg' n (α.val p)

instance : Module K (HomK A P Z) where
  smul c α :=
    ⟨{ toFun := fun p => algebraMap K A c • α.val p
       map_add' := fun p₁ p₂ => by rw [α.val.map_add, smul_add]
       map_smul' := fun a p => by
         change algebraMap K A c • α.val (a • p) = a • (algebraMap K A c • α.val p)
         rw [α.val.map_smul, smul_smul, Algebra.commutes, ← smul_smul] }⟩
  one_smul α := HomK.ext fun p => by
    change algebraMap K A 1 • α.val p = α.val p; rw [map_one, one_smul]
  mul_smul c₁ c₂ α := HomK.ext fun p => by
    change algebraMap K A (c₁ * c₂) • α.val p =
      algebraMap K A c₁ • (algebraMap K A c₂ • α.val p)
    rw [map_mul, mul_smul]
  smul_zero _ := HomK.ext fun _ => smul_zero _
  smul_add _ _ _ := HomK.ext fun _ => smul_add _ _ _
  add_smul c₁ c₂ α := HomK.ext fun p => by
    change algebraMap K A (c₁ + c₂) • α.val p =
      algebraMap K A c₁ • α.val p + algebraMap K A c₂ • α.val p
    rw [map_add, add_smul]
  zero_smul α := HomK.ext fun p => by
    change algebraMap K A 0 • α.val p = 0; rw [map_zero, zero_smul]

end HomKInst

/-- The `A`-linear dual `P →ₗ[A] A` as a left `Aᵐᵒᵖ`-module. -/
structure ADual (P : Type u) [AddCommGroup P] [Module A P] where
  val : P →ₗ[A] A

section ADualInst
variable {A}
variable {P : Type u} [AddCommGroup P] [Module A P]

lemma ADual.ext {φ ψ : ADual A P} (h : ∀ p, φ.val p = ψ.val p) : φ = ψ := by
  cases φ; cases ψ; congr 1; exact LinearMap.ext h

instance : AddCommGroup (ADual A P) where
  zero := ⟨0⟩
  add φ ψ := ⟨φ.val + ψ.val⟩
  neg φ := ⟨-φ.val⟩
  sub φ ψ := ⟨φ.val - ψ.val⟩
  nsmul n φ := ⟨n • φ.val⟩
  zsmul z φ := ⟨z • φ.val⟩
  add_assoc _ _ _ := ADual.ext fun _ => add_assoc _ _ _
  zero_add _ := ADual.ext fun _ => zero_add _
  add_zero _ := ADual.ext fun _ => add_zero _
  neg_add_cancel _ := ADual.ext fun _ => neg_add_cancel _
  add_comm _ _ := ADual.ext fun _ => add_comm _ _
  sub_eq_add_neg _ _ := ADual.ext fun _ => sub_eq_add_neg _ _
  nsmul_zero _ := ADual.ext fun _ => zero_smul ℕ _
  nsmul_succ n _ := ADual.ext fun _ => succ_nsmul _ n
  zsmul_zero' _ := ADual.ext fun _ => zero_smul ℤ _
  zsmul_succ' n φ := ADual.ext fun p => SubNegMonoid.zsmul_succ' n (φ.val p)
  zsmul_neg' n φ := ADual.ext fun p => SubNegMonoid.zsmul_neg' n (φ.val p)

instance : Module Aᵐᵒᵖ (ADual A P) where
  smul r φ :=
    ⟨{ toFun := fun p => φ.val p * r.unop
       map_add' := fun p₁ p₂ => by rw [φ.val.map_add, add_mul]
       map_smul' := fun a p => by
         change φ.val (a • p) * r.unop = a * (φ.val p * r.unop)
         rw [φ.val.map_smul]; exact mul_assoc a (φ.val p) r.unop }⟩
  one_smul φ := ADual.ext fun p => mul_one (φ.val p)
  mul_smul r₁ r₂ φ := ADual.ext fun p => by
    change φ.val p * (r₂.unop * r₁.unop) = (φ.val p * r₂.unop) * r₁.unop
    exact (mul_assoc _ _ _).symm
  smul_zero _ := ADual.ext fun _ => zero_mul _
  smul_add _ _ _ := ADual.ext fun _ => add_mul _ _ _
  add_smul r₁ r₂ φ := ADual.ext fun p => mul_add (φ.val p) r₁.unop r₂.unop
  zero_smul φ := ADual.ext fun p => mul_zero (φ.val p)

end ADualInst

omit [Field K] [Algebra K A] [Module.Finite K A] in
def aDualMap {P₁ P₀ : Type u} [AddCommGroup P₁] [Module A P₁] [AddCommGroup P₀] [Module A P₀]
    (p : P₁ →ₗ[A] P₀) : ADual A P₀ →ₗ[Aᵐᵒᵖ] ADual A P₁ where
  toFun φ := ⟨φ.val.comp p⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Field K] [Algebra K A] [Module.Finite K A] in
def aDualFreeEquiv (n : ℕ) : ADual A (Fin n → A) ≃ₗ[Aᵐᵒᵖ] (Fin n → Aᵐᵒᵖ) where
  toFun φ k := MulOpposite.op (φ.val (Pi.single k 1))
  invFun v :=
    ⟨{ toFun := fun x => ∑ k : Fin n, x k * (v k).unop
       map_add' := fun x y => by
         simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
       map_smul' := fun a x => by
         change (∑ k : Fin n, (a * x k) * (v k).unop) = a * ∑ k : Fin n, x k * (v k).unop
         rw [Finset.mul_sum]
         exact Finset.sum_congr rfl fun k _ => mul_assoc a (x k) (v k).unop }⟩
  map_add' _ _ := rfl
  map_smul' r φ := funext fun k => by
    change MulOpposite.op (φ.val (Pi.single k 1) * r.unop) =
      r * MulOpposite.op (φ.val (Pi.single k 1))
    rw [MulOpposite.op_mul, MulOpposite.op_unop]
  left_inv φ := ADual.ext fun x => by
    change (∑ k : Fin n, x k * φ.val (Pi.single k 1)) = φ.val x
    have h1 : ∀ k : Fin n, x k * φ.val (Pi.single k 1) = φ.val (Pi.single k (x k)) := fun k => by
      have : Pi.single k (x k) = x k • Pi.single (M := fun _ : Fin n => A) k (1 : A) := by
        ext j; by_cases h : j = k
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
      rw [this, φ.val.map_smul]; rfl
    simp_rw [h1, ← map_sum, Finset.univ_sum_single]
  right_inv v := funext fun k => by
    change MulOpposite.op (∑ j : Fin n, Pi.single (M := fun _ : Fin n => A) k (1 : A) j *
      (v j).unop) = v k
    rw [Finset.sum_eq_single k (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul])
      (fun hk => absurd (Finset.mem_univ k) hk), Pi.single_eq_same, one_mul, MulOpposite.op_unop]

include K in
lemma aDual_finite (P : Type u) [AddCommGroup P] [Module A P] [Module.Finite A P] :
    Module.Finite Aᵐᵒᵖ (ADual A P) := by
  let _ : Module K P := kMod K A P
  have _ : Module.Finite K P := kMod_finite K A P
  let _ : Module K (ADual A P) := kMod K Aᵐᵒᵖ (ADual A P)
  have _ : IsScalarTower K Aᵐᵒᵖ (ADual A P) := kMod_isScalarTower K Aᵐᵒᵖ (ADual A P)
  let emb : ADual A P →ₗ[K] (P →ₗ[K] A) :=
    { toFun := fun φ =>
        { toFun := φ.val
          map_add' := φ.val.map_add
          map_smul' := fun c p => by
            change φ.val (algebraMap K A c • p) = c • φ.val p
            rw [φ.val.map_smul, Algebra.smul_def]; rfl }
      map_add' := fun _ _ => rfl
      map_smul' := fun c φ => LinearMap.ext fun p => by
        change φ.val p * algebraMap K A c = c • φ.val p
        rw [← Algebra.commutes, Algebra.smul_def] }
  have _ : Module.Finite K (ADual A P) :=
    Module.Finite.of_injective emb fun φ ψ h => ADual.ext fun p => LinearMap.congr_fun h p
  exact Module.Finite.of_restrictScalars_finite K Aᵐᵒᵖ (ADual A P)

include K in
lemma aDual_proj (P : Type u) [AddCommGroup P] [Module A P] [Module.Finite A P]
    [Module.Projective A P] : Module.Projective Aᵐᵒᵖ (ADual A P) := by
  obtain ⟨n, Q, _, _, _, ⟨e⟩⟩ := exists_retract_free_of_fg_proj K A P
  have _ : Module.Projective Aᵐᵒᵖ (ADual A (Fin n → A)) :=
    Module.Projective.of_equiv (aDualFreeEquiv A n).symm
  let ι : ADual A P →ₗ[Aᵐᵒᵖ] ADual A (Fin n → A) :=
    aDualMap A ((LinearMap.fst A P Q).comp e.symm.toLinearMap)
  let π : ADual A (Fin n → A) →ₗ[Aᵐᵒᵖ] ADual A P :=
    aDualMap A (e.toLinearMap.comp (LinearMap.inl A P Q))
  exact Module.Projective.of_lifting_property fun {E F} _ _ _ _ f g hf => by
    obtain ⟨w, hw⟩ := Module.projective_lifting_property f (g.comp π) hf
    refine ⟨w.comp ι, LinearMap.ext fun φ => ?_⟩
    have h1 := LinearMap.congr_fun hw (ι φ)
    have h2 : π (ι φ) = φ := ADual.ext fun p => by
      change φ.val ((e.symm (e (p, 0))).1) = φ.val p; rw [e.symm_apply_apply]
    simpa [h2] using h1

include K in
/-- Reflexivity of `ADual A` on finitely generated projective modules: every `Aᵐᵒᵖ`-linear map
`ADual A P₀ →ₗ[Aᵐᵒᵖ] ADual A P₁` is uniquely of the form `aDualMap A u`. -/
lemma aDual_full_faithful {P₁ P₀ : Type u}
    [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁] [Module.Projective A P₁]
    [AddCommGroup P₀] [Module A P₀] [Module.Finite A P₀] [Module.Projective A P₀] :
    Function.Bijective (aDualMap A (P₁ := P₁) (P₀ := P₀)) := by
  obtain ⟨n₁, Q₁, _, _, _, ⟨e₁⟩⟩ := exists_retract_free_of_fg_proj K A P₁
  obtain ⟨n₀, Q₀, _, _, _, ⟨e₀⟩⟩ := exists_retract_free_of_fg_proj K A P₀
  let i₁ : P₁ →ₗ[A] Fin n₁ → A := e₁.toLinearMap.comp (LinearMap.inl A P₁ Q₁)
  let r₁ : (Fin n₁ → A) →ₗ[A] P₁ := (LinearMap.fst A P₁ Q₁).comp e₁.symm.toLinearMap
  let i₀ : P₀ →ₗ[A] Fin n₀ → A := e₀.toLinearMap.comp (LinearMap.inl A P₀ Q₀)
  let r₀ : (Fin n₀ → A) →ₗ[A] P₀ := (LinearMap.fst A P₀ Q₀).comp e₀.symm.toLinearMap
  have hri₁ : r₁.comp i₁ = LinearMap.id := LinearMap.ext fun p => by
    change (e₁.symm (e₁ (p, 0))).1 = p; rw [e₁.symm_apply_apply]
  have hri₀ : r₀.comp i₀ = LinearMap.id := LinearMap.ext fun p => by
    change (e₀.symm (e₀ (p, 0))).1 = p; rw [e₀.symm_apply_apply]
  have hfree : Function.Bijective
      (aDualMap A (P₁ := Fin n₁ → A) (P₀ := Fin n₀ → A)) := by
    let proj₀ : Fin n₀ → ADual A (Fin n₀ → A) := fun j =>
      ⟨{ toFun := fun y => y j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }⟩
    refine ⟨fun u v huv => LinearMap.ext fun x => funext fun j => ?_, fun α => ?_⟩
    · exact congr_arg (fun φ : ADual A (Fin n₁ → A) => φ.val x)
        (LinearMap.congr_fun huv (proj₀ j))
    · refine ⟨{ toFun := fun x j => (α (proj₀ j)).val x
                map_add' := fun x y => funext fun j => (α (proj₀ j)).val.map_add x y
                map_smul' := fun a x => funext fun j => (α (proj₀ j)).val.map_smul a x },
        LinearMap.ext fun φ => ADual.ext fun x => ?_⟩
      have hφ : φ = ∑ j : Fin n₀, MulOpposite.op (φ.val (Pi.single j 1)) • proj₀ j := by
        apply ADual.ext; intro y
        have hsum : (∑ j : Fin n₀, MulOpposite.op (φ.val (Pi.single j 1)) • proj₀ j).val y =
            ∑ j : Fin n₀, y j * φ.val (Pi.single j 1) := by
          induction (Finset.univ : Finset (Fin n₀)) using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact congr_arg₂ (· + ·) rfl ih
        rw [hsum]
        have h1 : ∀ j : Fin n₀, y j * φ.val (Pi.single j 1) = φ.val (Pi.single j (y j)) :=
          fun j => by
            have : Pi.single j (y j) =
                y j • Pi.single (M := fun _ : Fin n₀ => A) j (1 : A) := by
              ext l; by_cases h : l = j
              · subst h; simp
              · simp [Pi.single_eq_of_ne h]
            rw [this, φ.val.map_smul]; rfl
        simp_rw [h1, ← map_sum, Finset.univ_sum_single]
      have hαsum : (α φ).val x =
          ∑ j : Fin n₀, (α (proj₀ j)).val x * φ.val (Pi.single j 1) := by
        conv_lhs => rw [hφ, map_sum]
        induction (Finset.univ : Finset (Fin n₀)) using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, α.map_smul]
          exact congr_arg₂ (· + ·) rfl ih
      change φ.val (fun j => (α (proj₀ j)).val x) = (α φ).val x
      rw [hαsum]
      conv_lhs => rw [hφ]
      induction (Finset.univ : Finset (Fin n₀)) using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact congr_arg₂ (· + ·) rfl ih
  refine ⟨fun u v huv => ?_, fun α => ?_⟩
  · have h1 : aDualMap A (i₀.comp (u.comp r₁)) = aDualMap A (i₀.comp (v.comp r₁)) :=
      LinearMap.ext fun φ => by
        change aDualMap A r₁ (aDualMap A u (aDualMap A i₀ φ)) =
          aDualMap A r₁ (aDualMap A v (aDualMap A i₀ φ))
        rw [huv]
    have h2 := hfree.1 h1
    ext p
    have h3 : r₀ (i₀ (u (r₁ (i₁ p)))) = r₀ (i₀ (v (r₁ (i₁ p)))) :=
      congr_arg r₀ (LinearMap.congr_fun h2 (i₁ p))
    have hr1p : r₁ (i₁ p) = p := LinearMap.congr_fun hri₁ p
    rw [hr1p] at h3
    have hlu : r₀ (i₀ (u p)) = u p := LinearMap.congr_fun hri₀ (u p)
    have hlv : r₀ (i₀ (v p)) = v p := LinearMap.congr_fun hri₀ (v p)
    rwa [hlu, hlv] at h3
  · obtain ⟨w, hw⟩ := hfree.2 ((aDualMap A r₁).comp (α.comp (aDualMap A i₀)))
    refine ⟨r₀.comp (w.comp i₁), LinearMap.ext fun φ => ?_⟩
    have hwφ := LinearMap.congr_fun hw (aDualMap A r₀ φ)
    have hr0i0 : aDualMap A i₀ (aDualMap A r₀ φ) = φ :=
      ADual.ext fun p => congr_arg φ.val (LinearMap.congr_fun hri₀ p)
    change aDualMap A i₁ (aDualMap A w (aDualMap A r₀ φ)) = α φ
    rw [hwφ]
    change aDualMap A i₁ (aDualMap A r₁ (α (aDualMap A i₀ (aDualMap A r₀ φ)))) = α φ
    rw [hr0i0]
    exact ADual.ext fun p => congr_arg (α φ).val (LinearMap.congr_fun hri₁ p)

/-- The Nakayama functor `ν(P) = D(Hom_A(P, A))` on left `A`-modules. -/
abbrev Nak (P : Type u) [AddCommGroup P] [Module A P] : Type u :=
  OpDual K A (ADual A P)

/-- Functorial action of `Nak K A` on `A`-linear maps. -/
def nakMap {P₁ P₀ : Type u} [AddCommGroup P₁] [Module A P₁] [AddCommGroup P₀] [Module A P₀]
    (p : P₁ →ₗ[A] P₀) : Nak K A P₁ →ₗ[A] Nak K A P₀ :=
  opDualMap K A (aDualMap A p)

/-- The Nakayama pairing `D(Hom_A(P, Z)) → Hom_A(Z, ν P)`. -/
def nakPair (P Z : Type u) [AddCommGroup P] [Module A P] [AddCommGroup Z] [Module A Z]
    (Λ : HomK A P Z →ₗ[K] K) : Z →ₗ[A] Nak K A P :=
  letI := kMod K Aᵐᵒᵖ (ADual A P)
  { toFun := fun z =>
      ⟨{ toFun := fun φ => Λ
           ⟨{ toFun := fun p => φ.val p • z
              map_add' := fun p₁ p₂ => by rw [φ.val.map_add, add_smul]
              map_smul' := fun a p => by
                rw [φ.val.map_smul]; exact mul_smul a (φ.val p) z }⟩
         map_add' := fun φ₁ φ₂ => by
           rw [← Λ.map_add]; congr 1; exact HomK.ext fun p => add_smul (φ₁.val p) (φ₂.val p) z
         map_smul' := fun c φ => by
           change Λ _ = c • Λ _
           rw [← Λ.map_smul]; congr 1; apply HomK.ext; intro p
           change (φ.val p * algebraMap K A c) • z = algebraMap K A c • (φ.val p • z)
           rw [← Algebra.commutes, mul_smul] }⟩
    map_add' := fun z₁ z₂ => OpDual.ext fun φ => by
      change Λ _ = Λ _ + Λ _
      rw [← Λ.map_add]; congr 1; exact HomK.ext fun p => smul_add (φ.val p) z₁ z₂
    map_smul' := fun a z => OpDual.ext fun φ => by
      dsimp only [RingHom.id_apply]
      exact congr_arg Λ (HomK.ext fun p => (mul_smul (φ.val p) a z).symm) }

omit [Module.Finite K A] in
def homPrecomp {P₁ P₀ Z : Type u}
    [AddCommGroup P₁] [Module A P₁] [AddCommGroup P₀] [Module A P₀]
    [AddCommGroup Z] [Module A Z] (p : P₁ →ₗ[A] P₀) : HomK A P₀ Z →ₗ[K] HomK A P₁ Z where
  toFun α := ⟨α.val.comp p⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Module.Finite K A] in
def homPostcomp {P Z₁ Z₂ : Type u}
    [AddCommGroup P] [Module A P] [AddCommGroup Z₁] [Module A Z₁]
    [AddCommGroup Z₂] [Module A Z₂] (h : Z₁ →ₗ[A] Z₂) : HomK A P Z₁ →ₗ[K] HomK A P Z₂ where
  toFun α := ⟨h.comp α.val⟩
  map_add' α β := HomK.ext fun p => h.map_add (α.val p) (β.val p)
  map_smul' c α := HomK.ext fun p => h.map_smul (algebraMap K A c) (α.val p)

omit [Module.Finite K A] in
lemma nakPair_nat_left {P₁ P₀ Z : Type u}
    [AddCommGroup P₁] [Module A P₁] [AddCommGroup P₀] [Module A P₀]
    [AddCommGroup Z] [Module A Z] (p : P₁ →ₗ[A] P₀) (Λ : HomK A P₁ Z →ₗ[K] K) :
    (nakMap K A p).comp (nakPair K A P₁ Z Λ) =
      nakPair K A P₀ Z (Λ.comp (homPrecomp K A p)) :=
  rfl

omit [Module.Finite K A] in
lemma nakPair_nat_right {P Z₁ Z₂ : Type u}
    [AddCommGroup P] [Module A P] [AddCommGroup Z₁] [Module A Z₁]
    [AddCommGroup Z₂] [Module A Z₂] (h : Z₁ →ₗ[A] Z₂) (Λ : HomK A P Z₂ →ₗ[K] K) :
    (nakPair K A P Z₂ Λ).comp h =
      nakPair K A P Z₁ (Λ.comp (homPostcomp K A h)) :=
  LinearMap.ext fun z => OpDual.ext fun φ =>
    congr_arg Λ (HomK.ext fun p => by
      change φ.val p • h z = h (φ.val p • z)
      exact (h.map_smul (φ.val p) z).symm)

/-- For finitely generated projective `P`, `nakPair K A P Z` is a bijection
`(HomK A P Z →ₗ[K] K) ≃ (Z →ₗ[A] Nak K A P)`. -/
lemma nakPair_bijective (P Z : Type u) [AddCommGroup P] [Module A P] [Module.Finite A P]
    [Module.Projective A P] [AddCommGroup Z] [Module A Z] :
    Function.Bijective (nakPair K A P Z) := by
  have hfree : ∀ n : ℕ, Function.Bijective (nakPair K A (Fin n → A) Z) := fun n => by
    let proj : Fin n → ADual A (Fin n → A) := fun k =>
      ⟨{ toFun := fun x => x k, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }⟩
    let inv : (Z →ₗ[A] Nak K A (Fin n → A)) → (HomK A (Fin n → A) Z →ₗ[K] K) := fun ψ =>
      { toFun := fun α => ∑ k : Fin n, (ψ (α.val (Pi.single k 1))).val (proj k)
        map_add' := fun α β => by
          simp only [show ∀ x, (α + β).val x = α.val x + β.val x from fun _ => rfl, map_add]
          change (∑ k : Fin n, ((ψ (α.val (Pi.single k 1))).val (proj k) +
            (ψ (β.val (Pi.single k 1))).val (proj k))) = _
          exact Finset.sum_add_distrib
        map_smul' := fun c α => by
          rw [smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          change (ψ (algebraMap K A c • α.val (Pi.single k 1))).val (proj k) =
            c * (ψ (α.val (Pi.single k 1))).val (proj k)
          rw [ψ.map_smul]
          let _ := kMod K Aᵐᵒᵖ (ADual A (Fin n → A))
          exact (ψ (α.val (Pi.single k 1))).val.map_smul c (proj k) }
    have hli : Function.LeftInverse inv (nakPair K A (Fin n → A) Z) := fun Λ =>
      LinearMap.ext fun α => by
        change (∑ k : Fin n, Λ _) = Λ α
        rw [← map_sum]; congr 1; apply HomK.ext; intro x
        have hsum : (∑ k : Fin n,
            (⟨{ toFun := fun p : Fin n → A => (proj k).val p • α.val (Pi.single k 1)
                map_add' := fun y₁ y₂ => add_smul (y₁ k) (y₂ k) _
                map_smul' := fun a y => mul_smul a (y k) _ }⟩ : HomK A (Fin n → A) Z)).val x =
            ∑ k : Fin n, x k • α.val (Pi.single k 1) := by
          induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact congr_arg₂ (· + ·) rfl ih
        rw [hsum]
        have h1 : ∀ k : Fin n, x k • α.val (Pi.single k 1) = α.val (Pi.single k (x k)) :=
          fun k => by
            rw [← α.val.map_smul]; congr 1; ext j
            by_cases h : j = k
            · subst h; simp
            · simp [Pi.single_eq_of_ne h]
        simp_rw [h1, ← map_sum, Finset.univ_sum_single]
    have hri : Function.RightInverse inv (nakPair K A (Fin n → A) Z) := fun ψ =>
      LinearMap.ext fun z => OpDual.ext fun φ => by
        change (∑ k : Fin n, (ψ (φ.val (Pi.single k 1) • z)).val (proj k)) = (ψ z).val φ
        have h1 : ∀ k : Fin n, (ψ (φ.val (Pi.single k 1) • z)).val (proj k) =
            (ψ z).val (MulOpposite.op (φ.val (Pi.single k 1)) • proj k) := fun k => by
          rw [ψ.map_smul]; rfl
        simp_rw [h1, ← map_sum]; congr 1; apply ADual.ext; intro x
        have hsum : (∑ k : Fin n, MulOpposite.op (φ.val (Pi.single k 1)) • proj k).val x =
            ∑ k : Fin n, x k * φ.val (Pi.single k 1) := by
          induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact congr_arg₂ (· + ·) rfl ih
        rw [hsum]
        have h2 : ∀ k : Fin n, x k * φ.val (Pi.single k 1) = φ.val (Pi.single k (x k)) :=
          fun k => by
            have : Pi.single k (x k) =
                x k • Pi.single (M := fun _ : Fin n => A) k (1 : A) := by
              ext j; by_cases h : j = k
              · subst h; simp
              · simp [Pi.single_eq_of_ne h]
            rw [this, φ.val.map_smul]; rfl
        simp_rw [h2, ← map_sum, Finset.univ_sum_single]
    exact ⟨hli.injective, hri.surjective⟩
  obtain ⟨n, Q, _, _, _, ⟨e⟩⟩ := exists_retract_free_of_fg_proj K A P
  let i : P →ₗ[A] Fin n → A := e.toLinearMap.comp (LinearMap.inl A P Q)
  let r : (Fin n → A) →ₗ[A] P := (LinearMap.fst A P Q).comp e.symm.toLinearMap
  have hri : r.comp i = LinearMap.id := LinearMap.ext fun p => by
    change (e.symm (e (p, 0))).1 = p; rw [e.symm_apply_apply]
  let preI : HomK A (Fin n → A) Z →ₗ[K] HomK A P Z :=
    { toFun := fun α => ⟨α.val.comp i⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let preR : HomK A P Z →ₗ[K] HomK A (Fin n → A) Z :=
    { toFun := fun α => ⟨α.val.comp r⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine ⟨fun Λ₁ Λ₂ h => ?_, fun ψ => ?_⟩
  · have h1 : nakPair K A (Fin n → A) Z (Λ₁.comp preI) =
        nakPair K A (Fin n → A) Z (Λ₂.comp preI) := by
      change (nakMap K A i).comp (nakPair K A P Z Λ₁) = (nakMap K A i).comp (nakPair K A P Z Λ₂)
      rw [h]
    have h2 := (hfree n).1 h1
    ext α
    have h3 := LinearMap.congr_fun h2 (preR α)
    have h4 : preI (preR α) = α := HomK.ext fun p =>
      congr_arg α.val (LinearMap.congr_fun hri p)
    change (Λ₁.comp preI) (preR α) = (Λ₂.comp preI) (preR α) at h3
    simpa [h4] using h3
  · obtain ⟨ΛF, hΛF⟩ := (hfree n).2 ((nakMap K A i).comp ψ)
    refine ⟨ΛF.comp preR, ?_⟩
    change (nakMap K A r).comp (nakPair K A (Fin n → A) Z ΛF) = ψ
    rw [hΛF]
    ext z; apply OpDual.ext; intro φ
    exact congr_arg (ψ z).val (ADual.ext fun p => congr_arg φ.val (LinearMap.congr_fun hri p))

/-- An Auslander-Reiten (almost split) sequence `0 → L →^f E →^g N → 0` of finitely generated
left `A`-modules. -/
def IsAlmostSplit {L E N : Type u}
    [AddCommGroup L] [Module A L] [Module.Finite A L]
    [AddCommGroup E] [Module A E] [Module.Finite A E]
    [AddCommGroup N] [Module A N] [Module.Finite A N]
    (f : L →ₗ[A] E) (g : E →ₗ[A] N) : Prop :=
  IsIndecomposable A L ∧ IsIndecomposable A N ∧
    Function.Injective f ∧ Function.Surjective g ∧ LinearMap.ker g = LinearMap.range f ∧
    ¬ (∃ s : N →ₗ[A] E, g.comp s = LinearMap.id) ∧
    ∀ (Z : Type u) [AddCommGroup Z] [Module A Z] [Module.Finite A Z] (h : Z →ₗ[A] N),
      ¬ (∃ s : N →ₗ[A] Z, h.comp s = LinearMap.id) → ∃ u : Z →ₗ[A] E, g.comp u = h

omit [Field K] [Algebra K A] [Module.Finite K A] in
lemma not_split_mono_of_not_split_epi {L E N : Type u}
    [AddCommGroup L] [Module A L] [AddCommGroup E] [Module A E] [AddCommGroup N] [Module A N]
    {f : L →ₗ[A] E} {g : E →ₗ[A] N}
    (hg : Function.Surjective g) (hex : LinearMap.ker g = LinearMap.range f)
    (hns : ¬ ∃ s : N →ₗ[A] E, g.comp s = LinearMap.id) :
    ¬ ∃ r : E →ₗ[A] L, r.comp f = LinearMap.id := by
  rintro ⟨r, hr⟩
  apply hns
  classical
  let s : N →ₗ[A] E :=
    { toFun := fun n =>
        let e := Classical.choose (hg n)
        e - f (r e)
      map_add' := fun n₁ n₂ => by
        let e₁ := Classical.choose (hg n₁)
        let e₂ := Classical.choose (hg n₂)
        let e₃ := Classical.choose (hg (n₁ + n₂))
        have hk : e₃ - (e₁ + e₂) ∈ LinearMap.range f := by
          rw [← hex]; change g _ = 0
          rw [map_sub, map_add, Classical.choose_spec (hg n₁), Classical.choose_spec (hg n₂),
            Classical.choose_spec (hg (n₁ + n₂)), sub_self]
        rcases hk with ⟨l, hl⟩
        have hrl : f (r (e₃ - (e₁ + e₂))) = e₃ - (e₁ + e₂) := by
          rw [← hl]; exact congr_arg f (LinearMap.congr_fun hr l)
        rw [map_sub, map_sub, map_add, map_add] at hrl
        change e₃ - f (r e₃) = (e₁ - f (r e₁)) + (e₂ - f (r e₂))
        exact eq_of_sub_eq_zero (by
          have h0 : e₃ - f (r e₃) - (e₁ - f (r e₁) + (e₂ - f (r e₂))) =
              -(f (r e₃) - (f (r e₁) + f (r e₂)) - (e₃ - (e₁ + e₂))) := by abel
          rw [h0, sub_eq_zero.mpr hrl, neg_zero])
      map_smul' := fun a n => by
        let e₁ := Classical.choose (hg n)
        let e₂ := Classical.choose (hg (a • n))
        have hk : e₂ - a • e₁ ∈ LinearMap.range f := by
          rw [← hex]; change g _ = 0
          rw [map_sub, map_smul, Classical.choose_spec (hg n), Classical.choose_spec (hg (a • n)),
            sub_self]
        rcases hk with ⟨l, hl⟩
        have hrl : f (r (e₂ - a • e₁)) = e₂ - a • e₁ := by
          rw [← hl]; exact congr_arg f (LinearMap.congr_fun hr l)
        rw [map_sub, map_sub, map_smul, map_smul] at hrl
        change e₂ - f (r e₂) = a • (e₁ - f (r e₁))
        rw [smul_sub]
        exact eq_of_sub_eq_zero (by
          have h0 : e₂ - f (r e₂) - (a • e₁ - a • f (r e₁)) =
              -(f (r e₂) - a • f (r e₁) - (e₂ - a • e₁)) := by abel
          rw [h0, sub_eq_zero.mpr hrl, neg_zero]) }
  refine ⟨s, LinearMap.ext fun n => ?_⟩
  have hgf : g (f (r (Classical.choose (hg n)))) = 0 := by
    change f _ ∈ LinearMap.ker g; rw [hex]; exact ⟨_, rfl⟩
  change g (Classical.choose (hg n) - f (r (Classical.choose (hg n)))) = n
  rw [map_sub, hgf, sub_zero, Classical.choose_spec (hg n)]

omit [Field K] [Algebra K A] [Module.Finite K A] in
lemma not_split_epi_of_not_split_mono {L E N : Type u}
    [AddCommGroup L] [Module A L] [AddCommGroup E] [Module A E] [AddCommGroup N] [Module A N]
    {f : L →ₗ[A] E} {g : E →ₗ[A] N}
    (hf : Function.Injective f) (hex : LinearMap.ker g = LinearMap.range f)
    (hns : ¬ ∃ r : E →ₗ[A] L, r.comp f = LinearMap.id) :
    ¬ ∃ s : N →ₗ[A] E, g.comp s = LinearMap.id := by
  rintro ⟨s, hs⟩
  obtain ⟨r, hr⟩ := lift_range A hf (LinearMap.id - s.comp g) fun e => by
    rw [← hex]; change g (e - s (g e)) = 0
    rw [map_sub, show g (s (g e)) = g e from LinearMap.congr_fun hs (g e), sub_self]
  refine hns ⟨r, LinearMap.ext fun l => hf ?_⟩
  have hgf : g (f l) = 0 := by change f l ∈ LinearMap.ker g; rw [hex]; exact ⟨l, rfl⟩
  change (f.comp r) (f l) = f l; rw [hr]
  change f l - s (g (f l)) = f l; rw [hgf, map_zero, sub_zero]

include K in
/-- Every right-almost-split exact sequence with indecomposable left term is also left-almost-split
(by pushout and Fitting locality of `End_A(L)`). -/
lemma isAlmostSplit_left_lift {L E N : Type u}
    [AddCommGroup L] [Module A L] [Module.Finite A L]
    [AddCommGroup E] [Module A E] [Module.Finite A E]
    [AddCommGroup N] [Module A N] [Module.Finite A N]
    {f : L →ₗ[A] E} {g : E →ₗ[A] N} (has : IsAlmostSplit A f g)
    {Z : Type u} [AddCommGroup Z] [Module A Z] [Module.Finite A Z] (h : L →ₗ[A] Z)
    (hns : ¬ ∃ r : Z →ₗ[A] L, r.comp h = LinearMap.id) :
    ∃ v : E →ₗ[A] Z, v.comp f = h := by
  rcases has with ⟨hL, _, hf, hg, hex, hnsE, hrlift⟩
  classical
  let δ : L →ₗ[A] Z × E :=
    { toFun := fun l => (h l, -f l)
      map_add' := fun a b => Prod.ext (h.map_add a b) (by
        change -f (a + b) = -f a + -f b; rw [map_add]; abel)
      map_smul' := fun c a => Prod.ext (h.map_smul c a) (by
        change -f (c • a) = c • -f a; rw [map_smul, smul_neg]) }
  let D := LinearMap.range δ
  let P := (Z × E) ⧸ D
  have _ : Module.Finite A (Z × E) := finite_prod A Z E
  have _ : Module.Finite A P :=
    Module.Finite.of_surjective D.mkQ (Submodule.Quotient.mk_surjective D)
  let mkZ : Z →ₗ[A] P := D.mkQ.comp (LinearMap.inl A Z E)
  let mkE : E →ₗ[A] P := D.mkQ.comp (LinearMap.inr A Z E)
  have hcomm : mkE.comp f = mkZ.comp h := LinearMap.ext fun l => by
    apply eq_of_sub_eq_zero
    have hD : (h l, -f l) ∈ D := ⟨l, rfl⟩
    have h0 : D.mkQ (h l, -f l) = 0 := by
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero D).mpr hD]
    have hsp : ((0 : Z), f l) - (h l, (0 : E)) = -((h l, -f l)) := by ext <;> simp
    change D.mkQ (0, f l) - D.mkQ (h l, 0) = 0
    rw [← map_sub, hsp, map_neg, h0, neg_zero]
  have hmkZ_inj : Function.Injective mkZ := fun z₁ z₂ hz => by
    have hD : (z₁ - z₂, (0 : E)) ∈ D := (Submodule.Quotient.mk_eq_zero D).mp (by
      rw [← Submodule.mkQ_apply]
      have hsp : (z₁ - z₂, (0 : E)) = (z₁, 0) - (z₂, 0) := by ext <;> simp
      rw [hsp, map_sub]; exact sub_eq_zero.mpr hz)
    rcases hD with ⟨l, hl⟩
    have hl0 : l = 0 := hf (by rw [map_zero]; exact neg_eq_zero.mp (congr_arg Prod.snd hl))
    have hhl : h l = z₁ - z₂ := congr_arg Prod.fst hl
    have hz0 : z₁ - z₂ = 0 := by rw [← hhl, hl0, map_zero]
    exact sub_eq_zero.mp hz0
  let gP : P →ₗ[A] N := Submodule.liftQ D (g.comp (LinearMap.snd A Z E)) (by
    rintro _ ⟨l, rfl⟩
    change g (-f l) = 0; rw [map_neg]
    have : g (f l) = 0 := by change f l ∈ LinearMap.ker g; rw [hex]; exact ⟨l, rfl⟩
    rw [this, neg_zero])
  have hkerP : LinearMap.ker gP = LinearMap.range mkZ := by
    refine le_antisymm ?_ ?_
    · intro q hq
      obtain ⟨⟨z, e⟩, rfl⟩ := Submodule.Quotient.mk_surjective D q
      have hge : e ∈ LinearMap.range f := by rw [← hex]; exact hq
      rcases hge with ⟨l, rfl⟩
      refine ⟨z + h l, ?_⟩
      apply eq_of_sub_eq_zero
      change D.mkQ (z + h l, 0) - D.mkQ (z, f l) = 0
      rw [← map_sub]
      have hsp : (z + h l, (0 : E)) - (z, f l) = (h l, -f l) := by ext <;> simp
      rw [hsp, Submodule.mkQ_apply]
      exact (Submodule.Quotient.mk_eq_zero D).mpr ⟨l, rfl⟩
    · rintro _ ⟨z, rfl⟩; exact g.map_zero
  by_cases hsp : ∃ s : N →ₗ[A] P, gP.comp s = LinearMap.id
  · by_contra hnov
    refine not_split_epi_of_not_split_mono A hmkZ_inj hkerP (fun ⟨rP, hrP⟩ => hnov ?_) hsp
    exact ⟨rP.comp mkE, by
      rw [LinearMap.comp_assoc, hcomm, ← LinearMap.comp_assoc, hrP, LinearMap.id_comp]⟩
  · exfalso
    obtain ⟨t, ht⟩ := hrlift P gP hsp
    obtain ⟨α, hα⟩ := lift_range A hf (t.comp (mkE.comp f)) fun l => by
      rw [← hex]; change (g.comp t) (mkE (f l)) = 0; rw [ht]
      change f l ∈ LinearMap.ker g; rw [hex]; exact ⟨l, rfl⟩
    rcases isUnit_or_isUnit_one_sub_end K A hL α with hu | hu1
    · obtain ⟨w, hw⟩ := lift_range A hf (t.comp mkZ) fun z => by
        rw [← hex]; change (g.comp t) (mkZ z) = 0; rw [ht]; exact g.map_zero
      have hwh : w.comp h = α := LinearMap.ext fun l => hf (by
        change (f.comp w) (h l) = (f.comp α) l
        rw [hw, hα]; exact congr_arg t (LinearMap.congr_fun hcomm.symm l))
      let eα := LinearEquiv.ofBijective α ((isUnit_end_iff A α).mp hu)
      exact hns ⟨eα.symm.toLinearMap.comp w, LinearMap.ext fun l => by
        change eα.symm ((w.comp h) l) = l; rw [hwh]; exact eα.symm_apply_apply l⟩
    · obtain ⟨w, hw⟩ := lift_range A hf (LinearMap.id - t.comp mkE) fun e => by
        rw [← hex]; change g (e - (t.comp mkE) e) = 0
        rw [map_sub, show g ((t.comp mkE) e) = (g.comp t) (mkE e) from rfl, ht]
        exact sub_self (g e)
      have hwf : w.comp f = 1 - α := LinearMap.ext fun l => hf (by
        have h1 : f (w (f l)) = f l - t (mkE (f l)) := LinearMap.congr_fun hw (f l)
        have h2 : f (α l) = t (mkE (f l)) := LinearMap.congr_fun hα l
        change f (w (f l)) = f (l - α l)
        rw [map_sub, h1, h2])
      let e1 := LinearEquiv.ofBijective (1 - α) ((isUnit_end_iff A (1 - α)).mp hu1)
      exact not_split_mono_of_not_split_epi A hg hex hnsE
        ⟨e1.symm.toLinearMap.comp w, LinearMap.ext fun l => by
          change e1.symm ((w.comp f) l) = l; rw [hwf]; exact e1.symm_apply_apply l⟩

include K in
/-- Existence of an almost split sequence ending in any finitely generated indecomposable
non-projective left `A`-module `N` (valid over every finite-dimensional `K`-algebra `A`). -/
lemma exists_almostSplit_ending {N : Type u} [AddCommGroup N] [Module A N] [Module.Finite A N]
    (hN : IsIndecomposable A N) (hnp : ¬ Module.Projective A N) :
    ∃ (L E : Type u) (_ : AddCommGroup L) (_ : Module A L) (_ : Module.Finite A L)
      (_ : AddCommGroup E) (_ : Module A E) (_ : Module.Finite A E)
      (f : L →ₗ[A] E) (g : E →ₗ[A] N), IsAlmostSplit A f g := by
  classical
  have _ : Nontrivial N := hN.1
  let P₀ := projCov K A N
  have _ : Module.Finite A P₀ := projCovFin K A N
  have _ : Module.Projective A P₀ := projCovProj K A N
  let π₀ : P₀ →ₗ[A] N := projCovMap K A N
  have hπ₀ : Function.Surjective π₀ := projCovMap_surj K A N
  have hk₀ : LinearMap.ker π₀ ≤ jacSub A P₀ := projCovMap_ker_le K A N
  let K₀ := omega K A N
  have _ : Module.Finite A K₀ := omegaFin K A N
  let P₁ := projCov K A K₀
  have _ : Module.Finite A P₁ := projCovFin K A K₀
  have _ : Module.Projective A P₁ := projCovProj K A K₀
  let π₁ : P₁ →ₗ[A] K₀ := projCovMap K A K₀
  have hπ₁ : Function.Surjective π₁ := projCovMap_surj K A K₀
  have hk₁ : LinearMap.ker π₁ ≤ jacSub A P₁ := projCovMap_ker_le K A K₀
  let p : P₁ →ₗ[A] P₀ := (omegaSub K A N).comp π₁
  have hexp : LinearMap.ker π₀ = LinearMap.range p := by
    refine le_antisymm (fun x hx => ?_) ?_
    · obtain ⟨y, hy⟩ := hπ₁ ⟨x, hx⟩
      exact ⟨y, congr_arg Subtype.val hy⟩
    · rintro _ ⟨y, rfl⟩; exact (π₁ y).2
  -- The radical (non-units) of `End_A(N)` as a `K`-subspace of `HomK A N N`.
  let rad : Submodule K (HomK A N N) :=
    { carrier := {w | ¬ IsUnit (w.val : Module.End A N)}
      zero_mem' := fun hu => by
        obtain ⟨x, hx⟩ := exists_ne (0 : N)
        obtain ⟨y, hy⟩ := ((isUnit_end_iff A (0 : Module.End A N)).mp hu).2 x
        exact hx hy.symm
      add_mem' := fun {w₁ w₂} hw₁ hw₂ hu => by
        obtain ⟨u, hu⟩ := hu
        have hsum : u.inv * w₁.val + u.inv * w₂.val = (1 : Module.End A N) := by
          rw [← mul_add]
          have hw : w₁.val + w₂.val = u.val := hu.symm
          rw [hw]; exact u.inv_val
        rcases isUnit_or_isUnit_one_sub_end K A hN (u.inv * w₁.val) with h1 | h2
        · have hinj : Function.Injective w₁.val := fun a b hab =>
            ((isUnit_end_iff A _).mp h1).1 (show u.inv (w₁.val a) = u.inv (w₁.val b) by rw [hab])
          exact hw₁ ((isUnit_end_iff A w₁.val).mpr
            (bijective_of_injective_of_kdim_eq K A hinj rfl))
        · have heq : 1 - u.inv * w₁.val = u.inv * w₂.val :=
            eq_of_sub_eq_zero (by rw [← hsum]; abel)
          rw [heq] at h2
          have hinj : Function.Injective w₂.val := fun a b hab =>
            ((isUnit_end_iff A _).mp h2).1 (show u.inv (w₂.val a) = u.inv (w₂.val b) by rw [hab])
          exact hw₂ ((isUnit_end_iff A w₂.val).mpr
            (bijective_of_injective_of_kdim_eq K A hinj rfl))
      smul_mem' := fun c w hw hu => by
        by_cases hc : c = 0
        · subst hc; rw [zero_smul] at hu
          obtain ⟨x, hx⟩ := exists_ne (0 : N)
          obtain ⟨y, hy⟩ := ((isUnit_end_iff A (0 : Module.End A N)).mp hu).2 x
          exact hx hy.symm
        · have hinj : Function.Injective w.val := fun a b hab => by
            have h1 : (c • w).val a = (c • w).val b :=
              congr_arg (algebraMap K A c • ·) hab
            exact ((isUnit_end_iff A (c • w).val).mp hu).1 h1
          exact hw ((isUnit_end_iff A w.val).mpr
            (bijective_of_injective_of_kdim_eq K A hinj rfl)) }
  have h1not : (⟨LinearMap.id⟩ : HomK A N N) ∉ rad := fun h => h isUnit_one
  have h1q : rad.mkQ ⟨LinearMap.id⟩ ≠ 0 := fun h =>
    h1not ((Submodule.Quotient.mk_eq_zero rad).mp h)
  obtain ⟨lamQ, hlamQ⟩ := exists_kDual_ne_zero K h1q
  let lam : HomK A N N →ₗ[K] K := lamQ.comp rad.mkQ
  have hlam1 : lam ⟨LinearMap.id⟩ ≠ 0 := hlamQ
  have hlam_nu : ∀ w : Module.End A N, ¬ IsUnit w → lam ⟨w⟩ = 0 := fun w hw => by
    change lamQ (rad.mkQ ⟨w⟩) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero rad).mpr hw, map_zero]
  -- Extend `lam` along `(- ∘ π₀) : HomK A N N ↪ HomK A P₀ N` to `Λ : HomK A P₀ N →ₗ[K] K`.
  let ι₀ : HomK A N N →ₗ[K] HomK A P₀ N :=
    { toFun := fun w => ⟨w.val.comp π₀⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => HomK.ext fun _ => rfl }
  have hι₀ : Function.Injective ι₀ := fun w₁ w₂ h => HomK.ext fun x => by
    obtain ⟨p₀, rfl⟩ := hπ₀ x
    exact congr_arg (fun α : HomK A P₀ N => α.val p₀) h
  obtain ⟨fW, hfW⟩ := lift_range K hι₀ (LinearMap.range ι₀).subtype (fun α => α.2)
  obtain ⟨Λ, hΛ⟩ := exists_kDual_extend K (LinearMap.range ι₀) (lam.comp fW)
  have hΛeq : ∀ w : Module.End A N, Λ ⟨w.comp π₀⟩ = lam ⟨w⟩ := fun w =>
    (LinearMap.congr_fun hΛ ⟨ι₀ ⟨w⟩, ⟨⟨w⟩, rfl⟩⟩).trans
      (congr_arg lam (hι₀ (LinearMap.congr_fun hfW ⟨ι₀ ⟨w⟩, ⟨⟨w⟩, rfl⟩⟩)))
  -- Pullback of `nakMap K A p : Nak K A P₁ → Nak K A P₀` along `ψ = nakPair K A P₀ N Λ`.
  have _ : Module.Finite Aᵐᵒᵖ (ADual A P₀) := aDual_finite K A P₀
  have _ : Module.Finite Aᵐᵒᵖ (ADual A P₁) := aDual_finite K A P₁
  have _ : Module.Finite A (Nak K A P₀) := opDual_finite K A (ADual A P₀)
  have _ : Module.Finite A (Nak K A P₁) := opDual_finite K A (ADual A P₁)
  let ψ : N →ₗ[A] Nak K A P₀ := nakPair K A P₀ N Λ
  let νp : Nak K A P₁ →ₗ[A] Nak K A P₀ := nakMap K A p
  let L := LinearMap.ker νp
  have _ : Module.Finite A L := finite_sub K A (Nak K A P₁) L
  let diff : (Nak K A P₁ × N) →ₗ[A] Nak K A P₀ :=
    νp.comp (LinearMap.fst A _ N) - ψ.comp (LinearMap.snd A _ N)
  let E := LinearMap.ker diff
  have _ : Module.Finite A (Nak K A P₁ × N) := finite_prod A (Nak K A P₁) N
  have _ : Module.Finite A E := finite_sub K A (Nak K A P₁ × N) E
  let f : L →ₗ[A] E :=
    { toFun := fun l => ⟨(l.1, 0), by
        change νp l.1 - ψ 0 = 0; rw [l.2, map_zero, sub_zero]⟩
      map_add' := fun a b => Subtype.ext (Prod.ext rfl (add_zero 0).symm)
      map_smul' := fun c a => Subtype.ext (Prod.ext rfl (smul_zero c).symm) }
  let g : E →ₗ[A] N := (LinearMap.snd A _ N).comp E.subtype
  have hf : Function.Injective f := fun a b h =>
    Subtype.ext (congr_arg Prod.fst (congr_arg Subtype.val h))
  have hex : LinearMap.ker g = LinearMap.range f := by
    refine le_antisymm (fun e he => ?_) ?_
    · have he2 : e.1.2 = 0 := he
      have he1 : νp e.1.1 = 0 := by
        have h0 : νp e.1.1 - ψ e.1.2 = 0 := e.2
        rwa [he2, map_zero, sub_zero] at h0
      exact ⟨⟨e.1.1, he1⟩, Subtype.ext (Prod.ext rfl he2.symm)⟩
    · rintro _ ⟨_, rfl⟩; rfl
  -- Helper: any `α : P₀ →ₗ[A] Z` killing `p` factors through `π₀`.
  have hfactor : ∀ {Z : Type u} [AddCommGroup Z] [Module A Z] (α : P₀ →ₗ[A] Z),
      α.comp p = 0 → ∃ β : N →ₗ[A] Z, β.comp π₀ = α := fun {Z} _ _ α hα => by
    have hk : LinearMap.ker π₀ ≤ LinearMap.ker α := by
      rw [hexp]; rintro _ ⟨y, rfl⟩; exact LinearMap.congr_fun hα y
    refine ⟨{ toFun := fun x => α (Classical.choose (hπ₀ x))
              map_add' := fun x₁ x₂ => by
                have hm : Classical.choose (hπ₀ (x₁ + x₂)) -
                    (Classical.choose (hπ₀ x₁) + Classical.choose (hπ₀ x₂)) ∈
                    LinearMap.ker π₀ := by
                  change π₀ _ = 0
                  rw [map_sub, map_add, Classical.choose_spec (hπ₀ x₁),
                    Classical.choose_spec (hπ₀ x₂), Classical.choose_spec (hπ₀ (x₁ + x₂)),
                    sub_self]
                have h0 : α _ = 0 := hk hm
                rw [map_sub, map_add] at h0; exact sub_eq_zero.mp h0
              map_smul' := fun a x => by
                have hm : Classical.choose (hπ₀ (a • x)) - a • Classical.choose (hπ₀ x) ∈
                    LinearMap.ker π₀ := by
                  change π₀ _ = 0
                  rw [map_sub, map_smul, Classical.choose_spec (hπ₀ x),
                    Classical.choose_spec (hπ₀ (a • x)), sub_self]
                have h0 : α _ = 0 := hk hm
                rw [map_sub, map_smul] at h0; exact sub_eq_zero.mp h0 },
      LinearMap.ext fun p₀ => ?_⟩
    have hm : Classical.choose (hπ₀ (π₀ p₀)) - p₀ ∈ LinearMap.ker π₀ := by
      change π₀ _ = 0; rw [map_sub, Classical.choose_spec (hπ₀ (π₀ p₀)), sub_self]
    have h0 : α _ = 0 := hk hm
    rw [map_sub] at h0; exact sub_eq_zero.mp h0
  -- `g` is surjective (since `N` is not projective).
  have hg : Function.Surjective g := fun x => by
    let _ := kMod K Aᵐᵒᵖ (ADual A P₀)
    let _ := kMod K Aᵐᵒᵖ (ADual A P₁)
    have hker : LinearMap.ker (toKLin K Aᵐᵒᵖ (aDualMap A p)) ≤ LinearMap.ker (ψ x).val :=
      fun φ₀ hφ₀ => by
        obtain ⟨φ, hφ⟩ := hfactor φ₀.val (congr_arg ADual.val hφ₀)
        let u : Module.End A N :=
          { toFun := fun y => φ y • x
            map_add' := fun a b => by rw [φ.map_add, add_smul]
            map_smul' := fun a b => by rw [φ.map_smul]; exact mul_smul a (φ b) x }
        have hnu : ¬ IsUnit u := fun hu => hnp <|
          Module.Projective.of_lifting_property fun {X Y} _ _ _ _ q r hq => by
            let v := (LinearEquiv.ofBijective u ((isUnit_end_iff A u).mp hu)).symm.toLinearMap
            obtain ⟨y₀, hy₀⟩ := hq (r x)
            refine ⟨{ toFun := fun z => φ (v z) • y₀
                      map_add' := fun a b => by rw [map_add, map_add, add_smul]
                      map_smul' := fun a b => by
                        dsimp only [RingHom.id_apply]
                        rw [v.map_smul, φ.map_smul]; exact mul_smul a (φ (v b)) y₀ },
              LinearMap.ext fun z => ?_⟩
            change q (φ (v z) • y₀) = r z
            rw [q.map_smul, hy₀, ← r.map_smul]
            exact congr_arg r
              ((LinearEquiv.ofBijective u ((isUnit_end_iff A u).mp hu)).apply_symm_apply z)
        have heq : (ψ x).val φ₀ = Λ ⟨u.comp π₀⟩ :=
          congr_arg Λ (HomK.ext fun p₀ => by
            change φ₀.val p₀ • x = φ (π₀ p₀) • x
            rw [← LinearMap.congr_fun hφ p₀]; rfl)
        change (ψ x).val φ₀ = 0
        rw [heq, hΛeq, hlam_nu u hnu]
    obtain ⟨y, hy⟩ := exists_kDual_factor K (toKLin K Aᵐᵒᵖ (aDualMap A p)) (ψ x).val hker
    refine ⟨⟨(⟨y⟩, x), ?_⟩, rfl⟩
    change νp ⟨y⟩ - ψ x = 0
    refine sub_eq_zero.mpr (OpDual.ext fun φ₀ => LinearMap.congr_fun hy φ₀)
  -- The sequence does not split (since `lam 1 ≠ 0`).
  have hns : ¬ ∃ s : N →ₗ[A] E, g.comp s = LinearMap.id := by
    rintro ⟨s, hs⟩
    let s₁ : N →ₗ[A] Nak K A P₁ := (LinearMap.fst A _ N).comp (E.subtype.comp s)
    have hs₁ : νp.comp s₁ = ψ := LinearMap.ext fun x => by
      have h0 : νp (s₁ x) - ψ ((g.comp s) x) = 0 := (s x).2
      rw [hs] at h0; exact sub_eq_zero.mp h0
    obtain ⟨μ, hμ⟩ := (nakPair_bijective K A P₁ N).2 s₁
    rw [← hμ, nakPair_nat_left] at hs₁
    have hΛμ := (nakPair_bijective K A P₀ N).1 hs₁.symm
    apply hlam1
    obtain ⟨h0⟩ := (⟨LinearMap.congr_fun hΛμ ⟨LinearMap.id.comp π₀⟩⟩ :
      Nonempty (Λ ⟨LinearMap.id.comp π₀⟩ = μ ⟨(LinearMap.id.comp π₀).comp p⟩))
    rw [← hΛeq LinearMap.id, h0,
      show (LinearMap.id.comp π₀).comp p = 0 from LinearMap.ext fun y => (π₁ y).2]
    exact μ.map_zero
  -- Right-almost-split lifting property.
  have hrlift : ∀ (Z : Type u) [AddCommGroup Z] [Module A Z] [Module.Finite A Z] (h : Z →ₗ[A] N),
      ¬ (∃ s : N →ₗ[A] Z, h.comp s = LinearMap.id) → ∃ u : Z →ₗ[A] E, g.comp u = h :=
    fun Z _ _ _ h hnsZ => by
      let postH : HomK A P₀ Z →ₗ[K] HomK A P₀ N := homPostcomp K A h
      let preP : HomK A P₀ Z →ₗ[K] HomK A P₁ Z := homPrecomp K A p
      have hker : LinearMap.ker preP ≤ LinearMap.ker (Λ.comp postH) := fun α hα => by
        obtain ⟨β, hβ⟩ := hfactor α.val (congr_arg HomK.val hα)
        have hnu : ¬ IsUnit (h.comp β : Module.End A N) := fun hu =>
          let v := LinearEquiv.ofBijective (h.comp β) ((isUnit_end_iff A _).mp hu)
          hnsZ ⟨β.comp v.symm.toLinearMap, LinearMap.ext fun x => v.apply_symm_apply x⟩
        change Λ ⟨h.comp α.val⟩ = 0
        rw [← hβ, ← LinearMap.comp_assoc, hΛeq, hlam_nu _ hnu]
      obtain ⟨μ, hμ⟩ := exists_kDual_factor K preP (Λ.comp postH) hker
      let u₁ : Z →ₗ[A] Nak K A P₁ := nakPair K A P₁ Z μ
      have hu₁ : νp.comp u₁ = ψ.comp h := by
        have h1 : νp.comp u₁ = nakPair K A P₀ Z (μ.comp preP) := rfl
        have h2 : ψ.comp h = nakPair K A P₀ Z (Λ.comp postH) := nakPair_nat_right K A h Λ
        rw [h1, h2, hμ]
      exact ⟨{ toFun := fun z => ⟨(u₁ z, h z), sub_eq_zero.mpr (LinearMap.congr_fun hu₁ z)⟩
               map_add' := fun a b => Subtype.ext (Prod.ext (u₁.map_add a b) (h.map_add a b))
               map_smul' := fun c a => Subtype.ext (Prod.ext (u₁.map_smul c a) (h.map_smul c a)) },
        rfl⟩
  -- `L = D(Tr N)` is indecomposable (by lifting idempotents of `Tr N` and minimality of `π₀, π₁`).
  have hL : IsIndecomposable A L := by
    have _ : Module.Finite K Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv K)
    let pstar : ADual A P₀ →ₗ[Aᵐᵒᵖ] ADual A P₁ := aDualMap A p
    let Rp := LinearMap.range pstar
    let T := ADual A P₁ ⧸ Rp
    have _ : Module.Finite Aᵐᵒᵖ T :=
      Module.Finite.of_surjective Rp.mkQ (Submodule.Quotient.mk_surjective Rp)
    have _ : Module.Finite A (OpDual K A T) := opDual_finite K A T
    have _ : Module.Projective Aᵐᵒᵖ (ADual A P₀) := aDual_proj K A P₀
    have _ : Module.Projective Aᵐᵒᵖ (ADual A P₁) := aDual_proj K A P₁
    have hexT := opDual_exact K A (α := Rp.subtype) (β := Rp.mkQ) Subtype.val_injective
      (Submodule.Quotient.mk_surjective Rp)
      (by rw [Submodule.ker_mkQ, Submodule.range_subtype])
    let toL : OpDual K A T →ₗ[A] L :=
      { toFun := fun ξ => ⟨opDualMap K A Rp.mkQ ξ, OpDual.ext fun φ₀ => by
          change ξ.val (Rp.mkQ (pstar φ₀)) = 0
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Rp).mpr ⟨φ₀, rfl⟩, map_zero]⟩
        map_add' := fun a b => Subtype.ext ((opDualMap K A Rp.mkQ).map_add a b)
        map_smul' := fun c a => Subtype.ext ((opDualMap K A Rp.mkQ).map_smul c a) }
    let eL : OpDual K A T ≃ₗ[A] L := LinearEquiv.ofBijective toL
      ⟨fun a b h => hexT.1 (congr_arg Subtype.val h), fun l => by
        have hmem : l.1 ∈ LinearMap.range (opDualMap K A Rp.mkQ) := by
          rw [← hexT.2.2]; refine OpDual.ext fun ⟨_, ⟨φ₀, rfl⟩⟩ => ?_
          exact congr_arg (fun η : Nak K A P₀ => η.val φ₀) l.2
        rcases hmem with ⟨ξ, hξ⟩
        exact ⟨ξ, Subtype.ext hξ⟩⟩
    have hLnt : Nontrivial L := by
      by_contra hsub
      have hs : Subsingleton L := not_nontrivial_iff_subsingleton.mp hsub
      have hginj : Function.Injective g := LinearMap.ker_eq_bot.mp (by
        rw [eq_bot_iff]; intro e he
        have : e ∈ LinearMap.range f := hex ▸ he
        rcases this with ⟨l, rfl⟩
        rw [@Subsingleton.elim L hs l 0, map_zero]; exact Submodule.zero_mem ⊥)
      let eg := LinearEquiv.ofBijective g ⟨hginj, hg⟩
      exact hns ⟨eg.symm.toLinearMap, LinearMap.ext eg.apply_symm_apply⟩
    have hTnt : Nontrivial T := by
      rw [← kdim_pos_iff K Aᵐᵒᵖ, ← kdim_opDual, kdim_congr K A eL, kdim_pos_iff K A]
      exact hLnt
    have hsurj_of_unit : ∀ (ebar : Module.End Aᵐᵒᵖ T) (e₁ : Module.End Aᵐᵒᵖ (ADual A P₁))
        (u₁ : Module.End A P₁) (u₀ : Module.End A P₀) (u : Module.End A N),
        Rp.mkQ.comp e₁ = ebar.comp Rp.mkQ → aDualMap A u₁ = e₁ →
        u₀.comp p = p.comp u₁ → u.comp π₀ = π₀.comp u₀ → IsUnit u →
        Function.Surjective ebar :=
      fun ebar e₁ u₁ u₀ u he₁ hu₁ hup huπ hu => by
        have hubij := (isUnit_end_iff A u).mp hu
        have hu₀surj : Function.Surjective u₀ := by
          rw [← LinearMap.range_eq_top]
          refine eq_top_of_sup_jacSub K A ?_
          rw [eq_top_iff]; intro x _
          obtain ⟨y, hy⟩ := hubij.2 (π₀ x)
          obtain ⟨z, rfl⟩ := hπ₀ y
          have hk : x - u₀ z ∈ LinearMap.ker π₀ := by
            change π₀ (x - u₀ z) = 0
            rw [map_sub, show π₀ (u₀ z) = u (π₀ z) from (LinearMap.congr_fun huπ z).symm,
              hy, sub_self]
          exact Submodule.mem_sup.mpr ⟨u₀ z, ⟨z, rfl⟩, x - u₀ z, hk₀ hk, add_sub_cancel _ _⟩
        have hu₁surj : Function.Surjective u₁ := by
          rw [← LinearMap.range_eq_top]
          refine eq_top_of_sup_jacSub K A ?_
          rw [eq_top_iff]; intro w _
          obtain ⟨z, hz⟩ := hu₀surj (p w)
          have hπz : z ∈ LinearMap.ker π₀ := by
            change π₀ z = 0; apply hubij.1; rw [map_zero]
            change (u.comp π₀) z = 0; rw [huπ]; change π₀ (u₀ z) = 0
            rw [hz]; exact (π₁ w).2
          have hzr : z ∈ LinearMap.range p := hexp ▸ hπz
          rcases hzr with ⟨w', rfl⟩
          have hk : w - u₁ w' ∈ LinearMap.ker π₁ := by
            change π₁ (w - u₁ w') = 0; apply Subtype.ext
            change p (w - u₁ w') = 0
            rw [map_sub, show p (u₁ w') = u₀ (p w') from (LinearMap.congr_fun hup w').symm,
              hz, sub_self]
          exact Submodule.mem_sup.mpr ⟨u₁ w', ⟨w', rfl⟩, w - u₁ w', hk₁ hk, add_sub_cancel _ _⟩
        let eu₁ := LinearEquiv.ofBijective u₁
          (bijective_of_surjective_of_kdim_eq K A hu₁surj rfl)
        intro t
        obtain ⟨φ₁, rfl⟩ := Submodule.Quotient.mk_surjective Rp t
        refine ⟨Rp.mkQ (aDualMap A eu₁.symm.toLinearMap φ₁), ?_⟩
        change (ebar.comp Rp.mkQ) _ = Rp.mkQ φ₁
        rw [← he₁, ← hu₁]
        apply congr_arg Rp.mkQ; apply ADual.ext; intro w
        exact congr_arg φ₁.val (eu₁.symm_apply_apply w)
    have hT : IsIndecomposable Aᵐᵒᵖ T :=
      isIndecomposable_of_idempotent_end Aᵐᵒᵖ fun ebar hebar => by
        obtain ⟨e₁, he₁⟩ := Module.projective_lifting_property Rp.mkQ (ebar.comp Rp.mkQ)
          (Submodule.Quotient.mk_surjective Rp)
        have hmap : ∀ φ₀ : ADual A P₀, e₁ (pstar φ₀) ∈ Rp := fun φ₀ => by
          rw [← Submodule.Quotient.mk_eq_zero Rp, ← Submodule.mkQ_apply]
          change (Rp.mkQ.comp e₁) (pstar φ₀) = 0
          rw [he₁]; change ebar (Rp.mkQ (pstar φ₀)) = 0
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Rp).mpr ⟨φ₀, rfl⟩, map_zero]
        let ep : ADual A P₀ →ₗ[Aᵐᵒᵖ] Rp :=
          { toFun := fun φ₀ => ⟨e₁ (pstar φ₀), hmap φ₀⟩
            map_add' := fun a b => Subtype.ext (by simp)
            map_smul' := fun c a => Subtype.ext (by simp) }
        let pR : ADual A P₀ →ₗ[Aᵐᵒᵖ] Rp :=
          { toFun := fun φ₀ => ⟨pstar φ₀, ⟨φ₀, rfl⟩⟩
            map_add' := fun a b => Subtype.ext (pstar.map_add a b)
            map_smul' := fun c a => Subtype.ext (pstar.map_smul c a) }
        obtain ⟨e₀, he₀⟩ := Module.projective_lifting_property pR ep (fun ⟨_, ⟨φ₀, rfl⟩⟩ =>
          ⟨φ₀, rfl⟩)
        have hecomm : pstar.comp e₀ = e₁.comp pstar := LinearMap.ext fun φ₀ =>
          congr_arg Subtype.val (LinearMap.congr_fun he₀ φ₀)
        obtain ⟨u₀, hu₀⟩ := (aDual_full_faithful K A).2 e₀
        obtain ⟨u₁, hu₁⟩ := (aDual_full_faithful K A).2 e₁
        have hup : u₀.comp p = p.comp u₁ := (aDual_full_faithful K A).1 (by
          change pstar.comp (aDualMap A u₀) = (aDualMap A u₁).comp pstar
          rw [hu₀, hu₁]; exact hecomm)
        obtain ⟨u, huπ⟩ := hfactor (π₀.comp u₀) (by
          rw [LinearMap.comp_assoc, hup, ← LinearMap.comp_assoc]
          ext w; exact (π₁ (u₁ w)).2)
        rcases isUnit_or_isUnit_one_sub_end K A hN u with hu | hu'
        · right
          have hsurj := hsurj_of_unit ebar e₁ u₁ u₀ u he₁ hu₁ hup huπ hu
          refine LinearMap.ext fun t => ?_
          obtain ⟨s, rfl⟩ := hsurj t
          exact LinearMap.congr_fun hebar s
        · left
          have hsurj := hsurj_of_unit (1 - ebar) (1 - e₁) (1 - u₁) (1 - u₀) (1 - u)
            (LinearMap.ext fun φ₁ => by
              change Rp.mkQ (φ₁ - e₁ φ₁) = Rp.mkQ φ₁ - ebar (Rp.mkQ φ₁)
              rw [map_sub]; exact congr_arg (Rp.mkQ φ₁ - ·) (LinearMap.congr_fun he₁ φ₁))
            (LinearMap.ext fun φ₁ => ADual.ext fun w => by
              change φ₁.val (w - u₁ w) = φ₁.val w - (e₁ φ₁).val w
              rw [map_sub, ← hu₁]; rfl)
            (LinearMap.ext fun w => by
              change p w - u₀ (p w) = p (w - u₁ w)
              rw [map_sub, show u₀ (p w) = p (u₁ w) from LinearMap.congr_fun hup w])
            (LinearMap.ext fun x => by
              change π₀ x - u (π₀ x) = π₀ (x - u₀ x)
              rw [map_sub, show u (π₀ x) = π₀ (u₀ x) from LinearMap.congr_fun huπ x])
            hu'
          refine LinearMap.ext fun t => ?_
          obtain ⟨s, rfl⟩ := hsurj t
          change ebar (s - ebar s) = 0
          rw [map_sub, show ebar (ebar s) = (ebar * ebar) s from rfl, hebar, sub_self]
    exact isIndecomposable_of_equiv A eL (opDual_indecomp K A hT)
  exact ⟨L, E, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, f, g, hL, hN, hf, hg, hex, hns, hrlift⟩

include K in
/-- Over a finite-dimensional left self-injective `K`-algebra, neither end of an almost split
sequence is projective. -/
lemma isAlmostSplit_ends_not_proj [Module.Injective A A] {L E N : Type u}
    [AddCommGroup L] [Module A L] [Module.Finite A L]
    [AddCommGroup E] [Module A E] [Module.Finite A E]
    [AddCommGroup N] [Module A N] [Module.Finite A N]
    {f : L →ₗ[A] E} {g : E →ₗ[A] N} (has : IsAlmostSplit A f g) :
    ¬ Module.Projective A L ∧ ¬ Module.Projective A N := by
  rcases has with ⟨_, _, hf, hg, hex, hns, _⟩
  refine ⟨fun hpL => ?_, fun hpN => ?_⟩
  · have hLinj : Module.Injective A L := injective_of_fg_proj K A L
    obtain ⟨r, hr⟩ := hLinj.out f hf LinearMap.id
    exact not_split_mono_of_not_split_epi A hg hex hns ⟨r, LinearMap.ext hr⟩
  · obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
    exact hns ⟨s, hs⟩

include K in
/-- Over a finite-dimensional left self-injective `K`-algebra, every finitely generated
indecomposable non-projective left `A`-module `L` starts an almost split sequence (obtained by
applying `exists_almostSplit_ending` to `KDual K A L` over `Aᵐᵒᵖ` and dualizing back). -/
lemma exists_almostSplit_starting [Module.Injective A A]
    {L : Type u} [AddCommGroup L] [Module A L] [Module.Finite A L]
    (hL : IsIndecomposable A L) (hnp : ¬ Module.Projective A L) :
    ∃ (E N : Type u) (_ : AddCommGroup E) (_ : Module A E) (_ : Module.Finite A E)
      (_ : AddCommGroup N) (_ : Module A N) (_ : Module.Finite A N)
      (f : L →ₗ[A] E) (g : E →ₗ[A] N), IsAlmostSplit A f g := by
  have _ : Module.Finite K Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv K)
  have _ : Module.Finite Aᵐᵒᵖ (KDual K A L) := kDual_finite K A L
  have hDnp : ¬ Module.Projective Aᵐᵒᵖ (KDual K A L) := fun hp => by
    have hinj := opDual_proj_injective K A (KDual K A L)
    have hLinj : Module.Injective A L := injective_of_equiv A (evalEquiv K A L).symm hinj
    exact hnp (projective_of_fg_inj K A L (hI := hLinj))
  obtain ⟨R₁, R₂, _, _, _, _, _, _, α, β, hasOp⟩ :=
    exists_almostSplit_ending K Aᵐᵒᵖ (kDual_indecomp K A hL) hDnp
  rcases hasOp with ⟨hR₁, hR₂N, hα, hβ, hexOp, hnsOp, hrliftOp⟩
  have hexD := opDual_exact K A hα hβ hexOp
  let E := OpDual K A R₂
  let N := OpDual K A R₁
  have _ : Module.Finite A E := opDual_finite K A R₂
  have _ : Module.Finite A N := opDual_finite K A R₁
  let evL := evalEquiv K A L
  let f : L →ₗ[A] E := (opDualMap K A β).comp evL.toLinearMap
  let g : E →ₗ[A] N := opDualMap K A α
  have hf : Function.Injective f := hexD.1.comp evL.injective
  have hg : Function.Surjective g := hexD.2.1
  have hex : LinearMap.ker g = LinearMap.range f := by
    rw [hexD.2.2]; refine le_antisymm ?_ ?_
    · rintro _ ⟨ξ, rfl⟩
      exact ⟨evL.symm ξ, by
        change opDualMap K A β (evL (evL.symm ξ)) = _; rw [evL.apply_symm_apply]⟩
    · rintro _ ⟨l, rfl⟩; exact ⟨evL l, rfl⟩
  have hns : ¬ ∃ s : N →ₗ[A] E, g.comp s = LinearMap.id := by
    rintro ⟨s, hs⟩
    let ev₁ := evalEquivOp K A R₁
    let ev₂ := evalEquivOp K A R₂
    let r' : R₂ →ₗ[Aᵐᵒᵖ] R₁ := ev₁.symm.toLinearMap.comp ((kDualMap K A s).comp ev₂.toLinearMap)
    have hr' : r'.comp α = LinearMap.id := LinearMap.ext fun r₁ => by
      apply ev₁.injective
      change ev₁ (ev₁.symm (kDualMap K A s (ev₂ (α r₁)))) = ev₁ r₁
      rw [ev₁.apply_symm_apply]; apply KDual.ext; intro φ
      change (s φ).val (α r₁) = φ.val r₁
      exact congr_arg (fun η : N => η.val r₁) (LinearMap.congr_fun hs φ)
    exact not_split_mono_of_not_split_epi Aᵐᵒᵖ hβ hexOp hnsOp ⟨r', hr'⟩
  have hrlift : ∀ (Z : Type u) [AddCommGroup Z] [Module A Z] [Module.Finite A Z] (h : Z →ₗ[A] N),
      ¬ (∃ s : N →ₗ[A] Z, h.comp s = LinearMap.id) → ∃ u : Z →ₗ[A] E, g.comp u = h :=
    fun Z _ _ _ h hnsZ => by
      have _ : Module.Finite Aᵐᵒᵖ (KDual K A Z) := kDual_finite K A Z
      let ev₁ := evalEquivOp K A R₁
      let h' : R₁ →ₗ[Aᵐᵒᵖ] KDual K A Z := (kDualMap K A h).comp ev₁.toLinearMap
      have hns' : ¬ ∃ r' : KDual K A Z →ₗ[Aᵐᵒᵖ] R₁, r'.comp h' = LinearMap.id := by
        rintro ⟨r', hr'⟩
        let evZ := evalEquiv K A Z
        let s : N →ₗ[A] Z := evZ.symm.toLinearMap.comp (opDualMap K A r')
        refine hnsZ ⟨s, LinearMap.ext fun η => OpDual.ext fun r₁ => ?_⟩
        have h1 : r' (h' r₁) = r₁ := LinearMap.congr_fun hr' r₁
        have h2 : (evZ (s η)).val (h' r₁) = η.val r₁ := by
          change (evZ (evZ.symm (opDualMap K A r' η))).val (h' r₁) = η.val r₁
          rw [evZ.apply_symm_apply]; change η.val (r' (h' r₁)) = η.val r₁; rw [h1]
        exact h2
      obtain ⟨t', ht'⟩ := isAlmostSplit_left_lift K Aᵐᵒᵖ
        ⟨hR₁, hR₂N, hα, hβ, hexOp, hnsOp, hrliftOp⟩ h' hns'
      let u : Z →ₗ[A] E := (opDualMap K A t').comp (evalEquiv K A Z).toLinearMap
      refine ⟨u, LinearMap.ext fun z => OpDual.ext fun r₁ => ?_⟩
      change (t' (α r₁)).val z = (h z).val r₁
      rw [show t' (α r₁) = (t'.comp α) r₁ from rfl, ht']; rfl
  exact ⟨E, N, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, f, g,
    hL, opDual_indecomp K A hR₁, hf, hg, hex, hns, hrlift⟩

include K in
/-- Uniqueness of almost split sequences ending in isomorphic modules. -/
lemma almostSplit_unique_ending {L E N L' E' N' : Type u}
    [AddCommGroup L] [Module A L] [Module.Finite A L]
    [AddCommGroup E] [Module A E] [Module.Finite A E]
    [AddCommGroup N] [Module A N] [Module.Finite A N]
    [AddCommGroup L'] [Module A L'] [Module.Finite A L']
    [AddCommGroup E'] [Module A E'] [Module.Finite A E']
    [AddCommGroup N'] [Module A N'] [Module.Finite A N']
    {f : L →ₗ[A] E} {g : E →ₗ[A] N} {f' : L' →ₗ[A] E'} {g' : E' →ₗ[A] N'}
    (has : IsAlmostSplit A f g) (has' : IsAlmostSplit A f' g') (eN : N ≃ₗ[A] N') :
    Nonempty (L ≃ₗ[A] L') ∧ Nonempty (E ≃ₗ[A] E') := by
  classical
  rcases has with ⟨hL, _, hf, hg, hex, hns, hrlift⟩
  rcases has' with ⟨hL', _, hf', hg', hex', hns', hrlift'⟩
  obtain ⟨u, hu⟩ := hrlift' E (eN.toLinearMap.comp g) (fun ⟨s, hs⟩ =>
    hns ⟨s.comp eN.toLinearMap, LinearMap.ext fun x =>
      eN.injective (by simpa using LinearMap.congr_fun hs (eN x))⟩)
  obtain ⟨v, hv⟩ := hrlift E' (eN.symm.toLinearMap.comp g') (fun ⟨s, hs⟩ =>
    hns' ⟨s.comp eN.symm.toLinearMap, LinearMap.ext fun y =>
      eN.symm.injective (by simpa using LinearMap.congr_fun hs (eN.symm y))⟩)
  obtain ⟨α, hα⟩ := lift_range A hf' (u.comp f) fun l => by
    rw [← hex']; change (g'.comp u) (f l) = 0; rw [hu]
    have h0 : g (f l) = 0 := by change f l ∈ LinearMap.ker g; rw [hex]; exact ⟨l, rfl⟩
    change eN (g (f l)) = 0; rw [h0, map_zero]
  obtain ⟨β, hβ⟩ := lift_range A hf (v.comp f') fun l' => by
    rw [← hex]; change (g.comp v) (f' l') = 0; rw [hv]
    have h0 : g' (f' l') = 0 := by change f' l' ∈ LinearMap.ker g'; rw [hex']; exact ⟨l', rfl⟩
    change eN.symm (g' (f' l')) = 0; rw [h0, map_zero]
  have hgw : g.comp (v.comp u) = g := LinearMap.ext fun x => by
    change (g.comp v) (u x) = g x; rw [hv]
    change eN.symm ((g'.comp u) x) = g x; rw [hu]; exact eN.symm_apply_apply (g x)
  have hba_unit : IsUnit (β.comp α : Module.End A L) := by
    rcases isUnit_or_isUnit_one_sub_end K A hL (β.comp α) with h1 | h2
    · exact h1
    · exfalso
      obtain ⟨w, hw⟩ := lift_range A hf (LinearMap.id - v.comp u) fun x => by
        rw [← hex]; change g (x - v (u x)) = 0
        rw [map_sub, show g (v (u x)) = g x from LinearMap.congr_fun hgw x, sub_self]
      have hwf : w.comp f = 1 - β.comp α := LinearMap.ext fun l => hf (by
        have h1 : f (w (f l)) = f l - v (u (f l)) := LinearMap.congr_fun hw (f l)
        have h2 : f (β (α l)) = v (f' (α l)) := LinearMap.congr_fun hβ (α l)
        have h3 : f' (α l) = u (f l) := LinearMap.congr_fun hα l
        change f (w (f l)) = f (l - β (α l))
        rw [map_sub, h1, h2, h3])
      let e1 := LinearEquiv.ofBijective (1 - β.comp α) ((isUnit_end_iff A _).mp h2)
      exact not_split_mono_of_not_split_epi A hg hex hns
        ⟨e1.symm.toLinearMap.comp w, LinearMap.ext fun l => by
          change e1.symm ((w.comp f) l) = l; rw [hwf]; exact e1.symm_apply_apply l⟩
  have hab_unit : IsUnit (α.comp β : Module.End A L') := by
    rcases isUnit_or_isUnit_one_sub_end K A hL' (α.comp β) with h1 | h2
    · exact h1
    · exfalso
      have hgw' : g'.comp (u.comp v) = g' := LinearMap.ext fun y => by
        change (g'.comp u) (v y) = g' y; rw [hu]
        change eN ((g.comp v) y) = g' y; rw [hv]; exact eN.apply_symm_apply (g' y)
      obtain ⟨w, hw⟩ := lift_range A hf' (LinearMap.id - u.comp v) fun y => by
        rw [← hex']; change g' (y - u (v y)) = 0
        rw [map_sub, show g' (u (v y)) = g' y from LinearMap.congr_fun hgw' y, sub_self]
      have hwf : w.comp f' = 1 - α.comp β := LinearMap.ext fun l' => hf' (by
        have h1 : f' (w (f' l')) = f' l' - u (v (f' l')) := LinearMap.congr_fun hw (f' l')
        have h2 : f' (α (β l')) = u (f (β l')) := LinearMap.congr_fun hα (β l')
        have h3 : f (β l') = v (f' l') := LinearMap.congr_fun hβ l'
        change f' (w (f' l')) = f' (l' - α (β l'))
        rw [map_sub, h1, h2, h3])
      let e1 := LinearEquiv.ofBijective (1 - α.comp β) ((isUnit_end_iff A _).mp h2)
      exact not_split_mono_of_not_split_epi A hg' hex' hns'
        ⟨e1.symm.toLinearMap.comp w, LinearMap.ext fun l' => by
          change e1.symm ((w.comp f') l') = l'; rw [hwf]; exact e1.symm_apply_apply l'⟩
  have hαbij : Function.Bijective α :=
    ⟨fun a b hab => ((isUnit_end_iff A _).mp hba_unit).1 (show β (α a) = β (α b) by rw [hab]),
     fun l' => by
       obtain ⟨l'', hl''⟩ := ((isUnit_end_iff A _).mp hab_unit).2 l'
       exact ⟨β l'', hl''⟩⟩
  have hvu_inj : Function.Injective (v.comp u) := fun a b hab => by
    have hvab : v (u a) = v (u b) := hab
    have hk : a - b ∈ LinearMap.range f := by
      rw [← hex]; change g (a - b) = 0
      rw [← LinearMap.congr_fun hgw (a - b)]
      change g (v (u (a - b))) = 0; rw [map_sub, map_sub, hvab, sub_self, map_zero]
    rcases hk with ⟨l, hl⟩
    have hfl : f (β (α l)) = 0 := by
      have h1 : f (β (α l)) = v (f' (α l)) := LinearMap.congr_fun hβ (α l)
      have h2 : f' (α l) = u (f l) := LinearMap.congr_fun hα l
      rw [h1, h2, hl, map_sub, map_sub, hvab, sub_self]
    have hl0 : l = 0 := ((isUnit_end_iff A (β.comp α)).mp hba_unit).1
      (by change β (α l) = (β.comp α) 0; rw [map_zero]; exact hf (by rw [map_zero]; exact hfl))
    exact eq_of_sub_eq_zero (by rw [← hl, hl0, map_zero])
  have huinj : Function.Injective u := fun a b hab => hvu_inj (congr_arg v hab)
  have hdimE : kdim K A E = kdim K A E' := by
    have h1 := kdim_exact K A hf hg hex
    have h2 := kdim_exact K A hf' hg' hex'
    have h3 := kdim_congr K A (LinearEquiv.ofBijective α hαbij)
    have h4 := kdim_congr K A eN
    omega
  exact ⟨⟨LinearEquiv.ofBijective α hαbij⟩,
    ⟨LinearEquiv.ofBijective u (bijective_of_injective_of_kdim_eq K A huinj hdimE)⟩⟩

include K in
/-- Uniqueness of almost split sequences starting in isomorphic modules. -/
lemma almostSplit_unique_starting {L E N L' E' N' : Type u}
    [AddCommGroup L] [Module A L] [Module.Finite A L]
    [AddCommGroup E] [Module A E] [Module.Finite A E]
    [AddCommGroup N] [Module A N] [Module.Finite A N]
    [AddCommGroup L'] [Module A L'] [Module.Finite A L']
    [AddCommGroup E'] [Module A E'] [Module.Finite A E']
    [AddCommGroup N'] [Module A N'] [Module.Finite A N']
    {f : L →ₗ[A] E} {g : E →ₗ[A] N} {f' : L' →ₗ[A] E'} {g' : E' →ₗ[A] N'}
    (has : IsAlmostSplit A f g) (has' : IsAlmostSplit A f' g') (eL : L ≃ₗ[A] L') :
    Nonempty (N ≃ₗ[A] N') ∧ Nonempty (E ≃ₗ[A] E') := by
  classical
  have hnsm := not_split_mono_of_not_split_epi A has.2.2.2.1 has.2.2.2.2.1 has.2.2.2.2.2.1
  have hnsm' := not_split_mono_of_not_split_epi A has'.2.2.2.1 has'.2.2.2.2.1 has'.2.2.2.2.2.1
  obtain ⟨u, hu⟩ := isAlmostSplit_left_lift K A has (f'.comp eL.toLinearMap) (fun ⟨r, hr⟩ =>
    hnsm' ⟨eL.toLinearMap.comp r, LinearMap.ext fun l' =>
      eL.symm.injective (by simpa using LinearMap.congr_fun hr (eL.symm l'))⟩)
  obtain ⟨v, hv⟩ := isAlmostSplit_left_lift K A has' (f.comp eL.symm.toLinearMap) (fun ⟨r, hr⟩ =>
    hnsm ⟨eL.symm.toLinearMap.comp r, LinearMap.ext fun l =>
      eL.injective (by simpa using LinearMap.congr_fun hr (eL l))⟩)
  rcases has with ⟨_, hN, hf, hg, hex, hns, _⟩
  rcases has' with ⟨_, hN', hf', hg', hex', hns', _⟩
  have hdesc : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type u}
      [AddCommGroup X₁] [Module A X₁] [AddCommGroup Y₁] [Module A Y₁]
      [AddCommGroup Z₁] [Module A Z₁] [AddCommGroup X₂] [Module A X₂]
      [AddCommGroup Y₂] [Module A Y₂] [AddCommGroup Z₂] [Module A Z₂]
      (i₁ : X₁ →ₗ[A] Y₁) (p₁ : Y₁ →ₗ[A] Z₁) (i₂ : X₂ →ₗ[A] Y₂) (p₂ : Y₂ →ₗ[A] Z₂)
      (t : Y₁ →ₗ[A] Y₂) (s : X₁ →ₗ[A] X₂),
      Function.Surjective p₁ → LinearMap.ker p₁ = LinearMap.range i₁ →
      LinearMap.ker p₂ = LinearMap.range i₂ → t.comp i₁ = i₂.comp s →
      ∃ q : Z₁ →ₗ[A] Z₂, q.comp p₁ = p₂.comp t :=
    fun i₁ p₁ i₂ p₂ t s hp₁ hk₁ hk₂ hts => by
      have hk : LinearMap.ker p₁ ≤ LinearMap.ker (p₂.comp t) := by
        rw [hk₁]; rintro _ ⟨x, rfl⟩
        change p₂ ((t.comp i₁) x) = 0; rw [hts]
        change i₂ (s x) ∈ LinearMap.ker p₂; rw [hk₂]; exact ⟨s x, rfl⟩
      refine ⟨{ toFun := fun z => p₂ (t (Classical.choose (hp₁ z)))
                map_add' := fun a b => by
                  have hm : Classical.choose (hp₁ (a + b)) -
                      (Classical.choose (hp₁ a) + Classical.choose (hp₁ b)) ∈
                      LinearMap.ker p₁ := by
                    change p₁ _ = 0
                    rw [map_sub, map_add, Classical.choose_spec (hp₁ a),
                      Classical.choose_spec (hp₁ b), Classical.choose_spec (hp₁ (a + b)), sub_self]
                  have h0 : (p₂.comp t) _ = 0 := hk hm
                  rw [map_sub, map_add] at h0; exact sub_eq_zero.mp h0
                map_smul' := fun c a => by
                  have hm : Classical.choose (hp₁ (c • a)) - c • Classical.choose (hp₁ a) ∈
                      LinearMap.ker p₁ := by
                    change p₁ _ = 0
                    rw [map_sub, map_smul, Classical.choose_spec (hp₁ a),
                      Classical.choose_spec (hp₁ (c • a)), sub_self]
                  have h0 : (p₂.comp t) _ = 0 := hk hm
                  rw [map_sub, map_smul] at h0; exact sub_eq_zero.mp h0 },
        LinearMap.ext fun y => ?_⟩
      have hm : Classical.choose (hp₁ (p₁ y)) - y ∈ LinearMap.ker p₁ := by
        change p₁ _ = 0; rw [map_sub, Classical.choose_spec (hp₁ (p₁ y)), sub_self]
      have h0 : (p₂.comp t) _ = 0 := hk hm
      rw [map_sub] at h0; exact sub_eq_zero.mp h0
  obtain ⟨α, hα⟩ := hdesc f g f' g' u eL.toLinearMap hg hex hex' hu
  obtain ⟨β, hβ⟩ := hdesc f' g' f g v eL.symm.toLinearMap hg' hex' hex hv
  have hvuf : (v.comp u).comp f = f := LinearMap.ext fun l => by
    change v ((u.comp f) l) = f l; rw [hu]
    change (v.comp f') (eL l) = f l; rw [hv]; exact congr_arg f (eL.symm_apply_apply l)
  have hba_unit : IsUnit (β.comp α : Module.End A N) := by
    rcases isUnit_or_isUnit_one_sub_end K A hN (β.comp α) with h1 | h2
    · exact h1
    · exfalso
      obtain ⟨w, hw⟩ := hdesc f g (0 : L →ₗ[A] E) LinearMap.id
        (LinearMap.id - v.comp u) 0 hg hex (by simp)
        (LinearMap.ext fun l => by
          have h1 : (v.comp u) (f l) = f l := LinearMap.congr_fun hvuf l
          change f l - (v.comp u) (f l) = 0; rw [h1, sub_self])
      have hgw : g.comp w = 1 - β.comp α := LinearMap.ext fun x => by
        obtain ⟨y, rfl⟩ := hg x
        change g ((w.comp g) y) = g y - β (α (g y))
        rw [hw]; change g (y - v (u y)) = g y - β ((α.comp g) y)
        rw [map_sub, hα]; change g y - g (v (u y)) = g y - β (g' (u y))
        rw [show g (v (u y)) = β (g' (u y)) from (LinearMap.congr_fun hβ (u y)).symm]
      let e1 := LinearEquiv.ofBijective (1 - β.comp α) ((isUnit_end_iff A _).mp h2)
      exact hns ⟨w.comp e1.symm.toLinearMap, LinearMap.ext fun x => by
        change (g.comp w) (e1.symm x) = x; rw [hgw]; exact e1.apply_symm_apply x⟩
  have hab_unit : IsUnit (α.comp β : Module.End A N') := by
    rcases isUnit_or_isUnit_one_sub_end K A hN' (α.comp β) with h1 | h2
    · exact h1
    · exfalso
      have huvf : (u.comp v).comp f' = f' := LinearMap.ext fun l' => by
        change u ((v.comp f') l') = f' l'; rw [hv]
        change (u.comp f) (eL.symm l') = f' l'; rw [hu]
        exact congr_arg f' (eL.apply_symm_apply l')
      obtain ⟨w, hw⟩ := hdesc f' g' (0 : L' →ₗ[A] E') LinearMap.id
        (LinearMap.id - u.comp v) 0 hg' hex' (by simp)
        (LinearMap.ext fun l' => by
          have h1 : (u.comp v) (f' l') = f' l' := LinearMap.congr_fun huvf l'
          change f' l' - (u.comp v) (f' l') = 0; rw [h1, sub_self])
      have hgw : g'.comp w = 1 - α.comp β := LinearMap.ext fun x => by
        obtain ⟨y, rfl⟩ := hg' x
        change g' ((w.comp g') y) = g' y - α (β (g' y))
        rw [hw]; change g' (y - u (v y)) = g' y - α ((β.comp g') y)
        rw [map_sub, hβ]; change g' y - g' (u (v y)) = g' y - α (g (v y))
        rw [show g' (u (v y)) = α (g (v y)) from (LinearMap.congr_fun hα (v y)).symm]
      let e1 := LinearEquiv.ofBijective (1 - α.comp β) ((isUnit_end_iff A _).mp h2)
      exact hns' ⟨w.comp e1.symm.toLinearMap, LinearMap.ext fun x => by
        change (g'.comp w) (e1.symm x) = x; rw [hgw]; exact e1.apply_symm_apply x⟩
  have hαbij : Function.Bijective α :=
    ⟨fun a b hab => ((isUnit_end_iff A _).mp hba_unit).1 (show β (α a) = β (α b) by rw [hab]),
     fun x' => by
       obtain ⟨x'', hx''⟩ := ((isUnit_end_iff A _).mp hab_unit).2 x'
       exact ⟨β x'', hx''⟩⟩
  have hvu_inj : Function.Injective (v.comp u) := fun a b hab => by
    have hk : a - b ∈ LinearMap.range f := by
      rw [← hex]; change g (a - b) = 0
      apply ((isUnit_end_iff A _).mp hba_unit).1; rw [map_zero]
      have h1 : (β.comp α).comp g = g.comp (v.comp u) := by
        rw [LinearMap.comp_assoc, hα, ← LinearMap.comp_assoc, hβ, LinearMap.comp_assoc]
      change ((β.comp α).comp g) (a - b) = 0
      rw [h1]; change g ((v.comp u) (a - b)) = 0
      rw [map_sub, hab, sub_self, map_zero]
    rcases hk with ⟨l, hl⟩
    have hfl : f l = 0 := by
      rw [← LinearMap.congr_fun hvuf l]; change (v.comp u) (f l) = 0
      rw [hl, map_sub]; exact sub_eq_zero.mpr hab
    exact eq_of_sub_eq_zero (by rw [← hl, hfl])
  have huinj : Function.Injective u := fun a b hab => hvu_inj (congr_arg v hab)
  have hdimE : kdim K A E = kdim K A E' := by
    have h1 := kdim_exact K A hf hg hex
    have h2 := kdim_exact K A hf' hg' hex'
    have h3 := kdim_congr K A eL
    have h4 := kdim_congr K A (LinearEquiv.ofBijective α hαbij)
    omega
  exact ⟨⟨LinearEquiv.ofBijective α hαbij⟩,
    ⟨LinearEquiv.ofBijective u (bijective_of_injective_of_kdim_eq K A huinj hdimE)⟩⟩

/-- For a non-simple indecomposable projective-injective module `P` with simple socle `S` and
radical `J = jacSub A P`, the radical `J` is indecomposable non-projective (as `Ω(P ⧸ J)`), `P ⧸ S`
is indecomposable non-projective, and the standard sequence
`0 → J → (J ⧸ S) × P → P ⧸ S → 0` is almost split. -/
lemma almostSplit_proj_standard [Module.Injective A A]
    {P : Type u} [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P]
    (hP : IsIndecomposable A P) (hJne : jacSub A P ≠ ⊥)
    {S : Submodule A P} (hS : IsSimpleModule A S) :
    let J := jacSub A P
    have _ : Module.Finite A J := finite_sub K A P J
    have _ : Module.Finite A (P ⧸ S) :=
      Module.Finite.of_surjective S.mkQ (Submodule.Quotient.mk_surjective S)
    IsIndecomposable A J ∧ ¬ Module.Projective A J ∧
      IsIndecomposable A (P ⧸ S) ∧ ¬ Module.Projective A (P ⧸ S) ∧
      ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module A E) (_ : Module.Finite A E)
        (f : J →ₗ[A] E) (g : E →ₗ[A] P ⧸ S),
        IsAlmostSplit A f g ∧
          Nonempty (E ≃ₗ[A] ((J ⧸ S.comap J.subtype) × P)) := by
  have hPinj : Module.Injective A P := injective_of_fg_proj K A P
  let J := jacSub A P
  have _ : Module.Finite A J := finite_sub K A P J
  have _ : Module.Finite A (P ⧸ S) :=
    Module.Finite.of_surjective S.mkQ (Submodule.Quotient.mk_surjective S)
  have hSJ : S ≤ J := essential_simple_of_indecomp_inj K A hP hS J hJne
  have htop := (indecomp_proj_jacSub K A hP).1
  have hmax := (indecomp_proj_jacSub K A hP).2
  have _ : Module.Finite A (P ⧸ J) :=
    Module.Finite.of_surjective J.mkQ (Submodule.Quotient.mk_surjective J)
  have hPJ_ind : IsIndecomposable A (P ⧸ J) :=
    ⟨htop.nontrivial, fun U V hUV => by
      rcases eq_bot_or_eq_top U with hb | ht
      · exact Or.inl hb
      · right; rw [eq_bot_iff]; intro x hx
        have : x ∈ U ⊓ V := ⟨ht ▸ Submodule.mem_top, hx⟩
        rwa [hUV.disjoint.eq_bot] at this⟩
  have hPJ_np : ¬ Module.Projective A (P ⧸ J) := fun hp => by
    obtain ⟨s, hs⟩ := Module.projective_lifting_property J.mkQ LinearMap.id
      (Submodule.Quotient.mk_surjective J)
    have hstop : LinearMap.range s = ⊤ := eq_top_of_sup_jacSub K A (by
      rw [eq_top_iff]; intro x _
      have hk : x - s (J.mkQ x) ∈ J := by
        rw [← Submodule.Quotient.mk_eq_zero J, ← Submodule.mkQ_apply, map_sub,
          show J.mkQ (s (J.mkQ x)) = J.mkQ x from LinearMap.congr_fun hs (J.mkQ x), sub_self]
      exact Submodule.mem_sup.mpr ⟨s (J.mkQ x), ⟨J.mkQ x, rfl⟩, x - s (J.mkQ x), hk,
        add_sub_cancel _ _⟩)
    apply hJne; rw [eq_bot_iff]; intro x hx
    have hxr : x ∈ LinearMap.range s := hstop ▸ Submodule.mem_top
    rcases hxr with ⟨q, rfl⟩
    have hq0 : q = 0 := by
      have h1 : J.mkQ (s q) = q := LinearMap.congr_fun hs q
      rw [← h1, Submodule.mkQ_apply]; exact (Submodule.Quotient.mk_eq_zero J).mpr hx
    rw [hq0, map_zero]; exact Submodule.zero_mem ⊥
  have _ := projCovFin K A (P ⧸ J); have _ := projCovProj K A (P ⧸ J)
  obtain ⟨eP, heP⟩ := projCover_unique K A (Submodule.Quotient.mk_surjective J)
    (by rw [Submodule.ker_mkQ]) (projCovMap_surj K A (P ⧸ J)) (projCovMap_ker_le K A (P ⧸ J))
  let eJ : J ≃ₗ[A] omega K A (P ⧸ J) :=
    { toFun := fun x => ⟨eP x.1, by
        change (projCovMap K A (P ⧸ J)).comp eP.toLinearMap x.1 = 0
        rw [heP, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero J).mpr x.2]⟩
      invFun := fun y => ⟨eP.symm y.1, by
        rw [← Submodule.Quotient.mk_eq_zero J, ← Submodule.mkQ_apply, ← heP]
        change projCovMap K A (P ⧸ J) (eP (eP.symm y.1)) = 0
        rw [eP.apply_symm_apply]; exact y.2⟩
      map_add' := fun a b => Subtype.ext (eP.map_add a.1 b.1)
      map_smul' := fun c a => Subtype.ext (eP.map_smul c a.1)
      left_inv := fun a => Subtype.ext (eP.symm_apply_apply a.1)
      right_inv := fun b => Subtype.ext (eP.apply_symm_apply b.1) }
  have hJ_ind : IsIndecomposable A J :=
    isIndecomposable_of_equiv A eJ.symm (omega_indecomp K A hPJ_ind hPJ_np)
  have hJ_np : ¬ Module.Projective A J := fun hp =>
    omega_not_proj K A hPJ_np (Module.Projective.of_equiv eJ)
  -- `P ⧸ S` is non-projective and indecomposable.
  have _ : Nontrivial P := hP.1
  have hSlt : S < ⊤ := lt_of_le_of_lt hSJ (jacSub_lt_top K A P)
  have _ : Nontrivial (P ⧸ S) := by
    obtain ⟨x, _, hxS⟩ := SetLike.exists_of_lt hSlt
    exact ⟨⟨S.mkQ x, 0, fun h => hxS ((Submodule.Quotient.mk_eq_zero S).mp h)⟩⟩
  have hPS_np : ¬ Module.Projective A (P ⧸ S) := fun hp => by
    obtain ⟨s, hs⟩ := Module.projective_lifting_property S.mkQ LinearMap.id
      (Submodule.Quotient.mk_surjective S)
    obtain ⟨q, hq⟩ := exists_ne (0 : P ⧸ S)
    have hne : LinearMap.range s ≠ ⊥ := fun hb => hq (by
      have h0 : s q ∈ LinearMap.range s := ⟨q, rfl⟩
      rw [hb] at h0; have hsz : s q = 0 := h0
      have h1 : S.mkQ (s q) = q := LinearMap.congr_fun hs q
      rw [← h1, hsz, map_zero])
    have hle := essential_simple_of_indecomp_inj K A hP hS (LinearMap.range s) hne
    have _ : Nontrivial S := hS.nontrivial
    obtain ⟨x, hx⟩ := exists_ne (0 : S)
    rcases hle x.2 with ⟨q', hq'⟩
    have hq'0 : q' = 0 := by
      have h1 : S.mkQ (s q') = q' := LinearMap.congr_fun hs q'
      rw [← h1, hq', Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr x.2]
    exact hx (Subtype.ext (show x.1 = 0 by rw [← hq', hq'0, map_zero]))
  have hPS_ind : IsIndecomposable A (P ⧸ S) :=
    isIndecomposable_of_idempotent_end A fun ebar hebar => by
      obtain ⟨u, hu⟩ := Module.projective_lifting_property S.mkQ (ebar.comp S.mkQ)
        (Submodule.Quotient.mk_surjective S)
      rcases isUnit_or_isUnit_one_sub_end K A hP u with h1 | h2
      · right
        have hsurj : Function.Surjective ebar := fun q => by
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
          obtain ⟨y, rfl⟩ := ((isUnit_end_iff A u).mp h1).2 x
          exact ⟨S.mkQ y, (LinearMap.congr_fun hu y).symm⟩
        refine LinearMap.ext fun q => ?_
        obtain ⟨q', rfl⟩ := hsurj q; exact LinearMap.congr_fun hebar q'
      · left
        have hsurj : Function.Surjective ((1 : Module.End A (P ⧸ S)) - ebar) := fun q => by
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
          obtain ⟨y, hy⟩ := ((isUnit_end_iff A (1 - u)).mp h2).2 x
          refine ⟨S.mkQ y, ?_⟩
          change S.mkQ y - ebar (S.mkQ y) = S.mkQ x
          rw [show ebar (S.mkQ y) = S.mkQ (u y) from (LinearMap.congr_fun hu y).symm, ← map_sub]
          exact congr_arg S.mkQ hy
        refine LinearMap.ext fun q => ?_
        obtain ⟨q', rfl⟩ := hsurj q
        change ebar (q' - ebar q') = 0
        rw [map_sub, show ebar (ebar q') = (ebar * ebar) q' from rfl, hebar, sub_self]
  -- Construct `0 → J → (J ⧸ S') × P → P ⧸ S → 0`.
  let S' : Submodule A J := S.comap J.subtype
  let E := (J ⧸ S') × P
  have _ : Module.Finite A (J ⧸ S') :=
    Module.Finite.of_surjective S'.mkQ (Submodule.Quotient.mk_surjective S')
  have _ : Module.Finite A E := finite_prod A (J ⧸ S') P
  let ιQ : (J ⧸ S') →ₗ[A] P ⧸ S := Submodule.liftQ S' (S.mkQ.comp J.subtype) fun x hx =>
    (Submodule.Quotient.mk_eq_zero S).mpr hx
  have hιQ_inj : Function.Injective ιQ := fun a b h => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S' a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective S' b
    apply eq_of_sub_eq_zero
    change S'.mkQ x - S'.mkQ y = 0
    rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (Submodule.Quotient.mk_eq_zero S).mp (by
      rw [← Submodule.mkQ_apply, map_sub]; exact sub_eq_zero.mpr h)
  let f : J →ₗ[A] E :=
    { toFun := fun j => (S'.mkQ j, -j.1)
      map_add' := fun a b => Prod.ext (map_add _ a b) (by change -(a.1 + b.1) = -a.1 + -b.1; abel)
      map_smul' := fun c a => Prod.ext (map_smul _ c a) (by
        change -(c • a.1) = c • -a.1; rw [smul_neg]) }
  let g : E →ₗ[A] P ⧸ S :=
    ιQ.comp (LinearMap.fst A _ P) + S.mkQ.comp (LinearMap.snd A _ P)
  have hf : Function.Injective f := fun a b h =>
    Subtype.ext (neg_injective (congr_arg Prod.snd h))
  have hg : Function.Surjective g := fun q => by
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective S q
    exact ⟨(0, p), by change ιQ 0 + S.mkQ p = S.mkQ p; rw [map_zero, zero_add]⟩
  have hex : LinearMap.ker g = LinearMap.range f := by
    refine le_antisymm ?_ ?_
    · rintro ⟨w, p⟩ hwp
      obtain ⟨j, rfl⟩ := Submodule.Quotient.mk_surjective S' w
      have hSmem : j.1 + p ∈ S := (Submodule.Quotient.mk_eq_zero S).mp (by
        rw [← Submodule.mkQ_apply, map_add]; exact hwp)
      have hpJ : -p ∈ J := by
        have : -p = j.1 - (j.1 + p) := by abel
        rw [this]; exact sub_mem j.2 (hSJ hSmem)
      refine ⟨⟨-p, hpJ⟩, Prod.ext ?_ (neg_neg p)⟩
      apply eq_of_sub_eq_zero
      change S'.mkQ ⟨-p, hpJ⟩ - S'.mkQ j = 0
      rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change -p - j.1 ∈ S
      have : -p - j.1 = -(j.1 + p) := by abel
      rw [this]; exact neg_mem hSmem
    · rintro _ ⟨j, rfl⟩
      change S.mkQ j.1 + S.mkQ (-j.1) = 0; rw [map_neg, add_neg_cancel]
  have hns : ¬ ∃ s : (P ⧸ S) →ₗ[A] E, g.comp s = LinearMap.id := by
    rintro ⟨s, hs⟩
    let s₂ : (P ⧸ S) →ₗ[A] P := (LinearMap.snd A _ P).comp s
    have htop₂ : LinearMap.range (s₂.comp S.mkQ) = ⊤ := eq_top_of_sup_jacSub K A (by
      rw [eq_top_iff]; intro p _
      obtain ⟨j, hj⟩ := Submodule.Quotient.mk_surjective S' (s (S.mkQ p)).1
      have hgs : ιQ (s (S.mkQ p)).1 + S.mkQ (s₂ (S.mkQ p)) = S.mkQ p :=
        LinearMap.congr_fun hs (S.mkQ p)
      rw [← hj] at hgs
      have hSmem : j.1 + s₂ (S.mkQ p) - p ∈ S := (Submodule.Quotient.mk_eq_zero S).mp (by
        rw [← Submodule.mkQ_apply, map_sub, map_add]; exact sub_eq_zero.mpr hgs)
      have hk : p - s₂ (S.mkQ p) ∈ J := by
        have : p - s₂ (S.mkQ p) = j.1 - (j.1 + s₂ (S.mkQ p) - p) := by abel
        rw [this]; exact sub_mem j.2 (hSJ hSmem)
      exact Submodule.mem_sup.mpr ⟨s₂ (S.mkQ p), ⟨p, rfl⟩, p - s₂ (S.mkQ p), hk,
        add_sub_cancel _ _⟩)
    have hbij := (bijective_of_surjective_of_kdim_eq K A
      (LinearMap.range_eq_top.mp htop₂) rfl).1
    have _ : Nontrivial S := hS.nontrivial
    obtain ⟨x, hx⟩ := exists_ne (0 : S)
    have h0 : (s₂.comp S.mkQ) x.1 = (s₂.comp S.mkQ) 0 := by
      change s₂ (S.mkQ x.1) = s₂ 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr x.2]
    exact hx (Subtype.ext (hbij h0))
  -- Right-almost-split lifting by strong induction on `kdim K A Z`.
  have hrlift_aux : ∀ d : ℕ, ∀ (Z : Type u) [AddCommGroup Z] [Module A Z] [Module.Finite A Z],
      kdim K A Z = d → ∀ h : Z →ₗ[A] P ⧸ S,
      ¬ (∃ s : (P ⧸ S) →ₗ[A] Z, h.comp s = LinearMap.id) → ∃ u : Z →ₗ[A] E, g.comp u = h := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro Z _ _ _ hd h hnsZ
      by_cases hsurj : Function.Surjective h
      · obtain ⟨σ, hσ⟩ := Module.projective_lifting_property h S.mkQ hsurj
        have hkσ : LinearMap.ker σ ≤ S := fun p hp => by
          rw [← Submodule.Quotient.mk_eq_zero S, ← Submodule.mkQ_apply, ← hσ]
          change h (σ p) = 0; rw [hp, map_zero]
        rcases hS.eq_bot_or_eq_top ((LinearMap.ker σ).comap S.subtype) with hb | ht
        · have hσinj : Function.Injective σ := LinearMap.ker_eq_bot.mp (by
            rw [eq_bot_iff]; intro p hp
            have hm : (⟨p, hkσ hp⟩ : S) ∈ (LinearMap.ker σ).comap S.subtype := hp
            rw [hb] at hm; exact congr_arg Subtype.val hm)
          obtain ⟨τ, hτ⟩ := hPinj.out σ hσinj LinearMap.id
          let Z' := LinearMap.ker τ
          have _ : Module.Finite A Z' := finite_sub K A Z Z'
          have hτsurj : Function.Surjective τ := fun p => ⟨σ p, hτ p⟩
          have hdZ := kdim_exact K A (f := Z'.subtype) (g := τ) Subtype.val_injective hτsurj
            (Submodule.range_subtype Z').symm
          have hPpos : 0 < kdim K A P := (kdim_pos_iff K A P).mpr hP.1
          have hnsZ' : ¬ ∃ s' : (P ⧸ S) →ₗ[A] Z', (h.comp Z'.subtype).comp s' = LinearMap.id :=
            fun ⟨s', hs'⟩ => hnsZ ⟨Z'.subtype.comp s', hs'⟩
          obtain ⟨u', hu'⟩ := ih (kdim K A Z') (by omega) Z' rfl (h.comp Z'.subtype) hnsZ'
          let pr : Z →ₗ[A] Z' :=
            { toFun := fun z => ⟨z - σ (τ z), by
                change τ (z - σ (τ z)) = 0; rw [map_sub, show τ (σ (τ z)) = τ z from hτ (τ z),
                  sub_self]⟩
              map_add' := fun a b => Subtype.ext (by simp; abel)
              map_smul' := fun c a => Subtype.ext (by simp [smul_sub]) }
          refine ⟨u'.comp pr + (LinearMap.inr A (J ⧸ S') P).comp τ, LinearMap.ext fun z => ?_⟩
          have h1 : g (u' (pr z)) = h (z - σ (τ z)) := LinearMap.congr_fun hu' (pr z)
          have h2 : g (0, τ z) = S.mkQ (τ z) := by
            change ιQ 0 + S.mkQ (τ z) = S.mkQ (τ z); rw [map_zero, zero_add]
          change g (u' (pr z) + (0, τ z)) = h z
          rw [map_add, h1, h2, map_sub,
            show h (σ (τ z)) = S.mkQ (τ z) from LinearMap.congr_fun hσ (τ z), sub_add_cancel]
        · exfalso
          have hSker : S ≤ LinearMap.ker σ := fun p hp =>
            show (⟨p, hp⟩ : S) ∈ (LinearMap.ker σ).comap S.subtype from ht ▸ Submodule.mem_top
          refine hnsZ ⟨Submodule.liftQ S σ hSker, LinearMap.ext fun q => ?_⟩
          obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective S q
          exact LinearMap.congr_fun hσ p
      · let U : Submodule A P := (LinearMap.range h).comap S.mkQ
        have hUlt : U < ⊤ := lt_top_iff_ne_top.mpr fun ht => hsurj fun q => by
          obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective S q
          exact show p ∈ U from ht ▸ Submodule.mem_top
        have hUJ : U ≤ J := hmax U hUlt
        obtain ⟨u₁, hu₁⟩ := lift_range A hιQ_inj h fun z => by
          obtain ⟨p, hp⟩ := Submodule.Quotient.mk_surjective S (h z)
          have hpJ : p ∈ J := hUJ (show S.mkQ p ∈ LinearMap.range h by
            rw [Submodule.mkQ_apply, hp]; exact ⟨z, rfl⟩)
          exact ⟨S'.mkQ ⟨p, hpJ⟩, hp⟩
        exact ⟨(LinearMap.inl A (J ⧸ S') P).comp u₁, LinearMap.ext fun z => by
          have h1 : ιQ (u₁ z) = h z := LinearMap.congr_fun hu₁ z
          change ιQ (u₁ z) + S.mkQ 0 = h z; rw [map_zero, add_zero, h1]⟩
  refine ⟨hJ_ind, hJ_np, hPS_ind, hPS_np, E, inferInstance, inferInstance, inferInstance,
    f, g, ⟨hJ_ind, hPS_ind, hf, hg, hex, hns, fun Z _ _ _ h hnsZ =>
      hrlift_aux (kdim K A Z) Z rfl h hnsZ⟩, ⟨LinearEquiv.refl A E⟩⟩

end AlmostSplit

/-! ### Section 5: Horseshoe syzygy invariance and closure of the periodic component class -/

section PeriodicClosure

variable (K : Type u) [Field K] (A : Type u) [Ring A] [Algebra K A] [Module.Finite K A]
  [Module.Injective A A]

omit [Field K] [Algebra K A] [Module.Finite K A] [Module.Injective A A] in
lemma projective_pi_fin {r : ℕ} (P : Fin r → Type u) [∀ i, AddCommGroup (P i)]
    [∀ i, Module A (P i)] [hP : ∀ i, Module.Projective A (P i)] :
    Module.Projective A (∀ i, P i) :=
  Module.Projective.of_lifting_property fun {E F} _ _ _ _ f g hf => by
    choose w hw using fun i =>
      Module.projective_lifting_property f (g.comp (piSingle A P i)) hf
    refine ⟨{ toFun := fun p => ∑ i : Fin r, w i (p i)
              map_add' := fun a b => by
                simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
              map_smul' := fun c a => by
                dsimp only [RingHom.id_apply]
                simp only [Pi.smul_apply, map_smul, Finset.smul_sum] },
      LinearMap.ext fun p => ?_⟩
    change f (∑ i : Fin r, w i (p i)) = g p
    rw [map_sum]
    conv_rhs => rw [← Finset.univ_sum_single p, map_sum]
    exact Finset.sum_congr rfl fun i _ => LinearMap.congr_fun (hw i) (p i)

omit [Module.Injective A A] in
/-- The Heller syzygy commutes with finite direct products up to isomorphism. -/
lemma omega_pi_equiv {r : ℕ} (Y : Fin r → Type u) [∀ i, AddCommGroup (Y i)]
    [∀ i, Module A (Y i)] [∀ i, Module.Finite A (Y i)] :
    Nonempty (omega K A (∀ i, Y i) ≃ₗ[A] ∀ i, omega K A (Y i)) := by
  have _ : ∀ i, Module.Finite A (projCov K A (Y i)) := fun i => projCovFin K A (Y i)
  have _ : ∀ i, Module.Projective A (projCov K A (Y i)) := fun i => projCovProj K A (Y i)
  have _ : Module.Projective A (∀ i, projCov K A (Y i)) :=
    projective_pi_fin A (fun i => projCov K A (Y i))
  have _ := projCovFin K A (∀ i, Y i)
  have _ := projCovProj K A (∀ i, Y i)
  let πY : (∀ i, projCov K A (Y i)) →ₗ[A] ∀ i, Y i :=
    { toFun := fun p i => projCovMap K A (Y i) (p i)
      map_add' := fun a b => funext fun i => map_add _ (a i) (b i)
      map_smul' := fun c a => funext fun i => map_smul _ c (a i) }
  have hsurj : Function.Surjective πY := fun y =>
    ⟨fun i => Classical.choose (projCovMap_surj K A (Y i) (y i)),
      funext fun i => Classical.choose_spec (projCovMap_surj K A (Y i) (y i))⟩
  have hker : LinearMap.ker πY ≤ jacSub A (∀ i, projCov K A (Y i)) := fun p hp => by
    rw [← Finset.univ_sum_single p]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hpi : p i ∈ jacSub A (projCov K A (Y i)) :=
      projCovMap_ker_le K A (Y i) (congr_fun hp i)
    exact map_jacSub_le A (piSingle A (fun j => projCov K A (Y j)) i) ⟨p i, hpi, rfl⟩
  obtain ⟨eP, heP⟩ := projCover_unique K A (projCovMap_surj K A (∀ i, Y i))
    (projCovMap_ker_le K A (∀ i, Y i)) hsurj hker
  refine ⟨{ toFun := fun x i => ⟨eP x.1 i, by
              have h1 : (πY.comp eP.toLinearMap) x.1 = 0 := by rw [heP]; exact x.2
              exact congr_fun h1 i⟩
            invFun := fun z => ⟨eP.symm (fun i => (z i).1), by
              rw [← heP]; change πY (eP (eP.symm _)) = 0
              rw [eP.apply_symm_apply]; exact funext fun i => (z i).2⟩
            map_add' := fun a b => funext fun i => Subtype.ext (by
              change (eP (a.1 + b.1)) i = _; rw [map_add]; rfl)
            map_smul' := fun c a => funext fun i => Subtype.ext (by
              change (eP (c • a.1)) i = _; rw [map_smul]; rfl)
            left_inv := fun x => Subtype.ext (eP.symm_apply_apply x.1)
            right_inv := fun z => funext fun i => Subtype.ext
              (congr_fun (eP.apply_symm_apply (fun j => (z j).1)) i) }⟩

omit [Field K] [Algebra K A] [Module.Finite K A] [Module.Injective A A] in
lemma factor_surj_ker {X Y Z : Type u} [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] [AddCommGroup Z] [Module A Z]
    {π : X →ₗ[A] Y} (hπ : Function.Surjective π) (α : X →ₗ[A] Z)
    (hk : LinearMap.ker π ≤ LinearMap.ker α) :
    ∃ β : Y →ₗ[A] Z, β.comp π = α := by
  classical
  let s : Y → X := fun y => Classical.choose (hπ y)
  have hs : ∀ y : Y, π (s y) = y := fun y => Classical.choose_spec (hπ y)
  refine ⟨{ toFun := fun y => α (s y)
            map_add' := fun a b => by
              have hm : s (a + b) - (s a + s b) ∈ LinearMap.ker π := by
                change π _ = 0; rw [map_sub, map_add, hs, hs, hs, sub_self]
              have h0 : α _ = 0 := hk hm
              rw [map_sub, map_add] at h0; exact sub_eq_zero.mp h0
            map_smul' := fun c a => by
              have hm : s (c • a) - c • s a ∈ LinearMap.ker π := by
                change π _ = 0; rw [map_sub, map_smul, hs, hs, sub_self]
              have h0 : α _ = 0 := hk hm
              rw [map_sub, map_smul] at h0; exact sub_eq_zero.mp h0 },
    LinearMap.ext fun x => ?_⟩
  have hm : s (π x) - x ∈ LinearMap.ker π := by
    change π _ = 0; rw [map_sub, hs, sub_self]
  have h0 : α _ = 0 := hk hm
  rw [map_sub] at h0; exact sub_eq_zero.mp h0

/-- Horseshoe syzygy invariance of almost split sequences: if `0 → L → E → N → 0` is almost split
over left self-injective `A` and `E ≃ (∀ i : Fin r, Y i) × Q` with `Q` f.g. projective, then there
is an almost split sequence `0 → Ω(L) → K₁ → Ω(N) → 0` with `K₁ ≃ (∀ i, Ω(Y i)) × Q₁` for some
f.g. projective `Q₁`. -/
lemma almostSplit_omega {L E N : Type u}
    [AddCommGroup L] [Module A L] [Module.Finite A L]
    [AddCommGroup E] [Module A E] [Module.Finite A E]
    [AddCommGroup N] [Module A N] [Module.Finite A N]
    {f : L →ₗ[A] E} {g : E →ₗ[A] N} (has : IsAlmostSplit A f g)
    {r : ℕ} {Y : Fin r → Type u} [∀ i, AddCommGroup (Y i)] [∀ i, Module A (Y i)]
    [∀ i, Module.Finite A (Y i)]
    {Q : Type u} [AddCommGroup Q] [Module A Q] [Module.Finite A Q] [Module.Projective A Q]
    (eE : E ≃ₗ[A] ((∀ i, Y i) × Q)) :
    have _ := omegaFin K A L
    have _ := omegaFin K A N
    ∃ (K₁ : Type u) (_ : AddCommGroup K₁) (_ : Module A K₁) (_ : Module.Finite A K₁)
      (f₁ : omega K A L →ₗ[A] K₁) (g₁ : K₁ →ₗ[A] omega K A N)
      (Q₁ : Type u) (_ : AddCommGroup Q₁) (_ : Module A Q₁) (_ : Module.Finite A Q₁)
      (_ : Module.Projective A Q₁),
      IsAlmostSplit A f₁ g₁ ∧
        Nonempty (K₁ ≃ₗ[A] ((∀ i, omega K A (Y i)) × Q₁)) := by
  obtain ⟨hLnp, hNnp⟩ := isAlmostSplit_ends_not_proj K A has
  rcases has with ⟨hL, hN, hf, hg, hex, hns, hrlift⟩
  let PL := projCov K A L
  let PN := projCov K A N
  have _ : Module.Finite A PL := projCovFin K A L
  have _ : Module.Projective A PL := projCovProj K A L
  have hPLinj : Module.Injective A PL := injective_of_fg_proj K A PL
  have _ : Module.Finite A PN := projCovFin K A N
  have _ : Module.Projective A PN := projCovProj K A N
  have _ : Module.Finite A (omega K A L) := omegaFin K A L
  have _ : Module.Finite A (omega K A N) := omegaFin K A N
  have _ : ∀ i, Module.Finite A (omega K A (Y i)) := fun i => omegaFin K A (Y i)
  let πL : PL →ₗ[A] L := projCovMap K A L
  let πN : PN →ₗ[A] N := projCovMap K A N
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property g πN hg
  let πE : (PL × PN) →ₗ[A] E :=
    (f.comp πL).comp (LinearMap.fst A PL PN) + σ.comp (LinearMap.snd A PL PN)
  have hπE : Function.Surjective πE := fun e => by
    obtain ⟨b, hb⟩ := projCovMap_surj K A N (g e)
    have hk : e - σ b ∈ LinearMap.range f := by
      rw [← hex]; change g (e - σ b) = 0
      rw [map_sub, show g (σ b) = πN b from LinearMap.congr_fun hσ b, hb, sub_self]
    rcases hk with ⟨l, hl⟩
    obtain ⟨a, rfl⟩ := projCovMap_surj K A L l
    refine ⟨(a, b), ?_⟩
    change f (πL a) + σ b = e; rw [hl, sub_add_cancel]
  let K₁ := LinearMap.ker πE
  have _ : Module.Finite A (PL × PN) := finite_prod A PL PN
  have _ : Module.Projective A (PL × PN) :=
    Module.Projective.of_lifting_property fun {U V} _ _ _ _ q t hq => by
      obtain ⟨w₁, hw₁⟩ := Module.projective_lifting_property q
        (t.comp (LinearMap.inl A PL PN)) hq
      obtain ⟨w₂, hw₂⟩ := Module.projective_lifting_property q
        (t.comp (LinearMap.inr A PL PN)) hq
      refine ⟨w₁.comp (LinearMap.fst A PL PN) + w₂.comp (LinearMap.snd A PL PN),
        LinearMap.ext fun x => ?_⟩
      change q (w₁ x.1 + w₂ x.2) = t x
      rw [map_add, show q (w₁ x.1) = t (x.1, 0) from LinearMap.congr_fun hw₁ x.1,
        show q (w₂ x.2) = t (0, x.2) from LinearMap.congr_fun hw₂ x.2, ← map_add]
      exact congr_arg t (Prod.ext (add_zero x.1) (zero_add x.2))
  have _ : Module.Finite A K₁ := finite_sub K A (PL × PN) K₁
  let f₁ : omega K A L →ₗ[A] K₁ :=
    { toFun := fun u => ⟨(u.1, 0), by
        change f (πL u.1) + σ 0 = 0; rw [u.2, map_zero, map_zero, add_zero]⟩
      map_add' := fun a b => Subtype.ext (Prod.ext rfl (add_zero 0).symm)
      map_smul' := fun c a => Subtype.ext (Prod.ext rfl (smul_zero c).symm) }
  let g₁ : K₁ →ₗ[A] omega K A N :=
    { toFun := fun k => ⟨k.1.2, by
        have h0 : g (f (πL k.1.1) + σ k.1.2) = 0 := by
          change g (πE k.1) = 0; rw [show πE k.1 = 0 from k.2, map_zero]
        have hgf : g (f (πL k.1.1)) = 0 := by
          change f (πL k.1.1) ∈ LinearMap.ker g; rw [hex]; exact ⟨πL k.1.1, rfl⟩
        rw [map_add, hgf, zero_add] at h0
        exact (LinearMap.congr_fun hσ k.1.2).symm.trans h0⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf₁ : Function.Injective f₁ := fun a b h =>
    Subtype.ext (congr_arg Prod.fst (congr_arg Subtype.val h))
  have hg₁ : Function.Surjective g₁ := fun v => by
    have hk : -σ v.1 ∈ LinearMap.range f := by
      rw [← hex]; change g (-σ v.1) = 0
      rw [map_neg, show g (σ v.1) = πN v.1 from LinearMap.congr_fun hσ v.1, v.2, neg_zero]
    rcases hk with ⟨l, hl⟩
    obtain ⟨a, rfl⟩ := projCovMap_surj K A L l
    refine ⟨⟨(a, v.1), ?_⟩, Subtype.ext rfl⟩
    change f (πL a) + σ v.1 = 0; rw [hl, neg_add_cancel]
  have hex₁ : LinearMap.ker g₁ = LinearMap.range f₁ := by
    refine le_antisymm (fun k hk => ?_) ?_
    · have hk2 : k.1.2 = 0 := congr_arg Subtype.val hk
      have hk1 : πL k.1.1 = 0 := hf (by
        have h0 : f (πL k.1.1) + σ k.1.2 = 0 := k.2
        rw [hk2, map_zero, add_zero] at h0; rw [map_zero]; exact h0)
      exact ⟨⟨k.1.1, hk1⟩, Subtype.ext (Prod.ext rfl hk2.symm)⟩
    · rintro _ ⟨_, rfl⟩; rfl
  -- Non-split: a retraction of `f₁` extends to `PL × PN → PL` and descends to split `f`.
  have hns₁ : ¬ ∃ s : omega K A N →ₗ[A] K₁, g₁.comp s = LinearMap.id :=
    not_split_epi_of_not_split_mono A hf₁ hex₁ fun ⟨r₁, hr₁⟩ => by
      obtain ⟨ρ, hρ⟩ := hPLinj.out (K₁.subtype.comp f₁ |> fun _ => K₁.subtype)
        Subtype.val_injective ((omegaSub K A L).comp r₁)
      obtain ⟨rbar, hrbar⟩ := factor_surj_ker A hπE (πL.comp ρ) fun x hx => by
        change πL (ρ (K₁.subtype ⟨x, hx⟩)) = 0
        rw [hρ ⟨x, hx⟩]; exact (r₁ ⟨x, hx⟩).2
      let ρL : Module.End A PL := ρ.comp (LinearMap.inl A PL PN)
      obtain ⟨β, hβ⟩ := factor_surj_ker A (projCovMap_surj K A L) (LinearMap.id - ρL)
        fun a ha => by
          have h1 : ρ (f₁ ⟨a, ha⟩).1 = (r₁ (f₁ ⟨a, ha⟩)).1 := hρ (f₁ ⟨a, ha⟩)
          have h2 : r₁ (f₁ ⟨a, ha⟩) = ⟨a, ha⟩ := LinearMap.congr_fun hr₁ ⟨a, ha⟩
          change a - ρ (a, 0) = 0
          rw [show ρ (a, 0) = ρ (f₁ ⟨a, ha⟩).1 from rfl, h1, h2, sub_self]
      have hdiff : LinearMap.id - rbar.comp f = πL.comp β := LinearMap.ext fun l => by
        obtain ⟨a, rfl⟩ := projCovMap_surj K A L l
        have h1 : rbar (f (πL a)) = πL (ρ (a, 0)) := by
          have h0 := LinearMap.congr_fun hrbar (a, 0)
          have hπ0 : πE (a, 0) = f (πL a) := by
            change f (πL a) + σ 0 = f (πL a); rw [map_zero, add_zero]
          change rbar (πE (a, 0)) = πL (ρ (a, 0)) at h0; rwa [hπ0] at h0
        change πL a - rbar (f (πL a)) = πL ((β.comp πL) a)
        rw [h1, hβ]; exact (map_sub πL a (ρ (a, 0))).symm
      rcases isUnit_or_isUnit_one_sub_end K A hL (rbar.comp f) with hu | hu'
      · let eu := LinearEquiv.ofBijective (rbar.comp f) ((isUnit_end_iff A _).mp hu)
        exact not_split_mono_of_not_split_epi A hg hex hns
          ⟨eu.symm.toLinearMap.comp rbar, LinearMap.ext fun l => eu.symm_apply_apply l⟩
      · change IsUnit (LinearMap.id - rbar.comp f) at hu'
        rw [hdiff] at hu'
        let eu := LinearEquiv.ofBijective (πL.comp β) ((isUnit_end_iff A _).mp hu')
        refine hLnp (Module.Projective.of_lifting_property fun {X W} _ _ _ _ q t hq => ?_)
        obtain ⟨w, hw⟩ := Module.projective_lifting_property q (t.comp πL) hq
        refine ⟨w.comp (β.comp eu.symm.toLinearMap), LinearMap.ext fun l => ?_⟩
        change (q.comp w) (β (eu.symm l)) = t l
        rw [hw]; exact congr_arg t (eu.apply_symm_apply l)
  -- Right-almost-split lifting via embedding `Z ↪ Fin k → A` (both projective and injective).
  have hrlift₁ : ∀ (Z : Type u) [AddCommGroup Z] [Module A Z] [Module.Finite A Z]
      (h : Z →ₗ[A] omega K A N),
      ¬ (∃ s : omega K A N →ₗ[A] Z, h.comp s = LinearMap.id) → ∃ u : Z →ₗ[A] K₁, g₁.comp u = h :=
    fun Z _ _ _ h hnsZ => by
      obtain ⟨k, ιZ, hιZ⟩ := exists_embed_free K A Z
      let IZ := Fin k → A
      have hIZinj : Module.Injective A IZ := injective_pi A (fun _ : Fin k => A)
      have _ : Module.Projective A IZ := projective_pi_fin A (fun _ : Fin k => A)
      let RZ := LinearMap.range ιZ
      let C := IZ ⧸ RZ
      let πZ : IZ →ₗ[A] C := RZ.mkQ
      have hπZ : Function.Surjective πZ := Submodule.Quotient.mk_surjective RZ
      have _ : Module.Finite A C := Module.Finite.of_surjective πZ hπZ
      have hPNinj : Module.Injective A PN := injective_of_fg_proj K A PN
      obtain ⟨hhat, hhhat⟩ := hPNinj.out ιZ hιZ ((omegaSub K A N).comp h)
      obtain ⟨hbar, hhbar⟩ := factor_surj_ker A hπZ (πN.comp hhat) fun x hx => by
        have hxr : x ∈ RZ := (Submodule.ker_mkQ RZ) ▸ hx
        rcases hxr with ⟨z, rfl⟩
        change πN (hhat (ιZ z)) = 0; rw [hhhat z]; exact (h z).2
      have hnsC : ¬ ∃ s : N →ₗ[A] C, hbar.comp s = LinearMap.id := by
        rintro ⟨s, hs⟩
        obtain ⟨shat, hshat⟩ := Module.projective_lifting_property πZ (s.comp πN) hπZ
        obtain ⟨s₀, hs₀⟩ := lift_range A hιZ (shat.comp (omegaSub K A N)) fun v => by
          change shat v.1 ∈ RZ
          rw [← Submodule.ker_mkQ RZ]
          change πZ (shat v.1) = 0
          rw [show πZ (shat v.1) = s (πN v.1) from LinearMap.congr_fun hshat v.1, v.2, map_zero]
        obtain ⟨γ, hγ⟩ := lift_range A (f := omegaSub K A N) Subtype.val_injective
          (LinearMap.id - hhat.comp shat) fun b => by
            suffices h0 : πN (b - hhat (shat b)) = 0 from ⟨⟨b - hhat (shat b), h0⟩, rfl⟩
            rw [map_sub, show πN (hhat (shat b)) = hbar (πZ (shat b)) from
              (LinearMap.congr_fun hhbar (shat b)).symm,
              show πZ (shat b) = s (πN b) from LinearMap.congr_fun hshat b,
              show hbar (s (πN b)) = πN b from LinearMap.congr_fun hs (πN b), sub_self]
        have hdiff : LinearMap.id - h.comp s₀ = γ.comp (omegaSub K A N) :=
          LinearMap.ext fun v => Subtype.ext (by
            have h1 : (γ v.1).1 = v.1 - hhat (shat v.1) := LinearMap.congr_fun hγ v.1
            have h2 : (h (s₀ v)).1 = hhat (ιZ (s₀ v)) := (hhhat (s₀ v)).symm
            have h3 : ιZ (s₀ v) = shat v.1 := LinearMap.congr_fun hs₀ v
            change v.1 - (h (s₀ v)).1 = (γ v.1).1
            rw [h1, h2, h3])
        have hON := omega_indecomp K A hN hNnp
        rcases isUnit_or_isUnit_one_sub_end K A hON (h.comp s₀) with hu | hu'
        · let eu := LinearEquiv.ofBijective (h.comp s₀) ((isUnit_end_iff A _).mp hu)
          exact hnsZ ⟨s₀.comp eu.symm.toLinearMap, LinearMap.ext eu.apply_symm_apply⟩
        · change IsUnit (LinearMap.id - h.comp s₀) at hu'
          rw [hdiff] at hu'
          let eu := LinearEquiv.ofBijective (γ.comp (omegaSub K A N))
            ((isUnit_end_iff A _).mp hu')
          refine omega_not_proj K A hNnp
            (Module.Projective.of_lifting_property fun {X W} _ _ _ _ q t hq => ?_)
          obtain ⟨w, hw⟩ := Module.projective_lifting_property q (t.comp γ) hq
          refine ⟨w.comp ((omegaSub K A N).comp eu.symm.toLinearMap), LinearMap.ext fun v => ?_⟩
          change (q.comp w) (eu.symm v).1 = t v
          rw [hw]; exact congr_arg t (eu.apply_symm_apply v)
      obtain ⟨uC, huC⟩ := hrlift C hbar hnsC
      obtain ⟨uhat, huhat⟩ := Module.projective_lifting_property πE (uC.comp πZ) hπE
      have hu₀_mem : ∀ z : Z, uhat (ιZ z) ∈ K₁ := fun z => by
        change πE (uhat (ιZ z)) = 0
        rw [show πE (uhat (ιZ z)) = uC (RZ.mkQ (ιZ z)) from LinearMap.congr_fun huhat (ιZ z),
          Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero RZ).mpr ⟨z, rfl⟩, map_zero]
      let u₀ : Z →ₗ[A] K₁ :=
        { toFun := fun z => ⟨uhat (ιZ z), hu₀_mem z⟩
          map_add' := fun a b => Subtype.ext (by simp)
          map_smul' := fun c a => Subtype.ext (by simp) }
      let uhat₂ : IZ →ₗ[A] PN := (LinearMap.snd A PL PN).comp uhat
      obtain ⟨δ, hδ⟩ := lift_range A (f := omegaSub K A N) Subtype.val_injective
        (hhat - uhat₂) fun x => by
          suffices h0 : πN (hhat x - uhat₂ x) = 0 from ⟨⟨hhat x - uhat₂ x, h0⟩, rfl⟩
          rw [map_sub]
          have h1 : πN (hhat x) = hbar (πZ x) := (LinearMap.congr_fun hhbar x).symm
          have h2 : g (πE (uhat x)) = πN (uhat₂ x) := by
            change g (f (πL (uhat x).1) + σ (uhat₂ x)) = πN (uhat₂ x)
            have hgf : g (f (πL (uhat x).1)) = 0 := by
              change f _ ∈ LinearMap.ker g; rw [hex]; exact ⟨_, rfl⟩
            rw [map_add, hgf, zero_add]; exact LinearMap.congr_fun hσ (uhat₂ x)
          have h3 : g (πE (uhat x)) = hbar (πZ x) := by
            rw [show πE (uhat x) = uC (πZ x) from LinearMap.congr_fun huhat x]
            exact LinearMap.congr_fun huC (πZ x)
          rw [h1, ← h2, h3, sub_self]
      obtain ⟨δhat, hδhat⟩ := Module.projective_lifting_property g₁ δ hg₁
      refine ⟨u₀ + δhat.comp ιZ, LinearMap.ext fun z => Subtype.ext ?_⟩
      have h1 : (g₁ (δhat (ιZ z))).1 = hhat (ιZ z) - uhat₂ (ιZ z) := by
        rw [show g₁ (δhat (ιZ z)) = δ (ιZ z) from LinearMap.congr_fun hδhat (ιZ z)]
        exact LinearMap.congr_fun hδ (ιZ z)
      change uhat₂ (ιZ z) + (g₁ (δhat (ιZ z))).1 = (h z).1
      rw [h1, add_sub_cancel, hhhat z]; rfl
  -- Middle-term decomposition via `syzygy_step_split` and `omega_pi_equiv`.
  have _ : Module.Finite A (∀ i, Y i) := by
    have hfin : ∀ (m : ℕ) (U : Fin m → Type u) [∀ i, AddCommGroup (U i)]
        [∀ i, Module A (U i)] [∀ i, Module.Finite A (U i)], Module.Finite A (∀ i, U i) := by
      intro m; induction m with
      | zero =>
        intro U _ _ _
        refine ⟨⟨∅, ?_⟩⟩; rw [eq_top_iff]; intro v _
        have hv : v = 0 := funext fun i => Fin.elim0 i
        rw [hv]; exact zero_mem _
      | succ m ih =>
        intro U _ _ _
        have _ : Module.Finite A (∀ k : Fin m, U k.succ) := ih (fun k => U k.succ)
        have _ : Module.Finite A (U 0 × ∀ k : Fin m, U k.succ) :=
          finite_prod A (U 0) (∀ k : Fin m, U k.succ)
        let f0 : (U 0 × ∀ k : Fin m, U k.succ) →ₗ[A] ∀ k : Fin (m + 1), U k :=
          { toFun := fun p k => Fin.cases p.1 p.2 k
            map_add' := fun a b => funext fun k => Fin.cases rfl (fun _ => rfl) k
            map_smul' := fun c a => funext fun k => Fin.cases rfl (fun _ => rfl) k }
        exact Module.Finite.of_surjective f0 fun v =>
          ⟨(v 0, fun k => v k.succ), funext fun k => Fin.cases rfl (fun _ => rfl) k⟩
    exact hfin r Y
  obtain ⟨Q₁, gQ₁, mQ₁, fQ₁, pQ₁, ⟨eK₁⟩⟩ :=
    syzygy_step_split K A (ι := K₁.subtype) (π := πE) Subtype.val_injective hπE
      (Submodule.range_subtype K₁).symm eE
  obtain ⟨ePi⟩ := omega_pi_equiv K A Y
  exact ⟨K₁, inferInstance, inferInstance, inferInstance, f₁, g₁,
    Q₁, gQ₁, mQ₁, fQ₁, pQ₁,
    ⟨omega_indecomp K A hL hLnp, omega_indecomp K A hN hNnp, hf₁, hg₁, hex₁, hns₁, hrlift₁⟩,
    ⟨eK₁.trans (ePi.prodCongr (LinearEquiv.refl A Q₁))⟩⟩

/-- Iterated Horseshoe syzygy invariance of almost split sequences. -/
lemma almostSplit_omegaIter (d : ℕ) {L E N : Type u}
    [AddCommGroup L] [Module A L] [Module.Finite A L]
    [AddCommGroup E] [Module A E] [Module.Finite A E]
    [AddCommGroup N] [Module A N] [Module.Finite A N]
    {f : L →ₗ[A] E} {g : E →ₗ[A] N} (has : IsAlmostSplit A f g)
    {r : ℕ} {Y : Fin r → Type u} [∀ i, AddCommGroup (Y i)] [∀ i, Module A (Y i)]
    [∀ i, Module.Finite A (Y i)]
    {Q : Type u} [AddCommGroup Q] [Module A Q] [Module.Finite A Q] [Module.Projective A Q]
    (eE : E ≃ₗ[A] ((∀ i, Y i) × Q)) :
    ∃ (Kd : Type u) (_ : AddCommGroup Kd) (_ : Module A Kd) (_ : Module.Finite A Kd)
      (fd : (omegaIter K A d L).carrier →ₗ[A] Kd)
      (gd : Kd →ₗ[A] (omegaIter K A d N).carrier)
      (Qd : Type u) (_ : AddCommGroup Qd) (_ : Module A Qd) (_ : Module.Finite A Qd)
      (_ : Module.Projective A Qd),
      IsAlmostSplit A fd gd ∧
        Nonempty (Kd ≃ₗ[A] ((∀ i, (omegaIter K A d (Y i)).carrier) × Qd)) := by
  induction d with
  | zero =>
    exact ⟨E, inferInstance, inferInstance, inferInstance, f, g,
      Q, inferInstance, inferInstance, inferInstance, inferInstance, has, ⟨eE⟩⟩
  | succ d ih =>
    obtain ⟨Kd, _, _, _, fd, gd, Qd, _, _, _, _, hasd, ⟨eKd⟩⟩ := ih
    exact almostSplit_omega K A hasd eKd

include K in
/-- Transfer of `IsOmegaPeriodic` along an `A`-linear equivalence of indecomposable modules. -/
lemma isOmegaPeriodic_of_equiv {M N : Type u}
    [AddCommGroup M] [Module A M] [Module.Finite A M]
    [AddCommGroup N] [Module A N] [Module.Finite A N]
    (hM : IsIndecomposable A M) (hper : IsOmegaPeriodic A M) (e : M ≃ₗ[A] N) :
    IsOmegaPeriodic A N := by
  have hN := isIndecomposable_of_equiv A e hM
  obtain ⟨hnp, d, hd, ⟨ed⟩⟩ := (isOmegaPeriodic_iff K A hM).mp hper
  obtain ⟨ec⟩ := omegaIter_congr K A d e
  exact (isOmegaPeriodic_iff K A hN).mpr
    ⟨fun hp => hnp (Module.Projective.of_equiv e.symm), d, hd, ⟨ec.symm.trans (ed.trans e)⟩⟩

omit [Field K] [Algebra K A] [Module.Finite K A] [Module.Injective A A] in
/-- The extended periodic class: indecomposable `Ω`-periodic modules together with indecomposable
projective modules `P` whose Jacobson radical `jacSub A P` is indecomposable and `Ω`-periodic. -/
def InPerClass (X : Type u) [AddCommGroup X] [Module A X] : Prop :=
  IsIndecomposable A X ∧
    (IsOmegaPeriodic A X ∨
      (Module.Projective A X ∧
        IsIndecomposable A (jacSub A X) ∧ IsOmegaPeriodic A (jacSub A X)))

include K in
lemma inPerClass_of_equiv {X Y : Type u}
    [AddCommGroup X] [Module A X] [Module.Finite A X]
    [AddCommGroup Y] [Module A Y] [Module.Finite A Y]
    (hX : InPerClass A X) (e : X ≃ₗ[A] Y) : InPerClass A Y := by
  refine ⟨isIndecomposable_of_equiv A e hX.1, ?_⟩
  rcases hX.2 with hper | ⟨hp, hJi, hJp⟩
  · exact Or.inl (isOmegaPeriodic_of_equiv K A hX.1 hper e)
  · right
    have _ : Module.Finite A (jacSub A X) := finite_sub K A X (jacSub A X)
    have _ : Module.Finite A (jacSub A Y) := finite_sub K A Y (jacSub A Y)
    let eJ : jacSub A X ≃ₗ[A] jacSub A Y :=
      { toFun := fun x => ⟨e x.1, map_jacSub_le A e.toLinearMap ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y => ⟨e.symm y.1, map_jacSub_le A e.symm.toLinearMap ⟨y.1, y.2, rfl⟩⟩
        map_add' := fun a b => Subtype.ext (e.map_add a.1 b.1)
        map_smul' := fun c a => Subtype.ext (e.map_smul c a.1)
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
    have hXp : Module.Projective A X := hp
    exact ⟨Module.Projective.of_equiv e, isIndecomposable_of_equiv A eJ hJi,
      isOmegaPeriodic_of_equiv K A hJi hJp eJ⟩

omit [Module.Injective A A] in
include K in
/-- Decompose a finitely generated module into non-projective indecomposables and projective
indecomposables. -/
lemma split_nonproj_proj (E : Type u) [AddCommGroup E] [Module A E] [Module.Finite A E] :
    ∃ (r s : ℕ) (Y : Fin r → Type u) (_ : ∀ i, AddCommGroup (Y i))
      (_ : ∀ i, Module A (Y i)) (_ : ∀ i, Module.Finite A (Y i))
      (P : Fin s → Type u) (_ : ∀ j, AddCommGroup (P j))
      (_ : ∀ j, Module A (P j)) (_ : ∀ j, Module.Finite A (P j)),
      (∀ i, IsIndecomposable A (Y i) ∧ ¬ Module.Projective A (Y i)) ∧
      (∀ j, IsIndecomposable A (P j) ∧ Module.Projective A (P j)) ∧
      Nonempty (E ≃ₗ[A] ((∀ i, Y i) × (∀ j, P j))) := by
  classical
  obtain ⟨n, Z, gZ, mZ, fZ, hZi, ⟨eZ⟩⟩ := exists_indecomp_decomp K A E
  suffices h : ∀ (n : ℕ) (Z : Fin n → Type u) [∀ k, AddCommGroup (Z k)]
      [∀ k, Module A (Z k)] [∀ k, Module.Finite A (Z k)],
      (∀ k, IsIndecomposable A (Z k)) →
      ∃ (r s : ℕ) (Y : Fin r → Type u) (_ : ∀ i, AddCommGroup (Y i))
        (_ : ∀ i, Module A (Y i)) (_ : ∀ i, Module.Finite A (Y i))
        (P : Fin s → Type u) (_ : ∀ j, AddCommGroup (P j))
        (_ : ∀ j, Module A (P j)) (_ : ∀ j, Module.Finite A (P j)),
        (∀ i, IsIndecomposable A (Y i) ∧ ¬ Module.Projective A (Y i)) ∧
        (∀ j, IsIndecomposable A (P j) ∧ Module.Projective A (P j)) ∧
        Nonempty ((∀ k, Z k) ≃ₗ[A] ((∀ i, Y i) × (∀ j, P j))) by
    obtain ⟨r, s, Y, gY, mY, fY, P, gP, mP, fP, hY, hP, ⟨e⟩⟩ := h n Z hZi
    exact ⟨r, s, Y, gY, mY, fY, P, gP, mP, fP, hY, hP, ⟨eZ.trans e⟩⟩
  intro m; induction m with
  | zero =>
    intro Z _ _ _ _
    let E0 : Fin 0 → Type u := fun i => PUnit.{u + 1}
    refine ⟨0, 0, E0, inferInstance, inferInstance, inferInstance,
      E0, inferInstance, inferInstance, inferInstance,
      fun i => Fin.elim0 i, fun j => Fin.elim0 j,
      ⟨{ toFun := fun _ => (fun _ => PUnit.unit, fun _ => PUnit.unit)
         invFun := fun _ k => Fin.elim0 k
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl
         left_inv := fun _ => funext fun k => Fin.elim0 k
         right_inv := fun _ => rfl }⟩⟩
  | succ m ih =>
    intro Z _ _ _ hZ
    obtain ⟨r, s, Y, gY, mY, fY, P, gP, mP, fP, hY, hP, ⟨e⟩⟩ :=
      ih (fun k : Fin m => Z k.succ) (fun k => hZ k.succ)
    let split0 : (∀ k : Fin (m + 1), Z k) ≃ₗ[A] (Z 0 × ∀ k : Fin m, Z k.succ) :=
      { toFun := fun v => (v 0, fun k => v k.succ)
        invFun := fun p k => Fin.cases p.1 p.2 k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun v => funext fun k => Fin.cases rfl (fun _ => rfl) k
        right_inv := fun _ => rfl }
    let T0 : Fin 1 → Type u := fun _ => Z 0
    let gT0 : ∀ k, AddCommGroup (T0 k) := fun _ => inferInstance
    let mT0 : ∀ k, Module A (T0 k) := fun _ => inferInstance
    have fT0 : ∀ k, Module.Finite A (T0 k) := fun _ => inferInstance
    by_cases hp0 : Module.Projective A (Z 0)
    · let P' := addFam T0 P
      let _ := addCasesACG gT0 gP
      let _ := addCasesMod A gT0 gP mT0 mP
      have _ := addCasesFin A gT0 gP mT0 mP fT0 fP
      have hP' : ∀ j, @IsIndecomposable A _ (P' j) (addCasesACG gT0 gP j)
          (addCasesMod A gT0 gP mT0 mP j) ∧
          @Module.Projective A _ (P' j) (addCasesACG gT0 gP j).toAddCommMonoid
            (addCasesMod A gT0 gP mT0 mP j) := fun j => by
        change @IsIndecomposable A _ (addFam T0 P j) (addCasesACG gT0 gP j)
            (addCasesMod A gT0 gP mT0 mP j) ∧
          @Module.Projective A _ (addFam T0 P j) (addCasesACG gT0 gP j).toAddCommMonoid
            (addCasesMod A gT0 gP mT0 mP j)
        unfold addFam addCasesACG addCasesMod
        cases finSumFinEquiv.symm j with
        | inl _ => exact ⟨hZ 0, hp0⟩
        | inr b => exact hP b
      let e1 : (Z 0 × ((∀ i, Y i) × (∀ j, P j))) ≃ₗ[A] ((∀ i, Y i) × ((∀ k, T0 k) × (∀ j, P j))) :=
        { toFun := fun x => (x.2.1, (fun _ => x.1, x.2.2))
          invFun := fun y => (y.2.1 0, (y.1, y.2.2))
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun y => Prod.ext rfl (Prod.ext (funext fun k => by
            rw [Subsingleton.elim k 0]) rfl) }
      exact ⟨r, 1 + s, Y, gY, mY, fY, P', addCasesACG gT0 gP, addCasesMod A gT0 gP mT0 mP,
        addCasesFin A gT0 gP mT0 mP fT0 fP, hY, hP',
        ⟨(split0.trans ((LinearEquiv.refl A (Z 0)).prodCongr e)).trans
          (e1.trans ((LinearEquiv.refl A _).prodCongr (prodPiEquiv A T0 P)))⟩⟩
    · let Y' := addFam T0 Y
      let _ := addCasesACG gT0 gY
      let _ := addCasesMod A gT0 gY mT0 mY
      have _ := addCasesFin A gT0 gY mT0 mY fT0 fY
      have hY' : ∀ i, @IsIndecomposable A _ (Y' i) (addCasesACG gT0 gY i)
          (addCasesMod A gT0 gY mT0 mY i) ∧
          ¬ @Module.Projective A _ (Y' i) (addCasesACG gT0 gY i).toAddCommMonoid
            (addCasesMod A gT0 gY mT0 mY i) := fun i => by
        change @IsIndecomposable A _ (addFam T0 Y i) (addCasesACG gT0 gY i)
            (addCasesMod A gT0 gY mT0 mY i) ∧
          ¬ @Module.Projective A _ (addFam T0 Y i) (addCasesACG gT0 gY i).toAddCommMonoid
            (addCasesMod A gT0 gY mT0 mY i)
        unfold addFam addCasesACG addCasesMod
        cases finSumFinEquiv.symm i with
        | inl _ => exact ⟨hZ 0, hp0⟩
        | inr b => exact hY b
      let e1 : (Z 0 × ((∀ i, Y i) × (∀ j, P j))) ≃ₗ[A] (((∀ k, T0 k) × (∀ i, Y i)) × (∀ j, P j)) :=
        { toFun := fun x => ((fun _ => x.1, x.2.1), x.2.2)
          invFun := fun y => (y.1.1 0, (y.1.2, y.2))
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun y => Prod.ext (Prod.ext (funext fun k => by
            rw [Subsingleton.elim k 0]) rfl) rfl }
      exact ⟨1 + r, s, Y', addCasesACG gT0 gY, addCasesMod A gT0 gY mT0 mY,
        addCasesFin A gT0 gY mT0 mY fT0 fY, P, gP, mP, fP, hY', hP,
        ⟨(split0.trans ((LinearEquiv.refl A (Z 0)).prodCongr e)).trans
          (e1.trans ((prodPiEquiv A T0 Y).prodCongr (LinearEquiv.refl A _)))⟩⟩

include K in
/-- Closure of `InPerClass` along an almost split sequence ending in an `Ω`-periodic module: if
`0 → L → E → N → 0` is almost split and `N` is `Ω`-periodic, then `L` is `Ω`-periodic and every
indecomposable direct summand of `E` lies in `InPerClass A`. -/
lemma almostSplit_ending_inPerClass {L E N : Type u}
    [AddCommGroup L] [Module A L] [Module.Finite A L]
    [AddCommGroup E] [Module A E] [Module.Finite A E]
    [AddCommGroup N] [Module A N] [Module.Finite A N]
    {f : L →ₗ[A] E} {g : E →ₗ[A] N} (has : IsAlmostSplit A f g) (hNper : IsOmegaPeriodic A N) :
    IsOmegaPeriodic A L ∧
      ∀ (X : Type u) [AddCommGroup X] [Module A X] [Module.Finite A X],
        IsIndecomposable A X →
        (∃ (ι : X →ₗ[A] E) (π : E →ₗ[A] X), π.comp ι = LinearMap.id) →
        InPerClass A X := by
  classical
  obtain ⟨hLnp, hNnp⟩ := isAlmostSplit_ends_not_proj K A has
  obtain ⟨_, d, hd, ⟨ed⟩⟩ := (isOmegaPeriodic_iff K A has.2.1).mp hNper
  obtain ⟨r, s, Y, gY, mY, fY, P, gP, mP, fP, hY, hP, ⟨eE⟩⟩ := split_nonproj_proj K A E
  have _ : ∀ j, Module.Projective A (P j) := fun j => (hP j).2
  have _ : Module.Projective A (∀ j, P j) := projective_pi_fin A P
  have _ : Module.Finite A (∀ j, P j) := by
    obtain ⟨m, Q, _, _, _, _, ⟨eQ⟩⟩ :=
      (⟨s, P, gP, mP, fP, fun j => (hP j).1, ⟨LinearEquiv.refl A (∀ j, P j)⟩⟩ :
        ∃ (m : ℕ) (Q : Fin m → Type u) (_ : ∀ j, AddCommGroup (Q j))
          (_ : ∀ j, Module A (Q j)) (_ : ∀ j, Module.Finite A (Q j)),
          (∀ j, IsIndecomposable A (Q j)) ∧ Nonempty ((∀ j, P j) ≃ₗ[A] ∀ j, Q j))
    let _ : Module K (∀ j, P j) := kMod K A (∀ j, P j)
    have _ : IsScalarTower K A (∀ j, P j) := kMod_isScalarTower K A (∀ j, P j)
    have hfin : ∀ (t : ℕ) (U : Fin t → Type u) [∀ j, AddCommGroup (U j)]
        [∀ j, Module A (U j)] [∀ j, Module.Finite A (U j)], Module.Finite A (∀ j, U j) := by
      intro t; induction t with
      | zero =>
        intro U _ _ _; refine ⟨⟨∅, ?_⟩⟩; rw [eq_top_iff]; intro v _
        rw [show v = 0 from funext fun j => Fin.elim0 j]; exact zero_mem _
      | succ t ih =>
        intro U _ _ _
        have _ := ih (fun j : Fin t => U j.succ)
        have _ := finite_prod A (U 0) (∀ j : Fin t, U j.succ)
        let f0 : (U 0 × ∀ j : Fin t, U j.succ) →ₗ[A] ∀ j : Fin (t + 1), U j :=
          { toFun := fun p j => Fin.cases p.1 p.2 j
            map_add' := fun _ _ => funext fun j => Fin.cases rfl (fun _ => rfl) j
            map_smul' := fun _ _ => funext fun j => Fin.cases rfl (fun _ => rfl) j }
        exact Module.Finite.of_surjective f0 fun v =>
          ⟨(v 0, fun j => v j.succ), funext fun j => Fin.cases rfl (fun _ => rfl) j⟩
    exact hfin s P
  obtain ⟨Kd, _, _, _, fd, gd, Qd, _, _, _, _, hasd, ⟨eKd⟩⟩ :=
    almostSplit_omegaIter K A d has eE
  obtain ⟨⟨eL⟩, ⟨eEK⟩⟩ := almostSplit_unique_ending K A hasd has ed
  have hLper : IsOmegaPeriodic A L :=
    (isOmegaPeriodic_iff K A has.1).mpr ⟨hLnp, d, hd, ⟨eL⟩⟩
  -- Every non-projective summand `Y i` is `Ω`-periodic (via the permutation induced by `Ω^d`).
  have hYper : ∀ i : Fin r, IsOmegaPeriodic A (Y i) := by
    let Yd : Fin r → Type u := fun i => (omegaIter K A d (Y i)).carrier
    have hYdi : ∀ i, IsIndecomposable A (Yd i) ∧ ¬ Module.Projective A (Yd i) := fun i =>
      omegaIter_indecomp_nonproj K A d (hY i).1 (hY i).2
    obtain ⟨σ, hσ⟩ := krull_schmidt_nonproj K A
      (fun i => (hYdi i).1) (fun i => (hYdi i).2)
      (fun i => (hY i).1) (fun i => (hY i).2) (eKd.symm.trans (eEK.trans eE))
    have hiter : ∀ (k : ℕ) (i : Fin r),
        Nonempty ((omegaIter K A (k * d) (Y i)).carrier ≃ₗ[A] Y ((σ^[k]) i)) := fun k => by
      induction k with
      | zero => intro i; rw [zero_mul]; exact ⟨LinearEquiv.refl A (Y i)⟩
      | succ k ih =>
        intro i
        obtain ⟨ek⟩ := ih i
        have hmul : (k + 1) * d = d + k * d := by ring
        obtain ⟨eadd⟩ := omegaIter_add K A d (k * d) (Y i)
        obtain ⟨econ⟩ := omegaIter_congr K A d ek
        obtain ⟨es⟩ := hσ ((σ^[k]) i)
        rw [hmul, Function.iterate_succ_apply']
        exact ⟨eadd.trans (econ.trans es)⟩
    have hnotinj : ¬ Function.Injective (fun m : ℕ => (σ ^ m : Equiv.Perm (Fin r))) :=
      not_injective_infinite_finite _
    have hex_pow : ∃ k : ℕ, 0 < k ∧ (σ ^ k : Equiv.Perm (Fin r)) = 1 := by
      by_contra! hall
      apply hnotinj
      intro a b hab
      change σ ^ a = σ ^ b at hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : σ ^ (b - a) = 1 := by
          have hb : b = b - a + a := (Nat.sub_add_cancel hlt.le).symm
          rw [hb, pow_add] at hab
          exact mul_right_cancel (hab.symm.trans (one_mul (σ ^ a)).symm)
        exact hall (b - a) (Nat.sub_pos_of_lt hlt) h1
      · have h1 : σ ^ (a - b) = 1 := by
          have ha : a = a - b + b := (Nat.sub_add_cancel hgt.le).symm
          rw [ha, pow_add] at hab
          exact mul_right_cancel (hab.trans (one_mul (σ ^ b)).symm)
        exact hall (a - b) (Nat.sub_pos_of_lt hgt) h1
    obtain ⟨k, hk, hσk⟩ := hex_pow
    intro i
    obtain ⟨ekd⟩ := hiter k i
    have hfix : (σ^[k]) i = i := by
      change (σ ^ k) i = i; rw [hσk]; rfl
    rw [hfix] at ekd
    exact (isOmegaPeriodic_iff K A (hY i).1).mpr ⟨(hY i).2, k * d, Nat.mul_pos hk hd, ⟨ekd⟩⟩
  refine ⟨hLper, fun X _ _ _ hX ⟨ιX, πX, hπX⟩ => ?_⟩
  by_cases hXp : Module.Projective A X
  · -- Projective-injective middle summand: `L ≃ₗ[A] jacSub A X`, so `X ∈ InPerClass A`!
    have _ : Module.Projective A X := hXp
    have hXinj : Module.Injective A X := injective_of_fg_proj K A X
    have _ : Nontrivial X := hX.1
    have _ : Nontrivial L := has.1.1
    have hpf_ne : πX.comp f ≠ 0 := fun h0 => by
      have hgi : Function.Injective (g.comp ιX) := fun x₁ x₂ hx => by
        have hk : ιX (x₁ - x₂) ∈ LinearMap.range f := by
          rw [← has.2.2.2.2.1]; change (g.comp ιX) (x₁ - x₂) = 0
          rw [map_sub]; exact sub_eq_zero.mpr hx
        rcases hk with ⟨l, hl⟩
        have h1 : x₁ - x₂ = (πX.comp f) l := by
          have hp : πX (ιX (x₁ - x₂)) = x₁ - x₂ := LinearMap.congr_fun hπX (x₁ - x₂)
          rw [← hp]; exact congr_arg πX hl.symm
        apply eq_of_sub_eq_zero; rw [h1, h0]; rfl
      obtain ⟨rX, hrX⟩ := hXinj.out (g.comp ιX) hgi LinearMap.id
      have hbij := equiv_of_retract_indecomp A has.2.1 (LinearMap.ext hrX)
      exact hNnp (Module.Projective.of_equiv (LinearEquiv.ofBijective (g.comp ιX) hbij))
    have hpf_nsurj : ¬ Function.Surjective (πX.comp f) := fun hsurj => by
      obtain ⟨sX, hsX⟩ := Module.projective_lifting_property (πX.comp f) LinearMap.id hsurj
      have hbij := equiv_of_retract_indecomp A has.1 hsX
      exact hLnp (Module.Projective.of_equiv (LinearEquiv.ofBijective sX hbij))
    let J := jacSub A X
    have _ : Module.Finite A J := finite_sub K A X J
    have hrle : LinearMap.range (πX.comp f) ≤ J :=
      (indecomp_proj_jacSub K A hX).2 _ (lt_top_iff_ne_top.mpr fun ht =>
        hpf_nsurj (LinearMap.range_eq_top.mp ht))
    have hJne : J ≠ ⊥ := fun hb => hpf_ne (LinearMap.ext fun l => by
      have hm : (πX.comp f) l ∈ J := hrle ⟨l, rfl⟩
      rw [hb] at hm; exact hm)
    obtain ⟨S, hS⟩ := exists_simple_sub K A X
    have hJi : IsIndecomposable A J := (almostSplit_proj_standard K A hX hJne hS).1
    obtain ⟨α, hα⟩ := lift_range A (f := J.subtype) Subtype.val_injective (πX.comp f)
      fun l => ⟨⟨(πX.comp f) l, hrle ⟨l, rfl⟩⟩, rfl⟩
    have hsplit : ∃ rJ : J →ₗ[A] L, rJ.comp α = LinearMap.id := by
      by_contra hnsJ
      obtain ⟨β, hβ⟩ := isAlmostSplit_left_lift K A has α hnsJ
      obtain ⟨γ, hγ⟩ := factor_surj_ker A has.2.2.2.1 (πX - J.subtype.comp β) fun e he => by
        have her : e ∈ LinearMap.range f := has.2.2.2.2.1 ▸ he
        rcases her with ⟨l, rfl⟩
        change πX (f l) - (β (f l)).1 = 0
        rw [show β (f l) = α l from LinearMap.congr_fun hβ l,
          show (α l).1 = πX (f l) from LinearMap.congr_fun hα l, sub_self]
      have h1 : (J.subtype.comp (β.comp ιX) : Module.End A X) + γ.comp (g.comp ιX) = 1 :=
        LinearMap.ext fun x => by
          have hc : γ (g (ιX x)) = πX (ιX x) - (β (ιX x)).1 := LinearMap.congr_fun hγ (ιX x)
          change (β (ιX x)).1 + γ (g (ιX x)) = x
          rw [hc, add_sub_cancel]; exact LinearMap.congr_fun hπX x
      rcases isUnit_or_isUnit_one_sub_end K A hX (J.subtype.comp (β.comp ιX)) with hu | hu'
      · have hJtop : J = ⊤ := by
          rw [eq_top_iff]; intro x _
          obtain ⟨y, rfl⟩ := ((isUnit_end_iff A _).mp hu).2 x
          exact (β (ιX y)).2
        exact (lt_top_iff_ne_top.mp (jacSub_lt_top K A X)) hJtop
      · have heq : (1 : Module.End A X) - J.subtype.comp (β.comp ιX) = γ.comp (g.comp ιX) :=
          eq_of_sub_eq_zero (by rw [← h1]; abel)
        rw [heq] at hu'
        let eu := LinearEquiv.ofBijective (γ.comp (g.comp ιX)) ((isUnit_end_iff A _).mp hu')
        have hbij := equiv_of_retract_indecomp A has.2.1
          (i := g.comp ιX) (r := eu.symm.toLinearMap.comp γ)
          (LinearMap.ext fun x => eu.symm_apply_apply x)
        exact hNnp (Module.Projective.of_equiv (LinearEquiv.ofBijective (g.comp ιX) hbij))
    obtain ⟨rJ, hrJ⟩ := hsplit
    let eLJ := LinearEquiv.ofBijective α (equiv_of_retract_indecomp A hJi hrJ)
    exact ⟨hX, Or.inr ⟨hXp, hJi, isOmegaPeriodic_of_equiv K A has.1 hLper eLJ⟩⟩
  · -- Non-projective middle summand: isomorphic to some `Y i` by Krull-Schmidt!
    let K' := LinearMap.ker πX
    have _ : Module.Finite A K' := finite_sub K A E K'
    obtain ⟨q, W, gW, mW, fW, hWi, ⟨eK'⟩⟩ := exists_indecomp_decomp K A K'
    let eXK : (X × K') ≃ₗ[A] E :=
      { toFun := fun p => ιX p.1 + p.2.1
        invFun := fun e => (πX e, ⟨e - ιX (πX e), by
          change πX (e - ιX (πX e)) = 0
          rw [map_sub, show πX (ιX (πX e)) = πX e from LinearMap.congr_fun hπX (πX e), sub_self]⟩)
        map_add' := fun a b => by simp; abel
        map_smul' := fun c a => by simp [smul_add]
        left_inv := fun p => Prod.ext
          (by change πX (ιX p.1 + p.2.1) = p.1
              rw [map_add, show πX (ιX p.1) = p.1 from LinearMap.congr_fun hπX p.1,
                show πX p.2.1 = 0 from p.2.2, add_zero])
          (Subtype.ext (by
            change ιX p.1 + p.2.1 - ιX (πX (ιX p.1 + p.2.1)) = p.2.1
            rw [map_add, show πX (ιX p.1) = p.1 from LinearMap.congr_fun hπX p.1,
              show πX p.2.1 = 0 from p.2.2, add_zero, add_sub_cancel_left]))
        right_inv := fun e => add_sub_cancel (ιX (πX e)) e }
    let TX : Fin 1 → Type u := fun _ => X
    let gTX : ∀ k, AddCommGroup (TX k) := fun _ => inferInstance
    let mTX : ∀ k, Module A (TX k) := fun _ => inferInstance
    have fTX : ∀ k, Module.Finite A (TX k) := fun _ => inferInstance
    let _ := addCasesACG gTX gW; let _ := addCasesMod A gTX gW mTX mW
    have _ := addCasesFin A gTX gW mTX mW fTX fW
    let _ := addCasesACG gY gP; let _ := addCasesMod A gY gP mY mP
    have _ := addCasesFin A gY gP mY mP fY fP
    let e1 : (∀ a, addFam TX W a) ≃ₗ[A] (∀ b, addFam Y P b) :=
      (prodPiEquiv A TX W).symm.trans
        ((((LinearEquiv.funUnique (Fin 1) A X).prodCongr eK'.symm).trans eXK).trans
          (eE.trans (prodPiEquiv A Y P)))
    have hL_ind := addCasesInd A gTX gW mTX mW (fun _ => hX) hWi
    have hR_ind := addCasesInd A gY gP mY mP (fun i => (hY i).1) (fun j => (hP j).1)
    obtain ⟨τ, hτ⟩ := @krull_schmidt K _ A _ _ _ _ _ (addFam TX W)
      (addCasesACG gTX gW) (addCasesMod A gTX gW mTX mW)
      (addCasesFin A gTX gW mTX mW fTX fW) (addFam Y P)
      (addCasesACG gY gP) (addCasesMod A gY gP mY mP)
      (addCasesFin A gY gP mY mP fY fP) hL_ind hR_ind ⟨e1⟩
    let a₀ : Fin (1 + q) := finSumFinEquiv (Sum.inl 0)
    obtain ⟨ea⟩ := hτ a₀
    obtain ⟨einl0⟩ := addFam_inl_equiv A gTX gW mTX mW 0
    let eXa : X ≃ₗ[A] addFam Y P (τ a₀) := einl0.symm.trans ea
    have hcases : ∀ (b : Fin (r + s)), (X ≃ₗ[A] addFam Y P b) → InPerClass A X := fun b eXb => by
      cases hb : finSumFinEquiv.symm b with
      | inl i =>
        have hfb : b = finSumFinEquiv (Sum.inl i) := by rw [← hb, Equiv.apply_symm_apply]
        subst hfb
        obtain ⟨ei⟩ := addFam_inl_equiv A gY gP mY mP i
        exact ⟨hX, Or.inl (isOmegaPeriodic_of_equiv K A (hY i).1 (hYper i) (eXb.trans ei).symm)⟩
      | inr j =>
        have hfb : b = finSumFinEquiv (Sum.inr j) := by rw [← hb, Equiv.apply_symm_apply]
        subst hfb
        obtain ⟨ej⟩ := addFam_inr_equiv A gY gP mY mP j
        have _ := (hP j).2
        exact absurd (Module.Projective.of_equiv (eXb.trans ej).symm) hXp
    exact hcases (τ a₀) eXa

include K in
/-- Closure of `InPerClass` along an almost split sequence starting in an `Ω`-periodic module. -/
lemma almostSplit_starting_inPerClass {L E N : Type u}
    [AddCommGroup L] [Module A L] [Module.Finite A L]
    [AddCommGroup E] [Module A E] [Module.Finite A E]
    [AddCommGroup N] [Module A N] [Module.Finite A N]
    {f : L →ₗ[A] E} {g : E →ₗ[A] N} (has : IsAlmostSplit A f g) (hLper : IsOmegaPeriodic A L) :
    IsOmegaPeriodic A N ∧
      ∀ (X : Type u) [AddCommGroup X] [Module A X] [Module.Finite A X],
        IsIndecomposable A X →
        (∃ (ι : X →ₗ[A] E) (π : E →ₗ[A] X), π.comp ι = LinearMap.id) →
        InPerClass A X := by
  obtain ⟨_, hNnp⟩ := isAlmostSplit_ends_not_proj K A has
  obtain ⟨_, d, hd, ⟨ed⟩⟩ := (isOmegaPeriodic_iff K A has.1).mp hLper
  obtain ⟨r, s, Y, _, _, _, P, _, _, _, _, hP, ⟨eE⟩⟩ := split_nonproj_proj K A E
  have _ : ∀ j, Module.Projective A (P j) := fun j => (hP j).2
  have _ : Module.Projective A (∀ j, P j) := projective_pi_fin A P
  obtain ⟨Kd, _, _, _, fd, gd, _, _, _, _, _, hasd, _⟩ :=
    almostSplit_omegaIter K A d has eE
  obtain ⟨⟨eN⟩, _⟩ := almostSplit_unique_starting K A hasd has ed
  have hNper : IsOmegaPeriodic A N :=
    (isOmegaPeriodic_iff K A has.2.1).mpr ⟨hNnp, d, hd, ⟨eN⟩⟩
  exact ⟨hNper, (almostSplit_ending_inPerClass K A has hNper).2⟩

include K in
/-- One-step left factorization inside `InPerClass`: any map `h : X →ₗ[A] Z` from `X ∈ InPerClass`
to an indecomposable module `Z` not isomorphic to `X` is a finite sum of composites `v_i ∘ f_i`
through modules `W_i ∈ InPerClass` with `f_i : X →ₗ[A] W_i` non-bijective. -/
lemma inPerClass_factor_left {X Z : Type u}
    [AddCommGroup X] [Module A X] [Module.Finite A X]
    [AddCommGroup Z] [Module A Z] [Module.Finite A Z]
    (hX : InPerClass A X) (hZ : IsIndecomposable A Z) (hno : IsEmpty (X ≃ₗ[A] Z))
    (h : X →ₗ[A] Z) :
    ∃ (r : ℕ) (W : Fin r → FGMod A) (f : ∀ i, X →ₗ[A] (W i).carrier)
      (v : ∀ i, (W i).carrier →ₗ[A] Z),
      (∀ i, InPerClass A (W i).carrier ∧ ¬ Function.Bijective (f i)) ∧
      h = ∑ i, (v i).comp (f i) := by
  have _ : Nontrivial X := hX.1.1
  rcases hX.2 with hper | ⟨hp, hJi, hJp⟩
  · obtain ⟨E, N, _, _, _, _, _, _, f₀, g₀, has⟩ :=
      exists_almostSplit_starting K A hX.1 hper.1
    have hcl := (almostSplit_starting_inPerClass K A has hper).2
    have hns : ¬ ∃ rX : Z →ₗ[A] X, rX.comp h = LinearMap.id := fun ⟨rX, hrX⟩ =>
      hno.false (LinearEquiv.ofBijective h (equiv_of_retract_indecomp A hZ hrX))
    obtain ⟨v₀, hv₀⟩ := isAlmostSplit_left_lift K A has h hns
    obtain ⟨r, W, _, _, _, hWi, ⟨eW⟩⟩ := exists_indecomp_decomp K A E
    let πi : ∀ i : Fin r, E →ₗ[A] W i := fun i =>
      { toFun := fun e => eW e i
        map_add' := fun a b => by rw [map_add]; rfl
        map_smul' := fun c a => by rw [map_smul]; rfl }
    let ιi : ∀ i : Fin r, W i →ₗ[A] E := fun i => eW.symm.toLinearMap.comp (piSingle A W i)
    have hret : ∀ i, (πi i).comp (ιi i) = LinearMap.id := fun i => LinearMap.ext fun w => by
      change eW (eW.symm (Pi.single i w)) i = w
      rw [eW.apply_symm_apply, Pi.single_eq_same]
    refine ⟨r, fun i => ⟨W i⟩, fun i => (πi i).comp f₀, fun i => v₀.comp (ιi i), fun i => ?_, ?_⟩
    · refine ⟨hcl (W i) (hWi i) ⟨ιi i, πi i, hret i⟩, fun hbij => ?_⟩
      let ei := LinearEquiv.ofBijective ((πi i).comp f₀) hbij
      exact not_split_mono_of_not_split_epi A has.2.2.2.1 has.2.2.2.2.1 has.2.2.2.2.2.1
        ⟨ei.symm.toLinearMap.comp (πi i), LinearMap.ext ei.symm_apply_apply⟩
    · ext x
      rw [← hv₀]; change v₀ (f₀ x) = (∑ i : Fin r, (v₀.comp (ιi i)).comp ((πi i).comp f₀)) x
      rw [LinearMap.sum_apply]
      conv_lhs => rw [← eW.symm_apply_apply (f₀ x), ← Finset.univ_sum_single (eW (f₀ x)),
        map_sum, map_sum]
      rfl
  · have _ : Module.Projective A X := hp
    have _ : Module.Finite A (jacSub A X) := finite_sub K A X (jacSub A X)
    have hXinj : Module.Injective A X := injective_of_fg_proj K A X
    have hJne : jacSub A X ≠ ⊥ := Submodule.nontrivial_iff_ne_bot.mp hJi.1
    obtain ⟨S, hS⟩ := exists_simple_sub K A X
    obtain ⟨_, _, hQSi, _, E, _, _, _, f₀, g₀, has, _⟩ :=
      almostSplit_proj_standard K A hX.1 hJne hS
    have _ : Module.Finite A (X ⧸ S) :=
      Module.Finite.of_surjective S.mkQ (Submodule.Quotient.mk_surjective S)
    have hQSper : IsOmegaPeriodic A (X ⧸ S) :=
      (almostSplit_starting_inPerClass K A has hJp).1
    have hkn : LinearMap.ker h ≠ ⊥ := fun hb => by
      obtain ⟨rX, hrX⟩ := hXinj.out h (LinearMap.ker_eq_bot.mp hb) LinearMap.id
      exact hno.false (LinearEquiv.ofBijective h
        (equiv_of_retract_indecomp A hZ (LinearMap.ext hrX)))
    have hSk : S ≤ LinearMap.ker h := essential_simple_of_indecomp_inj K A hX.1 hS _ hkn
    let v₀ : (X ⧸ S) →ₗ[A] Z := Submodule.liftQ S h hSk
    refine ⟨1, fun _ => ⟨X ⧸ S⟩, fun _ => S.mkQ, fun _ => v₀, fun _ => ?_, ?_⟩
    · refine ⟨⟨hQSi, Or.inl hQSper⟩, fun hbij => ?_⟩
      have _ : Nontrivial S := hS.nontrivial
      obtain ⟨s, hs⟩ := exists_ne (0 : S)
      exact hs (Subtype.ext (hbij.1 (show S.mkQ s.1 = S.mkQ 0 by
        rw [map_zero, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr s.2])))
    · ext x; simp [v₀]

include K in
/-- One-step right factorization inside `InPerClass`: any map `h : Z →ₗ[A] X` from an
indecomposable module `Z` not isomorphic to `X` into `X ∈ InPerClass` is a finite sum of composites
`g_i ∘ u_i` through modules `W_i ∈ InPerClass` with `g_i : W_i →ₗ[A] X` non-bijective. -/
lemma inPerClass_factor_right {X Z : Type u}
    [AddCommGroup X] [Module A X] [Module.Finite A X]
    [AddCommGroup Z] [Module A Z] [Module.Finite A Z]
    (hX : InPerClass A X) (hZ : IsIndecomposable A Z) (hno : IsEmpty (X ≃ₗ[A] Z))
    (h : Z →ₗ[A] X) :
    ∃ (r : ℕ) (W : Fin r → FGMod A) (u : ∀ i, Z →ₗ[A] (W i).carrier)
      (g : ∀ i, (W i).carrier →ₗ[A] X),
      (∀ i, InPerClass A (W i).carrier ∧ ¬ Function.Bijective (g i)) ∧
      h = ∑ i, (g i).comp (u i) := by
  have _ : Nontrivial X := hX.1.1
  rcases hX.2 with hper | ⟨hp, hJi, hJp⟩
  · obtain ⟨L, E, _, _, _, _, _, _, f₀, g₀, has⟩ :=
      exists_almostSplit_ending K A hX.1 hper.1
    have hcl := (almostSplit_ending_inPerClass K A has hper).2
    have hns : ¬ ∃ sX : X →ₗ[A] Z, h.comp sX = LinearMap.id := fun ⟨sX, hsX⟩ =>
      hno.false (LinearEquiv.ofBijective sX (equiv_of_retract_indecomp A hZ hsX))
    obtain ⟨u₀, hu₀⟩ := has.2.2.2.2.2.2 Z h hns
    obtain ⟨r, W, _, _, _, hWi, ⟨eW⟩⟩ := exists_indecomp_decomp K A E
    let πi : ∀ i : Fin r, E →ₗ[A] W i := fun i =>
      { toFun := fun e => eW e i
        map_add' := fun a b => by rw [map_add]; rfl
        map_smul' := fun c a => by rw [map_smul]; rfl }
    let ιi : ∀ i : Fin r, W i →ₗ[A] E := fun i => eW.symm.toLinearMap.comp (piSingle A W i)
    have hret : ∀ i, (πi i).comp (ιi i) = LinearMap.id := fun i => LinearMap.ext fun w => by
      change eW (eW.symm (Pi.single i w)) i = w
      rw [eW.apply_symm_apply, Pi.single_eq_same]
    refine ⟨r, fun i => ⟨W i⟩, fun i => (πi i).comp u₀, fun i => g₀.comp (ιi i), fun i => ?_, ?_⟩
    · refine ⟨hcl (W i) (hWi i) ⟨ιi i, πi i, hret i⟩, fun hbij => ?_⟩
      let ei := LinearEquiv.ofBijective (g₀.comp (ιi i)) hbij
      exact has.2.2.2.2.2.1 ⟨(ιi i).comp ei.symm.toLinearMap, LinearMap.ext ei.apply_symm_apply⟩
    · ext z
      rw [← hu₀]; change g₀ (u₀ z) = (∑ i : Fin r, (g₀.comp (ιi i)).comp ((πi i).comp u₀)) z
      rw [LinearMap.sum_apply]
      conv_lhs => rw [← eW.symm_apply_apply (u₀ z), ← Finset.univ_sum_single (eW (u₀ z)),
        map_sum, map_sum]
      rfl
  · have _ : Module.Projective A X := hp
    let J := jacSub A X
    have _ : Module.Finite A J := finite_sub K A X J
    have hnsurj : ¬ Function.Surjective h := fun hsurj => by
      obtain ⟨sX, hsX⟩ := Module.projective_lifting_property h LinearMap.id hsurj
      exact hno.false (LinearEquiv.ofBijective sX (equiv_of_retract_indecomp A hZ hsX))
    have hrle : LinearMap.range h ≤ J :=
      (indecomp_proj_jacSub K A hX.1).2 _ (lt_top_iff_ne_top.mpr fun ht =>
        hnsurj (LinearMap.range_eq_top.mp ht))
    obtain ⟨u₀, hu₀⟩ := lift_range A (f := J.subtype) Subtype.val_injective h
      fun z => ⟨⟨h z, hrle ⟨z, rfl⟩⟩, rfl⟩
    refine ⟨1, fun _ => ⟨J⟩, fun _ => u₀, fun _ => J.subtype, fun _ => ?_, ?_⟩
    · refine ⟨⟨hJi, Or.inl hJp⟩, fun hbij => ?_⟩
      obtain ⟨x, _, hxJ⟩ := SetLike.exists_of_lt (jacSub_lt_top K A X)
      obtain ⟨j, hj⟩ := hbij.2 x
      exact hxJ (hj ▸ j.2)
    · ext z; simp [← hu₀]

end PeriodicClosure

/-! ### Section 6: Harada-Sai lemma, Auslander bounded-length theorem, and main theorems -/

section HaradaSaiMain

variable (K : Type u) [Field K] (A : Type u) [Ring A] [Algebra K A] [Module.Finite K A]

/-- `RadChain K A b s f` means `f : X →ₗ[A] Y` is a composite of `s` non-bijective `A`-linear maps
between finitely generated indecomposable left `A`-modules of `K`-dimension at most `b`. -/
inductive RadChain (b : ℕ) :
    (s : ℕ) → {X Y : Type u} → [AddCommGroup X] → [Module A X] → [Module.Finite A X] →
    [AddCommGroup Y] → [Module A Y] → [Module.Finite A Y] → (X →ₗ[A] Y) → Prop
  | refl {X : Type u} [AddCommGroup X] [Module A X] [Module.Finite A X]
      (hX : IsIndecomposable A X) (hb : kdim K A X ≤ b) :
      RadChain b 0 (LinearMap.id : X →ₗ[A] X)
  | cons {s : ℕ} {X Y Z : Type u}
      [AddCommGroup X] [Module A X] [Module.Finite A X]
      [AddCommGroup Y] [Module A Y] [Module.Finite A Y]
      [AddCommGroup Z] [Module A Z] [Module.Finite A Z]
      (hX : IsIndecomposable A X) (hbX : kdim K A X ≤ b)
      (hY : IsIndecomposable A Y) (hbY : kdim K A Y ≤ b)
      {f : X →ₗ[A] Y} (hf : ¬ Function.Bijective f)
      {g : Y →ₗ[A] Z} (hg : RadChain b s g) :
      RadChain b (s + 1) (g.comp f)

omit [Module.Finite K A] in
lemma radChain_snoc {b s : ℕ} {X Y Z : Type u}
    [AddCommGroup X] [Module A X] [Module.Finite A X]
    [AddCommGroup Y] [Module A Y] [Module.Finite A Y]
    [AddCommGroup Z] [Module A Z] [Module.Finite A Z]
    {f : X →ₗ[A] Y} (hf : RadChain K A b s f)
    {g : Y →ₗ[A] Z} (hg : ¬ Function.Bijective g)
    (hZ : IsIndecomposable A Z) (hbZ : kdim K A Z ≤ b) :
    RadChain K A b (s + 1) (g.comp f) := by
  induction hf with
  | refl hX hbX =>
    simpa using RadChain.cons hX hbX hZ hbZ hg (RadChain.refl hZ hbZ)
  | cons hX hbX hY hbY hf₀ _ ih =>
    rw [← LinearMap.comp_assoc]
    exact RadChain.cons hX hbX hY hbY hf₀ (ih hg)

omit [Module.Finite K A] in
lemma radChain_split {b s₁ s₂ : ℕ} {X Z : Type u}
    [AddCommGroup X] [Module A X] [Module.Finite A X]
    [AddCommGroup Z] [Module A Z] [Module.Finite A Z]
    {h : X →ₗ[A] Z} (hh : RadChain K A b (s₁ + 1 + s₂) h) :
    ∃ (U V : FGMod A) (f₁ : X →ₗ[A] U.carrier) (m : U.carrier →ₗ[A] V.carrier)
      (f₂ : V.carrier →ₗ[A] Z),
      IsIndecomposable A U.carrier ∧ kdim K A U.carrier ≤ b ∧
      IsIndecomposable A V.carrier ∧ kdim K A V.carrier ≤ b ∧
      ¬ Function.Bijective m ∧
      RadChain K A b s₁ f₁ ∧ RadChain K A b s₂ f₂ ∧
      h = f₂.comp (m.comp f₁) := by
  induction s₁ generalizing X with
  | zero =>
    rw [zero_add, add_comm 1 s₂] at hh
    cases hh with
    | cons hX hbX hY hbY hf hg =>
      exact ⟨⟨X⟩, ⟨_⟩, LinearMap.id, _, _, hX, hbX, hY, hbY, hf,
        RadChain.refl hX hbX, hg, rfl⟩
  | succ s₁ ih =>
    have heq : s₁ + 1 + 1 + s₂ = (s₁ + 1 + s₂) + 1 := by omega
    rw [heq] at hh
    cases hh with
    | cons hX hbX hY hbY hf hg =>
      obtain ⟨U, V, f₁, m, f₂, hU, hbU, hV, hbV, hm, hc₁, hc₂, rfl⟩ := ih hg
      exact ⟨U, V, f₁.comp _, m, f₂, hU, hbU, hV, hbV, hm,
        RadChain.cons hX hbX hY hbY hf hc₁, hc₂, by simp [LinearMap.comp_assoc]⟩

/-- The Harada-Sai lemma (1970): for `n ≤ b`, every composite of `2^n - 1` non-bijective `A`-linear
maps between finitely generated indecomposable left `A`-modules of `K`-dimension `≤ b` has image of
`K`-dimension `≤ b - n`. -/
lemma harada_sai (b : ℕ) : ∀ {n : ℕ}, n ≤ b →
    ∀ {X Y : Type u} [AddCommGroup X] [Module A X] [Module.Finite A X]
      [AddCommGroup Y] [Module A Y] [Module.Finite A Y]
      {f : X →ₗ[A] Y}, RadChain K A b (2 ^ n - 1) f →
      kdim K A (LinearMap.range f) ≤ b - n
  | 0, _, _, _, _, _, _, _, _, _, _, hf => by
    cases hf with
    | refl _ hb => exact le_trans (kdim_range_le_dom K A LinearMap.id) hb
  | n + 1, hn, _, _, _, _, _, _, _, _, f, hf => by
    have hpow : 2 ^ (n + 1) - 1 = (2 ^ n - 1) + 1 + (2 ^ n - 1) := by
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
      have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      omega
    rw [hpow] at hf
    obtain ⟨U, V, f₁, m, f₂, hU, hbU, hV, hbV, hm, hc₁, hc₂, rfl⟩ := radChain_split K A hf
    have ih₁ := harada_sai b (by omega : n ≤ b) hc₁
    have ih₂ := harada_sai b (by omega : n ≤ b) hc₂
    by_contra! hgt
    have hreq : kdim K A (LinearMap.range (f₂.comp (m.comp f₁))) = b - n := by
      have hle : LinearMap.range (f₂.comp (m.comp f₁)) ≤ LinearMap.range f₂ := by
        rintro _ ⟨x, rfl⟩; exact ⟨m (f₁ x), rfl⟩
      have := kdim_mono K A hle
      omega
    -- Force `IsCompl (range (m ∘ f₁)) (ker f₂)` in `V` and `IsCompl (range f₁) (ker m)` in `U`.
    have hrm1 : kdim K A (LinearMap.range (m.comp f₁)) ≤ b - n := by
      have _ : Module.Finite A (LinearMap.range f₁) := finite_sub K A U.carrier _
      have h1 := kdim_range_le_dom K A (m.comp (LinearMap.range f₁).subtype)
      have heq : LinearMap.range (m.comp (LinearMap.range f₁).subtype) =
          LinearMap.range (m.comp f₁) := by
        ext v; constructor
        · rintro ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩; exact ⟨x, rfl⟩
        · rintro ⟨x, rfl⟩; exact ⟨⟨f₁ x, ⟨x, rfl⟩⟩, rfl⟩
      rw [heq] at h1; exact le_trans h1 ih₁
    have hrm_disj : LinearMap.range (m.comp f₁) ⊓ LinearMap.ker f₂ = ⊥ := by
      let rR : LinearMap.range (m.comp f₁) →ₗ[A] LinearMap.range (f₂.comp (m.comp f₁)) :=
        { toFun := fun v => ⟨f₂ v.1, by
            rcases v.2 with ⟨x, hx⟩; exact ⟨x, congr_arg f₂ hx⟩⟩
          map_add' := fun a b => Subtype.ext (f₂.map_add a.1 b.1)
          map_smul' := fun c a => Subtype.ext (f₂.map_smul c a.1) }
      have hsurj : Function.Surjective rR := fun ⟨_, ⟨x, rfl⟩⟩ =>
        ⟨⟨m (f₁ x), ⟨x, rfl⟩⟩, rfl⟩
      have _ : Module.Finite A (LinearMap.range (m.comp f₁)) := finite_sub K A V.carrier _
      have _ : Module.Finite A (LinearMap.range (f₂.comp (m.comp f₁))) := finite_sub K A _ _
      have hdeq : kdim K A (LinearMap.range (m.comp f₁)) = b - n := by
        have := kdim_range_add_ker K A rR
        have htop : LinearMap.range rR = ⊤ := LinearMap.range_eq_top.mpr hsurj
        have hrt : kdim K A (LinearMap.range rR) = b - n := by
          rw [htop, kdim_congr K A Submodule.topEquiv]; exact hreq
        omega
      have hbij := bijective_of_surjective_of_kdim_eq K A hsurj (hdeq.trans hreq.symm)
      rw [eq_bot_iff]; intro v ⟨hvR, hvK⟩
      have h0 : rR ⟨v, hvR⟩ = rR 0 := Subtype.ext (by change f₂ v = f₂ 0; rw [hvK, map_zero])
      exact congr_arg Subtype.val (hbij.1 h0)
    have hrm_eq : kdim K A (LinearMap.range (m.comp f₁)) = b - n := by
      have _ : Module.Finite A (LinearMap.range (m.comp f₁)) := finite_sub K A V.carrier _
      have h1 := kdim_range_le_dom K A (f₂.comp (LinearMap.range (m.comp f₁)).subtype)
      have heq : LinearMap.range (f₂.comp (LinearMap.range (m.comp f₁)).subtype) =
          LinearMap.range (f₂.comp (m.comp f₁)) := by
        ext y; constructor
        · rintro ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩; exact ⟨x, rfl⟩
        · rintro ⟨x, rfl⟩; exact ⟨⟨m (f₁ x), ⟨x, rfl⟩⟩, rfl⟩
      rw [heq, hreq] at h1; omega
    have hrf₂_eq : kdim K A (LinearMap.range f₂) = b - n := by
      have hle : LinearMap.range (f₂.comp (m.comp f₁)) ≤ LinearMap.range f₂ := by
        rintro _ ⟨x, rfl⟩; exact ⟨m (f₁ x), rfl⟩
      have := kdim_mono K A hle; omega
    have hVrk := kdim_range_add_ker K A f₂
    have hVcompl : IsCompl (LinearMap.range (m.comp f₁)) (LinearMap.ker f₂) :=
      isCompl_of_disjoint_of_kdim K A hrm_disj (by omega)
    have hm_surj : Function.Surjective m := by
      rcases hV.2 _ _ hVcompl with hb₁ | hb₂
      · exfalso
        have h0 : kdim K A (LinearMap.range (m.comp f₁)) = 0 := by
          rw [hb₁]; exact (kdim_eq_zero_iff K A _).mpr inferInstance
        omega
      · have htop : LinearMap.range (m.comp f₁) = ⊤ := by
          simpa [hb₂] using hVcompl.codisjoint.eq_top
        intro v
        have hvr : v ∈ LinearMap.range (m.comp f₁) := htop ▸ Submodule.mem_top
        rcases hvr with ⟨x, rfl⟩; exact ⟨f₁ x, rfl⟩
    -- Dually, `range f₁ ⊓ ker m = ⊥` and `IsCompl (range f₁) (ker m)` in `U`, forcing `ker m = ⊥`!
    have hVdim : kdim K A V.carrier = b - n := by
      have hker0 : LinearMap.ker f₂ = ⊥ := by
        rcases hV.2 _ _ hVcompl with hb₁ | hb₂
        · exfalso
          have h0 : kdim K A (LinearMap.range (m.comp f₁)) = 0 := by
            rw [hb₁]; exact (kdim_eq_zero_iff K A _).mpr inferInstance
          omega
        · exact hb₂
      have hk0 : kdim K A (LinearMap.ker f₂) = 0 := by
        rw [hker0]; exact (kdim_eq_zero_iff K A _).mpr inferInstance
      omega
    let mR : LinearMap.range f₁ →ₗ[A] LinearMap.range (m.comp f₁) :=
      { toFun := fun u => ⟨m u.1, by
          rcases u.2 with ⟨x, hx⟩; exact ⟨x, by change m (f₁ x) = m u.1; rw [hx]⟩⟩
        map_add' := fun a b => Subtype.ext (m.map_add a.1 b.1)
        map_smul' := fun c a => Subtype.ext (m.map_smul c a.1) }
    have hmR_surj : Function.Surjective mR := fun ⟨_, ⟨x, rfl⟩⟩ => ⟨⟨f₁ x, ⟨x, rfl⟩⟩, rfl⟩
    have _ : Module.Finite A (LinearMap.range f₁) := finite_sub K A U.carrier _
    have _ : Module.Finite A (LinearMap.range (m.comp f₁)) := finite_sub K A V.carrier _
    have hrf₁_eq : kdim K A (LinearMap.range f₁) = b - n := by
      have h1 := kdim_range_le_dom K A mR
      rw [LinearMap.range_eq_top.mpr hmR_surj, kdim_congr K A Submodule.topEquiv, hrm_eq] at h1
      omega
    have hmR_bij := bijective_of_surjective_of_kdim_eq K A hmR_surj (hrf₁_eq.trans hrm_eq.symm)
    have hUdisj : LinearMap.range f₁ ⊓ LinearMap.ker m = ⊥ := by
      rw [eq_bot_iff]; intro u ⟨huR, huK⟩
      have h0 : mR ⟨u, huR⟩ = mR 0 := Subtype.ext (by change m u = m 0; rw [huK, map_zero])
      exact congr_arg Subtype.val (hmR_bij.1 h0)
    have hUrk := kdim_range_add_ker K A m
    have hrmtop : kdim K A (LinearMap.range m) = b - n := by
      rw [LinearMap.range_eq_top.mpr hm_surj, kdim_congr K A Submodule.topEquiv, hVdim]
    have hUcompl : IsCompl (LinearMap.range f₁) (LinearMap.ker m) :=
      isCompl_of_disjoint_of_kdim K A hUdisj (by omega)
    rcases hU.2 _ _ hUcompl with hb₁ | hb₂
    · have h0 : kdim K A (LinearMap.range f₁) = 0 := by
        rw [hb₁]; exact (kdim_eq_zero_iff K A _).mpr inferInstance
      omega
    · exact hm ⟨LinearMap.ker_eq_bot.mp hb₂, hm_surj⟩

lemma harada_sai_zero (b : ℕ) {X Y : Type u}
    [AddCommGroup X] [Module A X] [Module.Finite A X]
    [AddCommGroup Y] [Module A Y] [Module.Finite A Y]
    {f : X →ₗ[A] Y} (hf : RadChain K A b (2 ^ b - 1) f) : f = 0 := by
  have h0 := harada_sai K A b le_rfl hf
  rw [Nat.sub_self, Nat.le_zero, kdim_eq_zero_iff K A] at h0
  ext x
  exact congr_arg Subtype.val (@Subsingleton.elim _ h0 ⟨f x, ⟨x, rfl⟩⟩ 0)

/-- If `InPerClass A` is nonempty and has `K`-dimension bounded by `b` over a connected
finite-dimensional left self-injective `K`-algebra `A`, then every finitely generated indecomposable
left `A`-module belongs to `InPerClass A`. -/
lemma all_inPerClass_of_bounded [Module.Injective A A] (hconn : IsConnectedRing A) (b : ℕ)
    (hb : ∀ (X : Type u) [AddCommGroup X] [Module A X] [Module.Finite A X],
      InPerClass A X → kdim K A X ≤ b)
    {M₀ : Type u} [AddCommGroup M₀] [Module A M₀] [Module.Finite A M₀]
    (hM₀ : InPerClass A M₀) :
    ∀ (Y : Type u) [AddCommGroup Y] [Module A Y] [Module.Finite A Y],
      IsIndecomposable A Y → InPerClass A Y := by
  classical
  -- Step 1: `Hom_A(X, Z) = 0` for `X ∈ InPerClass` and indecomposable `Z ∉ InPerClass`.
  have hhom_left : ∀ (X Z : Type u) [AddCommGroup X] [Module A X] [Module.Finite A X]
      [AddCommGroup Z] [Module A Z] [Module.Finite A Z],
      InPerClass A X → IsIndecomposable A Z → ¬ InPerClass A Z →
      ∀ h : X →ₗ[A] Z, h = 0 := fun X Z _ _ _ _ _ _ hX hZ hnZ => by
    have hchain : ∀ (s : ℕ) (X : Type u) [AddCommGroup X] [Module A X] [Module.Finite A X],
        InPerClass A X → ∀ h : X →ₗ[A] Z,
        h ∈ AddSubmonoid.closure {t : X →ₗ[A] Z |
          ∃ (W : FGMod A) (g : X →ₗ[A] W.carrier) (v : W.carrier →ₗ[A] Z),
            InPerClass A W.carrier ∧ RadChain K A b s g ∧ t = v.comp g} := fun s => by
      induction s with
      | zero =>
        intro X _ _ _ hX h
        exact AddSubmonoid.subset_closure
          ⟨⟨X⟩, LinearMap.id, h, hX, RadChain.refl hX.1 (hb X hX), rfl⟩
      | succ s ih =>
        intro X _ _ _ hX h
        have hno : IsEmpty (X ≃ₗ[A] Z) := ⟨fun e => hnZ (inPerClass_of_equiv K A hX e)⟩
        obtain ⟨r, W, f, v, hWf, rfl⟩ := inPerClass_factor_left K A hX hZ hno h
        refine sum_mem fun i _ => ?_
        have hmem := ih (W i).carrier (hWf i).1 (v i)
        refine AddSubmonoid.closure_induction
          (fun t ⟨U, g, u, hU, hg, ht⟩ => ?_)
          (by rw [LinearMap.zero_comp]; exact zero_mem _)
          (fun a₁ a₂ _ _ h₁ h₂ => by rw [LinearMap.add_comp]; exact add_mem h₁ h₂) hmem
        rw [ht, LinearMap.comp_assoc]
        exact AddSubmonoid.subset_closure ⟨U, g.comp (f i), u, hU,
          RadChain.cons hX.1 (hb X hX) (hWf i).1.1 (hb (W i).carrier (hWf i).1) (hWf i).2 hg, rfl⟩
    intro h
    refine AddSubmonoid.closure_induction
      (fun t ⟨_, g, v, _, hg, ht⟩ => by rw [ht, harada_sai_zero K A b hg, LinearMap.comp_zero])
      rfl (fun _ _ _ _ h₁ h₂ => by rw [h₁, h₂, add_zero])
      (hchain (2 ^ b - 1) X hX h)
  -- Step 2: `Hom_A(Z, X) = 0` for `X ∈ InPerClass` and indecomposable `Z ∉ InPerClass`.
  have hhom_right : ∀ (X Z : Type u) [AddCommGroup X] [Module A X] [Module.Finite A X]
      [AddCommGroup Z] [Module A Z] [Module.Finite A Z],
      InPerClass A X → IsIndecomposable A Z → ¬ InPerClass A Z →
      ∀ h : Z →ₗ[A] X, h = 0 := fun X Z _ _ _ _ _ _ hX hZ hnZ => by
    have hchain : ∀ (s : ℕ) (X : Type u) [AddCommGroup X] [Module A X] [Module.Finite A X],
        InPerClass A X → ∀ h : Z →ₗ[A] X,
        h ∈ AddSubmonoid.closure {t : Z →ₗ[A] X |
          ∃ (W : FGMod A) (u : Z →ₗ[A] W.carrier) (g : W.carrier →ₗ[A] X),
            InPerClass A W.carrier ∧ RadChain K A b s g ∧ t = g.comp u} := fun s => by
      induction s with
      | zero =>
        intro X _ _ _ hX h
        exact AddSubmonoid.subset_closure
          ⟨⟨X⟩, h, LinearMap.id, hX, RadChain.refl hX.1 (hb X hX), rfl⟩
      | succ s ih =>
        intro X _ _ _ hX h
        have hno : IsEmpty (X ≃ₗ[A] Z) := ⟨fun e => hnZ (inPerClass_of_equiv K A hX e)⟩
        obtain ⟨r, W, u, g, hWg, rfl⟩ := inPerClass_factor_right K A hX hZ hno h
        refine sum_mem fun i _ => ?_
        have hmem := ih (W i).carrier (hWg i).1 (u i)
        refine AddSubmonoid.closure_induction
          (fun t ⟨U, w, g', hU, hg', ht⟩ => ?_)
          (by rw [LinearMap.comp_zero]; exact zero_mem _)
          (fun a₁ a₂ _ _ h₁ h₂ => by rw [LinearMap.comp_add]; exact add_mem h₁ h₂) hmem
        rw [ht, ← LinearMap.comp_assoc]
        exact AddSubmonoid.subset_closure ⟨U, w, (g i).comp g', hU,
          radChain_snoc K A hg' (hWg i).2 hX.1 (hb X hX), rfl⟩
    intro h
    refine AddSubmonoid.closure_induction
      (fun t ⟨_, u, g, _, hg, ht⟩ => by rw [ht, harada_sai_zero K A b hg, LinearMap.zero_comp])
      rfl (fun _ _ _ _ h₁ h₂ => by rw [h₁, h₂, add_zero])
      (hchain (2 ^ b - 1) X hX h)
  -- Step 3: Central idempotent splitting of `A` forces every indecomposable summand `P i` of `A`
  -- into `InPerClass A`.
  obtain ⟨m, P, _, _, _, hPi, _, ⟨eA⟩, _⟩ := finite_indecomp_proj_isoclasses K A
  let ι : ∀ i : Fin m, P i →ₗ[A] A := fun i => eA.symm.toLinearMap.comp (piSingle A P i)
  let π : ∀ i : Fin m, A →ₗ[A] P i := fun i =>
    { toFun := fun a => eA a i
      map_add' := fun a b => by rw [map_add]; rfl
      map_smul' := fun c a => by rw [map_smul]; rfl }
  have hsumA : ∀ a : A, ∑ i : Fin m, ι i (π i a) = a := fun a => by
    change ∑ i : Fin m, eA.symm (Pi.single i (eA a i)) = a
    rw [← map_sum, Finset.univ_sum_single, eA.symm_apply_apply]
  have hπ1 : ∀ i : Fin m, π i 1 ≠ 0 := fun i h0 => by
    have _ : Nontrivial (P i) := (hPi i).1
    obtain ⟨p, hp⟩ := exists_ne (0 : P i)
    apply hp
    have h1 : π i (ι i p) = p := by
      change eA (eA.symm (Pi.single i p)) i = p
      rw [eA.apply_symm_apply, Pi.single_eq_same]
    rw [← h1, ← mul_one (ι i p)]
    change π i (ι i p • (1 : A)) = 0; rw [map_smul, h0, smul_zero]
  let rmul : A → (A →ₗ[A] A) := fun a =>
    { toFun := fun x => x * a
      map_add' := fun x y => add_mul x y a
      map_smul' := fun c x => mul_assoc c x a }
  let eU : A := eA.symm (fun i => if InPerClass A (P i) then π i 1 else 0)
  have hπeU : ∀ i : Fin m, π i eU = if InPerClass A (P i) then π i 1 else 0 := fun i => by
    change eA (eA.symm _) i = _; rw [eA.apply_symm_apply]
  have hπ_eU_mul : ∀ (a : A) (i : Fin m),
      π i (eU * a) = if InPerClass A (P i) then π i a else 0 := fun a i => by
    change π i (rmul a eU) = _
    rw [← hsumA eU, map_sum, map_sum]
    by_cases hi : InPerClass A (P i)
    · rw [if_pos hi]
      have heq : ∑ k : Fin m, π i (rmul a (ι k (π k eU))) =
          ∑ k : Fin m, π i (rmul a (ι k (π k 1))) :=
        Finset.sum_congr rfl fun k _ => by
          rw [hπeU k]
          by_cases hk : InPerClass A (P k)
          · rw [if_pos hk]
          · rw [if_neg hk]
            have h0 := hhom_right (P i) (P k) hi (hPi k) hk ((π i).comp ((rmul a).comp (ι k)))
            change ((π i).comp ((rmul a).comp (ι k))) 0 =
              ((π i).comp ((rmul a).comp (ι k))) (π k 1)
            rw [h0]; rfl
      rw [heq, ← map_sum, ← map_sum, hsumA 1]
      change π i (1 * a) = π i a; rw [one_mul]
    · rw [if_neg hi]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hπeU k]
      by_cases hk : InPerClass A (P k)
      · rw [if_pos hk]
        have h0 := hhom_left (P k) (P i) hk (hPi i) hi ((π i).comp ((rmul a).comp (ι k)))
        exact LinearMap.congr_fun h0 (π k 1)
      · rw [if_neg hk, map_zero, map_zero, map_zero]
  have hextA : ∀ x y : A, (∀ i : Fin m, π i x = π i y) → x = y := fun x y h =>
    eA.injective (funext h)
  have heU_cent : ∀ a : A, eU * a = a * eU := fun a => hextA _ _ fun i => by
    rw [hπ_eU_mul a i]
    change _ = π i (a • eU)
    rw [map_smul, hπeU i]
    by_cases hi : InPerClass A (P i)
    · rw [if_pos hi, if_pos hi, ← map_smul]; change π i a = π i (a * 1); rw [mul_one]
    · rw [if_neg hi, if_neg hi, smul_zero]
  have heU_idem : eU * eU = eU := hextA _ _ fun i => by
    rw [hπ_eU_mul eU i, hπeU i]
    by_cases hi : InPerClass A (P i) <;> simp [hi]
  have heU_ne0 : eU ≠ 0 := fun h0 => by
    have _ : Nontrivial M₀ := hM₀.1.1
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : M₀)
    let ev₀ : A →ₗ[A] M₀ :=
      { toFun := fun a => a • x₀, map_add' := fun a b => add_smul a b x₀,
        map_smul' := fun a b => mul_smul a b x₀ }
    have hex_i : ∃ i : Fin m, ev₀.comp (ι i) ≠ 0 := by
      by_contra! hall
      apply hx₀
      have h1 : ev₀ 1 = x₀ := one_smul A x₀
      rw [← h1, ← hsumA 1, map_sum]
      exact Finset.sum_eq_zero fun i _ => LinearMap.congr_fun (hall i) (π i 1)
    obtain ⟨i, hi⟩ := hex_i
    have hiP : InPerClass A (P i) := by
      by_contra hni
      exact hi (hhom_right M₀ (P i) hM₀ (hPi i) hni (ev₀.comp (ι i)))
    have hπi : π i eU = π i 1 := by rw [hπeU i, if_pos hiP]
    rw [h0, map_zero] at hπi
    exact hπ1 i hπi.symm
  have heU1 : eU = 1 := (hconn.2 eU heU_idem heU_cent).resolve_left heU_ne0
  have hallP : ∀ i : Fin m, InPerClass A (P i) := fun i => by
    by_contra hni
    have hπi : π i eU = 0 := by rw [hπeU i, if_neg hni]
    rw [heU1] at hπi
    exact hπ1 i hπi
  -- Step 4: Every f.g. indecomposable `Y` receives a nonzero map from some `P i ∈ InPerClass`.
  intro Y _ _ _ hY
  by_contra hnY
  have _ : Nontrivial Y := hY.1
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  let evY : A →ₗ[A] Y :=
    { toFun := fun a => a • y, map_add' := fun a b => add_smul a b y,
      map_smul' := fun a b => mul_smul a b y }
  apply hy
  have h1 : evY 1 = y := one_smul A y
  rw [← h1, ← hsumA 1, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 := hhom_left (P i) Y (hallP i) hY hnY (evY.comp (ι i))
  exact LinearMap.congr_fun h0 (π i 1)

include K in
/-- Chosen finite list of indecomposable left-factorization successors of an indecomposable module
`X` over a finite-dimensional left self-injective `K`-algebra `A`. -/
lemma exists_left_succs [Module.Injective A A] (X : FGMod A) (hX : IsIndecomposable A X.carrier) :
    ∃ L : List (FGMod A), (∀ W ∈ L, IsIndecomposable A W.carrier) ∧
      ∀ (Z : Type u) [AddCommGroup Z] [Module A Z] [Module.Finite A Z],
        IsIndecomposable A Z → IsEmpty (X.carrier ≃ₗ[A] Z) →
        ∀ h : X.carrier →ₗ[A] Z,
        h ∈ AddSubmonoid.closure {t : X.carrier →ₗ[A] Z |
          ∃ W ∈ L, ∃ (f : X.carrier →ₗ[A] W.carrier) (v : W.carrier →ₗ[A] Z),
            ¬ Function.Bijective f ∧ t = v.comp f} := by
  classical
  have _ : Nontrivial X.carrier := hX.1
  by_cases hXp : Module.Projective A X.carrier
  · have _ : Module.Projective A X.carrier := hXp
    have hXinj : Module.Injective A X.carrier := injective_of_fg_proj K A X.carrier
    obtain ⟨S, hS⟩ := exists_simple_sub K A X.carrier
    have _ : Module.Finite A (X.carrier ⧸ S) :=
      Module.Finite.of_surjective S.mkQ (Submodule.Quotient.mk_surjective S)
    obtain ⟨r, W, _, _, _, hWi, ⟨eW⟩⟩ := exists_indecomp_decomp K A (X.carrier ⧸ S)
    let πi : ∀ i : Fin r, (X.carrier ⧸ S) →ₗ[A] W i := fun i =>
      { toFun := fun q => eW q i
        map_add' := fun a b => by rw [map_add]; rfl
        map_smul' := fun c a => by rw [map_smul]; rfl }
    let ιi : ∀ i : Fin r, W i →ₗ[A] X.carrier ⧸ S := fun i =>
      eW.symm.toLinearMap.comp (piSingle A W i)
    let L : List (FGMod A) := (List.finRange r).map fun i => ⟨W i⟩
    refine ⟨L, ?_, fun Z _ _ _ hZ hno h => ?_⟩
    · intro U hU; rcases List.mem_map.mp hU with ⟨i, _, rfl⟩; exact hWi i
    · have hkn : LinearMap.ker h ≠ ⊥ := fun hb => by
        obtain ⟨rX, hrX⟩ := hXinj.out h (LinearMap.ker_eq_bot.mp hb) LinearMap.id
        exact hno.false (LinearEquiv.ofBijective h
          (equiv_of_retract_indecomp A hZ (LinearMap.ext hrX)))
      have hSk : S ≤ LinearMap.ker h := essential_simple_of_indecomp_inj K A hX hS _ hkn
      let v₀ : (X.carrier ⧸ S) →ₗ[A] Z := Submodule.liftQ S h hSk
      have hdecomp : h = ∑ i : Fin r, (v₀.comp (ιi i)).comp ((πi i).comp S.mkQ) :=
        LinearMap.ext fun x => by
          rw [LinearMap.sum_apply]
          change v₀ (S.mkQ x) = _
          conv_lhs => rw [← eW.symm_apply_apply (S.mkQ x),
            ← Finset.univ_sum_single (eW (S.mkQ x)), map_sum, map_sum]
          rfl
      rw [hdecomp]
      refine sum_mem fun i _ => AddSubmonoid.subset_closure ⟨⟨W i⟩,
        List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩,
        (πi i).comp S.mkQ, v₀.comp (ιi i), fun hbij => ?_, rfl⟩
      have _ : Nontrivial S := hS.nontrivial
      obtain ⟨s, hs⟩ := exists_ne (0 : S)
      exact hs (Subtype.ext (hbij.1 (show πi i (S.mkQ s.1) = πi i (S.mkQ 0) by
        rw [map_zero, map_zero, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero S).mpr s.2, map_zero])))
  · obtain ⟨E, _, _, _, _, _, _, _, f₀, g₀, has⟩ :=
      exists_almostSplit_starting K A hX hXp
    obtain ⟨r, W, _, _, _, hWi, ⟨eW⟩⟩ := exists_indecomp_decomp K A E
    let πi : ∀ i : Fin r, E →ₗ[A] W i := fun i =>
      { toFun := fun e => eW e i
        map_add' := fun a b => by rw [map_add]; rfl
        map_smul' := fun c a => by rw [map_smul]; rfl }
    let ιi : ∀ i : Fin r, W i →ₗ[A] E := fun i => eW.symm.toLinearMap.comp (piSingle A W i)
    let L : List (FGMod A) := (List.finRange r).map fun i => ⟨W i⟩
    refine ⟨L, ?_, fun Z _ _ _ hZ hno h => ?_⟩
    · intro U hU; rcases List.mem_map.mp hU with ⟨i, _, rfl⟩; exact hWi i
    · have hns : ¬ ∃ rX : Z →ₗ[A] X.carrier, rX.comp h = LinearMap.id := fun ⟨rX, hrX⟩ =>
        hno.false (LinearEquiv.ofBijective h (equiv_of_retract_indecomp A hZ hrX))
      obtain ⟨v₀, hv₀⟩ := isAlmostSplit_left_lift K A has h hns
      have hdecomp : h = ∑ i : Fin r, (v₀.comp (ιi i)).comp ((πi i).comp f₀) :=
        LinearMap.ext fun x => by
          rw [← hv₀, LinearMap.sum_apply]
          change v₀ (f₀ x) = _
          conv_lhs => rw [← eW.symm_apply_apply (f₀ x),
            ← Finset.univ_sum_single (eW (f₀ x)), map_sum, map_sum]
          rfl
      rw [hdecomp]
      refine sum_mem fun i _ => AddSubmonoid.subset_closure ⟨⟨W i⟩,
        List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩,
        (πi i).comp f₀, v₀.comp (ιi i), fun hbij => ?_, rfl⟩
      let ei := LinearEquiv.ofBijective ((πi i).comp f₀) hbij
      exact not_split_mono_of_not_split_epi A has.2.2.2.1 has.2.2.2.2.1 has.2.2.2.2.2.1
        ⟨ei.symm.toLinearMap.comp (πi i), LinearMap.ext ei.symm_apply_apply⟩

/-- Auslander's bounded-length finiteness theorem (1974): if all finitely generated indecomposable
left `A`-modules over a finite-dimensional left self-injective `K`-algebra `A` have `K`-dimension
at most `b`, then there exists a finite list of finitely generated indecomposable left `A`-modules
representing every isomorphism class (and in particular `¬ IsRepInfinite A`). -/
lemma finite_rep_of_kdim_bounded [Module.Injective A A] (b : ℕ)
    (hb : ∀ (Y : Type u) [AddCommGroup Y] [Module A Y] [Module.Finite A Y],
      IsIndecomposable A Y → kdim K A Y ≤ b) :
    ∃ L : List (FGMod A), (∀ W ∈ L, IsIndecomposable A W.carrier) ∧
      ∀ (Y : Type u) [AddCommGroup Y] [Module A Y] [Module.Finite A Y],
        IsIndecomposable A Y → ∃ W ∈ L, Nonempty (W.carrier ≃ₗ[A] Y) := by
  classical
  let succs : FGMod A → List (FGMod A) := fun X =>
    if hX : IsIndecomposable A X.carrier then
      Classical.choose (exists_left_succs K A X hX)
    else []
  have hsuccs_ind : ∀ X, IsIndecomposable A X.carrier → ∀ W ∈ succs X,
      IsIndecomposable A W.carrier := fun X hX => by
    dsimp only [succs]; rw [dif_pos hX]
    exact (Classical.choose_spec (exists_left_succs K A X hX)).1
  have hsuccs_fac : ∀ (X : FGMod A) (hX : IsIndecomposable A X.carrier)
      (Z : Type u) [AddCommGroup Z] [Module A Z] [Module.Finite A Z],
      IsIndecomposable A Z → IsEmpty (X.carrier ≃ₗ[A] Z) →
      ∀ h : X.carrier →ₗ[A] Z,
      h ∈ AddSubmonoid.closure {t : X.carrier →ₗ[A] Z |
        ∃ W ∈ succs X, ∃ (f : X.carrier →ₗ[A] W.carrier) (v : W.carrier →ₗ[A] Z),
          ¬ Function.Bijective f ∧ t = v.comp f} := fun X hX => by
    dsimp only [succs]; rw [dif_pos hX]
    exact (Classical.choose_spec (exists_left_succs K A X hX)).2
  let reach : ℕ → FGMod A → List (FGMod A) := fun s =>
    Nat.rec (fun X => [X]) (fun _ prev X => X :: (succs X).flatMap prev) s
  have hreach_ind : ∀ s X, IsIndecomposable A X.carrier →
      ∀ W ∈ reach s X, IsIndecomposable A W.carrier := fun s => by
    induction s with
    | zero => intro X hX W hW; rcases List.mem_singleton.mp hW with rfl; exact hX
    | succ s ih =>
      intro X hX W hW
      rcases List.mem_cons.mp hW with rfl | hW'
      · exact hX
      · rcases List.mem_flatMap.mp hW' with ⟨U, hU, hWU⟩
        exact ih U (hsuccs_ind X hX U hU) W hWU
  have hreach_fac : ∀ (s : ℕ) (X : FGMod A), IsIndecomposable A X.carrier →
      ∀ (Z : Type u) [AddCommGroup Z] [Module A Z] [Module.Finite A Z],
      IsIndecomposable A Z → (∀ W ∈ reach s X, IsEmpty (W.carrier ≃ₗ[A] Z)) →
      ∀ h : X.carrier →ₗ[A] Z,
      h ∈ AddSubmonoid.closure {t : X.carrier →ₗ[A] Z |
        ∃ W ∈ reach s X, ∃ (g : X.carrier →ₗ[A] W.carrier) (v : W.carrier →ₗ[A] Z),
          RadChain K A b s g ∧ t = v.comp g} := fun s => by
    induction s with
    | zero =>
      intro X hX Z _ _ _ _ _ h
      exact AddSubmonoid.subset_closure
        ⟨X, List.mem_singleton_self X, LinearMap.id, h, RadChain.refl hX (hb X.carrier hX), rfl⟩
    | succ s ih =>
      intro X hX Z _ _ _ hZ hno h
      have hnoX : IsEmpty (X.carrier ≃ₗ[A] Z) := hno X List.mem_cons_self
      refine AddSubmonoid.closure_induction
        (fun t ⟨U, hU, f, v, hf, ht⟩ => ?_)
        (zero_mem _) (fun _ _ _ _ h₁ h₂ => add_mem h₁ h₂)
        (hsuccs_fac X hX Z hZ hnoX h)
      rw [ht]
      have hUi := hsuccs_ind X hX U hU
      have hnoU : ∀ W ∈ reach s U, IsEmpty (W.carrier ≃ₗ[A] Z) := fun W hW =>
        hno W (List.mem_cons_of_mem X (List.mem_flatMap.mpr ⟨U, hU, hW⟩))
      refine AddSubmonoid.closure_induction
        (fun q ⟨W, hW, g, w, hg, hq⟩ => ?_)
        (by rw [LinearMap.zero_comp]; exact zero_mem _)
        (fun a₁ a₂ _ _ h₁ h₂ => by rw [LinearMap.add_comp]; exact add_mem h₁ h₂)
        (ih U hUi Z hZ hnoU v)
      rw [hq, LinearMap.comp_assoc]
      exact AddSubmonoid.subset_closure
        ⟨W, List.mem_cons_of_mem X (List.mem_flatMap.mpr ⟨U, hU, hW⟩), g.comp f, w,
          RadChain.cons hX (hb X.carrier hX) hUi (hb U.carrier hUi) hf hg, rfl⟩
  obtain ⟨m, P, _, _, _, hPi, _, ⟨eA⟩, _⟩ := finite_indecomp_proj_isoclasses K A
  let Lall : List (FGMod A) := (List.finRange m).flatMap fun i => reach (2 ^ b - 1) ⟨P i⟩
  refine ⟨Lall, ?_, fun Y _ _ _ hY => ?_⟩
  · intro W hW
    rcases List.mem_flatMap.mp hW with ⟨i, _, hWi⟩
    exact hreach_ind (2 ^ b - 1) ⟨P i⟩ (hPi i) W hWi
  · by_contra! hallno
    have _ : Nontrivial Y := hY.1
    obtain ⟨y, hy⟩ := exists_ne (0 : Y)
    let evY : A →ₗ[A] Y :=
      { toFun := fun a => a • y, map_add' := fun a b => add_smul a b y,
        map_smul' := fun a b => mul_smul a b y }
    apply hy
    have h1 : evY 1 = y := one_smul A y
    rw [← h1, ← eA.symm_apply_apply 1, ← Finset.univ_sum_single (eA 1), map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    let h : P i →ₗ[A] Y := evY.comp (eA.symm.toLinearMap.comp (piSingle A P i))
    have hnoP : ∀ W ∈ reach (2 ^ b - 1) ⟨P i⟩, IsEmpty (W.carrier ≃ₗ[A] Y) := fun W hW =>
      hallno W (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hW⟩)
    have h0 : h = 0 := AddSubmonoid.closure_induction
      (fun t ⟨_, _, g, v, hg, ht⟩ => by rw [ht, harada_sai_zero K A b hg, LinearMap.comp_zero])
      rfl (fun _ _ _ _ h₁ h₂ => by rw [h₁, h₂, add_zero])
      (hreach_fac (2 ^ b - 1) ⟨P i⟩ (hPi i) Y hY hnoP h)
    exact LinearMap.congr_fun h0 (eA 1 i)

lemma not_repInfinite_of_finite_rep (L : List (FGMod A))
    (hrep : ∀ (Y : Type u) [AddCommGroup Y] [Module A Y] [Module.Finite A Y],
      IsIndecomposable A Y → ∃ W ∈ L, Nonempty (W.carrier ≃ₗ[A] Y)) :
    ¬ IsRepInfinite A := by
  classical
  rintro ⟨Ms, _, _, _, hMi, hne⟩
  have hidx : ∀ k : Fin (L.length + 1),
      ∃ idx : Fin L.length, Nonempty ((L.get idx).carrier ≃ₗ[A] Ms k.1) := fun k => by
    obtain ⟨W, hW, ⟨e⟩⟩ := hrep (Ms k.1) (hMi k.1)
    obtain ⟨idx, rfl⟩ := List.get_of_mem hW
    exact ⟨idx, ⟨e⟩⟩
  choose φ hφ using hidx
  have hni : ¬ Function.Injective φ := fun hinj =>
    Nat.not_succ_le_self L.length (by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective φ hinj)
  have hex : ∃ a b : Fin (L.length + 1), a ≠ b ∧ φ a = φ b := by
    by_contra! hall; exact hni fun a b h => by_contra fun hab => hall a b hab h
  obtain ⟨a, b, hab, hfab⟩ := hex
  obtain ⟨ea⟩ := hφ a
  obtain ⟨eb⟩ := hφ b
  have ea' : (L.get (φ b)).carrier ≃ₗ[A] Ms a.1 := hfab ▸ ea
  exact (hne a.1 b.1 (Fin.val_ne_of_ne hab)).false (ea'.symm.trans eb)

lemma kdim_indecomp_proj_le_self {P : Type u} [AddCommGroup P] [Module A P] [Module.Finite A P]
    [Module.Projective A P] (hP : IsIndecomposable A P) :
    kdim K A P ≤ kdim K A A := by
  obtain ⟨m, Q, _, _, _, _, _, ⟨eA⟩, hrep⟩ := finite_indecomp_proj_isoclasses K A
  obtain ⟨i, ⟨ei⟩⟩ := hrep P hP
  let emb : P →ₗ[A] A := eA.symm.toLinearMap.comp ((piSingle A Q i).comp ei.toLinearMap)
  have hemb : Function.Injective emb := eA.symm.injective.comp fun a b h =>
    ei.injective (by simpa [piSingle] using congr_fun h i)
  have h1 := kdim_congr K A (LinearEquiv.ofInjective emb hemb)
  have h2 := kdim_sub_le K A (LinearMap.range emb)
  omega

end HaradaSaiMain

end Mathoverflow333381

/-! ### Section 7: Exported main theorems -/

namespace Mathoverflow333381

universe u

/-- **Unbounded-dimension theorem for MathOverflow 333381**: over any field `K` and any connected
representation-infinite finite-dimensional left self-injective `K`-algebra `A` admitting a finitely
generated indecomposable `Ω`-periodic left `A`-module, there exist finitely generated indecomposable
`Ω`-periodic left `A`-modules of arbitrarily large `K`-dimension. -/
theorem mathoverflow_333381_unbounded_finrank
    (K : Type u) [Field K] (A : Type u) [Ring A] [Algebra K A] [Module.Finite K A]
    [Module.Injective A A]
    (hconn : IsConnectedRing A)
    (hinf : IsRepInfinite A)
    (hex : ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module A M) (_ : Module.Finite A M),
      IsIndecomposable A M ∧ IsOmegaPeriodic A M)
    (B : ℕ) :
    ∃ (N : Type u) (_ : AddCommGroup N) (_ : Module A N) (_ : Module.Finite A N),
      IsIndecomposable A N ∧ IsOmegaPeriodic A N ∧
      B < @Module.finrank K N _ _ (Module.compHom N (algebraMap K A)) := by
  obtain ⟨M, _, _, _, hMi, hMp⟩ := hex
  let b : ℕ := max B (kdim K A A)
  by_contra! hle
  have hb : ∀ (X : Type u) [AddCommGroup X] [Module A X] [Module.Finite A X],
      InPerClass A X → kdim K A X ≤ b := fun X _ _ _ hX => by
    rcases hX.2 with hper | ⟨hp, _, _⟩
    · by_contra! hgt
      have hBX : B < kdim K A X := lt_of_le_of_lt (le_max_left B _) hgt
      exact not_lt.mpr (hle X inferInstance inferInstance inferInstance hX.1 hper) hBX
    · have _ : Module.Projective A X := hp
      exact le_trans (kdim_indecomp_proj_le_self K A hX.1) (le_max_right B _)
  have hall := all_inPerClass_of_bounded K A hconn b hb (M₀ := M) ⟨hMi, Or.inl hMp⟩
  obtain ⟨L, _, hrep⟩ := finite_rep_of_kdim_bounded K A b (fun Y _ _ _ hY => hb Y (hall Y hY))
  exact not_repInfinite_of_finite_rep A L hrep hinf

/-- **Affirmative solution to MathOverflow 333381** (Rene Marczinzik, 2019): over any field `K` and
any connected representation-infinite finite-dimensional left self-injective `K`-algebra `A`, if `A`
admits a finitely generated indecomposable `Ω`-periodic left `A`-module, then `A` admits infinitely
many pairwise non-isomorphic finitely generated indecomposable `Ω`-periodic left `A`-modules. -/
theorem mathoverflow_333381 :
    ∀ (K : Type u) [Field K] (A : Type u) [Ring A] [Algebra K A] [Module.Finite K A]
      [Module.Injective A A],
      IsConnectedRing A →
      IsRepInfinite A →
      (∃ (M : Type u) (_ : AddCommGroup M) (_ : Module A M) (_ : Module.Finite A M),
        IsIndecomposable A M ∧ IsOmegaPeriodic A M) →
      ∃ (Ms : ℕ → Type u) (_ : ∀ i, AddCommGroup (Ms i))
        (_ : ∀ i, Module A (Ms i)) (_ : ∀ i, Module.Finite A (Ms i)),
        (∀ i, IsIndecomposable A (Ms i) ∧ IsOmegaPeriodic A (Ms i)) ∧
        ∀ i j, i ≠ j → IsEmpty (Ms i ≃ₗ[A] Ms j) := by
  intro K _ A _ _ _ _ hconn hinf hex
  let step : ∀ B : ℕ, FGMod A := fun B =>
    let h := mathoverflow_333381_unbounded_finrank K A hconn hinf hex B
    { carrier := Classical.choose h
      acg := Classical.choose (Classical.choose_spec h)
      mod := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
      fin := Classical.choose (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec h))) }
  have hstep : ∀ B : ℕ,
      let _ := (step B).acg; let _ := (step B).mod; let _ := (step B).fin
      IsIndecomposable A (step B).carrier ∧
        IsOmegaPeriodic A (step B).carrier ∧ B < kdim K A (step B).carrier := fun B =>
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (mathoverflow_333381_unbounded_finrank K A hconn hinf hex B))))
  let seq : ℕ → FGMod A := fun n =>
    Nat.rec (step 0) (fun _ prev =>
      letI := prev.acg; letI := prev.mod; letI := prev.fin
      step (kdim K A prev.carrier)) n
  have hseq_prop : ∀ n : ℕ,
      @IsIndecomposable A _ (seq n).carrier (seq n).acg (seq n).mod ∧
        @IsOmegaPeriodic A _ (seq n).carrier (seq n).acg (seq n).mod := fun n => by
    cases n with
    | zero => exact ⟨(hstep 0).1, (hstep 0).2.1⟩
    | succ m =>
      let _ := (seq m).acg; let _ := (seq m).mod; let _ := (seq m).fin
      exact ⟨(hstep (kdim K A (seq m).carrier)).1, (hstep (kdim K A (seq m).carrier)).2.1⟩
  let dseq : ℕ → ℕ := fun n => @kdim K _ A _ _ (seq n).carrier (seq n).acg (seq n).mod
  have hseq_strict : StrictMono dseq :=
    strictMono_nat_of_lt_succ fun n => (hstep (dseq n)).2.2
  refine ⟨fun i => (seq i).carrier, fun i => (seq i).acg, fun i => (seq i).mod,
    fun i => (seq i).fin, hseq_prop, fun i j hij => ⟨fun e => ?_⟩⟩
  have heq : dseq i = dseq j :=
    @kdim_congr K _ A _ _ (seq i).carrier (seq j).carrier
      (seq i).acg (seq i).mod (seq j).acg (seq j).mod e
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact Nat.ne_of_lt (hseq_strict hlt) heq
  · exact Nat.ne_of_gt (hseq_strict hgt) heq

/-- **Representation-type dichotomy for `Ω`-periodic modules over self-injective algebras**: for any
connected finite-dimensional left self-injective `K`-algebra `A` admitting a finitely generated
indecomposable `Ω`-periodic left `A`-module, either `A` admits infinitely many pairwise
non-isomorphic finitely generated indecomposable `Ω`-periodic left `A`-modules (of unbounded
`K`-dimension), or `A` is representation-finite and every non-projective finitely generated
indecomposable left `A`-module is `Ω`-periodic. -/
theorem selfinjective_omegaPeriodic_dichotomy
    (K : Type u) [Field K] (A : Type u) [Ring A] [Algebra K A] [Module.Finite K A]
    [Module.Injective A A]
    (hconn : IsConnectedRing A)
    (hex : ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module A M) (_ : Module.Finite A M),
      IsIndecomposable A M ∧ IsOmegaPeriodic A M) :
    (∀ B : ℕ, ∃ (N : Type u) (_ : AddCommGroup N) (_ : Module A N) (_ : Module.Finite A N),
      IsIndecomposable A N ∧ IsOmegaPeriodic A N ∧
      B < @Module.finrank K N _ _ (Module.compHom N (algebraMap K A))) ∨
    (¬ IsRepInfinite A ∧
      ∀ (Y : Type u) [AddCommGroup Y] [Module A Y] [Module.Finite A Y],
        IsIndecomposable A Y → ¬ Module.Projective A Y → IsOmegaPeriodic A Y) := by
  by_cases hbd : ∃ B : ℕ, ∀ (N : Type u) [AddCommGroup N] [Module A N] [Module.Finite A N],
      IsIndecomposable A N → IsOmegaPeriodic A N → kdim K A N ≤ B
  · right
    obtain ⟨B, hB⟩ := hbd
    obtain ⟨M, _, _, _, hMi, hMp⟩ := hex
    let b : ℕ := max B (kdim K A A)
    have hb : ∀ (X : Type u) [AddCommGroup X] [Module A X] [Module.Finite A X],
        InPerClass A X → kdim K A X ≤ b := fun X _ _ _ hX => by
      rcases hX.2 with hper | ⟨hp, _, _⟩
      · exact le_trans (hB X hX.1 hper) (le_max_left B _)
      · have _ : Module.Projective A X := hp
        exact le_trans (kdim_indecomp_proj_le_self K A hX.1) (le_max_right B _)
    have hall := all_inPerClass_of_bounded K A hconn b hb (M₀ := M) ⟨hMi, Or.inl hMp⟩
    obtain ⟨L, _, hrep⟩ := finite_rep_of_kdim_bounded K A b (fun Y _ _ _ hY => hb Y (hall Y hY))
    refine ⟨not_repInfinite_of_finite_rep A L hrep, fun Y _ _ _ hY hnp => ?_⟩
    rcases (hall Y hY).2 with hper | ⟨hp, _, _⟩
    · exact hper
    · exact absurd hp hnp
  · left
    intro B
    by_contra! hle
    exact hbd ⟨B, fun N _ _ _ hNi hNp => hle N inferInstance inferInstance inferInstance hNi hNp⟩

end Mathoverflow333381

theorem OMA.solution : type_of% @OMA.S_mo_333381.main :=
  Mathoverflow333381.mathoverflow_333381.{0}
