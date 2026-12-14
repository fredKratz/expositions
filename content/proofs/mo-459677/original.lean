import OMAStatements.S_mo_459677
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Quotient
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Proof of non-freeness of the Weyl algebra over its symmetric invariant subalgebra

We prove that for every field `k` of characteristic zero and every `n ≥ 2`,
the `n`-th Weyl algebra `A_n(k)` is not a finitely generated free left module over
its `S_n`-invariant subalgebra `A_n(k)^{S_n}`.

The proof proceeds in four elementary steps:
1. Establish the PBW basis `{x^α y^β}` of `A_n(k)` via the differential operator
   representation on `((Fin n → ℕ) →₀ k)`.
2. Using the Bernstein filtration `F_d` and the orbit count bound
   `n! · dim_k (F_d ∩ A_n^{S_n}) ≥ dim_k F_d = C(d + 2n, 2n)`, deduce that any
   free left `A_n^{S_n}`-basis of `A_n(k)` has rank `r ≤ n!`.
3. Spread out the basis relations to a finitely generated `ℤ`-subalgebra `R ⊆ k`
   containing `(n!)⁻¹`, and quotient by a maximal ideal `m` of `R` (using that `ℤ`
   is a Jacobson ring) to obtain a field `F = R ⧸ m` of prime characteristic `p > n`.
4. Act by `A_n(F)` on the `p^n`-dimensional truncated polynomial space
   `Vp = (Fin n → Fin p) → F`, showing surjectivity onto `End_F(Vp)` via explicit
   matrix units. Restricting to the alternating subspace `Vp^{sgn}` (of dimension
   `0 < m ≤ C(p, n)`) yields a surjection `End_F(Vp^{sgn})^r ↠ Hom_F(Vp, Vp^{sgn})`,
   giving `p^n ≤ r · C(p, n) ≤ n! · C(p, n) = p.descFactorial n < p^n`, a contradiction.
-/

namespace OMA.P_mo_459677

open OMA.S_mo_459677
open scoped BigOperators Nat

/-! ### Section 1: Generators, normal-ordered monomials, and Bernstein filtration -/

section WeylGenerators

variable (n : ℕ) (R : Type*) [CommRing R]

/-- The canonical generator `x_i` in `WeylAlgebra n R`. -/
noncomputable def xGen (i : Fin n) : WeylAlgebra n R :=
  RingQuot.mkAlgHom R (WeylRel n R) (FreeAlgebra.ι R (Sum.inl i))

/-- The canonical generator `y_i` in `WeylAlgebra n R`. -/
noncomputable def yGen (i : Fin n) : WeylAlgebra n R :=
  RingQuot.mkAlgHom R (WeylRel n R) (FreeAlgebra.ι R (Sum.inr i))

lemma xGen_comm (i j : Fin n) : xGen n R i * xGen n R j = xGen n R j * xGen n R i := by
  simpa [xGen, map_mul] using RingQuot.mkAlgHom_rel R (WeylRel.comm_xx (n := n) (k := R) i j)

lemma yGen_comm (i j : Fin n) : yGen n R i * yGen n R j = yGen n R j * yGen n R i := by
  simpa [yGen, map_mul] using RingQuot.mkAlgHom_rel R (WeylRel.comm_yy (n := n) (k := R) i j)

lemma yGen_mul_xGen (i j : Fin n) :
    yGen n R i * xGen n R j = xGen n R j * yGen n R i + if i = j then 1 else 0 := by
  have hr := RingQuot.mkAlgHom_rel R (WeylRel.comm_yx (n := n) (k := R) i j)
  by_cases hij : i = j
  · subst hij
    simpa [xGen, yGen, map_mul, map_add, map_one] using hr
  · simpa [xGen, yGen, hij, map_mul, map_add, map_zero] using hr

lemma permAction_xGen (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permAction n R σ (xGen n R i) = xGen n R (σ i) := by
  simp [permAction, xGen]

lemma permAction_yGen (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permAction n R σ (yGen n R i) = yGen n R (σ i) := by
  simp [permAction, yGen]

lemma permAction_comp (σ τ : Equiv.Perm (Fin n)) (a : WeylAlgebra n R) :
    permAction n R (σ * τ) a = permAction n R σ (permAction n R τ a) := by
  have h : permAction n R (σ * τ) = (permAction n R σ).comp (permAction n R τ) := by
    apply RingQuot.ringQuot_ext'
    refine FreeAlgebra.hom_ext (funext fun s => ?_)
    cases s with
    | inl i => simp [permAction, Equiv.Perm.mul_apply]
    | inr i => simp [permAction, Equiv.Perm.mul_apply]
  exact AlgHom.congr_fun h a

lemma permAction_one (a : WeylAlgebra n R) :
    permAction n R 1 a = a := by
  have h : permAction n R 1 = AlgHom.id R (WeylAlgebra n R) := by
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    ext s
    cases s with
    | inl i => simp [permAction]
    | inr i => simp [permAction]
  exact AlgHom.congr_fun h a

/-- Ordered product `x_0^{α 0} * ... * x_{n-1}^{α (n-1)}`. -/
noncomputable def xProd (α : Fin n → ℕ) : WeylAlgebra n R :=
  ((List.finRange n).map (fun i => xGen n R i ^ α i)).prod

/-- Ordered product `y_0^{β 0} * ... * y_{n-1}^{β (n-1)}`. -/
noncomputable def yProd (β : Fin n → ℕ) : WeylAlgebra n R :=
  ((List.finRange n).map (fun i => yGen n R i ^ β i)).prod

/-- Normal-ordered monomial `x^α y^β`. -/
noncomputable def weylMon (α β : Fin n → ℕ) : WeylAlgebra n R :=
  xProd n R α * yProd n R β

lemma xProd_zero : xProd n R 0 = 1 := by
  simp [xProd]

lemma yProd_zero : yProd n R 0 = 1 := by
  simp [yProd]

lemma weylMon_zero : weylMon n R 0 0 = 1 := by
  simp [weylMon, xProd_zero, yProd_zero]

private lemma list_prod_perm_of_comm {A : Type*} [Monoid A] {f : Fin n → A}
    (hcomm : ∀ i j, Commute (f i) (f j)) {l₁ l₂ : List (Fin n)} (hp : l₁.Perm l₂) :
    (l₁.map f).prod = (l₂.map f).prod := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l =>
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    rw [(hcomm y x).eq]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma list_mul_right_comm {A : Type*} [Ring A] (f : Fin n → A)
    (hcomm : ∀ i j, Commute (f i) (f j)) (i : Fin n) (α : Fin n → ℕ) :
    ∀ l : List (Fin n), l.Nodup → i ∈ l →
      (l.map (fun j => f j ^ α j)).prod * f i =
        (l.map (fun j => f j ^ Function.update α i (α i + 1) j)).prod
  | [], _, hi => by simp at hi
  | j :: l, hnd, hi => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.prod_cons]
    by_cases hij : i = j
    · subst hij
      have htail : l.map (fun k => f k ^ Function.update α i (α i + 1) k) =
          l.map (fun k => f k ^ α k) := by
        apply List.map_congr_left
        intro k hk
        have hki : k ≠ i := fun h => hnd.1 (h ▸ hk)
        simp [Function.update_of_ne hki]
      have hcl : (l.map (fun k => f k ^ α k)).prod * f i =
          f i * (l.map (fun k => f k ^ α k)).prod := by
        clear hnd hi htail
        induction l with
        | nil => simp
        | cons k tl ih =>
          simp only [List.map_cons, List.prod_cons]
          rw [mul_assoc, ih, ← mul_assoc, (hcomm k i).pow_left (α k), mul_assoc]
      rw [htail, Function.update_self, mul_assoc, hcl, ← mul_assoc, ← pow_succ]
    · have hi' : i ∈ l := (List.mem_cons.mp hi).resolve_left hij
      have hji : j ≠ i := Ne.symm hij
      rw [Function.update_of_ne hji, mul_assoc, list_mul_right_comm f hcomm i α l hnd.2 hi']

lemma xProd_mul_xGen (α : Fin n → ℕ) (i : Fin n) :
    xProd n R α * xGen n R i = xProd n R (Function.update α i (α i + 1)) :=
  list_mul_right_comm n (xGen n R) (xGen_comm n R) i α (List.finRange n)
    (List.nodup_finRange n) (List.mem_finRange i)

lemma yProd_mul_yGen (β : Fin n → ℕ) (i : Fin n) :
    yProd n R β * yGen n R i = yProd n R (Function.update β i (β i + 1)) :=
  list_mul_right_comm n (yGen n R) (yGen_comm n R) i β (List.finRange n)
    (List.nodup_finRange n) (List.mem_finRange i)

lemma yGen_pow_mul_xGen_ne {i j : Fin n} (hij : i ≠ j) (m : ℕ) :
    yGen n R i ^ m * xGen n R j = xGen n R j * yGen n R i ^ m := by
  have hc : Commute (yGen n R i) (xGen n R j) := by
    change yGen n R i * xGen n R j = xGen n R j * yGen n R i
    simpa [hij] using yGen_mul_xGen n R i j
  exact hc.pow_left m

lemma yGen_pow_mul_xGen_self (j : Fin n) :
    ∀ m : ℕ, yGen n R j ^ m * xGen n R j =
      xGen n R j * yGen n R j ^ m + (m : R) • yGen n R j ^ (m - 1)
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, mul_assoc, yGen_mul_xGen n R j j]
    simp only [↓reduceIte, mul_add, mul_one, ← mul_assoc, yGen_pow_mul_xGen_self j m,
      add_mul, smul_mul_assoc]
    cases m with
    | zero =>
      simp [pow_succ]
    | succ m' =>
      simp only [Nat.add_sub_cancel, ← pow_succ, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      abel

private lemma yProd_list_comm_xGen (β : Fin n → ℕ) (j : Fin n) :
    ∀ l : List (Fin n), j ∉ l →
      (l.map (fun k => yGen n R k ^ β k)).prod * xGen n R j =
        xGen n R j * (l.map (fun k => yGen n R k ^ β k)).prod
  | [], _ => by simp
  | k :: tl, hj => by
    have hkj : k ≠ j := fun h => hj (h ▸ List.mem_cons_self)
    have htl : j ∉ tl := fun h => hj (List.mem_cons_of_mem k h)
    simp only [List.map_cons, List.prod_cons, mul_assoc]
    rw [yProd_list_comm_xGen β j tl htl, ← mul_assoc, yGen_pow_mul_xGen_ne n R hkj (β k), mul_assoc]

private lemma yProd_list_mul_xGen (β : Fin n → ℕ) (j : Fin n) :
    ∀ l : List (Fin n), l.Nodup → j ∈ l →
      (l.map (fun i => yGen n R i ^ β i)).prod * xGen n R j =
        xGen n R j * (l.map (fun i => yGen n R i ^ β i)).prod +
          (β j : R) • (l.map (fun i => yGen n R i ^ Function.update β j (β j - 1) i)).prod
  | [], _, hj => by simp at hj
  | i :: l, hnd, hj => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.prod_cons]
    by_cases hij : i = j
    · subst hij
      have htail : l.map (fun k => yGen n R k ^ Function.update β i (β i - 1) k) =
          l.map (fun k => yGen n R k ^ β k) := by
        apply List.map_congr_left
        intro k hk
        have hki : k ≠ i := fun h => hnd.1 (h ▸ hk)
        simp [Function.update_of_ne hki]
      rw [htail, Function.update_self, mul_assoc, yProd_list_comm_xGen n R β i l hnd.1,
        ← mul_assoc, yGen_pow_mul_xGen_self n R i (β i), add_mul, smul_mul_assoc, mul_assoc]
    · have hj' : j ∈ l := (List.mem_cons.mp hj).resolve_left (Ne.symm hij)
      rw [Function.update_of_ne hij, mul_assoc, yProd_list_mul_xGen β j l hnd.2 hj',
        mul_add, ← mul_assoc, yGen_pow_mul_xGen_ne n R hij (β i), mul_assoc, mul_smul_comm]

lemma yProd_mul_xGen (β : Fin n → ℕ) (j : Fin n) :
    yProd n R β * xGen n R j =
      xGen n R j * yProd n R β + (β j : R) • yProd n R (Function.update β j (β j - 1)) :=
  yProd_list_mul_xGen n R β j (List.finRange n) (List.nodup_finRange n) (List.mem_finRange j)

lemma weylMon_mul_yGen (α β : Fin n → ℕ) (j : Fin n) :
    weylMon n R α β * yGen n R j = weylMon n R α (Function.update β j (β j + 1)) := by
  simp only [weylMon, mul_assoc, yProd_mul_yGen]

lemma weylMon_mul_xGen (α β : Fin n → ℕ) (j : Fin n) :
    weylMon n R α β * xGen n R j =
      weylMon n R (Function.update α j (α j + 1)) β +
        (β j : R) • weylMon n R α (Function.update β j (β j - 1)) := by
  unfold weylMon
  rw [mul_assoc, yProd_mul_xGen, mul_add, ← mul_assoc, xProd_mul_xGen, mul_smul_comm]

lemma permAction_xProd (σ : Equiv.Perm (Fin n)) (α : Fin n → ℕ) :
    permAction n R σ (xProd n R α) = xProd n R (α ∘ σ.symm) := by
  unfold xProd
  rw [map_list_prod, List.map_map]
  have h1 : (List.finRange n).map (⇑(permAction n R σ) ∘ fun i => xGen n R i ^ α i) =
      ((List.finRange n).map σ).map (fun j => xGen n R j ^ (α ∘ σ.symm) j) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp [map_pow, permAction_xGen]
  rw [h1]
  have hperm : ((List.finRange n).map σ).Perm (List.finRange n) := by
    rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map σ.injective) (List.nodup_finRange n)]
    intro j
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨σ.symm j, σ.apply_symm_apply j⟩
  exact list_prod_perm_of_comm n
    (fun i j => (Commute.pow_left (xGen_comm n R i j) _).pow_right _) hperm

lemma permAction_yProd (σ : Equiv.Perm (Fin n)) (β : Fin n → ℕ) :
    permAction n R σ (yProd n R β) = yProd n R (β ∘ σ.symm) := by
  unfold yProd
  rw [map_list_prod, List.map_map]
  have h1 : (List.finRange n).map (⇑(permAction n R σ) ∘ fun i => yGen n R i ^ β i) =
      ((List.finRange n).map σ).map (fun j => yGen n R j ^ (β ∘ σ.symm) j) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp [map_pow, permAction_yGen]
  rw [h1]
  have hperm : ((List.finRange n).map σ).Perm (List.finRange n) := by
    rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map σ.injective) (List.nodup_finRange n)]
    intro j
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨σ.symm j, σ.apply_symm_apply j⟩
  exact list_prod_perm_of_comm n
    (fun i j => (Commute.pow_left (yGen_comm n R i j) _).pow_right _) hperm

lemma permAction_weylMon (σ : Equiv.Perm (Fin n)) (α β : Fin n → ℕ) :
    permAction n R σ (weylMon n R α β) = weylMon n R (α ∘ σ.symm) (β ∘ σ.symm) := by
  simp only [weylMon, map_mul, permAction_xProd, permAction_yProd]

/-- The finite set of multi-index pairs `(α, β)` of total degree `≤ d`. -/
def weylIndexSet (d : ℕ) : Finset ((Fin n → ℕ) × (Fin n → ℕ)) :=
  (Fintype.piFinset (fun _ : Fin n => Finset.range (d + 1)) ×ˢ
    Fintype.piFinset (fun _ : Fin n => Finset.range (d + 1))).filter
    (fun p => ∑ i : Fin n, (p.1 i + p.2 i) ≤ d)

lemma mem_weylIndexSet {d : ℕ} {p : (Fin n → ℕ) × (Fin n → ℕ)} :
    p ∈ weylIndexSet n d ↔ ∑ i : Fin n, (p.1 i + p.2 i) ≤ d := by
  simp only [weylIndexSet, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
    Finset.mem_range, and_iff_right_iff_imp]
  intro h
  constructor <;> intro i
  · have hi : p.1 i + p.2 i ≤ ∑ j : Fin n, (p.1 j + p.2 j) :=
      Finset.single_le_sum (f := fun j => p.1 j + p.2 j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  · have hi : p.1 i + p.2 i ≤ ∑ j : Fin n, (p.1 j + p.2 j) :=
      Finset.single_le_sum (f := fun j => p.1 j + p.2 j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

/-- The Bernstein filtration `F_d` of `WeylAlgebra n R`. -/
noncomputable def weylFilt (d : ℕ) : Submodule R (WeylAlgebra n R) :=
  Submodule.span R ((fun p : (Fin n → ℕ) × (Fin n → ℕ) => weylMon n R p.1 p.2) ''
    (weylIndexSet n d : Set _))

lemma weylMon_mem_weylFilt {d : ℕ} {α β : Fin n → ℕ} (h : ∑ i : Fin n, (α i + β i) ≤ d) :
    weylMon n R α β ∈ weylFilt n R d :=
  Submodule.subset_span ⟨(α, β), (mem_weylIndexSet n).mpr h, rfl⟩

lemma weylFilt_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : weylFilt n R d₁ ≤ weylFilt n R d₂ := by
  apply Submodule.span_mono
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, (mem_weylIndexSet n).mpr (le_trans ((mem_weylIndexSet n).mp hp) h), rfl⟩

lemma weylFilt_mul_xGen {d : ℕ} {a : WeylAlgebra n R} (ha : a ∈ weylFilt n R d) (j : Fin n) :
    a * xGen n R j ∈ weylFilt n R (d + 1) := by
  refine Submodule.span_induction (p := fun a _ => a * xGen n R j ∈ weylFilt n R (d + 1))
    ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨⟨α, β⟩, hp, rfl⟩
    have hdeg : ∑ i : Fin n, (α i + β i) ≤ d := (mem_weylIndexSet n).mp hp
    rw [weylMon_mul_xGen]
    apply Submodule.add_mem
    · apply weylMon_mem_weylFilt
      have hsum : ∑ i : Fin n, (Function.update α j (α j + 1) i + β i) =
          (∑ i : Fin n, (α i + β i)) + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have herase : ∑ i ∈ Finset.univ.erase j, (Function.update α j (α j + 1) i + β i) =
            ∑ i ∈ Finset.univ.erase j, (α i + β i) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [herase, Function.update_self]
        omega
      rw [hsum]; omega
    · apply Submodule.smul_mem
      apply weylMon_mem_weylFilt
      have hsum : ∑ i : Fin n, (α i + Function.update β j (β j - 1) i) ≤
          ∑ i : Fin n, (α i + β i) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hij : i = j
        · subst hij; simp
        · simp [Function.update_of_ne hij]
      exact le_trans hsum (Nat.le_succ_of_le hdeg)
  · simp
  · intro x y _ _ hx hy
    rw [add_mul]
    exact Submodule.add_mem _ hx hy
  · intro r x _ hx
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ r hx

lemma weylFilt_mul_yGen {d : ℕ} {a : WeylAlgebra n R} (ha : a ∈ weylFilt n R d) (j : Fin n) :
    a * yGen n R j ∈ weylFilt n R (d + 1) := by
  refine Submodule.span_induction (p := fun a _ => a * yGen n R j ∈ weylFilt n R (d + 1))
    ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨⟨α, β⟩, hp, rfl⟩
    have hdeg : ∑ i : Fin n, (α i + β i) ≤ d := (mem_weylIndexSet n).mp hp
    rw [weylMon_mul_yGen]
    apply weylMon_mem_weylFilt
    have hsum : ∑ i : Fin n, (α i + Function.update β j (β j + 1) i) =
        (∑ i : Fin n, (α i + β i)) + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have herase : ∑ i ∈ Finset.univ.erase j, (α i + Function.update β j (β j + 1) i) =
          ∑ i ∈ Finset.univ.erase j, (α i + β i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [herase, Function.update_self]
      omega
    rw [hsum]; omega
  · simp
  · intro x y _ _ hx hy
    rw [add_mul]
    exact Submodule.add_mem _ hx hy
  · intro r x _ hx
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ r hx

private lemma weylFilt_mul_xGen_pow {d : ℕ} {a : WeylAlgebra n R} (ha : a ∈ weylFilt n R d)
    (j : Fin n) : ∀ m : ℕ, a * xGen n R j ^ m ∈ weylFilt n R (d + m)
  | 0 => by simpa using ha
  | m + 1 => by
    rw [pow_succ, ← mul_assoc, ← Nat.add_assoc]
    exact weylFilt_mul_xGen n R (weylFilt_mul_xGen_pow ha j m) j

private lemma weylFilt_mul_yGen_pow {d : ℕ} {a : WeylAlgebra n R} (ha : a ∈ weylFilt n R d)
    (j : Fin n) : ∀ m : ℕ, a * yGen n R j ^ m ∈ weylFilt n R (d + m)
  | 0 => by simpa using ha
  | m + 1 => by
    rw [pow_succ, ← mul_assoc, ← Nat.add_assoc]
    exact weylFilt_mul_yGen n R (weylFilt_mul_yGen_pow ha j m) j

private lemma weylFilt_mul_xList (α : Fin n → ℕ) :
    ∀ (l : List (Fin n)) (d : ℕ) (a : WeylAlgebra n R), a ∈ weylFilt n R d →
      a * (l.map (fun i => xGen n R i ^ α i)).prod ∈ weylFilt n R (d + (l.map α).sum)
  | [], d, a, ha => by simpa using ha
  | i :: l, d, a, ha => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ← mul_assoc]
    have h1 := weylFilt_mul_xGen_pow n R ha i (α i)
    have h2 := weylFilt_mul_xList α l (d + α i) (a * xGen n R i ^ α i) h1
    simpa [Nat.add_assoc] using h2

private lemma weylFilt_mul_yList (β : Fin n → ℕ) :
    ∀ (l : List (Fin n)) (d : ℕ) (a : WeylAlgebra n R), a ∈ weylFilt n R d →
      a * (l.map (fun i => yGen n R i ^ β i)).prod ∈ weylFilt n R (d + (l.map β).sum)
  | [], d, a, ha => by simpa using ha
  | i :: l, d, a, ha => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ← mul_assoc]
    have h1 := weylFilt_mul_yGen_pow n R ha i (β i)
    have h2 := weylFilt_mul_yList β l (d + β i) (a * yGen n R i ^ β i) h1
    simpa [Nat.add_assoc] using h2

lemma weylFilt_mul {d c : ℕ} {a b : WeylAlgebra n R}
    (ha : a ∈ weylFilt n R d) (hb : b ∈ weylFilt n R c) :
    a * b ∈ weylFilt n R (d + c) := by
  refine Submodule.span_induction (p := fun b _ => a * b ∈ weylFilt n R (d + c))
    ?_ ?_ ?_ ?_ hb
  · rintro _ ⟨⟨α, β⟩, hp, rfl⟩
    have hdeg : ∑ i : Fin n, (α i + β i) ≤ c := (mem_weylIndexSet n).mp hp
    change a * (xProd n R α * yProd n R β) ∈ weylFilt n R (d + c)
    rw [← mul_assoc]
    have h1 := weylFilt_mul_xList n R α (List.finRange n) d a ha
    have h2 := weylFilt_mul_yList n R β (List.finRange n) (d + ((List.finRange n).map α).sum) _ h1
    have hsum1 : ((List.finRange n).map α).sum = ∑ i : Fin n, α i := by
      rw [← Fin.sum_univ_def]
    have hsum2 : ((List.finRange n).map β).sum = ∑ i : Fin n, β i := by
      rw [← Fin.sum_univ_def]
    rw [hsum1, hsum2] at h2
    refine weylFilt_mono n R ?_ h2
    rw [Finset.sum_add_distrib] at hdeg
    omega
  · simp
  · intro x y _ _ hx hy
    rw [mul_add]
    exact Submodule.add_mem _ hx hy
  · intro r x _ hx
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ r hx

/-- The normal-ordered monomials `x^α y^β` span `WeylAlgebra n R` over `R`. -/
lemma weylMon_span :
    Submodule.span R (Set.range (fun p : (Fin n → ℕ) × (Fin n → ℕ) => weylMon n R p.1 p.2)) = ⊤ := by
  set M : Submodule R (WeylAlgebra n R) :=
    Submodule.span R (Set.range (fun p : (Fin n → ℕ) × (Fin n → ℕ) => weylMon n R p.1 p.2))
  have hmul : ∀ a : WeylAlgebra n R, ∀ b ∈ M, b * a ∈ M := by
    intro a
    obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective R (WeylRel n R) a
    refine FreeAlgebra.induction (R := R) (X := Fin n ⊕ Fin n) (motive := fun w => ∀ b ∈ M, b * RingQuot.mkAlgHom R (WeylRel n R) w ∈ M)
      ?_ ?_ ?_ ?_ w
    · intro r b hb
      rw [AlgHom.commutes, ← Algebra.commutes, ← Algebra.smul_def]
      exact Submodule.smul_mem M r hb
    · intro s b hb
      refine Submodule.span_induction (p := fun b _ => b * RingQuot.mkAlgHom R (WeylRel n R) (FreeAlgebra.ι R s) ∈ M)
        ?_ ?_ ?_ ?_ hb
      · rintro _ ⟨⟨α, β⟩, rfl⟩
        cases s with
        | inl j =>
          change weylMon n R α β * xGen n R j ∈ M
          rw [weylMon_mul_xGen]
          exact Submodule.add_mem M (Submodule.subset_span ⟨(_, _), rfl⟩)
            (Submodule.smul_mem M _ (Submodule.subset_span ⟨(_, _), rfl⟩))
        | inr j =>
          change weylMon n R α β * yGen n R j ∈ M
          rw [weylMon_mul_yGen]
          exact Submodule.subset_span ⟨(_, _), rfl⟩
      · simp
      · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem M hx hy
      · intro r x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem M r hx
    · intro w₁ w₂ ih₁ ih₂ b hb
      rw [map_mul, ← mul_assoc]
      exact ih₂ _ (ih₁ b hb)
    · intro w₁ w₂ ih₁ ih₂ b hb
      rw [map_add, mul_add]
      exact Submodule.add_mem M (ih₁ b hb) (ih₂ b hb)
  rw [eq_top_iff]
  intro a _
  have h1 : (1 : WeylAlgebra n R) ∈ M := by
    rw [← weylMon_zero n R]
    exact Submodule.subset_span ⟨(0, 0), rfl⟩
  simpa using hmul a 1 h1

end WeylGenerators

/-! ### Section 2: Differential operator representation and PBW basis -/

section WeylPBW

variable (n : ℕ) (k : Type*) [Field k]

/-- Polynomial space `k[x_0, ..., x_{n-1}]` represented as `(Fin n → ℕ) →₀ k`. -/
abbrev PolySpace (n : ℕ) (k : Type*) [Semiring k] := (Fin n → ℕ) →₀ k

/-- Multiplication by `x_i` on `PolySpace n k`. -/
noncomputable def Xop (i : Fin n) : Module.End k (PolySpace n k) :=
  Finsupp.lsum k (fun γ => Finsupp.lsingle (Function.update γ i (γ i + 1)))

/-- Partial differentiation `∂/∂x_i` on `PolySpace n k`. -/
noncomputable def Dop (i : Fin n) : Module.End k (PolySpace n k) :=
  Finsupp.lsum k (fun γ => (γ i : k) • Finsupp.lsingle (Function.update γ i (γ i - 1)))

lemma Xop_single (i : Fin n) (γ : Fin n → ℕ) (c : k) :
    Xop n k i (Finsupp.single γ c) = Finsupp.single (Function.update γ i (γ i + 1)) c := by
  simp [Xop]

lemma Dop_single (i : Fin n) (γ : Fin n → ℕ) (c : k) :
    Dop n k i (Finsupp.single γ c) =
      (γ i : k) • Finsupp.single (Function.update γ i (γ i - 1)) c := by
  simp [Dop]

lemma Xop_comm (i j : Fin n) : Xop n k i * Xop n k j = Xop n k j * Xop n k i := by
  apply Finsupp.lhom_ext'
  intro γ
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Module.End.mul_apply, Xop_single]
  by_cases hij : i = j
  · subst hij; rfl
  · congr 1
    ext t
    by_cases hti : t = i
    · subst hti; simp [Function.update_of_ne hij]
    · by_cases htj : t = j
      · subst htj; simp [Function.update_of_ne (Ne.symm hij)]
      · simp [Function.update_of_ne hti, Function.update_of_ne htj]

lemma Dop_comm (i j : Fin n) : Dop n k i * Dop n k j = Dop n k j * Dop n k i := by
  apply Finsupp.lhom_ext'
  intro γ
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Module.End.mul_apply, Dop_single,
    map_smul]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij), smul_comm]
    have hupd : Function.update (Function.update γ j (γ j - 1)) i (γ i - 1) =
        Function.update (Function.update γ i (γ i - 1)) j (γ j - 1) := by
      ext t
      by_cases hti : t = i
      · subst hti; simp [Function.update_of_ne hij]
      · by_cases htj : t = j
        · subst htj; simp [Function.update_of_ne (Ne.symm hij)]
        · simp [Function.update_of_ne hti, Function.update_of_ne htj]
    rw [hupd]

lemma Dop_mul_Xop (i j : Fin n) :
    Dop n k i * Xop n k j = Xop n k j * Dop n k i + if i = j then 1 else 0 := by
  apply Finsupp.lhom_ext'
  intro γ
  apply LinearMap.ext_ring
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, LinearMap.comp_apply, Finsupp.lsingle_apply, Module.End.mul_apply,
      LinearMap.add_apply, Module.End.one_apply, Xop_single, Dop_single, map_smul,
      Function.update_self, Function.update_idem, Nat.add_sub_cancel]
    cases hγ : γ i with
    | zero =>
      have hupd : Function.update γ i 0 = γ := by
        ext t; by_cases ht : t = i
        · subst ht; simp [hγ]
        · exact Function.update_of_ne ht _ _
      rw [hupd]; simp
    | succ m =>
      have hupd1 : Function.update γ i (m + 1) = γ := by
        ext t; by_cases ht : t = i
        · subst ht; simp [hγ]
        · exact Function.update_of_ne ht _ _
      rw [Nat.add_sub_cancel, hupd1, Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_comm]
  · simp only [hij, ↓reduceIte, add_zero, LinearMap.comp_apply, Finsupp.lsingle_apply,
      Module.End.mul_apply, Xop_single, Dop_single, map_smul, Function.update_of_ne hij]
    congr 2
    ext t
    by_cases hti : t = i
    · subst hti; simp [Function.update_of_ne hij]
    · by_cases htj : t = j
      · subst htj; simp [Function.update_of_ne (Ne.symm hij)]
      · simp [Function.update_of_ne hti, Function.update_of_ne htj]

/-- The faithful differential operator representation `A_n(k) →ₐ[k] End_k(PolySpace n k)`. -/
noncomputable def diffRep : WeylAlgebra n k →ₐ[k] Module.End k (PolySpace n k) :=
  RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k (fun s => match s with | Sum.inl i => Xop n k i | Sum.inr i => Dop n k i),
      by
        intro a b hab
        cases hab with
        | comm_xx i j => simp [map_mul, Xop_comm]
        | comm_yy i j => simp [map_mul, Dop_comm]
        | comm_yx i j =>
          by_cases hij : i = j
          · subst hij; simpa [map_mul, map_add, map_one] using Dop_mul_Xop n k i i
          · have h := Dop_mul_Xop n k i j
            simp only [hij, ↓reduceIte, add_zero] at h
            simpa [hij, map_mul, map_add, map_zero] using h⟩

lemma diffRep_xGen (i : Fin n) : diffRep n k (xGen n k i) = Xop n k i := by
  simp [diffRep, xGen]

lemma diffRep_yGen (i : Fin n) : diffRep n k (yGen n k i) = Dop n k i := by
  simp [diffRep, yGen]

private lemma Xop_pow_single (i : Fin n) (γ : Fin n → ℕ) :
    ∀ m : ℕ, (Xop n k i ^ m) (Finsupp.single γ (1 : k)) =
      Finsupp.single (Function.update γ i (γ i + m)) (1 : k)
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ', Module.End.mul_apply, Xop_pow_single i γ m, Xop_single,
      Function.update_self, Function.update_idem, Nat.add_assoc]

private lemma Dop_pow_single (i : Fin n) (γ : Fin n → ℕ) :
    ∀ m : ℕ, (Dop n k i ^ m) (Finsupp.single γ (1 : k)) =
      ((γ i).descFactorial m : k) • Finsupp.single (Function.update γ i (γ i - m)) (1 : k)
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ', Module.End.mul_apply, Dop_pow_single i γ m, map_smul, Dop_single,
      Function.update_self, Function.update_idem, Nat.sub_sub, smul_smul,
      Nat.descFactorial_succ, Nat.cast_mul, mul_comm]

private lemma diffRep_xList_single (α : Fin n → ℕ) :
    ∀ (l : List (Fin n)) (γ : Fin n → ℕ), l.Nodup →
      diffRep n k ((l.map (fun i => xGen n k i ^ α i)).prod) (Finsupp.single γ (1 : k)) =
        Finsupp.single (fun i => if i ∈ l then γ i + α i else γ i) (1 : k)
  | [], γ, _ => by simp
  | i :: l, γ, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.prod_cons, map_mul, map_pow, diffRep_xGen, Module.End.mul_apply]
    rw [diffRep_xList_single α l γ hnd.2, Xop_pow_single]
    congr 1
    ext t
    by_cases hti : t = i
    · subst hti; simp [hnd.1]
    · simp [Function.update_of_ne hti, hti]

private lemma diffRep_yList_single (β : Fin n → ℕ) :
    ∀ (l : List (Fin n)) (γ : Fin n → ℕ), l.Nodup →
      diffRep n k ((l.map (fun i => yGen n k i ^ β i)).prod) (Finsupp.single γ (1 : k)) =
        ((l.map (fun i => (γ i).descFactorial (β i))).prod : k) •
          Finsupp.single (fun i => if i ∈ l then γ i - β i else γ i) (1 : k)
  | [], γ, _ => by simp
  | i :: l, γ, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.prod_cons, map_mul, map_pow, diffRep_yGen, Module.End.mul_apply]
    rw [diffRep_yList_single β l γ hnd.2, map_smul, Dop_pow_single, smul_smul, Nat.cast_mul,
      mul_comm]
    simp only [hnd.1, ↓reduceIte]
    have hfn : Function.update (fun j => if j ∈ l then γ j - β j else γ j) i (γ i - β i) =
        (fun j => if j ∈ i :: l then γ j - β j else γ j) := by
      ext t
      by_cases hti : t = i
      · subst hti; simp
      · simp [Function.update_of_ne hti, hti]
    rw [hfn]

lemma diffRep_weylMon_single (α β γ : Fin n → ℕ) :
    diffRep n k (weylMon n k α β) (Finsupp.single γ (1 : k)) =
      (∏ i : Fin n, ((γ i).descFactorial (β i) : k)) •
        Finsupp.single (fun i => γ i - β i + α i) (1 : k) := by
  simp only [weylMon, xProd, yProd, map_mul, Module.End.mul_apply]
  rw [diffRep_yList_single n k β (List.finRange n) γ (List.nodup_finRange n), map_smul,
    diffRep_xList_single n k α (List.finRange n) _ (List.nodup_finRange n)]
  have hprod : (((List.finRange n).map (fun i => (γ i).descFactorial (β i))).prod : k) =
      ∏ i : Fin n, ((γ i).descFactorial (β i) : k) := by
    rw [Nat.cast_list_prod, List.map_map, ← Fin.prod_univ_def]
    rfl
  rw [hprod]
  have hfn : (fun i : Fin n => if i ∈ List.finRange n then
      (if i ∈ List.finRange n then γ i - β i else γ i) + α i
      else if i ∈ List.finRange n then γ i - β i else γ i) =
      (fun i : Fin n => γ i - β i + α i) := by
    ext i; simp [List.mem_finRange]
  rw [hfn]

/-- Linear independence of the normal-ordered monomials `x^α y^β` over a field of char 0. -/
lemma weylMon_linearIndependent [CharZero k] :
    LinearIndependent k (fun p : (Fin n → ℕ) × (Fin n → ℕ) => weylMon n k p.1 p.2) := by
  rw [linearIndependent_iff']
  intro s c hc
  by_contra hne
  push_neg at hne
  classical
  have hs' : (s.filter (fun p => c p ≠ 0)).Nonempty := by
    obtain ⟨p, hp, hcp⟩ := hne
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hcp⟩⟩
  obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image (s.filter (fun p => c p ≠ 0))
    (fun p : (Fin n → ℕ) × (Fin n → ℕ) => ∑ i : Fin n, p.2 i) hs'
  have hp₀_s : p₀ ∈ s := (Finset.mem_filter.mp hp₀).1
  have hcp₀ : c p₀ ≠ 0 := (Finset.mem_filter.mp hp₀).2
  have heval : (diffRep n k (∑ p ∈ s, c p • weylMon n k p.1 p.2))
      (Finsupp.single p₀.2 (1 : k)) p₀.1 = 0 := by
    rw [hc, map_zero, LinearMap.zero_apply, Finsupp.zero_apply]
  rw [map_sum, LinearMap.sum_apply, Finsupp.finset_sum_apply] at heval
  have hterm : ∀ p ∈ s,
      (diffRep n k (c p • weylMon n k p.1 p.2)) (Finsupp.single p₀.2 (1 : k)) p₀.1 =
        if p = p₀ then c p₀ * ∏ i : Fin n, ((p₀.2 i)! : k) else 0 := by
    intro p hp
    rw [map_smul, LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul, diffRep_weylMon_single]
    by_cases hcp : c p = 0
    · have hpne : p ≠ p₀ := fun h => hcp₀ (h ▸ hcp)
      simp [hcp, hpne]
    · have hp' : p ∈ s.filter (fun p => c p ≠ 0) := Finset.mem_filter.mpr ⟨hp, hcp⟩
      have hle : ∑ i : Fin n, p₀.2 i ≤ ∑ i : Fin n, p.2 i := hmin p hp'
      by_cases h2 : p.2 = p₀.2
      · rw [h2]
        have hsub : (fun i : Fin n => p₀.2 i - p₀.2 i + p.1 i) = p.1 := by
          ext i; simp
        rw [hsub, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
        have hdesc : ∀ i : Fin n, (p₀.2 i).descFactorial (p₀.2 i) = (p₀.2 i)! :=
          fun i => Nat.descFactorial_self (p₀.2 i)
        simp only [hdesc]
        by_cases h1 : p.1 = p₀.1
        · have hpeq : p = p₀ := Prod.ext h1 h2
          simp [hpeq]
        · have hpne : p ≠ p₀ := fun h => h1 (congrArg Prod.fst h)
          simp [h1, hpne]
      · have hex : ∃ i : Fin n, p₀.2 i < p.2 i := by
          by_contra hall
          push_neg at hall
          have heq : ∀ i ∈ Finset.univ, p.2 i = p₀.2 i := by
            have hsum_eq : ∑ i : Fin n, p.2 i = ∑ i : Fin n, p₀.2 i :=
              le_antisymm (Finset.sum_le_sum (fun i _ => hall i)) hle
            intro i hi
            by_contra hne_i
            have hlt_i : p.2 i < p₀.2 i := lt_of_le_of_ne (hall i) hne_i
            have hlt_sum : ∑ j : Fin n, p.2 j < ∑ j : Fin n, p₀.2 j :=
              Finset.sum_lt_sum (fun j _ => hall j) ⟨i, hi, hlt_i⟩
            omega
          exact h2 (funext fun i => heq i (Finset.mem_univ i))
        obtain ⟨i₀, hi₀⟩ := hex
        have hzero : ∏ i : Fin n, ((p₀.2 i).descFactorial (p.2 i) : k) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ i₀)
          rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi₀, Nat.cast_zero]
        have hpne : p ≠ p₀ := fun h => h2 (congrArg Prod.snd h)
        simp [hzero, hpne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s p₀, if_pos hp₀_s] at heval
  have hfac : ∏ i : Fin n, ((p₀.2 i)! : k) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact mul_ne_zero hcp₀ hfac heval

/-- The PBW `k`-basis of `WeylAlgebra n k` indexed by `(Fin n → ℕ) × (Fin n → ℕ)`. -/
noncomputable def weylBasis [CharZero k] :
    Module.Basis ((Fin n → ℕ) × (Fin n → ℕ)) k (WeylAlgebra n k) :=
  Module.Basis.mk (weylMon_linearIndependent n k) (by rw [weylMon_span])

lemma weylBasis_apply [CharZero k] (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    weylBasis n k p = weylMon n k p.1 p.2 := by
  simp [weylBasis]



end WeylPBW

/-! ### Section 3: Bernstein filtration cardinality and rank upper bound `r ≤ n!` -/

section RankBound

/-- Finite simplex `{f : Fin m → ℕ | ∑ i, f i ≤ d}`. -/
def simplexFinset (m d : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset (fun _ : Fin m => Finset.range (d + 1))).filter
    (fun f => ∑ i : Fin m, f i ≤ d)

lemma mem_simplexFinset {m d : ℕ} {f : Fin m → ℕ} :
    f ∈ simplexFinset m d ↔ ∑ i : Fin m, f i ≤ d := by
  simp only [simplexFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have hi : f i ≤ ∑ j : Fin m, f j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

private lemma sum_range_add_choose (m : ℕ) :
    ∀ d : ℕ, ∑ j ∈ Finset.range (d + 1), (j + m).choose m = (d + (m + 1)).choose (m + 1)
  | 0 => by simp
  | d + 1 => by
    rw [Finset.sum_range_succ, sum_range_add_choose m d]
    have h1 : d + 1 + (m + 1) = (d + m + 1) + 1 := by omega
    have h2 : d + (m + 1) = d + m + 1 := by omega
    have h3 : d + 1 + m = d + m + 1 := by omega
    rw [h1, h2, h3, Nat.choose_succ_succ (d + m + 1) m, add_comm]

lemma card_simplexFinset : ∀ m d : ℕ, (simplexFinset m d).card = (d + m).choose m
  | 0, d => by
    have h : simplexFinset 0 d = {Fin.elim0} := by
      ext f
      simp only [mem_simplexFinset, Finset.univ_eq_empty, Finset.sum_empty, Nat.zero_le,
        Finset.mem_singleton, true_iff]
      ext i; exact i.elim0
    simp [h]
  | m + 1, d => by
    have hpart : (simplexFinset (m + 1) d).card =
        ∑ k ∈ Finset.range (d + 1),
          ((simplexFinset (m + 1) d).filter (fun f => f 0 = k)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext f
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, mem_simplexFinset]
        constructor
        · intro hf
          refine ⟨f 0, ?_, hf, rfl⟩
          have h0 : f 0 ≤ ∑ i : Fin (m + 1), f i :=
            Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ 0)
          omega
        · rintro ⟨_, _, hf, _⟩; exact hf
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro f hfa hfb
        have ha : f 0 = a := (Finset.mem_filter.mp hfa).2
        have hb : f 0 = b := (Finset.mem_filter.mp hfb).2
        exact hab (ha.symm.trans hb)
    rw [hpart]
    have hfib : ∀ k ∈ Finset.range (d + 1),
        ((simplexFinset (m + 1) d).filter (fun f => f 0 = k)).card =
          (simplexFinset m (d - k)).card := by
      intro k hk
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine Finset.card_bij (fun f _ => Fin.tail f) ?_ ?_ ?_
      · intro f hf
        rw [Finset.mem_filter, mem_simplexFinset] at hf
        rw [mem_simplexFinset]
        have hsum : ∑ i : Fin (m + 1), f i = f 0 + ∑ i : Fin m, Fin.tail f i :=
          Fin.sum_univ_succ f
        omega
      · intro f₁ hf₁ f₂ hf₂ htail
        have h0₁ : f₁ 0 = k := (Finset.mem_filter.mp hf₁).2
        have h0₂ : f₂ 0 = k := (Finset.mem_filter.mp hf₂).2
        ext i
        refine Fin.cases ?_ ?_ i
        · exact h0₁.trans h0₂.symm
        · intro j; exact congrFun htail j
      · intro g hg
        rw [mem_simplexFinset] at hg
        refine ⟨Fin.cons k g, ?_, ?_⟩
        · rw [Finset.mem_filter, mem_simplexFinset, Fin.sum_univ_succ, Fin.cons_zero]
          refine ⟨?_, rfl⟩
          have hle := Nat.add_le_of_le_sub hkd hg
          have htail : ∑ i : Fin m, Fin.cons (α := fun _ => ℕ) k g i.succ = ∑ i : Fin m, g i := by
            apply Finset.sum_congr rfl; intro i _; simp
          rw [htail]
          omega
        · ext i; simp
    rw [Finset.sum_congr rfl hfib]
    have hih : ∑ k ∈ Finset.range (d + 1), (simplexFinset m (d - k)).card =
        ∑ k ∈ Finset.range (d + 1), (d - k + m).choose m := by
      apply Finset.sum_congr rfl
      intro k _
      exact card_simplexFinset m (d - k)
    rw [hih]
    have href := Finset.sum_range_reflect (fun j => (j + m).choose m) (d + 1)
    have hcongr : ∑ k ∈ Finset.range (d + 1), (d - k + m).choose m =
        ∑ k ∈ Finset.range (d + 1), (d + 1 - 1 - k + m).choose m := by
      apply Finset.sum_congr rfl; intro k _; simp
    rw [hcongr, href]
    exact sum_range_add_choose m d

lemma card_weylIndexSet (n d : ℕ) : (weylIndexSet n d).card = (d + 2 * n).choose (2 * n) := by
  have hbij : (weylIndexSet n d).card = (simplexFinset (n + n) d).card := by
    refine Finset.card_bij (fun p _ => Fin.append p.1 p.2) ?_ ?_ ?_
    · intro p hp
      rw [mem_weylIndexSet] at hp
      rw [mem_simplexFinset, Fin.sum_univ_add]
      have h1 : ∀ i : Fin n, Fin.append p.1 p.2 (Fin.castAdd n i) = p.1 i := Fin.append_left p.1 p.2
      have h2 : ∀ i : Fin n, Fin.append p.1 p.2 (Fin.natAdd n i) = p.2 i := Fin.append_right p.1 p.2
      simp only [h1, h2]
      rw [Finset.sum_add_distrib] at hp
      exact hp
    · intro p₁ _ p₂ _ heq
      ext i
      · have h := congrFun heq (Fin.castAdd n i)
        rwa [Fin.append_left, Fin.append_left] at h
      · have h := congrFun heq (Fin.natAdd n i)
        rwa [Fin.append_right, Fin.append_right] at h
    · intro g hg
      rw [mem_simplexFinset] at hg
      refine ⟨(fun i => g (Fin.castAdd n i), fun i => g (Fin.natAdd n i)), ?_, ?_⟩
      · rw [mem_weylIndexSet, Finset.sum_add_distrib]
        simpa [Fin.sum_univ_add] using hg
      · ext i
        refine Fin.addCases ?_ ?_ i
        · intro j; exact Fin.append_left _ _ j
        · intro j; exact Fin.append_right _ _ j
  rw [hbij, card_simplexFinset, two_mul]

/-- The invariant part `F_d ∩ A_n^{S_n}` of the Bernstein filtration. -/
noncomputable def weylInvFilt (n : ℕ) (k : Type*) [Field k] (d : ℕ) :
    Submodule k (WeylAlgebra n k) :=
  weylFilt n k d ⊓ (weylInvariants n k).toSubmodule

lemma finrank_weylFilt (n : ℕ) (k : Type*) [Field k] [CharZero k] (d : ℕ) :
    Module.finrank k (weylFilt n k d) = (weylIndexSet n d).card := by
  have hind : LinearIndependent k (fun p : weylIndexSet n d => weylMon n k p.1.1 p.1.2) :=
    (weylMon_linearIndependent n k).comp Subtype.val Subtype.val_injective
  have hspan : weylFilt n k d =
      Submodule.span k (Set.range (fun p : weylIndexSet n d => weylMon n k p.1.1 p.1.2)) := by
    unfold weylFilt
    congr 1
    ext x
    simp
  rw [hspan, finrank_span_eq_card hind, Fintype.card_coe]

lemma card_le_factorial_mul_finrank_invFilt (n : ℕ) (k : Type*) [Field k] [CharZero k] (d : ℕ) :
    (weylIndexSet n d).card ≤ n ! * Module.finrank k (weylInvFilt n k d) := by
  let S := weylIndexSet n d
  let r : S → S → Prop := fun p q =>
    ∃ σ : Equiv.Perm (Fin n), q.1.1 = p.1.1 ∘ σ.symm ∧ q.1.2 = p.1.2 ∘ σ.symm
  have hr : Equivalence r := by
    refine ⟨fun p => ⟨1, rfl, rfl⟩, ?_, ?_⟩
    · rintro p q ⟨σ, h1, h2⟩
      exact ⟨σ.symm, by ext i; simpa using (congrFun h1 (σ i)).symm,
        by ext i; simpa using (congrFun h2 (σ i)).symm⟩
    · rintro p q t ⟨σ, h1, h2⟩ ⟨τ, g1, g2⟩
      exact ⟨τ * σ, by rw [g1, h1]; rfl, by rw [g2, h2]; rfl⟩
  let setoid : Setoid S := ⟨r, hr⟩
  let Orb := Quotient setoid
  classical
  haveI : Fintype Orb := Quotient.fintype setoid
  have hcard_S : Fintype.card S ≤ n ! * Fintype.card Orb := by
    let f : Equiv.Perm (Fin n) × Orb → S := fun x =>
      ⟨(x.2.out.1.1 ∘ x.1.symm, x.2.out.1.2 ∘ x.1.symm), by
        have hmem := (mem_weylIndexSet n).mp x.2.out.2
        rw [mem_weylIndexSet]
        have hsum := Equiv.sum_comp x.1.symm (fun i => x.2.out.1.1 i + x.2.out.1.2 i)
        simpa [Function.comp_apply, hsum] using hmem⟩
    have hsurj : Function.Surjective f := by
      intro p
      have hrel : setoid.r (Quotient.mk setoid p).out p :=
        Quotient.exact (Quotient.out_eq (Quotient.mk setoid p))
      obtain ⟨σ, h1, h2⟩ := hrel
      refine ⟨(σ, Quotient.mk setoid p), ?_⟩
      apply Subtype.ext
      exact Prod.ext h1.symm h2.symm
    have hle := Fintype.card_le_of_surjective f hsurj
    simpa [Fintype.card_prod, Fintype.card_perm] using hle
  let orbVec : Orb → weylInvFilt n k d := fun o =>
    ⟨∑ σ : Equiv.Perm (Fin n), permAction n k σ (weylMon n k o.out.1.1 o.out.1.2), by
      refine ⟨?_, ?_⟩
      · apply Submodule.sum_mem
        intro σ _
        rw [permAction_weylMon]
        apply weylMon_mem_weylFilt
        have hmem := (mem_weylIndexSet n).mp o.out.2
        have hsum := Equiv.sum_comp σ.symm (fun i => o.out.1.1 i + o.out.1.2 i)
        simpa [Function.comp_apply, hsum] using hmem
      · intro τ
        rw [map_sum]
        have hcomp : ∀ σ : Equiv.Perm (Fin n),
            permAction n k τ (permAction n k σ (weylMon n k o.out.1.1 o.out.1.2)) =
              permAction n k (τ * σ) (weylMon n k o.out.1.1 o.out.1.2) :=
          fun σ => (permAction_comp n k τ σ _).symm
        rw [Finset.sum_congr rfl (fun σ _ => hcomp σ)]
        exact Equiv.sum_comp (Equiv.mulLeft τ)
          (fun σ => permAction n k σ (weylMon n k o.out.1.1 o.out.1.2))⟩
  have hind_val : LinearIndependent k (fun o : Orb => (orbVec o).1) := by
    rw [linearIndependent_iff]
    intro l hl
    ext o₀
    let g' : Orb → k := fun o => l o
    have hval0 : ∑ o : Orb, g' o • (orbVec o).1 = 0 := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype l (fun i a => a • (orbVec i).1) (fun _ => zero_smul _ _)] at hl
      simpa [g'] using hl
    change g' o₀ = 0
    have hval : (weylBasis n k).repr (∑ o : Orb, g' o • (orbVec o).1) o₀.out.1 = 0 := by
      rw [hval0, map_zero, Finsupp.zero_apply]
    rw [map_sum, Finsupp.finset_sum_apply] at hval
    have hterm : ∀ o : Orb,
        (weylBasis n k).repr (g' o • (orbVec o).1) o₀.out.1 =
          if o = o₀ then
            g' o₀ * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
              o₀.out.1.1 ∘ σ.symm = o₀.out.1.1 ∧ o₀.out.1.2 ∘ σ.symm = o₀.out.1.2)).card
          else 0 := by
      intro o
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      change g' o * (weylBasis n k).repr
        (∑ σ : Equiv.Perm (Fin n), permAction n k σ (weylMon n k o.out.1.1 o.out.1.2)) o₀.out.1 = _
      rw [map_sum, Finsupp.finset_sum_apply]
      have hσ : ∀ σ : Equiv.Perm (Fin n),
          (weylBasis n k).repr (permAction n k σ (weylMon n k o.out.1.1 o.out.1.2)) o₀.out.1 =
            if o.out.1.1 ∘ σ.symm = o₀.out.1.1 ∧ o.out.1.2 ∘ σ.symm = o₀.out.1.2 then 1 else 0 := by
        intro σ
        rw [permAction_weylMon, ← weylBasis_apply n k (o.out.1.1 ∘ σ.symm, o.out.1.2 ∘ σ.symm), Module.Basis.repr_self, Finsupp.single_apply]
        congr 1
        exact propext Prod.ext_iff
      rw [Finset.sum_congr rfl (fun σ _ => hσ σ), Finset.sum_boole]
      by_cases ho : o = o₀
      · subst ho; simp
      · rw [if_neg ho]
        have hempty : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
            o.out.1.1 ∘ σ.symm = o₀.out.1.1 ∧ o.out.1.2 ∘ σ.symm = o₀.out.1.2) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro σ _ hEq
          apply ho
          have hrel : setoid.r o.out o₀.out := ⟨σ, hEq.1.symm, hEq.2.symm⟩
          have hq : Quotient.mk setoid o.out = Quotient.mk setoid o₀.out := Quotient.sound hrel
          simpa [Quotient.out_eq] using hq
        simp [hempty]
    rw [Finset.sum_congr rfl (fun o _ => hterm o), Finset.sum_ite_eq' Finset.univ o₀,
      if_pos (Finset.mem_univ o₀)] at hval
    have hpos : 0 < (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        o₀.out.1.1 ∘ σ.symm = o₀.out.1.1 ∧ o₀.out.1.2 ∘ σ.symm = o₀.out.1.2)).card := by
      rw [Finset.card_pos]
      exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, rfl, rfl⟩⟩
    have hne : ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        o₀.out.1.1 ∘ σ.symm = o₀.out.1.1 ∧ o₀.out.1.2 ∘ σ.symm = o₀.out.1.2)).card : k) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
    exact (mul_eq_zero.mp hval).resolve_right hne
  have hind : LinearIndependent k orbVec :=
    LinearIndependent.of_comp (weylInvFilt n k d).subtype hind_val
  haveI : Module.Finite k (weylFilt n k d) := by
    have hspan : weylFilt n k d =
        Submodule.span k (Set.range (fun p : weylIndexSet n d => weylMon n k p.1.1 p.1.2)) := by
      unfold weylFilt; congr 1; ext x; simp
    rw [hspan]
    exact Module.Finite.span_of_finite k (Set.finite_range _)
  haveI : IsNoetherian k (weylFilt n k d) := isNoetherian_of_isNoetherianRing_of_finite k (weylFilt n k d)
  haveI : Module.Finite k (weylInvFilt n k d) :=
    Module.Finite.of_injective (Submodule.inclusion (inf_le_left : weylInvFilt n k d ≤ weylFilt n k d))
      (Submodule.inclusion_injective _)
  have horb_le : Fintype.card Orb ≤ Module.finrank k (weylInvFilt n k d) :=
    hind.fintype_card_le_finrank
  have hS_eq : Fintype.card S = (weylIndexSet n d).card := Fintype.card_coe _
  rw [← hS_eq]
  exact le_trans hcard_S (Nat.mul_le_mul_left (n !) horb_le)

private lemma nat_pow_growth_contradiction {N m c : ℕ} (hm : 0 < m)
    (h : ∀ d : ℕ, (N + 1) * (d + m).choose m ≤ N * (d + c + m).choose m) : False := by
  have hpow : ∀ d : ℕ, (N + 1) * (d + 1) ^ m ≤ N * (d + c + m) ^ m := by
    intro d
    have h1 := Nat.mul_le_mul_left (m !) (h d)
    rw [← Nat.mul_assoc, Nat.mul_comm (m !) (N + 1), Nat.mul_assoc,
      ← Nat.descFactorial_eq_factorial_mul_choose,
      ← Nat.mul_assoc, Nat.mul_comm (m !) N, Nat.mul_assoc,
      ← Nat.descFactorial_eq_factorial_mul_choose] at h1
    have hlo : (d + 1) ^ m ≤ (d + m).descFactorial m := by
      have hgen : ∀ k : ℕ, (d + 1) ^ k ≤ (d + k).descFactorial k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', ← Nat.add_assoc, Nat.succ_descFactorial_succ]
          exact Nat.mul_le_mul (by omega) ih
      exact hgen m
    have hhi : (d + c + m).descFactorial m ≤ (d + c + m) ^ m :=
      Nat.descFactorial_le_pow (d + c + m) m
    exact le_trans (Nat.mul_le_mul_left (N + 1) hlo) (le_trans h1 (Nat.mul_le_mul_left N hhi))
  set A := c + m
  set M := N * 2 ^ m * A + A + 1
  have hM_pos : 1 ≤ M := by omega
  have hMA : A ≤ M := by omega
  have hbin : (M + A) ^ m ≤ M ^ m + 2 ^ m * A * M ^ (m - 1) := by
    rw [add_comm M A, add_pow, Finset.sum_range_succ']
    simp only [Nat.sub_zero, pow_zero, one_mul, mul_one, Nat.choose_zero_right, Nat.cast_one]
    rw [add_comm]
    apply Nat.add_le_add_left
    have hterm : ∀ k ∈ Finset.range m,
        A ^ (k + 1) * M ^ (m - (k + 1)) * m.choose (k + 1) ≤
          m.choose (k + 1) * (A * M ^ (m - 1)) := by
      intro k hk
      have hkm : k < m := Finset.mem_range.mp hk
      have hAk : A ^ (k + 1) = A * A ^ k := by rw [pow_succ']
      rw [hAk]
      have hpow_le : (A * A ^ k) * M ^ (m - (k + 1)) ≤ A * M ^ (m - 1) := by
        calc (A * A ^ k) * M ^ (m - (k + 1))
            = A * (A ^ k * M ^ (m - (k + 1))) := by ring
          _ ≤ A * (M ^ k * M ^ (m - (k + 1))) :=
              Nat.mul_le_mul_left A (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hMA k))
          _ = A * M ^ (k + (m - (k + 1))) := by rw [← pow_add]
          _ = A * M ^ (m - 1) := by congr 2; omega
      calc (A * A ^ k) * M ^ (m - (k + 1)) * m.choose (k + 1)
          = m.choose (k + 1) * ((A * A ^ k) * M ^ (m - (k + 1))) := by ring
        _ ≤ m.choose (k + 1) * (A * M ^ (m - 1)) :=
            Nat.mul_le_mul_left _ hpow_le
    calc ∑ k ∈ Finset.range m, A ^ (k + 1) * M ^ (m - (k + 1)) * m.choose (k + 1)
        ≤ ∑ k ∈ Finset.range m, m.choose (k + 1) * (A * M ^ (m - 1)) :=
          Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.range m, m.choose (k + 1)) * (A * M ^ (m - 1)) := by
          rw [Finset.sum_mul]
      _ ≤ 2 ^ m * (A * M ^ (m - 1)) := by
          apply Nat.mul_le_mul_right
          have hsum := Nat.sum_range_choose m
          rw [Finset.sum_range_succ'] at hsum
          omega
      _ = 2 ^ m * A * M ^ (m - 1) := by ring
  have hd_spec := hpow (M - 1)
  have hM_eq : M - 1 + 1 = M := by omega
  have hMA_le : M - 1 + c + m ≤ M + A := by omega
  rw [hM_eq] at hd_spec
  have h1 : (N + 1) * M ^ m ≤ N * (M + A) ^ m :=
    le_trans hd_spec (Nat.mul_le_mul_left N (Nat.pow_le_pow_left hMA_le m))
  have h2 : N * (M + A) ^ m ≤ N * M ^ m + N * 2 ^ m * A * M ^ (m - 1) := by
    calc N * (M + A) ^ m ≤ N * (M ^ m + 2 ^ m * A * M ^ (m - 1)) :=
          Nat.mul_le_mul_left N hbin
      _ = N * M ^ m + N * 2 ^ m * A * M ^ (m - 1) := by ring
  have h3 : N * M ^ m + M ^ m ≤ N * M ^ m + N * 2 ^ m * A * M ^ (m - 1) := by
    have hle := le_trans h1 h2
    rwa [Nat.add_mul, Nat.one_mul] at hle
  have h4 : M ^ m ≤ N * 2 ^ m * A * M ^ (m - 1) := Nat.le_of_add_le_add_left h3
  have h5 : M * M ^ (m - 1) ≤ N * 2 ^ m * A * M ^ (m - 1) := by
    rwa [← pow_succ', Nat.sub_add_cancel hm]
  have hMpow_pos : 0 < M ^ (m - 1) := Nat.pow_pos (by omega)
  have h6 : M ≤ N * 2 ^ m * A := Nat.le_of_mul_le_mul_right h5 hMpow_pos
  omega

/-- Any free left `A_n(k)^{S_n}`-basis of `A_n(k)` has rank `r ≤ n!`. -/
lemma rank_le_factorial {n r : ℕ} (hn : 1 ≤ n) {k : Type*} [Field k] [CharZero k]
    (e : WeylAlgebra n k ≃ₗ[weylInvariants n k] (Fin r → weylInvariants n k)) :
    r ≤ n ! := by
  let b : Fin r → WeylAlgebra n k := fun j => e.symm (Pi.single j 1)
  classical
  let degs : Finset ℕ := Finset.univ.biUnion (fun j : Fin r =>
    ((weylBasis n k).repr (b j)).support.image (fun p => ∑ i : Fin n, (p.1 i + p.2 i)))
  let c : ℕ := degs.sup id
  have hb_mem : ∀ j : Fin r, b j ∈ weylFilt n k c := by
    intro j
    rw [← (weylBasis n k).linearCombination_repr (b j), Finsupp.linearCombination_apply, Finsupp.sum]
    apply Submodule.sum_mem
    intro p hp
    rw [weylBasis_apply]
    apply Submodule.smul_mem
    apply weylMon_mem_weylFilt
    have hmem : (∑ i : Fin n, (p.1 i + p.2 i)) ∈ degs :=
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
    exact Finset.le_sup (f := id) hmem
  have hineq : ∀ d : ℕ, r * (d + 2 * n).choose (2 * n) ≤ n ! * (d + c + 2 * n).choose (2 * n) := by
    intro d
    let φ : (Fin r → weylInvFilt n k d) →ₗ[k] weylFilt n k (d + c) :=
      { toFun := fun f => ⟨∑ j : Fin r, (f j).1 * b j, by
          apply Submodule.sum_mem
          intro j _
          exact weylFilt_mul n k (f j).2.1 (hb_mem j)⟩
        map_add' := fun f g => by
          apply Subtype.ext
          simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun s f => by
          apply Subtype.ext
          simp [smul_mul_assoc, Finset.smul_sum] }
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro f hf
      have hsum0 : ∑ j : Fin r, (f j).1 * b j = 0 := congrArg Subtype.val hf
      let g : Fin r → weylInvariants n k := fun j => ⟨(f j).1, (f j).2.2⟩
      have heg : e.symm g = 0 := by
        have hdecomp : g = ∑ j : Fin r, g j • Pi.single j (1 : weylInvariants n k) := by
          ext j
          simp [Finset.sum_apply, Pi.single_apply]
        rw [hdecomp, map_sum]
        have hterm : ∀ j : Fin r, e.symm (g j • Pi.single j 1) = (f j).1 * b j := by
          intro j
          rw [map_smul]
          rfl
        rw [Finset.sum_congr rfl (fun j _ => hterm j)]
        exact hsum0
      have hg0 : g = 0 := e.symm.injective (heg.trans (map_zero e.symm).symm)
      funext j
      have hgj : (g j).1 = 0 := congrArg (fun x : weylInvariants n k => x.1) (congrFun hg0 j)
      exact Subtype.ext hgj
    haveI : Module.Finite k (weylFilt n k (d + c)) := by
      have hspan : weylFilt n k (d + c) =
          Submodule.span k (Set.range (fun p : weylIndexSet n (d + c) => weylMon n k p.1.1 p.1.2)) := by
        unfold weylFilt; congr 1; ext x; simp
      rw [hspan]
      exact Module.Finite.span_of_finite k (Set.finite_range _)
    have hfin := LinearMap.finrank_le_finrank_of_injective hφ_inj
    have hpi : Module.finrank k (Fin r → weylInvFilt n k d) =
        r * Module.finrank k (weylInvFilt n k d) := by
      haveI : Module.Finite k (weylFilt n k d) := by
        have hspan : weylFilt n k d =
            Submodule.span k (Set.range (fun p : weylIndexSet n d => weylMon n k p.1.1 p.1.2)) := by
          unfold weylFilt; congr 1; ext x; simp
        rw [hspan]
        exact Module.Finite.span_of_finite k (Set.finite_range _)
      haveI : IsNoetherian k (weylFilt n k d) := isNoetherian_of_isNoetherianRing_of_finite k (weylFilt n k d)
      haveI : Module.Finite k (weylInvFilt n k d) :=
        Module.Finite.of_injective
          (Submodule.inclusion (inf_le_left : weylInvFilt n k d ≤ weylFilt n k d))
          (Submodule.inclusion_injective _)
      let bM := Module.Basis.ofVectorSpace k (weylInvFilt n k d)
      haveI : Module.Free k (weylInvFilt n k d) := Module.Free.of_basis bM
      rw [Module.finrank_pi_fintype (R := k)]
      simp
    rw [hpi, finrank_weylFilt, card_weylIndexSet] at hfin
    have hinv := card_le_factorial_mul_finrank_invFilt n k d
    rw [card_weylIndexSet] at hinv
    calc r * (d + 2 * n).choose (2 * n)
        ≤ r * (n ! * Module.finrank k (weylInvFilt n k d)) := Nat.mul_le_mul_left r hinv
      _ = n ! * (r * Module.finrank k (weylInvFilt n k d)) := by ring
      _ ≤ n ! * (d + c + 2 * n).choose (2 * n) := Nat.mul_le_mul_left (n !) hfin
  by_contra hr
  push_neg at hr
  exact nat_pow_growth_contradiction (N := n !) (m := 2 * n) (c := c) (by omega)
    (fun d => le_trans (Nat.mul_le_mul_right _ hr) (hineq d))

end RankBound

/-! ### Section 4: Jacobson ring `ℤ`, spreading out, and functoriality of `WeylAlgebra` -/

section SpreadingOut

/-- `ℤ` is a Jacobson ring. -/
lemma isJacobsonRing_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases hbot : P = ⊥
  · subst hbot
    rw [eq_bot_iff]
    intro z hz
    by_contra hz0
    obtain ⟨p, hp_gt, hp_prime⟩ := Nat.exists_infinite_primes (z.natAbs + 1)
    let M : Ideal ℤ := Ideal.span {(p : ℤ)}
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp_prime)
    have hM_max : M.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp_int.irreducible
    have hzM : z ∈ M := Ideal.mem_sInf.mp hz ⟨bot_le, hM_max⟩
    rw [Ideal.mem_span_singleton] at hzM
    have hdvd : p ∣ z.natAbs := Int.natCast_dvd.mp hzM
    have hle : p ≤ z.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hz0) hdvd
    omega
  · let a : ℤ := Submodule.IsPrincipal.generator P
    have ha : P = Ideal.span {a} := (Submodule.IsPrincipal.span_singleton_generator P).symm
    have ha0 : a ≠ 0 := by
      intro h0
      apply hbot
      rw [ha, h0, Ideal.span_singleton_eq_bot]
    have hpa : Prime a := (Ideal.span_singleton_prime ha0).mp (ha ▸ hP)
    have hmax : P.IsMaximal := ha ▸ PrincipalIdealRing.isMaximal_of_irreducible hpa.irreducible
    exact le_antisymm (sInf_le ⟨le_rfl, hmax⟩) Ideal.le_jacobson

/-- Every finitely generated `ℤ`-subalgebra `R ⊆ k` containing `(n!)⁻¹` (with `2 ≤ n`)
admits a ring homomorphism to a field `F` of prime characteristic `p > n`. -/
lemma exists_char_gt_field {k : Type} [Field k] [CharZero k] {n : ℕ} (hn : 2 ≤ n)
    (S : Finset k) (hinv : ((n ! : k)⁻¹) ∈ S) :
    ∃ (F : Type) (_ : Field F) (p : ℕ) (_ : CharP F p),
      Nat.Prime p ∧ n < p ∧ Nonempty (Algebra.adjoin ℤ (S : Set k) →+* F) := by
  let R := Algebra.adjoin ℤ (S : Set k)
  haveI : Algebra.FiniteType ℤ R := Algebra.FiniteType.adjoin_of_finite S.finite_toSet
  haveI : Nontrivial R := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  haveI : m.IsMaximal := hm
  let F := R ⧸ m
  letI : Field F := Ideal.Quotient.field m
  let φ : R →+* F := Ideal.Quotient.mk m
  haveI : IsJacobsonRing ℤ := isJacobsonRing_int
  have hft_F : Algebra.FiniteType ℤ F := by
    have hsurj : Function.Surjective (Ideal.Quotient.mkₐ ℤ m) := Ideal.Quotient.mk_surjective
    exact Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ m) hsurj
  have hfin : Module.Finite ℤ F := finite_of_finite_type_of_isJacobsonRing ℤ F
  have hint : Algebra.IsIntegral ℤ F := Algebra.IsIntegral.of_finite ℤ F
  have hn_unit_R : IsUnit (n ! : R) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨((n ! : k)⁻¹), Algebra.subset_adjoin hinv⟩, ?_⟩
    apply Subtype.ext
    have hne : (n ! : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simpa using mul_inv_cancel₀ hne
  have hn_ne_F : (n ! : F) ≠ 0 := by
    have hu : IsUnit (φ (n ! : R)) := hn_unit_R.map φ
    simpa [map_natCast] using hu.ne_zero
  have h2_ne_F : (2 : F) ≠ 0 := by
    intro h2
    have hdvd : 2 ∣ n ! := Nat.dvd_factorial (by omega) hn
    obtain ⟨t, ht⟩ := hdvd
    apply hn_ne_F
    rw [ht, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul]
  let p := ringChar F
  have hp_pos : p ≠ 0 := by
    intro hp0
    haveI : CharP F 0 := hp0 ▸ ringChar.charP F
    haveI : CharZero F := CharP.charP_to_charZero F
    have hhalf_int : IsIntegral ℤ ((2 : F)⁻¹) := Algebra.IsIntegral.isIntegral ((2 : F)⁻¹)
    obtain ⟨q, hq_monic, hq_eval⟩ := hhalf_int
    have hmul : (2 : F) ^ q.natDegree * Polynomial.eval₂ (algebraMap ℤ F) ((2 : F)⁻¹) q = 0 := by
      rw [hq_eval, mul_zero]
    rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum] at hmul
    have hlead : ∀ i ∈ Finset.range (q.natDegree + 1),
        (2 : F) ^ q.natDegree * (algebraMap ℤ F (q.coeff i) * ((2 : F)⁻¹) ^ i) =
          algebraMap ℤ F (q.coeff i * 2 ^ (q.natDegree - i)) := by
      intro i hi
      have hile : i ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h2pow : (2 : F) ^ q.natDegree * ((2 : F)⁻¹) ^ i = (2 : F) ^ (q.natDegree - i) := by
        conv_lhs => rw [← Nat.sub_add_cancel hile]
        rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ h2_ne_F, one_pow, mul_one]
      rw [map_mul, map_pow, map_ofNat]
      calc (2 : F) ^ q.natDegree * (algebraMap ℤ F (q.coeff i) * ((2 : F)⁻¹) ^ i)
          = algebraMap ℤ F (q.coeff i) * ((2 : F) ^ q.natDegree * ((2 : F)⁻¹) ^ i) := by ring
        _ = algebraMap ℤ F (q.coeff i) * (2 : F) ^ (q.natDegree - i) := by rw [h2pow]
    rw [Finset.sum_congr rfl hlead, ← map_sum] at hmul
    have hint_eq : ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * (2 : ℤ) ^ (q.natDegree - i) = 0 :=
      (Int.cast_eq_zero (α := F)).mp (by simpa using hmul)
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, hq_monic.coeff_natDegree] at hint_eq
    have hdvd2 : (2 : ℤ) ∣ ∑ i ∈ Finset.range q.natDegree, q.coeff i * (2 : ℤ) ^ (q.natDegree - i) := by
      apply Finset.dvd_sum
      intro i hi
      have hilt : i < q.natDegree := Finset.mem_range.mp hi
      have hpos : 1 ≤ q.natDegree - i := by omega
      exact dvd_mul_of_dvd_right (dvd_pow_self (2 : ℤ) (by omega)) _
    have h1dvd : (2 : ℤ) ∣ 1 := by
      have h1 : (1 : ℤ) = -(∑ i ∈ Finset.range q.natDegree, q.coeff i * (2 : ℤ) ^ (q.natDegree - i)) := by
        linarith
      rw [h1]
      exact dvd_neg.mpr hdvd2
    omega
  haveI : NeZero p := ⟨hp_pos⟩
  haveI hcharP : CharP F p := ringChar.charP F
  have hp_prime : Nat.Prime p := (CharP.char_is_prime_of_pos F p).out
  have hndvd : ¬ p ∣ n ! := by
    intro hdvd
    exact hn_ne_F ((CharP.cast_eq_zero_iff F p (n !)).mpr hdvd)
  have hnp : n < p := by
    by_contra hle
    push_neg at hle
    exact hndvd (Nat.dvd_factorial hp_prime.pos hle)
  exact ⟨F, inferInstance, p, hcharP, hp_prime, hnp, ⟨φ⟩⟩

/-- Functorial ring homomorphism `WeylAlgebra n R₁ →+* WeylAlgebra n R₂` induced by `f : R₁ →+* R₂`. -/
private noncomputable def weylAlgebraOfHom {n : ℕ} {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (f : R₁ →+* R₂) : Algebra R₁ (WeylAlgebra n R₂) :=
  let g : R₁ →+* WeylAlgebra n R₂ := (algebraMap R₂ (WeylAlgebra n R₂)).comp f
  { smul := fun r a => g r * a
    algebraMap := g
    commutes' := fun r a => Algebra.commutes (f r) a
    smul_def' := fun _ _ => rfl }

noncomputable def weylMap {n : ℕ} {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (f : R₁ →+* R₂) :
    WeylAlgebra n R₁ →+* WeylAlgebra n R₂ :=
  letI : Algebra R₁ (WeylAlgebra n R₂) := weylAlgebraOfHom f
  (RingQuot.liftAlgHom R₁
    ⟨FreeAlgebra.lift R₁ (fun s => match s with
        | Sum.inl i => xGen n R₂ i
        | Sum.inr i => yGen n R₂ i),
      by
        intro a b hab
        cases hab with
        | comm_xx i j => simp [map_mul, xGen_comm]
        | comm_yy i j => simp [map_mul, yGen_comm]
        | comm_yx i j =>
          by_cases hij : i = j
          · subst hij; simpa [map_mul, map_add, map_one] using yGen_mul_xGen n R₂ i i
          · simpa [hij, map_mul, map_add, map_zero] using yGen_mul_xGen n R₂ i j⟩).toRingHom

lemma weylMap_xGen {n : ℕ} {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (f : R₁ →+* R₂)
    (i : Fin n) : weylMap f (xGen n R₁ i) = xGen n R₂ i := by
  letI : Algebra R₁ (WeylAlgebra n R₂) := weylAlgebraOfHom f
  simp [weylMap, xGen]

lemma weylMap_yGen {n : ℕ} {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (f : R₁ →+* R₂)
    (i : Fin n) : weylMap f (yGen n R₁ i) = yGen n R₂ i := by
  letI : Algebra R₁ (WeylAlgebra n R₂) := weylAlgebraOfHom f
  simp [weylMap, yGen]

lemma weylMap_algebraMap {n : ℕ} {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (f : R₁ →+* R₂)
    (r : R₁) : weylMap f (algebraMap R₁ (WeylAlgebra n R₁) r) =
      algebraMap R₂ (WeylAlgebra n R₂) (f r) := by
  letI : Algebra R₁ (WeylAlgebra n R₂) := weylAlgebraOfHom f
  exact AlgHom.commutes _ r

lemma weylMap_smul {n : ℕ} {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (f : R₁ →+* R₂)
    (r : R₁) (a : WeylAlgebra n R₁) :
    weylMap f (r • a) = f r • weylMap f a := by
  rw [Algebra.smul_def, map_mul, weylMap_algebraMap, ← Algebra.smul_def]

lemma weylMap_weylMon {n : ℕ} {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (f : R₁ →+* R₂)
    (α β : Fin n → ℕ) :
    weylMap f (weylMon n R₁ α β) = weylMon n R₂ α β := by
  simp only [weylMon, xProd, yProd, map_mul, map_list_prod, List.map_map]
  congr 1 <;> (congr 1; apply List.map_congr_left; intro i _; simp [map_pow, weylMap_xGen, weylMap_yGen])

lemma weylMap_permAction {n : ℕ} {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (f : R₁ →+* R₂)
    (σ : Equiv.Perm (Fin n)) (a : WeylAlgebra n R₁) :
    weylMap f (permAction n R₁ σ a) = permAction n R₂ σ (weylMap f a) := by
  have h1 : ∀ x : WeylAlgebra n R₁,
      weylMap f (permAction n R₁ σ x) = permAction n R₂ σ (weylMap f x) := by
    intro x
    have hmem : x ∈ Submodule.span R₁
        (Set.range (fun p : (Fin n → ℕ) × (Fin n → ℕ) => weylMon n R₁ p.1 p.2)) := by
      rw [weylMon_span]; trivial
    refine Submodule.span_induction (p := fun x _ =>
        weylMap f (permAction n R₁ σ x) = permAction n R₂ σ (weylMap f x))
      ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨⟨α, β⟩, rfl⟩
      rw [permAction_weylMon, weylMap_weylMon, weylMap_weylMon, permAction_weylMon]
    · simp
    · intro u v _ _ hu hv; simp [map_add, hu, hv]
    · intro r u _ hu
      simp only [map_smul, weylMap_smul, hu]
  exact h1 a

lemma weylMap_injective_of_injective {n : ℕ} {R : Type*} [CommRing R] {k : Type*} [Field k]
    [CharZero k] (f : R →+* k) (hf : Function.Injective f) :
    Function.Injective (weylMap (n := n) f) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hmem : a ∈ Submodule.span R
      (Set.range (fun p : (Fin n → ℕ) × (Fin n → ℕ) => weylMon n R p.1 p.2)) := by
    rw [weylMon_span]; trivial
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
  obtain ⟨c, rfl⟩ := hmem
  rw [Finsupp.sum, map_sum] at ha
  have hterm : ∀ p ∈ c.support,
      weylMap f (c p • weylMon n R p.1 p.2) = f (c p) • weylMon n k p.1 p.2 := by
    intro p _
    rw [weylMap_smul, weylMap_weylMon]
  rw [Finset.sum_congr rfl hterm] at ha
  have hlin := (linearIndependent_iff'.mp (weylMon_linearIndependent n k)) c.support (fun p => f (c p)) ha
  rw [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro p hp
  have hcp : c p = 0 := hf (by simpa using hlin p hp)
  simp [hcp]

end SpreadingOut

/-! ### Section 5: Truncated polynomial representation in characteristic `p > n` -/

section TruncatedPolyRep

variable (n : ℕ) (F : Type*) [Field F] (p : ℕ) [CharP F p]

/-- The `p^n`-dimensional truncated polynomial space `F[x_0, ..., x_{n-1}] / (x_0^p, ..., x_{n-1}^p)`. -/
abbrev Vp (n : ℕ) (F : Type*) (p : ℕ) := (Fin n → Fin p) → F

/-- Multiplication by `x_i` on `Vp n F p`. -/
def Xmod (i : Fin n) : Module.End F (Vp n F p) where
  toFun f α := if h : (α i).1 = 0 then 0 else f (Function.update α i ⟨(α i).1 - 1, by omega⟩)
  map_add' f g := by ext α; dsimp; split_ifs <;> simp
  map_smul' c f := by ext α; dsimp; split_ifs <;> simp

/-- Partial differentiation `∂/∂x_i` on `Vp n F p`. -/
def Dmod (i : Fin n) : Module.End F (Vp n F p) where
  toFun f α :=
    if h : (α i).1 + 1 < p then
      ((α i).1 + 1 : F) * f (Function.update α i ⟨(α i).1 + 1, h⟩)
    else 0
  map_add' f g := by ext α; dsimp; split_ifs <;> simp [mul_add]
  map_smul' c f := by ext α; dsimp; split_ifs <;> [ring; simp]

lemma Xmod_comm (i j : Fin n) : Xmod n F p i * Xmod n F p j = Xmod n F p j * Xmod n F p i := by
  apply LinearMap.ext; intro f; ext α
  simp only [Module.End.mul_apply, Xmod, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases hi : (α i).1 = 0 <;> by_cases hj : (α j).1 = 0
    · simp [hi, hj]
    · simp [hi, hj, Function.update_of_ne hij]
    · simp [hi, hj, Function.update_of_ne (Ne.symm hij)]
    · simp only [hi, hj, ↓reduceDIte, Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij)]
      congr 1
      ext t
      by_cases hti : t = i
      · subst hti; simp [Function.update_of_ne hij]
      · by_cases htj : t = j
        · subst htj; simp [Function.update_of_ne (Ne.symm hij)]
        · simp [Function.update_of_ne hti, Function.update_of_ne htj]

lemma Dmod_comm (i j : Fin n) : Dmod n F p i * Dmod n F p j = Dmod n F p j * Dmod n F p i := by
  apply LinearMap.ext; intro f; ext α
  simp only [Module.End.mul_apply, Dmod, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases hi : (α i).1 + 1 < p <;> by_cases hj : (α j).1 + 1 < p
    · simp only [hi, hj, ↓reduceDIte, Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij)]
      have hupd : Function.update (Function.update α i ⟨(α i).1 + 1, hi⟩) j ⟨(α j).1 + 1, hj⟩ =
          Function.update (Function.update α j ⟨(α j).1 + 1, hj⟩) i ⟨(α i).1 + 1, hi⟩ := by
        ext t
        by_cases hti : t = i
        · subst hti; simp [Function.update_of_ne hij]
        · by_cases htj : t = j
          · subst htj; simp [Function.update_of_ne (Ne.symm hij)]
          · simp [Function.update_of_ne hti, Function.update_of_ne htj]
      rw [hupd]; ring
    · simp [hi, hj, Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij)]
    · simp [hi, hj, Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij)]
    · simp [hi, hj, Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij)]

lemma Dmod_mul_Xmod (i j : Fin n) :
    Dmod n F p i * Xmod n F p j = Xmod n F p j * Dmod n F p i + if i = j then 1 else 0 := by
  apply LinearMap.ext; intro f; ext α
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Module.End.mul_apply, LinearMap.add_apply, Pi.add_apply,
      Module.End.one_apply, Xmod, Dmod, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h0 : (α i).1 = 0
    · by_cases hp1 : (α i).1 + 1 < p
      · have hupd : Function.update (Function.update α i ⟨(α i).1 + 1, hp1⟩) i
            ⟨(α i).1 + 1 - 1, by omega⟩ = α := by
          ext t; by_cases ht : t = i
          · subst ht; simp
          · simp [Function.update_of_ne ht]
        simp only [hp1, ↓reduceDIte, Function.update_self, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, hupd]
        rw [dif_pos h0, h0, Nat.cast_zero, zero_add, one_mul, zero_add]
      · have hp1' : p = 1 := by omega
        have h10 : (1 : F) = 0 := by
          have := CharP.cast_eq_zero F p
          simpa [hp1'] using this
        have hsub : f α = 0 := by rw [← one_mul (f α), h10, zero_mul]
        rw [dif_neg hp1, dif_pos h0, hsub, add_zero]
    · by_cases hp1 : (α i).1 + 1 < p
      · have hupd1 : Function.update (Function.update α i ⟨(α i).1 + 1, hp1⟩) i
            ⟨(α i).1 + 1 - 1, by omega⟩ = α := by
          ext t; by_cases ht : t = i
          · subst ht; simp
          · simp [Function.update_of_ne ht]
        have hupd2 : Function.update (Function.update α i ⟨(α i).1 - 1, by omega⟩) i
            ⟨(α i).1 - 1 + 1, by omega⟩ = α := by
          ext t; by_cases ht : t = i
          · subst ht; simp; omega
          · simp [Function.update_of_ne ht]
        have hlt : (α i).1 - 1 + 1 < p := by omega
        simp only [h0, hp1, hlt, ↓reduceDIte, Function.update_self, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, hupd1, hupd2]
        have hcast : (((α i).1 - 1 : ℕ) : F) + 1 = ((α i).1 : F) := by
          rw [← Nat.cast_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
        rw [hcast]
        ring
      · have hlt : (α i).1 - 1 + 1 < p := by omega
        have hupd2 : Function.update (Function.update α i ⟨(α i).1 - 1, by omega⟩) i
            ⟨(α i).1 - 1 + 1, hlt⟩ = α := by
          ext t; by_cases ht : t = i
          · subst ht; simp; omega
          · simp [Function.update_of_ne ht]
        simp only [h0, hp1, hlt, ↓reduceDIte, Function.update_self, hupd2]
        have hpeq : (α i).1 - 1 + 1 + 1 = p := by omega
        have hcast : ((((α i).1 - 1 : ℕ) : F) + 1) + 1 = 0 := by
          have : (((α i).1 - 1 + 1 + 1 : ℕ) : F) = (p : F) := by rw [hpeq]
          rw [CharP.cast_eq_zero F p] at this
          simpa [Nat.cast_add] using this
        linear_combination -(f α) * hcast
  · simp only [hij, ↓reduceIte, add_zero, Module.End.mul_apply, Xmod, Dmod,
      LinearMap.coe_mk, AddHom.coe_mk, Function.update_of_ne hij,
      Function.update_of_ne (Ne.symm hij)]
    by_cases hi : (α i).1 + 1 < p <;> by_cases hj : (α j).1 = 0
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceDIte]
      congr 2
      ext t
      by_cases hti : t = i
      · subst hti; simp [Function.update_of_ne hij]
      · by_cases htj : t = j
        · subst htj; simp [Function.update_of_ne (Ne.symm hij)]
        · simp [Function.update_of_ne hti, Function.update_of_ne htj]
    · simp [hi, hj]
    · simp [hi, hj]

/-- The `F`-algebra homomorphism `A_n(F) →ₐ[F] End_F(Vp n F p)`. -/
noncomputable def truncRep : WeylAlgebra n F →ₐ[F] Module.End F (Vp n F p) :=
  RingQuot.liftAlgHom F
    ⟨FreeAlgebra.lift F (fun s => match s with
        | Sum.inl i => Xmod n F p i
        | Sum.inr i => Dmod n F p i),
      by
        intro a b hab
        cases hab with
        | comm_xx i j => simp [map_mul, Xmod_comm]
        | comm_yy i j => simp [map_mul, Dmod_comm]
        | comm_yx i j =>
          by_cases hij : i = j
          · subst hij; simpa [map_mul, map_add, map_one] using Dmod_mul_Xmod n F p i i
          · simpa [hij, map_mul] using Dmod_mul_Xmod n F p i j⟩

lemma truncRep_xGen (i : Fin n) : truncRep n F p (xGen n F i) = Xmod n F p i := by
  simp [truncRep, xGen]

lemma truncRep_yGen (i : Fin n) : truncRep n F p (yGen n F i) = Dmod n F p i := by
  simp [truncRep, yGen]

lemma Xmod_pow_single (i : Fin n) (γ : Fin n → Fin p) :
    ∀ m : ℕ, (Xmod n F p i ^ m) (Pi.single γ (1 : F)) =
      if h : (γ i).1 + m < p then
        Pi.single (Function.update γ i ⟨(γ i).1 + m, h⟩) (1 : F)
      else 0
  | 0 => by
    have hlt : (γ i).1 + 0 < p := by simpa using (γ i).2
    simp [hlt]
  | m + 1 => by
    rw [pow_succ', Module.End.mul_apply, Xmod_pow_single i γ m]
    by_cases hm : (γ i).1 + m < p
    · rw [dif_pos hm]
      ext α
      simp only [Xmod, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hm1 : (γ i).1 + (m + 1) < p
      · rw [dif_pos hm1]
        by_cases h0 : (α i).1 = 0
        · rw [dif_pos h0]
          have hne : α ≠ Function.update γ i ⟨(γ i).1 + (m + 1), hm1⟩ := by
            intro heq
            have hi := congrArg (fun x : Fin n → Fin p => (x i).1) heq
            simp [h0] at hi
          simp [Pi.single_apply, hne]
        · rw [dif_neg h0]
          simp only [Pi.single_apply]
          congr 1
          apply propext
          constructor
          · intro h
            ext t
            by_cases ht : t = i
            · subst ht
              have hi := congrArg (fun x : Fin n → Fin p => (x t).1) h
              simp only [Function.update_self] at hi ⊢
              omega
            · have htt := congrFun h t
              have htt' := congrArg Fin.val htt
              simpa [Function.update_of_ne ht] using htt'
          · intro h
            ext t
            by_cases ht : t = i
            · subst ht
              have hi := congrArg (fun x : Fin n → Fin p => (x t).1) h
              simp only [Function.update_self] at hi ⊢
              omega
            · have htt := congrFun h t
              have htt' := congrArg Fin.val htt
              simpa [Function.update_of_ne ht] using htt'
      · rw [dif_neg hm1, Pi.zero_apply]
        by_cases h0 : (α i).1 = 0
        · simp [h0]
        · rw [dif_neg h0, Pi.single_apply, if_neg]
          intro h
          have hi := congrArg (fun x : Fin n → Fin p => (x i).1) h
          simp only [Function.update_self] at hi
          omega
    · have hm1 : ¬ (γ i).1 + (m + 1) < p := by omega
      simp [hm, hm1]

lemma Dmod_pow_single (i : Fin n) (γ : Fin n → Fin p) :
    ∀ m : ℕ, (Dmod n F p i ^ m) (Pi.single γ (1 : F)) =
      if m ≤ (γ i).1 then
        ((γ i).1.descFactorial m : F) •
          Pi.single (Function.update γ i ⟨(γ i).1 - m, by omega⟩) (1 : F)
      else 0
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ', Module.End.mul_apply, Dmod_pow_single i γ m]
    by_cases hm : m ≤ (γ i).1
    · rw [if_pos hm, map_smul]
      by_cases hm1 : m + 1 ≤ (γ i).1
      · rw [if_pos hm1]
        ext α
        simp only [Pi.smul_apply, smul_eq_mul, Dmod, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hlt : (α i).1 + 1 < p
        · rw [dif_pos hlt]
          simp only [Pi.single_apply]
          have hiff : Function.update α i ⟨(α i).1 + 1, hlt⟩ =
              Function.update γ i ⟨(γ i).1 - m, by omega⟩ ↔
              α = Function.update γ i ⟨(γ i).1 - (m + 1), by omega⟩ := by
            constructor
            · intro h
              ext t
              by_cases ht : t = i
              · subst ht
                have hi := congrArg (fun x : Fin n → Fin p => (x t).1) h
                simp only [Function.update_self] at hi ⊢
                omega
              · have htt := congrArg Fin.val (congrFun h t)
                simpa [Function.update_of_ne ht] using htt
            · intro h
              ext t
              by_cases ht : t = i
              · subst ht
                have hi := congrArg (fun x : Fin n → Fin p => (x t).1) h
                simp only [Function.update_self] at hi ⊢
                omega
              · have htt := congrArg Fin.val (congrFun h t)
                simpa [Function.update_of_ne ht] using htt
          by_cases hα : α = Function.update γ i ⟨(γ i).1 - (m + 1), by omega⟩
          · rw [if_pos (hiff.mpr hα), if_pos hα]
            have hαi : (α i).1 = (γ i).1 - (m + 1) := by
              have := congrArg (fun x : Fin n → Fin p => (x i).1) hα
              simpa using this
            rw [hαi, Nat.descFactorial_succ, Nat.cast_mul]
            have hcast : ((((γ i).1 - (m + 1) : ℕ) : F) + 1) = (((γ i).1 - m : ℕ) : F) := by
              rw [← Nat.cast_add_one]
              congr 1; omega
            rw [hcast]; ring
          · rw [if_neg (mt hiff.mp hα), if_neg hα]; ring
        · rw [dif_neg hlt, mul_zero]
          have hne : α ≠ Function.update γ i ⟨(γ i).1 - (m + 1), by omega⟩ := by
            intro h
            have hi := congrArg (fun x : Fin n → Fin p => (x i).1) h
            simp only [Function.update_self] at hi
            omega
          simp [Pi.single_apply, hne]
      · rw [if_neg hm1]
        have hmeq : (γ i).1 = m := by omega
        ext α
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Dmod, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hlt : (α i).1 + 1 < p
        · rw [dif_pos hlt, Pi.single_apply, if_neg]
          · ring
          · intro h
            have hi := congrArg (fun x : Fin n → Fin p => (x i).1) h
            simp only [Function.update_self] at hi
            omega
        · simp [hlt]
    · have hm1 : ¬ m + 1 ≤ (γ i).1 := by omega
      simp [hm, hm1]

/-- The truncated polynomial representation `truncRep : A_n(F) →ₐ[F] End_F(Vp n F p)` is surjective
when `p` is prime. -/
private lemma prime_not_dvd_factorial {p : ℕ} (hp : Nat.Prime p) :
    ∀ {m : ℕ}, m < p → ¬ p ∣ m !
  | 0, _, hdvd => by
    have := Nat.le_of_dvd (by decide) hdvd
    exact absurd this (not_le_of_gt hp.one_lt)
  | m + 1, hm, hdvd => by
    rw [Nat.factorial_succ] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have := Nat.le_of_dvd (Nat.succ_pos m) h1
      omega
    · exact prime_not_dvd_factorial hp (by omega) h2

lemma truncRep_surjective (hp : Nat.Prime p) :
    Function.Surjective (truncRep n F p) := by
  have hp_pos : 0 < p := hp.pos
  let top : Fin n → Fin p := fun _ => ⟨p - 1, by omega⟩
  have hfac_ne : ∀ m < p, ((m ! : ℕ) : F) ≠ 0 := by
    intro m hm
    rw [ne_eq, CharP.cast_eq_zero_iff F p]
    exact prime_not_dvd_factorial hp (by omega)
  have htop_mem : ∀ α β : Fin n → Fin p,
      ∃ a : WeylAlgebra n F, ∀ γ : Fin n → Fin p,
        truncRep n F p a (Pi.single γ (1 : F)) = if γ = β then Pi.single α (1 : F) else 0 := by
    intro α β
    let Ptop_i : Fin n → WeylAlgebra n F := fun i =>
      (((p - 1)! : F)⁻¹) • (xGen n F i ^ (p - 1) * yGen n F i ^ (p - 1))
    let Ptop : WeylAlgebra n F := ((List.finRange n).map Ptop_i).prod
    let D_α : WeylAlgebra n F :=
      ((List.finRange n).map (fun i =>
        (((p - 1)! : F)⁻¹ * ((α i).1 ! : F)) • (yGen n F i ^ (p - 1 - (α i).1)))).prod
    let X_β : WeylAlgebra n F :=
      ((List.finRange n).map (fun i => xGen n F i ^ (p - 1 - (β i).1))).prod
    refine ⟨D_α * Ptop * X_β, fun γ => ?_⟩
    simp only [map_mul, Module.End.mul_apply]
    have hX_list : ∀ (l : List (Fin n)) (δ : Fin n → Fin p), l.Nodup →
        truncRep n F p ((l.map (fun i => xGen n F i ^ (p - 1 - (β i).1))).prod)
          (Pi.single δ (1 : F)) =
          if hl : ∀ i ∈ l, (δ i).1 ≤ (β i).1 then
            Pi.single (fun i => if h : i ∈ l then
              ⟨(δ i).1 + (p - 1 - (β i).1), by have := hl i h; omega⟩
              else δ i) (1 : F)
          else 0 := by
      intro l
      induction l with
      | nil => intro δ _; simp
      | cons i tl ih =>
        intro δ hnd
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.prod_cons, map_mul, map_pow, truncRep_xGen, Module.End.mul_apply]
        rw [ih δ hnd.2]
        by_cases htl : ∀ j ∈ tl, (δ j).1 ≤ (β j).1
        · rw [dif_pos htl, Xmod_pow_single]
          simp only [hnd.1, ↓reduceDIte]
          by_cases hi : (δ i).1 ≤ (β i).1
          · have hlt : (δ i).1 + (p - 1 - (β i).1) < p := by omega
            have hall : ∀ j ∈ i :: tl, (δ j).1 ≤ (β j).1 := by
              intro j hj
              rcases List.mem_cons.mp hj with rfl | hj'
              · exact hi
              · exact htl j hj'
            rw [dif_pos hlt, dif_pos hall]
            congr 1; ext t
            by_cases hti : t = i
            · subst hti; simp
            · simp [hti]
          · have hlt : ¬ (δ i).1 + (p - 1 - (β i).1) < p := by omega
            have hall : ¬ ∀ j ∈ i :: tl, (δ j).1 ≤ (β j).1 :=
              fun h => hi (h i List.mem_cons_self)
            rw [dif_neg hlt, dif_neg hall]
        · have hall : ¬ ∀ j ∈ i :: tl, (δ j).1 ≤ (β j).1 :=
            fun h => htl (fun j hj => h j (List.mem_cons_of_mem i hj))
          rw [dif_neg htl, map_zero, dif_neg hall]
    have hP_list : ∀ (l : List (Fin n)) (δ : Fin n → Fin p), l.Nodup →
        truncRep n F p ((l.map Ptop_i).prod) (Pi.single δ (1 : F)) =
          if ∀ i ∈ l, (δ i).1 = p - 1 then Pi.single δ (1 : F) else 0 := by
      intro l
      induction l with
      | nil => intro δ _; simp
      | cons i tl ih =>
        intro δ hnd
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply]
        rw [ih δ hnd.2]
        by_cases htl : ∀ j ∈ tl, (δ j).1 = p - 1
        · rw [if_pos htl]
          simp only [Ptop_i, map_smul, map_mul, map_pow, truncRep_xGen, truncRep_yGen,
            LinearMap.smul_apply, Module.End.mul_apply, Dmod_pow_single]
          by_cases hi : (δ i).1 = p - 1
          · have hle : p - 1 ≤ (δ i).1 := by omega
            have hall : ∀ j ∈ i :: tl, (δ j).1 = p - 1 := by
              intro j hj
              rcases List.mem_cons.mp hj with rfl | hj'
              · exact hi
              · exact htl j hj'
            rw [if_pos hle, if_pos hall, map_smul, Xmod_pow_single]
            simp only [Function.update_self, hi, Nat.sub_self, Nat.zero_add,
              show p - 1 < p by omega, ↓reduceDIte, Function.update_idem,
              Nat.descFactorial_self, smul_smul, inv_mul_cancel₀ (hfac_ne (p - 1) (by omega)),
              one_smul]
            congr 1; ext t
            by_cases hti : t = i
            · subst hti; simp [hi]
            · simp [Function.update_of_ne hti]
          · have hle : ¬ p - 1 ≤ (δ i).1 := by have := (δ i).2; omega
            have hall : ¬ ∀ j ∈ i :: tl, (δ j).1 = p - 1 :=
              fun h => hi (h i List.mem_cons_self)
            rw [if_neg hle, map_zero, smul_zero, if_neg hall]
        · have hall : ¬ ∀ j ∈ i :: tl, (δ j).1 = p - 1 :=
            fun h => htl (fun j hj => h j (List.mem_cons_of_mem i hj))
          rw [if_neg htl, map_zero, if_neg hall]
    have hD_list : ∀ (l : List (Fin n)) (δ : Fin n → Fin p), l.Nodup →
        (∀ i ∈ l, (δ i).1 = p - 1) →
        truncRep n F p ((l.map (fun i =>
            (((p - 1)! : F)⁻¹ * ((α i).1 ! : F)) • (yGen n F i ^ (p - 1 - (α i).1)))).prod)
          (Pi.single δ (1 : F)) =
          Pi.single (fun i => if i ∈ l then α i else δ i) (1 : F) := by
      intro l
      induction l with
      | nil => intro δ _ _; simp
      | cons i tl ih =>
        intro δ hnd hδ
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.prod_cons, map_mul, map_smul, map_pow, truncRep_yGen,
          Module.End.mul_apply, LinearMap.smul_apply]
        rw [ih δ hnd.2 (fun j hj => hδ j (List.mem_cons_of_mem i hj)), Dmod_pow_single]
        have hδi : (δ i).1 = p - 1 := hδ i List.mem_cons_self
        have hle : p - 1 - (α i).1 ≤ (if i ∈ tl then α i else δ i).1 := by
          simp [hnd.1, hδi]
        rw [if_pos hle, smul_smul]
        have hdesc : ((if i ∈ tl then α i else δ i).1.descFactorial (p - 1 - (α i).1) : F) =
            ((p - 1)! : F) * ((α i).1 ! : F)⁻¹ := by
          simp only [hnd.1, ↓reduceIte, hδi]
          have hmul : (p - 1).descFactorial (p - 1 - (α i).1) * (α i).1 ! = (p - 1)! := by
            have hle' : p - 1 - (α i).1 ≤ p - 1 := Nat.sub_le _ _
            have hsub' : p - 1 - (p - 1 - (α i).1) = (α i).1 := by have := (α i).2; omega
            have hc := Nat.choose_mul_factorial_mul_factorial hle'
            rw [hsub'] at hc
            rw [Nat.descFactorial_eq_factorial_mul_choose]
            linarith
          have hcast : (((p - 1).descFactorial (p - 1 - (α i).1) : ℕ) : F) * ((α i).1 ! : F) =
              ((p - 1)! : F) := by
            rw [← Nat.cast_mul, hmul]
          have hαne : ((α i).1 ! : F) ≠ 0 := hfac_ne (α i).1 (α i).2
          exact (eq_mul_inv_iff_mul_eq₀ hαne).mpr hcast
        rw [hdesc]
        have hcoeff : (((p - 1)! : F)⁻¹ * ((α i).1 ! : F)) * (((p - 1)! : F) * ((α i).1 ! : F)⁻¹) = 1 := by
          have h1 := hfac_ne (p - 1) (by omega)
          have h2 := hfac_ne (α i).1 (α i).2
          field_simp [h1, h2]
        rw [hcoeff, one_smul]
        congr 1; ext t
        by_cases hti : t = i
        · subst hti; simp [hnd.1, hδi]; have := (α t).2; omega
        · simp [Function.update_of_ne hti, hti]
    have hX := hX_list (List.finRange n) γ (List.nodup_finRange n)
    rw [hX]
    by_cases hle : ∀ i ∈ List.finRange n, (γ i).1 ≤ (β i).1
    · rw [dif_pos hle, hP_list (List.finRange n) _ (List.nodup_finRange n)]
      by_cases hγβ : γ = β
      · subst hγβ
        have hall : ∀ i ∈ List.finRange n,
            ((if h : i ∈ List.finRange n then
              ⟨(γ i).1 + (p - 1 - (γ i).1), by have := hle i h; omega⟩ else γ i) : Fin p).1 = p - 1 := by
          intro i hi; simp [hi]; have := (γ i).2; omega
        rw [if_pos hall, if_pos rfl, hD_list (List.finRange n) _ (List.nodup_finRange n) hall]
        congr 1; ext i; simp [List.mem_finRange]
      · have hnot : ¬ ∀ i ∈ List.finRange n,
            ((if h : i ∈ List.finRange n then
              ⟨(γ i).1 + (p - 1 - (β i).1), by have := hle i h; omega⟩ else γ i) : Fin p).1 = p - 1 := by
          intro hall
          apply hγβ
          ext i
          have h1 := hall i (List.mem_finRange i)
          simp only [List.mem_finRange, ↓reduceDIte] at h1
          have h2 := hle i (List.mem_finRange i)
          have h3 := (β i).2
          omega
        rw [if_neg hnot, map_zero, if_neg hγβ]
    · have hγβ : γ ≠ β := by
        intro h; subst h; exact hle (fun i _ => le_rfl)
      rw [dif_neg hle, map_zero, map_zero, if_neg hγβ]
  intro L
  choose unit hunit using htop_mem
  refine ⟨∑ α : Fin n → Fin p, ∑ β : Fin n → Fin p,
      (L (Pi.single β (1 : F)) α) • unit α β, ?_⟩
  apply LinearMap.ext; intro f; ext α
  have hf : f = ∑ γ : Fin n → Fin p, f γ • Pi.single γ (1 : F) := by
    ext δ; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hf]
  conv_rhs => rw [hf]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro γ _
  rw [Finset.mul_sum]
  have hinner : ∀ α' : Fin n → Fin p,
      f γ * ∑ β : Fin n → Fin p, L (Pi.single β 1) α' * truncRep n F p (unit α' β) (Pi.single γ 1) α =
        if α' = α then f γ * L (Pi.single γ 1) α else 0 := by
    intro α'
    have hβ : ∀ β : Fin n → Fin p,
        L (Pi.single β 1) α' * truncRep n F p (unit α' β) (Pi.single γ 1) α =
          if β = γ then L (Pi.single γ 1) α' * (if α = α' then 1 else 0) else 0 := by
      intro β
      rw [hunit α' β γ]
      by_cases hβγ : β = γ
      · subst hβγ; simp [Pi.single_apply, eq_comm]
      · have hγβ : γ ≠ β := Ne.symm hβγ
        simp [hβγ, hγβ]
    rw [Finset.sum_congr rfl (fun β _ => hβ β), Finset.sum_ite_eq' Finset.univ γ,
      if_pos (Finset.mem_univ γ)]
    by_cases hα : α' = α
    · subst hα; simp
    · simp [hα, Ne.symm hα]
  rw [Finset.sum_congr rfl (fun α' _ => hinner α'), Finset.sum_ite_eq' Finset.univ α,
    if_pos (Finset.mem_univ α)]

/-- The canonical `S_n`-action on `Vp n F p` given by `(permVp σ f) α = f (α ∘ σ)`. -/
def permVp (σ : Equiv.Perm (Fin n)) : Module.End F (Vp n F p) where
  toFun f α := f (α ∘ σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma permVp_mul (σ τ : Equiv.Perm (Fin n)) (f : Vp n F p) :
    permVp n F p (σ * τ) f = permVp n F p σ (permVp n F p τ f) := by
  ext α
  rfl

lemma permVp_one (f : Vp n F p) : permVp n F p 1 f = f := by
  ext α; rfl

lemma truncRep_permAction (σ : Equiv.Perm (Fin n)) (a : WeylAlgebra n F) :
    truncRep n F p (permAction n F σ a) =
      permVp n F p σ * truncRep n F p a * permVp n F p σ⁻¹ := by
  have hconj_mul : ∀ A B : Module.End F (Vp n F p),
      (permVp n F p σ * A * permVp n F p σ⁻¹) *
        (permVp n F p σ * B * permVp n F p σ⁻¹) =
      permVp n F p σ * (A * B) * permVp n F p σ⁻¹ := by
    intro A B
    apply LinearMap.ext; intro f; ext α
    change A (fun β => B (fun γ => f (γ ∘ ⇑σ⁻¹)) ((β ∘ ⇑σ⁻¹) ∘ ⇑σ)) (α ∘ ⇑σ) =
      A (B (fun γ => f (γ ∘ ⇑σ⁻¹))) (α ∘ ⇑σ)
    have hcomp : ∀ g : Vp n F p, (fun β => g ((β ∘ ⇑σ⁻¹) ∘ ⇑σ)) = g := fun g => by
      ext β; congr 1; ext i; simp
    rw [hcomp]
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective F (WeylRel n F) a
  refine FreeAlgebra.induction (R := F) (X := Fin n ⊕ Fin n)
    (motive := fun w =>
      truncRep n F p (permAction n F σ (RingQuot.mkAlgHom F (WeylRel n F) w)) =
        permVp n F p σ * truncRep n F p (RingQuot.mkAlgHom F (WeylRel n F) w) * permVp n F p σ⁻¹)
    ?_ ?_ ?_ ?_ w
  · intro r
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    apply LinearMap.ext; intro f; ext α
    change (r • f) α = (r • f) ((α ∘ ⇑σ) ∘ ⇑σ⁻¹)
    have hα : (α ∘ ⇑σ) ∘ ⇑σ⁻¹ = α := by ext i; simp
    rw [hα]
  · intro s
    cases s with
    | inl i =>
      change truncRep n F p (permAction n F σ (xGen n F i)) =
        permVp n F p σ * truncRep n F p (xGen n F i) * permVp n F p σ⁻¹
      rw [permAction_xGen, truncRep_xGen, truncRep_xGen]
      apply LinearMap.ext; intro f; ext α
      simp only [Module.End.mul_apply, Xmod, permVp, LinearMap.coe_mk, AddHom.coe_mk,
        Function.comp_apply]
      split_ifs with h0
      · rfl
      · congr 1; ext t
        by_cases ht : t = σ i
        · subst ht; simp
        · have hne : σ.symm t ≠ i := fun h => ht (by rw [← h, σ.apply_symm_apply])
          simp [Function.update_of_ne ht, Function.update_of_ne hne]
    | inr i =>
      change truncRep n F p (permAction n F σ (yGen n F i)) =
        permVp n F p σ * truncRep n F p (yGen n F i) * permVp n F p σ⁻¹
      rw [permAction_yGen, truncRep_yGen, truncRep_yGen]
      apply LinearMap.ext; intro f; ext α
      simp only [Module.End.mul_apply, Dmod, permVp, LinearMap.coe_mk, AddHom.coe_mk,
        Function.comp_apply]
      split_ifs with hlt
      · congr 2; ext t
        by_cases ht : t = σ i
        · subst ht; simp
        · have hne : σ.symm t ≠ i := fun h => ht (by rw [← h, σ.apply_symm_apply])
          simp [Function.update_of_ne ht, Function.update_of_ne hne]
      · rfl
  · intro w₁ w₂ ih₁ ih₂
    rw [map_mul, map_mul, map_mul, ih₁, ih₂, hconj_mul, map_mul]
  · intro w₁ w₂ ih₁ ih₂
    rw [map_add, map_add, map_add, ih₁, ih₂, map_add, mul_add, add_mul]

lemma truncRep_invariant_comm (a : weylInvariants n F) (σ : Equiv.Perm (Fin n)) :
    truncRep n F p a.1 * permVp n F p σ = permVp n F p σ * truncRep n F p a.1 := by
  have ha := congrArg (truncRep n F p) (a.2 σ)
  rw [truncRep_permAction] at ha
  have hmul := congrArg (fun L => L * permVp n F p σ) ha
  have h1 : (permVp n F p σ * truncRep n F p a.1 * permVp n F p σ⁻¹) * permVp n F p σ =
      permVp n F p σ * truncRep n F p a.1 := by
    apply LinearMap.ext; intro f; ext α
    change truncRep n F p a.1 (fun β => f ((β ∘ ⇑σ⁻¹) ∘ ⇑σ)) (α ∘ ⇑σ) =
      truncRep n F p a.1 f (α ∘ ⇑σ)
    have hcomp : (fun β => f ((β ∘ ⇑σ⁻¹) ∘ ⇑σ)) = f := by
      ext β; congr 1; ext i; simp
    rw [hcomp]
  rw [h1] at hmul
  exact hmul.symm

end TruncatedPolyRep

/-! ### Section 6: Alternating subspace `Vp^{sgn}` and final contradiction -/

section AlternatingSubspace

variable (n : ℕ) (F : Type*) [Field F] (p : ℕ) [CharP F p]

/-- The alternating subspace `Vp^{sgn}` of `Vp n F p`. -/
def VpSgn : Submodule F (Vp n F p) where
  carrier := {f | ∀ σ : Equiv.Perm (Fin n), permVp n F p σ f = (Equiv.Perm.sign σ : F) • f}
  add_mem' hf hg σ := by simp [map_add, hf σ, hg σ, smul_add]
  zero_mem' σ := by simp only [map_zero, smul_zero]
  smul_mem' c f hf σ := by rw [map_smul, hf σ, smul_comm]

/-- The alternating projection `altProj : Vp n F p →ₗ[F] VpSgn n F p` (for `p > n`). -/
noncomputable def altProj (hp : Nat.Prime p) (hnp : n < p) :
    Vp n F p →ₗ[F] VpSgn n F p where
  toFun f :=
    ⟨((n ! : F)⁻¹) • ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : F) • permVp n F p σ f, by
      intro τ
      rw [map_smul, map_sum]
      have hterm : ∀ σ : Equiv.Perm (Fin n),
          permVp n F p τ ((Equiv.Perm.sign σ : F) • permVp n F p σ f) =
            (Equiv.Perm.sign τ : F) • ((Equiv.Perm.sign (τ * σ) : F) • permVp n F p (τ * σ) f) := by
        intro σ
        rw [map_smul, ← permVp_mul, map_mul, Units.val_mul, Int.cast_mul, smul_smul]
        have hsq : (Equiv.Perm.sign τ : F) * (Equiv.Perm.sign τ : F) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
        rw [show (Equiv.Perm.sign τ : F) * ((Equiv.Perm.sign τ : F) * (Equiv.Perm.sign σ : F)) =
            ((Equiv.Perm.sign τ : F) * (Equiv.Perm.sign τ : F)) * (Equiv.Perm.sign σ : F) by ring,
          hsq, one_mul]
      rw [Finset.sum_congr rfl (fun σ _ => hterm σ), ← Finset.smul_sum, smul_comm]
      congr 2
      exact Equiv.sum_comp (Equiv.mulLeft τ)
        (fun σ => (Equiv.Perm.sign σ : F) • permVp n F p σ f)⟩
  map_add' f g := by
    apply Subtype.ext
    simp only [Submodule.coe_add, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    apply Subtype.ext
    change ((n ! : F)⁻¹) • ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : F) • permVp n F p σ (c • f) =
      c • (((n ! : F)⁻¹) • ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : F) • permVp n F p σ f)
    have hterm : ∀ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : F) • permVp n F p σ (c • f) =
          c • ((Equiv.Perm.sign σ : F) • permVp n F p σ f) := fun σ => by
      rw [map_smul, smul_comm]
    rw [Finset.sum_congr rfl (fun σ _ => hterm σ), ← Finset.smul_sum, smul_comm]

lemma altProj_of_mem (hp : Nat.Prime p) (hnp : n < p) (f : VpSgn n F p) :
    altProj n F p hp hnp f.1 = f := by
  apply Subtype.ext
  change ((n ! : F)⁻¹) • ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : F) • permVp n F p σ f.1 = f.1
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : F) • permVp n F p σ f.1 = f.1 := by
    intro σ
    rw [f.2 σ, smul_smul]
    have hsq : (Equiv.Perm.sign σ : F) * (Equiv.Perm.sign σ : F) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsq, one_smul]
  rw [Finset.sum_congr rfl (fun σ _ => hterm σ), Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul F, smul_smul]
  have hne : (n ! : F) ≠ 0 := by
    rw [ne_eq, CharP.cast_eq_zero_iff F p]
    exact prime_not_dvd_factorial hp (by omega)
  rw [inv_mul_cancel₀ hne, one_smul]

lemma finrank_VpSgn_pos (hp : Nat.Prime p) (hnp : n < p) :
    0 < Module.finrank F (VpSgn n F p) := by
  let α₀ : Fin n → Fin p := fun i => ⟨i.1, lt_trans i.2 hnp⟩
  let v₀ : VpSgn n F p := altProj n F p hp hnp (Pi.single α₀ 1)
  have hv₀ : v₀ ≠ 0 := by
    intro h0
    have heval : v₀.1 α₀ = 0 := by rw [h0]; rfl
    change (((n ! : F)⁻¹) • ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : F) • permVp n F p σ (Pi.single α₀ (1 : F))) α₀ = 0 at heval
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, permVp, LinearMap.coe_mk,
      AddHom.coe_mk, Pi.single_apply] at heval
    have hterm : ∀ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : F) * (if α₀ ∘ σ = α₀ then (1 : F) else 0) =
          if σ = 1 then 1 else 0 := by
      intro σ
      have hiff : α₀ ∘ σ = α₀ ↔ σ = 1 := by
        constructor
        · intro h
          ext i
          have hi := congrArg (fun x : Fin n → Fin p => (x i).1) h
          simpa [α₀] using hi
        · intro h; subst h; rfl
      by_cases hσ : σ = 1
      · subst hσ; simp
      · rw [if_neg (mt hiff.mp hσ), if_neg hσ, mul_zero]
    rw [Finset.sum_congr rfl (fun σ _ => hterm σ), Finset.sum_ite_eq' Finset.univ 1,
      if_pos (Finset.mem_univ 1), mul_one] at heval
    have hne : (n ! : F) ≠ 0 := by
      rw [ne_eq, CharP.cast_eq_zero_iff F p]
      exact prime_not_dvd_factorial hp (by omega)
    exact inv_ne_zero hne heval
  haveI : Nontrivial (VpSgn n F p) := ⟨⟨v₀, 0, hv₀⟩⟩
  exact Module.finrank_pos

lemma finrank_VpSgn_le_choose (hn : 2 ≤ n) (hp : Nat.Prime p) (hnp : n < p) :
    Module.finrank F (VpSgn n F p) ≤ p.choose n := by
  let StrictSub := {α : Fin n → Fin p // StrictMono α}
  let res : VpSgn n F p →ₗ[F] (StrictSub → F) :=
    { toFun := fun f α => f.1 α.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h2ne : (2 : F) ≠ 0 := by
    rw [show (2 : F) = ((2 : ℕ) : F) by norm_num, ne_eq, CharP.cast_eq_zero_iff F p]
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hinj : Function.Injective res := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    apply Subtype.ext
    ext β
    by_cases hβ : Function.Injective β
    · let s : Finset (Fin p) := Finset.univ.image β
      have hs : s.card = n := by
        rw [Finset.card_image_of_injective _ hβ, Finset.card_fin]
      let α : Fin n ↪o Fin p := s.orderEmbOfFin hs
      have hsurj : ∀ i : Fin n, ∃ j : Fin n, α j = β i := by
        intro i
        have hmem : β i ∈ s := Finset.mem_image_of_mem β (Finset.mem_univ i)
        have hrange := Finset.range_orderEmbOfFin s hs
        have hmem' : β i ∈ Set.range α := by
          rw [hrange]; exact hmem
        exact hmem'
      choose σ_fun hσ_fun using hsurj
      have hσ_inj : Function.Injective σ_fun := by
        intro i j hij
        have : β i = β j := by rw [← hσ_fun i, ← hσ_fun j, hij]
        exact hβ this
      let σ : Equiv.Perm (Fin n) := Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.mp hσ_inj)
      have hcomp : β = α ∘ σ := by
        ext i; exact congrArg Fin.val (hσ_fun i).symm
      have hα0 : f.1 α = 0 := congrFun hf ⟨α, α.strictMono⟩
      have hact := congrFun (f.2 σ) α
      simp only [permVp, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, hα0,
        mul_zero] at hact
      rw [hcomp]
      exact hact
    · rw [Function.Injective] at hβ
      push_neg at hβ
      obtain ⟨i, j, hij_eq, hij_ne⟩ := hβ
      let τ : Equiv.Perm (Fin n) := Equiv.swap i j
      have hcomp : β ∘ τ = β := by
        ext t
        by_cases hti : t = i
        · subst hti; simp [τ, hij_eq]
        · by_cases htj : t = j
          · subst htj; simp [τ, hij_eq]
          · simp [τ, Equiv.swap_apply_of_ne_of_ne hti htj]
      have hact := congrFun (f.2 τ) β
      simp only [permVp, LinearMap.coe_mk, AddHom.coe_mk, hcomp, Equiv.Perm.sign_swap hij_ne,
        Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, Pi.smul_apply, neg_smul,
        one_smul] at hact
      have h2f : (2 : F) * f.1 β = 0 := by
        have hact' : f.1 β = -f.1 β := by
          simpa [τ, Equiv.Perm.sign_swap hij_ne] using hact
        linear_combination hact'
      exact (mul_eq_zero.mp h2f).resolve_left h2ne
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi] at hle
  have hcard : Fintype.card StrictSub = p.choose n := by
    let e : StrictSub ≃ {s : Finset (Fin p) // s.card = n} :=
      { toFun := fun α => ⟨Finset.univ.image α.1, by
          rw [Finset.card_image_of_injective _ α.2.injective, Finset.card_fin]⟩
        invFun := fun s => ⟨s.1.orderEmbOfFin s.2, (s.1.orderEmbOfFin s.2).strictMono⟩
        left_inv := fun α => by
          apply Subtype.ext
          have hrange : Set.range (α.1) = (Finset.univ.image α.1 : Set (Fin p)) := by
            ext x; simp
          exact (Finset.orderEmbOfFin_unique
            (by rw [Finset.card_image_of_injective _ α.2.injective, Finset.card_fin])
            (fun x => Finset.mem_image_of_mem α.1 (Finset.mem_univ x))
            α.2).symm
        right_inv := fun s => by
          apply Subtype.ext
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          have hr := Finset.range_orderEmbOfFin s.1 s.2
          exact Set.ext_iff.mp hr x }
    rw [Fintype.card_congr e]
    have hpow : Fintype.card {s : Finset (Fin p) // s.card = n} =
        ((Finset.univ : Finset (Fin p)).powersetCard n).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ⟨fun s => ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩,
        fun s => ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [hpow, Finset.card_powersetCard, Finset.card_fin]
  rwa [hcard] at hle

end AlternatingSubspace

private lemma descFactorial_lt_pow_of_two_le {n p : ℕ} (hn : 2 ≤ n) (hp : n < p) :
    p.descFactorial n < p ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm
      rw [Nat.descFactorial_succ, Nat.descFactorial_one, pow_succ]
      rw [pow_one]
      have h1 : p - 1 < p := by omega
      exact Nat.mul_lt_mul_of_pos_right h1 (by omega)
    · have hm2 : 2 ≤ m := by omega
      rw [Nat.descFactorial_succ, pow_succ']
      have hlt := ih hm2 (by omega)
      have hle : p - m ≤ p := Nat.sub_le p m
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) (Nat.mul_lt_mul_of_pos_left hlt (by omega))

/-- Main theorem proof for `mo-459677`. -/
theorem main_proof :
    ∀ (k : Type) [Field k] [CharZero k] (n : ℕ), 2 ≤ n →
      ¬ ∃ (r : ℕ),
        Nonempty (WeylAlgebra n k ≃ₗ[weylInvariants n k] (Fin r → weylInvariants n k)) := by
  intro k _ _ n hn ⟨r, ⟨e⟩⟩
  have hr_le : r ≤ n ! := rank_le_factorial (by omega) e
  let b : Fin r → WeylAlgebra n k := fun j => e.symm (Pi.single j 1)
  let c : Fin r → weylInvariants n k := fun j => e 1 j
  let u : Fin n → Fin r → Fin r → weylInvariants n k := fun i a j => e (b a * xGen n k i) j
  let v : Fin n → Fin r → Fin r → weylInvariants n k := fun i a j => e (b a * yGen n k i) j
  have h1_rel : (1 : WeylAlgebra n k) = ∑ j : Fin r, (c j).1 * b j := by
    have h := congrArg e.symm (show e 1 = ∑ j : Fin r, c j • Pi.single j (1 : weylInvariants n k) by
      ext j; simp [c, Finset.sum_apply, Pi.single_apply])
    rw [LinearEquiv.symm_apply_apply, map_sum] at h
    have h' : ∀ j : Fin r, e.symm (c j • Pi.single j (1 : weylInvariants n k)) = (c j).1 * b j := by
      intro j; rw [map_smul]; rfl
    rwa [Finset.sum_congr rfl (fun j _ => h' j)] at h
  have hx_rel : ∀ (i : Fin n) (a : Fin r), b a * xGen n k i = ∑ j : Fin r, (u i a j).1 * b j := by
    intro i a
    have h := congrArg e.symm (show e (b a * xGen n k i) =
        ∑ j : Fin r, u i a j • Pi.single j (1 : weylInvariants n k) by
      ext j; simp [u, Finset.sum_apply, Pi.single_apply])
    rw [LinearEquiv.symm_apply_apply, map_sum] at h
    have h' : ∀ j : Fin r, e.symm (u i a j • Pi.single j (1 : weylInvariants n k)) = (u i a j).1 * b j := by
      intro j; rw [map_smul]; rfl
    rwa [Finset.sum_congr rfl (fun j _ => h' j)] at h
  have hy_rel : ∀ (i : Fin n) (a : Fin r), b a * yGen n k i = ∑ j : Fin r, (v i a j).1 * b j := by
    intro i a
    have h := congrArg e.symm (show e (b a * yGen n k i) =
        ∑ j : Fin r, v i a j • Pi.single j (1 : weylInvariants n k) by
      ext j; simp [v, Finset.sum_apply, Pi.single_apply])
    rw [LinearEquiv.symm_apply_apply, map_sum] at h
    have h' : ∀ j : Fin r, e.symm (v i a j • Pi.single j (1 : weylInvariants n k)) = (v i a j).1 * b j := by
      intro j; rw [map_smul]; rfl
    rwa [Finset.sum_congr rfl (fun j _ => h' j)] at h
  classical
  let coeffsOf (x : WeylAlgebra n k) : Finset k :=
    ((weylBasis n k).repr x).support.image (fun p => (weylBasis n k).repr x p)
  let S : Finset k :=
    insert ((n ! : k)⁻¹)
      ((Finset.univ.biUnion (fun j => coeffsOf (b j))) ∪
       (Finset.univ.biUnion (fun j => coeffsOf (c j).1)) ∪
       (Finset.univ.biUnion (fun i => Finset.univ.biUnion (fun a => Finset.univ.biUnion (fun j =>
         coeffsOf (u i a j).1 ∪ coeffsOf (v i a j).1)))))
  have hinv_S : ((n ! : k)⁻¹) ∈ S := Finset.mem_insert_self _ _
  obtain ⟨F, hF_field, p, hcharP, hp_prime, hnp, ⟨φ⟩⟩ := exists_char_gt_field hn S hinv_S
  let R := Algebra.adjoin ℤ (S : Set k)
  let liftToR (x : WeylAlgebra n k) (hx : ∀ q, (weylBasis n k).repr x q ∈ R) : WeylAlgebra n R :=
    ∑ q ∈ ((weylBasis n k).repr x).support, (⟨(weylBasis n k).repr x q, hx q⟩ : R) • weylMon n R q.1 q.2
  have hlift_map : ∀ (x : WeylAlgebra n k) (hx : ∀ q, (weylBasis n k).repr x q ∈ R),
      weylMap (R.val.toRingHom) (liftToR x hx) = x := by
    intro x hx
    simp only [liftToR, map_sum]
    have hterm : ∀ q ∈ ((weylBasis n k).repr x).support,
        weylMap R.val.toRingHom ((⟨(weylBasis n k).repr x q, hx q⟩ : R) • weylMon n R q.1 q.2) =
          (weylBasis n k).repr x q • weylBasis n k q := by
      intro q _
      rw [weylMap_smul, weylMap_weylMon, weylBasis_apply]
      rfl
    rw [Finset.sum_congr rfl hterm]
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (weylBasis n k).linearCombination_repr x
  have hmem_R : ∀ (x : WeylAlgebra n k), coeffsOf x ⊆ S → ∀ q, (weylBasis n k).repr x q ∈ R := by
    intro x hsub q
    by_cases hq : q ∈ ((weylBasis n k).repr x).support
    · exact Algebra.subset_adjoin (hsub (Finset.mem_image_of_mem _ hq))
    · rw [Finsupp.notMem_support_iff.mp hq]; exact zero_mem R
  have hb_R : ∀ j q, (weylBasis n k).repr (b j) q ∈ R := fun j =>
    hmem_R (b j) (fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩))))
  have hc_R : ∀ j q, (weylBasis n k).repr (c j).1 q ∈ R := fun j =>
    hmem_R (c j).1 (fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩))))
  have hu_R : ∀ i a j q, (weylBasis n k).repr (u i a j).1 q ∈ R := fun i a j =>
    hmem_R (u i a j).1 (fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a,
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_left _ hx⟩⟩⟩)))
  have hv_R : ∀ i a j q, (weylBasis n k).repr (v i a j).1 q ∈ R := fun i a j =>
    hmem_R (v i a j).1 (fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a,
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_right _ hx⟩⟩⟩)))
  let bR : Fin r → WeylAlgebra n R := fun j => liftToR (b j) (hb_R j)
  let cR : Fin r → WeylAlgebra n R := fun j => liftToR (c j).1 (hc_R j)
  let uR : Fin n → Fin r → Fin r → WeylAlgebra n R := fun i a j => liftToR (u i a j).1 (hu_R i a j)
  let vR : Fin n → Fin r → Fin r → WeylAlgebra n R := fun i a j => liftToR (v i a j).1 (hv_R i a j)
  have hinj_R : Function.Injective (weylMap (n := n) R.val.toRingHom) :=
    weylMap_injective_of_injective R.val.toRingHom Subtype.val_injective
  have hinv_lift : ∀ (x : weylInvariants n k) (hx : ∀ q, (weylBasis n k).repr x.1 q ∈ R),
      liftToR x.1 hx ∈ weylInvariants n R := by
    intro x hx σ
    apply hinj_R
    rw [weylMap_permAction, hlift_map, x.2 σ]
  have h1_R : (1 : WeylAlgebra n R) = ∑ j : Fin r, cR j * bR j := by
    apply hinj_R
    simp only [map_one, map_sum, map_mul, cR, bR, hlift_map]
    exact h1_rel
  have hx_R : ∀ i a, bR a * xGen n R i = ∑ j : Fin r, uR i a j * bR j := by
    intro i a
    apply hinj_R
    simp only [map_mul, map_sum, weylMap_xGen, bR, uR, hlift_map]
    exact hx_rel i a
  have hy_R : ∀ i a, bR a * yGen n R i = ∑ j : Fin r, vR i a j * bR j := by
    intro i a
    apply hinj_R
    simp only [map_mul, map_sum, weylMap_yGen, bR, vR, hlift_map]
    exact hy_rel i a
  let bF : Fin r → WeylAlgebra n F := fun j => weylMap φ (bR j)
  let cF : Fin r → weylInvariants n F := fun j =>
    ⟨weylMap φ (cR j), fun σ => by
      rw [← weylMap_permAction, hinv_lift (c j) (hc_R j) σ]⟩
  let uF : Fin n → Fin r → Fin r → weylInvariants n F := fun i a j =>
    ⟨weylMap φ (uR i a j), fun σ => by
      rw [← weylMap_permAction, hinv_lift (u i a j) (hu_R i a j) σ]⟩
  let vF : Fin n → Fin r → Fin r → weylInvariants n F := fun i a j =>
    ⟨weylMap φ (vR i a j), fun σ => by
      rw [← weylMap_permAction, hinv_lift (v i a j) (hv_R i a j) σ]⟩
  have h1_F : (1 : WeylAlgebra n F) = ∑ j : Fin r, (cF j).1 * bF j := by
    have h := congrArg (weylMap φ) h1_R
    simpa [map_one, map_sum, map_mul, cF, bF] using h
  have hx_F : ∀ i a, bF a * xGen n F i = ∑ j : Fin r, (uF i a j).1 * bF j := by
    intro i a
    have h := congrArg (weylMap φ) (hx_R i a)
    rw [map_mul, weylMap_xGen φ i] at h
    conv_rhs at h => rw [map_sum]
    simpa [map_mul, bF, uF] using h
  have hy_F : ∀ i a, bF a * yGen n F i = ∑ j : Fin r, (vF i a j).1 * bF j := by
    intro i a
    have h := congrArg (weylMap φ) (hy_R i a)
    rw [map_mul, weylMap_yGen φ i] at h
    conv_rhs at h => rw [map_sum]
    simpa [map_mul, bF, vF] using h
  -- Surjectivity of `(a_1, ..., a_r) ↦ ∑ a_j * bF j` onto `WeylAlgebra n F`
  have hspan_F : ∀ w : WeylAlgebra n F,
      ∃ g : Fin r → weylInvariants n F, w = ∑ j : Fin r, (g j).1 * bF j := by
    let M : Submodule (weylInvariants n F) (WeylAlgebra n F) :=
      Submodule.span (weylInvariants n F) (Set.range bF)
    have hmul_M : ∀ w : WeylAlgebra n F, ∀ z ∈ M, z * w ∈ M := by
      intro w
      obtain ⟨t, rfl⟩ := RingQuot.mkAlgHom_surjective F (WeylRel n F) w
      refine FreeAlgebra.induction (R := F) (X := Fin n ⊕ Fin n) (motive := fun t => ∀ z ∈ M, z * RingQuot.mkAlgHom F (WeylRel n F) t ∈ M)
        ?_ ?_ ?_ ?_ t
      · intro s z hz
        rw [AlgHom.commutes, ← Algebra.commutes, ← Algebra.smul_def]
        have hs : algebraMap F (WeylAlgebra n F) s ∈ weylInvariants n F :=
          (weylInvariants n F).algebraMap_mem s
        have : s • z = (⟨algebraMap F (WeylAlgebra n F) s, hs⟩ : weylInvariants n F) • z := by
          change s • z = algebraMap F (WeylAlgebra n F) s * z
          rw [Algebra.smul_def]
        rw [this]
        exact Submodule.smul_mem M _ hz
      · intro s z hz
        refine Submodule.span_induction (p := fun z _ =>
            z * RingQuot.mkAlgHom F (WeylRel n F) (FreeAlgebra.ι F s) ∈ M) ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨a, rfl⟩
          cases s with
          | inl i =>
            change bF a * xGen n F i ∈ M
            rw [hx_F i a]
            apply Submodule.sum_mem
            intro j _
            exact Submodule.smul_mem M (uF i a j) (Submodule.subset_span ⟨j, rfl⟩)
          | inr i =>
            change bF a * yGen n F i ∈ M
            rw [hy_F i a]
            apply Submodule.sum_mem
            intro j _
            exact Submodule.smul_mem M (vF i a j) (Submodule.subset_span ⟨j, rfl⟩)
        · simp
        · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem M hx hy
        · intro s₀ x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem M s₀ hx
      · intro t₁ t₂ ih₁ ih₂ z hz
        rw [map_mul, ← mul_assoc]
        exact ih₂ _ (ih₁ z hz)
      · intro t₁ t₂ ih₁ ih₂ z hz
        rw [map_add, mul_add]
        exact Submodule.add_mem M (ih₁ z hz) (ih₂ z hz)
    have h1_M : (1 : WeylAlgebra n F) ∈ M := by
      rw [h1_F]
      apply Submodule.sum_mem
      intro j _
      exact Submodule.smul_mem M (cF j) (Submodule.subset_span ⟨j, rfl⟩)
    intro w
    have hw_M : w ∈ M := by simpa using hmul_M w 1 h1_M
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hw_M
    obtain ⟨g, hg⟩ := hw_M
    refine ⟨fun j => g j, ?_⟩
    rw [← hg, Finsupp.sum_fintype g (fun i a => a • bF i) (fun _ => zero_smul _ _)]
    rfl
  -- Surjection `(Fin r → End_F(VpSgn)) →ₗ[F] (Vp →ₗ[F] VpSgn)`
  let π := altProj n F p hp_prime hnp
  let Ψ : (Fin r → Module.End F (VpSgn n F p)) →ₗ[F] (Vp n F p →ₗ[F] VpSgn n F p) :=
    { toFun := fun T => ∑ j : Fin r, (T j).comp (π.comp (truncRep n F p (bF j)))
      map_add' := fun T₁ T₂ => by
        simp [LinearMap.add_comp, Finset.sum_add_distrib]
      map_smul' := fun s T => by
        simp [LinearMap.smul_comp, Finset.smul_sum] }
  have hΨ_surj : Function.Surjective Ψ := by
    intro L
    let L' : Module.End F (Vp n F p) := (VpSgn n F p).subtype.comp L
    obtain ⟨w, hw⟩ := truncRep_surjective n F p hp_prime L'
    obtain ⟨g, rfl⟩ := hspan_F w
    let T : Fin r → Module.End F (VpSgn n F p) := fun j =>
      { toFun := fun v => ⟨truncRep n F p (g j).1 v.1, by
          intro σ
          have hcomm := congrArg (fun M => M v.1) (truncRep_invariant_comm n F p (g j) σ)
          simp only [Module.End.mul_apply] at hcomm
          rw [← hcomm, v.2 σ, map_smul]⟩
        map_add' := fun _ _ => by apply Subtype.ext; simp
        map_smul' := fun _ _ => by apply Subtype.ext; simp }
    refine ⟨T, ?_⟩
    apply LinearMap.ext; intro v
    have hL : L v = π (L' v) := (altProj_of_mem n F p hp_prime hnp (L v)).symm
    rw [hL, ← hw, map_sum, LinearMap.sum_apply, map_sum]
    simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.comp_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, Module.End.mul_apply]
    apply Subtype.ext
    change truncRep n F p (g j).1 (π (truncRep n F p (bF j) v)).1 =
      (π (truncRep n F p (g j).1 (truncRep n F p (bF j) v))).1
    simp only [π, altProj, LinearMap.coe_mk, AddHom.coe_mk, map_smul, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    congr 1
    exact congrArg (fun M => M (truncRep n F p (bF j) v))
      (truncRep_invariant_comm n F p (g j) σ)
  -- Dimension count contradiction
  let m := Module.finrank F (VpSgn n F p)
  have hm_pos : 0 < m := finrank_VpSgn_pos n F p hp_prime hnp
  have hm_le : m ≤ p.choose n := finrank_VpSgn_le_choose n F p hn hp_prime hnp
  have hfin := LinearMap.finrank_le_finrank_of_surjective hΨ_surj
  have hVp_dim : Module.finrank F (Vp n F p) = p ^ n := by
    rw [Module.finrank_pi, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hEnd_dim : ∑ _j : Fin r, Module.finrank F (Module.End F (VpSgn n F p)) = r * (m * m) := by
    simp [Module.finrank_linearMap, m]
  rw [Module.finrank_linearMap, hVp_dim, Module.finrank_pi_fintype, hEnd_dim] at hfin
  have hpn_le : p ^ n ≤ r * m :=
    Nat.le_of_mul_le_mul_right (by simpa [Nat.mul_assoc] using hfin) hm_pos
  have hcontra : p ^ n ≤ p.descFactorial n := by
    calc p ^ n ≤ r * m := hpn_le
      _ ≤ n ! * p.choose n := Nat.mul_le_mul hr_le hm_le
      _ = p.descFactorial n := (Nat.descFactorial_eq_factorial_mul_choose p n).symm
  exact not_lt_of_ge hcontra (descFactorial_lt_pow_of_two_le hn hnp)

end OMA.P_mo_459677

theorem OMA.solution : type_of% @OMA.S_mo_459677.main := OMA.P_mo_459677.main_proof
