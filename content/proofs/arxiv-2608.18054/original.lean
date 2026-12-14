import OMAStatements.S_arxiv_2608_18054
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

/-!
A counterexample in dimension 30. Start with the simplex with vertices
e_i and -1. A finite counting argument picks a lattice between the
standard lattice and its 31-fold refinement, excluding all nontrivial
lattice points in both the simplex and its polar. In coordinates for
this lattice, reflexive inclusions can neither enlarge nor shrink the
simplex. Its unimodular orbit is different from that of the standard
dual simplex, which has strictly more lattice points.
-/

namespace ReflexiveCount
open scoped BigOperators
open Finset

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
/-- Row multiplication and transpose multiplication for a matrix of functions. -/
def dot {K : Type*} [Semiring K] {n : ℕ} (x y : Fin n → K) : K :=
  ∑ i, x i * y i

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
/-- The equations impose equality of the two unknown entries, since all other factors agree. -/
lemma component_eq {K : Type*} [Field K] {n : ℕ} (a : Fin n)
    (x y c : Fin n → K) (hc : c a ≠ 0)
    (h : dot x c = dot y c) (he : ∀ i, i ≠ a → x i = y i) :
    x a = y a := by
  classical
  have hdiff : ∑ i, (x i - y i) * c i = 0 := by
    simp only [sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr h
  have hs : (∑ i, (x i - y i) * c i) = (x a - y a) * c a := by
    apply sum_eq_single a
    · intro i _ hi
      rw [he i hi, sub_self, zero_mul]
    · simp
  rw [hs] at hdiff
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hc)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
noncomputable def badRows {K : Type*} [Semiring K] [Fintype K] {n r : ℕ}
    (x : Fin n → K) : Finset (Fin r → Fin n → K) := by
  classical
  exact univ.filter fun M => ∀ j, dot (M j) x = 0

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
noncomputable def badTranspose {K : Type*} [Semiring K] [Fintype K] {n r : ℕ}
    (u : Fin r → K) (y : Fin n → K) : Finset (Fin r → Fin n → K) := by
  classical
  exact univ.filter fun M => ∀ j, dot (fun i => M i j) u = y j

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
lemma mem_badRows {K : Type*} [Semiring K] [Fintype K] {n r : ℕ}
    (x : Fin n → K) (M : Fin r → Fin n → K)
    (h : ∀ j, dot (M j) x = 0) : M ∈ badRows x := by
  classical
  unfold badRows
  apply mem_filter.mpr
  exact ⟨mem_univ M, h⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
lemma mem_badTranspose {K : Type*} [Semiring K] [Fintype K] {n r : ℕ}
    (y : Fin n → K) (u : Fin r → K) (M : Fin r → Fin n → K)
    (h : ∀ j, dot (fun i => M i j) u = y j) : M ∈ badTranspose u y := by
  classical
  unfold badTranspose
  apply mem_filter.mpr
  exact ⟨mem_univ M, h⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
/-- Matrices vanishing on a fixed nonzero vector inject into matrices with one column removed. -/
lemma rows_bound {K : Type*} [Field K] [Fintype K] {n r : ℕ}
    (x : Fin (n+1) → K) (hx : x ≠ 0) :
    (badRows (r := r) x).card ≤ Fintype.card (Fin r → Fin n → K) := by
  classical
  unfold badRows
  obtain ⟨a, ha⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  let compress (M : Fin r → Fin (n+1) → K) : Fin r → Fin n → K :=
    fun j i => M j (a.succAbove i)
  apply card_le_card_of_injOn compress (t := univ)
  · intro M _
    exact mem_univ _
  · intro A hA B hB hAB
    have h₁ := (mem_filter.mp hA).2
    have h₂ := (mem_filter.mp hB).2
    have oth (j : Fin r) (i : Fin (n+1)) (hi : i ≠ a) : A j i = B j i := by
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
      exact congrFun (congrFun hAB j) k
    funext j i
    by_cases hi : i = a
    · subst i
      exact component_eq a (A j) (B j) x ha ((h₁ j).trans (h₂ j).symm) (oth j)
    · exact oth j i hi

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
/-- A fixed nonzero multiplier in a transpose equation determines one entire row. -/
lemma transpose_bound {K : Type*} [Field K] [Fintype K] {n r : ℕ}
    (u : Fin (r+1) → K) (hu : u ≠ 0) (y : Fin n → K) :
    (badTranspose u y).card ≤ Fintype.card (Fin r → Fin n → K) := by
  classical
  unfold badTranspose
  obtain ⟨a, ha⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  let compress (M : Fin (r+1) → Fin n → K) : Fin r → Fin n → K :=
    fun i j => M (a.succAbove i) j
  apply card_le_card_of_injOn compress (t := univ)
  · intro M _
    exact mem_univ _
  · intro A hA B hB hAB
    have h₁ := (mem_filter.mp hA).2
    have h₂ := (mem_filter.mp hB).2
    have oth (j : Fin n) (i : Fin (r+1)) (hi : i ≠ a) : A i j = B i j := by
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
      exact congrFun (congrFun hAB k) j
    funext i j
    by_cases hi : i = a
    · subst i
      exact component_eq a (fun i => A i j) (fun i => B i j) u ha
        ((h₁ j).trans (h₂ j).symm) (oth j)
    · exact oth j i hi

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
instance : Fact (Nat.Prime 31) := ⟨by decide⟩
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
abbrev K := ZMod 31
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
abbrev Vec := Fin 29 → K
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
abbrev Mat := Fin 14 → Vec
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
abbrev Multipliers := Fin 14 → K
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
/-- A matrix avoids both finite sets in its kernel and transposed range, respectively. -/
theorem matrix_avoid_general {F : Type*} [Field F] [Fintype F] {r n : ℕ}
    (D E : Finset (Fin (n+1) → F)) (hD : 0 ∉ D) (hE : 0 ∉ E)
    (hc : D.card * Fintype.card (Fin (r+1) → Fin n → F) +
      E.card * Fintype.card (Fin (r+1) → F) * Fintype.card (Fin r → Fin (n+1) → F)
      < Fintype.card (Fin (r+1) → Fin (n+1) → F)) :
    ∃ M : Fin (r+1) → Fin (n+1) → F,
      (∀ x ∈ D, ∃ j, dot (M j) x ≠ 0) ∧
      (∀ y ∈ E, ∀ u : Fin (r+1) → F, ∃ j, dot (fun i => M i j) u ≠ y j) := by
  classical
  let U : Finset (Fin (r+1) → F) := univ.erase 0
  let Bad1 (x : Fin (n+1) → F) : Finset (Fin (r+1) → Fin (n+1) → F) := badRows x
  let Bad2 (y : Fin (n+1) → F) (u : Fin (r+1) → F) : Finset (Fin (r+1) → Fin (n+1) → F) := badTranspose u y
  let S1 := D.biUnion Bad1
  let S2 := (E ×ˢ U).biUnion fun w => Bad2 w.1 w.2
  have h1 : S1.card ≤ D.card * Fintype.card (Fin (r+1) → Fin n → F) := by
    calc
      S1.card ≤ ∑ x ∈ D, (Bad1 x).card := card_biUnion_le
      _ ≤ ∑ x ∈ D, Fintype.card (Fin (r+1) → Fin n → F) := by
        apply sum_le_sum
        intro x hx
        have hx0 : x ≠ 0 := fun h => hD (h ▸ hx)
        exact rows_bound (r := r+1) x hx0
      _ = _ := by simp
  have h2 : S2.card ≤ E.card * Fintype.card (Fin (r+1) → F) *
      Fintype.card (Fin r → Fin (n+1) → F) := by
    calc
      S2.card ≤ ∑ w ∈ E ×ˢ U, (Bad2 w.1 w.2).card := card_biUnion_le
      _ ≤ ∑ w ∈ E ×ˢ U, Fintype.card (Fin r → Fin (n+1) → F) := by
        apply sum_le_sum
        intro w hw
        have hw0 : w.2 ≠ 0 := (mem_erase.mp (mem_product.mp hw).2).1
        exact transpose_bound w.2 hw0 w.1
      _ = (E.card * U.card) * Fintype.card (Fin r → Fin (n+1) → F) := by simp [card_product]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (card_le_univ U))
  have hs : (S1 ∪ S2).card < Fintype.card (Fin (r+1) → Fin (n+1) → F) :=
    (card_union_le _ _).trans_lt ((Nat.add_le_add h1 h2).trans_lt hc)
  obtain ⟨M, -, hM⟩ := exists_mem_notMem_of_card_lt_card (t := univ) hs
  refine ⟨M, ?_, ?_⟩
  · intro x hx
    by_contra! h
    have hB : M ∈ Bad1 x := mem_badRows x M h
    have hU : M ∈ S1 := by
      change M ∈ D.biUnion Bad1
      exact mem_biUnion.mpr ⟨x, hx, hB⟩
    exact hM (mem_union_left S2 hU)
  · intro y hy u
    by_contra! h
    by_cases hu0 : u = 0
    · subst u
      have h' : y = 0 := by
        funext j
        simpa [dot] using (h j).symm
      exact hE (h' ▸ hy)
    · have hB : M ∈ Bad2 y u := mem_badTranspose y u M h
      have hU : M ∈ S2 := by
        change M ∈ (E ×ˢ U).biUnion (fun w => Bad2 w.1 w.2)
        exact mem_biUnion.mpr ⟨(y,u), mem_product.mpr ⟨hy, mem_erase.mpr ⟨hu0, mem_univ _⟩⟩, hB⟩
      exact hM (mem_union_right S1 hU)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem matrix_avoid (D E : Finset Vec) (hD : 0 ∉ D) (hE : 0 ∉ E)
    (dCard : D.card ≤ 4^31) (eCard : E.card ≤ 4^31) :
    ∃ M : Mat,
      (∀ x ∈ D, ∃ j, dot (M j) x ≠ 0) ∧
      (∀ y ∈ E, ∀ u : Multipliers, ∃ j, dot (fun i => M i j) u ≠ y j) := by
  apply matrix_avoid_general (F := K) (r := 13) (n := 28) D E hD hE
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  apply (Nat.add_le_add (Nat.mul_le_mul_right _ dCard)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ eCard))).trans_lt
  decide

end ReflexiveCount

namespace ReflexiveGrid
open scoped BigOperators
open Finset ReflexiveCount

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
abbrev Index := Fin 31
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
abbrev Small := Fin 29
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
abbrev ZVec := Index → K

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
def incl (i : Small) : Index := i.castSucc.castSucc
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
def q29 : Index := (Fin.last 29).castSucc
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
def q30 : Index := Fin.last 30

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
def primal (z : ZVec) : Vec := fun i => z (incl i) - z q30
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
def dual (z : ZVec) : Vec := fun i => z (incl i) - z q29

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma sum_split {G : Type*} [AddCommMonoid G] (z : Index → G) :
    ∑ i, z i = (∑ i : Small, z (incl i)) + z q29 + z q30 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  rfl

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma extend_coords (a : ZVec) (b : K) (h : ∀ i : Small, a (incl i) = b)
    (h29 : a q29 = b) (h30 : a q30 = b) : ∀ i : Index, a i = b := by
  intro i
  refine Fin.lastCases h30 (fun j => ?_) i
  refine Fin.lastCases h29 (fun k => ?_) j
  exact h k

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma equal_residues_primal (z : ZVec) (h : ∑ i, z i = 0) (h0 : primal z = 0) :
    ∀ i, z i = z q30 := by
  have hcoord (i : Small) : z (incl i) = z q30 := by
    have h' := congrFun h0 i
    exact sub_eq_zero.mp h'
  have hs : (∑ i : Small, z (incl i)) = (29 : K) * z q30 := by
    simp [hcoord, nsmul_eq_mul]
  rw [sum_split, hs] at h
  have h31 : (31 : K) = 0 := by decide
  have h29 : z q29 = z q30 := by
    have eq : (29 : K) + 1 + 1 = 0 := by
      change (31 : K) = 0
      exact h31
    have e := congrArg (fun x : K => x * z q30) eq
    rw [zero_mul, add_mul, add_mul, one_mul] at e
    exact add_left_cancel (add_right_cancel (h.trans e.symm))
  exact extend_coords z _ hcoord h29 rfl

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma equal_residues_dual (z : ZVec) (h : ∑ i, z i = 0) (h0 : dual z = 0) :
    ∀ i, z i = z q29 := by
  have hcoord (i : Small) : z (incl i) = z q29 := by
    have h' := congrFun h0 i
    exact sub_eq_zero.mp h'
  have hs : (∑ i : Small, z (incl i)) = (29 : K) * z q29 := by
    simp [hcoord, nsmul_eq_mul]
  rw [sum_split, hs] at h
  have eq : (29 : K) + 1 + 1 = 0 := by decide
  have e := congrArg (fun x : K => x * z q29) eq
  rw [zero_mul, add_mul, add_mul, one_mul] at e
  exact extend_coords z _ hcoord rfl (add_left_cancel (h.trans e.symm))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
/-- Composition with total 31, before reduction modulo 31. -/
abbrev Composition := { a : Index → ℕ // ∑ i, a i = 31 }

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
noncomputable def bag (a : Index → ℕ) : Multiset Index := ∑ i, Multiset.replicate (a i) i

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma bag_card (a : Index → ℕ) : (bag a).card = ∑ i, a i := by
  classical
  unfold bag
  suffices h : ∀ s : Finset Index,
      (∑ i ∈ s, Multiset.replicate (a i) i).card = ∑ i ∈ s, a i from h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [sum_insert, hi, Multiset.card_add, ih]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma bag_count (a : Index → ℕ) (j : Index) : (bag a).count j = a j := by
  classical
  unfold bag
  suffices h : ∀ s : Finset Index,
      (∑ i ∈ s, Multiset.replicate (a i) i).count j =
        ∑ i ∈ s, if i = j then a i else 0 by simpa using h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp only [sum_insert hi, Multiset.count_add, Multiset.count_replicate, ih]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
noncomputable def nonzeroImage {A Y : Type*} [Fintype A] [Zero Y] (f : A → Y) :
    Finset Y := by
  classical
  exact (univ.image f).erase 0

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma mem_nonzeroImage {A Y : Type*} [Fintype A] [Zero Y] (f : A → Y) (a : A)
    (h : f a ≠ 0) : f a ∈ nonzeroImage f := by
  classical
  unfold nonzeroImage
  exact mem_erase.mpr ⟨h, mem_image.mpr ⟨a, mem_univ a, rfl⟩⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma card_nonzeroImage {A Y : Type*} [Fintype A] [Zero Y] (f : A → Y) :
    (nonzeroImage f).card ≤ Fintype.card A := by
  classical
  unfold nonzeroImage
  exact card_erase_le.trans (card_image_le.trans_eq card_univ)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
noncomputable def getVec (f : ZVec → Vec) (s : Sym Index 31) : Vec :=
  f (fun i => ((s.val.count i : ℕ) : K))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
noncomputable def bad (f : ZVec → Vec) : Finset Vec := nonzeroImage (getVec f)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma notMem_bad_zero (f : ZVec → Vec) : 0 ∉ bad f := by
  classical
  simp [bad, nonzeroImage]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma card_bad (f : ZVec → Vec) : (bad f).card ≤ 4^31 := by
  have hn : Fintype.card (Sym Index 31) ≤ 4^31 := by
    rw [Sym.card_sym_eq_choose]
    decide
  exact (card_nonzeroImage (getVec f)).trans hn

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
noncomputable def enc (a : Composition) : Sym Index 31 :=
  ⟨bag a.val, (bag_card _).trans a.prop⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma counts_enc (a : Composition) : (fun i => ((enc a).val.count i : K)) =
    (fun i => (a.val i : K)) := by
  funext i
  change ((bag a.val).count i : K) = (a.val i : K)
  rw [bag_count]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma mem_bad {f : ZVec → Vec} (a : Composition)
    (h : f (fun i => (a.val i : K)) ≠ 0) :
    f (fun i => (a.val i : K)) ∈ bad f := by
  classical
  have hh : getVec f (enc a) = f (fun i => (a.val i : K)) := congrArg f (counts_enc a)
  have hneq : getVec f (enc a) ≠ 0 := by rw [hh]; exact h
  have hp : getVec f (enc a) ∈ bad f := mem_nonzeroImage (getVec f) (enc a) hneq
  exact hh ▸ hp

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma composition_terminal (a : Composition) (c : K)
    (hc : ∀ i, (a.val i : K) = c) :
    (∀ i, a.val i = 1) ∨ ∃ j, ∀ i, a.val i = if i = j then 31 else 0 := by
  classical
  have hsum := a.prop
  have hb (i : Index) : a.val i ≤ 31 := by
    exact (single_le_sum (f := a.val) (fun j _ => Nat.zero_le (a.val j)) (mem_univ i)).trans_eq hsum
  have hv (i : Index) : a.val i % 31 = c.val := by
    rw [← ZMod.val_natCast, hc]
  by_cases h0 : c.val = 0
  · right
    have hw (i : Index) : a.val i = 0 ∨ a.val i = 31 := by
      have := hv i
      have := hb i
      omega
    obtain ⟨j, hj⟩ : ∃ j, a.val j = 31 := by
      by_contra! h
      have hvan (i : Index) : a.val i = 0 := (hw i).resolve_right (h i)
      simp [hvan] at hsum
    refine ⟨j, ?_⟩
    intro i
    by_cases hi : i = j
    · simpa [hi] using hj
    · have hp : a.val i + a.val j ≤ 31 := by
        calc
          _ = ∑ k ∈ ({i,j} : Finset Index), a.val k := (sum_pair hi).symm
          _ ≤ ∑ k : Index, a.val k := sum_le_sum_of_subset (subset_univ _)
          _ = 31 := hsum
      have := hw i
      have : a.val i = 0 := by omega
      simpa [hi] using this
  · left
    have ha (i : Index) : a.val i = c.val := by
      have := hv i
      have := hb i
      omega
    have hh : 31*c.val = 31 := by simpa [ha] using hsum
    exact fun i => (ha i).trans (by omega)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma primal_terminal (a : Composition) (h : primal (fun i => (a.val i : K)) = 0) :
    (∀ i, a.val i = 1) ∨ ∃ j, ∀ i, a.val i = if i = j then 31 else 0 := by
  have hsum : ∑ i, (a.val i : K) = 0 := by
    rw [← Nat.cast_sum, a.prop]
    decide
  exact composition_terminal a _ (equal_residues_primal _ hsum h)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma dual_terminal (a : Composition) (h : dual (fun i => (a.val i : K)) = 0) :
    (∀ i, a.val i = 1) ∨ ∃ j, ∀ i, a.val i = if i = j then 31 else 0 := by
  have hsum : ∑ i, (a.val i : K) = 0 := by
    rw [← Nat.cast_sum, a.prop]
    decide
  exact composition_terminal a _ (equal_residues_dual _ hsum h)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem choose_matrix :
    ∃ M : Mat,
      (∀ a : Composition, (∀ j, dot (M j) (primal (fun i => (a.val i : K))) = 0) →
        ((∀ i, a.val i = 1) ∨ ∃ k, ∀ i, a.val i = if i = k then 31 else 0)) ∧
      (∀ a : Composition, (∃ u : Multipliers, ∀ j,
        dot (fun i => M i j) u = dual (fun i => (a.val i : K)) j) →
        ((∀ i, a.val i = 1) ∨ ∃ k, ∀ i, a.val i = if i = k then 31 else 0)) := by
  obtain ⟨M, hD, hE⟩ := matrix_avoid (bad primal) (bad dual)
    (notMem_bad_zero _) (notMem_bad_zero _) (card_bad _) (card_bad _)
  refine ⟨M, ?_, ?_⟩
  · intro a ha
    apply primal_terminal
    by_contra h0
    have hm : primal (fun i => (a.val i : K)) ∈ bad primal := mem_bad (f := primal) a h0
    obtain ⟨i, hi⟩ := hD (primal (fun i => (a.val i : K))) hm
    exact hi (ha i)
  · rintro a ⟨u,hu⟩
    apply dual_terminal
    by_contra h0
    have hm : dual (fun i => (a.val i : K)) ∈ bad dual := mem_bad (f := dual) a h0
    obtain ⟨i,hi⟩ := hE (dual (fun i => (a.val i : K))) hm u
    exact hi (hu i)

end ReflexiveGrid

namespace ReflexiveTranspose
open scoped BigOperators
open ReflexiveCount
open Finset

def dotLinear {F : Type*} [Field F] {n : ℕ} (w : Fin n → F) : (Fin n → F) →ₗ[F] F where
  toFun x := dot x w
  map_add' := by
    intro x y
    simp [dot, add_mul, sum_add_distrib]
  map_smul' := by
    intro c x
    simp [dot, mul_assoc, mul_sum]

def matLinear {F : Type*} [Field F] {n r : ℕ} (M : Fin r → Fin n → F) :
    (Fin n → F) →ₗ[F] (Fin r → F) where
  toFun x i := dot x (M i)
  map_add' := by
    intro x y
    funext i
    exact (dotLinear (M i)).map_add x y
  map_smul' := by
    intro c x
    funext i
    exact (dotLinear (M i)).map_smul c x

lemma rep_dual {F : Type*} [Field F] {n : ℕ} (l : (Fin n → F) →ₗ[F] F) (x : Fin n → F) :
    l x = ∑ i, x i * l (Pi.single i 1) := by
  have hx : (∑ i, x i • Pi.single i (1 : F)) = x := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_lhs => rw [← hx]
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  exact l.map_smul (x i) (Pi.single i 1)

lemma transpose_of_vanish {F : Type*} [Field F] {n r : ℕ}
    (M : Fin r → Fin n → F) (y : Fin n → F)
    (hy : ∀ x : Fin n → F, (∀ i, dot (M i) x = 0) → dot x y = 0) :
    ∃ u : Fin r → F, ∀ j, dot (fun i => M i j) u = y j := by
  let f := matLinear M
  let l := dotLinear y
  have ha : l ∈ (LinearMap.ker f).dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator l).mpr
    intro x h
    apply hy
    intro i
    have hfx : f x = 0 := LinearMap.mem_ker.mp h
    have hi := congrFun hfx i
    unfold f matLinear at hi
    change (∑ j, x j * M i j) = 0 at hi
    simpa only [dot, mul_comm] using hi
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker f] at ha
  obtain ⟨g, hg⟩ := ha
  refine ⟨fun i => g (Pi.single i 1), ?_⟩
  intro j
  have hh : g (f (Pi.single j 1)) = l (Pi.single j 1) := by
    have hh := congrArg (fun h : (Fin n → F) →ₗ[F] F => h (Pi.single j 1)) hg
    exact hh
  have hu : f (Pi.single j 1) = fun i => M i j := by
    funext i
    change (∑ k, (Pi.single j (1 : F) : Fin n → F) k * M i k) = M i j
    simp [Pi.single_apply, ite_mul, eq_comm]
  have hv : l (Pi.single j 1) = y j := by
    change (∑ k, (Pi.single j (1 : F) : Fin n → F) k * y k) = y j
    simp [Pi.single_apply, ite_mul, eq_comm]
  rw [hu, hv, rep_dual] at hh
  exact hh

end ReflexiveTranspose

namespace ReflexiveLattice

open Module
open scoped BigOperators

def castVec (d : ℕ) : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℝ) where
  toFun z i := (z i : ℝ)
  map_add' x y := by ext i; simp
  map_smul' a z := by ext i; simp

@[simp] theorem castVec_apply (d) (z : Fin d → ℤ) (i : Fin d) :
    castVec d z i = (z i : ℝ) := rfl

theorem castVec_injective (d) : Function.Injective (castVec d) := by
  intro x y h
  ext i
  exact Int.cast_injective (congrFun h i)

def scaleInto {d : ℕ} (L : Submodule ℤ (Fin d → ℤ)) (p : ℤ)
    (hL : ∀ z : Fin d → ℤ, p • z ∈ L) : (Fin d → ℤ) →ₗ[ℤ] L where
  toFun z := ⟨p • z, hL z⟩
  map_add' x y := Subtype.ext (smul_add p x y)
  map_smul' a z := Subtype.ext (smul_comm p a z)

noncomputable def intBasis {d : ℕ} (L : Submodule ℤ (Fin d → ℤ)) (p : ℤ) (hp : p ≠ 0)
    (hL : ∀ z : Fin d → ℤ, p • z ∈ L) : Basis (Fin d) ℤ L := by
  let b := L.basisOfPid (Pi.basisFun ℤ (Fin d))
  letI : Module.Finite ℤ L := Module.Finite.of_basis b.2
  have h₀ : finrank ℤ (Fin d → ℤ) = d := by
    rw [finrank_eq_card_basis (Pi.basisFun ℤ (Fin d)), Fintype.card_fin]
  have h₁ : finrank ℤ L = b.1 := by rw [finrank_eq_card_basis b.2, Fintype.card_fin]
  have hx : Function.Injective (scaleInto L p hL) := by
    intro x y h
    have hxy := congrArg Subtype.val h
    change p • x = p • y at hxy
    ext i
    have hi := congrFun hxy i
    change p * x i = p * y i at hi
    exact mul_left_cancel₀ hp hi
  have hu := LinearMap.finrank_le_finrank_of_injective (f := L.subtype) Subtype.val_injective
  have hl := LinearMap.finrank_le_finrank_of_injective (f := scaleInto L p hL) hx
  rw [h₀, h₁] at hu hl
  exact b.2.reindex (finCongr (le_antisymm hu hl))

noncomputable def realFamily {d : ℕ} {L : Submodule ℤ (Fin d → ℤ)} (p : ℤ)
    (b : Basis (Fin d) ℤ L) (j : Fin d) : Fin d → ℝ :=
  ((p : ℝ)⁻¹) • castVec d (b j).val

theorem sum_realFamily {d : ℕ} {L : Submodule ℤ (Fin d → ℤ)} (p : ℤ)
    (b : Basis (Fin d) ℤ L) (z : L) :
    (∑ i, (b.equivFun z i : ℝ) • realFamily p b i) =
      ((p : ℝ)⁻¹) • castVec d z.val := by
  have hz' : (∑ i, (b.equivFun z i) • castVec d (b i).val) = castVec d z.val := by
    have hx := (castVec d).comp L.subtype |>.congr_arg (b.sum_equivFun z)
    simpa only [map_sum, map_smul, LinearMap.comp_apply, Submodule.coe_subtype] using hx
  ext j
  have hj := congrFun hz' j
  simp only [Finset.sum_apply, Pi.smul_apply, castVec_apply, zsmul_eq_mul] at hj ⊢
  simp only [realFamily, Pi.smul_apply, castVec_apply, smul_eq_mul]
  change (∑ i, (b.equivFun z i : ℝ) * (b i).val j) = (z.val j : ℝ) at hj
  rw [← hj, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i hi => by ring)

theorem realFamily_span {d : ℕ} {L : Submodule ℤ (Fin d → ℤ)} (p : ℤ) (hp : p ≠ 0)
    (hL : ∀ z : Fin d → ℤ, p • z ∈ L) (b : Basis (Fin d) ℤ L) :
    Submodule.span ℝ (Set.range (realFamily p b)) = ⊤ := by
  let a := Pi.basisFun ℝ (Fin d)
  apply le_antisymm le_top
  rw [← a.span_eq]
  refine (Submodule.span_le.mpr ?_)
  rintro - ⟨j, rfl⟩
  let z : L := scaleInto L p hL ((Pi.basisFun ℤ (Fin d)) j)
  have he : ((p : ℝ)⁻¹) • castVec d z.val = a j := by
    ext i
    by_cases hij : j = i
    · subst i
      simp [z, scaleInto, a, Pi.basisFun_apply, hp]
    · simp [z, scaleInto, a, Pi.basisFun_apply, Ne.symm hij]
  rw [← he, ← sum_realFamily p b z]
  exact Submodule.sum_mem _ (fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))

noncomputable def realBasis {d : ℕ} {L : Submodule ℤ (Fin d → ℤ)} (p : ℤ) (hp : p ≠ 0)
    (hL : ∀ z : Fin d → ℤ, p • z ∈ L) (b : Basis (Fin d) ℤ L) :
    Basis (Fin d) ℝ (Fin d → ℝ) :=
  basisOfTopLeSpanOfCardEqFinrank (realFamily p b) (realFamily_span p hp hL b).ge
    (by rw [finrank_eq_card_basis (Pi.basisFun ℝ (Fin d))])

@[simp] theorem realBasis_apply {d : ℕ} {L : Submodule ℤ (Fin d → ℤ)} (p : ℤ) (hp : p ≠ 0)
    (hL : ∀ z : Fin d → ℤ, p • z ∈ L) (b : Basis (Fin d) ℤ L) (i : Fin d) :
    realBasis p hp hL b i = realFamily p b i := by
  exact congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ _ _) i

noncomputable def toLattice {d : ℕ} (L : Submodule ℤ (Fin d → ℤ)) (p : ℤ) (hp : p ≠ 0)
    (hL : ∀ z : Fin d → ℤ, p • z ∈ L) : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
  (realBasis p hp hL (intBasis L p hp hL)).equivFun.symm

theorem toLattice_int {d : ℕ} (L : Submodule ℤ (Fin d → ℤ)) (p : ℤ) (hp : p ≠ 0)
    (hL : ∀ z : Fin d → ℤ, p • z ∈ L) (z : L) :
    toLattice L p hp hL (castVec d (intBasis L p hp hL |>.equivFun z)) =
      ((p : ℝ)⁻¹) • castVec d z.val := by
  rw [toLattice, Basis.equivFun_symm_apply]
  simp only [castVec_apply, realBasis_apply]
  exact sum_realFamily p _ z

theorem mem_toLattice {d : ℕ} (L : Submodule ℤ (Fin d → ℤ)) (p : ℤ) (hp : p ≠ 0)
    (hL : ∀ z : Fin d → ℤ, p • z ∈ L) (x : Fin d → ℝ) :
    (∃ z : Fin d → ℤ, toLattice L p hp hL (castVec d z) = x) ↔
    ∃ z : L, ((p : ℝ)⁻¹) • castVec d z.val = x := by
  constructor
  · rintro ⟨z, rfl⟩
    let q := (intBasis L p hp hL).equivFun.symm z
    refine ⟨q, ?_⟩
    rw [← toLattice_int L p hp hL, LinearEquiv.apply_symm_apply]
  · rintro ⟨z, rfl⟩
    exact ⟨_, toLattice_int L p hp hL z⟩

/-- Pull a pairing back from the primal lattice basis and use its standard dual coordinates. -/
noncomputable def dualLinear {d : ℕ}
    (e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))
    (B : LinearMap.BilinForm ℝ (Fin d → ℝ)) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
  LinearMap.pi (fun i => B (e (Pi.single i 1)))

theorem dualLinear_pair {d : ℕ}
    (e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) (B : LinearMap.BilinForm ℝ (Fin d → ℝ))
    (x y : Fin d → ℝ) : (∑ i, x i * dualLinear e B y i) = B (e x) y := by
  have hh := LinearMap.pi_apply_eq_sum_univ ((B.flip y).comp e.toLinearMap) x
  have hs (i : Fin d) : (fun j : Fin d => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
    ext j
    by_cases h : i = j
    · subst j; simp
    · simp [h, Ne.symm h, Pi.single_eq_of_ne]
  simpa [dualLinear, LinearMap.flip_apply, smul_eq_mul, hs] using hh.symm

noncomputable def dualEquiv {d : ℕ}
    (e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) (B : LinearMap.BilinForm ℝ (Fin d → ℝ))
    (hB : ∀ y : Fin d → ℝ, (∀ x, B x y = 0) → y = 0) :
    (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
  LinearEquiv.ofInjectiveEndo (dualLinear e B) <| by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro y hy
    change dualLinear e B y = 0 at hy
    apply hB
    intro x
    rw [← e.apply_symm_apply x, ← dualLinear_pair e B, hy]
    simp

theorem primal_dual_pair {d : ℕ}
    (e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) (B : LinearMap.BilinForm ℝ (Fin d → ℝ))
    (hB) (x y : Fin d → ℝ) : (∑ i, e.symm x i * dualEquiv e B hB y i) = B x y := by
  simpa [dualEquiv] using dualLinear_pair e B (e.symm x) y

def integerPt {d : ℕ} (x : Fin d → ℝ) : Prop :=
  ∃ z : Fin d → ℤ, castVec d z = x

def integralPair {d : ℕ} (B : LinearMap.BilinForm ℝ (Fin d → ℝ))
    (K : Set (Fin d → ℝ)) (y : Fin d → ℝ) : Prop :=
  ∀ x ∈ K, ∃ m : ℤ, (m : ℝ) = B x y

theorem integralPair_iff_integerPt {d : ℕ}
    (e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) (B : LinearMap.BilinForm ℝ (Fin d → ℝ))
    (hB) (y : Fin d → ℝ) :
    integralPair B (e '' {x | integerPt x}) y ↔ integerPt (dualEquiv e B hB y) := by
  constructor
  · intro h
    have h' : ∀ i : Fin d, ∃ m : ℤ, (m : ℝ) = dualEquiv e B hB y i := by
      intro i
      have hsi : integerPt (Pi.single i (1 : ℝ)) := by
        refine ⟨Pi.single i 1, ?_⟩
        ext j
        by_cases hji : j = i
        · subst j; simp
        · simp [Pi.single_eq_of_ne hji]
      obtain ⟨m, hm⟩ := h (e (Pi.single i (1 : ℝ))) ⟨_, hsi, rfl⟩
      refine ⟨m, ?_⟩
      rw [hm, ← primal_dual_pair e B hB, e.symm_apply_apply]
      simp [Pi.single_apply]
    choose z hz using h'
    exact ⟨z, funext hz⟩
  · rintro ⟨z, hz⟩ x ⟨a, ⟨w, rfl⟩, rfl⟩
    refine ⟨∑ i, w i * z i, ?_⟩
    rw [← primal_dual_pair e B hB, e.symm_apply_apply, ← hz]
    push_cast
    rfl

theorem polar_transport {d : ℕ}
    (e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) (B : LinearMap.BilinForm ℝ (Fin d → ℝ))
    (hB) (P : Set (Fin d → ℝ)) :
    dualEquiv e B hB '' {y | ∀ x ∈ P, B x y ≤ 1} =
      {w | ∀ u ∈ e.symm '' P, (∑ i, u i * w i) ≤ 1} := by
  ext w
  constructor
  · rintro ⟨y, hy, rfl⟩ u ⟨x, hx, rfl⟩
    rw [primal_dual_pair e B hB]
    exact hy x hx
  · intro hw
    let y := (dualEquiv e B hB).symm w
    have hy : dualEquiv e B hB y = w := LinearEquiv.apply_symm_apply _ _
    refine ⟨y, ?_, hy⟩
    intro x hx
    have h := hw (e.symm x) ⟨x, hx, rfl⟩
    rwa [← hy, primal_dual_pair e B hB] at h

/-- Standard coordinate bilinear form. -/
def stdDot {d : ℕ} : LinearMap.BilinForm ℝ (Fin d → ℝ) where
  toFun x :=
    { toFun := fun y => ∑ i, x i * y i
      map_add' := by intro y z; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a y
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i hi => by ring) }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change (∑ i, (x i + y i) * z i) = (∑ i, x i * z i) + (∑ i, y i * z i)
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    apply LinearMap.ext
    intro z
    change (∑ i, (a * x i) * z i) = a * (∑ i, x i * z i)
    simp [mul_assoc, Finset.mul_sum]

@[simp] theorem stdDot_apply {d : ℕ} (x y : Fin d → ℝ) :
    stdDot x y = ∑ i, x i * y i := rfl

theorem stdDot_sep {d : ℕ} (y : Fin d → ℝ) (h : ∀ x, stdDot x y = 0) : y = 0 := by
  ext i
  simpa [Pi.single_apply] using h (Pi.single i (1 : ℝ))

theorem mem_scaledLattice_iff_coord {d : ℕ} (L : Submodule ℤ (Fin d → ℤ)) (p : ℤ) (hp : p ≠ 0)
    (hL : ∀ z : Fin d → ℤ, p • z ∈ L) (x : Fin d → ℝ) :
    (∃ z : L, (fun i => (z.val i : ℝ) / (p : ℝ)) = x) ↔
    integerPt ((toLattice L p hp hL).symm x) := by
  let e := toLattice L p hp hL
  have hs (z : L) :
      (fun i => (z.val i : ℝ) / (p : ℝ)) = ((p : ℝ)⁻¹) • castVec d z.val := by
    ext i
    simp [div_eq_mul_inv, mul_comm, smul_eq_mul]
  simp only [hs]
  rw [← mem_toLattice L p hp hL x]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, e.injective (hz.trans (e.apply_symm_apply x).symm)⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, (congrArg e hz).trans (e.apply_symm_apply x)⟩

theorem scaledLattice_eq_image {d : ℕ} (L : Submodule ℤ (Fin d → ℤ)) (p : ℤ) (hp : p ≠ 0)
    (hL : ∀ z : Fin d → ℤ, p • z ∈ L) :
    {x : Fin d → ℝ | ∃ z : L, (fun i => (z.val i : ℝ) / (p : ℝ)) = x} =
      toLattice L p hp hL '' {x | integerPt x} := by
  ext x
  rw [Set.mem_ofPred_eq, mem_scaledLattice_iff_coord L p hp hL]
  constructor
  · intro hx
    exact ⟨(toLattice L p hp hL).symm x, hx, LinearEquiv.apply_symm_apply _ _⟩
  · rintro ⟨a, ha, rfl⟩
    simpa using ha

theorem dual_scaledLattice_iff_coord {d : ℕ} (L : Submodule ℤ (Fin d → ℤ)) (p : ℤ) (hp : p ≠ 0)
    (hL : ∀ z : Fin d → ℤ, p • z ∈ L) (y : Fin d → ℝ) :
    (∀ z : L, ∃ m : ℤ, (m : ℝ) = ∑ i, ((z.val i : ℝ) / (p : ℝ)) * y i) ↔
    integerPt (dualEquiv (toLattice L p hp hL) stdDot stdDot_sep y) := by
  rw [← integralPair_iff_integerPt, ← scaledLattice_eq_image L p hp hL]
  constructor
  · intro h x hx
    obtain ⟨z, rfl⟩ := hx
    exact h z
  · intro h z
    exact h _ ⟨z, rfl⟩

theorem stdPolar_transport {d : ℕ}
    (e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) (P : Set (Fin d → ℝ)) :
    dualEquiv e stdDot stdDot_sep '' {y | ∀ x ∈ P, (∑ i, x i * y i) ≤ 1} =
      {w | ∀ u ∈ e.symm '' P, (∑ i, u i * w i) ≤ 1} :=
  polar_transport e stdDot stdDot_sep P

end ReflexiveLattice

namespace ReflexiveLattice
theorem continuous_fin_linear {d : ℕ} (f : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) :
    Continuous f := by
  refine continuous_pi fun i => ?_
  have h : (fun x => f x i) = fun x => ∑ j : Fin d, x j * f (fun k => if j = k then 1 else 0) i := by
    funext x
    have hh := LinearMap.pi_apply_eq_sum_univ f x
    simpa [smul_eq_mul] using congrFun hh i
  rw [h]
  exact continuous_finsetSum _ (fun j _ => (continuous_apply j).mul continuous_const)

theorem zero_mem_interior_image_iff {d : ℕ} (e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))
    (P : Set (Fin d → ℝ)) : 0 ∈ interior (e '' P) ↔ 0 ∈ interior P := by
  let E : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) :=
    ⟨e.toEquiv, continuous_fin_linear e.toLinearMap, continuous_fin_linear e.symm.toLinearMap⟩
  change 0 ∈ interior (E '' P) ↔ 0 ∈ interior P
  rw [← E.image_interior]
  change 0 ∈ e '' interior P ↔ 0 ∈ interior P
  constructor
  · rintro ⟨x, hx, hxe⟩
    have he : x = 0 := e.injective (hxe.trans e.map_zero.symm)
    exact he ▸ hx
  · intro h
    exact ⟨0, h, e.map_zero⟩
end ReflexiveLattice

namespace ReflexiveLattice
open scoped BigOperators
abbrev K := ZMod 31
abbrev I := Fin 30
abbrev J := Fin 29

def admissible {r : ℕ} (M : Fin r → J → K) (b : I → ℤ) : Prop :=
  ((∑ i, b i : ℤ) : K) = 0 ∧ ∀ j, ∑ i : J, M j i * (b i.castSucc : K) = 0

def Lambda {r : ℕ} (M : Fin r → J → K) : Submodule ℤ (I → ℤ) where
  carrier := {b | admissible M b}
  zero_mem' := by simp [admissible]
  add_mem' := by
    intro a b ha hb
    have ha' := ha
    have hb' := hb
    change admissible M a at ha'
    change admissible M b at hb'
    change admissible M (a + b)
    rcases ha' with ⟨ha0, ha1⟩
    rcases hb' with ⟨hb0, hb1⟩
    constructor
    · simp [Pi.add_apply, Finset.sum_add_distrib, ha0, hb0]
    · intro j
      simp [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha1 j, hb1 j]
  smul_mem' := by
    intro a b hb
    change admissible M b at hb
    change admissible M (a • b)
    rcases hb with ⟨hb0, hb1⟩
    constructor
    · simp [Pi.smul_apply, ← Finset.mul_sum, hb0]
    · intro j
      calc
        (∑ i : J, M j i * (((a • b) i.castSucc : ℤ) : K)) =
            (∑ i : J, (a : K) * (M j i * (b i.castSucc : K))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Pi.smul_apply]
          ring
        _ = 0 := by rw [← Finset.mul_sum, hb1 j, mul_zero]

@[simp] theorem lambda_mem {r : ℕ} (M : Fin r → J → K) (b : I → ℤ) :
    b ∈ Lambda M ↔ admissible M b := Iff.rfl

theorem lambda_mem_of_standard {r : ℕ} (M : Fin r → J → K) (b : I → ℤ) :
    (31 : ℤ) • b ∈ Lambda M := by
  have h : (31 : K) = 0 := by decide
  constructor
  · simp [Pi.smul_apply, ← Finset.mul_sum, h]
  · intro j
    simp [Pi.smul_apply, h]

def scaled {r : ℕ} (M : Fin r → J → K) (x : I → ℝ) : Prop :=
  ∃ b : Lambda M, (fun i => (b.val i : ℝ) / 31) = x

theorem scaled_of_integerPt {r : ℕ} (M : Fin r → J → K) {x : I → ℝ} (h : integerPt x) :
    scaled M x := by
  obtain ⟨b, rfl⟩ := h
  refine ⟨⟨31 • b, lambda_mem_of_standard M b⟩, ?_⟩
  ext i
  simp [Pi.smul_apply]

noncomputable def intermediateEquiv {r : ℕ} (M : Fin r → J → K) :
    (I → ℝ) ≃ₗ[ℝ] (I → ℝ) :=
  toLattice (Lambda M) 31 (by decide) (lambda_mem_of_standard M)

theorem scaled_iff_integerPt {r : ℕ} (M : Fin r → J → K) (x : I → ℝ) :
    scaled M x ↔ integerPt ((intermediateEquiv M).symm x) := by
  simpa [scaled, intermediateEquiv] using
    mem_scaledLattice_iff_coord (Lambda M) 31 (by decide) (lambda_mem_of_standard M) x

theorem lambda_sum_multiple {r : ℕ} (M : Fin r → J → K) (b : Lambda M) :
    ∃ t : ℤ, ∑ i, b.val i = 31 * t :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).mp (lambda_mem M b.val |>.mp b.property).1

theorem scaled_sum {r : ℕ} (M : Fin r → J → K) (b : Lambda M) :
    ∃ t : ℤ, (t : ℝ) = ∑ i, (b.val i : ℝ) / 31 := by
  obtain ⟨t, h⟩ := lambda_sum_multiple M b
  refine ⟨t, ?_⟩
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← Int.cast_sum, h]
  push_cast
  ring

theorem dual_generator_integral {r : ℕ} (M : Fin r → J → K) (s : Option I)
    (b : Lambda M) :
    ∃ t : ℤ, (t : ℝ) = ∑ i : I, (b.val i : ℝ) / 31 *
      (1 - 31 * s.elim 0 (fun j => if j = i then 1 else 0)) := by
  obtain ⟨t, ht⟩ := scaled_sum M b
  cases s with
  | none =>
    use t
    simpa using ht
  | some j =>
    use t - b.val j
    rw [Int.cast_sub, ht]
    have h (i : I) : (b.val i : ℝ) / 31 *
        (1 - 31 * (if j = i then 1 else 0)) = (b.val i : ℝ) / 31 -
        (if j = i then (b.val i : ℝ) else 0) := by
      by_cases hh : j = i <;> (simp [hh]; try ring)
    rw [show (∑ i : I, (b.val i : ℝ) / 31 *
        (1 - 31 * (some j : Option I).elim 0 (fun j => if j = i then 1 else 0))) =
        ∑ i : I, ((b.val i : ℝ) / 31 - (if j = i then (b.val i : ℝ) else 0)) from
      Finset.sum_congr rfl (fun i _ => h i)]
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · simp

end ReflexiveLattice

namespace ReflexiveLattice
open scoped BigOperators

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4000 in
def primalVertex (j : Fin 31) (i : I) : ℝ :=
  (if j = i.castSucc then 1 else 0) - (if j = Fin.last 30 then 1 else 0)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4000 in
@[simp] theorem primalVertex_last (i : I) : primalVertex (Fin.last 30) i = -1 := by
  unfold primalVertex
  rw [if_neg (Fin.castSucc_ne_last i).symm, if_pos rfl]
  norm_num

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4000 in
@[simp] theorem primalVertex_castSucc (i j : I) :
    primalVertex i.castSucc j = if i = j then 1 else 0 := by
  unfold primalVertex
  rw [if_neg (Fin.castSucc_ne_last i), sub_zero]
  simp only [Fin.castSucc_inj]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4000 in
theorem primalVertex_range :
    Set.range primalVertex = Set.range (fun s : Option I =>
      s.elim (fun _ : I => (-1 : ℝ)) (fun i j => if i = j then 1 else 0)) := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    refine Fin.lastCases ?_ (fun k => ?_) j
    · refine ⟨none, ?_⟩
      ext i
      simp only [Option.elim_none, primalVertex_last]
    · refine ⟨some k, ?_⟩
      ext i
      simp only [Option.elim_some, primalVertex_castSucc]
  · rintro ⟨s, rfl⟩
    cases s with
    | none =>
      refine ⟨Fin.last 30, ?_⟩
      ext i
      simp only [Option.elim_none, primalVertex_last]
    | some k =>
      refine ⟨k.castSucc, ?_⟩
      ext i
      simp only [Option.elim_some, primalVertex_castSucc]
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4000 in
def primalRegion : Set (I → ℝ) :=
  {x | (∀ i, 0 ≤ 31 * x i + 1 - ∑ j, x j) ∧ 0 ≤ 1 - ∑ j, x j}

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4000 in
theorem vertex_in_primalRegion (j : Fin 31) : primalVertex j ∈ primalRegion := by
  refine Fin.lastCases ?_ (fun q => ?_) j
  · have hs (i : I) : primalVertex (Fin.last 30) i = -1 := primalVertex_last i
    change (∀ i, 0 ≤ 31 * primalVertex (Fin.last 30) i + 1 - ∑ k, primalVertex (Fin.last 30) k) ∧ _
    norm_num [primalRegion, hs, Finset.sum_const, nsmul_eq_mul]
  · have hs (i : I) : primalVertex q.castSucc i = if q = i then 1 else 0 := primalVertex_castSucc q i
    have hsum : ∑ i : I, primalVertex q.castSucc i = 1 := by
      rw [Finset.sum_eq_single q]
      · simp [hs]
      · intro i _ hi; simp [hs, Ne.symm hi]
      · simp
    change (∀ i, 0 ≤ 31 * primalVertex q.castSucc i + 1 - ∑ k, primalVertex q.castSucc k) ∧
      0 ≤ 1 - ∑ k, primalVertex q.castSucc k
    rw [hsum]
    constructor
    · intro i
      by_cases h : q = i <;> norm_num [hs, h]
    · norm_num

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4000 in
theorem convex_primalRegion : Convex ℝ primalRegion := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hxi, hxs⟩
  rcases hy with ⟨hyi, hys⟩
  constructor
  · intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := mul_nonneg ha (hxi i)
    have h2 := mul_nonneg hb (hyi i)
    nlinarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := mul_nonneg ha hxs
    have h2 := mul_nonneg hb hys
    nlinarith

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4000 in
theorem hull_subset_primalRegion :
    convexHull ℝ (Set.range primalVertex) ⊆ primalRegion :=
  convexHull_min (fun _ ⟨j, hj⟩ => hj ▸ vertex_in_primalRegion j) convex_primalRegion

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4000 in
def gridAlpha (b : I → ℤ) (t : ℤ) : Fin 31 → ℤ :=
  Fin.lastCases (1 - t) (fun i => b i + 1 - t)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4000 in
@[simp] theorem gridAlpha_castSucc (b : I → ℤ) (t : ℤ) (i : I) :
    gridAlpha b t i.castSucc = b i + 1 - t := Fin.lastCases_castSucc _

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4000 in
@[simp] theorem gridAlpha_last (b : I → ℤ) (t : ℤ) :
    gridAlpha b t (Fin.last 30) = 1 - t := Fin.lastCases_last

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4000 in
theorem gridAlpha_sum (b : I → ℤ) (t : ℤ) (ht : ∑ i, b i = 31 * t) :
    ∑ i, gridAlpha b t i = 31 := by
  rw [Fin.sum_univ_castSucc]
  simp only [gridAlpha_castSucc, gridAlpha_last, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [ht]
  ring

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4000 in
theorem gridAlpha_nonneg (b : I → ℤ) (t : ℤ) (ht : ∑ i, b i = 31 * t)
    (h : (fun i => (b i : ℝ) / 31) ∈ primalRegion) (i : Fin 31) :
    0 ≤ gridAlpha b t i := by
  rcases h with ⟨hi, hs⟩
  have hsum : (∑ j : I, (b j : ℝ) / 31) = (t : ℝ) := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rw [← Int.cast_sum, ht]
    push_cast
    ring
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [gridAlpha_last]
    rw [hsum] at hs
    exact_mod_cast hs
  · rw [gridAlpha_castSucc]
    have hj := hi j
    rw [hsum] at hj
    have hreal : 0 ≤ (b j : ℝ) + 1 - (t : ℝ) := by linarith
    exact_mod_cast hreal

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4000 in
def composition (b : I → ℤ) (t : ℤ) : Fin 31 → ℕ := fun i => (gridAlpha b t i).toNat

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4000 in
theorem composition_cast (b : I → ℤ) (t : ℤ) (ht : ∑ i, b i = 31 * t)
    (h : (fun i => (b i : ℝ) / 31) ∈ primalRegion) (i : Fin 31) :
    (composition b t i : ℤ) = gridAlpha b t i := Int.toNat_of_nonneg (gridAlpha_nonneg b t ht h i)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4000 in
theorem composition_sum (b : I → ℤ) (t : ℤ) (ht : ∑ i, b i = 31 * t)
    (h : (fun i => (b i : ℝ) / 31) ∈ primalRegion) : ∑ i, composition b t i = 31 := by
  have h' : (↑(∑ i, composition b t i) : ℤ) = (31 : ℤ) := by
    rw [Nat.cast_sum]
    simp only [composition_cast b t ht h]
    exact gridAlpha_sum b t ht
  exact_mod_cast h'

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4000 in
theorem composition_diff (b : I → ℤ) (t : ℤ) (ht : ∑ i, b i = 31 * t)
    (h : (fun i => (b i : ℝ) / 31) ∈ primalRegion) (i : I) :
    (composition b t i.castSucc : ℤ) - (composition b t (Fin.last 30) : ℤ) = b i := by
  simp only [composition_cast b t ht h, gridAlpha_castSucc, gridAlpha_last]
  ring

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4000 in
/-- Extract a composition from the b/31 point, apply the modular certificate, and classify it
as zero or a standard simplex vertex. The certificate hypothesis is exactly the primal clause
of `ReflexiveGrid.choose_matrix` with its subtype expanded. -/
theorem primal_terminal_raw {r : ℕ} (M : Fin r → J → K)
    (hM : ∀ a : Fin 31 → ℕ, (∑ i, a i) = 31 →
      (∀ j, ∑ i : J, M j i * ((a i.castSucc.castSucc : K) - (a (Fin.last 30) : K)) = 0) →
      (∀ i, a i = 1) ∨ ∃ k, ∀ i, a i = if i = k then 31 else 0)
    (x : I → ℝ) (hR : x ∈ primalRegion) (hx : scaled M x) :
    x = 0 ∨ x ∈ Set.range primalVertex := by
  obtain ⟨b, rfl⟩ := hx
  have hb := b.property
  change admissible M b.val at hb
  have hd : (31 : ℤ) ∣ ∑ i, b.val i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb.1
  obtain ⟨t, ht⟩ := hd
  let a := composition b.val t
  have ha (i : I) : (a i.castSucc : ℤ) - (a (Fin.last 30) : ℤ) = b.val i :=
    composition_diff b.val t ht hR i
  have hcast (i : J) : (a i.castSucc.castSucc : K) - (a (Fin.last 30) : K) = (b.val i.castSucc : K) := by
    have hh := congrArg (fun z : ℤ => (z : K)) (ha i.castSucc)
    simpa only [Int.cast_sub, Int.cast_natCast] using hh
  have hzero (j : Fin r) :
      ∑ i : J, M j i * ((a i.castSucc.castSucc : K) - (a (Fin.last 30) : K)) = 0 := by
    simp only [hcast]
    exact hb.2 j
  rcases hM a (composition_sum b.val t ht hR) hzero with h1 | ⟨k, hk⟩
  · left
    ext i
    have hi := ha i
    rw [h1, h1] at hi
    norm_num at hi
    simp [← hi]
  · right
    refine ⟨k, ?_⟩
    ext i
    have hi := ha i
    rw [hk, hk] at hi
    unfold primalVertex
    rw [← hi]
    by_cases hki : i.castSucc = k <;> by_cases hk0 : Fin.last 30 = k
    · simp only [if_pos hki, if_pos hki.symm, if_pos hk0, if_pos hk0.symm]
      norm_num
    · simp only [if_pos hki, if_pos hki.symm, if_neg hk0, if_neg (Ne.symm hk0)]
      norm_num
    · simp only [if_neg hki, if_neg (Ne.symm hki), if_pos hk0, if_pos hk0.symm]
      norm_num
    · simp only [if_neg hki, if_neg (Ne.symm hki), if_neg hk0, if_neg (Ne.symm hk0)]
      norm_num
end ReflexiveLattice

namespace ReflexiveSimplex

open Set Finset
open scoped BigOperators

abbrev Pt (d : ℕ) := Fin d → ℝ

def basis {d : ℕ} (i : Fin d) : Pt d := fun j => if i = j then 1 else 0

def primalVert {d : ℕ} (i : Option (Fin d)) : Pt d :=
  i.elim (fun _ => -1) basis

def dualVert {d : ℕ} (i : Option (Fin d)) : Pt d :=
  fun j => 1 - ((d : ℝ) + 1) * i.elim 0 (fun k => basis k j)

def simplex (d : ℕ) : Set (Pt d) :=
  convexHull ℝ (Set.range primalVert)

def dualSimplex (d : ℕ) : Set (Pt d) :=
  convexHull ℝ (Set.range dualVert)

def polar {d : ℕ} (P : Set (Pt d)) : Set (Pt d) :=
  {y | ∀ x ∈ P, (∑ i, x i * y i) ≤ 1}

def dot {d : ℕ} (x y : Pt d) : ℝ := ∑ i, x i * y i

@[simp] lemma dot_basis {d : ℕ} (i : Fin d) (y : Pt d) : dot (basis i) y = y i := by
  classical
  unfold dot basis
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp

@[simp] lemma sum_basis {d : ℕ} (i : Fin d) : ∑ j, basis i j = 1 := by
  simpa [dot] using dot_basis i (fun _ => 1)

@[simp] lemma dot_minus_ones {d : ℕ} (y : Pt d) :
    dot (fun _ => -1) y = -(∑ i, y i) := by
  simp [dot, Finset.sum_neg_distrib]

lemma linear_dot {d : ℕ} (y : Pt d) : IsLinearMap ℝ (fun x => dot x y) := by
  constructor
  · intro x z
    simp [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  · intro a x
    simp [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma polar_simplex_iff {d : ℕ} (y : Pt d) :
    y ∈ polar (simplex d) ↔ (∀ i, y i ≤ 1) ∧ -1 ≤ ∑ i, y i := by
  constructor
  · intro h
    change ∀ x ∈ simplex d, dot x y ≤ 1 at h
    constructor
    · intro i
      simpa [primalVert] using h (primalVert (some i))
        (subset_convexHull ℝ _ ⟨some i, rfl⟩)
    · have hh := h (primalVert none) (subset_convexHull ℝ _ ⟨none, rfl⟩)
      change dot (fun _ => -1) y ≤ 1 at hh
      rw [dot_minus_ones] at hh
      linarith
  · rintro ⟨hc, hs⟩
    change simplex d ⊆ {x | dot x y ≤ 1}
    apply convexHull_min _ (convex_halfSpace_le (linear_dot y) 1)
    rintro _ ⟨i, rfl⟩
    cases i with
    | none =>
      change dot (fun _ => -1) y ≤ 1
      rw [dot_minus_ones]
      linarith
    | some i =>
      change dot (basis i) y ≤ 1
      simpa using hc i

private lemma convex_combo {d : ℕ} (v : Option (Fin d) → Pt d) (w : Option (Fin d) → ℝ)
    (hn : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (x : Pt d)
    (hx : ∀ j, ∑ i, w i * v i j = x j) :
    x ∈ convexHull ℝ (Set.range v) := by
  refine mem_convexHull_of_exists_fintype (s := Set.range v) w v hn hs (fun i => Set.mem_range_self i) ?_
  funext j
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hx j

theorem polar_simplex (d : ℕ) : polar (simplex d) = dualSimplex d := by
  classical
  ext y
  rw [polar_simplex_iff]
  constructor
  · rintro ⟨hc, hs⟩
    let t : ℝ := (d : ℝ) + 1
    have ht : 0 < t := by dsimp [t]; positivity
    let w : Option (Fin d) → ℝ := fun i =>
      i.elim ((1 + ∑ j, y j) / t) (fun i => (1 - y i) / t)
    have hn (i : Option (Fin d)) : 0 ≤ w i := by
      cases i with
      | none => exact div_nonneg (by linarith) ht.le
      | some i => exact div_nonneg (sub_nonneg.mpr (hc i)) ht.le
    have hw : ∑ i, w i = 1 := by
      rw [Fintype.sum_option]
      change (1 + ∑ j, y j) / t + ∑ i, ((1 - y i) / t) = 1
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, ← add_mul, ← div_eq_mul_inv]
      convert div_self ht.ne' using 1
      dsimp [t]
      ring
    apply convex_combo dualVert w hn hw y
    intro j
    have hsingle : (∑ i, w i * i.elim 0 (fun k => basis k j)) = w (some j) := by
      rw [Fintype.sum_option]
      simp only [Option.elim_none, mul_zero, zero_add, Option.elim_some]
      rw [Finset.sum_eq_single j]
      · simp [basis]
      · intro i _ hi
        simp [basis, hi]
      · simp
    change ∑ i, w i * (1 - t * i.elim 0 (fun k => basis k j)) = y j
    simp_rw [mul_sub, mul_one, mul_left_comm (w _) t, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hw, hsingle]
    change 1 - t * ((1 - y j) / t) = y j
    field_simp
    ring
  · intro hy
    have hs (i : Fin d) : Convex ℝ {y : Pt d | y i ≤ 1} :=
      convex_halfSpace_le (by constructor <;> intros <;> rfl) 1
    have ha : Convex ℝ {y : Pt d | dot (fun _ => -1) y ≤ 1} := by
      convert convex_halfSpace_le (linear_dot (d := d) (fun _ => -1)) 1 using 1
      ext z
      congr 1
      simp [dot, mul_comm]
    have hver (i : Option (Fin d)) :
        (∀ j, dualVert i j ≤ 1) ∧ -1 ≤ ∑ j, dualVert i j := by
      constructor
      · intro j
        have ht : 0 ≤ (d : ℝ) + 1 := by positivity
        cases i with
        | none => simp [dualVert]
        | some i =>
          change 1 - ((d : ℝ) + 1) * basis i j ≤ 1
          unfold basis
          split <;> nlinarith
      · cases i with
        | none =>
          simp only [dualVert, Option.elim_none, mul_zero, sub_zero, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          linarith [show 0 ≤ (d : ℝ) by positivity]
        | some i =>
          simp only [dualVert, Option.elim_some, Finset.sum_sub_distrib, ← Finset.mul_sum,
            sum_basis, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          linarith
    constructor
    · intro i
      exact convexHull_min (by rintro _ ⟨j, rfl⟩; exact (hver j).1 i) (hs i) hy
    · have hh : dot (fun _ => -1) y ≤ 1 :=
        convexHull_min (by rintro _ ⟨j, rfl⟩; change dot (fun _ => -1) (dualVert j) ≤ 1
                           rw [dot_minus_ones]; linarith [(hver j).2]) ha hy
      rw [dot_minus_ones] at hh
      linarith

private lemma primal_weight_sum {d : ℕ} (x : Pt d) :
    let a := (1 - ∑ i, x i) / ((d : ℝ) + 1)
    a + ∑ i, (x i + a) = 1 := by
  dsimp only
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem simplex_mem_of_weight {d : ℕ} {x : Pt d}
    (hn : 0 ≤ (1 - ∑ i, x i) / ((d : ℝ) + 1))
    (hi : ∀ i, 0 ≤ x i + (1 - ∑ j, x j) / ((d : ℝ) + 1)) :
    x ∈ simplex d := by
  classical
  let a := (1 - ∑ i, x i) / ((d : ℝ) + 1)
  let w : Option (Fin d) → ℝ := fun i => i.elim a (fun i => x i + a)
  refine convex_combo primalVert w ?_ ?_ x ?_
  · intro i
    cases i with
    | none => exact hn
    | some i => exact hi i
  · rw [Fintype.sum_option]
    exact primal_weight_sum x
  · intro j
    rw [Fintype.sum_option]
    change a * (-1) + ∑ i, (x i + a) * basis i j = x j
    rw [Finset.sum_eq_single j]
    · simp [basis]
    · intro i _ h
      simp [basis, h]
    · simp

theorem zero_interior (d : ℕ) : (0 : Pt d) ∈ interior (simplex d) := by
  let f : Pt d → ℝ := fun x => (1 - ∑ i, x i) / ((d : ℝ) + 1)
  have hf : Continuous f := by
    unfold f
    fun_prop
  let T : Set (Pt d) :=
    {x | 0 < f x} ∩ (⋂ i : Fin d, {x | 0 < x i + f x})
  have ho : IsOpen T := by
    apply IsOpen.inter (isOpen_lt continuous_const hf)
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt continuous_const ((continuous_apply i).add hf)
  have hm : (0 : Pt d) ∈ T := by
    change (0 : ℝ) < f 0 ∧ (0 : Pt d) ∈ ⋂ i : Fin d, {x | 0 < x i + f x}
    have hp : 0 < f 0 := by
      dsimp [f]
      simp only [Finset.sum_const_zero, sub_zero]
      positivity
    refine ⟨hp, Set.mem_iInter.mpr fun i => ?_⟩
    simpa using hp
  have hs : T ⊆ simplex d := by
    rintro x ⟨ha, hb⟩
    exact simplex_mem_of_weight ha.le (fun i => ((Set.mem_iInter.mp hb i) : 0 < x i + f x).le)
  rw [mem_interior_iff_mem_nhds]
  exact Filter.mem_of_superset (ho.mem_nhds hm) hs

theorem extra_polar_point {d : ℕ} (i j : Fin d) (hij : i ≠ j) :
    basis i ∈ polar (simplex d) ∧ basis i ≠ 0 ∧ basis i ∉ Set.range dualVert := by
  have hdim : 0 < d := Nat.zero_lt_of_lt i.isLt
  constructor
  · apply (polar_simplex_iff _).2
    refine ⟨?_, ?_⟩
    · intro k
      unfold basis
      split <;> norm_num
    · rw [sum_basis]
      norm_num
  constructor
  · intro he
    have := congrFun he i
    simp [basis] at this
  · rintro ⟨k, hk⟩
    cases k with
    | none =>
      have := congrFun hk j
      simp [dualVert, basis, hij] at this
    | some k =>
      by_cases hik : i = k
      · subst k
        have hh := congrFun hk j
        simp [dualVert, basis, hij] at hh
      · have hh := congrFun hk k
        simp [dualVert, basis, hik] at hh
        exact (Nat.ne_of_gt hdim) hh

def basisInt {d : ℕ} (i : Fin d) : Fin d → ℤ := fun j => if i = j then 1 else 0

def primalInt {d : ℕ} (i : Option (Fin d)) : Fin d → ℤ :=
  i.elim (fun _ => -1) basisInt

def dualInt {d : ℕ} (i : Option (Fin d)) : Fin d → ℤ :=
  fun j => 1 - ((d : ℤ) + 1) * i.elim 0 (fun k => basisInt k j)

def realCast {d : ℕ} (x : Fin d → ℤ) : Pt d := fun i => (x i : ℝ)

@[simp] theorem cast_basisInt {d : ℕ} (i : Fin d) : realCast (basisInt i) = basis i := by
  funext j
  by_cases h : i = j <;> simp [realCast, basisInt, basis, h]

@[simp] theorem cast_primalInt {d : ℕ} (i : Option (Fin d)) : realCast (primalInt i) = primalVert i := by
  cases i with
  | none => funext j; simp [realCast, primalInt, primalVert]
  | some i => exact cast_basisInt i

@[simp] theorem cast_dualInt {d : ℕ} (i : Option (Fin d)) : realCast (dualInt i) = dualVert i := by
  funext j
  cases i with
  | none => simp [realCast, dualInt, dualVert]
  | some i =>
    change ((1 - ((d : ℤ) + 1) * basisInt i j : ℤ) : ℝ) = 1 - ((d : ℝ) + 1) * basis i j
    push_cast
    rw [← cast_basisInt i]
    rfl

theorem simplex_int_hull (d : ℕ) :
    simplex d = convexHull ℝ (realCast '' (Set.range (primalInt (d := d)))) := by
  rw [simplex, ← Set.range_comp]
  congr 1
  ext y
  simp [Function.comp_def]

theorem polar_int_hull (d : ℕ) :
    polar (simplex d) = convexHull ℝ (realCast '' (Set.range (dualInt (d := d)))) := by
  rw [polar_simplex, dualSimplex, ← Set.range_comp]
  congr 1
  ext y
  simp [Function.comp_def]

end ReflexiveSimplex

namespace ReflexiveSimplex

@[simp] theorem dot_dual_none {d : ℕ} (x : Pt d) : dot x (dualVert none) = ∑ i, x i := by
  simp [dot, dualVert]

@[simp] theorem dot_dual_some {d : ℕ} (x : Pt d) (i : Fin d) :
    dot x (dualVert (some i)) = (∑ j, x j) - ((d : ℝ) + 1) * x i := by
  classical
  unfold dot
  change (∑ j, x j * (1 - ((d : ℝ) + 1) * basis i j)) =
    (∑ j, x j) - ((d : ℝ) + 1) * x i
  simp_rw [mul_sub, mul_one, mul_left_comm (x _) ((d : ℝ) + 1),
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h : (∑ j, x j * basis i j) = x i := by
    simpa [dot, mul_comm] using dot_basis i x
  rw [h]

theorem bipolar_simplex (d : ℕ) : polar (polar (simplex d)) = simplex d := by
  ext x
  constructor
  · intro h
    change ∀ y ∈ polar (simplex d), dot y x ≤ 1 at h
    have hver (i : Option (Fin d)) : dualVert i ∈ polar (simplex d) := by
      rw [polar_simplex]
      exact subset_convexHull ℝ _ ⟨i, rfl⟩
    have hle (i : Option (Fin d)) : dot x (dualVert i) ≤ 1 := by
      simpa [dot, mul_comm] using h (dualVert i) (hver i)
    have ht : 0 < (d : ℝ) + 1 := by positivity
    apply simplex_mem_of_weight
    · apply div_nonneg _ ht.le
      linarith [show (∑ i, x i) ≤ 1 by simpa only [dot_dual_none] using hle none]
    · intro i
      have hh := hle (some i)
      rw [dot_dual_some] at hh
      have hh' : -(x i) * ((d : ℝ) + 1) ≤ 1 - ∑ j, x j := by linarith
      linarith [(le_div_iff₀ ht).2 hh']
  · intro hx y hy
    change dot y x ≤ 1
    have h := hy x hx
    simpa [dot, mul_comm] using h

theorem dual_zero_interior (d : ℕ) : (0 : Pt d) ∈ interior (polar (simplex d)) := by
  let T : Set (Pt d) :=
    {x | -1 < ∑ i, x i} ∩ (⋂ i : Fin d, {x | x i < 1})
  have ho : IsOpen T := by
    apply IsOpen.inter
    · apply isOpen_lt continuous_const
      fun_prop
    · apply isOpen_iInter_of_finite
      intro i
      exact isOpen_lt (continuous_apply i) continuous_const
  have hm : (0 : Pt d) ∈ T := by
    change (-1 : ℝ) < ∑ i, (0 : Pt d) i ∧ (0 : Pt d) ∈ ⋂ i : Fin d, {x | x i < 1}
    refine ⟨?_, Set.mem_iInter.mpr (fun i => ?_)⟩
    · simp
    · change (0 : ℝ) < 1
      norm_num
  have hs : T ⊆ polar (simplex d) := by
    rintro x ⟨ha, hb⟩
    apply (polar_simplex_iff _).2
    exact ⟨fun i => ((Set.mem_iInter.mp hb i) : x i < 1).le,
      (ha : -1 < ∑ i, x i).le⟩
  rw [mem_interior_iff_mem_nhds]
  exact Filter.mem_of_superset (ho.mem_nhds hm) hs

theorem dualVert_injective {d : ℕ} : Function.Injective (dualVert (d := d)) := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j =>
      exfalso
      have hh := congrFun h j
      have hd : 0 < (d : ℝ) + 1 := by positivity
      simp [dualVert, basis] at hh
      linarith
  | some i =>
    cases b with
    | none =>
      exfalso
      have hh := congrFun h i
      have hd : 0 < (d : ℝ) + 1 := by positivity
      simp [dualVert, basis] at hh
      linarith
    | some j =>
      congr 1
      by_contra hij
      have hh := congrFun h i
      have hd : 0 < (d : ℝ) + 1 := by positivity
      simp [dualVert, basis, Ne.symm hij] at hh
      linarith

theorem dualVert_ne_zero {d : ℕ} (hd : 0 < d) (a : Option (Fin d)) : dualVert a ≠ 0 := by
  intro he
  cases a with
  | none =>
    have he0 := congrFun he ⟨0, hd⟩
    simp [dualVert] at he0
  | some i =>
    have hei := congrFun he i
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    simp [dualVert, basis] at hei
    linarith

theorem dualInt_injective {d : ℕ} : Function.Injective (dualInt (d := d)) := by
  intro x y he
  apply dualVert_injective
  simpa using congrArg realCast he

theorem dualInt_ne_zero {d : ℕ} (hd : 0 < d) (a : Option (Fin d)) : dualInt a ≠ 0 := by
  intro he
  apply dualVert_ne_zero hd a
  calc
    dualVert a = realCast (dualInt a) := (cast_dualInt a).symm
    _ = realCast 0 := congrArg realCast he
    _ = 0 := by funext i; simp [realCast]

theorem extra_polar_int {d : ℕ} (i j : Fin d) (hij : i ≠ j) :
    realCast (basisInt i) ∈ polar (simplex d) ∧
      basisInt i ≠ 0 ∧ basisInt i ∉ Set.range dualInt := by
  obtain ⟨hp, hz, hv⟩ := extra_polar_point i j hij
  refine ⟨by simpa, ?_, ?_⟩
  · intro he
    apply hz
    calc
      basis i = realCast (basisInt i) := (cast_basisInt i).symm
      _ = realCast 0 := congrArg realCast he
      _ = 0 := by funext i; simp [realCast]
  · rintro ⟨a, h⟩
    apply hv
    exact ⟨a, by simpa using congrArg realCast h⟩

end ReflexiveSimplex

namespace ReflexiveSimplex

open OMA.S_arxiv_2608_18054 (IsLatticePolytope Reflexive)

theorem standard_isLatticePolytope (d : ℕ) : IsLatticePolytope (simplex d) := by
  classical
  refine ⟨Finset.univ.image primalInt, ?_⟩
  rw [simplex_int_hull, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rfl

theorem dual_isLatticePolytope (d : ℕ) : IsLatticePolytope (polar (simplex d)) := by
  classical
  refine ⟨Finset.univ.image dualInt, ?_⟩
  rw [polar_int_hull, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rfl
def dualReflexive (d : ℕ) : Reflexive d :=
  ⟨polar (simplex d), dual_isLatticePolytope d, dual_zero_interior d,
    show IsLatticePolytope (polar (polar (simplex d))) from
      (bipolar_simplex d).symm ▸ standard_isLatticePolytope d⟩

theorem dual_has_many_lattice_points {d : ℕ} (i j : Fin d) (hij : i ≠ j) :
    ∃ T : Finset (Fin d → ℤ), T.card = d + 3 ∧
      ∀ u ∈ T, realCast u ∈ (dualReflexive d).val := by
  classical
  let V : Finset (Fin d → ℤ) := Finset.univ.image dualInt
  have hVmem (u : Fin d → ℤ) : u ∈ V ↔ u ∈ Set.range dualInt := by simp [V]
  obtain ⟨hmem, hne, hout⟩ := extra_polar_int i j hij
  have h0 : (0 : Fin d → ℤ) ∉ V := by
    intro h
    obtain ⟨a, ha⟩ := (hVmem _).1 h
    exact dualInt_ne_zero (Nat.zero_lt_of_lt i.isLt) a ha
  have hnew : basisInt i ∉ insert 0 V := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hne, fun h => hout ((hVmem _).1 h)⟩
  refine ⟨insert (basisInt i) (insert 0 V), ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hnew, Finset.card_insert_of_notMem h0]
    dsimp only [V]
    rw [Finset.card_image_of_injective _ dualInt_injective, Finset.card_univ, Fintype.card_option,
      Fintype.card_fin]
  · intro u hu
    change realCast u ∈ polar (simplex d)
    rcases Finset.mem_insert.1 hu with h | h
    · simpa only [h] using hmem
    · rcases Finset.mem_insert.1 h with he | he
      · rw [he, show (realCast (0 : Fin d → ℤ)) = 0 by funext i; simp [realCast]]
        exact interior_subset (dual_zero_interior d)
      · obtain ⟨a, rfl⟩ := (hVmem _).1 he
        rw [cast_dualInt, polar_simplex]
        exact subset_convexHull ℝ _ (Set.mem_range_self a)

end ReflexiveSimplex

namespace ReflexiveDualGrid
open scoped BigOperators
open Finset

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
abbrev K := ZMod 31
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
abbrev IntPoint := Fin 30 → ℤ
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
abbrev RealPoint := Fin 30 → ℝ

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def dot {n : ℕ} {R : Type*} [CommSemiring R] (a b : Fin n → R) : R := ∑ i, a i * b i

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def admissible {r : ℕ} (M : Fin r → Fin 29 → K) (b : IntPoint) : Prop :=
  ((∑ i, b i : ℤ) : K) = 0 ∧ ∀ j, dot (M j) (fun i => ((b i.castSucc : ℤ) : K)) = 0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def pairsIntegral {r : ℕ} (M : Fin r → Fin 29 → K) (y : RealPoint) : Prop :=
  ∀ b : IntPoint, admissible M b →
    ∃ c : ℤ, (∑ i, ((b i : ℤ) : ℝ) / 31 * y i) = (c : ℝ)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
lemma pairsIntegral_integer {r : ℕ} (M : Fin r → Fin 29 → K) (y : RealPoint)
    (hy : pairsIntegral M y) : ∃ a : IntPoint, ∀ i, y i = (a i : ℝ) := by
  classical
  suffices hh : ∀ i : Fin 30, ∃ a : ℤ, y i = (a : ℝ) by
    choose a ha using hh
    exact ⟨a, ha⟩
  intro i
  let b : IntPoint := fun j => if j = i then 31 else 0
  have hb (j : Fin 30) : (b j : K) = 0 := by
    by_cases h : j = i
    · simp only [b, h, if_true]; decide
    · simp [b, h]
  have hba : admissible M b := by
    constructor
    · rw [Int.cast_sum]
      simp [hb]
    · intro j
      simp [dot, hb]
  obtain ⟨a, ha⟩ := hy b hba
  refine ⟨a, ?_⟩
  simpa [b, ite_div, ite_mul] using ha

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def liftVec (x : Fin 29 → K) : IntPoint :=
  Fin.lastCases (-(∑ i, (x i).val : ℤ)) (fun i => ((x i).val : ℤ))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp] lemma liftVec_castSucc (x : Fin 29 → K) (i : Fin 29) :
    liftVec x i.castSucc = ((x i).val : ℤ) := Fin.lastCases_castSucc _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp] lemma liftVec_last (x : Fin 29 → K) :
    liftVec x (Fin.last 29) = -(∑ i, (x i).val : ℤ) := Fin.lastCases_last

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
lemma liftVec_admissible {r : ℕ} (M : Fin r → Fin 29 → K)
    (x : Fin 29 → K) (hx : ∀ j, dot (M j) x = 0) : admissible M (liftVec x) := by
  constructor
  · rw [Fin.sum_univ_castSucc]
    simp only [liftVec_castSucc, liftVec_last, add_neg_cancel, Int.cast_zero]
  · intro j
    simpa only [dot, liftVec_castSucc, Int.cast_natCast, ZMod.natCast_zmod_val] using hx j

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
lemma vanishes_on_kernel {r : ℕ} (M : Fin r → Fin 29 → K)
    (y : RealPoint) (hy : pairsIntegral M y) (a : IntPoint)
    (ha : ∀ i, y i = (a i : ℝ)) (x : Fin 29 → K)
    (hx : ∀ j, dot (M j) x = 0) :
    dot x (fun i => (a (Fin.last 29) : K) - (a i.castSucc : K)) = 0 := by
  let b := liftVec x
  obtain ⟨c, hc⟩ := hy b (liftVec_admissible M x hx)
  have hr : (∑ i, (b i : ℝ) * (a i : ℝ)) = 31 * (c : ℝ) := by
    have hs : (∑ i, (b i : ℝ) / 31 * y i) =
        (∑ i, (b i : ℝ) * (a i : ℝ)) / 31 := by
      simp only [ha, div_eq_mul_inv, Finset.sum_mul]
      apply sum_congr rfl
      intro i _
      ring
    rw [hs] at hc
    linarith
  have hz : (∑ i, b i * a i) = 31 * c := by exact_mod_cast hr
  rw [Fin.sum_univ_castSucc] at hz
  have hp : (∑ i : Fin 29, (x i).val * a i.castSucc) -
      (∑ i : Fin 29, (x i).val : ℤ) * a (Fin.last 29) = 31 * c := by
    simpa only [b, liftVec_castSucc, liftVec_last, sub_eq_add_neg, neg_mul] using hz
  have hpc := congrArg (fun a : ℤ => (a : K)) hp
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_natCast,
    Int.cast_ofNat, ZMod.natCast_zmod_val] at hpc
  have h31 : (31 : K) = 0 := by decide
  rw [h31, zero_mul] at hpc
  have hv : (∑ i : Fin 29, x i * (a (Fin.last 29) : K)) =
      ∑ i : Fin 29, x i * (a i.castSucc : K) := by
    rw [← sum_mul]
    exact (sub_eq_zero.mp hpc).symm
  simp only [dot, mul_sub, sum_sub_distrib, hv, sub_self]

end ReflexiveDualGrid

namespace ReflexiveDualGrid
open Finset

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def compositionInt (a : IntPoint) : Fin 31 → ℤ :=
  Fin.lastCases (1 + ∑ i, a i) (fun i => 1 - a i)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp] lemma compositionInt_castSucc (a : IntPoint) (i : Fin 30) :
    compositionInt a i.castSucc = 1 - a i := Fin.lastCases_castSucc _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp] lemma compositionInt_last (a : IntPoint) :
    compositionInt a (Fin.last 30) = 1 + ∑ i, a i := Fin.lastCases_last

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
lemma compositionInt_nonneg (a : IntPoint) (ha : ∀ i, a i ≤ 1)
    (hs : -1 ≤ ∑ i, a i) (j : Fin 31) : 0 ≤ compositionInt a j := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [compositionInt_last]
    omega
  · have hi := ha i
    rw [compositionInt_castSucc]
    omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
lemma compositionInt_sum (a : IntPoint) : (∑ i, compositionInt a i) = 31 := by
  rw [Fin.sum_univ_castSucc]
  simp only [compositionInt_castSucc, compositionInt_last, sum_sub_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def compositionNat (a : IntPoint) (ha : ∀ i, a i ≤ 1)
    (hs : -1 ≤ ∑ i, a i) :
    { z : Fin 31 → ℕ // ∑ i, z i = 31 } :=
  ⟨fun i => (compositionInt a i).toNat, by
    have h := compositionInt_sum a
    have hc (i : Fin 31) :
        ((compositionInt a i).toNat : ℤ) = compositionInt a i :=
      Int.toNat_of_nonneg (compositionInt_nonneg a ha hs i)
    exact_mod_cast (show (∑ i, ((compositionInt a i).toNat : ℤ)) = 31 by simpa [hc] using h)⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
lemma compositionNat_cast (a : IntPoint) (ha : ∀ i, a i ≤ 1)
    (hs : -1 ≤ ∑ i, a i) (j : Fin 31) :
    ((compositionNat a ha hs).val j : ℤ) = compositionInt a j :=
  Int.toNat_of_nonneg (compositionInt_nonneg a ha hs j)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
lemma compositionNat_reduction (a : IntPoint) (ha : ∀ i, a i ≤ 1)
    (hs : -1 ≤ ∑ i, a i) (i : Fin 29) :
      ((compositionNat a ha hs).val i.castSucc.castSucc : K) -
        ((compositionNat a ha hs).val (Fin.last 29).castSucc : K) =
      (a (Fin.last 29) : K) - (a i.castSucc : K) := by
  have h1 := congrArg (fun z : ℤ => (z : K)) (compositionNat_cast a ha hs i.castSucc.castSucc)
  have h2 := congrArg (fun z : ℤ => (z : K)) (compositionNat_cast a ha hs (Fin.last 29).castSucc)
  simp only [Int.cast_natCast, compositionInt_castSucc, Int.cast_sub, Int.cast_one] at h1 h2
  rw [h1, h2]
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
lemma compositionNat_back (a : IntPoint) (ha : ∀ i, a i ≤ 1)
    (hs : -1 ≤ ∑ i, a i) (y : RealPoint) (hy : ∀ i, y i = (a i : ℝ))
    (ht : (∀ i, (compositionNat a ha hs).val i = 1) ∨
      ∃ j, ∀ i, (compositionNat a ha hs).val i = if i = j then 31 else 0) :
    y = 0 ∨ y = (fun _ => 1) ∨ ∃ j : Fin 30, y = fun i => if i = j then -30 else 1 := by
  rcases ht with h | ⟨j,h⟩
  · left
    funext i
    have he := compositionNat_cast a ha hs i.castSucc
    rw [h] at he
    have hz : a i = 0 := by rw [compositionInt_castSucc] at he; omega
    simp [hy, hz]
  · right
    revert h
    refine Fin.lastCases ?_ (fun j => ?_) j
    · intro h
      left
      funext i
      have he := compositionNat_cast a ha hs i.castSucc
      rw [h, if_neg (Fin.castSucc_ne_last i)] at he
      have hz : a i = 1 := by rw [compositionInt_castSucc] at he; omega
      simp [hy, hz]
    · intro h
      right
      refine ⟨j, ?_⟩
      funext i
      have he := compositionNat_cast a ha hs i.castSucc
      rw [h] at he
      by_cases hij : i = j
      · subst i
        rw [if_pos rfl, compositionInt_castSucc] at he
        have hz : a j = -30 := by omega
        simp [hy, hz]
      · have hz : a i = 1 := by
          have hn : i.castSucc ≠ j.castSucc := fun hn => hij (Fin.castSucc_injective _ hn)
          rw [if_neg hn, compositionInt_castSucc] at he
          omega
        simp [hy, hij, hz]

end ReflexiveDualGrid

namespace ReflexiveDualGrid

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem dual_terminal_of_forbidden {r : ℕ} (M : Fin r → Fin 29 → K)
    (hterm : ∀ z : {a : Fin 31 → ℕ // ∑ i, a i = 31},
      (∀ x : Fin 29 → K, (∀ j, dot (M j) x = 0) →
        dot x (fun i => (z.val i.castSucc.castSucc : K) - (z.val (Fin.last 29).castSucc : K)) = 0) →
      (∀ i, z.val i = 1) ∨ ∃ j, ∀ i, z.val i = if i = j then 31 else 0)
    (y : RealPoint) (hy : pairsIntegral M y) (hyone : ∀ i, y i ≤ 1)
    (hysum : -1 ≤ ∑ i, y i) :
    y = 0 ∨ y = (fun _ => 1) ∨ ∃ j : Fin 30, y = fun i => if i = j then -30 else 1 := by
  obtain ⟨a,ha⟩ := pairsIntegral_integer M y hy
  have haone (i : Fin 30) : a i ≤ 1 := by
    have h := hyone i
    rw [ha] at h
    exact_mod_cast h
  have hasum : -1 ≤ ∑ i, a i := by
    simp only [ha] at hysum
    exact_mod_cast hysum
  apply compositionNat_back a haone hasum y ha
  apply hterm
  intro x hx
  simpa only [compositionNat_reduction] using vanishes_on_kernel M y hy a ha x hx

end ReflexiveDualGrid

namespace ReflexiveDualGrid
open Finset
end ReflexiveDualGrid

namespace ReflexiveDualGrid

/-- The exact forbidden-transpose interface from the finite grid yields the
terminal description of all dual lattice points in the polar simplex. -/
theorem dual_terminal {r : ℕ} (M : Fin r → Fin 29 → K)
    (hterm : ∀ z : ReflexiveGrid.Composition, (∃ u : Fin r → K, ∀ j,
      ReflexiveCount.dot (fun i => M i j) u =
        ReflexiveGrid.dual (fun i => (z.val i : K)) j) →
      (∀ i, z.val i = 1) ∨ ∃ j, ∀ i, z.val i = if i = j then 31 else 0)
    (y : RealPoint) (hy : pairsIntegral M y) (hyone : ∀ i, y i ≤ 1)
    (hysum : -1 ≤ ∑ i, y i) :
    y = 0 ∨ y = (fun _ => 1) ∨ ∃ j : Fin 30, y = fun i => if i = j then -30 else 1 := by
  apply dual_terminal_of_forbidden M _ y hy hyone hysum
  intro z hz
  apply hterm z
  apply ReflexiveTranspose.transpose_of_vanish
  exact hz

end ReflexiveDualGrid

open Matrix Set
namespace OMA.S_arxiv_2608_18054

abbrev IMat (d : ℕ) := Matrix (Fin d) (Fin d) ℤ

def realMat {d : ℕ} (A : IMat d) : Matrix (Fin d) (Fin d) ℝ :=
  A.map (Int.castRingHom ℝ)

def matAction {d : ℕ} (A : IMat d) (x : Point d) : Point d :=
  (realMat A).mulVec x

def unitAction {d : ℕ} (u : (IMat d)ˣ) : Point d ≃ₜ Point d where
  toFun := matAction u
  invFun := matAction ↑(u⁻¹)
  left_inv := by
    intro x
    change (realMat ↑(u⁻¹)).mulVec ((realMat ↑u).mulVec x) = x
    unfold realMat
    rw [mulVec_mulVec, ← Matrix.map_mul, Units.inv_mul]
    simp [Matrix.map_one]
  right_inv := by
    intro x
    change (realMat ↑u).mulVec ((realMat ↑(u⁻¹)).mulVec x) = x
    unfold realMat
    rw [mulVec_mulVec, ← Matrix.map_mul, Units.mul_inv]
    simp [Matrix.map_one]
  continuous_toFun := by
    apply continuous_pi
    intro i
    change Continuous fun x : Point d => ∑ j : Fin d, realMat ↑u i j * x j
    exact continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))
  continuous_invFun := by
    apply continuous_pi
    intro i
    change Continuous fun x : Point d => ∑ j : Fin d, realMat ↑(u⁻¹) i j * x j
    exact continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))

theorem matAction_mul {d : ℕ} (A B : IMat d) (x : Point d) :
    matAction (A * B) x = matAction A (matAction B x) := by
  unfold matAction realMat
  rw [mulVec_mulVec, Matrix.map_mul]

theorem latticeImage {d : ℕ} (A : IMat d) {P : Set (Point d)}
    (hp : IsLatticePolytope P) : IsLatticePolytope (matAction A '' P) := by
  classical
  obtain ⟨S, rfl⟩ := hp
  refine ⟨S.image (fun x => A.mulVec x), ?_⟩
  change (realMat A).mulVecLin '' convexHull ℝ _ = convexHull ℝ _
  rw [LinearMap.image_convexHull, Set.image_image, Finset.coe_image, Set.image_image]
  apply congrArg (convexHull ℝ)
  apply congrArg (fun f : LatticePoint d → Point d => f '' (S : Set (LatticePoint d)))
  funext x i
  exact (RingHom.map_mulVec (Int.castRingHom ℝ) A x i).symm

theorem polar_matAction {d : ℕ} (u : (IMat d)ˣ) (P : Set (Point d)) :
    polar (matAction ↑u '' P) = matAction ((↑(u⁻¹) : IMat d).transpose) '' polar P := by
  have dot_eq (x y : Point d) :
      dotProduct (matAction ↑u x) (matAction ((↑(u⁻¹) : IMat d).transpose) y) =
        dotProduct x y := by
    unfold matAction
    rw [show realMat ((↑(u⁻¹) : IMat d).transpose) =
      (realMat (↑(u⁻¹) : IMat d)).transpose from rfl]
    rw [dotProduct_transpose_mulVec, mulVec_mulVec]
    unfold realMat
    rw [← Matrix.map_mul, Units.inv_mul]
    simp [Matrix.map_one, dotProduct_comm]
  ext z
  constructor
  · intro hz
    refine ⟨matAction ((↑u : IMat d).transpose) z, ?_, ?_⟩
    · intro x hx
      change dotProduct x (matAction ((↑u : IMat d).transpose) z) ≤ 1
      have hz' : dotProduct (matAction ↑u x) z ≤ 1 := hz _ ⟨x, hx, rfl⟩
      change dotProduct x ((realMat ↑u).transpose.mulVec z) ≤ 1
      rwa [dotProduct_transpose_mulVec, dotProduct_comm]
    · rw [← matAction_mul, ← transpose_mul, Units.mul_inv, transpose_one]
      simp [matAction, realMat, Matrix.map_one]
  · rintro ⟨y, hy, rfl⟩ _ ⟨x, hx, rfl⟩
    change dotProduct (matAction ↑u x) (matAction ((↑(u⁻¹) : IMat d).transpose) y) ≤ 1
    rw [dot_eq]
    exact hy x hx

def reflexiveImage {d : ℕ} (u : (IMat d)ˣ) (P : Reflexive d) : Reflexive d :=
  ⟨matAction ↑u '' P.val, latticeImage ↑u P.property.1, by
    change 0 ∈ interior (unitAction u '' P.val)
    rw [← (unitAction u).image_interior]
    refine ⟨0, P.property.2.1, ?_⟩
    change matAction (↑u : IMat d) (0 : Point d) = 0
    simp [matAction],
  polar_matAction u P.val ▸ latticeImage _ P.property.2.2⟩

theorem isolatedImage {d : ℕ} (P Q : Reflexive d)
    (isolated : ∀ R : Reflexive d, R.val ⊆ P.val ∨ P.val ⊆ R.val → R.val = P.val)
    (h : Relation.ReflTransGen NestedRepresentatives P Q) :
    ∃ A : IMat d, IsUnit A ∧ matAction A '' P.val = Q.val := by
  induction h with
  | refl =>
    refine ⟨1, isUnit_one, ?_⟩
    calc
      matAction (1 : IMat d) '' P.val = id '' P.val := by
        apply Set.image_congr
        intro x _
        simp [matAction, realMat, Matrix.map_one]
      _ = P.val := Set.image_id _
  | @tail R S _ hRS ih =>
    obtain ⟨A, ⟨a, rfl⟩, ha⟩ := ih
    obtain ⟨B, ⟨b, rfl⟩, hb⟩ := hRS
    change matAction (↑b : IMat d) '' R.val ⊆ S.val ∨
      S.val ⊆ matAction (↑b : IMat d) '' R.val at hb
    let u : (IMat d)ˣ := b * a
    have hcomp : (fun x : Point d => matAction (↑b : IMat d) (matAction (↑a : IMat d) x)) =
        matAction (↑u : IMat d) :=
      funext fun x => (matAction_mul (↑b : IMat d) (↑a : IMat d) x).symm
    simp only [← ha, Set.image_image, hcomp] at hb
    have cancel (E : Set (Point d)) :
        matAction ↑(u⁻¹) '' (matAction ↑u '' E) = E := by
      rw [Set.image_image]
      exact Set.image_congr (fun x _ => (unitAction u).left_inv x) |>.trans (Set.image_id _)
    have hc : (reflexiveImage u⁻¹ S).val = P.val := by
      apply isolated
      rcases hb with h₁ | h₂
      · right
        have hz := Set.image_mono (f := matAction ↑(u⁻¹)) h₁
        rwa [cancel] at hz
      · left
        have hz := Set.image_mono (f := matAction ↑(u⁻¹)) h₂
        rwa [cancel] at hz
    refine ⟨u, u.isUnit, ?_⟩
    rw [← hc]
    change matAction ↑u '' (matAction ↑(u⁻¹) '' S.val) = S.val
    rw [Set.image_image]
    exact Set.image_congr (fun x _ => (unitAction u).right_inv x) |>.trans (Set.image_id _)

theorem disconnected_of_isolated {d : ℕ} (P Q : Reflexive d)
    (isolated : ∀ R : Reflexive d, R.val ⊆ P.val ∨ P.val ⊆ R.val → R.val = P.val)
    (different : ∀ A : IMat d, IsUnit A → matAction A '' P.val ≠ Q.val) :
    ¬ Relation.ReflTransGen NestedRepresentatives P Q := by
  intro h
  obtain ⟨A, hA, equality⟩ := isolatedImage P Q isolated h
  exact different A hA equality

theorem disconnected_of_minimal_maximal {d : ℕ} (P Q : Reflexive d)
    (minimal : ∀ R : Reflexive d, R.val ⊆ P.val → R.val = P.val)
    (maximal : ∀ R : Reflexive d, P.val ⊆ R.val → R.val = P.val)
    (different : ∀ A : IMat d, IsUnit A → matAction A '' P.val ≠ Q.val) :
    ¬ Relation.ReflTransGen NestedRepresentatives P Q :=
  disconnected_of_isolated P Q (fun R h => h.elim (minimal R) (maximal R)) different

end OMA.S_arxiv_2608_18054

namespace OMA.S_arxiv_2608_18054

theorem not_image_of_latticeCard {d : ℕ} (P Q : Reflexive d)
    (T U : Finset (LatticePoint d))
    (bound : ∀ z : LatticePoint d, (fun i => (z i : ℝ)) ∈ P.val → z ∈ T)
    (points : ∀ z ∈ U, (fun i => (z i : ℝ)) ∈ Q.val)
    (more : T.card < U.card)
    (A : IMat d) (hA : IsUnit A) : matAction A '' P.val ≠ Q.val := by
  classical
  intro same
  obtain ⟨u, rfl⟩ := hA
  let f : LatticePoint d → LatticePoint d := (↑(u⁻¹) : IMat d).mulVec
  have inj : Function.Injective f := by
    intro z w h
    have h' := congrArg (↑u : IMat d).mulVec h
    change (↑u : IMat d).mulVec ((↑(u⁻¹) : IMat d).mulVec z) =
      (↑u : IMat d).mulVec ((↑(u⁻¹) : IMat d).mulVec w) at h'
    simpa only [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] using h'
  have contained : U.image f ⊆ T := by
    intro t ht
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
    apply bound
    have hzQ := points z hz
    rw [← same] at hzQ
    obtain ⟨x, hx, hzx⟩ := hzQ
    have pull : (fun i => ((f z) i : ℝ)) =
        matAction (↑(u⁻¹) : IMat d) (fun i => (z i : ℝ)) := by
      funext i
      exact RingHom.map_mulVec (Int.castRingHom ℝ) (↑(u⁻¹) : IMat d) z i
    rw [pull, ← hzx]
    have cancel : matAction (↑(u⁻¹) : IMat d) (matAction (↑u : IMat d) x) = x :=
      (unitAction u).left_inv x
    rwa [cancel]
  have card := Finset.card_le_card contained
  rw [Finset.card_image_of_injective _ inj] at card
  exact (not_lt_of_ge card) more

end OMA.S_arxiv_2608_18054

namespace ReflexiveIsolation
open OMA.S_arxiv_2608_18054
open scoped BigOperators
open Set

abbrev latticeCast {d : ℕ} (z : LatticePoint d) : Point d := fun i => (z i : ℝ)

def MinimalAtZero {d : ℕ} (P : Set (Point d)) : Prop :=
  ∀ Q : Set (Point d), IsLatticePolytope Q → 0 ∈ interior Q → Q ⊆ P → Q = P

/-- Integer points of the polytope are only its listed vertices and zero.
For each vertex there is a linear functional positive on that vertex and
nonpositive on all the others. -/
def TerminalCertificate {d : ℕ} (P V : Set (Point d)) : Prop :=
  P = convexHull ℝ V ∧
  (∀ z : LatticePoint d, latticeCast z ∈ P → latticeCast z = 0 ∨ latticeCast z ∈ V) ∧
  ∀ v ∈ V, ∃ ℓ : Point d →ₗ[ℝ] ℝ, 0 < ℓ v ∧
    ∀ w ∈ V, w ≠ v → ℓ w ≤ 0

private lemma ray_mem_of_zero_mem_interior {d : ℕ} {Q : Set (Point d)}
    (h0 : (0 : Point d) ∈ interior Q) (v : Point d) :
    ∃ t : ℝ, 0 < t ∧ t • v ∈ Q := by
  obtain ⟨ε,hε,hball⟩ := (Metric.isOpen_iff.mp isOpen_interior) (0 : Point d) h0
  let t : ℝ := ε / (2*(1 + ‖v‖))
  have hd : 0 < (2:ℝ)*(1+‖v‖) := by positivity
  have ht : 0 < t := div_pos hε hd
  have hb : t*‖v‖ < ε := by
    have hc : t*(2*(1+‖v‖)) = ε := div_mul_cancel₀ _ hd.ne'
    have hn := norm_nonneg v
    have hl := mul_lt_mul_of_pos_left (show ‖v‖ < 2*(1+‖v‖) by linarith) ht
    linarith
  refine ⟨t,ht, interior_subset (hball ?_)⟩
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  exact hb

theorem terminal_minimal {d : ℕ} {P V : Set (Point d)}
    (ht : TerminalCertificate P V) : MinimalAtZero P := by
  intro Q hQ hQ0 hQP
  obtain ⟨S,hS⟩ := hQ
  let U : Set (Point d) := (fun z : LatticePoint d => latticeCast z) '' (S : Set (LatticePoint d))
  change Q = convexHull ℝ U at hS
  have hUP : U ⊆ P := by
    intro w hw
    exact hQP (hS.symm ▸ subset_convexHull ℝ _ hw)
  have hVU : V ⊆ U := by
    intro v hv
    by_contra hn
    obtain ⟨ℓ,hvpos,hothers⟩ := ht.2.2 v hv
    have hu : U ⊆ ℓ ⁻¹' Iic 0 := by
      rintro w ⟨z,hz,rfl⟩
      have hm : latticeCast z ∈ U := ⟨z,hz,rfl⟩
      rcases ht.2.1 z (hUP hm) with h0 | hvz
      · change ℓ (latticeCast z) ≤ 0
        simp [h0]
      · exact hothers _ hvz (fun heq => hn (heq ▸ hm))
    have hhalf : Convex ℝ (ℓ ⁻¹' Iic 0) := (convex_Iic (0:ℝ)).linear_preimage ℓ
    have hQhalf : Q ⊆ ℓ ⁻¹' Iic 0 := hS.symm ▸ convexHull_min hu hhalf
    obtain ⟨t,htp,htQ⟩ := ray_mem_of_zero_mem_interior hQ0 v
    have hneg : ℓ (t • v) ≤ 0 := hQhalf htQ
    rw [map_smul, smul_eq_mul] at hneg
    exact (not_lt_of_ge hneg) (mul_pos htp hvpos)
  apply hQP.antisymm
  rw [ht.1,hS]
  exact convexHull_mono hVU

private noncomputable def dotArg {d : ℕ} (y : Point d) : Point d →ₗ[ℝ] ℝ where
  toFun x := ∑ i : Fin d, x i * y i
  map_add' x z := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    congr 1
    funext i
    ring

theorem polar_antitone {d : ℕ} {P Q : Set (Point d)} (h : P ⊆ Q) :
    polar Q ⊆ polar P := fun _ hy _ hx => hy _ (h hx)

theorem subset_bipolar {d : ℕ} (P : Set (Point d)) : P ⊆ polar (polar P) := by
  intro x hx y hy
  have hh := hy x hx
  simpa only [mul_comm] using hh

/-- The polar of every lattice polytope, even a lower-dimensional one, has zero in its interior. -/
theorem zero_mem_interior_of_polar {d : ℕ} {P : Set (Point d)} (hP : IsLatticePolytope P) :
    0 ∈ interior (polar P) := by
  classical
  obtain ⟨S,rfl⟩ := hP
  let M : ℝ := ∑ z ∈ S, ∑ i : Fin d, |(z i : ℝ)|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB : ∀ z ∈ S, ∀ i : Fin d, |(z i : ℝ)| ≤ M := by
    intro z hz i
    exact (Finset.single_le_sum (f := fun j : Fin d => |(z j : ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun u : LatticePoint d => ∑ j : Fin d, |(u j : ℝ)|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hz)
  let T : ℝ := 1 + (d:ℝ)*M
  have hT : 0 < T := by dsimp [T]; positivity
  let ε : ℝ := 1/T
  have hε : 0 < ε := one_div_pos.mpr hT
  have hball : Metric.ball (0 : Point d) ε ⊆
      polar (convexHull ℝ ((fun z : LatticePoint d => latticeCast z) '' (S : Set (LatticePoint d)))) := by
    intro y hy
    have hyn : ‖y‖ < ε := by simpa only [Metric.mem_ball, dist_zero_right] using hy
    have hym : ∀ i : Fin d, |y i| ≤ ‖y‖ := by
      intro i
      rw [← Real.norm_eq_abs]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg y)).1 le_rfl i
    let ℓ := dotArg y
    have hc : Convex ℝ (ℓ ⁻¹' Iic 1) := (convex_Iic (1:ℝ)).linear_preimage ℓ
    have hS : (fun z : LatticePoint d => latticeCast z) '' (S : Set (LatticePoint d)) ⊆ ℓ ⁻¹' Iic 1 := by
      rintro y' ⟨z,hz,rfl⟩
      change (∑ i : Fin d, (z i : ℝ)*y i) ≤ 1
      have hprod i : (z i : ℝ)*y i ≤ M*‖y‖ := by
        calc
          _ ≤ |(z i : ℝ)*y i| := le_abs_self _
          _ = |(z i : ℝ)| * |y i| := abs_mul _ _
          _ ≤ _ := mul_le_mul (hB z hz i) (hym i) (abs_nonneg _) hM
      calc
        _ ≤ ∑ _i : Fin d, M*‖y‖ := Finset.sum_le_sum (fun i _ => hprod i)
        _ = ((d:ℝ)*M)*‖y‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        _ ≤ T*‖y‖ := by
          exact mul_le_mul_of_nonneg_right (by dsimp [T]; linarith) (norm_nonneg y)
        _ ≤ 1 := by
          have h := mul_le_mul_of_nonneg_left hyn.le hT.le
          have he : T*ε = 1 := by dsimp [ε]; field_simp [hT.ne']
          exact h.trans_eq he
    intro x hx
    exact convexHull_min hS hc hx
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Metric.ball_mem_nhds _ hε) hball)

theorem min_of_terminal {d : ℕ} {P : Reflexive d} {V : Set (Point d)}
    (hp : TerminalCertificate P.val V) :
    ∀ Q : Reflexive d, Q.val ⊆ P.val → Q.val = P.val :=
  fun Q h => terminal_minimal hp Q.val Q.property.1 Q.property.2.1 h

theorem max_of_polar_terminal {d : ℕ} {P : Reflexive d} {V : Set (Point d)}
    (hpol : TerminalCertificate (polar P.val) V) (hbi : polar (polar P.val) = P.val) :
    ∀ Q : Reflexive d, P.val ⊆ Q.val → Q.val = P.val := by
  intro Q hPQ
  have hsub := polar_antitone hPQ
  have hin : 0 ∈ interior (polar Q.val) := zero_mem_interior_of_polar Q.property.1
  have hEq := terminal_minimal hpol (polar Q.val) Q.property.2.2 hin hsub
  have hQP := subset_bipolar Q.val
  rw [hEq,hbi] at hQP
  exact hQP.antisymm hPQ
end ReflexiveIsolation

namespace ReflexiveAssembly
open OMA.S_arxiv_2608_18054 ReflexiveIsolation
open Set
open scoped BigOperators

abbrev D := 30
abbrev V := Point D
abbrev S := ReflexiveSimplex.simplex D
abbrev U := ReflexiveSimplex.dualSimplex D
abbrev vp := ReflexiveSimplex.primalVert (d := D)
abbrev vd := ReflexiveSimplex.dualVert (d := D)

theorem pair_vert (a b : Option (Fin D)) :
    ReflexiveLattice.stdDot (vp a) (vd b) = if a = b then -30 else 1 := by
  classical
  change ReflexiveSimplex.dot (vp a) (vd b) = _
  cases a with
  | none =>
    change ReflexiveSimplex.dot (fun _ => -1) (vd b) = _
    rw [ReflexiveSimplex.dot_minus_ones]
    cases b with
    | none => simp [ReflexiveSimplex.dualVert, D]
    | some j =>
      have h : (∑ i : Fin D, vd (some j) i) = -1 := by
        change (∑ i : Fin D, ((1:ℝ) - ((D:ℝ)+1)*ReflexiveSimplex.basis j i)) = -1
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ReflexiveSimplex.sum_basis]
        simp [D]
      simp [h]
  | some i =>
    change ReflexiveSimplex.dot (ReflexiveSimplex.basis i) (vd b) = _
    rw [ReflexiveSimplex.dot_basis]
    cases b with
    | none => simp [ReflexiveSimplex.dualVert]
    | some j =>
      by_cases h : j = i
      · subst j; norm_num [ReflexiveSimplex.dualVert, ReflexiveSimplex.basis, D]
      · simp [ReflexiveSimplex.dualVert, ReflexiveSimplex.basis, h, Ne.symm h]

theorem pair_sym (x y : V) : ReflexiveLattice.stdDot x y = ReflexiveLattice.stdDot y x := by
  simp only [ReflexiveLattice.stdDot_apply, mul_comm]

private theorem image_hull (e : V ≃ₗ[ℝ] V) (v : Option (Fin D) → V) :
    e '' convexHull ℝ (range v) = convexHull ℝ (range (fun i => e (v i))) := by
  change e.toLinearMap '' convexHull ℝ _ = _
  rw [LinearMap.image_convexHull]
  congr 1
  ext x
  constructor
  · rintro ⟨y,⟨i,rfl⟩,rfl⟩; exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩; exact ⟨v i,⟨i,rfl⟩,rfl⟩

theorem integer_hull_image (e : V ≃ₗ[ℝ] V) (v : Option (Fin D) → V)
    (hv : ∀ i, ReflexiveLattice.integerPt (e (v i))) :
    IsLatticePolytope (e '' convexHull ℝ (range v)) := by
  classical
  choose w hw using hv
  refine ⟨Finset.univ.image w, ?_⟩
  rw [image_hull]
  congr 1
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨w i,⟨i,rfl⟩,hw i⟩
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,(hw i).symm⟩

theorem origin_image (e : V ≃ₗ[ℝ] V) {P : Set V} (h : 0 ∈ interior P) :
    0 ∈ interior (e '' P) := by
  exact (ReflexiveLattice.zero_mem_interior_image_iff e P).mpr h

theorem terminal_image (e : V ≃ₗ[ℝ] V) (v : Option (Fin D) → V)
    (sep : ∀ i, ∃ l : V →ₗ[ℝ] ℝ, 0 < l (v i) ∧ ∀ j, j ≠ i → l (v j) ≤ 0)
    (grid : ∀ z : LatticePoint D, latticeCast z ∈ e '' convexHull ℝ (range v) →
      latticeCast z = 0 ∨ latticeCast z ∈ range (fun i => e (v i))) :
    TerminalCertificate (e '' convexHull ℝ (range v)) (range (fun i => e (v i))) := by
  refine ⟨image_hull e v,grid,?_⟩
  rintro y ⟨i,rfl⟩
  obtain ⟨l,hp,hn⟩ := sep i
  refine ⟨l.comp e.symm.toLinearMap, ?_, ?_⟩
  · simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using hp
  · rintro z ⟨j,rfl⟩ hj
    have hj' : j ≠ i := fun he => hj (congrArg (fun a => e (v a)) he)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using hn j hj'

theorem sep_primal (i : Option (Fin D)) :
    ∃ l : V →ₗ[ℝ] ℝ, 0 < l (vp i) ∧ ∀ j, j ≠ i → l (vp j) ≤ 0 := by
  let l : V →ₗ[ℝ] ℝ := - (ReflexiveLattice.stdDot (vd i))
  refine ⟨l, ?_, ?_⟩
  · change 0 < -ReflexiveLattice.stdDot (vd i) (vp i)
    rw [pair_sym, pair_vert, if_pos rfl]
    norm_num
  · intro j hj
    change -ReflexiveLattice.stdDot (vd i) (vp j) ≤ 0
    rw [pair_sym, pair_vert, if_neg hj]
    norm_num

theorem sep_dual (i : Option (Fin D)) :
    ∃ l : V →ₗ[ℝ] ℝ, 0 < l (vd i) ∧ ∀ j, j ≠ i → l (vd j) ≤ 0 := by
  let l : V →ₗ[ℝ] ℝ := - (ReflexiveLattice.stdDot (vp i))
  refine ⟨l, ?_, ?_⟩
  · change 0 < -ReflexiveLattice.stdDot (vp i) (vd i)
    rw [pair_vert, if_pos rfl]
    norm_num
  · intro j hj
    change -ReflexiveLattice.stdDot (vp i) (vd j) ≤ 0
    rw [pair_vert, if_neg (Ne.symm hj)]
    norm_num

theorem pullback_bipolar (e : V ≃ₗ[ℝ] V) (P : Set V)
    (h : polar (polar P) = P) :
    polar (polar (e.symm '' P)) = e.symm '' P := by
  let f := ReflexiveLattice.dualEquiv e ReflexiveLattice.stdDot ReflexiveLattice.stdDot_sep
  have hf : f '' polar P = polar (e.symm '' P) := ReflexiveLattice.stdPolar_transport e P
  rw [← hf]
  ext x
  constructor
  · intro hx
    refine ⟨e x, ?_, e.symm_apply_apply x⟩
    rw [← h]
    intro y hy
    have hxy := hx (f y) ⟨y,hy,rfl⟩
    change ReflexiveLattice.stdDot (f y) x ≤ 1 at hxy
    change ReflexiveLattice.stdDot y (e x) ≤ 1
    rw [pair_sym y]
    have hpair := ReflexiveLattice.primal_dual_pair e ReflexiveLattice.stdDot ReflexiveLattice.stdDot_sep (e x) y
    have hpair' : ReflexiveLattice.stdDot x (f y) = ReflexiveLattice.stdDot (e x) y := by
      simpa only [f, ReflexiveLattice.stdDot_apply, LinearEquiv.symm_apply_apply] using hpair
    rwa [← hpair', pair_sym x]
  · intro hx
    rw [hf]
    exact subset_bipolar (e.symm '' P) hx
end ReflexiveAssembly

namespace ReflexiveFinish
open OMA.S_arxiv_2608_18054 ReflexiveIsolation ReflexiveAssembly
open Set

noncomputable abbrev conjugate (e : V ≃ₗ[ℝ] V) : V ≃ₗ[ℝ] V :=
  ReflexiveLattice.dualEquiv e ReflexiveLattice.stdDot ReflexiveLattice.stdDot_sep

theorem polar_image (e : V ≃ₗ[ℝ] V) : polar (e.symm '' S) = conjugate e '' U := by
  have h : conjugate e '' polar S = polar (e.symm '' S) :=
    ReflexiveLattice.stdPolar_transport e S
  change conjugate e '' ReflexiveSimplex.polar S = _ at h
  rw [ReflexiveSimplex.polar_simplex] at h
  exact h.symm

noncomputable def isolated (e : V ≃ₗ[ℝ] V)
    (hv : ∀ i, ReflexiveLattice.integerPt (e.symm (vp i)))
    (hw : ∀ i, ReflexiveLattice.integerPt (conjugate e (vd i))) : Reflexive D :=
  ⟨e.symm '' S, integer_hull_image e.symm vp hv,
    origin_image e.symm (ReflexiveSimplex.zero_interior D), by
    rw [polar_image]; exact integer_hull_image (conjugate e) vd hw⟩

theorem grid_transport (e : V ≃ₗ[ℝ] V) (v : Option (Fin D) → V)
    (h : ∀ x ∈ convexHull ℝ (range v), ReflexiveLattice.integerPt (e x) →
      x = 0 ∨ x ∈ range v) :
    ∀ z : LatticePoint D, latticeCast z ∈ e '' convexHull ℝ (range v) →
      latticeCast z = 0 ∨ latticeCast z ∈ range (fun i => e (v i)) := by
  rintro z ⟨x,hx,he⟩
  have hi : ReflexiveLattice.integerPt (e x) := ⟨z,he.symm⟩
  rcases h x hx hi with rfl | ⟨i,rfl⟩
  · exact Or.inl (he.symm.trans e.map_zero)
  · exact Or.inr ⟨i,he⟩

theorem lattice_upper (e : V ≃ₗ[ℝ] V)
    (hv : ∀ i, ReflexiveLattice.integerPt (e.symm (vp i)))
    (grid : ∀ z : LatticePoint D, latticeCast z ∈ e.symm '' S →
      latticeCast z = 0 ∨ latticeCast z ∈ range (fun i => e.symm (vp i))) :
    ∃ F : Finset (LatticePoint D), F.card ≤ 32 ∧
      ∀ z : LatticePoint D, latticeCast z ∈ e.symm '' S → z ∈ F := by
  classical
  choose w he using hv
  refine ⟨insert 0 (Finset.univ.image w), ?_, ?_⟩
  · have hc := Finset.card_insert_le 0 (Finset.univ.image w)
    have hb : (Finset.univ.image w).card ≤ 31 := by
      simpa [D] using (Finset.card_image_le (s := (Finset.univ : Finset (Option (Fin D)))) (f := w))
    omega
  · intro z hz
    rcases grid z hz with h0 | ⟨i,hi⟩
    · have hz0 : z = 0 := by
        apply ReflexiveLattice.castVec_injective D
        rw [map_zero]
        exact h0
      simp [hz0]
    · have hz' : w i = z := ReflexiveLattice.castVec_injective D ((he i).trans hi)
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,hz'⟩)

theorem not_connected (e : V ≃ₗ[ℝ] V)
    (hv : ∀ i, ReflexiveLattice.integerPt (e.symm (vp i)))
    (hw : ∀ i, ReflexiveLattice.integerPt (conjugate e (vd i)))
    (hp : ∀ x ∈ S, ReflexiveLattice.integerPt (e.symm x) →
      x = 0 ∨ x ∈ range vp)
    (hd : ∀ y ∈ U, ReflexiveLattice.integerPt (conjugate e y) →
      y = 0 ∨ y ∈ range vd) :
    ¬ (∀ d : ℕ, 1 ≤ d → ∀ P Q : Reflexive d, Relation.ReflTransGen NestedRepresentatives P Q) := by
  let P := isolated e hv hw
  let Q := ReflexiveSimplex.dualReflexive D
  have gp := grid_transport e.symm vp hp
  have gd := grid_transport (conjugate e) vd hd
  have tP : TerminalCertificate P.val (range (fun i => e.symm (vp i))) :=
    terminal_image e.symm vp sep_primal gp
  have tQ : TerminalCertificate (polar P.val) (range (fun i => conjugate e (vd i))) := by
    change TerminalCertificate (polar (e.symm '' S)) _
    rw [polar_image]
    exact terminal_image (conjugate e) vd sep_dual gd
  have hb : polar (polar P.val) = P.val :=
    pullback_bipolar e S (ReflexiveSimplex.bipolar_simplex D)
  obtain ⟨F,hF,allF⟩ := lattice_upper e hv gp
  obtain ⟨G,hG,allG⟩ := ReflexiveSimplex.dual_has_many_lattice_points
    (d := D) (0 : Fin D) (1 : Fin D) (by decide)
  have cFG : F.card < G.card := by dsimp [D] at hG; omega
  have n := disconnected_of_minimal_maximal P Q (min_of_terminal tP)
    (max_of_polar_terminal tQ hb) (not_image_of_latticeCard P Q F G allF allG cFG)
  exact fun h => n (h D (by decide) P Q)

end ReflexiveFinish

namespace ReflexiveResolve
open OMA.S_arxiv_2608_18054 ReflexiveAssembly ReflexiveLattice ReflexiveFinish
open Set
open scoped BigOperators

theorem refutation :
    ¬ (∀ d : ℕ, 1 ≤ d → ∀ P Q : Reflexive d,
      Relation.ReflTransGen NestedRepresentatives P Q) := by
  obtain ⟨M,hM,hD⟩ := ReflexiveGrid.choose_matrix
  let e := intermediateEquiv M
  apply not_connected e
  · intro i
    apply (scaled_iff_integerPt M _).mp
    apply scaled_of_integerPt M
    exact ⟨ReflexiveSimplex.primalInt i, ReflexiveSimplex.cast_primalInt i⟩
  · intro i
    apply (dual_scaledLattice_iff_coord (Lambda M) 31 (by decide)
      (lambda_mem_of_standard M) _).mp
    intro z
    have h := dual_generator_integral M i z
    norm_num [vd, ReflexiveSimplex.dualVert, ReflexiveSimplex.basis, D] at h ⊢
    exact h
  · intro x hx hix
    have hR : x ∈ primalRegion := by
      apply hull_subset_primalRegion
      rwa [primalVertex_range]
    have h := primal_terminal_raw M (fun a ha hr => hM ⟨a,ha⟩ hr)
      x hR ((scaled_iff_integerPt M _).mpr hix)
    rwa [primalVertex_range] at h
  · intro y hy hiy
    have hyn := (dual_scaledLattice_iff_coord (Lambda M) 31 (by decide)
      (lambda_mem_of_standard M) _).mpr hiy
    have hpairs : ReflexiveDualGrid.pairsIntegral M y := by
      intro b hb
      obtain ⟨m,hm⟩ := hyn ⟨b,hb⟩
      exact ⟨m,hm.symm⟩
    have hpol : y ∈ ReflexiveSimplex.polar S := by
      rwa [ReflexiveSimplex.polar_simplex]
    obtain ⟨hone,hsum⟩ := (ReflexiveSimplex.polar_simplex_iff y).mp hpol
    rcases ReflexiveDualGrid.dual_terminal M hD y hpairs hone hsum with h | h | ⟨i,h⟩
    · exact Or.inl h
    · right
      refine ⟨none, ?_⟩
      change (fun _ : Fin D => (1:ℝ) - ((D:ℝ)+1)*0) = y
      simp only [mul_zero, sub_zero]
      exact h.symm
    · right
      refine ⟨some i, ?_⟩
      ext j
      rw [h]
      by_cases he : i = j
      · subst j
        norm_num [vd, ReflexiveSimplex.dualVert, ReflexiveSimplex.basis, D]
      · have hn := Ne.symm he
        simp [vd, ReflexiveSimplex.dualVert, ReflexiveSimplex.basis, D, he, hn]

end ReflexiveResolve

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2608_18054.main) :=
  ReflexiveResolve.refutation
