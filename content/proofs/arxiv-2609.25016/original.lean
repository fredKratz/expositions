/-
Own candidate refutation of the arbitrary-domain Nielsen–Soelberg question.
The argument completes a nonsingular bilinear F3 table to an associative domain.
Packed-integer LU certificates verify finite nonsingularity in the kernel.
Group words and certificates: Moe Tabei, arXiv2607.19687v3 (unrefereed).
Question: Moe Tabei, arXiv2609.25016, Question3.1 (unrefereed).
Presentations: Nielsen–Soelberg, Journal of Algebra and Its Applications,
DOI10.1142/S0219498825500501 (refereed).
Motivation: @betaww, note29Nov19:35 and PR114406.
Registered definitions: @AkiRA-COM-FP, PR81067.
No external Lean proof code or same-target proof copied.
-/
import OMAStatements.S_arxiv_2609_25016
import Mathlib.Algebra.Ring.ULift
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype
import Mathlib.Algebra.FreeMonoid.UniqueProds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.List.Indexes
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.List.Range


/-!
An associative operator algebra for a bilinear table with no overlapping AB
relations. This is generic infrastructure for the own arxiv2609.25016 attempt,
not a proof of that root. No nonsingularity hypothesis is assumed in this file.
-/

namespace D6.NSNormal

open scoped BigOperators

inductive Letter (A B C : Type*) where
  | a : A → Letter A B C
  | b : B → Letter A B C
  | c : C → Letter A B C
  deriving DecidableEq, Fintype

abbrev Word (A B C : Type*) := List (Letter A B C)
abbrev Space (F A B C : Type*) [Zero F] := Word A B C →₀ F

variable {F A B C : Type*} [Field F] [Fintype C]

noncomputable section

def basis (w : Word A B C) : Space F A B C := Finsupp.single w 1

def actWord (β : A → B → C → F) :
    Letter A B C → Word A B C → Space F A B C
  | .a i, .b j :: tail => ∑ k : C, β i j k • basis (.c k :: tail)
  | t, w => basis (t :: w)

def letterMap (β : A → B → C → F) (t : Letter A B C) :
    Module.End F (Space F A B C) :=
  Finsupp.linearCombination F (actWord β t)

mutual
@[simp] theorem letterMap_basis (β : A → B → C → F)
    (t : Letter A B C) (w : Word A B C) :
    letterMap β t (basis w) = actWord β t w := by
  classical
  simp [-Finsupp.single_mul, letterMap, basis]
private theorem nsSync0 : True := True.intro
end

def wordMap (β : A → B → C → F) : Word A B C → Module.End F (Space F A B C)
  | [] => 1
  | t :: w => letterMap β t * wordMap β w

mutual
theorem wordMap_append (β : A → B → C → F) (u v : Word A B C) :
    wordMap β (u ++ v) = wordMap β u * wordMap β v := by
  induction u with
  | nil => simp [-Finsupp.single_mul, wordMap]
  | cons t u ih => simp [-Finsupp.single_mul, wordMap, ih, mul_assoc]
private theorem nsSync1 : True := True.intro
end

mutual
theorem letter_relation (β : A → B → C → F) (i : A) (j : B) :
    letterMap β (.a i) * letterMap β (.b j) =
      ∑ k : C, β i j k • letterMap β (.c k) := by
  classical
  apply Finsupp.lhom_ext
  intro w r
  simp [-Finsupp.single_mul, Module.End.mul_apply, letterMap, actWord, basis,
    Finset.smul_sum, smul_smul, mul_comm]
private theorem nsSync2 : True := True.intro
end

def Good : Letter A B C → Letter A B C → Prop
  | .a _, .b _ => False
  | _, _ => True

def Normal (w : Word A B C) : Prop := w.IsChain Good

mutual
@[simp] theorem normal_nil : Normal ([] : Word A B C) := .nil
private theorem nsSync3 : True := True.intro
end

mutual
@[simp] theorem normal_singleton (t : Letter A B C) : Normal [t] := .singleton t
private theorem nsSync4 : True := True.intro
end

mutual
theorem normal_tail {t : Letter A B C} {w : Word A B C}
    (h : Normal (t :: w)) : Normal w := h.tail
private theorem nsSync5 : True := True.intro
end

mutual
theorem normal_b_cons (j : B) {w : Word A B C} (h : Normal w) :
    Normal (.b j :: w) := by
  cases w with
  | nil => exact normal_singleton _
  | cons t tail => simpa [-Finsupp.single_mul, Normal, List.isChain_cons_cons, Good] using h
private theorem nsSync6 : True := True.intro
end

mutual
theorem normal_c_cons (k : C) {w : Word A B C} (h : Normal w) :
    Normal (.c k :: w) := by
  cases w with
  | nil => exact normal_singleton _
  | cons t tail => simpa [-Finsupp.single_mul, Normal, List.isChain_cons_cons, Good] using h
private theorem nsSync7 : True := True.intro
end

mutual
theorem wordMap_empty (β : A → B → C → F) :
    ∀ w : Word A B C, Normal w → wordMap β w (basis []) = basis w := by
  intro w
  induction w with
  | nil => intro h; simp [-Finsupp.single_mul, wordMap]
  | cons t w ih =>
      intro h
      rw [wordMap, Module.End.mul_apply, ih (normal_tail h), letterMap_basis]
      cases t <;> cases w with
      | nil => rfl
      | cons s tail =>
          cases s <;> simp_all [-Finsupp.single_mul, Normal, List.isChain_cons_cons, Good, actWord]
private theorem nsSync8 : True := True.intro
end

def evaluateEmpty : Module.End F (Space F A B C) →ₗ[F] Space F A B C where
  toFun T := T (basis [])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rebuild (β : A → B → C → F) :
    Space F A B C →ₗ[F] Module.End F (Space F A B C) :=
  Finsupp.linearCombination F (wordMap β)

mutual
theorem rebuild_empty_word (β : A → B → C → F)
    (w : Word A B C) (h : Normal w) :
    rebuild β (evaluateEmpty (wordMap β w)) = wordMap β w := by
  rw [show evaluateEmpty (wordMap β w) = basis w from wordMap_empty β w h]
  simp [-Finsupp.single_mul, rebuild, basis]
private theorem nsSync9 : True := True.intro
end

def normalSpan (β : A → B → C → F) :
    Submodule F (Module.End F (Space F A B C)) :=
  Submodule.span F {T | ∃ w : Word A B C, Normal w ∧ T = wordMap β w}

mutual
theorem wordMap_mem (β : A → B → C → F) (w : Word A B C) (h : Normal w) :
    wordMap β w ∈ normalSpan β :=
  Submodule.subset_span ⟨w, h, rfl⟩
private theorem nsSync10 : True := True.intro
end

mutual
theorem letter_word_mem (β : A → B → C → F) (t : Letter A B C)
    (w : Word A B C) (hw : Normal w) :
    letterMap β t * wordMap β w ∈ normalSpan β := by
  classical
  cases t with
  | a i =>
      cases w with
      | nil => simpa [-Finsupp.single_mul, wordMap] using wordMap_mem β [.a i] (normal_singleton _)
      | cons s tail =>
          cases s with
          | a j =>
              exact wordMap_mem β (.a i :: .a j :: tail) (by
                simpa [-Finsupp.single_mul, Normal, List.isChain_cons_cons, Good] using hw)
          | c k =>
              exact wordMap_mem β (.a i :: .c k :: tail) (by
                simpa [-Finsupp.single_mul, Normal, List.isChain_cons_cons, Good] using hw)
          | b j =>
              rw [wordMap, ← mul_assoc, letter_relation, Finset.sum_mul]
              refine Submodule.sum_mem _ fun k _ => ?_
              rw [smul_mul_assoc]
              exact Submodule.smul_mem _ _ (wordMap_mem β _ (normal_c_cons k (normal_tail hw)))
  | b j =>
      exact wordMap_mem β _ (normal_b_cons j hw)
  | c k =>
      exact wordMap_mem β _ (normal_c_cons k hw)
private theorem nsSync11 : True := True.intro
end

mutual
theorem letter_mul_mem (β : A → B → C → F) (t : Letter A B C)
    (T : Module.End F (Space F A B C)) (hT : T ∈ normalSpan β) :
    letterMap β t * T ∈ normalSpan β := by
  induction hT using Submodule.span_induction with
  | mem T hT =>
      obtain ⟨w, hw, rfl⟩ := hT
      exact letter_word_mem β t w hw
  | zero => simpa using (normalSpan β).zero_mem
  | add T U hT hU ihT ihU => simpa [-Finsupp.single_mul, mul_add] using (normalSpan β).add_mem ihT ihU
  | smul r T hT ih => simpa [-Finsupp.single_mul, mul_smul_comm] using (normalSpan β).smul_mem r ih
private theorem nsSync12 : True := True.intro
end

mutual
theorem word_mul_mem (β : A → B → C → F) (w : Word A B C)
    (T : Module.End F (Space F A B C)) (hT : T ∈ normalSpan β) :
    wordMap β w * T ∈ normalSpan β := by
  induction w with
  | nil => simpa [-Finsupp.single_mul, wordMap] using hT
  | cons t w ih =>
      simpa [-Finsupp.single_mul, wordMap, mul_assoc] using letter_mul_mem β t _ ih
private theorem nsSync13 : True := True.intro
end

mutual
theorem normalSpan_mul_mem (β : A → B → C → F)
    (T U : Module.End F (Space F A B C))
    (hT : T ∈ normalSpan β) (hU : U ∈ normalSpan β) : T * U ∈ normalSpan β := by
  induction hT using Submodule.span_induction with
  | mem T hT =>
      obtain ⟨w, hw, rfl⟩ := hT
      exact word_mul_mem β w U hU
  | zero => simpa using (normalSpan β).zero_mem
  | add T V hT hV ihT ihV => simpa [-Finsupp.single_mul, add_mul] using (normalSpan β).add_mem ihT ihV
  | smul r T hT ih => simpa [-Finsupp.single_mul, smul_mul_assoc] using (normalSpan β).smul_mem r ih
private theorem nsSync14 : True := True.intro
end

def algebra (β : A → B → C → F) : Subalgebra F (Module.End F (Space F A B C)) :=
  (normalSpan β).toSubalgebra (wordMap_mem β [] normal_nil) (normalSpan_mul_mem β)

instance algebraRing (β : A → B → C → F) : Ring (algebra β) :=
  Subalgebra.toRing (R := F) (A := Module.End F (Space F A B C)) (algebra β)

mutual
theorem rebuild_evaluate (β : A → B → C → F)
    (T : Module.End F (Space F A B C)) (hT : T ∈ normalSpan β) :
    rebuild β (evaluateEmpty T) = T := by
  induction hT using Submodule.span_induction with
  | mem T hT =>
      obtain ⟨w, hw, rfl⟩ := hT
      exact rebuild_empty_word β w hw
  | zero => simp
  | add T U hT hU ihT ihU => simp [-Finsupp.single_mul, map_add, ihT, ihU]
  | smul r T hT ih => simp [-Finsupp.single_mul, map_smul, ih]
private theorem nsSync15 : True := True.intro
end

mutual
theorem evaluate_injective (β : A → B → C → F) :
    Function.Injective (fun T : algebra β => evaluateEmpty (T : Module.End F (Space F A B C))) := by
  intro T U h
  change evaluateEmpty (T : Module.End F (Space F A B C)) =
    evaluateEmpty (U : Module.End F (Space F A B C)) at h
  apply Subtype.ext
  rw [← rebuild_evaluate β T T.property, ← rebuild_evaluate β U U.property, h]
private theorem nsSync16 : True := True.intro
end

def normalSpace : Submodule F (Space F A B C) :=
  Finsupp.supported F F {w | Normal w}

mutual
theorem basis_mem_normalSpace (w : Word A B C) (hw : Normal w) :
    basis w ∈ normalSpace (F := F) := Finsupp.single_mem_supported F 1 hw
private theorem nsSync17 : True := True.intro
end

mutual
theorem evaluate_mem_normalSpace (β : A → B → C → F)
    (T : Module.End F (Space F A B C)) (hT : T ∈ normalSpan β) :
    evaluateEmpty T ∈ normalSpace (F := F) := by
  induction hT using Submodule.span_induction with
  | mem T hT =>
      obtain ⟨w, hw, rfl⟩ := hT
      change wordMap β w (basis []) ∈ normalSpace
      rw [wordMap_empty β w hw]
      exact basis_mem_normalSpace w hw
  | zero => simpa using (normalSpace (F := F) (A := A) (B := B) (C := C)).zero_mem
  | add T U hT hU ihT ihU => simpa using (normalSpace (F := F)).add_mem ihT ihU
  | smul r T hT ih => simpa using (normalSpace (F := F)).smul_mem r ih
private theorem nsSync18 : True := True.intro
end

def tile : Letter A B C → List Bool
  | .a _ => [false]
  | .b _ => [true]
  | .c _ => [false, true]

def pattern : Word A B C → List Bool
  | [] => []
  | t :: w => tile t ++ pattern w

mutual
theorem pattern_append (u v : Word A B C) :
    pattern (u ++ v) = pattern u ++ pattern v := by
  induction u with
  | nil => rfl
  | cons t u ih => simp [-Finsupp.single_mul, pattern, ih, List.append_assoc]
private theorem nsSync19 : True := True.intro
end

mutual
@[simp] theorem pattern_eq_nil (w : Word A B C) : pattern w = [] ↔ w = [] := by
  cases w with
  | nil => simp [-Finsupp.single_mul, pattern]
  | cons t w => cases t <;> simp [-Finsupp.single_mul, pattern, tile]
private theorem nsSync20 : True := True.intro
end

def headTag : Word A B C → Nat
  | [] => 0
  | .a _ :: _ => 1
  | .b _ :: _ => 2
  | .c _ :: _ => 3

mutual
theorem starts_b_of_pattern {w : Word A B C} {p : List Bool}
    (h : pattern w = true :: p) : ∃ j tail, w = .b j :: tail := by
  cases w with
  | nil => simp [-Finsupp.single_mul, pattern] at h
  | cons t w =>
      cases t with
      | a i => simp [-Finsupp.single_mul, pattern, tile] at h
      | b j => exact ⟨j, w, rfl⟩
      | c k => simp [-Finsupp.single_mul, pattern, tile] at h
private theorem nsSync21 : True := True.intro
end

mutual
theorem same_headTag {u v : Word A B C} (hu : Normal u) (hv : Normal v)
    (h : pattern u = pattern v) : headTag u = headTag v := by
  cases u with
  | nil =>
      have he : v = [] := (pattern_eq_nil v).mp h.symm
      simp [-Finsupp.single_mul, he, headTag]
  | cons t u =>
      cases v with
      | nil =>
          have he : t :: u = [] := (pattern_eq_nil _).mp h
          cases he
      | cons s v =>
          cases t with
          | b j => cases s <;> simp_all [-Finsupp.single_mul, pattern, tile, headTag]
          | a i =>
              cases s with
              | a j => rfl
              | b j => simp [-Finsupp.single_mul, pattern, tile] at h
              | c k =>
                  have ht : pattern u = true :: pattern v := (List.cons.inj h).2
                  obtain ⟨j, w, rfl⟩ := starts_b_of_pattern ht
                  simp [-Finsupp.single_mul, Normal, List.isChain_cons_cons, Good] at hu
          | c k =>
              cases s with
              | c l => rfl
              | b j => simp [-Finsupp.single_mul, pattern, tile] at h
              | a i =>
                  have ht : pattern v = true :: pattern u := (List.cons.inj h.symm).2
                  obtain ⟨j, w, rfl⟩ := starts_b_of_pattern ht
                  simp [-Finsupp.single_mul, Normal, List.isChain_cons_cons, Good] at hv
private theorem nsSync22 : True := True.intro
end

def prepend (t : Letter A B C) : Space F A B C →ₗ[F] Space F A B C :=
  Finsupp.lmapDomain F F (List.cons t)

def tailPart (t : Letter A B C) : Space F A B C →ₗ[F] Space F A B C :=
  Finsupp.lcomapDomain (List.cons t) (fun _ _ h => (List.cons.inj h).2)

mutual
@[simp] theorem tailPart_apply (t : Letter A B C) (f : Space F A B C) (w : Word A B C) :
    tailPart t f w = f (t :: w) := rfl
private theorem nsSync23 : True := True.intro
end

mutual
@[simp] theorem prepend_apply_nil (t : Letter A B C) (f : Space F A B C) :
    prepend t f [] = 0 := by
  exact Finsupp.mapDomain_of_notMem_range f [] (by simp)
private theorem nsSync24 : True := True.intro
end

mutual
@[simp] theorem prepend_apply_cons [DecidableEq (Letter A B C)] (t s : Letter A B C) (f : Space F A B C)
    (w : Word A B C) : prepend t f (s :: w) = if t = s then f w else 0 := by
  classical
  by_cases h : t = s
  · subst s
    simp [-Finsupp.single_mul, prepend, Finsupp.mapDomain_apply]
  · rw [if_neg h]
    exact Finsupp.mapDomain_of_notMem_range f (s :: w) (by simpa using h)
private theorem nsSync25 : True := True.intro
end

mutual
theorem rebuild_prepend (β : A → B → C → F) (t : Letter A B C)
    (f : Space F A B C) : rebuild β (prepend t f) = letterMap β t * rebuild β f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g ihf ihg => simp [-Finsupp.single_mul, map_add, ihf, ihg, mul_add]
  | single w r => simp [-Finsupp.single_mul, prepend, rebuild, Finsupp.mapDomain_single, wordMap, mul_smul_comm]
private theorem nsSync26 : True := True.intro
end

def Homogeneous (f : Space F A B C) (p : List Bool) : Prop :=
  ∀ w, f w ≠ 0 → pattern w = p

mutual
theorem tailPart_normal (t : Letter A B C) {f : Space F A B C}
    (hf : f ∈ normalSpace (F := F)) : tailPart t f ∈ normalSpace (F := F) := by
  intro w hw
  apply normal_tail
  exact hf (Finsupp.mem_support_iff.mpr (by simpa using Finsupp.mem_support_iff.mp hw))
private theorem nsSync27 : True := True.intro
end

mutual
theorem tailPart_homogeneous (t : Letter A B C) {f : Space F A B C} {p : List Bool}
    (hf : Homogeneous f (tile t ++ p)) : Homogeneous (tailPart t f) p := by
  intro w hw
  have h := hf (t :: w) hw
  exact List.append_cancel_left h
private theorem nsSync28 : True := True.intro
end

variable [Fintype A] [Fintype B]

mutual
theorem decompose_heads (f : Space F A B C) :
    f = f [] • basis [] + ∑ t : Letter A B C, prepend t (tailPart t f) := by
  classical
  ext w
  cases w with
  | nil => simp [-Finsupp.single_mul, basis]
  | cons t w => simp [-Finsupp.single_mul, basis, Finset.sum_apply, prepend_apply_cons]
private theorem nsSync29 : True := True.intro
end

def nonBPart : Space F A B C →ₗ[F] Space F A B C where
  toFun f := f.filter (fun w => headTag w ≠ 2)
  map_add' f g := by ext w; simp [-Finsupp.single_mul, Finsupp.filter_apply]
  map_smul' r f := by ext w; simp [-Finsupp.single_mul, Finsupp.filter_apply]

mutual
@[simp] theorem nonBPart_apply (f : Space F A B C) (w : Word A B C) :
    nonBPart f w = if headTag w ≠ 2 then f w else 0 := rfl
private theorem nsSync30 : True := True.intro
end

mutual
theorem letterMap_b (β : A → B → C → F) (j : B) :
    letterMap β (.b j) = prepend (.b j) := by
  classical
  apply Finsupp.lhom_ext
  intro w r
  simp [-Finsupp.single_mul, letterMap, prepend, basis, actWord]
private theorem nsSync31 : True := True.intro
end

mutual
theorem letterMap_c (β : A → B → C → F) (k : C) :
    letterMap β (.c k) = prepend (.c k) := by
  classical
  apply Finsupp.lhom_ext
  intro w r
  simp [-Finsupp.single_mul, letterMap, prepend, basis, actWord]
private theorem nsSync32 : True := True.intro
end

mutual
@[simp] theorem prepend_single (t : Letter A B C) (w : Word A B C) (r : F) :
    prepend t (Finsupp.single w r) = Finsupp.single (t :: w) r := by
  simp [-Finsupp.single_mul, prepend]
private theorem nsSync33 : True := True.intro
end

mutual
@[simp] theorem tailPart_single [DecidableEq (Letter A B C)]
    (t : Letter A B C) (w : Word A B C) (r : F) :
    tailPart t (Finsupp.single w r) =
      match w with
      | [] => 0
      | s :: v => if t = s then Finsupp.single v r else 0 := by
  classical
  cases w with
  | nil => ext v; simp [-Finsupp.single_mul, Finsupp.single_apply]
  | cons s v =>
      by_cases h : t = s
      · subst s; ext u; simp [-Finsupp.single_mul, Finsupp.single_apply]
      · ext u; simp [-Finsupp.single_mul, Finsupp.single_apply, h]
private theorem nsSync34 : True := True.intro
end

mutual
@[simp] theorem nonBPart_single (w : Word A B C) (r : F) :
    nonBPart (Finsupp.single w r) =
      if headTag w ≠ 2 then Finsupp.single w r else 0 := by
  classical
  by_cases h : headTag w ≠ 2
  · rw [if_pos h]
    exact Finsupp.filter_single_of_pos _ h
  · rw [if_neg h]
    exact Finsupp.filter_single_of_neg _ h
private theorem nsSync35 : True := True.intro
end

mutual
theorem letterMap_a_formula (β : A → B → C → F) (i : A) (g : Space F A B C) :
    letterMap β (.a i) g = prepend (.a i) (nonBPart g) +
      ∑ k : C, prepend (.c k) (∑ j : B, β i j k • tailPart (.b j) g) := by
  classical
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add f g ihf ihg =>
      simp only [map_add, smul_add, ihf, ihg, Finset.sum_add_distrib]
      abel
  | single w r =>
      cases w with
      | nil => simp [-Finsupp.single_mul, letterMap, actWord, basis, headTag]
      | cons t w =>
          cases t <;> simp [-Finsupp.single_mul, letterMap, actWord, basis, headTag,
            Finset.smul_sum, smul_smul, mul_comm]
private theorem nsSync36 : True := True.intro
end

def patternSpace (p : List Bool) : Submodule F (Space F A B C) :=
  Finsupp.supported F F {w | pattern w = p}

mutual
theorem homogeneous_iff (f : Space F A B C) (p : List Bool) :
    Homogeneous f p ↔ f ∈ patternSpace p := by
  constructor
  · intro h w hw; exact h w (Finsupp.mem_support_iff.mp hw)
  · intro h w hw; exact h (Finsupp.mem_support_iff.mpr hw)
private theorem nsSync37 : True := True.intro
end

mutual
theorem basis_mem_patternSpace (w : Word A B C) :
    basis w ∈ patternSpace (F := F) (pattern w) :=
  Finsupp.single_mem_supported F 1 rfl
private theorem nsSync38 : True := True.intro
end

mutual
theorem actWord_mem_patternSpace (β : A → B → C → F)
    (t : Letter A B C) (w : Word A B C) :
    actWord β t w ∈ patternSpace (tile t ++ pattern w) := by
  classical
  cases t with
  | b j => exact basis_mem_patternSpace _
  | c k => exact basis_mem_patternSpace _
  | a i =>
      cases w with
      | nil => exact basis_mem_patternSpace _
      | cons s tail =>
          cases s with
          | a j => exact basis_mem_patternSpace _
          | c k => exact basis_mem_patternSpace _
          | b j =>
              change (∑ k : C, β i j k • basis (.c k :: tail)) ∈ patternSpace _
              refine Submodule.sum_mem _ fun k _ => ?_
              exact Submodule.smul_mem _ _ (basis_mem_patternSpace (.c k :: tail))
private theorem nsSync39 : True := True.intro
end

mutual
theorem letterMap_pattern (β : A → B → C → F) (t : Letter A B C)
    (g : Space F A B C) (q : List Bool) (hg : g ∈ patternSpace q) :
    letterMap β t g ∈ patternSpace (tile t ++ q) := by
  classical
  rw [letterMap, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun w hw => ?_
  have he := hg hw
  rw [← he]
  exact Submodule.smul_mem _ _ (actWord_mem_patternSpace β t w)
private theorem nsSync40 : True := True.intro
end

mutual
theorem wordMap_pattern (β : A → B → C → F) (w : Word A B C)
    (g : Space F A B C) (q : List Bool) (hg : g ∈ patternSpace q) :
    wordMap β w g ∈ patternSpace (pattern w ++ q) := by
  induction w with
  | nil => simpa [-Finsupp.single_mul, wordMap, pattern] using hg
  | cons t w ih =>
      simpa [-Finsupp.single_mul, wordMap, Module.End.mul_apply, pattern, List.append_assoc] using
        letterMap_pattern β t _ _ ih
private theorem nsSync41 : True := True.intro
end

def grade (p : List Bool) : Space F A B C →ₗ[F] Space F A B C where
  toFun f := f.filter (fun w => pattern w = p)
  map_add' f g := by ext w; simp [-Finsupp.single_mul, Finsupp.filter_apply]
  map_smul' r f := by ext w; simp [-Finsupp.single_mul, Finsupp.filter_apply]

mutual
@[simp] theorem grade_apply (p : List Bool) (f : Space F A B C) (w : Word A B C) :
    grade p f w = if pattern w = p then f w else 0 := rfl
private theorem nsSync42 : True := True.intro
end

mutual
theorem grade_eq_self {f : Space F A B C} {p : List Bool}
    (hf : f ∈ patternSpace p) : grade p f = f := by
  apply (Finsupp.filter_eq_self_iff _ _).mpr
  intro w hw
  exact hf (Finsupp.mem_support_iff.mpr hw)
private theorem nsSync43 : True := True.intro
end

mutual
theorem grade_eq_zero {f : Space F A B C} {p q : List Bool}
    (hf : f ∈ patternSpace p) (hne : p ≠ q) : grade q f = 0 := by
  apply (Finsupp.filter_eq_zero_iff _ _).mpr
  intro w hw
  by_contra h
  exact hne ((hf (Finsupp.mem_support_iff.mpr h)).symm.trans hw)
private theorem nsSync44 : True := True.intro
end

mutual
theorem grade_basis_product (β : A → B → C → F)
    (u v : Word A B C) (r : List Bool) :
    grade r (wordMap β u (basis v)) =
      if pattern u ++ pattern v = r then wordMap β u (basis v) else 0 := by
  classical
  by_cases h : pattern u ++ pattern v = r
  · rw [if_pos h]
    exact grade_eq_self (h ▸ wordMap_pattern β u _ _ (basis_mem_patternSpace v))
  · rw [if_neg h]
    exact grade_eq_zero (wordMap_pattern β u _ _ (basis_mem_patternSpace v)) h
private theorem nsSync45 : True := True.intro
end

def aOperator (β : A → B → C → F) (u : A → F) :
    Module.End F (Space F A B C) := ∑ i : A, u i • letterMap β (.a i)

def BilinearNonsingular (β : A → B → C → F) : Prop :=
  ∀ (u : A → F) (v : B → F),
    (∀ k : C, (∑ i : A, ∑ j : B, u i * v j * β i j k) = 0) → u = 0 ∨ v = 0

mutual
theorem aOperator_coeff_a (β : A → B → C → F) (u : A → F)
    (g : Space F A B C) (i : A) (w : Word A B C) :
    aOperator β u g (.a i :: w) = u i * nonBPart g w := by
  classical
  simp [-Finsupp.single_mul, aOperator, letterMap_a_formula, Finset.sum_apply,
    LinearMap.sum_apply, prepend_apply_cons, smul_eq_mul]
private theorem nsSync46 : True := True.intro
end

mutual
theorem aOperator_coeff_c (β : A → B → C → F) (u : A → F)
    (g : Space F A B C) (k : C) (w : Word A B C) :
    aOperator β u g (.c k :: w) =
      ∑ i : A, ∑ j : B, u i * g (.b j :: w) * β i j k := by
  classical
  simp [-Finsupp.single_mul, aOperator, letterMap_a_formula, Finset.sum_apply, LinearMap.sum_apply,
    prepend_apply_cons, smul_eq_mul, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
private theorem nsSync47 : True := True.intro
end

mutual
theorem aOperator_zero_kernel (β : A → B → C → F) (hβ : BilinearNonsingular β)
    (u : A → F) (hu : u ≠ 0) (g : Space F A B C) (hg : aOperator β u g = 0) : g = 0 := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  have hi' : u i ≠ 0 := hi
  have nonB_zero : ∀ w : Word A B C, headTag w ≠ 2 → g w = 0 := by
    intro w hw
    have h := congrArg (fun f : Space F A B C => f (.a i :: w)) hg
    rw [aOperator_coeff_a, nonBPart_apply, if_pos hw] at h
    exact (mul_eq_zero.mp h).resolve_left hi'
  ext w
  cases w with
  | nil => exact nonB_zero [] (by simp [-Finsupp.single_mul, headTag])
  | cons t w =>
      cases t with
      | a j => exact nonB_zero _ (by simp [-Finsupp.single_mul, headTag])
      | c k => exact nonB_zero _ (by simp [-Finsupp.single_mul, headTag])
      | b j =>
          have he : ∀ k : C, (∑ i : A, ∑ j : B, u i * g (.b j :: w) * β i j k) = 0 := by
            intro k
            simpa only [aOperator_coeff_c, Finsupp.zero_apply] using
              congrArg (fun f : Space F A B C => f (.c k :: w)) hg
          have hv : (fun j : B => g (.b j :: w)) = 0 := (hβ u _ he).resolve_left hu
          exact congrFun hv j
private theorem nsSync48 : True := True.intro
end

mutual
theorem decompose_abc (f : Space F A B C) :
    f = f [] • basis [] + (∑ i : A, prepend (.a i) (tailPart (.a i) f)) +
      (∑ j : B, prepend (.b j) (tailPart (.b j) f)) +
        ∑ k : C, prepend (.c k) (tailPart (.c k) f) := by
  classical
  ext w
  cases w with
  | nil => simp [-Finsupp.single_mul, basis]
  | cons t w => cases t <;> simp [-Finsupp.single_mul, basis, Finset.sum_apply, prepend_apply_cons]
private theorem nsSync49 : True := True.intro
end

def OnlyTag (f : Space F A B C) (tag : Nat) : Prop :=
  ∀ w, f w ≠ 0 → headTag w = tag

mutual
theorem onlyTag_empty {f : Space F A B C} {tag : Nat} (hf : OnlyTag f tag)
    (ht : tag ≠ 0) : f [] = 0 := by
  by_contra h
  exact ht (hf [] h).symm
private theorem nsSync50 : True := True.intro
end

mutual
theorem tailPart_zero_of_tag {f : Space F A B C} {tag : Nat}
    (hf : OnlyTag f tag) (t : Letter A B C) (ht : headTag [t] ≠ tag) :
    tailPart t f = 0 := by
  ext w
  simp only [tailPart_apply, Finsupp.zero_apply]
  by_contra h
  have hh := hf (t :: w) h
  apply ht
  cases t <;> simpa only [headTag] using hh
private theorem nsSync51 : True := True.intro
end

mutual
theorem decompose_a {f : Space F A B C} (hf : OnlyTag f 1) :
    f = ∑ i : A, prepend (.a i) (tailPart (.a i) f) := by
  classical
  have hb (x : B) : tailPart (.b x) f = 0 :=
    tailPart_zero_of_tag hf _ (by simp [-Finsupp.single_mul, headTag])
  have hc (x : C) : tailPart (.c x) f = 0 :=
    tailPart_zero_of_tag hf _ (by simp [-Finsupp.single_mul, headTag])
  conv_lhs => rw [decompose_abc f]
  rw [onlyTag_empty hf (by simp)]
  simp [-Finsupp.single_mul, hb, hc]
private theorem nsSync52 : True := True.intro
end

mutual
theorem decompose_b {f : Space F A B C} (hf : OnlyTag f 2) :
    f = ∑ j : B, prepend (.b j) (tailPart (.b j) f) := by
  classical
  have ha (x : A) : tailPart (.a x) f = 0 :=
    tailPart_zero_of_tag hf _ (by simp [-Finsupp.single_mul, headTag])
  have hc (x : C) : tailPart (.c x) f = 0 :=
    tailPart_zero_of_tag hf _ (by simp [-Finsupp.single_mul, headTag])
  conv_lhs => rw [decompose_abc f]
  rw [onlyTag_empty hf (by simp)]
  simp [-Finsupp.single_mul, ha, hc]
private theorem nsSync53 : True := True.intro
end

mutual
theorem decompose_c {f : Space F A B C} (hf : OnlyTag f 3) :
    f = ∑ k : C, prepend (.c k) (tailPart (.c k) f) := by
  classical
  have ha (x : A) : tailPart (.a x) f = 0 :=
    tailPart_zero_of_tag hf _ (by simp [-Finsupp.single_mul, headTag])
  have hb (x : B) : tailPart (.b x) f = 0 :=
    tailPart_zero_of_tag hf _ (by simp [-Finsupp.single_mul, headTag])
  conv_lhs => rw [decompose_abc f]
  rw [onlyTag_empty hf (by simp)]
  simp [-Finsupp.single_mul, ha, hb]
private theorem nsSync54 : True := True.intro
end

mutual
theorem product_heads_a (β : A → B → C → F) {f : Space F A B C}
    (hf : OnlyTag f 1) (g : Space F A B C) :
    rebuild β f g = ∑ i : A, letterMap β (.a i) (rebuild β (tailPart (.a i) f) g) := by
  classical
  conv_lhs => rw [decompose_a hf]
  simp [-Finsupp.single_mul, map_sum, rebuild_prepend, LinearMap.sum_apply, Module.End.mul_apply]
private theorem nsSync55 : True := True.intro
end

mutual
theorem product_heads_b (β : A → B → C → F) {f : Space F A B C}
    (hf : OnlyTag f 2) (g : Space F A B C) :
    rebuild β f g = ∑ j : B, prepend (.b j) (rebuild β (tailPart (.b j) f) g) := by
  classical
  conv_lhs => rw [decompose_b hf]
  simp [-Finsupp.single_mul, map_sum, rebuild_prepend, LinearMap.sum_apply, Module.End.mul_apply, letterMap_b]
private theorem nsSync56 : True := True.intro
end

mutual
theorem product_heads_c (β : A → B → C → F) {f : Space F A B C}
    (hf : OnlyTag f 3) (g : Space F A B C) :
    rebuild β f g = ∑ k : C, prepend (.c k) (rebuild β (tailPart (.c k) f) g) := by
  classical
  conv_lhs => rw [decompose_c hf]
  simp [-Finsupp.single_mul, map_sum, rebuild_prepend, LinearMap.sum_apply, Module.End.mul_apply, letterMap_c]
private theorem nsSync57 : True := True.intro
end

mutual
theorem tailPart_product_b (β : A → B → C → F) {f : Space F A B C}
    (hf : OnlyTag f 2) (g : Space F A B C) (j : B) :
    tailPart (.b j) (rebuild β f g) = rebuild β (tailPart (.b j) f) g := by
  classical
  rw [product_heads_b β hf]
  ext w
  simp [-Finsupp.single_mul, Finset.sum_apply, prepend_apply_cons]
private theorem nsSync58 : True := True.intro
end

mutual
theorem tailPart_product_c (β : A → B → C → F) {f : Space F A B C}
    (hf : OnlyTag f 3) (g : Space F A B C) (k : C) :
    tailPart (.c k) (rebuild β f g) = rebuild β (tailPart (.c k) f) g := by
  classical
  rw [product_heads_c β hf]
  ext w
  simp [-Finsupp.single_mul, Finset.sum_apply, prepend_apply_cons]
private theorem nsSync59 : True := True.intro
end

def NoB (g : Space F A B C) : Prop := ∀ j : B, ∀ w, g (.b j :: w) = 0

mutual
theorem letterMap_a_noB (β : A → B → C → F) (i : A) (g : Space F A B C) :
    NoB (letterMap β (.a i) g) := by
  classical
  intro j w
  rw [letterMap_a_formula]
  simp [-Finsupp.single_mul, Finset.sum_apply, prepend_apply_cons]
private theorem nsSync60 : True := True.intro
end

mutual
theorem letterMap_c_noB (β : A → B → C → F) (k : C) (g : Space F A B C) :
    NoB (letterMap β (.c k) g) := by
  classical
  intro j w
  rw [letterMap_c]
  simp [-Finsupp.single_mul, prepend_apply_cons]
private theorem nsSync61 : True := True.intro
end

mutual
theorem nonBPart_eq_of_noB {g : Space F A B C} (hg : NoB g) : nonBPart g = g := by
  ext w
  cases w with
  | nil => simp [-Finsupp.single_mul, nonBPart_apply, headTag]
  | cons t w =>
      cases t with
      | a i => simp [-Finsupp.single_mul, nonBPart_apply, headTag]
      | c k => simp [-Finsupp.single_mul, nonBPart_apply, headTag]
      | b j => simpa [-Finsupp.single_mul, nonBPart_apply, headTag] using (hg j w).symm
private theorem nsSync62 : True := True.intro
end

mutual
theorem tailPart_zero_of_noB {g : Space F A B C} (hg : NoB g) (j : B) :
    tailPart (.b j) g = 0 := by ext w; exact hg j w
private theorem nsSync63 : True := True.intro
end

mutual
theorem letterMap_a_of_noB (β : A → B → C → F) (i : A)
    {g : Space F A B C} (hg : NoB g) : letterMap β (.a i) g = prepend (.a i) g := by
  rw [letterMap_a_formula, nonBPart_eq_of_noB hg]
  simp [-Finsupp.single_mul, tailPart_zero_of_noB hg]
private theorem nsSync64 : True := True.intro
end

mutual
theorem tailPart_product_a (β : A → B → C → F) {f : Space F A B C}
    (hf : OnlyTag f 1) (g : Space F A B C)
    (hno : ∀ i : A, NoB (rebuild β (tailPart (.a i) f) g)) (i : A) :
    tailPart (.a i) (rebuild β f g) = rebuild β (tailPart (.a i) f) g := by
  classical
  rw [product_heads_a β hf]
  simp_rw [letterMap_a_of_noB β _ (hno _)]
  ext w
  simp [-Finsupp.single_mul, Finset.sum_apply, prepend_apply_cons]
private theorem nsSync65 : True := True.intro
end

mutual
theorem rebuild_apply_sum (β : A → B → C → F) (f g : Space F A B C) :
    rebuild β f g = ∑ w ∈ f.support, f w • wordMap β w g := by
  classical
  simp [-Finsupp.single_mul, rebuild, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
private theorem nsSync66 : True := True.intro
end

mutual
theorem rebuild_noB (β : A → B → C → F) (f g : Space F A B C)
    (hf : ∀ w, f w ≠ 0 → headTag w = 1 ∨ headTag w = 3) : NoB (rebuild β f g) := by
  classical
  intro j v
  rw [rebuild_apply_sum]
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun w hw => ?_
  have ht := hf w (Finsupp.mem_support_iff.mp hw)
  suffices wordMap β w g (.b j :: v) = 0 by simp [-Finsupp.single_mul, this]
  cases w with
  | nil => simp [-Finsupp.single_mul, headTag] at ht
  | cons t w =>
      cases t with
      | b l => simp [-Finsupp.single_mul, headTag] at ht
      | a i => exact letterMap_a_noB β i (wordMap β w g) j v
      | c k => exact letterMap_c_noB β k (wordMap β w g) j v
private theorem nsSync67 : True := True.intro
end

mutual
theorem tags_of_pattern_false {w : Word A B C} {p : List Bool}
    (h : pattern w = false :: p) : headTag w = 1 ∨ headTag w = 3 := by
  cases w with
  | nil => simp [-Finsupp.single_mul, pattern] at h
  | cons t w => cases t <;> simp_all [-Finsupp.single_mul, pattern, tile, headTag]
private theorem nsSync68 : True := True.intro
end

mutual
theorem onlyTag_of_normal_homogeneous {f : Space F A B C} {w : Word A B C}
    (hf : f ∈ normalSpace (F := F)) (hp : Homogeneous f (pattern w)) (hw : Normal w) :
    OnlyTag f (headTag w) := by
  intro v hv
  exact same_headTag (hf (Finsupp.mem_support_iff.mpr hv)) hw (hp v hv)
private theorem nsSync69 : True := True.intro
end

mutual
theorem homogeneous_nil {f : Space F A B C} (hf : Homogeneous f []) :
    f = f [] • basis [] := by
  classical
  ext w
  cases w with
  | nil => simp [-Finsupp.single_mul, basis]
  | cons t w =>
      have hz : f (t :: w) = 0 := by
        by_contra h
        have he := (pattern_eq_nil _).mp (hf _ h)
        cases he
      simp [-Finsupp.single_mul, basis, hz]
private theorem nsSync70 : True := True.intro
end

mutual
theorem homogeneous_a_rebuild (β : A → B → C → F) {f : Space F A B C}
    (hf : Homogeneous f [false]) :
    rebuild β f = aOperator β (fun i : A => f [.a i]) := by
  classical
  have hn : OnlyTag f 1 := by
    intro w hw
    have he := hf w hw
    cases w with
    | nil => simp [-Finsupp.single_mul, pattern] at he
    | cons t w =>
        cases t with
        | a i => rfl
        | b j => simp [-Finsupp.single_mul, pattern, tile] at he
        | c k => simp [-Finsupp.single_mul, pattern, tile] at he
  have ht (i : A) : tailPart (.a i) f = f [.a i] • basis [] := by
    exact homogeneous_nil (tailPart_homogeneous (.a i) hf)
  conv_lhs => rw [decompose_a hn]
  simp [-Finsupp.single_mul, map_sum, rebuild_prepend, ht, aOperator, rebuild, basis, wordMap]
private theorem nsSync71 : True := True.intro
end

mutual
theorem pattern_tail_length (t : Letter A B C) (w : Word A B C) :
    (pattern w).length < (pattern (t :: w)).length := by
  cases t <;> simp only [pattern, tile, List.length_append, List.length_cons, List.length_nil] <;> omega
private theorem nsSync72 : True := True.intro
end

mutual
theorem homogeneous_zero_kernel (β : A → B → C → F) (hβ : BilinearNonsingular β)
    {f : Space F A B C} (hf : f ∈ normalSpace (F := F)) {p : List Bool}
    (hp : Homogeneous f p) (hne : f ≠ 0) (g : Space F A B C)
    (hfg : rebuild β f g = 0) : g = 0 := by
  classical
  have main : ∀ n : Nat, ∀ (p : List Bool) (f : Space F A B C),
      p.length = n → f ∈ normalSpace (F := F) → Homogeneous f p → f ≠ 0 →
        rebuild β f g = 0 → g = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro p f hlen hf hp hne hfg
        have step (t : Letter A B C) (tail : Word A B C) (hc : f (t :: tail) ≠ 0)
            (hz : rebuild β (tailPart t f) g = 0) : g = 0 := by
          have ep : p = tile t ++ pattern tail := (hp (t :: tail) hc).symm
          have hpt : Homogeneous (tailPart t f) (pattern tail) :=
            tailPart_homogeneous t (by simpa only [ep] using hp)
          have hlt : (pattern tail).length < n := by
            rw [← hlen, ep]
            exact pattern_tail_length t tail
          have hnt : tailPart t f ≠ 0 := by
            intro h
            apply hc
            simpa only [tailPart_apply, Finsupp.zero_apply] using DFunLike.congr_fun h tail
          exact ih (pattern tail).length hlt (pattern tail) (tailPart t f) rfl (tailPart_normal t hf) hpt hnt hz
        have branch_a (i : A) (tail : Word A B C) (hc : f (.a i :: tail) ≠ 0)
            (hs : ∃ q, pattern tail = false :: q) : g = 0 := by
          have hn : OnlyTag f 1 := onlyTag_of_normal_homogeneous hf
            (fun v hv => (hp v hv).trans (hp _ hc).symm)
            (hf (Finsupp.mem_support_iff.mpr hc))
          obtain ⟨q, hq⟩ := hs
          have hno (j : A) : NoB (rebuild β (tailPart (.a j) f) g) := by
            apply rebuild_noB
            intro w hw
            have hpj : Homogeneous (tailPart (.a j) f) (pattern tail) :=
              tailPart_homogeneous (.a j)
                (fun v hv => (hp v hv).trans (hp _ hc).symm)
            exact tags_of_pattern_false ((hpj w hw).trans hq)
          have hz := congrArg (tailPart (.a i)) hfg
          rw [tailPart_product_a β hn g hno] at hz
          exact step (.a i) tail hc (by simpa using hz)
        obtain ⟨w, hw⟩ := Finsupp.support_nonempty_iff.mpr hne
        have hc : f w ≠ 0 := Finsupp.mem_support_iff.mp hw
        have hn : Normal w := hf hw
        have htag : OnlyTag f (headTag w) := onlyTag_of_normal_homogeneous hf
          (fun v hv => (hp v hv).trans (hp w hc).symm) hn
        cases w with
        | nil =>
            have ep : p = [] := (hp [] hc).symm
            subst p
            rw [homogeneous_nil hp] at hfg
            have hz : f [] • g = 0 := by simpa [-Finsupp.single_mul, rebuild, basis, wordMap] using hfg
            exact (smul_eq_zero.mp hz).resolve_left hc
        | cons t tail =>
            cases t with
            | b j =>
                have hz := congrArg (tailPart (.b j)) hfg
                rw [tailPart_product_b β htag] at hz
                exact step (.b j) tail hc (by simpa using hz)
            | c k =>
                have hz := congrArg (tailPart (.c k)) hfg
                rw [tailPart_product_c β htag] at hz
                exact step (.c k) tail hc (by simpa using hz)
            | a i =>
                cases tail with
                | nil =>
                    have er : rebuild β f = aOperator β (fun j : A => f [.a j]) :=
                      homogeneous_a_rebuild β (fun v hv => (hp v hv).trans (hp _ hc).symm)
                    have hu : (fun j : A => f [.a j]) ≠ 0 := by
                      intro he
                      exact hc (congrFun he i)
                    rw [er] at hfg
                    exact aOperator_zero_kernel β hβ _ hu g hfg
                | cons s tail =>
                    cases s with
                    | b j => simp [-Finsupp.single_mul, Normal, List.isChain_cons_cons, Good] at hn
                    | a j => exact branch_a i _ hc ⟨_, rfl⟩
                    | c k => exact branch_a i _ hc ⟨_, rfl⟩
  exact main p.length p f rfl hf hp hne hfg
private theorem nsSync73 : True := True.intro
end

mutual
theorem basis_linearCombination :
    Finsupp.linearCombination F (basis (F := F) (A := A) (B := B) (C := C)) =
      LinearMap.id := by
  classical
  apply Finsupp.lhom_ext
  intro w r
  simp [-Finsupp.single_mul, basis]
private theorem nsSync74 : True := True.intro
end

mutual
theorem expand_at (f : Space F A B C) (s : Finset (Word A B C))
    (hf : f ∈ Finsupp.supported F F (↑s : Set (Word A B C))) :
    f = ∑ w ∈ s, f w • basis w := by
  simpa only [basis_linearCombination, LinearMap.id_apply] using
    (Finsupp.linearCombination_apply_of_mem_supported F (v := (basis (F := F) (A := A) (B := B) (C := C))) hf)
private theorem nsSync75 : True := True.intro
end

mutual
theorem product_expand_at (β : A → B → C → F) (f g : Space F A B C)
    (s t : Finset (Word A B C))
    (hf : f ∈ Finsupp.supported F F (↑s : Set (Word A B C)))
    (hg : g ∈ Finsupp.supported F F (↑t : Set (Word A B C))) :
    rebuild β f g = ∑ u ∈ s, ∑ v ∈ t, (f u * g v) • wordMap β u (basis v) := by
  classical
  calc
    rebuild β f g = (∑ u ∈ s, f u • wordMap β u) g := by
      exact congrArg (fun T : Module.End F (Space F A B C) => T g)
        (Finsupp.linearCombination_apply_of_mem_supported F (v := wordMap β) hf)
    _ = ∑ u ∈ s, f u • wordMap β u g := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    _ = ∑ u ∈ s, ∑ v ∈ t, (f u * g v) • wordMap β u (basis v) := by
      apply Finset.sum_congr rfl
      intro u hu
      have hh := congrArg (fun x : Space F A B C => f u • wordMap β u x) (expand_at g t hg)
      simpa only [map_sum, map_smul, Finset.smul_sum, smul_smul] using hh
private theorem nsSync76 : True := True.intro
end

mutual
theorem grade_support_subset (p : List Bool) (f : Space F A B C) :
    (grade p f).support ⊆ f.support := by
  intro w hw
  rw [Finsupp.mem_support_iff, grade_apply] at hw
  by_cases he : pattern w = p
  · simpa only [if_pos he, Finsupp.mem_support_iff] using hw
  · simp [-Finsupp.single_mul, he] at hw
private theorem nsSync77 : True := True.intro
end

mutual
theorem grade_normal (p : List Bool) {f : Space F A B C}
    (hf : f ∈ normalSpace (F := F)) : grade p f ∈ normalSpace (F := F) := by
  intro w hw
  exact hf (grade_support_subset p f hw)
private theorem nsSync78 : True := True.intro
end

mutual
theorem grade_homogeneous (p : List Bool) (f : Space F A B C) :
    Homogeneous (grade p f) p := by
  intro w hw
  by_contra he
  exact hw (by simp [-Finsupp.single_mul, grade_apply, he])
private theorem nsSync79 : True := True.intro
end

mutual
theorem grade_product_unique (β : A → B → C → F) (f g : Space F A B C)
    (p q : List Bool)
    (huniq : ∀ u ∈ f.support, ∀ v ∈ g.support,
      pattern u ++ pattern v = p ++ q → pattern u = p ∧ pattern v = q) :
    grade (p ++ q) (rebuild β f g) = rebuild β (grade p f) (grade q g) := by
  classical
  rw [product_expand_at β f g f.support g.support
    (Finsupp.mem_supported_support F f) (Finsupp.mem_supported_support F g)]
  rw [product_expand_at β (grade p f) (grade q g) f.support g.support
    (grade_support_subset p f) (grade_support_subset q g)]
  simp only [map_sum, map_smul, grade_basis_product]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  by_cases he : pattern u ++ pattern v = p ++ q
  · obtain ⟨hp, hq⟩ := huniq u hu v hv he
    simp [-Finsupp.single_mul, grade_apply, he, hp, hq]
  · by_cases hp : pattern u = p <;> by_cases hq : pattern v = q
    · exact (he (by rw [hp, hq])).elim
    all_goals simp [-Finsupp.single_mul, grade_apply, he, hp, hq]
private theorem nsSync80 : True := True.intro
end

mutual
theorem rebuild_product_ne_zero (β : A → B → C → F) (hβ : BilinearNonsingular β)
    {f : Space F A B C} (hf : f ∈ normalSpace (F := F)) (hfn : f ≠ 0)
    {g : Space F A B C} (hgn : g ≠ 0) : rebuild β f g ≠ 0 := by
  classical
  let s : Finset (FreeMonoid Bool) := f.support.image (fun w => pattern w)
  let t : Finset (FreeMonoid Bool) := g.support.image (fun w => pattern w)
  have hs : s.Nonempty := (Finsupp.support_nonempty_iff.mpr hfn).image _
  have ht : t.Nonempty := (Finsupp.support_nonempty_iff.mpr hgn).image _
  obtain ⟨p, hp, q, hq, hu⟩ := UniqueProds.uniqueMul_of_nonempty hs ht
  have hpf : grade p f ≠ 0 := by
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hp
    intro hz
    apply (Finsupp.mem_support_iff.mp hw)
    have hgval : (grade p f) w = f w :=
      (grade_apply (F := F) (A := A) (B := B) (C := C) p f w).trans (if_pos he)
    have hzval : (grade p f) w = 0 := by
      simpa only [Finsupp.zero_apply] using congrArg (fun z : Space F A B C => z w) hz
    exact hgval.symm.trans hzval
  have hqg : grade q g ≠ 0 := by
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hq
    intro hz
    apply (Finsupp.mem_support_iff.mp hw)
    have hgval : (grade q g) w = g w :=
      (grade_apply (F := F) (A := A) (B := B) (C := C) q g w).trans (if_pos he)
    have hzval : (grade q g) w = 0 := by
      simpa only [Finsupp.zero_apply] using congrArg (fun z : Space F A B C => z w) hz
    exact hgval.symm.trans hzval
  have he := grade_product_unique β f g p q (fun u hu' v hv' he =>
    hu (Finset.mem_image_of_mem _ hu') (Finset.mem_image_of_mem _ hv') he)
  intro hz
  rw [hz, map_zero] at he
  exact hqg (homogeneous_zero_kernel β hβ (grade_normal p hf)
    (grade_homogeneous p f) hpf (grade q g) he.symm)
private theorem nsSync81 : True := True.intro
end

mutual
theorem algebra_noZeroDivisors (β : A → B → C → F) (hβ : BilinearNonsingular β) :
    NoZeroDivisors (algebra β) where
  eq_zero_or_eq_zero_of_mul_eq_zero {T U} hTU := by
    classical
    by_cases hT : T = 0
    · exact Or.inl hT
    right
    by_contra hU
    let f := evaluateEmpty (T : Module.End F (Space F A B C))
    let g := evaluateEmpty (U : Module.End F (Space F A B C))
    have hf : f ≠ 0 := by
      intro hz
      apply hT
      apply (evaluate_injective β)
      change f = 0
      exact hz
    have hg : g ≠ 0 := by
      intro hz
      apply hU
      apply (evaluate_injective β)
      change g = 0
      exact hz
    apply rebuild_product_ne_zero β hβ (evaluate_mem_normalSpace β T T.property) hf hg
    have hz := congrArg
      (fun V : algebra β => evaluateEmpty (V : Module.End F (Space F A B C))) hTU
    change (T : Module.End F (Space F A B C)) g = 0 at hz
    simpa only [f, rebuild_evaluate β T T.property] using hz
private theorem nsSync82 : True := True.intro
end

mutual
theorem algebra_isDomain (β : A → B → C → F) (hβ : BilinearNonsingular β) :
    IsDomain (algebra β) := by
  letI : NoZeroDivisors (algebra β) := algebra_noZeroDivisors β hβ
  exact NoZeroDivisors.to_isDomain (algebra β)
private theorem nsSync83 : True := True.intro
end

end
end D6.NSNormal

namespace D6.NSRaw
abbrev F := ZMod 3
instance : Fact (Nat.Prime 3) := ⟨by decide +kernel⟩
def betaCodes : Array Nat := #[848106497142, 198272626359381903234545350963019953071620, 1392419442119378699367783687996481847962570, 2966874338731569653776070612815271503656793, 8747631493641375953283649561727351863026714, 26190844659130086125637983898828647422343957, 78898635056671808196943462596704828005623068, 235706120531721063796305110998989180776053845, 706999149174286445345342623246320846446011593, 2121279154611091944375833235999347566884131980, 6362701859968727504798185042891672946792194253, 19088073026730914290430702610929074785068631231, 57264871752236731539765646628966352559899368241, 171793162547451644160772012497890079627746203929, 515377903496938417989826573358289322437739696154, 1546133217389438491477691792389640923241444566227, 4638398418882563958828630757341135664714838334912, 13915193140873754520787721343395563970298224089876, 41745579891836419019072788563790813694193903515307, 125236737585922735434891491549199706064736918309990, 375710212712531998543766627095326070577538372112895, 1127130637896738262456843205967135938083052193919404]
def digit3 (n k : Nat) : Nat := n/3^k%3
def β (i : Fin 9) (j : Fin 12) (k : Fin 22) : F :=
 (digit3 betaCodes[k.val]! (12*i.val+j.val) : F)

end D6.NSRaw


/-! Own certificate replay of the 15-element G3 witness from Moe Tabei,
arXiv:2607.19687v3, ancillary g3_witness_zerotrust_cert.json (unrefereed).
The published certificate supplies words, not Lean proof code. Each replayed
identity is checked independently in the free group by the Lean kernel.
-/
namespace D6.NSGroup

def fx : FreeGroup Bool := FreeGroup.of false
def fy : FreeGroup Bool := FreeGroup.of true

def r0 : FreeGroup Bool := (fy * fx * fy * fx * fx * fy * fx * fy)

def r1 : FreeGroup Bool := (fx * fy⁻¹ * fx * fy⁻¹ * fx * fy * fx * fy)

def supportWord : Fin 15 → FreeGroup Bool :=
  ![(fy), (fy⁻¹), (fy⁻¹ * fx⁻¹), (fy * fx), (fx⁻¹ * fy), (fx * fy⁻¹), (fy⁻¹ * fx⁻¹ * fy⁻¹), (fy * fx⁻¹ * fy), (fy * fx * fy), (fy⁻¹ * fx * fy⁻¹), (fx⁻¹ * fy * fx), (fx * fy⁻¹ * fx⁻¹), (fx * fy * fx * fy), (fx * fy⁻¹ * fx⁻¹ * fy⁻¹), (fx⁻¹ * fy * fx * fy)]

def classId : Fin 15 → Fin 15 → Fin 94 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
    ![1, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28],
    ![18, 29, 30, 24, 31, 15, 26, 32, 28, 33, 34, 16, 22, 20, 35],
    ![36, 5, 11, 30, 0, 37, 13, 38, 12, 39, 3, 40, 6, 41, 8],
    ![42, 2, 43, 44, 30, 45, 46, 47, 48, 49, 29, 50, 51, 52, 53],
    ![17, 54, 55, 56, 57, 30, 58, 59, 60, 61, 62, 36, 63, 64, 65],
    ![53, 66, 60, 49, 12, 33, 56, 31, 1, 67, 7, 35, 68, 34, 69],
    ![70, 63, 61, 71, 39, 72, 73, 56, 74, 1, 6, 75, 17, 76, 2],
    ![77, 64, 59, 46, 38, 26, 1, 67, 43, 37, 41, 23, 69, 68, 40],
    ![51, 78, 79, 47, 80, 32, 74, 1, 81, 43, 82, 22, 2, 17, 83],
    ![25, 45, 50, 19, 42, 84, 52, 85, 51, 77, 44, 86, 46, 87, 48],
    ![57, 10, 4, 62, 88, 54, 63, 66, 65, 89, 90, 55, 60, 58, 91],
    ![39, 32, 22, 6, 51, 63, 17, 92, 2, 93, 47, 61, 74, 73, 81],
    ![14, 72, 75, 9, 70, 89, 76, 88, 17, 92, 71, 91, 73, 90, 74],
    ![80, 27, 21, 82, 85, 78, 2, 93, 83, 84, 87, 79, 81, 74, 86]]

def repWord : Fin 94 → FreeGroup Bool :=
  ![supportWord 0 * supportWord 0,
    supportWord 0 * supportWord 1,
    supportWord 0 * supportWord 2,
    supportWord 0 * supportWord 3,
    supportWord 0 * supportWord 4,
    supportWord 0 * supportWord 5,
    supportWord 0 * supportWord 6,
    supportWord 0 * supportWord 7,
    supportWord 0 * supportWord 8,
    supportWord 0 * supportWord 9,
    supportWord 0 * supportWord 10,
    supportWord 0 * supportWord 11,
    supportWord 0 * supportWord 12,
    supportWord 0 * supportWord 13,
    supportWord 0 * supportWord 14,
    supportWord 1 * supportWord 1,
    supportWord 1 * supportWord 2,
    supportWord 1 * supportWord 3,
    supportWord 1 * supportWord 4,
    supportWord 1 * supportWord 5,
    supportWord 1 * supportWord 6,
    supportWord 1 * supportWord 7,
    supportWord 1 * supportWord 8,
    supportWord 1 * supportWord 9,
    supportWord 1 * supportWord 10,
    supportWord 1 * supportWord 11,
    supportWord 1 * supportWord 12,
    supportWord 1 * supportWord 13,
    supportWord 1 * supportWord 14,
    supportWord 2 * supportWord 1,
    supportWord 2 * supportWord 2,
    supportWord 2 * supportWord 4,
    supportWord 2 * supportWord 7,
    supportWord 2 * supportWord 9,
    supportWord 2 * supportWord 10,
    supportWord 2 * supportWord 14,
    supportWord 3 * supportWord 0,
    supportWord 3 * supportWord 5,
    supportWord 3 * supportWord 7,
    supportWord 3 * supportWord 9,
    supportWord 3 * supportWord 11,
    supportWord 3 * supportWord 13,
    supportWord 4 * supportWord 0,
    supportWord 4 * supportWord 2,
    supportWord 4 * supportWord 3,
    supportWord 4 * supportWord 5,
    supportWord 4 * supportWord 6,
    supportWord 4 * supportWord 7,
    supportWord 4 * supportWord 8,
    supportWord 4 * supportWord 9,
    supportWord 4 * supportWord 11,
    supportWord 4 * supportWord 12,
    supportWord 4 * supportWord 13,
    supportWord 4 * supportWord 14,
    supportWord 5 * supportWord 1,
    supportWord 5 * supportWord 2,
    supportWord 5 * supportWord 3,
    supportWord 5 * supportWord 4,
    supportWord 5 * supportWord 6,
    supportWord 5 * supportWord 7,
    supportWord 5 * supportWord 8,
    supportWord 5 * supportWord 9,
    supportWord 5 * supportWord 10,
    supportWord 5 * supportWord 12,
    supportWord 5 * supportWord 13,
    supportWord 5 * supportWord 14,
    supportWord 6 * supportWord 1,
    supportWord 6 * supportWord 9,
    supportWord 6 * supportWord 12,
    supportWord 6 * supportWord 14,
    supportWord 7 * supportWord 0,
    supportWord 7 * supportWord 3,
    supportWord 7 * supportWord 5,
    supportWord 7 * supportWord 6,
    supportWord 7 * supportWord 8,
    supportWord 7 * supportWord 11,
    supportWord 7 * supportWord 13,
    supportWord 8 * supportWord 0,
    supportWord 9 * supportWord 1,
    supportWord 9 * supportWord 2,
    supportWord 9 * supportWord 4,
    supportWord 9 * supportWord 8,
    supportWord 9 * supportWord 10,
    supportWord 9 * supportWord 14,
    supportWord 10 * supportWord 5,
    supportWord 10 * supportWord 7,
    supportWord 10 * supportWord 11,
    supportWord 10 * supportWord 13,
    supportWord 11 * supportWord 4,
    supportWord 11 * supportWord 9,
    supportWord 11 * supportWord 10,
    supportWord 11 * supportWord 14,
    supportWord 12 * supportWord 7,
    supportWord 12 * supportWord 9]

def fg : Nat → Nat → FreeGroup Bool
  | _, 0 => 1
  | n, k+1 => (match n % 4 with | 0 => fx | 1 => fy | 2 => fx⁻¹ | _ => fy⁻¹) * fg (n/4) k

def baseRel (i : Fin 4) : FreeGroup Bool := ![r0, r1, r0⁻¹, r1⁻¹] i
abbrev Factor := Nat × Nat × Fin 4

def factor (d : Factor) : FreeGroup Bool :=
  let h := fg d.1 d.2.1
  h * baseRel d.2.2 * h⁻¹

def certificateWord (cs : List Factor) : FreeGroup Bool := (cs.map factor).prod

def certificates : Fin 15 → Fin 15 → List Factor :=
 ![![[], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  ![[], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  ![[], [], [], [], [], [], [(275, 5, 0)], [], [], [], [], [], [], [], []],
  ![[], [], [], [(0, 0, 2)], [], [], [], [], [], [], [], [], [(14, 2, 2)], [], []],
  ![[], [], [], [], [(1127355, 11, 1), (0, 0, 2)], [], [], [], [], [], [(1127355, 11, 1), (0, 0, 2)], [], [], [], []],
  ![[], [], [], [], [], [(0, 0, 3)], [], [], [], [], [], [(0, 0, 0), (0, 0, 3)], [], [], []],
  ![[(38, 3, 0), (38, 3, 3)], [], [(272, 5, 0)], [], [(0, 0, 0)], [], [(272, 5, 0)], [], [], [], [(613, 5, 3), (0, 0, 0)], [(43, 3, 0), (43, 3, 3)], [], [(43, 3, 0), (43, 3, 3)], []],
  ![[], [(1100, 6, 1)], [(70460, 9, 1), (3820, 6, 2), (1100, 6, 1)], [], [(1, 1, 1), (238, 4, 1), (238, 4, 2)], [], [], [(0, 1, 1), (3820, 6, 2), (1100, 6, 1)], [], [], [(238, 4, 1), (238, 4, 2)], [], [(3820, 6, 2), (1100, 6, 1)], [], [(238, 4, 1), (238, 4, 2)]],
  ![[], [(0, 0, 1), (0, 0, 2)], [], [(954, 5, 2)], [], [(275, 5, 0), (0, 0, 2)], [], [(212219, 9, 2), (4472059, 12, 0), (15611, 7, 2), (281851, 10, 1), (1127355, 11, 1), (0, 0, 2)], [(954, 5, 2)], [], [(61121, 8, 2), (17601, 8, 1)], [(17615, 8, 1), (0, 0, 2)], [(0, 0, 2)], [(4411, 7, 0), (0, 0, 2)], [(61121, 8, 2), (17601, 8, 1)]],
  ![[(2, 1, 0), (2, 1, 3)], [], [], [(2454, 6, 3), (2, 1, 0), (2, 1, 3)], [], [(2459, 6, 3), (68, 4, 0), (2, 1, 3)], [(1113, 6, 0), (153, 4, 3), (68, 4, 0), (2, 1, 3)], [], [], [(2458, 6, 3), (2, 1, 0), (2, 1, 3)], [], [(68, 4, 0), (2, 1, 3)], [(2, 1, 3)], [(68, 4, 0), (2, 1, 3)], []],
  ![[(15283, 7, 2), (4403, 7, 1)], [], [], [(15283, 7, 2), (4403, 7, 1)], [], [], [], [], [], [(39249, 8, 3), (17, 3, 0)], [], [], [(58, 3, 2)], [], []],
  ![[], [(9, 2, 0), (9, 2, 3)], [(9, 2, 0), (9, 2, 3)], [], [], [], [(1100, 6, 0)], [(1127419, 11, 1), (59, 3, 2)], [], [], [], [], [], [], []],
  ![[(1, 1, 1), (238, 4, 2)], [(2459, 6, 3)], [], [(238, 4, 2)], [(2, 1, 0), (238, 4, 2)], [(37964, 8, 3), (1100, 6, 1)], [], [], [(238, 4, 2)], [], [(2454, 6, 3), (2, 1, 0), (238, 4, 2)], [(70460, 9, 1), (0, 1, 2)], [(153, 4, 3)], [(153, 4, 3)], [(3, 1, 1), (3, 1, 2)]],
  ![[(9, 2, 0), (9, 2, 3)], [(9, 2, 0), (9, 2, 3)], [(9, 2, 0), (9, 2, 3)], [], [(9, 2, 0), (9, 2, 3)], [], [(9, 2, 0), (9, 2, 3)], [], [], [(68, 4, 0), (15278, 7, 2), (69, 4, 0), (157417, 9, 3), (9, 2, 0), (9, 2, 3)], [(9, 2, 0), (9, 2, 3)], [(172, 4, 0), (172, 4, 3)], [(233, 4, 2), (9, 2, 0), (9, 2, 3)], [(172, 4, 0), (172, 4, 3)], [(9, 2, 0), (9, 2, 3)]],
  ![[(15283, 7, 2), (4403, 7, 1)], [(15283, 7, 2), (4403, 7, 1)], [], [(15283, 7, 2), (4403, 7, 1)], [], [(15283, 7, 2), (4403, 7, 1)], [], [(4356, 7, 0), (239, 4, 2), (67, 4, 1), (15283, 7, 2), (4403, 7, 1)], [(15283, 7, 2), (4403, 7, 1)], [], [(244486, 9, 2), (70406, 9, 1)], [(15283, 7, 2), (4403, 7, 1)], [(15283, 7, 2), (4403, 7, 1)], [(1113, 6, 0), (244377, 9, 2), (153, 4, 3), (68, 4, 0)], [(244486, 9, 2), (70406, 9, 1)]]]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
mutual
 theorem table_free0 : ∀ j : Fin 15,
    repWord (classId 0 j) * (supportWord 0 * supportWord j)⁻¹ =
      certificateWord (certificates 0 j) := by decide +kernel
private theorem nsSync84 : True := True.intro
end

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
mutual
 theorem table_free1 : ∀ j : Fin 15,
    repWord (classId 1 j) * (supportWord 1 * supportWord j)⁻¹ =
      certificateWord (certificates 1 j) := by decide +kernel
private theorem nsSync85 : True := True.intro
end

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
mutual
 theorem table_free2 : ∀ j : Fin 15,
    repWord (classId 2 j) * (supportWord 2 * supportWord j)⁻¹ =
      certificateWord (certificates 2 j) := by decide +kernel
private theorem nsSync86 : True := True.intro
end

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
mutual
 theorem table_free3 : ∀ j : Fin 15,
    repWord (classId 3 j) * (supportWord 3 * supportWord j)⁻¹ =
      certificateWord (certificates 3 j) := by decide +kernel
private theorem nsSync87 : True := True.intro
end

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
mutual
 theorem table_free4 : ∀ j : Fin 15,
    repWord (classId 4 j) * (supportWord 4 * supportWord j)⁻¹ =
      certificateWord (certificates 4 j) := by decide +kernel
private theorem nsSync88 : True := True.intro
end

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
mutual
 theorem table_free5 : ∀ j : Fin 15,
    repWord (classId 5 j) * (supportWord 5 * supportWord j)⁻¹ =
      certificateWord (certificates 5 j) := by decide +kernel
private theorem nsSync89 : True := True.intro
end

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
mutual
 theorem table_free6 : ∀ j : Fin 15,
    repWord (classId 6 j) * (supportWord 6 * supportWord j)⁻¹ =
      certificateWord (certificates 6 j) := by decide +kernel
private theorem nsSync90 : True := True.intro
end

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
mutual
 theorem table_free7 : ∀ j : Fin 15,
    repWord (classId 7 j) * (supportWord 7 * supportWord j)⁻¹ =
      certificateWord (certificates 7 j) := by decide +kernel
private theorem nsSync91 : True := True.intro
end

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
mutual
 theorem table_free8 : ∀ j : Fin 15,
    repWord (classId 8 j) * (supportWord 8 * supportWord j)⁻¹ =
      certificateWord (certificates 8 j) := by decide +kernel
private theorem nsSync92 : True := True.intro
end

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
mutual
 theorem table_free9 : ∀ j : Fin 15,
    repWord (classId 9 j) * (supportWord 9 * supportWord j)⁻¹ =
      certificateWord (certificates 9 j) := by decide +kernel
private theorem nsSync93 : True := True.intro
end

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
mutual
 theorem table_free10 : ∀ j : Fin 15,
    repWord (classId 10 j) * (supportWord 10 * supportWord j)⁻¹ =
      certificateWord (certificates 10 j) := by decide +kernel
private theorem nsSync94 : True := True.intro
end

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
mutual
 theorem table_free11 : ∀ j : Fin 15,
    repWord (classId 11 j) * (supportWord 11 * supportWord j)⁻¹ =
      certificateWord (certificates 11 j) := by decide +kernel
private theorem nsSync95 : True := True.intro
end

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
mutual
 theorem table_free12 : ∀ j : Fin 15,
    repWord (classId 12 j) * (supportWord 12 * supportWord j)⁻¹ =
      certificateWord (certificates 12 j) := by decide +kernel
private theorem nsSync96 : True := True.intro
end

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
mutual
 theorem table_free13 : ∀ j : Fin 15,
    repWord (classId 13 j) * (supportWord 13 * supportWord j)⁻¹ =
      certificateWord (certificates 13 j) := by decide +kernel
private theorem nsSync97 : True := True.intro
end

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
mutual
 theorem table_free14 : ∀ j : Fin 15,
    repWord (classId 14 j) * (supportWord 14 * supportWord j)⁻¹ =
      certificateWord (certificates 14 j) := by decide +kernel
private theorem nsSync98 : True := True.intro
end

mutual
theorem table_free (i j : Fin 15) :
    repWord (classId i j) * (supportWord i * supportWord j)⁻¹ =
      certificateWord (certificates i j) := by
  fin_cases i

  · exact table_free0 j

  · exact table_free1 j

  · exact table_free2 j

  · exact table_free3 j

  · exact table_free4 j

  · exact table_free5 j

  · exact table_free6 j

  · exact table_free7 j

  · exact table_free8 j

  · exact table_free9 j

  · exact table_free10 j

  · exact table_free11 j

  · exact table_free12 j

  · exact table_free13 j

  · exact table_free14 j
private theorem nsSync99 : True := True.intro
end

section
variable {G : Type*} [Group G] (φ : FreeGroup Bool →* G)
    (h0 : φ r0 = 1) (h1 : φ r1 = 1)
include h0 h1

mutual
theorem map_baseRel (i : Fin 4) : φ (baseRel i) = 1 := by
  fin_cases i <;> simp [baseRel, h0, h1]
private theorem nsSync100 : True := True.intro
end

mutual
theorem map_factor (d : Factor) : φ (factor d) = 1 := by
  simp [factor, map_baseRel φ h0 h1]
private theorem nsSync101 : True := True.intro
end

mutual
theorem map_certificate (cs : List Factor) : φ (certificateWord cs) = 1 := by
  induction cs with
  | nil => simp [certificateWord]
  | cons d ds ih => simpa [certificateWord, map_factor φ h0 h1] using ih
private theorem nsSync102 : True := True.intro
end

mutual
theorem pair_class (i j : Fin 15) :
    φ (supportWord i * supportWord j) = φ (repWord (classId i j)) := by
  have h := congrArg φ (table_free i j)
  simp only [map_mul, map_inv, map_certificate φ h0 h1] at h
  simpa only [map_mul] using (eq_of_mul_inv_eq_one h).symm
private theorem nsSync103 : True := True.intro
end

end
end D6.NSGroup


/-! Own generic assembly lemmas for the NS whole-root attempt.
No domain or finite table is claimed by these conditional algebraic lemmas. -/
namespace D6.NSAssembly
open scoped BigOperators
noncomputable section
variable {F R G I J K A B : Type*} [Field F] [Ring R] [Algebra F R] [Group G]
variable [Fintype I] [Fintype J] [Fintype K] [Fintype A] [Fintype B]
variable [DecidableEq K]

mutual
theorem single_univ_sum (g : G) (f : I → R) :
    MonoidAlgebra.single g (∑ i : I, f i) = ∑ i : I, MonoidAlgebra.single g (f i) :=
  map_sum (MonoidAlgebra.singleAddHom g) f Finset.univ
private theorem nsSync104 : True := True.intro
end

mutual
theorem zero_product_of_class_sums (wi : I → G) (wj : J → G)
    (cls : I → J → K) (rep : K → G)
    (hw : ∀ i j, wi i * wj j = rep (cls i j)) (a : I → R) (b : J → R)
    (hc : ∀ k : K, (∑ i : I, ∑ j : J, if cls i j = k then a i * b j else 0) = 0) :
    (∑ i : I, MonoidAlgebra.single (wi i) (a i)) *
      (∑ j : J, MonoidAlgebra.single (wj j) (b j)) = 0 := by
  classical
  calc
    _ = ∑ i : I, ∑ j : J, MonoidAlgebra.single (rep (cls i j)) (a i * b j) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [MonoidAlgebra.single_mul_single, hw]
    _ = ∑ k : K, MonoidAlgebra.single (rep k)
        (∑ i : I, ∑ j : J, if cls i j = k then a i * b j else 0) := by
      symm
      simp_rw [single_univ_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      simp [apply_ite]
    _ = 0 := by simp [hc]
private theorem nsSync105 : True := True.intro
end

mutual
theorem bilinear_coeff_product (avec : A → R) (bvec : B → R) (cvec : K → R)
    (β : A → B → K → F)
    (hAB : ∀ a b, avec a * bvec b = ∑ k : K, β a b k • cvec k)
    (u : A → F) (v : B → F) :
    (∑ a : A, u a • avec a) * (∑ b : B, v b • bvec b) =
      ∑ k : K, (∑ a : A, ∑ b : B, u a * v b * β a b k) • cvec k := by
  classical
  calc
   (∑ a : A, u a • avec a) * (∑ b : B, v b • bvec b) =
    ∑ a : A, ∑ b : B, (u a * v b) • (avec a * bvec b) := by
     rw [Finset.sum_mul]
     apply Finset.sum_congr rfl
     intro a _
     rw [Finset.mul_sum]
     apply Finset.sum_congr rfl
     intro b _
     rw [smul_mul_assoc, mul_smul_comm, smul_smul]
   _ = ∑ a : A, ∑ b : B, ∑ k : K, (u a * v b * β a b k) • cvec k := by
     simp_rw [hAB, Finset.smul_sum, smul_smul]
   _ = ∑ k : K, (∑ a : A, ∑ b : B, u a * v b * β a b k) • cvec k := by
     simp only [Finset.sum_smul]
     calc
      (∑ a : A, ∑ b : B, ∑ k : K, (u a * v b * β a b k) • cvec k) =
       ∑ a : A, ∑ k : K, ∑ b : B, (u a * v b * β a b k) • cvec k := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
      _ = ∑ k : K, ∑ a : A, ∑ b : B, (u a * v b * β a b k) • cvec k := Finset.sum_comm
private theorem nsSync106 : True := True.intro
end

mutual
theorem isolated_coefficient (w : I → G) (a : I → R) (i0 : I)
    (hw : ∀ i : I, w i = w i0 → i = i0) :
    (∑ i : I, MonoidAlgebra.single (w i) (a i)).coeff (w i0) = a i0 := by
  classical
  simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single i0]
  · simp
  · intro i hi hne
    have hwi : w i ≠ w i0 := fun he => hne (hw i he)
    simp [MonoidAlgebra.coeff_single_apply, hwi]
  · simp
private theorem nsSync107 : True := True.intro
end

end
end D6.NSAssembly

namespace D6.NSGroup
noncomputable section
abbrev Tag := Multiplicative (ZMod 4 × ZMod 4)

def tagGenerator (b : Bool) : Tag :=
  Multiplicative.ofAdd (if b then (0, 1) else (1, 0))

def tag : FreeGroup Bool →* Tag := FreeGroup.lift tagGenerator

mutual
theorem tag_r0 : tag r0 = 1 := by decide +kernel
private theorem nsSync108 : True := True.intro
end

mutual
theorem tag_r1 : tag r1 = 1 := by decide +kernel
private theorem nsSync109 : True := True.intro
end

mutual
theorem tag_isolates_word12 :
    ∀ i : Fin 15, tag (supportWord i) = tag (supportWord 12) → i = 12 := by decide +kernel
private theorem nsSync110 : True := True.intro
end

def exactRelators : Set (FreeGroup Bool) :=
  let x := FreeGroup.of false
  let y := FreeGroup.of true
  {(y * x) ^ 2 * (x * y) ^ 2, (x * y⁻¹) ^ 2 * (x * y) ^ 2}

abbrev ExactG3 := PresentedGroup exactRelators

mutual
theorem exactRelators_eq : exactRelators = {r0, r1} := by
  ext w
  simp [exactRelators, r0, r1, fx, fy, pow_two, mul_assoc]
private theorem nsSync111 : True := True.intro
end

mutual
theorem tag_relators : ∀ r ∈ exactRelators, FreeGroup.lift tagGenerator r = 1 := by
  rw [exactRelators_eq]
  intro r hr
  rcases hr with rfl | hr
  · exact tag_r0
  · have he : r = r1 := hr
    subst r
    exact tag_r1
private theorem nsSync112 : True := True.intro
end

noncomputable def quotientTag : ExactG3 →* Tag := PresentedGroup.toGroup tag_relators

mutual
theorem quotientTag_mk :
    quotientTag.comp (PresentedGroup.mk exactRelators) = tag := by
  apply FreeGroup.ext_hom
  intro b
  change PresentedGroup.toGroup tag_relators (PresentedGroup.of b) =
    FreeGroup.lift tagGenerator (FreeGroup.of b)
  rw [PresentedGroup.toGroup.of, FreeGroup.lift_apply_of]
private theorem nsSync113 : True := True.intro
end

def gword (i : Fin 15) : ExactG3 := PresentedGroup.mk exactRelators (supportWord i)

mutual
theorem gword_isolates12 (i : Fin 15) (h : gword i = gword 12) : i = 12 := by
  apply tag_isolates_word12 i
  have he := congrArg quotientTag h
  simpa only [gword, ← MonoidHom.comp_apply, quotientTag_mk] using he
private theorem nsSync114 : True := True.intro
end

end
end D6.NSGroup

namespace D6.NSWitness
open scoped BigOperators
noncomputable section

abbrev FF := D6.NSRaw.F
abbrev CoeffRing := ↥(D6.NSNormal.algebra D6.NSRaw.β)

def Avec (i : Fin 9) : CoeffRing :=
  ⟨D6.NSNormal.letterMap D6.NSRaw.β (.a i), by
    change D6.NSNormal.letterMap D6.NSRaw.β (.a i) ∈ D6.NSNormal.normalSpan D6.NSRaw.β
    simpa [D6.NSNormal.wordMap] using
      D6.NSNormal.wordMap_mem D6.NSRaw.β [.a i] (D6.NSNormal.normal_singleton _)⟩

def Bvec (j : Fin 12) : CoeffRing :=
  ⟨D6.NSNormal.letterMap D6.NSRaw.β (.b j), by
    change D6.NSNormal.letterMap D6.NSRaw.β (.b j) ∈ D6.NSNormal.normalSpan D6.NSRaw.β
    simpa [D6.NSNormal.wordMap] using
      D6.NSNormal.wordMap_mem D6.NSRaw.β [.b j] (D6.NSNormal.normal_singleton _)⟩

def Cvec (k : Fin 22) : CoeffRing :=
  ⟨D6.NSNormal.letterMap D6.NSRaw.β (.c k), by
    change D6.NSNormal.letterMap D6.NSRaw.β (.c k) ∈ D6.NSNormal.normalSpan D6.NSRaw.β
    simpa [D6.NSNormal.wordMap] using
      D6.NSNormal.wordMap_mem D6.NSRaw.β [.c k] (D6.NSNormal.normal_singleton _)⟩

mutual
theorem AB_relation (i : Fin 9) (j : Fin 12) :
    Avec i * Bvec j = ∑ k : Fin 22, D6.NSRaw.β i j k • Cvec k := by
  apply Subtype.ext
  simpa [Avec, Bvec, Cvec] using D6.NSNormal.letter_relation D6.NSRaw.β i j
private theorem nsSync115 : True := True.intro
end

mutual
theorem Avec_ne_zero (i : Fin 9) : Avec i ≠ 0 := by
  intro h
  have he := congrArg (fun T : CoeffRing =>
    ((T : Module.End FF (D6.NSNormal.Space FF (Fin 9) (Fin 12) (Fin 22)))
      (D6.NSNormal.basis [])) [.a i]) h
  change (D6.NSNormal.letterMap D6.NSRaw.β (.a i)
    (D6.NSNormal.basis [])) [(.a i)] = 0 at he
  rw [D6.NSNormal.letterMap_basis] at he
  simpa [D6.NSNormal.actWord, D6.NSNormal.basis] using he
private theorem nsSync116 : True := True.intro
end

mutual
theorem Bvec_ne_zero (j : Fin 12) : Bvec j ≠ 0 := by
  intro h
  have he := congrArg (fun T : CoeffRing =>
    ((T : Module.End FF (D6.NSNormal.Space FF (Fin 9) (Fin 12) (Fin 22)))
      (D6.NSNormal.basis [])) [.b j]) h
  change (D6.NSNormal.letterMap D6.NSRaw.β (.b j)
    (D6.NSNormal.basis [])) [(.b j)] = 0 at he
  rw [D6.NSNormal.letterMap_basis] at he
  simpa [D6.NSNormal.actWord, D6.NSNormal.basis] using he
private theorem nsSync117 : True := True.intro
end

def uCodes : Array Nat := #[6049, 19496, 15903, 14318, 1, 3, 14148, 2718, 9, 27, 81, 243, 729, 2187, 6561]
def vCodes : Array Nat := #[51651, 27054, 511784, 1, 3, 9, 27, 81, 243, 729, 2187, 6561, 19683, 59049, 177147]
def uval (i : Fin 15) (a : Fin 9) : FF := (D6.NSRaw.digit3 uCodes[i.val]! a.val : FF)
def vval (i : Fin 15) (b : Fin 12) : FF := (D6.NSRaw.digit3 vCodes[i.val]! b.val : FF)

def aCoeff (i : Fin 15) : CoeffRing := ∑ a : Fin 9, uval i a • Avec a
def bCoeff (j : Fin 15) : CoeffRing := ∑ b : Fin 12, vval j b • Bvec b

def productCoeff (i j : Fin 15) (k : Fin 22) : FF :=
  ∑ a : Fin 9, ∑ b : Fin 12, uval i a * vval j b * D6.NSRaw.β a b k

def classCodes : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 1, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 18, 29, 30, 24, 31, 15, 26, 32, 28, 33, 34, 16, 22, 20, 35, 36, 5, 11, 30, 0, 37, 13, 38, 12, 39, 3, 40, 6, 41, 8, 42, 2, 43, 44, 30, 45, 46, 47, 48, 49, 29, 50, 51, 52, 53, 17, 54, 55, 56, 57, 30, 58, 59, 60, 61, 62, 36, 63, 64, 65, 53, 66, 60, 49, 12, 33, 56, 31, 1, 67, 7, 35, 68, 34, 69, 70, 63, 61, 71, 39, 72, 73, 56, 74, 1, 6, 75, 17, 76, 2, 77, 64, 59, 46, 38, 26, 1, 67, 43, 37, 41, 23, 69, 68, 40, 51, 78, 79, 47, 80, 32, 74, 1, 81, 43, 82, 22, 2, 17, 83, 25, 45, 50, 19, 42, 84, 52, 85, 51, 77, 44, 86, 46, 87, 48, 57, 10, 4, 62, 88, 54, 63, 66, 65, 89, 90, 55, 60, 58, 91, 39, 32, 22, 6, 51, 63, 17, 92, 2, 93, 47, 61, 74, 73, 81, 14, 72, 75, 9, 70, 89, 76, 88, 17, 92, 71, 91, 73, 90, 74, 80, 27, 21, 82, 85, 78, 2, 93, 83, 84, 87, 79, 81, 74, 86]
def nsum : Nat → (Nat → Nat) → Nat
 | 0, _ => 0
 | n+1, f => nsum n f + f n
def allN : Nat → (Nat → Bool) → Bool
 | 0, _ => true
 | n+1, f => allN n f && f n
def rawProduct (i j k : Nat) : Nat :=
 nsum 9 (fun a => nsum 12 (fun b =>
  D6.NSRaw.digit3 uCodes[i]! a * D6.NSRaw.digit3 vCodes[j]! b * D6.NSRaw.digit3 D6.NSRaw.betaCodes[k]! (12*a+b)))
def rawClass (c k : Nat) : Nat :=
 nsum 15 (fun i => nsum 15 (fun j =>
  if classCodes[15*i+j]! == c then rawProduct i j k else 0))
mutual
theorem nsum_eq (n : Nat) (f : Nat → Nat) : nsum n f = ∑ i : Fin n, f i.val := by
 induction n with
 | zero => simp [nsum]
 | succ n ih => simpa [nsum, Fin.sum_univ_castSucc] using congrArg (fun x => x + f n) ih
private theorem nsSync118 : True := True.intro
end

mutual
theorem classCodes_ok (i j : Fin 15) :
 classCodes[15*i.val+j.val]! = (D6.NSGroup.classId i j).val := by
 revert i j
 decide +kernel
private theorem nsSync119 : True := True.intro
end

mutual
theorem rawProduct_cast (i j : Fin 15) (k : Fin 22) :
 (rawProduct i.val j.val k.val : FF) = productCoeff i j k := by
 simp only [rawProduct, nsum_eq, Nat.cast_sum, Nat.cast_mul,
   productCoeff, uval, vval, D6.NSRaw.β]
private theorem nsSync120 : True := True.intro
end

mutual
theorem rawClass_cast (c : Fin 94) (k : Fin 22) :
 (rawClass c.val k.val : FF) =
 (∑ i : Fin 15, ∑ j : Fin 15,
   if D6.NSGroup.classId i j = c then productCoeff i j k else 0) := by
 simp only [rawClass, nsum_eq, Nat.cast_sum]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 rw [classCodes_ok]
 by_cases h : D6.NSGroup.classId i j = c
 · simp only [h, beq_self_eq_true, if_true, rawProduct_cast]
 · have hn : (D6.NSGroup.classId i j).val ≠ c.val := fun he => h (Fin.ext he)
   simp only [h, hn, beq_iff_eq, if_false, Nat.cast_zero]
private theorem nsSync121 : True := True.intro
end

mutual
theorem allN_spec' (n : Nat) (f : Nat → Bool) :
 allN n f = true ↔ ∀ i : Fin n, f i.val = true := by
 induction n with
 | zero => simp [allN]
 | succ n ih =>
   simp only [allN, Bool.and_eq_true_iff, ih]
   constructor
   · intro h i
     by_cases hi : i.val < n
     · exact h.1 ⟨i.val, hi⟩
     · have hi' : i.val = n := by omega
       simpa [hi'] using h.2
   · intro h
     exact ⟨fun i => h i.castSucc, h (Fin.last n)⟩
private theorem nsSync122 : True := True.intro
end

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
mutual
theorem rawClassChunk0 : allN 5 (fun r => allN 22 (fun k =>
 rawClass (0+r) k % 3 == 0)) = true := by decide +kernel
private theorem nsSync123 : True := True.intro
end

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
mutual
theorem rawClassChunk1 : allN 5 (fun r => allN 22 (fun k =>
 rawClass (5+r) k % 3 == 0)) = true := by decide +kernel
private theorem nsSync124 : True := True.intro
end

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
mutual
theorem rawClassChunk2 : allN 5 (fun r => allN 22 (fun k =>
 rawClass (10+r) k % 3 == 0)) = true := by decide +kernel
private theorem nsSync125 : True := True.intro
end

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
mutual
theorem rawClassChunk3 : allN 5 (fun r => allN 22 (fun k =>
 rawClass (15+r) k % 3 == 0)) = true := by decide +kernel
private theorem nsSync126 : True := True.intro
end

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
mutual
theorem rawClassChunk4 : allN 5 (fun r => allN 22 (fun k =>
 rawClass (20+r) k % 3 == 0)) = true := by decide +kernel
private theorem nsSync127 : True := True.intro
end

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
mutual
theorem rawClassChunk5 : allN 5 (fun r => allN 22 (fun k =>
 rawClass (25+r) k % 3 == 0)) = true := by decide +kernel
private theorem nsSync128 : True := True.intro
end

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
mutual
theorem rawClassChunk6 : allN 5 (fun r => allN 22 (fun k =>
 rawClass (30+r) k % 3 == 0)) = true := by decide +kernel
private theorem nsSync129 : True := True.intro
end

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
mutual
theorem rawClassChunk7 : allN 5 (fun r => allN 22 (fun k =>
 rawClass (35+r) k % 3 == 0)) = true := by decide +kernel
private theorem nsSync130 : True := True.intro
end

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
mutual
theorem rawClassChunk8 : allN 5 (fun r => allN 22 (fun k =>
 rawClass (40+r) k % 3 == 0)) = true := by decide +kernel
private theorem nsSync131 : True := True.intro
end

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
mutual
theorem rawClassChunk9 : allN 5 (fun r => allN 22 (fun k =>
 rawClass (45+r) k % 3 == 0)) = true := by decide +kernel
private theorem nsSync132 : True := True.intro
end

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
mutual
theorem rawClassChunk10 : allN 5 (fun r => allN 22 (fun k =>
 rawClass (50+r) k % 3 == 0)) = true := by decide +kernel
private theorem nsSync133 : True := True.intro
end

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
mutual
theorem rawClassChunk11 : allN 5 (fun r => allN 22 (fun k =>
 rawClass (55+r) k % 3 == 0)) = true := by decide +kernel
private theorem nsSync134 : True := True.intro
end

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
mutual
theorem rawClassChunk12 : allN 5 (fun r => allN 22 (fun k =>
 rawClass (60+r) k % 3 == 0)) = true := by decide +kernel
private theorem nsSync135 : True := True.intro
end

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
mutual
theorem rawClassChunk13 : allN 5 (fun r => allN 22 (fun k =>
 rawClass (65+r) k % 3 == 0)) = true := by decide +kernel
private theorem nsSync136 : True := True.intro
end

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
mutual
theorem rawClassChunk14 : allN 5 (fun r => allN 22 (fun k =>
 rawClass (70+r) k % 3 == 0)) = true := by decide +kernel
private theorem nsSync137 : True := True.intro
end

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
mutual
theorem rawClassChunk15 : allN 5 (fun r => allN 22 (fun k =>
 rawClass (75+r) k % 3 == 0)) = true := by decide +kernel
private theorem nsSync138 : True := True.intro
end

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
mutual
theorem rawClassChunk16 : allN 5 (fun r => allN 22 (fun k =>
 rawClass (80+r) k % 3 == 0)) = true := by decide +kernel
private theorem nsSync139 : True := True.intro
end

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
mutual
theorem rawClassChunk17 : allN 5 (fun r => allN 22 (fun k =>
 rawClass (85+r) k % 3 == 0)) = true := by decide +kernel
private theorem nsSync140 : True := True.intro
end

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
mutual
theorem rawClassChunk18 : allN 5 (fun r => allN 22 (fun k =>
 rawClass (90+r) k % 3 == 0)) = true := by decide +kernel
private theorem nsSync141 : True := True.intro
end

mutual
theorem rawClassChunks (q : Fin 19) : allN 5 (fun r => allN 22 (fun k =>
 rawClass (5*q.val+r) k % 3 == 0)) = true := by
 fin_cases q
 · exact rawClassChunk0
 · exact rawClassChunk1
 · exact rawClassChunk2
 · exact rawClassChunk3
 · exact rawClassChunk4
 · exact rawClassChunk5
 · exact rawClassChunk6
 · exact rawClassChunk7
 · exact rawClassChunk8
 · exact rawClassChunk9
 · exact rawClassChunk10
 · exact rawClassChunk11
 · exact rawClassChunk12
 · exact rawClassChunk13
 · exact rawClassChunk14
 · exact rawClassChunk15
 · exact rawClassChunk16
 · exact rawClassChunk17
 · exact rawClassChunk18
private theorem nsSync142 : True := True.intro
end

mutual
theorem rawClassCert (c : Fin 94) : allN 22 (fun k => rawClass c.val k % 3 == 0) = true := by
 let q : Fin 19 := ⟨c.val/5, by have h := c.isLt; omega⟩
 let r : Fin 5 := ⟨c.val%5, Nat.mod_lt _ (by decide +kernel)⟩
 have hh := (allN_spec' 5 _).mp (rawClassChunks q) r
 have he : 5*q.val+r.val = c.val := by dsimp [q,r]; omega
 simpa only [he] using hh
private theorem nsSync143 : True := True.intro
end

mutual
theorem class_sums (c : Fin 94) (k : Fin 22) :
 (∑ i : Fin 15, ∑ j : Fin 15,
   if D6.NSGroup.classId i j = c then productCoeff i j k else 0) = 0 := by
 rw [← rawClass_cast]
 apply (ZMod.natCast_eq_zero_iff _ 3).2
 apply Nat.dvd_of_mod_eq_zero
 have h := (allN_spec' 22 (fun k => rawClass c.val k % 3 == 0)).mp (rawClassCert c) k
 simpa only [beq_iff_eq] using h
private theorem nsSync144 : True := True.intro
end

mutual
theorem coeff_product (i j : Fin 15) :
    aCoeff i * bCoeff j = ∑ k : Fin 22, productCoeff i j k • Cvec k := by
  exact D6.NSAssembly.bilinear_coeff_product Avec Bvec Cvec D6.NSRaw.β AB_relation (uval i) (vval j)
private theorem nsSync145 : True := True.intro
end

mutual
theorem ring_class_sums (c : Fin 94) :
    (∑ i : Fin 15, ∑ j : Fin 15,
      if D6.NSGroup.classId i j = c then aCoeff i * bCoeff j else 0) = 0 := by
  classical
  have he (i j : Fin 15) :
      (if D6.NSGroup.classId i j = c then aCoeff i * bCoeff j else 0) =
        ∑ k : Fin 22, (if D6.NSGroup.classId i j = c then productCoeff i j k else 0) • Cvec k := by
    by_cases h : D6.NSGroup.classId i j = c <;> simp [h, coeff_product]
  calc
    _ = ∑ i : Fin 15, ∑ j : Fin 15, ∑ k : Fin 22,
        (if D6.NSGroup.classId i j = c then productCoeff i j k else 0) • Cvec k := by
      simp_rw [he]
    _ = ∑ k : Fin 22, (∑ i : Fin 15, ∑ j : Fin 15,
        if D6.NSGroup.classId i j = c then productCoeff i j k else 0) • Cvec k := by
      simp only [Finset.sum_smul]
      calc
        _ = ∑ i : Fin 15, ∑ k : Fin 22, ∑ j : Fin 15,
            (if D6.NSGroup.classId i j = c then productCoeff i j k else 0) • Cvec k := by
          apply Finset.sum_congr rfl
          intro i hi
          exact Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = 0 := by simp [class_sums]
private theorem nsSync146 : True := True.intro
end

def rep (c : Fin 94) : D6.NSGroup.ExactG3 :=
  PresentedGroup.mk D6.NSGroup.exactRelators (D6.NSGroup.repWord c)

mutual
theorem group_products (i j : Fin 15) :
    D6.NSGroup.gword i * D6.NSGroup.gword j = rep (D6.NSGroup.classId i j) := by
  have h0 : PresentedGroup.mk D6.NSGroup.exactRelators D6.NSGroup.r0 = 1 :=
    PresentedGroup.one_of_mem (by rw [D6.NSGroup.exactRelators_eq]; simp)
  have h1 : PresentedGroup.mk D6.NSGroup.exactRelators D6.NSGroup.r1 = 1 :=
    PresentedGroup.one_of_mem (by rw [D6.NSGroup.exactRelators_eq]; simp)
  simpa [D6.NSGroup.gword, rep, map_mul] using
    D6.NSGroup.pair_class (PresentedGroup.mk D6.NSGroup.exactRelators) h0 h1 i j
private theorem nsSync147 : True := True.intro
end

def alpha : MonoidAlgebra CoeffRing D6.NSGroup.ExactG3 :=
  ∑ i : Fin 15, MonoidAlgebra.single (D6.NSGroup.gword i) (aCoeff i)

def gamma : MonoidAlgebra CoeffRing D6.NSGroup.ExactG3 :=
  ∑ i : Fin 15, MonoidAlgebra.single (D6.NSGroup.gword i) (bCoeff i)

mutual
theorem alpha_gamma_zero : alpha * gamma = 0 := by
  unfold alpha gamma
  exact D6.NSAssembly.zero_product_of_class_sums D6.NSGroup.gword D6.NSGroup.gword
    D6.NSGroup.classId rep group_products aCoeff bCoeff ring_class_sums
private theorem nsSync148 : True := True.intro
end

mutual
theorem aCoeff12 : aCoeff 12 = Avec 6 := by
  have h : uval 12 = Pi.single 6 (1 : FF) := by decide +kernel
  simp [aCoeff, h]
private theorem nsSync149 : True := True.intro
end

mutual
theorem bCoeff12 : bCoeff 12 = Bvec 9 := by
  have h : vval 12 = Pi.single 9 (1 : FF) := by decide +kernel
  simp [bCoeff, h]
private theorem nsSync150 : True := True.intro
end

mutual
theorem alpha_coeff12 : alpha.coeff (D6.NSGroup.gword 12) = Avec 6 := by
  rw [alpha, D6.NSAssembly.isolated_coefficient D6.NSGroup.gword aCoeff 12
    D6.NSGroup.gword_isolates12, aCoeff12]
private theorem nsSync151 : True := True.intro
end

mutual
theorem gamma_coeff12 : gamma.coeff (D6.NSGroup.gword 12) = Bvec 9 := by
  rw [gamma, D6.NSAssembly.isolated_coefficient D6.NSGroup.gword bCoeff 12
    D6.NSGroup.gword_isolates12, bCoeff12]
private theorem nsSync152 : True := True.intro
end

mutual
theorem alpha_ne_zero : alpha ≠ 0 := by
  intro h
  have he := congrArg (fun t : MonoidAlgebra CoeffRing D6.NSGroup.ExactG3 =>
    t.coeff (D6.NSGroup.gword 12)) h
  rw [alpha_coeff12] at he
  exact Avec_ne_zero 6 (by simpa using he)
private theorem nsSync153 : True := True.intro
end

mutual
theorem gamma_ne_zero : gamma ≠ 0 := by
  intro h
  have he := congrArg (fun t : MonoidAlgebra CoeffRing D6.NSGroup.ExactG3 =>
    t.coeff (D6.NSGroup.gword 12)) h
  rw [gamma_coeff12] at he
  exact Bvec_ne_zero 9 (by simpa using he)
private theorem nsSync154 : True := True.intro
end

end
end D6.NSWitness

universe u

mutual
theorem D6.NSWitness.G3_counterexample
 (hβ : D6.NSNormal.BilinearNonsingular D6.NSRaw.β) :
 ¬ (∀ (R : Type u) [Ring R] [IsDomain R],
   IsDomain (MonoidAlgebra R D6.NSGroup.ExactG3)) := by
  letI : IsDomain D6.NSWitness.CoeffRing := D6.NSNormal.algebra_isDomain D6.NSRaw.β hβ
  intro h
  let e : ULift.{u} D6.NSWitness.CoeffRing ≃+* D6.NSWitness.CoeffRing := ULift.ringEquiv
  letI : IsDomain (ULift.{u} D6.NSWitness.CoeffRing) :=
    MulEquiv.isDomain D6.NSWitness.CoeffRing e.toMulEquiv
  have hd : IsDomain (MonoidAlgebra (ULift.{u} D6.NSWitness.CoeffRing) D6.NSGroup.ExactG3) :=
    h (ULift.{u} D6.NSWitness.CoeffRing)
  letI := hd
  let ψ : MonoidAlgebra D6.NSWitness.CoeffRing D6.NSGroup.ExactG3 →+*
      MonoidAlgebra (ULift.{u} D6.NSWitness.CoeffRing) D6.NSGroup.ExactG3 :=
    MonoidAlgebra.mapRingHom D6.NSGroup.ExactG3 e.symm.toRingHom
  have hψ : Function.Injective ψ :=
    MonoidAlgebra.map_injective e.symm.toRingHom.toAddMonoidHom e.symm.injective
  have ha : ψ D6.NSWitness.alpha ≠ 0 := by
    intro hz
    apply D6.NSWitness.alpha_ne_zero
    apply hψ
    simpa using hz
  have hb : ψ D6.NSWitness.gamma ≠ 0 := by
    intro hz
    apply D6.NSWitness.gamma_ne_zero
    apply hψ
    simpa using hz
  have hm : ψ D6.NSWitness.alpha * ψ D6.NSWitness.gamma = 0 := by
    rw [← map_mul, D6.NSWitness.alpha_gamma_zero, map_zero]
  exact (eq_zero_or_eq_zero_of_mul_eq_zero hm).elim ha hb
private theorem nsSync155 : True := True.intro
end

namespace D6.NSPack
open scoped BigOperators

def pack (b : Nat) {n : Nat} (v : Fin n → Nat) : Nat :=
 Nat.ofDigits b (List.ofFn v)

mutual
theorem pack_sum_formula (b n : Nat) (v : Fin n → Nat) :
 pack b v = ∑ i : Fin n, v i * b^i.val := by
 simp only [pack, Nat.ofDigits_eq_sum_mapIdx, List.mapIdx_eq_ofFn,
   List.get_ofFn, List.length_ofFn, Fin.val_cast, List.sum_ofFn]
 apply Finset.sum_congr rfl
 intro i _
 congr 1
private theorem nsSync156 : True := True.intro
end

mutual
theorem pack_digit (b n : Nat) (hb : 0 < b) (v : Fin n → Nat)
 (hv : ∀ i, v i < b) (i : Fin n) : pack b v / b^i.val % b = v i := by
 have hl : ∀ x ∈ List.ofFn v, x < b := by
  intro x hx
  rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩
  exact hv j
 unfold pack
 rw [Nat.ofDigits_div_pow_eq_ofDigits_drop i.val hb _ hl,
   Nat.ofDigits_mod_eq_head!]
 have hi : i.val < (List.ofFn v).length := by simpa using i.isLt
 rw [List.drop_eq_getElem_cons hi]
 simp only [List.head!_cons, List.getElem_ofFn, Nat.mod_eq_of_lt (hv i)]
private theorem nsSync157 : True := True.intro
end

mutual
theorem pack_sum (b m n : Nat) (f : Fin m → Fin n → Nat) :
 pack b (fun j => ∑ i : Fin m, f i j) = ∑ i : Fin m, pack b (f i) := by
 simp only [pack_sum_formula, Finset.sum_mul]
 exact Finset.sum_comm
private theorem nsSync158 : True := True.intro
end

mutual
theorem pack_mul (b n a : Nat) (v : Fin n → Nat) :
 pack b (fun j => a * v j) = a * pack b v := by
 simp only [pack_sum_formula, Finset.mul_sum, mul_assoc]
private theorem nsSync159 : True := True.intro
end

end D6.NSPack

namespace D6.NSPack
open scoped BigOperators

def shift (n m s : Nat) (v : Fin n → Nat) (t : Fin m) : Nat :=
 if h : s ≤ t.val ∧ t.val-s < n then v ⟨t.val-s,h.2⟩ else 0

mutual
theorem pack_shift (b n m s : Nat) (hs : s+n ≤ m) (v : Fin n → Nat) :
 pack b (shift n m s v) = b^s * pack b v := by
 classical
 let emb : Fin n → Fin m := fun a => ⟨s+a.val, by omega⟩
 have hinj : Function.Injective emb := by
  intro a a' he
  apply Fin.ext
  have hv := congrArg Fin.val he
  dsimp [emb] at hv
  omega
 rw [pack_sum_formula]
 have hsub : (∑ t : Fin m, shift n m s v t * b^t.val) =
   ∑ t ∈ Finset.univ.image emb, shift n m s v t * b^t.val := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro t _ hnot
  have hn : ¬ (s ≤ t.val ∧ t.val-s < n) := by
   intro ht
   apply hnot
   apply Finset.mem_image.mpr
   refine ⟨⟨t.val-s,ht.2⟩,Finset.mem_univ _,?_⟩
   apply Fin.ext
   dsimp [emb]
   omega
  simp only [shift, dif_neg hn, zero_mul]
 rw [hsub, Finset.sum_image hinj.injOn]
 calc
  (∑ a : Fin n, shift n m s v (emb a) * b^(emb a).val) =
    ∑ a : Fin n, v a * b^(s+a.val) := by
   apply Finset.sum_congr rfl
   intro a _
   have hh : s ≤ (emb a).val ∧ (emb a).val-s < n := by
    dsimp [emb]
    constructor <;> omega
   simp only [shift, dif_pos hh]
   have ha : (⟨(emb a).val-s,hh.2⟩ : Fin n) = a := by
    apply Fin.ext
    dsimp [emb]
    omega
   rw [ha]
  _ = b^s * pack b v := by
   rw [pack_sum_formula, Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro a _
   rw [pow_add]
   ac_rfl
private theorem nsSync160 : True := True.intro
end

end D6.NSPack

namespace D6.NSLU
open scoped BigOperators Matrix
variable {K : Type*} [Field K]

mutual
theorem upper_zero_kernel
 (U : Matrix (Fin 12) (Fin 12) K)
 (hlower : ∀ i j, j.val < i.val → U i j = 0)
 (hdiag : ∀ i, U i i ≠ 0) (v : Fin 12 → K)
 (hz : U *ᵥ v = 0) : v = 0 := by
 have main : ∀ n : Nat, ∀ i : Fin 12, 11-i.val = n → v i = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
   intro i hin
   have hsum : (∑ j : Fin 12, U i j * v j) = U i i * v i := by
    refine Finset.sum_eq_single i ?_ ?_
    · intro j _ hji
      by_cases hlt : j.val < i.val
      · rw [hlower i j hlt, zero_mul]
      · have hne : j.val ≠ i.val := fun e => hji (Fin.ext e)
        have hgt : i.val < j.val := by omega
        have hs : 11-j.val < n := by omega
        rw [ih (11-j.val) hs j rfl, mul_zero]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
   have hr : (∑ j : Fin 12, U i j * v j) = 0 := congrFun hz i
   rw [hsum] at hr
   exact (mul_eq_zero.mp hr).resolve_left (hdiag i)
 ext i
 exact main (11-i.val) i rfl
private theorem nsSync161 : True := True.intro
end

mutual
theorem lu_zero_kernel
 (L M : Matrix (Fin 12) (Fin 12) K)
 (hlower : ∀ i j, j.val < i.val → (L*M) i j = 0)
 (hdiag : ∀ i, (L*M) i i ≠ 0) (v : Fin 12 → K)
 (hz : M *ᵥ v = 0) : v = 0 := by
 apply upper_zero_kernel (L*M) hlower hdiag v
 rw [← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
private theorem nsSync162 : True := True.intro
end

end D6.NSLU

namespace D6.NSRaw
open scoped BigOperators Matrix
def sumN : Nat → (Nat → Nat) → Nat
 | 0, _ => 0
 | n+1, f => sumN n f + f n
def allN : Nat → (Nat → Bool) → Bool
 | 0, _ => true
 | n+1, f => allN n f && f n
mutual
theorem allN_spec (n : Nat) (f : Nat → Bool) : allN n f = true ↔ ∀ i < n, f i = true := by
 induction n with
 | zero => simp [allN]
 | succ n ih =>
   simp only [allN, Bool.and_eq_true, ih]
   constructor
   · rintro ⟨h, hn⟩ i hi
     rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
     · exact h i hi
     · exact hn
   · intro h
     exact ⟨fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n)), h n (Nat.lt_succ_self n)⟩
private theorem nsSync163 : True := True.intro
end

mutual
theorem sumN_eq (n : Nat) (f : Nat → Nat) : sumN n f = ∑ i : Fin n, f i.val := by
 induction n with
 | zero => simp [sumN]
 | succ n ih => simpa [sumN, Fin.sum_univ_castSucc] using congrArg (fun x => x + f n) ih
private theorem nsSync164 : True := True.intro
end

def decode (n : Fin 19683) : Fin 9 → F := finFunctionFinEquiv.symm n
def topDigit : Nat → Nat → Nat
 | 0, n => n%3
 | k+1, n => if n<3 then n else topDigit k (n/3)
def negateCode (n : Nat) : Nat := sumN 9 (fun i => ((3-digit3 n i)%3)*3^i)
def canonicalCode (n : Nat) : Nat := if topDigit 9 n == 2 then negateCode n else n
def canonicalIndex (n : Nat) : Nat :=
 if n<3 then 0 else if n<9 then n-2 else if n<27 then n-5 else
 if n<81 then n-14 else if n<243 then n-41 else if n<729 then n-122 else
 if n<2187 then n-365 else if n<6561 then n-1094 else n-3281
def recordsBlock0 : Nat := 0x9a066a253f63cca8d47106092d406802502a4d7222c2e1026a990fe0d040b0260896f685932050908965a2b11a7f812c083f43a474d986fe0c8e213a41ca094040d8761153af9fb24aa5d38058b0490247219c3976434011736e845973824012cbf78d13da2ed60700e8101d1411c080518ec45222617fdeff3bc3cdc08c2023993ba8340f4b297b03eb306c045025e96be08f9ad684c06cd040bf90220140554c7a7872264633ba46f8a2410c3cb71e94d342712da40aad46dd660841e4b73b1e040a63f4cd96e044f0f0410009909ec451deab31ac190477a0820014302c30ecbb1e0f79b1335c4adc0fc08ebac92bf26bec10582017aaf1c07c053678410c8b1b1404a6b10994e403d029b7853d7390ddf4fedb36c8f7881e012a8d9af2c5cded46b50d3849db00ec0ac2722b8e906aedc44714df82be07404bfd5b1bcd23c2904769ee92ec503502a1b42702a6de517bca5df55f7b81c8127cc06d790c86c04647a98d0c580e005ac8353b48fc7d6a9473b24161a06e029824db60a4715b3ced8202ef3f036029e84be7d10dee7dacd8f954d5d01a818a0c4639b03e2cf2c837745b3980d03947c3fdf8a2c24d361d4a7b760c06605439418569b831d4be53c00e2800320dbb65633124cb6a7f7624a63a7a8188156da8a7df2ba77f5e82b0ec01e80c031ec0dc49fc46e26611a657799e205e053dadfe07ff58c4b91bbd856d5002e02973cecd9285618645c6dc0961401685bfeba9c9cadc5d5932c2d406cd80b00dbea2bd65e39d27af3b09ef6e06056041cc7fb4fdaf6b79f49cba2406002a023c4b714c15dd61f1190387ff2e014850170b7a396f7a344e7954cb24300a0258771253e62cc4b78158d77832804e105ed3a35cc9f1e4ef9e09314036019029d6f71b6a3c799e811ec9c46560130159105232a5d17f0a01cb70b345809408a5efb8f67b7129d03bd7fae83a0480528f279b9d03bbda25f7f2feb6b02302007820f371ee12fd0c3b88b4a981102b3550143586049af82c3e9525e408409f00e59f049a31926a4e14b752a040047797044ecae3bcb8f60d605ed501f02664dcb20d25eaf5215bba05d7d80f01200448aad8e0b4b95e153914c7807408b44d6db634ae62cf60e1b0740603802f524db6832fd912fcc1fa9b1f301b0263055d5a1982c2d291fa2e3cf300d029f2e932b1e75c5e0cad5f0d2d9006414518c1c399885dc1c9f2876b810030043b238c9e5bb0c21b6a3520cfe10170236ed2942388cffc101df6e4ebe00b01b09a9e642d24d88d53dff0278840540651194c03716507b5bc32ddb3c8028046e3c81f72ddfa48bf5bf508e3e01302217b33b5a7a7cbd273ed579907009009ad3730cbf84617639a70558ba0044095dd35b838634b819406b308584020042bf0e2aaed3838a6412614414000f0055852176e264782263a9a01e5e0070004d4d8e79caefcde2c6c765aad00341e4aae6dfe5230c1c0276394fe76018046e1291e5e60b8cac468f601c9f00b068ad0c49c8a0d50e43e39e9f3f0005015e7dd879ba8dd75f616be8a76dc02414c9d7d6765fb4a1e73e14ab5aa2010057d68f9aed8165b7e379d64593f00704a2e0b7dbff68b26f529cf5aca080301055f9503d60e2550b11f4ea262c0140cfdb4055397a6bc84cc66efe53c008036fbe02bb710d17a4c5d0f97221003037a341ded61b78b6a111e25e2f0801011dbaec606ec2e35b2305a0ee1a000406c7d1c406198c5271e8e1fb1770000004c32a4d5dc3894c3edfe5c5e3a
def recordsBlock1 : Nat := 0x136023dda295332252567ca5523207b09a0221de423ecd7204a0727a1e2da704c8118e33bd9f0e08a79919baa519e0018082b86f310ee901e1257574048a8130036d534862c13f8011edf24f207d0970211c83fa24ce04fdc84af9a0c0284b010d485cc19d613426b9925406b08254044abdabad366da5380e0afe56f812804740c1cdf181090dfa5aaaf5c1c09301c1e17bf03c5fc168e6cade996684901138693b39087a5aab7ab26c690424471f38e2d762d30538e09f8eda96c12036f59eb77f9373800c3f83be491c08f0009cd363710285487d85aab789d047010404b438682c1a9fb2ac50c81f42341431587084e5024e712c79631d1a11802a471b2bcfe9198525df86fb7c608b01147614f9d59e05bff250a5576d84506b131c41103300bb946dbef1aea422404d3590a64b2bc532d10e23b69e811002e1f469ada23320f45ed3adc37d0871a325fe90cf3afd5212d74324af384302970a3f8eda58d66650563f9e0b82140a2416a88cadc95335b64f5db476108040b3645fa8a9653e54e7f0b271e083034c36223e32e7cb2bd6da04b4a104100acf3535c1f7ca38ba0424d84668204644c7f716e1a6b40fbb58b81b72a10002a472b50c7c500ca2717211d2bc004023035c7abb424a49eb09e69938503f814d89399f11dda1fa6aabf5de0701f811cd45be8718340b0a84f10bc2540fa053702a49aa411f06e9be989f19107c0db1067553cdf54be79b06e0ff2583d8a27e4838bf9b0eb62e0570087ab41e8152e7cdfe916faef05e7367a2cec0f220ef72685dff702dcec9776486ac07801559ca8cd8bebb8bd62a151a2c983b8482f137a6ba6f3a7ef98b8751fd41d861e47fd26478d3d43176aceb24b80ea016ecf46998d9565c95cce11194f074177e0d3b92cba222c9a128cb5d75835013f515977a5a17b5af6cf5736b341cc52e997f7eb7231e32edfb6815aa00e42283a1c6c755857f37b44b2a8e9e07114b60eebbce1b2b582886b8cd53903801437af06c7a461e5f59324debe401bc0aba86ed3d823abef0681c4fef8e0dc052c4d17a9c6b0f360506a1e1f1f06d0ebee6166d1392605b16824a541a036010407289216a433678f63615ca601ac09c1d04006bf8ee257dfd73502060d42d42bb3a003cc18bd24d6b8007ba069028b072f6c21b04c6732943eb3e28340100ce7e070530f599b6d9da08ba419c0c3bea642b3ac7b148b5792e047a0cc2a7a057a72dddb2788ba7061f847065141a931b7bd302f819571d6fa482832013b7959fed481d8619eefe13ec8018c08e449b66685e710296046b1cd180c4046c984210a9cdf7fb9559cfb657061020e7711d4cbe4f56a5946429549030014284ee8d6a1231c266d50f6928c17c094fecc0e05610fa82e2fe298cd00bc0a2c7791450e1646e43f0e5529c705d13017063ab64ec2223bc9564305c02e001723fa82c311f6945c327349bcc16c00a546ad746d2a5e67c8f93ec65a0b4050fefc3fbdbaf446d621d11dd79059022706091c4133ba5f563863c16682c028a4e479c701e01f43971d130f2c15c0a628ca89f670ecabb292032fcca0ac025b2118347246bd197c3390f8920550200a2c7f7791988f2113765ff9782a01343792b7015a80ff5948f95e2fc14c0531e6091ed97f36e689b2c7647a0a404189e11d522fae1fed3664d4840051018a7b3202b3bdb60cf83a21cc6a0280919bdb14e720f182a9421303949c13c051d1e3f9fe530bcf8a4d786010609c03657f59aeea382ecf67fee258e8
def recordsBlock2 : Nat := 0x17a1602039f506bb4f4b26ad227642c0e402517651eab4dc5b22ab8ea087c30718118caa23b0a4248abf78960a3520388091aef37d8609e98689497ea6db41c2022480ea7a48ffc91a936ef70a860c40297c0f2f954c4aa0b714ad3a32687000dc9d4d67f6e1d5fb4a99640616837c14eeb8e4f39a00c171d44732e7ac1bc02884a95f6cfd42645c2072d35790dd23a85dd557e701645b9eaf1fe58e06e010ac03bf8d1f3fb72df7e99c293036c89cb31cc26a16deebafdb6ca0cdc1b41ee7584cc9190ba9753d58e916c40d92151b2a152ce6a6c973cd249ea7281881268601e4fc7e3d24346a7a30ddc36014426ec7c66be8a7fe48d83f38ea1ae0535352625ffea0181bf89adae5d0d6052c801f13911e24065202873f0984e0130d0ec384438f3f65defa787680354098b43bc5d8b4f537561c9ab34281a80691d0e3a9e84d55b2b8035693830d3023d5cd30adefbaf0b092111d6ae86901822608138e94948f26eda9b88f03440964c71bbcd8a9dd226c432ed4321a0403d82bbd721e3bb28c1b3dc10970cf022a65767a3e27b3f1038606cf1e00c80a276be68761c2a2b04a09abf29033804aaa72cb3f94a9246ad0c900b7019a04a88f30044d4932ca4ff7a1b5ac0cc02171f5e10b054c530a5dbd8a7a00658291b4564a56a970ff46983a0d2f4328051fcbaf58719bf782dce363c41419204280a8e1458ff78f57ea9b926550c802562342a87f281c28189bfec5288638120d3556c14c959f82049f35249c31808c1514b8438e39aec87b403eefc18a0509c28d33ac87bd945e785afcf60c40137057b180d90962bc61d9ec46d0618044a648bdf4c7b8bfb85587580943080010848bee54c23eec967a904c601823758592b08b824bb986364f30a850c0018c1688560134c7d4c225b36dd485f80da35f36bbbf3181d658252a7cec2f81420780a40b7c884c01f501c858e10e0a4a4e45343b4b134e4a8781a5550bd0286cd14e724e94a532cbf8c1c8b85e0ab174df6e77186f687be66e84a542ec0a0d0171ea452a06f559eea7bc9606a0506e62ad3f763e007fa551484870ba02005328089d593d68292f08d8bb05c81a7f9a7726dfc1c76c03c2837bcc2e00a3807170de02b11cdb262ab25cc16e04f5c67d37357687f09a4846af1f0b602012ec2b2a0bfe6739e92cd3c8f05a81c7c8da3eaf0afc37cc735a8c8e02d008080fa7aa36decca282a3d781261663e8ce63fd4bbc142864bc4d766680b202afe4ff548a739ee0576794b2c185881ddf678d13ed025207cd4a2dd41c2c004ba2e6e74bc5b5583c810aa7cd615e02be2d0bcd9bf24cc2d1d1cc60cd0ae14a4227be83781c347e5187a1e898568f1374c18577747dc331ae7870ec02b0303a198c2dee5365968600d05f360be034ba40a417c2fcd7c3dcfe58a000ab00536a753d813e6c1aae5e2e11078550045f2c6bcc004ebcebcbb44438d82a400844eb39d4d6ba9e60f88a0f4281500584fbd237e73bdbe018ffcebfe10a7026d6e4a818b68889d8b749c09d58530a81c7469a566d7e26b41e4107f54294081d2cc11740723094c517eb52f01482a8b1134c34440bb5e7d8ca802120a302a4c620851b8bba037280eb3fd2051013162d33895815f257f631b9e418284751c5f1e25f136973630d7bb7d5414002e689cb395c297263cbc7bee81809f050aff6639c2491d94545e1f6ccf04f00cfac6f8a6f64b1bfdd91e38dd10274059f41c4cf85863a34c28a6285f41380453b31bbfa4cc7aea1eec5d49d4
def recordsBlock3 : Nat := 0x25e040041f7a230e456b5e99986a7f612e01c0834f4de8e0ab89814d7183b489682a50dde24721f859c273f61483404b008205f44ce3feaac87c207662b622560b1cf0e78a9d8cd505d62619608812a0199c5e1e456a950a54c7df493a189481025dde278916a066bf562d818f84a00a291cc27796e6e2df17b440826a24e042a87e1a764f4af5fbf83f5c9e212602004cb20d07dd5ba0ee46b451d50928a4bdc07acf70584b5f7ccc33cce84906d865a13ae70d1581dc171aa74102460056d4022e44c81eff05753bba1d122001f1e86b1c264931ab2d7adbb9a0908142bac5ee567fe6dd3d1a68004984800a4f5716b849037a1facff401fd223e02583daac9085bb21ccd278ebb99082016c0effebc45fb22033b6b9fc3508f01016abcb46c448d1f2dd11841cdc474093d1dc569d9161f97ef389bec4823802de5dde70afc544b66724c883ec11b01182806dda664372f94d0a4b55008d011784a4509cbeaccc5f093411a1046408cda6db49123f44cd84d37591882300527b63f5109a2434d931440c8e2004053e4f43bcd80252bf5fbbf6d8e208b814f1b55d39b7aaddc142a93ff3fc3fc0a1aef20a3b3e585239ac239a2cc22c2c7510c829663f059ec97645431c115028308ea4eedc92f52ec261de80e8350725c6710e8574ca4066fd4ecec144500822c1ecb96eaddd068ef599dd102260224da23b832b8859dac979b96611120d0d3100dcd5d7737f4617de7468867811ceeed9629179d0de099dee8d784440ab06bba80a6f9a2de9ebaf80406220046c9171fd4572017e5cd199233010f25af912a6cb77c026492b8fa15518870047313c8474e228f81679b4e35c04343c222b9c7bc670a99b50b19d4ac2218002452ee39081c37390daab8155d10b022489167743f16575b1de0c82bd885012a3f955140a606acbee3c53644c4240856f06bbcc50665f9d38e9ad23e2100433d264b4a0690670f13f11a8b110702a33c31bc6357b6cf9b6c0f4747083014fc5454ba2d90073c0fe5930360414089d69ab85102efa4e08f1e4b9801ce04c8718ae085047c6bed2e6fd4851040270fd96d4cc4aef64ab6327b32f88190512cd7b7e06e5acd22d7648bd0c40858acc6bdd993d75d0096213689782022a0a7a2ec3a36b8c2ba511ef39d0100042ee98502af9041924f56dd2ea007f81514396fbd327b6e73f9c7989fb43f810967c1a0f36bb20d65cbab666d01fa0568319cc63a63e93ad8d336e2890fc02762786a61d3cc4d6ae31c5846287d8f9c53d3e2b0876c6b195d5c9762c3e8529c4e778030a58f766e1079b3a41f2040b987fbfcf46763f3d9b68aa840f801789d40a0f4fe8a2de39e7606bb07b80e153db05538790137d90f805d843d8080fafedfb72ef05ae3b6708acfe1ea04547881f3237590547a3a448f2e0f41c2457e8bb3d6b896e66f93fb4c6079804b7f5498f0fe029b4e1b0ec9a243c802ec4f7da09fca6128df4786e6421e20565b610dcc053a1fac54fa1593e0f01a05cd55511bf9dda88ffdec97df8779259d4133600a80201d3bfb2e5b9c3b80aacfdf746f3fedc22b3136721941da021e3cf227d9409a0ae3365c8c6c0ec05060c408c9d4ed9d27ef6d5bf158758090dbefcd7d4f480c0c441cd11a43a809c95ff76207e1f66c48131a8b401d2041f99a40f4920a7f76b69a8047b0e8058e82a456e6b543a1b3b41f28050738296a113978eda16e5cf3bbd19db839808406b0b443948a90bb7e58b4e001ca0534e551e30159a7928ed62e9a0e
def recordsBlock4 : Nat := 0x2e8040a09e474385373123da17925fe173059fc403ebac6a0e70c59cc252720b9159cb3eee1041afb9d5aba00e2ce85c408937ce48a7ea68b52a64a0080422e0031eaa1e53a343be62da337f024216f0226d61d9534b06cd99499c9d0638b701a3916f24d48a592f397e6af11f05b4366e7b4f9664ae995df889be564e2d60423963cb616848a99d7d4674c1116c057215a656e1e85f3d885537c1988b588c46904a85019ad20c6fae2ff3dc5a83cd7200ce4df20fa4a0947211a5a2d200443a1f0e1a6b8b3258b20264b41680015fcc8400ff282bc70313efde98b382804fc5279096e9f4fac1b0a079c27408e60a0f4edab2866c6fead77cfa2cc041427105713087dc48d2dfaa7bd1652a6dc467eb07a1216b47bc9869ff04d0a93dc7bb0ad00c0375d832e7d0001c4a6e7a1b4b40f7761ef13a75227682c80534f4e747ae0193bdc480dbd7a303301ab257391ae2002187b09e23f4a8b18101a7cac5dcd4c00e324f91ba1205880880f61f5cb3908d10e08c0c801600804cde8de0755b5c3d226945dbb241610278e40f3f4e82934de2ddcb4c300b00a4e2dca1448d454ec155b921d2ac57c0951f1a63e499a8536a27f37f34a2bc04caa0858b8ac505b4243e7748e715d14338e91acb6538f8a6a51d7834f05386a64da3a9a8341a780083ba317505700a00cf85675b545d1180529f4bf22b60a51d03c8387f9133221f018157a15a02194bccc4b2ed16f1cf4791933a0ac80cc1847236a09d06f3fca2711c68560085bd398039a259b2233eed900002ae50543fd215f095e21fcdde26618b15602987e7d4c33dea59a3854c229020aa8795e4a0d75604062b3cf402e310c5506cf6619a57e1ea6c6da9ce4d17ec2a6365758aa29a7cd40e050db7becc7035143f70f598b8da78a4a5196dea570a900dc8f7b2182e91a9d753ffc7704854414e49eab9f9cbfa3b68419df5dea2a00422122867958dca4cbc9204b3fd14f0d286c06ff23a7b5b19bbc586e1d0400ac04ca1f45710aba1c7fcab85560538084f98ffb35e8c99454ab3da8ea229a040c742f2344657fedabfd1de24b14c0266b48d7883213129ca8b42dc4c0a58aa473ffd1360ec1d71f07297f59c5280a494c4c10b921c926dfce57210e292043b302ea8e076cf7ea03a7d8aaa1480247079e499b1e65233bc11514c28a3810a99b73dda9e5c1aedd64b969ac51808640506fae712ebf68456ce162028a0404d904b478b84ae38c208c977b1440162d1b7236659567b39679e7dd38a18116cb01d7eb48391af873b0445c050806397276251f588287f668323cf4282096f17db1fcc0f1bb6f187754444140052138c36d05894ef4f835206c1789f8d460806535cee56f6cb23a3534a800c052e1b9ecba715bd03d7351ae6a227c020a4314678705673a027e70540613d00104c2970fb76acc8566bcbab2509e1393380e51a9993c357b05b7a7e0c4ec25ec27aaef7f8148e65b246d26260320a7c1da163857208ee85e4c4f68213a026a3fece42bdd64a0ddcae933218748680cc7e60de3b1940b8a3b9b63b04e40c7ee006974da8f7a6c280e11cc6270053a34d2854d6baef7ed37ad682e137019a7d3fcd5d7041327e2bb4938309b014c87ada5ce22eb35fe6aa3e5c284d40a0eab4113754901351c6f46573e2680401c94fa91e256c20f6040d366d1330122bcec35d03b7cc7c2f35ff91409913446cf39669385eb76cee4f460dc4c4587b1e44fa9b49c9b89eb2a008622600410c58e563b0526e843fccc30f1
def recordsBlock5 : Nat := 0x2f60a760d8dd9aec92c2d86a4a665a51b801044b7a1fd4a82709c85532fd1f8db8b237a3f948c0475e02dfd6abf91c6d806cca03f222294be67fa8488c69e36a0a75dceffa99a92bb6e38aa234521b402579925e474e464142ac1a8bb530d99184c49b918e061d4cabb17445eb06c80807c09cd115f1d2fced696a7ba0362040439559816c05a9b38956353461b0020134fb3768e87bb6d2a3db571a8d781c4daab1d3a1f2c236e32604f7886b83d483b2a506b795b00459217cfba35a00284135b2ba492a6150a6ede8cd1ac0001f6babd42473e9f4cf5d5c42a0d58206a05061932072dbf7dc2ba8fd86a85406027f2ef0167b844c568fcc263520349a65208b7cdeeca49e5f05a5b1a8024c48956bb3b92883c6b184771f0d38109913df4c64922799ae575f2c98698551a0fbb0ca0e16c12627f31762634a043c078ac6d0f8bb5682bf5345451a40164e8243b983affe9a7deee2fb807e811dee9d276f77a5e1591f16940c468c09cfa18114ff8b277a0f2a89d3be344071554df13351e528fd76e5a79591a102b12fdfbed8f1e0a4181d97a9f38d0011226a1f7a85409c69f4da74cf3867c0931431fa2946d6b805a7e6f8c7e1fa0502fc3c424e0920cee53439f81619e0d047c34940a0e6fe63cbca41cfe8ce8135d2e587236fffc23f17a042b1867008b0535513bec5f3e2ce3aa653c23360639c700cd88417a60bcd225b00219a0504ecc0cd6e06880c94f4fb4a488cc8b072993e836d04e80900b08edfdc66008548d3e00eb2e501473990b1f2e32e03073b1fdf105b525737d817947d19602249da217c3642019d80345a44203b0029b1b0401ca461d5afd054c56a06546cac5b142f106e0e7fedad3f1fea3281e1ab4d6ef4acd30c041331b857c19302b1d0bd54258fe52c3cc74d35990c9013cdeae6141739706bad4566ced03fc0af7c8eacee64130ed2bf60ef0823220a21120298df9a5b19e60e7c53271000401633b0e3e077373b043a65f2f05a014aa8fd3d9a3248b250f30371c5464008aad389372f74cd9ec3f13b7c6a31e04338cf49013684d37d1b206203118e014db10e802faee21094a56e05180c68098e0a03d945ee4d8566e91d2244630098350eb39bd31c2c692242975263162a00200b9af2de799ebcd13e143618a1a25054f854aea026e8388ccd1c684001ac1ae098f5eff96628321e092946240819e74bb66fe7e7f2e3db03b4b03102b0b5b963c601c04cc649ff992e71872d18d5868d981f696d3b204bf6de800964c3941187f2bb2ddca31cb65c286181658591ccb05f69f058e25484e7830a050db6ee18ec1370ca12182c677d18401220bfbeef13bbef0b9424cf85b0c181402a1c4ca67f49943b0b926519c60808cb41fba9b21210e8d0ac28dd7e302183bd59602125d1661f3a4e2ca511800f64e8594c8cd024dc735e16430b8bf80574015eca9536decad5f24016045f8000491781ff4e17e615371339a102fa3a175c9373d8e10908dd9010351e17c05063394c68a5a2bb5ee5cb378748bd8ade0b310af5efe6021e28afa13b85e835c991ff00ef69a9c7bd05bef45c1a6053981ceff78295e56daab6e35551792488b624cafbcb81fad27509cb268bc0100041c571df4248f8d52d85491c0640869dbf97f53d61b192f6ae5b08e2ee0a09b64bbf368c41377ed734767402501310595ce5935438938762a0a9782c82d47d2a30599cf0bf37363d7a9c85d80a77304690005c28c50b52dc63d62ea051a803deda01971be0dfa92b14b
def recordsBlock6 : Nat := 0x3f6043e08b2c100f0b9b93e210725a3064023dfea886152c1534498c2e47f88e1868170dde0d8dd0e665fff98214cc7e81494b317f4077937eadf21a76d203f20a4de1bab02a1fdd01347127f8f51f80278630b0c722fcfa31c1f297bf98fb813c3b8eff318809bc6c3733b24ac7d815a1f2b2a0dc8a4287eecfb827323ea0447fe2ce4cefa5dd43f1f30ae691f4018a28fd50df3417d8888e63fe600f98e905e10035c72e60ff7bc438a99c7c80192ca6551e283564e7343b776463e21e158737da0f032a45d8b98c70221f00f45ae2736cd6192478d4adea6c880c82852d387c3fe86cea6a4c4dcf74c2005676ce60d481a152faf2c0cde50c3de05291bb34e1dd20d3c3806a9781f1ee048a9c4af66a02e5bfb466ec0f9b0f6819ef256cc1059f1c9fda9aa184a47b00817d686594dadff2af7348a355404a0528b3ddf6f0487d930def3f4b851eb0200d512c645180c4fec40a9a9af8f500c5bf92ceb499148f15531d5dc1c7a441181c4a5db189c1b90378e616c63d0050dfb7256d4d0cd631c7e98f32c1e7012cb66a5fc8d5dc4f6218f733b50f30182c710b3a976be80606f1e23af47400a84901b80e820fd359ff000927803a1a003cdfffdc7ea53e3cd607a41f1e5028855b2cff3b2db0f9edd47f5858f2011057377f71fbc7df3712361bb9078c0800364f53ee8f20c7731f31d94a3c4047b957e8f1b163110703c25b1491e10247cb7ed292796670ec552c33040f0013bc25a6a165ce016c431827ba0c77c341e9a7fe73ca0c848f9f2b86da80c40a61ab9db1f542f8c4e8609b76dc1de024530245cc0097c0a7972a3a4450ee975ae2d848d0aeeaf99c24b14c4207703cae0823f77e32af51c518f376dc3b63608ae94ca87f3706d6c0da5215c1da02219c19172050754438a068cf3581882d5b4702b22d754505de0b645f3076468f49e5b95acafc3bd87c188799a3b0025b14aef5430d17993bbf4a2be91d702a1d1cde633bdbcd260c97f37da8eb012b9d346c3ad15896f28725f4ee075409efd2949d990140fd6fef0719a20723d0d6464606ec5e4a4cff48e94621d4022433e9da984161364260826f440e98a1698eb325958a84a6151f9d335c74838106afbe86ec17636fe4ef7ec7c3a20a1d67ea3e5d5729f2013ee30dc91d002c1cff46656894b63a7dccba63d87e82345b41cabbc7726a9b94975a03c06406a82d8e141cfcdae2a7af076ad039e345c5adcb574d50566cedd2ad10d1ce02b4d81b727a76233180dc59b6a58e680e04496e20da1301c20b523ff69c730048e54954d3744aab39c1e9ff9a0396055eb4d58044794b262bcd27f8f81ca15429a5f791f7fbc3fd8363232de0e48116aa594de147287baf32b1a92b87200415bc9d44f43ec51dc5ab5c9f6838e08e5a28022cb0ad0463aa158c2f21c61b0182b5ba774c9ec8259c096bac8e2878b7a54f0f3d094ae4fef58dad1071025c1cfe193b5fcd0165f7fbf384e38604649b4df8bb9932ca595f0276db1c20203cfcacd6f311a46a1f71b1b468e0829bbc6d45a973d9aabb46e966a0870010ce305adb691e6cd3cce2de520437e048ea6af4d78837383346538f9fc1be14688bae02ff65adb647438786a70d4819966a1b89c3c75f08b318f634cc6f434a166715e61d44302144bbd5d620861a6edd8795752a1fd1a6e37787bb1bc0219e4a600adba46ee4ba1299d7f0dd815389d98377cc83bca8fc887fe4c6e808a07db737407dcabf3e5c83ba503720400982c4410da35cd99d510a706
def recordsBlock7 : Nat := 0x4280521f2e3f960d922ed7ec1604b16239022569f061697fe74883a5ec676e91c00bbcfbe84c0cbb579f1b87c2ee20094089000af9051e445ea6212a77d2c0101ae95078a8565944184619123be52370212ff6bfa4f42c2032ea22362798898140726ea0677017294f7ff1b3e8c0600a2bb36890b054a2be63410b643c46c054dc61b2257ed1b0db01e5a7a07235023e3ee94f56cd080d561050368911a00be6cffdce657bba566961ff47848cc6e01664accdbeea86c062439036e4641e7856dcb3bcfdf9dca1ca3906ee2310060833fe5c6335ffcb457db3aab083012dfa5aafdb2122f6fd3806adb088c009b1eaa002ef098b38035ac2583045e0a239f685f534893eac1c49971f6021029ef9eb1a2a061a7a182206df3411700be3b58478fa6ecd638b7152781c02008bf21ff0eca792c27a3a0a93c4c45a044600f93f4741ff3cacb33001de22c021584fab4c7dfe8c8e870df197111580825b74384b19b3ca59aa269eefc8a80856452538b799cea77129f2dbf045204313c446f2cc26cd386cae804c50e702ae7c145459dbc335c55ff4bd2d11401c2415001b44aabe3ab82fdb14fc174057ceb36be6b0362304e3aef97cc44e043fe8b674598979764928aa6183226029984680f3b3217d7257d1d24f491297994f28d5c4280000cf8b9ff7e848900537ebb87fafb1cbf95b28ac958c44605494e57fae5cd409e638c0aa7c6222050da576b866a65c9ee161f954e19108102c679558e9e3d05e7e7f246ab88802c231834413fe0ce4277f9bdcc4a43e043d6f9fcffb2b948c0333d0e3c821e036a030ef2ec7ad0e46c27ebbd8290e8006936d330d187fa5b7a49e4ddd88703c571e318d85973ba738e392f02e4360030a2b603969a863eb01013476b21a0283da0a88969aee26df9961229507e0128787ef12b5589e6226b8b80730864042734eb79fa00bdc0c7e7c04f960ce04aa8132ad69e3ca4f0b4a55475b0e501060b2520509ef97d4015021ace10c029c8d91d90532c24c4e2f5e0819885c0aa910b4f19dc685271f7c8cb0a404a0318edf8a644881c1427208a5208216028b34bf3d41d8ef765bef5668160d4811a2a4055f59e194485b8d752a94854051d70f0caaead354d914f7fca9c100286c370fb88b2ca31cdd538a4f21214025cabf9cff1a2602aec29072e181098f1869dbab0b69f3a29011e8872f80cc048a468101c853cde3cfd7aa5150424044f734b5170880d42766cc010982110525276925a59ea8d7a4412f82fc90801172210ecb7c64d6315a093fc75c83c0636c59872ab09cbd5c240524cb041c04100d77c01e3ce4a8ba752eaa360c40237864abbb5dd45f1ff2c50d677106811e653b5c64ee5c794259994265c83008c709309da090d1a3d4d4bd64fa416053917e3fb0ef6126d34d063e90d20a0f74b483f8c69805394360d56b9090484b1f65a874a0acf7e8ba7fec0af8820014728204c58eceba96f0cb7dc1240e0405c4c1a7f4b4224485a215a8fd206173fb52539002c73c007e8961ce2102811357342d004365959a52efa2e3854014dc49dd69aed5ca65e02c9006fa4080483ab421fadd5713a51d91ba44c2030404a76b4645d14adcf619da71d410101898a328a4d56094d1f068189160804a06a98ed1b95d6560ef419ef6c4c400045e405daf0200bc2d0f621134f91ff01362e2fd4cdbb5d67b721bcbf030ff010892f7b8e11b54ee195a5fc00507f451fe13ae09a82da447a9eb80291c3f8040ea756443f0b8e27901fb8b92a
def recordsBlock8 : Nat := 0x4fc02d563793da8d977591372ec0aca069022379c1d6d2d629b1acc59ff704803811b0e8b58c6ca527fbdd65369a349f408e0f0f0f3ac0727a4b9b2cdecba4f804379203cb3f1665ed4977af15cc27b023b5426111d1eea2d594a9e5ecb13d011a736fc95f0d29662225fe3f0e09e406ba50aa6bf4ef0497167f3d6a9a4f00212e83c9567b80ddb41d930cec127702c2a0cfb071c07bf1019327fff293b00abb7d052f9b394a0c6dd7c94b8c9d4001d5f6fecd9b5e1b96471be9ae44e8016251b1cdc51e34e61c8839052e273002b6d8b631b0d75b8a2df9afca413901525d3f7923f6dc6c8e64f556d789c40d2c7078226a0937a1b6859829c24e004a2385acea5b53862e3d0ba792026f01bd2c81132623a652d23e7a7251812814759b984172b8e7b5d4986cbc786f00859e11257bea58dda6897d4f2ba4dc05313073f7b2b1d775e1dcd9396f1c402b28f46696eed40b20636d46bd5136814493d431d1796ba2a24f00606589b005f37402dd27c69cede66a09a0224d60445d51d4f12b9a4434af9e2d85b26a120bcbf939238d2b880017648411934812783c17a132c0f3e75a3173b9489a01679eb90cd46e3f18c56d84cccf44ce0420dcffa5d1be524e3820c68d9d2660240875e7a69d65f554e8d5e67ff93280cd13410b3bd4c65fd43a8f33fd89905a5e257a7c2e4d0ebccbeca83f424c6041c104534ff90504ef8cc10fe592620217b94e41e8283dfa16acf2dab113082abbce71e9c80d0cd9fee811b2e098008d56beff608c19ba9ff7ec2d61a4be28a59aa85a6899fff83dfc46a9ab25e0518669209945f8334e66ae23a2f10a07b7ca79c47cac682c98648ca1c4c9743df9056560df04c6b934290a1e2a4b81f2558205ece8801151464912d2725b02084028011df7e424170372839d92d088254190e282b2f2cabab8a3368896408c12f1fbf035c94937c38aad4a40100468732fc68ae964dcd69767d9fb258015a0325f9b874893819b92184cb92b8102908f7ffa183b094a7f40aad0c95804010942961dc613aaea5a451ddc4aa0aceb9c74be54ae8d358caabd017032026954384c0d1511eb2d3fd15bf092a0105eaa59dd02e5bd08ef0cbb32b894c3843ad5885580e4a8d997d507c9042802b93666cc154c5b6fe7d58e665b2520285c486a1f5cce23b35c955ccc11288119558001fd3b2719f121f6763348080a0ac00f369c5450cb65579fbec24a0051efb9be7d6e73e2a2bd7dc3ed324f0170eea796edfed1529e743f25e981a81607c4f6ba840cd5035a3cb513f8938095a846143d7a85b26b920baa4b449a0b557ed9eb362f2a960ed4ebac3d24c027effb17ba9f7bf8f154f2a9bea1259822a78f180063177b041d58226b492838127f0159296ebab649e2f32d7249202e6d46fcdb7b0bf1f5cf720a3762480030e2ed606c65bb9147e446457e12387aae09c2934c3cdc2bec4217b3549183c3df3e3faf268da30c91ee74f5248a0202a8f6dc55fc5a297b53b2383a2440200542c798cc7657c3f5c12c71212181286635c1aa1758c7415bdb5e49057c083e89c3d2cc85b278814af7e2ec4840b12d51a96643103bbea100979642410468ee097f09b5a3fcf793f39f3f92002cc1b143834dcf6b2fc2a3d6cbf48fc04c06e37c54855b2fb7534b224c447c483f5114ac2f718703a27b99f96b23d02097fb50110ee398b7728fa4d1b11e0100d5918e41485f662566e4f3b308ec504d455b659acaeceb9269487c98474052987dec1eaabaae122a9d81786
def recordsBlock9 : Nat := 0x584047f52fbc81ac8ebb7c881e5c46c2c10472e06ccc01885b7e2ecf55e7a1160014c024326a5c4a20d38b1e9f57e476408deb6108d5ed0645e5ad1df693857e1a61c89c1cdd654f1bd446a738082be0370a524df3cf3f052fcdce8b34695e810b51ac96cc90617ccf6b50e92085b40839672a477b21eacd5b2fb8a31257802f194d23759454cf439dce706b12bb02151a91a8b392b5ff361daa03fc15d072ba7e4d08551a54b5b016910a90ae40020d00d88efa5fc46ff8a26cdc257000623e3b7fe338aba699b2dedce22b7009ab5ca8712cef8543861fbbeff95b01110a4a387a1ac05d3a7663f0dd00d408fd8e3e560e1bb68676dbe3bda856a040d43134072c2c7f208005334642b402b59aaa6fe1c5ccacc8b4058b7f9598100767615993a15dfa2541cb7a84a1c08172e528d22091ff61e3c0a060256402765d73f5813b26730cfce08e0c2b1010070fd000ad8ac43e2d58530e6078011bb0c4fabe4b6b75a6df29414acac008c74b8672b43adf3b844b2a7fd655e042b1969a0d0a11182017da207382ae023fc1fc458dea6c64db5ae5998415687108a5aa5ab118b59d91e55fec20ab00a0f704ce028397d65f83b0df3145563aa67b51485071502586e95609672aa044634db562e055811c45925d535954823b8a859b77e45494155d0a59760aa009f8e11ed533dcdf76538834df8246e028f513807f9ad50ad20c712f9332a702ab7d5a299ba20f7cd44128549a95314d3d3e6ad134886c488deb6e5eeca940c55ac4bc414daae021b7eb5f5b8548049fd94220e76370579276edcce32a331330bb1c004a714249bd3182ac99510e03637055ce854e7852bcdf3a058a846d1acb6e43bfc8d7598dd7d5ee705400022a80d3414300b0b0d0479419a29f0ebc8643dae407cc22116586884594f011cf7f9457146d0ed3a3080afc20a740aac017ad7ab4017e48c85048f8853804d9e98984a8ccf63e6652ee0b7929b015eab488def973a777c22efd98414d011536dce6ef1b7acffbac9394544a6408dda065219ff02d7e683c577c0453005397a5fbd34c66c97ff4dd381082970248f764a239eaa3dc1d3c3b82a814b00d1d62c6050fe2c625ea11b62aa0a54242d3ccaab488f5107c7a35e7bfe528040472bfddfabf49eee894f6cdf8293024386d2c628a2855dea07c23da6949028e56a9de61edc0a5e0bb936285c0940a7543c1fe257c6fc32b7f30edf852204c7710364742956c07bc8aa35412900209c5f0e460af5013168ed31f380f380b1da17e6fa2db6ee91e814e973ca3c14a1e52d3bfb769c8e96aed243c051c05324600fb957b2e0b16a8374c8a28d02748dc07fc312fa76a2112e04f614601167f6c60374d28ba27af50fee74a2c0576b1da921ce3ff262be2df3c864be04d182e6c17921abfbcbf7451a8528a00976b8340a34675fa569c247e611448050cbcd8e73e060d8b5eb9657804a2000cbfbb42a82b35a5fb3a5f989b250e1a022637a39eb85906a11b058bbc28602b04f854283178a589224afd9ae94281390fd2d3eea426c0e029d1db7d4a10109cf22cac3dd5f45baaf0448d065062d5f0eb61c4c92bb9e00dd64a5d028202a64d43efe9045e77f8d1b273780128117008882191715a0badb6b25db4a040a1907750d78511da40fb1dfa03450004020435a306ee6430da9576d2b3212013d5c4d6ea867aa856fb7440e9601f010f887b5888eab8f662ba41fb9440643972e5a44f953205e021e61f44a24fe045e57be957862629c2275123e91
def recordsBlock10 : Nat := 0x2ec0add48173294b0b2951cac6f0a4230202aef24d28421a0926a7053d04dc88180b76946880fcdde43a54a8a62054c04084fac87675a5fc3b6dfd6c4959c600040b0ed516bf235eecbb354287692ff023508d827de9646ef6d7d63d3b817f010a53aa305173095b6a34e4f9a24bf4d03d93c64bab870c329e634a95145f85ae5a0d4220173f39e9eeb9a921522202100e39309a4739b08b6e37cd6b849808619142617b7fd8b37426fcbfdcbecccd4d23b9733d87ce3e31002833c5f41f78a842440243d22f3d154fe7682f9004acaffc59f677ff6e063af412f17c0236da8ffbbb7c93b61ab440edd1cbdc05f6088688696f087438971cd2e25ec026bcfc8ef61478498d379bb8fb014c1a249470e54b1df1d4de5f513d17902010416a1e539b073f787f734be7e0bd40a264f8f7f2148c54a9b89198c1a5e80a67543f1b8fb4873632732739332f3027788de9e19951e6263d342f64c179011b6837ee8ecca39ba2aedbdb7d8bc40a97e85c0c5056e46bf2370f5ca65e004f8f1a21d6c7e295cbe7dfa1be02ef155a302e873bbdd9201c4a6006ea1770104932cf990b22c6517c1f875f2cbb408983e4221bcfec191a26e64d2b65d80538d9e5f0b67300a575fdf1d63a1020527a478ebb7de04f50f109655c59758a2cd5ff03ca985b6950c8420f41c1f809b9575467e39634d89fa093a6a85d4045ebfaaafd4c63e21259c7605cd2e9022a4b1b7b6090f9c10118102c811740149aa4f8c37e64544c2dece639d0b9c095aa02e7d0a2353e083c25b28965cc033157084ab702e483e67b337a2c261020a4d120e58a65cf1b36a127064972800ac8989d057845b33762ad66630b90cad8f1d276922a78cd4771fece445c631580d2d423e95a20c5d1aea5f4d2e202b2807b14eb93362833b8e8e2c2043811be432bdc677325b0ac03dc3cfcb840627881b2c618ecbc27d082798f45c004ebfef70d9d94dec481fb6105bf2df0517129da69a9e5597381d977e73019814eb3742e35d408731560c41406c9c019311a579fb3b5f08646081211ee04a0582417d51661bf62918de6c58a22de023e0a86cc6344f76bbad2d284f996e8223dd2b05930f46a12ac67ccddd4b700938d2db0e9e0f72d47db98a01945b604d32844f7195944577ec726cf982da02abfe20bb023190cf4dc7eea92616c81307bdd944441f4630453c29185014008c43ca23782a0df78021dbd70985b00477543f23a2c2884763bb3fc4eb2d702b6f617303268b1992376147e9696b013013b61eb0a2cfd9ee26fbed064b54066aae9ffb54f96048ade0f1453c19e0a428113e672616ddacd2479dd3d2d402256d88984d970aaed78cb926751698837535a91e2b2cc5a4d155faf7b0b48085b04344f35dac6af095ba313605a204a859afcf9b7f772d1d5c5bfd582d000115785349350a713817726b63296787d3177bb02ab52c02794829e7324b38246935ccec1bd6c98975ca6c171459a2c061bb2cc861fde8f147289c8212cc029938cef1b9bd8959410ce2e993965810111cafcaa0d0466bb81c049f14b28146955cffed431dba0651e8f52ba592047ee2bbedb7f3adbde54d9d243a21402286e79a32bede2f12b08d3d00b1640d60e48021b642d3d720ab15e43ccb1c0851d0659a39aa63e23f2c55603258c0287c9e67e7396d9ad44351093e51f2021ce9b97a81ba380c2cd7da5f5696280836ec4148f71b9d3c1e2d61b2f4b10085483a16169c77f14df12c976a05860237fcab4f3952f716e23bf915e8
def recordsBlock11 : Nat := 0x68c035842b88dcf206731f1fd1988312e202bf3eb6d47e9d8680dde9e0df3e9a2811084161fe236f9f879db597b51ca0c0614193a8e0e9b6deecbda567e866882914caf2adfac8d6ee6b1ac7b5b015802a85b1f85a78d58181a2f66d1fa9a181099756deba9aeccc89b71cd5024d0808ce46b99c863f85533da0b0ffb46820465dbac83a8f75e67a7ea1477c43400e92e2db85599454b03ecd83ac0319f815a9855efb0ee1b10408f5c1a908cf86ca34ee534691c16055a84188cce67a006d201995959b0f7681ed4575fe33c0042be6f0437e552f4657a6c5e4c99d81430706747efefe77a6294c5f800ce814b2edebe4ac0f4eeffe4e606bba67206552bee537789a1f497e5b2d1613380202c49c98dbcbcf059799738b6f19b808c2d820fc6886f43ac3cb1f98e4cd8093b2749215e35a4df4d73c9d4f666a04f594031250982a35c78247762b17b026f9e6f6659d21ca9f13c4cbb7387e812365ce136cc71ea59de45a7eaec3f00a540977931abe9675a8cc1f239e66807339824c6a3d46942f1135048a410b1462e80a5cc716930551f28e4cb51999ac1c9caca3a5a30a805b0439b90ccc8103db801c1f5e06f81d04325f2ec66204ed191420ad102f4bcc7cd1b255330050c56e01b79fd157a644ed9d97919786818ba2d0bac4ae5744531cf2b98cb80892686b6d3f1a20f2aa072d8e1665a0aa2c53476dd39c640833771a34a32c02314636afef7567f3c0d6468b4b19582dfade3bc9809ebb38b23c7d2318ca8081b9cc8501b0a4bc6403227eae265204298961ceadcfbdf9b4da1f1bcc328058d1f8e8ad1730db77de44b0db31939138d6969d3e15bae0840b4a179a4c980097401e651b2fc835f86a5a3b5464a015830881ad2533bec6f455bf70932405824a85eab8c8befeceae7579c8191811af92025b015c0d5d92d2ca4fd8c880a56fc31e144138e587785655e4a642034dcdb8f82f7fd43aa2f7a13ecc3200139af33bef18ab8e9581a7a2f8918f80820b5c0ef74db53503651f04b3476408518148c7716093ae109fa55bb804804a47e8a2ee8850caad32905887731e0524b24ee33a416dcc1d64f5ca3218e812615b7785ec9ea4a899071d1cc4c7008ef07358eca6422bfa197423130636054d1f88451341271e26cfed55d631a022c053a10814ce25bb6e701ffe718c8b570bccb12308d2e021eb71abdc0c600888a8419b9404379956fa4af95062e040b76fc069e66a7bfa9a6436af83160224d89e53f97321810bb70917b298a820576a882e798e50e1f255322124c50084463ecb1806bdb2dbdeade7c966260af7523cc0bcae9577a5e671e917312011d93aefe2dcf04abeabd8e060398881309ece832a2289576de400b0c604401501a70700c8bb2c6d204d88bf740be05306ccf1d44d70f40282b2b495831000030e07af95f3b145ca7debc3ff9878056f6c0c232f84bf5427cffc8b20c38010c2123534c50a45ac6959751d461a04ab4194afe3dd034ec2593e55482020213cfad080ade73357411543d35986011500e148e75a55cfbbd646fb114c2c0820e8deaaba70f9cc816ee76f8e61404260cc03157ecce9497e6c79ca83090238d83ee00fa63fc12294fb75a218400ac390f1a22c4f555b1559f5ffb4c1c5106f38a4d4a24eeac3237155df260c0421ce3057a6484fdf7fea6295bc305025b9af6dfbea56550eadc1911db1820119e7a8ed66dfe88fca72d7282a02700e2d73c4ac152a7c5b3f944e2f9e606090e9630169f1f91226bd7a16326
def recordsBlock12 : Nat := 0x6fe0a2ebb8c9085575fd82d15b6f07837e01c1d45fc8b8523ffb27b21a36821be82dc5de29bf11487759e7c837457cdf009ba711f688931521ac8307201546f6048b34c50ed61f135be85099ba0b37a02aa5c451218576f3b90c0dd3cbd1bc81375a243fb2a2146cb7756f5ca7cde0094f166a9411cd249abd28f3d9886ee0452e9c971f49cd63a11cd36da44277023c8e6a275241f25b0f1843f4078e38219fee96ac20f62ef15678ce4148dd83c8613ead2e00451ce2bed06107a4381e2b92d6832def68a6aaf68fe51c3751b050cfad42a72bf5008b779ded68a81b9907a77c8a97416a2341ae0a9b8dd0093e1dcfbac9d0799776ea6519c6428023602113c3a3a00b445c991383c3730510f86f5b3290f4dbd3da67dd08085813e7ed6fc21d3d97e6775a0f15b0dc8520f5c514d90a3855bba1d54e03804a0679cc947580547722bbc6dd02a537102022dc7ef3da525198f41868fe49b8014d350b6810ceab9ba2ceb1cc99cb88148aa90ad82456c6cde02d0bb3dc04a0b2fb13e8a69f9cb56f7655f6fa036f24b926025f1d4292df707392a8af1b7012497c6062ebe4d8fb1a73892728db408baa2153c400d5fb03b625cc50a6d804b61e4148b655ee2e70717bf3cf36b037930735910522649113a818b48819811af2d45ff4b2cf3b05b2e408574da86a31c631f42c39b221333a0889506d2042b4640e1a8f163d8132bed9e51368042828c965ce9d63000a84acc7510940110a8838e7c3f7070f787e56267050408a9fd6a177093023eab2a3c5bac0540546d701fea1837acfcee4e75fe436702c1aaaf07e293e05e60b44a92161b3002583a0292e67681e88d67d2ad24a883c832fe4b93662447b889addc12e6ca0001e2865278dae030d3b53bd82f3640223480790d63eb7115ea7db029390a024ae575ccfc4d7cbd7e28b3a4904d8c087f50e7d04e8e42782c57c9303207c6d0acc421fd55ecc249a483a306c36202078e2b451694a3c633ec1c91f99b08134792862fafb2c73b4f40e36958d80081e185761f292d7941f80fe01046be037f15b9ae73139396e322daba9435e028f218a032f67d967343ea3a4c21ae808a1b47becd65d026bbf6a33da28a1c30490b3f010c2cf423e312134d886b80414a933cb1be05793b69433ecba35b016bb7dfc39db17c0e3a114cfefe1ad011adabfc93f6e122013dcb861700d640ae407c683d1d1a99721323315086b0045784badd962cc022cf9f438d843570207c937301a92902afa3a3c29ff9ab008248226e93ace9eed771c6e5f10d5404ff8145c09e4d984b744c1eb58c658047664140b3a6458b534631605c435406a1cf8dada3db5bc7dec201b7d89a98113469f732e96aa58386b6d3a704d4804b1f62c26979d93d1d076a32f086a2026d399159a9f8173132116538fe350003b81ab7f4aa589c5b42c9048071a787ba801eb66c02260e03979b304ecd3801afac9a502cd495683d52aec54662002c0f2057abe074a109e70019b461881699fdd34747779bce11682d1410840013019ee6b4bf94788113b0424528d34083efa2518697c663674b9449b080101b149daeb3f3fc6ffa43563fb94b34c010d323def4166f5e262e8294ff116402b8f9cbc1a0b7b42f22aa3d6e99485015b5d2f0a57024ad22a3254efdc06960a7522c953481be1c1bc73c5a36b34a029a108e183ecd30a8025225eaa11a481617442cd702990fc72355545ff8d2005ad3e6875c4916e1d90a14b7b3668e057ae83c9f24af806fc0505f6cee
def recordsBlock13 : Nat := 0x778045b2c635b4c56911fa065de68013bb029830a42be4010051aac880ecb08218091e204bc556bb62ac3dd75d8020ee808a235245227157fced2b49abafe7720a508428cf2f1e9cc41052643cff3b8159c2a10e4a7d6d56a4885bdf5eb9db814efaf5a8e5eeb0d273964cbe3a4ed808b284a0c38494998d96b5977e4876a02e7ff76d693ba49ab191c7306343b402029c3969cc73d3dff9e5b3bc351d98160287fcf3683d193b934a41cf24ec83cbe4410431ff3833ec5aeb89cd076200cbe2c6dd16753d171748ee7bb43b01b9a32781bce6a7ed6c0752ff5781d78eab2da20cd6c29ac48d338fdee08540149f7ea5c0836d0ca0f6a641479c75c046dea50f24121fbe46360cc32fa3ad1f142e597e7dec6da14c0fe5abc59d602c7e688f0cf722aeaa3bd7310b98704141a8a69e52059aeaba8ca2ef58875604a720bd4cc73cdf5d8ff4877b653aa1100cb941da885f9c06a8266f8da1d48139d5380a7a9f560851db2654df085009e1cdce7ca2d70d8e0fa91252347505e0b8ad503cb32dbe88958c931373a70274ad2f8fea85db15991398cd831d300dc8a33a44484fbe1c22e132cb20df80a20eecbe82dc0d21e184519edfc74a05257d8d1434512443bd702bbf5715f028aa5a3efc018efc965aa6f63319d201160e8e0e7fa52edad4a263083d0e8c0806337e8fda99d9e3a35a1584be744040183ca11d710238bfb42f3774e3a115176ac48d81ecf215dba560139900a8157d4a19a0a22e51c31caa2ed380e800868ca90e225eed39b0aafbbe27c73e097a1a7f2556cb3915e48fa4a69839e0d02b3ae0c74999aca89372ab8ab9ce8dca1e78f16a3b83ed1504ad39380e703c5225e8ab340719e34a217c637673612ca3fe250ead20acbcc5cebc6a800402674f372963d00893e881bf131c9cd0107351a45d87cfd5e00fafed1da0e6408df59294764ce00b6415f9e614410e0a0fc742ebd3f1f7ce5253ce3d8f398020159f2e4d62bdff269693845f61cb8a5769601d75fa5dd309ea0c580dce5808f00d420e145cb30979ef53819a72a0401e11a59ed210bcc519d9c765420202368e17e7ac2b8ea207d35f283d1ca0e876a439e04e541c6b786e916b44e4c097432cc34ff84654cbf1f51706272404b8d08fd018b72f7eb8c4ed142539102023ac5c63e63cd7fd12f4b59978ec811f01477fea5ff68ac8568934e8c20012e2f9b3bddd764b7899214d4c8e50a04e9fcbfb19bbd526559e878a26939001b09d9d28ebcc3123b2559d596e94501534d9d761de68865556d9659e44e3c552feb51eb56d70d49b6385f3fc471c040a1df1ef5bae52117b470768c238d02009a70accc52404419779b6a021c6010c900f070ab7a03c707c0d31500e2c6acc12ea013f8e4be910a0abee403f008b4f6f57bf258f4de41fd4291bf38a000236dcace513be5920a009a0ef1c48014edfb314a2dc24cbc1065f9da08e4007064b72361ee960ba0304b225071002f7f69ea8cacc8a597f7b7def1c3870270ae4d64cb3bd4c3292441928a84e0a4de6210c42d80f904e6197c1fd4088125db4bd935f0c6cc0fb7a96a67270c04fa395e9f34f45b36e74db6e22f080024a09a3063f54c3edf4c3b15bd91c2813532d3f5fed20b7d92be016b0f8e105647273a10feafe20b2d7acbbbfa20c045384b631fca87b410e7a8ecff938302767c7794fd28cac9829501fb3b9c10123981f756ab93fa9f4c9745c298e04111a87af22444a914b9ab2b9cc4c700066552bbd30a3d2c83f3cd5ee8c4
def recordsBlock14 : Nat := 0x4ae0467eaba3b0ee9906eb529a7c31f0bf029958ea0124d9b3e2d83f4513e31fa8100f5f0303d8b3a3b51fdf5d7354fd00a6a7d27131bb09d4f71b4b509c27e676748afc2b6cb83112dd695826323f202b4af0e1fe05e555e2a73927f7a1f8813670ed5b1187caef68e839dd72cfc008d8491b902b88c461016606c28e7de04634c518ff6ab05b8980b019b1f3ee025320cb2222749e65128ffd9f1e1f681121f70b897fa5d211c197aad2f0fb0e948b63a1f291a3b2b274330e36e7d6736592c35d8794503b138ab898643ea0045dc972e549c6a24d10687d7460fe8117ab56df42be910cc37ba1f4e9cfa4103759e7cc6efd7e7803ce99a4f865e3c48ae51d654e8c986311f0477390190514d110100e9b61b6f0da64ef979f401037594b2d3710f2a4281f63583c85006d13b19f80c0a32ddeed0cf6d406162d12ce3f71c65312e4295e20233a2c1020787ca12071a1d5f1e10ca19cf1f38093a12d139d86071feed10e3f4f03b807068c9a6b7be2fcf3a00e4aebfc7cc02d471b29f1bb550ae8958c494983e502994e82b3a4e8c0db06c00dc1479f201b6690ac81b2c677a65a118c7398f8c08fac45ecdd37400f231aaa2bbf87c40475c4f720e1c41b615bccce26a33e1021a39df4b29a0c1e4127138bb9f0128d03d645d331aec06325fe0007434f8008164196a92406e0d84951a561587be06e3ecb25986ed5c6a43cb3a53ca0150d93889065e2f454bdc79f805fe61ef0283fbc34f2c831fb8de829b9d1e8f7404e3e23139dd5cffad7a50f528cc7b804fedc3ae36a007d9d9872c7580b3db0282af4c80fa090f5476aa3ad1c61ed0056e0c5cbeb95d9c1a9a104ee1d0974028625455d6390769ef2a599000e7b200a11801a9f65a9cd6533cefbe8f3d836a62ade57ac4636eb42d7e3b62a8198108b63e33c53d636b247c40a0e2c0cc0d7f39d89b7cf7c43251f9ef8c2c44c052510c63f8ad8e362f088654e8008001a3259ca1006a0b03d0544c5a1f90a0119bf347a3b99ab9bab552bdd424f5c048c466f3a548f89acc7652aea1240c1c1d2c1a903397f528ea20fd67eb0870206922cab641f51d5acf402dcec9eb0203260fea2bd3c42f87eb1dc13a0f540932b68cdc7251a771f0a95fcf5a7a804210fc3eb9b0ab2eb22e15201ea022027af55f23e3d4545c1f9d9ebadc9e9811d6bbd09837a6ed9a84486ba570f480ae0c2afca1556e9b19ec39111e87a20a06ed0a9abf61bb85ac699217f33d0025a805a07252c6692630dd2670e1e78122451753839393ebcd86a3c915cf3808f1781e5af9c56c28ac58e8cfa079a0a27c12a9ff7625dba21b2c6be843cc010158692bf820f36c85421f9de39e58117c2bc8b7002d39cc41a59d1090f2834895c91de0807f80f30916d279079270b2f96349c526a73b7083361bbe3c81b29c6c33eaba4ff6427818f81471e3801af2000c346ef36e96316d57958f188480a41ce61ca541efc51aa61dee78a067137532bb1acbe870bfca7ac683c4011665b9e2ff3614765db20e21739e18116db86e0befcec4eb1b98c7f71cf080c02fef07420f0daa0597bbd49100443e3ae77c765813cf013f491db76f3c114baa23eff00650115847543d3609e00a9db3931a85b2b8f2a419a538a40efc08e6a52c57d935806c1bb80160e874c045a6a4952af9a8d13e61b14e0b43be05374543f0ccaa47eac6f093ef05880010a56f83b4d0a076f54125baf608ef406e87768e03ce9e968c0202af472586061c914b8170b40ec042eb3b2fe6
def recordsBlock15 : Nat := 0x85c0758867f67c76afb7e7a771bb28a42d0506fc8902cf3d235d9b3a76f917a160e99496a05f0f7a9197ac26e2cefd0ac080cf14fed45b99aa3dea37c9f3a0fc053d8b330b66bcb3defbf7817d4c42a0121e88866d1ea05d305d93bc35f214810cae994ccefdd58357adb00b2c50a009ed34a520cf74de8c5fb5618f5084e0451f3b0eb1d6e814590847b916d4260202767f30b34e17165f8c3c7ea7174809184540e7296545c30cfef7b9a909401d5768cb5599750de7ed899f26c848008bac584cce1ff1dc38a2f2af74423000cb5d20d34bd1c4a009238749ea110123508d351fece81b13893231cc8b140409a7544bed66388d9e16f279c28422c606e00c476c9b4cccd3b14e1a2420026bd898fdee6ee2dd685acd57b0a0f81265ad3d23c9f1f145c00f396a9107808384e93e86761ba976fe2d3ba6483a048144e8a988d065337bf918d69641c28098ce1cfa4e4131364c0e0c06f08582cda662faf2c24aaa62a43932e8106c05bb79c79cbe1f0b010602d474e4834047a566868fb6988c80e79a938534190296ccf1425b7a117de40f8fd0fe8738117c93f600c02f407e972b61efe106009aabdb1bd2b7a7de9a93fba3b1482e03379d25c411a035fa1bee0c416141602c1bd101c51080c2997f0b0df0a20a8096a4a08e8141e28ed53048543182740a06c3504b166cee98223d8c313882804f1f6d4e44799fcd6a70c7a1a73113061943809582f235eadbae12f12d209808b0b775e64eb817fcdeb70ccfc504814a58ef6a3d3ea032d8038ad3552822045f71e92fe3390033064527c3ad4100282c590912e98f9d2052a738e8da0780535ddc119cd2e30ba5ec9d43069038006e5818d6e92181e2e09d3817e681a1f27e3f3b65d6a240740cab9e19c40c026201caf4b07ff47ac803a73e2c96b010675be7915f83bb6164175bb4983940a7d1c8c877b4cbee1023f1177ea81603667c1c39e86500db321c06717c40a04112e280f587dd5850bc9f29d7ba048105a46dd833f513f2587306176dd020097d065a469184a5e0a74bc4659080e02ea0cd427de8580f3b57326d8ae11c011fe13274a10365d676f56e7dcd1c200b3bc8e75fa18a7bb6c992502e18a0c0a736ba471ccbc88605ccecfa42a04a1a48ccaa69e66c0ae33b5038ed560e602139091b7cd62204c3397f35acaa031509cec4b170ddedf7223cefff278200091abed1bf031a0136732d3bc2445240a40cca27c171b588b60206a84ed1ce014e5dcf2c684b4cc2725bceecbd01a818e9cfb4b1de12744a6dcf2dcf750140446c7132b848223978dad5c77c280802a4d70da3755e49d88b41a2173e40301400f0594c41364368794ec93b620102943f5b475e87af183ad7d7add990040a380f30a43b7829d1ad56df86aa8000482177e8cc2f6b9b514558ddfd53ff1b7288a174269d1700c06ca3f1271ff000953951035ca419091620b3fe64ff46d06f38c147af31ef3c7766165487f80484723b28446c7380a82889badc3fb02025f7aa7758f3d209e7186dcd483882b6b67d6682003e90733b740b574808513234f592f271263b543087685a5c002e3d47a8f787553e9c6710a68e53fa015e10b754d5691d0b453510a2e2901012899bad89b1c30ce208c69d2c44fe40a461d3ba175ea3b06f10237c7da66c0332ac6d8a8d6184f455de1340bf3f8057e6f35c1fccd5287c67a84616d1fb8689cca5b798f857977f66993322880804e527555ab7cda976ac540d84987ec05005fb63c32b0ea619596aa2c95
def recordsBlock16 : Nat := 0x8da04aa6aff6632391b2e1180296e97071022fbd4e9d4953f7713ab3acb5bca36023d7e9f4d26dc9c18df58ebb9b8d1ac0a4ed2485df10b0f9886504306b48d403146a2f49b86739cf95e9ab089c4690128f43d7984000ae4bd91d98392234010a365e70642f5b7a7fd3155eac119c0a003a42dac3802be366311f7fb65d20867fe75f57943c03eb23a1bcb8a466011293214db2e6a8c12bb0493140a328105d1fc0205fec424c6819ba9e451903e70fe591b7a81ae17bd5a2b933a8c6665566cbe92ead1c1c6eb19808b94620f8c3342b63b0738b80d1307890aa3081192ba8fbeb0658234d254657f6cf0076ffbdfa15248400409528d403b43fa04ddbf3420b0f137d3d79251635f21401623e37bd5591cf8f9551d87f6f230029aae4e5e76cdbec41f513fc4858b0c081f3dce36a9003b401866ef653c606232f4b8cefc4b1a43047a703c52345f020ebea871143d89e775aad33a20a2f015f642fb7a5df0d0e4870a9df9c117436f867f50b080a5ed5b21ae84d2c52c04ea09e6d9ea9a2071c245eef15d45c02acf134a9bbe22e72e0a06af34622d8293396ad5d42f2251234a6d4c81916808a44eb6ffa204ee99f046b963d88b203223d131317a60ffad4368f3f984580253e02015b06419419a3b544333a2b823ed84c1862b1849d25f14dd5cb1158098e846320d9cf4534c2ada3aba68aa0567ee2ec7e86f9362a2c75313224540209ab9b69e9f2df89616b474561a298110e55de47a95bfcfd2d88e855c0a340ca43fd9894a2479d2716fa8c0228a4020ec030a78cae5a54674d61adc7451036d358db723eafc10ed88e399c6228099d2e0ab9862fffacf3a6a6a222513c021cc4123d38881673b2dbda225089c66113a6ef240616cf77e36a29ed544d02846fb2bde0359cb119de366b0a22608c5bc5bc38f37451e4f803c46f74b5809794303d0219e5e9c5972cef9341060471456c1823f6949d9492160d0144b0242826d09cde8283d58f343d97ca2501917d790e2b60ac2c7b1becc18ed1245c4fedd35841abf2e68a2d0b3b0e890057c39ce23815dd8fe9b38d62b5844704464ff09176838d8ae50fa7226e2230116fc62516623f713461280c33ed11408a9eeb94cb814e2e8ba1ff6bf9e5600aece0f8ef4bdeeabf5f8c372b83444028ce0da3a1e5aae80a0814cce27a218d1e54fe429272ba26f2c0da3a791108081a7692c88db3f8deef46c699d600e04a035e0b32150d6f7119c4d504f4413cb417e8a4f9554883b94e0a5f128e00113afa0643c009e406f6baed0d1d100082e9766340142a89ad4f7f3d03c87e04607335063d4e2a753586ece7a143e02a3b1edb4569e42c30905109f72a1e8a374201a2fbb5d2b48a0226087550f00c59e92b50384f58e120a9e72e60876488737642fcce6448886f956446e0800f2af1ae84b8967825046666bb89a1d00412d66f237edc566dd58d1f4ca50e4017595b529e4cbbcef4ff8169e5e87004114c357e32995f8768d83d9300437152bd0d1b266ff6929a45e61b29021b0139583efd4b5c355d150e8c9efa095c069be63acbcffa59448b8b2d96ce0320458684232b2c71609251041a0a14350234413afe15bfd12290dcf60e7321a0117c46bfbd159d89b2fae0be7c7d0cc145d3dd49f89cd062a7ca2c33b9c5ac04a7f51e1e6e51784e7281cf5dc0432024bcc930dab49a0b9ce2a702f1d2188114a2135e2797a6566674f5f2a010c009850dc7c3c123fca76d406842a485e022a054ee629220758c48eda5849
def recordsBlock17 : Nat := 0x950048f046ff0e278d3126824afe3410800263f143aa1d0423d4f48aea7b9198582283d5b69231768d666e640b4cbd29c087de45eadc8cbfe15df8a15923451404e3317fb359f2af5b18b1ec924a4a605758314418ca5d104202ffc1cc700a824f52e892d5fe730d85be5be5bd52940955f89b866d78f5eb541ac998d49481a6dce630351d79303b33b006f722e803b0693caff6ee2022755c56c22ba518157cc98f7719e9aceff2f4e1aced2883dbe571dd2b9dfaabc244f91232a9421e6daab4390d65ffc6cdcee08a844a01b107b7659a70e448f6bc70e96ac24f8157d73e122a3ca97d339b24a04dd27809c219a7ab3314f85fb02040749293a04a389ea1252a3cb6fc924fdd07b49c020038b397d5082b0a5fee7112a3112015ce6f94e6c0eda9fd6a043f874d26c0ab2a962887be0a53a2b70c8de7c934044f4a9e7880f058e4e00183053900702a7f81fc76ac89e7491ffc2a06ea4c80a0d43f7bf0442bc5504afe735a821409f82827d8e929b88d47a16054209300a2414f926a042dcc113ab6baaf317b01b5d7f262349e13f15a386e436e91f06821ee8aca950ac3417269c8122525c342603828766f0d899b30e4874063a8040dfe80a4d768f12d81720944d04960525d42a0c34f6fcf123d3a9d70ba4a80d33040d03944a0502adb665937d250062b05054b0aba3f77c6566ae408926037165a972cb2bdb0ab1feef754949202085c9873db9780d243e752efdd24882e06277c7dd9a227efaacdf600b52400884b4dca065d02e99599e18641c91e040e4bd44421d9c412147e2dd2d948e1ab4108e5eb1e1e68d8a872241d7a46800175a0a08b024125d5137a237cd230259c511cfc25176aeb8ed9e177029160073a3092cd52625c0067662e60048a0233ba8adb3f1cdc3fbc732845019d5809d093601556089ebaf219f92e25224081b1f6845deb2e5c847ed112674910047132265021d9ff7350271eedc648701aed45d83f7c6b2d4db9719319724301124dfd2739fcf532c1d751719e521406d2260f80a7cb7e6caa2900545e5d60448d2042d62a4129fb0f75fdd0c0e7019f16a78dd3f3c7a25e6d979f3a242020b4163b1eca335c52233ae4fcecdcc588fa5d7604eb35ac44a1433e6f81f8031240901f16cded609b7ef6419c483020ea269949455a3a2e4f1f23c2880401297355512c0a14030eae6244ef5208f87c8598d9bf5345a05bc6f7a9d400c025e058d86dbb17d96bc98f6af0040f1097d80d86005c996fecf235f68d240814eb916f8e9cf72a998aa943b39c508069f9b5f2fd091dc5bf48cb2947e9000454e03767d21095213b02c29a0b47f0290adbe99eb744d9468365dff2523f02a8657aa5f8447110fa267ac88d11f4099ec4b5ec092d1e6a4a8119c1148f80466c011e9eb51c4ad83cdc1859e47b0080bc75366cebf44d3b0831053123d002a87f9936df11354ca920fc22cd1e401dc48673e5b72b400521b0f30f88f07aa5f58ae422f73bc2dbca015acb4771ea4d9139f3ed50c6fad41bec5ed937815a2aba48e7d66b7264a3a5ff4551d808a5d823241d34d7700e549746428ea1a390949e976c78c50532f0462294740259532758b609173f3f39178d8ca39811c8596d9e17bbc4463001bab3691c808fd162bad60f69efe5f467b6f668e204f67441491390ea1f9b16e35f8b4700202bf465b883c93aa5e2eaa8bb09e080ca64a52b89371c3fd9f9f9be2851bc08c13a60c8039ce06f622a7401a68dc031d49c99d613532b89da51fbfbd
def recordsBlock18 : Nat := 0x2940ae4d875e63bf77ddc6081533e5a4df153ef8648aa22fc74387eb976263a6f01037a1b0be370f08a8a08f00bb380d408829df2ca1965f56d4d6cbb0e569ba2c9959fad113f2b87d7b726ddbab4dc02173e47f9dd1337788ad51feba4a6d8134e2e161e9a9f88dc32b591f5d0bf84451e12593a91ef37f3bb217b5fc9b4082e65ea37c2050931675d35a5534d90279873dd61007194cdb5ead204526c02023be22a725d27428351cb7332cc3803096143c22195ba99effd6b7a8669e0168488dfd26fa665002caab8cc20d91b2926a910e203720e25e87346f926b810dc4680774ef185da6e342afb9c10c74700fe508f38525216a8214fa7617205255d5c7ae8fa58131967481b9f4d616a5c3660869b9de805610b206f3a6a811df0b3f8ccacfcf954261da53413500a61984546b7b694a68d9919c06a9a6044923d79e22d3a6f7cd6c0ec0ee210020cc56ff6d67d7bc9662241d523a6901476b6050a8992f8e6e16bee4bcd344095cfad3e4f43c3c035bf870a2269a0022f88c9369415a50a30ebfa7ee03c70140235d39547b12ba749d12a543a67829ff7d8f22b44933d665a94a770133815042d1181fce61531b022e50fac99a0324b0572f6775e2bf2c54e1135721202aea9a3f69efb420b77be2f55a49418252e0c6b4b5015d14eb85eff534533014497c955799fc9c389dcaf0d9481be0a4436ecda734d7e938dc5c431ff4cb010bd99647db4b494c22565c8e98265010491c6e871bb496e11f4168de9d32408fb0f12247fcad09c153c13675c9902c12899a632476bcc9a719a4da954c70205cd97817eebe42f6bca2264aca630d84471594f8adea48f2dfc5a9300a840046c72b3249b0141aabc8f95dcc98a00792ee7c08d20cc05a99786cbd94c40219276f6ca4b0628def934f80182618701e260e43d00dd4f0e8e8175b044940afcf49e929cdac9473cd3fffe4c984047d477a0af903a0cde246940a231b8059e7418c0a23eba39312a56ea30260808c28c51a620d5e00686aa6e1f8001c0d04d4a9056f41438bceda958d6a10e082789c7825fb81adbc88c75bcd24c0021afda65c2364523b5d2fc8aa43a5f812b909e401406e66187c405b1c312f80ac4a6f00a4aa30c289a4344816297a07455f89950b136739041a10f15c2140236195cb24f86582b2dcc34706ea5e00dd5b06027f175cce1cc0ffd744d2ec080cb37a7a9e760d28e5a02cfdaa9740567a7c51e551b1bbae3869edf944b9025312b069692a397e13db94f2a3012818b469fb6e133a5e0ce5633fb7a12e0fcfe01b02acba6cabcc3ac56579896e047f76ab27d0fdf8bb399f64961e4b6020aaf418be899ca68363a20e1f4946012f8fae2d445ce0d2d840b78746d2d45124af63e9dc94aa3843853543be9680561e4d5566714e0e67a81bdaea94b300509066428238f7b706e40062b0a5904df63db99ec163f9db2e44e9fe212c402586b8f970670fdf343f322752a960045af0800510c9980025af9cfbbb4af0d168bc7dfa1e4fa592fd6991c12a57013ee05aff6b706ef39f4b2fd087ccbc142589843137876c0201cedcbdd695a0422ffd96dba08b167b7a830c83a4ac0201d00da916d9b9bdd4bec18c74a5581009e43fec91dba38a01ccca1c992a808d5bf8b72a0c3c0badceddebfce67004a0001196e25b85786f04901da218f02379add8bbc8e7b44dac39b52b8858805a8f2d022b7d4c33633f24b56b52a4346372ba24025abff9c9ba08c3ba86004259b4be99462155aaf5afd5075
def recordsBlock19 : Nat := 0xa2e0462faf71131b6a6e6994d74442d34c02342a4eafb65595a85552843b5ca8b01000e131c088bc69ab959ea8e129454549f6bb10bf62f79f40040cf472ea2802eaff0553189c20098871a320cf51302244368ecfa7077a6ed60d9befd86201152781fd05d0dbd8989ee925c4544805e01acd680965a0131e12615f5ca220558cbc41cbaff2f2895858bea0547e028f050c0a0ef4048de3f81b7196a88028b4a5cd40ee30773d706ff02c2943c3ce7e9b18b086386c3db26eab6c4a1c003a30c36a3506d65ff7ee750e862a2002b55667e53966b9117b93fb8202868141b97356c261205802401322ba0da809502788f42d1a577378b5fa94e2a1828cb6e8ab63f1e1e4367d5b1b6a700702206f68b40f08c9ff859fe72ce28970a55f08e878bf8b22d50920b7ddb542c0a7d9e4be39f14b16a4785b6a574a1403767a97c925f7cbeef7384efe6c2b10210b5a350cf955c3a2eeba35ae9284869d44702fd22897b7ddef51a4f9d4200ac6194b1261d905584a30d5b96ca0e1c00a4b2c6508f453d2d3cebf98a50602a94210e5a00ac3a5b2fdc1d574a82810115ff32a4f4f2bfcf9ce6fefdc040049a621d85f30fe5f8af9bba924c3882b55f06001bda00434172f1c2b450e502148dad098d73a1369274c7c00da82011166d832f193e3735c9a67de7500940da7b4b9caab48eef6968ba9f44aa06040ff7a2aa9e8ad4ebbdaee371c45020236d16b99f54d745d369e89332c2808095de31627005cac3882b2e708454000ca91fd790cc4c72e12e29ef97169fe1c19f8ab1c06f82f3fdaee35c3454fe029f372cabf05e5a38e7c8f30d5327e8781cc1a177a8b6b5150f4a148ffd3f060d5355dcf9eb7f131cd005f05309f630dac49a264ac8dc21a21ad313374fa150738dc9e343d1cb2aeeeaab46e27c942fb5404a5a35d1a7da850e40f013e00a7b6b38cf9333faae8ce9dd12449ee04011e93e53e376cbf314936906c4f60210d70527340f1543249e0fbc4d84e814082637cafe902a9b047cfe5fd13d40444e173f84dc7963ae03a5f06e2104055438764ef3073f0b871ab4f7ad30b0404c462dedb34b3b20b3b16a5eaa3b010b82f6f4825e69b0e8c00863e753d012e371108dfabf7b395e87d6d61a9e60358e00a1e8c96373abac4908bf1069017094885ef2ccf196e3b16ae70ca790238c3b2672a0b5193709f433a63d3c4165e1d8cbb8e976306d8ce9b9c1c7d404a64d2a959e03f24efb52f4352a20711014e7d75e50874580e4350ecb1a7800b712f8d3306642dd831eac333fc3100985ecdfab17f5ca527556c0f64a24a8143d8de46d9099db14f81cd531e05f020d4200cf1c71bab3c4ce5524e1a7782093260fdda96c40ec3e7f0507013b80815954d41d0ba618f676cb85eb69da040e768be4970d553c1c5cc2fe734ec006a594a34e1f02ff518c86f58d32758026eb38ef72d2f35856be412402d3a83d0e45a576b04410401682787cfa86a0403918d4a7e93c58674ec29e0d24e9038c4ce5402930378e53c413aacc2740205945667f1b4de166cc0a49c90939c08f6b0f5730ead3cba7313cebf729cc2222e03e06a8434ec91ef6bf100f4e50527e016e5a8102fa93ea1d9fee1272011c3fa14d07524aa783c83f1d9dd38c08077787295b4f357c6726a953da9c40450f2fb63efcdecc9590ba3a4364e102115f04f63f61165a7ae8e8f3010e08296a0eaff0d6f8c1524f75f708e938008405f391ac46f7e851db856882c6460a00a618d7f4279c259f61e498e8
def recordsBlock20 : Nat := 0xa9a0422a5e08ca8385b51d4a63eaca641502322324933eb1d8383354ed4b89aa6008a4dbaf2a0dcb7bd206f9f7e78152c504b0b7fa90c11e21015003bf584a945117adacf5676d7a15178f49df7e549020fb2454734920276da53a07ec8aa420b7a9c6ef3bd36b10f09dccf87ad51c560320bd4c17e30291cff473e648a8c04338da34133134f582b451d8f6a5450204bcd53efde5a32546560e14892a20107641ebfc93e1015828d90ab4c950c600533761e47078607622044a5cca841e7fedc1bdb3ef38db76b3839fe15410045148054bfb6bbc65f5adb0cba9ac809421a8bf7d9a6edb38900bc7ae485004f111c1651b9ccff56750b823583c6042c88d2db3d032374409df62b7f54002672517a338907aab227c4cd4cd271012bf48a3e4a49b13cec5b0c05bac3480b0002a663bba42573b70886634ea7e043a55dd2ec6450b77550ed6677653e021c4c5c106b9c3c6a4a998d9cb7a9e892aa95c967f5c08b9b3ec486c30526808217441ac856eaa81c2119c06f4168056332721eec94021daf43c2b33553c1565434710322786a1e71024200c29d8107a12724f7955d26bc403a16d1d4e80a1e33474f85fe4e0bce66467c10a72040e383809f6e7a5265856995ef053811861991df686dac5365c3db7ea581a809e8e4a91af73e54227fd01074714dc0554673dd4865a092970e6b08c084bc1aa75cb946d797bf8a5018bd6b0b536026fb96f045df7cb71aca11119e6a9a820ce3e33a8958ee3b54f762784214d01426036ed8ae52048a8710f17a900ca030b48441cadfa1b4e803be64fd7533025e18f990a2eb9bb6951d36aaaaa990d8467dc6151a21a7b545f38b35b94c49d76a8d55c255eab02e63ddc6b2ea6000824d453a284d6f4cba09d07d3f52f013fe355d9d69dd65ae3ee100d01a97014425a2cc53d7fb42a9c784723594b408aa724d20eeec7850088b279e7a20c04d4008a767148d044dfaa2832d952c020a1096c2d912d79fc5bd4e66a0a9581001e4cfe7b2148bd80453e769109a8a4270353ab973e250c4145ef5c8410e0414f5bbd38379389e04aab4f7a000605220556ba01a89685db3577fa09003815d9621d32efa6d54711a43549e54a80a59dff957358feb49385b4eca780d20539da9b99199d6ea6aa565176f65290265c5f863f245277c5c51e01cf59130a3033f30305e82a58648bd0fa2d429c0a11136593d3281addd3f5cbf80aa50055569523f5d15bb16daecd226be5270166b2c292a1e37ba4700550d3fd081810571c67007ffdafc19a4fcb10f549808bbd45a2cd7b5f728b98357fd3076a0443cb75b639d8c3a06b4dcf32c652502135a80051c99dc6fb10ebb0369a9201ddc6abb0349b6c7ec828ace69f417c080f6278b91810aef01cbe5f744ea4605080996fca0c1cb0fb1d2e5de3e5220092d2aca0f1c718aba3fa03792a2908dad9f3f17326939a11120a5bf929480cc27b76e9dcb86bcec2c62a3e548a3e040d51300992702d510bf02eeabc51e022e035b02639a41287486c4c252a8481415173cd8f96c484791a4a7581029c358df86b462654ca220e6656b2fca3a045ab503013600ad6ad46bf3336351c028102ad414c71b43973f4949d6999b014adbf1c870858ca7505c8acbe5146c0914bc005e144e7e21dd49f96d48a34049be1017aa3e59082fcb332e61351902355146fae0e9b8b06289d88e66a8c0102139ebf75f68bc5243261274111d8089d1b40405dfdd16527023239964040338e9413b090325c7fe46736d5c
def recordsBlock21 : Nat := 0xb02042a4e324a5475e3a7fc240c6751471031d2e12a43d575df80cc8bb7fac8858140186ff12cdfaac8d7802203eed600046e844ab07532ba157e204325a8afe04b05dae79181e1a8e9245a0deb457e024593575daa6c019722982fcd652be8226a242291f114004ac1ae65a7bd5f0087f1fd0bace18017796e2997578226042bb7d1c9c731923ac8b70a5f1725f0349978946fd507b572309bd47162bd8102efd9069c2dd57625ce5e30af55e80010456ebf3a7dbe9eb8601f2f42af20074cb505650e79889b953ae547d5780f74207a12c60e561d4f55b2a36c983813fb9f0c35d15e3f81a6973fcf0c858081a6fc217243f3f41b9e399ec1c4280469a2bdfc7c0dbdde31c9bab2f80251625d75161de57b0322c5131a018085810110c4222d427ab03a01ee1726d5dc91008fe967aa44580f945c73b8500660548eedad7a69ba1a69ee8ae5d9f57602aadb8edd8959a833093fc33d99aba813e58617efbfe3319795907e44655d00abee8ca4401205c925b6335d25eae6026f42296311e7948d5a1794a27957202001085923ab943ca6915fba7d2ab880a04b60fb6485c1671055dd1ff2d5c0092da3531cf1cc392723b3c62726298025ba7402a200690923f77a5f79156f0211d41a61a524edf9fa1923e3a7053812adf2e5d33179282cf64ba512500840905420f445c60cbfaa93f99ab5eadc0439f7bd086934348c10c583f2702a3023a70c9ffa0751ca98ab4977157ab6810022f5031902bab523b967a22115b008348320809f3c004da88e8211d4ad605249606d12dd7726a02b69ceaac56a02bcbd10e7561159efa7a076b457ab4801ba570c677fd99db0aa474e5ba15a0845eb8aa594060ca2701e7c12922ace01283ac1a5eed45967387d2c07f7566024076750aadc85188aecd9cec8201280a9cb61c8f9d50b95b647c2cf4181c4067a3d5239d4ada599ccb0d4ec6eaca05213135615ab36666d5c49b4cd35640208beecda17534c5309eefeba6d0e7019f992f85d0961b5bad1f18570489f836f3005c3125e59da5e28a260958ac604eea45c70a4b2ba0ca95dbb743230b42960859e52eb3ba9dd454100cba2b10126dfbab09bda662643869119b79584087a2d91d87364161173a82abfe2ac00a3b162faef545601138d87115e055f0343fa2a052181c428658e7bdd192af02875c68bd1e42d22415f90d408cd5741515618fbc45d379902211a95fb8ab8043850a98f501d9bdddaad46df901b502387d58da6ff96018f0fa25f27f2ad8126ad6e7938d759befc9ed681971568044837b18964a8ffb4d2ebb08114ab208f5177852d6e530cd24d95f77e6558058c5dfe6376b72086dcc68549bcaab812be76cf97894f2f196df9f3ef2d558bc60d3df9f73787f1daaeb8ba73caaa040f2bf704130b6a3cc786ea169c554008eac3a921c0ceedc6c2289f833aa987be9e60c288c3272ef685c751b99548003a60b278c7c22ea060ed812aa8aa2045054f9c5eb011499cfe541c8200800275541b9d54a47f0cdfbdcd47bf8a500cb93f224feb8a37ede3a656f0c13801432b77916755c1c5e0ccef15e5400805418646077ad3f200f33acb8295021013319e8c0b9d9105dd439450d16aa800b368b97c7c80af78501dc3a115021c542e4b92153806fce9245ef9d8be17e05505564de86ae6c9ce5e15d96a000802041c47eeca306b227cbc72a7792a782478c3f16a53f604db3e9bed5985538094c14c4bf2e6f390b2309664cf80ce2c1fc6a262c4eaa64a99e8428419
def recordsBlock22 : Nat := 0xb70046016847c0c95084f20728c1d265b7057ce023c38cbce64b864e409f2e2db01213bd87d4a51c878ac2d231ab256d41482121dfd23ef0f9979c8621a602980653fb291dfd43e58917fa7b2f1e5b40220326766eb030a230ad22dc1162d9815f823411adb8374ad779010216c66808df58e18a70b8cb54479ac06b84b6404fafd2c555c431f18c0c7a54a785b12f15018ae2797ffe28fe4c4d27e02d805c626b61ef086dfeda31610453e16bc6c55513ca188cfb03e4835c36f8cb5c00092bfdef3d89270922f73b2a6a5ad0089928fa101a838ffb35d383f202d6028ac5c4d502e7ccbf4d104e3277d6ac08cf1e11ebb8a561d0a598cac414b540461812a11f05ee362c95e975a2f5a917813447da27484eb4685ded8c871a602a4af18ccbbf5f59ea6af2ffc9cd6a00ea8ad155368e880da596e72dbd6138054b50736eee287673b6c74ebdce5a70d2c3aab9dded4995768220cfa3cad301c8bba8a511fc372fbdac9eb2a05694088fdcc432e76bea6d46cf9de6b6b48040f4eef582cb2fb4c4e1f041ae65a33786190dd27b061a380146ca16589020128936f2af68bf3b08bde1ee6f396880df6b9099ca02b76c733caff99e2b42040001019b00f747579fd8c96b7e28a02085ec3fabde3a7b5bb926cd42cad00106c064e47e6d548ca514b3fb8d9384081f04e1689d346a28c52b418e94b3e05786a082d1a963fa77b7424438859e044a45235c59ff605283281665592ce810e74b5f01c7f0b9e7c62fe106bd67008c30688337b99129cf755b63a1e4c20569cb0dbbdc172293df57f55d1959b37af43e53df5a37857e09236fd06acd002f6ee33c9c900f94c4e79d2ed596643df9d878979ac3e391e8884470a0b301210107f6f18a1e3f24c7c3ab06c0870d05ef3cdc3907c80c2c54223d8e831829ee72ffbaacea7a41ee4d809a68ff00a4b3e9e3c8bb73e1dd0a831725004a0545a865481a73673d9ecdce86c65970241149242af5a4d58be120f09c42cb014b779bd838419864997776821096540b016c2e5cd633680a50161a491c37a04144e462fd4b1ba1d5682f8611e202012cfd807e1e18a6e3077eb69de12ca00c98fbd72cd580bf119d9df12ed564c0ac6e58a30d6e2aae106b36456fc00e052b4278e4e8494fc7e03467f97d59203124a7f793529d1e1ebf5dd27e12c8809706818db04d90c67041c216a691ac091b0ab55a25c29f990eb56e0562b2009233a326d49f3f50325cfb12c591b8026a82407410aed78f0d6f6837d7ac780d464ffa515148ec9a035e684cc00540aab3e7c04945235ee5e62bfd3fab1c04e4f43174a1fa18837d7d4c317d54803b24deb9edac0e9e39fb84566ad2c6869052153fb076cbb99864347f0c5630041077e947fba697b7d9dd0341fcb1604233ee14db933598036b891ee8658a0f1c6a851f66a1e7a50eb77821b72c48008473c1b4a8e9c68836dbc525a96210d1c59246197586915abc40557b6a520467cc6a2617c4229c554ff8a6bc587028583682f1e69b609c06a2f3e16136011a27145d3a607f40a848c1418b4fa80999e13d3c6819d2eeccd7c7aa2219e0467f05ce44020a1ba76bff4a896033021b4a0240386f59907d9f87242c84e01c238e87870a7f0ce5a470f11d81618046fa82b2801612bba0cc3e2828cb0a0244b6a7f3ea9f3758a6d463d7ef584027393edc92b79098ea663b9cd5cac1815d6f752eee775af35624b5251256080a598f9ba16da3f50fe0db3603ec590050d209990f7d7cda6e878d682b4
def recordsBlock23 : Nat := 0x7d44af18dea12809f3929059c5192785f202c1b734a873591e67b7b2063b2d2a581600dd34ad3536ecc375baafce797c408dc93079d733b1a9b389755331065c0781e58e74388d937797d076f4715f0016c8e894c17a127a771b0efddd0af7884da8321b030b63779fc96b746857b808a9e79b4633cba4af67547b33b46540517697f8dc61618c24e77eed8775ed027fb07bd288d3fc7d97298df57caf601323a5b0fa1555d165995c6a898d7ac6e9001476b1e20b232840dc74e0a1ce000bcc31fe9a9abfae7d2c3859615ea00049596647ebe16c0d55a614537af4811d154fea73612297bbed9a20d257a009574f8ff21b9880ed19c49d6eae428023ee154ed3f22aea37053ce16415e7024e155c2392fb4a6cce21e7eadcaf306aca4400097e85e1e1c7df41ebb88500a8f8ad5a659cfaf8b100698226ebca8c78d32692ede0e3963fffaa81cd5e4022b88a44a58d304007ef94cbf032f180b4d18cf77bdb30e2e522cbec0983f009cb04307bc05fd0ee1f44d93798bc40427ce2a6ea59c37ffdb55db51035e1023cbfd23e26a4e6c5459c42e30a25d8103173f06abfff3412cf54b64ccd78115231f063fba8db7f2b8b26ca2ee068082177e0d2b827e5f53b1fd2f1f65df0289e1fbaea442562a5e080c01182ef00b3d9a4b687f5afe501a24d58c2177408b0b63c7b6053dcd2f71d465c62bb8025b84a6d5080f033386c271c1385db0218d56ae683f73c0af95a10aa60aed011e897eefa2301ffd5599a403a4176405fd71fd42d4a03dd972f9bdc752bb00576ead48c832a91871822ec7a025d7020919365ab069a9cb9221b3c6d3aeb001cde7e4878309d258250af18e61754013f787eeb2b6c4be3113312d29eba86432f87ff79bd8bbaab3cf2cdfc75d3023297c7a9eb084919d0fd0296a3026011901f053ca72da0056ccd49dc9174804002e12eebf78aaa7e1508a6a46ba2047d68b3e9275add8705769135b90211d44666fa9a6fdc7ef3382a403a32e801078bd9a4c7875b734d94200aa0d73c5047074e204f48dd521e3f21f42c1ce046646cab2bfe1f0bc363bc99a8f5ce015c90524c23cd7637439041e494ae681079c85d1ffee49d947f116ce5b573008f86e821e0f79569a8cbc74cd6803204da32c12db01a01402b5dafbf3c5cb0d3e50b79a4c78e7cee2d4c814150b98142f8052016c50dfadc3270e086938c685402f539b3a48a6f3164bdf78e3fa1af3aa303f1398949cb4c4af60885ca027bebfaebd370c1b466b1e9572e01280a5cd8905fc615e9b270722d8ac972409d2c1274d979827c7fe94008926b90888a57e1352577c76a2824764baf5c7051eb6c290732d8a1523c09c465103e80ae9238c8b8a88ddf9f3dea0a62971809a7ad7d165c8f31e8419fb5d25ab8a02d8a9b8595790b0b61bf10c28ae5c400b4bbf64ee6cb9d2a284f51a2582e18002cabe28fcf23615b316ef17b6d7086c79b1ad33a663615f391ec060d6b82064351f5c945427a9f628882bd570b4051395e21b20d51aedd04d4685472e00098d45c6c4c6cd781b0cad4ebba81c40ee6cfeec3d3a3d0d5e07fcf0400b7e0491e938a80b640376a23d7b50c95be02752dcb5d733ff889ebfa240a7bade81304a8cc75bdfdce1e34139e6cb8bcc0988685ae4f86753bb613dd2f64eb7808ac205678e132c5cfb694d995fc5bb020ba873776bd57547cf25c89a292dd0157d6b02d580bdb459c42cded7656e40507e1edaf69034e9c999226d3882f6057ff102ebb173b61dcf7e638b09
def recordsBlock24 : Nat := 0xc483424f4ed2965549b110e591b191962302037f527169641abf53c56fc1daa4a8300dff3c3681c457f868a166589188804449b4c791176781a1c56f18946c42024fd8ea4d30451c3c7624808f18620014f6a326a6582fcd06ff10607b6b0f8144f0defeee3100e79093b70040587808015eb10baee4488599d04a7a12c3a917bf378a5f549ff18d126e748e661c1a0fcff3e1d64f30eb8f9a5158cdb0d86c7b32c6c3bfe05dff76fcddcf758683ce954d6083b6cc969161cbd9f42c3200a7b3d1a4a2cf4c85ba9221a244618005309a272c19534e55f3153d0aeb0b813f8b79903edc7f479db83814da90d808cd43e44eb85d947c027bf9f08c50606f1d958336892df4ba8510298b72140286979f6d03c9441e77a1a12ffeb0b0f44807fbdbb42ee3739dd3085d6d85405cacab8e6ef0a6bf05dec42d6b204a1ae9030d857ac8479fedcf7aed756140451213fe7c860a9065037835ca730985c53d7f9c3f8806671fcbf638c61848041767ea22cb924c0c5a89202cd22880505a20bee44c89f639270b4193d20702215e46e05a25c623be19003d7e96b00816084bfccd06008d7ad2d5a2258440524550af5439c2dfd9cec0524e24280353ded28b98b6273e9e6caf833f6101497dae3b4db54b4e8f1a5739b008370126f7adb03033077191a78e2fd7c2080a03577209f227b80fa798cd2d0e02a028486628e8c301a5879c0f6820347e0251645e0ed9845353594208e7ea3078104323aa44e83f5f52816cd7b9a98380923efcd9280fbbe961e6ae0791a02a04e60ca5c234fbb0e49fd878272060d02b30b6116df5d2bb87b20ca6d8f30604c332803eb7ffd9d3d8f28a7db6182c6f00d0eb28eeaa908934c3ea6e80c14002b5707ef0a63404b49bffec60a60905024a8c6d496ea57a153be64ad80ee813cdf03b9453d8a311f707337be8f640abcef05e4b7fb675e7d9945759a062051d1dcfbfe9efd30a4b8fe85d8609c16753598a6e3465989d5c71203c9b040ac4cf52bd11c5c669e99956a119581c3856a379f956003db498dd39dd0804a0406e441544733a10337ad6035b8033022a6c64dbe39b2bdc95ea686b0999b0a53e1e6e54fcaf2c55921c3821842700a8fa3d48400839db5c9cc5d582ac0c08781558588a507854208ea4b7906050217903869dd476f8531033aa196905014a4d146f26ec5a4805192dcf8fd8111ccb5456a3ba9913e7f19cacbffec06040f3983ade8bf82e8b9c8553f82602050fb6ee70f169e4a025a4529cc9b0080a23d4970b2dfb573fdb5ee78e9980008314bd234868bbf8c95fd71ceb0bfe083ea3fc40b22930d914b8fb27bf5fe145cd4f0b5ac314a57628ae8741d22901089e19187e573cdc3c30f8541a97f40a1f5158e7f065680f7f4b58cd08bf80401404ccd142048d597cdf307065fb00a7532330f0aaadec15616e1f142430008ff2e106f8a917feb400c009e817000a911409550c57707145ed5fa9e85c0409c379dac4ad407c93f195264d47402c148dc523f6d303cd5857b70a3afd01366782326e8600e7470839e0bc97e40870cc01b58106995bf6d2f4f06abf005564313f44add910dd927a947ec2020216860c62c1b74e0f2b0ab528c6afb80b50d90c63bd3d14349aeeb602b17d808caa72d97d3bf500f6f02d600f6bea05018e4c86e71a7a235ec9c9b74d0870133060b02b680d8bc74be508df92fa0a82b8c263f087d28ea0e0556f14d7cc0c8fcff8d8c54447974b78affea02f60501dddd936b725367ef779b8e81
def recordsBlock25 : Nat := 0xcb20549bf4e228fd5bc3e6f24fb4c7065804bff7d1768736a5b795459207d300387178c30d6d96b747041b5be212ac09409815383b91011b5136319257f3ccae092bb57650c202035b094ebce9f6656026cd529e65bc4b61c4df1d9f3e2b2a829fe91fe46944bde13068f9df62595006dfae9fbec43336cd7c0ae2b578ca6078528e8dc374efc455b2b95342065202b1239e29ccf6a3805bcfceffacb288095bb0cec9aeb2be90b8ef929e7c1d83dd0815125afccdf3c3a64742f00ca0940a401f1dd9ff21a4a1bc53ecf505c0f1a6a28707f2a0a08eaa81c9518b27815c9bedf9688f901eb3510563384164091e68672e81f0761080bff7e64cae606e8c405b85c863bd08e2fcca85d64e021a606f52c175ef2852a89f7e040f901554a7fc251406fbd2cf7bd5945d93408ac3a870a4d9ec4ab4f68879a9cc98041b9e36b6be5a8b64662c05096a35a01762b285afc3933bfe99694a9ff141815c3da279a172ba7c19e5069a6202700519c72d2e123d5ad7cb4bfc08e2c96035fc74ffc6a952b3b0ff1a6fb2464a058f3da69c0eb1f9f8b6e99db6f932480d9c97a647a2038db86878c8b369920087c71393e5dcb93ba7e8c56463cc8e04dab616e254c32f99c7d6fdacb10081e8ee984563b90c9c143751cb274b23011c0c3f636c35c9504c8d7b9b36591408250a54f27fdb112a6165fdc39ac882c0f0213371a4998ee4ec26d34df64302b15bb4275dfb9a53aa0a4db7f732101206edec9d9be24aec0f5fcdab1c05416bf6f7427dbc1e8d69bcc8b80f6c820406863d1d5c9a480359b009d002640057f2585e696d364b9f9077f6e9d31f8012538310bb1f668791fc79555a18f8010ccdd34974b0eca2a74713decc56e0089c82d05cdb98da44dd2b6fa4263d051a8c2a235052c7850c21f8805a1491a8d41e83d544adc4e6fab124b5b134406809ab7e3a367fbd884b9b82d5806a04a791dc1303a05a701a648fa11663c491139ecf56eb202e11c5cb1636bb1d8b4d74a9c6b86e0f61675eb4ec4718e80820988ad6d9e1aa9768a40ba09221604bc30a353067dfb700213d4d25708b05671b9dc3fca664c388be9f9afb1fb015c3b00e60d460070a21322e083d0dc342247f97557beb94ba78403c72ac720447c89f388bf5d0941ddad952f1638025a0ea4f3d0a2b4bdfaf3b2cc6e2678a8e3cd24667650b114772bb068a98dc78b0c1edc2c1ffeceda9018edd2c4fa02314f99f315c1d3a0552ff9ae5b03505a05436e5c1ff92d55e7313bcd5b1b01587cdb5279c5ca8cdea3a5e38b98d468bd1800f9e7ba080b258bde29a04460502a162a0fe67e4c010694de6a66340240df090177412d916e174758edb19814d44f3163d3d92e71504aebe2098c8053482d492a76f727ebddac513f2c620429049b92634007c9decf1f9c8663000b2523b89400b577eb57c887d80b17801a42b76a9704f0ac346749400d18b83c402711cf01166b22f5ea190448c5a090815a61f24e32a0f861814ce9b62c028d0f9025db5f791452c08c01230400113fe5c3efcc709b1ebc6c166d1d77c0aee7ed083cae81a8b1c72994b785c40216ab72cb9861ce23f4126234c762b0414b1be9c844f6b1804ca816a8eb150143b16676b7c7cbbc386a1f22d518a40852b22f184bc91bcf05489c5c2e9a204362a61568afc203e9ccb96819f6280184d06c01cbef164bd48bc42b66313814f941b0af5307875d8f4a48b5058980822fd2c47d268ec5bcf23105d1cc4a0533fff232ccd5c1392d286229e2
def recordsBlock26 : Nat := 0xd1a06b8c0916c92654d5e79350f71c408002486e345b831213c66d73d028e9b460f45ef62ac11b68f4edf33a4f4b41a2c0aec527f5367af0e09fc370d40de0100360f89dbb3ab50352f6fc759b203c9025c44a7b20ef37ffb8c1d43f47d03d8256e5572f9ff856f6f1855c4eae1a28089c49c043caecf4c68d5c793f48968045fc0171fa1e698375039aee0a668902961818194b5d6a145946d6e6923440193a8a42b573171893ebe07e4069a1c02abd8f6e55d1ed9c98b23e5f052d0c364661519379bf1d521a7f8c0cb60820062a4f55bcfb66cff569356a19001a80a9bc3e2996c21e45bbd835ad5a1a140a528178f4f1cb69f38721e3b136d08056ffc751e9cfa1bb27ace5392400b4020ef86936cd8b6ef97f72c6a1493418114d231f047d73fec6fb88d065a80643412d2b7c9edea4541061deb868c30e8ce564e034d5caf585ee526c5b36682011ae2643c45e6423669639987ae340864ab1be7fa920ee09149e25cf8552900c0fafb93d31ac7e8234c9a7f2840de02fa8b8bae6b27651f209c37dd80680010caf61b613006fc88baa29acdb88581398574a81647c3dda88ebd7b86557c0ab76473e0985c6e746892abef40be2964c5c95e3e9942a8de7b1a58ced67f029d7d2891eb489e495cbd54bb9033f0a96b8e9fc1d37fdf738d22464d98a04043ec30d7c8720410e5d3b8713e6cfa0336b780b25164d2eb9a800172a067c0445b21dff675a811cd00464a6d8b3d813cce9fd22b31b67476de59bf8f99e805a54065111663ca2a0887e5e392cf2045d70efe4bfec0bcc883906f509678021216cf664fc28844a5143e812e33b87a178f52e0eb8709cf1ea6a371819d8702f95acdc383bbd134c5815d7cccea0020eadb94a44328c0379ef3048e674029441cca69bc885b2c4b44d22dd8a1812031c4bfc7ffc948b8841aefc840940b07bb70680a3545b3d63e48853ace64864975af97da982360cd2811c4d0250179799cc84d4d2dc1db09acfd02b390102460b235798c51fa30caec38f08a80d87f99a83b31233a73072dc3be8ce20a6a2358dc68fe693b760e79319e63d020eb4c0feef19024a1b9bafaa170a506c382fdba09f724974fb19759fd99c008b5dd7fc0d9161dd5b293741870cde055809ca1cec893bfc97a6922d2266e140eb66e483357e3155cf98aa503b36815a4aa8349daf9b0b356759649fd9b00ad397bd331f7506ddb69671e9e0cd602c03f3485527de0d476a607a2d566a15974916272b1fb586eb181e9f42334812a015f45b0a37edeb6a03a24be59a00641b1023ead2e04a61ebebb5c14cce0a7d88c17495c69a28c1c4bb13be66601c1f9f5a6d49a5d990b935bbb3a332810f0eba08ae9dcfa79adaa38b05999015021b311886113fb1f28ee836a8cc6026ecf93053b001b6768ca72f729662004f8149703043247e8cdf95b592971002017f10f67cdedb3403b76a304d98400c528c0270ab95ae0d729cc5660cc0042252b90c86b45f97ba746c519165f0207c7c930edbf2ebfdd07cd96448288aa0248d9ba46e29d0372ed214661978097b2b55f5467ecd4b100f310bd0cba02b234345ff53320c8a192f2747165c020c5bb3b3a73ce839209ffa97c632d8f14e344df241a1367c1a9a3f7f1841809dedbe255be85dd9fa3ca612b342ea048196bb415e790e24e83128bf213fd16a730c9d678c93dc74ccc5ababb87381245b31f91e3ab57f9ba6c9e8ba19680a62bafa4c892e9250fb5fb03f561a404259cded152508b59a9057480a4
def recordsBlock27 : Nat := 0xd80045d95f5703d382456ccfacad2ff6bf04349f126c9e1167e086c7652e6a0438287057148f335a6da3743ebbd89cdb808f1663e7e345e690a90899b5f96d7c041e4dcbf5eb35b1db0959a91e666bd02393bef888840fe4bef68e46a1a930811bb1f49a3b3010aca2a209c24d873004574e55be477e46d979b1f8bb66d7804009209a9fe3c10e5124ca218466bb014a8e4e49f1a361d3afd89de09bb5d0121c53cbd00657f71d717ae96ff1ae43e0edb9854b1d8ce763722965948d709b0d61a27fb7f4e4415170880fe16b71b7c6ec6848506188244b45adbb13368107c5b5dd945b836457a2a3088ec7c808226e12b3a74bbe56593752e9e05c40331ccf39f87bcd945250c698b533f3016d8d71d88cf6c0295cb90891478260886415f9592c431c70577f7574410b809eddb55b0545606238431840eacd6c04a9868bc0e5ff20ffde1ad80db649a0219b311fb7bc501f29215b20ab335a81424128a5a3f96c225a1a92510d82fc08afc192011472bd44c406699c622160d050f17c95c913c6ac59589f1e96b402557f45a8ac414b24c7af81386ab59815137816e6aea74fdcbe6f76e161ac80a3a99c694f3f2d2b3f72aeb9da0d6204131f8a03ba1ab18bed7c4669fb21402ac8d1545911c73a4f0ba2bacdf02681142094fbdc4110d1a4d839f7cbdac00ab011e5b2a515b32edd7bdbe0a8d5e04d792c9592b1a89b22fbbc364146ae01253837638f1a31deb7144fe63baac014952513fdc795946362b35218edab41009937391ed4e80483a5987b276d380322b4a8232e1761a223c06d19cc6ac050440084343def00a1f55b333c5355803078ffa2721373585a1f24804d81703c1b10197a1776636af2de7b9be4d541e143114a77c9ee2c653fb3c058a6a901108b8333e0a007c81a0a96408b3540127bded59bcf193e53f85d22e395a9c09f5ebc689d079ecd7f356328d44d4c04806d54902fbf6dcee0ff832d136a52912203eb3ec521e8ea7539bce0c352013619e2d293f3e234ebf670b8a65a8c08478cc2524af6ff16614cb8541ad4429067989110702eb808ff69e1ec825b01b837356b8ffec42d25c8add97f100011c839d7ad4a3fa74790321bb3c5a84521c55cdbc23035dbcc73552dba8d400463a76c4e7fc1872a1352279a6269f01904ec621ef3993b8db7c3ade3425f8138b6e855fb9fe4c0f764d6b503180931bc23890952cb84bb8c36e030725c404e7ccf4b199c64ab2236dce0f0c448022d02d9f3e2c7af272cc9f2a39734f013694dc462a551712a47e7936715a740815d1aa8c92fb5ad8950a52ea64d3805172ea7918cba74b489959ef43e69b1414029a85abb1ff3d216c0e667eb4d00de1c45874e0f01ffa5399e8526da6405394a1b372ba4ed49afebfb0caed3003827ec8b4482db18b0725ba1dbd3da0f5a829bb1d03e2aa2f7d972c429b4b87875332e794f72bacc3cb26ba5cc1a402154815530b106f4cf9deb5a500208030ded9f552f1f55686ef3aecc5b696016fa750fb2ef7d30157d0ef0f6b34a8695c6d59030238cb0072652fb2c5a5008aa0bf389ba5b27d1b53fbf68e2d2602c8e5266fba54108f2a1871399803f14a013e2aeb16a50332f6167312e349013f97f24c9e1cdc272c60176fe59a440859ddca03c57363f9f8e94a56da06a021f658379caca293610f304d7a069002b870bb687ffd4d4a4f578051b53478d490f4d1db79f1ac002eb9ad664896c0c8436adceef050351c2dbf41ecad1c04e6c6598eff367c97a123d5c7d8
def recordsBlock28 : Nat := 0x6d8495856990b464e91eedc584b02086f0050625fefc985736ab7714f7f708b7781165aeafec945de903817f2771e5bb94086c364d22bfa9985ea6a208bf2a5e057307f19324beb6dd6eef3c3014015013af21eeaf69d5aa1932a52d0960ac010c89acaac7a3934b6a7a5547a15bb47c8bfec18803dbe6f6044db44c82dd8041691d169f3a8ba64486327c4f307b037e143f594bc532c00310bcb081375810f22148967cf42592c0e55b00cc870001dcedb768994197416445ed7c6dd40078cfeca5194d20ac7bc1d4719c6e913371e2fa0c5f298e9a4b7cc76ba0198148dc76f818222d8b98dc9c25ef1ba014d801c5cc64c836828f859f220adce041763234b6dcb8d3fb1c3153d5e6e60213444c2576b7b633aee5d0c86ab728103d1640369efa8340e7f75da9c43f008e879323969e80b2099765559c21ce0458bef2bd39a8cee99d42aa73996e40d467b94a01eec67ca067e4ed9dc003811e8ea19966da99b869c8b2a6f5db8c78bf149c15c86c311e1e8678d67adc40a7de464ce1f1038001cfdb1da926e1023a3e1d3701b6df03685268dc17370015b5a95a1048925cd9588d254c15b7c080b001718216081ee44437f95041f8042b63a47d4d58e0cbe182aa42c66de02380408a276987adb0627f88d5d2428153fc7cf3f21985a09d1df8baa7db74046d3394ca3180c6db3d8b8807f28fc023724e21e614c3ef85e7c1924174520288c7933b7b80733387193d067436e013bc2617a35781cffb76601d7165b6c0a210235163e57cb0cc481fb66eadb404376133319ac6f75e73f4ba98636d9025c958978bf17e4272b016ef5c690e8003e5b536f2d392d2ca1d30535689740303e9908c09538117e59e1eff30db01e62bc6445d63f858d7792d69fea6d70246dd8856961d0c6678fc99697c36b014b02dabc15dbe8224d302929acdb5415fa1d7297c09e3b112b92f61b58506040007e04691e0acdc35da5549156d44f8db5ecf435976a12228778ee4a109811b12d8ea43c050afbc5b59e9eb122008dadf01357727c7fb6bc711dc6a298031b9041bc1dcfbe6bae701a343a6d30e9669d740c7a916457890843751812812f6e0ec0e221696f768b129cc31b480908da836b32ce494d1e67585d00da202fc02dc0f7ba80a5f9347fc65d46d002146ce40ff45aa60a0bd31dd416a25009a40426f7418e0348c55d828775b3c0840141076a76aa42ce17563dc3ed9c5a53a0404a7900a8cb32cef8cca26cd02af8f4ce1b0a9b0358f59c3732d970815ec92f1506e9626f0b39ac0c8b5b30084d5a09f07d6adc83c586515a6c02a02cd8bc32cc8eb3a91f444f0c70b28d01843167bdd8f677e5fc3020515bb6581003765abdca4503fff143b156d8e8008ed78786942e6c354b71e565476d940818f885c0363a483ca38cc8dfdc6c90923e075640945139d341616198d364079610b361644cdd59ba0ea0a597db1c00b57a3691d0ea1e8f59451bd4e006a02519dba59e3a978399f402d42596c602b5fb92f48b994c1de4b0e7875713e8151944b1d67b2225a0cba509ec9840004d61d2a2a18b025ad29bddd79bc5c20740ddc389e90535c4150135107c6c50e38d9f5d61a808eeb2c4176e054843a71ae8dbc85d7abf1ab287b2605fc09408c0732d397f6f2bb300f0025a62d8804a354eb5c10349ca379bbb168a06c30231a9b663595cf54d71d8c1337836100dfbcaf8644f8c5ea125b328615c73804fd5d1930f3fcb638f658ab0f68d820a2660d20036fac9fc77478c6ba0
def recordsBlock29 : Nat := 0xe520a65bbc9d5fc95997e7a62fd3593728025dcd277382e5168d65fb58789b29d0129d3567fa49fb60b815c96fa9f1c9c0649a1bf09af5e89615ea6af0faee4c0448ca169b385b0d26404bef24ce4a405793674b874a7eb711bb644488a3928b1ee7dad148723f759b23c0c80a1c900a2367ba68e4e3c3727a3b984692d8404a24ecf13a8ec65dbf44ea8a03b723026296e29438fa0bcf0792d8495a391122f0281e0932a4bbe224f642d65dc8400cd107d0ae545b800d782cf2330e40002b116b45507187790ca8a4d0d371f1ba5b36d758df77d6b93d27cc2161dd02bf2aea162661b397c50fea8bec07c808fbdad627ab04c8b59142b496f283c1c2a77c57a6d65d2b046b4cea6b10f0020127f586f69079c935ce64b70407e008b7d693b6c9dae385d83ab686c9c780871b1b7d39d99d8b5c4a931c3ca956045fe95b3805f620b5aa52168f3971d0e561d5dfeb734650913ecdfbd48b8e00dea5141f73723ec1485d72cb5604d808517983d087c743e4620dc45c12e360215d108d3d3e6915df5c96a5f5571a040f5f5dfa8985e351dfc3123250b8c82926a367040441ca7bdba8ccfa4dc6008d677d3d1263d582031d8de576ee2e0517e8c7d23cbb1e6ae1bbc1a4402574f9fa82b8b92e67c7c498371ceba38b01852490d7051a0bb47b96eb466b5c545a2b89a970df6f6f83d283a69272e2805762639391af99ed900b331c5c7713028ef3a87b1e538206ac922130d3b890126c6cdd7a48bd47ff9e368cdc4dc440b0539113856f6c4a33a43be0026e2002c7f79a40b57fabbd8f8014cfe370f1538cde8164fbf7a2491a23a72b5b870023ad9d9dc6b02d993517865d911c343d113bf43926d7f46ca25a076c7ce180067ee7b0cd92f046c25ff0e13f570b024545d7c21889a8766c3ab183473851a064810139b8789898e089bc608dc24085a3cf6dd614135f8879dfd2f2004a04a97a10444be14c215ca4ffb18270802b1c5389a1d9c1df899802debf2866010af50c0ef5b8995d17ed44a5cb5c1c0c40c382e1d51c20c15b967992a462204224a3cbb160d40f85d600cab3662b0200a0de3448ef6100a409e7209038301401c3ba4e3b78cd1d879559755895c0c5b4019e9adcf977cdc6d1d224ce0a048fab6fc94333e7292f6f76edaf7041e4aa605a6675b2a44c5ec7ab5073818158efe00ff95dd82dbcd0f0566edc08087fbab7f89985a53bfc1813bee8e02051e524360084ec64ab3b24dcebe2870233e452d33a487af82526a26fec1ac0118b822b5c40c9052d9984a1484d8d408011814aba19e20bf3aae30ad5ae000a2b9f477d2777ae7ff1072bcd346ff0267066423e3264daea930d0e66eb7f012f023a11862b7d02b3bddc8bdc4ecc0657e06cb04004280d582f9c5888dfa0477e9b19023c5b41f4ea99d23f26fc00168aeb53e5ddb3714792247fb512e87a5d419a48a8f515cbc5abf75855beccd3ec9775c561345cee0efbddcacdf40a1127999029e1110607b41e08456f902aad64a677079c913e899c2fa72b7c00b269addb7fd33e38ec22af41e31bdc14e2027259a24e5e22f9ba9dfb98dec02fdd8a72565010a19492e5bd9656f501802d9505edb1779dffb04fcd5037a015015c814d4c21c30fa7e992c2a54000dd79df071b48c0f37697244c0880e2051936a47177ba465e1383fe64956f3020441ad07159daa0c14433ed951379012a6747701a6ecff1ab6f2b7ecedbc450618e34793c53ca44785ea6e6aa2c20363598eb0062366616e4fa89ae0
def recordsBlock30 : Nat := 0xebc0436a0087b3407ebd5adbc3ccc9521302103478b3cca9a30b5beb659edf2180148c80567c2c14eafba0dc234a1c270162ae7994a32d057c0555eca59de0ca2a0c0d66b24d21e2db825168089275d162e2421026e72078e6f1539a0e43ae011b5e3badee942fd61ede5df1185328543ea16b866d037884f3d34d0d0eeb602301ef3244e9be60d3e319e416875a053f576c463df8899fdaa56523883ac92022840d69ddea8bf57cace34b1dd600208e88e1ca6157d08e197f7e974eae005649278f0e2eaa46028886a2b3756007f8f18a0651199f42ba9896aca3aa80dac48705dc8c75bac96e0df23ac808085ddb8c267191e19dea73ca40be04804d97e47b15e276efd88f05df4e7754020de0eccf94498df845226b4c0e0438116805104831cf1421026a34fc09d4c143e9913237d86791c85aa94d7caea4040f9694c15119d554ec0606ef98751021dba0ce9479a019fe894698cd3803812b1fcd757629a45fa7969b846b821c086b13dcaaa6fb9b39b116470ce8ea0057eaa6357d940595fda1e5b62c774f02a3b5137eed25e5edae900156a02240149dc4d0b63b1327bf114ce2b8e03b01409bce0d75cad4b4fed3a7107cc5b6032ae2898496d3837dfa04d0768c23e0514a129e45aaf2dfc29dd83ccf2177a8971bc8b247a3204a45e4e5dd0780c408649dae9753f68c1b112e1afdf2e9c040b65382e6720847d02bb4850ea74d0238517bd89ea0f17a5ae90054f3ba601db32c0ad0390258cf612daa42b9d2d442baa7034d1d5829fcd8dc0db5ce94092ef28f7fd5d076db18734096d9749025a769c2b351b568253b469bdc23a40059ca89b16ed712362fc81112f05d1c0056ac290ecc6d2264eb1b4482d6e8c000a80918db1cce537980c0203a1043163c6f274a3969cdd18fafbab12e04e010d50fdd1b72daad3bf91c4656c1a4c0abeffd4d7b203e9c04026b273f610408bc143d68ae5e61831ad0be26047450298a12f96e3edf1f944a515b9bc3a2029abca2ffd792e129e78d7bd53edd0c0975a8ed2c89071c8b9fab183544e8402ba66672d7824897d428c60434974102ad97b5ac5bbd801aee8cb97b49ba0011f18957ec00268bbd1236d5c3e5cfc090d778a8dc92b1728569e2bafacc04a020ad07d2eb2f9c078b6eba4b45286028e00891ea9b9a470e4276dc3b939f06bf018b6a8acac84a7b193d34c89cf4080e2523ceec4b0db4f2ef55abeae78040196b83c6be0b0ce36a80e9dbf03e033eafe619942caa664f55d12b4bb9d81012050a95ad92daa2da26214411ce80e5e0c75458159da286e65182094e72040614c5b74f9838ddde067eeae4738453e4e10c6c8d63412665dabb15239b8100ba8e29bee7ce3fa841dcebe3dcd80a1aafeeeeb64dba92e42992048ee6a2b30080d06b89bcf6c9721c4fced734006e943b1df88ea19092b1aa06e0b99801ff3f0cf512417a628374b45081cc83d23c977264692f7d54e2e2ca16800e04b134e21f5d8ee61c4bea7df35473105377d091c8bb252ccbccbcc853f39801162652100194207de8e6f4e77a5cbcb4673d47dcaf4136b6efcbbd24f442804df39365be58700ece0bfc3508b72e01a2e5c621a9b01ee3394afd3c4080380ce9848ce118927b8b43f248a9000101a9a1833494eafeedd3ffc059050e5a0a0278c33dd1c26d547e72d1751d72c020d8b30c278a964ccfcafe3435f39581122b520c383f5714190e49e0679ca80545f14a8f0359dd09cfe139a05200e02c9408bcdc7b6633b11c004475c
def recordsBlock31 : Nat := 0xf2c0467a79d8aaf7ae83850d2b7eb5f784022bb89daef9fd1aec43d6c98cc63ca810fede5ddf746cc79ae148d6b0c9e500568a911ba15781ea8e84ec503842a00a61533743722a1458f048c56bc37931510866d62efd4270d507972e37c1d00122888e3fd996470bd321181ee69e48340259049a62d93aa5ac03224434f220543235f6fd7e205728f6ce5c77628d023960ca963b7968d666413e0c453c8010918356045baf5033ae330ebb8087061ac01f5fe2fd0669640d60b28fef1e861ebd87df78ed506a0465279fb478e001c0847371a89d572ca330832fdbc6812bce3728544c940157b0c92e6dde31156cff2114bbfec1ebd0f76b2bf806a05628aafb0d81625de6307822c2718f0293013e936a17f2f98148f730acbc5809d1078de0876b14e310be599435e281207f7aa22fe3a38492a5e767a52f12a807dc98d985626c7682a3ff083878803675442127a497d57b7594fabfabc3820d71cebcfc9d9f6ec02a7c41e79e1808006180c5bf44d696c128a8fed603204740c2f3edd309d728dc3e9799608e020dbe41244b90e5101ef3e64b073c28226227b25b0291a46ff26918191c0d4098298df0d1b9df135e4bc3dc6b0f08a6810af4dd43c098f5ab34efe60a78311972cdc94912ebf27e35b2a15afbc102a7ee44a5d6077a90cae11414d2de0458f98b962087dbe6560bd727102af0002637d601d1614111bb45489e88377f021c5ce81c8c06654e3b6c3aa5d0bbf00b11ba90b1b645b78bca456c8e3897808d46b7155f9a39826c2f08dc822efa0542b0671d0a5a31e1d76ccd427477c01863ee190e55a6e8519cf45aa943bd8c5608bfb0da4ed616f1779b68469de801982e1ceaa00b089924e413f702ef28705f633d9c2186d32624bd0200d7780d348b63d9a7e212bdb80b74325c01a809ae45d49c4e39cfd2088237539020805ce2f1cf1f9706be16a8ff1c87a29e083d0e9024ae6e5c92d2abff5dc90a70120a5956d2117c3f87f4146d4a23bb8110e55dd5c04064fc29d00063321dd805053a171e27111fd9be8138a21a1680672b72a8ec24f63b4b6f27bf7157750202e7a3e340fd76bd1807050bda3ba010e1ca6eab89fc97699d8c3dde9876408fdcb471d1806796f90ab48341eee62914a54f789f805460315b76fb22772028a0751025107c610316b4e333bbb88124810ea5310d69d5cab5530faf1dc0087bcb63d0ccad1e719661907bcae060579b1eba20a5e681f7fa3ba631d6d4023ab0474270b24ac2e109a5809f9490111bb3ca5f08d3c153307d3f2729dbc05f0ac4944751d03531d08cb056cedc0d05ea8853f9ee72c1bffd5360fb70f0221e696048105f203ab6de26cf7bb6811d7cbe90179becce9f577e76131db01461dd53ceb81e374cfcd53c8224ed604b3fabd207cf78431782744005f76a1b176eafb14ad993d3b4f9b984d10e7000b9c22b6bf4471dac064a9132b5da548e0d530d233da4eb7b049abceaeed004576fb5c76c35f59f007fdd35d049a0226072185f29864dd522f238247bb38248ccd87bc0d5b5100064e2bb8bd3d40501ec12451a554159e63c56880eecc0a4d76bec07fa88d86cb075b90493ea028a1933d18b043f726ea435298f3b28153a3dd5113defc456e1428aae25d900e6c4965321fc82d243d7260a222ec6040f95346e88b5f68c681464919676203c2e0ca2ee78823aa4d3688a0d3bb08113907d3e2fa467d05e2bc77bdc1d800422b4feed4cce044d986f72efb6ebe0a1dabaf1f7c0880f8d790b0afb6
def recordsBlock32 : Nat := 0x3f6056d1e0e055fa16790f3e0af47233340261ed82dd80313f9c54b5a8c57a0d5810c64e4a5dacbf50fb351f1788244940c68d01766614d5dc41a5652a804f96041e31287f1c37cf7e276021c49c7ca01289b5f72be4f75907f2255da873e48114f8e774ac752119fb21a1b5b5df20056739c687bec5dfe1bd924cce52f8e0448c3e0b660ccf0d7637ce39b247c602084d1618e7dfbe5a8e8d78ea2a82f028a79613f43e379b12521d53265c01c3c3d69d25986fd4a8eeedf4bcdf0f8a00cb344309faa9192e41ef0e4a3a2730070e9bfca19a5e3a15058360781be2015877847436ec195d36f3539ec189043449b2f1a811fb7d148bd82b918ef8651713faa742261dcc9cf89a2ef3d7c2044f1f6e4f6cbba6f4eae430d6f03e0815675c6ea694a0f3683c02580e59f0009452f470022de7188d536c285ba0981c070802dc8d9a5d06af650ae45b28a0253cc697a1c8eb7bb1a25dbab60bdf8104d1ed229da1594af28b3009821ef8142465b251537115324138759f56f7a0350c9157ad272ff049c2413a0e80640bbfd7bc2e878338b8dd4151f83617b82a0c3bdf43ed720b597daffd0bedef0094469996f6f0c61ee3c3727dc0e4280254cfa766b0d71e617600a45cf9080021c1b0e8e29aa7455df6d50fd2dbdd810093439086639cbcfcd20e96891ee80c5a4492d4c9eb0ded9ca4e47544f72044af3c703a12ccc70bdad29d4a97b8014364b2dc62d7e0593b6033e52b3db82900295c0ba2cc0369e8f7378559ed8094bcfe8d067dd8a37f455b28484f6a025bb41ec9a811ad6e0a8b663fbc7b4028eb54bf2e1a3e64301c6c56578bd9800ac8aa32639a76cf29abcc6475dec83d1ad8592717c3d5731ffbadc44af620048ff121d07bf932c0c44e8e14d7b0021d6019e26cc186eef00b9c5d69bd78130e61db3119616173f635c4e8781f80af9c2bb0dfa5d4763a393403e50f5c05738cde7e15e116cfbc2ec36bf27ad029a5b194ea28b2f9702c47b9b9f3d601103362ca4d85e007ad04b335635c2c0577ae9423c85ef256f28b52d38af5605842e56edcf8f73bf235837f08602502b3def417c04882927f267b92d8bd50121e84dc537e7890d38565cc95e80640a0fc5251a9eddaef08d3288e1ca528020577dc087b9d4e9352710070c97a9021fc3a9e62883f8b0ca13fd7befbd40b38eb0810254f0337c0d29d698c1e9c340aebbe2bc0e444867a8e4213c6f4c0516bdf9d25225e2f8770c1937e801d050d907024badb20de2961eaf37b8ec810208e2a5d173a10f87f9c090aa1e940466f11613dcb58dd1b1f8ca340444004279db15ac442303b4771183bf77a4015836bfaa0f86e9a98c120076e33d1819d8b257e65ef4520d8929ec24e1e8818d0305018b5fa37fbdb060b1606f42080ce27fc2dda2293ef1362914817a01331805e254fe7010fd904125b44a99078ac82da57f7218201e38045365de7c020b15f54494324348ed5fced14ef3c1a103946840dfa1ad7472bb2d14379d04244256235fd5cf18ebba68d2bd0a80a8f99b023160b3970588ff471a0de70049ac7077631b74fda51787ea59af360a35ab82f11badd3589e9c40ed4921402b0d484c20541abb5582b93ce483cd012cf7395b40e61b3a8881d3ab56de640906056f5a22e2125f29ddc6f7d22980518f2835076bfa21743dc0e90da798023c3c186177a589c13d79933e5f0508156c020126d03fc02d947aedebf1acc04d0c8a8c194cce623dc5b0df6eaf2e040aa72a3af51eb573ba6ca9cd80
def recordsBlock33 : Nat := 0x100041c2c4911f327f011991e9cf1007fc0d3855c765ca54f749f6211b369c1010152ef9b1f5c1635b6475e958df18074a0624ab4e34970c96bb20bae9f2cff6049c93da1254b43f63cb4ca4f91d7fa011bf14062de5d567252c98494bf3fc814af7298864b5fda66d7b8f5aae1fe008168a191d2b43633197717340701920547e0f337aaa185cfc568e3891176e02844fdf4122c6e8afc6b4b04e2bbfb80a3fc7bd9ca50d26e1ac29095959fd83df31aea348ea6cf9564ef4452a2ea01ee5c92c493485bf048f932f8ccc7f50003bab8eee759581eb34dfa09261b701546f7548c5899316d099e9b0b540cc09f9f8ef4afb18728ec1aa6c14a24ae06a51be77994ca63f27f34e97aee7f4020d2500a54225e5b5ddb86e3e0abf981a57f06055662b36c6f20186cd812fc0abeff9c2ac65284d670bf2f61d0fe4051dda1c0ba81f57a74852a1e72803502870cde6cd3775ff3ccb0e8a5703f882aa52c9b3a22b1fa6e9d5ee0480009405edb584ddfb84dde0ff1b319d660380495ab4cdf9e16f2fc2bf85c9f2e7f00262a03881559cb2dd6cfcbf8d6880c81286c2e9cb1dd518232f806c87012680833cc8d0dcf48963ccd1fee3ce0fde2a67c45afbbda705ae01e228312d448576d60a475180e7031c9861398ae3f70122eef6e5e69234ababdb6b1d439fb4145edf28831824d145bc384eddf8fd8076aa343a8339b0f2b99bbc93b807eb5600e925d0f8cdf3f4867c3fb3bcbf50659cd461166731e4ddf80e7d7799fa414c8a3a1c4521242a122f9222606fd0057a720b4ed057232741e8f754b1113028c517691f109c4edfe27823a93bf3aa9ce507f48b22e2ab4b61c9bef10094888b067e3167664feaa82182daf2fcc000093b993ca3108e5eacc9ea40a02402c12209a8a0bb73af20ac0d95123f2810945226bc28b8b207cf5c7db135f900a0849505c4f6225843e99f40bde0e206d663512108668dcddca96ed26d02203697d2dc4db99ca0717528a69388a78e945285fd8090bb4110401296559e1c526e1fa141e0c9552bb5106e3286fc604408056cbcc43c175a8cfa599847e202b95b1d91c7976f02c5edb2c64ebf0808e5d36af835a05f1ef82a1418ddf81190f2c0f8d40fc14eac609656442008062e03708aa8f358b39c3a6ac0507df025099588d46caaba71c6f0d5d55bef01199b266ab4f0ab9c96822801c55f74555c0a643df0076754e0c54c4e08fb8062454406a5568038a713a6449a77db0270481753e3c8379c7b3ba21ee706980c29be2784bcc183f95da8cbaa2df6808c5460b8b288a440fd371bbe954fb20727310932c969c7b931b3a928687d804475690821503dbcf5c0324ce58beb809d2a2d0c1ffd6d7dad14825f64df588c183b007972fdc3474b5b81023471c04099121632164c47ea7566b563d214005d79edbc1e2d183e6b646d3913bea8029aabc56f3beb06780f706ccbb5f5002dc2789e5d9174728f7a95e19dea52075cf35b4c8fc45469899f8f2e680fd02574120010471461b70b9785731be980baa769b19aa8a264c1a1ce7f01df4809564ae99cf253b7537ada4e5122fa2040f26abe9f1378305b24cb79cbd7d0021cac8f3b20dae8d367bb1a77eb8bb811ff62032b018fccba99ed3552f81a40a5308b4fd3279564ae17eba5134f9e045ed94a2411185ea2431659f74b7ce0206e22e5806833247479304e0689480143639d13e94dd61e0a1ce6a8ad5f3410bc183983218843898e50f58f60f98031115f746855882c4e06ea94d59
def recordsBlock34 : Nat := 0x105e1c84c2e7b9dc7eb8d8d212fafce082e01199ad29bcd505467dd70fd56b39010a545fdc8151a2b6ab28e5e1f48a60b409214a22d13cab32f8b8b31f10d8f1406a50036a59eceb577d36dd95ccc82c013a1bba46b1df3739b9c4d01d4e8310287feac0bd778107d1bf5a706fba0ad6062506f9f8067166bb8da9c8ec705405577d8c8484741c08a53b8075cf3a00347710ba766169c9d610d0520f0bf600bdf250920c353386a8d9401f2f60a4c80a06acae36914cb7de58228095050005dd31961794363c5e78089776c82700529117366fd7c0c2542ac1a06b8af80d5b3a1f789c37cd4cb940bdb8da098081138132b24436fcedb8cdf90424b0050dd15cf0c56331edff796c023900b0251d948423f5f8620952050a6dc412810d3a5827639fb8d9853894ae88995d1a560698abfe73b9c82a3073eb7304804011b193ec8a99a86f87999c38f0e802476582683da42b201e35a3608dc11809b4339850a6be550455fe6ec0ba088094eea5e2a9c5e64097e218f77e304204843d3ef3bd46adf792d65695498202308c3324cf7c6d1af08c9eace63c0f9225fb2a41418ea513120db1ade42078080e43bd61ba59b407d5e8b7b1a703a0501bd0b75b7e629ba9357dc306081c029442de5536d1120e4cf1844f1cc0d81323c734703da874b8ed49ac7714090113f2585f5293df9514c14609fbf0340562e42c46a77aded6955e9db7188190217c6c5461ab840b846a13a416d40c015a94e821956a728637b2dc7e0ce05c09bbbb145de529dcddd277d8450302c0b6e0e2dbb3fe37db14633193d1481501a82c372be08e1680c02e6c80afc0a003b025fe753ffc8065491184d1888706d0c7cae7908b1a90606080555490260023342e7e532d3f0943014ba1f66091d0504b3ab82dc2632e766adcc324090f00a70ac4632010ef03b1e87ff8a0440ac772b39fa8bad558f6498cf3c63c8032da967786bbf23caca2125000f01902b29658230e723c7999b62560e6408011fcee7ae17676f77777650ae6b203c085838acd0c596e60ed6d38ecc408b40b67d030faa8b1b0c570a35f083d80e0230fdda48957c34b20715f3a34140686958d5b604a8eeff3996906f3bad22006909c1ce36605290e80f37a8ac70180403f757aee508d8eef921b163342cc02bd7489a8686a5517e2ed14e66f30102a03255ac76744b72e0ab3810f7c6fc12cd9ec2a73b4382b2d179893747016049de0c65f17db7f131c760d7a190431d4000d442ea4d92ef9fcc917f80c050e8312b379637c47ae4c073b564e2024082c64fd5d185f50e3fe8b6af4a70100582b66bf5c4803d0227a4e716300df1a21e46bb09a5e0412ed76f173e4c03811420f0c8a95bbe8bfd6b6cba7a44a00ea26bc0bc2252d9b2673198d8a100c0481ccccdcae08ccd0c47df349af8050097ef5392bda10713e4a5da29a6b810000693fe793f68dca701f4158722010258674bc6a76468ef175616a29b6216596d47c9069a94a49299e73e73e9803242e78d946d755f8c9789b22ab2fc01010050198a501d6f719c4fc70664200409cb97ce9a37778c431c8f7132170000445e54f618615a64b486bd7f6b05780318cea9b7ca63aefa618c008b2e88581987fe6f5c1ae9e46ecd4a47f8b4d24092aeee51858b6fbdaceb93fd612ffe0a471ed5ccdcfa0dfd405181517d0570566ff30d2f84314909f7c2070690e0068c9afff3c21fa08b27a750019a1ff808016b913952e8e5459ad8d72456ffa048a9b841a6c019dd02bf75eb84c
def recordsBlock35 : Nat := 0xa6056e3c7bf9727fdd9af8adfe3905860014705eb8abdb85062c98ee744c081a810d50cb3821f6e930e13f0b12df217c580c1a36c3a700fdff0e909aceed0bc0a40cb6543c537da9770705cab0585d0278c2f71ca89c1dac8892f2e75442e0157a2bbb228ee5c7abac39c1ebae16c0cbd9cd8a8dc2ca8696adef3f7f86540457c85f6a9e7979dc971ba1f68c85a028e2d7495ee3368f8584583607bc2c814de27ab83ab77f1b5c1d2b38be49cc6e8a7b1c0f14d5d8e071411984950b0000eaceb9e33b7713930a7873a3185700bfba18a30e642066e38fc46d89388818f8f673b70b9671e146724b0b2c0940abb6ccc63bd4b4c30e1bde1b222902b48fe046794b483bde5adfa56d56616025f91bc013a87eccd5bf8bdbd84abc01b84233d6a64331c2bfb6750625a1580a23748283ce9d99a4de4e15d03c07c0428ee8562913c050f9baa00fa3e855023c21a7f71c9b00447570a756d2c2a01543c32267d898b4ae42c15870ec0c80dc5c1303646837d22b2640ca44048205158c0a9d36aeae9dcc8495fa5436e029b91adcc5af16da21721f81d9e429810b3e780dff1a645c2fc7e32e352148089b1b65990e8c67842b81231b7e9782897d734b9b560e556aa1da2d8d6851020292c96193d330563e825eec238d28110382ff984cf0f9e43920700d9e140565c7b0f4b9d217d5f48452c51c509e0a52717c0830ebee784da597b5e784e0271cdd1ca811e197d1fdd4317740ab0113aa0ecf091927e8b2245a890a2134141163aada7fcee8f0fb65ee4213098041a4d80396088b281f7ab76d367452012bb9d86b287d29e9d176a02050c258c010508e21385d8ea1a816705608850011d4c92e02e573b9a06e62fad8502626f4a223e2c72c4ec9d5b71f28fb37e0280343b09eb5e173980e3903aa642502996e8af99e41bf168f892368c6e124044361826e4199e3ae18815a474d090045bf2912ed8aa08f62d2b76ce6b847022052e7cf0fbcbc4ad18371001cc230198d9c96aec53c3231861948d9383f009958a608e1a610b58200af6d11e04a028b32008e8fed889a74a78c057184505318bbbdbd71de1f4e99266b7258a50105c8ded4042e32133feb1c2ca5e11014bf6674751cd23f8774505f7e4c528180b0c31e35bd3bb0f937a808d578430107f63ea555ff10451d6ebbfa2542101341655eb6648a2b80c05a96aa521040aa2b6ee0a04eb9682cb510b5cd206a02d3f480dd3b4c84f6416549a93f8400513f11bd7566428bacefc888f4141f80df8b3cec10f348b738a511a1931698046d5b8d5b3d8f717642ee0d900b07c04178c278a9f303af425ca2db95d83d1539b74c7b50e0572e50fe1322dbc1e011a46679eb170ef983859f0f66e20ec2c6a84607ecc8aab7bcbd212a6ea1920299530cd87200032edcbf10149383a0952edb97baf6a9fd5823172a4a0c1c8027f70040d8b258e4cca9e40c0760e165361afd43c81d6e3cba95aed90d06e04f8b4e742bb299368b8144b195e836053b6a8d5dbcf9853186b7aad29137200ba01fe02692b62f704a06a3d46058008ece8951093ad5020735ac802b214e067795999eb19c6bd0b06a361bcf835160141136db4184f11838cee1c898bc82458f312e8707fd4dd9fe71b3ef40cc34d48344628e7cef3319097d8563068044cd98b58e368ae30df2d2f84b8833029073ac7a4d5034d17d58f59017419010b8560270b142e19870acacdf9e0c40a0c03259f0af9cfdb4b8b247f7f060041e3f3ca9268462a875946916b6
def recordsBlock36 : Nat := 0x112a04f661cdc98a3ce46f84437f38fc8940203da0c099da1efa6ed0b80bc8cc498332d8a6f473f766bdedb7504e912248090a4cb05f8da5fc64b48719eca7122042189689e92ac9e4677acbe2ca5890027b23325cf878de0c4dcf5e4deec47815431474b0e1624f012d38d3c42623808e1775e2d257510b5137ccd628f11a049cce30383c12ac5a59807bacda02b02051eec7d287d3b3b376e25ac79446009d11d77282462228fe2093723c622c703963d498e0e03e5342fa35f0011140046f0d12e760656b6604488b0968890056c460e1bad614b4218107d1870a600d93b5c4cef33e0a1b55ac780fea2200a5ec153d2b795e57a580752f3fb10e034692b1deaaf1448f0c2489dc678860204e7ede81da134f894c725f7231a40121e064ba64a903e5a2ef5ea0b8621409c40399d56fa347e70619de450110808130e110b9e2acc08eb1e79ceb78830259761af3fa183efce8cba170f89218141076ee677325d13df081fcd14a208082440039486398c5a2c81340b584240574438b031e3ae611b5428138d466d022b1eeec2e8acde84f73e4359d6c40810813df15666024095751df122222000a59b239d8b5c7df1bed50268f769c42b3b8a430f8f3cc6cec4c1c83a742d605a8395db7e4ad50904206eede8b43f81c93956b81546076a4760600a6f8704150219771701e9c380cebccdce890fc0492d39e85c46eb8179b0b7a3d3587d029a0c3320abf4311c28cc089c5e43e0201bee38fea246920589fc6ffb661ec08dffda764e368597dd38755e7d25aa045a8bb3e0831b7e5b20526a7e2387a023d835936d8b6e9751280c60374c3c8025ed31ef850867367dcea125dd61e001db0bffb78fab206f3b3a224ad30ee00081e7fe1325b09ae74af4160c203e0228cc45da1825a7fb01ac081a0283201ba792571da901ba8a01192387900940988ed0591fed5bd534787134cf30ec0709fdd867c610f47edf8ea62acd8751fbae2d53f916394837482697cf7c3a0100f85b50926d9f2fe670494adc468014cced7cb42e054cf715f3c7ae750e60800087e8432e7e1cf73de50f1e20570145d4742c72de98314df0c07f9dc390084aec86ada10e541d9352d992f14e80a2c3428a4f71c679fce653ca7cb0e205373d460250764a34e5c0380b49346493df5e9974ea9ff61251f91a9f90830151c1d0ca47b9673d4a3f7284ace1c0089d2bd699f523486866b29560c10deb400cf1abad844d4e44acaf79bea86e1049c9194a4a8e4a8dddb9d84994160813c641efda4115e030120e68f6ea1b408206b3f14ce9dd89d0edab0c5a30d80478461173a45cfe51dc74757b1a2e901b3ac3afd6aef3d8e2e9bf0c2e9c35811038a813e4e586a08ee778a50495f0343da17b67317b557bca60525542994049bdd11e52b8b663d34342144db86a0f2b81a75fa1077bc4c7c94c0b54434801938eb5cdf22666ccd8418512f61a00291cd045d17285dd39183c376960e00427fdbae28a189cc4b0abd08b0e8670d4e5e65fedafda5d87d3992eaab01101a0c94b4d73961e5601abef22e9a198097562a899264bdc133d42a077110ca5a3ca5b336b6805ec0146c1e0705864023e38657a0f1ec3c4e9cf815ab9c31869cb0bccb119f49e2ba43fe25b0421c08b3e9d089363dbabbdaebf7ef0010e043229f8425a02967e3291a7c21253d050b74db7a22ffde6f93df136eb2431015a0dd1baa27c9e00cd48f782f32184088e85f084af6dbb5b08b4d859fe06a04e653bd87f36a249e0cf5b7a812
def recordsBlock37 : Nat := 0x10904007fc451444a86e0baeec7ca4138c70d2859c39e0751f165e7ace59974c631e8000b449a7bf38bddfe0b9c24182000a740eeba0724e3815dbc29175ed18a023f5336d9fbf9c4836814e8346a8c40206aa14f34cc1e90a53ca1e77840af013213ad0c611564ab12cb638274e30c0a2b3883694f8e2fcff9dab269b51842a2ea4ccda9f01ee1a9135d42ada8c1025c87a5ce9ad714f8c7fb605000c60008e6fe1e4790fdb61e77737848de2fc0007b855d7780e12e50c07699b7117c1ec1f57a19e6e832ad64da1cb96e8bd1bbf2c24cc0246a7e65d1a6beb7218f069c0b8cfbdc2b812313e4bebad7cac00a5568a327ca59633cb54762250d17805025ba92d6a05cac7c3e9a41c758bb01409158772a46e93707a708a09c0990125a3dd272ff5d3523c48e4d8d7009404eeef16d324d9245d6beaae1df917404de5785a680cf5f06422e2ad6e28b902a104d4f95c51c58e7204356e2a412010dd9fa5130527f47aa74106e34e2e041129da7e4ad99d88b56a4bd5a70cd604a8e298394513dd7cbecfc55b468b70254fd0e32ace703d00f2ea5454dc5b011c7fc94e8fedf393aaf65ec00222d4081c27094d5668aef720776af85b168604caa91c858cb06860bc40134a721405236aec650c54e34b7d134a209fb0101122fc7b10d826cd596082f8a3562cc30a37ed4ab0377580217ce01c2fd164056ccdd60cc9c86ff8a677cf212a8b1055705576b44efc48ed4c5d3d8a98018122d1b98cf9d5f806fc420e7e5486680830707fd5b944320ae1732c94711601c31e2b54c8190543fd5f22b547401503584ee5b851822ea9aa209dc388c5780029bdce18dcc8c29b6aa12398be2b8004bc3db72f25222dd4fadfc180715ab64baece128ae06464e2aa98edc137e237afb26d835022f8dc77e831fb4c560127478f99c329caa485aea7c4c8e2ac102b5c024749f9e9e5ba3a45e1cd15404334294e863ea7e281bae536e2c2d6018761725cc91f6353c666218fb805c808a76d6bd62915abefa160c731ba2a408b620c6f31e6cef67a65f2453a3150045aa176a7e97e5f6a2bfff27fe514c017813dd4fa0f549cf1ccb918f83872013981e1f1150c496b75af95a4978c00083c1745322dea19b82b7eadadfb14e0226fb5ea834ffc6c65de71abd348a60508a8298643879354c44fcd1419c52811f04e0abbbe2560923eef048afd4f4122a48a6dd7c88ff9012c3e4b0781c80a1cce91b3be4ff2b1648cf9d7ba8a4034ad28da5ab533453db9f08d183c3211946f274fd4d15757703dda897ae28c04e1e34b3276171dfebedfc582c08a4040031a64bcc02c05ecb1199ff628a202150e5dd36be66c4ea7497dbcb6c508a0507722705fe8cd1953f6d2816a2800aba3d7425b891c1079dc0f5a13b13e08267c1b34e7fbb7879a434ef20b89e000111647db0fe1cf6c3bfaba9b544f048d0c23416ff7de64be377782eb44ec02f5137fc719a8a2aec59e5848ea3aa047525dc37e7c0c53402a85a69e589d02bb4a52e2d430c98bae8342c56644e01038486e326c137ffba56845da640f00929eba8f1decfd73998eb185d68f78045b6f99bc56f631849ae3c803d606f015961eb50d0756d32be144dde468af8286263264c46edf3a9fdcfff66ae26c0827653c737a8ee3930bea7b3ddd134057a6fd0a4e01b14f1db145fbc7f89905baa5daf1464c9191dbd87d9ad144c01174b0590983a3ea329099653a0225c04e0e374eba0223acaadb7eacb0112c04b2921d198a8c6524823b17e778
def recordsBlock38 : Nat := 0x11fa1d2dcf2bdfdbfd7a3002e7ea186a8fc028bdf9027ad7422d5dd30e62bfdc7d869c9acb3dfb22e476e247509fd0c20008a58db870b571a1355d481ddf2400e051a9abb054d7cf25cf1215e69bf8fa050081629efc03a5727170d21bb4c7c810296e25557a20ae335df2bc90a23e1742c50de52b6eb9cb5d304d47cdd1ee04951714044e6eb37a47e519c6058f602101007c06ba0ea46e7aaa92610c7a80ca4047b6a34432bffced8019e223d001d68b18f20827f0ba7abb27ab2b1e6375452ac09f7611e1171e695b3f36b95caf53b84e9019bfc2a15f9a090210100b5c4327f6fad5ae5545c56664a23c80857c6d61032e4f227f4a92a0ade1b0042a72972fe2fdd70d8522ac274f852023abd610c99b587a42f898e1cefc78811dc0c8b131bf94fdf009b3d2b3a3c0911ca27f3ba4fa485e9fa416cbb206a055432079cc2a18cd3e91f12b81b8ef02288f918aba76c9ad5bfca204660e7015f1d1d060eba2114072cf50f8ba3b809b42ec96d56356b3469df2faac61ca0326d2a6fef1dd9d5519657c196b8ed1d1cfe5f74c47b9be6657c8eb331c76010a4eade3bac7bb7eeaf683c8370a2831f3ebe1a795a7bc12ee639861291d60421ca4b24dcdf76e23ecb3d073a3c702586639f0ae2b6dda42559810be8ec869f843a1799a7faf611bc55ebb9e3a80819d4a83bb395a4ab6077f2ff6d1d2049a61b3f62afcebee921c9fcf0d8e80269adf2d232e0cf725ff074200747381243cfb40cf251d2c2db464cf60e3980a214c5058a83931f34f0512ee751ca026d39eca15e6e43ebc5a2294be857c021e7ce590267db6da021fdab8f0c72005997867e11cd1c679f8acd39c7e38c00230e406e739b21cad8e9b66a671c4003e71e332eee874d7d9fd69f6ea8e10289802e0517030cc1552732f72fc70010119497684291983aee53b5fe1637c0802cdbd0e135d44d0e806a68dc51bc0454403f8dfdf407c51dc1bff6468dd021ccddeaf1418db99a91caf055046e02ddf3290b1d0dd63444efe82171a36c08abaddff14968c865a822fbfb691b4045847f26a55aa30c735034876c56a702a89c6b679d381c6b421989bd72453812744c2d3a7e56f16230ed9fc91c3c014513f8d6f594f36b773965179a71b2050e534893f86799d1f32ad298ae8d823466d3f65ae7cc4ebfcc904e6b646b812f582ad666c953efe0d00cbaaaa3580cd70491d146d0d202dd2ed31a8d1aa053ed7c63151860c33ff8d2a388003f026c68aa93568d42ace3d335a81fc6a0282087a475e1aaf210cc965d1c2005408fb85b41a8572234c29c034915f1a604b516fcf7b0ac916a54f53d106c1cc013c7610070ab354bcb2a6cddf4446901441b91d7339986f229ed3ef291e34408f728f65df64e655ac76ff9f2571a0048902179eb0c28874f00e93008086a00bc514adfc863081d7e58a6a792467803c56e0aec706c9737af5159c0223386dd663b282f11f8ae82dcec4e14719a9f07d561e09fdbdc160db47137ee68b024fd63f21b163c120c0e8aff3c69e081bb2a180dc713616581353d5de0a3300a4f068ad17fa089062d479eac0ac42042a94a6412bc99beab4e9adcb2f1d4020cce221a7853b57295acdd8a954658280e6d2716f8a7ea61f3a044c75c0940a2649b3950f8a5dc98f9e547ccad4e28c831ed904fd1e5fcf8e23d16db519022b141c16804235a2045bd99b374650353c62b2cb5c385fbc774ead92e63240eb4cc3f5b67008889effd99f3db1900419dac572c46df87b1c8e3dbfac
def recordsBlock39 : Nat := 0xc1a0b0c9777757e8247a252a2dcbc2509c027303d8ef3fa384c4c89757f230a6828809e4a64eb6f701f441120996664ac0877ec4e79f3a6ffde79417a8bde06a3c48928a7beebeb79b9f6d9d3e7162902b0528c4c55bab917691314ac814950104655f8dc2d8f68459f29a6b7bc730081423c0d07e335d45b7f74fa4c5252294e3ff84368dc79acd55a0a8036928021a86f5f64594138cda04d99fc749380d4128b3b5c835ad09b39d8769c1b3800314a4ef26eb39002a298fe3a4a91800f907df39e5c5d45a4ee916ddab926009cba7cde5fd0d9f88c4584645d4928110d3ea329d0aec6257b9594810e3ac051779e5309a2f539dd06c150a7ac12041d78502d06fbd7fdbd4842293d24101b1ecf13276c36bf894bb427afeb4580dc5278274bc336b861fcc9d25fa49008c1a911ffe6f31f7272b3125bed24604f9fcf15691f21f18ce3550c14f922022cdb02cd846090471efedaf77e4908136ec0cefe2a5b2336082e90775a48008c02b9ff5333f75808ca477d7b723e035a1b7d356d7f4c67a920bd1cfe81f118ce1b569eb7816bf30480a0299c8f02216ae8d8ea5fbb148a29b5239aa4740408cdedcbe9cf93d5da01c3ef3d23802d1a2e8cc5e78ed53ac768273da0a71aa822b2bc570f12836287f4f19548d8101200c507461f1ec89686a164cc8500629969244c3d5356ec11ada595d234043eb8ed99e3d0244757131b2e1a9190212f6ac92a4a85ea2e1eaa74bd913080b95300eb0820e3d2ea3ed745dfe460160951338477bf1e8236e83e00fc02a02b6a2c13bff90531a5b40fd83fa9170d7ecd0ad4d027e91fa50093b36928f0981226dbc8cbbea544b1d86a615a458008f7c295471866fc815ecf893f722a004c004cfffd2cc304af5a9df86a68002a9f7df3ffc7ae1f818a7fd260f48a01076e5c4bc0e455e691b9fe0f225c081417279018cc87eb6bf34716d4e72260365893525874352398b00a9e5059121e2e16feb059bee3fa162e673037c8880c738467a8dc7c672fc52e113de920409adf19904f215e4afc1b6c84f471320a5682966baf49f3a42a6daaf95191002056aa9e6ae2f8b17e9ee8909a2c87813e4149e1be06f688bddbd85a70643808011f984edc94bc6d8cec120bb521a04fda1f63f471bd08892ebe01a4390c01341344326516ec1b17d513540a4858103420fd590f25f5823db31bc44058808f9594f110837b82aca008a138f2140421eca81306c1482aff853be7ce9090544506d33623d05b6c7f49f6b5001102ca0392521ab4eb1b17c8d8c54024200ac6473276b0a52d3a12467bb5628a42b2bf5ad1addeb18213306b522dd90701b42f7a4ce778ab5f66300af0761d000a13875ea015dcb91df4d0cab2d24180916b119e500a3633451d41c321cc52287428edec3d598acd0cb2246cf2905009100537858b09b2155f4ef0ae2c8200492a6d5f54d5e3a44a399b85f1a40c02b19e3b894857f38ed6948028fe04a0249d757a62bd22dd68ad2bfbf77902020187e9bc70aff29cc16bfbcb9f8c7814c0f06860dd5e47f0c7c7a28174da8087165665b31823d357a1878903120202b583ef4f35a2a967c98efc0db126a04006ed09d254aa02b02afbbfbc7b8106902f2dd3eefcd31409b0f2e615530008b34f2ebd1f2affaddbe8a0628256002aca4079c5dd27b7dcf3397b9b1900011f03c87894bb06cb1a6c50808192b810e5b9ca2d4976fd44a19e9478c63fc05e57aaf2a6a68d36803f9414e211fc04548391fcd16f465e1832792201
def recordsBlock40 : Nat := 0x12a0041b0cc328c9544a65e70fdba23401902b76ab825bcce268172ba7862a600c010ebd64021a6e1bc0bf9a3d6182d120068de7b786d106211c9a50beddc802c0972527488339a37042cbbe632541cc0216639a3376cf88f5c022e3cd5f80a0152cdb6d26a6321965dde307a33e53c0a53c407c8c951a5585a69f1f50129c0239d38a17a8527b64cae40fbd9d94d051b0fd2f6d960d8fe0066fd369d0080139fdeffc34c92a906544471808253025ec88ca7d09db9cafc2067fd2c529636c5ca70b231f36c3f1e48e2ced194a60002ad8f133f0cf710fc00a21ca191af8404b6a31f1f7a7353363ae74a25180680cf464b797d985d5f448d210440e3e399101fb1aa7e278827947b6de00b01c2985fe1151367c13f096e1d1e806011825d637e15125a02f00f19a60c028095974a5a65258114d72d240255f2920419c087ac91230b55323ab6e2a0006020ac6e64c1a933acf0b173bdc880020089113f9ca212461fa872f7dd758030046b57af4791e050b9577a40fbbf290042ff4aec8afb16fa6d454fe9d60947020e76411544a0b42f2a17d105294a3012273e2ce196be6c10420377b9d802005d604f905e73797ce5ddaf047c840e4c651d8a5d1429d6964f84eedf3c31e050ab77029947e5d845b0553a565002815179b703d28eea9aab58798485001016be7cf25a6086eda98f5e460fa400404cb6ac095261bb602533e7229590620213eb541af3c28e7ad5ef6a8b6a00081247e1bf0cb997fbd40f8fb26e9c00c0a225e4abc80b84d2d3db199eb38004029fd82bfd8f9f99fbff60f2b8a98b0022eda3a51c2bad468cba982ba02ca28c08b006fd95e1c43aff862a49ba2510016b4913de38ec5aaf85f5f83a08438bc00000000000000000000000000943020c79e0a0dfd80104aabe0352cb81a8a2a29db9c1cac83446097171eb52508166c808e3122e52a916a9bdc8b2f28206c1c2c75021a006fd3df109a0e566d02a0c9e92068f6d07a4c7514202bca0011e76a51148e841efda7a183283a4fc043e0006215200b69adfc1c9f9a127c044a20495782cb86b7735855547d3100179fd410630fb50313d674bab5e393015fd1af24984dd0039d145d58f064f4130461bff87fead84e65a63681c9278045eb955bf07ae7a1efe699ec230347040aeeb566c6694b3ed37aadad0c49d8090ce6cb650f7bc3e6c8541770ae4e850eb5beb913dc2bc57206447df84e06074a91df5dc71bff0cba3250b6a29390d14d61746ac75a3d26400db84c349c00cb27560dcc07b45c4e4486ee250a300dffceb8f0a1334257948a3e298f26e057da276908a392a026018202fb7156054dd37554c98e6438d92fc00d0549b015379eefcfedc61d1f4a223ee09c17c05c0a8242d35ed70758632a8a74526a04c4be97220917f708967440dcd31ab00333f7c21170f67c647d28463eec9a0790c553fdf1263c56f6dd27d53b24cc728ee1c586f5189b98cde5a9818b2640408af22c81483a292aa9492818210002064451d6b765634c9d8d174f2aaf3816076a5bb14c368753b4650033064c4549f415130667ab107845204f6b11d604c400cb53084ef5a149b6e1f7489300210c7b1aad2a10f486303fec16001981cf965759cd7cf55242fdaaa4279a4806a5dfabd00147b92b9fcfa7c8d725e02267654344bba978b24de4809b4007051ce320164aaf2a89d85422b87449700c2bb0e34e954511590e9154fbae4b409a856998a7ac26ac7606f2d9d27258037e0905db794abe1af9553d8323
def recordsBlock41 : Nat := 0x9a055167ce22c84120d9b4188e3c56025029ef28743c150f60587ab5e79f602602133df0067aa6ba4c1576900f02e57c083f44372a1a1856a602c90b3c360940407996677f20f4a4f067c36151b04902a1c0251b73e9bdf935deb66efc024008a04dde300dd0e0db548adb70a811c78051913a7c2f8cb44a18700197c08c567363a7876e94de6d13393e016395e048343562f5c18287995d2d5d94a4ae8103437908f0e59ac73aef1c3832010c00dc0bab7151560a2e630632564b2b80174437a5fed97640cceebeba3cb5d6009a146a4cd42f0606b262a4d3fdcad811d53c04c6ea06ef5dc2fe5920840fc04fb6c4f5f0f3cf3bacc83e987123400432485c77b10d400e2f6072039c95a027b69012fe051de2703052ef8de81e012a837587affa485a039f2cbc9f6564090e304b63120f269b3bd674ff6607404c5ab6f66c386acd4cbeddce11d03502a67b4eae0823d2fe46d2676e7301c82a8ba371badcf62b23fdf8da939c0e008090f163533fe0ee2d0dbba98a006e0492eea24e87e9d886276fc984d4036025ced1fb187ee6dbf5671708e5001a813e95659894880d015bce9d17d148640855190378baaa9cf704ccf3dc2c50e04746812644e12c118954adfe6fb0320265bd969cac067c258511ceb67f8188125406899c59e1aee0d8b31b8cd9b7c06970abd62da663cc49979bccd7405e04a0f37e977a6a7767e1e95ad64302e014ba67fa3ea76490a61c5b619af4ac0a828f2cffa55cac2d4bef932c6440b00e686ce8833ec93572196e2a113b2ae1cabbd1dacdf185cf0c48a89e69002a034e2c757f7491c5e7b3145857c80148c0170c5ced32c21d7507558bf2c255800652a01e9f9b4aeb41d8a09e4072aac22fcfaea2a4508d2b3caadb73fe95002166228858f19516e716a10b1ca00d813c682c467068375c1342904f9200640c6578eccd20dd574881eeac1ff642804cbe6b2446f12ea93c00c2666c3954023a8fc33fd567cb52342cb759d380e011f3325ea8b77c514d0cb443cc4112009d3ca6c8617d40c2441453f9eb0030043b5158fe773041783a5d72ad87016017b336e262da1c26c41d0e8808b0118f003c0bed3f0b11f86215250ae1d4f408102cd24d8a9ffd0d6767f0e98f0402212743671460f717aa4223471690260256c844e0ebd38515db9376f8f40ec8108478e5a7b14efa8dc12b28de5009415a5667879afdf01c6032b5d9bbf2a205531f98473068c4e036536dc37a0210255f3f6856a57465845ec41570aca992283b14bdd2b5b9a674e647f562804409d4c6664bc631a651f7cdfb5aab29c02f41ae2ac2f856f0a2c91e4471a01002ab607733718dae4ade4679bc2600a013ca5d047a9fa1e98daad7ea65c805408248a1f1c6501e7a506fc4fed0929e04a63c60bad87ff6af6d628493c000e00879da43612b4578cd241ad2ed080787a18a045f1b18d59e92208d5c6ea52980089e60f247388ba2ad5bcc30ae032048d349109baec1ff9ab84115084026020282f8a1a2844317cd76998191812812cce978a02330bea2a9ef916e940900c6fb475b8007f6712a8e187e2f92a4166bbedb75fc99828f1cf71b903a0f3020d6697c63e767a288b63a4a1ea81081342a6687321611005c8b26528d254409c2f536965a4a8e353bff83766c03e045b623ff799a5429606e7dd92f401e02a9bc37770b5d5a19f43e6831fc10a009176d9d6d7a09048899d334ebbc0700a3d84a8cf123d0e3f32e00dde2e036084f6d06978aa42ee4728c12fb20
def recordsBlock42 : Nat := 0xe8c8fd4c88a47ef5872dee9867ac8497b02987264a14ef3d9f726db27e26083f073da28ef117f116fdf41d968bab01bc066f62ed2392b9a42fcc2bfcc3b40da0886a23099c6f9cefdb5a048a31005f029acb85a5a7c76fc0edaa8b9e50cbd014393c8cba78e91b508b036a8dc01780810723d68db68c094b9e2bb7b9a0c40a6b4832e34b77a91aa4569d6b56968030ca08375f5d147be64938f0eba4b380c52e8db291c407da06dc5eed30a5903ceccdb0aefd7c4f83ffadc2ea5d2f20000661661b648106d9925f7f9bb9781c2c1fccc70274643cbb4a2d46b610c810aa31ee48be02c8ba4154fc9a840d4049d6b69311461a3879a5fd43c6206604cee896f002b6f08d34edf850db9770240835e033ee9cd75a06848cc2d4bb02c78f133fdd2fff437d9e1fa9e000d80c88122a662af538dfd805dec14829e0476abf42c9f11412cfdbf209588032028386f548b8c520ed726b98ace636f809718fb149ada71c05764e79847a5d4905438ee19520b5f5be188f44d712b4048d761f462fa45251b53d2f047103b0210adf35ffb573a3653504b53100e002899ad9f6edc65d16adabac418a41000c604bc1fb66b01ada9d321ff42207c0415387f3619af16c05e9b71331c035029d00595ff5525210023ce0d73201d0130e85e2aeadf1eabaada9f1b6a40e40af77f71c00ef9509672b9ca0ec72e8240cd2794c49255ee1b23112b8a5973052ed2f819a945df6e5ad3a05c6f81501a4758f6b88099c28521f23f42ec6c00a0c7b998500dbbeb3afa2dfd45a05e0462b1767db8f95b86279d6a16a5972151a325c7a4bcb97f93daa148fc94b88017c0560821832656561635b47440a4000b85736c5a82ca254e7076dacb2aac63850cdf92e1a88bcb0d9c65c3e074626ba1ce7d423efb1df73adbd61483500ad309b4a97de96c12982d1737ec1cc0abb9324e91b569b47fcb8b080ed2e008218fdacd63ed78fd46775643a807101a410ff9e505b1a69637ee9457ccb78101680a3e1c78ba73cf03b2b07265b809536adb5398800b8384224fa4df2da04161ec75253e55ead37985c1f9f96c0436a557179c120df23bae55b7ce8360684072d5fa10fc8ddb3b9224bc541ac06e398baf5c5c08f8992c21a310d2d60425dcf9bafc8e696c9eb49ec3d406902333a676d6616e1253f9a4b51784b50280ce74af44debeaf3c93009dad019c065ea558f83062a5d4a1ac8e2b0c0cc2a0f1a721edf9a5d05c44288e446969021a93362d910013fd36dcc8f13a83201571e7130f41329e584e404b1bca5a00444cf2744bd885b5fadf3720c260c40480fdde61baafae0aff28c64d029670115b155e18129bde30bcc123f0f030014284ee8d61baac6d7d99bafe1fe5980873c1f09a07c664113cc7355b620bc043e137412cc97bef8b1a741ff4a9650002d763a20b39eb74c6144be8c1cb20030ffc28d968e6dc759cd33895bc16c0104a6d67a2333742c497d04b3612c605589b4f86e75d30ee1ae08aeef20590268e1706acb0d60342e7513e9cd82c0d1d8c2e64de1cbf786d90bbcfc4258878742627cec7e853db83ebfa07420ac04b7d468d3622a1b1c80e253706a0550200a2beeee6f1e3742ac6460b9902a00d85ddc8b25c9d8bcb13d8efdac814c06057f509cd99ea644b3f0f282492c204189e313ea9b7d79cab29952d3905102ba8f569c2e16f669272273f065cb00103e1a9744d388ca24673c0f313c13c0951e55b9ef62a7072842191711209c057c0f19d40658bf807c97c0d632
def recordsBlock43 : Nat := 0x132a04125b9898f1f99ded62be669c02162053ad88581eb71e88707138c498f98280d83e6b30a46700b800394048698018082bc450f5695f878a1f08958151328056c25965c1ac7baecb9b7d7a0ee9933f7889506d17a84af54bf7e56c4a4c90107d8a5930cd88966578d84e565a644043a9a8f3ef259ec0d95bc18d730128054dddbdcfb18f28fdaed8f1688d990020480f87ed8af8b95f121702db404902aa98ec3ed20979fcc727e9e7f2663c600c050ab0a810e7cba33e0be1561200000bf8a2709b736535f00c711bb98e0f74c6dc28e2b38a50a3b8dc2825047008d7760f4f14602067883029fbd02343472f8f91304139b0c5d82495c58118028ff0bfc7164ba7fbaa73ec713108b02b94563c9d063d0b765cc00c19084501494515ddd411f6e508040db113a6340a6cb26acd99e66cb568cbcf86dc1100250f149c61d12b28224776cf39502501b6b28f444e081282fe74a8d508cc60117029f0a4431826db1a807aa9ec2140a9c77f11b65a14377dc0a67b93b31609203661571b46c57b62da88eaf308302b293d8792d9d5be08fc24568690ba014754db44322379f9cb36263c4c4204147548bd868b89416be3dda220361000313b26d56b13c81881a44b24959004023034d9ca3b188344a0fc628dc183f818f9d4e2f334df7250dbc7d34458a2838ab188f5bbb025f4d048fce1f980fa045d13e430520430ad3cd127c1df98a022c9c4cd431d9e93cdddbca1bc490f82957f56f1959f23ffc66e5aebb8a6240aed0877777bded178090425dd4131021385ca17dbf03b98ddfbdfc6aa3078010cf8751f4d00406d0f16a0c9534c380100f83883c3958b1a6224a9a4581d862fc69b141993d747b98eee6b9d330c1e13fb8c6d310b933baf3beab717498021d4471acd374fca41ef50178138270121ff171ac2dc6634115bff35e240940a8e0ac6dd330131565840a6f5de0a00845e7fbf8f45b7006848bf86eba985468740bb5e7f6cba07be1b35a6cd8278147f45962216fdf604063c9b7c9257c083f4493147ba57f8b8aca14709285a0a204d42eab7b43344a519c55e4a04a020000a42878e4edbb6d4bcbb98d4c22d20646fc9dbacb4daa44edf05e2015c0aee1eaaaf2a8522fe0f21fee6cb3062c85b54a2545f5f4c8c0d24a7626059028e54d45612c3389246c17192664b181476ecbbcb3215b781916f3b71a01601447f05ef002c1e7234f076891560a6070da0bfcfd209c7e45717ddbc7b9820203552052c2f143426322ed43504b0810627936ddb70ee5662c58af75f011406fec5a2aaccbacf3a47806eba0408cbb14c758f384aec7f56cf698a621044021d7a96318dcda5be904094df32024008d74a9badd9844fecfc1ae18ef81240ccfc4ef7e3af1b7df2365886b2608e02028c643f59da4973509fb7aebc95c096fa355a06ca6bb3146253df272cc08e098e2786ccd1f3ddaf6daa680ee60000c965a0207abf3af25401f98f060d0040339dd8ae87dd51c28509c36ae63d0214bfcd6938bb2d95089a14ad4903380a81956688fd62474244efc264c41ac15cf9ef2b9159cdf9a7e944cb98d2fe086c6f747a55ab7d6dd4af34886e96b02c232ccbaeabaec95cdf1643749cb4810d499b0a1d63e5633bbda97814a5f83406c9dcbd66d9b63a6eb7403f340c8047f510b32d46ad42b361817176f97d02111ff23ae8b880a8d498acfc0dcbe08a526c4efea3e53be38ae2cb4a081c008d7fd9e492e6e416e8164736a9e0d404cd8f1b6327e2e354f1096117bc
def recordsBlock44 : Nat := 0x17a2a0203344f4620349d055ceca0509a7021f5ad30042a179fac700bdd46acd30a86c9e40e1ce2f3632d89128739269454bcfd87b706a09fc5a6aef5898934802a235855ebdd3bcdab5616b538d0c401495ce0dd1130ec51333a3d5ce5cd18114dadb75d0e6aac4c80ac0b8ccda7005468f1ecb561dc4fa7099b96bc81bc066c32152338e3b439af4c8ad0e59a26708e39e3d29e7c8b3146fc85a2386e0158185e57c8395478e315bd5589c36c00c183ed51f901265809bdb26b87342009a06d2fcc27f0205f533596a0e0d9662610a0c6568976e676f54577130a78098d8dbb14a46d1f6daa98c8037836008426efb48691abc49eb2eb82c2e1ae0b2f89be0547e7dae8d78d4dc2560d6022c7fe6f5e9b568adac8431ad6184e0f271d6b70c96a6e4fdf46606a4143540a4e04abe69b431353c27be17e021a8071940967e65d9b4de0ddf40016b0d3023d5dcde5a78f7e29a25910d0b90690a54b944529c85479d56c22a866003440a1c973faa05fe81cdb1e5508c081a00466e302bef2b46c8628b006a70412502aeadb4f1e6c807641a7da1aba80ec82898c064de7b8e799872cbe6ca4833808cf1922f103403e142fc02f162d3400809299bf46e8d3ad4be9bc3e984578014a92c7a77a61344bcac288bdd68658691b3e8e87af4bb9576e8fdf527432835f26f1f9487a18ebf37f6797c2733e04420bef109ac04d4bd896a5df9b0c801a666f25b8ed44b167817826d7a063811dec3a5fa30146c9c46c0bfd43e678096d8540886b651881a5c0347b9218a0557caa886a216ea0eefc2ac5e894021a2b3e6a86917450c1b09250425f4ce804e0d9cd439cf696fb4db9fb36dc54070fe378672dbed4f04782b632872182004c2d2381ec9e570992ed2e44d70c001a8b6589fb7f5ee801001eaf9d44ce029f225818d294fd90a9ad19ed6842f87e824731cdd56d64d4130114821a04a02ef7e3452b413d4edaff8d0ed2b0bd02b40d049d196c63c58803c84c4105e32c1b7c3d0b881bda28da012a4a582ec0910333894ebdf2edb609901814e06a05388613df5737297079b2d4bef899b05005ae700f5b578fd042682b51385c8289299a5558967be45db0081cc082e0094c3f8ed0d7ba260a820880290e16e05656a109d6920b4a521552038cb92502114c059ab30164d1213eb709f44cd00c1b340946566c45e7503b0817ec2d035507cad57fd444ffe4e655eade2960049c76e084cd93e9759b59d8f2330b2028f9d1e20505e47edafcabdf48d8588281d82ae706ed7d10d6d32a410ac2c004d773f004bbd0777d520a082f7a15e03588de1fa8d56fe6d0c8bd2ebf60ae145003912927887ed066ffbf9d224cc809e7ea9245f33ced4aa3d5799e0c2b030acfc8ba45972fe5e400e11ba420be0423c4681b5cf7c68a0ff6626a5f0ab0f81dc373f18ad771b6d40895310855001f1b044d869009a21230f0a2b82660000b3a42f7e6349d88f0aafe2bb41500575c103a2437f39b283d7a91fa00a7027dc7810ea2173cda4cc1c2f56dccb8117105f2fb18df6d75093478f7bc2940aa38a04cf95bdda3c47ca43cf84a9a0459844353491759e3704b5e48010a302b71f84f296b8e08824cbac6fd105101520e274a613ca58389f80eabb1428452b1d60fad59bbe8886a077face8140050641d49fd31ccfa9f30c61aaa337e02065a0876812dbab2adc19fd42a4cb01190e5107ee6394aec2f52cf3fc0274051959c20a4013433e3335e637d01380763531dd923de34c0f18a11b094
def recordsBlock45 : Nat := 0x25e1a14126a8f4a14d06d387e1588af12e02ac7afcc27e22a1aa662787c9ec096815e70725fbc20249b09a2d50ca884b008205f44ca7b2bb9364f920b1bba2561c0c6ac01e910ac983e0f166897712a0248bbadf6548880d640628bea86ce38293a1ca869fe3d0fc4463b5e29584a00cb3be4102aad51c70c16635525a24e04b33ed953de13743808238245969c6160713e5c3294f7d0eff4d0c1b370928a1c0cbc973e640cb201240cf876e7146e126ff7012dcd07f9c3f43743af388014bf96ae5e5ef47d86987aec71d1220f0073c2a16a702beef10f23502cce18a977301b544916a05a3da6acc9da7080645961ec76e78ce195651dd530a23e04cfb3aec23204ec5bf4397ce67f08202b92d2e54109fa866553eaba99a4e0814a8cf55cd6c0aff72a9deae25b670011083a614affb079ff388d8bdd54596041388ad72a2ba972b7c69a3b25711b012317802ec82c0aba50ba2960bd88d0130857661437c4d4208353ae3ff44640a3bce9ddacdf470d3baff52240b37eb116d0951475725aa079cf3f4ce3004021a336e5cc8eae6f66446d4443208b8089354e572f9a6b527a7b8e9b23e6f808d441ab654e5572d8208b7a145337a024d03ef651908409140add5811911502830dfd0471e37f9c907b3a7c46835008c94919566c2cf02b76bf7948ea6f00c748c2075870307734bde89541a2260571646e6be55daf94077a6fde6d9bb020d30ff41c1309d823566eb2048892811cb9aa7931b8142203b41bb81b26e8093c74a3c55745af773d45ec82646540501a98e5d0622d519a8d32ef16e9b90228f54f70d4b2021febfe2de62f4dc00019fb8dfa90075b3b01adaf595a6dc023b8367f022440038fd62c75df136c368323865a649e1c71fae487686710b02788bd3fae84b19253bce53e7b708501308a91971f02e74a3eaeba0eda8424147fda67cbab77d94b8701f91cdd36a046f1b6988ae68349fa9dcca6b4e9b4023d2c7c08e2e61428c07758fc28883014d9cdfa5562352835ad6e885c9a6cc34a70ab5d4d3f3b8b1400de2d80a1ce0378cd38775b48f72ad0662196879b201486cb542faccb0e0fd6a1c7c1d08180a5a5f2ddf02fa0bcfa7aa9d72326c4a6e440e5e987cae80721af00d8ed3607e26345e63d0ae3e5a3e1fe1b2ca9af1f4de0280ca33b6f54c77b0a8f3d87f80b6d9d7c6854688cf9aa6eb713ba3e00a57c1bd3ea0db4d8a20d34957ba1fa05448a92e63a605f40b73ecdcd360fc01867ebf28f71968b3b4654aa3a287d8faee3a4ccada08f0580866aeb8883e851977a81e9375c1c30024e4e6a641f2040b9868058cf4d01dbe3799a7cd9ae022dfcc74e25db49f455d21d273387b8101146aa9cd0e7a0191dbdcf2f0e6b40a0d262257d45b8baabb4fe4298135804e7ad09e7184bf4b65204656b6e9ab00090d948e47b4aadc2e011a64800e1801e8eb77f3851103fcecdcd284366a800f48315d39d2081b1f75885c6bd35202ca99b6cf16c657ea4e26efcaf90f00504e94f6885a58742c494fa63c54d42343c0afdec7bcfeaf01402ec68e03b808b23c11e1c5e450d600d48455881da024b58c2ec643ecd02e6a3f43b701fd017529aad81f76f852e74ee96b2907580cbf5b328bb2cdd17f86437a790c3a811f18bdc122e5237bd58997a04521d2041f99d15bb683f5d93dab5ee8b80e8021f743f346d1dc1e7306b942c72873868193fda94b3d954f55684fd8d3039808406bfd65dc20cd9eed6ad135221ca069f2f747a6c9c5c07c61cd65b54
def recordsBlock46 : Nat := 0x1800360f3ff458f6616a4e74cb3d3320be110511a08a264684aaaaa5fa35ed01a815972ebcdbf1d4f03bc4a73ca3ce7680818e6e8a54fdcf4248d0dcf298a17404009793154b15974a7fb2fab1c29d91504d365f7febb33efb878fd555b4cc811d94f9addab73ea2017475b996417c0a02ebe8b880ff617c191367906615e35153b9b4c9d9ee3b31b1db93d700b00393be6df6e21a79ba9ab16217ac057010372aaf8528ac2c8cf934aa13627603c1e5ddf80a133ff6d9a65999f4a156011a037fce6ebeba9d1b70f1c7509d70031a19af6a2368fddb38b481b69040829c8f187af0aac32dc56ed93f00020808652e3b190fae4d868a8f7c3c8c10004ee297219b1b372ec9301c92ee098b0495f45023d03a5eee49669bf3d60428104d7b946e5e1990871cd3fc8d7a75808ae2e0d22debaaea535cbfeb7720fe05679f9bb1605e73947ef97b681b004023036bd59274abcc4d07cfb6934145024812c3ee7ee9cc1926734c6bd10228083de25e312d5d0ba14dc96279621160486ba035aacbe7e29bc2d3c36d998d031f70cdfa47c9d13dc63c455bcf84680829e816c785ddee62b7119f45d4e4014ebc2231cf0394f5b23569baf001180527c62431e564097213380d6f8e02501a0df56ccb4f0d7f7072f4c238184401a54c87156c873af669066c5bb5663008b833d65baf11d2c65a1f8b22fc0f2bad9105f943595fec5c23bbd8bca989023c578fc670e05d4c2f104e382b03c0d1eee4c654fc4e359f9b0cb7251a6280c42a2f56d9e6ab32f418bd2423e0fa04e21067f5b154f0bc1a105d0b9907b02375f7ebbebd2c640d002d0fa66cea801148d17bec99a7054cc62f55e9261c024c8a773d27d9379621ae96e08730c1e0a1508de1adb0f90828dc9cf5e0350250673d2088dccb84eebbd5abba4ea010b7ed126440b0280d56f03ae48674c0adf23b784d22a5b583be83cee2e2a004274b926448f9ea05710dfb2cd803102038c7303207afeb22f5c7b1ded8e701577535c9ebb150562ba9d9607f45380801253ae27559080000e79dfd5c29a040c742f235025c827e332d8499e14c02aecee7c513d04b2d6d6782256b0a5921e0f815994e3e50a6ab4993e35052850d268ef8a9f49b91b2caaef6a9a292043b309f253f4217310db8a1e87014801a93f813a3aa27104628a747dca8a3810a99b8d2fb316903f0c48e8bf8851804bc55dd1cdd0bf893e487bad10428a0404d8c8329d44fb23245cbca1631440260db4c9a0f17f5261d1407d5218a1810e49cf357c8751aa6e9455f686674814ae7835ada33f8114c4ec8ebd233a21cdd89d63129e4263872440f12ba9d005495b2b412fcff99e917142c7144e7829a386ac6cf7d80821cc6e5ecd3c00c0adf45429968b6c01ec327ef8f5d39c040687ad0ce6023cb5eb4b850cba9cd099beac14244a6ef3c877503f3dc4e60e087f74f8b71a092b3e889d6a1884ec02e3578cc46b840a0421326ae81003204b1c71211bc83fa918d40f898259cb0232763ed60bd92ee26be77936fd181870503a9da8725e7dac783bd536e04e40843545d4e05163b0c7139afcf722700255c0b7f4aa198afec7aedaf5ea9230c6674e80d96e2cb8c939647b2dc89b014c7875bb3712ce970d2d0eaf1044d40582a3d2fede52137ce1969495ad3940401c95a7fb4aa44943d78ad627213302115b8c3983bed0d307daedac2389907591d99d21f5a7c049f11ef9a54e7240400ab71e81658af1931ca1ad6973900488e2a2797bf218ca3e2a3c1378
def recordsBlock47 : Nat := 0x6a054468af735252b778d79c150ece9d302847933cb36f75c90df99cb67698a681031d0bc8c9c3cb0c1857ff97dd4538082748184b883a54d12d731f647a2980b06bcac08f6cfb6c5fdef029156062050e15e9588bbca4a89b8d736457ce782a0711200d3a935c08023f92a5dc4f80ab851c3ccf9bdc52a3ed2ca994628208c463fed39487aa1071d0b7d36514202bdeceb6401c0912d4cfcc584330a0010db0133e1c958d771e308d7b1027300083cb752ddde67af0d402a76e6b3c6003166fabbcd1055762856f06c2913b097c193314748c919579329804d587f813268a741b38a89dda93f523536045c085ccf0ba9f94ed94280cb6f5c484022c597daa8cf272788149ff903a5d118023f9275a1406fba4c9ec39ac92588c812cee8e717338baaeaa64e839200010068061470d19a6fa3f969a42bf280d402ecd8f163cf5bb1f057846f194011502830b73a9afd6ed0dc737e9a1f34de012a4f88c6e48dfe7e7c632689ae04781019b810603113db2cff0ff7ab8810405437fe7915449899d33eb39a9aa11d04149596714ffa4e00645d9bb227090012737eb4c890d2c810607d57b1384840a15d62f72adb56fe7cf60bf85ac23e027a3bdd4f67d6a06dc48ec014cf11b012600793f49c18f6b1dd2e7ede208e01234853f16b4fafae054f24e22fe7880a2cc432ad3100bf05586d6c84326540431d81714b6593d658370f7acb411101b14fbe5a6461f86043396647e4cdc81319d128bd4ee80ae3de2f82f7566ec0834c410ef454cab6fd059b3471f3c204689219ea489504a19f3e41a075125028f89d2024b2f2ae5676ab1e120cf00050eb4525c6c53fc4fc28aebf7e44380117816b19936a91d04b5464d8633be005a7cd2df2f2f4a060e25b4ed2309b016245cafe7b41fbf63b8f3d5618821810f7bb85bb6ed8aaf502b38bebc826808104d3911eda88bb27adc1ee11a13c054b0382498a3b4e7bd34e344edd37e020fe5c163eceab41ec43e61e9bab68010465d760cd715fb9294847f8420c78142ba5732bab84eaec23dc807e5c60a04f8d8f255956782bbb2cae85dd199402b611f2ba775f6d5ae11a4689e92a68161467f86220b9304d7979004e4829409c322841495a57fcd1eae7811741460682df390a03e6649ad9978bec9023e1e135ae37af3c5bacf5a21982dd80540096b89a26a29acec04836040262a65c08b8834a351e47de78ba4168153e142030ed789f33c95e3cbafaf28f3ce0a20563e87b3444d4c23ba6487d7ece0500151aca9b3c0a488e6275c2d338bc24c0add51e6cb03c882e3860ed27def3bc0512f367597157174ca94aa7a20d092025d26a779d120824f7d977cd4e404b01434424939b0e1dfd1437d1db90825c0a3ab203cdefd4a7a9f6536a8833322037dc88aaa67c8ebe18b2f9f63f60900f2af3a2b1df5794c4c5a46c7d09848805293156e80a7fed76a815b3e02663800a244dd0591dde2a3a63beaaf2d33404d86a0d0a79a24e8d1687abd1059250147c87620f6c1c1c946f3af1f8a05a00d7de29826b27c6f94e42e627d06774483407b6226cb6c154a05620a1e417204b61a5c7fc8c302d0624b8a7d629dc02375eb9c5ff58aafcacb4a7a2b105901540618feca97b7f46ca3475fb612c00938ea5f3a916a16ab9bba2c2a981620225d7ba6d871b6f5d57bb189ffa9db15648c2db36f5367935940a7d21281281447ac435cea76b5e751ed7f87682f091403e2a5407fe07581fb823221c17e04ef334d7d36879a14a0ad1484a9
def recordsBlock48 : Nat := 0x2160546519853696953a6602e333f1a1090292b5a8ff593edcc9b6afba2926073812e839b1630acfd53cc5552e90344140893c838961bf25a0274d0befe8336404f3e53ea424203851fb10f338169ad01467b4de6bfd6d6eb4e54674a9c87b81491fb17d317743991e319ca99be6b051143bf25e8cf7280f20fc149f461f20a0b985d4ea78311dd4e76412ee70fa011b0237c6d2ce723f562e1de46707c0145f32135e87736a98b3f2590a9c70c3ce7c914cca00b588283bff957ad356006178f50277ae643f442b4dd7b49aa0075a65442f0416280911d49dfbe8670158a49b648c1f67b51e06ec9881c06409c0727ed4fcaff5e4b8f16997de19a040a89ddc66f1c25b7bf8c05fec30d0020f72a93c5904147fa43607ce70cf60107b487827daa67b257d7ba151f449409380bc049a95f73d6ef3839956a1960a46d306d11a87e72da63cc7863b57802b6c38dd8c791e142329b36dbc106500ae60d5f0d840d7f8a0ceb638020270082ee797ccbf80d07c8552445df61ac045900117daace69d4c0263931660d50d25464329f9afbeebb7b3c74fdc86c01084dcfc525aea7f921c2a9569640c409155d7976853ac81756ef68687c1ae04fe54c752e344b81fdaf27bfe1a9eb053d5ea429040484de94e5d2ad9306a00cd6ab4bdd33294b62901d9986c0348361a0959b947e4bfc9589f917d5c18a04c36accfcef5335e2888c73dae599e02692913f9728277f43cf23342ee86201d697a982c926126ad184ed6c0783201527bf7466cd15be6a57cfc4ce7e192034ef752429c527e4153058c3d790c7028d45a1081cd59d7fda1b0a134d861000369600c971b73f8f56a58dfff27a800a0b403c83b7b22a580637239e21820146566b91f42f3fa3bf0331113412f02b290a786ff70a54a3e6fd7ee36ce4014e01a241e84f11894f1644453384b80aa1dec0b5cac17bfc1c44e442ab3d2d028954740e9bd5763b57bbfe89f133059d7c2858e737b46c2e45dfb6b74e48100158e2227b42fc9f598c16f0e44b008205f44d1ed53a22ae0df99dd9625a0502ff4b1fab39d848f2191bb94212b04012c87ce9a3b1eb113978303ba4f40295cbf54776f5d5cf585290e90744e4043df315ad40f247ee0de08ca27026e0439ad9d93d28c946c73e477fd0e13a02b3c020e5f21d277aa699fb030d00c8a48bdff83a8798e7f74ff12734ce2ac080663f27aa29acae5fcfa0412d226a050dcd2d6cabe52394c2b832609f13601783749e87b9351888575bb259f8ec8b1d3bfd5b2a8d62b23768a727ca279c0801334a176aa9ab89abf73d427424e051f2aaebe7b58b8fdc1737e40771254b5834cbe40928552deb65c91888894808b7fd9ea6c9b2c4b1ad7976394e79808b301f4ceeed31bdeea2fb68bbc25004e84a3dd30dde2760e9f84526099c4003e5442e032ddc19c6e8502ad4389200474f3b443ac6ef831388f76576e79402531fa114b9198ee09065b4859c28ea01db4dfd3bcf249cce534de81c714802bcdc726e74e955bb1167244fae0a30101e107e79e937d5a57d776cb3945280c7e1da09ff61a40ad6dd864ae693c848a4a7c2003a9dab476d90812176149031d9858551641010873e48e61048a2013d4ec7d8124c9a5209c56e798485140809b261eeade931f5ae4c70970e28604082c44f79c924b0935f810b989031017369df98a4fd300983e1ccd5018a801077f9acf705f19f6e3c255b1d147380a74951941bda8021b535433c1942a402d35cfce9aca3da717f86c1d28a
def recordsBlock49 : Nat := 0x2e8040a09e4be31d354945819cc7ed717302bffca5557874c18349d8a0757d5018f04df8e9162d97ab2d32c77e96e85c40822e3a3c3e97ff769e7c1e98351404050993d31db2e86a78c4e02edd5616f013d17c024cd6f9e5c2c273774320b7032769548c696138a0d63d14f6efc5b40a5adad3d1c04e89613e117582b2446043a03467340ee212907f8d4ea7616c02032fa1c7cf86ff5f6907457e279118a06eeebb090cb9ab0a9b185765bc240cd2240d518fe442851dc2b021ef940200880650037ae5d71e929b654db9a0000b5566587f54993d1498d47b060cff81004fc4a9f02922487a93f3334cc274087a7b587b4d7e743b82be9bd964ddc085fe400e59d1aea9067aec93b579fe0102f3b267858d50454638426c0c84d0aa84844709f005401f25d5c3a7053d13f01f47741633d7b6576e8c834be2c829565658d9da840f7e167b71b13f2870226315191309ea3b439de1992608b1810ffa80cee671d0e166f6a46c5882680abdff486f5d46bbc543a9dbff3a0080454be0726ed338cf10460209d949fd1a3fbacca5ec9b5811f8ca91aa0ccfe009828ac2038c30def264d1e7146813008caa14a3bf60f8482a5712be6a53f61a64a3a41c51851394b374a827b715d02058fa9d37993899231ed5ae48885381db5ff7fd3302ac4bb8c6e6e5d385700a27d4e141350948265c8119c8af3f40476056e17b7404876e0832f33da9f9020bed33e0846998e6e3012ffa538ac8140cf4c694c792868dc406cab0185600ade7f2bca539b7be1bcdf64b6873f005672160cbfd16eebb09db911e42156029726a2643b2903ceddf55411e9cfb8011875ac038cb3bd5064ce7a0ba27d83cb201f88a62cad2007e16d1d1a82a6365bbf73df45921bb3900c7bafd89f504189a276cef03982d9376a717560e0810898b7bf539b5748edfe1d84ac03900697cb56a34d2578e8493abbaba81ce3b4262f1d47f31af7686b1ee18b30e802526c53348d8b18d1cf6e453d6b4fa01080d600235fa878ef30b5d3d624388091aef37d8608538ef5d18aedc841c604632aba00b632d7816e679d2e049a4033e39c7a6dd301e7c4cc71c975fcf9810831ed60dc6a474b0b9b4775e903b809c838be97ce5cd3bb328f7f63cc3fa030e5ffe2a638f35932623d4ef620f005163b7522da04b3e7af67758c1a4d48117353232eb53356cf9febdac3bc3bc5500b787649fedb7c534f31ec46c1d40541b6b8dc784732dbc4f23e7ca30eb062153d22d4d3bb94d9e3f990e5e4558107e654923acb4ffacbb9beee39a7c8100095ec1e887480224790b1665a1bc02351c9ae3c33078894b5f92d05c0dc05a9bb26776c90fc803a5337214087000891670bd95f7920c7312540a34500808e3a347d889ea7cee6368f08de2d3804eab881a7718bfded1a49bf37139a10002775282e44d867aaf09de3b9786d8041c286d66eff503769ed1e0eb527c5aa1ac275cb93141828881a8c3d241fe025a05ab7f36cc87a0c130920ddc9f0021499fbd099d0030aaee203797ccf78102f91fd0136d240edf7b069f1fa7b8590754c7a66cf2b7ac966a04731420604112daaf3971d35c2564ed54f1f10124082c570235aeb86755c5d2095dc080115fb1c7d95d91338049e4c1c0683f435705f3f3f0ed97829623b93fcd53dad2a40544ad057003fc1224bd929e107026cf31f8e6e8059623fc432322b88401356e516a460490584722778c89547814a2122e82e1a186ae44c8689ad421404d9a39f60c096144abec400bef3
def recordsBlock50 : Nat := 0x2f60463dfc68234a748d0757a3baf9aa26022b5bb2fb3ace0d82dfa17af9ba0dbb62da401ea411f712528760eea9506d808ab8669138da422a0a2ad8d1e423520475dac5702f8d6a95f9de0ac9f41b4012a6e4abad84bbb030e90dfb3545129d805fa8a99a74ed1d38d0cfa3fe4af408b127709c2ae023931e4d120ce72cc2a14050ac5773334ee0c3e3ae6f71cc1629f557143b20c7fb52f558ca5a0d78128d2be1055536b3e3e2f6d469f2890022a9d3290c8bd447e82f4885741446009fa84b8694f6ecf0b192393d44a220001f6c26ae6230d7e6808cf5522081825858a8b59cc7ca878846b659d7a884540602c8b73594c37a461222351a352057aec50c2915daad2065806a4181a804ae92c40721c83a0593376005c18d38109913d44461d5d0c28f916b49ce8800910c3cae356002b292fb44fd74834a042fac3189658ba88fb1a7127424a1f024261229848035ba268e501de4507e8a27fde85f042560916906ef073bc68c064037371aaeb0a2c677bafddd5234403367985532433d0460370a0364b1a10269932a009c2a228e2cf838056981f01489e8f2c058be7041d6cb68dc06878093142f833e1e87c95a4e977d23543a02a837cef8eb81e3095d9adfa3e5a1c0204796ec760786342d9618ff109d0d811d8b83aa703cd2870071d5a192686808b053317a00f1666b4e4e7881443360a7dc2ee484b194acf1fb5ed33bb261016dbe7dd78ccd23e4ee184f87d2d0c828d726671a5a4f4b9611fb38733286008548dc217af604d8a732f61fd6432e055b4c7b8420e1e63fbef4e5c93e19602b1cc51164292e9ec42ac853d2483b0017296bf4aad887dc2c2f44fdf6e85c2683a5b76a999e3f675ea565bf1542c000ed8e1b897d0f6d73f0ce0f072a1502b4dca6653dfd115314e2ccfb3dd0a010e45e45b5d8c2794ee7554c73d03fc08fbf2b77d22589c14281f41e729426029b070f97cc9a419fa448ba9a929f01a0c6598f28c0f3af77f969eb3c305a01502904ccff7734d7a008e0f3eb86400a5d4c0b90e2837b532b6ffbf55b4240a338edb8765d10af0dc48a1294318e040d67715f0d136eb0afabcb9a51d088118d0a78a57079ba5b0fbd26ed086307a2e9750a8bf219e1a7f94750cb94200803eff7558eb854fc805df4233aa0f02aea2fb7e647e5630e071192ed904000bae2b12b848fdee7594329daef68380a2a692db5c07ef39fadc0d2c69a3102b0e51c7541fc27c4e1f004afbfb1876b18d49609b97b174bced8a1a562458011b9f516a21864c5097937f0e47e834089ba47ccd9a335a355b0ce9bd5741848074a64d7cfc3828830709159ed18402b0d0b506a867d09cbbdc35f25b0c18125ced5cdbcb691115712265d86682c089efb2c2b85f2196934e937b4734140353be2d839c339867bded67e6d3180093f24fcfea2bca87d1ea5f36705d0487a91a494e88a30b1689887b0c5fe8208404912e38862e0e92e7112dc5c540e0517fca27451c476cb39c2a92b9ea0602437553aacea43bc175019c022e8bd8ad66857cebe7a24eb1a9291496ec5e97c0302d0cf206de079756df1852a1a604a83ac6e2f9b1c6922f9637a5aa179150f006773729969a377338645e05028100042bb6ed66297513c200555600640869d4946e7ecfca216a80b29a8f4080409b7f653550864e89e076352c1025037fb11ab0102705ac8f1ed2d37682c8127fbf99313be7e324ade493555c5d809a6e3513004e584c9da3ab052842ea033991425b1855379d912b7ea618
def recordsBlock51 : Nat := 0x3f6027a435cb93ab6548a4d97bb142c064027f362bff6be3a9188fd10c0a468e1828170638ee7e4b5e35b035ddd0607e81494af01eceec5bba255c273ebe23f21a4de4d8c9a2330f144788ee7ae91f802a08f9709fe92c129e8983fb4ba0fb80c986d0952bd43a50b72a951e00c7d80da7730d48b124358c15a061c49747c04b7c6a4346982314bbe7a4b55d21f4035e1d4972d05ab93e319dabccc73f601348a7d7c3476b806f7fefb19f068f401158fe1df7346cc78dd8854123747836f46aea71e6b082b1e00c53f88aa3b6d851a435b2b0d81a0ee10d888b90ec8103fd5dffe22204cffb0f5b1acb421cfd0108b2864d3848ba187d9e1fbd474046235158c137864f596893592bfa3904ba0466941340c6a2dc696245860f681054749d428f5f2a5f5339452e187b006d1ca761771745083196f89b3d810e0428fb0608840e293441b4a05fa5a382900d51cdef5eb6e6056387239188f50154f1cbc11a1830cdc7761d50a7e8dc089ade68fa92f9550c5b623531fe3d00244ea79d19b5cc0e5580e8fe8831e701ab1b8854ce92350bcfb9a90e2b51b010912d9e6f171da7c8cb52f807ea8d408495f26dc041c216dff0b6857aa42804be3d0000a780bc60ec7b21210ba34025d365f2bb24a996aaca6dc5df50f201b1a31f4c7980ac5e8641f476c482880ddf8d7160735ecdc45c346f21114665b70fe8b6592a41fa6de7f3b4b96a320256ec425a382989e0ad495697d28f000afc9edffe0335e9068d44512de077c084264f03a1ea4f0dfa37f26a60e006063e9dbbb9b9f3aa6bbb425ef3fd7590531a3c80733d6c38c49090fdf6b8390039b6cca5b3be7dee7d9cbb7b2e28c400e6cfc26823e902c3eda262e6683b60129252f2eb10598f12c8d94178e1da02a2fdd8da5ad73dde4983cc8c44818814b20efc2cc868f9f376b8e58abc064085ee9e9437f6b6f8ea6c01bb4a63b0056921d9b824ecc1d8a8b4ba1e1b1d7026d99dfe0d294e7a38de31f4ee28eb029d172f657736de0d985abaf8eb875415a74a619001e45a3b5fef26bf4c072056d06a3adebaceac427b29a13761d40222e0dccabad7d5eaa0f8acd1d2d180282e52a169a09ff1ce9b44ffe67c7480910f3a631ec3816c40772fe752650e0810412b30c72fd7e7c9001aa0d21d001a63b7b2e585319665778409e1f50e81239b5d679f56cab37a7e4b73ff806408b00733d4d632d77053ec3cabc039e341b0bb0d5349004119975764953a2f02115d26dd00d9924d4bd9e44b28a61810b958d79cc7bd07f503425aecb80540ad516455a4582362abd26b4118c39602754602a8d95018823dc7adb311a2e0243041142bb48ccdce1cde37da1d168122a442b0f3209d39bf189c63b6a8b009596ef356a9696865c60d3b0d5c38e0646b677b3c6758e6846065a54eda2b00a12c46305d5fe59db2e81dfb71d1504a70064c498f82336de527523db07103dc622a2073d8a58983c6011859e06a04e27608059f7bdb535688013ff9a2902685763c6dcdbecc44352aafcfe0e08100739773b7586be88972c008a855c07e7f247456df736d4cd6312721214500465141e1eb2094cc88bf60bc96d1be0553eb5df142a02ee4820930881d8d48d50e453a1b59ff8954ba9229ea086f434a1693c115f68a78041623a7666138046edf338428c03c605c2c5d5da61bc0212079dcc042003b3c8cbc397fc0dd815b3bfa867c2557c2939b7507800a70056ed5754e966da149be0752ecf744e040097bca989d6860755fb308def
def recordsBlock52 : Nat := 0x42804a512ba71b4a271ab8a38408cc9239021f356eb8aeda764f0b54d4c9d791c01d708d525dc9199a58c0728d832421c148ffde298c5c26936f3524dd74801004c177668904770084e8b58d434ca50024b117605dacb6d3bbbd3b5632c089811b63515c02257630487497004d80600a1540eebb845cf819ab348e830446c0c2db2ba44a9efa5d6d5b59ab63ea4f05173dbdc6ca5c6fc0778114e4fd11a0103639af73253e7ab0da48f46e7e93800f9e770f9f73ea9bea2a4bcc99549a1ec08bcda79e349a5281a7aa46dd2310f20406d657b6a8397a81471265f28f0108233b882c9b4e635b2cd466c8c8c005d0390f0b790bb3e1e3468d70fe45e04da68c2f825cca3e773537b1eaa32f0d20fc1f42834af59f98f508d75c917010a1dfbeff6dc4a3e767e332a8600200a36815f66a5fd3dd4dd8941fb3e45a0469a0af322d50797cea95ab085d22c02157fd40e0e36c450e6b5a20204a82b7896e4e272bc0cb124e5792f4c048a808c122963653cb1344b9fa25dc524520503ce6636a2e44b00c59b67c2ad0e70214d3dcc25ca908ab25ec7b8cdd1140148b8affbbfb35b5bc9214ca936017406f865f3035a6b15b9250c68f64549805750ccb96701e4bba2c439fd0fd226025020ee427e2e6399757d7468ff11297994ea785338213486d7b24f9b6c51868fadd4e45ca15787d1844566464446049b86cb7192916b8a580a76c8f44660139214096caa483dbea63f04e591108082c670e174f444d8bc7a98cc09692c0a886625c74cae5b43e2bde8789c0f60517b546fa7f2faf5760f77ef14521e024a118e9a43eac87a11afa96f27d250d8ee50676b24b600d0fb1b6e21b4a880059634ef2ac30d2410b1b4cbeb443600839619482f53cef71352c7d8f2a490248ecf210d5c96b41711ad36a07c08011263a48298663dfa7bd7f337ecc864082734d588c67dbabb0e51835c700ce043e53ce4a74c2e6109682d8caa60e56e25d8eb9ba164538d5325144c4e2250a5af39f4ab6fdd1f3bccea1180e085c0abcf23ffa9ea92b5900e978983a04a037365c4342c9e07c35ff2db371421602696e99ab4166e7fd7ec8d69dd38d4812d7bcde56b643babdd5c03b1eca920102e5bcc4fa7c28616b98731b6541000231282628b1600122076ee79080214012bb626d77788f2d3b803eee5d4109811aba286acb66534cd5fde0aa2680cc0d057aa19c8e02df5eb735a4b06c424054701eda3100c5bd511d47e0cfd6d50225267285c6f22ea300d419ff2b1080106dc807e87966fb51457f064ed883c066643999e586cbc46579476e65d48e04100d3e35a077ff8dd055b3a0140c401634ad6116bf287d18a87341be35230090e9e881bc8b4c3914e474b1f5483008c70a08b4efed83d25bd89eb14748a2ca09d62c15ff00a409cf830dbc43d30f37b4190d94ffe201e2d93b629c1048c296b34afaae15f2b130e2d2e06c82072e2a4fcc10162569c09a68e04aa00e026aadcb5d9e16d807af64dd5eaf2065a1ab91438679f000173c4d1dd2ad22028a43bb6ec1dda689fcf72e60c38808521df1da7d7655dc51677cb8ea5a74c0400c549ac250630df70f32efd9fa43042b7837d575aa71ec96e6bfb8830a80114a4a20300ca1629933a61f9496908086a9ccc03a5a64ac49f3f18d8774823c5e457064861b87450dc8f683681ff013d74020d2fe77700eab83963ddd200152e19de55d21ba85934c2fbbd483b0784d4286f166cff5ed8bbcc1f0b947e4a4a5f4d19029b48b505b31d02a0
def recordsBlock53 : Nat := 0x4fc04abb408329a45d2d4b3461df2b5069018dab19b71f0d4e5fae8173366a803811b0e09423586145e05caac178049f408e0ed8a6b6adf2018cb6780e8ee162053691acc344e8aa585b904a969327b03183b800293c237ebe3f4e7a91cd35011ea331eed4b3d877712054dc7d49e416b34baad16b92d9451c61a33a1c4f00495c5475f874087a34f5a78bc7a2770280a372900f645774854539eac193b0113055819502bb554952d6b056e69a43c1d604ae1316d315f2b89ae3f244e8000273d8bb296f9051911267a3952730f577ecefa747e234be1c6b1717b139012d55212f9aa409f86ba3b3d97da9a0902d05bf7433365e398582ef92444e0049cb9de3c152225e3dcba48f545a6702234b894ad5dff132501ddc91f9812808ea5ebd55812b8e4a1214dfcb106f005ab377d1c30a46d46630bafd85b4cc046110e262a4b8038ef47c6cde7fa65022b1a6564e212a73622415c72ac5320abf8069f75f60b736d9a2c16ec189b008a40195a21121adc56686aa30724d60689a020f51540a16bf6eec3a9af0fd058be14a029da17e4e0b1ccb00e35318103ea5b69d9b80fc43328b36ae2c9a004e270e1b0f6c6a3a48755201c5e4ce0435bb849370894de2494daf2a1d266024086b02c3d1a1f791023fd09729328136a931e20148f3e98b682c99b6a988413e15bf0614c571891eeffc4c6e4c6056c4ca75af8285bf6f7d8a36e69262019b776eb778b7d59c99c24a6c840cd01100c1521d1fb057b9b9e126a0329840a0d9fb42b0a6a909be6f570e8824be069b0a24210a4ccfc71536c6d98525e02a061ff8e7ac78022068bc4623690a003b9e708aa9560355ddc5a022fcc97400ea8930050369872ad8c847263d4c00114ad227b889f84099f39025d4725b02016b03e2cd2c0ef59e0c67b4f452f82025416ad8451b1ddd1ad11c1958964148800e253aafee2afeb0caa424401004819319d5ba2859c97940976de525802541c5a01279b8ab00ce838240192b810ac0badcf4a044762a87a89053095850ac07320c05e5670119a59c3f264aa0aea8a21a910c274273283d10ea0a5e0232492e99c2ff02b96b20287a9ed2ea80681f3030cd2699c50eba7ab01e9700843ad701c848067bc4bdd7b1bfc428043a161659f379932802890c89952520275e2d872f09f658ceed463a3b29288153db533c76e8143233fded3b62c5401496c3e202eea35c9e0302d5370c4a00538692825a5cf9e58a2747951a0a5b020e3ac26dca0ee7b7ad2cdcfcaf01a81a89a0403acef824c5aeceb2815e96805089417c23e4afa28d87dcec9ce49a04842fb03d278db9db3030f1e20724c01bee19e8c2d443e0b756f0d825352c81c854c1360e56573ee71f24143ec92809478913b05d1ab9c62b9297d058492034d25814fafdf3a95c589f240c0a580f6118b789700a33165f0058745a52b878a9267dbcec9e28f5a6659ece06958026cf6c0462bd426162be01690694aa2215815c04ea91b9ba5d2db66daea5402101c4f3bf982d66077403e208f9218159b41f178326fdd41c0ee4649b057c51fd5d52328febd6521bc60ebeff4a60417cc9598e4f8e6837be1053d8a5df04a676745a6647727fb25f40b1b8120014396ed343c6f33b4bbf967605c08fc0cd536aa43897c2d360ed25d6694f9a040a3807c0790e341a312c00c88aa5236283bc695bc3a87d41abf3dc064d288b013c2a871b7412ab916f8c9fcf08ec14413e8f4e6e55723c448bf65dc04740568345691f3a015c03617a3e46a
def recordsBlock54 : Nat := 0x13b6e0b114ea8c1aabee4a18dc60c2842e2047b49bf4f91a33e22f203713df296006d032a7d05b2de466f613291b85c76408cee13c4f5d771d5145aede5dd457e0a61e6c754224e777dc7b32548592be0182226bc195395599fd73826cf80d90110d87230fbd99eb8a5d96a4f1105b436d702b581f3a65db96ec6b6d34e5780453a2aa35f581e77cdf8292e7a92bb021d3a885e4767e2e2c45a479b3c53f8f875abeb2c644e5689b020c823b29f84c896d5389a447b1c92ac330eb714fa0085a9a565e9df7c227a58d9c01a4a000a6316d6e581456ddc4bfe8532a15b014157ed85deb84412870e02719180d40a5815c5bec2a774d9df9ba7c2414f8040d4344aae3816b022d079c19432b402bd950d84480853fe3f4e51470e9598100767ce58a62eed75ca2dc8a6340cc0a1eeed584739318872f5eb598e74f60c8fe2515da27052551faafb00aca7a020070d3c40dc9ac0d335c7866a7878010f1e5251156c50f4106ec99ee1cac00ad8d9d8cabd9221040419901cff4f208fee9e454b5c98ae08b0475e2262ae02a71139045f3f9cb001fd360272956811e6523df156cc343fa51e95fa569e004b3273078b31f132a92ab9f28c055605414458ad18fdea3bc15db1bb65a776b48e00b1bcd3b8463a14a180a4e154811fed09df76e691c0968019123269d808ec0f11b510e91244e5a46b02dc46e0644cf8e9d875486e6dec6f1e24c2a702376dd212d069f0ea92dc09428295314b4c3c14828fd8a4581080eea7b8a9408e4d9c474f91ef13d9a55a531825480453401ac2a0f9c1b471f12aa6a42a3109cda7412612866a9993d35070bd3a8e455574216fdb9f4fed1a99f88ea9d03e006f34fc2f9422c0d0e7c88a8e540390e64b7fcd8ee2446acf3af3f7629f019cf5a8ea1cc1a9e997fcedf8bdb1b014f45bb5851a801df9a4388fff4ca7404100055dc2b1c43d56a9bc06720538034bb5b24990d9023c416520c74029b02b8be22135f877d9d25cc52040494d01292d5ba22edb44ab5441a65ed2a9cc0aec631dca2f898f8ab716889846530056e718dbe324ec4db4092cbc5622970248f251ecb5d0035aa13490207d94b014b3d798fcb2ea44afea799e3936328246be0d562cb37399fb64a8b085c6164919068c432917c4f347e6a11ffd293369c8d14dddf3a96db0e9cb6622119702d3f5b2709519d3f5401355415d4094042322f1510b24353d30b2bd159e522049b110fcb6e2f0ef359a4670949a720d09c5460e8e145d1e67a842210f538808fad2ee5bb85e51957047d06940a3c0a357f2292a15617b183f7d8bb534e00544614a0c15a9ccad750bb9d02d28d02ba3431b1aaee5d8ceb2443a1dd94600b6e8285c0a28cf4d7d01f7365069bc0664da27e5d994af9b8049bd995c4be050e04b6612dd4746e2d2d1986b628a1859c2cc17dce9a8207c0fc6db49d37079724bc68d1a741b85e7ebdd3dba9b4002d2592db23c66e270a3948a3b60662935025892738b7b7489c9a4f81e8000204515fa9cb8f0c913c64797646c890294b9eaf27b90cf24a45c56048569b0343500597211169c3a5785f9c9cc5062c67e3c0dd9b9ba15bf551bcb0bd28202981c3e8fec984ccf343fdb35030128116ffb74277d8ab7c06be893e4d69ac100e0110d478139977ba63768a9250004020435b3eb1429a07418cff6ff212010b79198e717c2378256771ceb601f015d6ec47e2e739a2054be5f7d4a00641221495e9cd92e16ae592bcf8d2c4fe281989eaf153088e5a90aa53e0a2
def recordsBlock55 : Nat := 0x2ec073aef21a0fba0c066ff36b13c91a9f02961af2fd11b51fab51f44f00040d58116fd8b2c4834a6032eb4d11a3aaa7806c8900ae55421e4b1cd36a279b8600040b0ed51b0fa7c707defe747b4ba9d012b11750df4734004b08028f23dd4e010a53a6bed5e61704e431d03c3d2a6c0a88052e6b479390039fe3401319534183161f6dbb4f6629c5191ee90692220214b7e4fae432e9e4702e731d7104980c5415dd44e6c74b67eee3358da6a6400c10de424ca20914a36073a70955303651b8cc66c33b2060ff385cc2762f900180d310285c44ed378f7026a3c54b82043a8fc3cfdb6d899d37e0124f0bdc086a2849ad6563141eb050a60c165ec04128f97480b495c72c975fb50a814c0219dbcf50db23415f20a5ee15ebd4b0084169c560c56c8bbc4778137322a540a3bc3015c4ef31b9a71c0223e025e81a67564837243ce16b7ed74ae8eea9402477044d321b71f34b890c90d24979011b5164bf7b9ea8e833331411740bc404cbd1c9d89cd0d0b3424e5117ff52604bbe097a1551846e03a5c9f276ea920134721be624e73c6afde6b995fe977010493137da35d55c0039a166691cee41a06726634b9f56d60992587e7c05d8030b5fef77600e15d30ffd620b7c9b10227a3ab64907fb407baae62455717580991e7e080216a301abe7968f0c81f80541e98de1d232c96da8da990f3e5d40625a62de338a6a19183aa0820ab2e902565dec8da4af01233964770f53ab7011b2fd7808d6efa694043e6ca530b9c065dbead629ae9f845a03fba7d1f522047eea99ad14707777d989135a9f261056dc1ae2231dbd02a600e85f51c54804aa61d6c1196e2464149c75e2adea3cca798759a7fd14a2a52ade1a1f7d51c365ab895b478ee55bbe72f37a9ae2e2026d8e5b5194c986b23bf645a12381280bbd5a1782b8ea7c9dc318f56364b8405dd65efa0c51f5c7b888d55281b51a0a7fff6fbc3d49728058070a8e94a8c02743bdd914a02127ca7d4c7a72a94381120616dd18eebfb6458f3a082cc9c006bfe6a98c3db18a7a9be3e3e74e04a05096b4bf893c653f27dfcfcd66ca8b0246319c2aa133d1425e3f7914f6d450241d92a711c7fb4d391c53e5fe28b7008c487c12a95e4601fc5dfc423d65b61a34e40b00468d06fb5fe1fcf4812da03a95b686d4c7e941c7f3c6d26b596c8125d31c69bf9fbdac472779d62857cc19d8b6697cf7b3b1b82c6c94c881512037dc3b5b280303de761ef98cf832d702b45833f802f34a3a8df02e220e16b0123a642c9fa3cce97bfe5de288ecb54087f6c46c3e943209486c5e4ab7024a049a25c771d7f5698db9273d7443a8802488ed8c30c15456d334d24b023543822428443b3aa4f160f55052cce4ea180cce2e852460c1b5510e38678c9350a2d1508a69dead068103a330c78d12d0090ca219819653f998cda7351efad4204a61245b3521717f5b12e37e6646a0c00a2f7e2f34c66ce1a4fcba80c3e59a2c2a60473050df3b264128b343cf2cc02446512e3124bff6542630b17d808e00a6d9f6f3818fc203d77b496527ea080829081c8142949c711dc23fd21e5920576ecae66cb5d1345d0f8d01b6d214029b0f8756bd3e7221b30cfadf80164008bb56502c200ecf438017496b76a04095f579d97b1600c4fc7d4191be058c04805b7e9a83dfdd921ae1408536a802417014f60a0e597931d8e12c11316281036ec543609534b71d6831cc65cb100a67391dcccfc023a4c02edb929c5860491cc71032be742c413f83c3dbd
def recordsBlock56 : Nat := 0x68c04742c1bb9486a27d3a65e4965412e2143d473d983b7774ae45d55a3bf71a2811083a82037c2926f15c59917c10a0c09eda680c279806e00bb771faa2268804bbe127c9a9702a6f1669635456ab7021d1e30fa2bfd3101adaa0c881b55b028ee81a19ac182ae195ad0db7e4ead416d54e17a30758ad931a653d0c1f568023f860705bc7d5812ddbc8ac4a2340026151fca494a39796d2842889c019f8161041ea64ab4d9a4dc386527644cf802609b5b70f639ccb1369eebbbe85421f55212fa801c7436cc0742ad7a4ab30012dab9f170a22f514027073d3019d814a29c60b0f92db006363025e2151d019e9a33d049ed1e66c00463c1ca75646a37a8a74bf1db8d518eaab7dca0338025fffc5c2a2dd45d5d4a03c5c1119b81e1016670346ed6d673c5448cb58cd853046a4b210befe595186251a13866a043f4d3cf498c8e256de77940bea17b0280be7f7874325d25523516be64135024b4b0e5bbbec6bc742218c0c2f83f0084d59f80cc1055c7c1954620d9e668053d761e13e727cbaf53a1355c2410b0257849e9105be5960b1725a96e9d5881292a34a611e9315dea3761f81353880813e37bde6326ce8c8ec6ad55095603c59c0cb4e682e107cdb536d1a04330050c562cab8aaaa12e75b7d8261001081018b2387699e63c1465e6b35ce0cb808925e8a60005d247bd2744a882865a040b635dc0d8e1a4c46d1cf99d46aaf02148f015232b0d7962cd19d9613557028e9a59549def9a312a7d1d224e8ca80eae994e8d93273d3f50f61f10266520765c39576623afed50ff77e38bb328021002dc4fb3860646c7ce77dfecd56b88944d735de819085eb2d6759d2aab00200cdef53b6a29affbcd1375d0c64a00b367f1eb6b50e0ced998d4461e32402af50f69cc0751bac46f460619b004069121a155c075989204351b25e6cc8809d5b2477490237787e3d4a1a83e642036857c4df4ac382dd9341a5a632320022766280c20325ce3606165d9dd18f809dc36f01312f30595a658f8eb480640aee2f2863d714ed275f9f412b9604804a47b286050dccc38f2569de37e31e0524ba115e3f47d27d56f87a27c818e812e7221f6904c2d70b5c0ec39ad4c70094927c04200a8cee9b73c27252c2ba0467bf4b915b13280134f5f6454931a0530e6e5649eebfef701e6f721b555581330d77ad34f1599f7a6f5b78468c6008477a5340d9537de2fe2688edf062e040b76d6ca36fa9c72a27ed4f5a1aaa0524c1bfacf55d9611f0fdc3791a554812aaf950b3dfde713ac72cd7e5e6aa010cc2be0180e7282184d4dc57e4862604cd99fc040e7cbb756be9616230aa70242488b003bcb150d65bbc09e7698881495eed6c7264b82e4cbe80154b0ca806fb827019467cf9d9730833e0452cc044488d2adef1477e42a7a096d92aa60f2a69f610a36f3b7ebd27f953b8987849c8612edb13805c7f628ac5212cc38716e1480312e0cf0bcbfc349985c61a04d2335090e4d2c3dd8eb13a21e41500212a890a36a50f3c340deb49eaed52812f3d1993fffbfdc700785897ee420009a6f6e9237212c8216db442189154804e8cbe2c0f74b0536cbd57ae9d4aa3026ed81b8f84f1d896a80e15008ad51018fb21a7933fad4e29e36724a9c0c1c1554dee646173f9f7cf26389746954204b76ad50bb95e090861ed7462ec099012f88d1ac03918dc1277b0f6e33d500118f2083f537bd0026cef8d71de82700862e97866a284e11f7a4afd86c01d2041d42ab95ed55a0638089383741
def recordsBlock57 : Nat := 0xe0a023fd52ce4377da324983bb0916b37e05961f554277608168b96125cc12d66010b8c4e4c793f36f25cfe06c255050c08d6097ac4aab73471a650cc62c46f6048b3314276e761c8d641220f40a37a014e5f2c27b061e99230306fe0e69bc81426365e681a812e2f3997603cd4de01515d14b3ed85ae0e6845adbf2646ee041c4d7fe9ed5a8a947fadebd480277021d45b578ae0ed9554f3a8ebb5ad65873ccb6bad99a59751138de997592b2826c58df366cc27e2b46026b137d0438011951328f2949bcdb103c8a00bc29400050ced36a1250eb407a7ca426a101011c827d9810abd95910aa4148e70dd0086271010a5006cfccfdd9a9ee184280450679a6bec44ce687332e3a93d37301a3b72ca07567af3ecc9aec4b7308580a28f96e545928cd22cbde2c2ce2b243413bcdf031b15d1f648dff716d204a04a3282fcbe06b8c820897b988e937102022dc7ed5d2f5a80d7835f375c9b8008c3ea2b2e1904ec82c845ec87ea2b87862be289f7d41abe393156d83f804a05119c0926df4c2ac188f542d45045a020789f3aeab3d67eabaeb19cad91b70a15af1feafb6a8f0f1f4ddfcd048db408bee0d9fbe5795f980db39a445a6d8053deca6af54d06e6988fc21ce9636b0133eff51fbec73fdb39aeeaf458019811af2754cfc6527236d680c239c6b200430071a35a5715f50f2910645fb58e06c2ac375eebc828504444300d61ac60105ae99cbfc7be8611869e1c781562820600e7753a0d1d5795b4b290f5e134344118f1467e08ca11e2e48ce3dc0540411f2de685f320104a52d7a3ab93670181f78af3163139d7a1ad0eeac19b3394b3c27fbbe3b724925009fb0cdab107047f90461d24f41a9fbcfac1c2f586000ee8aac4de01a1d3b6cd63cc0b36402a12eb5fa1ea856772bb652f84e10a022912723848e94ad248a59dbcf58d8c08ba8aa8408d6a639bf38726ad1607c0472fcaeb2ec4557937e61cd1f1b36202215d17db3aed1229d8a376a5381b08127a9fac3a128d7caf5aabb88fc4d80081e227ccd0c6bfffc83e53ba7426be0a9a7473dcc440923da1267c7f0e71d02bcfed58961f9018964827f9aa056100cc6d9e3f8d273b88ec6db7323000cc30f70e42703650a2783ac88dfb235820486aaa4f0d64129e21be59ca94f35b02213e1a904175b7d4068d293edb56001438c9c4d4b9577b4a14132b20b0d6405006c7d1c251d14a56d911fbe7b57e04ea0cb64776957878227a3a1912abe0507c92bd3104c3737a32ec554d49ab07146218cea94261aa0fc54c6083cd5418d145353f2f7f405d7ae2231f4065804afdfba73a74473318c8588bf03354019e6b6de34a67d79821d49066411a9814093a5db59efc0cd89989cd18baaf40aa9bab711989161a1bd2829bc995780a3995b73a1d780ddd12f20f4648abb0fa09ad3e6ca2d8f2c181bb48cfc1a787d065903df83c287548efee92192ae8003a7dc6fab5eeb700eb2f14a442620041b51320d7481e559dd0e746fc4ab90232e55f74c4bc17dac97de1c6770400088c8efab6908fa86bd3b8f0cad49c0041a2bd8f83785f302652f1cf148010050ac96ccdd56075ac071d9d211036205196541c4ee77d48cd9f2d1394b164015258ae3ed0e800de2ad61bb57788500acbac7c3d4262d893eddc1407746960a751f1511d14cb2a4036bb29cd834a037d8e14add929d8fb0155697f7f9a48a313b493b2a1019b1357936dab1aae0060c58ae7dc6afa27718a44afd8c68e031718d00e49975874a2eca7728a
def recordsBlock58 : Nat := 0x3262866f5fd67b8f0f95f463409c0b10ff14365c3445708684734af43a1c750c7810ce2ca09a189deed3ed199e60546400a07b5f77e33f67995841d1dc8401661c8b80574d2ecf81427155391b2aa0b01828e51d177510af9f52908d87d0c1812c4c17b8457323478c09acc369a8280987089223de68ee9892d1b28d915be2b0e62fef7c6a028e2fee9075e01a0d051ffc8d1c30aac43bba1d913ef50c2014411f7f786f00b909ca2d92a7528243d7d15b31ccf8d117935675ab1915bc1f5044080c01f79b7895204189b4add09012445a15f650bbd606d19ac6c8af8143683ee81847ea2e4733b1cc640580062511995d7bf727f2accd9a51c42bc04f7dca7952abfb10c462b262b5649a0220b81873631b6bf136ed68a92a84d012ee3e10a35d48e6637a3cfbdf2858409624cd4f7b33f9d647ef01a8b4614e5860887abe3b7a8f404b8db1416e15d028f734bfa22a548ee8d1344f75d8ae02d0dc13d0cb47c49249ed679967c268568cbbac708ee4a0d24b439cc75f5b80827d001d8d0e1f1b64437d473e1071751801ea9a79091207f7af1182c93680285e528a1c3282ca95295de6d05ab6c5a15ebaa65b7d50e22ae33be5e18a74041426d3d85c1184b113562f63cd03302a7aea5bd5071941a3a6614c085d6d01163aab35e2b1176ada2652ee23ab6414c97c1bb4fc6951faa9392a011b3f0056a4dc1f833b73dcf8f5fff820eab70210fa43d5890e1d9c03ba3ae04d0ab015b8f519b13ca8322764bd9ffee27e40a72e1cbffcd1f665d4a708d92fb3f402430913afcd20e0cbe7815157be159028861a535adc55d6a9ffe8a09df4fb09893620f99df9c7a899d3cd115f855425cdb9d0d85d9ce7b120d72ce8815b0e861c12fef62ca45555b996f843b49a01332dc484564bfe358029aeda03d6b814ee53797469555fc042ab3c0ce0e6408df59a06323e3a6e9fd6f14145004a349ea3d4c9a9b1eed381fd097aee398020159fee89968c9a5b36292b08c1cb8088df7b7bfc3d12c08ae719af1a4e58085788900a3a18f143f75527323072a0401dddc9eb0b0deaf18f9869fb020202368c3a0dd6bc8ab1ce8b5e768156b028c40cc7b4ffabce79777a9b9688e4c057d5708f8f930a2c219010c8ed2724049cfc6ebbae0c781099fd920fe33c701a4a4585ef07ef0db271a8b044700c810e54d67521eb25b7a2b4c55540c200052f47e50a38f1de542b1918fc8b224044fd095c526aaf3caad2cc1da5439002939b4f0c96a49158a333b0f96b145013c8e3b98777da0c3ec26050929eb54083759cc6441fc5242ac7302dcf75a8020a1dc499da04583658903aa26738d02470c6cb712822a03d5d899d6475698124843486ae700473a9c1753e308e2c0605203ac573d0f09cd5d9771da35a40812921b0854d759993af8beed15ad1003b7daf9ee89a3c4cee9b4af7dd1c480322e5ecf2ffd5ec93f2f101df42b40003754bd3ba5d91578da1290b5507100504784c5e771bc98969baecc032387024e969d7b45a8d8c5a309e0c01384e0157995b75be691620a8c0bff017c08809cd13febc472ea1f2b7d962195a70c04e82e0be2a892e5e864021b21180800106809297b2262735cabad535099c28137d10cdb8fe73083c4d1e0c4df6b3c90a9ff362f5f526df786da06e5ce20c0453863909d96668066bd46f387a383016be6505ea190ff7aa31ba184e55670226915fc6b9cafa3d991aaa513419d5cc6910a6f952c5cb53f7fe9dfb2b59a2c17ad40b68697194b7dcb7a42b8
def recordsBlock59 : Nat := 0x1492045ff7d0dc06f7563f5e8cb43ecb2190209cd397848fd54e5509961c46c81281918df4aa5d59abf434d592cd78c85c0a41c0207bd6bc303f4a34f474ae42c1b69085c206764de5dbaa39373afaea242c7410512d6dcc0e96c08f3a17d23012bc9a0f45af9b396097d2961e4882c0987cfdfc2c372ec777952bc4da07962c0a2bd28dcd2b0afbabb9ee60c020f0285bd55a996a9324ddc1e03e8860620112b37017064440dd3c5dd2d4ca1550004a98858ab0aaf30954f496452c7a6004b05931b1e10e84906dfd047ae20800636335dba46ef9611878d239ff0e8012c66305f7ef1e28936456de4120798095b48cc67d8005e3f8febb179d042806300253779f72944629b8aa93831e8020c3c6b2b94b54a14523ba25be051b81935bb5387bec8c2b4651b1211e69c408e792380b70c76ba862a39885e15d2049cf3876227192c613ec5b73e0fae8152bf027200404a30491b2ca6b6f051012389a0a052df0dcd824429aa25c7b4063c02164adc5526fb65309a5a3f472083c186f677d6d72c2cc471c37fb1ec021d49dbd13c42f0071cbba50e8c04012494691deec8ccd44144af70b16076408d1e79be19d8bcf02b101c89c2f4740309622b5dff96168e9850d1591fae70200d512c60973384896e353f2f60128087af2de15ccf2f980a7ba4efec2b98084f361f9eebfd3520bd00bbbcc80060678b14e91bafbf00a9dc86e20be1df0244e6f0061fdefba9a8a855e20b0ef0136c4d0233ec083ce16960cc7b768c809b1658dbc6332554ab3cc49733c3c402c88cc8325063bd7b51e7c056941e0028d8856476d9ab20dc6645199e1d1887b3fbeeeb229bd44cc0824113f641c80043cac3ba1256ad1a1100afb3455ca012db2dda957aa64d15bfc8984fb174020504f1e386dd2a77ccc7273c9b0ba828707b4985e4dbf6f4cc10008ef05cc09ee6b58852dae99e703c2fb39e60b2051393d6ad04575a034f6d3731fe087020fbf2c22017e81557fd8ffce7a572011fcf79f6e9bdcb366f0555e8feeb8c16180ba2585c51bb89e0342035d02e4ee627587db2b00624d3c360a07aea020284d921af8cb53d03b159f940664f581006951326e5206aba4a6123b0ec5e836cf6b81778f47b227eb5805dfb62f2482435cbbd9ed94d98431a587545a06027ba2b2a023f51773e402481001d038149ef838e65f63daf80106e5a362b00540de61d9ea1503a2309d5c419920320434ec68df5e7edb93eb84bee5f8ae2773d3d69210140d452d61430dbedd0201026e630fa8380affe722e61c0705b004a634e8b192d8b8f0262b4143c6446035185f8f4caf92dc745e31fbfa9223026c49ab3c544b168cdee336afdd8b7012e21872423a603feca758ae2e5c5bc0add9c6220d539841e1fecdeecb62da0460195aad71123b526f37d4a458a010003a047d49e578eefc284b6b8fd855000eeca0f2bc6c55acec9851bfb3eb843c953b943632ea293319bd264c4c100056c3f4f5652f4858d768b09ace3a0f02bdda7e992b91227e5edf5fe2685700720cf10e262e3878b649d26b3d8063008a24bc1b51d3231c90e3d25c58031a0371bf6f020b6edcc31a17b188af18b24000feba081ae2b1e85a54899c0d403b0c6b255d21c51f7f4b3a48c3130dbcd11102fd572306e11dfae3b97bae002049bc3acfd8202950e73d15278f01000406c8b5b7e2f34f07f823bbc5b950981302ad12165ca863250d4d5662fc2d007014e356db804634010d1eab85232402e0fb48c6560e6a581ac6381b4c
def recordsBlock60 : Nat := 0x3b4048a901bc3899141c2d90d381309019020b46b42bebc636aa778e31827801c8135bfe66f6ab142255244f0009347540a1d6c9f8ab56ba297fef1921cd626c50a6d630e95105931d9a5b44b19c1c801650602db77c5a79479d45e2011d168150e37fc826f6c7b1e8922fa73cc71c098581290feb735adce298d39a655f6047a6abbe435bf1fb3da89f3fb8201501a014865b8da098445080974d3ed1701218208a16cce542b2ff2d8f3de2be83c69bf21f1eb248e457c01be30c945601309f061c84367fdb192af0dc99af90022d74127006a6f6b9032a8078b50f0126285f066553e7da46fc89914e00f809e683be5a0a57cc91daeb2f55281fa04f70779ccfcb79e269ad7f355a0af80503b7175573693bf29eb4524a380d1809c2ab53a1447a98418e6cb6861ebdc08518a307172433d59177c25603e33a051cb952beaee3abfd3135c7b5dca1c020476e2a4ffaf0bf04703c1f2abd7b1487316d79158de4b3f17083f9cbc69c084c89f3ee11223b7921aaa3c29c350024de9bd423c9a379f5c3810c001a2002482119bbd6acba80e7df1ee96f57a8280c037bc5de09c6b6ac65188956bd0122bef5d00396d6ac04dad44671c35204bc9ea027b7c9325e39b67f9ab71a40275a0fa37664db0835bce48c7d88d28a477b5306d9ea6e4bedc4bc25c668740a4a9b414203ced705c319fc1d1c32e0426b4fdf71476d868ee4cfe6212af30e0cf2adcf232b4456a01ae2233e579010bacc10fb72067396ddedba96489840a235b95b012a4fef0be524633f83360a1f81550af95781f97a4f3475281993508a047825f43a62e265eecc3d8d7887ad8dcc2f6983112e6a3ad98b486bc0010a0b0338208ce6516020590c2a328000f59f6a6d7552aaedc5cad5e1e4e7022ca27f6f0d5f9c9ed1741ade178fe0103a9f1cbd641d57bed4c527a4623f00525e7c1c07a8ffed994ca2daa054800480ab03f8d52bf49ea6058def1a1ff03a78ac0ef42bafac2c0c8067e3f0fe81354336791cbe1da4bbf7cf099fc7e8a094ab9fea09ccb184fc9327f5e43860a05bfd41d5043ebdfeb308079161f90526f1a760a0c3b2e27cbb1a43471d3014cdda4059fdcd079d974e804e7080808b34b0abda5a285986f053911275de0921f1ede27003beaa77188c1126aee02107736d78d18cc7ed377f95d9e80381e1574269d335693abd88b59e990814048c327f604bf1deea28b50f805148404354b240a6c2cfd07271dfa70b820202babb304b9ea137f648799958f590001178ed2be5f7958bbb3d69e3b316bb408336d2cc0ac8a9cc5acec7113963ea04f74e0aedf7222827c754588a147ec027c9f0f05ad7933bf1cbdbc92f48fb8137e458c17dbc09f7ea5d75438b47e039f3ce2fe0b01c7c495ce998da483ec02bfc787544a572efb73ca6552cba3c003012391814794c0a5ea019f20f8e70006a9f8b8c95750e89c847bf024abb06ef037b638b40bba9fea967c060c426044dd0d9a58ce67061269f3946c501d0217be6a3781305027dd54f0c9d51438119f09452de4f0b02e2d076d70d48540ac89106fda7c9b681ffb6d1055c36a04177837e3d4e5fc22ee890c1d9730b0511a2ce029bc74513e2ef1b17de36a811292c6e3de2aae90532c7307290848096540c2635e964902b7a8eb6796420044b3a56158204a8e67b06fa18f40e50260f20410a09f05fa5d7516aae857581182b497e3a433b2216f1dd2cc691280491d3f16f97f3e77a24cd9a5a8e1f805194e44df98755325f4fa9bffaf
def recordsBlock61 : Nat := 0x64858684a6c3ae84108a7b5fe0555ae3220190bab6a12caf10ae9e36ef15e581201291f3651c9654cbb3fbc24a401006409efb51bda2820d7ddd98f57316a63c0a4955697ad9105b41a20c978e5b32a02015579276fdc93eb5270c7c6a0d84011815c004e69c1c9787dac6dc45417c05a0c6a9f82192297f1e520827946260564f9cd722fbc33dbd74fd9c65fb07021119206f84970a58ded877590018901927cf542adfd1601d86cbbae1c0c3c00a044cb6d5aaa53fabc069cb4af60c1f50d0f250523f5ed12789a76983b050029d2e088e01b14cdf20aae836c1dc8136f13229c2086f7cb8375dec3a0bb8082498f5b47ac7d0bf050627cc845d8055fec27ee42bd51b576816a04cb2f00111c636f248e43166b8c7d8b6f61788134ec695b6ed60960eaa0c24a002a480891b57858134f511aa3fb88a7ed60834816e8ec554d6c72fff9b6b31709b10227a2f2958f8935393e5baccf4c03f011dbb55569f7f2f7696de3351e56a580820b5d66447e5e7034caf57cce62980415aad150799313d3937d06e680a9501b216fd6fe36c6293521050105a5818289a88b9eda5ef776fccc534529cbe139b4e4dd738ba3002c7e72324c4c5ec041281d750dc4671c84fa212d8972f3031f67bee20def16238b2e8a5d6f17a0299d5f575a1a430aaf2ccf7bd240bc808dae6838d4bc2d3cf99651544fe5cc028291578fe889448e532e9da2532e7025fb98b4fed81b77e676b32b59d9308350f8ddf40f6b11e17f4154b817ac080957b19303f6dcedf230585b2a33602042df09ea1faf079080ee8c8c6982e8026ac0ef61815fdd684e6b64f94dd803c9827c8563909fc30b69610f3d8ebfc004068eecb4df88bde4577172bb15fcf0bac9c670e79b000b3e4fe239e517b028e0146684d1114e85e3dbe79c08dc810025eaaa3ff4f7270b39dc0c7fc6e00ae300b561196241769b2cf82f40376291026ebfebb3b44ff7b76011a6eafd05359805b03b59528b7986c09c8814e0145fd761cfb468090f54792f50f86d8099bb0c8eb989e06dad517773a8c9964a26e73b67c5def168f4b427674b1a9023aef5353b843aea55a2577c7c08df81175854fc16f3cfb7e37ae7a43c80fc39ddace54c31cf8a54132d1ba49837c0230846ee65e9475d7c4b6708595a2902260fcf3d366facc6a3a7c2f67c81a815d30d8924d58523ecb273f25d187040895dc2865b4750d454a2cef9f9837a1a50b62c86c8b7db644df7aeb6411a914b7716629a21d19881e6eb84f7f84e011bb6f4151678fc17a52291152d4730580117c5de4a225974a3805df5dc362040439a430903878fa9a9c165c0a1af02788a75c3d64c5f7a7f0a5f4016d1282050a1ab21ae8783927c34e974d06d01623f9c3e189240fc4646452353a3640513520d5141e47973597502ff66a23009de14290b4f87a38176eba1f3557e0d95a4ef50a16015d87d73ce3c8ca8880007db21ee8e7d75ba2e3d07e0624d4040b22a9c0d2dccebdb088e9b49f1d0028914e418e7a9b33cf79c135fad80c82dd877205c10a92366b6e019c1d87480a1bc2b1e7fa01241900bdff10a63a60447d82b56eb94237c657c2aacdf28767258e8f62ee4757e0f3d181dd840e700893b5a9b77d0747f5e7b953e3f073c74973f61f6daa004c9e365cbdb9039a05499c2f8bebab72ee5c4ba2bf9a1d7022f0a96bacb46e3dbd5831b836d8ec02a1631a1d7fbdb8f2b8bff345ef87580824bd7d7a77d2fc5a4950d826e2062047fe804e4326d0d0d5475a21ae6
def recordsBlock62 : Nat := 0x828b10607998d65ba9ef26adac581b1930671d7451a85902017961bd24ebd8c068077e8188f93c0af3a0110bdd8ce58082191fef9825a29fc34c015cc38404046d1a9cc280d6b8bb79b8dfa9c138b03c059113b777a7a6b63ddd130645698144ef16d8931d0076d3d74b7ea62c5c1147fae601ec73e511454aa22aea71c040a1dc1971cc35d9a6ee4175e86b16157ec16b2488aba850b6b92f1c96d8a810f4ae165563de47bd2681f7d5eac5000089b469602e973cca7ea65d0955a2364d12656635eefdada256cf2e47239004317602f107883c63bb9c492709b68eb3eedabacd3368be059e3e7f898db80944e73cad8a45b4dcd9e47300416260a2287a134c4008c24071c7d724f0250206e9cebc9d3bafc51f3014eda8457011a488df0df83e1b2a0f9e28de9916809ee77404d6750a9aff6e4e37fcc066046bcd6c57621818675f6fc040f336b1a298267878c0674e682ed5b680d5890f87a6f4c9755240ec98f451c7df042c0a00dbc0100754b9babe9b05cd486e604153140a6278a73fea6a3b3d6f1372020a817a996af65f4f86db99f03334f812a1c516e0310656c9a91daffb9c80808f7e7d27c435010e79bb7ee914a428046f06cd1f07ac8c415c280b8138b110c022dc7ee5377b2813eabca96168128122cf57a506a9d1c7e2b16aa1806c40082abd38fb86e8efdaacf521c0d005404b710f86b07dff510d68d63049e141023cad8c3863bb82b3e236e4edf29b38186f77a49c307f626f2d9b1fb610da0106b0f66f56b57e3d03d7c91dd5158e0234c171796a8f4eff78d4f4e27112802a1781637fe55dd77e58f59b087151048b9e8010edd3efbd1a06ed4b92ec3c706e2034ed45dfee97ddfb1342ed0ce010d78f27d03214a70f3f1f8c80417601b717145240500f3e7a6e3c1ed4874810750a6dd4c299ff371466d6c2a8c080a09f23d098c10d95830bccad6dc6080770f374247feba0db6f468e3c3f3052c4695545bd612c7ce3af521e6a2821810d00438098047d62da013caf48ea780afa081d64210618af04fc99e6e420605310466117a69b1d3d9da9a976e3000205876a8c73de8798efffe30fd2552011af95a6043f7bd68cad6155770c20005cb501222b76a8ce307996332e95460432c3b26291716a7db9c6a066c420201a7a2630ba91c4093477b44804d5870100c374a64ba3cd4d49ed045b022a940d86a21086d1dee5c6d0deb0446a60e02b81f422fa35a9aecdcc780acaa308017a4dd2ec086c367ac743b1cb80d5081364cf7ead8f577dbaeb21e1dd8c88808453eba9987756a3e5b212550bd61a0362efa746dcea300d9618adbab1990020bb491bc699e8396dc63e8e39ed4e010a53b7f41909e71b2c208a47e48bfc0855d910cdeab1c56c82cf7b425753604adbe891bbdfaec052be16b7e87a981b18178bbf093f24f79923d5695554c8015032c6252de006d2e1a75c2c94be401ad4a92df57a12e8697d33d98756180a35efcd7de4afd25a89971178b931a0124ce57d22419da3e17fe65efd9d858149491aec4e22c804fa346bd28bcc700a8ac0048fc5366bf4404925154a63a04f88e5c64eb5b972439d149422a15d019f2d42abdf6766b6f37bb9b69a18b01125580694815633498667686738c5c1416edc4a7f29335e28200b74f11552049d05ff9a86c998d83dc2738679b0a028b8ac28c565587e267567bb761990829c89896f750fba44fdac6fbfacec2434bb0af42e8197d3e7c2ef3d00766460a150d0317aed3326715f4b94ff1
def recordsBlock63 : Nat := 0x1650046078b45e141d6b3330ec3e299e363011c9ef3638977c31b4adc5917d91af81a8c007f1b2ad065ed6026951231b4c541e2cf13fee7ca563a6cfacd62ee3a04397d950de162a4126ab6e0167babd02c19f5515178c5ffb017d101c919a981560249a367725a8e1d44ce39214d44085b239a3c0c1eddfc6ab0b977df55e04620f796c104532c28c64cfcc3a35502b2c926262e856e35d15d896027593829aee4c669474df5f506170bf586c983ca6d9e6ac0f6d0a076723ce11e95764467fc9a0e9826c6e007fd5e551c34e1b19fb5007459e4ba7495adba8bda7100b3dfd31b1facd374e17ade3fde2ac4042242d549329fa01eba6602095066204f3feea4604c4800b722c6000ee3340532b2e1e14a8378a05fd10e4e5087e0130399b7461dcc4c30920a73063484c04576c2c37672eb2c99f8a3a94e204204062b53e7df691b2ba44cd0e9253301e0c57f2864bb3300d5d4b2bcfa194902924e623ddf37f8404294cb491cac94d166a75f72643f7a576d01fbcb7d648041ae7b27359553c36e2fa21df23336027b5af1e3a88923e8628d128e62a3a00c293a511b7adbd9732bc1d3d0c2c8c39208cad90e300eb77ab88f230d267204a1af19f4dd20ec8e82fbdf34af17b01766332a0cff571fadbe4d394e3d910122bfd514b7129bca0cc560356cc3f4091b353439385196cdafe9da706f6420a06ddd7cfc5bf7c73972c744f71110053da7cee76c59965f9a6042683319401c31f715ad4cc175bc065e3beef0cb00a61368cdbedb51bea02f9e6eb3a65a0538bae8b9e6e18325bf476ee89632b053377cf7f9d9b8dbf2383f05d659930787b28ba110cd799bfcd524a0244c9c021fd8525d926c275a0742f83c156403004bf723b7f7431c795b540dcd97050225677c77a8c4a31452cf8601e61c000a43193f72396da17828c0527dd0df80adfa16ea111761e33bc5d29c09870404187173b15080ea9b4f1899e852383025a88522eb28a7123ba1029503858f81038cd41076a7b5bd4e7c1101188df00a8d3dbeeb77874adb4d09d83d97598044ff892e4de3b6d73958609675837b024598b1a04a1aa436fa5e7a162e58f0f2670a9aab79720d0ec8878776fc0880e1faa58d6b8e2f88e8a19a73936616089577013f0cb3b0c34f9719b910b1d052282cd2ceb1205413dac0fe96a58e01454230a96e16823999c718f610827009baa18d49e8c457b8ac99ff22f07082b235ad6837fcf310edbc8f472c5385024a825a005f00bd7905e837eb9728f0294e0a9ffd2099c9977e1aa65f949dc16df61415b201cd123351585006e6ee0278d9ebc3d970c022ae71783d1cacb0441a71fa7602a6fdcdd45fdd0609bc81d3c0d7621c155dcfefc272c81aac6c0831ec5644b16d50c3c31b5469d06f00459dff5dc43018ce806d1841076b1a1313cedbb2d6d416294d701999861bb000b548855f2db5644480446e3928a50001433bae38f51119bfe1f5f52800320682df747ef524d3f00d2248b6a63c70177ac64f102ad93bfb2f9705bd00400140d6e1ffe1a3f5d8a44e5b40714e4c0afb2b8890e2423f0679c3c792a75ac0a3c318f591d016eff4954cdeaa83920280c5d685244336374560071bc90470118132b1e1407d83525bb762acb0a140c44b394f7fe34d06ed88556a65c5141b62acbcc730c898890ea6f3ce6c3980d0159f6c148e116986fcf085e5f0438296b89f1f9051b982d29125c6058e5c0416a3cb01d8f1ab0e6e0ec89afc734020d698d73e909994bffa0a28e69
def recordsBlock64 : Nat := 0x4b6041f38fe3c740ee5b018360c07aa259012f35aaba3935eac852e65d762092a82a17ca686b674b0779eeaa23f55c95852ee849c8d1a1aa431fe8ebb7a9e0640523628fd3e652049fa0995c16d7b320e37525e5f7a936fc0cb0056c400598bd20a65491ff1048ba4888805a5bc924090a5941607060dac25235d9d89a49a053cdb7615add8b0bf29b3d2cb1a24e023ecb05c8c2cf17db2d76e732a592600b03349483104714c6071206fb6ecc0024dfe3719e54862d2ba6f843c8b4b000e5b75e7828e08e938c918b5e262461b594059e2cd16cbd37ee25957fa02e814bdd0eaed45cfdd793e00b103b2cbc38297f2d8e0f98d7c262c4e8d54d49802df0a2067236db6fb4eec89122022903147d2e12960fe84b2872fd8caebc28101c005b42b51d4c0f997ad5e60839c78f4c0102698567ecdde744b67a365c1a653df3e2d3b5aafae2e9dcfbd5b2d021eea798179a710c56f1458ccbd912019c504db77ffb40634783e7e96d88b80a1770b4658c1a33f0878c3f0e960420263d7efa156c5eccc915a73fc730080264dbd58763d5d7d90a1d22f0ee32b8246de9d1cbf51fa2ce9a553fa3b04181ae1e02fc5edd260107efd57e8ac45e055d4271abd4b789261793e9f04d22c0215826a924b9fc5f749b115b5541168104d980cf284be688ac5b1a828608ac0412db9b7d7a865d22877ed9bf180f6045e17bd92f519c54b2a16b60fb9a4b0149d2153dfd87e8b67537047faf10f00ce3a8e72ab55478d6fe0f93e13d19809dbf7f4df5ac69c9ebe2b91a2682d6042adaf0b42a33c649c074839930b2c041b961198a7670aa52713f895411510e0f78a4ac6962954d03d34f3eb108742465606e3a040aab10ecb60ef4da436000cf6b1edbc19a9dc424d0ed7d634602a8d4f95ef15ab3e120210bc212595814a51806423bbde3fcac22752f18b880906792cb4cdd1c61d9889fd19726920373f0d549486542adf6c507dcb234a0219d72d34c3cb57f19fdd9bfb2a9a4011b8ed564a2ed38f6d11a1ad3c588b408840c0de40aa4dcf371d3442cfc68a04420cb31b9879d77bc20f08dfed344024d1d3fc33113a68ebe02b5395100400977debfcf0d46f46d0241e6831c9c0041cb03ce6394ce5846f444bc6a869802baec0b5f9204254f9fdbe1b1c4ab9013257539a51d229aaa479d2d5fd9880104ea0bc370b7f7679125094fc2420008be3a4aebc922cb514b5719ae9042804d3633a2593055baede1073459d2c8025d30fe2edf201152fdce1eca009a5829d484ba42afd63afeb44c1f2324d000acee998dcc27cc359db8f2110055680448835fbdeed59a3419c5e8d15333f02b1f9abbd9b051a0dcf846f1b609a180abc90bc2d179c9f6444180a101456008c1bab67898b61e59d12ccad480684040caee18e26eef29fa2536de182a740001bfd791e6a8726aa4635f14ef19f110cc9be9068e79ce1e75ea36fdf6ca83d4f866042217d980d9d58404ac06b404d2cd443e81d1403f244aa3babe35b029d602c2f34539b94c655a2bc731ac8131a9d24562e04fa4a5891cc36780cc322fbf5e8be0287f932e1a307b79584028d309de1c2221bc08117c1d17bac1014a28b796299ec32829b79aead31ab8103e494736c48479808fd63596baafc0a7fe8afe68de62af337adb712fc6ac0325afbe709b4793b9594b6901c73620238986428d782545c076a1b8d7101f0108d23bab3313018162066385452ca4348b93e99e7c5150f86411640e9e1b008023f2dfd27b704615046b3a826
def recordsBlock65 : Nat := 0x115c0448ece70c0d00240123282dbebe2e11e9b42f3d485634b147303063f1901281a3171e4abba307940d507e10178d3404e95d120204590e2a5e402643b9516060cdc5c11224061ca81c0eedb47a8602b39213f30be2fb7b49304769ccda1012110957827baf48ce2166ce75c6d045a180c108af420e9e838ff48435424a04dcf128e113c18521d897bb34932d514055b8a64568d4a9339428799b7d44011bc64d7a0784d0c2176801d4250b3c3ce63edeab1ece55d858f1f4e029680008fd86c87cca1898abc7b0c4047b3f007fad588384eae401783becd2149560100315b05f6fed9dc675e5a6f89cab40a5ae67933399101e75b5ed743ae556051c6a820f1163b94e55f7f924802af048d077c15f11d1ec7237b4ccbc8a67810975f3c6a4874e564daf3334988ab809647bc38c05e1bde04a964f6e50552052f92a1adf799d0d93d430c4bf72aa044635b3c97d2e233092c517c3ff954019e186294f133114c0b77dbbc740acc1403b347e6990c07424f1e82baa85680210525821aa500c66bf14b80d02033024c95e073d667ac1ff130c7b40901a82996521aef39d345eab24606daa2cf80840c87e1bd98ec14a8f304dfbf54f8020d4312ac0e47ad207d40b1e6472b1020070fcee1501a72af2318897b053d80d4d068d25937ed62a68ca9f7f803c0082e0db41ce8726a1fc0d685d12054806cfe92c78efe1b1322f25f48eb32a50252631bedb2253ceb8cb157d6e5abe95c699bea97207a99411889f967e2cf408f815625a863fce245d96cb0b3c46e050aaff95a96ca82256cc791b913b3c1610414fa67af73a5076d338e56a53a04d7892919a711288b8fb81859caab100045150b7a91f47110bf5ddd777c54001292236f9cb0b2afbee8a420de101d02127ba6dc25037dfb59dacac69059d814e54c7779226ac5d60f4671eca48e40cde18e1fa27c218861a480d0a376740403560c49bc2d175c8c257b75dba5201095d0a7e1742406b45ebe1712111d80cf244e188cb5ae77799932c52380940890045ca1e4ed0ba8276b2a4f3847002fa6b7d5e74f1634ed458b2e8ee008029f643630e58d05440a480cbb89d29811ab73bcc7d628273dda5296b9e013008577b47d323df6550628321dbb84821cd0b3c1ea42cf3959db17f9ce2f2440256e64cecb88fcc0afc32415f2559c8a80aa3ee1a7c974dac9a9c15cafc90c0c90f110f9b638ac31e58a01161647e032e056bd490a0238e84e7c4a265240024c2e4a6e38fb4c226ffd5b280059c01028e175d391a1cc23e248df72cc8d408312c05ae79fb5b66a0a4e5fade796046af3a2e31127628575a89c05d22340225087f684e9455742d302a899a8898f30849ce65fe4bf253e04f737b808dc09c6c132d386f4331ef6b2cbf27c0300266aac03aa46899d42bbd4fbb1e232001726d0287a8e73c604620fe2ff59b87b6f84552c22ca0d46b140d59c22cd802adff7e2ffea31faea456ada2b166a043fdc50282ea557e32aa94c5d662520164df87cb06d47a32faf8849ca110101479b83545bd81f3bd4c34372e1acd1ae4d4458084ff0f2db2ca92629984a80417aaa9772c0179f461cd148c4221402529243bb907a76a95736355ada927810b1b52efce6355fda1af344b818940046528349930c22969c72875d5743860431981c6b6abac9a3fddbeccdf025802541f160359be8ab0d26cfb277b00400d645bb5ba9833de0c5f3d192382ccc7e0960ddf841d44a7570e37463d14be080950769e84f1a16f632e785838
def recordsBlock66 : Nat := 0x53e02749bc473372708a26ca2dd0469b5005324b70d886ca4db5312d3cf90814c0148589328d54345c22647d581a6a9cc06768c349641f82c462dd09db0a052e0491e9b68eefbaa736be62af034028b0154d42d8134cc365027ac0fe05c5a7869619cf12d212c6a65d154a44951f6008237218990f2628b000acc9e9ed4e005258a722b0677207e0c285b508a28f023b4ccf662fc245ff49379b8dea9468685ee64d2cf53e053c23b88318cca243cb066b381fa2902673cd23fa03e51400191993e965ec897f529f5a3006a6d00327c5c2e251d1a5e6a044688fb9340134f480dfff5cff5a33269840ce6d3969b7ded4da3c0886115c377a23af69a04a4191b184bb19f5aad3fefc407b4c2907ffd8b1e912f167aa159339bd936011811e55d1846a19da844f173c7c3f41154d7eb1ade62fa038eb4686b4769604386e2f40e4e5339fe35fa90e5426602408875cdc01474d606e599fcd993214840a199d278315761eb126857e809416c4bf3b68acf4227482f71fc0be4de04810e1cc5cff6ba492df5b48b661bc021a2f7c3ba9cf7233cecb409fd893881036893071f5d6da72f84ce43f909c806ec0b74f3e099167bcbb44ca7b069a0a5c8be660da7d93f996a6c9cb841c4025f5661d8fe814ee979c887b13613701380eb2607884ebdc0294624426ad280807956766d9495507d1fe67ac704be07751b771562e32dd32cb24348fea6101911430c8e1b87dcda826fce89492f00db48f167ea5867fcb1fd051d23ed24148f4f07061019988bf356bc07ec4c604ff8d7a844ce183b36648197a9219a0d0c0d0ee114cd9eff0c11b77c4f5a4114e1a6f4fce524ef0a8f59e8e21c85089e0ec29b90165f3f338c7b5f5674c0136351f5c6fc79ef4aed2d02dad72c20237b06bf36f8aa27cd2c0eb3aca32e08c991fde851b9ab356762eff8648b8812406acc4ab3b5a3bd371cdea675580040dbaa1697588bb83e2d5b99abb1f201b8d0ca273d57d7ae0bb9fd66e816201376282b4a9ce102d87f5b81b3d076408db6d0f6c510faa8d60297e2638580055b26f2e3735f7d1f6b01ab26862bf0530ebd527ff1649ca73427456695a3810fb86b5e37506a50ed885761abea0808f68a0782b51315a52b4da222ac03a0449a6bd7ce32fbc07f5e260dc342cc0214a97de70ca29f7257f331aca15a31acdf8fd9d5ff77ba464b8d41f69847009ef18f58999cf8f54c73cfb1df458e07078fa8c011782284c57278ec042c803b0c89fd49708584eb692d299cd16301579c199293e72b2056cffff0e98aec08b730c5bad99bf7971967271a2e578087eb28a9234c688d877316456422ba0e1f032e49ed5a1c5d986c2f1e7a8d90151172b9e366a9c24f69dd0c49e4af809690a22ce5e97cec99ca614ce682da04ab516e19e37f788006765caf30b450f01a4766e678976392cab38d9035a200015735556610ecb394378a08c420a000984290647a9da8a6c2e5f2db665b20477f7565949dcfd70b92480027cb430114340255638ecd339d7cb8edd02f981bab09e94ac1342d5970e36cc04cb703449a984790f1b67e8c69e99ab685ba0954537d43a50942fe75c72d59732db021dbcc0330dd9baa9c4d185a3f916b80858f08552a5119b90796032b4b2a240a1d4822234666ed9fc1f9fd989c5ac030bde08e0c0b78087fcac116ec7a8c0246450984d9fa20a467602449e5970012d2489ab4352d1d9580ad588d580cc0964e1b8f3dda7b137b713b35ae804a02bea3527359ca75651d577ca24b
def recordsBlock67 : Nat := 0x16d0045b2c9ec3028293349a998d58223bb0217de67b05d24120c098617225904e00aee0dd9e35a16ece03cd761a346d9c14a23186c16291a2979b7d93e9ca5da04076f323060f7cc6f4ca9d1b068b66052f879e8ff8b1b091d933c1b78cdb2810210b20194f148949810761668e23406d6379a01b6803b2b968d0e8e8e76a02649abd9cb97d765c5a1a3ae6aa3b401029c00f4b9b39c2d6e04ca8b661d9809c5b13b5a8ff05bb28932626f00ec800dc0e354cb1d3c2a0f018cd5c287620055383c00a06f96430dfab6ee175d42202ada702b98b40d9fe70744aab5b2028d4cd852643a1c502bb441ce62c54008d55eefae5b4e8e4ad32247e7896c60531f0ef6213738c4593fb6e37c0b620100ad43a234911f6b0dcc5f54431d600a16e9cd2cb1053f65ba10c5645c3940a78b126a9a6b397ff8fcd125a8a75604da6807dee2ee625f4234def3fcb610245d8653a4dc45b5e9127da8ab54238110e762baffc9d2bfa9f13b9c804074084457a45113a736733658aeb3896c03526a606b91e2764b3ce9063488eb5f0231d957e728eed7d6b3f892f8391d301d5014d99efad8807ac2b84ca500df8040f79baa19ae21c91e8c77d2a656bc046425ab58c5e7e909c8cf54097e15f02b1ab875b138c184f03bd84a2a05ae813ddfed5c1cf83f2246763922fb8e8c0805d8f755cd2bb94a37438d929b6b804ad9ac85ca4446e62160203e2e43a11595a4578c513ee8220bcf88c19d00a8289800ae58ff1e8ab2bc8974e9c4e800868efc4bed8704a2cb9af93315d6b608bb053c8b3b73a4e561afb37f9639e0302b3a16d7c84f6cedc357c6c019ce84b83343fd8fe848a165cce5af8c6d6800dce59b805fba05ddf3d592a51073601127c672ccdf1abc97555d48eb9b590221a8c0f0885367bd6b9d96ea3693f8095477dd9cd6f9dfbb5782b3b8cd8f4145c4b4e79cf1c38d0ec0ef24f64340041ba741a1ae5867db41ec953fd9212038d8d600af469d4239b70b7191a0320719649c6b269b048bdc6298791f5fb414e0f37130a1071487a779fb64cc40e1a6c3bfa777259cb48a4ac224e2c0b10246059765ffac7197b554b0d785b401a803010755528b764a0d5faf42cca101027b6835bdd9f49fb8eb237c0f96b00a2fb25bdbdc9650105cb95520692860257b25d1c68a7b96fcf97a6c26c01981174d732b717f93047de06595540a1406bcd705c340e821c99c6ccf04ac502050c82099f4eda0130453d460f83087052e00330a70ebe2e90cadebe3a0dab880080f5dbe35bd426db25f40f8e6d58056288d8665e035112c32ef31f3c4f00b4c1d729fdc32d238211a30640c27602af35b7c532a82596f16536ca4213d032e3470a4a1b1ad2a7ed0b7d87a89ec0e4f92e6048e0081efc4bd2d4f5e4f204b0571c3694d1662db917ab7f13b550f00979ab0b8a2b19162768d2b40daa0003abfdb93a6eba759a6a72ed52c9cc3e9c6d12323f3e465ab910ce35545240453c3d0b319ba6f7f3044940068b53025703eaf8b5c303ae75c7d0866681281149eebed7dc62b7b56f4c78affe3283dd23b71d5ddef0c73ced85f83f252c05542fa2b18f0f7c80cebeca5fa0087150d635590b5e5d9e0e4bd5a59739480104e36c7d46c219c54c974b2fa14a4409eb1022892f24c11bd37e37016c3ce02650d22d6c6145614af9ab7c725b52044f4c939cf5bee2ed5aad072fdc0dd010a2210643700ab416a136d6e6b6d4408305e04906385f8fe45e763e3e4c6c021a5e92ffdba0b54b08fd5376b6
def recordsBlock68 : Nat := 0x4ae06bac397da209a120368ea3225df0bf0134c898cd1a8df8cc3364501a7f9fa8100f5f0303d868a72a142804cf08fd00a6a83eaafcbd47c6d080f48fbb07e6089ed993905c9c36fa92a8b90c803f202819ebb3c9e942f0f1f18fc34fe1f882c1fcda2bb172fbeebafa72dfb3cfc004962328c3638a3b065029de36a96fe028e73ae6513a1087677d29216dd3ee0213289a2db2dbce19696ed9726a1f6811de93e05ebcf497807ad502c2cedf90c6a9a566fc67ca248d7db027b327d60081fdfbe2f1dd609bcad09e81053ea22969f6b9b1e7466a763be33c0360fe811121eaa2758ecf4f609fad54570fa4114d82dbc83d3149ce9d89e8ca14042041e516d8b8ba2246a435438859a01901a77ec6d48c73e2c8eeeb0e5e7b5be8103759487fe8cbac4becbe3c4c248500682eb8f7ce64d7e6b9cff97cc236f8040024a3c42ee8872d2204708dcb2c1020788a285823a4c77f2bc992d469f3808c9e6eacf9e52e11e928d165bcc3b8087c556e3ac906de07049f2bba2f6f60403de614c9651056eb562d09f7ab7a023ef592d616b903b572de38d8a71f2012b31aa373c4e1f635e9cf39747ade40a72c7f4d24f02f1fb8fc872adfe7c404babbdae9ba69355c0e59145d483e102196c43a26258ef4ad4da3b0b9a012808104150233dc776b970bffcc474f800816410762f821210f735702cd9c7be0448d5d74eb94989088d1a56621301505403a5c9d629a714fd8b5cbd58fdbc015d0fbc969a438bd82d685a5658addc08453e7a66e70c91a2ae203f3dd27b8040fc921a833ac41817cef134e903db02c230d618a545c92e39748c8da49ed002bd0abfbc6eb29f9d08612847189743d20d3e632f96286a6478a8d6ce47b200e96609e7f1a68a74488c81fe5c3d8021e5102595df4d9ff1221ba97bf143829adcbc3b0ad9b9f9f7327a926b40cc06337db640ccdb585849ee9413a444c052c0ee6590b8ca3c79555b60e56080123333c0340c4b2b6d85333fffc090a00b378e2d9dd01dabf5d01caea066dd8044dd0ab111115e3a99c8951723040c1c1d2d8a816e7b0258551820a2ad0250251cd06d314026540cd20d2a2de1eb0205452b4c1e4ac0a948b2444bec0f54080cf56f27072ab9d2f8813c47c16ea204767944138d75f7f1e07cb42b602201b758be8263b6dc7be9c40a42cb10501569a75457bebc1f6e6454524256dd00873113d2a5ca1ebeb2ae01951156e60406eb9380e4bfc1daae5d45b8513d0026894be1f3735fa98f8d26fe4955b9015b8ad75509994bf157f6666f010f380819658fb6f69f67098677682ee76e2046d658328a90a5537cd01dd2cb3b700201588dc9582b6bfb6bb156e69f11b1b84c46c55c7c6b87cc47f4dd500adbc0af033c20b817c74d3bb5064d4996dc2a08f32a6207ebf5f88757b03d5eb6d006b931afcc440fadccaf6c69f861e38048df757e60b3884e9506d814c1e459d29291c22972162b5e1441d4818c78a0481df8846726eebf257058b737bb6c029973b5b7bb2c6ed20b1274e6a2a620116db851c6fecec7f5ba312e0a44f080a4263c3d39756fc7145468ed3ee06a09831826304804692c6a5c1305cab6b020fbb6ae9343258812cd7a07ac79d39a4c1df3b0d5607f40709c07904e2da815f3c502fa63e9af5e48d0ed606a74c0b62a3f24024d91eb92a778bdfc4b690284d4dc993b17d0ac2b00e9ebb93458e8002de75cf2d9efafb4afcd72d4ef408a66aba93b84063887d82392f6858604c7c5e82ac5df8b9d76dfee43a4
def recordsBlock69 : Nat := 0x85c028b94e4f07d727d66f37c3041ff42d0206fc7a3bf4882fcffcbc3be0580738a5dce8a19560404712fcc1ed0e72e6c540cf1b46009aba07018eb76bf8c0fc046933ff00c55de6b28236a2091b42a015e86310fbe9f93785702b1f59c849011fe18040937caecf4b3db1ac57ae680a2745c851ce0f098fd37252ae7e84e04c623a8b9577f84b5b35d0ebb61b990249f481d71f067aa1ac1ad340fe97480bba44abcdbd67707a85e21359a6e60027d417ee2e4809d77de778d880172e011b63b77d55bf4c121ede9de2f1b967b0884fe24c2c0be9428e7bfc6202110134de28e7d898e692c30510d41ddb3810538da8dd06e20f1a7ac106b6005902c8ecdcba2c319092f0a50889ca9420032b5ffd6305b0906e655d5515c6a0f814b9e7a08a6bbc2edc62d5104126e5406a3698ec11916a691a60f12b40e83a03232539f6d27348ca1c6b6815fd41c0d098b261b01cfa85e68d456b85888580dcd91580f27d28c51f7a0961b02e500971025001676b27f07ae17c595c83402bc8f9925a83dfa7a5bd33d64d4419016fa1f8c19e3f3ccde9ea2f7abf873811070282232f4261f08c62f456e906009aa96ead32b5e28d588d7988959726047c5c9b3ee80a6fa753747dd13eb920240a9210f7307ab49ec341e09a7dc88a2978ec3e349fb9b0e78f6fd6100274170489fdf1a286f0224e5a4e5824828049ee8697d0fd4866d783ce3b3a11130252739bee1581fdd44a41f5c8565c8011e5a617486ca65d7a4fbe09219504808382eee820c3d9bec502a519d56822047f0f47126479f6d9ed022591d4b8f02c00af848fb3fa51c0877e5165e0a600275760c696454011afddc56f012e383cb5f7ca3b46d90e3975bdc3a27171a12504849800f049421cbacc50464b8c0207b8bc7eaf4dd2eefe194c43f53fe0105cafa73fa16e0e4d8f4898f3887040459f05f470bc20a0a35dafec76e81605857eeb9571253bd10cc60e0ef8b8b02b1baddcfab97565e50b4076040dc50101c3839faec29892fe15f95b1cae2408d4b1f9dacc55ea52edb0c8df8f710020ed1c8aa08f704ec0d953d26ca2cb02313c95b5dd0ced25e878c39c4d9c2008cf932af6df9a2b3e8768b464d0a0c0636ea945f37ef485f69e5e432f204a0568afc225fed00093d87ab8706a14f04248a13586182433c3869c281425c381433ab9552044a38801982c05c0c200092ea5523b512e8585446e3884e85241a40c7c037d811685a6701a262c71ce02b892fe4fb258ab6fbfb8add2fc81a82d0da598ed096c33aa9aaecfe3b10140a4211785e071dee73487bde801170c05583704ad8ad5ea33656c0883e4b850206f4ef7609f4445cd34a9b02260620143495de0a433284b35931cc1422e10049797597e4d21202c016e790b26800024dbe1a2694332196b54752c7b8b830f3f8d9050c2d8036e699626855edc10036b6f456ebb1755868bf30c8592e043e602541df60ce8b5647fecb24dc7f805268a5a42582351b63e707298fb3fb01025f65e8bd8ae22d319ebf6e8bcbe810ab53e79c239b46c552d582ebe454034242c708d72ed4dcb9de21efa0e5c00abe0d7cfd5137ae8b1abb8c4b7f3fa02791d45173d0de4d4fb43c29c1f101014733a3da321ff7c20a1ab9b9b06e007e3a329e963d4f7f1ef09542c2ca66c061c7ce3f0af409b7a735931afd83f8017d2e7a7c5ce48524a367e164a51af0127d9073c52e668c8a95f13955a080806c1f1ad4301c26a17fb4dd936c07ec05847b21f236654cc61e4074df4a
def recordsBlock70 : Nat := 0x8da054c5c39bb9a821405c1348c1a8897d02176b17b335a864e792c1478f3f5db3f4312be985bc77e16b30443248091ac04debe05b8ac3a342b790cae17ac8d403062902669ccdc3e8c72bbfcd33469025ebc76b371a541ed6247548e63dda812442a850b9c079bbcd3e538a2f119c0a555e2ce0a5595a627477965bac5d21c05a5e18ff77a27e87d3940b20a466011a933f42e84757976dd26fba62dda0186e145ff787046d59e36c94b4951903d649df7fa709a4bf6586a73c6af7661ee8d4a700d1cb1c4f41d0b047692111c0637d7c16a57b2531b51cf9bf55d9013af6aca96004b3d4eceb02fa13eec468c1620850b6f03461adfea279203fa047ce565835b8d0bdb273410461e214022af6ff5fa51839538d95a8b1d85d800983ee0ba26cbf35c455c8a11634b0c16cf527e58dfd8bb15fab1caaf7e00e081da7ba74ade2727967a97a7261baf016737db0b6f5af4d4ace50b9c765d7011169dd6697afcaf7d29cb7d444117405d333a11b39f2504c20c20f981252c047869d942df95b7f6f1f00f7cf345c027b5f744870606d482ec68231305d68114bf7e34d2d61f1f3d50dbe6c51168065344b98beffdaaf6db1d80ed01758345f04ceb08c941ec8e96940d0b9bab7d51d2d8d59954de26644f8fb2d722b8a5fc27151f78657d6686c85d6a9d158152e480062cf378a5501de4ca52e8aa0524904fe865c53e4a3f1850dc9245402054b1a88a646fc9176be07265e5d5010b03b72fc442def5d8ef1f7d54ca340c099adf436ad130fe1340df73cf7522400a2726a21cfe4282c13fbb4f94510189a85cc5f0c537620940a9c3715d410d7e10f888efbcb2a425dc9f5a92e9c0221cb2e82c75a71ecd3ec2ea66689c311443018556a99565590509481fba60286dae81383c56bdf0fad97fda343a814db87ec86e4bb970e4f86a22f64b5804df0b07bf3efb614bc143ade9e210604fc5d1e753c18a26cdda69cd3e3ba5024282754d5e34ad87f1ba589ca5225009f8a6d3c5e80e228afef9df8e0d125684fe6cae7eb753199b64a0f0c268900607dd565b6265ffe327781deb87447038817afdcb0890a2f47300514a0dd20103be6bd56d2cbca0463705ff0b2e8c08fdf6c9c8f80361ae4faf3d9c0c560032988eaa7f14e762dcbb7740d6b444011f684cffedf12220aba31eb4c4a2180b9874963de4c21c84634ebd75ad108081a7725b3e32a52bb2433fefeae00e029025d95e9fdafd49de5f7f4da5ba20c18407332c344c4914d78e138fc01f8286e0b9713ca938f8e1379d0ba0ae841045d5adb798048bca58785dd6a287e046072f6e1db15257d884652f08143e053d2ce6c03531891762f03d5960a1e8146b13a90fce8fbfae754a65945ee80067c6980cee2320478077afe874b73ef81eb01ec07aae31fe39a22c986c4e1130a111b2bed6a6f4fe4135be8acdcf004930a0183d0df56298d0a4c09750e400a24e3258c989f2ce4b01adf0ee87004114c1447aad9355de81159cb50b9d0202d8f6452a6065527f717986c75ce0089e28cea4a076655919fc535c3095c09b6fd5db1a2c1fea8eead11298203204fa54a9ce46b2e64785a55c19c7435141b7efdba4172f41f0c3d975d7121a0117c46bfc4977952cb712029e7f50cc0a980e266e70d1b0882705e38c265ac04a2246ce877e1a0008610978a852dc1eb85f1fa923069feeed1679c94d2188a1bd473340f5def2f26cf1ea1a750c0058f8746ab48a2a832681d429b4285e042a0546e317eec42c3e2a158984
def recordsBlock71 : Nat := 0x95005391e157f2b1e65109696dfda8142f02490dfac541c3f166223041fa3c18587229c4a4eba87b367bb92eb9bffd29c05798e425f270708a6d23d64d4921e004658499d41c0bcce3f48501d10d4a6036d7ac70aecb64254f44ec6621880a8209c6797dce46a34ee83f90f564097c40d800d4d52a90aa14c1904b97acd963423c13e96613917ccb17baa5c3956e02371549ff9da20922f350ab11d2a518117f465182bd6e71703bff43760d28800a61bb83cfcfa21de5e26774d929426753ecb0dc966f9dba7592e486be828001787672645038ca3ad042e31e324f81101162ce6bf14af57624491bc752780e486f83feb92a08a7b26c910cd693a028f6793133c0bd665e5dbe7b08d1740252c88f3d11e54d2cd22d5c52e78a3028d9f995e2556766dbcaa114d86526c09588d2f857ed270019fe17d5d0600804cbfa1a0eb6911d6c2dd4ddb0d2207020d550ddaf4cff22eb0efbb6eaea4c80ac30827b40f1eea6293e0f3333421406a67dc03c9c3264ecdbecfb3e2c09a04014d8e1d41e9822e0ed372e4a86ce0203a554307c08b95d9ea96d18a385380ab7efa118e6f164a7f8e36774f925c0826037cc6a43a0bca8d3298cf623a81a7889b37de5338534fa4a6048d24960575cfb011d7e50fd7eb21ed949ba4a81b69a9d29e11c8b6bf2572d2e3052500a26b09b8593cd80860e5b3930b378c080c16957bec0c57137857aa9244bc50114ed648981714321c7897f1bb824881a4f77dc747b05df7e5b39975fc2f1014e2d8144317dabcaeb4403b528e91e04084ed5939492b34967a8d6a5dc48e02b3cbaed40d50f43067202fa77635980390c494de4500d1c8c1717065552300196852cbbc95a40bc4b488563a0916008dca0f33a9c596eea3b9cfd8fa48a0233baa943e697bfb6b7353b81bdde1811cff95b3fcc3074218b58a9b745224081b2021aa7bf483c497e37bccee910065bb6368ac7857dc1557785ccbabc2020189dc32c67bdaa4736bd36e48b8b8a81bedea9a7f5e4478ba9b45e19af0404993904035f2ac14a74a12713ca5d60448cef3187cdc6744f21cb9733542c020a3f9b273c2a6ca2e0dc7079a92420133e570103b6ebdf0f97249426c4dcc59ebc95e8a491fb6feaf60a6ef0e1f805380f9bcad4766aca4349140d38483035358dc3422e64f35f459bf720f804142666e878e81f85d1f584a94e34ef00fa5b7b66bab6d4d4f2546776ee7600c029d91941337c91dbd52fc9c60eb14c2b679c460d83871f3122edaf6eaaddf811e4116c0e50c9b5b515efc88a9a74874886097ff73cf957992e25738e577c0a27d8191e4e808786e9d26b3f2847f020c9c630a42b7625a65baca323423f0a5d4cd5255a71dc7962150f5c2f51f4040d2aead30918f8e54c1b202dd88f8092c475ad3c05505f9dafeffddb4bbd4345fe6a71fdeef862309ed7d526dde0d860effd9ed6a50df1de45e14f8aeec002bf7d2e0e30eb093af7269037d7740522dad42463a62efe32b6fefa6147702a2651bf77351755e42f82f75a6d3381035f321715fda38470c0723bafc34805978fd1dde153c47885c9a9c81f772056a7af52b29e6a76b14cfd031bc47402685e9b8020c1d8c7c470a1e422a39811c861946effca3d3014f9e65ec51c808d2a15fb0dcdaf6379f853731688e204f6158f82236521d2defd39475fbb804301099fae9d9df8bd41adc2d9f5b58113d00e2a1a0aa2078a1458f48a2edcd092e15c2f0e918e5c0f5dc7e0c08dc0745d30f1f2ab26d79d198615263
def recordsBlock72 : Nat := 0x29402b6276a3eaa3127fa1f83aa450abd8022f979a5baa9c97f0533539822aa6f010379aed2186edaa26775714e3f470c14829a3a1bac6574468bb2d3479b7ae04358cff8e8a808f37a35d78ceef4dc149f625752f075bbd8ed906d1f17deb011da71c44aaf777a0694ee21591ef5406ddc9c3e2defde313b6ef31d4ec9b4df5e6301339e6f3ea46baffe529b4d9025152857b154846d6fecb1cf77426c01254ccf8707105dbc0873c8de22cc380016d2ed9289a27211abccfa9c0a69e00353594065f02d9e83ac149176c0d9001a2b0f8d5190a9efe7926be68b5ea01386d5159cb55cc26aebd455330c270093cc837bc81ae07c339a79dafe37a60438fd4cc3057c092ed7640eabb34d629bb55bafb2448267163f87f892aa6a811622104c52a27edf2cbd06cd775350054faa7dd1a6534608e800cf84d239e0a492906c8c3c04474780e10f198210021dc54be0f1f1fa69bc4689f5bdde9011c3809a07db643a8c65909bfe0d3440536a0597f90ac9a564b06a3fdb29a0042f88ba107bd7cab6e3e53afe4ebd102526318522d5e05d13a8a904d7895800b1a3020d411dc5b8237c537b7d841009042d1228faf1c468785016acc699a02c6fc8d9b52f611055ad83d3d1821206bff942778c450beadd9c7e6df59418208c44b51d433fbdefeb471b13653301449b91a3fcd371a4458865e35e8d3804378da1e9a70bbdf9a9bbed3a371b7025fabe8ea109384cc518d564bbd0cd088114092b958c0619caa005c353d32415dcad783e7dfe43f7ab585e9e1b7a004cd17a6be655a1ee2bf1d87f6a24c70405cd954742a3427889bc6af7ecde7802ea4afb1a70d3ea3c44d0d88c68a843db3593484496c47712626de636379cfe786c73cb72ce566f0af8667deb3c302192779b3eac880c3a5dc205b138958105526e8f5b994d89c5e95b7589849414fa048b4f08a23eff69c93ddf5c984040c9f91696462b2580b981ac74a1b8021847336eeb359392bd4be1c5372608094e660c904cf88e62839238e81001c50bc85ca959bcd67d09475bcd44410e08278b8370b2ee25a228e642c917bcd0d1b0039043e2bb651095f3a14f8a5f81254d2c6195bcddc0ea6076ba3212f814bffbce506faa3e119d67b5cad297a06705e47a5a3a68d82564a8516d121401abf0a95777fa93359db49078da25e01209f939bbdd267c2f41b6d867792ec140cb3683a79bc4c2c4ef71e1fd579804661e5cd25031529aa8216040674b90275b7ff52a72039a8c3e45646ee012812c95ba9262b7939b6a2023395f6f2c5415b6be7860ac3f9a0679eea0337942ae5f26524885ed159989c8eaf7a4b6020aaf781080e7e8094da02f5b049460144655b915ff731dbd12c16c8f712d415d8c66f21a074a0fa100503ac3096828134f7a167a282a4d8d2b9b1a41bc90075856a7b43769c71a5953262b15e407934dada7cf865b62ef720772ff92c44e5829e76ade61f32e7e8fdf35809600541b3fa9237c6e7bbbbf182f7704af020a79cc989b2759438888e704db5e381438c530dcd852f1dc9f1b84b3340840ac700e46b3da47339df49490a4a95a0a230016e691de2dbec54ab4faa24ac0101d00d9d9aa2fcb965c191896226801009e4a52eeef38dfbfbedfde81d2a808d5c2d14499a936bdc3a43ba99c67004a005244cad50c0518dc417f10918f028a4456db9152b506a633882f7a858805e1215f6fa7ef126c380ecc40212a4048d461719f304d83f524ce39750860027413055ea387e92f5e6395d1b3
def recordsBlock73 : Nat := 0xa2e0402299391098dace7ef9987bcc23620233e0b0b19e13d6f08c7390ce9528b01000e0d0a1c362459d6df0776f96fb091227e0f54d4091ae7dbdda0516d7d60471dc9453342261898c4b690812513028649d5f579c7194ef20c11060f2010114847fb718d69bb98ec13cac30944808df3be580454908c08217c509d2a2204c4c8ea3dd77fb0357e82af5f7547e0240bd29aca4fd75ccb1df1f9cb9288008e9fe3c23f778f691ec48bf514efa800103162d375c6713c5ea165685f7d200bab7a42330978a8178d34fd0b021c0017adf6cbb8bc33e0eea4aa6281a868141b97356e08dacb5fe9f24a1ac8da808bf665c441ff421a3e5a4752c9b7d00467408d58b4141ce66a85ec9f8a00701a838e2c36119f005198a37aea3897010b9d1dcc1cb4180988717540b4942c09821e40e9b40d6ff916d82c9084a14069a80b9f660a43e476aa88c8ed8a7a0210b575a08f147dd8bb2c64f2752848140108307acc8c4124edc5e2da014200a77613c846cb70c787dbae299d6b4c3ef89797e6f4a0328aa6b7e9ce33be71530033d747f2d1fad164c32a985a82808115fe08d810da6c98a61929424040087e95260c43b704a40717babf26388493fa57773e248ab2f426ad0f4b60e502148cd635fd9639334b0b7cc2f85f3012b1faa4c8cb78dfb950226987480940a0b08215130adb2ccdf627fa4f6a06036a18e862e89a49cd6c9e3a66c4be514bc7e99c49dd88caf0be1608df8a808102ac60cf963ea4e9c964e4b610940008cf53fe15aeea2e6d2453c5f6157c80298855cbe77af319184006d0f194fe026bfb661c42db646246abc33663df1802203250527c62c4710f02517062f8801a0989ab43275bc0f07a1bea9189f600fe27fdd40c9f41f050881fd26bbe10230ec81cd005487cc714081f5c5a7c8155d82d5bcd46d3a9b277ffd341d3e00827651271dc39db577ce4b936417c004011e93e560956b00d20b09e9a44f60110d71c8180437c61ec32326a2a84e86aeb4dbe255971bdb8c5c2367fc6f7c69e3d899468c1e9e3586d2f35df6104043f928b1c5a436b7a61dc7bb10130b0e04c53d0dbdbdbfe093d3781970069010f8bcab2e5ae5c532a25de4f8d81c4110284b6ff0374710bfd994c9b549e6074c3777a3eb7ad053123d9f402b069027847fb1deced271551ef43397da79071a506426b5b5dce190c2b7add613c435fd9e45d24495b0a35299bff5387d4049bc800cf0d8325d009f48f398120704014d97e21f524cf0e3e4cf87f9a78034a1fc10c132f0f5b697f39a232500808ea174ff6c39003a64b5f46b23a24b006ecf18ad3660c60cc0313e5db305f01a1537e1e430d6b4e431e7d685adef030838abba787fdf5ee69b826de5ef7418a9cc07fff97e29001a450776d77b85a2654f33dadbf1c72298643a73fbdb1c0da316ed61e230628b1c76c6435ed2d9c6015880d40439ed5131cc6aed3a86c632317893b948e53874f56092c86a356fe67006c63fc8334318add1644e90203dfd2aebe749a54efa04ceaa399b022fd83e92f500d870bb7be61ae987ec0a919c111f122bc97ff9c87c9dd29cc0379ebabc6732038fa0af9bba6154e502080aac19ba76818909c6ae19f35ec81602c0ce719ef75e6580a380b80225c090b51611cf0116544124c6d88586640482e32688ee8c188e871b6a883942f02115ee517c39acbf336922d2de80e081194c449adaeeffe2c423941f94138008405ee820e8abad63acf36945a80100676df5708b94111cf5dc44a60e0
def recordsBlock74 : Nat := 0xa9a04deb44ccdadee7fb8abdd4ea48eb910277ac07ddf23ae9ca47a74ccdb8aa6018686be92c45e43d46af7f75b8d552c50b059184f01d3e4f1cdb02eb628a9404f60bc7f2418611af68b904d6b7549025a8edabaac8f6abf84ff449e12cd4813d2e9ff2e75171677401bc1848223c0ad71c6dc959504ea367cf4c618d02c04c945ac2c8ee854214511c9a4395450204bcc80bf3091bf506dd7d954b5fe8121a195e757279bf7f651f14e7e150e08053473853e0b3b5dbad8c71ae8a841e0a396f5b94c54493bcaf8df2cabfc3312d4d684b03c483c15f56c09545fd810be3136fb0ea53b294aff04fac4850089ee58adb19be990a1f3beb5576144042646d37bf7f30b7c70eef4ecbc540019ffd8d30b055b1539e88592c0b27100b9cda3573e15d30b65bfe82d060348046420b0295ada2c3afe2b48e7df7f40a3a5adfc715738c7127109415b353e021c4aa6c28aeb49d9fb32f89e6bdfc808897367e9a796319818989ef4f801006899c2b30856ebfd71eb744d7aa16804e65d9b4fa4411d614cb5f510bbbf83440ea677fb5cb0ef7ddaf2d31bc29d8107a12724f8515a591c1c41abd6d4e8054a976fa972ab313f6704c38adca72043dcf81f784735845dac052a82953804861b42c68f7c5f6ba114704c4f81a8156c84bc91c60b749943dafa91e94dc09dbd14da5f64da1f17f62c1652c4bc0ab9372c89f778ebe43617b86921bf70203e67d2ee2b6936d24eb3dcc98dfb0712660a8661fdcaf7902c4e5c36d4d0083aa57a75c4087d3e0bd2e9fdca2fe040d6f383be68ff7a486fd682b6fbf5021a0154ae630ba6c20b1e53030ba990785c6c5832f8b969cdeda9bf5da54c43d3ba03b2102d96a4beca182175f7e81e8901d9ade39e52375e1c8f1b6152f01bf3fc0beaf94d5c71a0426d663297015d53d518141288654cf9ab1da054b40862b49dc64e8a32ac1ac5f3c428a3c046cd4d7f455e87536a1f302556952c0288fbb52757b4cf7516cd4fb685df9c0c305e7dc93f413a6e88bd5f03789a8a42706c29a26d67b5864fe733d1804a04e5f5b2b5d417bc14ee9803b27900602a04cdd2dd7873e51908ed680eb8038108b6b361ee34a5dc94a53f4bb394a80863dd45f532739e54faa806c824c7a04786a1abd3b082c4acf41feb742bf202285ef8b608fda1fd84db1c121711300d9ad15318e9bb5f856d55dcf2848f814ae02c234a8e39ad1315a2bfcc0a50055a7815a810f8373858cdeb467f5270115a6b305c7d48617769e092fe80d5828571634a7fb3520ecc6635d684efc405658641aff91fc45f346a98fb0076a053bf2d11ffe1c5154a78aef4e39525026a2e79b8ad861e4db2a25823c72920110c3afce0ebb16ebb9db73bcc9417c16fd9c47171d5d6d9120b0a371c887c02431eee938894292b8535de0a95bf00026f537d5663ffdd1339cc116bd90e0013b09618a5a526de1269ebeb9f09740088b6a10f62c781bc1288fe4c0ca3e032ea6a36a282ad7b7ed7d20ab30106029cea633095a55f0ea4affd3b70a84811af42ae8d7b214acb9707a4c5e429c069bbe8f42194aa038c5d8367a717de7e87b89ec25c4ccd980174d96cc051c0294a843086fd76938138118f84319b015d928c98494aab99da5cb03dcf946c0914bc005e2bf8433ac46d27488d7dc04e7e684c2eefab8ea83d19d5a0914c02874147452ff65b5e4d0012fbf35f69b28ea9377fc606c8ed345639f5ec3480a34984774478e41b6145e1c9ffa404049a132d1204ad4b4242543745d5
def recordsBlock75 : Nat := 0x1828056d1b01e2e0c85add3ddae1c7b86a90203f8d670264a9c11e33836ccf408582808ca88a7a2c3da199b9acf1a8960005446a038aaf07141bef293b2008afe04ee66aefe806309e48282156d4c57e0252e865f3e2a4cb09644a20939131a820eb924172b4b257cf0290070b9dc4405da7ef09938ee56459fb4527e842260ac2e953c65e14085d505da7ca7a25f045fda9555cde7f19130db7600e1e09815d58604cba36ea0888e129dde295e80010451e1ddf9eefe099c995b00b8241e965fe3013f9b00700193852eab8100f104efb9bc78c6d7536a9a1729c1838154563a5295906b070e74f02870c85809c54d78e0aa822dbfa6a743927203a043654ea402a2d63fcf7dbdff234025169e5a583f2624d8862237918b689098107ddab75e0a30a87e94c0d4b6af044141a7945c312bef9e4d9291932a406606810dab813b465270425c9c4c7ec100244157019a24ee967ace2de50e82ba814b4daf69342fcd7033f025ae3b703c1417841ce80b106a1aff379cffc581c1a20f64e4b30faf07fd10bc08a165720200109579525bc9a0add9299abdab8812733a34088e0e8cd6d79d48ecd95c0505c719d34f475718046529036c8298041cd4e2d14e33cbae4abd775d7e56f0211d19106fb6edaf29870b22fdd05381534293f87682a34cea386bc2814084096a6ae4bc32b68d0391c3119a50adc06286b02123755c0f9360df8d6be635052b770cb598bab2d3809cde042ae06810022f5031ae6ba9128f03d7f1855b008493ad2037d7184c2edf6fee727818ec34e6b3719ebf3ab0a883e6724d56a02c13dc0d5179c09f6cf5175ca13e05800635d169be453e3de53ad86e6df02802846924f8278b4883ee842d83d981200c8666b5079dd52f2626bfcb102566034b111eaed01b602f36cf290f9f8128129768697d679e0436762f3c36281c408efaa5e0798387149396841fb5d8105e442fcf5e3d406b26e2fd70a4295640208beeef6eef8aec27a9c77eff49859a007db3f3a4e141f9c891015cc049f8068112b8c5e3baf404b8a00c65f980e04c8d96dfc617cda81d350c096bb0808394b9c5175dd6f3a1f351035eade030142a3219b8790c9a045a677d484d584140cbb28095940e373da9ba63da0ac0041a0585707b5d13826d7e01a8d455f05113243a7563a9b3e479e78e0b9aaf01075c620d0e6d27ed505c5c863af01408d9250a63f23aeff51f122b4ae2ab804384f04e8462440eaa874d4347e1a9053f8529f86400ad07fc5320db6b2ad8136b1d1b1ba56f54e30b9d0bb531568061bad318c096c075a678a69bcb980808a3fdabd5b6ab60d40c02373a3855801bf9a0b34345ccf1dab405408f9aab80ac20af60f3717a21b3a3184065700c0ac2d1f627d4ffc5d84623fdb4beaaa040f2c0971b9702e14b55a0165122090037ad926040c316499a23cf65746010020f052426fe8935ef243170d949548003a60b62e42412baace3d5cacf5802035a2ca1be95b2bb8df2835a4ba630b0486d8168ed878fc485a4bc1909e9a581104b310b7219f00d49fbb58b282f440832b6ab704e39fbd3e64ce8f67e9340471e18d62cb1283c37800d90ae332f0503ba4e0d8e18cfd17b67c115ba2a80152a9effb709d987452b3b31c469384fc2e4ee7f6050191332ee85742393380401c5c9e46b5e4f7aae0915f42f0080278c3145fc3ed8c9190773345fc6000105201befd4a96390ba0f8b094c6ffc083dfc9a1f150cdd1d749c03361f7fc524157720b0abe768ec9abdbd945
def recordsBlock76 : Nat := 0x185402ea91b86e282896408ec5b1ccef5b7025ec3f8127f8835d398220ac015614922e2d4581c9a8a4801136f1fa9e70a00881b632470e17bcd0ddfe065c8029802c37c31199cdd4b52853421c68bc270484a035c14fe248b2df97508a20e130138c233d3df6b9ce5817c61b21b498414ca54c934c21cfe8d32785857c4b6404d6d4d3b662fbddf0dcecaf7dc3c2502002f6b8c4b64f19a8edece2f90612011b1ab6423c3edc513a7b642f38d6bc0260a95f88930713c6474cc13b358461e092c1fbbf4177644f8117a48e35ad84492481002ec4cff9a092abc0b061100be4ddc6b76aaf57400d8933f76d6ac06b8f3a4bf18f8b83bc7c77cf8fb8423474dac77390be661775e265e1bdc205a889923c32ef61e8a2d18cafd979a6018c6e124455beba2994133470c9d6a004812bb19e8025794f80b575c21a138050eba6c1f73de855593e3cacf0e5a7052c38f8c50898cc3274b50878712d30157c15640cb2f274a6d7de11946169408e6c53fb1f76f1b7bd8871bc5a4b48040a8c4492366141c6ed1b91c3b8c1f0514392f0fdee1bfc0155b4c853310201426b4fa6c72e6f1a62c4d0a49d168804cf39e9df67aa11e69a1c893376b42040001153db33f5bbacf3994716a0f005085dba97d3da91c2fa2452f0aaad00106c2fce54145aeb67d60a969d1d384081f04bd627c8c26f4325d1b4782b3e0a451952be5dac88c73d20a23114c1e04459a19c8e632c9c9a367fec6da2ce8118a4b29d3f53593059ea370e4996700a2ba55cac8e8fd223bb48512a5a4c204b8d9e39e2439b39ebb1f83533959b14c17df91c3a5699fc14600b72d860e87ace4f481492d5a822713349290d66401a05f66f8e5ab7108158df119518381ed25645b1cebde3b44ac0efae52087020565e7adf0dbff2c318d8363238318102b9795dd33390e017f44c8da44ff009523923bfea04aa246147c8f1c604a0439afdfb6ff6c102219d1c5c754c1b025591dc59bdb6ccb713f29363e660d0104a4ad6b24c3e0ba2382f8beaed65409e86f3c78c7496731c8a76ab560b2805034826195ba88b166bbd583a22202028703f52131295a3bd819c0e4b82ca011847fdd6fb462e3be821d19cbe564c0a3f57671b7b92d2724187b9422400e06f47695fbc90faf6167f527a60fc19024ca00af4d05671736125041530ac8811db8a4e90cc7dc1f284f53949f11ac0a62d9d60642edbcafc7c6159d22b2046a8310d9ca64633349698d709451b80518ac0aee87dfef291b550784ef2c7812805cdc9a184fff531d89b4651c0540db27dd4c3d2d9ace65678cba456b1c048530ce22f0ae0c546be6b366f4c180200e9f16f925a4a3ce0f2b408fe2c68105b42eb876c64d2081515067fcd63014648bfcdacddb514d7a6ec97e6f82e044f84f72f11d2f13b25398c67dcc160f879deed6bbe4e86375185e8dccac48032b0557accd0eb603d11b44efd43950cd6e5721b4d7c4c06b3eca6c8937e43419bc865fc5e6f49b4a3db355105870228493f3f875e2db1a8aca0948a13600b61d820833c3af820582019c370fa83702fd7f00bed32332a35669faa619e044fe3c88853791d4c1603980c75033021f65d9b240ae00acf111fa2e5584e00d37cf32700c1317cc7833b92fbd6180c9addbe1559c87483386a706cc2b0a280e35fd2b97ff4a39349852b5315841a3e7cdc190a244cb99d8e4b8876e0a8107a856ec565326be60c52264a116080de4e7ca9c1805bd4d460ce178a48420454acd3b3d121b96b7e2553dff7
def recordsBlock77 : Nat := 0x7d42d3e393135a7c9f1a2b9b82afe375f20288d27919eb00b63b32d433907faa581509c7c314574639794fc6e098a97c408b5b626e6f66de0abea2ef0a10e65c06e936ee30c199a5b8a1a0be631e5f00d82f8d17e836b88b286a9534fb2623881c565e96455339573e240a012db118082a9c619017595121bdcbd591506543d27306b5f293615ac9533ec0006c450213ce579ee067da53b670a51069e22029161d2453700b7f10c056c5be117ac016407f4677dabed0532888cc4c1886b6632a5f6f372166aa0e6c87f3b9c42000495aba65ee9e4938f40fd1b18e2081417f86d4f6fe69b7e59dec8de557a00aa230409a27dc97aad4142adbea42804169bf8476f3f103f132848b07b5e7020ec17aeda4ba7597d084b1a81caf300bb12f3a212bbaebe71eda1549c48500aff5558ee1cc022e9a39a45bd0b8802a346628cd0d1cc5ea9a49e379d8c3f0138cf0b0d07d5a0f6a428525390e1f011bfbea9a905984b216737bd3f303f006a8c5e0e4c4e72942621e38998187a02742950b0db6747a3b49db2d56a5e1369474700884fb754f3ff8d426e2a5d81031726d8af987f4956b105b9b5b0f008db42d80cf05d34db213cc6de998760533aa756cddca0036530f5c41c65df0289e1233b033ebfcf5bab24110820e0d18da04c1147a961f68b0330573977408b0b5f1f3d3724ca00ac9c98950bb80434805104eb52b0a5e6fbf07d595db0228ad58c8951f806c09d336035ee1d0d01ba7d0fa9d3227a79968bd34e176409bab85b99431da0f381fab60fcebb00505b7f0f174a7fcc4a9a2dde8a85d702091943b6288e3946328c14ec582eb000e79b49ff86066423610c8610f175401effb00b38487b8090d090f621d87200012d7d83315ff6d2b6120ed15ac38023ea8a57ab9cf1bd5d1dc1991e38af81072353894809d08249f4780f3130dd3c8c37f803a05c72192ee7cdf526ba20551bf57a67c84891544fedbb47332f0529cb766be48f9d73119462b1da2e801122384347fa9527b24e9ae859570d80914c2dd10d46ba0ca149f66914c1ce04664884a363fa25708f72d6aee65ce06925b6a822a2aba3ffb7b5e96c12e680cbb50adbba02a3e15abb9b7d4dd73004b545120bb2626a30d4ddb6cb1e3b20418417ed7ee14853660d6470103c3502082b659d5d20485fd57fd33e3b8b9814afdb00c051cc5326dcd40c426225c06f51640699df1d15874d220317a3fa3d694a503d3083754c6dfe00febe5ca0265d607b0534034e471421992f4812808313f11c314a2b02d9e4802ca9172408747c9a30041360d373ed6ff40786808dfe0f1db57de90dfd8ec0e125bc3301a9d3e38c80f182407b641c82876190289e81904cba0c3246d3328db7330c408369a9ebb50a4a3564a3ea22a2d86048b030cb927abf8f85c52a153f885c400b597815a51dd96901ac52ba543ae187aaac2e0abc165da259b305d0d2f0bc3e3b8a09c6c555156d70a48e3b30b8204c95ba5dc54e9bef9489f3c7b7c0b4020515933c839127079f93375073e1702b608370e0f4a404df51c8f5bf381c40aef1143991f486845a58a01580cf88053f190f72dbc59503b09b1d8b325be378a209eda0de5bb9760f7cab73c2de811799593b205ebb22d9f3712ff38bcc09990fffb19a33983b9e657a701b85a052c30e5cb63087b087e35a56c815bb0215fee8afa7446ce9938b1bfba5e1602879f1c4ad4f0a978a414cd556fb0ac08da88762e80524925e52791f3ae2f602a95c8137485841b277d5c43ac6
def recordsBlock78 : Nat := 0xc481a783cee774886bb39cadc44e39c62302037f1ea299af5577dfd718d301a4a81d2103aa7304e965f97d54308b9b16c06504d3ce4ec3956a0647fdf6f46c4204e8904ab6358e7dfeed5bd76a8f62002a9200a45785f11b70a93f2f977b0f816088d24929c524573ecdade4f5716808015edd08d6a4ff39c9ac57d8f0c3a04f185a6c9fb898eee9b19e9f9fec59021f643ca02605f7284044cca5c162c0119aa9e9ea35216e1ec7613b965f15c00e0d99d9d11299347c9362ffb06c321eab04b6f52cf2893c94b7facd1ec560913d996ccca0f7d536b02909cc2e2a81033037e95e056a77824c81345ad0d80d8e833adc5702d1465ecd1e840e50604215a803b6cede8e004dcf88d37214028d87e69292c969c502b0b09da0e2a011782ad3a5aef767529f2a07c805854049e08a8eaaf8c6b9c18ebdd363004a0566a0e5048cd881ced52183aa9032e0e06353f265ee2d4ff73a0453e2be2980ba8e8943464c6f6d68f6e06ae7984808176841e417d11e59ecae4069e428804111254f7b186e625f8cf9663f2007055c0fb0b5433563a51cb7fdb7da3fe011dac446744e7233cbcb16221ef98440d2f76fcd828820fdc98aca0a4504282913b17dbee7b98137e0c8dc96aa61001852b0b79b1dfff6bee9cded3c84b68109ed33762dd594d78438b646f5420805e7762eb6ac1a29d0201c4c025802a045d93595173accb4641a215e91fc520233b06ebd30a1dd6f92e455af0be2881043255ba504dd68fa7b6771e55183804fc72d75841fd5de112f9f6f77802a053c91a6ce9eb9bd603a4a32959ac50020da3c56d2c271e34bb2df10d14e27800eaa70fc3c733e4b6e68950c0dd82c6c4ec568b9ad17a7e9b8eeadcb3e22c00bff1d1070a86a41965801bc2c67d302332ac751bfb71b9410dd923b790ee809a05dee4e3d4d4a2fec1208bcbf1380825c98e6494be15a75feb50e3be29e0446505fc35ddb23fb515d41c10f04316142f5c57fdb48dd592b16ca261e26923277d70238242cbc5fdf3abb2f2c8c10569bc54f6589cb1540b84664ca04a0406e096ab8ba12afe081957b95a2870d2a6d419b47acb649d038dceab419b01609f7404ec85e19c288b89735d42700821ef5260647e30b72b4ee2d4538980418d489011c3f98b5e562e3bd19c4b020f286353a12bcee3dcd1b7a6c59e9808f994fa4d0398af91d146580175812162ba07779b5630a1920298fec30c060427ac01bba49a59637e58ae06de602015041ce66db2c9831571004b90db0081b84f33ce3b562fe47d8356bdcad8007d4037b5058ff503dc0638c4e5678940a1b346bcf381dd1c7ee407ec32a5fe23572bb3d0d91d6e5b4076fc9dba229015cc43cb0191c89be572dbd7c5217f40d41e2ba03ce2c96356178114c7b892040140b1685abe16a8e9edfae0a25fb005a0d3790006f20f334b9a871c7a430036bd1f38b4e712ad2cedf004c7e59000e79876d5820b44c0b35684224285c0425b68783af03f4549a7822eb024740281f9228dee8a0225ddba79d403afd0a0791e3bb3fd543de82410e63b997e4098361c2de38a827e646ce254822bf0053a838241654c572aedb06ae93920202b7c4a5ce769fc8b7cd9c5bb7e52fb828a884242f511a6b528fe13af8e4768092349ba7a0660534c15de5b176cbea02a5d14f71e36ee43847dcfd5af6025025ab95e58731fe6216af49e60b5e24010bce4ddfd2345b5fd7e48d0f29c140344c899e4282537a4655b339d7382f604f713a8d27bfcddb8a16b926823
def recordsBlock79 : Nat := 0x18ea046f12c75cbab90781aa333e7ee96580ea80e94c18070f74d3435c94922109023b2f57c01424208abd50734177c21c0896d686d927447c8e71d699f9ee46004a3299139da906084ceb8545fdf6560312aad30de8eb39a6560ffb2ca9e3a06a37a95f02d450312529ba9d2d9595008ac068d271a5dafa86870899514ca602d6fa958a7e7f7b01e42c48a73c65202b98f3a7f7fb13e50c051faf412b28811771bb2e7a3effa59428d0868bf1cc000f0e62ac4dea3edb34c033b4d6ca0741ab9bd828537bdafcbbac045ec96400086136db3c9926d4f63203cacd3278a27a324429b295ad662d12fe8f201640d2a7e43db6519bd9305ae66acb981c048106198bbe6bfaeefb4053573c64e0168cedecd2a35961278a91068880f9010a82189175680375a48248b4f2b1c8060f1d32a173eb9e14c38938eb7b8e2021b9e3cece36b883d374695889935a01b10998082dd23df775417285a094182dc0067575f8c746aa7aa10a9c0827009210bc223eda393ec699c9f425d8e0045e00a61c1e9dcaf0eb24553db5c6f0295e566706bab1bf30c9236e8d0b248281d74b0d11c20cb3eddce0f27831b8047c7142f5c08f37c9d137915cdcc8e0357abc9f6d3908e03c83b5cdc26323023bbd3a29741ec22afb78542bde3230348394674af4da02fb0170a8312b1b406a6d01faecd13f15c51c3699ba2c890f0fc7f495c742ac93bbcb0d2dac643055d79f4b31c1d352faa84df67f1e36010365388091d501525c01c56a1a80540ada289497264083bbbf71bb6b66c8204f0520153bd617a424c9c1485dc6400227127db133fbfd7e14484b19396358049c699277e178420b321a103bef1a800ba237d88d0fc7d41c5bd80bcc256e00ffdb5f0987ed0d90de74c31cee0690217478f135278ff766d748375119970b4503353d611a3c065fe5e2461b5344091840d9eb0846e6351e81443e3006a051f1300145ef12528f5057698ddc69024052ab4f640833fd4dad4dfadde344349d8fdc8853946d18758bfc3c958e808209877238498ffdaef014f44de2160532a6d58646ab5807246a94333708b06905fa67f18d845373f131d2a2b1fb014c00926a475c9b871e1cbe526210dc0896ec0c95388d2fe4352f129dd4c7203332f33b06cd65f7a246b438e76c670d8cb5386429d422c22f70bdcb2bd1f9e0b7036824bca4b8c9e69cca0a4319809ef1c6e4cd508d8ed862a7f41fa4fa053463b683db4c35de51e18102c10350595eadf9733c9bc5a5cefa7b0cbb1b012f5faa14f7ae997f4107dd1c1958d4343de51a9cbde85c637717498d618ca049991a5428963413a00e90bfd1ec6401a920eed8a8eab6d5695ccf878d6318a5fc52123d0cc9b054eaad2026cd8c8085aca801d402b926bf68a9369818c4054627a86e46f8e24931fa3549bec610032f18b6e103eb5b38bce6084b2e3000000b8f99be3d84d61089a71dea317c00f0d49e39cd8b81fce3ab3519898bc055a5815cf83f0b59af75360814862c0581ec634d7fe5da92ba6ee519f40400119975d7a14a9fbed7c023dea11f1743a16e38b2cbc49e89d50320e53545c4049fad04bdabe48571deeee6f55262b0ea3ac71ca1060e0a9842f5987ce3150128c13993c1df3de206bc4f9cb298a408530cc9abd9857918c6998f377c9a204362c01d93095d82f6e876ffe246280d4c079b19e5f4c9abafff5d65263138156e70842fea4095aefc927c8ca98980822fd5c3797ad5dc26fc925bb978b802257cea84feb4531544798e6c89
def recordsBlock80 : Nat := 0xd1a040e3ea42e861eccc5052c047f07080045661a49f91f129113dfe68c99b3460135496aedf225c3c3ea7d2f8a905a2c35f481bb47d76d1f6fd046ec634a6460439df62ac163053ee82b21b6aa33c9028d87bce729a560841c7c4fbbd383d8229ae4017def5df93ccc3923d59f248550c9c0f710c6258c47e684a7a3992204a4a7be00f3bded3a7e9fe3d9b66890326c84f3b057698d74fecb161d864802c941cb9693adc10ff70eaed993f23c01892fd9cb42418150b604db8154d0c36287863b5ef8e0681a30c631bcf09c0006ce774d9d62f6bee934565a2701a8134598f5b2d5d9bbac86d62328f5a140976291c3c3a83a6d635b92913b2d081b3b23acb16469ef5db64fa51c3b0b414a55a1b825e689056d6f1161305647011e98c30b4124b35d51d4716eee006406fb963e8d2444ad1fdd03f80a1591a0256dbe4690e72fcd6144eabdefbc8c153145c1dc1080bc1b50c287f1533408649401c191cdf88e7621837cf009b2c78cff4de949fb29bdc0441461f100de02f77b78fb665960fe8ddeabe930680027f16d957624c8bafdb669488800858140b5e3ab500c3bc3989f88eb89638008323603105866d2bf04028804179160484b1aedcb017b970cdb3c6431e67f05466b87f0e09a898c92d3bd4b476450100944d697162da61c39b6fe421f224083a8207f2047a91f337d587fec1910044941e2c9d46106334dbb821ad3c8703379baf17e9a2a6d364738d6018e4300c21796e8fb3ba7a750b42252f519e806ea50fb126a9aef3c23d91e2d680c42c204d96502460a6a8b205dfe9fec8505311bb6e20c6b66719af2f97811e42001d24edbbcffe8ed1a84520c91fb20c020f6d5987c85684efa9d7668baecea0074603e724b55630f125fcbb6f4674015386dbb3055e518ee5471ff1d69be0123894eb8a7ce8991895a68994ac0940a8c236cc6b08d06b1653c8b3d0d9042a01b251f0954e4ca1d4f9be946d087022ede871d1275895d4f832f5760ba10107d13cfe73b1d7bebbd1511b5588a80615c0b03e9a8ad41ab0b7a74837902046a1fc596ab7edadb7ba223220663d0218a921d817939d1bd9dcadfd168a500abea0775fc6f78ca18a9d991ccf20009ee7879a7cf4fd2b92b209d8c76cde04cddbb30373341e30a805745436bfe0221336eaf2545faabb5588a5a0e3368137584efee35d04d4a8beb0ea7519b00c5543de956e386c50433949a59d8fe05103ab2f680a1455232840af78c66a2492528d461eeaa0b85a810a23b733480af4e614f160deabcd44119d4cf19a005893ee9d699e8c3523056e369938fc0460a8cae929688cbf6f49eea45dc7d3508a18d665b5ae306bc15f070dd33280902dc97eea37943fc891e6de2571f0098ce4e85f09f42c2296f4429040cc6053ac44cd53a12d7adcc2c94880cc7b00879414953b5f7348f58075261497107b9da28c63d50553560bc988411f1e8011ef7e8b3563641dc87a84e0d438f20490e2917a958276b36f05785ea4c78027095ee925b4a1ccf03a18c793d8670140eb92726c80604886a842508b59780ac8195f26d49c2a8e82435e036ccba0c290ae14cb12bb8abf612b7bb682c302b4d94d394a22401091a9dc9e5663b81127aea4c1ec26ebda22df7682484180a827193ddfabd034d791a8fcf910900a8198541841e20a3c110eb87ced03602a8814d89ca28b133da097c7c998738110256e0642b7d821a3b6fc0dadb1d809aa862404df5face46147abaf761a402eea48fc7dd995a776b603efee0
def recordsBlock81 : Nat := 0x94e04299e151cf9c95a43d1c2048971caa040f505c51b316f25eed7673d66081281070664ef26dc1cddf306b4741ecdb8057aae4d915ede9ad930a3d07e3ad7c041e4db1f9000c12e9fd0e23815d6bd14b50fd8eaa0cd9c6615a4e892839308107ce0b4603059e95848d96bde04054b044e45cc3ec7c7b5430e13afd7d95204009289643b1aa7ec90dba2b1c86bb027b00fbef7be5369287b13b0b6535d0121c53cbce51e8e18d54f15ef5ab2a0006a7f2f9af49ddce4e86f418ac994e363d1e5e13ebd35a8cd3f29408026b7003276e390041c0c94c401a944123368101343b64a04436cc1c70faa11c47c809b6e71028323b2aebb754f0b99c5c402ed546b7136dd8e7405ad0e2b32ca6020844979edb2e368cdcf9caec8b6258224e2d83a019a6d02ec4995ebf2d0b80a217a793c1c15f593b0b9ea3d9f94a042567576695b20bdafe45eb71f7004051b17985f2ff9f23d35a5a166bd35a8142398c9552ebd95593a4ed86f9c2fc04382c1252a62bd547c398ed34de21604005c1ee0ef1fdf2e6bc8a35ac16b402270a8ee64af79cf54930ab41d235981407fade2f68011a158c36a38f8729008d6b6e52f942e4fc06369ea812ad6205236d53549337f4db935f91ee12214024b8b155f7138d3dfd2617301c48268114233726ce0d2bb6558755bf26b28c08fa1f0054fe90084ead08320ed79440485d8e286ab92990365c0a294876ae0279f82a913f2d96a81f859771b5aac01468395eb2bc3e879be7c882b43f28438d0df4d73be833d02473f30e054d3804c9fef08f6b8609a6834b66796c6ac02043fe5335739237d220f9406a13558018696d12d9adc97359322fc68841703cdfdaad6c94e1414c651e4ddee7940001d6d9fa2218b51a0b736254982471027f22fc0128f64209efaddf089be4f81244b821edf1f48647cad6a2828a14c14afb17d0d7eff5517c9df71a25793c04ae03520d2f6934a63524dcafaac9d02017886fbaa5c2b7d7d385a3b003520285df206c81f32b03dd05fb2ddd72700ab33899397484a6fc634cf8a1eed440287a25b96180ad23c47ceb77ffb25b0263448320fa08625bfb915d38fd10000c6ef88b8bef717714000bb00f5da840951eb1320e10004e0a122af57f6d400a432dbe7f6bb2f39acdc1463152c9b0507bbf41463d98a9964540fc057afa0082ba8325d9e754dd814c2a807572681119e3232b0e27e2413a2f44921515c046bca564cc668db7143c4e3b4a9448022d020d476119680ccc955f4af934f06d489766d6e96e52ddc3b04e6609a740815d1557a2f6921cb641681489ad380adb42ee26ecfcd0234084bc9b79c99022a88c7cfcc761745ebb3bf61de34d00a8aa07274ddea5e5107d5df38b1a640ae48835cf34ed46dc2b93feb308d3002e14d1b9839ce646e90148dcc70c981b4607299d709d47d926a5f3541664b803134f60ae49c4a60d959c770be41a400b8f24702df98ad3bed55d4ea0a99c05095e3ad327b819339dc19132dc69601654c606d03d68f5eadec4641600ea813d79ba314ddf7b5a7288c27fd072580863d315bcfdcad68c68501f929cd2607760a6e7d2f8707b5fa0b0e86ea03f021eb6faa850164f9ef8d1f569dfe4a810f4e1a2d325ba27ab08047290d9a440859c8dbb4d143bc2e7b7b86440406a04eb996f2b3c37ea40772c7cb85fc94010e271d5a761e1e98f98c370d0bb478124dbc0377401d33c55f71d23a7896c0ab42711a01e643c35fd77416b01926044862fa774a2503757f161fe1e2
def recordsBlock82 : Nat := 0x1982073519f47421b3445052bbb7e2e30e80289158a48de117bdebaef652cc0b778116571cf6a631fade51262d30ba81a811c004984c2f60b2ddf4808edb70a5e03849c54cd1efdbf93700dbba3660151a783e0a91e0a435fa47b62ea4338ac011fe514db18614d8b07d6db911d1bb406b0db371d882fa05bd30d20a00b9800a1691aef41888debb9e733fdfc021f0526d65c60864347f5b7118d56ed375810b53032ebc710a65b5c09a117e88700064990d9a457ec131f1292787b597e0075d108373757bc6a1f90adfc2b6e900b1aa5e826ae9b0fe9168edeff501980cc495ad4668b3593408f20e8b332f809ab20f8b3bd290ead16441be2ef97a02ba13d6ac6f298094c5304b01d926c01920a8f996eaa82dd1590abb125e5e012795bf44ef909142b07a8febfca040342a23b91eb0f40d0216e8aacb3e8580a58c09d05a58ea3c2230f2f09ab6e4024910bd0d709d1f81bd77494b9d803811e8dcdc27abe00ed7bf5d0d5e732ec0ac22905f6919ddf4fa2c8a9e7a2dc40437a566f41ba93dbb51b04be8be6e101987c90d6ed3ac2b740b8b259d83700151d41f7afa8a54d7212ec38d541b7c06f73a257c18941b11ef01f0f46e1f802c2855392f6db7c61330af9945bcba0537ed5643f220b69421c72930efa4280b259784da37a5a1d164dcca98732e4049ae0cb7c21726d5fae1da2abb88fc055182f62d146d268eaa77266974452023a8b5410cae3878a7ca370c47636e014dafe808264ac377739f13e65e72e090da8128e400000d45cbdfc0c6c4db40437610e7e57d237267bb1fd6b30cb702b5d9baf8eb8633bc0fcda21c2210e8788aa7ea82de2ac9d9044d3cae4b2d83d1f5c79de4654f1a874b895daeb96a868d8e33571f54697c5d0eea0004cb40535429f8adaf5531ba289e6dc2c659812de92b33f0928598a476ca96270844144004fc7a359fc35b631eb361da5060c6b55c05dc418220e2c3a45bfd82cc297879b18a9c40f726103110ea9b9098d1232fc39ca3e2f3de103a36c71522008dae2644b9fb7c243acec6be91029804b11b58f688ae3e522e5473514d4bc03899b3b5ace511d7fe5c87b866c84381064401cdbd127996075e926c93db480a0162154175594b1ee8dd70b666da2356e9c53c0b363ffa833dc249dd509d023e1cb73e7bdd52537fc8059178a25014ef78efd7136b960d0df4081cd5b3c08401350c714cd84b652211704239640412d8812b4eb3004e1683912915cb1028f7270f7c86f5497bb38c5cd5d970814f232d3154ce82e3ae126fe906639c084d5a1369505d5e9f7798dc016002a289ba0cc502f95fda3357e75e80d28d02ad1d4b5c67384360e88f5c347e3658106cd13ba1343c78b3f9e34b70cce8005c8c45354bd9ca404e6f0151c219600a27e9099d998d25cb83d7ce9f6b6c9000cf2ed9d8b4c5c95b382b770b0e57801e5157d8f9acc19a09ee077ab872b83c6d79b0f6f6e8526ac0b4ac300e06a027643f9beb4ca0d6b16e68506406c6021cbd72acbfbe51b08c4783ae4413e834f7aa284defa1a1c24c6a12cce9a2c096f832332c2093b77587773ce865c21b7a7790e68ee7ea96914c82f49ccad0d0cf528b45746dbd60b09daf10e012822829f6ae3ad1c82e981f873e0ac21c14c06bb978cf3272fcd0020331d59580309e58ad320e00970732ddd9ded6c302726c6c0a505c30a08b307d00cdb61011a293f045490e07d4315d7c544a8bc0826b699649f8cd854c0fd9793a9956053bcf6becf8bd1e67075107d341
def recordsBlock83 : Nat := 0xe52020459fe0df78c14da12d4fd5a26cdc0174706d6b6f54e651cf016f802b03500a1683d07a5b36c2209edbead41336c08f12bf9e95218049e655f4d6c76e4c0448cdd08312514f7935325ed0f94a402b550e575f09b5be72909b62fa8e6d010d7dd744802c3d247c71fc35fc336408aa8007d2e94eb003c08a74218ed840454de5151a9d1e5e208124576e2723021641efa181325a81ed69544affe6c121f8a76dc69bfa7aaf6e1dbf288335c703cb42ca52003d6ff53e453db379ac360d60c7294430c44bcd821af11acd500137b80cd5e2c6d9fe4e9cdf7e5db3811ab0fffd3780909204d92c57f407c808bdf709800b83d593821b8e86ad72a0a1aecc09ae0b020fdec30e7004328a010828e144f02403fb8fb2c83b0407e0103f1480895033fb6cc5223a0d0f350094a8e9971db40d15acff0d8ba129a0045fe9b4c7a3b5ce0e57ed14d16671d0e6d69e714f8b1eca599970b72fe38e00b1df27684cc7a000532399613847507802f19f877445242b07b7009ba2e36028ae1fc5f8f1f3c9ad825be459acd3040f5f8cb66d4d07e4d58824a406e6901400adfa1513bd4d6de22caebfd5c6004791e2c234bcaa854a1b1efc896a5e043797341d9a648c5a14eb223e75cd10212ffad47546887277666d1011d38b015cedd0f43f44bda77cbd802f1673400908dff67b1abcf8e2cc5286a0f799e04055adf0f698800f7998591669271302c07851fd4ffa551f272c54139fe670aad7d2ab3c7ae7ad1d3b71c4eb4dc44060b7c68eac040d6b40a38fca4e2e20286a8c9d923fa1f67be6e80f714c70f159e63f7e4567ddbc7d073e20cb3e668c0f0632bcd89b44d16fd9724b4ab3303e27eb479c7cafef982f58775676d903664b6ee279205eab409b6500f0cccb028eebedbc8d22d9cc6bfef08f1542300d0e7b64bb7d536b0d5826dea089c24085a3d854d1ab90dcf8b392e3b4a04a0445c3981ffcb913d0be825e0653cca0270a5dafe27c08a9516f359be92abc013e441a3b8d05e220a79c87044e9c1c0460644c4fb294685a72055b02916100a227832b10793e26a2bd48c3517cc90500a17e5f0cf1a770dd144d80d8b8306d03645fd3ad34878fd70a55feb895c0982dab4768aac0512face2b8dbae0a04602e5fe273d902fb9c8910ccce7040284ecd45afeb1c08c8c7046c12ab81829d346fa6b750783049a00d2d2c4904086dcf192ded2fa3f5844901ec64628028886e350d2adbed4a6097e34f4287022611911f24db53a5ba426c39a355f8131533e2c1f09175651661e2b9e0a8c16215a1d4d31a6621358d316da4ce00042b9f81a52f233d16cc633772f5cc80540b67014d413d9f16956da9cc4b7f00890e23ea391a90f0773e3d65e5cecc51646437673bc40af5a94af839aa5e4054a00601df9582c6806152c000fcc700067a6e79f916ed1876d5e8809592e8da0bf70e5492ac2b8ecd65cbdaff3195541f80c3466d002ce00f301ec2874c02c0f64b52e503eb2abd2e7029a76f903b3af6bfe58eabae665730dbf3b37c01cee8352a8bc984ca4ed1d4c940b3140a198b7fca2920aebadb9d00b92d988045996c42f5380f46d4e632b8130cc32941e13888615171c84cd8273c4037a0128ccfa51fdde63d8d56453a755d40006e86b1f9733180106e00e348b760e20b68418c12d32b7c9bc34341cae6cc20504419e4921919950c48f1a4052b7900afdb14cd4bbf7dc529d676f3d15bc40de9584d08e1860a62f406a4d9b22c21acadfc7a415fb359d0195a43a41
def recordsBlock84 : Nat := 0x3ac041f9458d3b2e841a8dada2f3e6210b027a8642d5d767dd96364ffb0ba7ab0811b5477389808f4b32dae29d84e810c083a4f8a5d0b6e2219f803cf22839f6040c0d3f2516a0d2764c75fcbadecfa02700b3a3f0394ff6ae09c137a2bbae010ba28526d562b72ed64083e7cb498490becc7600bb1fe68bef31940d2b9f204adfdbe691ce2b8158d56013db4cf801ac36fb5f7a39f0180d69565c6be7b8ad645e91c474c8ef06384d3d38173d8606637c657bb28549c5794f568d79ea1e76cac57cee3d57f96e3563faf6cf41b2d85f0e4fa68db25e6412836983aa813573383e6e1fdb6d1dbf7a2b5ac80804e76f4205b1448ba627d407f0baa7a088aab40230a0af9efac6b4ce59fcf30139f95c297c69bf791846edadeb0438e810a81cc5f09079a35bfe68c1033c814adb3421ecb3e5d4b40c38db48b0740253780cf54fae80811a83c76ff6cf102afaecb90a6cd41875531a81d0b80382b1f57fbeaf887f6c9ee86ac0d5009435233180fec89622f0d23cb418f59e0044b636e1d0a36dc3e11c0c1221b74f1d71e8dd3be6eb269731afc9421e22401aded235115120626c6cd13d14487f409d95378612b1f5d22e99a92ee2e5b604e113630ceea6bce073ffd2544f0a70214a2feb287853a503d5f946015d490097f265db5964ec83a99daac526c0c40864b19902f7be0cfdc0cc5eacc4e9c04d1cb4add5068aae9b305df19c1cef0204af43ee3269bd800336fb456e3a6011a8c62b610effe444070f0b06233b8080058c2d0aef8d8b94b703aca739da0828fcfef0855956d98cc1046a1074905692e576b93e5fd96519f35816eba407afd896b61084172b9d00a298f473b03c857c4e248121de0636d58309519d710129b4fa0d8285cf0eaf3bcb4de08235aaa215840ef9669c77f974bd118218f16c4d489bb474b6bdb326486a373a80817bf00a7a3ad6bdcdb1c7eb4c81040256088cd49ed34247df5949fe9b745018a73f5912b10bf88a938c3266a3a2010e390a007930e0ab440713233b5d0c0a028d69e5161aaa3469fc13f972e84051f2955c751010379448a83581a74101653f4bb1d295df6a48457940613a0014b69285e71c894c7d4895a7437dcfc0a3cb76dee64ce19480b94e6bc36c040845ae2f0d2dbf1ed6182d53bf6828605a0ae07adc66bb1fb45638dce0839f0116ec8f9912297c7b1673b17a5426fc0e81f846a198dd0410394671c9699d22c3e9afc14be2f25f88866f48cb41a00120723449ebde21fa688f91e46167401332571f26f3f49373c6f6b6bf3739c442634f88e87eca104e82a4c946b9cc1c52118712fe20f54a4c634cf11bce504a5fb4e006ef5dc54a5561cb014672029d20ae0a97ebe17dfd6b5162bbf38c08fb673a74170bdac85d5bbbc9859c4487cdf214890e0d2f9f23596c655734001e02140fd3c0caa35da806a817b9980297bf3c92e5b1cfd5811a12ddbf384015401ea32e86fc1270b8cb0d26c00e0430f288c510228d0c00294fe744731051763224136dfbcb51bc0b49be567001d2cce1930d9deb705e2416907f737c08148a25a7e5c5459c450eefa25a4280545ba054c65e211b356d96b464072e020a1d6ffb2d1e156135d2eaceea90381201cbc3ca105647d31e79b9d4d0010058d40722d2df567e1236b520464e5a040278e1d954bfa2b983f2df16cb72c020d8b70377703d11ad09de44eb2e6f0bdd5cda0ba936c0aac4b15c484e33740a8129eee74974f574b05574c86e40e0a6f2c6666c11b6567c4f3073d18
def recordsBlock85 : Nat := 0x123c04204a51a93b4fa3ac2666df3944d0b02b37581cbaa45455988bdc75243689028ff56d6fa528ce33fe2aafa3b19e508d7aa324742bcdc238303bf87496404046156eb894a0c899c9491d9d59b51224703643d7c3f616c225cde7c1881d00a454fac8d454a98a00112e5e212344414d39f7297fb55c287ebca0bf3a7a200543682428d7dce947a415d7a86fd0f281d550c66887948784e827ebf3abc80111af7c47b6e62f0ca4c952c9fceb10001d6de5319ad21f11ef2f66e9cfa1c87288811ba6311ad570915d7ba68d0d000dfcebcb25c19cc5c3772940f0bc68144a85c19a805d2eaee5b733b6334300ac07da999632bee999048ce5c6a06a03370e3e13b3bb5493077dbe0a0018f0342f7b138e21f6d075748d1de393c596544f2a1739da28f9aa6dbe8519de2810ef005a9cae0c8d3d99f711121ef120229665efbf605b15920c9715fc3788023fae6e0565522e3a75da4e3bce3c388a86315ea66fd313962a58ddb8ede1808006122935e1cce678c81c8d09003206264195ed8086a52525a91d0087390016051ecfb1027a362a5c74439a19150128dcfd3c417e0cc1f993fcc7c2c70c08d96bf9d9992d6a0d1716b282fba1604286a77e270da5f101e9f481ff6d0a290b185f6b1d2650f20c8d1a16283c102e0ddf01d3f165162fcf85667dd5e045830c8e244d378862aaba072b616f0004df2cf04996848b1c74d2dedc62d09025c2b1aa40d95cf6f3ebef81bcabbf012a30e93451d1db154c985cb5d789780adedacd5927605a2664bdfafa9fa1004845859cce5e2995a86c6a0b81fd070229b8ee9f52896aa25190d2b453bbd878e9e37d85e9c885fa03e8b38b39de8029787557d45debecd014f74b4a5a0c8609e93044b80b274a9d875cbd60d050513af7f0dea1f0fd81d33ac0cbf81a814dd6e4f032e875b1882d13ca1502080432b36117c8b2759068e60614081cc3c038cb3322168adea2a175636790a7022fd828136d407dcc3bf36ae9a13bb829686eec1ec773fbc14a312f466ddd80ae70add55ff930554ea2de4fbf8168049c583f928fdbf115f2ada39bd77750202e7a949af14052d007d03862c682015a5f2a0d5de2ead7c77fa16bd3806409aea6d98402f65897c2c7fdb9aba06049fe89627efbcef6cffd2eea44a772024610762c7e387a4a9846481b8e6810881c484c828fc5f8e2b6743f64d9dc006ee9460c6d1df2d77eaa683b7eae060205d099bbee457aecfa33de38e46d40227b8c666a780a563dc28e7621c94901057506b4a17c690ae2547591809dbc161d6dcddbf292fd01f4ee9158b9a0208a0d70033c476a38e363d7a874a70f0206ace168129c08d3fdc540ad0de80010fd058ebcd9d74b308fa043be3f3fc0ee4cb1622187e81ccb32f758926ed6042495f4f24f565df54c01c027f9cfe007b0f9474e0a998277aa7876be1985a181078c7bf0de582a9d8e505dc273f626fd0931023bb5712676d6409d34ed00430b9b9ce625cf99b1cb14a73d10040239c00b7764d0f58f737184b6b2bb38214e43049068deb2e899c82e64713d4342ac46900044cd6063ff3b6af68ecc0460c1d15081c7e3a7fd891d67b33ea0174f20c2fd666a4d005874f1d1cbb282926def40fd75d0b3f4aba2a0dc5d900ca9119166dc3ecd4a1404b1b444ec6040f96fd7460e733914d2fa6fb017620114629c1f13ac9658a0223382a33b0813005dba90002f62a44ba497c03f3f009ff7fad1f86d38e621e4b293c08ebe041b91eff6b29dade5774fc17e78
def recordsBlock86 : Nat := 0x3f60a72f5e73e456c8f18180272dba3334017d085e5574c51afa0527d2f5c7081809fab2622de9592a6fa29b0397c033c081fa0eef71f857a0989b287c874f96041e3131a19a65e2dc0d56518217d33021fb3cfc2e50769d990cbf9efe2e9900d04e3087d48b19149039d233d0b4c408cc3e2073c6c72b4620b79c8fafa600456c695c75c7b002c5d77752007d2f0413e9766360b09dfb871dbf520802f01030fb2dae564d2de43f3eab67d881c701f00dce6f4a6562124c843d48da5c005c3dee6dc5de15d375dd7264bdd2d0020f63e73e29f4f650f93a2a2fcadf8128b19e218404312aa8949a75fbc90452f10a4d6992567f10996af9cd23a580a53d7e5acc4b1abb8a49e16bedcd2b01119d28d1158ad9c2fa3dc192bfbe0811a0b6c91ec04eed88d0fac1b9534a8092a0c503c9d2cdcdf5b619a89f3896080704726b01c61abe865070b32128a02a066dcfdcd067355e27d7bbfb0e948151252f2e29bffb9d90b7481a099ef80460e843c8c9e49db56ef85e31ccf7a04f04df008e64099689b1870ee895bf025688432793776aa569f0d1fbf897b8136bced109c480c96d9308713f8b4a03479bb1e72db4555a18be6ed97f04280530deaa2eb59828bf9a37ea1ee408002aa8c1708bd7b14ca055d0c24ec3dd810091fee321cc9c0feb396e2f6a749c08bab592dc1a81092d331811fc83a4c0a27e6db19d0d2f0a9e50ce706bad25020e26f96ee04ea206e4a9c2aeaa3db8131c3e03cf7028efdba9b611148b490080a736d1a99755e52f855616375a460511cb016f2542824940299959cfd2202b0e3d19f8e1773c40b56efb7958e18014de620f08df0ee9046fd2c25f9ec800a9360c524b39147ff8e8813dd0f622666718ed634e00f1c7b7377d810d21026ca7868691f489b6c0229616733d780d68f823e4942a755188327ec3241f8097f1ec8fd6dacbf5f34127d1f42f5c04a2812e895f9bb04a21f420dd05d2002155801e1f5785fc05ed245663e3d6009e4bc1acd82ba8e412321a5040b32c0923dc68108333a8409b817e7a10f56076071c1fdf83e75430bab62c9400250244fbe77fa8d9e64a1bdca7caecbd5009173ffbc38af2729b44e90a66a006408f675c1a9752375fdb2360e7b34528040577aca230d78854e18fdf28ff7a90274de76e63de6c11d5529307d2968f81a8bff5c814339d7c0d1033adc1b47808cee8d30e90bac33e4c7604dd99a3a2c9b8bce22c59ca24690ef5a066d214020d8f68dd153c124d6d38c519738ec811b3e20b444fa76136a4bc028f95e940465740a991a38777a0cfe462397a38040485d3ef078648c3fb121e11387a4022410a6a8187b0aba8fb9db3342bd1811d8b3fda1ecd3437ff5187b366de880572aba68236d348ac8c47156333a36040c2e8df21c7b458e717d264594d1a0994a1041d43f4fbfec5786299b868c80188420122b08ab23bab638e47c5e7dc83850e066b0d853a3fb26635059a300284212b6d035b02cce48450907dd17029ee6cda2e9b1b25e84667f5a54cd90a9688e4cb86d6bbd0f177cd1cb2de70088d2700d764de7418bf5fd892a7a2c1a5462edee89c4eb52347c6dab0d2140108603ca958b1a4f74186ae74593cd009d431da357051766e9d4f4c0169e98341c09e235cb2328568eb4b76de0298027929ed14a6f8c99fd685417cc2d1503a65acff70fc7c3ce9b102ebafc68a011d2ce240562081c62f90a98d83f44c14a3c1544e4092f6375c41aced3af2e020aa7511fbea82af80c210638bd
def recordsBlock87 : Nat := 0x10004b2ddb190e37d6aa26337d5a1d02d6022e5cbe96e3efe82605c44ef9a91010123ae75885a303719d0de6824a008500862523e8e5b46d90a104ae8db52ff60201de5e15db789d325e13de98517fa05053e78694198138d8a8d05e1e96a481021bd0a57659d8889c97ea9d1275202c78eda91b91f2e3c2b3ff87f4aa1921a2138dc8811f5fd632c0d5dc7f876e02439bb1ea085636ac5d7007ee02bfb8138f8bca800cb620a9d5114d67e351c014164600753f68632e02c246d04ea012fb7fe833a807930227c68fdf59d46005220e4519e5fce35e0c175b4fa1b7010dafd99c2016b9ec55854a05ef0a1c08827c8ded72f48b60e9c28b90844ae02e9e7641515d0872828b745fb917f40163918b8db958105ecda2c0f26b3f986a4859b8580b4dc77807cc1bb1197d0083f21109ac65ce21eb38e23ee76fe404a8981e503e01a9d2a4ab1287a7035028a70bcce0d3e0a786a278d23543f88137bf140f28454f74807528f10bc0940982d2fab778d2e1aabbdbbf380fa8a04a3a0057497c2552366b5e977a37f001593b4c447f776fcc10241a1c5080c814780e2ed36494206a1971a31f0c01006ed849536a11c36a3e5f5125d52fde8cd133e85b923fb2e13000118d9fd446f0b20994bb01da7061fa31b4d673f70122efcf597c96d4bf62679e537a9fb4145edbbed3d0d3b824bd216fd1ee3e6047a51f20b190978edc44df6c2abd43117e7e018421f38f4dff560bc7c5ea145b1964a448686dbaacd468378df7504058642d1819d034fa0aac3a7fc22fd00418e001cd9af5d8aec786067d909e10202f9af80f94a6b1792e3578f646a045156ac1719c64f7d677002ab3bd8094005bd50cc2064fbd688b24eb724da7e4201edccc931f995061c77931be90241f030d48c59e7d13dd7f4fc99097e9f02894524f431c3c2a17d0f227d76f4f40a0b2f1e309d8ad90c7ccc5946de0e204a1de208cc2720d5c3343ef0f40022028004b5a75026ca3c1d9a602c1d018811ff91cd3883f2c13b72b4076381e1c095da5c58231a2779ca480fff418fc6056f2503a9af688de22cdf7ba4457e20289c5fe0be1f98047dbce06814abf0810f4ecb0546b18ed764a21b46fe34f009ff9121646757e1526812103832008046b301b64151e995c6850e321f17df018d70ee4d078538daef876f14be3ef01000fd0d8d24589b6f0c6f6b76434ec0d5e25440200b9a651ce619f9218fb804f4abd1d47f49a19fb9f7b546b5d3a017339b9c5769af95135ca1794b186981af8a4e5751f4cbcf1db2379870f4e4099a8068e395431f4780de511aa2fb2036e8821c47fda702b21d8d6fa804ca0285ff5d01494f2c5ef677bae27bbeb80b0411ab012bfafb09141c984dfdf5810183ab24513e733f0187a5b53b67702b0b7f48604a5f4905ea0fd1c0502140057e54e387f30002f0f1cd8c33269c00592b0e00058f93279691771ef474dc3d6daa89fc6f031050d3b500f12ea520407ae99a312ba901d225467246926a020b8f140ba7d0d99563c5913434be98105d17e94f6573ff7f50791b13774d808e086404d157b695d48a603a6f1a6a046136de6166316b9a840917e39b7d0140d417bc7e3a651ea6026457f625020155bd652b1bf55858f25026bb2f41a4158e50ad4b296397fdeb2e7a2b91a68050a64c0992e06972c5434531f437ce0206e22c2a9da3bf347cfd0764ca948011d094f8f82cd6ad3dd1b252bab88f84476955b3e17c393ed2e6daad3fef9805638c2ffe090e120a530bf25b58
def recordsBlock88 : Nat := 0x1abc0353cddb8f3f0c9527a9abc9836182e0117307f33125892b95a1fe78b24901013f885fd8a5487af7e0aba11464a0b409406ee6aae9b81477a86e49e424f14020226886c04e33c9c3383f0993ed5d0408f758ae28f9abdeeb5eda50f88018115b334a50eed38bc5fc19cf9c13571f880b34946922ca41555184b787705404252ee6459d7be7a5ec7751fcb03a0011b3363b4cc2dbbf29675f1c10d0f9810600d519d7763b75a8f6ec67b3f56e3069e6f007fab4ce34bd3c3e460256e377bde2ac4a128abe8dc5f235bf4d5a0085a91b6fd2aa43fbaed674b6758af813b743a989dd52cc7e254525fba209809bd2c67ab0fcdaaed8e7db412024b00325c90f96159361e937be94a08a00b02bba252880c24dabe10469914f6c12811febab89a667422bd06a938dc63564080c183cb38479e92ef9d2117607ab05201179a93e4a4c12be032f071550e80d885df1c029c316fb53a36d0fb0c118124ad93f2b594f8feb064770559a0880469c6e1c1cc5c4bb191c9320bddaae16af633b82ba7f735547676466f17b3020da7cfd5894fe963423d8042d9561808203ea8f0a1bf0c14a18183a446ec410895397aacb595787a6446e23df03a04ed07e5e46e7ea5ccc778d4be22d560227bc6304b351230d3385ae4d1640d81b62c18abe15485465285d66b36c0900971a19a8b908ee3ba38d269af1baaa04362562e052a54041aef1e7f8e18190217c6b53ecb2c541533053cde1cc0c028ac4ec066c5a393f27127ec025a05c3675e0f7809970263b3c91fe777d02c0acea281cf09f11ffc4ff6322144d54028aa59244ea4461ba08d7bbc2f6c0a0058107fe4af914540f34a02e87908700139d5cda88369cb1185d34b9a2b0261f16801a5dec86c6c18f82791eb87d303b19ce3acc2a0cfb33ba6aeb9056a98100a7071fcd9d6549dd14da2e30a0459effb6a355cd894af0ffbac6571c3c804dcacd8328161232e9560340d2d1d90206285d37b0237251238f23791d07e015cafbc501d177827e3a3df02c4f5480ab491e6521ef3d4e083f94fc4a68b404cef812669122bff2fe7bad81fd80e02ac6eed638764134afe36298efaea8811a88b53d279e2e8f61c1360130922008d85c52405c1dde897de9049c43aa0041f5ed9fe7c4e2b03675813d4992cc0148c756cd90f186b1a5df5441ccb010099011cb07cdd030f434262371806fc11efb9c67a3d9eb5d04240ad58f301602d29d4a503aa6c97d19a93782c5043013a4a191fac33a0e185086c8bbb40500c7f3cfeb4579dd54b2a0a165aef53c10239bfe30165055b11417be4967010058575cf2a4d7e16a5c4b7c0aac00df05133a4fad1154198f750ec156afc0380d3bdb6d2a2a655a078a12c6f4884a008e2d17b2f6202d8849d6ac487f1a9c0aed52a2cce2ccf37d4c9e30713fd4d0f406ce092c5ab5ebfcb64e4233a920879d8e4a6a96ea3d4a0178019114753000db78a7080be6b68615e00c44f242640534bce0226b5aedf8229d148759db3f044b450409606089808c504d9640102ba37ebf8f5b77ddaf3373d71686004093ffc132e343e95815629e8921e50c041ddb8ec53b5c0469d93baada161ac02b262df7a8594e11be924adca5a88580b6089870f6eeebf0129516d480752c09017005f8ff3f1a47d64a0c4de0ffe0a471be73d3121598af7e3cb6d90057028014d8948798f1cb22f5522bc901f810888ad3b7d0d1bbdeec7902cb9b5280ae04c68514e65c0ef1db8b2267cffa0487ed81044dc4d17a4443a4f2ab
def recordsBlock89 : Nat := 0xa6043e5486f920e22b0155beb2c2138600132efec2c8b8e6fc170b5bf8e860e1900d505f4a599ea993aee2f29aeb617c58a228b841a915903db87dcbab050bc0a40ca16da283cc9cfb06019c7a185d051b6489a63d8e63e40f9be785c4c2e0123220c3dbfb77a95be3f5baeda35d808207608de6b068942cac7cbbece22002612840750323cdbbd84176401985a0270db8c666ef9fc9e7bff674ff7eba8113877c88212f4950b17eff818109cc3e40b1d1fe1a4c8e8f98c4c07e010b01e0095f57cb54c86c8c73857e545d740080993aaa8a42f6a74e39f6775cb8880d3c698e8370b77e089d6c99ce340940948b514510666db08c7a2ef064fae6b4e214a671f3d0de3d7579d174416160267a53103441276767523744e75abc0122ce974b8babae0962b6b45fb2215805b4421ef83878c475ce9bfd3f2207c0428f3af11f99af9a83dee6b0eaf855023c1fc6a30c94b5eeb589fa3eb9eb9011b26cba8c3bdf215f7827b079f00c808beb4572b0c501f674cf630b732e040a65f986ab38b42e3f660aac54dbd71044e5f7c685c570306ee2a7c466cb538147f6604316b4e663be885067b2e1480a6e710b5a0add44fe6c4904afb497802b4386c61d661ff1b4f72624a74851020292c787593d40b9d41e801e966b801496acfd4294552a54ba614b2c3614056989ee9a854890d00a3dbed238f09e04dc9fe3b312b656c08e3cf49efe84e0295a0a8f37375bc556434a6b76eeb78101a3072f52b9b86258cfae48bcc50408ed98ee54afcd071118ab83e9a9adc2863aaffc0eda3bb0a2ca31bafe4452025213f353dd9a27de7cae3b7723eb6800104ff2c4d77fddbbcc74b620b885000a8459fb76d1ff6a3b3c71ac39b02600a1de2166db463a7d04c354a6f937e020a9793acf12f7d36fa18a337bceb6069e028262814b9bfc50267a4fb8f5ac089d53d315ae8a05b6ec06e305582ea0561114b2cc4a0025aa48dab1a0a3a902a11d3f37c4b8adba9da8a5f45ceb5120a895964e37d5ca0163223e4bd03f0052ecc88f1ac2663e02847b22c3c04a1ab062a9ced8f3d6612c1a3075298451e1bccdf3aeb33df1553032ca46b0a501517697fd3f8f3a2a4c0685aabce33009b9f35cd531bdd1e56fb5307611ad21c00f65d58c36517670ab3d26c1b84302b783b9c22cb25b823ecf24c24feb40126bc9f092d941214ac1181afa561040965add7cf43861d7aedd75e332e06a0b3beec28dc99e441a129350306dd670213e98ee8775415fbe8468e99f36b33b826c5dfd420a6af60f4b7bf757141c382ad3963aeec190ae29a2d9128707c28178c117cafb57632d42d7a66e183d0b00b4b67c693607fbfa51e13aaceb2829d9e493c667e1bc6d4af84df6220ec56aee962222f8eb2499ef7853eef33e1a0bc4390f78ee4b365b1b8105a483a00a4d15892a055b4af571c10d8036b2198726430ca92344ff9772e13158758cc8b45ff3b3915f86a1eba8cef44506e05093bda9b19e9db593ed4ffb459d62028765bdded32f2f5158de5c25fd372010d623edc3b42d80aa88e7e80c8458009881263fc1b918c2ed2f3f30cc647c044c431d620a0863ef0346ae4050d6116036c03b9618f2e3f7cb20629e06b0070488efc9ab168b40563bacc4404a1c085ffd8b28c90e6b3556c2b7f997068044cbb655d07620bf8226b10c58e83302682c5a30a1c6e56b18cfa7e987eaf8e8fab5bd5512edad68b5846ab7ccb0c080020dc8d226baa4d9568a61e7906002ca047ffc8e1554f14215afbc73
def recordsBlock90 : Nat := 0x112a04600838acc3e3a36db4be04ca8ad911e6021be292d156dd7fa8ca24f87c498134d3a4bd433163c45b33124ccc36400846dd429974310a639cfcdc2111122042187b7b720cf986a63c23182de890021954ffdc991f9e4d3f6382d305c478a2d866d43e622a18529c91cf3e3b63c04a7260c17e2739afd953e21dce511a04441cc36da68ce235b6658dfc3102b01051eee7a5ed87f666a150dd6b5c4601c616fb196de8912f3d81c2c2b07384000619902f7dbd83ed903ebb40efb1c0023baff24839ada1e96314014ed8890f06f254570ebceaa9f0b2e5d33e0a6012b3f78bcf3ea8f3bd69f60ae0122200997ca29f65f85e3f62891527d55b1a047c632a6f2e4389e69f6770e901d8c0444e92c46fdcc99a2d78acc96519a4012df93a7366d1d6adb8191a5148621404cdbc7666505540387f0b6cbc3ca9604130fe97eed86a064dcb5c6875d883028bbb1cea36545d021d9b6093661218120ff542d965fdd7f75981f7d4ee20805cbd1b12d2ff0240fa4a6440e8842405397724f7f3d1848f66eb16e48c66d020c5fb76607bc59e904f2dd6e0cc40812ae371e6a99b748df94d9aa607b62c089f4b4ea6a2314a496d4f332fae9c49373fa6182f3eeb5c9ff53073ba22d602597739d94b913ff835b09b119fec50d0780eca7ca93f478ca5fec113bc3940902205e13e1bfee7ddc227a5571b12037d3b823fa975107c17bc1860fbd88025fe748abeb71f2db960c99c5bfec3819c26e360f655c98c2572fc720936180899150926ffcec4bc38eab7dc385aa049dfa5f9772325432a941ef89a0d8529582713c1c20f86f796657502336c200335646e79181511356ab3308d8360c02685df2440c6219019aa5885e35b0401367aa025ae97c6792daa485fce03e02b7478883ddf9cacace2e998eabc6c020a3437bfc59737dfefdbb04966c0940d529c51aea0fe0242714426cfb1b0204207c875a451b549cd9495341abd80040bdcdb091650aaad53a4b07b75c3a0a04a6ae852cbf781f30b256836c80f808ccf7a47e0b3bab12d18d5e7b39afe1c2d2756b6dfe89f2c4d8ecef05605702b7b4ebe30d8e3ceb9fd0ed7bf3ebf0104aea876fb3d5978bef5231e1e326808128d8a5c53367ed9d5b42f189f0e20378c443ecacb2b85c16c589cfea37b016716335394a3153e2dada8b1128830297d91213edb0ffe84e789b814235f40a6b500996562c3583546dbb59a80deb5622247e48a44a24bfbb918ce613a6107c86f97e3dbd2fa5a4077c335aebe012a28fc74a2f0db50e5800c3b9e21b408206b39d644f6b2a1e701c41d6b0d80488efe5ee234b702244d75b13ab2e9011d05d05cfa6b5a0224123991276bd8105a3ac37aa6709f1880d1a298115f008fb389f8a42ff8c108129031a824be0511c3a8d5c2de610d8ae0ac940fd7a00386c5a0a46ca2e4ed5baea83abebc80324d9f3740520c2d257e3f4429e1a00129207122813881d298b20ed6660e00b2962aa6bd79aff2afef984e2b486702858940140b78bb643be21f75730110120663a6682c79eaeaef644b39ae19809188ba0dfcc32e70cdc296942cdaf0020549108ed129c9601e7277fba789a0246167a629335f284784cc526b5ebb811cd3093a36aa4b60b36cd6fead00940a8a0c31e81d387148c66fa6041204a031ec5e55f6f0a3f89c1bf5d796553d04866ebee3fd4951777fb1a3698dc31014822feeff5790f5a66edb93965e1840971dcb3a92bc5669fdac6e3811006a048b0c069c19a4dbaac0299cb698
def recordsBlock91 : Nat := 0x2ea047b71db51cf73374498630755268c7029a65a7fde4efb68207b817d165c63230bf2e0b5d7504585a625ba5b9b4c2c083092b9132d711b282deb9c4f0f18a03218accad7011b12dfb84fa06368c40150dde68228df74f3993d2185f70af011423e7e8e2dca5141bb7517343630c095ec2b4ab409905bd4605a178f9b4e505e3a1d0d38498d81959b4454ce8c102bb9781418d9c42eaa07057e8fcc6001415db424a7a4f8eaad3f764796f69800a7607241e3cb5e9febe47d0163b4a000081fc7a6eeb77edc11b0a3c428bd00bea405f6fa4b604c23ed26ac5f80301076e683584e7c880df20939160d33c08da0e14e8e85fb574f6c1f924cb1780441c91eaf18a94c57006f5d5410da4028fa2d020ab8dd137b702d7d42809901614054a8e3a21df7aa887fb3c8c094524e62324035cb2b4d0c73b64db117403299a4932f3c63d5d430fe6259c8b90243a2a1c68faa24710f8ad60fe4c12011831fc5d52943577c6d920fd6a22e041e5623033092667321cf88743b0cd604e377307804f18d8c4649bacc568b702200ffaef787138f62b1b1140b045b013ff73317d9f0adcb50229daf6762d40aaaeacf69737b6a45d40dcb6c2fb4604002df5343b70b2b84a3a1fe0bb2140274fd8b1c98c9edadef171c620b30101122f5d3527fcfff20b5eba00b362cd148b83310652467c8468d59d5715b44449dc7419ee872e54ecd31ba261c8b1027cc42766c0c78006311e8791c980186d8ce49e3a3f93c8d0662e75a46c984045541981f04ab4dd231c5235317b42041a6ba2e5825d03513a364ef44f0150d3181e78246ab0cc8aae6d4457b6d0079b142768c9b51c5041ccf85ec10b886e3606eaccf40d3f31465f0da5d9b3e3722a75d254d9add44facc421bd737e044aa5ad2df3005b07b0cbb33460c560089de94b800671f95bb3a88c0f6084808a4edd354669b1def414e20973b1540424c4946c2ddfab9c06326e5fb17fc0513f7987340abdd37201329ba3e85c813124b28995cd2c13197493df7f22a408b624002b7f4b6bbe3e0c5e79c5150045aa176a7e97d661e3d20e8dd6c14c060006d9a70524466bd5b10db36b8720a0a62fa9cbd3d1d001df29ea3cacc00083c17390e14e7a81a5a6b8ed30d14e05449151f50794787763deee7681d9e0d9a630b8e048a65a34618f4db5dece811e248b06b1700654facc96670bc0900e265bf981fffd7b8cfcda927c8c1c80c57ee110ba8ffae525ab4ebbdb0d9c025e5397f395c8460c7df2bf15456cd821bab9e8391851f018ba20395b3b6680abaeb644b8f8f579d53d1e57f708a428f7bd771bd90face898fad802abd9914690196d602ed164793db4f302545081200fb197f28b3d4d6d1bdcbf4de2800a29e38f51b303ad59967f363f17b300420ad3e8a7e05d29aea8cb4341ed970008e8652b69e13a1fbb41d3e81444f00078c65d415f4ea2a096f3acc3a76583ca3bd76c0642da173adf1415b58d2a0402aca36d224c506086e4c0452889d023996312a22fa0cda6c068529aaeca813236f69b2684bf6308ad1ef9f6c0f036b694ba6f8a6e5edfb756bc0a4cf7804bbaaece9f32f97cede90c6d32c96e0411f5a5da7221f2090a138dbb1a8af81474726e57b62e7136992711f1236500a2e5af627061f698697c7cd61b713404b466b7f40a6308c757ab14d37389902bfb4d4d1a9f9d3db528e408d1dec982854b1b45118a0b8fed7fea890d225c08327f8aee1b8beef232fa972407b249ee56b1436dcbb9398e5edb4907a
def recordsBlock92 : Nat := 0xc4e04e47436c3acb8b73d3a6f65512206402a6fafc71cb5a8056f527c382c547d815692c15c542a57edb9f92ee4ff82000d09849a133a2f6f7d4b584125ea00e051ad9dc73c7c89ccb98871498468fa0410fa3a8ddb1118470ddfb75be66dc810296e2553723a7e9bb524b2efdd9e0416f47d8d3e037210994e6b076a5b702a5b69702ecab486b33892b511bb8f6022abab539d2608b0757f42807a847a80c1474d1e0824ed4f0c4c5dedfca3d002bae586706cccbf2c36c4f2b96b1e60138472d7ed30f919decb15599dc6b98e0ea2d1bac9c0d2be6c7cddeb190a8011dd0ae000c62d8d6e0c2586115f1513c773191dfcfa09e06e126a414281b0042a7317c03efb9cd6818a6fb5638520125bb5898f986414f4dde13f3506db8a2fa2fe6734a7ece7362379bf28b6d85441991d20bda3d08688b2485acc06a6d1f5390844eeb7feb7d4df64b498ef02288051008d571407c4fd5a5c5dd1e814835ca74968115701c258c2b5176d4141f4661072367403a2e15b513c61ca03804308bdf78ac27bfefa1f9536db402580eb19340335246435da113bf47601350737afbcc1d0560d6422b63b0a2a3488705d32090eada0927ab148c895204465f888cb4ce80485846837f183c702309d7339f5794093c5bfc14b178ec829f83d6bce44cd517c0683512a063a80819d4fe0159a026b3fa55b17c271d2047868bfc0aa7f1b89574523f3fe8e8021aef7e1f066766d6940e4367138940145759811b9598ee96fa2247e0a36cc08ed735283828b02f7c2bbfab26ecca04af86dbc41fdc31e54f233264c1711143907c41d0af14b0805cb44d1024720020ffa0a5e443e80c75aa471bf576c800f68791208d9a3694671ff6cbbfb621ec1360798a9ff9c5237a8d883168e10208e206bec4496a474dcdf54f79c700f0d2677860f0b4c76244ba351f036c03122185740f9f9baf5b52d099c5b08a068f5f90ed1ee081e7dd8044e50863d240070f445980e5b8e02d7bfeecded7869c8b233d79b14d262040f5a621a36c08abcc3ef1a5870978474575833e1683ca429e7f735be1b09bf9bfc65d36a72816bda0d6195ac9012dc40451b3453814bae317d9f9d477a94338f6d7b0a285075662b92cc6424c1902ca0780b1b204fa4cd6911007108e47986efffa019118c04aa6cc34b84edf7aafca628c6b813ac70dce8ab38d8f455ab2d398b6b80e282703ff5a1908ec249b04a9a9b5a05151868d08fd1ee14848ad69fd203f0521723160d63ebcb0950684515aed601020803a935db801a7dc23355ac40540a5fc12887a0933f22cc9c15d1951a60561f7ceeeb61495756d601c05b6015142e096fbdefee092da9d2b0981a46901534c6e7789ddf7327f4c416a1e23440801931ce1ddafac165cda0b09c31a0051c5ed70122820fb9169354faac86a002dad1902a445b7fdffbeb438f64679120b699c882f30114f6316e4afb76ac01c50dafec2d8351bc59797f1d0db54050b1cb212e449a53bf4c6705a6b68b032d955a21f649892b97495e1fcb1e080a183a11bb6155eb2752a046187a11034cc93c2e0fbc6b6073f8010574fb52043f9c6db0ed3c76e5ed92f47ebb136023f580282c43b92c51f1e91ca7aa848100e816b5169b400e72e5cfe433809406fa4bdbce1f7070763febbca224d4e0544bcdd4c9e05767cca3c00ba2114c01adef9621b925a28c91246b8cf44650113a07e7b67f98dc8b4a680b162a3240ab4f1733928bc1a1160752754d1b500403f0714859ee8bc43de279d4e7
def recordsBlock93 : Nat := 0xc1a048c3e3d900e916e0f6034307a11043023c79beb7c4c029e105cceb75ceee60a809e48aed7dca36345d60a536e24ac087ba2aa0f24aad086373be4467c06a04e6f9de37c9db7238754284662b62905174319e434104f4d99a5664f06ee58104653db695e3d3d55bf5c9e067c0540b07ba99e0a16ccf94e4629cd473252055747767466cb226cc69967fa4f928021a871c1050a1d28754a4808debc938129e6464a9499e616748b31d2c80d68027b08b13a632dde3cebc5324f77b940129e7a8d2470c61322d64a47c63dc91b3daddb6bd5c4e60acfb2f9f12f4928148dfdc0f34dd75e3915525aa54e3ac0866e32f3980a62af0771fd63de4c12065f0dcb67ec4d60ac9b7241ce7f2410205eb6acb45fd0bf030adfd4c6fb4580d53e5d0532f721becf83f0d17ae4900d5fc622a5b01cea3e9d7d1008f7b90069436b8465919497394a83b06e2162240f0e144560a6f4afd0dce2441cee380cc12642130e711e8a8de9128d7f71808c61cef16d0e350bf7764c821cf23e0216610dea7bae14741f5c3ae83cdc501148024eb1ec07bc9e83083f5cb48f02438a5599bf6911ad51e6b46a8764740808cda3a24d812399ebf04ef9bb238057def40f6099181fed46bc326f623e0134c7b50d5a3c6d778a2c7adf9c6e20129217f5b8b2cfa4728263f359300740808285d59c01b11199e58848d41234036584a9af98cfa146ed1acf9a83dc3026afcd0c46093deddbe0f9bc6809308116b98be3f656d52ef952c6861d24600b092f6729b58bdf0dc427e573e802a0329426544a2a7a93a41a0ac4908917027b22a325768effbfe88bd901776e100096b3d661b40e8dd3d7eaca1967704022b8f78ed2c2661f36b63005b7522a0085fb081194d797ebe1c01eb8436800266238ea2550ce53d91e7b068e548a0158205fc2d36f699cfc9be852294904068aea9ca0ffb716063307c2becbb80045285f5fe6b50d9a1d5ad27bc012850135c970e515ea0143da4f3c70d2c88823e6dea83dd345ab8aefee63e9792040975c65cf486394de875e147565713202b490b68a8eed12453df54407f391002056aa9e6cb493192a18ad0f7506df811242cb152b2ffaf9642fe8f0cb243808011f8705f33f8e8ca7b1cfaedf21a052209c711ace149299c39bd9d4a90c02c1e57dacfb6e786ac20d45354cedf028341f99cfdb3cf5de598c3286542680aa402ea0708ab8504f4a55f9425b7a1a6478a1283e42fa5e71d0d31d709090267d6bef6022dbc0e16b18bd43c81100bd6494f57b21406a5bde82662f642004fb5365acb219ac40c107942f9b60404ac100b3e1154c42466c99fa4019070155e6a417e93e8659059878b7549d001353a4cff7acc8e8b54441f8986e41815d6fd19b9fcec56c2632e4c7582c52044d192fed32289ce0eaa8b96d1a90500896ddeef8a91cf5ea1287d0cd96de47d5bb75d795e8efa6279e85eb12b6ec003e51357a559c911731a9f2f1b204a042cbe9468dbbbc40a785f6c3bf250f033aaeaf1469133ea49c7e30c8e68c781322c2b0b448fa247688243d4e02b203a390ddb86d009450b244fb511672020525d62a30132baf930723fe6211214043f8ce865c7ea03226416f81a1412081102e682b36408e496e1d3d35a2d30008b3599ad2013de36a0f426dd9e456002f969bdc05eed6f3788bd5899b9dba023ab0e7fa17f77c12fe0aa9d07b92b8109d6cee5df2bb8ee0cc84eca64116858466285a995e5c155563ab6aa651fc057356cc6ed0ee8ae93cca1aebc7
def recordsBlock94 : Nat := 0x1bb20a115a151b154c506066d831169803302121191b5b87ead1a2f9981ecbf10302074be0ab58358fa86f7cbf33898f5c19701e07932c7505bc12c41ed81404a052d654985f3b7fb4645222bb7adb6f02ae2ee45a7ea67fa6c9281d31359e58119a149888c9b32b05101765a7f8f2455a796f2242eccade0f49992f5ad6e202b99d1b2478ac884ac310163681dd8051ecb9296faf0a7a543aac0d5ddeeb9493857c1824deee2019b2ab38924e44013391af96306bfbf7093952e26fbac002b17c21913fa801a5bb2593e439162121ba820a90bc708997c597823804f828cab21c2aacae7018508935bf81270585089242b022397d923340ea2d56bc06349eba269a7e9d94e022a9f9033a82f11e7034ee288a8ffa6f6501a5a10a0147a9143490020d727ed144d62c8e9c0aab2a957854e2b18566db1fa65f6ba020b1e4b060f318b594a2a15706c15f02aaf46d3c8fae449adaa05ed9d61d18100afa6f3e09f256f25926465beceb00aa7793970682e3f4c92331e834675a3e403b59182eda03030d77a6330f0e5019d66c640b69cbc71910e66defb8a8011caf355f24a696c37657355984ed9034bdef414a71255c803b01c727956c604e3a664d234b0a033c1733fc0dab610245d93dadfe846e3285ec0e79b31d581317c221bb4484810c194f1fc938ea404adb6adc3fe446a18d9fb56c00f6b61cb2db8c30c3ef883927cc1ca2413a00219d08fd8731dba591aaeb781781cf010159ebf92dc9d29e92aacdc690b7545518c2951ac168e3c55b23f9f2456b804338ca9a7c1a86f1dad71da21f2015020aa702e263e36b70eac68da6e4eea005b5e9d213a74f661eb654e75f8374c001d677b3133017888a064df9447ba43873927adc8bf875f95056b41ed8dd102202f9f139f71e321aef211e8b68e18696e055665509f5e3fed7424829e5080a47e01be81ad63076611a94438728202540a16417ff8dc11957582778a66d05a8bf930085570496427976666dca001e07d7f5d3b81962a05937cba6ae4fc066f7b9baa6fb6408e86a99e496f27c02ebd804f85c7a7cc55c89fa5423aa602041c6affd0ccc0f89f561e48b0b9301031d4901bbf6403eccac56a5b9a4f4042f5f1695e5378c4ee7401527312780520cbb858b66510d0e45649bf1b34702a5ecee4d36dad568e0c9a9c1c249d81258acea448c8e07a51d868214424e8145412c9b8c1f05ad1ca88aaa5d0e0604df71c34c6357aa9b25fd7a3357939022ca24c8a5ae74d3b7693b23b50c9c008c7f4773a899d4fea8877901680a30a0423618bfb5dedcb18c41858e0926e0527a95061d40defe1e00fc7696915602c147dc169f91320c7c34799dadc9b008d1220d4acf534729510eab34e2598084551b222f0fc7d990cc0b17be126a0490eced3fec57802dafeecf9c6c103005f0d76e7acb86db88fccf6a266c9a0006e72c4eca4104de4fb17b3c44374002f0aeffbc2cd8d971daaf40ab492640408aedd016c298f516558bccf0468b028030873f549bc88de6cbb75e89ee781412775e34c23525c12ca7a174b022c920c848da7819197696eb513b7c31d60285078a43840c63b7a4134caf8edce027e51eed6f73eea1ccacf8c4f2f0198094dd0f23ddb885e9556a4859195a48065f7a6ec2107f285bc89dfd5c71b9a357d77e9195c6c9b47bff7018c9a2070d3ba3e6167dc70b0c478ea5eb16c970122f143c8d9ff59a7becbf4a6faa4b45002e3ab5669fe203f18b754a36b258060ef972c8240a85888726fda19c
def recordsBlock95 : Nat := 0x1bdc1d2eb599f537c51e02f2beeb13512d602819bd8f083f2ea9df3bffde8e380b8112c7ffc2f8b106d74e0dbdce0ef7b5904fea1118dcd533995a0d8349ca88e02d11d71baef347205938c323c9f43c02bd07db772042b135897ba32a386f606926b4bc5d3019ff99f1954659e50ed19223a53193d9139c236d620c32487e046072f0a0f1fd13ad40383797fadeb050ba61bdc106bc39dc519689ee5a1f0143217f0231bbc58e8405ab823150e8017813ef0122b245ebb4d8977e601001e6a63cb12287127254347891e7243900846ce2d805b65f48af8c4b52386f5008ead4cca1b752474efcc7d354f10b014454a1deea6de781a13a4ca3f077260422764980e6d993775a9d202c9f41a056308fb660f1de13e6e00b76b97a0d80da99200142fea2dd757696ec4ad064083f387a5877675d414e2003ba8b7220386000bd611615c9475f47a942041601918e3b66701dc47bf558f29a1604e814c06634b4fa69740f4259173edd07c502a785213e0e3cf491ae10b50e0840045549e63992e807e8d547f4c59db95026de76106848f38cc8172479d8b962810134f928bb800f6de811909ae5f7a414de759099661028ba711439e191bd0d85e99674dd22a9925388daef7df41c0d098bebebc460b7a846ba623d8b6f3810b2fe991980f0f50c1cfbcea90442c51ca515cb47063e622d8c47ced0fbcc0b5389da14ee7bcb31732827b0e541201ae904335478e7de4acbbff65995c78147b638e4f6b2a6faf8e63e94ed6784082eeed78d34d314bafe6a05ccbdbca34045995545499afd970f6d2c12eb900200071cafc9cda7a7dde91c699aef2198988ea5f948f1f90888092fe4a4530021587fb52fff05595fc2a081da9bc600976ecfa886482ed5bd1d447f00b68022d96345afe73aac49aca423880961810e5d7652ff129274017c77b2f53788082f263a639d0bfe1b0d8bf7204e200046371b0e8704a52a9028a432defb6902a9644835134080d10c3efffbd49de813565b740c01d04c9a209365d730ee808a22e3d1bb91d71bad5f892d24213803150b1adafd4561fd6433cc5df42ed022ad81df23fd316a0494395a04c81a820f7e1c37b99834492bfd82fcd3cf0808882465c9713bfc1bbe6846b12878206e9c912605689ec8a50497ae6ff3c4019f60479272d6750a021652921fef0808d5e46ffbe5bcd0af5700635c0ccbc5450bb9217e97a45d3e961ed9ab077e0447572995bea1042797940a49ee3c01549c914571f7abb783b06a40d349d3010c77d4ba7ea0e4e3f01e26b0730ed0780a6fdedecf17daea5d6f44329076a045792036074166d978cbcf40ee6de002246de99bf21d00cda58898fcb4eef8aa66dcc715605989fbf3ddddffdcee0566b669e411a4de38ae9e930b1d511a053dd57fbbe59e5b4055e9e96c20dde0019e9b87e24af3d8d9d4e0fb3ebeee8000706aff6f72adf6242d1015ee77703cda9e6d47cd888496c8bcd0923441404dada7b6a04838f97af06be0788820025628b4fd7a1acb0289c97b94c31e90091c8a51add06385fd4e9f69b66376c091ffde571791f1fb9387e2d1c1dbb43af8aae978b8054e7e175db4fdaeb751036d706361aedd0d65ad78ec6499e80130c733232b12bbb2d29bc1cbc4edcc080dde04dc2b215b99b08752e59d6e404becdf811c732c0c2fc1253f65c080014886b04e7b421e554e9588a64f9130149f753d0a21fe2ff5604e5865c085008ad282eb4d3766be1e41f085c14066043184da5a7aad7bd37a9e1097dc
def recordsBlock96 : Nat := 0x8180428a51181d870082f5f6378f84b0e502a2b4e87a9b28a934afe73e0a12203809148f6b772d62b41d3bce6c88850200a519632ffe5fa616b97556214cc238054639d6fd45f47151ed66a93e5f401013dd0c69e97784af47fc439594c86201423da97b1925fd00d97e1ce7a277f808c3b9f1790b9cc642bb1a2153c370c043446ef4c7634a0d223acae81ac40502801b028c5a270c5b2ba0f20bea20181606692ad928c4b8fd5106ee9decff800b48af766b1198b07bcd6e4125dbfa362699e4802a2c242da08e2a8d31dfc005163b8391f7ac80c7879ec18f49f181044ee3a8292f711ff7eeba207c37ec08e6211db5920a4d03b95c7ac777bf40568839d9cc731956a799d5d59873e6019c6ee96f363958cc74b0e49a1a077012d783e9645de77294ea9b39f476de80706d17180e12e68fa9b3252b9f404a02a446f15f67391ecea1b3422ce1df90d189ed943f56f86ec14efb78d136fc0102c81621466000f270716382b58fa0081bad5dead7293e3452e5fb28b8032054906b9174b59c988fcd2e10b4f2142c80130ac06a657f5b91c88a8d696fbb3897a9fe3b5639c31f308f8a0e743b004bb2f040fec5e354513fbf861d804204741cba455003e631ec05ac77b72c10207897af94d584617e1339244d55be01000928f18c8be52610007bb0caf7d89131d01d112b085eb73b646a45727b80abbb069aebb1873ed98834984573dd03537f6eaad19f5d30873e06efeca2001441f94c579cab33c02da28a7700054142d1b054cbddfb1c8dc4cccbce07be056529c3d1a5025f5402f1416cfcb7801049ab75a0954477f1613bf9f4392e80095bccdeccd4bd29e4fcc1bc784f6800d170eb143b2a1096fc983dfaaf89c36687f58273d5a207a3ec8742b2c42e01c10850484607ec6c071d62ca0f217810a8150e0e69ff0291eb9002ad490b4041bf1c427a2ff1cbe0384a883fdbea0b5bc7b3a4df107dfefde8755724df40412cdd3bb30d801e389a457fd492180120a818386f14e2eeaa4589dc6f90ac080cf14fed45c360c348cae861dc1ce030358f56038d2c907bb0cb666aa07e046ee0400389fd2a2190c97fc8e980c814ca5198c293c77b0d78e961d47495c0abb75f567c9bcdd0cdd6c7c071686a040dc55f97b63fd34c14477128a9b9d0202d8d6242f4d295517dc5d5cb5a1c010453093085aa2f1591ed1ef0abd0d80647e84b3c92f679683929319f1486604883cb787fade80d204a133ec00434022f88d7f6b27937b999611632b216b012b479561857de12d4de564cfea909839309e9d5cb3a12b2f014dc6d8d484e056d7e1de71a4c80f766c14285752e9033e9cb233fff0b71f08f647c269049033eac0589029525050d036d6d5bf7cc14edc98391e8b2f84dfe2c37f4fe8500517a0550a57b97a2b1c84b09b2edf200066f8a20568fed2b8471a5628bdcc07ab82873a7a91ccfb71d87d8200b7c40127d89da8b8b64cb81f62eb9380886027119f190e0fa2c0219fb2f8f9944402a5791c74954174c2c86e83e0286f801034ecede9936db56b03016f63d6e8c09a83f55fdf3f72703f9f1f5651888c0487cf15e66108e75c346e224baf2b0015e514cad56bc2b8ba40b5aaeb6ef79e026b969b525427422c218bd865c01c091694f18d082510d734f1f621fc380045d2e8743c59502fe0230ef53bfba5024282754d4ccb18f7a127d7f557841814f86bb17d3da88c73bc58a69b05128065bb2d5a28dbc8ff8266451e37f0ea044570acb4be343194b4186a4bb3
def recordsBlock97 : Nat := 0xa5e04b1d0c4588c87fae7a24cee4feae0d0511628aaa5998f4c4ceaff3bb0681281cc0d8f5cce320598e604bc6771b8303426ffd8b854b7a02b3d220d295000c0491c3b5cc8ae812e71fe236c50e05f024a42b681fe32ed51f9ae1c29b5f05815a42d11ef2106a51af0eb3dc0250f808cccd6b2a7b8123636b9e0edcda76a04bcbed57cff1571f28736c5a577bf1013acaefaeea0178ea32171e60d6a928157c24b03160a169baaa22a157c887001c096b735093665ed65e559c407c141e1ffbc6fc228d66249f14afabefcb6004c8844af8d574d2bf86911315f80802844446c17dc31040713c03c4ed14140808b04344e23fb49d2b435614f74ca7e7c23707b32aed18d9e40be313e5a6230eda552e811ebc7ffa21a51955704828aea4bb99f81ee0c4557972c72941804231b5920a43bd0ae9a628dfc6b7cc021984beefef55c44e57b95c65611c105148e81b3c57232a717482c86dd8128142c009a14e235e95667bcb46c384b814deb47e08fdea42bb6483ff97f400e04d496c4a4604bfae0d34f5ef59250b023f1724a1c3dffc504e75cf5ed19b5072f1f3a32b7e7dc47536a6d3a70f8200a104f495431886dfbd8cf336b60a1803336df853e2abb7673d8bd81e952b10110b5b26b08de5cb3b356abbec3f03809234f13a964c9a8aca47899c1414240ad10cd5b7b8d89e9fd4146cadcf7c8080f4f655124b54bc161030d0bee500022edf215f5351fb5f08666b3ab8f03011676dfb193f2d5b9653f2e0640af940904716a97056c953dda33e8ffa4a06041aeebdac281a19eb6c992c1d60501028846ab1338be77885719f0e64e70280130561262d61c5103d66fce7b62f8c0230e3891d3c816f8c07efe26935c081e0877b2c6d8ec8664174e98bc8d9750244d90a460d482ba2aa0471c2659fb011fdf60cc939875f2582982a88602fc16925f44f864e71209bc25a131f46bc050ede51a422a8250e1e88bea4053f80222c369db5afc1672352b2b10cb0a8008b600af64839785e98a12e984cf80c2e107fbf78b00f2d28404ebb59447ea0403d7c0c0f6076a932e24bc4c463f30e7644e40d97f341d1988ceb9c221700136191659aba3d8e9aac5c3d495c8080de6df8bb3b81654680c8e8b831e7f404eca03b6777d4d6ddbf810b9bc83fb02025f6e5ad06ddb4cbd1f047ba3217c8070502e9df84472d01f07acbb725f408e22650cf04d59884da2afda0547f205230e9dd0b5bdec865a37f5666615002148ca255a16e840d35bee8be3a99b0a610c1b0ced276c77ba87e779b9f8099d27bdb2dc18ed7c3391b5b0b3e96fe058022aec9491968010ba93da8d03ed053529fb728e234689ba7b0b5e339f8815afcb531971cf7a1f89291b2548fc8505235a63af9e07b1b44b8b634c3c020422f99b60c729b9bcf99fb924d53eb0f3f230611d1a63584a4a12699d9f0021ac51a91ed6ba97533ef95a5de177fc3c96728c87e85df47fd0dd313ab770e29759026e77b2020692e3bf5c0cc0e6021390be6cbdc4cd96d3793ad8b91858743e58a7c00de984454832d4254ca0c0a570257f5ebcce573ad38fbd6cf59e0427da89cd866c897ec5c60f76f00250112c192ff496f28d2c083728745d1e8143acb7c289d95440bc200297840a48148184a280193eb967fa97f4fad206a02d9255ff68bb68d3acd7b9ec1ffb8b038fe2e3360edd49fc85af1e4302205811fb5ee64b9a7a9382503bc243b902409719bd37d0564727970f8772a285ac02258dfeca3630dd9627c5b557cc
def recordsBlock98 : Nat := 0x4a0b7e7109199e81ff6dfd197e52efe1e0511c0a496a5ba6a70b40f9cbcbfaca00be76fa1af9eef589d693bb3af9787408330d1ad77270440a63c0025bea404050b15bbfaa382adeefcc94263cb58c052112aad816147a73ae1797758dac681225dfaad9d74a3870d1f2caf23162c058a6c013c01ca4e510e764fbca9c380554845c3a108ab39e7393f036ca01501a257c0e4fb9a6c7c218b0277b8aa4012e299ce8b8121f3821745aba86f86c00aec018792381cc87e4186ba101c34011c66c566f3013a401e24292fa40e54359ff362cbb3bc2055bd3e28e722b800cbfc3383d696d795ac7406749db864043752e365f667e9e7da0d487e3c2980613cf600c889246a47abde75b80573025953ab0ebb4a5b63bc12dc08cdaba034995c549e5742748946bf7e53415c8080041781251b3024ff4cbffeb0a47c04347a4dd1bff55ecb0600f49b97e180d11cf07ac05a911e3365120944f010813975e01a00d77ea11caa493942c42c52b495efa7cc28e0baefd81c9b5604a2cc0c651275b99bb2cc30a155be7c1102069e319a35ea37d3069480cb8670b8119508b7328eaab9dddc382d04ab8580a5129dbddc5bea45ca896a5c3ce4280288ba0bd9c48eab5f24ab1c76f857601851764061875f7bf9d03b51af1019815d3f07e3e0ad414afdc85b8d8955d435140bc1c0480f52b69af1d5e95cad6066db16c6b9c90035871ccd5d02856c0200fd5d6917f1aec5e67c4027c270a8287eebc935bf08e7400b5de8239ca8c08cbcfa96ff84abff4ef94839730adc045f094d959d3b82bde38eb13a4356d020045ea065ce0d06b1a9e5a9ac4f0a004951bff832515464a6fdce6b61b84c001598cff25cd83dcb12085689f3c24008418a1d4b70cd91f5856a610d651702194554a06bbcdf9dc81633a6138a801141a2eaed9f183805a2b2e166c4d300a45bc02c1b5d0a8953eb3ad13677da029c2fbe46de7ea81d401c7f5e1a14c0247de7cb79ba957dc9fae459d1d86900d252991cfaa3cef2819ded634978442c0dd8447fb7c21dc56fd2591026a2c0400385184b695b5bba3723d45a4514027e946942c9619646fc11d8337928e8116ad42ce46a696a2f0a9a467e8029c06d815050f3424df9536a3c8e404a3804746e5e5ad6109b3fde3b398e541060256eb8fdfb4d51fb99885d075b328f86df4b64453b58b349673f8190879424093534e9f34862ed2fc98327221aa36048a5e002f10184894119b309159336010a177d74a465799a953761b4615f7010d0045022221da3bc69648873f7148087d0ab67ae4b89b89e15da27bdaa22042b7b8d0dc16328ea6e73393c2951002a709230115c01766b37a3d97d4862014070fe9af1295e51f7c5e30db2144c145cfa5fcdbed34622f76e5a706bc201a1eff4986c4d78b02ef52d52dc1e0f0f107bce2e1a7e28637d72078180a878040a1683b3f791873e6e566353c54840295a2094deeb61b50f35ac45ba165a047cfb8adde7e86fac9eb92abdd652902140452e747a7230184bbbeced68538156700775e1531152a7a868613b94a80551c30fc4865beabc367398414e00e0ad2dfde45c2af1d5d1a2b60ee0b069038ff840a23abc96c9dbbad9000629380bc2f8d4ba41df237995991a51394a00aa22260ba79e79a1ac904c4ce042060415c3d503eb4e32c05bf8c94e6352c02507b390f0c3fb0c52c74c16eed8830116108304fab6deb1e0716d3b0db8381400f2f02b49ec228338d07c2df8a5c3c549f3b4759472f775cf594827b
def recordsBlock99 : Nat := 0xacc026a740a062d9da5823f1f2d818697d020f0eb2214c5fefaa2f39785dc32b1810e48279e3dff204dd5df24624d49f806de45feb315053064ea0655dc7061652a3aab85e75055d83779a4d80a4c03024527bef0576c18726a29acbc99f148118194da66e942dc1ababe1c9c75554dc1e5806e7818f3ff045d4a7731b809033c867efcd53e0cf4932010c1bf55a037461b6395730d05b875d6d38622ac0104f79b5884ff060f3bb4e41579154c899d0caba70991be270c0b6a8c56412006ec83080f9bab8ec378d205022e28911d7cf5e7c0516c4714d1e48fd0e4d0104d7b45968bf7a8fbef1c76808789ca43d0a1e0d2dc4aaac7afd66c902a7208bbdbc7f52891370d42264331fc8da02293f5a5f8d0087b3e6f82a0ac2802014db426fc0a63de734ff018837cafe05428cc88f0318898e9897e46a82e3860427e1ad07aac5a215bc18a6dc105380e861a6a5333b06106b2d6e8a7f329b813dc854dbbfe81c5cbd29b1036893880998a944c772c934adea1770d1f6a800ab36c4dbb8b867cfbf14d5fe6240d20211d8037357ae363a30576a3ba100e829ced721e0dc1dab458f00de6a50d64095a61394b9f353dddc644c6d5c014404cae52c9b7e385d5721b2859c6ee26051c4b42fc372690bae0ba43c8bd29f810e97f69b143b9237a88457c8906fe40444b9bde89fa759e0cdd5f424142fe0d06c78ef7e49f46a3de6b55aecc534023826ce1433abe33b3b51a201eb2998119e145e174ebc83cd4a1f848f094d80a5aaa1af1f2c7d3ef64068c5055c4a0a1c39f17de8caab6b0ef72cf10abf60e0990ca2321aee418d000b35822a9887b70f2fe3f5f69fdd980bafe7c4f8900309e9b1c16585f87aadaf7bc48f7e84418dc8fc00296f19113a036e7d7c140225d53dc1563c652eacd45235c1164012264f7ad4d9ea7d33f158273fad1c4061cd195e19eeb0c118fa00faab8b0604bbfd93a1ecf501055a1656b8a858402b30d9329efcabc0afc671f6a44ac1011c6741d6775da21ae3e0a98416d60006fc858877a679ec4b3d54fd71b8216053377085c3a28b03b4d02a1ad33e23023e9e0043cf34a0c20dcfb020790928695d92a033b928a4bb6fa8abc8c0fa8088e3089c6a92deae0bba050d1ba066024f0c740dc53da013c9219104e5e220218f14bd36ba8922d21de6bdf5d2948111588e24187fb55fb6d6356ce31b9808ebb9b6bf24ac1f459f686e3230b0c020a7f207bb269ccba249902d30409c014f20fab1f70cdbd5a836da362f2c280ace9955ff3047643fafa4a104f497c044cf94e428d707c634191f826a8226052fcce292e78d5712d292cb76e2c130294d0f7023c13acb6bedfd09a9531a820fdd817d9af9c858cb5043a349b884580324fa3419fdb10690b96e7c90e220504b6a324d2a12368ddcea769f1c12004a39d1bdf82d08bca84752c78f7100002089bfee592be904b61b4aa5b83f000f290ce1e0084602488a1cc5d74b2204f7049009ccfbdeba619aee2c48c19012ef0a9924164af19188e03f357f0f8111a396a6d86eafec504de703d9564c0989b146c6a1e2f7e7d7026d6ef6b280415e3ff0b696397d7281090ae00207011a68f7711e48f0f596828a5f000dc015b6d01909e2fa3ea71ac1ad879564011073cdf1b912daddebd5eb33018b1e0502dc05577b25b2bda44631fc36c1b022eddd96e44ea722d795ec753fb04381099acf4fa2daa083cdb389db66d6580536d98e0b871fb65a584d6cbc932d00aa60daabf7ed4a6c1f6270e8b8f
def recordsBlock100 : Nat := 0x13382c617b48ed45e682f79204b8131d4890206c7f84d43796c9c78ebe9211ed820292342038c2726cb59c7e84820d9214056a3105303693d8c4d58a47bf741ce048a1462e5b90611ee58e25e76dce37052f82729aaf0e852f5e958fd9c2a3f0143ddadd2ab2ff13761d288139dd1f008280d8a4aa3884cd1e1c7be2dc4900045df88fa45a63f5cfc48188edd214202901f5be8568a28630e5b2878b6a3f812b804f980dcf5ef7334b01a87351e80158e56d02686633dcd779db9f51c6c866d797e970ff54a0894fd9e673fbbb72612435e17b6076d4b05e81e5321b7920948ca00a22f634eabf6a7bd4aaeb4089fceebff33084d998aa43faf028b2056e6d41caaa328323ebff1bd51129602a4970be79c1a2fcc7ee83df01622e80dfb520876e01b7e50a919ee984f8d408cc0b40307cf4d980b32e3f7a6e8ae0323dfe6c2ecb1dfca5f9beccc6c4580253e7bc26008c05fc7f15712dc522b0157c891e549cd98e5185597b2152ec009af18d3f7bacb8dae427f9a1d2642804c385e2ee9d47145e33627155f72c302334307972fb5fbcd947166b4b41e00ca8750616f6bf544d99ebe168f6eec8099f49c455cd59f8c9af29dc90bc1d8044748abd6e456c8a3d196cdeac7baf029bec126bb529022c9b43012ce78038202a4061c9703a303940d7c4c71917806e6e35067c2ea3cc0c3f4bcf3168a4051697c5348dccbf4aa769f9243dd0f1d324b76d39ea497d278965c6c4571a02923f6425a9cd3ca2032cb050cb38cc049daaf9d9aabbb5da28f6c53ffbc64327ee9b4b4625d165fccb8d282434530248dda1cb3790ea74e478f2c335f18800e57c7745f94deeb45ed973c95b8c001f9fe4f2f15a83b183f8241e44089c393334ec192e710443f571a3386154d02b6839696e878db9326a05c96b03370b281db6fb49a3ffd34c1fa9e72dae440b08e8503833c0c55f60b4902fffc5e0a14808e488751674e78ac26240f008052e557bae95a10f08f9fe5e2678aa70146de5f92f2c68f7f0b3ec594a86210113b13f76039dc1b75b463f55986a9802738fff888c56c7c2ed2abbf2c754a029375acfba046b8c4b4ca9659440020140358f5761807bfd56000ecd40ce4411230e26ff04dc689f52d1cb9d52042035f2a58e92beca72e97ddf33bd608002bf401d1cc2e7bda1d7be7a65c2e008159f386ea23765bdc22feb975c2852806a1003027e0b566389e95b85e5410e2a17290aae104413839a3e3da320e2e02176e1809bc7a8caa94d33aaec485f8a04fbf84a356176570dcf2711d915140812f30bcedac539e9616582e97502c0453c98b9a3e0f9b384ec1fc281bbfd02bbfcf39f656a03ff2e08ea66064d4811bff777fc7cf6c72c6beacd7f115240aa2a78e4531782fc1b5459054c311e0421c99df1747a4572e6c6f29ac0d9600a86acd69ed922b9bd995c4fc9f716c91d9955ee6b2d22c115d2fc42a938b001e25b554bdd364949a93239d2e6abc041d71ad95cd27c5bf84ad45516955f02b7b3a05ec8923a6b88426248406028116f5e40ec0f9cedbd110ef6ca5d584082d0759e390e6712155c3fb0a6eac4076698efc87a6b7fe84ba0e01de15600213e1664c269d6ec9dd1c5cc0ab0da81016df2a2e95b7202376c8e481278ac34709b343761973dd2c6096df5f4ab604d39072f34665cf3515c17938dde2a0508befa16ebb0274a21a2104c032b2811c403fe2d8272560cd17ca822947380593a88d0ef7808cc28109080cb410e0a0095c4560b8a47af5370113a8f
def recordsBlock101 : Nat := 0x17c20212f5a32fbd4492bf133d0bbd2d4f805a00b310e9ea0886e09bd57f29b841012d73fbc5db851d178bc1e2f6a893d404bf748492076473aebc599cedd46160a098c2b25ce953fe363f494a509bdd027975bc1f8d2ad07f8405f1a2f4def0115322166e067b0719d0be5b7846f70301f81853c4680136728912a79212032a00ab6245eb89087730bb3e718b0c4023e3d370a63473a2e2a41cbd98202f8148e8127c0424fca70a49d66f05af680064e3c5b2f85fd15ffbb1b000309d80119cf590a35f1f33d85731372974ea0fbecc1dc18d7f5f9c92e9f7b84608200a085a245229f73439e09357e908ac00a760224b518a5216057876c0cfdc842abfb40b7ee98398f609b01a91124d00217c467b7ad979fdca802102f09f2081203f159836b02318a887868fc18f1c051f0a1c9e4477a8f8d2095ed844506096fe397bcef1af4e6c0819d86e0212023c98fab041287823cf840627a5a6606893366a2fb874ae30fc2870df3d3546a09566c3bf61b6447b5a0debbd9c805a21307c3bde8c6b0caa565b9363e3f0250f58882aa44a81f1a42a7332284e01319bce8a3a145bd49dae8e8669ef500a147c33c7fe4ec37e93241fddb2172046cb7e886c6748c5081181d3f8b2100236f96956b0760a6f51e1b022f1a6981124b871b6816033c82f4ff2507934809636211d0c5b3528ca7ae643db37a0020ad94caa41f3bfd16bcfd244c34c9025c7fa38bb7c51ea2d6dceba6012638102e6cbc0ab205e5e2928b0158586dc053d512f4ed235343b0f89c7151ed380455b4043b3633587707c5491ebc83e020923d0f08b87959aae44f76891f1f0009be87e0ce905d528bfb573b2c13180015ed1bd79a3d6cd3cecc64d85dc7b29777fa510119b898decf7d375d046d0118d5ca498ca4a30460e114d38fa37118440a02bfaf653829249c281ecc1c40925a6362e455c0f77e95b562c6c782042db77cefa214ca116ed65ea24b4700502bf3694fec1d8befbc35fb10871e01225ad8c98993c8f737ac6f718ab87c08c935fe5474f7ff96b8918194868d8081f5f436e2bda42bc82555eb05cc4335a0119c044fc1e9a0ff67095ad8ddc815270c1584e65ba35a4b2cb4283c3480516df0c3f74f32116a034893b068e802e808585791babba8cf7a9aebaa47701318d3341f93093a34694079bafe1e828180fea974f6831fcb86613e3789bc0606ab69bde2bc336ff110bdd4a28e40271dce059638e5653a2fb8ae9e947302390cefaa8f72da4a1bd373f3d6a3880a014c3301370a0e95d985c8552c88808e5e650329d7e2a9ea6d3cff24f11e4826b96adb007f3544118c39659fbb401a94d44952a285e99047470f3bc71d825351ad7d09de65db737f2fc8ec11a4067821a769e6d4fce268161034fc8ce02064a2fa3b78db1c5bd1872cff8bb30002d693a0117204e770a6213292f1d000c9642ec39e1610c7066a2c5da38e46e3c61f6e771fbb109aad6424370010042a6d05eb7f9ec7eef8339a7f92483020e91f8a2d88479c264d3d7da7aa41498305c3ee26f3edcff11a65faa3cdccd6f37dfd96a7e951dc4e56ddbcec9080574d08bfc8a4d10f46205c691dc0fc0283924ba0e171bfb1a8bb8c73158a6086159b3a4559f265007c432755840180623697220bbc3187b068c00ddee90204eed8b8f33782cc992044c32407e3816b16151ed33abb729412335d0e7a440158760ada3fee47396482662fcfd21805f79ae3e322614242ee77e3464875604eaebe7f0a7d7635b50e17cb0ca
def recordsBlock102 : Nat := 0x78604324eff880fcba5191e1bcd78bf125024ee7b5492641798c19ccbbc5069858709e3310605c032dafd834bfd8cc01d7d1478c89e94cfda21fbd04433189800436057b5e332fe3f7f6cc54a0604b502aa995fdb4d0c37a200c1b9ef80da7810608d964549abf611e7dc76b0ef2440a220229f3f09e38c5a03d2ecd3e96e0623eab842ec7e1699e2323d0bcebcb1566f1ef39765f864d77f9435baef29010557a0b705c23f3303904543553944025142e46b494c70337187439577ca0008763f39cbafefda9a315fc6d1e4b1095068bbc0295c4a20ccccd915a7a4b8104c07c4cf61149b4cc0decb454029c09c57bc8e6dcf31a5cfd601291703a8042313843f4b1311e1967f06575604d011d12e98e06b2e1e84a0a7bafd67278aaec549498587ab8b75be6a8e1345ec0973ba6336d7f4aefb5c054cb3bf64654a0c97567b3ddd4c1ea3b93bdd34960da86080a6a5113db1fd55379726727011d6563ceb8ecfa9e78c6b9210d08900a3868cf326955968b2d967f43c61040931fa381bd05def0a0f3e9995f549b02354d32fd2c90e1b79ba92153c2a4f013d619cb85dee68970facda863f127c066a69a726f67294e5b132ffb123c9a346b39c24d760bb73719f8aa1a1000701214e71270417eedd2c5274a33700200dd29bc8f493c95a609afb2f9e7d26405b615f77b1da19e1c1d166ed74e91e0403e181127a295dac5def382e49490017fc8ede4426e96b64c678e50182470155c4da585558c8fbe0235fa1fb124808d5a8e69700032b7e2129b3e85292602aa1c7e115a8589bb2d04e512044910174bb4902506012db43038380b9726078ede9050af0e8bd5da896a026b344c241b2ba12f6b8918a4f848205340916134636aecb66b1b5f4f017ede73114a02147d1bffbc483724799b92d732804013dbc92c12785de059acda295046f6008be5f1d1146351fc53a405f7db03820427e93f8b17256e6ae0ac5040064e102115f0e460b4b8b74ae117fd0dea7001080be1a7cd9327598ae82108e640d40882a0f5aa623a3859586905987fc96200de508e1b788fc20c3f7f82a7ae4a029ad69f717fcff9dfa3dc56bd7ea730150e84778e0f9513656f971cc7cc7ec51f156f0bb0452c30b6f8ba2fe489ca045a39fe5823d298aeae1624d486e49020895bb1279c5c3546b17414ad721a8117c05e4a9e5fb242f36a99835d8cd8128d339ef6a52e1e6f764e4e1eaf12e07795210cc350c0b173e11730ebebd9024e1a1efcfadf494bbf05f18eee27101922076558b1e8100dbbb0177f3f9213e4e2232a3575db678f10cf58b789b4093c3978d42e2ca78a17c290d5d74d802348ef1d777cccf54de926e5486a6d811a00c4495c854e0f2c57ec19c9f91c14c58d3d5a768a8ad1f98c884b297aa02db492f27e736f483a551f94e72e461c00e39590463db21eb2f605f0497228786562863ceb9fd4e12676005a4836400500749f3eb8d647aa3a88de0bdc881c1c6380a66da830518dcd0111990690128b8b05f5988f91cc691f40da4278a9b521caf6fa84b91512056982c901c412520e5b776eb876a04249e04ed41a405435fbdf8d30415d9048cf100924f301055347f7a3d76182d8bc674e990749180a6597942abc1121f6e266cbccfa80445ba475838a910b5a21f2953629e0038476a0936059ffe78fefbdf73be4304459caee70941e008826e3a6f2027b810047a4f94f8e4abc7982872e3502740a97017001d07136d75ba99f26ae9f203742268124c75d27322679f182f
def recordsBlock103 : Nat := 0x1cc32cea5859466f2e2a94437879702496d0208eca8a525e37eb41aadcc36373d581592b4d4e395b394058a7f5de6e5c2c08a91cc5086420cca6d09c3dbf8e04a0b7894af3ec091839bfee072d78f7a2055ec1cce169908d717d72f36873f30061fffed13ffbdd9c542580b3b34b97c08185cdd24c2b44371a251b730cda380582786a1ad1f19f6e8586aa5d507a50218759f163d25201656d5c6f71e3d20a4bb0e186bbdeaab6491efc3daab9786c123ddd869d22877a2090d0847ba34133d8d035f335afbf196fe2518a579f008e0b5dacf72c519339d2c10f8381a815786177bd39c900ed00666bb5288a8084e69b7a2c20cffa097a4e68363a16046829a9a97ef76ab245adcc4cff1d902285413fb87b86d167d367bae0df2e948bd324c40a4c9e3dc47aeb8aadce400d5e3c1fd7bd6d17d4dd647af6d8f040a513615a221c78368d06ca625767830423c57c4b4ac72faf6927b4f287f2e029215c9280c6fc29e6ce34bae57b96c6896a21c20ea1508eac7a7734ea34240a04ec8b717a2d3024ddf9e9127b78a04b76f725f98a5401fc5414eba39e8601423943ef44f97ca68388f53e569e340809f8f7f82f4e2fe8049b7f90ca06a05824f34feebc577ce39b95b74c378802c24652caa4cd89a6c92c726798bc4809362db041bb2ff61ce0097ae2af9687c4c669479110cdf534fa6c67c64efa04f2da14f7675dc6e38d6909367525e01816c259781b83ac86634eb14913be014423b59933b532d0f4faacccccf424088a5e2e9f02dfceeaf17bd15d09cb20421ed43b725e68811b15982cece77e02604ad540395dcb07484ad7852b3bd002265ffa422b3df6588f9bafb24b96024c3ee62b1bf17a9ff48aaa8e4a6ef2007719cf05e5640173123e6e24e34a8018132864ed58b2f95db49c29c03218015deb613c088325470bef81512fc20009317250319422f01a6216b5bd741620060e78f8b05b964bded2f24c09218f0258ec5b1fbb9f3082ba6b8b1947a5482856499720118dea55396598d8bd29c0aeaa4faac4aeb78edd1f7558540616089a969fb7d30f13a5f177e9345428a02a4149bcef9066dea0b6232cb11a568108c000a70512f62a4aa3b0a468c0840a134e56a0e7463138e4d5968f3dcae04039ff1effc744f5850f86a797a4af0269895ecadcd1708c6e722e5b79059810a1abd5d05abb0e83385ed4014d2b804fa8e07ee657f5bf0631a2a7df7cac1a6ae315bfcac3f34ffca9acc3a54d002013c8ee58456cb0be853f2198ef2a86a7fec7b811e7b8afeb5b8552420ba00509546a292d5b13a1232cf5a7b4d9604766944bff3bfa41ac6878b6c9ce5401841f6923dc3d1192f6718230e300a8222fee3b5c958e7b5e5cfa0a144d2980a0c69a5b5dc425af63f1632342a94a029d5fc4986dcee727abe114ca4eccc0990c804594feb11d6eb16cf4ee22512da08d3559ddc5161a4cd24ee9734adc2443f42261fc044ddffcfb3892d69781a4fb6405a116455064d2e5a07b401d0d19cefefad7be7174096cfbaeb2ad2821c1c86294a0bacfa44fc448edc12f809a404a99ad438fb51af4438f7ccbe80a18fd4db0f7fa612c8ef6c9f8984bd1e473667f9f32c473f32f027634b25c812ddfb5f29f5dd6bb3109a3ed8e12e8095a06bf021ac97f9b149e590ff810e044b7e1cba000d5b89104c7a6bd61b80256e75e3ceb55959dff66134da1a61011c082908dffef21cbbdf10d60d13040e5dc6f820bb91b3952f2c64dc7fca6041549f181d38582cdee38cb3196
def recordsBlock104 : Nat := 0xfa60359366ee718afb68594cc34ec4a8110152bf4a3b6e2dd6130b55b7c28c22d01257d100af8cdbdb6cbf915a84a75480a409ebb62c3b4c1412c06ee31e501c049cac7bdc7b04a35694bceed4128e702949a87f60f8b21263127c914e0c03810c450f401aafaed97ebd6875e96018785a7994585f208e4f10f43bcf0fce20a0367f77dd9e5d4c8e036da10e3809020b193fa5506a89911a1ecc9b1086f829091a562ab4fed3df1c2139ff9890401868ae981469454aa2d7decb499ce0121d13e9b239877b9d3f7d12ce4f80418ad809052c9adf8b052d23ecd318020101f10d057b3c70757231b5bd820764089946aeb4dec2fd52dd425ec67dcde2a9c184eb756346c74bb47b0e86401c02a32fb492789f14d07160938f450128f1a6f8307b6afb0ed70e02164aff9b88c2fca0f222f74528e5ad27615f5cda4935b7d249af12306ff3eaccfacf0171211b8121432c1a65e8f4aabb8f33f6828bdb0bf2a337cd7649204e3fde9fcc08c4a8480dfdbc4ff72814124ea5cd83c1a83969f6bedc3f3fbb0af653b4bf026b366ddbf346e3aea5cbc13aef019815d84a097451d1795cfa144f06b6474102a45a564f1f032403521b4b1872ea050ffb017991a5d4b91d56bb1638035029510fe8e953c7a2ac90fd1922e7359232998fe9690f3bac92c1630ddf5fc40ad6a70359ea58f6d2ae970e9934fd00b74ac8808b59d4e95296ed73925d410206874694aae69990406a42342f8898121e4c41ee4f31d1fad67749fcab50c3a744a9f0ae13158706f3a3b6754fd80490b85b4440ca76407fa1cfe6f8e6a0c8842529861f1ce3030ad894f6f04000108d9c46e520b5af5f5f5b63b979a4001f2eca155fe729e59ee94e9525cd0000093edc99cb81326a435bfe6d879602086625e4e651905ead4730dcdaf33cb83a82012f67f3aa9d6b58de133b42c0701ae7ded5b65a4bbdc1061412214204ff47b7290466816e2d0f8dea5cd15024db2b4476097c3445aefeb1a8f35980bd620e8b86a88dd68ff5f4b34f5e5006fe092a97b74fc0dcdfea6d961ef2a043fc69feb9496649b053ea4d66c2020230aa8c9e054b6768d25ce59d10bcd811c41323d82efc5d6045f335bc15e70083b6a3aecefdb0de5a6c22877e642805311d5edd90489c3a1509aede04d17026f4dd2ce85a76f397669e84c8ae8c015df289493cf6a1cf72a4df508708089229ff1c3f650f1cf5c2fa54a4aef32051d782b860848d57458a109c44679a024ad077471724d06e6b6976d50628c8100a26b9ea0ab7410067fbe791c0a34082b36341a03dde6d90771f87bbaf2204e9376aaf43e9ae5bb1b16338d4e661a35d63d3ccb623dd5d95805c9999d0013c30a5a34d87725e6dc82bc0dd1449198283621be84e9e2142347c5952f24042269aff680b66e8cda6b80e510e650942e1a9e0823a3b90990cd2dbcd10e005dfb5e29c0dcd01c6f90c50c3cf990003576e56372be27a5e171ef4f15a3e044cea5f06acfad2d2db8c20a032e6302168541ddb6bdf43c9f658ae01be8f011a08ad1c0dd8ceaf41c96850a9076408a84e54e27b13c5a7913750c2a3cc40440230c414907f47b185e906291a3d0202bbe2bde133594346eb65c43a90a0106c75cdd422c84210e7f50362a1e980a2e8de5edfd7b05e3c9adc1fb5e0321a81d948f0de5e33af6990ed22dad20022f13f7e19534689b158d377cd13d70695b91c31efe5c20869127eede15eb009dd1ca82b8c20b18edb9779859ef5e025fbca39bef8d6394cd07a595a6
def recordsBlock105 : Nat := 0x480579b3606854b3f08f9a9fbcc03b7e4016b0fa26f5e02fa9c1b739de7943f1809541bb3112aa8355eb55e86d639e1c094df36c706749a0419d11e77edefc4062304fede194be746129847766fe7904060ecffecb44fb879e6990385f3eb815eb5d1723edfafb31318cb72c68e38081321ebe4ed8b1333d808f50a78fb20564bfb866c080632dd74c851ba2d390188850bbf028d2b0092b7d3ba46bec0109709fa87415118ae76ea5217c79e00009fbd6e4e9eced2414452f40e242800b30e82ff0caf4860a0b08e5ca2d370f3ef63386efdef2fb220f4d786dbde01243119b5f6a31c085a0a75065c8bdc0a887d9e91027bd914e795a6457a42805855294249140afbbc06cf04ed07bd025d55f612f5b3f6f41d42ccbed9bdf00a013c32bca734299705af1bbe423f05447fe0ea2e8c9367ff89b4a10c6f76040242e8d6ec900925260d184ce5080010ea988c45f98c5b8b2debe04bd3dd012fac952477e8f8dfaedbce7a1a79dc082fcd262fb8ab24baa61312853ba56046777c26307d9002cd39d7d7ccdd2a0258597fb9e0346d456b96a6065d92081975cc16a04c329f25d55d919ff5f100918f99f669c6333e9d65027e8aba58048149b9979ec61dd0e42c90a73b28a053e68064dac6396a32dbf27b7278260201c1a23d904cf8e6df282444beb4a40b065c1498e0ff9e5bd84e1b7606f6a0d7bb3395dfca37415846198d65e7b602a44124854e72ab2dced42fce0ae9101506ae36c0129bbae6799d0cfbb1ee008879c25acf7d435116f41c1a492f72020a73742cb655161f3a0c98ff377b7022f5ff690caf1789405ab9544f9bd9079151509b3681821cc3d930dbdb80d400e3ee678688cb09cfa2a4c873adcec1e31600450d69b932064598c7f3042f029020e1432b49799c29fca830ddbfe80a21e2f6efbd7ed986680b9e52a8b5808efa79e25e956c44af3a539fece07e046e68d56eb18a1d47100bf070c1057021ac4d1b62b7a1ba09256f9aa466a50120eda6e1c850defe6482759538c85008624e63727a2db9366784f384fe4040a559f8dfabe0db878fdf29cdf277fb02468c023ccdae3386f9dccf450c1430089b8783aeb37f0924d684f09fbb9d4a0a41d9ae8e4c22df9272c4a0d56af0027169d50fea4df7af0a802d481880315aee9f5a39f8c8acd4060d04725885816115a60ef3cb72da671da21e7e60080a2b70c613ce5427fc6a31f15654692025dd3120311a74229f549a69f3710b05a1416dfe6dc6977086bdefb0203ff8291c751d659a4c308b82a33a8bc9db8063e3b628d6fe46049863fff1be8192041e2edd2cd8736028d3d83c9e3ee7402248bfcd416b17cabe06424c296ea4813b66f0f3e510ded88ed56b62149fe83444de8eb65269d1fd1f2030fce2ff0040b4552bf0ebc19f3f92bfa4d42750003f4f960cdf372003f90adb90993fb00269baa6b6a257672321765574139cc3c64a6750fb9919b39de18c98c84c04071824307a5c1184043e951326512cc01b54a6c7cfc0bf74189e738ca53f390246fd8243405bdad52b87d89153dffc78be43677f01ee865db0abaa6049aa204029f9ee4b09268fa2206d9f308d5002c200fe0e1b53f6af4449a211d184e0d2a52f4775eb444f873668071bfa02c0945808b7aa43e387cf5203a1abf0140d6a85732295ae941d38df712fdf0190149edfd628e7f1fd7c18f4bfd4a0f20161022dc0273bb5a589d1e9a56903f00832f4e08a17e86cc14b55d9d025aa604029c12c26479994475e2594ce4
def recordsBlock106 : Nat := 0x1d16045b674f9bea53d6b755cd87f7528df0200b35bb6abbaed8c5abdceedacc6d011ad8092e6bb087a8e9343b9b5b3a2814abeb24af173cbdcc967bc67f34d4e04c5f9c16aecf3d708ae55a8dd358d102235471c84f7257b492edf66877c690ebef81a963e86d938b56741a610234008ea47baa6ee88488870eaaadd4fd120434dbd2800a8713e47adb84591b1cc0209c6675168594ff9de523922c300a8144d7122d32d6f7c5cfb14641753a200211c2420cb1f2844996576d30b1d0e000101c72a53106fcb5bef5155ace861c0c5c9a463a5a8661aa72842ca445a812c764e3c956f6a33bfcf6cc7177a1408f59eba65b5e18a580cc3d56491b4604002e07e752e285c6c9ffb70a8766b021d9822124adf55f2bdfd4086cdf42082a0de3815e32b1deb3dc2aa2927a0c56c11212144cefe1a485e84df4f0c040448bbbbfba0860164a77aea686321402b87214fcc0db3d1f1d4ccf2e2d741028145ee01a67abf0b42e9b255e5c4c8082d219a3f6771facbe84c7bcbb9b480250ce469d2afb3301ee545f8e7a08702171c71f3ac52bd97e746d5182595801355743fc72e2d47afef99bf513c0180860f694ae582c8e4dbe5a4956a1d02046d15454cb20e6cccf7040099ce8b905a20fc4888a49a7f4cdf8148a1c74001121aabb030296924d83016955d39fc0808f42e09377e21b4177b5195a3b420a1a6bf1bb503b7c9685fc34a93a2610207aebc8b3aa315a551cda9e4d080a812ebf7ecb8f802ca53164356001e2c40a9fc75874b376ca2865075a496716405713ad312090320ee22920baf0e00302870e9816d34fe8020c66096de14570983b327f55b667ebcd9eaea9f01f680020884be0d5969aecfc8a924c56db3ee555c1f4175d995b0d16529fa4c91fb015bf09a91bdfc964afa30f210f4be601517df0e35de405acdb3f403700f9f808445656b61619f1a924516b30165200263e63586ee132b73590c3ec23b7ce0206e21d5719ac4e14b0cfdc995a853871cfd018ec0ec2fb585dc3c973a849409adeb458051be0879115b5b4eca20604936ca943995ebcd7ec1e6cdc4ae7d050f18d33d55b844e7130e98ad4169a80b4542eca0d30a6f76b9f5d179834d80a33ddb60591d69f2eae1d1fcb4afa00475209bc94fa30562c201eb68230fd0292f84b6a54995999c69581d699a948f4f2451ef90109c7ee8431e4479df4c0d23ddb6dfe408f81b24d913dc9c0d204e860c1bd4d746d7fd669704109a04013e351d602d36885172250eb87de9a012c22faf5fa686b0ae1e2f126e639f008213521d42a97f8a7e463db609af8e054a3ac2e8e00da746e589807c8205e022d1cd33a3ae391d5ea8cc1530669901532fe479a934866b411dfd54ceb4cc080d141b00514efee6cee9a45aecf9004f82e65502b11ac2f9d8e280a6a7c500abf0f12ec6ca906dab413e7e039038002411d02c70cb6dba1e632088009cc3d882c073c80d133d56aa8c8d7c7cf6504917b38e82ed297c1d1bf0789f7df0d5be2955b25ee085690d9edbba169d810d19a406661fdce329522234fbf4f00df80b9d28ec940eada74b40151c3ba1a13d70cf7ff3305dcc4d55d151049a021c186986533cd39e1815535a7469d01279709152a5f70276310dc351fdf7009d0ec7982fb73df2786967476541a603624475f797a4b6de166e874d7a0f302080d65af6f0ca115f93786d0e88388131d5754655a44b2e8d55892de100c408d44e661b4daccae159fb118b81cf4c86d78f5de7820d12d5669855966
def recordsBlock107 : Nat := 0x1ba2042b2206a89b5af51a45fe5304ad94201217b86fa17b43fb1d4100c0f65c9f0134648f58078e994e7feb4d42c2963c568acc898f332df0795836c290ec62004c0ac1c978828e82797c76a2ece05f020ee026b58f0b97542b0b0e4b3ef4a828e76841b71fae68e90e7f0514e866c14d949fa0066d818c46e8c52c7cdd280a68492129e81b87eadd47bb395c28c0248c3f388072eba0fac7ce4b7a90ab0084cdf14fcfe7e5b48971122adeba4c008241436b88e3516404401dd3ae2061f34150ef5cd72e4625a93f06069dd0002d3401772d7b8c8959201a84ad7490f0119d3ba71a92d569ce6b113b2e4787e46547b60e190d087e195635ec32380557c678e28bb8ecc2e740883212e917792df408673992cfcff6a7819496e3015de2ad83973a91665d0de3ba46f7140452009226b568629b0de4bc464bb88022243fd0ab0f3ee84d394561b3423e1d282d8d1317ed9c695b178c1ad790a014d8dada951d760274a0f8892264400084f82accfcc9e6e9b16b477f300e040a4f5a200905292f9e637d5524a9924026b105e8f9851b3d070193aadd8c7580b5a21e7fb56a012d566a206809a49409d871d79b975b596ae9958ab264fa60a1d14084aaf1b1124027c88f303922022cdb0110170076669c8e9d5122c91813e8014c93a80f7dc60e9dc4964a48409b7672b1bc5507665220b31e81202a056fdfd7f3bf47c05e815bfe60579180232a82dd5a91c5b4086b8db8c1748b815e986b492be944c172cea1d132370c0aeca7a9fe944736eab30789d1dbd201683af5ac0c3235a83c7f2b88431261026ffbae581f42c056743641586e48b0051a1b49b20c74005b6707a9f6c0cc8004229951dd37d24c966484a5ac5d1e00695e82dba989fb76cfcbc40663175032ed3bb7f39a81ac99d4220037e6d40126c28fda98c145a1ac21829ecde31c092afde47092b55ddd76d7f39ef91941b534cf3a741049f4ea5dea30eb714c0240fe3d8575c18d5939f41c1334464814c6f76677d6d71ccefc37593f9820050b35bf02e570596f16c85ac8a1f18c8c58e67a40dc45ca3629299312d58c5017549cb7e6469c3408c25f414fd310813f90679e9156a5cdb6dafe403ea33006e318b9650d263446e1f861bb0426c057ddac946f6110bba9f91fab02e10005076a9651dc6691a605b5055da2ed500cc42a4cc24d7638b92eb7a14728f040d3d4faa8f3e059544e5ec56447a04a05299b64ed838161c66a1c1243245090201caf4e8311a9c2b7c000332e9b53816137914bb39d95351cbf690ad56304084ae3cfd8dacb538fe5b0370a4db4e045e3a12b78ea7893c2062649397e8e4f1a458b980f5f5eb52b8a338d9a0af01b38426994e64ca4a3571218eea63100d8c6f8dc830bbe3794e27f1a6d9186057374aed9c346f9dbe29d94a921ba2001b04f8fe7f0c64386f58d75c74f46803859d7372d4e39ced4b421f32cba30014ffb5d979455360d55939d34a51ae2948738f70f393f8fae1e52466091d90e3f198282c8244904ca48118a7d6d7012adb05ff6286a6f4ee71f3c4d38a28040e64aa7aebbfb8b094122b46ab14e2856c9ad0d78395f2e39f055b3828d905af7475fda61c06efeb4e96a07281f814b7c121a09d0612dbedf6fddcc235406d81813a81ff35f4fc2149d2335b58040823bbc88eeb31e9666e9f0d240bd021ccdeffd43e7f50f36e2a80676c22810cedede7849312a785b9c75e382370796f5dd2f6f553980f6a6aea38891c00480fd1260211d017da98551d028
def recordsBlock108 : Nat := 0xd000769902af8d17681fbe0a8e0d28424102267561af8d5088017d8c701f08c4c80b426d9eec13b6876abcb47fcfcd20406649d8e0ee85967801ce83cf0732201c0ad54a6a80fd794bf5671e8f659060207662b156223c1ead7ef6582749d0014a34b8d34a219c93f9353d0a3118a414d26404d8bc0e6edb5f5264858dd5004045c19d554198b3915a48d95c2ea7013f499fa56a7a9018f11189f27fc838158573c9c4e112403dae8826b2bba9a08eb6b67d2212ab6ad8a150b336b20a00bdf02b13bf279b407106d7d53fea500375fb382e0853e2111b4390efa1454c9803e05339eb6e16b609281a21a3b01542de0fe6c5c328123b99a7c1d11d604977f125958ebdc9c451681ccc70e5034d3afb13d4a453099aa2a6da21c7700cd328b28f8fa66643069ce8f1cf6d00c7658615ac01a2bb4aa719c5bee3b20a7e12eae03c3fd40ad85aad07eb3c70e2a82a370fcfb6cc73a93d2188ac7502833a85930341f89da0a84f42d536dc061dea3fd63c99724b257f3ad6bbd480461f7d4e1dc2610dbc67d199190ea3025643c387cb588a08d6ff991765f51010af8e67d5fd123b5c9b5992d5c480806d49c56e77825504d09748d94941b00a2a730d98d30514b08db6238e6eea10d28880924f881a758f89a6128d80e18117ce13427cc4cad37364fde860873808602fb11ec527c2dd9f467dfa54cca071c4b0d3378209a77376b1c655e8e6026e28eeb94f9fbd67e2e23104c738880dcd10e3ae520485cd7d786f2fae3a049f94d214c29a16ab5599412b511d4004169d169af7649788ba6499bb51128022d1bc7cfaf1425e2a042b6ececed9002a21432073d60f84fc664165e323900133919ac7dca1de6fe248e9e17bd3f30912bb6485e69e3432595de745460d02b65f982d7c750d34cbcaa548a6f4f0b082757c946e34fbc55a537614c02700a3d639367568ed37b971e6cfd7bd3a0ad8e5739657bc6886f9de06690d00705044104863d4c624dcb1a5a84f2496812ec11b98bf47942d01e721b735d0b814098b3d20eb1297979010074a2fb982a0279210cf5d11eb86b8ebc22970350296b21798c577e27204d3907cc247581029bb8ef2b8624767b7c4cba23022c92993e8875a0b2630685f9ece3b5b9c0552c93d70f8a1f23d1ba7b0155168b021cd939a67d02931be473bc1f17c9902822bc1e02856ac7e305095ea73d79c0a60cd0fad16b4ba584fffaa0fc2d24034aca812d2bdaa805ca207e6474287011504924b3c0d0259122426a649497809b2bba0e1290db68ff62bceef5fa70086a1c615a59ccb49e7626300f21252056d96514652ddacf001d5a4dd309270354129fdd9e384b3c26a4dc42cfc9501046541d5857207b91f24a1927ed8a408903d13d584df114523d521df1602a04b9f4dc22a796316f9e5282c119e4c0033ed206f53d9b961e6ec46d7078bd804e8c6d749afc826547b89086f67a6c3f090c30963d5df1615654d4cd0f2760460bf8b6cde9771b5f6e09f386d347022c671985c0551dc4b1bfe7724c49d01020b797fe5d9c88d9786e16aa024f409a2b03f8086b2663d34a6df3e11d3404264f68209564f21cb40b795c6ce9902480e9a901c8a22d8bc83abfb32c9c81151bf92b4df42a843d4ed1898c7a600872f5b370407bd6bc5cce9caab5d2e026a714a4696df4241128e8caa7366d01a0bded4eaf9c6108d1d93de20b4a0814641852021fd1da51d483c7063fa580805a10d66e0530ab38dd34c058006a069c1ab2ad1edc3b0f906570522a
def recordsBlock109 : Nat := 0x13e043192a14643873f5809b3e2bc4184902827dc4294318f6d3350083ae3301280c71021ef51522d4b5c1ca1d243204008243312f30c7a7e960ca1bd3e1308a0abf7097fac529c8a5e437d879ef83b15728f674199d0f58f21ef2d88cdc1e011612cfbba42403415209bd182503240ad9ca62c7b27d0e780f148a60e2fb01d171b16ebc7f823cdbe77a83f895a60271f7057cb33b592d4ed89027bd41e8a9412703c14d240ba72e675609d7ad4003ee1892707fab2d6e7b841183107400fcde1f8953ee15763f2e2ead40eb49b73978d726c28bbece118b0faccf599f81c873114541d145293a3ba07deb0c0a1cc13c61f72079ee32c96f291d03a031a234590344a5a0c9413b9d84eeb22403408d2cc9ff561fbc6d6cebe075882d084d856ba5ee1e5c92d516fa21ecc08369f2e0a3032842d16f7741bfb0360501eca89b27c0b5b756f2a5d1b081c026ccbfeca99ac8518246d5c0d7f01201204f8c0cf23d22fb98aeb6376a609408854c4d2c8fde4c58ea548ea763290047052497ca5426acc211daca702d59020306099ab6170ad16beb97d557413014559cf587bfc543b94619104e4c13068d28181644fd6b807f18fbc48abd601a474171eac08e3cf211cea805180e8029f6ca141758ad706869918dca9c120100465a15f1591dc719b4b84098208c09b4325a9ffa44104f84bfa8b16302c357d28eddd96df49382fbc9da4078170234892ceac01bb66a8f799e770340a8111fc47420c3db97deebbc0f4b4a064145f1b1c376a824f3a10f7d27913034020dea773597245c98f8260162ac81802133aec65bc255a1a452121b60895100109d71e6a9f09ae12e6fd418bababc015d894faf343d15c91838e3ec270264430326eba127d4a8d70dd9a16936270110cfae288783e3b7ae841345b67571237f7f2fdcae9b8e4cd7ac23bf6819009e61e5c60ef358349d1634d23b56660402224b191c6cb68a3ea1152a0a900021fd04761d0e6e6ef502c5aaf3bc7f812e4094e1b9370eb451eecc3c8ac200098524be50b988942b9cd23215df1f604c2ef7f90ccb1c91173676d076a00701b9e18bac9ed34acbbc228459f0e0c2358b7dca9107415e76a7663eb09cda8097e2c2d75ab85b7811750e2ce9a42808b00b5788f0a86359e1c5985f8650f02106d3eeb982e02fd87380ae615843810f7828b30d175d00d103f710a1e84808d09c77fda4e14f7e28170461b579a1a59b17e06eeb5b68f36be67b8f124102205d87c7b79902b1d1460a331395801aaa8a0fd01d50f619079ce3b40811456ec3dcd7c7495ff933a59e9d5c31ee0660a2a12b5f1bba9c84ca42dcbd8f5035d90490be0b18529055758bf536dc810296e25541aa8362bf34bbcb5663e8383254b63aed52b543de31772ccf90aba3658f56b8487f70904d4ce19c9ead0f11503f82d58dbe25f888de9347756000bdb6c11e69138ab5f097930f17aae6802304da7ffe6d84f059bf0e13d216040d081332bd9288af929d8ffd98eaa051a269bc5a4f6ca2adb7ee24cbc04d013d15dcae6a4d4f1496573a87a0a43808011f7d43563288f208e6ee88a321e0699c7f88c2a8de6b9cad42654a690d02a6010043bf29f127b7731f449948481419914187b51750eb999c2d09a2428080c2b14b9777aa3c282e121c58a0440262651c0b3e4f55fee5ba9eb0cf28502b11557aff9dfc028fb582542f548980b23c387f8ea3eabd85b7d0e0c1e4440e52fa8b8a4152386d53894f7b9fd5204b76bbdd906d667827c1481c834
def recordsBlock110 : Nat := 0x6fc0956b75951512d401dec445e27fe212036c991e16653a7e3fd332e5700f7640116a85da9fa5f346245884606263b1c14b626f9cc82da6a0617c49641142980a3f68a5d63f8a326d2ae0a330c3ec61e212c1d012144f5df02bf04a6d8450810ab64b0c027cea7aa642c0e75bbb1408415a8891c1d7a49f3d257093728a408f9a6b6c9d56b89fd0ce5b1c87ed9a0131dfa4d0c15c836650a72794286cc80d856a8a24c85ea1588b560e0d8efd000456b8550373c39bc94a2943e7d7e8002976c4bd0fcc5515389e02646c5420006864142748b7746583686bef84400108aacb717b35a663f804f4add02204ed4ddacc163df332939691a299148f02b0eab90074e5553c79240b9cbd23030207f4d80367c0a4cbc24760e4d3762069c70aeb759a262d1e2e61842a499b4dcf0b9aa1a218650d97ab341c7f70fe065bbf1f04667fed64ae70531e0e2d602b4b8924b8a9daa43bd80de95b38728120439d6e5d06bb21e788e1da587b0d19954be3daa6ef718787b0db163d10c064dd60f118dfee42a59f741ccaeec2026fd29442610c5f34e3185f3f73c44010a7c0cbe035d75e7333bc29b504530086bc9887b84f0a92d2b272f932110e043bfa77e7e4c6d84fc5b1dffcdbec1023357342658e38c8fc6fbb6e0da2a58104c321ec15d44950023baec7edbb000806f2beb3380561f063afd3566a5aa1a08f2acef87170e78191a4e735987b0178e4dd5cb6dd81d7ad5d1c17b8c3d0105396e39cf58d10f2dbd34cbdc61f4080ebb1dec9047cd43d250fd33f3b12044cdd79b1cc6f494d595f9dc153d87026c7982c68798e9616f19045f59ec1805643a7cbebb01bc01f102c3ad5b61001492b48343f2f39cb006051aeb9b043734f228f0c44ebc139990d0753cd5e020e1c9c750000ff1b7e0a775f9175f8681f1db135be27ab762296e863dbaf86979731081a2327b70e43d4cf2ad064046c8b64de1157129d3977c2d413ebd024991495b000da67f85e6315cf3961813867b43ca2bd7777ba799f31b8baf0925bb4aa375b602b7af48c1f0d0c2a00431aa86736e8549adea6183c64278a051c470313dd707f8adb9129e984853814a48d07bee171c42adca62783b45800a62321094ac6abddc009e65b461d7652898e97ecf89c2a80838910e976d6202b7962a67a7aef86ff3c120ed86f5d014d79a5331271b2ecfcf489e4b51b90147c9c7ca102de7659c70b85bf6650e04221e7ca6eed30ceef7f0388b7a17904b83ed42e248df05fa1dc1980e6f5cb713328c7dcb2f072e7dfb06b395ce80065ce75a4ff705e732e098aa5da505404f61877bb5e5cd6aa6cb2d8391f7ec0215496c6ee29fbfdf2f66dff4cc80181951052d1b1949fa51e4b9d6d52a0b004437851cb1f2e3c0969eef50947d70b08fcff6eb012c50cdafe23034042b70053840471a9551bdaab8bf2b6a9f5bce01eb420cbbf86cdef2ff34b65dbad83cdb92faec03bdefd4f2dbb4e3fb08406e05902c85ee9bf1a99f3fb88fc8430294e6a7ce66ad616a8d6f6ee61fc208115b6ea26264188cd1770d28ccf233009a04a2f7f7fd852d9ff0f7c5848696046e094f58aa18bad4765b52f06a2940c05860aa08e66080e5a9aa2e9676b38109fc64321c72a1c3f6838ce6a680d406d383827dc36db8cc930d87e6c307e072339c25de919d1876121b8f1e93a90274ed7ab77fd481980ecd0784890ba81300e388972c0ac961df1b0ecdda1180a9d0c47d30f13e9decbb8fb34f1ad80465dc6402f896a115fe60a37a0f
def recordsBlock111 : Nat := 0x7c04ae674def7a08d629d31bd0c802025024664b175f4eb816a67e7f5ab106bf8741435c4b8072bef7dae009f6fec0f808cce3a4781984684679428b624f2c40412e17e2220f895dbbf51f21e3457c02037967c9b300c5531fc2a68776c35813acec9b68ae6ea3e93556c27a1097c0a87c89b09ede4380361ab6d2be10d80a696fff78e18265f30db69883bc86d02081ad72813f2d96545db11318f58101441398ccc7815b9cafde336948f5e40297510925d463019fb68ae694670d400541f0e22622d73425cc02325898680038a6c42b079346efd7b2359738f5201027464ea9d039d52cbc1f79fe7da9c513f851745182de8ff9c273cc4669783e6c99322b69b4ffc581e0b72d1d24102c2a17b04ede6aa4b4609a7531652f0285716daf54ffdd19e4b113768b0db804ee949205963b8487804e45a8f834a0580f5bcba60548e90ea39280c00851020292d358ef55e5d13bd8fd44ee4280adf97e51a9c02bf893d25680d9ac33008b5869782489bdcdfc8a00d63e0c2c04b90b6c716a00a8960855802d75856034cd4b186a6dcb0aa6acf3b15220128115a02dbbf2a319dd3d2e364abe9c440982e79dd23e5b2caf0d1e8200a6902b4d81e6d1c884dd1a3b1ce1e3203855023c20b8b0bbec09d8009caf369781f010a3a4991baaf13f883d86a38c3a15009e60694ad2a5ed56da9d0bc178fadc076ad152a60fa8141ce1469a800e1410223e34f85c0384e591c85d5bbb1a2901437cd956aaf7f2c03117a9acd361380808785ba02d14f463ee13cebb6909e040de0cde1acffc229b65005bda8156012934a440976aa65d7d105816f087e8045d884cb3c05d626cbf7a431047b30000828146a560231c3ac0918cdb7d960107fbbabfecbf0cc2ce27052035eca02029a3022d17ca6716e1e47599b44b015996fbc510e21c772d679cf27f22500850e58089b67ea0c0300c89d2d9130044f03948e395e10f7dfe763e5be899025870da4b2f56fca3e8f8e312e2271810f86e18d7ba3d117251a95a5e122480a550cd98e2761cc01d73d5607bd12604a22c806404817007b3579c6a0d8910210c58cc2988344be96a5d9b6f8e940108bfd80204a401b0709792a9f1c0f00a9b71fcd8e3f30373e0eb2345820de02a589463173e56c2495abf6032889d140a13a56a9ea31aa7723eab7cc98ea808059a1e4f7e4676975f085ca7ab6540866fef0126eec79b8a1950c6bcbb2804900c82f15a3f29a19ffabd51fb15f0245b6f4542c285d5e224643939544d06c760af3e53b3117dcae08a3285a55c38192302c731d37cd42b9d9fc22876c488cd3116b26603764143f69448788c01274cdf7e71aae1e6bad8937f9944782ba65d1045ab2bba7b85cc913453b240a0879525eec185a1829c003080db1e045c3663f8d1a64e71512b43468d88a003ae891af9f1fc91e6e27dc73be670802f9bcd539399f39611442989f3e226769c2d7d1b67f254379241fc3169b3a050bfce4c2b8ba7f7710332d175a8a6020aa76a893037fe1db03a4c6c7801201519c3b1d462e6b07fed26cd1f2d9701221a4c81ac6264adee73feba4b534e0405a1820b845b382d28afefa35d8a702a9bcba0a1cae3fc9ddfdf38f7bc520152c740bc33c7a0148b40f7928b039004fe9d4cbb28aea63075a7b024ddb3608099db876115786641fa1c4bd092d6025b95865520c05354c181edc7a9c550291c727c7bfc2c49e6d8b46fad202e408e7d5ed98ca6383a34bc2652ff11580a8000852423b8a6aaa1e889e47c
def recordsBlock112 : Nat := 0x187004e0a01b48487ec06f56b55394545d202000b89022f26e602b164832f020738119929121ff916d6c2d41f1ad42573c088afdb8f2e26352bd6d99339182b9c02271a5b5703cc82aced719fd71b5c6021b228d7b215baf069dc602bbeb03e814d54b537fb734b8383e3b028efd714067f58548d75c6bbb85420a4627586808e47dd8768bdcbcd83dbaaa24d85c902ae5d5528576b914823ada23dc3e198092a00a30ddcf346b981701e9773b58245465b56949ed7fe2e85d18c1f7daa0071fadf0e4143736349fd877098c2f0915a288e1882e06be5537ed0786f6a0115023ee6e1bce68d5340d11b499be8082b08a491d6892c30864caa85fab420400009c53a2a57431e06b40884fed3028afc723f5c33929de418d6b3792d282916eea8e839858e5a24fe2f1b1707c1465f6101331f4683b78f03e620bda41a1b06faaa1636ab624b2766c4f228a02085cf73dfc34a1626f53b3edf1a708103e0a061da81910db8ea2543e08d30088ea756408b7f85998b011e4be9840b47f3fa1806300d931b99cc55e4e5a8033f06e7e0f85ca77ddf2eb0b822ad5815cdc859d6bed814d88ea27340bb088069d89644fa89037a3c86c0c5de8b540439a2fcc5661d5bfc0e148a79085a7052c39edfb9e8f2b2ec7af2b7e8604e0160e680e9fb23b9e3bff2c8af41569809b6ec907fcb7344d3120015079e4c20b588ec466d1eeb2708725faa043ed10225db49e13ccd8a767bd41fdd752cd81a7bf1d490391c9a231cfa49729707811c335c5c15ecf078086b22d1fc6b3e047756634a9eacab92902d3444a359d02043a9d9b9680fc3e945ed36eebacc805f217c3f529052fb28804283b37074000ca1cc8942b9bf50e4e32078fbda01343d6ae617e4dd41b07bf0bc8b905301548b2dac2053c4fcd0c387b71a8e18e8b87810bb20dfd4249dd0a7d2c2180063c69bed0f74077670f04a159350c46e1a3ac95c3de9d3f35a575ffee9ecf034590d62643a0e7c8db8deb71bf767011e5d57aa5655aa0c2a710f26ff617c5ad9fdf1df9ef2528988e0bf325e06a04353fcf9a0c962e83bc1a1767d485e0520641b57006f94073b50f783f1ebc01015237613898943368b5351bf5a19809ca71084783c91c45ffed055cd3134044f48f04dd5edfdc9f4567b5d178670251caab268b48fc76c5cc21dda983801544dde8bc386600175fae9515a008804515e3d6bee93a8e8a08e0cd52804a0750d60b05498fa093f8e0bf472bd7702391cf75ed91259a531f766053f812813b0f1cd2b28d89a163a087ea15e1680a0c7e158e48b7fb3487bb5724c86540400b6cef52c3ffd6d323abca69e859025b0504a5ed09108b744fabd39c42e01126b2b0132a808fbe136a1412721740af8d9f20906c7305f043fa240cdaec0455a083b9067097986fd6dd2d28858005a706e32a2560510a42e2e2b679398793178ba2a72ae711e5ea7591eb215c6d871b94c8e10c6e452643f5e4fe20c0422ed928ac6814922b36c1b778137b02227c090e81ace845b8aa2e7797ebe8110798a238ed9367a225549ebeac1a83a7b9da209d88e96bf25a98b904f0e40412bae771c280833ff4d146f8b5ecd9e09f1edd44d0d501bc53971ad059d32ecde8d39d5bffdf2ef5027f9c5001bd681168775268715a148e22b393945820448f8644b7d573a0e4919a56f4144c11521fc8ad1aeb2ed39a98657410c3b0137e5c2f986f40a4c02379119fde1d01495bcab55a7470d8179460af5300c8072e46aa18e7bcb7af9287fea500
def recordsBlock113 : Nat := 0xd2033fa3985875e25e0b99752978824d10d4af535246a10c52bb6cb107d4b1098108177ae14b5f5f51deca1d152e58e804209801ed73cd39d3ce0d46051c116034f32eeb1f293486c196dbbb3f9ee6023dee87245464cc0322cde02743e31810ee1cb5639e8f9a38a7b25a07f718851930ad4a92d05a01900428a606644606674b2f4ff39ee70ef5826989286350d288a55e9ccf535e7ecb01cc06ce32010988dee5bea531a786eebd6c91d8bc007dc67fd79b343377d6b22810f9dca00cdf3e9d7640d4c3fa3db272c28ee40f4eaa88329a4ab23b024c590ca1771814bbdc61e839441e103ed1bfefd4b5804d85b0dfbe6e858ba8001f96f524280b0c6177b5744214317fe023fbeb14401c1e1c52e44f656dde8c1ae8b09b090102ed1497639acd45165bc5f4c0081c08921fafbc9fd1ce53fc12d51cda0fc091b6749f367f8ec07ee8e538eb261001ab74eff4057557a3a897fe1720041015ff6026180fe962edf75ec77e071500815c87aea3c45eefe6f8269877603a0a54feed5fe9bb0000121f65fc7161501b85ee0bd87a879f0a7b5304acb5ce010330eefa1ee11b39a1ab5fd2aed85c08cc224551a2f8dd0acce84e8546506046913e1a19eadeb1d69ac30b3bc292041a2a4794d3d336e8f7b6ece0fc012812fef6ea05943c19aba6be6e75f314c0c8338d4be2f1b71855d3e98b6ea398042c26e69f7875cc4ceb5cd4541dee21648fbec33689b6dc246796f1bde306808036b79f3ddfd437e7afdac1f851f806e7df88e1e0fb787558471c263839804253421cc34c2296dda2e952309c51010864769ebcfdfcbe6e9313644c770d008926e100f962fa2b2f99398227b8000cdfd7cb49fe74f7f62ad777f19246129ae0750e3fa102df9a5ae83f4ec2a02a18aa7882da292878eabb0ae81b670284a6c8cea272fc5e95de1cd7bf56dc05dba389beeae6d5038181edf356b74053ddff1fed88068dece04aa560d5bb03a02a69370d37c697b5a04d08a32dc815ed9b2faa780ccd221e8d76461b0a008826d8ae39680c732d72c44f3e4b6c0484ef61f5294d7e0fbac003a43a14c05b5deccfb403a309882a2b13ef53e2009b180a296b56e07c34008ed25c65f408ff1d702ac5d7d389f54f7e6386b7c04d208640f3191afe5dc672d15cc0b40109635c4b2c050d0c5fcfa61fc776f8104f8cf3bd7817c1ea24bcbce169700085777e5b89596b89e5dac71d1045e602b7d0effd812c3aff8713e468bcede15189105e239d47a98607df9b9f4616814b10077afbb4c33ed33befa6aabb741400be2985f61c7a5ef1af5b03cddb80a54d033656b11131e83f4ea4087c2401808a4600800511e591f50d85e7ad980aef71ff51a441ac7dd106f658796d00a9fc4117ee92e800d130b8aae64334042017b181cc97c0fa7ad426cf94c230f0495e75c335d6b84c99f20b8abf6d8db3cd0a592ced10e64bcfddae2b16b4012cbd8d3279d47c593e86bbc1afdb40a3761fec543fe1b1786e8ceaa60c35019dad0e07ae1361a516056feabe44b814d9b4ca3121d356247639684b23b6414ee806f233dd7855c3f74f86415db02c02e2bde5eebf116b257f00760701902245ff2559aec0048921d00e97076b8100cc3423295d63f1163d1fd278c7f4362e63528104fa58e4a155580fdc04b3e5adf17fc0e6919da3d20e94e6532f0d1e36e1ffaccf8beafe3cd22799ae880bd7f2de3c20ec8c45acd7ba4ce974008e8b11e371149d9b689d27a8db42be027ca60fbaa3faa2c595f76dc63b
def recordsBlock114 : Nat := 0xfa60321ff4eead99898491a327ffd3e3d90218e881541cbd19e19f3b98c57b0128101b88a370b43cd72ac5097937cd81c38569fd6a66564095b3195684f520660454d732443b0de0cb6f91fad86fef50405181266279e998cf658df2cd54dd81244ba771d980ff3478341b4e663124080280a87f3f41dde7ad0d4d97ad894041b34b2fa917cb6b2da1267f4ffef40ebe01047adc3d3d7bb5ee8fb04daff009b01aafe5ce6c731e6aae2f9d252184ee6df3399f4c5375c7089fd8298d54860eee4b12389ae7f44c80ccae1a96400c17646d31387b5b1f795cf562361e01401c4476636591d046f0404fb4d2ec0818b9b12cb19a0810e256f16a578760444f6edbfbd44680766d5a004fdc3d14025bb6ce7ea104a9b0d4c3fbadc08010432c771677f091f1377cb603c5784053d77ed91d973c7c5202f013558bbc0c5633f5aa619815fdcee98662d5c5d0446a702862bb01e664dbf8b3afe2ee809616a96a5526adde2dea3329461798084a49883f168fd26fcee5ad84b442afa33672e25269bea789ebf7e48af21402830b575a8e3de67ebf1bdb6831af4013e773ed83747b5ac6ce0ffeaad17a408103fee2056088f6e94b83cb3f803a0436745b93596fa6e07af950c4efc3f02ab8ac7ae355d55c21739e4a1dbf79920a1660121ed6975426ffabdfca578c09c21cca5e7169d4fb925b09cceabb0055280b237a5a5e6a14fbbf4ef61ef20554febfbc7112142687c82825322eb80848c9f917b4dcb8a1ce35009de576c0d043a96a7c702faaf63dd21def67402ace8964795864e9ed1b08800c355da023e4c20e25d3a33fd856791086c778ba43b4d881b8c32ec8c14fcc58bbfbc00228a54d16e0882b579dba263945dde00012d543ae7a867a2e154ceb8c56240d101032f828ba19a42cdbf95c67312815b88ebd0c2fe9bb9673d11a986bb8c080dfca78e5dc504beb36fbabc06c4e051b0ed87a362d7804e126a4d139628024b1e3368f0ffaf14041a03418031301045fae6ce924f43a809b1102b4f16c04f4affbc3cdda61d41deb30c79492a1c60ef5a205675533d10fa6ef6d4da902199bf350f7dc69c82c7d426846c5702901bc4c3dbe342d244ca50666f177c09eb91ec1aeaa29714088ad0441210a08c952f33113b5c9dfd3e55c300c62c025ed99e351f8debe1a5f1ad0e78e2f010cd3ba3ab0f5b2700ccc1bcbe30c2c0842276bc05777d6ffa2786a1290c520429b441f0e3e438c5f1cc66b6fec43059bba0f86207d6af15d234a6c82720828d8b5cf74ae332622105a36104f1640836d17e7a8ed433df8725dcf679ddc04156123a7463d499ada88735ff4c58020ef7e83351da3f8b2e94436fad77682916f6982a02736494124ee976bfbb00a68843685d9617033fb20cb64a8c3c0200af6e570c37fe2164eccc9677eeb0fb7822877e73231e4868489cb5d62b84baa40f00cf7863b0061e1cc5a90a606cab1d5ff390b3b6f8da7ab1f0cbdd4020136ca26aacb862826297233d56380219f1884850072e2f9bb81cc6e7e33012ba55be25a223f2d1d0abc978e50dc08104689c4d3f1723724c15f759a7ec02e6500f039ca989670b15a52c8aee9026e5510925b9d282959094f38b781a82d90fa3a81c217fbd99d933f2ebc9f40ad79a40d29b4f30468e5286165ac6c1ac7ff079c06897dda5d42079be8c690278da7b5174bdeadc0043149cfe81a81d04c9dd22e004af2ba481d1b937ba05b04474fe459e548fc421707c2b5dce9f14408f2219dcc0d2d2bcafba93
def recordsBlock115 : Nat := 0xe16054276f62ed5516e1d78d470b12670902168f6668361e6a175109cfd8461888108a962b33da922d4f247660498bbfc0429e2e4539b5ac1901bb5488838c5604013fa1adc9a2d811771acbd2743b303397774efff22dd6b43f7d2ff06f7f0103e0e7931328ee2eafc34c12288bc80831359db5309e68e598f24394cee00042b9f4a984ab5fd75d51a5d40bb635021de6a24def1f41f9ae435eda3e37f819295c9e38cc974a4dd8ba8e25b14800033a203e52d7eb39c56a8b10b5fdfa1f5f369e026b465cd2f8e456cfb46fb0fa1c151c63041f22313cbd9315b36f813c4a6cf5711177f536069be4103bf00d1f733578fe51a89fdec6b30b881f8040b2c95f7aed27498b3d90b9a616e20298ec6fe6485f12f76b6d2e2e4065d80ae50ca53f86c89509270cda5699b840ae73bd068fab4cf3bedb3c4fe07782046e3004102956c20629b31d092f6de02381b00e8e54f2d02be3a13b664e5c80cc18aea4314aaddc40f2cf92d932f00854b64c4b0ebb1834ec44c6cf284d8021aad302b215ac0419d9cc2bbac0fc021cdcc886d336c3047e38ab954fe5f013fac66728f015abed6dca231d540cc088c386da2edef8f50cf4019314197a04b039d53efd1c29a1c5679d7a0e6e402bd553b823aff91096f87fdfd5b0738116307ff869f43377c168dfbfb3001c08f47130b297ac6fac52d7e2125edb40437616912357a27770c32326f856db02bf501c5c016b1230326a3a234f65b812eaea53cdce0a386d526a7dbba51480a64af704449213c00a272adc7b48fc041814006e70d2acc446fbe668626dc014408f8f7151a42fdca0f48749f92e879780e7bde5301ddad803f9d054fbec3c1a47406a9d010b56f9a2684254db001724212bb3ad0a24761872286c83ea167f4f4a244b6dc78aa1fd16131a8bd813f81bf5198dbf19473926a0eec57c80a90cb1207e3433da7d8756f8279df4022f39a3f4aa74f0e9a08fdbdaea02501b72a774a6e6e2a5e7e414f3bb52f9813f9106664cb39c5e02bb2b660797c409014f6599cfa23734a97e9560e71080414c3977101a862fdb91db41a7e2920335fe4bd4b7d2a4dae72e6995bdafc0084547fddf74801be38dd8d0ea940d0fc44448b9ba9fe37bf84687011122a0046af706c055d17e276e2ac7b8f9474052420b33d557d63aefe634260534958d1ee9830e80c918d9432f5d6b3a17e808627e7a5213a9621614515d47403b4028903258dd0962c43302fa5976b5f7142fb3200dfa2126932d27a7483677c81284eae898888bc8ac88612f59457b4086a1ab92736abcf19e8490419506540468af1cc62fa62528e6577143915ec014691e3e118e3fd93b5d6671eed2f7bbe138b7ff9ba7b3d8efb540369097c00ac9c488ff8d86d16efd16dc49bebdc02de945bf86fada88a8a1598fe490e7008468b8e38784074ae47524815877c07b69c52ea502704bf0a741b9637b1080012571daf6b4ab580b752bfb34641405356ce47d2c8989cd996894b9cd605022e9beee28f404a80c6d753ab1eb0215c33c6fd28b629f9800235c1115c10c0895ce3d7160bdb6369d29e2ac9a66c04265011d6b99bcd2ef972051aa6ef70e0f9012f104aa61f5aa19efb2ec30101d2c05163383e500d7c8c7beab0bbd87a31c1ffe3aefc988a71e593a27cc02021804f11509a3821f8868752df709c1686b88d201d7d704d824852e4a9018808d70f84be0beb7dedafb502d70713518dcaaefb2002b287543f3d643c43ba0573a57d2547b3dd65374a4ba4d8
def recordsBlock116 : Nat := 0x1a0a046705264128970ed1710d1282df082148dadc3b79771cb1af3f2038c2605a013431d668697afb37d968e0293e9dd80a642829973784e8ef292fddf47fe222a2d42da21205fa7dbb712317ad9cff029bc87b8601698a5885e8dcdee8bb6814d1a3d54283d2a669d4aaef87dfc4008d4fe2dec15a4394b3b7c04a24eedc04ec851888ddafd08a3180729dbd76f023b414d8f9c5fadc68b6ad03134787829fcfa75e9f01c7e69aaa7e53dc473800416f6dfaa3f9421d8d0648203de1c0050013f35abe1f36954f720df2ccfd00283ce0f9997fb0f7b52ab5efce8fe813d8bca0928ab311c7765d91ee9805c0811a703bb5bd58a2c20ae00cae9e1a0a4a4842325aca1a227c2253d7587500125e247c02d1a1cba406829e42e843829947cd9722cf51fb77bb972c995d3c0ae108731f50cf367e38d29aed6b524280d8c4ce1ddeda03dc33736abae0a70214a1f3b0377c6f752bdb3ffd4b818810c94e25ae5b65ec6a4c5807080c21c08d2f989a52107a3b41377f358f59e604c2e0cd22dffffdc25f297b5bfccf2023ee560af682ff1a50ce47fc05f10100a5c2dfb6f66f0ef6d7ea582731fc301445740853f9ebd3eaf63e45d2320480462c7b2fea4cb82acc5eb617fcdcf10266b3df48faf910395f8fa6ef52c1d0158b0dc08de065916053ba87bd7c01c0a51b0e908a16ab90699700d6ead9da0289248ddf82f95684d1fe9f74c6cee02001630723d9fe827217f32a6c73a480d779a0e78325bcd79250ad55931d340a6dbc3dc335ed5c975aa06fe016e9c055d29c7089ed14ea68a8c11581ff0b15584bf71f50d564090597f8339ef850039486927d18146ab972e11dae5bc2400e885618eb33301e1ea268f1225e1142a271321e0f0ee7c2d824f22096cc10290b799f02c5ee59ca668bde1b48b081486666eb07a9d1eaab7ccf6b5683a050a645f18bec674c0413ef806a4de0e0492e76a99833c2f8687d23e5af1f0646197f76f783293dea8e3e5c1a90b78814d40cfbce1ef3c43e32ab9d4e741a811316ee882a5b0a67fad5645ac1fe0a2a597b12eb0fda487010eb2b4137f0402109ab5c6381a342c137a6ab4efb7b00d9e19a2aa4100cd3da50463c2433140a93229d52bc78ffc9512cbb49acdea043005d9d5d1e989f59f5b403821f0302986c2d74905db8cf0e25417ddc9d300dda521dc1cb16475ece7fffbe63c080938ef08cc7f3501c4466e28b3eaa0003816059f640cf573e5730046ba56f4059a435a0139cd786ebc526fb0be0388126b7e94a3090f1725d2444ef1241ec0504a1770bee93c91c091605167add8041691cfa6f3e45b3a397a816002f0101383c49d800bba5f2e7719aea9055b868448e0a8d4c5dd2f727ea3b69740540627a18addddcbf4ffc61df9f27adda037bb4d2436e406c0f5c5d1da659f000047d054205cb71701420d35d9e8d3a8045c1ad3d456aeb3bef695a95a61ba401a005764c49fa12179ae4bc88a0e0602f8d2ad2d02b9417bed8f380a8a7040279c6a8372591e067c7cdfdc57e12080ad66126f8a1080682dccc906bec95c081a4deb757c308b97e5144729aee0c0449541b0614154b4237c5e79e3737f021b9b40ba45d6f96636c4a846391438100382c7828e4ab3c185a79cc685c040a3cffd7835c7d3f87db39f1f8c957e0512c2e7108e6130afcb06e4fd087080144fd61bd72a87d4dd01c4c1be381281de6b9c9c909ac8ed221a83b9db95e004f73573e86b3280505d9473148908c0218779968d33cb5638a017c0565
def recordsBlock117 : Nat := 0x862c79bee79e6d2130b32338c527bc693024c0e97381533950fac913f9630f9101571db41ae8d3d1b79be428dd2277b80843185837e8e87047678a7cf8e5e42052da6845285f67524009a103a1773602532d8016d075e593417bc08cd439b80b5ba2c2964775eb6a1053abd299cd4543c9a8f54512dc542b6f8db039ce720a0614549e8fa7554bab65a8097273a021a2f888d432cedb8dcba03bdb067288b9857932bdcc0984174ddf0422bc8000f4d10124b617ece6991cf70d70e68017d6623b630546ab475d95cf86f7320077b59b6649d4b9df479086bf7938c0107360cd0d13d714b2324a2fe14b348096e1512402745516875cd81a532a5e03055ab50d931058a5c808de328371b028195cc24b3f1cdb308c88aec9709b0a2df930515c62f1509658af2346334c103d7de1d0fd81f50eb363fdbf94e2c0532e8e063768001e7a57fbc6323f1f0284db606ceb03294def2a425ea4f8f01211bfe4b08903114ee555ccb3443f016048e27cbccefbfb72e734b52aa514042ff16412d603ae05fb89d196e6cd4019118855c154128a1821f9509c99ba8138c3c05ad1ea0cefcbe276651b2d9c04ae7e207b2326aa4dc1026ac8ede3a0505792f04d84d8d0a9702bf7668f1c1554ae27a8cf8a61e404c385efb6a8c8a91c4ab046aaae3cb721c05690afc6e6708f0b136077f6e26ee6e860c5de34043876bfce9b5cc7a7ae7e8501d057c0514f47f4a341453a26f05e629343878ac9e50b04e959c351f232557dca5c4c04379d3b584fd9f62f113f27c740e2804382ff565384466695d47c89b1571202b5cb25dfb98c9ffe4a35afe77b38680186ffe3c48bd3285989535e4dfbc644ed7b2ee4e1ed4a30369e925bfcae181e78e07deefe049ddced9818e0371d6025e1f72f177e3985bff2664722f14f82bac0997ddbdc53127cb85c09cbc42c0a611b42b93554e96a9e24e3e1d7e31325fa5448554058d2d0df396c84af170283551a0581a6eac873d6f5bd9a67e00a6c2c2ecee5a8570eed9e57631810c08f1db8e24e3387bd261d96eac7086004c940ed559bc8295013c244e1bdcfb0206069f7935180462409fa76f49bb3011b66bb8f488612bd248b4a5d2513d414731124b9d9d1ca2378e5e0e8fde2c046132577e5408052a4b48358a120040245de97574d01ca9fc2d5c52dcdf8a8153e545481bf17bdf8e55ac5989fc5011346a54952d5624946c6ad1bd2eec8022435ca8a51964081c31b3ed9ce765027fb0790e37ad16e203427885457898283e4e61907045a661a6c61fe4433e0087d0bfa8762c487a061a8d197fd9f204b73258fd9fe51f7e075f3487d61de0baae6543a2d5044001640d995c5f89009f0fbcd1443b1b875595ba188eb3e80a0e0abdbbb7081003684c53317a3342a67796d8e3d71b18f71b019fe2f75709147a0ea4db0feb5dfd3a0ef2783ac002d32a2a42a51dbc295a4b45a945d58016d62f40f9e9577f65c514df918ee20c3dcc316e810d481dba95f314b8772022e65baec7e2941e449c7b6d0733b8012a57e33e2b47d55617ce9a5f890064063471ff0423242ba054d286b3f5a080cb1f6580bc67d50dfe4ea9882b2773025b93d1650d10c111bbc3888ade36a02a8f810c96247257f1b3897fab21c0c0a26bf354c402cccb5296f55801e524046636c7e625253b633d633acdcb0a702125594bc46b6cedfa232b5f0b00730100e3462cb536206f880712fdf65ddc08ca0364842c706c4aac0e78ad2a06a04779c08f37d94779ad331a47d71
def recordsBlock118 : Nat := 0x1e5604aedfb708455dfc75ee3533704708705190a0ddc244223816cbd6a8c7fe40811a8858bce2cf89e2cda93f513cfca8053bf7b25e1d225cb292ca109aa00d20ac70f09889ed25502ac5b440712c7c0268ecb7e29c6c23e3b39863a66bc728f0f6527968e3b6cd6c1f72bb7d9198c128a37c7e3dc8d5d3c7683391a938fc046f0e46c52e5d62c279b8c28a706680205e54df64b37158bda34de3aa433301051647784a9bc52f141bb301270b04003149865f1fb5cfce8834c8426be5200ca35377d1a46c79c128c5b631ec7a0f1b8359ca6e86f6b8316982e324637010f8e26baf0feebecea2bf0759fd9240803eef85be10a1a160411934b04c8e0556df2ff59049f669ed4c05c9cf64b0198dfbf8650f95472a4036c9bbd84e013c5d7ff7892ff72f7be40c13af7ca25e5518d774d08934686071d18650c8c045852bea8558d2b18819722118132302180aea45c938ac9202b836ee3b636813f5f43d9672f30787fd99817ff861c90128d92f5935ea8a0b958c7f7e3e4e04502802befe035e912e4ec3000ac7202087382101568a4f9b223f655c3f9306928eb07d5ef72a62a48a4a2cbb993c0c5a0284a5a013a3d9e27137ef96ae60538917ea43f5e9531268bcde305d58570bbd45046a80a412a44da98b5b3260106e78da9812646d79aa9844348ca0c0964950e2ae6713a7e46dcad79c3e4a04062f0de45f19e4e0af3ca1fb2f0150259191475a203fe1eb8b3bdb5c7b20012760ab4788dbd8bc962a6ede14590c04bf6eafea0d079cfbdb506401f2c889e82e56bbca6e2c69ab4a9a04e88c6c018ad750a77f5b10f5db40463a3df92002d75a24dc312d76092a2ec1405f1ac6dd040bd8844cae40af70538ec690500079c29fb068baa999c7cd232860729061eca2a8c4553447a774119d69480381204f72fd01f77dddf7b21ee52f33700460bd07026f227347f07b466b2ce560569ce1d7cb37cc4f2e867f207c472c020d8b5384c274b7f91f6cd90b70e6e811120fb2b3bed01782e8fdb8828dc9c0aed7573ef07d1fa7713eeec2e320d40539fd545c352c2c9cc1abe9041c726022465ffddc9477bee8779e5dc3e10a06a0246f7a9e01e14ac90ffcf2673c8c08148a450d9b6310e784e101df0ae5c0225f627f515f75ecc0ec9bc8ee07310d11c6777bd5e7842542779c3483903811fa3b8c89bc0ea77d9535ecdd6f380089ddd222ba9f38d0c9788b12d82008030d1a23136e8048c19be4f21fee00702816ef0e6d5ff323f2608083eb539681009e2f55405445a005c7c23eaa9c8cb1fedde1b577bd9b1413dcea96bcd840540286da81afeef509555e0c4c3cd8153e8774e6e6b91b85d9e9eec889e6d012a94b3ec3dda4de37f5519a4625290064064efb6071bb7e8e0e6603ed59b20400f7a20871053e48ce2e73b261cd600bbe75668c6ee833625e68916da390801d73c7bf76c06a4be09e58356a9c7c24e0962b4850d3c7141a2c59a43ae7c0505ba4b730b3f63ce1e6a3d40dc286019c6a5c9ac2cf2a73b4b2ac970b4df8143b359c6c242de938041b698775cfc04630552dd3561a1f6ecda101db2e8007704ebe22033457d2eb6ea56ffd6020447d706ae4ad5462de1b174423601f00c90de48c1b4b5a7353b78992ba5cf008032d592c93a4e7768eb033ab519d0054cabc0d1731047b5c2629f150e7450e47fa04240d56df8d1637d3e1568410135947f9316736e721838794a20dd100ae9a3101b251e13a3f154d71d0413807648d44b79f87eebb3d8843a89f
def recordsBlock119 : Nat := 0xdae04a0cb926264204deb759747fc052110208ddfc1badb4ccb05a247855b8a8c8115021fc136e1210c63bcf72ed25ffc14dadb90e950299d05c086f5c50a97803796c4b5f6ed40707158fd0bd9bf39020c65c90f5e2483b4df84ce2c8b25202bde87b148cc78c9be10e5b43a772c0084fd1b612a721ef5a97219ef04c02a02f97356a7134ec3a3b7e81feb836cc021356b76be0f6bb5f9a90ff2d9114682b8b32e5e81d384e13e6da968719c306d852c12d96ef19ce7bfefa20ba0d921e629937dbf7aa2bb7dcbf3db8caf38008b41ba074718b3c7669313d357b590a18b0a935fa266dccb8130024a49acc08a146b1a03a92e827cee7f5b1a3e6e092ec2173a839ea7f2a0bb2c6092213020cd16bfe5eedcf19524e56975d05f814ee873dc418ab6e900179b00c23cd8083b30d2baa12fc5d5b91866b84c9301a5087ab5a5418a34a8e80ab7d0e21428a5226d7e8e6610110063c28e9c358013859bbe469cb8f348de6f11b4350b4084ff8f3aa1e6174db32916cba887e604e6c02c5762d66d098e27fc2c8b42e020c74275c9390d04784e97580a01ba812e4124e6661914a139ed400cda99b40838c7d102c7cebf736c7caec1ea5c434a6da6a5090c8e18e9b0002146f49a02022be9965f61bcb158ef18b7f235b008d45961922e059b4e73ed2e3898fa411184e4ea79d7c457357ff6e934c1be3c6e766b5127a7a16a639861cc686ada252dbdbafcb6f83df6d0eeb5d5235601021fff143600c559c80617bb505ab80850957809fb1778848ae36e016ed5e06bb2c7efb89bae6148b708a750ef350d2c1a6b8650e9029bd00e14661df970046a548fa73bf21ff03b25c2a6bbcd0002ce0be5eec91f61da36a8f668d940012e6cf823b7a9d5a1149069f7bf65902231948a5e70832be7fd2bc8e9323b028a2c5ad80bf3f78f534e0accb8d9601307e8b2a406aebbd67b4b7825641ce0a9d0fa7394d8fb123c0c3df7aab03602a082e0bd20de55319d613beee932d01349fe115ba552cf636e963375540940ac55cdb7b7f9b9c2bf7d0b32a6400e08d7b4d91263aed76731b2d947bb23002518d2c8c99bdbe54dfb52a31be32e814ad5ce9eb596caf30f84121918d9780899bf55a53f55215028e89a2df6586050b9f8dffd5bb26b4e20666dbe3c78021a7182c778ec034bb51c456858f998b4588c973485aec51b369bf879f43380ac5664ebc041e0010c5b442059020c51183b1a02f88d0a21e454823787c7702275e1211edb7be9c3e64be1af38ba812065464f067c24b5cf82909d0fbcc814583221513ed560c4a9a24a7f9eca60a2c4c92d71ccd96901523f1f9f4f3102afdc02ddab82a6faac9320751eb2a81056b7fd6696d06bb00b34c3a45fcc008a2a4089a6616208117ae6896c5e5e0a4a89f86e3b58dc8d3635090bca6503a148433d5f1aff61868da8d791983b04bb3a25dfadafa1a723ff888b717cb829c344446360b34e8ff6b7890a50cda1a9cc86d238f787b1f3c47dd1bd266e027b013b43a3a846293456bc251ab36012b19aed55bd60a2336cece4739b200d875cee41b87251ca47d4df5997229404d62d1978e95602f494092eef5966f030024c43160a10f3c38c095a157f9680cb842351f2a5ba1ef146b6e69759ac08f542ef47b8436b47941f45c4fccd204cbb536ad8da34f7169fb6ccd7e0250216a9ab61dee0d32a246c6d8d72f96058e80a5ac6bf9ae81bf9975d38fdd0808575967adafc4981cac2797abf06f805198fc1f84bee8b2bf322f39706
def recordsBlock120 : Nat := 0x8e2049b09033e428916bad32b0f4f386a7068fbb8248647e107c6478f7a22bb510d20407ac7190ad66bd6433e291ff2700967c8c5480699bb0c3cbf78a5fc4b604a07edb1ae6bb0d974f484f694df45021c62729d7206da3a7f61dfce4fb4d015fac572abfed81e56af55a543cbd1004f47f4f5b8aac0280f4d4ef5218d3804aa8f486d07c652f6686a557c8ff432405cecbcdc9bb9fb953e476b985b4d81486e8ec86d4e698f57d0371e153d083c65a4d34e28cbbbd38bc1d9a84a7b46695bd69b1973cd7a5ee840be940069846aeb11ef9078b5a08d6bc47d892af80b49e74f044b0f9886e2a92dfdc884c046f1c4cb717b52f1b78602171f79160500b9c714d9678e12a73e37106006f02470b48885122ff45b0231d68daa52015cd6a6a1569cb96de85645bcad207c114ad59549577ca401fb6cdebc659140402510b941119f4f769d5c45ee167f024becf5f0f1365fe24de4f1d25e1408152502dd547e482e55a16237d34b2380acaa30c62ca6963bf146db3095216805280688b251483c1f35c77460ce01902b08d65d666775bd712aee2d16fb42940440970bf52d248672bb9395d5070c349d6d7d90180c594457df94a772d08040372daff1d719166aa329af26af4115441750d0142fd1137d8e3f6d331ba80ac072b3df48c1188d68b9830d39a051535bc66d651ca09fe67a939c67d6ac045d70b9afb07ae404919338a005f40040699ab7f7c4665a9ae44e2a32f33c010f343b84e6eab4aa6488e91e0af21c0c410d71b9143376fad441f282f2cfa04aaac982995059c8cad22db804767b02b394dc0e499d1cdc49524082bf33b001caa52dac200ba0aa206d1236999dc01b9a27a1dc3c65f8fb04248bd4de7e01812ef2c74b6c135e1210ea9fa04a7029e3db63fc03b687a0f60ebfd12e5580bd8eb02a3db48ae636df14997a32a99db7260cefcf2dd3d42a74af957ad8404a8ed88ddd7aec07782df375d686c30139acdd85a39563e5e67bc3a8980e7011eff270a763ff369d96c9b6be275c4083c6edb7a5d65db6df7de69398804a041c17b09e9af85d1285a66f070e2f4163d202072cfd2b0093fa99cb60e17081404a8e511c18fd8ef5602f3442da2c04d195a30516b9ef3a3cc631639b95a0419ea05ac2b9e50203a95a8e2576c6037a4779bf17204f9fe39ff755c98e18f1aac83d570fe2e04427c80e3fb49f409841bcf3f23c642a2c9c91c373a04a046037b4e0360a0b1faf827c1df30250e33ddf1d7e591844d9e7ba15dce3620128d3f62994f26ae032cfb01a893cf8085afbcdd05742fd6affaa7b8c4f9de1c161fe980272ae8c804a79edc576ba02438a7979de9ba74c8ced2e6704130810d3645990efef849fd5a4a09f41af40998b2cfa2cef250b84ecd9a3f2602a04ebf62dbe53271de4129da905faca71b09a493c1b85a6cb37991d166e679e8006c2abf2b3529a07b92f202879fcf0010abc222435a0cdd899bdc26e3c8940444567fd4a31cc76ada2957a7d309d0326e9b8c75c39e4125938332dbbb67810802709514b8386e33bf7b0df13cec04d5496f844a9c4f4ff374d18c4604a0292f203b2ff280366d8c277177e6d1067a7dbcafe29de81bb017127583b66808061627d71b68cd943a41b8fde7ce80825b21bbcfeb6d1707702df5d025c2051ad3b80f77613c7d2e6f0ec7d32cc16819a72e39d68e12cf918f7ebb0116868f46f4d76fb125458cf74fc796884c08c9fc5991e33ad76b33b09a07ef966043d18bc109f14de9a5d66f7531d
def recordsBlock121 : Nat := 0xf4716178f3ebba82a3395df6208dee5347015a47f47944c631f5d3faa35387420006f632bc817b7430e82b188cc4a4d1e04b468ba0e3112336f36d1b7220a690028d44d7051a047918ba76f90b2792d812a34c813881b5327b52b0802b61a2c09b0fa8071c37c079af57cde1de0d180510c734dff5d07b671771d2f21e00802c121f2cd40e2bd9af6eb85d91d6750113c16571984b800c04e3076a7d5a500ab549b41ce407c170d1dfb04ebc07e28d635838b65d7eda6e89016734069603bbf16ef95e9413b374e03038092670142578eb4c758e6e7457597be0b07540c212fee1187af8226e0b095d1c4d22042ce96867de464249295dab383e69201b212f848fca5d6f2c70e42911581a813e7e02df756d051749f40948c55a2452d7e09666ca7ed74806f610168e9680368c80e389b41c8f01fb4ed4dec68802a06c4c13c0d9fdb917e2d3a92b83dab98f64153062e005ba79e4fe4413d1808cd3d61ac951feaba8d2087dfa0d1404d23a18885c0e40e36825596fb8686221ef4c17a7f02a283a0b27614466478057e156e1e4eb28e38680c64acd827000bf8c399e96d0c7ae8b7e30112897e04ce8989e0b0ca3bca50ac535bb2c9b128c50d68ec37cfe69aa0f2f89beb0102033842cb562aae3e9dfc61afe21a840a79fd5f2bd04947b116c7a6b06e400036db61868761489b2f782a2f9dc6a00211da90813c6d28d73abdf9fc6c00b8296809b42d2ce611b185a5f43508b880585f2a451c859446ea17e6950a8d3c053d66bd381361965e6ad0163194c9d02017863487bcc9b63d08d725f4ce4f0a44991a47a7b0af4a72bd3374265a9008e1aaff9ce45777bc7adf956df6d500534bb3ee0549d69395748346b91
def recordsBlock (n : Nat) : Nat :=
 (if n < 61 then (if n < 30 then (if n < 15 then (if n < 7 then (if n < 3 then (if n < 1 then recordsBlock0 else (if n < 2 then recordsBlock1 else recordsBlock2)) else (if n < 5 then (if n < 4 then recordsBlock3 else recordsBlock4) else (if n < 6 then recordsBlock5 else recordsBlock6))) else (if n < 11 then (if n < 9 then (if n < 8 then recordsBlock7 else recordsBlock8) else (if n < 10 then recordsBlock9 else recordsBlock10)) else (if n < 13 then (if n < 12 then recordsBlock11 else recordsBlock12) else (if n < 14 then recordsBlock13 else recordsBlock14)))) else (if n < 22 then (if n < 18 then (if n < 16 then recordsBlock15 else (if n < 17 then recordsBlock16 else recordsBlock17)) else (if n < 20 then (if n < 19 then recordsBlock18 else recordsBlock19) else (if n < 21 then recordsBlock20 else recordsBlock21))) else (if n < 26 then (if n < 24 then (if n < 23 then recordsBlock22 else recordsBlock23) else (if n < 25 then recordsBlock24 else recordsBlock25)) else (if n < 28 then (if n < 27 then recordsBlock26 else recordsBlock27) else (if n < 29 then recordsBlock28 else recordsBlock29))))) else (if n < 45 then (if n < 37 then (if n < 33 then (if n < 31 then recordsBlock30 else (if n < 32 then recordsBlock31 else recordsBlock32)) else (if n < 35 then (if n < 34 then recordsBlock33 else recordsBlock34) else (if n < 36 then recordsBlock35 else recordsBlock36))) else (if n < 41 then (if n < 39 then (if n < 38 then recordsBlock37 else recordsBlock38) else (if n < 40 then recordsBlock39 else recordsBlock40)) else (if n < 43 then (if n < 42 then recordsBlock41 else recordsBlock42) else (if n < 44 then recordsBlock43 else recordsBlock44)))) else (if n < 53 then (if n < 49 then (if n < 47 then (if n < 46 then recordsBlock45 else recordsBlock46) else (if n < 48 then recordsBlock47 else recordsBlock48)) else (if n < 51 then (if n < 50 then recordsBlock49 else recordsBlock50) else (if n < 52 then recordsBlock51 else recordsBlock52))) else (if n < 57 then (if n < 55 then (if n < 54 then recordsBlock53 else recordsBlock54) else (if n < 56 then recordsBlock55 else recordsBlock56)) else (if n < 59 then (if n < 58 then recordsBlock57 else recordsBlock58) else (if n < 60 then recordsBlock59 else recordsBlock60)))))) else (if n < 91 then (if n < 76 then (if n < 68 then (if n < 64 then (if n < 62 then recordsBlock61 else (if n < 63 then recordsBlock62 else recordsBlock63)) else (if n < 66 then (if n < 65 then recordsBlock64 else recordsBlock65) else (if n < 67 then recordsBlock66 else recordsBlock67))) else (if n < 72 then (if n < 70 then (if n < 69 then recordsBlock68 else recordsBlock69) else (if n < 71 then recordsBlock70 else recordsBlock71)) else (if n < 74 then (if n < 73 then recordsBlock72 else recordsBlock73) else (if n < 75 then recordsBlock74 else recordsBlock75)))) else (if n < 83 then (if n < 79 then (if n < 77 then recordsBlock76 else (if n < 78 then recordsBlock77 else recordsBlock78)) else (if n < 81 then (if n < 80 then recordsBlock79 else recordsBlock80) else (if n < 82 then recordsBlock81 else recordsBlock82))) else (if n < 87 then (if n < 85 then (if n < 84 then recordsBlock83 else recordsBlock84) else (if n < 86 then recordsBlock85 else recordsBlock86)) else (if n < 89 then (if n < 88 then recordsBlock87 else recordsBlock88) else (if n < 90 then recordsBlock89 else recordsBlock90))))) else (if n < 106 then (if n < 98 then (if n < 94 then (if n < 92 then recordsBlock91 else (if n < 93 then recordsBlock92 else recordsBlock93)) else (if n < 96 then (if n < 95 then recordsBlock94 else recordsBlock95) else (if n < 97 then recordsBlock96 else recordsBlock97))) else (if n < 102 then (if n < 100 then (if n < 99 then recordsBlock98 else recordsBlock99) else (if n < 101 then recordsBlock100 else recordsBlock101)) else (if n < 104 then (if n < 103 then recordsBlock102 else recordsBlock103) else (if n < 105 then recordsBlock104 else recordsBlock105)))) else (if n < 114 then (if n < 110 then (if n < 108 then (if n < 107 then recordsBlock106 else recordsBlock107) else (if n < 109 then recordsBlock108 else recordsBlock109)) else (if n < 112 then (if n < 111 then recordsBlock110 else recordsBlock111) else (if n < 113 then recordsBlock112 else recordsBlock113))) else (if n < 118 then (if n < 116 then (if n < 115 then recordsBlock114 else recordsBlock115) else (if n < 117 then recordsBlock116 else recordsBlock117)) else (if n < 120 then (if n < 119 then recordsBlock118 else recordsBlock119) else (if n < 121 then recordsBlock120 else recordsBlock121)))))))
def records (i : Nat) : Nat :=
 (recordsBlock (i/81) >>> (125*(i%81))) % 42535295865117307932921825928971026432
def rowSubsetsBlock0 : Nat := 0x1e3e72e1581fc67894fcbd0aa11a45f7f721a2dc68a525610d9c226477a768dd91c699c7564029bf1a297ed8fa0d38980e2b73d817b1a86d1cce11a3c680e2b9ac77b799c29f75c8e92c670a7dfdff5fa19e3e8d03bbc34670ac7758165e26672fc026d08468143596b429119e3e8d9f2aaf0670ac41cda3a319c29f7f84fde8e814357188f0b19c2b1e6a601706814323fd218719e3e8d0ad02f899a2c9001136226068fdbce726c67951a2a99b5f1a4463e647c73c670a7dfc4edd119e3d6691592ac681435987944225c2b1e717483498991165aafa799c2b110f2a348e67f98333078a3a0823f66462e8970474004e86a1a232cf2fb1dbc67047400622f79a051e21622b7c670473fe9e0411a03787f1aaa7c681a3f962a1d226264383412f9c670ac4420572919c11cf65cb2ec670ac0eb2361f19e3d672d1a788970ac79aac9e42645e665b3fd7c670a7aa56ccc719e2418bce00fc678f102ce8dcf19c2b110f2a36897894fcd95c5225c28d17ed8dbc6813ebfa1b82f1a038ae6b21ac89704740063143d99fe60c5ad784667f980c4025b19e0bf0c61cabc678fa010fd33a25e3d59ca7dc9c67894c74ee997199fe60ccbe25e67047400631f225c11c29eefcdc67042a62055df199fe60cc6f82867894fa6a571b1a2644596afa88970a7dfe13f8226d44f81a02d4919b5c3ab879633201f5ffae743c667f4e94d2b7f199fe536a2535c66fe20645484f197d1a327bce3c6679449721def199fe60ccc1e489
def rowSubsetsBlock1 : Nat := 0x2051fc3f9ac789795f05464a22264768e52033bc68147bde2ee9f9a051ef78bf6689795f70589c8825e57ceb3dcd549b50ae20bbdc626038ae6acf4a86795ad4064e4e25e3d672cc8168678f59c9818311a49103344ddb069248a4659a86a5c11d0018c7a8e795f3861b7a626051fcdb09b34978fa00f381891a081264f6bd88981ad2cf5b69625e3e8043a26c868abbf42be33525e3e8d0a7dcd8678fa369a4546e645f8cd4b6dc8992ad7311adae26264458f9b3c4670ac798e783319c2b110f2677e691ded32de90225e56a833a3c6468930767fb1122624c103d4f95c6795f3ab321a419c2b1e71c326a970ac74e9112719e558e881c8ec68147bb73f86319e3e8da63f1b497894fcd95c4a3a68c4a79697b498211fbda5d76e5c29f7f84c21e670ac443b5f5219e558f1cc9704678fa367df4442627c602ad65dc679563c8f777225c2b1e71c6e35199cbedb7009b19e57b3eef5d9c6892bdc99d4ff1a2656b74655f8980e2b990350119e253f3604b2868995b0244904260847e53c1cf468995452bb53f1a038a10884fdc691e36cf7736426477b42fb8f2c67894fcd95ba3da7075f37140a9180e2b9ac8603da708784dee609181ad2d12084732067d7df316fc6b6442e67bbad91e253f365355e69b5c3a9c27b225e56a83ab8328967f9833306e3d9e56b59d027f49795ad197491719e5581c1412dc689f64dab598619c2b1e71c6b9b981ffff57d34f1a2631f1d38a3c689f61a91358a25e3e7fa83380c6
def rowSubsetsBlock2 : Nat := 0x1e569ad81b83c6
def rowSubsetsBlock (n : Nat) : Nat :=
 (if n < 1 then rowSubsetsBlock0 else (if n < 2 then rowSubsetsBlock1 else rowSubsetsBlock2))
def rowSubsets (i : Nat) : Nat :=
 (rowSubsetsBlock (i/81) >>> (54*(i%81))) % 18014398509481984
def rowPermutationsBlock0 : Nat := 0x76c34bce87280ac4ae6c8180a7dd6546180ac8c3304e76c34b56ae16b3327db40e76b1a4959a180ac5b8f0fe80ac8e7e7296c06983e59d809ad0b87b67fd91bdf4c980ab0612f8976c1d3eb5617fb0ef24acc6c069857a6c8087d14292180a97fb456180ac8e9794e604157bd1617ef3f04c5617ee20ae9d4e7ee26b7ec3180ac8ddd3727fd13bdeb2180ac093a8927f9fdad356180ac8e97a61751c6b4e1be80ac6f7c561809aefa6ae180ac8ecaa0e74cf745ff3180879ad128e7e0d88b78c9809ad002c257ee251887b66c036a0d8c9809aed6f4c956569f74f31809ac8b69ec5ff48db6d9c80ac8ddb2eb80ac8ecf5617fd91e574316138274bd8f7fd91e57a61809ad0cc561769520df1327ef11a2f1318074841862f76c34bcef317ef40d031617fd91bdecec76bfd97e32180ac8ecab2180ac8ebb82f76c2e82e7617fd60407f8180ac8ebb8c9803919cf3a9769e8b50b8076b675e14c980ac4add0c980a97fa082f80ac6f7c4e87350d58b4e880961bc86ed80ac4adc97080abe709f7180ac6a3f32176b18dcb0ab80ab16b3a6180ac8c3316180ac8ece12f80aad8045e180ac6f7bf31809af00b8c97d252c068c980ac8c1f42f76c34bcee34
def rowPermutationsBlock1 : Nat := 0x808313e656180ac6a42edb76c1d3e6b217ee270daa3880a97fb3f3180ab16eb5618087ce3044f809aac40d6176c1c888a31556a39115617ef40f8b82f7df8f7a344576c1c2cb4c97e0c10d37ab80865ef74c9808661938c98094cedd4138098005756c75162855c3c76c1ce4376176bb4f739217fd91d55920809aaed872180abe166bb176c32c7290f7ef40f6743176c34bcf56176c34931cab7ee26b7f2616957664e4e380abe4725b17fd7a6ab56176c1d3ea12f7fd91e8f56180ab15c0a707fd91bee72180ac6f6882f80962a6684580ac8ebabe56b32399408d807194758c980616b0d4c975195bbba5280ab16eaf3c804e326626c809663e7d617f6902b6cae7fd8ff04431809aefe7a6180ac8b8750e7fd740dd9616b3325ae72180ac8b7e1126c0697de9b180ac285a7d27fd8ff04a61809af01ef3140c72d5c20e7dfbea1af3176b18d94431604198eb28e7fd91e8ab2176c01d4d28e76b1ad0b8c972420cf88456969093edb680ac6f688c976b1aa6f4c9809af015ab176c34bcef3c7fd75f5173c6b2e7f60b3180ac8c296b17688323644e80ac28c9e617ed8b55a531566704d328e7ef4075692180aad844f316b2e600e0d27ee2519c561
def rowPermutationsBlock2 : Nat := 0x7ee26b6bc885571cf178be76c3492e721803ad51b12180ab16eb4d2807174bc85176c32743d617f8f94b444e7fd456497216c0695f3161809aea7776180ab16eaf316c06988aa0e80ac8e97431809aefe794e612622199a169690a65ab176c3480d88280a7c141bb676c34bbb8457fd472f0a997fd8da9d0be809629b05f580ac8bc353c73292b0f26180ac8ecaaa86c06988ef31809aef69311612666a740280ac6f76ec17ef40f269ce8087d986b2180ac8ec5ab1805ff33cb31769e961752176c34bbb8be7fb5c1dc5617fd7a40f04e732d982b56176c3430dea180a607508d280ac8da07058087d9777b680aba26b8e57414193a6497fb5d056f7e80ac6f688457fd7a66a5ec6be35b2f56180ac4d8d0e880ac6f3b5e18098001fa617fd60f3c28f604198fef317f692374e2f80a64027a71809ad0c5fac807484515617fcde8d66e3809aeaa0111751c62c59a16b33271f97180ac8927761751c68b2b31809af01ed8f809ad08b5e17fd8dd38d7080a97fa084580ab94392c576c34646a6b769e57d18c980ac895e5727fb1798356c76bce979dec8085e1bf161809af01ab2174e78f3590f805facc25617fb57a046117fd91e1493180865f0ab31
def rowPermutationsBlock3 : Nat := 0x769e968148180ac7dbaa4980ac8e7f3897617bfc01ce80ac7df5b6d7fffcc1ebfe76b1ace7a6c76b18dc7b2c80ac8ecf45980a7a2028d280ac285a231809fe39131e7d12542c561809aed7e721809aea7764e55950c86b217fd91d5fb1e80ac6f72ab176c1cb29ea1751c630689280a6274a4317fd8dd4cb31805fefaf74e6c038973f316b3018fca61807483c48198096690c8c97fd91e7b8be80ac6f2b59d559314ab4c980ac8ebb8be80abde7ad1c74141322d2c76c34b966c96968eb1bf317fd60f744d280ac6ec18d1751469bb00e6b2ce2b983180ac8bc3b61809a01604de7fd7a04d51180ac8c2e60e7fb59fe87217fb5e12e87274e1afaf5617ebc438f94e76a85526f2180ac8ebb2996c06987b8c97fd5876659d76c34aa0789744986d5f7e80ac8b7e1ac76ae5f54abc6c04e0daa9180ac8ecf44e7b1feef97618086612eae1804e12db6d280ac88aece180ac4d8d1618099fe4f43e5f6e28bf56180ac8e8e5e1769d1ea2b2176c345aa18e76c01d615618086616fa617fd8ff2828e7fd91e8ef318087d98b5618097fae71d28074843cb616b26797474280ac7d455698074a3908c96cff0af7a3e76b1470099d76c18d6bf2c751c6b17a61
def rowPermutationsBlock4 : Nat := 0x7e0c10369b17c1a0cb8a137dfbe96a38176c34b17edf7d15437ea3080a7c1559616b3325b2b31809a8c05ce1804cb511931613556d612f7664ca3333175192614ab074e78f3ab2174e78f3f56180ac4adc9916064b67e460809a675cc9180a7e330a9976c01d4d82f74e1af9b8c9809aefab52c7ee270db28e61007ac756c76c346269e376b187ec63180ab144f16180a5e5b2572809a8cb62613ff5378d42f76c2e5c983180ac8ebb17080ac8c290816b31b06b56180ac8ece6db76c16e1d96176bce94b7613523951ae2f7d26e2177117ee270dabcf80ac8e7f305809fe0eba0f751c4be88c976aebd5756c76bce106d8f76b1a7aec3c56681b107646c067904a617fd4564cd2f80a6274a28f76c1d33a9b176b16940d6180ac8c31d2f80a95fb038180ac8e56ae180ac7dba92b7df8f4e326180ab0616c4076c03ca019176a386a241f77aa5b55085809af00b29976b1a75917280ac6f2c38980ac6a43d6c8097a259a0e6848a28f9bc80ac6e8a372768b5b6732176b1ad1f56176c34bcaa0e751bc0738315f7fa7e494e809aed8316180ac6a43c4e80ac6f77b215653eddaae17bf4f6db2926c06904692176c3434ee214b739fb91be80a4ac56621
def rowPermutationsBlock5 : Nat := 0x555eb85f4317fd8ff3c4d2769d1c0ab317f8ace083426064d5d27117df8e97a19d809aed6f4be809af00b84580ac6f444317689e38773c7ef40eb1dc8804c54b403176c34bcab21809a8cb5c3180ac8681dce809af019ec180ac6f7248176b1aa7e721809ae7d1e526b3320069216c06793c56180ac895debe76c1d3e6a0e7ef40f9f56180a97f7ca6176c34bbb8c980ac4d794c95f7fc75b8be768b413d2997e0d861b4c97fd91e3f2766b32bf75f6c76b1a7776e8809aaedd16176c34b97a617699d0e51be76c34b9743176c03cb456180ac6f4494e80ac0384c6176c34bcaa92809aea776d280980056f317689aa1a5616137be6e40e80ac4aec321809aeeefb1e7ef3abfe76176c32c03ae180ac6eef8196c065738e9980ac8d9fb1e613827388c955950c778c980ac4adbd267edc71d4a6c751c26ad2085571cf2b56176c34b8e5e160412a00b8e80ac6f03ae17fd2d033d616c0520aa1be7fb57aba8617ef40cfe7217e0d835b1d2804e32655728097ffdeae17c3ec1fcb3176c34b9794e3ef997fbd6176ab8c4860e809af0154815653eda29b176c3272fa9976c1d3d78c976b1ad0b28e6b332446bb9809aac2d0c9809aef9268276c34b979e8
def rowPermutationsBlock6 : Nat := 0x80ab16d784580ac8e055f580ac807f5c8809aeaa011c80ac8c296bc8087d411d527fd91e8e12f805e29848817fd91e5728f76c34bc548180aab646d5c6b332001ee17fd91e8e0ab80a607f7a617fd60f6e0306f8c9a6a92180ac8e9662f74e101e106180ac864ee217fd8ff288c976c32c682996c069755ec1751c6aff30576c34bbabe58087d6da64380ac6f7bf3c80ac8ecf56c80ac6a43cd260604eaf3816c06988e1be76b1ad1aa92809ad0118d180a97fb444e7fd91e5794e80ac8ecef3176c34bcf44e7fd91bf316176c34bc09b2769e9653a6180ab16d77b6566704d384576c34b4280e61269716f897e0c0cd5ce580aad84556180ac6f77b2c7ef40f9f4e876c3493316176c1ce431317fd8dd4d04e559394a75617516281da72809af01f56176aebd575617ee22fad04e7df4320cac174373cd36be80ac6a43d61556d677f561808661a744e7661b7cbf5276c30a1db617fd8ff287b6808c8587d25809aeee66257e9596a34be8099fddfe4976c3491f4457ee270ef561751c65d5dec7ef11ccb43455950c8b44e7fd79e2ae217df8fa5356180a919e68d25db2b9c6f3180ab9faafbe74cf7428a6180a7c68e04e80ac6ec631180a5e561561
def rowPermutationsBlock7 : Nat := 0x76c32c7c5618072ed19f31809ad0cc44e76c29b8d61180ac8ec548180ac4d886927fd7a40eb316ba6e3cb9be809a8c7e76180ac8c31dbe80ac8c330d276b18d8b5e1808660a102680a97f278197e0d4a1129980ac866dc0e7dfbea078c97fd8bb0db896061e69756180ab139a1ac80ab16eae3480a90ba51f17ee270ae5e180ac8c1ee8e80a95fe8ae18072ed15b216041797494e8087d6ef1617e0c10e744e751c6b4ef3135254b608a180ac4d8d04e7fd8b5b5f6180a4b1c692180ab16ea872718058331618087d6db3b680852de3e6980ab16d78c976be5eeecbe7fd7a6978c980ab15bc78980ac6f7c56c7fb0ef2948880a7e344d615f7fb696eef808660f1f71809af00ab407fd8ff3c5617fd45644081809aed126ab6bf9a9728ed4ac36ca2a6180616ab072f8061273888180ac6f7104f7fd89352b217ee2709e72980ac7df6f897f796c5542f49a64208b856b298bdd3e1808660a085f5571cf2b56c7fd8ff04a6c8067f8a3ae36be3526dea18097fad6bc18087d985ec18096691504f80ac4af0d6180616b20b3180ac28c89ab76b1ad1ab21734fe66bf1b56665b036617ee270e5ab17fa2c7fdd2f809ad094a6180aa0646a707fd8dd394c9
def rowPermutationsBlock8 : Nat := 0x76b1a1c5eb18087d95343180ab16eb44e80a7c679e9976c1d13ad917413fa600c9767808ba4be559509dae997e0d8852aec80ac8e19de580ac4d87acc76c33d9ceb280ac892713176c348c3b6176c2c5f988e809aed7dac1809af01f44e7dfbe998a017e0d83237616c051e0f1618086616f94e7fd7a6a6b217ee270eef317fd91e8f4d27c3ec1fd161768831fd6be7fd8327132976c34a9fb1e7fd7a3fae997fd91bdf4be806168710c96b31adca72c7fd7a6aa14580ab117b26c7fd5ac42cd26064ce15cc1809aeef4b8e35f6de3466176c3462764e4b971bbbb2180732bc0561751c46c373180ab0612f7e7fd6fbe40217f8ca4ec56180ab16b39d2726878da5617fd8938a6217df8fa5344e809aac2d0be80ab143a7e5809490934c97fd831fdf3e80ab16d729976c34bcf56c7fd91e8e1458074a39fb2c7fd7a673a6176bd032e4618061469584e8072ed1a5617fd8b81a86180ac28c917276c1d14508180a6274aa617f8acf0f44e80ac8e5a8c176c32c085216138469f5617fa28bebab176c307f0c4e80a96060f3180ac8c2e69280616b0d3b65571c6c9c19809ad0b88c980ac8c1f4be7fa2c7eb4c980ac8c2e72180ac28c9e6c7fb17942568
def rowPermutationsBlock9 : Nat := 0x80ab1161f1e80abe6f5ba180973c1c8a880717531a1980ac8955d6880aab113eb176c1d3b3a617b81807ab70809a89aa8617ef3eb0f32180a60a929ab76c34bce12f809acb8e6c18087d98ad8f556d620f2617df8fa1ba6174e1af9b82f7c3ebf607316138220f32180ac8dc88497fd71eb6a616b31b05651b80a9604d2997ee2510f81980ac8ebab40809aed830d280abbc8ac3880ac8ecf4e87e0d274d481769d1ea612f751c6b4f561769855b11a176c33af6e6b805ca2db3217fd7a673431750fa0be17180ab0b88a3180a7dd9bb2f751c68b31617eec53d451176b10525b036c0520a6b2180ac866da6c6b3307ccb29751c6aff38974e78eef2ef76b1a4d68927fd91abf9d880ac8e9733480ac8e55851809ad05852180ab16b328f6b301923ecc76c1d3775217fd91e85ab1809ad0b882f8086612d8517df42cc557074e74b60d6135f6fca8a6176c34bced8f604198f548180ac6f7b7e380ac8da066b7ef40f8b8c980ac8c1f4c97fd91bdf42f80749e580c976c03bf9d5480ac8e5a2187b34d8fc96880ac8ecf4d280a9605cb2180ac8e5b40e769e8dce8e176767196b317e0c10363817fd8bb26261809aefa69ce7fd91afb9617ef3eb13d61
def rowPermutationsBlock10 : Nat := 0x80a919d2c45805fb4834c980ab143b4be7fd91e0281976c1d0a362c604198ff5617fd91bf1dbe8096691ff3180abe695f316bbcef614d27fd601b5f817fb5e12ab217fd91e8f44e80ac05e95617fd60f6a48180ac4d86d4e7fd91e1b521769e967784576c01d107297ef40e614a280ab1672aec69690a6548180a7c68d4727c082f6316176bea2e1161804e32662617ef40f9aa0e8085b7c36616064d627a6174371b17ac148d2e2b39ce7ebc438fa617fd7a40f16180ac89276d276ace77a5614ac36cd5b217fd5efe86be7fd8feec389807ca3fa34180ab15bbb2976b19c0aa3e80a9604d1917fd9108f328809af01aa1980aab6516a876c3491ee8e80a7e5e116176c32c77b217df43212161809aef69f717ee270ee1be7fd8fa03d617fd9191ec3180aad83b4817ee26e5304e80a9604d8be76c2e84db0576c2e8116497fd8ff288be80ac8ebb191805facc1e3476c34bce14574d4789c2906b3328179d276be838e1617dfbe9d55717d256ac044e7ee26e4dac180ac4af07317fd8ff3b1be80ab144a721740e3f654816b32e70d16180a7c1467827689a9e2a6176b18dcc56180ac4af0c4e7fd895ccd9980ac8da077e80732bac84580ac8da0789
def rowPermutationsBlock11 : Nat := 0x76c1d3d784576c30a7942f80ac8d9662576c3246fe6c7fd8ff3c44e809af019ecc7ee22fabcab7fb5e0b6ae16126889c56180a97e8497180ab16e1ab1809aefe662f76bce3a333176c3406ca317ee27079a304a9d75dc861808313e57e380a7c15533180ac8eced8f74e78f2b8c9604198eabcf5f6e260f4c980ab16d7191613380e682f80ac8c1e7e57fb57b29e6c809aeeef45f80a97fb456c80ac8ebb0ec7678282116176c1954412f80a48c81721809af00b82f6b3325a908180ac2b6626175193507f217fb5e0f662f7e0c10e75616b327df1203724094f043180ac6f68170769e85b2f897fd83271eef7fd91e7b8457fd5efd05716138261c47580ab1171dec76c03c4040e7fd8bb25c3c7dfbe47364e2b13d7d24a1612663fd0be7fd5f01cb2176bce979de180ac88aa21280aad83f80280aad80da6180ac6700231751c4bfc44e80ab1143761751c6b3abe56126a7db8c980ac8ebb28e769e57d1299809ad0b82996c069885abc809ad094a6c7df28a44ea180ab114364e7fd8b889d4e80ac2a78511809af01e87280865926d927fd873c29817519350c9617e0c00139be76c3484aab180ab16e6b21805fb49260e8087d9814817ef40a2ec31
def rowPermutationsBlock12 : Nat := 0x76bce9832617a5dfb70ee180ac6f06b4e80ac2b2e13180a97a7720e3fd1f79b2b18097fdbb16176c1d3e6a9280ab0e4d54276c1d13ae997fd90d42f3e768831e63894aa1c57d0e97fb5de931616afe2cb49e880a9714aa7c8026015a3717ef40f9ef31751af31a71e7ef409f7761808750ef33180ac6f7c4d26b31a7e19a17fd91dc4f416b32e45d0c97fd91a87e3e76c32c68845808333258457d11f50467680ac6a43634769d1ea1ecc740e3f6f5617e0d88cb5616bbcef5ca0e809ae7d692168746316a327d14e0c2cd274375c27a617fd7a6aa1be6798edac44e7fb5c1a443180ac285a861808773a959180866077b297fd90d74d6e769d16095d17fd8ff27b6176298e834ee80ac8051e68809aefa585c808661a6f31751c6b4914e6c0654b0c4e7ef3efd85217fd898f5ee14aa1e5539b1809aac40c4e7ea88b5b7317ee22d1073180ac7df631e35f259999318074a39019176c32c2c37e7e0d77ac8e5809fe3559c57fd91e3d9b680ac8c330e880962a42a61808660b835b80a2f2825c06b3013fb7317ea90de05613ff3bfbc98f76c1954556180ab15bac0976c2c635ee180aad78f3116b331743e2f809acf9cb29768b40c46f055950b5bb29
def rowPermutationsBlock13 : Nat := 0x7fd8fec3ae17ef3fe9377080ac4511461559394a6f31809aefcf389751c3887b8980aab4eadaf80ac6f6829976b1ad0a48c809ac8bfde87fd76804e347fd91e809b25bd3cbbdb6176c03cb312f76c34bc96e4805f0950ea18012c8e901b7df8f9daae176c3491ed707ee270eab2180879aada617ef40f6662f7fd7a13b26180ac676f831809acb800c980a8712f1098087c86fed27fd91e7b8c9809aaec93ab769e968b4e880a9601b47480ac80cf31265ce8919831751c4bfbf3154938fbaa61809af01aa9276c3269c63180ac2b2e7617fd795919ce7c3d039df3176737f32c4e7ef3a8b1de180962a6628e6c06984e5e17413ffac4d26b3327fd9b660ed05ad8197ee251888c980a9601137e7f161eb1809751c4bac38980ac4d886a880aad840b2c6bcd54ceb2176c3488762180ac8ece1be80879ae54d26126a4e3b618086616f4316b32c4e62617ee2519c44e80ac8e5b5216b33284f5618087d98b44e6c069816ae176c1d3eaf316968fc6ff7280a97fa07b6769d1e938c97dc0e7eccc9809af00b28e751af005ed97fd91dde9b17fd91d9c7287d256ac056c80a4b18ee2176b1ad1f44e808661335217fd913638d1751c6b16d727cebe826a61
def rowPermutationsBlock14 : Nat := 0x80ac6f7c44e809a87380a17fd91e8aa0e6c0695f2b3180ac4ae72b180aa6cc9e0276b1ad0b7b67fb5e11b2996c0520972997d252c062997fd91bdf4457181ae27d6180ac895f26c8097a226a6c7fd91bf2b31804e2fbad117fd7a6ab44e6c068d3588156687a1ff826041966316180a97f039b176b18dcbf317e0d857a08e7ee270ef4d280ac8ebb7b63ff3bfa94c9809af00b8be7fd795969c57fb5dbbf26180ac8e8e5ec7fd7a13b26c8074844cb217fd60f3ca618087d95394e751af36b5617fd91bf30d276c32c7bf3180ac2b103ae76c3493304e6c06975b0de809a6a499a17fd91e579d280ab144eb317f1b4ea61f2809adf46f898087d6db4c9809a03bfd6e76637769b8980a2f6f29456be35abb52180ac8ecab2c80614bce16c5653ee1ba616c0011b7a6180ac8e19311554d5f370407ef40a2f26180ac86459a17f18c7bc4f280a97efcedf80ab16aa5e180aad83bab176c34b42819809fe391eef80ab143b4c980ac6e480e97fd91e7b7ab7eec0b730347fd8b87b8747fb5c1db7e3751c2a0d161809ae3870e276c34bc5ab176c01c326ef80a7c68e161803ada4eee17fd91e5731380ac4d8cb316c0692e62ab7413dd4db617fd7a6aa12f
def rowPermutationsBlock15 : Nat := 0x80ac6f77a927689e888a6c6968a6ce76180a91c7784f8074a32e9ac8086619dab180ac8e9728f80ac6492ae1751c6b3b1707ee250e18d16c069041ee176c03cb36db7daf0ea05d376c307dd0458027c0cdc2580a7e33102f750f97c3ed9809a0164f296b31aff671476c34b9743c8098001fa6c74d478ab4d280ac08f99a1807194895616909a5644de6c067937b2176c32c77a0e7fb5e0f7a617fa28acab8e80aab655b318072ece29d27fd91bf304e6b29b0e16e57698511968e4a9d7e448c980ac8bb5c2880ac4d86d5980a607f79e88087d40c11176c307f0731769d1ea744e7fd8d50893176aebd52b21769d1e31b4e76c1d3e14817fd8dd4d1616c06988f5616c06793c44e76b1aa12e727c2e76a0f217fb5e0b69ce80a7b5dde8580ac6e4d77e7fd91bded917e0748924be7fd91d5fb2976b18cda3727d00b57c44e804e2fc9e617fd6067696180ab16e6a0e80ac1cf6aa180ac895f2616126a5531617689e8c056169690a6f5617ef3a999dd2766338a33be76b1abefb1e6b31b0578c980a9604d845751af2de80e5f7fa8088c97de8d3789443fcb9d5f310604179ac56176c03c7ca617ee250e6311808661a2a9280ac8e8e4ce809aed82b31
def rowPermutationsBlock16 : Nat := 0x769cc0ae44e809ad0c7b216c06712fe61809800489b280ab0b82d6180aad84544e7e0c10d38c97fd898a56ce8086607878980ac8357a8574df8b6f0be4b8405188c97fd8ff37b2c809af01f4594b971b88a6c76c327430728074845144e751c05498314ac36cda44e7ee209c46117fb5e0bb5217fd91e89ec1809aed7cd4e80ac7df18e97fb5e11b8be7fb5e11b8c976c34b427116064d3af4be726a0ffd8c96138055cb3c76c34bcf4593ff5350032c80ac037098e80ab16b394e80ac67669e1751c6b17431809a0164f1e68694ed15616b3308c4a617fd895a94d2726a10115617ef409f764e805ff08d0be5655d26ea4976c33af6f058087d93a72980ac8e5b52c80ab16ea1c97fd7680556c7fd9191f2617c4015559617fd898af6907ef3ce530816b33284081b7fd60f7312f808661a75617dfbe68c3a17fd91d5f8ed76b1abe648380ac8d9f36d7c2e9880970604179988c9809663241f27fd91e8f56c76c32c7c56c8037c35f2e176c30a8d161604198f5ab180ac8ece0ab6968eb1c5616b3308b943176b1aa83161769e955c6ef7413fee1f204b988e6b73176bce3a24ab80a919e696180ac8eba40880a97f9fbe57fcc6cadeaf80ac866dc19
def rowPermutationsBlock17 : Nat := 0x76b1accf3897517c0f4bb980ac7d878766126a42d1e480879adfd4076c34b148d17dfbe19ae218086616e5ab7fb1763b621809af01404f76c348c35317fd91e7b17076c34932b317dadb21852f809a8a19e61805e34d7fac6b969ad983180ac8ec590f8087c8b2171751ab4b18c97fd79596a49809a0036e1f8087d8fe8197fd8ff28102809ad0bd39876c03cafaa855950c5394e6b32c249e6180748450f3180ac8ecaa927ef3f014a6176c2c0c108e7ee25164a61751ae1dcd2e7fb5c1dbf3177a6e6e4f8980819419cc976bea2cd4c97ffaed00cd27ef40cf454480a9605cb2c69576b87431809aaedd04e7fd9160ed927fd299e48617fd8b9fb9127fcf87a9ca180a4aead061769e8b5f8d17fd7a4056b17c2b42ff1617e0bffd2a49751af35729976c1d3d78be751c29f8d026138055d0e876c32c72abc7dfbea1b56176c346271317dfbe928712802738384b180a97fb44d280aab6561614b5f2fdf31180ac4c2b2be7fd60f745617fd91b83a4e76c3491f4c949e014608be80a7c67a4c97d1543e08c980ac7dab76280a6274a9e86aeb35ab56c606450c5ee17fb174131d27a5dd1b180e6b2ce24a8617f7293480e17d256ac056176c34b5b521
def rowPermutationsBlock18 : Nat := 0x80ac6f44a6180ac7dfb38e751c4be7be576bfd96f0be7fd45639e997fb511b40fa559046d22997ef40a25dec80865bff7617ef40f9e1be80a73dedb2180ac4d8d0d2766311b40317e0d8893a6176b1aa82b3180ac8ece87280ac8b7e08e76b18dc2ab180ac5b55ab58097fda74be7fd795d2f897fd91aaf2ca80ac6e4cb2980ac2b2e76c5f7fa81bf3c7d23d38944e7fd5ac42d617ef40f6794e80a2d673f8176b837555f27414195776180abe15743174371b1d1617e945a35bd2751ab48da617fd8dab0d6180a62c8326135e3c50414e7ef40f8b8457d1240b7b7e80ac8890f697fd91e7b299809aec3f2ca6c05180d6d980ac8e97a6c7de8d386f3176c03cb456c76c3274373156687759dab7b44a47526176c2541c2707d256a88a6180ac8da06ef7de75049eb180ab061217176a7d4c60a17c401a8d98f80aba2a7e0f74346b687897689aa068c980aba2007797fb5e000789809800566db7ef11ee47286bdeedcd82880aa8ef643176c34b7d88d6064d65ab2180ac2b64e2f7ef3cda81a1751603c962f7fd4511533180614b5e38f7a5ae0d322176c34aa50ab8026027dcd13e299f40d6176c307dc3407fd45101c2f7ee17f20d0980866193170
def rowPermutationsBlock19 : Nat := 0x7fffd741a49809aeef066b77983697a496c042e75fa2809aed6f42f808ccd0227076777abd8216c0698565ab80879ae4f317d26e29967480ac83ad381556d61d776180ac4d8bd2f7ef1174d9a176c345700df8098004384580ac8ebabcf76b1abeaf5d809af00a51b7fd82cc0d097fd8ff0443c751c6b0d11576b1ad1ef317ee20d4da727de75b2f5216c052073a617ee22754da17ef40d0304e7f66337676180a6462e46176c1d3d729976c25a00bf660418dc3ebd80ac5b8d84976c34b7e71e7fb17409dec7fcf81f9cbc80ac03c11a17516281e76180a4267bf0e809aeaaf2616b31b06af3180ac6f688be809a623d18e7fd7a6a148140a2781cd6180a97fb31be768af9f77316c06954762176bd032de31809aeaaec317ebc43b38c980ac6a300c94b98938f52680732a917057689e3740c98096690c8be7f3de1e09bc7ef40f9ef3c751603caa6180966920561809af01f4d2804cb7e58317fd8dab0c4e751af2ba381604157bd04e7fd91b4762180731aac0f23ff3ac0c1367e0c10d38457fd5ef9480e8097fae726c80ac4d8d16c6af86caf56176c32c7b1be7fd89881ea176c34b979d276c0377bcd27fd91e16ae17eef49fa44e76c2ff70621
def rowPermutationsBlock20 : Nat := 0x809ad0c6ec176bfb6ec2318098001e6be804b03c076176bb4949c216b3325b1dbe80a7c150f216126888884580ac8ebb84580ac8d90ef67df8e88c9f9807996a2f4980010b82b1e76b1aa796bc80ab15c0b8e76c32c7248180aa942f261809aefab49280ac8b7e1a18091346ecce80ac4548e4e80a76018e318092f5e718e7dfbe1cdee180a97f7bd7280a960615617fb5d056e767ee5ec7df897ef40f4f37e7f8f8f7bce876ac7b5da6c8097fdbb04e7fd8d23062176b1a7ae572604198faa0e751c4bf24817fd91e8548180ac6f449d25653e609cc17df8fa3f191751c6b3b1917ef3ef458ee7fd90d7a9c55656de078c980ac6f6828e80ac8e84488769d1e6fa6c76c0158c9617d125301a7074e78bb904f732d958f16176633028a617689e80f9b180ab16dc9238087d98af3180ab1672ae17ef40f6728f7fd7a40a721751c6843b61809adf09572809fc43ef0576b1887f3cf7df8f92399d80a97e8578976764a5b0ec7fd918ca6496064d65f56c7fd606f823c734f5da612f76bfd97d6c17ee26b4632f804e322e761751af366b21769d852a8907b44a43c9e3809a8745f6180ac8ad0b70751c6b4e12f809ae665ddd76c34094b808087d93a59d
def rowPermutationsBlock21 : Nat := 0x7f9fda9ba6180a2f2840b1613846990307ef3a92a86180a8b367b8176b1a7777617ee26b7ddab76c32c44a617fd5f00d7ab6b323c31f0580ac8e7f2ef80ac28c09ec8097f530e5376c34bc9c907699f02fab1769e93ef16176c34b96ce380ac6f7b12f76bce981e2f80ab0e29ea17d252c104817ee26e3f42f7d005782f3180ac8c1ecec7698512d96180ac4d7811b7ef3f038845604197c66256040aa44d717ee27001db2809aed135314a9cbd2dd6180ac8ec09b27fd918e7131751c6b4aa0e80a607f794e80614bce16176c03cb3f315666ff7726176c1d14f1617ef3cdec7be6c06987b8be76b1ad0b8be76c32bef8198087d98b4596afe4bfe5ec7fd7a38cc3c80ac4d8308176bf2ea6f1e7ef3f047a0e80ac8c32b31808661938be76bb6bbaf2174141eff4d27fd58a1be615667047352180a7af58dbe6afe4b1077e80ac3f7928548f86040b8980ac8ece1c98037c28512c809aed7908c80a97fafb217fd91e8914e7fd8fec2851809aefab521804c54b39727fd8daa6c81809aac372b17fd7a57c77e80ac8d9fb2980ac7db4d6e6c0679288c980ac426f7b16b3322d5dec76c30a8cb317fd5efad40e80ab117b26176c348740c176c3465f1d2
def rowPermutationsBlock22 : Nat := 0x61384699ecc7fd8f3a25618072ebefb8e7b598e498317dfbe77f1617fd5f01ca0e809aec9aab180ac8e966be80a7c1558d27413ddb87215663d66f48176c346501117fd82fd5b7e6c01cb01cc97ee2506d7058087d9778be809ade913698086615738980ab16e51597ef11fd756c80ab16b3a6c76c32c72ab176c12efee5276ae5ea83117ebc412b04e56687c926be6c063289e617b594c6084e606489f71a180a0d2cc542604198448d180ab167740e8074a3a45617fb5e0df3896b32c4cdb057fd7a57c7897fd91a8217980a62c831596c06574872c809aed7dacc76c32387cce7ef40f67a617f8c46f344e7fd8b81a74e559389853817689a9a6521769e968b4d26b3322df261809af01e1be7350d23a1a180ac6e4cb1e809aea593b97ebc38506e580ab16d78be80ab9a2ce09809aef9281974e78eb205d7fd91e4e5ec809aefde5ec7fd723ef2617fd91bf1d2f6126a7758517dfbe92dd23809acb93731809aeaaea8f80ac8b4aab17d26c30057180ab16e5ec176c307f0d617fd7a69651b612688888c980ac6f680ec80ac8d9f99d76b18db882f76b1aa13b6c804c327f812734f5da75617b44ffd0a2f7fd91dde38176bfb6ec86180abc37a5e9
def rowPermutationsBlock23 : Nat := 0x4b987325d8c7ef40f2b5218081942c52f7fd91368f7175195c1fbe576c03ca01707772123110980a534d062f6b33284ef3c76b187da24e80ac83a38d174e78f3e7e380a97f9fb4080a2f85ef7176b1247ef217fd8f72ea2f80a95fed521563d89f4250751c6b4e0ab76c2e2bde317e0c10d382f80a9602943176a9ef3686180ac4adc3e57413ff988458087d97782f7ef32345a49809af00abcf80ac8954b5c7fb16e20a3c7ef40f2a690809ad09494e76c1950da6180614694c7261383b7d38176c01d5bec17d9a7e5f6d280ac8b416317fd918e77618087d93b37e8087d85c7057fd91d6077e809af00b19176c307dc902809acf9c99d80ac6f6d29076c1d14f16c7df8fa521be7e0c10e2b2176c340ad9b1805ff09c2927fd91e1a8c1805f3dc3ca17dfbab755617d0bb02e86176c01d614d2751af333a6176b1ad19ec174140e2175d80732bac28e76be9e933a576c34ac902676b1ad0b84574e78f39d4076be619e731803ab5c812c80a4923bd0e76c03b8a1be805ff0a0d6176aebd574d2769e964a5e1809aaedcb3180866198382806e404d9a5809aeef077e7eef49e68c96c050f969c5751c6b3b7b680a2d3bf42580ac649674080748419a61
def rowPermutationsBlock24 : Nat := 0x80a91c6f0be6bdeeddb6e8549ddbf776c34d6ef18e617fd91e4e4ce7fafe24c5618087cb1c97276c32c44431751c6b4f4d280ab0b0f351809aefe66be74d47832ae17fd8fe8b3815f6e28baa0e5f6e20216ce7ee18495a49751af3578c97ef40f8b7b66064cdfd5e97ef0c1a643c7fd91e859b480ac6f7b1be6b32a2ba921751af2e8a018098001f94e741396c9a526126a7ef561604198fab2180879ae55613ff208c353176b19c46f7e7689a8eab2980aab1096998087d9765266b2ff8b278980ac887217c7ef40f9ab2180ac4aec20e751bbe1e081809668e8a61559509eddbe75193ce14d28087d3e37617ef40f9e872808661a2a0e7ef3efd840e7fb5c16852180ac4d794be8074843d8c97ee268516d97fd8ff274a27fd8f9f00c96b2b4b2dc196c069857a6180a97a7b73c76c34bce8047329307ef317df8f7a200880aa8e4f9615f6e28be12f7dfbe77eb3180ab061792f8074a39904f80ab1179dab7413ff74a6180ac83758817e0c0fb73417f8f86dcb417ee22f9942f4b83ffe00c98097fda74c976c01d4d17076c340ad38c80a86e690be763e7ada9817fb5c1d29937f8acf0f56176c3465de2f80865c2dde15593937734176b1aa8298f
def rowPermutationsBlock25 : Nat := 0x80ac86128ec808603adf3c7fb5bc9f32176c01cdea0176c3022a972809aaedbcab7e0c0e4672180ac8ebeecc6b31b066b2180abe166581751c04d942f769d1c0b1616059e72ad0f7fd90d708cf76c34646b89809a25dd5d36bbd0eaa99376c1ce7b26c6064d3be72c80a960574817c2e900b1a17e0c0e4b16180a97f9f51b7de7585b6215ca75d2d66b6b332817a61751c6b454816be35af662f80a48d366e18072a40356180ac8c2cc307fb5c1c882f40b6e491cc9809ae7816d98087621ee9880ac8e427117fd3cb2ac697ef40f909b27ef11d3b16c6c04c0161617fd8baee131769e968b56174141ec794e7f796c64721769e90e3131751a6b7694e80aa616ca0180ac6e8edb26c067803625809acf9d67680ac6a30045769e96778c97329307f4e88061469533c74e78f3ef31809668ac521809a89a9b727689aa19f3176c34b1931176c346263be6b2ca177a6176c1d3eb44e809aefde55276b1a4815d14a8872801026137ad1b9757df8f4cab897d255ba072476c1d14eb3c80ac08c1e1280a97f735e17ee2688dc0e805ca2dfd617fd8bb2614e809acb929be7ee26e4e72176c349330d280ac8c1f44574e1af9a5267eed8e233e576c1d048685
def rowPermutationsBlock26 : Nat := 0x809af01ab2c80ac8955cd980ac2ab5c5280a7e5e0b317fd7678cae17ee265cd9b1751c6b49ec1809aefde4ce80ac5b88dfe7fd8dd4d0d280a97f3bae1805ff33d1616b332447dc57de75b8f29975195c2028e80ac5b576097df8fa3f8be7517811ed6c7fd5efe9a6c76b1247d55980a11a3d0827fd8ff3bf317ee25197b21696907d31616c05185dee17c3ebf4d0be769e57e544e6c04badd96154ad0dd356140b2c49f97980aa064267680a7b040e4980ac8ece8887fd272bcc6180961c56a6c6064d65548180ac8e56a5276be619ed6176c3438692176b161f4eae808660f69b18074a3a444e8087d6eddbe80ab163531176be838e0d280ac8b69ed9809a25dd6e676b16bc94c97df8e93ea3e809fc4017b97ef40f99ec17ef40f9ab2c8087ce6431180ab16b34318074a39a48176c1ce7b26180ac4d887216c0678c78c17fb5781d7728085d9d629980ac5b8eff676c34b7f38976a9b383b7e6138469f4e880a64bd5c318087c87fe2f76c3492908176c2e8662617ef40d01d2f80ac8e4266c76c01d600ab80ab116cd717fd918c917280ac4a0d72176b1ad1e12f7c2b23abb316c0520978c976b19c418e976c1d047253809aaec9445809800574d2
def rowPermutationsBlock27 : Nat := 0x80ac8ec404f76c3462776180ab9a6cf71751c6b4ab217fd91dd9f7176c1cfe3daf7d256abaec176c3246f0e38086619251b808313d229976c1d3d782f80ac8ac7e4980a97fb3e1374d00e630e874141eae57180a960600ab76c34b9728f80ac6f085217d256abf12f76c03c4052180a8fa5b68f769e8d54bd180ac6f67408809abd57b897fd7a3fb4c976b1692d0c97fd7a5e1b807e0d84c2bb97fd7674e5b47dfbab754d280ab144f0e880a979d463176b18cda1db809aa3bf79080a448a2f21806146959617fb5c1d104f805e56cd96180ab108d5116af86c9b82f76b16bdca1377a9f5fff897fcc4ec0ead76c3491f42f76c30a7e5c876c34bcf4d27f9fdad34e880ac864ed926b3325b316176b1a1fd38180a977a7e615d8e04821be8087d41b261751aedc2a7276bb6910c617ea78b12ae176be72dd7d176aebd438be7ee22cfd0c980ac08e56d976905416f7e76c1954556c80ac8ec038274141e8b521769c73e494e80ac8686921809af01aa0e804e2cbde3180ab16e14817f9fdad34d2802648c1a3176bea2dc72180ab16b26be8074a3a3f317fd8f3e7f217ebc43b38457ee270db8c976c194f537e7fb5de7f4c97ea8ce0b77e6c052073a6c
def rowPermutationsBlock28 : Nat := 0x7df8f7ad081769e968b44e6c05eb40e6180ac8c1f3b66126a53f4c9803af9516d97fd7a6a1abc7fd916059a18087d14280e7fb1798356161266410d617ee27076a52769d1df63817c2e9b310d274375beb5216b33284f44e805cbf9633176ad25e76be7ef40e6fb1e76c30a78d9180915b0cc82807175228c980ac8ec9ecc80ac8c3316c7ee2519b87280ab163a38176b18dcc44e7fd8f452ae15f7fc76ef3180732b8894e4ac523645617d252c1a56180ac8955d5269574c34a6176c1d3d728e8074a36c431809aed6ed918086039a8be804c7b0df69809aea9bc04751c4b46e74809aefcdf6d76c32c77a927ee270db8be8086619328e7fa2ca96b217ef40f9aa92751af3614816b33284ab21805e3cb304e751c65c6b0549c990b82996b3308e828e7ee26577a857ef40cef4c97fd2d8e177e80ab16eb4e880ab16dc3985656de1b4d276bce979cce7fd11c417218096691f1be8098005744e76c10c9f88180ac8c245b2809ad0cbf316138269b3817d188c7f0f57fd91e3e7296b33283b8be80ab05d69c576c03b85789809ad0949e86c0635261e87ef3a999d598072ed19d8f76b18dc7b214b9892e98d176c34b4266c6126a7eef3180ac0699ae1
def rowPermutationsBlock29 : Nat := 0x76b1ace7a61751c4bc4431342e7d46cae5f6e278edb66afe4c35ab176c18c9173c76c2c63a8926b2b459eb216b3308fc56176c01d4d8c97413ff987b66afe2c22c2576b185b69ec6c06790443176c3488750e6b314a9d961751c68ae7217fd91b3e1127e0d49eda613ff3bd1c20e6126a7db28e80a9604d28e7d11f61f84576c32c688c96be35b25ab180ac8ecef3c7fd475a0b3176c2e5c9e616c01d04e0d26c06988e8726c06981b40e751c689f4c976c1c312f89809797e7ecc769e8e429217ee22fad161604132f9d4e76b18d02c2575193ccd8c974e767d69ec6ac479b6d0c768b411862f7fd7a10313176c32c7bd8f807e63df13280a91c7e3218087ce50b80809fb8e14c976c307dd0c97fd8ff3c4e87e0d88cb4e880a954886e176c195045e176c2a409f7176c3273f321809ad0cb0ab80ac8ecee347fd91e8ee34751ae8499b180ac6f3b4ce80ab0bc431180ac7dbaa3e7ee2519bf317e0c0e410817fd8ff3b8727ef11756e2180872f665ce809aefde5e17ef40f9f44e80ac8955de18094cbab49180a96bc6ff680ac6a2fa9980977fffb6c809acb93d6c6c051b0376176b16bd872176c03cafa0e769d1ea68726064951d0d27fd8fec8521
def rowPermutationsBlock30 : Nat := 0x7616891ebfe74e78f07a6c809ad0c7b2c76be5f028d256687cc6b215666fc25ea17fd9164689276ad260c8c976c173424c97fd86e3ad1c7ef403c2d2c7413ffabf316b3019344d26b2b26bb00e7fd2d8f98317ee22fa8721769d1e6fa615653ee5356180919826f216b33283b8c96b2f912659d7d4d9b92f7e6b3324fe1ac8097a254abc751ab39aa917664cfdb6d276c345aece176b0bb4f43e7fb5e12f561808661a2b216c06926a18e75193ce156176c33a4556909e26cf7a3e809a8a0099d7fd7602bf2c7ef40a1bc887dfbea078be7f55c62b12176b1ace794e76b127499a174141ef5ab180ac8b0d88276be7e41bb680ac4add0be7e0c0b772616b31adcf04e76c34aa07057ee26b2a64980ab16aa5ec76aebd1fa6176b18dc5fac7fd91d5f97180ac8946a6b6c003639dec604198f590f74141eeaa38769e8b3044f7df5cbe55617fd91e7b82f73292dcf44580ab05cb4c9769d1bf74c976ab8bdd41380a64bd5c3c80ac6f7290f80ac8c31cab743756ee4e376ace7668457fd82fd408d7d10bce18c980a97f3ba527664ef6626c74e76fec5617316c4ada31751af35728e743754169216c0520ab56176c34b97a6c76c34b1e9b161268864431
def rowPermutationsBlock31 : Nat := 0x5595071b1d266b1dc7f1616b33284ef318094cf4860e76b1ad15481556d66ce9b15656de0728e6c069486bb97fd91e579e873292fce9b13fbbf3e4a13732d977a38180ac8e17edf76be7e5596176b14905ce16122404212f804e0d333316b2fe314ab076c307dc991751c4b6e46080a9604d82f7d1254188c97ef40f8b28e549e5eeb56c80ac89269e3809acaec63140c8a7cd42f80ac28c983140c6ca2f5617b57da5ae2f80a62406d8f7fb5dbbec3c5594aad07647517a30cd2f76c34931d2f76c01cb038176c33aba92b80a97fa0191808cc9a241f809aea5917276c32743d6c76ae5f59a0e74141efef316b33284aa0e768831bc85176c307dd0be69690a6aaa86c036a21561751c4be828e74d010fab2180865c371d27676b03cb31769e9686b2176c1d3aa5ec7fd8ff32ab176b6a09131e566684eb4c9768b40c48197fd91e566c9751c46c3c4e809aefe7a6c6b31aa0d51176c34bbb2997fb0fc2dabc7fd766daa91559394937ab751135966e376b1a7a01117fb5e12ef3176bcfd27a714aa1c69d8c96af86caf56c80a62c79dec76c2a1725b176c1d3eaf3c76c32b8a37280749e6732176c33abaa497fd91e3f389800102c01ce76c33af5b6d
def rowPermutationsBlock32 : Nat := 0x7dfbe1b9c19549e5c3b4c976c2e5c9e6c76aebd165686c05e84d6116b31adceb3176c03c27819612240435617fb5e0ee5e176c01ce8ae17689aa15b2176b16bdd1617fb5c1a494e709cdd608a149db4ecf56180a7a1eecbe809797ec8886064c586eef76b1aca6ae16b2639328ed49dcc67ba61751be012b21604198ae729277c8a0a7918087d98b56c6c067904a6c7f8171cfae376b1a45dea176aeb7d6bc176ad261504f7e0c99abf1b76c14bf6a616b32e6f94c976c34b055f576b1a7a011c7fd91be96bc7a5c83919217ef40f4f3057fd8ff3bf3c7eef87ef3816b33281794e5593949384580ac8e4280e751aef59ce5751c2a0d04e76bd089da72809800575617413ddbd04e7ef3f0136be6bdef3835615ff4beb34be6064d65f56180ac8955dec751af05f4347e0d88cb44e80ab0e6ae2155950c8af3140a21c50b6176bca26156176c3465debe5da11adf4317edc130c3427ef40f127118073268773c76b1a4d1e5274375c5f56169690a5b8be8074843d299559509db4c97fd8b5b5f6c7fb5db876e8808313e51be76c32c4494e60644e2e40e76c307ec32176c30a78e9960604f28a6c7fd8d9ed2085656de1b561612638f0b8e6041328a861
def rowPermutationsBlock33 : Nat := 0x7edc139a9ce6b31adcf16180962a7a5614b96dd15b21809adf0aa3e76c01d4d19180ac80cf3286b314fd16a87dfbea16b21604198fe1be76b1ad0b29976c01d4d8be80ac2b4db0580ac2b11649769e967c2906afe4bf95717f9fdac948176be7e4678276c34aa077e7689e8ac8457f9c6dbf4e874bae5e3a19556d676b82f76c34ac88496b312876a6176c1d3d651b6041791f81976b1aa830d2808661a612f808198b11a180ac7df6e6b76735fdb3217fcc53fe17176be9a9bb2f605d1a94511809a4825b0376c3436da6c6c06780cb297ef40f4f3896afe4bef2ef809ae7d689280ac8aff9d87fd91e15851566704e75617fd60f63ecc6b332845ab1556899f15707ee22d10d61768b5b580c980a97ef9d547fd91e1a2187066870c96876c34b5b40e8087d0ce8e1805fb496b3154ad0d22381809ae4c5eb180ab143ad9171836201cc980614bba4be7fd91bdee997fd91dd9de576c30a87acc80ac08f988e5571cea8a016afe4c3f561767825710c980ab144a72c80ab16ea14561383e55cc180ac892764e4ac3ab7bb217fd8fa0373149ca0e18561740da2d05617329307f44e751c6b4f56c80ac8ece14580ab144508176c3492e69276c32bc6311
def rowPermutationsBlock34 : Nat := 0x6b3327db521604179ac4d275194e75f8176c1d372aec7350740d4814aa1e5b42ef7df8fa3f82f3ff3bd207316064b1cf32176bcc7929ab76c34bbab406c05209651b7fb5de930d276c34bcf4e876c32c7b7e376b18d585216064d64b8c976c34aa066b76b1acaa21875195b79d5474d4760a6a876b1a7776d27eef8868a6c76c30a794c9809aea776e87fb59fed16176aebcdeae171820ebcb3176aebca69b16be2ec30b8e751c6b0e5e176c347c6bb976b1ac9268280ac8e979e87fd7a6aaf3c80a64b9da7235f73e59e3176b0badfe497ede0637434732d982af316afe3b66f896b3308fc4d27dfbe9e34315da11b16f3176c25caafbe7ee27001dc876c34bbb17080a62c4b76176c34bbb82f809aeaaec3c7fd5d954ab07fd8feae4607fb5e0bb52c60187c0f56c6b2e600cd2f751c28e776476bce44a28f80ab163a9b15f32cfcf9bc5571c98364e76c1953f80274375c4abe5604198eb8c980879ad12996c0679287b67fd91e85abc76b18d94a6176b1ad1e872751bc0829816b319f979be7676719260e80ac8e7f27680ab13a362c76c2a395f31751c6adb5218087d9778456b2ff990729751c6b3b8be6c06988f56c7ef40f954817ef3ce57ac1
def rowPermutationsBlock35 : Nat := 0x80616b211616c04e20412f7fd91be90817a6fb19f2e15f6e288662f7fd874312037d107e174318087c8b2f8980a9601057180a97f4040e76c34931dbe76c30a886925f684691dbe5571cf178c96c051d5a1ac613556d7561549e203bab1751c04da86176c2e5c91727678039584e76c3491f4be7fd91e4e5e16b32bf75f61751af36b44e76c1d3ea8727413ff7494e769beae3e697fd8ff3c56c76b1aa7dac180ac809ceb276c1d3ea1456c051e0a72c751c67bb96166b51011cc9751c689ee9954affd22aec7fd8dd47acc7518f902cd276b1692d0be6c051dfa7e5549e5c4dd2f5592eac36616041903dea16126a7eab2174e789c011c7fa2c521d527677e438881740da298a61751c4bfc5617fcf821d3e172305cf8b85751c4bc4a6c75195c2e0306f8e03f332176c34b9662f76c34a95ec16b3303c3d618087d97c2907664ef6626176be838d472769360fa34176b1ad1aa1974e78c9dac17268b78044e751c6b179d26b3308fb1be76c1ce61f1e76c34655d686c03624c9616b32c249d4e76c1ce4364e5566f770ea176bfd6d2c456b33284f56c74e101bbe6176c345aa212751c4be87b67fd91e7abe576c34bbb28e76b18d94a6c75195c2a481
def rowPermutationsBlock36 : Nat := 0x809af00a48c80aad844e347c1b842db6176b1ace662f80a97fb312f80ac8ec96e47675c650ea180ac8c1ed70769e57ada61751c6b1662f769e856fed2751c6b3b8c974e78f3f4e875193c9b474342e9b6983168792c4ea617180505df31805cc232c4e732d59854d2751c6afd9b608e7545d8096b3308ac389751c2a086a86138435762176c34bce1be60418afff7255355518cc96b31ad05ed980ac8e1e9b180ac8ddc728603bb96f56c7fd91e56d722a2d3d49ee17c2e988b2b176aebabb16180ab16e6a9280ab143ae997d15236d0e974e76fb49e876c02e4aa7c763cbe5a3717fd7a65a71e743756b7761769e0def33176c32c7c4d27fd79e219a17fd8da9d0c9751c6747e3e7699f02584576c327436347f9fdacdecc7ede094356173442ceaa32808659095d176c33d51e686b32e470c4e56687ccb561751be5b5ee17d1543439b16007b36b73180ac6f2c37e7350c46c8e576b9af825c076c1d3ead8f76c1d2bac0980ac0935ee17fd90d83e2f807483c46f056687b9bb2980ac4d7942f6c06975662580ac676fe6c5f6e2846ae176c1d3e1ab180a626a333180ac836ca314b83fcb086176be7e5533174141eeb8c974141eeabcf76c34bbb0ec
def rowPermutationsBlock37 : Nat := 0x76aebd489b280ac08e56ce7a5c7907c0e74e78f3f45980ac6a430726b32c249831726878da44e769e968af317d26c33d8c97c2e989032c76c346276d276c1d3b394e6c06985743176b0be64f1e7676ad8d0be8086cddea49769e963a72980aad84556c751c6b4081b769d1ea7561809aeee64837fafdc501f274e78f35ab17fd8fef94318087d85c6ef7fd2b6624ab76bfd6e69616b3308f7a9280732b88a6c76bfd97784f6afe2c318d180a97fb36db80ac4add0456b2654c3ed9751af2f67147fd91e5743c7ebc43c74d267612dad4de80ac6f77a0e7fcfa7216e58081941968e76aebd438c96c069575c2876c30a86d5980866131b4e6126a4e2e72732d97b29ce76c32b4d77e7fd8fe0cb29809acfda372768b415156176c2d9f6aa16b3308fc44e7e0c105a80e555eb8889446bdcfe4d71076c34b8e4ce76c307e72b1809af00b7b674141eeb2997c3e6167d6176c3465f26c6b31b06b44e6a63b9b61f276b19c46f8976b0c0bfd6e76b1ad0b82f7309283704076c343459a1751af32a5e176c1953bab180ac8e42819751600f64346b32c23b874809ad0cb7e36064951d16180a95f326ef76c346262ab7fb59f7db6174e77e337706b32f587b89
def rowPermutationsBlock38 : Nat := 0x76bce44aa6176ad262056176b1ad1f4d27ef11f2638176c1d13b4c940c71c4c13675193c5480e74e1aa3f26c76ace742a6180ac08c1ea16c03843bcd2751c6ad6ae16c03262f0be5663b71229960419662b317fb176d34be751ae292f89751c676f2ca76c32b4cb297fd7a6aaf316138274bf3c4ac2144944e80a17a555f27ee26b4776176c29e574317ef3ce5d1617d252be2a617fd91e8e1be76c34590f694b826df556c80ac6a4373176c3465ddab4ac3ab48a61809117c60a17e0c0fb87898072ed068c976c32c6882f76c25f007797ee26fc07898097faa182880ac8e7d88d7fd2b70962f7678085e38f6f8af4d832180ac8da50ab716046a4d6180ac4adc34075179dc1c2f6040a730d092b1730e16d97eeded60bb9613842dd1e480ac8e148d1769d1e6e5ab8097fd0f62176b14719e6180aad8318c980ac6f6810280a97fafaa87e0d889394e751c0549e6180ac03c108e74e78f2b8be7611aa00cd25f7fc4c45447512d469ca18087ce5f8d17fd8dd38d0280ac6f72abc613840f71315571ce3871276c03cb44d276c1735616149ce75b08be6afe4c2b8c976bce44a9e87de8d38756c7ee1eb55ee17fb0cfd704e3ef32744ce14ac3ab80561
def rowPermutationsBlock39 : Nat := 0x764e7f8512c76c2e55a86176c03cafb21766311b397276b169372b16b31af3c77e76c33ab4d6e7fd91915dec6b2ff96d40e80ac8b740c15668775b1d280a8f9ec231751c68b1dbe751c4bc4a6176c34a90ef67fd91bf30e8809aed796bc76c1512f26176c3487e1a176c30248e4e76a9b2e718e5f6e17e6e766b33259f4456064d60f37e80749e6bce8809aeaae57274141eff5616afe4c3aa0e809ad0c2ab160fefa99cc1751af0ceb317329306b1917fd91e7b1916064b6058ee76c32c6828e76c34b844888086616fa6c809aec9904f804c7328a6180732b0f9b16b31adca721809acb7f3cf74e1ae7f99d805f8d5b0ec7ee270ef56c80a9773823c559394a612f80a91c7d6c18086c82a89034fd29159e376b14445f6180ac8394b806c0520aaf3c8060bdbd8216b3328165ab769e57e4f314ac523596745653e8ab76180ac88700df809aeeeaf5d80ac6f4443c76c34b8d1157fb57d8da727fa2ca275216064d3c304e342a36227616b3308e88c980ab9d00bf67ee265b3ebd80ac8e7e71e76aeb7dddec6b298bb9cbc76c2c0c11a17fd2db5e761751c2770d6176c03cb31be80a6462de314ac5234f526807326740c976ad260c8be80248aa3dbc
def rowPermutationsBlock40 : Nat := 0x80ac8dc90267fb5e11b8456afe4c39d4080a7a49e731765172c812c80a97e8a1be7676ada0d618087d94a5e176b16bdcb3176b1abf077e613545c29c56b33283b7b6768b4119a616c069889ecc76b1acab49276c03caa48180ac8950111751b7c95b7e76be7e41cc97d26c222705769e96778be76b19b913697df8fa033897fd7a673a6c80aa71fee524a9d00563117fd8da09b4e7ef3c3371a17ee270348d176c1d37740e7dfbe9cb3897fd8bb0db0580ac8ac217976bce98315980ac4d8872c76b1aa7dacc80ac6687cce5666f9c53818072eca6521735096e55615da117c61a176c32b4cb1e74d46d346e57fb5e0a205d751c6b0e5ec6b312daf2615571ce3dd2376b1a7af26176c32c680ec809aed13b6c74e0c1e395280a8f9ec86176c2807a5e9740e3f37a616064d6590307eef88964816c05ac71f0576c2e5c09ec80ac8ec9c908083332fab180ac8e96ce380a62c81e2f76c3491ecec8081942d9617fd8ff288457ee18234d71751c4bfc56c74375b71db276b1aa135317d11b254d614ac3a647d61606494ac7be6c0678af81976b1acde5ec76c1d0ccc3c6c027b66f1e6064b707a0e80a4aebaf2180a8fa5be616be35a0077e76c34bce1c9
def rowPermutationsBlock41 : Nat := 0x7cfd67a710276c2b24b97549dd158c7247fd7a40eb3c6064d3c31616b32c4ae76180732bab5267fd4344a3e580ab134868576c1ce436e874e72b9e76c35bd97dc2616b33280e4ce7ef40f9f4d27ebc434eae17fb5e12aa0e7fb5d8916ce740da29843c80ac8ec59b47fd898fa9217fd7a628a01604110c9a52809adf46f7e8072ebeab2976c16e09699769e967652676c01c3278976c3457217c7fd7a6aae3476c307ec20e7fd8715e0817e0d862ddbe7fd5f0214d2769d1ea2a0e5f6e08f852176c30a794be768b413d8c9751c4be74a26b3303b00c97fd1416dc19556d677ef317fb5e12e12f7fa28bbda6176c34075881751af23b3417fd91e3f3056c036a0d17080ac83ad38c76c34b5b52c8027bdda9815f6e096299380ac895de2f809aed8298f7699d0e656176b1acab5217698512c52f80a97fa017041af5c0a10976b18db88c9751c6b4ef3c809acada24e4aa1e6037e380ac25bde317ede092f82f7ee251888456063ea05a4976b1ad0abcf7fd91e1a69076b18d9494e80a9605bec1550eeb8b6d26b3322a7761751c6a2077e76b1ad0b19180ac4adc9027fd8ff2d29080ab144f16c80a960614d26be35b1b28e7fa2b9bd75d80a7e1933a5
def rowPermutationsBlock42 : Nat := 0x80a7b5dd7d1809800438be6bc08a42f7e6c04e20556c7fd91e8f4597ee2707b5218085b6e494e7664e9bde317ede09434d280a7e5dc721768b60a3f3180aad7f537e7fb5e12ab2c76bea2e0b31751ab44cae176c03c3bae17676b03d1617fd91a87dc5555bc8bb2997fd60f6028e76c3185760974e1af9b8be7fd4345ed6c80a96029a6c809a677d55976b7d73d0826b3308fbf317ee26e531616b31a81dee180879ae544e6b33284f4d276be6d40e4976c34bce88880a5e2fcc614b920fa0961809aa4f4eae809aaec94c976b681017b97ee270eab2c7fd767fbab1768b609a481751c6b4f44e6064d3be72176c32c2c3898092f683b7e5f7fc76f4e876bd08d5c31769e857fe2f6b3325b1d2f4b86f4f45616b332289172809af01e12f7fb0cfd6b3180ab1347253751c62928ec73ed93ddf3c80a95fdea0180ac452a97276b149b626176c34bbeecc7fd8b81942f6b3317308cf80ac8946b897689e8b69935f6e261e72c6138469e12f751af0cf16149a8476d66b768961035615f6e095882f6b2dd4eac696b314fd61617ee270b794e8087d3e31317fd71eb694e751c4ac36258087d9778c97e0c10e74e87c2e76a533c76b1ac69f7180ac89263be
def rowPermutationsBlock43 : Nat := 0x6c06983d9b676c0377720e76bb6e8ee216afe4c3f44e51e60492a61807174e638976c1cb4d5427fb5c1a49e875194dcaa7c7699d0e57e37413ddbbcab76c3491e7e57fb5e11abcf6afe4b0f45f6afde639e6c7fd60f7456c600835f05617fd60a3b731769d1db835b76b18c9cb2976c34a9fb296b3300efe6c751b7f31eef7fd60f0040e6b31aaf1dec80ac2b65c3c7fd79b899b17fb5bca3d6c6064d62794e80a97fafa0e808661a6872613844031616b327b00e617fd91e8ab2c76c1d3e1abc5476b9df56160419886a52808660f63816b332845481809668e76be80ac4d78d916c06574d161751c6b49ecc76c1d33a3817689e88894e6be33ba4a6180ab16d728e80ac6ec6e747fb5e0ddf6d769d1e9328e49dcc69f2996afe40c7a8580a62c79cce7514690172176aebd5744e80aa4f9f88176c1c2d69c57fd8bb261e87ee20ae9d59751c6a948d176c2c399ae180ab12e3daf4ac3ab7aec180ac676f0e37f9fd8370e87fa2ca4a57176b1a7aec3180a97f40521612663fd0c976c1948e5b46bd005f54d2809acfda1db2b144155af07fb0ef2572c6c0695df42f80ac4d7e5c8808661a74e87fd7a102a7280a4ac10c6148e4f43eae17fd91646921
def rowPermutationsBlock44 : Nat := 0x6041574db617fd8ebc7b896be333cfde8751c6b409b27f930b0e44076c32b480e97fd2b43643473293006ae176b16bc93ab76bf2e2f10976b188800c976c01d1b4747dfbea1b4e86c063289831768b415144e76b16bdcb3c7c40374032c76c1c882d616c00528a86176c34057a8576c1d3b3a6c603a223856176c324669e176c1d2bc7897fd91e1b52c715b573bd6176b16bdd04e6b319f56a49604157bd0e876c302114617350d58b561768b4150f3109ba5d21b8976c01d5cb2c6064d3b454476c3092b2be751c6843a4e76c03cb444e6b31b03343176c33aab762731791cf56c7fd2b70a9e87ef38a05ee180a626a24ab76c03c9fbe57d1253f4a6c6c06988081b751be56f6907350d58af313fd1f79097076ad20241f276c32192ae15f6dc51e761769d1e9dab176b0be64f2980ac8e9743c76aebd1fa6c5f6e0934431751c4be7b61751c5a34d6e809ae1a1e686bcd54d2f3172420bdd676751c46c36345f7b5fc356176b16940c4e6041552073176c33af631e351ee9599316b33284914e751c4b88521604179ac44e751c07e626176c03ca07b676c34adc7287268b78056c6b33280e5e17fb5c1dc4d2709cdb09831751c461c63176c01d1137e
def rowPermutationsBlock45 : Nat := 0x80aad78e5b4751af0cf0e87689aa19d8f76c34bc404f769d1e9251b75195c33e136c06988e888769d1c0b0e8767513cd9617c2e76a59617ee2519104f4b8691c261376c036d463176b160bf790734f5b0b16176c1d14a72140c579035316c0368f278976b1ace66be74bad63ed6161383e3d5e974340e6643c76ad25e8a6180ac8ece80476b146a9b7273292af6b8980ab144eb3c751c4bc494e76b18c9d676734f5da74e87fb5bca29be751c07e614e74e78c9e72176c2c5c1e127fb5d8cdc0e605e54e33e53523ce1a3e855714c3776c751c4ad0d8c76bbf1d062f5f7fc76ef3c7fb5bbea24e76c1ce79dab768b609904f7fb17982f3176aebaa74c96b2ff9cd170751c6adb52c74cce287250564d862796176c03c9fb407fd5efad52176c307dc3e57fd91914b5c559509dff8276c03c039b14ac3ab8044e6b319f569c56c03893ca616b31b0572997fd9191f26c3ef98319d6174e789cf26176c1d14eb31769e965394e76c34bcab2c74e76aaf3215571ceb29ce769e910c1117fd4758d4be76be72dde856be35b2aa197fd91e8f4e87fd74615b31751c4bf7b217fd8b889dd276c3465f2617fafe24c44e6b3010369616c06988e1457edc140d710
def rowPermutationsBlock46 : Nat := 0x7fd8dc981a12a3221f16d9769d1e931707fd90d4787676c34bce6db76c1c31217174d005a5eb17183674d98f7ede08507287fb179826db7674f1d7fac55221f4452f76c34bc590f76b0bd36e1f7fd60f6faa86b332817431768b60a444e6b31adbb4be6064d65f4e86061e3fb16c763d05c1a31601b6bc38455d8c8c9e1be76c034a7e6176c2c5e56d9685fb2aef7e76c31888dfe7fb5e12e1be60418ddd9b176b1acde4ce769e9685ec176c29e6658180865f0b161559392067217fcfa73ed0f751c21aa9725f6e042f32176b16bdbcab809aea96b89604198f59937ef40cfe72c76c343128ec74cf745ff3c604198c662f7233da4166b555bc58762176b1ad0ab4074141ef09b27fd91e8aa92751af35c3987fd7a6ab4e87df8fa521c976c34655d52604179ab87274375c4b8c976b1aa6ed9176c32bc6e7476b1accdf6d76c30a88721605b3a01de15571cf2b4d276ad261f1be725bd93f0f5751c0549d596af86a090817ef3ce5d0d26041964f4c980ab16e1abc768b60a45616061de16e2176c1d3e5ec176c34655de176c33abaa3e76c028c6ff676ab88ab49176ae3cffb6c6c06988f44e7fb5e12f4d2751c6a1fb1e76c3493316c7fd91a86bb9
def rowPermutationsBlock47 : Nat := 0x769e963a59d7fd91e8ef3c6064d353b6176b1a99904f4a9d7d2da706b33284e0ab7ef40f9f56c751c6b4467476a38a0227076c349296b176b1ad0a51b80ac8e8d1154b83a67d3115571cc8f1616b2ff9dca0e7ede094356c5594cde556153c973761a16b332816d727ee270b7a617edd8bf744e76c2572ce09809aef9205d7fac503d76155719085561769d1ea6f31556d677e1be7df8fa4eb217675fac3ca17689e8ac28e76c340ad38176b18c9c99d76b1ac9281976c32c6d29076b1aca69ce76bb4f3bd0e7fd5f00d8c97d152469a617fd8f45674074375c59ecc60646fea86176c34bc903074e789cddab751c65df26134fda3fca2f6b33279e38176c34b7f2ef7fd8b8809ec76b1889373176c34a9f99d74e78c33b6c6041964f42f751c4bfbf3c6126a552b3155950c53a617fd8baee76c751956fbcd280ac42706216afd7cc40fa7fd8ff27be57fce0a155f26b33283b29973edf1d6f31751c6b17a6c4b95848956c7689e79170576c327300c9601b6bc38c97ee270eef3c60ebccfc56160414f64da17de8d313521751c2770c4e76c3188d8498097fadddec751be0411a16b3325076217fd7a69784576c30a8d16c76aeb7e726c76c14bf6431
def rowPermutationsBlock48 : Nat := 0x6afe43f1ee176c34a96625769053a2f497617c882b1e74e76fd88456be358896bc74e78f3aa0e751c5a3a9c580a9588c96176c2fc792856b33284e1c97fb5de8908c76bcc4f794e4b971687d61751c6b3b84580ab13ccc3c751c2766c81751c4b82851769d1d7878976c2ff6f7b1751af36a12f76b1abf066b09abac9810976b1a365ddd
def rowPermutationsBlock (n : Nat) : Nat :=
 (if n < 24 then (if n < 12 then (if n < 6 then (if n < 3 then (if n < 1 then rowPermutationsBlock0 else (if n < 2 then rowPermutationsBlock1 else rowPermutationsBlock2)) else (if n < 4 then rowPermutationsBlock3 else (if n < 5 then rowPermutationsBlock4 else rowPermutationsBlock5))) else (if n < 9 then (if n < 7 then rowPermutationsBlock6 else (if n < 8 then rowPermutationsBlock7 else rowPermutationsBlock8)) else (if n < 10 then rowPermutationsBlock9 else (if n < 11 then rowPermutationsBlock10 else rowPermutationsBlock11)))) else (if n < 18 then (if n < 15 then (if n < 13 then rowPermutationsBlock12 else (if n < 14 then rowPermutationsBlock13 else rowPermutationsBlock14)) else (if n < 16 then rowPermutationsBlock15 else (if n < 17 then rowPermutationsBlock16 else rowPermutationsBlock17))) else (if n < 21 then (if n < 19 then rowPermutationsBlock18 else (if n < 20 then rowPermutationsBlock19 else rowPermutationsBlock20)) else (if n < 22 then rowPermutationsBlock21 else (if n < 23 then rowPermutationsBlock22 else rowPermutationsBlock23))))) else (if n < 36 then (if n < 30 then (if n < 27 then (if n < 25 then rowPermutationsBlock24 else (if n < 26 then rowPermutationsBlock25 else rowPermutationsBlock26)) else (if n < 28 then rowPermutationsBlock27 else (if n < 29 then rowPermutationsBlock28 else rowPermutationsBlock29))) else (if n < 33 then (if n < 31 then rowPermutationsBlock30 else (if n < 32 then rowPermutationsBlock31 else rowPermutationsBlock32)) else (if n < 34 then rowPermutationsBlock33 else (if n < 35 then rowPermutationsBlock34 else rowPermutationsBlock35)))) else (if n < 42 then (if n < 39 then (if n < 37 then rowPermutationsBlock36 else (if n < 38 then rowPermutationsBlock37 else rowPermutationsBlock38)) else (if n < 40 then rowPermutationsBlock39 else (if n < 41 then rowPermutationsBlock40 else rowPermutationsBlock41))) else (if n < 45 then (if n < 43 then rowPermutationsBlock42 else (if n < 44 then rowPermutationsBlock43 else rowPermutationsBlock44)) else (if n < 47 then (if n < 46 then rowPermutationsBlock45 else rowPermutationsBlock46) else (if n < 48 then rowPermutationsBlock47 else rowPermutationsBlock48))))))
def rowPermutations (i : Nat) : Nat :=
 (rowPermutationsBlock (i/81) >>> (44*(i%81))) % 17592186044416
def certificate (code : Nat) : Nat := records (canonicalIndex (canonicalCode code))
def lowerCode (code : Nat) : Nat := certificate code % 40564819207303340847894502572032
def sortedRowsCode (code : Nat) : Nat := rowSubsets ((certificate code >>> 105)%256)
def permutationCode (code : Nat) : Nat := rowPermutations ((certificate code >>> 113)%4096)
def rowNat (code i : Nat) : Nat :=
 sortedRowsCode code / 22^(permutationCode code / 12^i % 12) % 22
def rowIndex (code : Nat) (i : Fin 12) : Fin 22 :=
 ⟨rowNat code i.val, Nat.mod_lt _ (by decide +kernel)⟩
def rawL (code i k : Nat) : Nat :=
 if k = i then 1 else if k < i then digit3 (lowerCode code) (i*(i-1)/2+k) else 0
def rawM (code i j : Nat) : Nat :=
 sumN 9 (fun r => digit3 code r * digit3 betaCodes[rowNat code i]! (12*r+j)) % 3
end D6.NSRaw

namespace D6.NSRaw
def betaPacked (r : Nat) : Nat :=
 (if r < 4 then (if r < 2 then (if r < 1 then 0x4004008010040080100200200800800002000000010040040100100200001002004000010020020000080200400401000004004010000040080080000200401000004008008010040000000100200001001002000010010040040080100400801000000008008000040040000000200800000004004010000040000080200200400002002000010020000000000000000401000004008008010020040100200200800000004000008020040040100100000400800000000010020040080080000400401002000004008020040080100100400800001000008000010040000100100000801000000004000010040080080100200000800000000000000020000100000400400002000000008000040040100100000801002004008000010020080080200400000800004000010010040000080100200401001002008008020000000100200400401001000004008010000000080200200400802000000000000000000000000000000000 else 0x10000040000080200200000802004004008000040000080100200000002000008008020000000100000200000801002000010020000000100200200400802002004008010040040100000000401001002004008000040080080000400400802002000008000040040080200200400801002000008010000040080000200000801002004000000040080080200000400000000008010010000040000200200400801002008010000020000100000000800801002004010010040000000000000800000000000000000020080100200000000000002004010000040080080000000001001004004000020020080080100200000802004004000020000040000100200400000002004008010020000080200000400802000000010010040080080200000000002002008008020000080100000400000001000000008000040080100000200000800000004010010020080080200000800800000000000000000080000100000000000) else (if r < 3 then 0x8000000020080000100200400002004008000000040000000200200000000000000000010040080000100400400002002000010000020000080100000800000004004008000000040100000200000002000000000000020000000200400800001004008000000040040000200000400000000004008000040000080200400000001004008008010020080100100400000000000008008010020080080000400800000000000010020040080080100200000001004000010010020000100200400800000002000000010000000000200400800002004000008000020040000000200800001004008000020040000100000200400002002004010000040000000000000000000004004010000000040100200200800001002008010020040000000200000800001004000008020020080000200000400002000008000000020000100000400000001002000010010000080080000400000002000000000000000000000000000000800 else 0x4000010000040100100400000002000004010010000080000100400400002000008008020000040100200200400801000000010010000040100200000801001000004008000000000080200200000800000008010010000040000200200801001004008000020000080080200000000801000008010000000040080000000001000000000010010000040080200200800801000008000010000000080100000800002000000000000000040100200000400002000000008020040080100100200800000000008008020000080000100000400002000008000010000000080200000400000000004008020000000000000400400000000008008010000000080100200400002000004010010000080100100400400002000008000010000080100000400000001000004010000000080080200000800001000000008000000000000200000800000000000010020000080100000400400000000000000000000000000000000000000)) else (if r < 6 then (if r < 5 then 0x2000000020000080100000400000802002000010000020040100000000001002004000010000000000000000000001002004000010000000000000000400000801000008000000040000100000200001000004000000000000040000000000800802000000010000000080000000200000001004000008000020040100000400000802000000000000000080080000000000002002000010000000080000000200000800002000010000000040000200000000801004000008000020040080000000000002002000010000040080080000400001000002000010000000080000000200001002004000000000000000080000400000002002000008000020040080000000001002002000010000020080080000000000000004000000000000000080000200001000004000000000040080080000000000801002000000000040080080000200000800004000000000020080100000400000002000000000000000000000000000000000 else 0x8010020000000000200000800001000008010000000000080000000400001000008010020000000000100400000000000008008010000000100100000000000000000008010000000100000000000001000004008010000000100000400000001000008000020000000100100400800001000008010010000000100000200000000000000008000000000100100200800001000008008010000000000200000000000000000010000000000100200400400002000000000000000000100100400000001000000010000000000000100400800002000000010010040000100000000800001000008008000000000080200200400002004008008010000000080200200800000000000008010000000100100000800002000000010010000000000200200800001000004010020000000100000200400000000008000020000000000100200001001000000010000000080000100400800002000000000000000000000000000000000) else (if r < 7 then 0x2008010020040000080000400400802000008008000000000100000200000800000000000010000000080000200000001002004008020040000080000200400802004000010020040000100000200000802000004008010020000000000000400002004000008010040000080000200000002004008010000020080080000000400800004000010010040000080000200000000004000000020040000000000000400801002000008020000000000000200400802002000008000000000100000200800801000000010000000000000000000400001004004008020040000080000000000802000008008000040000100000200000002004008010010020000080000200400002002008000020000000080000400400002002008010010000000080200000400001004004000020020000080000200001001000008010000020000100000000000002002008000000020000100000200001001000000000000000000000000000000000 else (if r < 8 then 0x801000000000000000000000000000001002000000000000000000000000000000801000000000000000000000000400000802000000000000000000000000000001000000000000000000000000000400001001000000000000000000000000400000000000000000000000000000000200000801000000000000000000000000400000000000000000000000000000000400000801000000000000000000000000000000001000000000000000000000000000000001002000000000000000000000200000802000004000000000000000000000000002000000008000000000000000000000801000000000010000000000000200000001000000000000020000000000000000000000000000000000040000000000000001000000000000000000080000000000801000000000000000000000100200001002000000000000000000000000000401001000000000000000000000000000000000 else 0x2000000000000000000000000000000000004000000000000000000000000000000000008000000000000000000000000000000000010000000000000000000000000000000000020000000000000000000000000000000000040000000000000000000000000000000000080000000000000000000000000000000000100000000000000000000000000000000000200000000000000000000000000000000000400000000000000000000000000000000000800000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))

def packedM (code : Nat) : Nat := sumN 9 (fun r => digit3 code r * betaPacked r)
def packedL (code i : Nat) : Nat := sumN 12 (fun k =>
 if rawL code i k == 0 then 0 else
 rawL code i k * (1 <<< (132*(21-rowNat code k))))
def packedU (code i : Nat) : Nat := (packedM code * packedL code i) >>> (132*21)
def rowDigit (p j : Nat) : Nat := (p >>> (11*j)) % 2048 % 3
def rawU (code i j : Nat) : Nat := rowDigit (packedU code i) j

def forceNat (n : Nat) (f : Nat → Bool) : Bool :=
 match n with
 | 0 => f 0
 | m+1 => f (m+1)
mutual
theorem forceNat_eq (n : Nat) (f : Nat → Bool) : forceNat n f = f n := by
 cases n <;> rfl
private theorem nsSync165 : True := True.intro
end

def rowCheck (i p : Nat) : Bool := forceNat p (fun r =>
 !(rowDigit r i == 0) && allN i (fun j => rowDigit r j == 0))
def checkCode (code : Nat) : Bool := if code = 0 then true else
 allN 12 (fun i => rowCheck i (packedU code i))

mutual
theorem rowCheck_spec (i p : Nat) (h : rowCheck i p = true) :
 rowDigit p i ≠ 0 ∧ ∀ j < i, rowDigit p j = 0 := by
 rw [rowCheck, forceNat_eq] at h
 have hh := Bool.and_eq_true_iff.mp h
 constructor
 · intro he
   have ht := hh.1
   rw [he] at ht
   contradiction
 · intro j hj
   exact beq_iff_eq.mp ((allN_spec i _).mp hh.2 j hj)
private theorem nsSync166 : True := True.intro
end

end D6.NSRaw

namespace D6.NSRaw
open scoped BigOperators Matrix

mutual
theorem decode_apply (code : Fin 19683) (i : Fin 9) :
 decode code i = (digit3 code.val i.val : F) := by
 apply ZMod.val_injective 3
 change ZMod.val (decode code i) = ZMod.val ((digit3 code.val i.val : ZMod 3))
 rw [ZMod.val_natCast]
 change ((finFunctionFinEquiv (m := 3) (n := 9)).symm code i).val =
   digit3 code.val i.val % 3
 rw [finFunctionFinEquiv_symm_apply_val]
 simp only [digit3, Nat.mod_mod]
private theorem nsSync167 : True := True.intro
end

mutual
theorem decode_zero : decode 0 = 0 := by
 ext i
 rw [decode_apply]
 simp [digit3]
private theorem nsSync168 : True := True.intro
end

def contraction (u : Fin 9 → F) (code : Nat) : Matrix (Fin 12) (Fin 12) F :=
 fun i j => ∑ r : Fin 9, u r * β r j (rowIndex code i)
def leftMatrix (code : Nat) : Matrix (Fin 12) (Fin 12) F :=
 fun i k => (rawL code i.val k.val : F)

mutual
theorem rawM_cast (code : Fin 19683) (i j : Fin 12) :
 (rawM code.val i.val j.val : F) = contraction (decode code) code.val i j := by
 change (((sumN 9 (fun r => digit3 code.val r *
   digit3 betaCodes[rowNat code.val i.val]! (12*r+j.val))) % 3 : Nat) : F) =
   ∑ r : Fin 9, decode code r *
     (digit3 betaCodes[rowNat code.val i.val]! (12*r.val+j.val) : F)
 rw [ZMod.natCast_mod, sumN_eq, Nat.cast_sum]
 apply Finset.sum_congr rfl
 intro r _
 rw [decode_apply, Nat.cast_mul]
private theorem nsSync169 : True := True.intro
end

end D6.NSRaw

namespace D6.NSRaw
open scoped BigOperators Matrix
open D6.NSPack

def betaPackedVec (r : Fin 9) (t : Fin 264) : Nat :=
 digit3 betaCodes[t.val/12]! (12*r.val+t.val%12)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
mutual
 theorem betaPacked_eq : ∀ r : Fin 9,
 betaPacked r.val = pack 2048 (betaPackedVec r) := by decide +kernel
private theorem nsSync170 : True := True.intro
end

def fullCoeffs (code : Nat) (t : Fin 264) : Nat :=
 ∑ r : Fin 9, digit3 code r.val * betaPackedVec r t

mutual
theorem digit3_le_two (n k : Nat) : digit3 n k ≤ 2 := by
 have h := Nat.mod_lt (n/3^k) (by decide +kernel : 0 < 3)
 unfold digit3
 omega
private theorem nsSync171 : True := True.intro
end

mutual
theorem fullCoeffs_le (code : Nat) (t : Fin 264) : fullCoeffs code t ≤ 36 := by
 calc
  fullCoeffs code t ≤ ∑ _r : Fin 9, 4 := by
   apply Finset.sum_le_sum
   intro r _
   exact Nat.mul_le_mul (digit3_le_two _ _) (digit3_le_two _ _)
  _ = 36 := by decide +kernel
private theorem nsSync172 : True := True.intro
end

mutual
theorem packedM_eq (code : Nat) : packedM code = pack 2048 (fullCoeffs code) := by
 rw [packedM, sumN_eq]
 simp_rw [betaPacked_eq]
 calc
  (∑ r : Fin 9, digit3 code r.val * pack 2048 (betaPackedVec r)) =
   ∑ r : Fin 9, pack 2048 (fun t => digit3 code r.val * betaPackedVec r t) := by
    simp_rw [pack_mul]
  _ = pack 2048 (fullCoeffs code) := (pack_sum 2048 9 264 _).symm
private theorem nsSync173 : True := True.intro
end

def shiftSize (code : Nat) (k : Fin 12) : Nat := 12*(21-rowNat code k.val)

mutual
theorem shiftSize_bound (code : Nat) (k : Fin 12) : shiftSize code k + 264 ≤ 528 := by
 unfold shiftSize
 omega
private theorem nsSync174 : True := True.intro
end

mutual
theorem rawL_le_two (code i k : Nat) : rawL code i k ≤ 2 := by
 unfold rawL
 split_ifs
 · decide +kernel
 · exact digit3_le_two _ _
 · decide +kernel
private theorem nsSync175 : True := True.intro
end

mutual
theorem shiftPower (code : Nat) (k : Fin 12) :
 (1 <<< (132*(21-rowNat code k.val))) = 2048^(shiftSize code k) := by
 rw [Nat.shiftLeft_eq, one_mul]
 unfold shiftSize
 change 2^(132*(21-rowNat code k.val)) =
   (2^11)^(12*(21-rowNat code k.val))
 rw [← pow_mul]
 congr 1
 omega
private theorem nsSync176 : True := True.intro
end

mutual
theorem packedL_eq (code i : Nat) : packedL code i =
 ∑ k : Fin 12, rawL code i k.val * 2048^(shiftSize code k) := by
 rw [packedL, sumN_eq]
 apply Finset.sum_congr rfl
 intro k _
 by_cases hk : rawL code i k.val = 0
 · simp [hk]
 · simp only [hk, beq_iff_eq, if_false]
   rw [shiftPower]
private theorem nsSync177 : True := True.intro
end

def shiftedCoeffs (code i : Nat) (t : Fin 528) : Nat :=
 ∑ k : Fin 12, rawL code i k.val *
   shift 264 528 (shiftSize code k) (fullCoeffs code) t

mutual
theorem shiftedCoeffs_le (code i : Nat) (t : Fin 528) : shiftedCoeffs code i t ≤ 864 := by
 calc
  shiftedCoeffs code i t ≤ ∑ _k : Fin 12, 72 := by
   apply Finset.sum_le_sum
   intro k _
   have hs : shift 264 528 (shiftSize code k) (fullCoeffs code) t ≤ 36 := by
    unfold shift
    split_ifs
    · exact fullCoeffs_le _ _
    · decide +kernel
   exact Nat.mul_le_mul (rawL_le_two code i k.val) hs
  _ = 864 := by decide +kernel
private theorem nsSync178 : True := True.intro
end

mutual
theorem packedProduct_eq (code i : Nat) :
 packedM code * packedL code i = pack 2048 (shiftedCoeffs code i) := by
 rw [packedL_eq, Finset.mul_sum]
 calc
  (∑ k : Fin 12, packedM code * (rawL code i k.val * 2048^(shiftSize code k))) =
   ∑ k : Fin 12, rawL code i k.val *
     pack 2048 (shift 264 528 (shiftSize code k) (fullCoeffs code)) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [pack_shift 2048 264 528 (shiftSize code k) (shiftSize_bound code k), ← packedM_eq]
    ac_rfl
  _ = ∑ k : Fin 12, pack 2048 (fun t => rawL code i k.val *
     shift 264 528 (shiftSize code k) (fullCoeffs code) t) := by
    simp_rw [pack_mul]
  _ = pack 2048 (shiftedCoeffs code i) := (pack_sum 2048 12 528 _).symm
private theorem nsSync179 : True := True.intro
end

def outputIndex (j : Fin 12) : Fin 528 := ⟨252+j.val, by omega⟩

mutual
theorem rawU_nat (code i : Nat) (j : Fin 12) :
 rawU code i j.val = shiftedCoeffs code i (outputIndex j) % 3 := by
 unfold rawU rowDigit packedU
 rw [← Nat.shiftRight_add, Nat.shiftRight_eq_div_pow]
 have he : 2^(132*21+11*j.val) = 2048^(outputIndex j).val := by
  change 2^(132*21+11*j.val) = (2^11)^(252+j.val)
  rw [← pow_mul]
  congr 1
  omega
 have hb : ∀ t : Fin 528, shiftedCoeffs code i t < 2048 := by
  intro t
  have h := shiftedCoeffs_le code i t
  omega
 rw [he, packedProduct_eq, pack_digit 2048 528 (by decide +kernel)
   (shiftedCoeffs code i) hb (outputIndex j)]
private theorem nsSync180 : True := True.intro
end

mutual
theorem shift_output (code : Nat) (k j : Fin 12) :
 shift 264 528 (shiftSize code k) (fullCoeffs code) (outputIndex j) =
 fullCoeffs code ⟨12*rowNat code k.val+j.val, by
   have h := (rowIndex code k).isLt
   change rowNat code k.val < 22 at h
   omega⟩ := by
 have hr := (rowIndex code k).isLt
 change rowNat code k.val < 22 at hr
 have hh : shiftSize code k ≤ (outputIndex j).val ∧
   (outputIndex j).val-shiftSize code k < 264 := by
  dsimp [shiftSize,outputIndex]
  constructor <;> omega
 rw [shift, dif_pos hh]
 congr 1
 apply Fin.ext
 dsimp [outputIndex,shiftSize]
 omega
private theorem nsSync181 : True := True.intro
end

mutual
theorem fullCoeffs_cast (code : Fin 19683) (k j : Fin 12) :
 (fullCoeffs code.val ⟨12*rowNat code.val k.val+j.val, by
   have h := (rowIndex code.val k).isLt
   change rowNat code.val k.val < 22 at h
   omega⟩ : F) = contraction (decode code) code.val k j := by
 have hd : (12*rowNat code.val k.val+j.val)/12 = rowNat code.val k.val := by omega
 have hm : (12*rowNat code.val k.val+j.val)%12 = j.val := by omega
 change ((∑ r : Fin 9, digit3 code.val r.val *
  digit3 betaCodes[(12*rowNat code.val k.val+j.val)/12]!
   (12*r.val+(12*rowNat code.val k.val+j.val)%12) : Nat) : F) = _
 rw [hd,hm]
 change ((∑ r : Fin 9, digit3 code.val r.val *
  digit3 betaCodes[rowNat code.val k.val]! (12*r.val+j.val) : Nat) : F) = _
 rw [Nat.cast_sum]
 apply Finset.sum_congr rfl
 intro r _
 rw [Nat.cast_mul, decode_apply]
 rfl
private theorem nsSync182 : True := True.intro
end

mutual
theorem rawU_cast (code : Fin 19683) (i j : Fin 12) :
 (rawU code.val i.val j.val : F) =
 (leftMatrix code.val * contraction (decode code) code.val) i j := by
 rw [rawU_nat, ZMod.natCast_mod]
 unfold shiftedCoeffs
 rw [Nat.cast_sum]
 change (∑ k : Fin 12, ((rawL code.val i.val k.val *
   shift 264 528 (shiftSize code.val k) (fullCoeffs code.val) (outputIndex j) : Nat) : F)) =
  ∑ k : Fin 12, (rawL code.val i.val k.val : F) * contraction (decode code) code.val k j
 apply Finset.sum_congr rfl
 intro k _
 rw [Nat.cast_mul, shift_output, fullCoeffs_cast]
private theorem nsSync183 : True := True.intro
end

end D6.NSRaw

namespace D6.NSRaw
open scoped BigOperators Matrix
mutual
theorem checked_zero_kernel (code : Fin 19683) (h : checkCode code.val = true)
 (hn : code.val ≠ 0) (v : Fin 12 → F)
 (hv : ∀ k : Fin 22, (∑ i : Fin 9, ∑ j : Fin 12,
   decode code i * v j * β i j k) = 0) : v = 0 := by
 have hc := h
 unfold checkCode at hc
 rw [if_neg hn] at hc
 have hh (i : Fin 12) : rawU code.val i.val i.val ≠ 0 ∧
   ∀ j < i.val, rawU code.val i.val j = 0 := by
  exact rowCheck_spec i.val (packedU code.val i.val)
    ((allN_spec 12 _).mp hc i.val i.isLt)
 have hz : contraction (decode code) code.val *ᵥ v = 0 := by
  ext i
  change (∑ j : Fin 12, (∑ r : Fin 9, decode code r * β r j (rowIndex code.val i))*v j) = 0
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simpa [mul_comm, mul_left_comm, mul_assoc] using hv (rowIndex code.val i)
 apply D6.NSLU.lu_zero_kernel (leftMatrix code.val) (contraction (decode code) code.val)
   (v := v) (hz := hz)
 · intro i j hji
   have he : rawU code.val i.val j.val = 0 := (hh i).2 j.val hji
   rw [← rawU_cast code i j, he, Nat.cast_zero]
 · intro i
   have he' : rawU code.val i.val i.val ≠ 0 := (hh i).1
   rw [← rawU_cast code i i]
   intro hz'
   have hzval := congrArg ZMod.val hz'
   have hb : rawU code.val i.val i.val < 3 := by
     unfold rawU rowDigit
     exact Nat.mod_lt _ (by decide +kernel)
   have hnval : rawU code.val i.val i.val = 0 := by
    simpa only [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hb] using hzval
   exact he' hnval
private theorem nsSync184 : True := True.intro
end

mutual
theorem nonsingular_of_checks (H : ∀ code : Fin 19683, checkCode code.val = true) :
 ∀ (u : Fin 9 → F) (v : Fin 12 → F),
   (∀ k : Fin 22, (∑ i : Fin 9, ∑ j : Fin 12, u i * v j * β i j k) = 0) → u = 0 ∨ v = 0 := by
 intro u v hv
 by_cases hu : u = 0
 · exact Or.inl hu
 right
 let code : Fin 19683 := finFunctionFinEquiv u
 have hd : decode code = u := finFunctionFinEquiv.symm_apply_apply u
 have hn : code.val ≠ 0 := by
  intro hz
  have he : code = 0 := Fin.ext hz
  apply hu
  rw [← hd, he, decode_zero]
 apply checked_zero_kernel code (H code) hn v
 simpa only [hd] using hv
private theorem nsSync185 : True := True.intro
end

end D6.NSRaw

namespace D6.NSRaw
mutual
theorem c0 : allN 81 (fun r => checkCode (81*0+r)) = true := by decide +kernel
private theorem nsSync186 : True := True.intro
end

mutual
theorem c1 : allN 81 (fun r => checkCode (81*1+r)) = true := by decide +kernel
private theorem nsSync187 : True := True.intro
end

mutual
theorem c2 : allN 81 (fun r => checkCode (81*2+r)) = true := by decide +kernel
private theorem nsSync188 : True := True.intro
end

mutual
theorem c3 : allN 81 (fun r => checkCode (81*3+r)) = true := by decide +kernel
private theorem nsSync189 : True := True.intro
end

mutual
theorem c4 : allN 81 (fun r => checkCode (81*4+r)) = true := by decide +kernel
private theorem nsSync190 : True := True.intro
end

mutual
theorem c5 : allN 81 (fun r => checkCode (81*5+r)) = true := by decide +kernel
private theorem nsSync191 : True := True.intro
end

mutual
theorem c6 : allN 81 (fun r => checkCode (81*6+r)) = true := by decide +kernel
private theorem nsSync192 : True := True.intro
end

mutual
theorem c7 : allN 81 (fun r => checkCode (81*7+r)) = true := by decide +kernel
private theorem nsSync193 : True := True.intro
end

mutual
theorem c8 : allN 81 (fun r => checkCode (81*8+r)) = true := by decide +kernel
private theorem nsSync194 : True := True.intro
end

mutual
theorem c9 : allN 81 (fun r => checkCode (81*9+r)) = true := by decide +kernel
private theorem nsSync195 : True := True.intro
end

mutual
theorem c10 : allN 81 (fun r => checkCode (81*10+r)) = true := by decide +kernel
private theorem nsSync196 : True := True.intro
end

mutual
theorem c11 : allN 81 (fun r => checkCode (81*11+r)) = true := by decide +kernel
private theorem nsSync197 : True := True.intro
end

mutual
theorem c12 : allN 81 (fun r => checkCode (81*12+r)) = true := by decide +kernel
private theorem nsSync198 : True := True.intro
end

mutual
theorem c13 : allN 81 (fun r => checkCode (81*13+r)) = true := by decide +kernel
private theorem nsSync199 : True := True.intro
end

mutual
theorem c14 : allN 81 (fun r => checkCode (81*14+r)) = true := by decide +kernel
private theorem nsSync200 : True := True.intro
end

mutual
theorem c15 : allN 81 (fun r => checkCode (81*15+r)) = true := by decide +kernel
private theorem nsSync201 : True := True.intro
end

mutual
theorem c16 : allN 81 (fun r => checkCode (81*16+r)) = true := by decide +kernel
private theorem nsSync202 : True := True.intro
end

mutual
theorem c17 : allN 81 (fun r => checkCode (81*17+r)) = true := by decide +kernel
private theorem nsSync203 : True := True.intro
end

mutual
theorem c18 : allN 81 (fun r => checkCode (81*18+r)) = true := by decide +kernel
private theorem nsSync204 : True := True.intro
end

mutual
theorem c19 : allN 81 (fun r => checkCode (81*19+r)) = true := by decide +kernel
private theorem nsSync205 : True := True.intro
end

mutual
theorem c20 : allN 81 (fun r => checkCode (81*20+r)) = true := by decide +kernel
private theorem nsSync206 : True := True.intro
end

mutual
theorem c21 : allN 81 (fun r => checkCode (81*21+r)) = true := by decide +kernel
private theorem nsSync207 : True := True.intro
end

mutual
theorem c22 : allN 81 (fun r => checkCode (81*22+r)) = true := by decide +kernel
private theorem nsSync208 : True := True.intro
end

mutual
theorem c23 : allN 81 (fun r => checkCode (81*23+r)) = true := by decide +kernel
private theorem nsSync209 : True := True.intro
end

mutual
theorem c24 : allN 81 (fun r => checkCode (81*24+r)) = true := by decide +kernel
private theorem nsSync210 : True := True.intro
end

mutual
theorem c25 : allN 81 (fun r => checkCode (81*25+r)) = true := by decide +kernel
private theorem nsSync211 : True := True.intro
end

mutual
theorem c26 : allN 81 (fun r => checkCode (81*26+r)) = true := by decide +kernel
private theorem nsSync212 : True := True.intro
end

mutual
theorem c27 : allN 81 (fun r => checkCode (81*27+r)) = true := by decide +kernel
private theorem nsSync213 : True := True.intro
end

mutual
theorem c28 : allN 81 (fun r => checkCode (81*28+r)) = true := by decide +kernel
private theorem nsSync214 : True := True.intro
end

mutual
theorem c29 : allN 81 (fun r => checkCode (81*29+r)) = true := by decide +kernel
private theorem nsSync215 : True := True.intro
end

mutual
theorem c30 : allN 81 (fun r => checkCode (81*30+r)) = true := by decide +kernel
private theorem nsSync216 : True := True.intro
end

mutual
theorem c31 : allN 81 (fun r => checkCode (81*31+r)) = true := by decide +kernel
private theorem nsSync217 : True := True.intro
end

mutual
theorem c32 : allN 81 (fun r => checkCode (81*32+r)) = true := by decide +kernel
private theorem nsSync218 : True := True.intro
end

mutual
theorem c33 : allN 81 (fun r => checkCode (81*33+r)) = true := by decide +kernel
private theorem nsSync219 : True := True.intro
end

mutual
theorem c34 : allN 81 (fun r => checkCode (81*34+r)) = true := by decide +kernel
private theorem nsSync220 : True := True.intro
end

mutual
theorem c35 : allN 81 (fun r => checkCode (81*35+r)) = true := by decide +kernel
private theorem nsSync221 : True := True.intro
end

mutual
theorem c36 : allN 81 (fun r => checkCode (81*36+r)) = true := by decide +kernel
private theorem nsSync222 : True := True.intro
end

mutual
theorem c37 : allN 81 (fun r => checkCode (81*37+r)) = true := by decide +kernel
private theorem nsSync223 : True := True.intro
end

mutual
theorem c38 : allN 81 (fun r => checkCode (81*38+r)) = true := by decide +kernel
private theorem nsSync224 : True := True.intro
end

mutual
theorem c39 : allN 81 (fun r => checkCode (81*39+r)) = true := by decide +kernel
private theorem nsSync225 : True := True.intro
end

mutual
theorem c40 : allN 81 (fun r => checkCode (81*40+r)) = true := by decide +kernel
private theorem nsSync226 : True := True.intro
end

mutual
theorem c41 : allN 81 (fun r => checkCode (81*41+r)) = true := by decide +kernel
private theorem nsSync227 : True := True.intro
end

mutual
theorem c42 : allN 81 (fun r => checkCode (81*42+r)) = true := by decide +kernel
private theorem nsSync228 : True := True.intro
end

mutual
theorem c43 : allN 81 (fun r => checkCode (81*43+r)) = true := by decide +kernel
private theorem nsSync229 : True := True.intro
end

mutual
theorem c44 : allN 81 (fun r => checkCode (81*44+r)) = true := by decide +kernel
private theorem nsSync230 : True := True.intro
end

mutual
theorem c45 : allN 81 (fun r => checkCode (81*45+r)) = true := by decide +kernel
private theorem nsSync231 : True := True.intro
end

mutual
theorem c46 : allN 81 (fun r => checkCode (81*46+r)) = true := by decide +kernel
private theorem nsSync232 : True := True.intro
end

mutual
theorem c47 : allN 81 (fun r => checkCode (81*47+r)) = true := by decide +kernel
private theorem nsSync233 : True := True.intro
end

mutual
theorem c48 : allN 81 (fun r => checkCode (81*48+r)) = true := by decide +kernel
private theorem nsSync234 : True := True.intro
end

mutual
theorem c49 : allN 81 (fun r => checkCode (81*49+r)) = true := by decide +kernel
private theorem nsSync235 : True := True.intro
end

mutual
theorem c50 : allN 81 (fun r => checkCode (81*50+r)) = true := by decide +kernel
private theorem nsSync236 : True := True.intro
end

mutual
theorem c51 : allN 81 (fun r => checkCode (81*51+r)) = true := by decide +kernel
private theorem nsSync237 : True := True.intro
end

mutual
theorem c52 : allN 81 (fun r => checkCode (81*52+r)) = true := by decide +kernel
private theorem nsSync238 : True := True.intro
end

mutual
theorem c53 : allN 81 (fun r => checkCode (81*53+r)) = true := by decide +kernel
private theorem nsSync239 : True := True.intro
end

mutual
theorem c54 : allN 81 (fun r => checkCode (81*54+r)) = true := by decide +kernel
private theorem nsSync240 : True := True.intro
end

mutual
theorem c55 : allN 81 (fun r => checkCode (81*55+r)) = true := by decide +kernel
private theorem nsSync241 : True := True.intro
end

mutual
theorem c56 : allN 81 (fun r => checkCode (81*56+r)) = true := by decide +kernel
private theorem nsSync242 : True := True.intro
end

mutual
theorem c57 : allN 81 (fun r => checkCode (81*57+r)) = true := by decide +kernel
private theorem nsSync243 : True := True.intro
end

mutual
theorem c58 : allN 81 (fun r => checkCode (81*58+r)) = true := by decide +kernel
private theorem nsSync244 : True := True.intro
end

mutual
theorem c59 : allN 81 (fun r => checkCode (81*59+r)) = true := by decide +kernel
private theorem nsSync245 : True := True.intro
end

mutual
theorem c60 : allN 81 (fun r => checkCode (81*60+r)) = true := by decide +kernel
private theorem nsSync246 : True := True.intro
end

mutual
theorem c61 : allN 81 (fun r => checkCode (81*61+r)) = true := by decide +kernel
private theorem nsSync247 : True := True.intro
end

mutual
theorem c62 : allN 81 (fun r => checkCode (81*62+r)) = true := by decide +kernel
private theorem nsSync248 : True := True.intro
end

mutual
theorem c63 : allN 81 (fun r => checkCode (81*63+r)) = true := by decide +kernel
private theorem nsSync249 : True := True.intro
end

mutual
theorem c64 : allN 81 (fun r => checkCode (81*64+r)) = true := by decide +kernel
private theorem nsSync250 : True := True.intro
end

mutual
theorem c65 : allN 81 (fun r => checkCode (81*65+r)) = true := by decide +kernel
private theorem nsSync251 : True := True.intro
end

mutual
theorem c66 : allN 81 (fun r => checkCode (81*66+r)) = true := by decide +kernel
private theorem nsSync252 : True := True.intro
end

mutual
theorem c67 : allN 81 (fun r => checkCode (81*67+r)) = true := by decide +kernel
private theorem nsSync253 : True := True.intro
end

mutual
theorem c68 : allN 81 (fun r => checkCode (81*68+r)) = true := by decide +kernel
private theorem nsSync254 : True := True.intro
end

mutual
theorem c69 : allN 81 (fun r => checkCode (81*69+r)) = true := by decide +kernel
private theorem nsSync255 : True := True.intro
end

mutual
theorem c70 : allN 81 (fun r => checkCode (81*70+r)) = true := by decide +kernel
private theorem nsSync256 : True := True.intro
end

mutual
theorem c71 : allN 81 (fun r => checkCode (81*71+r)) = true := by decide +kernel
private theorem nsSync257 : True := True.intro
end

mutual
theorem c72 : allN 81 (fun r => checkCode (81*72+r)) = true := by decide +kernel
private theorem nsSync258 : True := True.intro
end

mutual
theorem c73 : allN 81 (fun r => checkCode (81*73+r)) = true := by decide +kernel
private theorem nsSync259 : True := True.intro
end

mutual
theorem c74 : allN 81 (fun r => checkCode (81*74+r)) = true := by decide +kernel
private theorem nsSync260 : True := True.intro
end

mutual
theorem c75 : allN 81 (fun r => checkCode (81*75+r)) = true := by decide +kernel
private theorem nsSync261 : True := True.intro
end

mutual
theorem c76 : allN 81 (fun r => checkCode (81*76+r)) = true := by decide +kernel
private theorem nsSync262 : True := True.intro
end

mutual
theorem c77 : allN 81 (fun r => checkCode (81*77+r)) = true := by decide +kernel
private theorem nsSync263 : True := True.intro
end

mutual
theorem c78 : allN 81 (fun r => checkCode (81*78+r)) = true := by decide +kernel
private theorem nsSync264 : True := True.intro
end

mutual
theorem c79 : allN 81 (fun r => checkCode (81*79+r)) = true := by decide +kernel
private theorem nsSync265 : True := True.intro
end

mutual
theorem c80 : allN 81 (fun r => checkCode (81*80+r)) = true := by decide +kernel
private theorem nsSync266 : True := True.intro
end

mutual
theorem c81 : allN 81 (fun r => checkCode (81*81+r)) = true := by decide +kernel
private theorem nsSync267 : True := True.intro
end

mutual
theorem c82 : allN 81 (fun r => checkCode (81*82+r)) = true := by decide +kernel
private theorem nsSync268 : True := True.intro
end

mutual
theorem c83 : allN 81 (fun r => checkCode (81*83+r)) = true := by decide +kernel
private theorem nsSync269 : True := True.intro
end

mutual
theorem c84 : allN 81 (fun r => checkCode (81*84+r)) = true := by decide +kernel
private theorem nsSync270 : True := True.intro
end

mutual
theorem c85 : allN 81 (fun r => checkCode (81*85+r)) = true := by decide +kernel
private theorem nsSync271 : True := True.intro
end

mutual
theorem c86 : allN 81 (fun r => checkCode (81*86+r)) = true := by decide +kernel
private theorem nsSync272 : True := True.intro
end

mutual
theorem c87 : allN 81 (fun r => checkCode (81*87+r)) = true := by decide +kernel
private theorem nsSync273 : True := True.intro
end

mutual
theorem c88 : allN 81 (fun r => checkCode (81*88+r)) = true := by decide +kernel
private theorem nsSync274 : True := True.intro
end

mutual
theorem c89 : allN 81 (fun r => checkCode (81*89+r)) = true := by decide +kernel
private theorem nsSync275 : True := True.intro
end

mutual
theorem c90 : allN 81 (fun r => checkCode (81*90+r)) = true := by decide +kernel
private theorem nsSync276 : True := True.intro
end

mutual
theorem c91 : allN 81 (fun r => checkCode (81*91+r)) = true := by decide +kernel
private theorem nsSync277 : True := True.intro
end

mutual
theorem c92 : allN 81 (fun r => checkCode (81*92+r)) = true := by decide +kernel
private theorem nsSync278 : True := True.intro
end

mutual
theorem c93 : allN 81 (fun r => checkCode (81*93+r)) = true := by decide +kernel
private theorem nsSync279 : True := True.intro
end

mutual
theorem c94 : allN 81 (fun r => checkCode (81*94+r)) = true := by decide +kernel
private theorem nsSync280 : True := True.intro
end

mutual
theorem c95 : allN 81 (fun r => checkCode (81*95+r)) = true := by decide +kernel
private theorem nsSync281 : True := True.intro
end

mutual
theorem c96 : allN 81 (fun r => checkCode (81*96+r)) = true := by decide +kernel
private theorem nsSync282 : True := True.intro
end

mutual
theorem c97 : allN 81 (fun r => checkCode (81*97+r)) = true := by decide +kernel
private theorem nsSync283 : True := True.intro
end

mutual
theorem c98 : allN 81 (fun r => checkCode (81*98+r)) = true := by decide +kernel
private theorem nsSync284 : True := True.intro
end

mutual
theorem c99 : allN 81 (fun r => checkCode (81*99+r)) = true := by decide +kernel
private theorem nsSync285 : True := True.intro
end

mutual
theorem c100 : allN 81 (fun r => checkCode (81*100+r)) = true := by decide +kernel
private theorem nsSync286 : True := True.intro
end

mutual
theorem c101 : allN 81 (fun r => checkCode (81*101+r)) = true := by decide +kernel
private theorem nsSync287 : True := True.intro
end

mutual
theorem c102 : allN 81 (fun r => checkCode (81*102+r)) = true := by decide +kernel
private theorem nsSync288 : True := True.intro
end

mutual
theorem c103 : allN 81 (fun r => checkCode (81*103+r)) = true := by decide +kernel
private theorem nsSync289 : True := True.intro
end

mutual
theorem c104 : allN 81 (fun r => checkCode (81*104+r)) = true := by decide +kernel
private theorem nsSync290 : True := True.intro
end

mutual
theorem c105 : allN 81 (fun r => checkCode (81*105+r)) = true := by decide +kernel
private theorem nsSync291 : True := True.intro
end

mutual
theorem c106 : allN 81 (fun r => checkCode (81*106+r)) = true := by decide +kernel
private theorem nsSync292 : True := True.intro
end

mutual
theorem c107 : allN 81 (fun r => checkCode (81*107+r)) = true := by decide +kernel
private theorem nsSync293 : True := True.intro
end

mutual
theorem c108 : allN 81 (fun r => checkCode (81*108+r)) = true := by decide +kernel
private theorem nsSync294 : True := True.intro
end

mutual
theorem c109 : allN 81 (fun r => checkCode (81*109+r)) = true := by decide +kernel
private theorem nsSync295 : True := True.intro
end

mutual
theorem c110 : allN 81 (fun r => checkCode (81*110+r)) = true := by decide +kernel
private theorem nsSync296 : True := True.intro
end

mutual
theorem c111 : allN 81 (fun r => checkCode (81*111+r)) = true := by decide +kernel
private theorem nsSync297 : True := True.intro
end

mutual
theorem c112 : allN 81 (fun r => checkCode (81*112+r)) = true := by decide +kernel
private theorem nsSync298 : True := True.intro
end

mutual
theorem c113 : allN 81 (fun r => checkCode (81*113+r)) = true := by decide +kernel
private theorem nsSync299 : True := True.intro
end

mutual
theorem c114 : allN 81 (fun r => checkCode (81*114+r)) = true := by decide +kernel
private theorem nsSync300 : True := True.intro
end

mutual
theorem c115 : allN 81 (fun r => checkCode (81*115+r)) = true := by decide +kernel
private theorem nsSync301 : True := True.intro
end

mutual
theorem c116 : allN 81 (fun r => checkCode (81*116+r)) = true := by decide +kernel
private theorem nsSync302 : True := True.intro
end

mutual
theorem c117 : allN 81 (fun r => checkCode (81*117+r)) = true := by decide +kernel
private theorem nsSync303 : True := True.intro
end

mutual
theorem c118 : allN 81 (fun r => checkCode (81*118+r)) = true := by decide +kernel
private theorem nsSync304 : True := True.intro
end

mutual
theorem c119 : allN 81 (fun r => checkCode (81*119+r)) = true := by decide +kernel
private theorem nsSync305 : True := True.intro
end

mutual
theorem c120 : allN 81 (fun r => checkCode (81*120+r)) = true := by decide +kernel
private theorem nsSync306 : True := True.intro
end

mutual
theorem c121 : allN 81 (fun r => checkCode (81*121+r)) = true := by decide +kernel
private theorem nsSync307 : True := True.intro
end

mutual
theorem c122 : allN 81 (fun r => checkCode (81*122+r)) = true := by decide +kernel
private theorem nsSync308 : True := True.intro
end

mutual
theorem c123 : allN 81 (fun r => checkCode (81*123+r)) = true := by decide +kernel
private theorem nsSync309 : True := True.intro
end

mutual
theorem c124 : allN 81 (fun r => checkCode (81*124+r)) = true := by decide +kernel
private theorem nsSync310 : True := True.intro
end

mutual
theorem c125 : allN 81 (fun r => checkCode (81*125+r)) = true := by decide +kernel
private theorem nsSync311 : True := True.intro
end

mutual
theorem c126 : allN 81 (fun r => checkCode (81*126+r)) = true := by decide +kernel
private theorem nsSync312 : True := True.intro
end

mutual
theorem c127 : allN 81 (fun r => checkCode (81*127+r)) = true := by decide +kernel
private theorem nsSync313 : True := True.intro
end

mutual
theorem c128 : allN 81 (fun r => checkCode (81*128+r)) = true := by decide +kernel
private theorem nsSync314 : True := True.intro
end

mutual
theorem c129 : allN 81 (fun r => checkCode (81*129+r)) = true := by decide +kernel
private theorem nsSync315 : True := True.intro
end

mutual
theorem c130 : allN 81 (fun r => checkCode (81*130+r)) = true := by decide +kernel
private theorem nsSync316 : True := True.intro
end

mutual
theorem c131 : allN 81 (fun r => checkCode (81*131+r)) = true := by decide +kernel
private theorem nsSync317 : True := True.intro
end

mutual
theorem c132 : allN 81 (fun r => checkCode (81*132+r)) = true := by decide +kernel
private theorem nsSync318 : True := True.intro
end

mutual
theorem c133 : allN 81 (fun r => checkCode (81*133+r)) = true := by decide +kernel
private theorem nsSync319 : True := True.intro
end

mutual
theorem c134 : allN 81 (fun r => checkCode (81*134+r)) = true := by decide +kernel
private theorem nsSync320 : True := True.intro
end

mutual
theorem c135 : allN 81 (fun r => checkCode (81*135+r)) = true := by decide +kernel
private theorem nsSync321 : True := True.intro
end

mutual
theorem c136 : allN 81 (fun r => checkCode (81*136+r)) = true := by decide +kernel
private theorem nsSync322 : True := True.intro
end

mutual
theorem c137 : allN 81 (fun r => checkCode (81*137+r)) = true := by decide +kernel
private theorem nsSync323 : True := True.intro
end

mutual
theorem c138 : allN 81 (fun r => checkCode (81*138+r)) = true := by decide +kernel
private theorem nsSync324 : True := True.intro
end

mutual
theorem c139 : allN 81 (fun r => checkCode (81*139+r)) = true := by decide +kernel
private theorem nsSync325 : True := True.intro
end

mutual
theorem c140 : allN 81 (fun r => checkCode (81*140+r)) = true := by decide +kernel
private theorem nsSync326 : True := True.intro
end

mutual
theorem c141 : allN 81 (fun r => checkCode (81*141+r)) = true := by decide +kernel
private theorem nsSync327 : True := True.intro
end

mutual
theorem c142 : allN 81 (fun r => checkCode (81*142+r)) = true := by decide +kernel
private theorem nsSync328 : True := True.intro
end

mutual
theorem c143 : allN 81 (fun r => checkCode (81*143+r)) = true := by decide +kernel
private theorem nsSync329 : True := True.intro
end

mutual
theorem c144 : allN 81 (fun r => checkCode (81*144+r)) = true := by decide +kernel
private theorem nsSync330 : True := True.intro
end

mutual
theorem c145 : allN 81 (fun r => checkCode (81*145+r)) = true := by decide +kernel
private theorem nsSync331 : True := True.intro
end

mutual
theorem c146 : allN 81 (fun r => checkCode (81*146+r)) = true := by decide +kernel
private theorem nsSync332 : True := True.intro
end

mutual
theorem c147 : allN 81 (fun r => checkCode (81*147+r)) = true := by decide +kernel
private theorem nsSync333 : True := True.intro
end

mutual
theorem c148 : allN 81 (fun r => checkCode (81*148+r)) = true := by decide +kernel
private theorem nsSync334 : True := True.intro
end

mutual
theorem c149 : allN 81 (fun r => checkCode (81*149+r)) = true := by decide +kernel
private theorem nsSync335 : True := True.intro
end

mutual
theorem c150 : allN 81 (fun r => checkCode (81*150+r)) = true := by decide +kernel
private theorem nsSync336 : True := True.intro
end

mutual
theorem c151 : allN 81 (fun r => checkCode (81*151+r)) = true := by decide +kernel
private theorem nsSync337 : True := True.intro
end

mutual
theorem c152 : allN 81 (fun r => checkCode (81*152+r)) = true := by decide +kernel
private theorem nsSync338 : True := True.intro
end

mutual
theorem c153 : allN 81 (fun r => checkCode (81*153+r)) = true := by decide +kernel
private theorem nsSync339 : True := True.intro
end

mutual
theorem c154 : allN 81 (fun r => checkCode (81*154+r)) = true := by decide +kernel
private theorem nsSync340 : True := True.intro
end

mutual
theorem c155 : allN 81 (fun r => checkCode (81*155+r)) = true := by decide +kernel
private theorem nsSync341 : True := True.intro
end

mutual
theorem c156 : allN 81 (fun r => checkCode (81*156+r)) = true := by decide +kernel
private theorem nsSync342 : True := True.intro
end

mutual
theorem c157 : allN 81 (fun r => checkCode (81*157+r)) = true := by decide +kernel
private theorem nsSync343 : True := True.intro
end

mutual
theorem c158 : allN 81 (fun r => checkCode (81*158+r)) = true := by decide +kernel
private theorem nsSync344 : True := True.intro
end

mutual
theorem c159 : allN 81 (fun r => checkCode (81*159+r)) = true := by decide +kernel
private theorem nsSync345 : True := True.intro
end

mutual
theorem c160 : allN 81 (fun r => checkCode (81*160+r)) = true := by decide +kernel
private theorem nsSync346 : True := True.intro
end

mutual
theorem c161 : allN 81 (fun r => checkCode (81*161+r)) = true := by decide +kernel
private theorem nsSync347 : True := True.intro
end

mutual
theorem c162 : allN 81 (fun r => checkCode (81*162+r)) = true := by decide +kernel
private theorem nsSync348 : True := True.intro
end

mutual
theorem c163 : allN 81 (fun r => checkCode (81*163+r)) = true := by decide +kernel
private theorem nsSync349 : True := True.intro
end

mutual
theorem c164 : allN 81 (fun r => checkCode (81*164+r)) = true := by decide +kernel
private theorem nsSync350 : True := True.intro
end

mutual
theorem c165 : allN 81 (fun r => checkCode (81*165+r)) = true := by decide +kernel
private theorem nsSync351 : True := True.intro
end

mutual
theorem c166 : allN 81 (fun r => checkCode (81*166+r)) = true := by decide +kernel
private theorem nsSync352 : True := True.intro
end

mutual
theorem c167 : allN 81 (fun r => checkCode (81*167+r)) = true := by decide +kernel
private theorem nsSync353 : True := True.intro
end

mutual
theorem c168 : allN 81 (fun r => checkCode (81*168+r)) = true := by decide +kernel
private theorem nsSync354 : True := True.intro
end

mutual
theorem c169 : allN 81 (fun r => checkCode (81*169+r)) = true := by decide +kernel
private theorem nsSync355 : True := True.intro
end

mutual
theorem c170 : allN 81 (fun r => checkCode (81*170+r)) = true := by decide +kernel
private theorem nsSync356 : True := True.intro
end

mutual
theorem c171 : allN 81 (fun r => checkCode (81*171+r)) = true := by decide +kernel
private theorem nsSync357 : True := True.intro
end

mutual
theorem c172 : allN 81 (fun r => checkCode (81*172+r)) = true := by decide +kernel
private theorem nsSync358 : True := True.intro
end

mutual
theorem c173 : allN 81 (fun r => checkCode (81*173+r)) = true := by decide +kernel
private theorem nsSync359 : True := True.intro
end

mutual
theorem c174 : allN 81 (fun r => checkCode (81*174+r)) = true := by decide +kernel
private theorem nsSync360 : True := True.intro
end

mutual
theorem c175 : allN 81 (fun r => checkCode (81*175+r)) = true := by decide +kernel
private theorem nsSync361 : True := True.intro
end

mutual
theorem c176 : allN 81 (fun r => checkCode (81*176+r)) = true := by decide +kernel
private theorem nsSync362 : True := True.intro
end

mutual
theorem c177 : allN 81 (fun r => checkCode (81*177+r)) = true := by decide +kernel
private theorem nsSync363 : True := True.intro
end

mutual
theorem c178 : allN 81 (fun r => checkCode (81*178+r)) = true := by decide +kernel
private theorem nsSync364 : True := True.intro
end

mutual
theorem c179 : allN 81 (fun r => checkCode (81*179+r)) = true := by decide +kernel
private theorem nsSync365 : True := True.intro
end

mutual
theorem c180 : allN 81 (fun r => checkCode (81*180+r)) = true := by decide +kernel
private theorem nsSync366 : True := True.intro
end

mutual
theorem c181 : allN 81 (fun r => checkCode (81*181+r)) = true := by decide +kernel
private theorem nsSync367 : True := True.intro
end

mutual
theorem c182 : allN 81 (fun r => checkCode (81*182+r)) = true := by decide +kernel
private theorem nsSync368 : True := True.intro
end

mutual
theorem c183 : allN 81 (fun r => checkCode (81*183+r)) = true := by decide +kernel
private theorem nsSync369 : True := True.intro
end

mutual
theorem c184 : allN 81 (fun r => checkCode (81*184+r)) = true := by decide +kernel
private theorem nsSync370 : True := True.intro
end

mutual
theorem c185 : allN 81 (fun r => checkCode (81*185+r)) = true := by decide +kernel
private theorem nsSync371 : True := True.intro
end

mutual
theorem c186 : allN 81 (fun r => checkCode (81*186+r)) = true := by decide +kernel
private theorem nsSync372 : True := True.intro
end

mutual
theorem c187 : allN 81 (fun r => checkCode (81*187+r)) = true := by decide +kernel
private theorem nsSync373 : True := True.intro
end

mutual
theorem c188 : allN 81 (fun r => checkCode (81*188+r)) = true := by decide +kernel
private theorem nsSync374 : True := True.intro
end

mutual
theorem c189 : allN 81 (fun r => checkCode (81*189+r)) = true := by decide +kernel
private theorem nsSync375 : True := True.intro
end

mutual
theorem c190 : allN 81 (fun r => checkCode (81*190+r)) = true := by decide +kernel
private theorem nsSync376 : True := True.intro
end

mutual
theorem c191 : allN 81 (fun r => checkCode (81*191+r)) = true := by decide +kernel
private theorem nsSync377 : True := True.intro
end

mutual
theorem c192 : allN 81 (fun r => checkCode (81*192+r)) = true := by decide +kernel
private theorem nsSync378 : True := True.intro
end

mutual
theorem c193 : allN 81 (fun r => checkCode (81*193+r)) = true := by decide +kernel
private theorem nsSync379 : True := True.intro
end

mutual
theorem c194 : allN 81 (fun r => checkCode (81*194+r)) = true := by decide +kernel
private theorem nsSync380 : True := True.intro
end

mutual
theorem c195 : allN 81 (fun r => checkCode (81*195+r)) = true := by decide +kernel
private theorem nsSync381 : True := True.intro
end

mutual
theorem c196 : allN 81 (fun r => checkCode (81*196+r)) = true := by decide +kernel
private theorem nsSync382 : True := True.intro
end

mutual
theorem c197 : allN 81 (fun r => checkCode (81*197+r)) = true := by decide +kernel
private theorem nsSync383 : True := True.intro
end

mutual
theorem c198 : allN 81 (fun r => checkCode (81*198+r)) = true := by decide +kernel
private theorem nsSync384 : True := True.intro
end

mutual
theorem c199 : allN 81 (fun r => checkCode (81*199+r)) = true := by decide +kernel
private theorem nsSync385 : True := True.intro
end

mutual
theorem c200 : allN 81 (fun r => checkCode (81*200+r)) = true := by decide +kernel
private theorem nsSync386 : True := True.intro
end

mutual
theorem c201 : allN 81 (fun r => checkCode (81*201+r)) = true := by decide +kernel
private theorem nsSync387 : True := True.intro
end

mutual
theorem c202 : allN 81 (fun r => checkCode (81*202+r)) = true := by decide +kernel
private theorem nsSync388 : True := True.intro
end

mutual
theorem c203 : allN 81 (fun r => checkCode (81*203+r)) = true := by decide +kernel
private theorem nsSync389 : True := True.intro
end

mutual
theorem c204 : allN 81 (fun r => checkCode (81*204+r)) = true := by decide +kernel
private theorem nsSync390 : True := True.intro
end

mutual
theorem c205 : allN 81 (fun r => checkCode (81*205+r)) = true := by decide +kernel
private theorem nsSync391 : True := True.intro
end

mutual
theorem c206 : allN 81 (fun r => checkCode (81*206+r)) = true := by decide +kernel
private theorem nsSync392 : True := True.intro
end

mutual
theorem c207 : allN 81 (fun r => checkCode (81*207+r)) = true := by decide +kernel
private theorem nsSync393 : True := True.intro
end

mutual
theorem c208 : allN 81 (fun r => checkCode (81*208+r)) = true := by decide +kernel
private theorem nsSync394 : True := True.intro
end

mutual
theorem c209 : allN 81 (fun r => checkCode (81*209+r)) = true := by decide +kernel
private theorem nsSync395 : True := True.intro
end

mutual
theorem c210 : allN 81 (fun r => checkCode (81*210+r)) = true := by decide +kernel
private theorem nsSync396 : True := True.intro
end

mutual
theorem c211 : allN 81 (fun r => checkCode (81*211+r)) = true := by decide +kernel
private theorem nsSync397 : True := True.intro
end

mutual
theorem c212 : allN 81 (fun r => checkCode (81*212+r)) = true := by decide +kernel
private theorem nsSync398 : True := True.intro
end

mutual
theorem c213 : allN 81 (fun r => checkCode (81*213+r)) = true := by decide +kernel
private theorem nsSync399 : True := True.intro
end

mutual
theorem c214 : allN 81 (fun r => checkCode (81*214+r)) = true := by decide +kernel
private theorem nsSync400 : True := True.intro
end

mutual
theorem c215 : allN 81 (fun r => checkCode (81*215+r)) = true := by decide +kernel
private theorem nsSync401 : True := True.intro
end

mutual
theorem c216 : allN 81 (fun r => checkCode (81*216+r)) = true := by decide +kernel
private theorem nsSync402 : True := True.intro
end

mutual
theorem c217 : allN 81 (fun r => checkCode (81*217+r)) = true := by decide +kernel
private theorem nsSync403 : True := True.intro
end

mutual
theorem c218 : allN 81 (fun r => checkCode (81*218+r)) = true := by decide +kernel
private theorem nsSync404 : True := True.intro
end

mutual
theorem c219 : allN 81 (fun r => checkCode (81*219+r)) = true := by decide +kernel
private theorem nsSync405 : True := True.intro
end

mutual
theorem c220 : allN 81 (fun r => checkCode (81*220+r)) = true := by decide +kernel
private theorem nsSync406 : True := True.intro
end

mutual
theorem c221 : allN 81 (fun r => checkCode (81*221+r)) = true := by decide +kernel
private theorem nsSync407 : True := True.intro
end

mutual
theorem c222 : allN 81 (fun r => checkCode (81*222+r)) = true := by decide +kernel
private theorem nsSync408 : True := True.intro
end

mutual
theorem c223 : allN 81 (fun r => checkCode (81*223+r)) = true := by decide +kernel
private theorem nsSync409 : True := True.intro
end

mutual
theorem c224 : allN 81 (fun r => checkCode (81*224+r)) = true := by decide +kernel
private theorem nsSync410 : True := True.intro
end

mutual
theorem c225 : allN 81 (fun r => checkCode (81*225+r)) = true := by decide +kernel
private theorem nsSync411 : True := True.intro
end

mutual
theorem c226 : allN 81 (fun r => checkCode (81*226+r)) = true := by decide +kernel
private theorem nsSync412 : True := True.intro
end

mutual
theorem c227 : allN 81 (fun r => checkCode (81*227+r)) = true := by decide +kernel
private theorem nsSync413 : True := True.intro
end

mutual
theorem c228 : allN 81 (fun r => checkCode (81*228+r)) = true := by decide +kernel
private theorem nsSync414 : True := True.intro
end

mutual
theorem c229 : allN 81 (fun r => checkCode (81*229+r)) = true := by decide +kernel
private theorem nsSync415 : True := True.intro
end

mutual
theorem c230 : allN 81 (fun r => checkCode (81*230+r)) = true := by decide +kernel
private theorem nsSync416 : True := True.intro
end

mutual
theorem c231 : allN 81 (fun r => checkCode (81*231+r)) = true := by decide +kernel
private theorem nsSync417 : True := True.intro
end

mutual
theorem c232 : allN 81 (fun r => checkCode (81*232+r)) = true := by decide +kernel
private theorem nsSync418 : True := True.intro
end

mutual
theorem c233 : allN 81 (fun r => checkCode (81*233+r)) = true := by decide +kernel
private theorem nsSync419 : True := True.intro
end

mutual
theorem c234 : allN 81 (fun r => checkCode (81*234+r)) = true := by decide +kernel
private theorem nsSync420 : True := True.intro
end

mutual
theorem c235 : allN 81 (fun r => checkCode (81*235+r)) = true := by decide +kernel
private theorem nsSync421 : True := True.intro
end

mutual
theorem c236 : allN 81 (fun r => checkCode (81*236+r)) = true := by decide +kernel
private theorem nsSync422 : True := True.intro
end

mutual
theorem c237 : allN 81 (fun r => checkCode (81*237+r)) = true := by decide +kernel
private theorem nsSync423 : True := True.intro
end

mutual
theorem c238 : allN 81 (fun r => checkCode (81*238+r)) = true := by decide +kernel
private theorem nsSync424 : True := True.intro
end

mutual
theorem c239 : allN 81 (fun r => checkCode (81*239+r)) = true := by decide +kernel
private theorem nsSync425 : True := True.intro
end

mutual
theorem c240 : allN 81 (fun r => checkCode (81*240+r)) = true := by decide +kernel
private theorem nsSync426 : True := True.intro
end

mutual
theorem c241 : allN 81 (fun r => checkCode (81*241+r)) = true := by decide +kernel
private theorem nsSync427 : True := True.intro
end

mutual
theorem c242 : allN 81 (fun r => checkCode (81*242+r)) = true := by decide +kernel
private theorem nsSync428 : True := True.intro
end

mutual
theorem checkChunks (q : Fin 243) : allN 81 (fun r => checkCode (81*q.val+r)) = true := by
 fin_cases q
 · exact c0
 · exact c1
 · exact c2
 · exact c3
 · exact c4
 · exact c5
 · exact c6
 · exact c7
 · exact c8
 · exact c9
 · exact c10
 · exact c11
 · exact c12
 · exact c13
 · exact c14
 · exact c15
 · exact c16
 · exact c17
 · exact c18
 · exact c19
 · exact c20
 · exact c21
 · exact c22
 · exact c23
 · exact c24
 · exact c25
 · exact c26
 · exact c27
 · exact c28
 · exact c29
 · exact c30
 · exact c31
 · exact c32
 · exact c33
 · exact c34
 · exact c35
 · exact c36
 · exact c37
 · exact c38
 · exact c39
 · exact c40
 · exact c41
 · exact c42
 · exact c43
 · exact c44
 · exact c45
 · exact c46
 · exact c47
 · exact c48
 · exact c49
 · exact c50
 · exact c51
 · exact c52
 · exact c53
 · exact c54
 · exact c55
 · exact c56
 · exact c57
 · exact c58
 · exact c59
 · exact c60
 · exact c61
 · exact c62
 · exact c63
 · exact c64
 · exact c65
 · exact c66
 · exact c67
 · exact c68
 · exact c69
 · exact c70
 · exact c71
 · exact c72
 · exact c73
 · exact c74
 · exact c75
 · exact c76
 · exact c77
 · exact c78
 · exact c79
 · exact c80
 · exact c81
 · exact c82
 · exact c83
 · exact c84
 · exact c85
 · exact c86
 · exact c87
 · exact c88
 · exact c89
 · exact c90
 · exact c91
 · exact c92
 · exact c93
 · exact c94
 · exact c95
 · exact c96
 · exact c97
 · exact c98
 · exact c99
 · exact c100
 · exact c101
 · exact c102
 · exact c103
 · exact c104
 · exact c105
 · exact c106
 · exact c107
 · exact c108
 · exact c109
 · exact c110
 · exact c111
 · exact c112
 · exact c113
 · exact c114
 · exact c115
 · exact c116
 · exact c117
 · exact c118
 · exact c119
 · exact c120
 · exact c121
 · exact c122
 · exact c123
 · exact c124
 · exact c125
 · exact c126
 · exact c127
 · exact c128
 · exact c129
 · exact c130
 · exact c131
 · exact c132
 · exact c133
 · exact c134
 · exact c135
 · exact c136
 · exact c137
 · exact c138
 · exact c139
 · exact c140
 · exact c141
 · exact c142
 · exact c143
 · exact c144
 · exact c145
 · exact c146
 · exact c147
 · exact c148
 · exact c149
 · exact c150
 · exact c151
 · exact c152
 · exact c153
 · exact c154
 · exact c155
 · exact c156
 · exact c157
 · exact c158
 · exact c159
 · exact c160
 · exact c161
 · exact c162
 · exact c163
 · exact c164
 · exact c165
 · exact c166
 · exact c167
 · exact c168
 · exact c169
 · exact c170
 · exact c171
 · exact c172
 · exact c173
 · exact c174
 · exact c175
 · exact c176
 · exact c177
 · exact c178
 · exact c179
 · exact c180
 · exact c181
 · exact c182
 · exact c183
 · exact c184
 · exact c185
 · exact c186
 · exact c187
 · exact c188
 · exact c189
 · exact c190
 · exact c191
 · exact c192
 · exact c193
 · exact c194
 · exact c195
 · exact c196
 · exact c197
 · exact c198
 · exact c199
 · exact c200
 · exact c201
 · exact c202
 · exact c203
 · exact c204
 · exact c205
 · exact c206
 · exact c207
 · exact c208
 · exact c209
 · exact c210
 · exact c211
 · exact c212
 · exact c213
 · exact c214
 · exact c215
 · exact c216
 · exact c217
 · exact c218
 · exact c219
 · exact c220
 · exact c221
 · exact c222
 · exact c223
 · exact c224
 · exact c225
 · exact c226
 · exact c227
 · exact c228
 · exact c229
 · exact c230
 · exact c231
 · exact c232
 · exact c233
 · exact c234
 · exact c235
 · exact c236
 · exact c237
 · exact c238
 · exact c239
 · exact c240
 · exact c241
 · exact c242
private theorem nsSync429 : True := True.intro
end

mutual
theorem allChecked (code : Fin 19683) : checkCode code.val = true := by
 let q : Fin 243 := ⟨code.val/81, by have h := code.isLt; omega⟩
 let r := code.val%81
 have hr : r < 81 := Nat.mod_lt _ (by decide +kernel)
 have he : 81*q.val+r = code.val := by dsimp [q,r]; omega
 have hc := (allN_spec 81 _).mp (checkChunks q) r hr
 rw [he] at hc
 exact hc
private theorem nsSync430 : True := True.intro
end

mutual
theorem beta_nonsingular : ∀ (u : Fin 9 → F) (v : Fin 12 → F),
 (∀ k : Fin 22, (∑ i : Fin 9, ∑ j : Fin 12, u i * v j * β i j k) = 0) → u = 0 ∨ v = 0 :=
 nonsingular_of_checks allChecked
private theorem nsSync431 : True := True.intro
end

end D6.NSRaw

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2609_25016.main) := by
 intro h
 apply D6.NSWitness.G3_counterexample D6.NSRaw.beta_nonsingular
 intro R _ _
 exact (h R).2.2

