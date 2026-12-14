import OMAStatements.S_arxiv_2602_00976
import Mathlib


/-! Grouping the signed crossings of the path of generators. The argument
uses only commutation of distant crossings, so it applies to the exact
Artin action once each crossing is represented as a permutation. -/

namespace TurkAlternatingWord

variable {G : Type*} [Group G]

def ordered (g : ℕ → G) (m : ℕ) : G :=
  ((List.range (2*m)).map g).prod

def evenWord (g : ℕ → G) (m : ℕ) : G :=
  ((List.range m).map (fun n => g (2*n))).prod

def oddWord (g : ℕ → G) (m : ℕ) : G :=
  ((List.range m).map (fun n => g (2*n+1))).prod

theorem commute_list_prod (a : G) (l : List G) (h : ∀ x ∈ l, Commute x a) :
    Commute l.prod a := by
  induction l with
  | nil => exact Commute.one_left a
  | cons x l ih =>
    exact (h x (by simp)).mul_left (ih (fun y hy => h y (by simp [hy])))

theorem ordered_succ (g : ℕ → G) (m : ℕ) :
    ordered g (m+1) = ordered g m * (g (2*m) * g (2*m+1)) := by
  simp [ordered, show 2*(m+1) = (2*m+1)+1 by omega, List.range_succ]

theorem even_succ (g : ℕ → G) (m : ℕ) :
    evenWord g (m+1) = evenWord g m * g (2*m) := by
  simp [evenWord, List.range_succ]

theorem odd_succ (g : ℕ → G) (m : ℕ) :
    oddWord g (m+1) = oddWord g m * g (2*m+1) := by
  simp [oddWord, List.range_succ]

theorem even_commutes (g : ℕ → G)
    (hd : ∀ i j, i + 1 < j → Commute (g i) (g j)) (m j : ℕ) (hj : 2*m ≤ j) :
    Commute (evenWord g m) (g j) := by
  apply commute_list_prod
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact hd _ _ (by have := List.mem_range.mp hi; omega)

theorem odd_commutes (g : ℕ → G)
    (hd : ∀ i j, i + 1 < j → Commute (g i) (g j)) (m j : ℕ) (hj : 2*m+1 ≤ j) :
    Commute (oddWord g m) (g j) := by
  apply commute_list_prod
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact hd _ _ (by have := List.mem_range.mp hi; omega)

theorem exists_conjugator (g : ℕ → G)
    (hd : ∀ i j, i + 1 < j → Commute (g i) (g j)) (m : ℕ) :
    ∃ c : G, (∀ j, 2*m ≤ j+1 → Commute c (g j)) ∧
      c⁻¹ * ordered g m * c = evenWord g m * oddWord g m := by
  induction m with
  | zero => exact ⟨1, fun j _ => Commute.one_left (g j), by simp [ordered, evenWord, oddWord]⟩
  | succ m ih =>
    obtain ⟨c, hcomm, hc⟩ := ih
    let a := g (2*m)
    let b := g (2*m+1)
    let P := evenWord g m * oddWord g m
    have hab : Commute c (a*b) :=
      (hcomm (2*m) (by omega)).mul_right (hcomm (2*m+1) (by omega))
    have ha : Commute (evenWord g m) a := even_commutes g hd m _ le_rfl
    have hb : Commute P b :=
      (even_commutes g hd m _ (by omega)).mul_left (odd_commutes g hd m _ le_rfl)
    have hnext : c⁻¹ * ordered g (m+1) * c = P * (a*b) := by
      rw [ordered_succ]
      change c⁻¹ * (ordered g m * (a*b)) * c = _
      calc
        _ = c⁻¹ * (ordered g m * ((a*b)*c)) := by simp [mul_assoc]
        _ = c⁻¹ * (ordered g m * (c*(a*b))) := by rw [hab.symm.eq]
        _ = (c⁻¹ * ordered g m * c) * (a*b) := by simp [mul_assoc]
        _ = _ := by rw [hc]
    have hgroup : (a*b)*P = (evenWord g m * a)*(oddWord g m * b) := by
      calc
        _ = a*(b*P) := by simp [mul_assoc]
        _ = a*(P*b) := by rw [hb.symm.eq]
        _ = (a*evenWord g m)*(oddWord g m*b) := by simp [P, mul_assoc]
        _ = _ := by rw [ha.symm.eq]
    refine ⟨c*P, ?_, ?_⟩
    · intro j hj
      exact (hcomm j (by omega)).mul_left
        ((even_commutes g hd m j (by omega)).mul_left (odd_commutes g hd m j (by omega)))
    · calc
        _ = P⁻¹ * (c⁻¹ * ordered g (m+1) * c) * P := by simp [mul_inv_rev, mul_assoc]
        _ = (a*b)*P := by rw [hnext]; simp [mul_assoc]
        _ = _ := by rw [hgroup, even_succ, odd_succ]

end TurkAlternatingWord



/-! The signed Artin crossings as permutations of group-valued tuples. -/

namespace TurkArtinAction

variable {I H : Type*} [DecidableEq I] [Group H]

def act (positive : Bool) (l r : I) (A : I → H) : I → H :=
  fun j => if j = l then
    (if positive then A l * A r * (A l)⁻¹ else A r)
  else if j = r then
    (if positive then A l else (A r)⁻¹ * A l * A r)
  else A j

theorem act_inverse (positive : Bool) (l r : I) (hlr : l ≠ r) (A : I → H) :
    act (!positive) l r (act positive l r A) = A := by
  funext j
  cases positive <;> by_cases hl : j = l <;> by_cases hr : j = r <;>
    simp [act, hl, hr, hlr.symm] <;> group

def pairPerm (positive : Bool) (l r : I) (hlr : l ≠ r) : Equiv.Perm (I → H) where
  toFun := act positive l r
  invFun := act (!positive) l r
  left_inv := act_inverse positive l r hlr
  right_inv A := by simpa using act_inverse (!positive) l r hlr A

theorem act_disjoint (a b c d : I)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (e f : Bool) :
    Function.Commute (act (H := H) e a b) (act f c d) := by
  intro A
  funext j
  by_cases ha : j = a <;> by_cases hb : j = b <;>
    by_cases hc : j = c <;> by_cases hd : j = d <;>
    simp [act, ha, hb, hc, hd, hac, had, hbc, hbd, hac.symm, had.symm, hbc.symm, hbd.symm]

def generator (H : Type*) [Group H] (p i : ℕ) : Equiv.Perm (Fin p → H) :=
  if h : i+1 < p then
    pairPerm (decide (i % 2 = 0))
      ⟨i, Nat.lt_trans (Nat.lt_succ_self i) h⟩ ⟨i+1,h⟩
      (fun he => by
        have hv := congrArg Fin.val he
        change i = i + 1 at hv
        omega)
  else 1

theorem generator_commute (H : Type*) [Group H] (p i j : ℕ) (hij : i+1 < j) :
    Commute (generator H p i) (generator H p j) := by
  unfold generator
  split_ifs with hi hj
  · apply Equiv.ext
    intro A
    apply act_disjoint
    all_goals
      intro he
      have hv := congrArg Fin.val he
      simp only [Fin.val_mk] at hv
      omega
  · exact Commute.one_right _
  · exact Commute.one_left _
  · exact Commute.one_left _

abbrev SL₂ := Matrix.SpecialLinearGroup (Fin 2) ℂ

theorem acts_as_crossing {p : ℕ} (i : ℕ) (A : Fin p → SL₂) :
    OMA.S_arxiv_2602_00976.crossing i (fun j => (A j).val) =
      fun j => ((generator SL₂ p i) A j).val := by
  funext j
  unfold OMA.S_arxiv_2602_00976.crossing generator
  split
  · rename_i h
    simp only [dif_pos h, pairPerm, Equiv.coe_fn_mk, act, decide_eq_true_eq]
    split_ifs <;> rfl
  · rename_i h
    simp only [dif_neg h, Equiv.Perm.one_apply]

end TurkArtinAction



/-! The frozen left-fold convention is a product in the opposite permutation
group. This lets the abstract conjugacy act on the actual closed braid word. -/

namespace TurkArtinAction

def actionWord (H : Type*) [Group H] (p : ℕ) (word : List ℕ) :
    (Equiv.Perm (Fin p → H))ᵐᵒᵖ :=
  (word.map (fun i => MulOpposite.op (generator H p i))).prod

theorem actionWord_fold {H : Type*} [Group H] {p : ℕ} (word : List ℕ) (A : Fin p → H) :
    (actionWord H p word).unop A =
      word.foldl (fun a i => generator H p i a) A := by
  induction word generalizing A with
  | nil => rfl
  | cons i word ih =>
    simp only [actionWord, List.map_cons, List.prod_cons, MulOpposite.unop_mul,
      Equiv.Perm.mul_apply, MulOpposite.unop_op, List.foldl_cons]
    exact ih _

theorem fold_matrix_crossing {p : ℕ} (word : List ℕ) (A : Fin p → SL₂) :
    word.foldl (fun a i => OMA.S_arxiv_2602_00976.crossing i a) (fun j => (A j).val) =
      fun j => ((word.foldl (fun a i => generator SL₂ p i a) A) j).val := by
  induction word generalizing A with
  | nil => rfl
  | cons i word ih =>
    simp only [List.foldl_cons, acts_as_crossing]
    exact ih _

/-- The actual crossing order can be regrouped into its two parity classes by
one conjugation in the permutation group. -/
theorem grouped_conjugacy (H : Type*) [Group H] (m : ℕ) :
    ∃ c : (Equiv.Perm (Fin (2*m+1) → H))ᵐᵒᵖ,
      c⁻¹ * actionWord H (2*m+1) (List.range ((2*m+1)-1)) * c =
        actionWord H (2*m+1)
          (((List.range m).map fun i => 2*i) ++ (List.range m).map fun i => 2*i+1) := by
  let g := fun i => MulOpposite.op (generator H (2*m+1) i)
  have hd : ∀ i j, i+1 < j → Commute (g i) (g j) := by
    intro i j hij
    exact congrArg MulOpposite.op (generator_commute H (2*m+1) i j hij).symm.eq
  obtain ⟨c, _, hc⟩ := TurkAlternatingWord.exists_conjugator g hd m
  refine ⟨c, ?_⟩
  simpa [TurkAlternatingWord.ordered, TurkAlternatingWord.evenWord, TurkAlternatingWord.oddWord,
    actionWord, List.map_append, List.map_map, Function.comp_def, g] using hc

end TurkArtinAction



namespace TurkArtinAction

open Function

variable {H : Type*} [Group H] {p : ℕ}

/-- Every component of the transformation is a word in the input tuple. -/
def IsWordMap (e : (Fin p → H) → Fin p → H) : Prop :=
  ∀ i, ∃ w : FreeGroup (Fin p), ∀ A, e A i = FreeGroup.lift A w

theorem substitute_lift (A B : Fin p → H) (s : Fin p → FreeGroup (Fin p))
    (hs : ∀ i, B i = FreeGroup.lift A (s i)) (w : FreeGroup (Fin p)) :
    FreeGroup.lift B w = FreeGroup.lift A (FreeGroup.lift s w) := by
  have h : FreeGroup.lift B = (FreeGroup.lift A).comp (FreeGroup.lift s) := by
    apply FreeGroup.ext_hom
    intro i
    simpa using hs i
  exact DFunLike.congr_fun h w

theorem isWordMap_id : IsWordMap (fun A : Fin p → H ↦ A) := by
  intro i
  exact ⟨FreeGroup.of i, fun A ↦ (FreeGroup.lift_apply_of (f := A)).symm⟩

theorem IsWordMap.comp {e f : (Fin p → H) → Fin p → H}
    (he : IsWordMap e) (hf : IsWordMap f) : IsWordMap (e ∘ f) := by
  classical
  intro i
  obtain ⟨w, hw⟩ := he i
  choose s hs using hf
  refine ⟨FreeGroup.lift s w, fun A ↦ ?_⟩
  exact (hw (f A)).trans (substitute_lift A (f A) s (fun j ↦ hs j A) w)

theorem isWordMap_act (e : Bool) (l r : Fin p) (h : l ≠ r) :
    IsWordMap (act (H := H) e l r) := by
  intro i
  by_cases hl : i = l
  · cases e
    · exact ⟨FreeGroup.of r, by intro A; simp [act, hl]⟩
    · exact ⟨FreeGroup.of l * FreeGroup.of r * (FreeGroup.of l)⁻¹,
        by intro A; simp [act, hl]⟩
  · by_cases hr : i = r
    · cases e
      · exact ⟨(FreeGroup.of r)⁻¹ * FreeGroup.of l * FreeGroup.of r,
          by intro A; simp [act, hr, h.symm]⟩
      · exact ⟨FreeGroup.of l, by intro A; simp [act, hr, h.symm]⟩
    · exact ⟨FreeGroup.of i, by intro A; simp [act, hl, hr]⟩

/-- Word substitutions with word-substitution inverses form a subgroup. -/
def wordPermutations (H : Type*) [Group H] (p : ℕ) :
    Subgroup ((Equiv.Perm (Fin p → H))ᵐᵒᵖ) where
  carrier := {e | IsWordMap e.unop ∧ IsWordMap e.unop.symm}
  one_mem' := ⟨isWordMap_id, isWordMap_id⟩
  mul_mem' := fun he hf ↦ ⟨hf.1.comp he.1, he.2.comp hf.2⟩
  inv_mem' := fun he ↦ ⟨he.2, he.1⟩

theorem generator_mem_wordPermutations (H : Type*) [Group H] (p i : ℕ) :
    MulOpposite.op (generator H p i) ∈ wordPermutations H p := by
  unfold generator
  split_ifs with hi
  · exact ⟨isWordMap_act _ _ _ (by intro e; have hv := congrArg Fin.val e; simp at hv),
      isWordMap_act _ _ _ (by intro e; have hv := congrArg Fin.val e; simp at hv)⟩
  · exact (wordPermutations H p).one_mem

def evenCrossings (m : ℕ) : List ℕ := (List.range m).map fun i ↦ 2*i

def oddCrossings (m : ℕ) : List ℕ := (List.range m).map fun i ↦ 2*i+1

def orderedPerm (H : Type*) [Group H] (p : ℕ) : Equiv.Perm (Fin p → H) :=
  (actionWord H p (List.range (p-1))).unop

def evenPerm (H : Type*) [Group H] (m : ℕ) : Equiv.Perm (Fin (2*m+1) → H) :=
  (actionWord H (2*m+1) (evenCrossings m)).unop

def oddPerm (H : Type*) [Group H] (m : ℕ) : Equiv.Perm (Fin (2*m+1) → H) :=
  (actionWord H (2*m+1) (oddCrossings m)).unop

def groupedPerm (H : Type*) [Group H] (m : ℕ) : Equiv.Perm (Fin (2*m+1) → H) :=
  oddPerm H m * evenPerm H m

theorem groupedPerm_eq_unop (H : Type*) [Group H] (m : ℕ) :
    groupedPerm H m =
      (actionWord H (2*m+1) (evenCrossings m ++ oddCrossings m)).unop := by
  simp [groupedPerm, evenPerm, oddPerm, actionWord]

/-- The exact conjugacy can be chosen with word substitutions in both directions. -/
theorem grouped_conjugacy_with_words (H : Type*) [Group H] (m : ℕ) :
    ∃ e : Equiv.Perm (Fin (2*m+1) → H), IsWordMap e ∧ IsWordMap e.symm ∧
      e * orderedPerm H (2*m+1) * e⁻¹ = groupedPerm H m := by
  let S := wordPermutations H (2*m+1)
  let g : ℕ → S := fun i ↦ ⟨MulOpposite.op (generator H (2*m+1) i),
    generator_mem_wordPermutations H (2*m+1) i⟩
  have hd : ∀ i j, i+1 < j → Commute (g i) (g j) := by
    intro i j hij
    apply Subtype.ext
    exact congrArg MulOpposite.op (generator_commute H (2*m+1) i j hij).symm.eq
  obtain ⟨c, _, hc⟩ := TurkAlternatingWord.exists_conjugator g hd m
  have hc' := congrArg S.subtype hc
  have heq : (c.val)⁻¹ * actionWord H (2*m+1) (List.range ((2*m+1)-1)) * c.val =
      actionWord H (2*m+1) (evenCrossings m ++ oddCrossings m) := by
    simpa [TurkAlternatingWord.ordered, TurkAlternatingWord.evenWord, TurkAlternatingWord.oddWord,
      actionWord, evenCrossings, oddCrossings, List.map_map, Function.comp_def, g, map_list_prod]
      using hc'
  refine ⟨c.val.unop, c.property.1, c.property.2, ?_⟩
  rw [groupedPerm_eq_unop]
  simpa [orderedPerm, mul_assoc] using congrArg MulOpposite.unop heq

end TurkArtinAction




namespace TurkArtinAction

open OMA.S_arxiv_2602_00976

/-- Forget the determinant-one certificates in a tuple. -/
def tupleValues {p : ℕ} (A : Fin p → SL₂) : GeneratorTuple p := fun j ↦ (A j).val

theorem tupleValues_injective (p : ℕ) : Function.Injective (@tupleValues p) := by
  intro A B h
  funext j
  apply Subtype.ext
  exact congrFun h j

def exactTuple {p q : ℕ} (A : RepPoints p q) : Fin p → SL₂ :=
  fun j ↦ ⟨A.val j, A.property.1 j⟩

theorem orderedPerm_semiconj (p : ℕ) :
    Function.Semiconj (@tupleValues p) (orderedPerm SL₂ p) (@alternatingWord p) := by
  intro A
  unfold tupleValues alternatingWord orderedPerm
  rw [actionWord_fold, fold_matrix_crossing]

def FixedPoints {p : ℕ} {H : Type*} [Group H] (g : Equiv.Perm (Fin p → H)) (q : ℕ) :=
  { A : Fin p → H // (g ^ q) A = A }

abbrev GroupedPoints (m q : ℕ) := FixedPoints (groupedPerm SL₂ m) q

theorem ordered_fixed_iff {p q : ℕ} (A : Fin p → SL₂) :
    (alternatingWord^[q]) (tupleValues A) = tupleValues A ↔
      (orderedPerm SL₂ p ^ q) A = A := by
  have hp : tupleValues ((orderedPerm SL₂ p ^ q) A) =
      (alternatingWord^[q]) (tupleValues A) := (orderedPerm_semiconj p).iterate_right q A
  rw [← hp]
  exact (tupleValues_injective p).eq_iff

/-- Literal representation points and group-valued fixed tuples coincide. -/
noncomputable def orderedTupleEquiv (p q : ℕ) :
    RepPoints p q ≃ FixedPoints (orderedPerm SL₂ p) q where
  toFun A := ⟨exactTuple A, (ordered_fixed_iff _).mp A.property.2⟩
  invFun A := ⟨tupleValues A.val, fun j ↦ (A.val j).property,
    (ordered_fixed_iff _).mpr A.property⟩
  left_inv A := by apply Subtype.ext; rfl
  right_inv A := by apply Subtype.ext; funext j; apply Subtype.ext; rfl

def conjugateFixedEquiv {p : ℕ} {H : Type*} [Group H]
    (e a b : Equiv.Perm (Fin p → H)) (h : SemiconjBy e a b) (q : ℕ) :
    FixedPoints a q ≃ FixedPoints b q where
  toFun A := ⟨e A.val, by
    have he := DFunLike.congr_fun (h.pow_right q).eq A.val
    change e ((a ^ q) A.val) = (b ^ q) (e A.val) at he
    rw [A.property] at he
    exact he.symm⟩
  invFun B := ⟨e.symm B.val, by
    have he := DFunLike.congr_fun (h.pow_right q).eq (e.symm B.val)
    change e ((a ^ q) (e.symm B.val)) = (b ^ q) (e (e.symm B.val)) at he
    rw [e.apply_symm_apply, B.property] at he
    exact e.injective (by simpa using he)⟩
  left_inv A := by apply Subtype.ext; exact e.symm_apply_apply A.val
  right_inv B := by apply Subtype.ext; exact e.apply_symm_apply B.val

noncomputable def freeTrace {p : ℕ} {X : Type*} (A : X → Fin p → SL₂)
    (w : FreeGroup (Fin p)) (x : X) : ℂ :=
  (FreeGroup.lift (A x) w).val.trace

noncomputable def wordTraceAlgebra {p : ℕ} {X : Type*} (A : X → Fin p → SL₂) :
    Subalgebra ℂ (X → ℂ) := Algebra.adjoin ℂ (Set.range (freeTrace A))

noncomputable def groupedTraceAlgebra (m q : ℕ) :
    Subalgebra ℂ (GroupedPoints m q → ℂ) := wordTraceAlgebra Subtype.val

private def valueHom : SL₂ →* Mat2 where
  toFun A := A.val
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem fold_mul_as_prod {p : ℕ} (A : GeneratorTuple p) (w : List (Fin p × Bool))
    (B : Mat2) :
    w.foldl (fun acc letter ↦ acc * (if letter.2 then (A letter.1).adjugate else A letter.1)) B =
      B * (w.map fun letter ↦ if letter.2 then (A letter.1).adjugate else A letter.1).prod := by
  induction w generalizing B with
  | nil => simp
  | cons letter w ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.prod_cons, mul_assoc]

private def flipLetter {p : ℕ} (a : Fin p × Bool) : Fin p × Bool := (a.1, !a.2)

private theorem flipLetter_involutive (p : ℕ) : Function.Involutive (@flipLetter p) := by
  rintro ⟨i,b⟩
  cases b <;> rfl

theorem frozen_traceWord_eq_freeTrace {p q : ℕ} (w : List (Fin p × Bool)) :
    traceWord (p := p) (q := q) w =
      freeTrace exactTuple (FreeGroup.mk (w.map flipLetter)) := by
  funext A
  unfold traceWord freeTrace
  rw [fold_mul_as_prod, one_mul]
  change _ = (valueHom (FreeGroup.lift (exactTuple A) (FreeGroup.mk (w.map flipLetter)))).trace
  rw [FreeGroup.lift_mk, map_list_prod, List.map_map, List.map_map]
  congr 2
  apply List.map_congr_left
  rintro ⟨i,b⟩ _
  cases b <;> rfl

theorem frozen_characterAlgebra_eq_wordTraceAlgebra (p q : ℕ) :
    characterAlgebra p q = wordTraceAlgebra (exactTuple (p := p) (q := q)) := by
  unfold characterAlgebra wordTraceAlgebra
  congr 1
  apply Set.Subset.antisymm
  · rintro f ⟨w,rfl⟩
    exact ⟨FreeGroup.mk (w.map flipLetter), (frozen_traceWord_eq_freeTrace w).symm⟩
  · rintro f ⟨⟨L⟩,rfl⟩
    refine ⟨L.map flipLetter, ?_⟩
    rw [frozen_traceWord_eq_freeTrace, List.map_map]
    have hflip : (@flipLetter p) ∘ flipLetter = id := funext (flipLetter_involutive p)
    simp only [hflip, List.map_id]
    rfl

private def pullbackAlgEquiv {X Y : Type*} (e : X ≃ Y) : (X → ℂ) ≃ₐ[ℂ] (Y → ℂ) where
  toFun f := f ∘ e.symm
  invFun f := f ∘ e
  left_inv f := by funext x; simp
  right_inv f := by funext y; simp
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Interpreting all component word substitutions yields an algebra equivalence
on the actual trace function algebras. -/
noncomputable def traceEquivOfWordSubstitution {p : ℕ} {X Y : Type*}
    (e : X ≃ Y) (A : X → Fin p → SL₂) (B : Y → Fin p → SL₂)
    (hAB : ∀ i, ∃ w : FreeGroup (Fin p), ∀ x, B (e x) i = FreeGroup.lift (A x) w)
    (hBA : ∀ i, ∃ w : FreeGroup (Fin p), ∀ y, A (e.symm y) i = FreeGroup.lift (B y) w) :
    wordTraceAlgebra A ≃ₐ[ℂ] wordTraceAlgebra B := by
  classical
  let φ := pullbackAlgEquiv e
  choose sAB hsAB using hAB
  choose sBA hsBA using hBA
  have himg : φ.toAlgHom '' Set.range (freeTrace A) = Set.range (freeTrace B) := by
    apply Set.Subset.antisymm
    · rintro f ⟨_, ⟨w,rfl⟩, rfl⟩
      refine ⟨FreeGroup.lift sBA w, ?_⟩
      funext y
      change (FreeGroup.lift (B y) (FreeGroup.lift sBA w)).val.trace =
        (FreeGroup.lift (A (e.symm y)) w).val.trace
      rw [substitute_lift (B y) (A (e.symm y)) sBA (fun i ↦ hsBA i y) w]
    · rintro f ⟨w, rfl⟩
      refine ⟨freeTrace A (FreeGroup.lift sAB w), ⟨_,rfl⟩, ?_⟩
      funext y
      change (FreeGroup.lift (A (e.symm y)) (FreeGroup.lift sAB w)).val.trace =
        (FreeGroup.lift (B y) w).val.trace
      rw [← substitute_lift (A (e.symm y)) (B (e (e.symm y))) sAB
        (fun i ↦ hsAB i (e.symm y)) w]
      simp
  have hmap : (wordTraceAlgebra A).map φ.toAlgHom = wordTraceAlgebra B := by
    unfold wordTraceAlgebra
    rw [AlgHom.map_adjoin, himg]
  exact (Subalgebra.equivMapOfInjective _ _ φ.injective).trans (Subalgebra.equivOfEq _ _ hmap)

/-- The trace algebra on grouped fixed points has exactly the frozen dimension. -/
theorem frozen_dimension_eq_grouped (m q : ℕ) :
    ringKrullDim (↥(characterAlgebra (2*m+1) q)) =
      ringKrullDim (↥(groupedTraceAlgebra m q)) := by
  obtain ⟨c, hc, hcs, heq⟩ := grouped_conjugacy_with_words SL₂ m
  have h : SemiconjBy c (orderedPerm SL₂ (2*m+1)) (groupedPerm SL₂ m) := by
    change c * orderedPerm SL₂ (2*m+1) = groupedPerm SL₂ m * c
    rw [← heq]
    group
  let e := (orderedTupleEquiv (2*m+1) q).trans (conjugateFixedEquiv c _ _ h q)
  have hAB (i : Fin (2*m+1)) : ∃ w : FreeGroup (Fin (2*m+1)),
      ∀ x : RepPoints (2*m+1) q, (e x).val i = FreeGroup.lift (exactTuple x) w := by
    obtain ⟨w,hw⟩ := hc i
    exact ⟨w, fun x ↦ hw (exactTuple x)⟩
  have hBA (i : Fin (2*m+1)) : ∃ w : FreeGroup (Fin (2*m+1)),
      ∀ y : GroupedPoints m q, exactTuple (e.symm y) i = FreeGroup.lift y.val w := by
    obtain ⟨w,hw⟩ := hcs i
    exact ⟨w, fun y ↦ hw y.val⟩
  rw [frozen_characterAlgebra_eq_wordTraceAlgebra]
  exact ringKrullDim_eq_of_ringEquiv
    (traceEquivOfWordSubstitution e exactTuple Subtype.val hAB hBA).toRingEquiv

end TurkArtinAction




/-! Dihedral matrices for the exact alternating Artin action in the
Turk's head statement. The unit labels retain the full braid recurrence.
-/

namespace OMA.S_arxiv_2602_00976

open Matrix

/-- The determinant-one off-diagonal matrix with unit label u. -/
def dihedral (u : ℂˣ) : Mat2 := !![0, (u : ℂ); -(↑(u⁻¹) : ℂ), 0]

theorem dihedral_det (u : ℂˣ) : (dihedral u).det = 1 := by
  simp [dihedral, Matrix.det_fin_two]

theorem dihedral_adjugate (u : ℂˣ) : (dihedral u).adjugate = -dihedral u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dihedral, Matrix.adjugate_fin_two_of]

theorem dihedral_positive (a b : ℂˣ) :
    dihedral a * dihedral b * (dihedral a).adjugate = dihedral (a * a * b⁻¹) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dihedral, Matrix.adjugate_fin_two_of, Matrix.mul_apply, Fin.sum_univ_two,
      mul_assoc, mul_left_comm, mul_comm]

theorem dihedral_negative (a b : ℂˣ) :
    (dihedral b).adjugate * dihedral a * dihedral b = dihedral (b * b * a⁻¹) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dihedral, Matrix.adjugate_fin_two_of, Matrix.mul_apply, Fin.sum_univ_two,
      mul_assoc, mul_left_comm, mul_comm]

/-- The alternating Artin crossing induces this recurrence on the dihedral labels. -/
def labelCross {U : Type*} [CommGroup U] {p : ℕ} (i : ℕ) (A : Fin p → U) : Fin p → U :=
  if h : i + 1 < p then
    let l : Fin p := ⟨i, Nat.lt_trans (Nat.lt_succ_self i) h⟩
    let r : Fin p := ⟨i + 1, h⟩
    let a := A l
    let b := A r
    fun j =>
      if i % 2 = 0 then
        if j = l then a * a * b⁻¹ else if j = r then a else A j
      else
        if j = l then b else if j = r then b * b * a⁻¹ else A j
  else A

theorem crossing_dihedral {p : ℕ} (i : ℕ) (A : Fin p → ℂˣ) :
    crossing i (fun j => dihedral (A j)) = fun j => dihedral (labelCross i A j) := by
  funext j
  unfold crossing labelCross
  split
  · rename_i h
    simp only [dif_pos h]
    split_ifs <;> simp only [dihedral_positive, dihedral_negative]
  · rename_i h
    simp only [dif_neg h]

theorem fold_dihedral {p : ℕ} (s : List ℕ) (A : Fin p → ℂˣ) :
    s.foldl (fun tuple i => crossing i tuple) (fun j => dihedral (A j)) =
      fun j => dihedral (s.foldl (fun tuple i => labelCross i tuple) A j) := by
  induction s generalizing A with
  | nil => rfl
  | cons i s ih =>
    simp only [List.foldl_cons, crossing_dihedral]
    exact ih _

def labelWord {U : Type*} [CommGroup U] {p : ℕ} (A : Fin p → U) : Fin p → U :=
  (List.range (p - 1)).foldl (fun tuple i => labelCross i tuple) A

theorem labelCross_map {U W : Type*} [CommGroup U] [CommGroup W] {p : ℕ}
    (f : U →* W) (i : ℕ) (A : Fin p → U) :
    labelCross i (fun j => f (A j)) = fun j => f (labelCross i A j) := by
  funext j
  unfold labelCross
  split
  · rename_i h
    simp only [dif_pos h]
    split_ifs <;> simp only [map_mul, map_inv]
  · rename_i h
    simp only [dif_neg h]

theorem fold_label_map {U W : Type*} [CommGroup U] [CommGroup W] {p : ℕ}
    (f : U →* W) (s : List ℕ) (A : Fin p → U) :
    s.foldl (fun tuple i => labelCross i tuple) (fun j => f (A j)) =
      fun j => f (s.foldl (fun tuple i => labelCross i tuple) A j) := by
  induction s generalizing A with
  | nil => rfl
  | cons i s ih =>
    simp only [List.foldl_cons, labelCross_map]
    exact ih _

theorem iterate_label_map {U W : Type*} [CommGroup U] [CommGroup W] {p : ℕ}
    (f : U →* W) (q : ℕ) (A : Fin p → U) :
    (labelWord^[q]) (fun j => f (A j)) = fun j => f ((labelWord^[q]) A j) := by
  induction q generalizing A with
  | zero => rfl
  | succ q ih =>
    simp only [Function.iterate_succ_apply]
    rw [show labelWord (fun j => f (A j)) =
        (fun j => f (labelWord A j)) from fold_label_map f _ _]
    exact ih _

theorem iterate_dihedral {p : ℕ} (q : ℕ) (A : Fin p → ℂˣ) :
    (alternatingWord^[q]) (fun j => dihedral (A j)) =
      fun j => dihedral ((labelWord^[q]) A j) := by
  induction q generalizing A with
  | zero => rfl
  | succ q ih =>
    simp only [Function.iterate_succ_apply]
    rw [show alternatingWord (fun j => dihedral (A j)) =
        (fun j => dihedral (labelWord A j)) from fold_dihedral _ _]
    exact ih _

/-- A periodic label tuple is a representation of the closed alternating braid. -/
def periodicRep {p q : ℕ} (A : Fin p → ℂˣ) (h : (labelWord^[q]) A = A) : RepPoints p q :=
  ⟨fun j => dihedral (A j), fun j => dihedral_det (A j), by rw [iterate_dihedral, h]⟩

noncomputable def zmodUnit (n : ℕ) [NeZero n] : Multiplicative (ZMod n) →* ℂˣ :=
  Circle.toUnits.comp (ZMod.toCircle (N := n)).toMonoidHom

theorem zmodUnit_injective (n : ℕ) [NeZero n] : Function.Injective (zmodUnit n) := by
  intro a b h
  apply Multiplicative.toAdd.injective
  apply ZMod.injective_toCircle
  apply Subtype.ext
  exact congrArg Units.val h

/-- A periodic Fox coloring of any cyclic modulus constructs a genuine
representation point in the exact Artin fixed-point model. -/
noncomputable def coloringRep {n p q : ℕ} [NeZero n]
    (A : Fin p → Multiplicative (ZMod n)) (h : (labelWord^[q]) A = A) : RepPoints p q :=
  periodicRep (fun j => zmodUnit n (A j)) (by rw [iterate_label_map, h])

def foxColoringThree : Fin 3 → Multiplicative (ZMod 11) :=
  fun j => Multiplicative.ofAdd (if j.val = 1 then 1 else 0)

theorem foxColoringThree_period : (labelWord^[5]) foxColoringThree = foxColoringThree := by
  decide +kernel

noncomputable def explicitThreeFive : RepPoints 3 5 :=
  coloringRep foxColoringThree foxColoringThree_period

theorem eigen_relation (u : ℂˣ) (z : Fin 2 → ℂ) (a : ℂ)
    (h : (dihedral u) *ᵥ z = a • z) :
    (u : ℂ) ^ 2 * z 1 ^ 2 = -(z 0 ^ 2) := by
  have h0 : (u : ℂ) * z 1 = a * z 0 := by
    simpa [dihedral, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
  have h1 : -(↑(u⁻¹) : ℂ) * z 0 = a * z 1 := by
    simpa [dihedral, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1
  have hc : (u : ℂ) * z 1 ^ 2 = -(↑(u⁻¹) : ℂ) * z 0 ^ 2 := by
    calc
      _ = (a * z 0) * z 1 := by rw [pow_two, ← mul_assoc, h0]
      _ = (a * z 1) * z 0 := by ring
      _ = _ := by rw [← h1]; ring
  calc
    _ = (u : ℂ) * ((u : ℂ) * z 1 ^ 2) := by ring
    _ = _ := by rw [hc, ← mul_assoc, mul_neg, u.mul_inv, neg_one_mul]

/-- Two unequal squared labels rule out a shared one-dimensional invariant
subspace, witnessed here by the absence of a common nonzero eigenvector. -/
theorem no_common_eigenvector (u v : ℂˣ) (huv : (u : ℂ) ^ 2 ≠ (v : ℂ) ^ 2)
    (z : Fin 2 → ℂ) (hz : z ≠ 0) (a b : ℂ) :
    ¬ ((dihedral u) *ᵥ z = a • z ∧ (dihedral v) *ᵥ z = b • z) := by
  rintro ⟨hu, hv⟩
  have hzu := eigen_relation u z a hu
  have hzv := eigen_relation v z b hv
  have hz1 : z 1 ≠ 0 := by
    intro hz1
    have hz0 : z 0 = 0 := by simpa [hz1] using hzu
    apply hz
    funext i
    fin_cases i <;> assumption
  exact huv (mul_right_cancel₀ (pow_ne_zero _ hz1) (hzu.trans hzv.symm))

theorem coloringRep_no_shared_eigenvector {n p q : ℕ} [NeZero n]
    (A : Fin p → Multiplicative (ZMod n)) (h : (labelWord^[q]) A = A)
    (i j : Fin p) (hij : A i ^ 2 ≠ A j ^ 2) (z : Fin 2 → ℂ) (hz : z ≠ 0) :
    ¬ ∃ c : Fin p → ℂ, ∀ k, (coloringRep A h).val k *ᵥ z = c k • z := by
  rintro ⟨c, hc⟩
  have hne : (zmodUnit n (A i) : ℂ) ^ 2 ≠ (zmodUnit n (A j) : ℂ) ^ 2 := by
    intro hh
    apply hij
    apply zmodUnit_injective n
    apply Units.ext
    simpa [pow_two] using hh
  exact no_common_eigenvector _ _ hne z hz _ _ ⟨hc i, hc j⟩

theorem explicitThreeFive_no_shared_eigenvector (z : Fin 2 → ℂ) (hz : z ≠ 0) :
    ¬ ∃ c : Fin 3 → ℂ, ∀ k, explicitThreeFive.val k *ᵥ z = c k • z :=
  coloringRep_no_shared_eigenvector foxColoringThree foxColoringThree_period 0 1
    (by decide +kernel) z hz

end OMA.S_arxiv_2602_00976



namespace TurkArtinAction

open OMA.S_arxiv_2602_00976

/-- Apply the positive block, then the negative block, to the unit labels. -/
def groupedLabels {U : Type*} [CommGroup U] (m : ℕ) (A : Fin (2*m+1) → U) :
    Fin (2*m+1) → U :=
  (evenCrossings m ++ oddCrossings m).foldl (fun a i ↦ labelCross i a) A

/-- Reverse the labels, apply the negative block, then apply the grouped action r times. -/
def halfLabels {U : Type*} [CommGroup U] (m r : ℕ) (A : Fin (2*m+1) → U) :
    Fin (2*m+1) → U :=
  (groupedLabels m)^[r] ((oddCrossings m).foldl (fun a i ↦ labelCross i a) (fun j ↦ A j.rev))

end TurkArtinAction



namespace TurkArtinAction

variable {I H : Type*} [Group H]

def reversal (H : Type*) [Group H] (p : ℕ) : Equiv.Perm (Fin p → H) where
  toFun A j := (A j.rev)⁻¹
  invFun A j := (A j.rev)⁻¹
  left_inv A := by funext j; simp
  right_inv A := by funext j; simp

@[simp] theorem reversal_apply {p : ℕ} (A : Fin p → H) (j : Fin p) :
    reversal H p A j = (A j.rev)⁻¹ := rfl

@[simp] theorem reversal_sq (p : ℕ) : reversal H p * reversal H p = 1 := by
  ext A j
  simp [reversal]

theorem reversal_act {p : ℕ} (b : Bool) (l r : Fin p) (hlr : l ≠ r) (A : Fin p → H) :
    reversal H p (act b l r (reversal H p A)) = act (!b) r.rev l.rev A := by
  funext j
  have hl : j.rev = l ↔ j = l.rev := by
    constructor <;> intro h <;> simpa using congrArg Fin.rev h
  have hr : j.rev = r ↔ j = r.rev := by
    constructor <;> intro h <;> simpa using congrArg Fin.rev h
  cases b <;> by_cases h₁ : j = l.rev <;> by_cases h₂ : j = r.rev <;>
    simp [act, hl, hr, h₁, h₂, hlr, hlr.symm] <;> group

private theorem reversal_generator (m i : ℕ) (hi : i + 1 < 2*m+1) :
    reversal H (2*m+1) * generator H (2*m+1) i * reversal H (2*m+1) =
      generator H (2*m+1) (2*m-1-i) := by
  let p := 2*m+1
  let j := 2*m-1-i
  have hj : j+1 < p := by dsimp [j,p]; omega
  let l : Fin p := ⟨i, by dsimp [p]; omega⟩
  let r : Fin p := ⟨i+1, hi⟩
  let l' : Fin p := ⟨j, by omega⟩
  let r' : Fin p := ⟨j+1, hj⟩
  have hlr : l ≠ r := by intro h; have hv := congrArg Fin.val h; dsimp [l,r] at hv; omega
  have hl : l.rev = r' := by apply Fin.ext; simp [Fin.rev, l,r',p,j]; omega
  have hr : r.rev = l' := by apply Fin.ext; simp [Fin.rev, r,l',p,j]; omega
  have hpar : (!(decide (i % 2 = 0))) = decide (j % 2 = 0) := by
    by_cases h : i % 2 = 0
    · have h' : j % 2 ≠ 0 := by dsimp [j]; omega
      simp [h,h']
    · have h' : j % 2 = 0 := by dsimp [j]; omega
      simp [h,h']
  change _ = generator H p j
  apply Equiv.ext
  intro A
  simp only [Equiv.Perm.mul_apply, generator, dif_pos hi, dif_pos hj, pairPerm,
    Equiv.coe_fn_mk]
  change reversal H p (act (decide (i % 2 = 0)) l r (reversal H p A)) =
    act (decide (j % 2 = 0)) l' r' A
  rw [reversal_act _ _ _ hlr, hl, hr, hpar]

private theorem map_reflect_even (m : ℕ) :
    (evenCrossings m).map (fun i ↦ 2*m-1-i) = (oddCrossings m).reverse := by
  apply List.ext_getElem
  · simp [evenCrossings,oddCrossings]
  · intro i h₁ h₂
    have hi : i < m := by simpa [evenCrossings] using h₁
    simp only [evenCrossings, oddCrossings, List.getElem_map, List.getElem_reverse,
      List.length_map, List.length_range, List.getElem_range]
    omega

private theorem odd_generator_pairwise (m : ℕ) :
    ((oddCrossings m).map fun i ↦ MulOpposite.op (generator H (2*m+1) i)).Pairwise Commute := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [oddCrossings, List.getElem_map, List.getElem_range]
  exact congrArg MulOpposite.op (generator_commute H (2*m+1) (2*i+1) (2*j+1) (by omega)).symm.eq

theorem reversal_even_exchange (m : ℕ) :
    reversal H (2*m+1) * evenPerm H m * reversal H (2*m+1) = oddPerm H m := by
  let τ := reversal H (2*m+1)
  have htInv : τ⁻¹ = τ := inv_eq_of_mul_eq_one_right (reversal_sq (H := H) _)
  let F := (MulAut.conj (MulOpposite.op τ)).toMonoidHom
  have hgen (i : ℕ) (hi : i ∈ evenCrossings m) :
      F (MulOpposite.op (generator H (2*m+1) i)) =
        MulOpposite.op (generator H (2*m+1) (2*m-1-i)) := by
    apply MulOpposite.unop_injective
    have hvalid : i+1 < 2*m+1 := by
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      have := List.mem_range.mp hj
      omega
    change τ⁻¹ * generator H (2*m+1) i * τ = _
    rw [htInv]
    exact reversal_generator m i hvalid
  have hword : F (actionWord H (2*m+1) (evenCrossings m)) =
      actionWord H (2*m+1) (oddCrossings m) := by
    unfold actionWord
    rw [map_list_prod, List.map_map]
    have hlist : (evenCrossings m).map
        (F ∘ (fun i ↦ MulOpposite.op (generator H (2*m+1) i))) =
        ((evenCrossings m).map (fun i ↦ 2*m-1-i)).map
          (fun i ↦ MulOpposite.op (generator H (2*m+1) i)) := by
      rw [List.map_map]
      exact List.map_congr_left hgen
    rw [hlist, map_reflect_even, List.map_reverse]
    symm
    exact (List.reverse_perm _).symm.prod_eq' (odd_generator_pairwise (H := H) m)
  have hc := congrArg MulOpposite.unop hword
  change τ⁻¹ * evenPerm H m * τ = oddPerm H m at hc
  simpa only [htInv] using hc

theorem reversal_odd_exchange (m : ℕ) :
    reversal H (2*m+1) * oddPerm H m * reversal H (2*m+1) = evenPerm H m := by
  have hs := reversal_sq (H := H) (2*m+1)
  conv_lhs => rw [← reversal_even_exchange (H := H) m]
  calc
    _ = (reversal H (2*m+1) * reversal H (2*m+1)) * evenPerm H m *
        (reversal H (2*m+1) * reversal H (2*m+1)) := by simp only [mul_assoc]
    _ = _ := by rw [hs, one_mul, mul_one]

def halfPerm (H : Type*) [Group H] (m r : ℕ) : Equiv.Perm (Fin (2*m+1) → H) :=
  groupedPerm H m ^ r * oddPerm H m * reversal H (2*m+1)

theorem halfPerm_square (m r : ℕ) :
    halfPerm H m r ^ 2 = groupedPerm H m ^ (2*r+1) := by
  let A := oddPerm H m
  let B := evenPerm H m
  let τ := reversal H (2*m+1)
  have hτ : τ * τ = 1 := reversal_sq _
  have hA : τ * A * τ = B := reversal_odd_exchange m
  have hB : τ * B * τ = A := reversal_even_exchange m
  have hsA : SemiconjBy τ A B := by
    change τ*A = B*τ
    rw [← hA, mul_assoc (τ*A), hτ, mul_one]
  have hsB : SemiconjBy τ B A := by
    change τ*B = A*τ
    rw [← hB, mul_assoc (τ*B), hτ, mul_one]
  have hs : SemiconjBy τ (A*B) (B*A) := hsA.mul_right hsB
  have hs' : SemiconjBy A (B*A) (A*B) := by change _ = _; simp [mul_assoc]
  change ((A*B)^r*A*τ)^2 = (A*B)^(2*r+1)
  calc
    _ = (A*B)^r*A*(τ*(A*B)^r)*A*τ := by simp [pow_two,mul_assoc]
    _ = (A*B)^r*(A*(B*A)^r)*(τ*A*τ) := by rw [(hs.pow_right r).eq]; simp [mul_assoc]
    _ = (A*B)^r*((A*B)^r*A)*B := by rw [(hs'.pow_right r).eq, hA]
    _ = (A*B)^(r+r+1) := by rw [pow_succ,pow_add]; simp [mul_assoc]
    _ = _ := by congr 1 <;> omega

/-- Ordered product of all the meridians of a tuple. -/
def tupleProduct {p : ℕ} (A : Fin p → H) : H := (List.ofFn A).prod

omit [Group H] in
private theorem split_at_pair {p : ℕ} (A : Fin p → H) (i : ℕ) (hi : i+1 < p) :
    List.ofFn A = (List.ofFn A).take i ++
      [A ⟨i,by omega⟩, A ⟨i+1,hi⟩] ++ (List.ofFn A).drop (i+2) := by
  calc
    _ = (List.ofFn A).take i ++ (List.ofFn A).drop i := (List.take_append_drop i _).symm
    _ = _ := by
      rw [List.drop_eq_getElem_cons (show i < (List.ofFn A).length by simp; omega),
        List.drop_eq_getElem_cons (show i+1 < (List.ofFn A).length by simp [hi])]
      simp [List.getElem_ofFn, List.append_assoc]

private theorem product_adjacent_congr {p : ℕ} (A B : Fin p → H) (i : ℕ)
    (hi : i+1 < p)
    (h : ∀ j : Fin p, j.val ≠ i → j.val ≠ i+1 → A j = B j)
    (hpair : A ⟨i,by omega⟩ * A ⟨i+1,hi⟩ =
      B ⟨i,by omega⟩ * B ⟨i+1,hi⟩) :
    tupleProduct A = tupleProduct B := by
  have hp : (List.ofFn A).take i = (List.ofFn B).take i := by
    apply List.ext_getElem
    · simp
    · intro j hjA hjB
      have hj : j < i := (Nat.lt_min.mp (by simpa using hjA)).1
      simp only [List.getElem_take, List.getElem_ofFn]
      apply h <;> change j ≠ _ <;> omega
  have ht : (List.ofFn A).drop (i+2) = (List.ofFn B).drop (i+2) := by
    apply List.ext_getElem
    · simp
    · intro j hjA hjB
      simp only [List.getElem_drop, List.getElem_ofFn]
      apply h <;> simp <;> omega
  unfold tupleProduct
  rw [split_at_pair A i hi, split_at_pair B i hi, hp, ht]
  simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, hpair]

theorem tupleProduct_generator {p : ℕ} (i : ℕ) (A : Fin p → H) :
    tupleProduct (generator H p i A) = tupleProduct A := by
  unfold generator
  split_ifs with hi
  · let l : Fin p := ⟨i,by omega⟩
    let r : Fin p := ⟨i+1,hi⟩
    have hlr : l ≠ r := by intro h; have hv := congrArg Fin.val h; change i = i+1 at hv; omega
    change tupleProduct (act (decide (i % 2 = 0)) l r A) = tupleProduct A
    apply product_adjacent_congr _ _ i hi
    · intro j hjl hjr
      have hl : j ≠ l := fun h ↦ hjl (congrArg Fin.val h)
      have hr : j ≠ r := fun h ↦ hjr (congrArg Fin.val h)
      simp [act,hl,hr]
    · change act (decide (i % 2 = 0)) l r A l * act (decide (i % 2 = 0)) l r A r = _
      by_cases hp : i % 2 = 0 <;> simp [act,hp,hlr.symm] <;> group <;> simp [l,r,Nat.add_comm]
  · rfl

theorem tupleProduct_actionWord {p : ℕ} (word : List ℕ) (A : Fin p → H) :
    tupleProduct ((actionWord H p word).unop A) = tupleProduct A := by
  rw [actionWord_fold]
  induction word generalizing A with
  | nil => rfl
  | cons i word ih => simp [List.foldl_cons,ih,tupleProduct_generator]

theorem tupleProduct_reversal {p : ℕ} (A : Fin p → H) :
    tupleProduct (reversal H p A) = (tupleProduct A)⁻¹ := by
  have hrev : List.ofFn (fun i ↦ A i.rev) = (List.ofFn A).reverse := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_ofFn,List.getElem_reverse,List.length_ofFn]
      congr 1
      apply Fin.ext
      simp [Fin.rev]
      omega
  have hf : List.ofFn (reversal H p A) = (List.ofFn (fun i ↦ A i.rev)).map Inv.inv := by
    change List.ofFn (fun i : Fin p ↦ (A i.rev)⁻¹) = _
    exact List.ofFn_comp' _ _
  unfold tupleProduct
  rw [hf, hrev, List.map_reverse, List.prod_reverse_noncomm]
  simp [List.map_map, Function.comp_def]

theorem tupleProduct_grouped {m : ℕ} (A : Fin (2*m+1) → H) :
    tupleProduct (groupedPerm H m A) = tupleProduct A := by
  rw [groupedPerm_eq_unop, tupleProduct_actionWord]

theorem tupleProduct_grouped_pow {m : ℕ} (n : ℕ) (A : Fin (2*m+1) → H) :
    tupleProduct ((groupedPerm H m ^ n) A) = tupleProduct A := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih => simp [pow_succ, Equiv.Perm.mul_apply, ih, tupleProduct_grouped]

theorem tupleProduct_half {m : ℕ} (r : ℕ) (A : Fin (2*m+1) → H) :
    tupleProduct (halfPerm H m r A) = (tupleProduct A)⁻¹ := by
  simp only [halfPerm, Equiv.Perm.mul_apply, tupleProduct_grouped_pow,
    oddPerm, tupleProduct_actionWord, tupleProduct_reversal]

def mapTuple {K : Type*} [Group K] {p : ℕ} (f : H →* K) (A : Fin p → H) :
    Fin p → K := fun i ↦ f (A i)

theorem mapTuple_act {K : Type*} [Group K] {p : ℕ} (f : H →* K)
    (b : Bool) (l r : Fin p) (A : Fin p → H) :
    mapTuple f (act b l r A) = act b l r (mapTuple f A) := by
  funext i
  cases b <;> unfold mapTuple act <;> split_ifs <;> simp

theorem mapTuple_generator {K : Type*} [Group K] {p : ℕ} (f : H →* K)
    (i : ℕ) (A : Fin p → H) :
    mapTuple f (generator H p i A) = generator K p i (mapTuple f A) := by
  unfold generator
  split_ifs
  · exact mapTuple_act f _ _ _ A
  · rfl

theorem mapTuple_actionWord {K : Type*} [Group K] {p : ℕ} (f : H →* K)
    (word : List ℕ) (A : Fin p → H) :
    mapTuple f ((actionWord H p word).unop A) = (actionWord K p word).unop (mapTuple f A) := by
  simp only [actionWord_fold]
  induction word generalizing A with
  | nil => rfl
  | cons i rest ih => simp [List.foldl_cons, ih, mapTuple_generator]

theorem mapTuple_grouped_pow {K : Type*} [Group K] {m : ℕ} (f : H →* K)
    (r : ℕ) (A : Fin (2*m+1) → H) :
    mapTuple f ((groupedPerm H m ^ r) A) = (groupedPerm K m ^ r) (mapTuple f A) := by
  induction r generalizing A with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ, pow_succ]
    simp only [Equiv.Perm.mul_apply]
    rw [ih]
    have he : mapTuple f (groupedPerm H m A) = groupedPerm K m (mapTuple f A) := by
      rw [groupedPerm_eq_unop, groupedPerm_eq_unop]
      exact mapTuple_actionWord f _ A
    rw [he]

theorem mapTuple_reversal {K : Type*} [Group K] {p : ℕ} (f : H →* K) (A : Fin p → H) :
    mapTuple f (reversal H p A) = reversal K p (mapTuple f A) := by
  funext i
  simp [mapTuple]

theorem mapTuple_half {K : Type*} [Group K] {m : ℕ} (f : H →* K) (r : ℕ)
    (A : Fin (2*m+1) → H) :
    mapTuple f (halfPerm H m r A) = halfPerm K m r (mapTuple f A) := by
  simp only [halfPerm, Equiv.Perm.mul_apply, mapTuple_grouped_pow, oddPerm,
    mapTuple_actionWord, mapTuple_reversal]

theorem tupleProduct_mapTuple {K : Type*} [Group K] {p : ℕ} (f : H →* K) (A : Fin p → H) :
    tupleProduct (mapTuple f A) = f (tupleProduct A) := by
  unfold tupleProduct mapTuple
  rw [List.ofFn_comp', map_list_prod]

open OMA.S_arxiv_2602_00976

theorem trace_sl_inv (A : SL₂) : (A⁻¹).val.trace = A.val.trace := by
  change A.val.adjugate.trace = A.val.trace
  rw [Matrix.adjugate_fin_two, Matrix.trace_fin_two_of, Matrix.trace_fin_two]
  exact add_comm _ _

theorem trace_sl_conj (A B : SL₂) : (A*B*A⁻¹).val.trace = B.val.trace := by
  change (A.val * B.val * (A⁻¹).val).trace = _
  rw [Matrix.trace_mul_cycle]
  change (A⁻¹*A*B).val.trace = _
  simp

def CommonTrace {p : ℕ} (A : Fin p → SL₂) (t : ℂ) : Prop := ∀ i, (A i).val.trace = t

theorem commonTrace_act {p : ℕ} (b : Bool) (l r : Fin p) (A : Fin p → SL₂)
    (t : ℂ) (h : CommonTrace A t) : CommonTrace (act b l r A) t := by
  intro i
  have hneg := trace_sl_conj (A r)⁻¹ (A l)
  rw [inv_inv] at hneg
  have htrace (j : Fin p) : (A j).val.trace = t := h j
  have hlaw : ((A l).val * (A r).val * (A l).val.adjugate).trace = t :=
    (trace_sl_conj (A l) (A r)).trans (htrace r)
  have hrlaw : ((A r).val.adjugate * (A l).val * (A r).val).trace = t :=
    hneg.trans (htrace l)
  unfold act
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
    split_ifs <;> simp [hlaw,hrlaw,htrace]

theorem commonTrace_generator {p : ℕ} (i : ℕ) (A : Fin p → SL₂) (t : ℂ)
    (h : CommonTrace A t) : CommonTrace (generator SL₂ p i A) t := by
  unfold generator
  split_ifs
  · exact commonTrace_act _ _ _ _ _ h
  · exact h

theorem commonTrace_actionWord {p : ℕ} (word : List ℕ) (A : Fin p → SL₂) (t : ℂ)
    (h : CommonTrace A t) : CommonTrace ((actionWord SL₂ p word).unop A) t := by
  rw [actionWord_fold]
  induction word generalizing A with
  | nil => exact h
  | cons i word ih => exact ih _ (commonTrace_generator i A t h)

theorem commonTrace_grouped_pow {m : ℕ} (r : ℕ) (A : Fin (2*m+1) → SL₂) (t : ℂ)
    (h : CommonTrace A t) : CommonTrace ((groupedPerm SL₂ m ^ r) A) t := by
  induction r generalizing A with
  | zero => exact h
  | succ r ih =>
    rw [pow_succ, Equiv.Perm.mul_apply]
    apply ih
    rw [groupedPerm_eq_unop]
    exact commonTrace_actionWord _ _ _ h

theorem commonTrace_half {m : ℕ} (r : ℕ) (A : Fin (2*m+1) → SL₂) (t : ℂ)
    (h : CommonTrace A t) : CommonTrace (halfPerm SL₂ m r A) t := by
  unfold halfPerm
  simp only [Equiv.Perm.mul_apply]
  apply commonTrace_grouped_pow
  change CommonTrace ((actionWord SL₂ (2*m+1) (oddCrossings m)).unop
    (reversal SL₂ (2*m+1) A)) t
  apply commonTrace_actionWord
  intro i
  change ((A i.rev)⁻¹).val.trace = t
  exact (trace_sl_inv _).trans (h i.rev)

noncomputable def diagonalTwist : SL₂ :=
  ⟨!![Complex.I, 0; 0, -Complex.I], by
    simp [Matrix.det_fin_two, Complex.I_mul_I]⟩

theorem diagonalTwist_square_val :
    (diagonalTwist * diagonalTwist).val = -(1 : Mat2) := by
  change (!![Complex.I, 0; 0, -Complex.I] : Mat2) * !![Complex.I, 0; 0, -Complex.I] = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I, Matrix.one_apply]

noncomputable def twistedHalf (m r : ℕ) (A : Fin (2*m+1) → SL₂) : Fin (2*m+1) → SL₂ :=
  mapTuple (MulAut.conj diagonalTwist).toMonoidHom (halfPerm SL₂ m r A)

private theorem diagonalTwistTwice (X : SL₂) :
    MulAut.conj diagonalTwist (MulAut.conj diagonalTwist X) = X := by
  have hc : Commute (diagonalTwist * diagonalTwist) X := by
    apply Subtype.ext
    change (diagonalTwist * diagonalTwist).val * X.val =
      X.val * (diagonalTwist * diagonalTwist).val
    rw [diagonalTwist_square_val]
    simp
  simp only [MulAut.conj_apply]
  calc
    _ = (diagonalTwist * diagonalTwist) * X * (diagonalTwist * diagonalTwist)⁻¹ := by group
    _ = X := by rw [hc.eq, mul_assoc, mul_inv_cancel, mul_one]

theorem twistedHalf_twice (m r : ℕ) (A : Fin (2*m+1) → SL₂) :
    twistedHalf m r (twistedHalf m r A) = (groupedPerm SL₂ m ^ (2*r+1)) A := by
  unfold twistedHalf
  rw [← mapTuple_half]
  let B := halfPerm SL₂ m r (halfPerm SL₂ m r A)
  have h : mapTuple (MulAut.conj diagonalTwist).toMonoidHom
      (mapTuple (MulAut.conj diagonalTwist).toMonoidHom B) = B := by
    funext i
    exact diagonalTwistTwice (B i)
  rw [show halfPerm SL₂ m r (halfPerm SL₂ m r A) = B from rfl, h]
  change (halfPerm SL₂ m r ^ 2) A = _
  rw [halfPerm_square]

theorem fixed_twistedHalf_is_grouped (m r : ℕ) (A : Fin (2*m+1) → SL₂)
    (h : twistedHalf m r A = A) : (groupedPerm SL₂ m ^ (2*r+1)) A = A := by
  exact (twistedHalf_twice m r A).symm.trans ((congrArg (twistedHalf m r) h).trans h)

theorem tupleProduct_twistedHalf (m r : ℕ) (A : Fin (2*m+1) → SL₂) :
    tupleProduct (twistedHalf m r A) =
      diagonalTwist * (tupleProduct A)⁻¹ * diagonalTwist⁻¹ := by
  rw [twistedHalf, tupleProduct_mapTuple, tupleProduct_half] <;> rfl

theorem commonTrace_twistedHalf (m r : ℕ) (A : Fin (2*m+1) → SL₂) (t : ℂ)
    (h : CommonTrace A t) : CommonTrace (twistedHalf m r A) t := by
  intro i
  change (diagonalTwist * (halfPerm SL₂ m r A i) * diagonalTwist⁻¹).val.trace = t
  rw [trace_sl_conj]
  exact commonTrace_half r A t h i

end TurkArtinAction




namespace TurkArtinAction

open OMA.S_arxiv_2602_00976

private theorem freeGroup_has_list {α : Type*} (g : FreeGroup α) :
    ∃ w : List (α × Bool), FreeGroup.mk w = g := by
  obtain ⟨w⟩ := g
  exact ⟨w,rfl⟩

private def halfFreeWords (m r : ℕ) (j : Fin (2*m+1)) : FreeGroup (Fin (2*m+1)) :=
  halfPerm (FreeGroup (Fin (2*m+1))) m r FreeGroup.of j

private def inverseFlag {α : Type*} (a : α × Bool) : α × Bool := (a.1, !a.2)

private theorem inverseFlag_twice {α : Type*} : (@inverseFlag α) ∘ inverseFlag = id := by
  funext a
  obtain ⟨i,b⟩ := a
  cases b <;> rfl

def signedWordFreeGroup {α : Type*} (w : List (α × Bool)) : FreeGroup α :=
  FreeGroup.mk (w.map inverseFlag)

theorem signedWordFreeGroup_surjective (α : Type*) :
    Function.Surjective (@signedWordFreeGroup α) := by
  intro g
  obtain ⟨w,hw⟩ := freeGroup_has_list g
  refine ⟨w.map inverseFlag,?_⟩
  unfold signedWordFreeGroup
  rw [List.map_map, inverseFlag_twice, List.map_id, hw]

theorem signedWordFreeGroup_matrix_eval {α : Type*} (A : α → SL₂) (w : List (α × Bool)) :
    (FreeGroup.lift A (signedWordFreeGroup w)).val =
      (w.map (fun l ↦ if l.2 then (A l.1).val.adjugate else (A l.1).val)).prod := by
  let valHom : SL₂ →* Mat2 :=
    { toFun := Subtype.val, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  change valHom (FreeGroup.lift A (FreeGroup.mk (w.map inverseFlag))) = _
  rw [FreeGroup.lift_mk, map_list_prod, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨i,b⟩ _
  cases b <;> rfl

/-- Words for the un-twisted half action, using the frozen true-is-inverse convention. -/
noncomputable def halfWords (m r : ℕ) (j : Fin (2*m+1)) : List (Fin (2*m+1) × Bool) :=
  Classical.choose (signedWordFreeGroup_surjective _ (halfFreeWords m r j))

private theorem mk_halfWords (m r : ℕ) (j : Fin (2*m+1)) :
    signedWordFreeGroup (halfWords m r j) = halfFreeWords m r j :=
  Classical.choose_spec (signedWordFreeGroup_surjective _ (halfFreeWords m r j))

theorem halfWord_eval {H : Type*} [Group H] (m r : ℕ)
    (A : Fin (2*m+1) → H) (j : Fin (2*m+1)) :
    halfPerm H m r A j = FreeGroup.lift A (signedWordFreeGroup (halfWords m r j)) := by
  rw [mk_halfWords]
  have he := congrFun (mapTuple_half (FreeGroup.lift A) r FreeGroup.of) j
  have hA : mapTuple (FreeGroup.lift A) FreeGroup.of = A := by funext i; simp [mapTuple]
  rw [hA] at he
  exact he.symm

theorem halfWord_matrix_eval (m r : ℕ) (A : Fin (2*m+1) → SL₂) (j : Fin (2*m+1)) :
    (halfPerm SL₂ m r A j).val =
      ((halfWords m r j).map (fun l ↦ if l.2 then (A l.1).val.adjugate else (A l.1).val)).prod := by
  rw [halfWord_eval, signedWordFreeGroup_matrix_eval]

private theorem diagonalTwist_inverse_val :
    (diagonalTwist⁻¹).val = (!![-Complex.I,0;0,Complex.I] : Mat2) := by
  change (!![Complex.I,0;0,-Complex.I] : Mat2).adjugate = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two_of]

/-- The complex matrix conjugation in the half action flips both off-diagonal entries. -/
theorem diagonalTwist_conj_val (X : SL₂) :
    (diagonalTwist*X*diagonalTwist⁻¹).val =
      !![X.val 0 0, -X.val 0 1; -X.val 1 0, X.val 1 1] := by
  change (!![Complex.I,0;0,-Complex.I] : Mat2)*X.val*(diagonalTwist⁻¹).val = _
  rw [diagonalTwist_inverse_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  all_goals first
    | linear_combination (-X.val 0 0) * Complex.I_mul_I
    | linear_combination X.val 0 1 * Complex.I_mul_I
    | linear_combination X.val 1 0 * Complex.I_mul_I
    | linear_combination (-X.val 1 1) * Complex.I_mul_I

/-- The reversed meridian product, after diagonal twist, swaps its two diagonal entries. -/
theorem diagonalTwist_conj_inverse_val (X : SL₂) :
    (diagonalTwist*X⁻¹*diagonalTwist⁻¹).val =
      !![X.val 1 1, X.val 0 1; X.val 1 0, X.val 0 0] := by
  rw [diagonalTwist_conj_val]
  change !![X.val.adjugate 0 0, -(X.val.adjugate 0 1);
    -(X.val.adjugate 1 0), X.val.adjugate 1 1] = _
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end TurkArtinAction




namespace TurkArtinAction

open OMA.S_arxiv_2602_00976

def dihedralSL (u : ℂˣ) : SL₂ := ⟨dihedral u,dihedral_det u⟩

def dihedralTuple {p : ℕ} (A : Fin p → ℂˣ) : Fin p → SL₂ := fun i ↦ dihedralSL (A i)

theorem dihedral_actionWord {p : ℕ} (word : List ℕ) (A : Fin p → ℂˣ) :
    (actionWord SL₂ p word).unop (dihedralTuple A) =
      dihedralTuple (word.foldl (fun a i ↦ labelCross i a) A) := by
  apply tupleValues_injective p
  rw [actionWord_fold]
  exact (fold_matrix_crossing word (dihedralTuple A)).symm.trans (fold_dihedral word A)

theorem dihedral_grouped (m : ℕ) (A : Fin (2*m+1) → ℂˣ) :
    groupedPerm SL₂ m (dihedralTuple A) = dihedralTuple (groupedLabels m A) := by
  rw [groupedPerm_eq_unop]
  exact dihedral_actionWord _ _

theorem dihedral_grouped_pow (m r : ℕ) (A : Fin (2*m+1) → ℂˣ) :
    (groupedPerm SL₂ m ^ r) (dihedralTuple A) = dihedralTuple ((groupedLabels m)^[r] A) := by
  have h : Function.Semiconj dihedralTuple (groupedLabels m) (groupedPerm SL₂ m) :=
    fun a ↦ (dihedral_grouped m a).symm
  exact (h.iterate_right r A).symm

theorem diagonalTwist_dihedral_inv (u : ℂˣ) :
    diagonalTwist * (dihedralSL u)⁻¹ * diagonalTwist⁻¹ = dihedralSL u := by
  apply Subtype.ext
  rw [diagonalTwist_conj_inverse_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dihedralSL,dihedral]

theorem twistedHalf_dihedral (m r : ℕ) (A : Fin (2*m+1) → ℂˣ) :
    twistedHalf m r (dihedralTuple A) = dihedralTuple (halfLabels m r A) := by
  unfold twistedHalf halfPerm
  simp only [Equiv.Perm.mul_apply, mapTuple_grouped_pow, oddPerm, mapTuple_actionWord]
  have h : mapTuple (MulAut.conj diagonalTwist).toMonoidHom
      (reversal SL₂ (2*m+1) (dihedralTuple A)) = dihedralTuple (fun j ↦ A j.rev) := by
    funext j
    exact diagonalTwist_dihedral_inv _
  rw [h, dihedral_actionWord, dihedral_grouped_pow]
  rfl

theorem halfLabels_fixed_dihedral {m r : ℕ} (A : Fin (2*m+1) → ℂˣ)
    (h : halfLabels m r A = A) : twistedHalf m r (dihedralTuple A) = dihedralTuple A := by
  rw [twistedHalf_dihedral,h]

theorem groupedPoint_of_halfLabels {m r : ℕ} (A : Fin (2*m+1) → ℂˣ)
    (h : halfLabels m r A = A) : (groupedPerm SL₂ m ^ (2*r+1)) (dihedralTuple A) =
      dihedralTuple A :=
  fixed_twistedHalf_is_grouped m r _ (halfLabels_fixed_dihedral A h)

end TurkArtinAction




/-! Algebraic last-pair equations for a fixed half-braid.
The last two meridians have a prescribed product and a common trace.
On the open chart below, one extra entry equation identifies both matrices.
-/

namespace TurkPairChart

open Matrix

variable {R : Type*} [CommRing R]

abbrev Mat2 := Matrix (Fin 2) (Fin 2) R

/-- Inversion followed by diagonal sign conjugation, on determinant-one matrices. -/
def reflect (A : Mat2 (R := R)) : Mat2 (R := R) :=
  !![A 1 1, A 0 1; A 1 0, A 0 0]

theorem reflect_mul (A B : Mat2 (R := R)) :
    reflect (A * B) = reflect B * reflect A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflect, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

omit [CommRing R] in
theorem reflect_eq_self (A : Mat2 (R := R)) :
    reflect A = A ↔ A 0 0 = A 1 1 := by
  constructor
  · intro h
    simpa [reflect] using (congrArg (fun M : Mat2 (R := R) => M 1 1) h)
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [reflect, h]

theorem trace_adjugate_mul (A Q : Mat2 (R := R)) :
    (A.adjugate * Q).trace =
      A 1 1 * Q 0 0 - A 0 1 * Q 1 0 - A 1 0 * Q 0 1 + A 0 0 * Q 1 1 := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
  simp
  ring

/-- The open condition is nonvanishing of the determinant of the two
linear equations for the changes in the first column of the first matrix. -/
theorem eq_of_common_product_trace_upper (U U' V V' Q : Mat2 (R := R)) (t : R)
    (hU : U.det = 1) (hU' : U'.det = 1)
    (htU : U.trace = t) (htU' : U'.trace = t)
    (htV : V.trace = t) (htV' : V'.trace = t)
    (hQ : U * V = Q) (hQ' : U' * V' = Q)
    (hb : U' 0 1 = U 0 1)
    [IsDomain R] (hn : U 0 1 * (Q 1 1 - Q 0 0) -
      Q 0 1 * (t - U' 0 0 - U 0 0) ≠ 0) :
    U' = U ∧ V' = V := by
  have hrec : U.adjugate * Q = V := by
    rw [← hQ, ← mul_assoc, Matrix.adjugate_mul, hU, one_smul, one_mul]
  have hrec' : U'.adjugate * Q = V' := by
    rw [← hQ', ← mul_assoc, Matrix.adjugate_mul, hU', one_smul, one_mul]
  have hdiag : U 1 1 = t - U 0 0 := by
    rw [Matrix.trace_fin_two] at htU
    linear_combination htU
  have hdiag' : U' 1 1 = t - U' 0 0 := by
    rw [Matrix.trace_fin_two] at htU'
    linear_combination htU'
  have htrace : (Q 1 1 - Q 0 0) * (U' 0 0 - U 0 0) -
      Q 0 1 * (U' 1 0 - U 1 0) = 0 := by
    have h := (htV'.trans htV.symm)
    rw [← hrec', ← hrec, trace_adjugate_mul, trace_adjugate_mul, hdiag', hdiag, hb] at h
    linear_combination h
  have hdet : (t - U' 0 0 - U 0 0) * (U' 0 0 - U 0 0) -
      U 0 1 * (U' 1 0 - U 1 0) = 0 := by
    rw [Matrix.det_fin_two, hdiag] at hU
    rw [Matrix.det_fin_two, hdiag', hb] at hU'
    linear_combination hU' - hU
  have ha : U' 0 0 = U 0 0 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_left hn
    linear_combination U 0 1 * htrace - Q 0 1 * hdet
  have hc : U' 1 0 = U 1 0 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_left hn
    linear_combination (t - U' 0 0 - U 0 0) * htrace - (Q 1 1 - Q 0 0) * hdet
  have hu : U' = U := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hdiag, hdiag']
  rw [hu] at hrec'
  exact ⟨hu, hrec'.symm.trans hrec⟩

end TurkPairChart



/-!
# Recovering gauged matrix entries from traces

The reversal-conjugation condition provides the matrices with their
off-diagonal entries negated as word matrices. An additive commutator then
recovers diagonal differences using a single quadratic scalar.
-/

namespace TraceDimension.GaugeField

open Matrix

variable {L : Type*} [Field L] [CharZero L]

abbrev Mat2 := Matrix (Fin 2) (Fin 2) L

/-- Conjugation by a diagonal matrix whose two diagonal entries have ratio `-1`. -/
def flipOffdiag (U : Mat2 (L := L)) : Mat2 (L := L) :=
  !![U 0 0, -(U 0 1); -(U 1 0), U 1 1]

def kappa (U V : Mat2 (L := L)) : L := U 0 1 * V 1 0 - V 0 1 * U 1 0

noncomputable def offdiagCommutator (U V : Mat2 (L := L)) : Mat2 (L := L) :=
  (U - flipOffdiag U) * (V - flipOffdiag V) -
    (V - flipOffdiag V) * (U - flipOffdiag U)

omit [CharZero L] in
theorem commutator_eq (U V : Mat2 (L := L)) :
    offdiagCommutator U V = !![4 * kappa U V, 0; 0, -(4 * kappa U V)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [offdiagCommutator, flipOffdiag, kappa, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

omit [CharZero L] in
theorem trace_commutator_mul (U V X : Mat2 (L := L)) :
    (offdiagCommutator U V * X).trace = 4 * kappa U V * (X 0 0 - X 1 1) := by
  rw [commutator_eq]
  simp [Matrix.trace_fin_two, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]
  ring

theorem kappa_algebraic (K : Subfield L) (U V : Mat2 (L := L))
    (hSq : (offdiagCommutator U V * offdiagCommutator U V).trace ∈ K) :
    IsAlgebraic ↥K (kappa U V) := by
  have heq : (offdiagCommutator U V * offdiagCommutator U V).trace =
      32 * kappa U V ^ 2 := by
    rw [trace_commutator_mul]
    simp [commutator_eq]
    ring
  have h := K.div_mem hSq (natCast_mem K 32)
  change (offdiagCommutator U V * offdiagCommutator U V).trace / (32 : L) ∈ K at h
  rw [heq, mul_comm (32 : L), mul_div_cancel_right₀ _ (by norm_num : (32 : L) ≠ 0)] at h
  have hsquare : IsAlgebraic ↥K (kappa U V ^ 2) :=
    isAlgebraic_algebraMap (⟨kappa U V ^ 2, h⟩ : K)
  exact IsAlgebraic.of_pow (by decide : 0 < (2 : ℕ)) hsquare

/-- The traces needed to recover entries of `X` are ordinary word traces and
linear combinations of word traces when the off-diagonal flips are word matrices. -/
theorem gauged_entries_algebraic (K : Subfield L) (U V X : Mat2 (L := L))
    (hκ : kappa U V ≠ 0) (hUdet : U.det = 1)
    (hbK : U 0 1 ∈ K) (hb : U 0 1 ≠ 0) (hc : U 1 0 ≠ 0)
    (hSq : (offdiagCommutator U V * offdiagCommutator U V).trace ∈ K)
    (hU : U.trace ∈ K) (hCU : (offdiagCommutator U V * U).trace ∈ K)
    (hX : X.trace ∈ K) (hCX : (offdiagCommutator U V * X).trace ∈ K)
    (hUX : (U * X).trace ∈ K) (hCUX : (offdiagCommutator U V * (U * X)).trace ∈ K) :
    ∀ i j : Fin 2, IsAlgebraic ↥K (X i j) := by
  let F := algebraicClosure ↥K L
  have hIncl {x : L} (hx : x ∈ K) : x ∈ F := F.algebraMap_mem (⟨x, hx⟩ : K)
  have hk : kappa U V ∈ F := mem_algebraicClosure_iff.mpr (kappa_algebraic K U V hSq)
  have h4 : (4 : L) ∈ F := F.natCast_mem 4
  have h2 : (2 : L) ∈ F := F.natCast_mem 2
  have h4k : 4 * kappa U V ≠ 0 := mul_ne_zero (by norm_num) hκ
  have diagonal_entries (Y : Mat2 (L := L)) (hY : Y.trace ∈ K)
      (hCY : (offdiagCommutator U V * Y).trace ∈ K) : Y 0 0 ∈ F ∧ Y 1 1 ∈ F := by
    have hs : Y 0 0 + Y 1 1 ∈ F := by simpa [Matrix.trace_fin_two] using hIncl hY
    have hd := F.div_mem (hIncl hCY) (F.mul_mem h4 hk)
    rw [trace_commutator_mul, mul_comm (4 * kappa U V), mul_div_cancel_right₀ _ h4k] at hd
    constructor
    · have h := F.div_mem (F.add_mem hs hd) h2
      convert h using 1
      ring
    · have h := F.div_mem (F.sub_mem hs hd) h2
      convert h using 1
      ring
  obtain ⟨hu0, hu1⟩ := diagonal_entries U hU hCU
  obtain ⟨hx0, hx1⟩ := diagonal_entries X hX hCX
  obtain ⟨hux0, hux1⟩ := diagonal_entries (U * X) hUX hCUX
  have hud : U 1 0 ∈ F := by
    have h1 : U 1 0 = (U 0 0 * U 1 1 - 1) / U 0 1 := by
      apply (eq_div_iff hb).2
      rw [Matrix.det_fin_two] at hUdet
      linear_combination -hUdet
    rw [h1]
    exact F.div_mem (F.sub_mem (F.mul_mem hu0 hu1) F.one_mem) (hIncl hbK)
  have hxc : X 1 0 ∈ F := by
    have h : X 1 0 = ((U * X) 0 0 - U 0 0 * X 0 0) / U 0 1 := by
      apply (eq_div_iff hb).2
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [h]
    exact F.div_mem (F.sub_mem hux0 (F.mul_mem hu0 hx0)) (hIncl hbK)
  have hxb : X 0 1 ∈ F := by
    have h : X 0 1 = ((U * X) 1 1 - U 1 1 * X 1 1) / U 1 0 := by
      apply (eq_div_iff hc).2
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [h]
    exact F.div_mem (F.sub_mem hux1 (F.mul_mem hu1 hx1)) hud
  intro i j
  apply mem_algebraicClosure_iff.mp
  fin_cases i <;> fin_cases j
  · exact hx0
  · exact hxb
  · exact hxc
  · exact hx1

end TraceDimension.GaugeField



/-!
# Finite generation of the algebra of two-by-two matrix word traces

Polarized Cayley–Hamilton moves a repeated letter next to its next occurrence.
The remaining correction terms have strictly shorter length. This leaves a
finite generating family over any commutative coefficient ring.
-/

namespace TraceDimension.WordTraces

variable {k B ι : Type*} [CommRing k] [CommRing B] [Algebra k B]

abbrev Mat2 (B : Type*) := Matrix (Fin 2) (Fin 2) B

noncomputable def positiveProduct (M : ι → Mat2 B) (l : List ι) : Mat2 B := (l.map M).prod

noncomputable def letterMatrix (M : ι → Mat2 B) (a : ι × Bool) : Mat2 B :=
  if a.2 then (M a.1).adjugate else M a.1

noncomputable def signedProduct (M : ι → Mat2 B) (l : List (ι × Bool)) : Mat2 B :=
  (l.map (letterMatrix M)).prod

noncomputable def signedTrace (M : ι → Mat2 B) (l : List (ι × Bool)) : B :=
  (signedProduct M l).trace

private theorem positiveProduct_append (M : ι → Mat2 B) (l r : List ι) :
    positiveProduct M (l ++ r) = positiveProduct M l * positiveProduct M r := by
  simp [positiveProduct]

private theorem adjugate_eq_trace_sub (U : Mat2 B) :
    U.adjugate = U.trace • (1 : Mat2 B) - U := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two]

private theorem square_eq_trace_sub (U : Mat2 B) (hU : U.det = 1) :
    U * U = U.trace • U - 1 := by
  have h := Matrix.mul_adjugate U
  rw [adjugate_eq_trace_sub, hU, one_smul, Matrix.mul_sub, Matrix.mul_smul, mul_one] at h
  exact eq_sub_iff_add_eq.mpr (by simpa [add_comm] using ((sub_eq_iff_eq_add).mp h).symm)

private theorem anticommutator (U V : Mat2 B) :
    U * V = U.trace • V + V.trace • U +
      ((U * V).trace - U.trace * V.trace) • (1 : Mat2 B) - V * U := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem sandwich_smul (P Q T : Mat2 B) (c : B) :
    (P * (c • T) * Q).trace = c * (P * T * Q).trace := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]
  rfl

private theorem sandwich_square (P Q U : Mat2 B) (hU : U.det = 1) :
    (P * (U * U) * Q).trace = U.trace * (P * U * Q).trace - (P * Q).trace := by
  rw [square_eq_trace_sub U hU, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub,
    sandwich_smul, mul_one]

private theorem sandwich_swap (P Q U V : Mat2 B) :
    (P * (U * V) * Q).trace =
      U.trace * (P * V * Q).trace + V.trace * (P * U * Q).trace +
        ((U * V).trace - U.trace * V.trace) * (P * Q).trace - (P * (V * U) * Q).trace := by
  nth_rw 1 [anticommutator U V]
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul,
    Matrix.trace_sub, Matrix.trace_add, sandwich_smul, mul_one]

private theorem sandwich_inverse (P Q U : Mat2 B) :
    (P * U.adjugate * Q).trace = U.trace * (P * Q).trace - (P * U * Q).trace := by
  rw [adjugate_eq_trace_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, sandwich_smul,
    mul_one]

private theorem exists_repeated_split [DecidableEq ι] {l : List ι} (h : ¬l.Nodup) :
    ∃ (a b c : List ι) (x : ι), l = a ++ x :: (b ++ x :: c) := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rw [List.nodup_cons, not_and_or] at h
    rcases h with hin | hd
    · obtain ⟨b, c, h⟩ := List.append_of_mem (not_not.mp hin)
      exact ⟨[], b, c, x, by simp [h]⟩
    · obtain ⟨a, b, c, z, h⟩ := ih hd
      exact ⟨x :: a, b, c, z, by simp [h]⟩

private theorem positiveTraces_mem [Fintype ι] (M : ι → Mat2 B)
    (hdet : ∀ i, (M i).det = 1) (S : Subalgebra k B)
    (hshort : ∀ l : List ι, l.length ≤ max 2 (Fintype.card ι) → (positiveProduct M l).trace ∈ S) :
    ∀ l : List ι, (positiveProduct M l).trace ∈ S := by
  classical
  have hfirst (i : ι) : (M i).trace ∈ S := by
    simpa [positiveProduct] using hshort [i] (by simp)
  have hsecond (i j : ι) : (M i * M j).trace ∈ S := by
    simpa [positiveProduct] using hshort [i,j] (by simp)
  suffices byLength : ∀ n (l : List ι), l.length = n → (positiveProduct M l).trace ∈ S from
    fun l => byLength l.length l rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hl
    by_cases hb : l.length ≤ max 2 (Fintype.card ι)
    · exact hshort l hb
    have hn : ¬ l.Nodup := by
      intro h
      apply hb
      rw [← List.toFinset_card_of_nodup h]
      exact (Finset.card_le_univ l.toFinset).trans (le_max_right _ _)
    obtain ⟨a, b, c, x, heq⟩ := exists_repeated_split hn
    subst l
    clear hn hb
    induction b generalizing a with
    | nil =>
      have h1 := ih (a ++ x :: c).length (by simp at hl ⊢; omega) (a ++ x :: c) rfl
      have h0 := ih (a ++ c).length (by simp at hl ⊢; omega) (a ++ c) rfl
      have hh1 : (positiveProduct M a * M x * positiveProduct M c).trace ∈ S := by
        simpa [positiveProduct, mul_assoc] using h1
      have hsq := sandwich_square (positiveProduct M a) (positiveProduct M c) (M x) (hdet x)
      have hmem : (positiveProduct M a * (M x * M x) * positiveProduct M c).trace ∈ S := by
        rw [hsq]
        exact S.sub_mem (S.mul_mem (hfirst x) hh1) (by simpa [positiveProduct_append] using h0)
      simpa [positiveProduct, mul_assoc] using hmem
    | cons y b ihb =>
      let tail := b ++ x :: c
      have hswap := ihb (a ++ [y]) (by simp at hl ⊢; omega)
      have hy := ih (a ++ y :: tail).length (by simp [tail] at hl ⊢; omega) (a ++ y :: tail) rfl
      have hx := ih (a ++ x :: tail).length (by simp [tail] at hl ⊢; omega) (a ++ x :: tail) rfl
      have h0 := ih (a ++ tail).length (by simp [tail] at hl ⊢; omega) (a ++ tail) rfl
      have hh := sandwich_swap (positiveProduct M a) (positiveProduct M tail) (M x) (M y)
      simp only [positiveProduct_append] at hy hx h0
      have hy' : (positiveProduct M a * M y * positiveProduct M tail).trace ∈ S := by
        simpa [positiveProduct, mul_assoc] using hy
      have hx' : (positiveProduct M a * M x * positiveProduct M tail).trace ∈ S := by
        simpa [positiveProduct, mul_assoc] using hx
      have hs' : (positiveProduct M a * (M y * M x) * positiveProduct M tail).trace ∈ S := by
        simpa [tail, positiveProduct, mul_assoc] using hswap
      have ht := S.sub_mem
        (S.add_mem (S.add_mem (S.mul_mem (hfirst x) hy') (S.mul_mem (hfirst y) hx'))
          (S.mul_mem (S.sub_mem (hsecond x y) (S.mul_mem (hfirst x) (hfirst y))) h0)) hs'
      have hmem : (positiveProduct M a * (M x * M y) * positiveProduct M tail).trace ∈ S := by
        rw [hh]
        exact ht
      simpa [tail, positiveProduct, mul_assoc] using hmem

private theorem signed_positive (M : ι → Mat2 B) (l : List ι) :
    signedProduct M (l.map (fun i => (i, false))) = positiveProduct M l := by
  simp [signedProduct, letterMatrix, positiveProduct, Function.comp_def]

private theorem signedTraces_mem (M : ι → Mat2 B) (S : Subalgebra k B)
    (hpos : ∀ l, (positiveProduct M l).trace ∈ S) : ∀ w, signedTrace M w ∈ S := by
  have aux : ∀ (w : List (ι × Bool)) (p : List ι),
      (positiveProduct M p * signedProduct M w).trace ∈ S := by
    intro w
    induction w with
    | nil => intro p; simpa [signedProduct] using hpos p
    | cons a w ih =>
      intro p
      obtain ⟨i, b⟩ := a
      have hi : (M i).trace ∈ S := by simpa [positiveProduct] using hpos [i]
      have hh : (positiveProduct M p * M i * signedProduct M w).trace ∈ S := by
        simpa [positiveProduct_append, positiveProduct] using ih (p ++ [i])
      cases b
      · simpa [signedProduct, letterMatrix, mul_assoc] using hh
      · change (positiveProduct M p * (letterMatrix M (i, true) * signedProduct M w)).trace ∈ S
        rw [← mul_assoc, show letterMatrix M (i, true) = (M i).adjugate by rfl, sandwich_inverse]
        exact S.sub_mem (S.mul_mem hi (ih p)) hh
  intro w
  simpa [signedTrace, positiveProduct] using aux w []

/-- The algebra generated by all signed word traces of finitely many determinant-one
two-by-two matrices is finitely generated. -/
theorem finiteType_signedTraces [Fintype ι] (M : ι → Mat2 B) (hdet : ∀ i, (M i).det = 1) :
    Algebra.FiniteType k (Algebra.adjoin k (Set.range (signedTrace M))) := by
  classical
  let n := max 2 (Fintype.card ι)
  let Words := Σ t : Fin (n + 1), Fin t.val → ι × Bool
  let U : Set B := Set.range (fun w : Words => signedTrace M (List.ofFn w.2))
  let S := Algebra.adjoin k U
  have shortWords (l : List ι) (hl : l.length ≤ n) : (positiveProduct M l).trace ∈ S := by
    let w := l.map (fun i => (i, false))
    have hw : w.length < n + 1 := by simp [w]; omega
    have hmem : signedTrace M w ∈ S := by
      apply Algebra.subset_adjoin
      exact ⟨⟨⟨w.length, hw⟩, w.get⟩, by simp⟩
    simpa [w, signedTrace, signed_positive] using hmem
  have h₁ : Algebra.adjoin k (Set.range (signedTrace M)) ≤ S :=
    Algebra.adjoin_le (Set.range_subset_iff.mpr (signedTraces_mem M S
      (positiveTraces_mem M hdet S shortWords)))
  have h₂ : S ≤ Algebra.adjoin k (Set.range (signedTrace M)) := by
    apply Algebra.adjoin_le
    rintro _ ⟨w, rfl⟩
    exact Algebra.subset_adjoin ⟨_, rfl⟩
  rw [le_antisymm h₁ h₂]
  exact Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)

end TraceDimension.WordTraces



/-!
# Krull dimension of a finite type domain

Noether normalization and going up identify the Krull dimension with the
transcendence degree. Consequently an algebraic extension of two affine
coordinate domains preserves dimension.
-/

namespace TraceDimension

open Order

theorem krullDim_eq_of_integral {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] [FaithfulSMul R S] :
    ringKrullDim S = ringKrullDim R := by
  apply le_antisymm
  · apply krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
    intro I J hIJ
    exact Ideal.IsIntegral.comap_lt_comap hIJ
  · rw [ringKrullDim, krullDim]
    refine iSup_le fun l => ?_
    let p := l.head.asIdeal
    let : p.IsPrime := l.head.isPrime
    obtain ⟨P, _, hP, hp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal S) (by
      rw [← RingHom.ker_eq_comap_bot,
        (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective R S)]
      exact bot_le)
    let : P.IsPrime := hP
    let : P.LiesOver l.head.asIdeal := ⟨hp.symm⟩
    obtain ⟨L, hlen, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    exact hlen ▸ L.length_le_krullDim

universe u

theorem affine_krullDim_eq_trdeg (k A : Type u) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] :
    ringKrullDim A = ((Algebra.trdeg k A).toENat : WithBot ℕ∞) := by
  obtain ⟨n, f, hf, hi⟩ := exists_integral_inj_algHom_of_fg k A
  let P := MvPolynomial (Fin n) k
  let : Algebra P A := f.toRingHom.toAlgebra
  let : IsScalarTower k P A := IsScalarTower.of_algHom f
  let : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).2 hf
  let : Algebra.IsIntegral P A := ⟨hi⟩
  let : Algebra.IsAlgebraic P A := ⟨fun x => (Algebra.IsIntegral.isIntegral x).isAlgebraic⟩
  have ht : Algebra.trdeg k A = (n : Cardinal) := by
    have h := (trdeg_add_eq k P (A := A)).symm
    simpa [P, trdeg_eq_zero, MvPolynomial.trdeg_of_isDomain] using h
  rw [ht, krullDim_eq_of_integral (R := P)]
  change ringKrullDim (MvPolynomial (Fin n) k) = _
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

theorem affine_krullDim_eq_of_algebraic (k A B : Type u)
    [Field k] [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    [FaithfulSMul A B] [Algebra.IsAlgebraic A B] :
    ringKrullDim A = ringKrullDim B := by
  have heq : Algebra.trdeg k A = Algebra.trdeg k B := by
    simpa only [trdeg_eq_zero, add_zero] using trdeg_add_eq k A (A := B)
  rw [affine_krullDim_eq_trdeg k A, affine_krullDim_eq_trdeg k B, heq]

end TraceDimension



namespace TraceDimension

open Order

section

variable {k : Type*} [Field k] {n : ℕ}

private noncomputable def specialize (x : Fin n → k) (r : ℕ) :
    MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  MvPolynomial.aeval (fun j => if j.val < r then MvPolynomial.C (x j) else MvPolynomial.X j)

private theorem specialize_comp {x : Fin n → k} {r s : ℕ} (hrs : r ≤ s) :
    (specialize x s).comp (specialize x r) = specialize x s := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [AlgHom.comp_apply, specialize, MvPolynomial.aeval_X]
  by_cases h : j.val < r
  · rw [if_pos h, if_pos (h.trans_le hrs), MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  · rw [if_neg h, MvPolynomial.aeval_X]

private noncomputable def coordinatePrime (x : Fin n → k) (r : ℕ) :
    PrimeSpectrum (MvPolynomial (Fin n) k) :=
  ⟨RingHom.ker (specialize x r).toRingHom, RingHom.ker_isPrime (specialize x r).toRingHom⟩

private theorem coordinatePrime_strict {x : Fin n → k} {r s : ℕ} (hrs : r < s) (hs : s ≤ n) :
    coordinatePrime x r < coordinatePrime x s := by
  refine lt_of_le_not_ge ?_ ?_
  · change RingHom.ker (specialize x r).toRingHom ≤ RingHom.ker (specialize x s).toRingHom
    intro z hz
    rw [RingHom.mem_ker] at hz ⊢
    change specialize x r z = 0 at hz
    change specialize x s z = 0
    rw [← specialize_comp hrs.le, AlgHom.comp_apply, hz, map_zero]
  · intro h
    let j : Fin n := ⟨r, hrs.trans_le hs⟩
    let d : MvPolynomial (Fin n) k := MvPolynomial.X j - MvPolynomial.C (x j)
    have hsr : specialize x s d = 0 := by
      simp [d, specialize, MvPolynomial.algebraMap_eq, show j.val < s from hrs]
    have hz : d ∈ (coordinatePrime x r).asIdeal := h (RingHom.mem_ker.mpr hsr)
    have hrr : specialize x r d = d := by
      simp [d, specialize, MvPolynomial.algebraMap_eq, show ¬j.val < r from Nat.lt_irrefl _]
    have hd : d ≠ 0 := by
      have hsingle : Finsupp.single j (1 : ℕ) ≠ 0 := by
        intro hf
        have he := congrArg (fun f : Fin n →₀ ℕ => f j) hf
        simp at he
      intro he
      have hc := congrArg (MvPolynomial.coeff (Finsupp.single j 1)) he
      simp [d, MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_C,
        Ne.symm hsingle] at hc
    exact hd (hrr.symm.trans (RingHom.mem_ker.mp hz))

private theorem coordinatePrime_last (x : Fin n → k) :
    (coordinatePrime x n).asIdeal = RingHom.ker (MvPolynomial.aeval (R := k) x).toRingHom := by
  have hall : specialize x n =
      (Algebra.ofId k (MvPolynomial (Fin n) k)).comp (MvPolynomial.aeval (R := k) x) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [specialize, MvPolynomial.algebraMap_eq]
  change RingHom.ker (specialize x n).toRingHom = _
  rw [hall]
  ext z
  rw [RingHom.mem_ker, RingHom.mem_ker]
  change MvPolynomial.C (MvPolynomial.aeval (R := k) x z) = 0 ↔ _
  exact MvPolynomial.C_eq_zero

/-- The kernel of evaluation at a point of affine `n`-space has height at least `n`. -/
theorem height_eval_ge (x : Fin n → k) :
    (n : ℕ∞) ≤ (RingHom.ker (MvPolynomial.aeval (R := k) x).toRingHom).height := by
  let P := RingHom.ker (MvPolynomial.aeval (R := k) x).toRingHom
  let chain : LTSeries (PrimeSpectrum (MvPolynomial (Fin n) k)) :=
    LTSeries.mk n (fun r : Fin (n + 1) => coordinatePrime x r.val)
    (fun r s hrs => coordinatePrime_strict hrs (Nat.lt_succ_iff.mp s.isLt))
  have hLast : chain.last.asIdeal = P := by
    change (coordinatePrime x n).asIdeal = P
    exact coordinatePrime_last x
  have hh := Order.length_le_height_last (p := chain)
  change (n : ℕ∞) ≤ Order.height chain.last at hh
  calc
    (n : ℕ∞) ≤ Order.height chain.last := hh
    _ = chain.last.asIdeal.height := (PrimeSpectrum.height_eq_orderHeight chain.last).symm
    _ = P.height := congrArg Ideal.height hLast

/-- Evaluation at a point extends to the affine open defined by a polynomial
which is nonzero there. Its evaluation kernel keeps the original point height. -/
theorem height_eval_away_ge (x : Fin n → k) (r : MvPolynomial (Fin n) k)
    (hr : MvPolynomial.aeval (R := k) x r ≠ 0) :
    ∃ e : Localization.Away r →+* k,
      e.comp (algebraMap (MvPolynomial (Fin n) k) (Localization.Away r)) =
        (MvPolynomial.aeval (R := k) x).toRingHom ∧
        (n : ℕ∞) ≤ (RingHom.ker e).height := by
  let f := (MvPolynomial.aeval (R := k) x).toRingHom
  have hunit : IsUnit (f r) := isUnit_iff_ne_zero.mpr hr
  let e : Localization.Away r →+* k := IsLocalization.Away.lift r hunit
  have hcomp : e.comp (algebraMap (MvPolynomial (Fin n) k) (Localization.Away r)) = f :=
    IsLocalization.Away.lift_comp r hunit
  refine ⟨e, hcomp, ?_⟩
  have hc : (RingHom.ker e).under (MvPolynomial (Fin n) k) = RingHom.ker f := by
    ext a
    change (e (algebraMap (MvPolynomial (Fin n) k) (Localization.Away r) a) = 0) ↔ f a = 0
    rw [← RingHom.comp_apply, hcomp]
  rw [← IsLocalization.height_under (Submonoid.powers r) (RingHom.ker e), hc]
  exact height_eval_ge x

end

end TraceDimension



namespace TraceDimension

/-- If there are at least two more independent affine coordinates than equations
through a prime, the quotient has Krull dimension at least two. -/
theorem two_le_quotient_of_equation_count {R : Type*} [CommRing R] [IsNoetherianRing R]
    (p : Ideal R) [p.IsPrime] (equations : Finset R) (h : (↑equations : Set R) ⊆ p)
    (hheight : (↑(equations.card + 2) : ℕ∞) ≤ p.height) :
    (2 : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ Ideal.span (↑equations : Set R)) := by
  let d := ringKrullDim (R ⧸ Ideal.span (↑equations : Set R))
  have hbound : (p.height : WithBot ℕ∞) ≤ d + (equations.card : WithBot ℕ∞) := by
    simpa [d] using Ideal.height_le_ringKrullDim_quotient_add_encard (↑equations : Set R) h
  have hr : ((↑(equations.card + 2) : ℕ) : WithBot ℕ∞) ≤
      (p.height : WithBot ℕ∞) := by
    rw [← WithBot.coe_natCast, WithBot.coe_le_coe]
    exact hheight
  change (2 : WithBot ℕ∞) ≤ d
  by_contra! hbad
  have hd : d ≤ (1 : WithBot ℕ∞) :=
    (ENat.WithBot.lt_add_one_iff (m := 1)).mp (by norm_num; exact hbad)
  have hnat : ((↑(equations.card + 2) : ℕ) : WithBot ℕ∞) ≤
      ((↑(1 + equations.card) : ℕ) : WithBot ℕ∞) := by
    have hm : d + (equations.card : WithBot ℕ∞) ≤ 1 + equations.card := by gcongr
    simpa [Nat.cast_add] using hr.trans (hbound.trans hm)
  have : equations.card + 2 ≤ 1 + equations.card := by exact_mod_cast hnat
  omega

/-- A length-two prime chain survives passage to the domain defined by its first prime. -/
theorem exists_prime_quotient_two_le (R : Type*) [CommRing R]
    (h : (2 : WithBot ℕ∞) ≤ ringKrullDim R) :
    ∃ p : Ideal R, p.IsPrime ∧ (2 : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
  have h' : (↑(2 : ℕ) : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum R) := h
  obtain ⟨l, hlen⟩ := (Order.le_krullDim_iff).mp h'
  let p := l.head.asIdeal
  refine ⟨p, l.head.isPrime, ?_⟩
  let e := p.primeSpectrumQuotientOrderIsoZeroLocus.symm
  let l' := LTSeries.mk l.length (fun i => e ⟨l i, l.head_le i⟩) (by
    intro i j hij
    exact e.strictMono (l.strictMono hij))
  have hl := Order.LTSeries.length_le_krullDim l'
  change (↑l.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) at hl
  simpa [hlen] using hl

end TraceDimension



/-! Rational points of an affine reduced algebra detect polynomial
identities. This lets trace functions on actual representation points
restrict to the algebraic chart of a component.
-/

namespace TurkAffineChart

variable {K B : Type*} [Field K] [IsAlgClosed K] [CommRing B]
  [IsReduced B] [Algebra K B] [Algebra.FiniteType K B]

theorem rational_points_separate (x : B) (h : ∀ f : B →ₐ[K] K, f x = 0) : x = 0 := by
  let : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := K)
  have hj : (⊥ : Ideal B).jacobson = ⊥ := by
    rw [← Ideal.radical_eq_jacobson, Ideal.radical_bot_of_isReduced]
  have hx : x ∈ (⊥ : Ideal B).jacobson := by
    refine Ideal.mem_sInf.mpr ?_
    rintro I ⟨_, hI⟩
    let : Field (B ⧸ I) := Ideal.Quotient.field I
    let : Module.Finite K (B ⧸ I) := finite_of_finite_type_of_isJacobsonRing K (B ⧸ I)
    let f : (B ⧸ I) →ₐ[K] K := IsAlgClosed.lift
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply f.injective
    simpa using h (f.comp (Ideal.Quotient.mkₐ K I))
  rw [hj] at hx
  exact hx

variable {S ι : Type*}

theorem kernel_inclusion (f : ι → S → K) (g : ι → B)
    (h : ∀ χ : B →ₐ[K] K, ∃ s : S, ∀ i, χ (g i) = f i s) :
    RingHom.ker (MvPolynomial.aeval (R := K) f).toRingHom ≤
      RingHom.ker (MvPolynomial.aeval (R := K) g).toRingHom := by
  intro x hx
  change MvPolynomial.aeval (R := K) f x = 0 at hx
  change MvPolynomial.aeval (R := K) g x = 0
  apply (rational_points_separate (K := K))
  intro χ
  obtain ⟨s, hs⟩ := h χ
  have he : χ.comp (MvPolynomial.aeval (R := K) g) =
      (Pi.evalAlgHom K (fun _ : S => K) s).comp (MvPolynomial.aeval (R := K) f) := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa using hs i
  have eh := DFunLike.congr_fun he x
  simpa [hx] using eh

/-- Pull the polynomial algebra generated by the pointwise coordinates
back to the chart, if every chart point is realized among these points. -/
noncomputable def restrictToChart (f : ι → S → K) (g : ι → B)
    (h : ∀ χ : B →ₐ[K] K, ∃ s : S, ∀ i, χ (g i) = f i s) :
    (MvPolynomial.aeval (R := K) f).range →ₐ[K] B := by
  refine AlgHom.liftOfSurjective (MvPolynomial.aeval (R := K) f).rangeRestrict
    (MvPolynomial.aeval (R := K) f).rangeRestrict_surjective (MvPolynomial.aeval (R := K) g) ?_
  intro x hx
  apply kernel_inclusion f g h
  exact congrArg Subtype.val (RingHom.mem_ker.mp hx)

theorem restrictToChart_apply (f : ι → S → K) (g : ι → B)
    (h : ∀ χ : B →ₐ[K] K, ∃ s : S, ∀ i, χ (g i) = f i s)
    (x : MvPolynomial ι K) :
    restrictToChart f g h ((MvPolynomial.aeval (R := K) f).rangeRestrict x) =
      MvPolynomial.aeval (R := K) g x := by
  exact AlgHom.liftOfSurjective_apply _ _ _ _ _

end TurkAffineChart



namespace TurkChart

open TraceDimension.WordTraces Matrix

abbrev Word (p : ℕ) := List (Fin p × Bool)
abbrev WordTuple (p : ℕ) := Fin p → Word p
abbrev Tuple (R : Type*) (p : ℕ) := Fin p → Matrix (Fin 2) (Fin 2) R

noncomputable def wordTuple {R : Type*} [CommRing R] {p : ℕ}
    (words : WordTuple p) (A : Tuple R p) : Tuple R p :=
  fun j => signedProduct A (words j)

def flipOffdiag {R : Type*} [CommRing R] (U : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R := !![U 0 0, -(U 0 1); -(U 1 0), U 1 1]

def pairKappa {R : Type*} [CommRing R] (U V : Matrix (Fin 2) (Fin 2) R) : R :=
  U 0 1 * V 1 0 - V 0 1 * U 1 0

noncomputable def psi {R : Type*} [CommRing R] {p : ℕ}
    (half : WordTuple p) (A : Tuple R p) : Tuple R p :=
  fun j => flipOffdiag (wordTuple half A j)

noncomputable def tupleProduct {R : Type*} [CommRing R] {p : ℕ} (A : Tuple R p) :=
  (List.ofFn A).prod

theorem map_signedProduct {ι R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : ι → Matrix (Fin 2) (Fin 2) R) (w : List (ι × Bool)) :
    f.mapMatrix (signedProduct A w) = signedProduct (fun i => f.mapMatrix (A i)) w := by
  induction w with
  | nil => simp [signedProduct]
  | cons a w ih =>
    obtain ⟨i, flag⟩ := a
    cases flag <;> simp [signedProduct, letterMatrix] at ih ⊢ <;> rw [ih]
    rw [show (A i).adjugate.map f = (Matrix.map (A i) f).adjugate from f.map_adjugate (A i)]

theorem map_signedTrace {ι R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : ι → Matrix (Fin 2) (Fin 2) R) (w : List (ι × Bool)) :
    f (signedTrace A w) = signedTrace (fun i => f.mapMatrix (A i)) w := by
  unfold signedTrace
  rw [AddMonoidHom.map_trace]
  change (f.mapMatrix _).trace = _
  rw [map_signedProduct]

theorem map_psi {R S : Type*} [CommRing R] [CommRing S] {p : ℕ}
    (f : R →+* S) (half : WordTuple p) (A : Tuple R p) (i : Fin p) :
    f.mapMatrix (psi half A i) = psi half (fun i => f.mapMatrix (A i)) i := by
  have h := map_signedProduct f A (half i)
  have he (r c : Fin 2) : f (signedProduct A (half i) r c) =
      signedProduct (fun j => (A j).map f) (half i) r c :=
    congrFun (congrFun h r) c
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [psi, wordTuple, flipOffdiag, he, RingHom.mapMatrix_apply]

theorem map_tupleProduct {R S : Type*} [CommRing R] [CommRing S] {p : ℕ}
    (f : R →+* S) (A : Tuple R p) :
    f.mapMatrix (tupleProduct A) = tupleProduct (fun i => f.mapMatrix (A i)) := by
  unfold tupleProduct
  rw [map_list_prod, List.map_ofFn]
  rfl

theorem det_signedProduct {ι R : Type*} [CommRing R]
    (A : ι → Matrix (Fin 2) (Fin 2) R) (hd : ∀ i, (A i).det = 1) (w : List (ι × Bool)) :
    (signedProduct A w).det = 1 := by
  induction w with
  | nil => simp [signedProduct]
  | cons a w ih =>
    obtain ⟨i, flag⟩ := a
    cases flag <;> simp [signedProduct, letterMatrix, Matrix.det_mul, Matrix.det_adjugate, hd] at ih ⊢ <;>
      exact ih

theorem psi_det {R : Type*} [CommRing R] {p : ℕ} (half : WordTuple p) (A : Tuple R p)
    (hd : ∀ i, (A i).det = 1) (i : Fin p) : (psi half A i).det = 1 := by
  simpa [psi, flipOffdiag, Matrix.det_fin_two, wordTuple] using
    det_signedProduct A hd (half i)

theorem psi_trace {R : Type*} [CommRing R] {p : ℕ} (half : WordTuple p) (A : Tuple R p) (i : Fin p) :
    (psi half A i).trace = (wordTuple half A i).trace := by
  simp [psi, flipOffdiag, Matrix.trace_fin_two]

theorem flip_involutive {R : Type*} [CommRing R] (U : Matrix (Fin 2) (Fin 2) R) :
    flipOffdiag (flipOffdiag U) = U := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flipOffdiag]

noncomputable def pivot {R : Type*} [CommRing R] {p : ℕ}
    (half : WordTuple p) (A : Tuple R p) (t : R) (i j : Fin p) : R :=
  let U := A i
  let U' := psi half A i
  let Q := U * A j
  U 0 1 * (Q 1 1 - Q 0 0) - Q 0 1 * (t - U' 0 0 - U 0 0)

theorem map_pivot {R S : Type*} [CommRing R] [CommRing S] {p : ℕ}
    (f : R →+* S) (half : WordTuple p) (A : Tuple R p) (t : R) (i j : Fin p) :
    f (pivot half A t i j) = pivot half (fun i => f.mapMatrix (A i)) (f t) i j := by
  have hψ := map_psi f half A i
  have hmul := map_mul f.mapMatrix (A i) (A j)
  simp only [pivot, map_sub, map_mul]
  rw [← hψ, ← hmul]
  rfl

theorem map_kappa {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (U V : Matrix (Fin 2) (Fin 2) R) :
    f (pairKappa U V) = pairKappa (f.mapMatrix U) (f.mapMatrix V) := by
  simp [pairKappa, RingHom.mapMatrix_apply]

theorem first_row_identifies {R : Type*} [CommRing R] [IsDomain R]
    (A B : Matrix (Fin 2) (Fin 2) R) (hdA : A.det = 1) (hdB : B.det = 1)
    (ht : A.trace = B.trace) (ha : A 0 0 = B 0 0) (hb : A 0 1 = B 0 1)
    (hn : A 0 1 ≠ 0) : A = B := by
  have hd : A 1 1 = B 1 1 := by
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two, ha] at ht
    exact add_left_cancel ht
  have hc : A 1 0 = B 1 0 := by
    apply mul_left_cancel₀ hn
    have h := hdA.trans hdB.symm
    rw [Matrix.det_fin_two, Matrix.det_fin_two, ha, hd, ← hb] at h
    linear_combination -h
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

end TurkChart



namespace TurkChart

open TraceDimension.WordTraces

def inverseWord {p : ℕ} (w : Word p) : Word p :=
  w.reverse.map fun a => (a.1, !a.2)

def substituteWord {p : ℕ} (words : WordTuple p) (w : Word p) : Word p :=
  w.flatMap fun a => if a.2 then inverseWord (words a.1) else words a.1

theorem signed_append {R : Type*} [CommRing R] {p : ℕ} (A : Tuple R p) (l r : Word p) :
    signedProduct A (l ++ r) = signedProduct A l * signedProduct A r := by
  simp [signedProduct]

theorem signed_inverse {R : Type*} [CommRing R] {p : ℕ} (A : Tuple R p) (w : Word p) :
    signedProduct A (inverseWord w) = (signedProduct A w).adjugate := by
  induction w with
  | nil => simp [inverseWord, signedProduct]
  | cons a w ih =>
    obtain ⟨i, flag⟩ := a
    have hlist : inverseWord ((i, flag) :: w) = inverseWord w ++ [(i, !flag)] := by
      simp [inverseWord]
    rw [hlist, signed_append, ih]
    cases flag <;> simp [signedProduct, letterMatrix, Matrix.adjugate_mul_distrib,
      Matrix.adjugate_adjugate']

theorem signed_substitute {R : Type*} [CommRing R] {p : ℕ} (A : Tuple R p)
    (words : WordTuple p) (w : Word p) :
    signedProduct (wordTuple words A) w = signedProduct A (substituteWord words w) := by
  induction w with
  | nil => simp [signedProduct, substituteWord]
  | cons a w ih =>
    obtain ⟨i, flag⟩ := a
    have hs : substituteWord words ((i, flag) :: w) =
        (if flag then inverseWord (words i) else words i) ++ substituteWord words w := rfl
    rw [hs, signed_append, ← ih]
    cases flag
    · simp [wordTuple, signedProduct, letterMatrix]
    · change (signedProduct A (words i)).adjugate * signedProduct (wordTuple words A) w =
        signedProduct A (inverseWord (words i)) * signedProduct (wordTuple words A) w
      rw [signed_inverse]

theorem signedTrace_as_fold {R : Type*} [CommRing R] {p : ℕ} (A : Tuple R p) (w : Word p) :
    signedTrace A w =
      (w.foldl (fun (acc : Matrix (Fin 2) (Fin 2) R) (a : Fin p × Bool) =>
        acc * (if a.2 then (A a.1).adjugate else A a.1)) 1).trace := by
  unfold signedTrace signedProduct
  rw [List.prod_eq_foldl, List.foldl_map]
  rfl

end TurkChart



namespace TurkChart

open TraceDimension.WordTraces

variable {L : Type*} [Field L] {p : ℕ}

noncomputable def wordSpan (K : Subfield L) (A : Tuple L p) :
    Submodule ↥K (Matrix (Fin 2) (Fin 2) L) := Submodule.span ↥K (Set.range (signedProduct A))

theorem signed_mem_span (K : Subfield L) (A : Tuple L p) (w : Word p) :
    signedProduct A w ∈ wordSpan K A := Submodule.subset_span ⟨w,rfl⟩

theorem generator_mem_span (K : Subfield L) (A : Tuple L p) (i : Fin p) :
    A i ∈ wordSpan K A := by
  simpa [signedProduct, letterMatrix] using signed_mem_span K A [(i,false)]

theorem mul_mem_wordSpan (K : Subfield L) (A : Tuple L p) {U V : Matrix (Fin 2) (Fin 2) L}
    (hU : U ∈ wordSpan K A) (hV : V ∈ wordSpan K A) : U * V ∈ wordSpan K A := by
  unfold wordSpan at hU hV
  induction hU, hV using Submodule.span_induction₂ with
  | mem_mem U V hu hv =>
    obtain ⟨u,rfl⟩ := hu
    obtain ⟨v,rfl⟩ := hv
    rw [← signed_append]
    exact signed_mem_span K A _
  | zero_left V hV => simpa using (wordSpan K A).zero_mem
  | zero_right U hU => simpa using (wordSpan K A).zero_mem
  | add_left U₁ U₂ V h₁ h₂ hV hU₁ hU₂ =>
    simpa [Matrix.add_mul] using (wordSpan K A).add_mem hU₁ hU₂
  | add_right U V₁ V₂ hU h₁ h₂ hV₁ hV₂ =>
    simpa [Matrix.mul_add] using (wordSpan K A).add_mem hV₁ hV₂
  | smul_left c U V hU hV hUV =>
    simpa [Matrix.smul_mul] using (wordSpan K A).smul_mem c hUV
  | smul_right c U V hU hV hUV =>
    simpa [Matrix.mul_smul] using (wordSpan K A).smul_mem c hUV

theorem trace_mem_of_wordSpan (K : Subfield L) (A : Tuple L p)
    (hword : ∀ w, signedTrace A w ∈ K) {U : Matrix (Fin 2) (Fin 2) L}
    (hU : U ∈ wordSpan K A) : U.trace ∈ K := by
  unfold wordSpan at hU
  induction hU using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w,rfl⟩ := hu
    exact hword w
  | zero => simp
  | add u v hu hv hu' hv' =>
    rw [Matrix.trace_add]
    exact K.add_mem hu' hv'
  | smul c u hu hu' =>
    rw [Matrix.trace_smul]
    exact K.mul_mem c.property hu'

theorem gauge_entries {L : Type*} [Field L] [CharZero L] {p : ℕ}
    (K : Subfield L) (half : WordTuple p) (A : Tuple L p) (i₀ i₁ : Fin p)
    (hword : ∀ w, signedTrace A w ∈ K) (hfixed : psi half A = A)
    (hdet : (A i₀).det = 1) (hκ : pairKappa (A i₀) (A i₁) ≠ 0)
    (hbK : A i₀ 0 1 ∈ K) (hb : A i₀ 0 1 ≠ 0) (hc : A i₀ 1 0 ≠ 0) :
    ∀ j r c, IsAlgebraic ↥K (A j r c) := by
  let U := A i₀
  let V := A i₁
  let C := TraceDimension.GaugeField.offdiagCommutator U V
  let W := wordSpan K A
  have hg : ∀ j, A j ∈ W := generator_mem_span K A
  have hflip (j : Fin p) : TraceDimension.GaugeField.flipOffdiag (A j) ∈ W := by
    have h := congrArg flipOffdiag (congrFun hfixed j)
    change flipOffdiag (flipOffdiag (wordTuple half A j)) = flipOffdiag (A j) at h
    rw [flip_involutive] at h
    change flipOffdiag (A j) ∈ W
    rw [← h]
    exact signed_mem_span K A _
  have hC : C ∈ W := by
    exact W.sub_mem
      (mul_mem_wordSpan K A (W.sub_mem (hg i₀) (hflip i₀)) (W.sub_mem (hg i₁) (hflip i₁)))
      (mul_mem_wordSpan K A (W.sub_mem (hg i₁) (hflip i₁)) (W.sub_mem (hg i₀) (hflip i₀)))
  have htr {T : Matrix (Fin 2) (Fin 2) L} (hT : T ∈ W) : T.trace ∈ K :=
    trace_mem_of_wordSpan K A hword hT
  intro j
  have hU : U ∈ W := hg i₀
  have hX : A j ∈ W := hg j
  have hUX := mul_mem_wordSpan K A hU hX
  exact TraceDimension.GaugeField.gauged_entries_algebraic K U V (A j) hκ hdet hbK hb hc
    (htr (mul_mem_wordSpan K A hC hC)) (htr hU) (htr (mul_mem_wordSpan K A hC hU))
    (htr hX) (htr (mul_mem_wordSpan K A hC hX)) (htr hUX) (htr (mul_mem_wordSpan K A hC hUX))

end TurkChart



namespace TurkChart

open Matrix

theorem split_tuple_product {R : Type*} [CommRing R] {p : ℕ}
    (A : Tuple R p) {j : ℕ} (hj : j + 1 < p) :
    tupleProduct A = ((List.ofFn A).take j).prod *
      (A ⟨j, by omega⟩ * A ⟨j + 1, hj⟩) * ((List.ofFn A).drop (j + 2)).prod := by
  let l := List.ofFn A
  have h₀ : j < l.length := by simp [l]; omega
  have h₁ : j + 1 < l.length := by simpa [l] using hj
  have h := List.take_append_drop j l
  rw [List.drop_eq_getElem_cons h₀, List.drop_eq_getElem_cons h₁] at h
  unfold tupleProduct
  change l.prod = _
  nth_rw 1 [← h]
  simp [l, mul_assoc]

private theorem isUnit_prod_of_mem {M : Type*} [Monoid M] (l : List M)
    (h : ∀ x ∈ l, IsUnit x) : IsUnit l.prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons]
    exact (h x List.mem_cons_self).mul (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem eq_pair_of_product {R : Type*} [CommRing R] {p : ℕ}
    (A B : Tuple R p) {j : ℕ} (hj : j + 1 < p)
    (hd : ∀ i, (A i).det = 1)
    (h : ∀ i : Fin p, i.val ≠ j → i.val ≠ j+1 → A i = B i)
    (hp : tupleProduct A = tupleProduct B) :
    A ⟨j, by omega⟩ * A ⟨j + 1, hj⟩ = B ⟨j, by omega⟩ * B ⟨j + 1, hj⟩ := by
  have hpre : (List.ofFn A).take j = (List.ofFn B).take j := by
    apply List.ext_getElem
    · simp
    · intro m ha hb
      have hm : m < j := by simp at ha; omega
      simp only [List.getElem_take, List.getElem_ofFn]
      exact h _ (by simp; omega) (by simp; omega)
  have hpost : (List.ofFn A).drop (j + 2) = (List.ofFn B).drop (j + 2) := by
    apply List.ext_getElem
    · simp
    · intro m ha hb
      simp only [List.getElem_drop, List.getElem_ofFn]
      exact h _ (by simp; omega) (by simp; omega)
  have hunit (T : Matrix (Fin 2) (Fin 2) R) (hT : T ∈ List.ofFn A) : IsUnit T := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hT
    exact (Matrix.isUnit_iff_isUnit_det _).2 (hd i ▸ isUnit_one)
  have hUpre := isUnit_prod_of_mem ((List.ofFn A).take j)
    (fun x hx => hunit x (List.mem_of_mem_take hx))
  have hUpost := isUnit_prod_of_mem ((List.ofFn A).drop (j + 2))
    (fun x hx => hunit x (List.mem_of_mem_drop hx))
  rw [split_tuple_product A hj, split_tuple_product B hj, ← hpre, ← hpost] at hp
  exact hUpre.mul_left_cancel (hUpost.mul_right_cancel hp)

theorem fixed_of_equations {R : Type*} [CommRing R] [IsDomain R] {p : ℕ}
    (half : WordTuple p) (A : Tuple R p) (t : R) {j : ℕ} (hj : j + 1 < p)
    (hd : ∀ i, (A i).det = 1) (ht : ∀ i, (A i).trace = t)
    (htrace : ∀ i, (psi half A i).trace = t)
    (hreflect : tupleProduct (psi half A) = TurkPairChart.reflect (tupleProduct A))
    (hb : ∀ i, A i 0 1 ≠ 0)
    (hrest : ∀ i : Fin p, i.val ≠ j → i.val ≠ j+1 →
      psi half A i 0 0 = A i 0 0 ∧ psi half A i 0 1 = A i 0 1)
    (hdiag : tupleProduct A 0 0 = tupleProduct A 1 1)
    (hjentry : psi half A ⟨j, by omega⟩ 0 1 = A ⟨j, by omega⟩ 0 1)
    (hpivot : pivot half A t ⟨j, by omega⟩ ⟨j+1,hj⟩ ≠ 0) : psi half A = A := by
  have hprod := hreflect.trans ((TurkPairChart.reflect_eq_self (tupleProduct A)).mpr hdiag)
  have hrest' (i : Fin p) (hi : i.val ≠ j) (hi' : i.val ≠ j+1) : psi half A i = A i := by
    obtain ⟨ha, hb'⟩ := hrest i hi hi'
    exact first_row_identifies (psi half A i) (A i) (psi_det half A hd i) (hd i)
      ((htrace i).trans (ht i).symm) ha hb' (hb' ▸ hb i)
  let i₀ : Fin p := ⟨j, by omega⟩
  let i₁ : Fin p := ⟨j + 1, hj⟩
  have hp := eq_pair_of_product A (psi half A) hj hd (fun i hi hi' => (hrest' i hi hi').symm) hprod.symm
  have hpair := TurkPairChart.eq_of_common_product_trace_upper (A i₀) (psi half A i₀)
    (A i₁) (psi half A i₁) (A i₀ * A i₁) t (hd i₀) (psi_det half A hd i₀)
    (ht i₀) (htrace i₀) (ht i₁) (htrace i₁) rfl hp.symm hjentry hpivot
  funext i
  by_cases hi : i.val = j
  · have he : i = i₀ := Fin.ext hi
    exact he ▸ hpair.1
  by_cases hi' : i.val = j+1
  · have he : i = i₁ := Fin.ext hi'
    exact he ▸ hpair.2
  exact hrest' i hi hi'

end TurkChart



namespace TurkChart

open Matrix

abbrev Key (p : ℕ) := Option (Fin p × Fin 3)
abbrev Poly (p : ℕ) := MvPolynomial (Fin (p * 3 + 1)) ℂ

noncomputable def keyEquiv (p : ℕ) : Key p ≃ Fin (p * 3 + 1) :=
  Fintype.equivFinOfCardEq (by simp)

noncomputable def coordinate {p : ℕ} (k : Key p) : Poly p :=
  MvPolynomial.X (keyEquiv p k)

noncomputable def traceCoordinate (p : ℕ) : Poly p := coordinate none

noncomputable def universalTuple (p : ℕ) : Tuple (Poly p) p := fun i =>
  let a := coordinate (some (i, 0))
  let b := coordinate (some (i, 1))
  let c := coordinate (some (i, 2))
  !![a, b; c, traceCoordinate p - a]

noncomputable def openPolynomial {p : ℕ} (half : WordTuple p) {j : ℕ} (hj : j+1 < p) : Poly p :=
  let A := universalTuple p
  let i₀ : Fin p := ⟨j, by omega⟩
  let i₁ : Fin p := ⟨j+1, hj⟩
  (∏ i, A i 0 1) * pivot half A (traceCoordinate p) i₀ i₁ *
    pairKappa (A i₀) (A i₁) * A i₀ 1 0

abbrev Open {p : ℕ} (half : WordTuple p) {j : ℕ} (hj : j+1 < p) :=
  Localization.Away (openPolynomial half hj)

structure DihedralPoint {p : ℕ} (half : WordTuple p) {j : ℕ} (hj : j+1 < p) where
  t : ℂ
  A : Tuple ℂ p
  det_eq : ∀ i, (A i).det = 1
  trace_eq : ∀ i, (A i).trace = t
  fixed : psi half A = A
  upper : ∀ i, A i 0 1 ≠ 0
  lower : A ⟨j, by omega⟩ 1 0 ≠ 0
  pivot : TurkChart.pivot half A t ⟨j, by omega⟩ ⟨j+1, hj⟩ ≠ 0
  kappa : pairKappa (A ⟨j, by omega⟩) (A ⟨j+1, hj⟩) ≠ 0

def DihedralPoint.keyValue {p : ℕ} {half : WordTuple p} {j : ℕ} {hj : j+1 < p}
    (x : DihedralPoint half hj) : Key p → ℂ
  | none => x.t
  | some (i, c) => if c = 0 then x.A i 0 0 else if c = 1 then x.A i 0 1 else x.A i 1 0

noncomputable def DihedralPoint.coordinates {p : ℕ} {half : WordTuple p} {j : ℕ} {hj : j+1 < p}
    (x : DihedralPoint half hj) : Fin (p * 3 + 1) → ℂ := x.keyValue ∘ (keyEquiv p).symm

theorem point_eval_coordinate {p : ℕ} {half : WordTuple p} {j : ℕ} {hj : j+1 < p}
    (x : DihedralPoint half hj) (k : Key p) :
    MvPolynomial.aeval (R := ℂ) x.coordinates (coordinate k) = x.keyValue k := by
  simp [coordinate, DihedralPoint.coordinates]

theorem point_eval_tuple {p : ℕ} {half : WordTuple p} {j : ℕ} {hj : j+1 < p}
    (x : DihedralPoint half hj) (i : Fin p) :
    (MvPolynomial.aeval (R := ℂ) x.coordinates).toRingHom.mapMatrix (universalTuple p i) = x.A i := by
  have hdiag : x.t - x.A i 0 0 = x.A i 1 1 := by
    have h := x.trace_eq i
    rw [Matrix.trace_fin_two] at h
    linear_combination -h
  have hcoord (k : Key p) : MvPolynomial.eval x.coordinates (coordinate k) = x.keyValue k :=
    point_eval_coordinate x k
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [universalTuple, traceCoordinate, hcoord, DihedralPoint.keyValue, hdiag,
      RingHom.mapMatrix_apply, AlgHom.toRingHom_eq_coe]

theorem point_eval_open {p : ℕ} {half : WordTuple p} {j : ℕ} {hj : j+1 < p}
    (x : DihedralPoint half hj) :
    MvPolynomial.aeval (R := ℂ) x.coordinates (openPolynomial half hj) ≠ 0 := by
  let f := (MvPolynomial.aeval (R := ℂ) x.coordinates).toRingHom
  have ha : (fun i => f.mapMatrix (universalTuple p i)) = x.A := funext (point_eval_tuple x)
  change f (openPolynomial half hj) ≠ 0
  simp only [openPolynomial, map_mul, map_prod, map_pivot, map_kappa]
  rw [ha]
  have hk (i : Fin p) (a b : Fin 2) : f (universalTuple p i a b) = x.A i a b :=
    congrFun (congrFun (point_eval_tuple x i) a) b
  have hm (i : Fin p) : f.mapMatrix (universalTuple p i) = x.A i := point_eval_tuple x i
  have ht : f (traceCoordinate p) = x.t := point_eval_coordinate x none
  simp only [hk, ht, hm]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => x.upper i))
    x.pivot) x.kappa) x.lower

abbrev Rest (p j : ℕ) := { i : Fin p // i.val ≠ j ∧ i.val ≠ j+1 }
abbrev EquationIndex (p j : ℕ) := Fin p ⊕ ((Rest p j × Bool) ⊕ Fin 3)

theorem rest_card {p j : ℕ} (hj : j+1 < p) : Fintype.card (Rest p j) = p - 2 := by
  let a : Fin p := ⟨j, by omega⟩
  let b : Fin p := ⟨j+1,hj⟩
  let T := ((Finset.univ : Finset (Fin p)).erase a).erase b
  have hab : b ≠ a := by intro h; dsimp [a,b] at h; simpa using congrArg Fin.val h
  let e : Rest p j ≃ ↥T := Equiv.subtypeEquivRight (fun i => by
    simp [T, a, b, ← Fin.val_inj, and_comm])
  rw [Fintype.card_congr e, Fintype.card_coe]
  unfold T
  rw [Finset.card_erase_of_mem (by simp [hab]), Finset.card_erase_of_mem (Finset.mem_univ a)]
  simp
  omega

theorem equationIndex_card {p j : ℕ} (hj : j+1 < p) :
    Fintype.card (EquationIndex p j) + 2 = p * 3 + 1 := by
  simp only [EquationIndex, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool,
    rest_card hj]
  omega

noncomputable def equationPolynomial {p : ℕ} (half : WordTuple p) {j : ℕ} (hj : j+1 < p)
    (b₀ : ℂ) (e : EquationIndex p j) : Poly p :=
  let A := universalTuple p
  let A' := psi half A
  let i₀ : Fin p := ⟨j, by omega⟩
  match e with
  | .inl i => (A i).det - 1
  | .inr (.inl (i, c)) =>
    let col : Fin 2 := if c then 1 else 0
    A' i.val 0 col - A i.val 0 col
  | .inr (.inr r) =>
    if r = 0 then tupleProduct A 0 0 - tupleProduct A 1 1
    else if r = 1 then A' i₀ 0 1 - A i₀ 0 1
    else A i₀ 0 1 - MvPolynomial.C b₀

noncomputable def equations {p : ℕ} (half : WordTuple p) {j : ℕ} (hj : j+1 < p) (b₀ : ℂ) :
    Finset (Open half hj) := by
  classical
  exact Finset.univ.image (fun e : EquationIndex p j =>
    algebraMap (Poly p) (Open half hj) (equationPolynomial half hj b₀ e))

abbrev ChartQuotient {p : ℕ} (half : WordTuple p) {j : ℕ} (hj : j+1 < p) (b₀ : ℂ) :=
  Open half hj ⧸ Ideal.span (↑(equations half hj b₀) : Set (Open half hj))

noncomputable def gaugeValue {p : ℕ} {half : WordTuple p} {j : ℕ} {hj : j+1 < p}
    (x : DihedralPoint half hj) : ℂ := x.A ⟨j, by omega⟩ 0 1

theorem point_eq_eval {p : ℕ} {half : WordTuple p} {j : ℕ} {hj : j+1 < p}
    (x : DihedralPoint half hj)
    (hreflect : ∀ (A : Tuple ℂ p), (∀ i, (A i).det = 1) →
      tupleProduct (psi half A) = TurkPairChart.reflect (tupleProduct A))
    (e : EquationIndex p j) :
    MvPolynomial.aeval (R := ℂ) x.coordinates (equationPolynomial half hj (gaugeValue x) e) = 0 := by
  let f := (MvPolynomial.aeval (R := ℂ) x.coordinates).toRingHom
  have hA : (fun i => f.mapMatrix (universalTuple p i)) = x.A := funext (point_eval_tuple x)
  have hval (i : Fin p) (a b : Fin 2) : f (universalTuple p i a b) = x.A i a b :=
    congrFun (congrFun (point_eval_tuple x i) a) b
  have hψ (i : Fin p) (a b : Fin 2) : f (psi half (universalTuple p) i a b) = x.A i a b := by
    have hm := map_psi f half (universalTuple p) i
    rw [hA, x.fixed] at hm
    exact congrFun (congrFun hm a) b
  have hp (a b : Fin 2) : f (tupleProduct (universalTuple p) a b) = tupleProduct x.A a b := by
    have hm := map_tupleProduct f (universalTuple p)
    rw [hA] at hm
    exact congrFun (congrFun hm a) b
  have ht : tupleProduct x.A 0 0 = tupleProduct x.A 1 1 := by
    have h := hreflect x.A x.det_eq
    rw [x.fixed] at h
    exact (TurkPairChart.reflect_eq_self _).mp h.symm
  have hfC (a : ℂ) : f (MvPolynomial.C a) = a := by simp [f]
  change f (equationPolynomial half hj (gaugeValue x) e) = 0
  rcases e with i | (⟨i, col⟩ | r)
  · simp only [equationPolynomial, map_sub, map_one, RingHom.map_det, point_eval_tuple, x.det_eq,
      sub_self, f]
  · cases col <;> simp [equationPolynomial, hval, hψ, map_sub]
  · fin_cases r <;> simp [equationPolynomial, hp, hval, hψ, ht, gaugeValue, hfC]

theorem chart_dimension {p : ℕ} {half : WordTuple p} {j : ℕ} {hj : j+1 < p}
    (x : DihedralPoint half hj)
    (hreflect : ∀ (A : Tuple ℂ p), (∀ i, (A i).det = 1) →
      tupleProduct (psi half A) = TurkPairChart.reflect (tupleProduct A)) :
    (2 : WithBot ℕ∞) ≤ ringKrullDim (ChartQuotient half hj (gaugeValue x)) := by
  classical
  obtain ⟨ev, hev, hh⟩ := TraceDimension.height_eval_away_ge x.coordinates (openPolynomial half hj)
    (point_eval_open x)
  let P := RingHom.ker ev
  let : P.IsPrime := RingHom.ker_isPrime ev
  have hsubset : (↑(equations half hj (gaugeValue x)) : Set (Open half hj)) ⊆ P := by
    intro z hz
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hz
    change ev (algebraMap (Poly p) (Open half hj) (equationPolynomial half hj (gaugeValue x) e)) = 0
    rw [← RingHom.comp_apply, hev]
    exact point_eq_eval x hreflect e
  have hc : (equations half hj (gaugeValue x)).card + 2 ≤ p * 3 + 1 := by
    rw [← equationIndex_card hj]
    exact Nat.add_le_add_right (Finset.card_image_le.trans_eq Finset.card_univ) _
  have hc' : (↑((equations half hj (gaugeValue x)).card + 2) : ℕ∞) ≤
      (↑(p * 3 + 1) : ℕ∞) := by exact_mod_cast hc
  exact TraceDimension.two_le_quotient_of_equation_count P _ hsubset (hc'.trans hh)

end TurkChart



namespace TurkChart

open Matrix

abbrev Domain {p : ℕ} (half : WordTuple p) {j : ℕ} (hj : j+1 < p) (b₀ : ℂ)
    (P : Ideal (ChartQuotient half hj b₀)) := ChartQuotient half hj b₀ ⧸ P

set_option maxHeartbeats 1000000 in
noncomputable def openToDomain {p : ℕ} {half : WordTuple p} {j : ℕ} {hj : j+1 < p} {b₀ : ℂ}
    (P : Ideal (ChartQuotient half hj b₀)) : Open half hj →ₐ[ℂ] Domain half hj b₀ P := by
  let f : Open half hj →ₐ[ℂ] ChartQuotient half hj b₀ :=
    Ideal.Quotient.mkₐ ℂ (Ideal.span (↑(equations half hj b₀) : Set (Open half hj)))
  let g : ChartQuotient half hj b₀ →ₐ[ℂ] Domain half hj b₀ P := Ideal.Quotient.mkₐ ℂ P
  exact g.comp f

set_option maxHeartbeats 1000000 in
theorem openToDomain_surjective {p : ℕ} {half : WordTuple p} {j : ℕ} {hj : j+1 < p} {b₀ : ℂ}
    (P : Ideal (ChartQuotient half hj b₀)) : Function.Surjective (openToDomain P) :=
  (Ideal.Quotient.mkₐ_surjective ℂ P).comp (Ideal.Quotient.mkₐ_surjective ℂ _)

set_option maxHeartbeats 1000000 in
noncomputable def polyToDomain {p : ℕ} {half : WordTuple p} {j : ℕ} {hj : j+1 < p} {b₀ : ℂ}
    (P : Ideal (ChartQuotient half hj b₀)) : Poly p →ₐ[ℂ] Domain half hj b₀ P :=
  (openToDomain P).comp (IsScalarTower.toAlgHom ℂ (Poly p) (Open half hj))

instance finiteType_open {p : ℕ} {half : WordTuple p} {j : ℕ} {hj : j+1 < p} :
    Algebra.FiniteType ℂ (Open half hj) := by
  let : Algebra.FinitePresentation (Poly p) (Open half hj) :=
    IsLocalization.Away.finitePresentation (openPolynomial half hj)
  exact Algebra.FiniteType.trans (S := Poly p) inferInstance inferInstance

noncomputable def domainTuple {p : ℕ} {half : WordTuple p} {j : ℕ} {hj : j+1 < p} {b₀ : ℂ}
    (P : Ideal (ChartQuotient half hj b₀)) : Tuple (Domain half hj b₀ P) p :=
  fun i => (polyToDomain P).toRingHom.mapMatrix (universalTuple p i)

noncomputable def domainTrace {p : ℕ} {half : WordTuple p} {j : ℕ} {hj : j+1 < p} {b₀ : ℂ}
    (P : Ideal (ChartQuotient half hj b₀)) : Domain half hj b₀ P :=
  polyToDomain P (traceCoordinate p)

theorem equation_zero {p : ℕ} {half : WordTuple p} {j : ℕ} {hj : j+1 < p} {b₀ : ℂ}
    (P : Ideal (ChartQuotient half hj b₀)) (e : EquationIndex p j) :
    polyToDomain P (equationPolynomial half hj b₀ e) = 0 := by
  classical
  let f := algebraMap (Poly p) (Open half hj)
  have h : f (equationPolynomial half hj b₀ e) ∈
      Ideal.span (↑(equations half hj b₀) : Set (Open half hj)) := by
    apply Ideal.subset_span
    exact Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩
  have hq := Ideal.Quotient.eq_zero_iff_mem.mpr h
  change Ideal.Quotient.mk P
    (Ideal.Quotient.mk _ (f (equationPolynomial half hj b₀ e))) = 0
  rw [hq, map_zero]

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem domain_det {p : ℕ} {half : WordTuple p} {j : ℕ} {hj : j+1 < p} {b₀ : ℂ}
    (P : Ideal (ChartQuotient half hj b₀)) (i : Fin p) : (domainTuple P i).det = 1 := by
  let f : Poly p →+* Domain half hj b₀ P := (polyToDomain P).toRingHom
  have h := equation_zero P (.inl i)
  change f ((universalTuple p i).det - 1) = 0 at h
  rw [Matrix.det_fin_two] at h ⊢
  simp only [map_sub f, map_mul f, map_one f] at h
  change f (universalTuple p i 0 0) * f (universalTuple p i 1 1) -
    f (universalTuple p i 0 1) * f (universalTuple p i 1 0) = 1
  exact sub_eq_zero.mp h

theorem domain_trace {p : ℕ} {half : WordTuple p} {j : ℕ} {hj : j+1 < p} {b₀ : ℂ}
    (P : Ideal (ChartQuotient half hj b₀)) (i : Fin p) : (domainTuple P i).trace = domainTrace P := by
  simp [domainTuple, universalTuple, Matrix.trace_fin_two, RingHom.mapMatrix_apply, domainTrace]

private theorem eval_open_nonzero {R : Type*} [CommRing R] [IsDomain R]
    {p : ℕ} {half : WordTuple p} {j : ℕ} {hj : j+1 < p}
    (f : Poly p →+* R) (h : f (openPolynomial half hj) ≠ 0) :
    let A : Tuple R p := fun i => f.mapMatrix (universalTuple p i)
    (∀ i, A i 0 1 ≠ 0) ∧
      pivot half A (f (traceCoordinate p)) ⟨j, by omega⟩ ⟨j+1, hj⟩ ≠ 0 ∧
      pairKappa (A ⟨j, by omega⟩) (A ⟨j+1, hj⟩) ≠ 0 ∧
      A ⟨j, by omega⟩ 1 0 ≠ 0 := by
  let A : Tuple R p := fun i => f.mapMatrix (universalTuple p i)
  let i₀ : Fin p := ⟨j, by omega⟩
  let i₁ : Fin p := ⟨j+1, hj⟩
  have hmap : f (openPolynomial half hj) = (∏ i, A i 0 1) *
      pivot half A (f (traceCoordinate p)) i₀ i₁ *
      pairKappa (A i₀) (A i₁) * A i₀ 1 0 := by
    unfold openPolynomial
    simp only [map_mul f, map_prod f, map_pivot f, map_kappa f]
    rfl
  rw [hmap] at h
  obtain ⟨h, hd⟩ := mul_ne_zero_iff.mp h
  obtain ⟨h, hc⟩ := mul_ne_zero_iff.mp h
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp h
  exact ⟨fun i => Finset.prod_ne_zero_iff.mp ha i (Finset.mem_univ i), hb, hc, hd⟩

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem domain_nonzero {p : ℕ} {half : WordTuple p} {j : ℕ} {hj : j+1 < p} {b₀ : ℂ}
    (P : Ideal (ChartQuotient half hj b₀)) [P.IsPrime] :
    (∀ i, domainTuple P i 0 1 ≠ 0) ∧
      pivot half (domainTuple P) (domainTrace P) ⟨j, by omega⟩ ⟨j+1, hj⟩ ≠ 0 ∧
      pairKappa (domainTuple P ⟨j, by omega⟩) (domainTuple P ⟨j+1, hj⟩) ≠ 0 ∧
      domainTuple P ⟨j, by omega⟩ 1 0 ≠ 0 := by
  have hu : IsUnit (polyToDomain P (openPolynomial half hj)) := by
    change IsUnit ((openToDomain P) (algebraMap (Poly p) (Open half hj) (openPolynomial half hj)))
    exact (IsLocalization.Away.algebraMap_isUnit (S := Open half hj)
      (openPolynomial half hj)).map (openToDomain P).toRingHom
  have h : polyToDomain P (openPolynomial half hj) ≠ (0 : Domain half hj b₀ P) :=
    @IsUnit.ne_zero (Domain half hj b₀ P) _ _ _ hu
  exact eval_open_nonzero (R := Domain half hj b₀ P) (polyToDomain P).toRingHom h

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem domain_gauge {p : ℕ} {half : WordTuple p} {j : ℕ} {hj : j+1 < p} {b₀ : ℂ}
    (P : Ideal (ChartQuotient half hj b₀)) :
    domainTuple (half := half) (hj := hj) (b₀ := b₀) P ⟨j, by omega⟩ 0 1 =
      (polyToDomain (half := half) (hj := hj) (b₀ := b₀) P) (MvPolynomial.C b₀) := by
  let i : Fin p := ⟨j, by omega⟩
  let f : Poly p →ₐ[ℂ] Domain half hj b₀ P := polyToDomain P
  have h := equation_zero P (.inr (.inr 2))
  change f (universalTuple p i 0 1 - MvPolynomial.C b₀) = 0 at h
  rw [map_sub f] at h
  exact sub_eq_zero.mp h

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem domain_fixed {p : ℕ} {half : WordTuple p} {j : ℕ} {hj : j+1 < p} {b₀ : ℂ}
    (P : Ideal (ChartQuotient half hj b₀)) [P.IsPrime]
    (htrace : ∀ i, (psi half (domainTuple P) i).trace = domainTrace P)
    (hreflect : tupleProduct (psi half (domainTuple P)) = TurkPairChart.reflect (tupleProduct (domainTuple P))) :
    psi half (domainTuple P) = domainTuple P := by
  let A := domainTuple P
  let f : Poly p →+* Domain half hj b₀ P := (polyToDomain P).toRingHom
  have hψ (i : Fin p) (r c : Fin 2) : f (psi half (universalTuple p) i r c) = psi half A i r c := by
    have hm := map_psi (R := Poly p) (S := Domain half hj b₀ P) f half (universalTuple p) i
    exact congrFun (congrFun hm r) c
  have hprod (r c : Fin 2) : f (tupleProduct (universalTuple p) r c) = tupleProduct A r c := by
    have hm := map_tupleProduct (R := Poly p) (S := Domain half hj b₀ P) f (universalTuple p)
    exact congrFun (congrFun hm r) c
  have hA (i : Fin p) (r c : Fin 2) : f (universalTuple p i r c) = A i r c := rfl
  have hn := domain_nonzero P
  apply fixed_of_equations half A (domainTrace P) hj (domain_det P) (domain_trace P)
    htrace hreflect hn.1
  · intro i hi hi'
    let i' : Rest p j := ⟨i, hi, hi'⟩
    constructor <;> apply sub_eq_zero.mp
    · have h := equation_zero P (.inr (.inl (i', false)))
      change f (equationPolynomial half hj b₀ _) = 0 at h
      simpa [equationPolynomial, hψ, hA] using h
    · have h := equation_zero P (.inr (.inl (i', true)))
      change f (equationPolynomial half hj b₀ _) = 0 at h
      simpa [equationPolynomial, hψ, hA] using h
  · apply sub_eq_zero.mp
    have h := equation_zero P (.inr (.inr 0))
    change f (equationPolynomial half hj b₀ _) = 0 at h
    simpa [equationPolynomial, hprod] using h
  · apply sub_eq_zero.mp
    have h := equation_zero P (.inr (.inr 1))
    change f (equationPolynomial half hj b₀ _) = 0 at h
    simpa [equationPolynomial, hψ, hA] using h
  · exact hn.2.1

end TurkChart



namespace TurkChart

open TraceDimension.WordTraces Matrix

/-- The trace point space into which the half-braid fixed chart maps. -/
structure PointSpace {p : ℕ} (half : WordTuple p) where
  Points : Type
  matrices : Points → Tuple ℂ p
  det_eq : ∀ s i, (matrices s i).det = 1
  realized : ∀ A : Tuple ℂ p, (∀ i, (A i).det = 1) → psi half A = A →
    ∃ s, matrices s = A

noncomputable def spaceTrace {p : ℕ} {half : WordTuple p} (S : PointSpace half)
    (w : Word p) (s : S.Points) : ℂ := signedTrace (S.matrices s) w

noncomputable def spaceAlgebra {p : ℕ} {half : WordTuple p} (S : PointSpace half) :
    Subalgebra ℂ (S.Points → ℂ) := Algebra.adjoin ℂ (Set.range (spaceTrace S))

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem spaceAlgebra_finiteType {p : ℕ} {half : WordTuple p} (S : PointSpace half) :
    Algebra.FiniteType ℂ (spaceAlgebra S) := by
  let M : Tuple (S.Points → ℂ) p := fun i a b s => S.matrices s i a b
  have hdet (i : Fin p) : (M i).det = 1 := by
    funext s
    rw [Matrix.det_fin_two]
    change S.matrices s i 0 0 * S.matrices s i 1 1 -
      S.matrices s i 0 1 * S.matrices s i 1 0 = 1
    simpa only [Matrix.det_fin_two] using S.det_eq s i
  have htr : signedTrace M = spaceTrace S := by
    funext w s
    let ev := Pi.evalRingHom (fun _ : S.Points => ℂ) s
    change ev (signedTrace M w) = signedTrace (S.matrices s) w
    exact map_signedTrace ev M w
  unfold spaceAlgebra
  rw [← htr]
  exact finiteType_signedTraces M hdet

theorem map_reflect {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix (Fin 2) (Fin 2) R) : f.mapMatrix (TurkPairChart.reflect A) =
      TurkPairChart.reflect (f.mapMatrix A) := by
  ext a b
  fin_cases a <;> fin_cases b <;> rfl

section

variable {p : ℕ} {half : WordTuple p} {j : ℕ} {hj : j+1 < p} {b₀ : ℂ}
variable (P : Ideal (ChartQuotient half hj b₀))

instance chart_domain_finiteType : Algebra.FiniteType ℂ (Domain half hj b₀ P) :=
  Algebra.FiniteType.of_surjective (openToDomain P) (openToDomain_surjective P)

instance chart_domain_isReduced [P.IsPrime] : IsReduced (Domain half hj b₀ P) :=
  (Ideal.isRadical_iff_quotient_reduced P).mp (show P.IsPrime from inferInstance).isRadical

noncomputable def evaluatedTuple (χ : Domain half hj b₀ P →ₐ[ℂ] ℂ) : Tuple ℂ p :=
  fun i => χ.toRingHom.mapMatrix (domainTuple P i)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem evaluated_det (χ : Domain half hj b₀ P →ₐ[ℂ] ℂ) (i : Fin p) :
    (evaluatedTuple P χ i).det = 1 := by
  let f := χ.toRingHom
  have h := congrArg f (domain_det P i)
  rw [Matrix.det_fin_two] at h ⊢
  simp only [map_sub f, map_mul f, map_one f] at h
  exact h

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem evaluated_trace (χ : Domain half hj b₀ P →ₐ[ℂ] ℂ) (i : Fin p) :
    (evaluatedTuple P χ i).trace = χ (domainTrace P) := by
  have h := AddMonoidHom.map_trace χ.toRingHom (domainTuple P i)
  rw [domain_trace] at h
  exact h.symm

variable [P.IsPrime]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem domain_fixed_of_complex
    (htrace : ∀ (A : Tuple ℂ p) (t : ℂ), (∀ i, (A i).det = 1) →
      (∀ i, (A i).trace = t) → ∀ i, (psi half A i).trace = t)
    (hreflect : ∀ (A : Tuple ℂ p), (∀ i, (A i).det = 1) →
      tupleProduct (psi half A) = TurkPairChart.reflect (tupleProduct A)) :
    psi half (domainTuple P) = domainTuple P := by
  apply domain_fixed P
  · intro i
    apply sub_eq_zero.mp
    apply TurkAffineChart.rational_points_separate (K := ℂ) (B := Domain half hj b₀ P)
    intro χ
    let f := χ.toRingHom
    have hm := map_psi f half (domainTuple P) i
    have ht : f (psi half (domainTuple P) i).trace = (psi half (evaluatedTuple P χ) i).trace :=
      (AddMonoidHom.map_trace f _).trans (congrArg Matrix.trace hm)
    change f (_ - _) = (0 : ℂ)
    rw [map_sub f, ht, htrace (evaluatedTuple P χ) _ (evaluated_det P χ) (evaluated_trace P χ)]
    change f (domainTrace P) - f (domainTrace P) = 0
    exact sub_self _
  · ext a b
    apply sub_eq_zero.mp
    apply TurkAffineChart.rational_points_separate (K := ℂ) (B := Domain half hj b₀ P)
    intro χ
    let f := χ.toRingHom
    have hψ : (fun i => f.mapMatrix (psi half (domainTuple P) i)) =
        psi half (evaluatedTuple P χ) := funext (map_psi f half (domainTuple P))
    have hl := map_tupleProduct f (psi half (domainTuple P))
    rw [hψ, hreflect (evaluatedTuple P χ) (evaluated_det P χ)] at hl
    have hr : f.mapMatrix (TurkPairChart.reflect (tupleProduct (domainTuple P))) =
        TurkPairChart.reflect (tupleProduct (evaluatedTuple P χ)) :=
      (map_reflect f _).trans (congrArg TurkPairChart.reflect (map_tupleProduct f (domainTuple P)))
    have hh := congrFun (congrFun (hl.trans hr.symm) a) b
    change f (_ - _) = (0 : ℂ)
    rw [map_sub f]
    exact sub_eq_zero.mpr hh

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem realizes_space_trace (S : PointSpace half) (hfixed : psi half (domainTuple P) = domainTuple P)
    (χ : Domain half hj b₀ P →ₐ[ℂ] ℂ) : ∃ x : S.Points,
    ∀ w, χ (signedTrace (domainTuple P) w) = spaceTrace S w x := by
  let f := χ.toRingHom
  have hψ : psi half (evaluatedTuple P χ) = evaluatedTuple P χ := by
    funext i
    have e := map_psi f half (domainTuple P) i
    rw [hfixed] at e
    exact e.symm
  obtain ⟨x, hx⟩ := S.realized (evaluatedTuple P χ) (evaluated_det P χ) hψ
  refine ⟨x, fun w => ?_⟩
  calc
    χ (signedTrace (domainTuple P) w) = signedTrace (evaluatedTuple P χ) w :=
      map_signedTrace f (domainTuple P) w
    _ = spaceTrace S w x := congrArg (fun A => signedTrace A w) hx.symm

private theorem spaceRange_eq (S : PointSpace half) : spaceAlgebra S =
    (MvPolynomial.aeval (R := ℂ) (spaceTrace S)).range := (MvPolynomial.aeval_range _).symm

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
noncomputable def spaceTraceMap (S : PointSpace half) (hfixed : psi half (domainTuple P) = domainTuple P) :
    spaceAlgebra S →ₐ[ℂ] Domain half hj b₀ P :=
  (TurkAffineChart.restrictToChart (B := Domain half hj b₀ P) (spaceTrace S) (signedTrace (domainTuple P))
      (realizes_space_trace P S hfixed)).comp
    (Subalgebra.equivOfEq _ _ (spaceRange_eq S)).toAlgHom

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem word_trace_in_range (S : PointSpace half) (hfixed : psi half (domainTuple P) = domainTuple P)
    (w : Word p) : signedTrace (domainTuple P) w ∈ (spaceTraceMap P S hfixed).range := by
  let f := MvPolynomial.aeval (R := ℂ) (spaceTrace S)
  let e : spaceAlgebra S ≃ₐ[ℂ] f.range := Subalgebra.equivOfEq _ _ (spaceRange_eq S)
  refine ⟨e.symm (f.rangeRestrict (MvPolynomial.X w)), ?_⟩
  change TurkAffineChart.restrictToChart (B := Domain half hj b₀ P) (spaceTrace S)
    (signedTrace (domainTuple P)) (realizes_space_trace P S hfixed)
    (e (e.symm (f.rangeRestrict (MvPolynomial.X w)))) = _
  rw [AlgEquiv.apply_symm_apply, TurkAffineChart.restrictToChart_apply, MvPolynomial.aeval_X]

end

end TurkChart



namespace TurkChart

open Algebra

section

variable {k A B : Type} [Field k] [CommRing A] [CommRing B] [IsDomain B]
variable [Algebra k A] [Algebra k B]

/-- Extend the inclusion of the trace image to its field of fractions. -/
noncomputable def imageFieldMap (f : A →ₐ[k] B) : FractionRing f.range →ₐ[k] FractionRing B :=
  IsFractionRing.liftAlgHom
    (g := (IsScalarTower.toAlgHom k B (FractionRing B)).comp f.range.val)
    ((IsFractionRing.injective B (FractionRing B)).comp Subtype.val_injective)

/-- The fraction field of the image inside the fraction field of the chart. -/
noncomputable def imageField (f : A →ₐ[k] B) : IntermediateField k (FractionRing B) :=
  (imageFieldMap f).fieldRange

theorem imageField_mem (f : A →ₐ[k] B) {b : B} (hb : b ∈ f.range) :
    algebraMap B (FractionRing B) b ∈ imageField f := by
  refine AlgHom.mem_fieldRange.mpr ⟨algebraMap f.range (FractionRing f.range) ⟨b, hb⟩, ?_⟩
  exact IsFractionRing.lift_algebraMap
    (g := (algebraMap B (FractionRing B)).comp f.range.val.toRingHom)
    ((IsFractionRing.injective B (FractionRing B)).comp Subtype.val_injective) ⟨b, hb⟩

theorem krullDim_le_of_algebraic_fraction_field (f : A →ₐ[k] B)
    [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    (h : Algebra.IsAlgebraic (imageField f) (FractionRing B)) :
    ringKrullDim B ≤ ringKrullDim A := by
  let T := f.range
  let : Algebra.FiniteType k T :=
    Algebra.FiniteType.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  let : Algebra.IsAlgebraic T (FractionRing T) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors T)
  let : Algebra.IsAlgebraic B (FractionRing B) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors B)
  let : Algebra.IsAlgebraic (imageField f) (FractionRing B) := h
  have ht := trdeg_add_eq k T (A := FractionRing T)
  rw [trdeg_eq_zero (R := T) (A := FractionRing T), add_zero] at ht
  have hb := trdeg_add_eq k B (A := FractionRing B)
  rw [trdeg_eq_zero (R := B) (A := FractionRing B), add_zero] at hb
  have hf : Algebra.trdeg k (imageField f) = Algebra.trdeg k (FractionRing B) := by
    have hh := trdeg_add_eq k (imageField f) (A := FractionRing B)
    rw [trdeg_eq_zero (R := imageField f) (A := FractionRing B), add_zero] at hh
    exact hh
  have htf : Algebra.trdeg k (FractionRing T) = Algebra.trdeg k (imageField f) :=
    (imageFieldMap f).equivFieldRange.trdeg_eq
  have dim : ringKrullDim B = ringKrullDim T := by
    rw [TraceDimension.affine_krullDim_eq_trdeg k B, TraceDimension.affine_krullDim_eq_trdeg k T,
      hb, ← hf, ← htf, ← ht]
  rw [dim]
  exact ringKrullDim_le_of_surjective f.rangeRestrict.toRingHom f.rangeRestrict_surjective

end

end TurkChart




namespace TurkChart

open Matrix TraceDimension.WordTraces

private theorem polynomial_mem {R L : Type*} [CommRing R] [Field L] {ι : Type*}
    (f : MvPolynomial ι R →+* L) (E : Subfield L)
    (hc : ∀ c, f (MvPolynomial.C c) ∈ E) (hx : ∀ i, f (MvPolynomial.X i) ∈ E)
    (q : MvPolynomial ι R) : f q ∈ E := by
  induction q using MvPolynomial.induction_on with
  | C c => exact hc c
  | add a b ha hb =>
    rw [map_add f]
    exact E.add_mem ha hb
  | mul_X a i ha => simpa only [map_mul] using E.mul_mem ha (hx i)

private theorem localization_mem {R S L : Type*} [CommRing R] [CommRing S] [Field L]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S] (f : S →+* L) (E : Subfield L)
    (h : ∀ r, f (algebraMap R S r) ∈ E) (s : S) : f s ∈ E := by
  obtain ⟨⟨a,b⟩, hab⟩ := IsLocalization.surj M s
  have hb : f (algebraMap R S b) ≠ 0 := ((IsLocalization.map_units S b).map f).ne_zero
  have hs : f s = f (algebraMap R S a) / f (algebraMap R S b) :=
    (eq_div_iff hb).mpr (by simpa only [map_mul] using congrArg f hab)
  rw [hs]
  exact E.div_mem (h a) (h b)

section

variable {B S : Type} [CommRing B] [IsDomain B] [Algebra ℂ B] [CommRing S] [Algebra ℂ S]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem coordinate_field_algebraic {p : ℕ} {half : WordTuple p} {j : ℕ}
    {hj : j+1 < p} (f : S →ₐ[ℂ] B) (g₀ : Poly p →ₐ[ℂ] B) (u₀ : Open half hj →ₐ[ℂ] B)
    (hu : Function.Surjective u₀)
    (hcomp : ∀ r : Poly p, u₀ (algebraMap (Poly p) (Open half hj) r) = g₀ r)
    (A₀ : Tuple B p) (i₀ i₁ : Fin p) (b₀ : ℂ)
    (hcoords₀ : ∀ (i : Fin p) (c : Fin 3),
      g₀ (coordinate (some (i,c))) =
        if c = 0 then A₀ i 0 0 else if c = 1 then A₀ i 0 1 else A₀ i 1 0)
    (htrace₀ : g₀ (traceCoordinate p) = (A₀ i₀).trace)
    (hfixed : psi half A₀ = A₀) (hword₀ : ∀ w : Word p, signedTrace A₀ w ∈ f.range)
    (hdet₀ : (A₀ i₀).det = 1) (hκ₀ : pairKappa (A₀ i₀) (A₀ i₁) ≠ 0)
    (hupper₀ : A₀ i₀ 0 1 ≠ 0) (hlower₀ : A₀ i₀ 1 0 ≠ 0)
    (hgauge : A₀ i₀ 0 1 = g₀ (MvPolynomial.C b₀)) :
    Algebra.IsAlgebraic (imageField f) (FractionRing B) := by
  let : CharZero (FractionRing B) := charZero_of_injective_algebraMap (algebraMap ℂ (FractionRing B)).injective
  let K : Subfield (FractionRing B) := (imageField f).toSubfield
  let E : Subfield (FractionRing B) := (algebraicClosure ↥K (FractionRing B)).toSubfield
  let ι := algebraMap B (FractionRing B)
  let A : Tuple (FractionRing B) p := fun i => ι.mapMatrix (A₀ i)
  have hconst (c : ℂ) : ι (algebraMap ℂ B c) ∈ K :=
    imageField_mem f (f.range.algebraMap_mem c)
  have hwords (w : Word p) : signedTrace A w ∈ K := by
    change signedTrace (fun i => ι.mapMatrix (A₀ i)) w ∈ K
    rw [← map_signedTrace ι]
    exact imageField_mem f (hword₀ w)
  have hfix : psi half A = A := by
    funext i
    have e := map_psi ι half A₀ i
    rw [hfixed] at e
    exact e.symm
  have hdet : (A i₀).det = 1 := by
    have h := congrArg ι hdet₀
    rw [Matrix.det_fin_two] at h ⊢
    simp only [map_sub ι, map_mul ι, map_one ι] at h
    exact h
  have hκ : pairKappa (A i₀) (A i₁) ≠ 0 := by
    change pairKappa (ι.mapMatrix (A₀ i₀)) (ι.mapMatrix (A₀ i₁)) ≠ 0
    rw [← map_kappa ι]
    exact (map_ne_zero_iff ι (IsFractionRing.injective B (FractionRing B))).mpr hκ₀
  have hupper : A i₀ 0 1 ≠ 0 :=
    (map_ne_zero_iff ι (IsFractionRing.injective B (FractionRing B))).mpr hupper₀
  have hlower : A i₀ 1 0 ≠ 0 :=
    (map_ne_zero_iff ι (IsFractionRing.injective B (FractionRing B))).mpr hlower₀
  have hupperK : A i₀ 0 1 ∈ K := by
    change ι (A₀ i₀ 0 1) ∈ K
    rw [hgauge, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact hconst b₀
  have hentries (i : Fin p) (r c : Fin 2) : A i r c ∈ E :=
    (mem_algebraicClosure_iff (F := ↥K) (E := (FractionRing B))).mpr
      (gauge_entries K half A i₀ i₁ hwords hfix hdet hκ hupperK hupper hlower i r c)
  let g := ι.comp g₀.toRingHom
  have hcoords (k : Key p) : g (coordinate k) ∈ E := by
    cases k with
    | none =>
      change ι (g₀ (traceCoordinate p)) ∈ E
      rw [htrace₀]
      have ht : ι (A₀ i₀).trace = (A i₀).trace := AddMonoidHom.map_trace ι (A₀ i₀)
      rw [ht, Matrix.trace_fin_two]
      exact E.add_mem (hentries i₀ 0 0) (hentries i₀ 1 1)
    | some pair =>
      obtain ⟨i,c⟩ := pair
      change ι (g₀ (coordinate (some (i,c)))) ∈ E
      rw [hcoords₀]
      fin_cases c
      · exact hentries i 0 0
      · exact hentries i 0 1
      · exact hentries i 1 0
  have hKle : K ≤ E := fun z hz => (mem_algebraicClosure_iff (F := ↥K) (E := (FractionRing B))).mpr
    (show IsAlgebraic ↥K (algebraMap ↥K (FractionRing B) ⟨z,hz⟩) from isAlgebraic_algebraMap _)
  have hpoly (r : Poly p) : g r ∈ E := by
    apply polynomial_mem g E _ _ r
    · intro c
      change ι (g₀ (MvPolynomial.C c)) ∈ E
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      exact hKle (hconst c)
    · intro i
      simpa only [coordinate, Equiv.apply_symm_apply] using hcoords ((keyEquiv p).symm i)
  let u := ι.comp u₀.toRingHom
  have hloc (r : Poly p) : u (algebraMap (Poly p) (Open half hj) r) ∈ E := by
    change ι (u₀ (algebraMap (Poly p) (Open half hj) r)) ∈ E
    rw [hcomp]
    exact hpoly r
  have hopen (r : Open half hj) : u r ∈ E :=
    localization_mem (Submonoid.powers (openPolynomial half hj)) u E hloc r
  have hbase (b : B) : ι b ∈ E := by
    obtain ⟨a,rfl⟩ := hu b
    exact hopen a
  have hfull (l : (FractionRing B)) : l ∈ E :=
    localization_mem (nonZeroDivisors B) (RingHom.id (FractionRing B)) E hbase l
  change Algebra.IsAlgebraic ↥K (FractionRing B)
  exact ⟨fun l => (mem_algebraicClosure_iff (F := ↥K) (E := (FractionRing B))).mp (hfull l)⟩

end

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem chart_field_algebraic {p : ℕ} {half : WordTuple p} {j : ℕ} {hj : j+1 < p} {b₀ : ℂ}
    (P : Ideal (ChartQuotient half hj b₀)) [P.IsPrime] (S : PointSpace half)
    (hfixed : psi half (domainTuple P) = domainTuple P) :
    Algebra.IsAlgebraic
      (imageField (k := ℂ) (A := ↥(spaceAlgebra S)) (B := Domain half hj b₀ P) (spaceTraceMap P S hfixed))
      (FractionRing (Domain half hj b₀ P)) := by
  let i₀ : Fin p := ⟨j, by omega⟩
  let i₁ : Fin p := ⟨j+1, hj⟩
  have hn := domain_nonzero P
  apply coordinate_field_algebraic (B := Domain half hj b₀ P) (S := ↥(spaceAlgebra S))
    (half := half) (hj := hj) (spaceTraceMap P S hfixed) (polyToDomain P) (openToDomain P)
    (openToDomain_surjective P) (fun _ => rfl) (domainTuple P) i₀ i₁ b₀
  · intro i c
    fin_cases c <;> rfl
  · exact (domain_trace P i₀).symm
  · exact hfixed
  · exact word_trace_in_range P S hfixed
  · exact domain_det P i₀
  · exact hn.2.2.1
  · exact hn.1 i₀
  · exact hn.2.2.2
  · exact domain_gauge P

set_option maxHeartbeats 1000000 in
/-- A nondegenerate dihedral point yields a two-dimensional trace component. -/
theorem two_le_spaceAlgebra {p : ℕ} {half : WordTuple p} {j : ℕ} {hj : j+1 < p}
    (S : PointSpace half) (x : DihedralPoint half hj)
    (htrace : ∀ (A : Tuple ℂ p) (t : ℂ), (∀ i, (A i).det = 1) →
      (∀ i, (A i).trace = t) → ∀ i, (psi half A i).trace = t)
    (hreflect : ∀ (A : Tuple ℂ p), (∀ i, (A i).det = 1) →
      tupleProduct (psi half A) = TurkPairChart.reflect (tupleProduct A)) :
    (2 : WithBot ℕ∞) ≤ ringKrullDim (spaceAlgebra S) := by
  obtain ⟨P, hP, hdim⟩ := TraceDimension.exists_prime_quotient_two_le _
    (chart_dimension x hreflect)
  let : P.IsPrime := hP
  let : Algebra.FiniteType ℂ (spaceAlgebra S) := spaceAlgebra_finiteType S
  have hfixed := domain_fixed_of_complex P htrace hreflect
  exact hdim.trans (krullDim_le_of_algebraic_fraction_field (k := ℂ) (spaceTraceMap P S hfixed)
    (chart_field_algebraic P S hfixed))

end TurkChart




namespace TurkChart

open OMA.S_arxiv_2602_00976
open TraceDimension.WordTraces
open TurkArtinAction (SL₂ halfWords twistedHalf GroupedPoints groupedTraceAlgebra tupleValues)

private def matrixVal : SL₂ →* Mat2 where
  toFun A := A.val
  map_one' := rfl
  map_mul' _ _ := rfl

private def toSL {p : ℕ} (A : Tuple ℂ p) (hd : ∀ i, (A i).det = 1) : Fin p → SL₂ :=
  fun i => ⟨A i, hd i⟩

theorem matrix_product_sl {p : ℕ} (A : Fin p → SL₂) :
    (TurkArtinAction.tupleProduct A).val = tupleProduct (tupleValues A) := by
  change matrixVal ((List.ofFn A).prod) = (List.ofFn (tupleValues A)).prod
  rw [map_list_prod, List.map_ofFn] <;> rfl

theorem matrix_twisted_half (m r : ℕ) (A : Fin (2*m+1) → SL₂) :
    tupleValues (twistedHalf m r A) = psi (halfWords m r) (tupleValues A) := by
  funext i
  change (TurkArtinAction.diagonalTwist *
    TurkArtinAction.halfPerm SL₂ m r A i * TurkArtinAction.diagonalTwist⁻¹).val = _
  rw [TurkArtinAction.diagonalTwist_conj_val, TurkArtinAction.halfWord_matrix_eval] <;> rfl

noncomputable def groupedSpace (m r : ℕ) : PointSpace (halfWords m r) where
  Points := GroupedPoints m (2*r+1)
  matrices s := tupleValues s.val
  det_eq s i := (s.val i).property
  realized A hd hfix := by
    let B := toSL A hd
    have h : twistedHalf m r B = B := by
      apply TurkArtinAction.tupleValues_injective (2*m+1)
      rw [matrix_twisted_half m r B]
      exact hfix
    exact ⟨⟨B, TurkArtinAction.fixed_twistedHalf_is_grouped m r B h⟩, rfl⟩

private theorem signedTrace_freeTrace {p : ℕ} {X : Type*} (A : X → Fin p → SL₂) (w : Word p) :
    (fun x => signedTrace (tupleValues (A x)) w) =
      TurkArtinAction.freeTrace A (TurkArtinAction.signedWordFreeGroup w) := by
  funext x
  exact congrArg Matrix.trace (TurkArtinAction.signedWordFreeGroup_matrix_eval (A x) w).symm

theorem grouped_space_algebra (m r : ℕ) :
    spaceAlgebra (groupedSpace m r) = groupedTraceAlgebra m (2*r+1) := by
  unfold spaceAlgebra groupedTraceAlgebra TurkArtinAction.wordTraceAlgebra
  congr 1
  apply Set.Subset.antisymm
  · rintro v ⟨w,rfl⟩
    exact ⟨TurkArtinAction.signedWordFreeGroup w,
      (signedTrace_freeTrace (fun (x : GroupedPoints m (2*r+1)) => x.val) w).symm⟩
  · rintro v ⟨a,rfl⟩
    obtain ⟨w,rfl⟩ := TurkArtinAction.signedWordFreeGroup_surjective (Fin (2*m+1)) a
    exact ⟨w, signedTrace_freeTrace (fun (x : GroupedPoints m (2*r+1)) => x.val) w⟩

theorem complex_half_trace (m r : ℕ) (A : Tuple ℂ (2*m+1)) (t : ℂ)
    (hd : ∀ i, (A i).det = 1) (ht : ∀ i, (A i).trace = t) (i : Fin (2*m+1)) :
    (psi (halfWords m r) A i).trace = t := by
  let B := toSL A hd
  change (psi (halfWords m r) (tupleValues B) i).trace = t
  rw [← matrix_twisted_half m r B]
  exact TurkArtinAction.commonTrace_twistedHalf m r B t ht i

theorem complex_half_product (m r : ℕ) (A : Tuple ℂ (2*m+1)) (hd : ∀ i, (A i).det = 1) :
    tupleProduct (psi (halfWords m r) A) = TurkPairChart.reflect (tupleProduct A) := by
  let B := toSL A hd
  change tupleProduct (psi (halfWords m r) (tupleValues B)) =
    TurkPairChart.reflect (tupleProduct (tupleValues B))
  rw [← matrix_twisted_half m r B, ← matrix_product_sl, ← matrix_product_sl,
    TurkArtinAction.tupleProduct_twistedHalf, TurkArtinAction.diagonalTwist_conj_inverse_val] <;> rfl

theorem two_le_frozen_of_point (m r : ℕ) {j : ℕ} {hj : j+1 < 2*m+1}
    (x : DihedralPoint (halfWords m r) hj) :
    (2 : WithBot ℕ∞) ≤ ringKrullDim (characterAlgebra (2*m+1) (2*r+1)) := by
  rw [TurkArtinAction.frozen_dimension_eq_grouped, ← grouped_space_algebra]
  exact two_le_spaceAlgebra (groupedSpace m r) x (complex_half_trace m r) (complex_half_product m r)

end TurkChart





open scoped BigOperators Matrix

namespace TurkPositiveDet

private theorem real_geom_sum_gt_one {x : ℝ} (hx : 0 < x) {q : ℕ} (hq : 2 ≤ q) :
    1 < ∑ j ∈ Finset.range q, x ^ j := by
  calc
    1 < 1 + x := lt_add_of_pos_right _ hx
    _ = ∑ j ∈ Finset.range 2, x ^ j := by
      simp [Finset.sum_range_succ]
    _ ≤ ∑ j ∈ Finset.range q, x ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hq)
        (fun j _ _ => pow_nonneg hx.le j)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The determinant of the finite geometric sum is strictly greater than one
for a positive-definite real matrix of nonzero size, with at least two terms. -/
theorem one_lt_det_geometric_sum [Nonempty n] (T : Matrix n n ℝ)
    (hT : T.PosDef) {q : ℕ} (hq : 2 ≤ q) :
    1 < (∑ j ∈ Finset.range q, T ^ j).det := by
  let U := hT.isHermitian.eigenvectorUnitary
  let d := hT.isHermitian.eigenvalues
  let D : Matrix n n ℝ := Matrix.diagonal d
  let Φ := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) U
  have hD : T = Φ D := hT.isHermitian.spectral_theorem
  have hsum : (∑ j ∈ Finset.range q, T ^ j) =
      Φ (Matrix.diagonal fun i => ∑ j ∈ Finset.range q, d i ^ j) := by
    calc
      _ = ∑ j ∈ Finset.range q, Φ D ^ j :=
        Finset.sum_congr rfl fun j _ => congrArg (fun X : Matrix n n ℝ => X ^ j) hD
      _ = Φ (∑ j ∈ Finset.range q, D ^ j) := by
        simp only [map_sum, map_pow]
      _ = _ := by
        apply congrArg Φ
        ext i k
        by_cases h : i = k
        · subst k
          simp [D, Matrix.diagonal_pow, Matrix.sum_apply]
        · simp [D, Matrix.diagonal_pow, Matrix.sum_apply, h]
  have hU : (U : Matrix n n ℝ).det * (star (U : Matrix n n ℝ)).det = 1 := by
    rw [← Matrix.det_mul, ← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.det_one]
  rw [hsum]
  simp only [Φ, Unitary.conjStarAlgAut_apply, Matrix.det_mul,
    mul_right_comm (Matrix.det (U : Matrix n n ℝ)), hU, one_mul, Matrix.det_diagonal]
  simpa only [Finset.prod_const_one] using
    (Finset.prod_lt_prod_of_nonempty (s := (Finset.univ : Finset n))
      (f := fun _ => (1 : ℝ)) (g := fun i => ∑ j ∈ Finset.range q, d i ^ j)
      (fun _ _ => zero_lt_one)
      (fun i _ => real_geom_sum_gt_one (hT.eigenvalues_pos i) hq)
      Finset.univ_nonempty)

/-- For nonzero base determinant, positive definiteness makes the powered
determinant strictly larger in absolute value. -/
theorem abs_det_sub_one_lt_abs_det_pow_sub_one [Nonempty n] (T : Matrix n n ℝ)
    (hT : T.PosDef) (hnz : (T - 1).det ≠ 0) {q : ℕ} (hq : 2 ≤ q) :
    |(T - 1).det| < |(T ^ q - 1).det| := by
  have hS := one_lt_det_geometric_sum T hT hq
  rw [← geom_sum_mul T q, Matrix.det_mul, abs_mul, abs_of_pos (zero_lt_one.trans hS)]
  exact lt_mul_of_one_lt_left (abs_pos.mpr hnz) hS

theorem one_lt_abs_det_pow_sub_one [Nonempty n] (T : Matrix n n ℝ)
    (hT : T.PosDef) (hdet : |(T - 1).det| = 1) {q : ℕ} (hq : 2 ≤ q) :
    1 < |(T ^ q - 1).det| := by
  have hnz : (T - 1).det ≠ 0 := by
    intro h
    simp [h] at hdet
  simpa only [hdet] using abs_det_sub_one_lt_abs_det_pow_sub_one T hT hnz hq

theorem one_lt_abs_det_pow_sub_one_int [Nonempty n] (T : Matrix n n ℤ)
    (hT : (T.map (Int.castRingHom ℝ)).PosDef)
    (hdet : |(T - 1).det| = 1) {q : ℕ} (hq : 2 ≤ q) :
    1 < |(T ^ q - 1).det| := by
  let f : Matrix n n ℤ →+* Matrix n n ℝ := (Int.castRingHom ℝ).mapMatrix
  have hmap (r : ℕ) :
      (((T ^ r - 1).det : ℤ) : ℝ) = ((f T) ^ r - 1).det := by
    change (Int.castRingHom ℝ) ((T ^ r - 1).det) = _
    rw [RingHom.map_det]
    change (f (T ^ r - 1)).det = _
    rw [map_sub, map_pow, map_one]
  have hdet' : |(f T - 1).det| = 1 := by
    have hmap_one := hmap 1
    simp only [pow_one] at hmap_one
    rw [← hmap_one, ← Int.cast_abs, hdet, Int.cast_one]
  have h := one_lt_abs_det_pow_sub_one (f T) hT hdet' hq
  rw [← hmap, ← Int.cast_abs] at h
  exact_mod_cast h

end TurkPositiveDet





open scoped Matrix

namespace TurkPositiveDet

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Upper block shear. -/
def upperShear {R : Type*} [Zero R] [One R] (A : Matrix n n R) :
    Matrix (n ⊕ n) (n ⊕ n) R :=
  Matrix.fromBlocks 1 A 0 1

/-- The square braid block in its odd-even coordinates. -/
def squareBraidBlock {R : Type*} [Semiring R] (A : Matrix n n R) :
    Matrix (n ⊕ n) (n ⊕ n) R :=
  upperShear A * (upperShear A)ᵀ

theorem squareBraidBlock_eq {R : Type*} [Semiring R] (A : Matrix n n R) :
    squareBraidBlock A = Matrix.fromBlocks (1 + A * Aᵀ) A Aᵀ 1 := by
  simp [squareBraidBlock, upperShear, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]

theorem squareBraidBlock_posDef (A : Matrix n n ℝ) : (squareBraidBlock A).PosDef := by
  have h : IsUnit (upperShear A) :=
    Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one, isUnit_one⟩
  simpa only [squareBraidBlock, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.mul_conjTranspose_self (upperShear A) (Matrix.vecMul_injective_of_isUnit h)

theorem abs_det_squareBraidBlock_sub_one {R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (A : Matrix n n R) :
    |(squareBraidBlock A - 1).det| = |A.det| ^ 2 := by
  let M := Matrix.fromBlocks (A * Aᵀ) A Aᵀ (0 : Matrix n n R)
  have hM : squareBraidBlock A - 1 = M := by
    rw [squareBraidBlock_eq]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [M, Matrix.fromBlocks, Matrix.one_apply, Matrix.sub_apply, Matrix.add_apply]
  have hswap := Matrix.abs_det_submatrix_equiv_equiv (Equiv.sumComm n n)
    (Equiv.refl (n ⊕ n)) M
  change |(M.submatrix Sum.swap id).det| = |M.det| at hswap
  rw [hM, ← hswap]
  simp [M, Matrix.det_fromBlocks_zero₁₂, Matrix.det_transpose, abs_mul, pow_two]

end TurkPositiveDet





/-! Integer determinant identities and the modular fixed-vector consequence
for the half-braid action on consecutive differences. -/

namespace TurkAntisymplectic

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem natAbs_det_neg (A : Matrix ι ι ℤ) : (-A).det.natAbs = A.det.natAbs := by
  simp [Matrix.det_neg, Int.natAbs_mul, Int.natAbs_pow]

theorem natAbs_det_of_anti (J L : Matrix ι ι ℤ) (hJ : J.det ≠ 0)
    (h : L.transpose * J * L = -J) : L.det.natAbs = 1 := by
  have hd := congrArg Matrix.det h
  have he := congrArg Int.natAbs hd
  simp only [Matrix.det_mul, Matrix.det_transpose, Int.natAbs_mul, natAbs_det_neg] at he
  have hj : 0 < J.det.natAbs := Int.natAbs_pos.mpr hJ
  have hsq : L.det.natAbs * L.det.natAbs = 1 :=
    Nat.eq_of_mul_eq_mul_left hj (by simpa [mul_assoc, mul_left_comm, mul_comm] using he)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hh | hh
  · have hz : L.det.natAbs = 0 := by omega
    simp [hz] at hsq
  · nlinarith

theorem natAbs_det_sub_eq_add (J L : Matrix ι ι ℤ) (hJ : J.det ≠ 0)
    (h : L.transpose * J * L = -J) :
    (1 - L).det.natAbs = (1 + L).det.natAbs := by
  have hm : (1 + L.transpose) * J * L = J * (L - 1) := by
    rw [add_mul, one_mul, add_mul, h, mul_sub, mul_one, sub_eq_add_neg]
  have hT : (1 + L.transpose).det = (1 + L).det := by
    have ht : (1 + L).transpose = 1 + L.transpose := by
      ext i j
      simp [Matrix.add_apply, Matrix.transpose_apply, Matrix.one_apply, eq_comm]
    exact (congrArg Matrix.det ht.symm).trans (Matrix.det_transpose (1 + L))
  have hsign : (L - 1).det.natAbs = (1 - L).det.natAbs := by
    rw [show L - 1 = -(1 - L) by abel, natAbs_det_neg]
  have hd := congrArg Int.natAbs (congrArg Matrix.det hm)
  simp only [Matrix.det_mul, hT, Int.natAbs_mul, natAbs_det_of_anti J L hJ h,
    mul_one, hsign] at hd
  exact (Nat.eq_of_mul_eq_mul_left (Int.natAbs_pos.mpr hJ)
    (by simpa [mul_comm] using hd)).symm

theorem natAbs_det_sq_sub (J L : Matrix ι ι ℤ) (hJ : J.det ≠ 0)
    (h : L.transpose * J * L = -J) :
    (1 - L^2).det.natAbs = (1 - L).det.natAbs ^ 2 := by
  rw [show 1 - L ^ 2 = (1 - L) * (1 + L) by noncomm_ring,
    Matrix.det_mul, Int.natAbs_mul, ← natAbs_det_sub_eq_add J L hJ h, pow_two]

theorem exists_odd_prime_kernel (A : Matrix ι ι ℤ)
    (hlarge : 1 < A.det.natAbs) (hodd : Odd A.det.natAbs) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧
      ∃ x : ι → ZMod p, x ≠ 0 ∧ (A.map (Int.castRingHom (ZMod p))) *ᵥ x = 0 := by
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hlarge.ne'
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := fun he => hodd.not_two_dvd_nat (he ▸ hpdvd)
  have hdet : (A.map (Int.castRingHom (ZMod p))).det = 0 := by
    change ((Int.castRingHom (ZMod p)).mapMatrix A).det = 0
    rw [← RingHom.map_det]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hpdvd)
  exact ⟨p, hp, hp2, Matrix.exists_mulVec_eq_zero_iff.mpr hdet⟩

end TurkAntisymplectic



open scoped Matrix BigOperators

namespace TurkHalfBlock

open Matrix

/-- Odd differences first, followed by even differences. -/
abbrev Index (m : ℕ) := Fin m ⊕ Fin m

def bidiagonal (R : Type*) [Ring R] (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  fun i j => if i = j then 1 else if i.val + 1 = j.val then -1 else 0

def revMatrix (R : Type*) [Ring R] (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  fun i j => if j = i.rev then 1 else 0

variable {R : Type*} [CommRing R] {m : ℕ}

def oddShear (A : Matrix (Fin m) (Fin m) R) : Matrix (Index m) (Index m) R :=
  Matrix.fromBlocks 1 0 A 1

def evenShear (A : Matrix (Fin m) (Fin m) R) : Matrix (Index m) (Index m) R :=
  Matrix.fromBlocks 1 Aᵀ 0 1

def reflect (R : Type*) [Ring R] (m : ℕ) : Matrix (Index m) (Index m) R :=
  Matrix.fromBlocks 0 (-revMatrix R m) (-revMatrix R m) 0

def form (A : Matrix (Fin m) (Fin m) R) : Matrix (Index m) (Index m) R :=
  Matrix.fromBlocks 0 Aᵀ (-A) 0

def squareWord (A : Matrix (Fin m) (Fin m) R) : Matrix (Index m) (Index m) R :=
  evenShear A * oddShear A

def halfWord (A : Matrix (Fin m) (Fin m) R) (r : ℕ) : Matrix (Index m) (Index m) R :=
  squareWord A ^ r * (evenShear A * reflect R m)

theorem bidiagonal_det (m : ℕ) : (bidiagonal ℤ m).det = 1 := by
  have hu : (bidiagonal ℤ m).IsUpperTriangular := by
    intro i j h
    have hne : i ≠ j := fun e => (ne_of_lt h) e.symm
    have hsucc : i.val + 1 ≠ j.val := by
      change j.val < i.val at h
      omega
    simp [bidiagonal, hne, hsucc]
  rw [Matrix.det_of_isUpperTriangular hu]
  simp [bidiagonal]

theorem rev_eq_iff {i j : Fin m} : j = i.rev ↔ i = j.rev := by
  constructor
  · intro h
    rw [h, Fin.rev_rev]
  · intro h
    rw [h, Fin.rev_rev]

theorem rev_mul_apply (A : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    (revMatrix R m * A) i j = A i.rev j := by
  simp [Matrix.mul_apply, revMatrix, ite_mul]

theorem mul_rev_apply (A : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    (A * revMatrix R m) i j = A i j.rev := by
  simp [Matrix.mul_apply, revMatrix, mul_ite,
    show ∀ k : Fin m, j = k.rev ↔ k = j.rev from fun _ => rev_eq_iff]

theorem rev_transpose : (revMatrix R m)ᵀ = revMatrix R m := by
  ext i j
  simp only [Matrix.transpose_apply, revMatrix]
  exact if_congr (rev_eq_iff (i := j) (j := i)) rfl rfl

theorem rev_mul_rev : revMatrix R m * revMatrix R m = 1 := by
  ext i j
  rw [rev_mul_apply]
  simp [revMatrix, Matrix.one_apply, eq_comm]

theorem rev_mul_bidiagonal_mul_rev :
    revMatrix R m * bidiagonal R m * revMatrix R m = (bidiagonal R m)ᵀ := by
  ext i j
  rw [mul_rev_apply, rev_mul_apply, Matrix.transpose_apply]
  have hd : i.rev = j.rev ↔ j = i := by rw [Fin.rev_inj, eq_comm]
  have hs : i.rev.val + 1 = j.rev.val ↔ j.val + 1 = i.val := by
    dsimp [Fin.rev]
    have hi := i.isLt
    have hj := j.isLt
    omega
  simp only [bidiagonal, hd, hs]

private theorem rev_mul_transpose_mul_rev :
    revMatrix R m * (bidiagonal R m)ᵀ * revMatrix R m = bidiagonal R m := by
  have h := congrArg Matrix.transpose (rev_mul_bidiagonal_mul_rev (R := R) (m := m))
  simp only [Matrix.transpose_mul, rev_transpose, Matrix.transpose_transpose] at h
  simpa only [mul_assoc] using h

theorem reflect_transpose : (reflect R m)ᵀ = reflect R m := by
  simp [reflect, Matrix.fromBlocks_transpose, rev_transpose]

theorem reflect_mul_reflect : reflect R m * reflect R m = 1 := by
  simp [reflect, Matrix.fromBlocks_multiply, rev_mul_rev, Matrix.fromBlocks_one]

theorem reflect_even_reflect :
    reflect R m * evenShear (bidiagonal R m) * reflect R m = oddShear (bidiagonal R m) := by
  simp [reflect, evenShear, oddShear, Matrix.fromBlocks_multiply, rev_mul_transpose_mul_rev, rev_mul_rev]

theorem odd_form (A : Matrix (Fin m) (Fin m) R) :
    (oddShear A)ᵀ * form A * oddShear A = form A := by
  simp [oddShear, form, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply ]

theorem even_form (A : Matrix (Fin m) (Fin m) R) :
    (evenShear A)ᵀ * form A * evenShear A = form A := by
  simp [evenShear, form, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply ]

theorem reflect_form :
    (reflect R m)ᵀ * form (bidiagonal R m) * reflect R m = -form (bidiagonal R m) := by
  rw [reflect_transpose]
  simp [reflect, form, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg,
    Matrix.neg_mul, Matrix.mul_neg, rev_mul_bidiagonal_mul_rev, rev_mul_transpose_mul_rev]

private theorem form_mul {ι : Type*} [Fintype ι] (J U V K : Matrix ι ι R)
    (hU : Uᵀ * J * U = J) (hV : Vᵀ * J * V = K) :
    (U * V)ᵀ * J * (U * V) = K := by
  calc
    _ = Vᵀ * (Uᵀ * J * U) * V := by simp [Matrix.transpose_mul, mul_assoc]
    _ = K := by rw [hU, hV]

private theorem form_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (J U : Matrix ι ι R)
    (hU : Uᵀ * J * U = J) (r : ℕ) : (U ^ r)ᵀ * J * U ^ r = J := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ]
    exact form_mul J _ _ J ih hU

theorem half_form (r : ℕ) :
    (halfWord (bidiagonal R m) r)ᵀ * form (bidiagonal R m) *
      halfWord (bidiagonal R m) r = -form (bidiagonal R m) := by
  let A := bidiagonal R m
  have hT : (squareWord A)ᵀ * form A * squareWord A = form A :=
    form_mul (form A) _ _ (form A) (even_form A) (odd_form A)
  exact form_mul (form A) _ _ (-form A) (form_pow (form A) _ hT r)
    (form_mul (form A) _ _ (-form A) (even_form A) reflect_form)

theorem half_sq (r : ℕ) :
    halfWord (bidiagonal R m) r ^ 2 = squareWord (bidiagonal R m) ^ (2 * r + 1) := by
  let A := bidiagonal R m
  let P := evenShear A * reflect R m
  have hp : P ^ 2 = squareWord A := by
    change (evenShear A * reflect R m)^2 = evenShear A * oddShear A
    rw [pow_two, mul_assoc, ← mul_assoc (reflect R m), reflect_even_reflect]
  change (squareWord A ^ r * P)^2 = squareWord A ^ (2 * r + 1)
  rw [← hp, ← pow_mul, ← pow_succ]
  simp only [← pow_mul]
  congr 1
  omega

end TurkHalfBlock





open scoped Matrix BigOperators

namespace TurkHalfBlock

open Matrix

variable {R S : Type*} [CommRing R] [CommRing S] {m : ℕ}

theorem map_bidiagonal (f : R →+* S) :
    (bidiagonal R m).map f = bidiagonal S m := by
  ext i j
  simp only [Matrix.map_apply, bidiagonal]
  split_ifs <;> simp

private theorem map_oddShear (f : R →+* S) (A : Matrix (Fin m) (Fin m) R) :
    (oddShear A).map f = oddShear (A.map f) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [oddShear, Matrix.fromBlocks, Matrix.one_apply]

private theorem map_evenShear (f : R →+* S) (A : Matrix (Fin m) (Fin m) R) :
    (evenShear A).map f = evenShear (A.map f) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [evenShear, Matrix.fromBlocks, Matrix.one_apply, Matrix.transpose_apply]

private theorem map_reflect (f : R →+* S) : (reflect R m).map f = reflect S m := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [reflect, Matrix.fromBlocks, revMatrix]

theorem map_squareWord (f : R →+* S) (A : Matrix (Fin m) (Fin m) R) :
    (squareWord A).map f = squareWord (A.map f) := by
  change f.mapMatrix (squareWord A) = _
  rw [squareWord, map_mul]
  change (evenShear A).map f * (oddShear A).map f = _
  rw [map_evenShear, map_oddShear]
  rfl

theorem map_halfWord (f : R →+* S) (A : Matrix (Fin m) (Fin m) R) (r : ℕ) :
    (halfWord A r).map f = halfWord (A.map f) r := by
  change f.mapMatrix (halfWord A r) = _
  rw [halfWord, map_mul, map_pow, map_mul]
  change (squareWord A).map f ^ r * ((evenShear A).map f * (reflect R m).map f) = _
  rw [map_squareWord, map_evenShear, map_reflect]
  rfl

theorem squareWord_eq_squareBraidBlock (A : Matrix (Fin m) (Fin m) R) :
    squareWord A = TurkPositiveDet.squareBraidBlock Aᵀ := by
  simp [squareWord, TurkPositiveDet.squareBraidBlock, TurkPositiveDet.upperShear, evenShear,
    oddShear, Matrix.fromBlocks_transpose]

theorem form_det_ne_zero (m : ℕ) : (form (bidiagonal ℤ m)).det ≠ 0 := by
  let A := bidiagonal ℤ m
  have hswap := Matrix.abs_det_submatrix_equiv_equiv (Equiv.sumComm (Fin m) (Fin m))
    (Equiv.refl (Index m)) (form A)
  change |((form A).submatrix Sum.swap id).det| = |(form A).det| at hswap
  have habs : |(form A).det| = 1 := by
    rw [← hswap]
    simp [form, Matrix.det_transpose, Matrix.det_neg, abs_pow, A, bidiagonal_det]
  have hpos : 0 < |(form A).det| := habs.symm ▸ zero_lt_one
  exact abs_pos.mp hpos

/-- A positive-size block half-action of odd length at least three has a nonzero fixed
vector over an odd prime if the square action has trivial fixed space modulo two. -/
theorem exists_odd_prime_fixed_of_det (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (h2 : (squareWord (bidiagonal (ZMod 2) m) ^ (2 * r + 1) - 1).det ≠ 0) :
    ∃ l : ℕ, l.Prime ∧ l ≠ 2 ∧
      ∃ d : Index m → ZMod l, d ≠ 0 ∧
        halfWord (bidiagonal (ZMod l) m) r *ᵥ d = d := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let A := bidiagonal ℤ m
  let T := squareWord A
  let F := halfWord A r
  let q := 2 * r + 1
  have hq : 2 ≤ q := by dsimp [q]; omega
  have hT : (T.map (Int.castRingHom ℝ)).PosDef := by
    change ((squareWord (bidiagonal ℤ m)).map (Int.castRingHom ℝ)).PosDef
    rw [map_squareWord, map_bidiagonal, squareWord_eq_squareBraidBlock]
    exact TurkPositiveDet.squareBraidBlock_posDef _
  have hbase : |(T - 1).det| = 1 := by
    change |(squareWord (bidiagonal ℤ m) - 1).det| = 1
    rw [squareWord_eq_squareBraidBlock, TurkPositiveDet.abs_det_squareBraidBlock_sub_one,
      Matrix.det_transpose, bidiagonal_det]
    norm_num
  have hlargeAbs := TurkPositiveDet.one_lt_abs_det_pow_sub_one_int T hT hbase hq
  have hlarge : 1 < (T ^ q - 1).det.natAbs := by
    rw [← Int.natCast_natAbs] at hlargeAbs
    exact_mod_cast hlargeAbs
  have hnotTwo : ¬2 ∣ (T ^ q - 1).det.natAbs := by
    intro hdiv
    apply h2
    let f := Int.castRingHom (ZMod 2)
    have hzero : f (T ^ q - 1).det = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hdiv)
    rw [RingHom.map_det] at hzero
    change (f.mapMatrix (T ^ q - 1)).det = 0 at hzero
    rw [map_sub, map_pow, map_one] at hzero
    change (((squareWord (bidiagonal ℤ m)).map f) ^ q - 1).det = 0 at hzero
    rw [map_squareWord, map_bidiagonal] at hzero
    exact hzero
  have hpow : (T ^ q - 1).det.natAbs = (1 - F).det.natAbs ^ 2 := by
    have h := TurkAntisymplectic.natAbs_det_sq_sub (form A) F
      (form_det_ne_zero m) (half_form (R := ℤ) (m := m) r)
    have hF : F ^ 2 = T ^ q := half_sq (R := ℤ) (m := m) r
    rw [hF, show 1 - T ^ q = -(T ^ q - 1) by abel, TurkAntisymplectic.natAbs_det_neg] at h
    exact h
  have hFlarge : 1 < (1 - F).det.natAbs := by
    by_contra! h
    rw [hpow] at hlarge
    have hd : (1 - F).det.natAbs = 0 ∨ (1 - F).det.natAbs = 1 := by omega
    rcases hd with hzero | hone
    · simp [hzero] at hlarge
    · simp [hone] at hlarge
  have hFodd : Odd (1 - F).det.natAbs := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro hd
    apply hnotTwo
    rw [hpow, pow_two]
    exact dvd_mul_of_dvd_left hd _
  obtain ⟨l, hl, hl2, d, hd, hk⟩ := TurkAntisymplectic.exists_odd_prime_kernel
    (1 - F) hFlarge hFodd
  refine ⟨l, hl, hl2, d, hd, ?_⟩
  let g := Int.castRingHom (ZMod l)
  change (g.mapMatrix (1 - F)) *ᵥ d = 0 at hk
  rw [map_sub, map_one, Matrix.sub_mulVec, Matrix.one_mulVec] at hk
  change d - (halfWord (bidiagonal ℤ m) r).map g *ᵥ d = 0 at hk
  rw [map_halfWord, map_bidiagonal] at hk
  exact (sub_eq_zero.mp hk).symm

theorem exists_odd_prime_fixed (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (h2 : ∀ d : Index m → ZMod 2,
      squareWord (bidiagonal (ZMod 2) m) ^ (2 * r + 1) *ᵥ d = d → d = 0) :
    ∃ l : ℕ, l.Prime ∧ l ≠ 2 ∧
      ∃ d : Index m → ZMod l, d ≠ 0 ∧
        halfWord (bidiagonal (ZMod l) m) r *ᵥ d = d := by
  apply exists_odd_prime_fixed_of_det m r hm hr
  intro h
  obtain ⟨d, hd, hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hk
  exact hd (h2 d (sub_eq_zero.mp hk))

end TurkHalfBlock





/-! The two grouped Artin blocks on additive consecutive differences. The
coordinates are functions on naturals, and only 0 through 2m are used. -/

namespace TurkDifferenceAction

variable {R : Type*} [AddCommGroup R]

def difference (x : ℕ → R) (i : ℕ) : R := x i - x (i+1)

def changeAt (positive : Bool) (i : ℕ) (x : ℕ → R) : ℕ → R :=
  fun j => if j = i ∨ j = i+1 then
    x j + (if positive then difference x i else -difference x i)
  else x j

def act (positive : Bool) (word : List ℕ) (x : ℕ → R) : ℕ → R :=
  word.foldl (fun a i => changeAt positive i a) x

theorem act_away (positive : Bool) (word : List ℕ) (x : ℕ → R) (j : ℕ)
    (h : ∀ i ∈ word, j ≠ i ∧ j ≠ i+1) : act positive word x j = x j := by
  induction word generalizing x with
  | nil => rfl
  | cons i word ih =>
    change act positive word (changeAt positive i x) j = x j
    rw [ih _ (fun k hk => h k (by simp [hk]))]
    rcases h i (by simp) with ⟨h₁,h₂⟩
    simp [changeAt, h₁, h₂]

theorem act_on_pair (positive : Bool) (word : List ℕ)
    (hword : word.Pairwise (fun a b : ℕ => a+1 < b))
    (x : ℕ → R) (i j : ℕ) (hi : i ∈ word) (hj : j = i ∨ j = i+1) :
    act positive word x j = x j +
      (if positive then difference x i else -difference x i) := by
  induction word generalizing x with
  | nil => simp at hi
  | cons k word ih =>
    have hsep := List.pairwise_cons.mp hword
    change act positive word (changeAt positive k x) j = _
    rcases List.mem_cons.mp hi with he | ht
    · subst k
      rw [act_away _ _ _ _ (fun l hl => by have hh := hsep.1 l hl; omega)]
      simp [changeAt, hj]
    · rw [ih hsep.2 _ ht]
      have hk := hsep.1 i ht
      have hj' : ¬(j=k ∨ j=k+1) := by omega
      have hi' : ¬(i=k ∨ i=k+1) := by omega
      have hs' : ¬(i+1=k ∨ i+1=k+1) := by omega
      simp only [changeAt, difference, hj', hi', hs', if_false]

def posWord (m : ℕ) : List ℕ := (List.range m).map (fun i => 2*i)
def negWord (m : ℕ) : List ℕ := (List.range m).map (fun i => 2*i+1)

theorem pos_pairwise (m : ℕ) : (posWord m).Pairwise (fun i j => i+1<j) := by
  rw [posWord, List.pairwise_map]
  exact ((List.pairwise_lt_range : (List.range m).Pairwise (· < ·))).imp (fun h => by omega)

theorem neg_pairwise (m : ℕ) : (negWord m).Pairwise (fun i j => i+1<j) := by
  rw [negWord, List.pairwise_map]
  exact ((List.pairwise_lt_range : (List.range m).Pairwise (· < ·))).imp (fun h => by omega)

theorem pos_coord (m : ℕ) (x : ℕ → R) (k j : ℕ) (hk : k < m)
    (hj : j=2*k ∨ j=2*k+1) :
    act true (posWord m) x j = x j + difference x (2*k) := by
  simpa using act_on_pair true (posWord m) (pos_pairwise m) x (2*k) j
    (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩) hj

theorem neg_coord (m : ℕ) (x : ℕ → R) (k j : ℕ) (hk : k < m)
    (hj : j=2*k+1 ∨ j=2*k+2) :
    act false (negWord m) x j = x j - difference x (2*k+1) := by
  simpa [sub_eq_add_neg, Nat.add_assoc] using
    act_on_pair false (negWord m) (neg_pairwise m) x (2*k+1) j
      (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩) hj

theorem pos_last (m : ℕ) (x : ℕ → R) :
    act true (posWord m) x (2*m) = x (2*m) := by
  apply act_away
  intro i hi
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
  have := List.mem_range.mp hk
  omega

theorem neg_first (m : ℕ) (x : ℕ → R) :
    act false (negWord m) x 0 = x 0 := by
  apply act_away
  intro i hi
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
  omega

theorem pos_diff_even (m : ℕ) (x : ℕ → R) (k : Fin m) :
    difference (act true (posWord m) x) (2*k.val) = difference x (2*k.val) := by
  unfold difference
  rw [pos_coord _ _ _ _ k.isLt (Or.inl rfl), pos_coord _ _ _ _ k.isLt (Or.inr rfl)]
  abel

theorem pos_diff_odd (m : ℕ) (x : ℕ → R) (k : Fin m) :
    difference (act true (posWord m) x) (2*k.val+1) =
      difference x (2*k.val+1) + difference x (2*k.val) -
        (if k.val+1 < m then difference x (2*(k.val+1)) else 0) := by
  unfold difference at *
  rw [pos_coord _ _ _ _ k.isLt (Or.inr rfl)]
  by_cases h : k.val+1 < m
  · have he : 2*k.val+1+1 = 2*(k.val+1) := by omega
    rw [he, pos_coord _ _ _ _ h (Or.inl rfl), if_pos h]
    simp only [difference]
    abel
  · have he : 2*k.val+1+1 = 2*m := by have := k.isLt; omega
    rw [he, pos_last, if_neg h]
    simp only [difference]
    abel

theorem neg_diff_odd (m : ℕ) (x : ℕ → R) (k : Fin m) :
    difference (act false (negWord m) x) (2*k.val+1) = difference x (2*k.val+1) := by
  unfold difference
  rw [neg_coord _ _ _ _ k.isLt (Or.inl rfl), neg_coord _ _ _ _ k.isLt (Or.inr rfl)]
  abel

theorem neg_diff_even (m : ℕ) (x : ℕ → R) (k : Fin m) :
    difference (act false (negWord m) x) (2*k.val) =
      difference x (2*k.val) + difference x (2*k.val+1) -
        (if 0 < k.val then difference x (2*(k.val-1)+1) else 0) := by
  unfold difference at *
  rw [neg_coord _ _ _ _ k.isLt (Or.inl rfl)]
  by_cases h : 0 < k.val
  · have he : 2*k.val = 2*(k.val-1)+2 := by omega
    have hk : k.val-1 < m := by have := k.isLt; omega
    rw [neg_coord m x (k.val-1) (2*k.val) hk (Or.inr he), if_pos h]
    simp only [difference]
    abel
  · have he : 2*k.val=0 := by omega
    rw [he, neg_first, if_neg h]
    simp only [difference]
    abel

end TurkDifferenceAction



namespace TurkDifferenceAction

open scoped BigOperators

variable {R : Type*} [AddCommGroup R]

def parityMass (m : ℕ) (x : ℕ → R) : R :=
  x 0 - ∑ i ∈ Finset.range m, difference x (2*i+1)

def liftDiff (m : ℕ) (d : ℕ → R) (j : ℕ) : R :=
  (∑ i ∈ Finset.range m, d (2*i+1)) - (∑ i ∈ Finset.range j, d i)

theorem lift_difference (m : ℕ) (d : ℕ → R) (j : ℕ) :
    difference (liftDiff m d) j = d j := by
  simp only [difference, liftDiff, Finset.sum_range_succ]
  abel

theorem lift_mass (m : ℕ) (d : ℕ → R) :
    parityMass m (liftDiff m d) = 0 := by
  simp only [parityMass, lift_difference, liftDiff, Finset.range_zero,
    Finset.sum_empty, sub_zero, sub_self]

theorem eq_of_mass_and_differences (m : ℕ) (x y : ℕ → R)
    (hm : parityMass m x = parityMass m y)
    (hd : ∀ i < 2*m, difference x i = difference y i) :
    ∀ j ≤ 2*m, x j = y j := by
  have hs : (∑ i ∈ Finset.range m, difference x (2*i+1)) =
      ∑ i ∈ Finset.range m, difference y (2*i+1) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply hd
    have := Finset.mem_range.mp hi
    omega
  unfold parityMass at hm
  rw [hs] at hm
  intro j
  induction j with
  | zero => exact fun _ => sub_left_inj.mp hm
  | succ j ih =>
    intro hj
    have h := hd j (by omega)
    unfold difference at h
    rw [ih (by omega)] at h
    exact sub_right_inj.mp h

theorem neg_mass (m : ℕ) (x : ℕ → R) :
    parityMass m (act false (negWord m) x) = parityMass m x := by
  unfold parityMass
  rw [neg_first]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact neg_diff_odd m x ⟨i, Finset.mem_range.mp hi⟩

theorem sum_forward_diff (f : ℕ → R) (m : ℕ) :
    (∑ i ∈ Finset.range m, (f i - f (i+1))) = f 0 - f m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; abel

theorem pos_first (m : ℕ) (x : ℕ → R) :
    act true (posWord m) x 0 = x 0 +
      (if 0 < m then difference x 0 else 0) := by
  by_cases h : 0 < m
  · rw [if_pos h]
    exact pos_coord m x 0 0 h (Or.inl rfl)
  · have hm : m = 0 := by omega
    subst m
    simp [act, posWord]

theorem pos_mass (m : ℕ) (x : ℕ → R) :
    parityMass m (act true (posWord m) x) = parityMass m x := by
  let e : ℕ → R := fun k => if k < m then difference x (2*k) else 0
  have he : e m = 0 := if_neg (lt_irrefl m)
  have hsum : (∑ i ∈ Finset.range m,
      difference (act true (posWord m) x) (2*i+1)) =
      (∑ i ∈ Finset.range m, difference x (2*i+1)) +
      (∑ i ∈ Finset.range m, (e i - e (i+1))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [pos_diff_odd m x ⟨i,h⟩]
    dsimp [e]
    rw [if_pos h]
    abel
  unfold parityMass
  rw [pos_first, hsum, sum_forward_diff, he]
  have h0 : e 0 = (if 0 < m then difference x 0 else 0) := by simp [e]
  rw [h0]
  abel

def reverseTuple (m : ℕ) (x : ℕ → R) (j : ℕ) := x (2*m-j)

theorem reverse_odd (m : ℕ) (x : ℕ → R) (k : ℕ) (hk : k < m) :
    difference (reverseTuple m x) (2*k+1) = -difference x (2*(m-1-k)) := by
  simp only [difference, reverseTuple, neg_sub]
  have h₀ : 2*m-(2*k+1) = 2*(m-1-k)+1 := by omega
  have h₁ : 2*m-(2*k+1+1) = 2*(m-1-k) := by omega
  rw [h₀, h₁]

theorem reverse_even (m : ℕ) (x : ℕ → R) (k : ℕ) (hk : k < m) :
    difference (reverseTuple m x) (2*k) = -difference x (2*(m-1-k)+1) := by
  simp only [difference, reverseTuple, neg_sub]
  have h₀ : 2*m-2*k = 2*(m-1-k)+1+1 := by omega
  have h₁ : 2*m-(2*k+1) = 2*(m-1-k)+1 := by omega
  rw [h₀, h₁]

theorem even_odd_sum (m : ℕ) (x : ℕ → R) :
    (∑ i ∈ Finset.range m, difference x (2*i)) +
        (∑ i ∈ Finset.range m, difference x (2*i+1)) = x 0 - x (2*m) := by
  rw [← Finset.sum_add_distrib]
  let f : ℕ → R := fun i => x (2*i)
  change _ = f 0 - f m
  rw [← sum_forward_diff f m]
  apply Finset.sum_congr rfl
  intro i _
  simp only [f, difference, Nat.mul_add, Nat.mul_one]
  have h : 2*i+1+1 = 2*i+2 := by omega
  rw [h]
  abel

theorem reverse_mass (m : ℕ) (x : ℕ → R) :
    parityMass m (reverseTuple m x) = parityMass m x := by
  have hsum : (∑ i ∈ Finset.range m, difference (reverseTuple m x) (2*i+1)) =
      -(∑ i ∈ Finset.range m, difference x (2*i)) := by
    rw [← Finset.sum_neg_distrib]
    calc
      _ = ∑ i ∈ Finset.range m, -difference x (2*(m-1-i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact reverse_odd m x i (Finset.mem_range.mp hi)
      _ = _ := by
        simpa [Nat.sub_sub, Nat.add_comm] using
          (Finset.sum_range_reflect (fun i => -difference x (2*i)) m)
  simp only [parityMass, hsum, reverseTuple, Nat.sub_zero]
  have hs := even_odd_sum m x
  rw [sub_neg_eq_add]
  exact (eq_sub_iff_add_eq).2 (by rw [add_assoc, hs]; abel)

end TurkDifferenceAction



open scoped Matrix BigOperators

namespace TurkDifferenceAction

open Matrix TurkHalfBlock

variable {R : Type*} [CommRing R]

def diffVector (m : ℕ) (x : ℕ → R) : Index m → R :=
  Sum.elim (fun k => difference x (2*k.val)) (fun k => difference x (2*k.val+1))

def decodeVector (m : ℕ) (d : Index m → R) (i : ℕ) : R :=
  if h : i/2 < m then
    if i % 2 = 0 then d (Sum.inl ⟨i/2,h⟩) else d (Sum.inr ⟨i/2,h⟩)
  else 0

theorem decode_even (m : ℕ) (d : Index m → R) (k : Fin m) :
    decodeVector m d (2*k.val) = d (Sum.inl k) := by
  have h : (2*k.val)/2 = k.val := by omega
  have hm : (2*k.val)%2 = 0 := by omega
  simp [decodeVector, h, hm, k.isLt]

theorem decode_odd (m : ℕ) (d : Index m → R) (k : Fin m) :
    decodeVector m d (2*k.val+1) = d (Sum.inr k) := by
  have h : (2*k.val+1)/2 = k.val := by omega
  have hm : (2*k.val+1)%2 ≠ 0 := by omega
  simp [decodeVector, h, hm, k.isLt]

theorem diffVector_lift (m : ℕ) (d : Index m → R) :
    diffVector m (liftDiff m (decodeVector m d)) = d := by
  funext k
  cases k with
  | inl k => exact (lift_difference _ _ _).trans (decode_even m d k)
  | inr k => exact (lift_difference _ _ _).trans (decode_odd m d k)

theorem differences_of_vector_eq {m : ℕ} {x y : ℕ → R}
    (h : diffVector m x = diffVector m y) (i : ℕ) (hi : i < 2*m) :
    difference x i = difference y i := by
  have hm : i/2 < m := by omega
  by_cases hpar : i % 2 = 0
  · have he : i = 2*(i/2) := by omega
    have hh := congrFun h (Sum.inl ⟨i/2,hm⟩)
    change difference x (2*(i/2)) = difference y (2*(i/2)) at hh
    rwa [← he] at hh
  · have he : i = 2*(i/2)+1 := by omega
    have hh := congrFun h (Sum.inr ⟨i/2,hm⟩)
    change difference x (2*(i/2)+1) = difference y (2*(i/2)+1) at hh
    rwa [← he] at hh

private theorem sum_fin_value {m : ℕ} (a : ℕ) (v : Fin m → R) :
    (∑ j : Fin m, if j.val = a then v j else 0) = if h : a < m then v ⟨a,h⟩ else 0 := by
  by_cases h : a < m
  · rw [dif_pos h]
    rw [Finset.sum_eq_single ⟨a,h⟩]
    · simp
    · intro j _ hne
      have hv : j.val ≠ a := fun e => hne (Fin.ext e)
      simp [hv]
    · simp
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro j _
    have hv : j.val ≠ a := by have := j.isLt; omega
    simp [hv]

theorem bidiagonal_vec {m : ℕ} (v : Fin m → R) (i : Fin m) :
    (bidiagonal R m *ᵥ v) i =
      v i - (if h : i.val+1 < m then v ⟨i.val+1,h⟩ else 0) := by
  change (∑ j : Fin m, bidiagonal R m i j * v j) = _
  have h (j : Fin m) : bidiagonal R m i j * v j =
      (if j = i then v j else 0) - (if j.val = i.val+1 then v j else 0) := by
    by_cases e : j = i
    · subst j
      simp [bidiagonal]
    · by_cases es : j.val = i.val+1 <;>
        simp [bidiagonal, e, Ne.symm e, es, eq_comm]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [sum_fin_value]

theorem transpose_bidiagonal_vec {m : ℕ} (v : Fin m → R) (i : Fin m) :
    ((bidiagonal R m)ᵀ *ᵥ v) i =
      v i - (if h : 0 < i.val then v ⟨i.val-1, by have := i.isLt; omega⟩ else 0) := by
  change (∑ j : Fin m, bidiagonal R m j i * v j) = _
  have h (j : Fin m) : bidiagonal R m j i * v j =
      (if j = i then v j else 0) - (if i.val = j.val+1 then v j else 0) := by
    by_cases e : j = i
    · subst j
      simp [bidiagonal]
    · by_cases es : i.val = j.val+1 <;>
        simp [bidiagonal, e, es, eq_comm]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases hi : 0 < i.val
  · have h' (j : Fin m) : i.val = j.val+1 ↔ j.val = i.val-1 := by omega
    simp only [h']
    rw [sum_fin_value, dif_pos (show i.val-1 < m by have := i.isLt; omega), dif_pos hi]
  · have h' (j : Fin m) : i.val ≠ j.val+1 := by omega
    simp [h', hi]

theorem reverse_matrix_vec {m : ℕ} (v : Fin m → R) (i : Fin m) :
    (revMatrix R m *ᵥ v) i = v i.rev := by
  simp [Matrix.mulVec, dotProduct, revMatrix, ite_mul]

theorem positive_vec (m : ℕ) (x : ℕ → R) :
    diffVector m (act true (posWord m) x) = oddShear (bidiagonal R m) *ᵥ diffVector m x := by
  rw [oddShear, fromBlocks_mulVec]
  simp only [one_mulVec, zero_mulVec, add_zero]
  funext k
  cases k with
  | inl k => exact pos_diff_even m x k
  | inr k =>
    change difference (act true (posWord m) x) (2*k.val+1) =
      (bidiagonal R m *ᵥ fun l => difference x (2*l.val)) k + difference x (2*k.val+1)
    rw [pos_diff_odd, bidiagonal_vec]
    split <;> abel

theorem negative_vec (m : ℕ) (x : ℕ → R) :
    diffVector m (act false (negWord m) x) = evenShear (bidiagonal R m) *ᵥ diffVector m x := by
  rw [evenShear, fromBlocks_mulVec]
  simp only [one_mulVec, zero_mulVec, zero_add]
  funext k
  cases k with
  | inr k => exact neg_diff_odd m x k
  | inl k =>
    change difference (act false (negWord m) x) (2*k.val) =
      difference x (2*k.val) + ((bidiagonal R m)ᵀ *ᵥ fun l => difference x (2*l.val+1)) k
    rw [neg_diff_even, transpose_bidiagonal_vec]
    split <;> abel

theorem reverse_vec (m : ℕ) (x : ℕ → R) :
    diffVector m (reverseTuple m x) = reflect R m *ᵥ diffVector m x := by
  rw [reflect, fromBlocks_mulVec]
  simp only [zero_mulVec, zero_add, add_zero, neg_mulVec]
  funext k
  cases k with
  | inl k =>
    change difference (reverseTuple m x) (2*k.val) =
      -(revMatrix R m *ᵥ fun l => difference x (2*l.val+1)) k
    rw [reverse_even _ _ _ k.isLt, reverse_matrix_vec]
    simp [Fin.val_rev, Nat.sub_sub, Nat.add_comm]
  | inr k =>
    change difference (reverseTuple m x) (2*k.val+1) =
      -(revMatrix R m *ᵥ fun l => difference x (2*l.val)) k
    rw [reverse_odd _ _ _ k.isLt, reverse_matrix_vec]
    simp [Fin.val_rev, Nat.sub_sub, Nat.add_comm]

def grouped (m : ℕ) (x : ℕ → R) : ℕ → R := act false (negWord m) (act true (posWord m) x)

def naturalHalf (m r : ℕ) (x : ℕ → R) : ℕ → R :=
  (grouped m)^[r] (act false (negWord m) (reverseTuple m x))

theorem grouped_vec (m : ℕ) (x : ℕ → R) :
    diffVector m (grouped m x) = squareWord (bidiagonal R m) *ᵥ diffVector m x := by
  simp only [grouped, negative_vec, positive_vec, squareWord, mulVec_mulVec]

theorem grouped_iterate_vec (m r : ℕ) (x : ℕ → R) :
    diffVector m ((grouped m)^[r] x) = squareWord (bidiagonal R m)^r *ᵥ diffVector m x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', grouped_vec, ih, mulVec_mulVec, pow_succ']

theorem naturalHalf_vec (m r : ℕ) (x : ℕ → R) :
    diffVector m (naturalHalf m r x) = halfWord (bidiagonal R m) r *ᵥ diffVector m x := by
  simp only [naturalHalf, grouped_iterate_vec, negative_vec, reverse_vec, halfWord, mulVec_mulVec]

theorem grouped_mass (m : ℕ) (x : ℕ → R) :
    parityMass m (grouped m x) = parityMass m x := by
  rw [grouped, neg_mass, pos_mass]

theorem grouped_iterate_mass (m r : ℕ) (x : ℕ → R) :
    parityMass m ((grouped m)^[r] x) = parityMass m x := by
  induction r with
  | zero => rfl
  | succ r ih => rwa [Function.iterate_succ_apply', grouped_mass]

theorem naturalHalf_mass (m r : ℕ) (x : ℕ → R) :
    parityMass m (naturalHalf m r x) = parityMass m x := by
  simp only [naturalHalf, grouped_iterate_mass, neg_mass, reverse_mass]

theorem fixed_half_lift (m r : ℕ) (d : Index m → R)
    (hd : halfWord (bidiagonal R m) r *ᵥ d = d) :
    let x := liftDiff m (decodeVector m d)
    ∀ j ≤ 2*m, naturalHalf m r x j = x j := by
  dsimp only
  apply eq_of_mass_and_differences m
  · exact naturalHalf_mass _ _ _
  · apply differences_of_vector_eq
    rw [naturalHalf_vec, diffVector_lift, hd]

end TurkDifferenceAction



open Function
open scoped BigOperators

namespace TurkModTwo

open TurkDifferenceAction

def grouped (m : ℕ) (x : ℕ → ZMod 2) : ℕ → ZMod 2 :=
  act false (negWord m) (act true (posWord m) x)

private theorem binary_switch (a b : ZMod 2) :
    a + (a-b) = b ∧ b + (a-b) = a ∧ a - (a-b) = b ∧ b - (a-b) = a := by
  have htwo : (2 : ZMod 2) = 0 := by decide
  have ha : a+a = 0 := by rw [← two_mul, htwo, zero_mul]
  have hb : b+b = 0 := by rw [← two_mul, htwo, zero_mul]
  have h₁ : a+(a+b) = b := by rw [← add_assoc, ha, zero_add]
  have h₂ : b+(a+b) = a := by rw [show b+(a+b) = a+(b+b) by abel, hb, add_zero]
  simpa only [sub_eq_add_neg, CharTwo.neg_eq] using
    (show a+(a+b)=b ∧ b+(a+b)=a ∧ a+(a+b)=b ∧ b+(a+b)=a from ⟨h₁,h₂,h₁,h₂⟩)

private theorem pos_left (m : ℕ) (x : ℕ → ZMod 2) (k : ℕ) (hk : k < m) :
    act true (posWord m) x (2*k) = x (2*k+1) := by
  rw [pos_coord m x k _ hk (Or.inl rfl)]
  exact (binary_switch _ _).1

private theorem pos_right (m : ℕ) (x : ℕ → ZMod 2) (k : ℕ) (hk : k < m) :
    act true (posWord m) x (2*k+1) = x (2*k) := by
  rw [pos_coord m x k _ hk (Or.inr rfl)]
  exact (binary_switch _ _).2.1

private theorem neg_left (m : ℕ) (x : ℕ → ZMod 2) (k : ℕ) (hk : k < m) :
    act false (negWord m) x (2*k+1) = x (2*k+2) := by
  rw [neg_coord m x k _ hk (Or.inl rfl)]
  exact (binary_switch _ _).2.2.1

private theorem neg_right (m : ℕ) (x : ℕ → ZMod 2) (k : ℕ) (hk : k < m) :
    act false (negWord m) x (2*k+2) = x (2*k+1) := by
  rw [neg_coord m x k _ hk (Or.inr rfl)]
  exact (binary_switch _ _).2.2.2

private theorem grouped_zero (m : ℕ) (hm : 0 < m) (x : ℕ → ZMod 2) :
    grouped m x 0 = x 1 := by
  rw [grouped, neg_first]
  exact pos_left m x 0 hm

private theorem grouped_odd (m : ℕ) (x : ℕ → ZMod 2) (k : ℕ) (hk : k < m) :
    grouped m x (2*k+1) = x (if k + 1 < m then 2*k+3 else 2*m) := by
  unfold grouped
  rw [neg_left m _ k hk]
  split_ifs with h
  · have h₀ : 2*k+2 = 2*(k+1) := by omega
    have h₁ : 2*k+3 = 2*(k+1)+1 := by omega
    rw [h₀, h₁]
    exact pos_left m x (k+1) h
  · have he : 2*k+2 = 2*m := by omega
    rw [he, pos_last]

private theorem grouped_even (m : ℕ) (x : ℕ → ZMod 2) (k : ℕ) (hk : k < m) :
    grouped m x (2*k+2) = x (2*k) := by
  unfold grouped
  rw [neg_right m _ k hk, pos_right m _ k hk]

private def zig (m t : ℕ) : ℕ :=
  if t = 0 then 0 else if t ≤ m then 2*t-1 else 2*(2*m+1-t)

/-- Cyclic coordinates list the labels 0,1,3,...,2m-1,2m,2m-2,...,2. -/
def label (m : ℕ) (t : ZMod (2*m+1)) : ℕ := zig m t.val

private theorem label_le (m : ℕ) (t : ZMod (2*m+1)) : label m t ≤ 2*m := by
  have ht := ZMod.val_lt t
  unfold label zig
  split_ifs <;> omega

private theorem label_zero (m : ℕ) : label m 0 = 0 := by
  simp [label, zig]

private theorem label_surjOn (m : ℕ) (j : ℕ) (hj : j ≤ 2*m) :
    ∃ t : ZMod (2*m+1), label m t = j := by
  by_cases h₀ : j = 0
  · exact ⟨0, by rw [label_zero, h₀]⟩
  by_cases h : j % 2 = 1
  · let a := j/2+1
    have ha : a < 2*m+1 := by dsimp [a]; omega
    have hap : a ≠ 0 := by dsimp [a]; omega
    have hal : a ≤ m := by dsimp [a]; omega
    refine ⟨(a : ZMod (2*m+1)), ?_⟩
    rw [label, ZMod.val_natCast_of_lt ha]
    simp only [zig, if_neg hap, if_pos hal]
    dsimp [a]
    omega
  · let a := 2*m+1-j/2
    have ha : a < 2*m+1 := by dsimp [a]; omega
    have hap : a ≠ 0 := by dsimp [a]; omega
    have hal : ¬a ≤ m := by dsimp [a]; omega
    refine ⟨(a : ZMod (2*m+1)), ?_⟩
    rw [label, ZMod.val_natCast_of_lt ha]
    simp only [zig, if_neg hap, if_neg hal]
    dsimp [a]
    omega

/-- The two staggered swap blocks act by one cyclic shift on labels. -/
theorem grouped_label (m : ℕ) (hm : 0 < m) (x : ℕ → ZMod 2)
    (t : ZMod (2*m+1)) : grouped m x (label m t) = x (label m (t+1)) := by
  have ht : t.val < 2*m+1 := ZMod.val_lt t
  have h1 : (1 : ZMod (2*m+1)).val = 1 := ZMod.val_one'' (by omega)
  change grouped m x (zig m t.val) = x (zig m (t+1).val)
  rw [ZMod.val_add, h1]
  by_cases h₀ : t.val = 0
  · rw [h₀]
    simpa [zig, Nat.mod_eq_of_lt (show 1 < 2*m+1 by omega), show 1 ≤ m by omega] using
      grouped_zero m hm x
  · by_cases hl : t.val ≤ m
    · let k := t.val-1
      have hk : k < m := by dsimp [k]; omega
      have hcurr : zig m t.val = 2*k+1 := by
        simp only [zig, if_neg h₀, if_pos hl]
        dsimp [k]
        omega
      have hnext : (t.val+1) % (2*m+1) = t.val+1 := Nat.mod_eq_of_lt (by omega)
      rw [hcurr, grouped_odd m x k hk, hnext]
      by_cases hl' : t.val+1 ≤ m
      · have hkl : k+1 < m := by dsimp [k]; omega
        simp only [zig, if_neg (show t.val+1 ≠ 0 by omega), if_pos hl', if_pos hkl]
        congr 1
        dsimp [k]
        omega
      · have hkl : ¬k+1 < m := by dsimp [k]; omega
        simp only [zig, if_neg (show t.val+1 ≠ 0 by omega), if_neg hl', if_neg hkl]
        congr 1
        omega
    · let k := 2*m-t.val
      have hk : k < m := by dsimp [k]; omega
      have hcurr : zig m t.val = 2*k+2 := by
        simp only [zig, if_neg h₀, if_neg hl]
        dsimp [k]
        omega
      rw [hcurr, grouped_even m x k hk]
      by_cases hh : t.val+1 < 2*m+1
      · rw [Nat.mod_eq_of_lt hh]
        simp only [zig, if_neg (show t.val+1 ≠ 0 by omega),
          if_neg (show ¬t.val+1 ≤ m by omega)]
        congr 1
        dsimp [k]
        omega
      · have he : t.val+1 = 2*m+1 := by omega
        have hk0 : k = 0 := by dsimp [k]; omega
        rw [he, Nat.mod_self, hk0]
        simp [zig]

theorem grouped_iterate_label (m : ℕ) (hm : 0 < m) (q : ℕ) (x : ℕ → ZMod 2)
    (t : ZMod (2*m+1)) :
    ((grouped m)^[q] x) (label m t) = x (label m (t+(q : ZMod (2*m+1)))) := by
  induction q generalizing t with
  | zero => simp
  | succ q ih =>
    rw [Function.iterate_succ_apply', grouped_label m hm, ih, Nat.cast_succ]
    congr 2 <;> ring

/-- A fixed tuple for an iterate coprime to the odd cycle size is constant, even
if the fixed equations are initially only known up to a uniform additive shift. -/
theorem grouped_iterate_constant_of_uniform_diff (m q : ℕ) (hm : 0 < m)
    (hcop : Nat.Coprime q (2*m+1)) (x : ℕ → ZMod 2) (c : ZMod 2)
    (h : ∀ j ≤ 2*m, ((grouped m)^[q] x) j - x j = c) :
    ∀ j ≤ 2*m, x j = x 0 := by
  let f (t : ZMod (2*m+1)) := x (label m t)
  have hs (t : ZMod (2*m+1)) : f (t + (q : ZMod (2*m+1))) = f t + c := by
    have ht := h (label m t) (label_le m t)
    rw [grouped_iterate_label m hm] at ht
    simpa only [f, add_comm] using (sub_eq_iff_eq_add.mp ht)
  have hrun (k : ℕ) (t : ZMod (2*m+1)) :
      f (t + (k : ZMod (2*m+1)) * (q : ZMod (2*m+1))) = f t + k • c := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ = f ((t + (k : ZMod (2*m+1)) * (q : ZMod (2*m+1))) +
            (q : ZMod (2*m+1))) := by
          congr 1
          rw [Nat.cast_succ]
          ring
        _ = _ := by rw [hs, ih, succ_nsmul, add_assoc]
  have hchar : ((2*m+1 : ℕ) : ZMod 2) = 1 := by
    have htwo : (2 : ZMod 2) = 0 := by decide
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, htwo, zero_mul, zero_add]
  have hc : c = 0 := by
    have hz := hrun (2*m+1) 0
    rw [ZMod.natCast_self, zero_mul, add_zero, nsmul_eq_mul, hchar, one_mul] at hz
    have he : f 0 + (0 : ZMod 2) = f 0 + c := by simpa only [add_zero] using hz
    exact (add_left_cancel he).symm
  intro j hj
  obtain ⟨t, rfl⟩ := label_surjOn m j hj
  let u := ZMod.unitOfCoprime q hcop
  let k := (t * ((u⁻¹ : (ZMod (2*m+1))ˣ) : ZMod (2*m+1))).val
  have hu : (u : ZMod (2*m+1)) = (q : ZMod (2*m+1)) := ZMod.coe_unitOfCoprime q hcop
  have hk : (k : ZMod (2*m+1)) * (q : ZMod (2*m+1)) = t := by
    dsimp only [k]
    rw [ZMod.natCast_zmod_val, ← hu, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      mul_one]
  have ht := hrun k 0
  rw [zero_add, hk, hc, nsmul_zero, add_zero] at ht
  simpa only [f, label_zero] using ht

theorem grouped_iterate_fixed_constant (m q : ℕ) (hm : 0 < m)
    (hcop : Nat.Coprime q (2*m+1)) (x : ℕ → ZMod 2)
    (h : ∀ j ≤ 2*m, ((grouped m)^[q] x) j = x j) : ∀ j ≤ 2*m, x j = x 0 :=
  grouped_iterate_constant_of_uniform_diff m q hm hcop x 0
    (fun j hj => sub_eq_zero.mpr (h j hj))


open scoped Matrix

/-- Store consecutive differences with the even positions first. -/
def packedDiff (m : ℕ) (x : ℕ → ZMod 2) : Fin m ⊕ Fin m → ZMod 2 :=
  Sum.elim (fun i => difference x (2*i.val)) (fun i => difference x (2*i.val+1))

private def unpackDiff (m : ℕ) (d : Fin m ⊕ Fin m → ZMod 2) (i : ℕ) : ZMod 2 :=
  if h : i/2 < m then if i % 2 = 0 then d (Sum.inl ⟨i/2,h⟩)
    else d (Sum.inr ⟨i/2,h⟩) else 0

private theorem packed_lift (m : ℕ) (d : Fin m ⊕ Fin m → ZMod 2) :
    packedDiff m (liftDiff m (unpackDiff m d)) = d := by
  funext i
  rcases i with i | i
  · change difference (liftDiff m (unpackDiff m d)) (2*i.val) = d (Sum.inl i)
    rw [lift_difference]
    have hd : (2*i.val)/2 = i.val := by omega
    have hp : (2*i.val)%2 = 0 := by omega
    simp [unpackDiff, hd, hp, i.isLt]
  · change difference (liftDiff m (unpackDiff m d)) (2*i.val+1) = d (Sum.inr i)
    rw [lift_difference]
    have hd : (2*i.val+1)/2 = i.val := by omega
    have hp : (2*i.val+1)%2 = 1 := by omega
    simp [unpackDiff, hd, hp, i.isLt]

/-- An exact coefficient matrix for the grouped differences has trivial fixed
space at any exponent coprime to the odd number of labels. -/
theorem matrix_fixed_zero_of_intertwining (m q : ℕ) (hm : 0 < m)
    (hcop : Nat.Coprime q (2*m+1))
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ZMod 2))
    (hM : ∀ x : ℕ → ZMod 2, packedDiff m (grouped m x) = M *ᵥ packedDiff m x) :
    ∀ d : Fin m ⊕ Fin m → ZMod 2, M ^ q *ᵥ d = d → d = 0 := by
  intro d hfixed
  let x := liftDiff m (unpackDiff m d)
  have hdx : packedDiff m x = d := packed_lift m d
  have hIter (k : ℕ) : packedDiff m ((grouped m)^[k] x) =
      M ^ k *ᵥ packedDiff m x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', hM, ih, Matrix.mulVec_mulVec, pow_succ']
  let y := (grouped m)^[q] x
  have hDy : packedDiff m y = packedDiff m x := by
    change packedDiff m ((grouped m)^[q] x) = packedDiff m x
    rw [hIter, hdx, hfixed]
  have hdif (i : ℕ) (hi : i < 2*m) : difference y i = difference x i := by
    let k : Fin m := ⟨i/2, by omega⟩
    by_cases hp : i % 2 = 0
    · have hi' : i = 2*(i/2) := by omega
      have h := congrFun hDy (Sum.inl k)
      change difference y (2*(i/2)) = difference x (2*(i/2)) at h
      rwa [← hi'] at h
    · have hi' : i = 2*(i/2)+1 := by omega
      have h := congrFun hDy (Sum.inr k)
      change difference y (2*(i/2)+1) = difference x (2*(i/2)+1) at h
      rwa [← hi'] at h
  have hshift : ∀ j ≤ 2*m, y j-x j = y 0-x 0 := by
    intro j
    induction j with
    | zero => intro; rfl
    | succ j ih =>
      intro hj
      have hj' := hdif j (by omega)
      unfold difference at hj'
      calc
        y (j+1)-x (j+1) = (y j-x j)-((y j-y (j+1))-(x j-x (j+1))) := by abel
        _ = _ := by rw [hj', sub_self, sub_zero, ih (by omega)]
  have hc := grouped_iterate_constant_of_uniform_diff m q hm hcop x (y 0-x 0) hshift
  rw [← hdx]
  funext i
  rcases i with i | i
  · change x (2*i.val)-x (2*i.val+1) = 0
    rw [hc (2*i.val) (by have := i.isLt; omega), hc (2*i.val+1) (by have := i.isLt; omega), sub_self]
  · change x (2*i.val+1)-x (2*i.val+1+1) = 0
    rw [hc (2*i.val+1) (by have := i.isLt; omega), hc (2*i.val+1+1) (by have := i.isLt; omega), sub_self]

end TurkModTwo






namespace TurkDifferenceAction

open OMA.S_arxiv_2602_00976 TurkArtinAction

variable {R : Type*} [AddCommGroup R]

def restrictLabels (m : ℕ) (x : ℕ → R) : Fin (2*m+1) → Multiplicative R :=
  fun j => Multiplicative.ofAdd (x j.val)

theorem restrict_change (m i : ℕ) (x : ℕ → R) (positive : Bool)
    (hi : i+1 < 2*m+1) (hpar : i % 2 = 0 ↔ positive = true) :
    restrictLabels m (changeAt positive i x) = labelCross i (restrictLabels m x) := by
  funext j
  let l : Fin (2*m+1) := ⟨i, by omega⟩
  let r : Fin (2*m+1) := ⟨i+1, hi⟩
  have hl : j = l ↔ j.val = i := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  have hr : j = r ↔ j.val = i+1 := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  unfold labelCross
  rw [dif_pos hi]
  change _ =
    if i % 2 = 0 then
      if j = l then _ else if j = r then _ else _
    else if j = l then _ else if j = r then _ else _
  simp only [hpar, hl, hr]
  apply Multiplicative.toAdd.injective
  by_cases h₁ : j.val = i
  · have h₂ : j.val ≠ i+1 := by omega
    cases positive <;>
      simp [restrictLabels, changeAt, difference, h₁, h₂, l, r] <;> abel
  · by_cases h₂ : j.val = i+1
    · cases positive <;>
        simp [restrictLabels, changeAt, difference, h₁, h₂, l, r] <;> abel
    · simp [restrictLabels, changeAt, h₁, h₂]

theorem restrict_act (m : ℕ) (positive : Bool) (word : List ℕ) (x : ℕ → R)
    (h : ∀ i ∈ word, i+1 < 2*m+1 ∧ (i % 2 = 0 ↔ positive = true)) :
    restrictLabels m (act positive word x) =
      word.foldl (fun a i => labelCross i a) (restrictLabels m x) := by
  induction word generalizing x with
  | nil => rfl
  | cons i word ih =>
    simp only [List.foldl_cons]
    change restrictLabels m (act positive word (changeAt positive i x)) = _
    rw [ih _ (fun k hk => h k (by simp [hk]))]
    have hi := h i (by simp)
    rw [restrict_change m i x positive hi.1 hi.2]

theorem restrict_pos (m : ℕ) (x : ℕ → R) :
    restrictLabels m (act true (posWord m) x) =
      (evenCrossings m).foldl (fun a i => labelCross i a) (restrictLabels m x) := by
  apply restrict_act
  intro i hi
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
  have := List.mem_range.mp hk
  simp only [Bool.true_eq, iff_true]
  omega

theorem restrict_neg (m : ℕ) (x : ℕ → R) :
    restrictLabels m (act false (negWord m) x) =
      (oddCrossings m).foldl (fun a i => labelCross i a) (restrictLabels m x) := by
  apply restrict_act
  intro i hi
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
  have := List.mem_range.mp hk
  simp only [Bool.false_eq_true, iff_false]
  omega

theorem restrict_grouped {S : Type*} [CommRing S] (m : ℕ) (x : ℕ → S) :
    restrictLabels m (grouped m x) = groupedLabels m (restrictLabels m x) := by
  rw [grouped, restrict_neg, restrict_pos, groupedLabels, List.foldl_append]

theorem restrict_reverse (m : ℕ) (x : ℕ → R) :
    restrictLabels m (reverseTuple m x) = fun j => restrictLabels m x j.rev := by
  funext j
  change Multiplicative.ofAdd (x (2*m-j.val)) = Multiplicative.ofAdd (x j.rev.val)
  rw [Fin.val_rev]
  congr 2
  omega

theorem restrict_half {S : Type*} [CommRing S] (m r : ℕ) (x : ℕ → S) :
    restrictLabels m (naturalHalf m r x) = halfLabels m r (restrictLabels m x) := by
  have h : Function.Semiconj (restrictLabels (R := S) m) (grouped m) (groupedLabels m) :=
    restrict_grouped m
  unfold naturalHalf halfLabels
  rw [h.iterate_right r _, restrict_neg, restrict_reverse]

theorem halfLabels_map {U W : Type*} [CommGroup U] [CommGroup W]
    (f : U →* W) (m r : ℕ) (x : Fin (2*m+1) → U) :
    halfLabels m r (fun j => f (x j)) = fun j => f (halfLabels m r x j) := by
  let F : (Fin (2*m+1) → U) → Fin (2*m+1) → W := fun x j => f (x j)
  have h : Function.Semiconj F (groupedLabels m) (groupedLabels m) :=
    fun a => (fold_label_map f _ a).symm
  have hl (x : Fin (2*m+1) → U) :
      (oddCrossings m).foldl (fun a i => labelCross i a) (fun j => f (x j.rev)) =
        F ((oddCrossings m).foldl (fun a i => labelCross i a) (fun j => x j.rev)) :=
    fold_label_map f _ _
  unfold halfLabels
  rw [hl]
  exact (h.iterate_right r _).symm

theorem adjacent_distinct_of_nonzero {S : Type*} [CommRing S] {m : ℕ} {x : ℕ → S}
    (h : diffVector m x ≠ 0) : ∃ j, ∃ hj : j+1 < 2*m+1,
      restrictLabels m x ⟨j, by omega⟩ ≠ restrictLabels m x ⟨j+1,hj⟩ := by
  by_contra! hn
  apply h
  funext k
  cases k with
  | inl i =>
    have hi : 2*i.val+1 < 2*m+1 := by have := i.isLt; omega
    exact sub_eq_zero.mpr (congrArg Multiplicative.toAdd (hn (2*i.val) hi))
  | inr i =>
    have hi : 2*i.val+1+1 < 2*m+1 := by have := i.isLt; omega
    exact sub_eq_zero.mpr (congrArg Multiplicative.toAdd (hn (2*i.val+1) hi))

end TurkDifferenceAction



namespace TurkDifferenceAction

open scoped Matrix
open OMA.S_arxiv_2602_00976 TurkArtinAction TurkHalfBlock

theorem odd_prime_two_ne_zero {l : ℕ} (hp : l.Prime) (hl₂ : l ≠ 2) : (2 : ZMod l) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff 2 l).mp (by simpa using h)
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with hl | hl
  · exact hp.ne_one hl
  · exact hl₂ hl

theorem square_distinct_unit {l : ℕ} [NeZero l] (hp : l.Prime) (hl₂ : l ≠ 2)
    {a b : Multiplicative (ZMod l)} (h : a ≠ b) :
    (zmodUnit l a : ℂ)^2 ≠ (zmodUnit l b : ℂ)^2 := by
  letI : Fact l.Prime := ⟨hp⟩
  intro hs
  apply h
  apply Multiplicative.toAdd.injective
  have hh : a^2 = b^2 := by
    apply zmodUnit_injective l
    apply Units.ext
    simpa [pow_two] using hs
  have hn : (2 : ZMod l) * Multiplicative.toAdd a = 2 * Multiplicative.toAdd b := by
    rw [two_mul, two_mul]
    have hsums := congrArg (Multiplicative.toAdd : Multiplicative (ZMod l) ≃ ZMod l) hh
    simpa only [pow_two, toAdd_mul] using hsums
  exact mul_left_cancel₀ (odd_prime_two_ne_zero hp hl₂) hn

theorem exists_half_coloring (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (hc : Nat.Coprime (2*m+1) (2*r+1)) :
    ∃ A : Fin (2*m+1) → ℂˣ, halfLabels m r A = A ∧
      ∃ j, ∃ hj : j+1 < 2*m+1, (A ⟨j, by omega⟩ : ℂ)^2 ≠ (A ⟨j+1,hj⟩ : ℂ)^2 := by
  have h2 : ∀ d : Index m → ZMod 2,
      squareWord (bidiagonal (ZMod 2) m)^(2*r+1) *ᵥ d = d → d = 0 :=
    TurkModTwo.matrix_fixed_zero_of_intertwining m (2*r+1) hm hc.symm _ (grouped_vec m)
  obtain ⟨l, hp, ho, d, hn, hd⟩ := exists_odd_prime_fixed m r hm hr h2
  letI : NeZero l := ⟨hp.ne_zero⟩
  let x := liftDiff m (decodeVector m d)
  let labels := restrictLabels m x
  have hf : halfLabels m r labels = labels := by
    rw [← restrict_half]
    funext j
    apply congrArg Multiplicative.ofAdd
    exact fixed_half_lift m r d hd j.val (by have := j.isLt; omega)
  have hne : diffVector m x ≠ 0 := by
    rw [show diffVector m x = d from diffVector_lift _ _]
    exact hn
  obtain ⟨j,hj,hj'⟩ := adjacent_distinct_of_nonzero hne
  refine ⟨fun j => zmodUnit l (labels j), ?_, j, hj, square_distinct_unit hp ho hj'⟩
  rw [halfLabels_map, hf]

theorem dihedral_kappa_ne_zero {u v : ℂˣ} (h : (u : ℂ)^2 ≠ (v : ℂ)^2) :
    TurkChart.pairKappa (dihedral u) (dihedral v) ≠ 0 := by
  intro hh
  apply h
  have hu := Units.mul_inv u
  have hv := Units.mul_inv v
  simp only [Units.val_inv_eq_inv_val] at hu hv
  simp [TurkChart.pairKappa, dihedral] at hh
  linear_combination -(u : ℂ) * (v : ℂ) * hh - (u : ℂ)^2 * hv + (v : ℂ)^2 * hu

open TurkChart in
noncomputable def point_of_dihedral {p : ℕ} (half : WordTuple p) (u : Fin p → ℂˣ)
    (hfixed : psi half (fun i => dihedral (u i)) = fun i => dihedral (u i))
    {j : ℕ} (hj : j+1 < p)
    (h : (u ⟨j, by omega⟩ : ℂ)^2 ≠ (u ⟨j+1,hj⟩ : ℂ)^2) : DihedralPoint half hj := by
  let i₀ : Fin p := ⟨j, by omega⟩
  let i₁ : Fin p := ⟨j+1, hj⟩
  have hk := dihedral_kappa_ne_zero h
  have hb : ∀ i, dihedral (u i) 0 1 ≠ 0 := by
    intro i
    simpa [dihedral] using Units.ne_zero (u i)
  refine ⟨0, fun i => dihedral (u i), fun i => dihedral_det (u i), ?_, hfixed, hb, ?_, ?_, hk⟩
  · intro i
    simp [dihedral, Matrix.trace, Fin.sum_univ_two]
  · simpa [dihedral] using Units.ne_zero (u i₀)⁻¹
  · change pivot half (fun i => dihedral (u i)) 0 i₀ i₁ ≠ 0
    have e : pivot half (fun i => dihedral (u i)) 0 i₀ i₁ =
        -(dihedral (u i₀) 0 1) * pairKappa (dihedral (u i₀)) (dihedral (u i₁)) := by
      simp only [pivot, hfixed, pairKappa, Matrix.mul_apply, Fin.sum_univ_two]
      simp [dihedral]
      ring
    rw [e]
    exact mul_ne_zero (neg_ne_zero.mpr (hb i₀)) hk

end TurkDifferenceAction



open OMA.S_arxiv_2602_00976 TurkArtinAction TurkDifferenceAction

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_00976.main := by
  intro p q hp hq hop hoq hc
  obtain ⟨m, rfl⟩ := hop
  obtain ⟨r, rfl⟩ := hoq
  have hm : 0 < m := by omega
  have hr : 0 < r := by omega
  obtain ⟨u, hfixed, j, hj, hsep⟩ := exists_half_coloring m r hm hr hc
  have hmats : TurkChart.psi (halfWords m r) (fun i => dihedral (u i)) =
      fun i => dihedral (u i) := by
    change TurkChart.psi _ (tupleValues (dihedralTuple u)) = tupleValues (dihedralTuple u)
    rw [← TurkChart.matrix_twisted_half m r (dihedralTuple u)]
    exact congrArg tupleValues (halfLabels_fixed_dihedral u hfixed)
  exact TurkChart.two_le_frozen_of_point m r (point_of_dihedral (halfWords m r) u hmats hj hsep)
