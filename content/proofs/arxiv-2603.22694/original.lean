import OMAStatements.S_arxiv_2603_22694

open OMA.S_arxiv_2603_22694

namespace DK

abbrev W (n : ℕ) := List (Gen2 n)
abbrev P (n : ℕ) := FA n × F n
abbrev Q (n : ℕ) := F n ⧸ N n

def lower {n : ℕ} (a b : Gen2 n) : Prop := a.val.2 < b.val.2

instance {n : ℕ} (a b : Gen2 n) : Decidable (lower a b) :=
  inferInstanceAs (Decidable (a.val.2 < b.val.2))

-- A swap places the letter with the larger right endpoint first.
def rank {n : ℕ} (a : Gen2 n) : ℕ := n - a.val.2.val

def wordLT {n : ℕ} : W n → W n → Prop :=
  List.Shortlex (fun a b => rank a < rank b)

theorem wordWF (n : ℕ) : WellFounded (@wordLT n) :=
  List.Shortlex.wf (InvImage.wf rank Nat.lt_wfRel.wf)

theorem rank_lt {n : ℕ} {a b : Gen2 n} (h : lower a b) : rank b < rank a := by
  have ha := a.val.2.isLt
  have hb := b.val.2.isLt
  change a.val.2.val < b.val.2.val at h
  unfold rank
  omega

theorem lex_post {α : Type*} {r : α → α → Prop} {x y : List α}
    (h : List.Lex r x y) (hl : x.length = y.length) (q : List α) :
    List.Lex r (x ++ q) (y ++ q) := by
  induction h with
  | nil => simp at hl
  | cons _ ih => exact List.Lex.cons (ih (by simpa using hl))
  | rel h => exact List.Lex.rel h

theorem wordLT_context {n : ℕ} {x y : W n} (h : wordLT x y) (p q : W n) :
    wordLT (p ++ x ++ q) (p ++ y ++ q) := by
  unfold wordLT at *
  rw [List.shortlex_def] at *
  simp only [List.length_append]
  rcases h with h | ⟨hl, hx⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, (lex_post hx hl q).append_left _ p |> (by simpa only [List.append_assoc] using ·)⟩

theorem wordLT_head {n : ℕ} {a b : Gen2 n} {u v : W n}
    (h : rank a < rank b) (hl : u.length = v.length) :
    wordLT (a :: u) (b :: v) :=
  List.Shortlex.of_lex (by simp [hl]) (List.Lex.rel h)

noncomputable def word {n : ℕ} (w : W n) : FA n :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm (MonoidAlgebra.single (FreeMonoid.ofList w) 1)

@[simp] theorem word_app {n : ℕ} (p q : W n) : word (p ++ q) = word p * word q := by
  simp only [word, FreeMonoid.ofList_append, ← map_mul, MonoidAlgebra.single_mul_single, one_mul]

@[simp] theorem word_nil {n : ℕ} : word ([] : W n) = 1 := by
  change FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm
    (MonoidAlgebra.single (1 : FreeMonoid (Gen2 n)) (1 : ℂ)) = _
  rw [← MonoidAlgebra.one_def, map_one]

@[simp] theorem word_single {n : ℕ} (a : Gen2 n) : word [a] = FreeAlgebra.ι ℂ a := by
  apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  simp only [word, AlgEquiv.apply_symm_apply]
  change _ = (FreeAlgebra.lift ℂ _) (FreeAlgebra.ι ℂ a)
  rw [FreeAlgebra.lift_ι_apply]
  rfl

theorem word_cons {n : ℕ} (a : Gen2 n) (w : W n) :
    word (a :: w) = FreeAlgebra.ι ℂ a * word w := by
  change word ([a] ++ w) = _
  rw [word_app, word_single]

theorem span_words {n : ℕ} {U : Submodule ℂ (FA n)} (h : ∀ w : W n, word w ∈ U) :
    ∀ x : FA n, x ∈ U := by
  intro x
  let e : FA n ≃ₐ[ℂ] MonoidAlgebra ℂ (FreeMonoid (Gen2 n)) :=
    FreeAlgebra.equivMonoidAlgebraFreeMonoid
  rw [← e.symm_apply_apply x]
  generalize e x = f
  induction f using MonoidAlgebra.induction_on with
  | of w => exact h (FreeMonoid.toList w)
  | add x y hx hy => rw [map_add]; exact U.add_mem hx hy
  | smul c x hx => rw [map_smul]; exact U.smul_mem c hx

def leftMate {n : ℕ} (a b : Gen2 n) (h : lower a b) : Gen2 n :=
  ⟨(a.val.1, b.val.2), lt_trans a.property h⟩

def rightMate {n : ℕ} (a b : Gen2 n) (h : lower a b) : Gen2 n :=
  ⟨(a.val.2, b.val.2), h⟩

def extra {n : ℕ} (a b : Gen2 n) (h : lower a b) : Option (Gen2 n) :=
  if b.val.1 = a.val.1 then some (rightMate a b h)
  else if b.val.1 = a.val.2 then some (leftMate a b h)
  else none

def tail {n : ℕ} (a b : Gen2 n) (h : lower a b) : List (ℤ × W n) :=
  (1, [b,a]) :: match extra a b h with
  | none => []
  | some c => [(1,[b,c]), (-1,[c,b])]

noncomputable def label {n : ℕ} (a b : Gen2 n) : F n :=
  if b.val.1 = a.val.1 then
    lF a.val.1 a.val.2 b.val.2 + rF a.val.1 a.val.2 b.val.2
  else if b.val.1 = a.val.2 then -rF a.val.1 a.val.2 b.val.2
  else 0

def eval {α M : Type*} [AddCommGroup M] (f : α → M) (l : List (ℤ × α)) : M :=
  (l.map fun c => c.1 • f c.2).sum

theorem eval_comp {α β M : Type*} [AddCommGroup M]
    (f : β → M) (g : α → β) (l : List (ℤ × α)) :
    eval f (l.map (fun x => (x.1, g x.2))) = eval (f ∘ g) l := by
  simp [eval, Function.comp_def, List.map_map]

theorem eval_linear {α M M' : Type*} [AddCommGroup M] [AddCommGroup M']
    [Module ℂ M] [Module ℂ M'] (L : M →ₗ[ℂ] M') (f : α → M) (l : List (ℤ × α)) :
    L (eval f l) = eval (L ∘ f) l := by
  induction l with
  | nil => simp [eval]
  | cons a l ih =>
    change L (a.1 • f a.2 + eval f l) = a.1 • L (f a.2) + eval (L ∘ f) l
    rw [map_add, map_zsmul, ih]

theorem eval_mem {α M : Type*} [AddCommGroup M] [Module ℂ M]
    (U : Submodule ℂ M) {f : α → M} {l : List (ℤ × α)}
    (h : ∀ a ∈ l, f a.2 ∈ U) : eval f l ∈ U := by
  induction l with
  | nil => exact U.zero_mem
  | cons a l ih =>
    exact U.add_mem (zsmul_mem (h a (by simp)) _) (ih (fun b hb => h b (by simp [hb])))

theorem tail_grade {n : ℕ} {a b : Gen2 n} (h : lower a b) :
    ∀ t ∈ tail a b h, t.2.length = 2 ∧ wordLT t.2 [a,b] := by
  have hb := rank_lt h
  have hc (c : Gen2 n) (he : extra a b h = some c) : rank c = rank b := by
    unfold extra at he
    split at he
    · injection he with he
      subst c
      rfl
    · split at he
      · injection he with he
        subst c
        rfl
      · cases he
  unfold tail
  split
  · intro t ht
    have := List.mem_singleton.mp ht
    subst t
    exact ⟨rfl, wordLT_head hb rfl⟩
  · rename_i c he
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨rfl, wordLT_head hb rfl⟩
    · exact ⟨rfl, wordLT_head hb rfl⟩
    · exact ⟨rfl, wordLT_head ((hc _ he).trans_lt hb) rfl⟩

structure Atom (n : ℕ) where
  pre : W n
  a : Gen2 n
  b : Gen2 n
  post : W n
  order : lower a b

def Atom.head {n : ℕ} (t : Atom n) : W n := t.pre ++ [t.a,t.b] ++ t.post

def Atom.rest {n : ℕ} (t : Atom n) : List (ℤ × W n) :=
  (tail t.a t.b t.order).map (fun c => (c.1, t.pre ++ c.2 ++ t.post))

theorem Atom.rest_lt {n : ℕ} (t : Atom n) (c : ℤ × W n) (hc : c ∈ t.rest) :
    wordLT c.2 t.head := by
  rcases List.mem_map.mp hc with ⟨v, hv, rfl⟩
  exact wordLT_context (tail_grade t.order v hv).2 t.pre t.post

noncomputable def Atom.value {n : ℕ} (t : Atom n) : F n :=
  incl n (word t.pre) * label t.a t.b * incl n (word t.post)

-- The two components record a quadratic relation and its lift to the free bimodule.
noncomputable def Atom.row {n : ℕ} (t : Atom n) : P n :=
  (word t.head - eval word t.rest, t.value)

def defects (n : ℕ) : Set (P n) := {u | u.1 = 0 ∧ u.2 ∈ N n}

noncomputable def below {n : ℕ} (w : W n) : Submodule ℂ (P n) :=
  Submodule.span ℂ ({u | ∃ t : Atom n, wordLT t.head w ∧ t.row = u} ∪ defects n)

noncomputable def correction {n : ℕ} (w : W n)
    (ih : ∀ x, wordLT x w → Q n) : Q n := by
  classical
  exact if h : ∃ t : Atom n, t.head = w then
    let t := h.choose
    (N n).mkQ t.value +
      (t.rest.attach.map fun c =>
        c.1.1 • ih c.1.2 (h.choose_spec ▸ t.rest_lt c.1 c.2)).sum
    else 0

noncomputable def correct {n : ℕ} (w : W n) : Q n :=
  (wordWF n).fix correction w

theorem correct_eq {n : ℕ} (w : W n) (h : ∃ t : Atom n, t.head = w) :
    correct w = (N n).mkQ h.choose.value + eval correct h.choose.rest := by
  classical
  unfold correct
  rw [WellFounded.fix_eq]
  simp only [correction, dif_pos h, eval, List.map_subtype, List.unattach_attach]

noncomputable def integrate (n : ℕ) : FA n →ₗ[ℂ] Q n :=
  (Finsupp.linearCombination ℂ (fun w : FreeMonoid (Gen2 n) => correct (FreeMonoid.toList w))).comp
    ((MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap.comp
      FreeAlgebra.equivMonoidAlgebraFreeMonoid.toLinearMap)

@[simp] theorem integrate_word {n : ℕ} (w : W n) : integrate n (word w) = correct w := by
  simp only [integrate, word, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.apply_symm_apply]
  change Finsupp.linearCombination ℂ _ (MonoidAlgebra.single _ _).coeff = _
  rw [MonoidAlgebra.coeff_single, Finsupp.linearCombination_single, one_smul]
  change correct (FreeMonoid.ofList.symm (FreeMonoid.ofList w)) = correct w
  rw [Equiv.symm_apply_apply]

noncomputable def residual (n : ℕ) : P n →ₗ[ℂ] Q n :=
  (integrate n).comp (LinearMap.fst ℂ _ _) - (N n).mkQ.comp (LinearMap.snd ℂ _ _)

theorem residual_row {n : ℕ} (t : Atom n) :
    residual n t.row = correct t.head - eval correct t.rest - (N n).mkQ t.value := by
  simp [residual, Atom.row, eval_linear, Function.comp_def]

theorem residual_defect {n : ℕ} {u : P n} (h : u ∈ defects n) : residual n u = 0 := by
  rcases h with ⟨h₁, h₂⟩
  have hh : (N n).mkQ u.2 = 0 := (Submodule.Quotient.mk_eq_zero _).2 h₂
  simp [residual, h₁, hh]

-- Comparing two reductions at the same head only requires rows at smaller words.
theorem all_residual_zero {n : ℕ}
    (diamond : ∀ s t : Atom n, s.head = t.head → s.row - t.row ∈ below s.head) :
    ∀ t : Atom n, residual n t.row = 0 := by
  suffices ∀ w : W n, ∀ t : Atom n, t.head = w → residual n t.row = 0 from
    fun t => this t.head t rfl
  intro w
  induction w using (wordWF n).induction with
  | h w ih =>
    intro t ht
    have h : ∃ s : Atom n, s.head = w := ⟨t, ht⟩
    have hs : residual n h.choose.row = 0 := by
      rw [residual_row, h.choose_spec, correct_eq w h]
      abel
    have hmem := diamond t h.choose (ht.trans h.choose_spec.symm)
    rw [ht] at hmem
    have hk : ∀ u ∈ below w, residual n u = 0 := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        rcases hu with ⟨r, hr, rfl⟩ | hd
        · exact ih r.head hr r rfl
        · exact residual_defect hd
      | zero => exact map_zero _
      | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
      | smul a u _ hu => rw [map_smul, hu, smul_zero]
    have hz := hk _ hmem
    rwa [map_sub, hs, sub_zero] at hz

def edge {n : ℕ} (i j : Fin (n+1)) (h : i < j) : Gen2 n := ⟨(i,j),h⟩

@[simp] theorem a_edge {n : ℕ} (i j : Fin (n+1)) (h : i < j) :
    aA i j = FreeAlgebra.ι ℂ (edge i j h) := by
  simp [aA, edge, h]

theorem bdry_incl {n : ℕ} (x : FA n) : bdry n (incl n x) = x := by
  have h : (bdry n).comp (incl n) = AlgHom.id ℂ (FA n) := by
    apply FreeAlgebra.hom_ext
    funext g
    simp [Function.comp_def, incl, bdry, bdryGen]
  exact DFunLike.congr_fun h x

theorem bdry_lF {n : ℕ} {i j k : Fin (n+1)} (h : i < j) (h' : j < k) :
    bdry n (lF i j k) = OMA.S_arxiv_2603_22694.comm (aA i j) (aA i k + aA j k) := by
  simp [lF, h, h', bdry, bdryGen]

theorem bdry_rF {n : ℕ} {i j k : Fin (n+1)} (h : i < j) (h' : j < k) :
    bdry n (rF i j k) = OMA.S_arxiv_2603_22694.comm (aA j k) (aA i j + aA i k) := by
  simp [rF, h, h', bdry, bdryGen]

theorem m1_gen {n : ℕ} (v : Gen3 n ⊕ Gen3 n) :
    FreeAlgebra.ι ℂ (Sum.inr v) ∈ M1 n := by
  apply Submodule.subset_span
  exact ⟨1, 1, v, by simp⟩

@[simp] theorem m1_lF {n : ℕ} (i j k : Fin (n+1)) : lF i j k ∈ M1 n := by
  unfold lF
  split
  · exact m1_gen _
  · exact (M1 n).zero_mem

@[simp] theorem m1_rF {n : ℕ} (i j k : Fin (n+1)) : rF i j k ∈ M1 n := by
  unfold rF
  split
  · exact m1_gen _
  · exact (M1 n).zero_mem

noncomputable def act {R : Type*} [Ring R] [Algebra ℂ R] (p q : R) : R →ₗ[ℂ] R :=
  (LinearMap.mulRight ℂ q).comp (LinearMap.mulLeft ℂ p)

@[simp] theorem act_apply {R : Type*} [Ring R] [Algebra ℂ R] (p q x : R) :
    act p q x = p * x * q := rfl

theorem m1_act {n : ℕ} {x : F n} (hx : x ∈ M1 n) (p q : FA n) :
    act (incl n p) (incl n q) x ∈ M1 n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨a,b,v,rfl⟩
    apply Submodule.subset_span
    exact ⟨p*a,b*q,v,by simp [mul_assoc]⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact (M1 n).add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact (M1 n).smul_mem c hx

theorem m1_mul_left {n : ℕ} {x : F n} (hx : x ∈ M1 n) (p : FA n) :
    incl n p * x ∈ M1 n := by simpa using m1_act hx p 1

theorem m1_mul_right {n : ℕ} {x : F n} (hx : x ∈ M1 n) (p : FA n) :
    x * incl n p ∈ M1 n := by simpa using m1_act hx 1 p

theorem m1_comm {n : ℕ} {x : F n} (hx : x ∈ M1 n) (p : FA n) :
    OMA.S_arxiv_2603_22694.comm (incl n p) x ∈ M1 n :=
  (M1 n).sub_mem (m1_mul_left hx p) (m1_mul_right hx p)

theorem m1_label {n : ℕ} (a b : Gen2 n) : label a b ∈ M1 n := by
  unfold label
  split
  · exact (M1 n).add_mem (m1_lF _ _ _) (m1_rF _ _ _)
  · split
    · exact (M1 n).neg_mem (m1_rF _ _ _)
    · exact (M1 n).zero_mem

theorem m1_rb {n : ℕ} {x : F n} (hx : x ∈ RB n) : x ∈ M1 n := by
  rcases hx with h | h
  · rcases h with ⟨i,j,k,l,_,_,_,h|h|h|h|h|h⟩ <;> subst x <;>
      simp only [aF, ← map_add]
    · exact (M1 n).add_mem
        ((M1 n).sub_mem (m1_comm (m1_rF i j k) _) (m1_comm (m1_lF j k l) _))
        (m1_comm ((M1 n).add_mem (m1_lF i j l) (m1_lF i k l)) _)
    · exact (M1 n).sub_mem
        ((M1 n).add_mem (m1_comm (m1_rF j k l) _)
          (m1_comm ((M1 n).add_mem (m1_rF i j k) (m1_rF i j l)) _))
        (m1_comm (m1_rF i k l) _)
    · exact (M1 n).sub_mem
        ((M1 n).add_mem (m1_comm (m1_lF i j k) _)
          (m1_comm ((M1 n).add_mem (m1_lF i k l) (m1_lF j k l)) _))
        (m1_comm (m1_lF i j l) _)
    · exact (M1 n).sub_mem
        ((M1 n).add_mem (m1_comm (m1_lF j k l) _)
          (m1_comm ((M1 n).add_mem (m1_rF i j l) (m1_rF i k l)) _))
        (m1_comm (m1_rF i j k) _)
    · exact (M1 n).sub_mem
        (m1_comm ((M1 n).add_mem (m1_rF i k l) (m1_rF j k l)) _)
        (m1_comm ((M1 n).add_mem (m1_lF i j k) (m1_lF i j l)) _)
    · exact (M1 n).add_mem
        (m1_comm ((M1 n).sub_mem ((M1 n).sub_mem (m1_rF i j l) (m1_lF j k l))
          (m1_rF j k l)) _)
        (m1_comm ((M1 n).sub_mem ((M1 n).add_mem (m1_lF i j k) (m1_rF i j k))
          (m1_lF i k l)) _)
  · rcases h with ⟨i,j,k,l,m,_,_,_,_,_,_,_,_,_,h|h⟩ <;> subst x <;>
      exact m1_comm (by simp) _

theorem n_gen {n : ℕ} {x : F n} (hx : x ∈ NGen n) : x ∈ N n := by
  apply Submodule.subset_span
  exact ⟨1, 1, x, hx, by simp⟩

theorem n_rb {n : ℕ} {x : F n} (hx : x ∈ RB n) : x ∈ N n :=
  n_gen (Or.inl (Or.inr hx))

theorem n_act {n : ℕ} {x : F n} (hx : x ∈ N n) (p q : FA n) :
    act (incl n p) (incl n q) x ∈ N n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨a,b,v,hv,rfl⟩
    apply Submodule.subset_span
    exact ⟨p*a,b*q,v,hv,by simp [mul_assoc]⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact (N n).add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact (N n).smul_mem c hx

theorem n_peiffer {n : ℕ} {x y : F n} (hx : x ∈ M1 n) (hy : y ∈ M1 n) :
    incl n (bdry n x) * y - x * incl n (bdry n y) ∈ N n :=
  n_gen (Or.inl (Or.inl ⟨x,hx,y,hy,rfl⟩))

theorem n_j_left {n : ℕ} {x : F n} {a : FA n} (ha : a ∈ J n) (hx : x ∈ M1 n) :
    incl n a * x ∈ N n :=
  n_gen (Or.inr ⟨a,ha,x,hx,Or.inl rfl⟩)

theorem n_j_right {n : ℕ} {x : F n} {a : FA n} (ha : a ∈ J n) (hx : x ∈ M1 n) :
    x * incl n a ∈ N n :=
  n_gen (Or.inr ⟨a,ha,x,hx,Or.inr rfl⟩)

noncomputable def wrap {n : ℕ} (p q : FA n) : P n →ₗ[ℂ] P n :=
  ((act p q).comp (LinearMap.fst ℂ _ _)).prod
    ((act (incl n p) (incl n q)).comp (LinearMap.snd ℂ _ _))

@[simp] theorem wrap_apply {n : ℕ} (p q : FA n) (x : P n) :
    wrap p q x = (p*x.1*q, incl n p*x.2*incl n q) := rfl

theorem wrap_word {n : ℕ} (p q x : W n) :
    act (word p) (word q) (word x) = word (p ++ x ++ q) := by simp [mul_assoc]

noncomputable def delta {n : ℕ} (a b : Gen2 n) (h : lower a b) : FA n :=
  word [a,b] - eval word (tail a b h)

theorem row_wrap {n : ℕ} (t : Atom n) :
    t.row = wrap (word t.pre) (word t.post) (delta t.a t.b t.order, label t.a t.b) := by
  have he : eval word t.rest =
      act (word t.pre) (word t.post) (eval word (tail t.a t.b t.order)) := by
    rw [Atom.rest, eval_comp word (fun w : W n => t.pre ++ w ++ t.post), eval_linear]
    congr 1
    funext w
    simp [mul_assoc]
  apply Prod.ext
  · simp [Atom.row, Atom.head, he, delta, mul_sub, sub_mul, word_cons, mul_assoc]
  · rfl

theorem row_context {n : ℕ} (p q : W n) (t : Atom n) :
    wrap (word p) (word q) t.row =
      (Atom.mk (p ++ t.pre) t.a t.b (t.post ++ q) t.order).row := by
  rw [row_wrap t, row_wrap]
  simp [mul_assoc]

theorem below_row {n : ℕ} {w : W n} {t : Atom n} (h : wordLT t.head w) :
    t.row ∈ below w := Submodule.subset_span (Or.inl ⟨t,h,rfl⟩)

theorem below_defect {n : ℕ} {w : W n} {x : F n} (h : x ∈ N n) :
    ((0,x) : P n) ∈ below w := Submodule.subset_span (Or.inr ⟨rfl,h⟩)

theorem below_wrap {n : ℕ} {w : W n} {x : P n} (h : x ∈ below w) (p q : W n) :
    wrap (word p) (word q) x ∈ below (p ++ w ++ q) := by
  induction h using Submodule.span_induction with
  | mem x h =>
    rcases h with ⟨t,ht,rfl⟩ | ⟨h₁,h₂⟩
    · rw [row_context]
      apply below_row
      simpa only [Atom.head, List.append_assoc] using wordLT_context ht p q
    · have h' := n_act h₂ (word p) (word q)
      simpa [wrap_apply, h₁] using (below_defect (w := p ++ w ++ q) h')
  | zero => rw [map_zero]; exact (below _).zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact (below _).add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact (below _).smul_mem c hx

theorem j_ra {n : ℕ} {a : FA n} (h : a ∈ RA n) : a ∈ J n := by
  apply Submodule.subset_span
  exact ⟨1,1,a,Or.inl h,by simp⟩

theorem delta_status {n : ℕ} (a b : Gen2 n) (h : lower a b) :
    delta a b h = bdry n (label a b) ∨ delta a b h ∈ RA n ∧ label a b = 0 := by
  rcases a with ⟨⟨i,j⟩,hij⟩
  rcases b with ⟨⟨k,l⟩,hkl⟩
  change j < l at h
  by_cases e₁ : k = i
  · subst k
    left
    simp [delta, tail, extra, label, rightMate, word_cons, eval, neg_one_zsmul, bdry_lF hij h,
      bdry_rF hij h, OMA.S_arxiv_2603_22694.comm, a_edge, hij, hkl, h, edge]
    noncomm_ring
  by_cases e₂ : k = j
  · subst k
    left
    simp [delta, tail, extra, label, leftMate, word_cons, eval, neg_one_zsmul,
      bdry_rF hij h, OMA.S_arxiv_2603_22694.comm, a_edge, hij, hkl, h, lt_trans hij h, edge, e₁]
    noncomm_ring
  right
  refine ⟨⟨i,j,k,l,hij,hkl,Ne.symm e₁,ne_of_lt (lt_trans hij h),
    Ne.symm e₂,ne_of_lt h,?_⟩,?_⟩
  · simp [delta, tail, extra, word_cons, eval, OMA.S_arxiv_2603_22694.comm, a_edge, hij, hkl, edge, e₁, e₂]
  · simp [label,e₁,e₂]

noncomputable def wrapL {n : ℕ} (q : FA n) (x : P n) : FA n →ₗ[ℂ] P n :=
  (LinearMap.mulRight ℂ (x.1*q)).prod
    ((LinearMap.mulRight ℂ (x.2*incl n q)).comp (incl n).toLinearMap)

noncomputable def wrapR {n : ℕ} (p : FA n) (x : P n) : FA n →ₗ[ℂ] P n :=
  (LinearMap.mulLeft ℂ (p*x.1)).prod
    ((LinearMap.mulLeft ℂ (incl n p*x.2)).comp (incl n).toLinearMap)

@[simp] theorem wrapL_apply {n : ℕ} (p q : FA n) (x : P n) :
    wrapL q x p = wrap p q x := by
  change (p * (x.1*q),incl n p * (x.2 * incl n q)) = _
  simp [mul_assoc]

@[simp] theorem wrapR_apply {n : ℕ} (p q : FA n) (x : P n) :
    wrapR p x q = wrap p q x := rfl

theorem n_exchange {n : ℕ} {x y : F n} {a b : FA n}
    (hx : x ∈ M1 n) (hy : y ∈ M1 n)
    (ha : a = bdry n x ∨ a ∈ RA n ∧ x = 0)
    (hb : b = bdry n y ∨ b ∈ RA n ∧ y = 0) (m : FA n) :
    x * incl n m * incl n b - incl n a * incl n m * y ∈ N n := by
  rcases ha with rfl | ⟨ha,rfl⟩ <;> rcases hb with rfl | ⟨hb,rfl⟩
  · have h := (N n).neg_mem (n_peiffer (m1_mul_right hx m) hy)
    simpa [bdry_incl, mul_assoc, neg_sub] using h
  · simpa using n_j_right (j_ra hb) (m1_mul_right hx m)
  · simpa [mul_assoc] using (N n).neg_mem (n_j_left (j_ra ha) (m1_mul_left hy m))
  · simp

-- Disjoint reductions commute modulo the Peiffer and ideal-action generators.
theorem diamond_disjoint {n : ℕ} (p m q : W n) (a b c d : Gen2 n)
    (hab : lower a b) (hcd : lower c d) :
    let s : Atom n := ⟨p,a,b,m ++ [c,d] ++ q,hab⟩
    let t : Atom n := ⟨p ++ [a,b] ++ m,c,d,q,hcd⟩
    s.row - t.row ∈ below s.head := by
  dsimp only
  let s : Atom n := ⟨p,a,b,m ++ [c,d] ++ q,hab⟩
  let t : Atom n := ⟨p ++ [a,b] ++ m,c,d,q,hcd⟩
  change s.row - t.row ∈ below s.head
  let S (v : W n) : Atom n := ⟨p,a,b,m ++ v ++ q,hab⟩
  let T (u : W n) : Atom n := ⟨p ++ u ++ m,c,d,q,hcd⟩
  let A : P n := (delta a b hab,label a b)
  let B : P n := (delta c d hcd,label c d)
  let ta := eval word (tail a b hab)
  let tb := eval word (tail c d hcd)
  have hS : eval (fun v => (S v).row) (tail c d hcd) ∈ below s.head := by
    apply eval_mem
    intro v hv
    apply below_row
    simpa only [s, S, Atom.head, List.append_assoc] using
      wordLT_context (tail_grade hcd v hv).2 (p ++ [a,b] ++ m) q
  have hT : eval (fun u => (T u).row) (tail a b hab) ∈ below s.head := by
    apply eval_mem
    intro u hu
    apply below_row
    simpa only [s, T, Atom.head, List.append_assoc] using
      wordLT_context (tail_grade hab u hu).2 p (m ++ [c,d] ++ q)
  have eS : eval (fun v => (S v).row) (tail c d hcd) =
      wrap (word p) (word m * tb * word q) A := by
    change _ = wrapR (word p) A (act (word m) (word q) tb)
    rw [← LinearMap.comp_apply, show tb = eval word (tail c d hcd) from rfl, eval_linear]
    congr 1
    funext v
    rw [row_wrap]
    simp [S, A, Function.comp_def, mul_assoc]
  have eT : eval (fun u => (T u).row) (tail a b hab) =
      wrap (word p * ta * word m) (word q) B := by
    rw [← wrapL_apply]
    change _ = wrapL (word q) B (act (word p) (word m) ta)
    rw [← LinearMap.comp_apply, show ta = eval word (tail a b hab) from rfl, eval_linear]
    congr 1
    funext u
    rw [row_wrap]
    simp [T, B, Function.comp_def, word_app, mul_assoc]
  let err := label a b * incl n (word m) * incl n B.1 -
    incl n A.1 * incl n (word m) * label c d
  have he : s.row - t.row =
      (eval (fun v => (S v).row) (tail c d hcd) -
        eval (fun u => (T u).row) (tail a b hab)) +
        (0, act (incl n (word p)) (incl n (word q)) err) := by
    rw [eS,eT]
    apply Prod.ext
    · simp [s,t,A,B,row_wrap,delta,ta,tb,word_cons,mul_assoc]
      noncomm_ring
    · simp [s,t,A,B,row_wrap,err,delta,ta,tb,word_cons,mul_assoc]
      noncomm_ring
  rw [he]
  refine (below _).add_mem ((below _).sub_mem hS hT) (below_defect ?_)
  exact n_act (n_exchange (m1_label a b) (m1_label c d)
    (delta_status a b hab) (delta_status c d hcd) (word m)) _ _

abbrev Cubic (n : ℕ) : Prop :=
  ∀ (a b c : Gen2 n) (hab : lower a b) (hbc : lower b c),
    (Atom.mk [] a b [c] hab).row - (Atom.mk [a] b c [] hbc).row ∈ below [a,b,c]

theorem diamond_prefix {n : ℕ} (hc : Cubic n) (p : W n)
    (a b : Gen2 n) (q : W n) (hab : lower a b)
    (m : W n) (c d : Gen2 n) (v : W n) (hcd : lower c d)
    (he : a :: b :: q = m ++ c :: d :: v) :
    (Atom.mk p a b q hab).row - (Atom.mk (p ++ m) c d v hcd).row ∈
      below (Atom.mk p a b q hab).head := by
  rcases m with _ | ⟨i,m⟩
  · simp only [List.nil_append, List.cons.injEq] at he
    rcases he with ⟨rfl,rfl,rfl⟩
    simp
  rcases m with _ | ⟨j,m⟩
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
    rcases he with ⟨rfl,rfl,rfl⟩
    have H := below_wrap (hc a b d hab hcd) p v
    rw [map_sub, row_context, row_context] at H
    simpa only [List.append_nil, List.nil_append, List.cons_append, Atom.head,
      List.append_assoc] using H
  · simp only [List.cons_append, List.cons.injEq] at he
    rcases he with ⟨rfl,rfl,rfl⟩
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      diamond_disjoint p m v a b c d hab hcd

theorem diamond_of_cubic {n : ℕ} (hc : Cubic n) (s t : Atom n)
    (h : s.head = t.head) : s.row - t.row ∈ below s.head := by
  obtain ⟨p,a,b,q,hab⟩ := s
  obtain ⟨r,c,d,v,hcd⟩ := t
  simp only [Atom.head, List.append_assoc, List.cons_append, List.nil_append] at h
  rcases List.append_eq_append_iff.mp h with ⟨m,rfl,he⟩ | ⟨m,rfl,he⟩
  · exact diamond_prefix hc p a b q hab m c d v hcd he
  · have H := (below _).neg_mem (diamond_prefix hc r c d v hcd m a b q hab he)
    have hw : (Atom.mk (r ++ m) a b q hab).head = (Atom.mk r c d v hcd).head := by
      simp only [Atom.head, List.append_assoc, List.cons_append, List.nil_append]
      rw [he]
    simpa only [neg_sub, ← hw] using H

theorem delta_disjoint {n : ℕ} (a b : Gen2 n) (h : lower a b)
    (h₁ : b.val.1 ≠ a.val.1) (h₂ : b.val.1 ≠ a.val.2) :
    (delta a b h, label a b) =
      (OMA.S_arxiv_2603_22694.comm (FreeAlgebra.ι ℂ a) (FreeAlgebra.ι ℂ b), 0) := by
  simp [delta, label, tail, extra, h₁, h₂, word_cons, eval, OMA.S_arxiv_2603_22694.comm]

theorem triple_rows {n : ℕ} (i j k : Fin (n+1)) (h : i < j) (h' : j < k) :
    let a := edge i j h
    let b := edge i k (lt_trans h h')
    let c := edge j k h'
    (delta a b h', label a b) =
      (bdry n (lF i j k + rF i j k), lF i j k + rF i j k) ∧
    (delta a c h', label a c) = (bdry n (-rF i j k), -rF i j k) := by
  dsimp only
  constructor
  · apply Prod.ext
    · simp [delta, tail, extra, word_cons, eval, edge, rightMate,
        bdry_lF h h', bdry_rF h h', OMA.S_arxiv_2603_22694.comm,
        aA, h, h', lt_trans h h', neg_one_zsmul]
      noncomm_ring
    · simp [label,edge]
  · apply Prod.ext
    · simp [delta, tail, extra, word_cons, eval, edge, leftMate,
        bdry_rF h h', OMA.S_arxiv_2603_22694.comm,
        aA, h, h', lt_trans h h', h.ne', neg_one_zsmul]
      noncomm_ring
    · simp [label,edge,h.ne']

theorem residual_wrap {n : ℕ} {u : P n}
    (h : ∀ p q : W n, residual n (wrap (word p) (word q) u) = 0) :
    ∀ p q : FA n, residual n (wrap p q u) = 0 := by
  have H (p : W n) (q : FA n) : residual n (wrap (word p) q u) = 0 := by
    let L := (residual n).comp (wrapR (word p) u)
    change q ∈ LinearMap.ker L
    exact span_words (fun w => by simpa [L, LinearMap.mem_ker] using h p w) q
  intro p q
  let L := (residual n).comp (wrapL q u)
  have := span_words (U := LinearMap.ker L) (fun w => by
    simpa [L, LinearMap.mem_ker] using H w q) p
  simpa [L, LinearMap.mem_ker] using this

theorem primitive_residual {n : ℕ} (hz : ∀ t : Atom n, residual n t.row = 0)
    (a b : Gen2 n) (h : lower a b) (p q : FA n) :
    residual n (wrap p q (delta a b h,label a b)) = 0 := by
  apply residual_wrap _ p q
  intro u v
  have hh := hz ⟨u,a,b,v,h⟩
  rwa [row_wrap] at hh

theorem residual_ra {n : ℕ} (hz : ∀ t : Atom n, residual n t.row = 0)
    {r : FA n} (hr : r ∈ RA n) (p q : FA n) :
    residual n (wrap p q (r,0)) = 0 := by
  rcases hr with ⟨i,j,k,l,hij,hkl,hik,hil,hjk,hjl,rfl⟩
  let a := edge i j hij
  let b := edge k l hkl
  rcases lt_or_gt_of_ne hjl with hjl' | hlj'
  · have h := primitive_residual hz a b hjl' p q
    rw [delta_disjoint a b hjl' (Ne.symm hik) (Ne.symm hjk)] at h
    simpa [a,b,a_edge,hij,hkl] using h
  · have h := primitive_residual hz b a hlj' p q
    rw [delta_disjoint b a hlj' hik hil] at h
    have e : (OMA.S_arxiv_2603_22694.comm (aA i j) (aA k l), (0 : F n)) =
        -(OMA.S_arxiv_2603_22694.comm (FreeAlgebra.ι ℂ b) (FreeAlgebra.ι ℂ a), (0 : F n)) := by
      simp [a,b,a_edge,hij,hkl,OMA.S_arxiv_2603_22694.comm,neg_sub]
    rw [e,map_neg,map_neg,h,neg_zero]

noncomputable def boundaryPair (n : ℕ) : F n →ₗ[ℂ] P n :=
  (bdry n).toLinearMap.prod (LinearMap.id : F n →ₗ[ℂ] F n)

@[simp] theorem boundaryPair_apply {n : ℕ} (x : F n) :
    boundaryPair n x = (bdry n x,x) := rfl

theorem boundaryPair_act {n : ℕ} (p q : FA n) (x : F n) :
    boundaryPair n (act (incl n p) (incl n q) x) = wrap p q (boundaryPair n x) := by
  simp [bdry_incl]

theorem residual_m1 {n : ℕ} (hz : ∀ t : Atom n, residual n t.row = 0)
    {x : F n} (hx : x ∈ M1 n) : residual n (boundaryPair n x) = 0 := by
  let L := (residual n).comp (boundaryPair n)
  change x ∈ LinearMap.ker L
  apply (Submodule.span_le.mpr ?_) hx
  rintro _ ⟨p,q,v,rfl⟩
  change residual n (boundaryPair n (act (incl n p) (incl n q)
    (FreeAlgebra.ι ℂ (Sum.inr v)))) = 0
  rw [boundaryPair_act]
  have lr (i j k : Fin (n+1)) (h : i < j) (h' : j < k) :
      residual n (wrap p q (boundaryPair n (lF i j k))) = 0 ∧
      residual n (wrap p q (boundaryPair n (rF i j k))) = 0 := by
    have hh := triple_rows i j k h h'
    dsimp only at hh
    rcases hh with ⟨ha,hb⟩
    have hl := primitive_residual hz (edge i j h) (edge i k (lt_trans h h')) h' p q
    have hr := primitive_residual hz (edge i j h) (edge j k h') h' p q
    rw [ha] at hl
    rw [hb] at hr
    change residual n (wrap p q (boundaryPair n (_ + _))) = 0 at hl
    change residual n (wrap p q (boundaryPair n (-_))) = 0 at hr
    simp only [map_add, map_neg, neg_eq_zero] at hl hr
    exact ⟨by simpa only [hr, add_zero] using hl, hr⟩
  rcases v with v | v <;> rcases v with ⟨⟨i,j,k⟩,h,h'⟩
  · simpa only [lF, dif_pos (And.intro h h')] using (lr i j k h h').1
  · simpa only [rF, dif_pos (And.intro h h')] using (lr i j k h h').2

theorem integrate_j {n : ℕ} (hz : ∀ t : Atom n, residual n t.row = 0)
    {x : FA n} (hx : x ∈ J n) : integrate n x = 0 := by
  change x ∈ LinearMap.ker (integrate n)
  apply (Submodule.span_le.mpr ?_) hx
  rintro _ ⟨p,q,r,hr,rfl⟩
  rcases hr with h | ⟨y,hy,rfl⟩
  · have H := residual_ra hz h p q
    simpa [residual,LinearMap.mem_ker] using H
  · have H := residual_m1 hz (m1_act (m1_rb hy) p q)
    have HN : (N n).mkQ (act (incl n p) (incl n q) y) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (n_act (n_rb hy) p q)
    change Submodule.Quotient.mk ((incl n p) * y * (incl n q)) = 0 at HN
    simpa [residual,bdry_incl,HN,LinearMap.mem_ker] using H

-- The resulting linear correction vanishes on J and recovers the class in F modulo N.
theorem exact_presentation {n : ℕ} (hc : Cubic n) {x : F n}
    (hx : x ∈ M1 n) (hbdry : bdry n x ∈ J n) : x ∈ N n := by
  have hz := all_residual_zero (diamond_of_cubic hc)
  have H := residual_m1 hz hx
  have HJ := integrate_j hz hbdry
  apply (Submodule.Quotient.mk_eq_zero _).1
  simpa [residual,HJ] using H


noncomputable def quad {n : ℕ} (i j k l : Fin (n+1)) (r : Fin 6) : F n :=
  match r.val with
  | 0 => OMA.S_arxiv_2603_22694.comm (aF i l + aF j l + aF k l) (rF i j k) - OMA.S_arxiv_2603_22694.comm (aF i j + aF i k) (lF j k l)
          + OMA.S_arxiv_2603_22694.comm (aF j k) (lF i j l + lF i k l)
  | 1 => OMA.S_arxiv_2603_22694.comm (aF i j + aF i k + aF i l) (rF j k l) + OMA.S_arxiv_2603_22694.comm (aF k l) (rF i j k + rF i j l)
          - OMA.S_arxiv_2603_22694.comm (aF j k + aF j l) (rF i k l)
  | 2 => OMA.S_arxiv_2603_22694.comm (aF i l + aF j l + aF k l) (lF i j k) + OMA.S_arxiv_2603_22694.comm (aF i j) (lF i k l + lF j k l)
          - OMA.S_arxiv_2603_22694.comm (aF i k + aF j k) (lF i j l)
  | 3 => OMA.S_arxiv_2603_22694.comm (aF i j + aF i k + aF i l) (lF j k l) + OMA.S_arxiv_2603_22694.comm (aF j k) (rF i j l + rF i k l)
          - OMA.S_arxiv_2603_22694.comm (aF j l + aF k l) (rF i j k)
  | 4 => OMA.S_arxiv_2603_22694.comm (aF i j) (rF i k l + rF j k l) - OMA.S_arxiv_2603_22694.comm (aF k l) (lF i j k + lF i j l)
  | _ => OMA.S_arxiv_2603_22694.comm (aF i k) (rF i j l - lF j k l - rF j k l)
          + OMA.S_arxiv_2603_22694.comm (aF j l) (lF i j k + rF i j k - lF i k l)

theorem quad_N {n : ℕ} (i j k l : Fin (n+1))
    (h : i < j) (h' : j < k) (h'' : k < l) (r : Fin 6) : quad i j k l r ∈ N n := by
  apply n_rb
  left
  refine ⟨i,j,k,l,h,h',h'',?_⟩
  fin_cases r
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

noncomputable def separated {n : ℕ} (i j k l m : Fin (n+1)) (r : Bool) : F n :=
  OMA.S_arxiv_2603_22694.comm (aF i j) (if r then rF k l m else lF k l m)

theorem separated_N {n : ℕ} (i j k l m : Fin (n+1))
    (h : i < j) (h' : k < l) (h'' : l < m)
    (hik : i ≠ k) (hil : i ≠ l) (him : i ≠ m)
    (hjk : j ≠ k) (hjl : j ≠ l) (hjm : j ≠ m) (r : Bool) :
    separated i j k l m r ∈ N n := by
  apply n_rb
  right
  refine ⟨i,j,k,l,m,h,h',h'',hik,hil,him,hjk,hjl,hjm,?_⟩
  cases r
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem cubic_cert {n : ℕ} {a b c : Gen2 n} {hab : lower a b} {hbc : lower b c}
    (rows : List (ℤ × Atom n)) (rels : List (ℤ × F n))
    (hrows : ∀ t ∈ rows, wordLT t.2.head [a,b,c])
    (hrels : ∀ t ∈ rels, t.2 ∈ N n)
    (he : (Atom.mk [] a b [c] hab).row - (Atom.mk [a] b c [] hbc).row =
      eval Atom.row rows + (0,eval id rels)) :
    (Atom.mk [] a b [c] hab).row - (Atom.mk [a] b c [] hbc).row ∈ below [a,b,c] := by
  rw [he]
  apply (below _).add_mem
  · exact eval_mem _ fun t ht => below_row (hrows t ht)
  · exact below_defect (eval_mem _ hrels)

theorem lt3_first {n : ℕ} {a b c x y z : Gen2 n} (h : lower x a) :
    wordLT [a,b,c] [x,y,z] :=
  List.Shortlex.of_lex rfl (List.Lex.rel (rank_lt h))

theorem lt3_second {n : ℕ} {a b c y z : Gen2 n} (h : lower y b) :
    wordLT [a,b,c] [a,y,z] :=
  List.Shortlex.of_lex rfl (List.Lex.cons (List.Lex.rel (rank_lt h)))

theorem lt3_third {n : ℕ} {a b c z : Gen2 n} (h : lower z c) :
    wordLT [a,b,c] [a,b,z] :=
  List.Shortlex.of_lex rfl (List.Lex.cons (List.Lex.cons (List.Lex.rel (rank_lt h))))

-- Each cubic certificate is a combination of rows at smaller words and relations in N.
-- The endpoint orders of three edges give the cases below.
set_option maxHeartbeats 1500000 in
theorem overlap0 {n : ℕ} (v0 v1 v2 v3 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h12 : v1 < v2) (h13 : v1 < v3) (h23 : v2 < v3) :
    (Atom.mk [] (edge v0 v1 h01) (edge v0 v2 h02) [(edge v0 v3 h03)] h12).row - (Atom.mk [(edge v0 v1 h01)] (edge v0 v2 h02) (edge v0 v3 h03) [] h23).row ∈
      below [(edge v0 v1 h01), (edge v0 v2 h02), (edge v0 v3 h03)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v0 v1 h01) (edge v0 v3 h03) [(edge v0 v2 h02)] h13)),
     (1, (Atom.mk [] (edge v0 v1 h01) (edge v0 v3 h03) [(edge v2 v3 h23)] h13)),
     (-1, (Atom.mk [] (edge v0 v1 h01) (edge v2 v3 h23) [(edge v0 v3 h03)] h13)),
     (-1, (Atom.mk [(edge v0 v2 h02)] (edge v0 v1 h01) (edge v0 v3 h03) [] h13)),
     (-1, (Atom.mk [(edge v0 v2 h02)] (edge v1 v2 h12) (edge v0 v3 h03) [] h23)),
     (1, (Atom.mk [(edge v1 v2 h12)] (edge v0 v2 h02) (edge v0 v3 h03) [] h23)),
     (-1, (Atom.mk [] (edge v0 v2 h02) (edge v0 v3 h03) [(edge v0 v1 h01)] h23)),
     (-1, (Atom.mk [] (edge v0 v2 h02) (edge v0 v3 h03) [(edge v1 v2 h12)] h23)),
     (1, (Atom.mk [] (edge v1 v2 h12) (edge v0 v3 h03) [(edge v0 v2 h02)] h23)),
     (-1, (Atom.mk [] (edge v0 v2 h02) (edge v0 v3 h03) [(edge v1 v3 h13)] h23)),
     (1, (Atom.mk [] (edge v0 v2 h02) (edge v1 v3 h13) [(edge v0 v3 h03)] h23)),
     (1, (Atom.mk [] (edge v1 v2 h12) (edge v0 v3 h03) [(edge v2 v3 h23)] h23)),
     (-1, (Atom.mk [] (edge v1 v2 h12) (edge v2 v3 h23) [(edge v0 v3 h03)] h23)),
     (1, (Atom.mk [(edge v0 v3 h03)] (edge v0 v1 h01) (edge v0 v2 h02) [] h12)),
     (1, (Atom.mk [(edge v0 v3 h03)] (edge v0 v1 h01) (edge v2 v3 h23) [] h13)),
     (-1, (Atom.mk [(edge v2 v3 h23)] (edge v0 v1 h01) (edge v0 v3 h03) [] h13)),
     (-1, (Atom.mk [(edge v0 v3 h03)] (edge v0 v2 h02) (edge v1 v3 h13) [] h23)),
     (1, (Atom.mk [(edge v1 v3 h13)] (edge v0 v2 h02) (edge v0 v3 h03) [] h23)),
     (1, (Atom.mk [(edge v0 v3 h03)] (edge v1 v2 h12) (edge v2 v3 h23) [] h23)),
     (-1, (Atom.mk [(edge v2 v3 h23)] (edge v1 v2 h12) (edge v0 v3 h03) [] h23))]
    [(-1, quad v0 v1 v2 v3 2), (-1, quad v0 v1 v2 v3 4), (-1, quad v0 v1 v2 v3 0), (1, quad v0 v1 v2 v3 1), (1, quad v0 v1 v2 v3 5)]
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h23,
      lt3_second h23,
      lt3_second h23,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      by simp⟩
  · simp only [List.forall_mem_cons]
    exact ⟨quad_N v0 v1 v2 v3 h01 h12 h23 2,
      quad_N v0 v1 v2 v3 h01 h12 h23 4,
      quad_N v0 v1 v2 v3 h01 h12 h23 0,
      quad_N v0 v1 v2 v3 h01 h12 h23 1,
      quad_N v0 v1 v2 v3 h01 h12 h23 5,
      by simp⟩
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h12, h13, h23,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h12.ne, h12.ne', h13.ne, h13.ne', h23.ne, h23.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap1 {n : ℕ} (v0 v1 v2 v3 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h12 : v1 < v2) (h13 : v1 < v3) (h23 : v2 < v3) :
    (Atom.mk [] (edge v0 v1 h01) (edge v0 v2 h02) [(edge v1 v3 h13)] h12).row - (Atom.mk [(edge v0 v1 h01)] (edge v0 v2 h02) (edge v1 v3 h13) [] h23).row ∈
      below [(edge v0 v1 h01), (edge v0 v2 h02), (edge v1 v3 h13)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v0 v1 h01) (edge v1 v3 h13) [(edge v0 v2 h02)] h13)),
     (-1, (Atom.mk [(edge v0 v2 h02)] (edge v0 v1 h01) (edge v1 v3 h13) [] h13)),
     (-1, (Atom.mk [(edge v0 v2 h02)] (edge v1 v2 h12) (edge v1 v3 h13) [] h23)),
     (1, (Atom.mk [(edge v1 v2 h12)] (edge v0 v2 h02) (edge v1 v3 h13) [] h23)),
     (-1, (Atom.mk [] (edge v0 v2 h02) (edge v1 v3 h13) [(edge v0 v1 h01)] h23)),
     (-1, (Atom.mk [] (edge v0 v2 h02) (edge v1 v3 h13) [(edge v1 v2 h12)] h23)),
     (1, (Atom.mk [] (edge v1 v2 h12) (edge v1 v3 h13) [(edge v0 v2 h02)] h23)),
     (-1, (Atom.mk [] (edge v0 v2 h02) (edge v1 v3 h13) [(edge v0 v3 h03)] h23)),
     (1, (Atom.mk [] (edge v0 v2 h02) (edge v0 v3 h03) [(edge v1 v3 h13)] h23)),
     (-1, (Atom.mk [] (edge v0 v2 h02) (edge v1 v3 h13) [(edge v2 v3 h23)] h23)),
     (1, (Atom.mk [] (edge v0 v2 h02) (edge v2 v3 h23) [(edge v1 v3 h13)] h23)),
     (1, (Atom.mk [(edge v1 v3 h13)] (edge v0 v1 h01) (edge v0 v2 h02) [] h12)),
     (-1, (Atom.mk [(edge v1 v3 h13)] (edge v0 v2 h02) (edge v0 v3 h03) [] h23)),
     (1, (Atom.mk [(edge v0 v3 h03)] (edge v0 v2 h02) (edge v1 v3 h13) [] h23)),
     (-1, (Atom.mk [(edge v1 v3 h13)] (edge v0 v2 h02) (edge v2 v3 h23) [] h23)),
     (1, (Atom.mk [(edge v2 v3 h23)] (edge v0 v2 h02) (edge v1 v3 h13) [] h23))]
    [(-1, quad v0 v1 v2 v3 5)]
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h23,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      by simp⟩
  · simp only [List.forall_mem_cons]
    exact ⟨quad_N v0 v1 v2 v3 h01 h12 h23 5,
      by simp⟩
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h12, h13, h23,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h12.ne, h12.ne', h13.ne, h13.ne', h23.ne, h23.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap2 {n : ℕ} (v0 v1 v2 v3 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h12 : v1 < v2) (h13 : v1 < v3) (h23 : v2 < v3) :
    (Atom.mk [] (edge v0 v1 h01) (edge v0 v2 h02) [(edge v2 v3 h23)] h12).row - (Atom.mk [(edge v0 v1 h01)] (edge v0 v2 h02) (edge v2 v3 h23) [] h23).row ∈
      below [(edge v0 v1 h01), (edge v0 v2 h02), (edge v2 v3 h23)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v0 v1 h01) (edge v2 v3 h23) [(edge v0 v2 h02)] h13)),
     (1, (Atom.mk [] (edge v0 v1 h01) (edge v2 v3 h23) [(edge v0 v3 h03)] h13)),
     (-1, (Atom.mk [] (edge v0 v1 h01) (edge v0 v3 h03) [(edge v2 v3 h23)] h13)),
     (-1, (Atom.mk [(edge v0 v2 h02)] (edge v0 v1 h01) (edge v2 v3 h23) [] h13)),
     (-1, (Atom.mk [(edge v0 v2 h02)] (edge v1 v2 h12) (edge v2 v3 h23) [] h23)),
     (1, (Atom.mk [(edge v1 v2 h12)] (edge v0 v2 h02) (edge v2 v3 h23) [] h23)),
     (-1, (Atom.mk [] (edge v0 v2 h02) (edge v2 v3 h23) [(edge v0 v1 h01)] h23)),
     (-1, (Atom.mk [] (edge v0 v2 h02) (edge v2 v3 h23) [(edge v1 v2 h12)] h23)),
     (1, (Atom.mk [] (edge v1 v2 h12) (edge v2 v3 h23) [(edge v0 v2 h02)] h23)),
     (-1, (Atom.mk [] (edge v0 v2 h02) (edge v2 v3 h23) [(edge v1 v3 h13)] h23)),
     (1, (Atom.mk [] (edge v0 v2 h02) (edge v1 v3 h13) [(edge v2 v3 h23)] h23)),
     (1, (Atom.mk [] (edge v1 v2 h12) (edge v2 v3 h23) [(edge v0 v3 h03)] h23)),
     (-1, (Atom.mk [] (edge v1 v2 h12) (edge v0 v3 h03) [(edge v2 v3 h23)] h23)),
     (1, (Atom.mk [(edge v2 v3 h23)] (edge v0 v1 h01) (edge v0 v2 h02) [] h12)),
     (1, (Atom.mk [(edge v2 v3 h23)] (edge v0 v1 h01) (edge v0 v3 h03) [] h13)),
     (-1, (Atom.mk [(edge v0 v3 h03)] (edge v0 v1 h01) (edge v2 v3 h23) [] h13)),
     (-1, (Atom.mk [(edge v2 v3 h23)] (edge v0 v2 h02) (edge v1 v3 h13) [] h23)),
     (1, (Atom.mk [(edge v1 v3 h13)] (edge v0 v2 h02) (edge v2 v3 h23) [] h23)),
     (1, (Atom.mk [(edge v2 v3 h23)] (edge v1 v2 h12) (edge v0 v3 h03) [] h23)),
     (-1, (Atom.mk [(edge v0 v3 h03)] (edge v1 v2 h12) (edge v2 v3 h23) [] h23))]
    [(1, quad v0 v1 v2 v3 4), (-1, quad v0 v1 v2 v3 1)]
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h23,
      lt3_second h23,
      lt3_second h23,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      by simp⟩
  · simp only [List.forall_mem_cons]
    exact ⟨quad_N v0 v1 v2 v3 h01 h12 h23 4,
      quad_N v0 v1 v2 v3 h01 h12 h23 1,
      by simp⟩
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h12, h13, h23,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h12.ne, h12.ne', h13.ne, h13.ne', h23.ne, h23.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap3 {n : ℕ} (v0 v1 v2 v3 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h12 : v1 < v2) (h13 : v1 < v3) (h23 : v2 < v3) :
    (Atom.mk [] (edge v0 v1 h01) (edge v1 v2 h12) [(edge v0 v3 h03)] h12).row - (Atom.mk [(edge v0 v1 h01)] (edge v1 v2 h12) (edge v0 v3 h03) [] h23).row ∈
      below [(edge v0 v1 h01), (edge v1 v2 h12), (edge v0 v3 h03)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v0 v1 h01) (edge v0 v3 h03) [(edge v1 v2 h12)] h13)),
     (-1, (Atom.mk [(edge v1 v2 h12)] (edge v0 v1 h01) (edge v0 v3 h03) [] h13)),
     (-1, (Atom.mk [(edge v1 v2 h12)] (edge v0 v2 h02) (edge v0 v3 h03) [] h23)),
     (1, (Atom.mk [(edge v0 v2 h02)] (edge v1 v2 h12) (edge v0 v3 h03) [] h23)),
     (-1, (Atom.mk [] (edge v1 v2 h12) (edge v0 v3 h03) [(edge v0 v1 h01)] h23)),
     (-1, (Atom.mk [] (edge v1 v2 h12) (edge v0 v3 h03) [(edge v0 v2 h02)] h23)),
     (1, (Atom.mk [] (edge v0 v2 h02) (edge v0 v3 h03) [(edge v1 v2 h12)] h23)),
     (-1, (Atom.mk [] (edge v1 v2 h12) (edge v0 v3 h03) [(edge v1 v3 h13)] h23)),
     (1, (Atom.mk [] (edge v1 v2 h12) (edge v1 v3 h13) [(edge v0 v3 h03)] h23)),
     (-1, (Atom.mk [] (edge v1 v2 h12) (edge v0 v3 h03) [(edge v2 v3 h23)] h23)),
     (1, (Atom.mk [] (edge v1 v2 h12) (edge v2 v3 h23) [(edge v0 v3 h03)] h23)),
     (1, (Atom.mk [(edge v0 v3 h03)] (edge v0 v1 h01) (edge v1 v2 h12) [] h12)),
     (-1, (Atom.mk [(edge v0 v3 h03)] (edge v1 v2 h12) (edge v1 v3 h13) [] h23)),
     (1, (Atom.mk [(edge v1 v3 h13)] (edge v1 v2 h12) (edge v0 v3 h03) [] h23)),
     (-1, (Atom.mk [(edge v0 v3 h03)] (edge v1 v2 h12) (edge v2 v3 h23) [] h23)),
     (1, (Atom.mk [(edge v2 v3 h23)] (edge v1 v2 h12) (edge v0 v3 h03) [] h23))]
    [(1, quad v0 v1 v2 v3 3), (1, quad v0 v1 v2 v3 0)]
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h23,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      by simp⟩
  · simp only [List.forall_mem_cons]
    exact ⟨quad_N v0 v1 v2 v3 h01 h12 h23 3,
      quad_N v0 v1 v2 v3 h01 h12 h23 0,
      by simp⟩
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h12, h13, h23,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h12.ne, h12.ne', h13.ne, h13.ne', h23.ne, h23.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap4 {n : ℕ} (v0 v1 v2 v3 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h12 : v1 < v2) (h13 : v1 < v3) (h23 : v2 < v3) :
    (Atom.mk [] (edge v0 v1 h01) (edge v1 v2 h12) [(edge v1 v3 h13)] h12).row - (Atom.mk [(edge v0 v1 h01)] (edge v1 v2 h12) (edge v1 v3 h13) [] h23).row ∈
      below [(edge v0 v1 h01), (edge v1 v2 h12), (edge v1 v3 h13)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v0 v1 h01) (edge v1 v3 h13) [(edge v1 v2 h12)] h13)),
     (1, (Atom.mk [] (edge v0 v1 h01) (edge v1 v3 h13) [(edge v2 v3 h23)] h13)),
     (-1, (Atom.mk [] (edge v0 v1 h01) (edge v2 v3 h23) [(edge v1 v3 h13)] h13)),
     (-1, (Atom.mk [(edge v1 v2 h12)] (edge v0 v1 h01) (edge v1 v3 h13) [] h13)),
     (-1, (Atom.mk [(edge v1 v2 h12)] (edge v0 v2 h02) (edge v1 v3 h13) [] h23)),
     (1, (Atom.mk [(edge v0 v2 h02)] (edge v1 v2 h12) (edge v1 v3 h13) [] h23)),
     (-1, (Atom.mk [] (edge v1 v2 h12) (edge v1 v3 h13) [(edge v0 v1 h01)] h23)),
     (-1, (Atom.mk [] (edge v1 v2 h12) (edge v1 v3 h13) [(edge v0 v2 h02)] h23)),
     (1, (Atom.mk [] (edge v0 v2 h02) (edge v1 v3 h13) [(edge v1 v2 h12)] h23)),
     (-1, (Atom.mk [] (edge v1 v2 h12) (edge v1 v3 h13) [(edge v0 v3 h03)] h23)),
     (1, (Atom.mk [] (edge v1 v2 h12) (edge v0 v3 h03) [(edge v1 v3 h13)] h23)),
     (1, (Atom.mk [] (edge v0 v2 h02) (edge v1 v3 h13) [(edge v2 v3 h23)] h23)),
     (-1, (Atom.mk [] (edge v0 v2 h02) (edge v2 v3 h23) [(edge v1 v3 h13)] h23)),
     (1, (Atom.mk [(edge v1 v3 h13)] (edge v0 v1 h01) (edge v1 v2 h12) [] h12)),
     (1, (Atom.mk [(edge v1 v3 h13)] (edge v0 v1 h01) (edge v2 v3 h23) [] h13)),
     (-1, (Atom.mk [(edge v2 v3 h23)] (edge v0 v1 h01) (edge v1 v3 h13) [] h13)),
     (-1, (Atom.mk [(edge v1 v3 h13)] (edge v1 v2 h12) (edge v0 v3 h03) [] h23)),
     (1, (Atom.mk [(edge v0 v3 h03)] (edge v1 v2 h12) (edge v1 v3 h13) [] h23)),
     (1, (Atom.mk [(edge v1 v3 h13)] (edge v0 v2 h02) (edge v2 v3 h23) [] h23)),
     (-1, (Atom.mk [(edge v2 v3 h23)] (edge v0 v2 h02) (edge v1 v3 h13) [] h23))]
    [(-1, quad v0 v1 v2 v3 1), (-1, quad v0 v1 v2 v3 3)]
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h23,
      lt3_second h23,
      lt3_second h23,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      by simp⟩
  · simp only [List.forall_mem_cons]
    exact ⟨quad_N v0 v1 v2 v3 h01 h12 h23 1,
      quad_N v0 v1 v2 v3 h01 h12 h23 3,
      by simp⟩
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h12, h13, h23,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h12.ne, h12.ne', h13.ne, h13.ne', h23.ne, h23.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap5 {n : ℕ} (v0 v1 v2 v3 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h12 : v1 < v2) (h13 : v1 < v3) (h23 : v2 < v3) :
    (Atom.mk [] (edge v0 v1 h01) (edge v1 v2 h12) [(edge v2 v3 h23)] h12).row - (Atom.mk [(edge v0 v1 h01)] (edge v1 v2 h12) (edge v2 v3 h23) [] h23).row ∈
      below [(edge v0 v1 h01), (edge v1 v2 h12), (edge v2 v3 h23)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v0 v1 h01) (edge v2 v3 h23) [(edge v1 v2 h12)] h13)),
     (1, (Atom.mk [] (edge v0 v1 h01) (edge v2 v3 h23) [(edge v1 v3 h13)] h13)),
     (-1, (Atom.mk [] (edge v0 v1 h01) (edge v1 v3 h13) [(edge v2 v3 h23)] h13)),
     (-1, (Atom.mk [(edge v1 v2 h12)] (edge v0 v1 h01) (edge v2 v3 h23) [] h13)),
     (-1, (Atom.mk [(edge v1 v2 h12)] (edge v0 v2 h02) (edge v2 v3 h23) [] h23)),
     (1, (Atom.mk [(edge v0 v2 h02)] (edge v1 v2 h12) (edge v2 v3 h23) [] h23)),
     (-1, (Atom.mk [] (edge v1 v2 h12) (edge v2 v3 h23) [(edge v0 v1 h01)] h23)),
     (-1, (Atom.mk [] (edge v1 v2 h12) (edge v2 v3 h23) [(edge v0 v2 h02)] h23)),
     (1, (Atom.mk [] (edge v0 v2 h02) (edge v2 v3 h23) [(edge v1 v2 h12)] h23)),
     (-1, (Atom.mk [] (edge v1 v2 h12) (edge v2 v3 h23) [(edge v0 v3 h03)] h23)),
     (1, (Atom.mk [] (edge v1 v2 h12) (edge v0 v3 h03) [(edge v2 v3 h23)] h23)),
     (1, (Atom.mk [] (edge v0 v2 h02) (edge v2 v3 h23) [(edge v1 v3 h13)] h23)),
     (-1, (Atom.mk [] (edge v0 v2 h02) (edge v1 v3 h13) [(edge v2 v3 h23)] h23)),
     (1, (Atom.mk [(edge v2 v3 h23)] (edge v0 v1 h01) (edge v1 v2 h12) [] h12)),
     (1, (Atom.mk [(edge v2 v3 h23)] (edge v0 v1 h01) (edge v1 v3 h13) [] h13)),
     (-1, (Atom.mk [(edge v1 v3 h13)] (edge v0 v1 h01) (edge v2 v3 h23) [] h13)),
     (-1, (Atom.mk [(edge v2 v3 h23)] (edge v1 v2 h12) (edge v0 v3 h03) [] h23)),
     (1, (Atom.mk [(edge v0 v3 h03)] (edge v1 v2 h12) (edge v2 v3 h23) [] h23)),
     (1, (Atom.mk [(edge v2 v3 h23)] (edge v0 v2 h02) (edge v1 v3 h13) [] h23)),
     (-1, (Atom.mk [(edge v1 v3 h13)] (edge v0 v2 h02) (edge v2 v3 h23) [] h23))]
    [(1, quad v0 v1 v2 v3 1)]
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h23,
      lt3_second h23,
      lt3_second h23,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      by simp⟩
  · simp only [List.forall_mem_cons]
    exact ⟨quad_N v0 v1 v2 v3 h01 h12 h23 1,
      by simp⟩
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h12, h13, h23,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h12.ne, h12.ne', h13.ne, h13.ne', h23.ne, h23.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap6 {n : ℕ} (v0 v1 v2 v3 v4 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h23 : v2 < v3) (h24 : v2 < v4) (h34 : v3 < v4) :
    (Atom.mk [] (edge v0 v1 h01) (edge v0 v2 h02) [(edge v3 v4 h34)] h12).row - (Atom.mk [(edge v0 v1 h01)] (edge v0 v2 h02) (edge v3 v4 h34) [] h24).row ∈
      below [(edge v0 v1 h01), (edge v0 v2 h02), (edge v3 v4 h34)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v0 v1 h01) (edge v3 v4 h34) [(edge v0 v2 h02)] h14)),
     (-1, (Atom.mk [(edge v0 v2 h02)] (edge v0 v1 h01) (edge v3 v4 h34) [] h14)),
     (-1, (Atom.mk [(edge v0 v2 h02)] (edge v1 v2 h12) (edge v3 v4 h34) [] h24)),
     (1, (Atom.mk [(edge v1 v2 h12)] (edge v0 v2 h02) (edge v3 v4 h34) [] h24)),
     (-1, (Atom.mk [] (edge v0 v2 h02) (edge v3 v4 h34) [(edge v0 v1 h01)] h24)),
     (-1, (Atom.mk [] (edge v0 v2 h02) (edge v3 v4 h34) [(edge v1 v2 h12)] h24)),
     (1, (Atom.mk [] (edge v1 v2 h12) (edge v3 v4 h34) [(edge v0 v2 h02)] h24)),
     (1, (Atom.mk [(edge v3 v4 h34)] (edge v0 v1 h01) (edge v0 v2 h02) [] h12))]
    [(-1, separated v3 v4 v0 v1 v2 false), (-1, separated v3 v4 v0 v1 v2 true)]
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h24,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h14,
      by simp⟩
  · simp only [List.forall_mem_cons]
    exact ⟨separated_N v3 v4 v0 v1 v2 h34 h01 h12 (ne_of_gt h03) (ne_of_gt h13) (ne_of_gt h23) (ne_of_gt h04) (ne_of_gt h14) (ne_of_gt h24) false,
      separated_N v3 v4 v0 v1 v2 h34 h01 h12 (ne_of_gt h03) (ne_of_gt h13) (ne_of_gt h23) (ne_of_gt h04) (ne_of_gt h14) (ne_of_gt h24) true,
      by simp⟩
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h23.ne, h23.ne', h24.ne, h24.ne', h34.ne, h34.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap7 {n : ℕ} (v0 v1 v2 v3 v4 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h23 : v2 < v3) (h24 : v2 < v4) (h34 : v3 < v4) :
    (Atom.mk [] (edge v0 v1 h01) (edge v1 v2 h12) [(edge v3 v4 h34)] h12).row - (Atom.mk [(edge v0 v1 h01)] (edge v1 v2 h12) (edge v3 v4 h34) [] h24).row ∈
      below [(edge v0 v1 h01), (edge v1 v2 h12), (edge v3 v4 h34)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v0 v1 h01) (edge v3 v4 h34) [(edge v1 v2 h12)] h14)),
     (-1, (Atom.mk [(edge v1 v2 h12)] (edge v0 v1 h01) (edge v3 v4 h34) [] h14)),
     (-1, (Atom.mk [(edge v1 v2 h12)] (edge v0 v2 h02) (edge v3 v4 h34) [] h24)),
     (1, (Atom.mk [(edge v0 v2 h02)] (edge v1 v2 h12) (edge v3 v4 h34) [] h24)),
     (-1, (Atom.mk [] (edge v1 v2 h12) (edge v3 v4 h34) [(edge v0 v1 h01)] h24)),
     (-1, (Atom.mk [] (edge v1 v2 h12) (edge v3 v4 h34) [(edge v0 v2 h02)] h24)),
     (1, (Atom.mk [] (edge v0 v2 h02) (edge v3 v4 h34) [(edge v1 v2 h12)] h24)),
     (1, (Atom.mk [(edge v3 v4 h34)] (edge v0 v1 h01) (edge v1 v2 h12) [] h12))]
    [(1, separated v3 v4 v0 v1 v2 true)]
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h24,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h12,
      lt3_first h14,
      by simp⟩
  · simp only [List.forall_mem_cons]
    exact ⟨separated_N v3 v4 v0 v1 v2 h34 h01 h12 (ne_of_gt h03) (ne_of_gt h13) (ne_of_gt h23) (ne_of_gt h04) (ne_of_gt h14) (ne_of_gt h24) true,
      by simp⟩
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h23.ne, h23.ne', h24.ne, h24.ne', h34.ne, h34.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap8 {n : ℕ} (v0 v1 v2 v3 v4 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h23 : v2 < v3) (h24 : v2 < v4) (h34 : v3 < v4) :
    (Atom.mk [] (edge v0 v1 h01) (edge v0 v3 h03) [(edge v2 v4 h24)] h13).row - (Atom.mk [(edge v0 v1 h01)] (edge v0 v3 h03) (edge v2 v4 h24) [] h34).row ∈
      below [(edge v0 v1 h01), (edge v0 v3 h03), (edge v2 v4 h24)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v0 v1 h01) (edge v2 v4 h24) [(edge v0 v3 h03)] h14)),
     (-1, (Atom.mk [(edge v0 v3 h03)] (edge v0 v1 h01) (edge v2 v4 h24) [] h14)),
     (-1, (Atom.mk [(edge v0 v3 h03)] (edge v1 v3 h13) (edge v2 v4 h24) [] h34)),
     (1, (Atom.mk [(edge v1 v3 h13)] (edge v0 v3 h03) (edge v2 v4 h24) [] h34)),
     (-1, (Atom.mk [] (edge v0 v3 h03) (edge v2 v4 h24) [(edge v0 v1 h01)] h34)),
     (-1, (Atom.mk [] (edge v0 v3 h03) (edge v2 v4 h24) [(edge v1 v3 h13)] h34)),
     (1, (Atom.mk [] (edge v1 v3 h13) (edge v2 v4 h24) [(edge v0 v3 h03)] h34)),
     (1, (Atom.mk [(edge v2 v4 h24)] (edge v0 v1 h01) (edge v0 v3 h03) [] h13))]
    [(-1, separated v2 v4 v0 v1 v3 false), (-1, separated v2 v4 v0 v1 v3 true)]
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h34,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h14,
      by simp⟩
  · simp only [List.forall_mem_cons]
    exact ⟨separated_N v2 v4 v0 v1 v3 h24 h01 h13 (ne_of_gt h02) (ne_of_gt h12) (ne_of_lt h23) (ne_of_gt h04) (ne_of_gt h14) (ne_of_gt h34) false,
      separated_N v2 v4 v0 v1 v3 h24 h01 h13 (ne_of_gt h02) (ne_of_gt h12) (ne_of_lt h23) (ne_of_gt h04) (ne_of_gt h14) (ne_of_gt h34) true,
      by simp⟩
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h23.ne, h23.ne', h24.ne, h24.ne', h34.ne, h34.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap9 {n : ℕ} (v0 v1 v2 v3 v4 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h23 : v2 < v3) (h24 : v2 < v4) (h34 : v3 < v4) :
    (Atom.mk [] (edge v0 v1 h01) (edge v1 v3 h13) [(edge v2 v4 h24)] h13).row - (Atom.mk [(edge v0 v1 h01)] (edge v1 v3 h13) (edge v2 v4 h24) [] h34).row ∈
      below [(edge v0 v1 h01), (edge v1 v3 h13), (edge v2 v4 h24)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v0 v1 h01) (edge v2 v4 h24) [(edge v1 v3 h13)] h14)),
     (-1, (Atom.mk [(edge v1 v3 h13)] (edge v0 v1 h01) (edge v2 v4 h24) [] h14)),
     (-1, (Atom.mk [(edge v1 v3 h13)] (edge v0 v3 h03) (edge v2 v4 h24) [] h34)),
     (1, (Atom.mk [(edge v0 v3 h03)] (edge v1 v3 h13) (edge v2 v4 h24) [] h34)),
     (-1, (Atom.mk [] (edge v1 v3 h13) (edge v2 v4 h24) [(edge v0 v1 h01)] h34)),
     (-1, (Atom.mk [] (edge v1 v3 h13) (edge v2 v4 h24) [(edge v0 v3 h03)] h34)),
     (1, (Atom.mk [] (edge v0 v3 h03) (edge v2 v4 h24) [(edge v1 v3 h13)] h34)),
     (1, (Atom.mk [(edge v2 v4 h24)] (edge v0 v1 h01) (edge v1 v3 h13) [] h13))]
    [(1, separated v2 v4 v0 v1 v3 true)]
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h34,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h14,
      by simp⟩
  · simp only [List.forall_mem_cons]
    exact ⟨separated_N v2 v4 v0 v1 v3 h24 h01 h13 (ne_of_gt h02) (ne_of_gt h12) (ne_of_lt h23) (ne_of_gt h04) (ne_of_gt h14) (ne_of_gt h34) true,
      by simp⟩
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h23.ne, h23.ne', h24.ne, h24.ne', h34.ne, h34.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap10 {n : ℕ} (v0 v1 v2 v3 v4 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h23 : v2 < v3) (h24 : v2 < v4) (h34 : v3 < v4) :
    (Atom.mk [] (edge v0 v1 h01) (edge v2 v3 h23) [(edge v0 v4 h04)] h13).row - (Atom.mk [(edge v0 v1 h01)] (edge v2 v3 h23) (edge v0 v4 h04) [] h34).row ∈
      below [(edge v0 v1 h01), (edge v2 v3 h23), (edge v0 v4 h04)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v0 v1 h01) (edge v0 v4 h04) [(edge v2 v3 h23)] h14)),
     (-1, (Atom.mk [(edge v2 v3 h23)] (edge v0 v1 h01) (edge v0 v4 h04) [] h14)),
     (-1, (Atom.mk [] (edge v2 v3 h23) (edge v0 v4 h04) [(edge v0 v1 h01)] h34)),
     (-1, (Atom.mk [] (edge v2 v3 h23) (edge v0 v4 h04) [(edge v1 v4 h14)] h34)),
     (1, (Atom.mk [] (edge v2 v3 h23) (edge v1 v4 h14) [(edge v0 v4 h04)] h34)),
     (1, (Atom.mk [(edge v0 v4 h04)] (edge v0 v1 h01) (edge v2 v3 h23) [] h13)),
     (-1, (Atom.mk [(edge v0 v4 h04)] (edge v2 v3 h23) (edge v1 v4 h14) [] h34)),
     (1, (Atom.mk [(edge v1 v4 h14)] (edge v2 v3 h23) (edge v0 v4 h04) [] h34))]
    [(1, separated v2 v3 v0 v1 v4 false), (1, separated v2 v3 v0 v1 v4 true)]
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h34,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h14,
      lt3_first h14,
      lt3_first h14,
      by simp⟩
  · simp only [List.forall_mem_cons]
    exact ⟨separated_N v2 v3 v0 v1 v4 h23 h01 h14 (ne_of_gt h02) (ne_of_gt h12) (ne_of_lt h24) (ne_of_gt h03) (ne_of_gt h13) (ne_of_lt h34) false,
      separated_N v2 v3 v0 v1 v4 h23 h01 h14 (ne_of_gt h02) (ne_of_gt h12) (ne_of_lt h24) (ne_of_gt h03) (ne_of_gt h13) (ne_of_lt h34) true,
      by simp⟩
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h23.ne, h23.ne', h24.ne, h24.ne', h34.ne, h34.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap11 {n : ℕ} (v0 v1 v2 v3 v4 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h23 : v2 < v3) (h24 : v2 < v4) (h34 : v3 < v4) :
    (Atom.mk [] (edge v0 v1 h01) (edge v2 v3 h23) [(edge v1 v4 h14)] h13).row - (Atom.mk [(edge v0 v1 h01)] (edge v2 v3 h23) (edge v1 v4 h14) [] h34).row ∈
      below [(edge v0 v1 h01), (edge v2 v3 h23), (edge v1 v4 h14)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v0 v1 h01) (edge v1 v4 h14) [(edge v2 v3 h23)] h14)),
     (-1, (Atom.mk [(edge v2 v3 h23)] (edge v0 v1 h01) (edge v1 v4 h14) [] h14)),
     (-1, (Atom.mk [] (edge v2 v3 h23) (edge v1 v4 h14) [(edge v0 v1 h01)] h34)),
     (-1, (Atom.mk [] (edge v2 v3 h23) (edge v1 v4 h14) [(edge v0 v4 h04)] h34)),
     (1, (Atom.mk [] (edge v2 v3 h23) (edge v0 v4 h04) [(edge v1 v4 h14)] h34)),
     (1, (Atom.mk [(edge v1 v4 h14)] (edge v0 v1 h01) (edge v2 v3 h23) [] h13)),
     (-1, (Atom.mk [(edge v1 v4 h14)] (edge v2 v3 h23) (edge v0 v4 h04) [] h34)),
     (1, (Atom.mk [(edge v0 v4 h04)] (edge v2 v3 h23) (edge v1 v4 h14) [] h34))]
    [(-1, separated v2 v3 v0 v1 v4 true)]
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h34,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h13,
      lt3_first h14,
      lt3_first h14,
      lt3_first h14,
      by simp⟩
  · simp only [List.forall_mem_cons]
    exact ⟨separated_N v2 v3 v0 v1 v4 h23 h01 h14 (ne_of_gt h02) (ne_of_gt h12) (ne_of_lt h24) (ne_of_gt h03) (ne_of_gt h13) (ne_of_lt h34) true,
      by simp⟩
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h23.ne, h23.ne', h24.ne, h24.ne', h34.ne, h34.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap12 {n : ℕ} (v0 v1 v2 v3 v4 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h23 : v2 < v3) (h24 : v2 < v4) (h34 : v3 < v4) :
    (Atom.mk [] (edge v0 v1 h01) (edge v2 v3 h23) [(edge v2 v4 h24)] h13).row - (Atom.mk [(edge v0 v1 h01)] (edge v2 v3 h23) (edge v2 v4 h24) [] h34).row ∈
      below [(edge v0 v1 h01), (edge v2 v3 h23), (edge v2 v4 h24)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v0 v1 h01) (edge v2 v4 h24) [(edge v2 v3 h23)] h14)),
     (1, (Atom.mk [] (edge v0 v1 h01) (edge v2 v4 h24) [(edge v3 v4 h34)] h14)),
     (-1, (Atom.mk [] (edge v0 v1 h01) (edge v3 v4 h34) [(edge v2 v4 h24)] h14)),
     (-1, (Atom.mk [(edge v2 v3 h23)] (edge v0 v1 h01) (edge v2 v4 h24) [] h14)),
     (-1, (Atom.mk [] (edge v2 v3 h23) (edge v2 v4 h24) [(edge v0 v1 h01)] h34)),
     (1, (Atom.mk [(edge v2 v4 h24)] (edge v0 v1 h01) (edge v2 v3 h23) [] h13)),
     (1, (Atom.mk [(edge v2 v4 h24)] (edge v0 v1 h01) (edge v3 v4 h34) [] h14)),
     (-1, (Atom.mk [(edge v3 v4 h34)] (edge v0 v1 h01) (edge v2 v4 h24) [] h14))]
    [(-1, separated v0 v1 v2 v3 v4 false), (-1, separated v0 v1 v2 v3 v4 true)]
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h34,
      lt3_second h34,
      lt3_second h34,
      lt3_first h13,
      lt3_first h13,
      lt3_first h14,
      lt3_first h14,
      lt3_first h14,
      by simp⟩
  · simp only [List.forall_mem_cons]
    exact ⟨separated_N v0 v1 v2 v3 v4 h01 h23 h34 (ne_of_lt h02) (ne_of_lt h03) (ne_of_lt h04) (ne_of_lt h12) (ne_of_lt h13) (ne_of_lt h14) false,
      separated_N v0 v1 v2 v3 v4 h01 h23 h34 (ne_of_lt h02) (ne_of_lt h03) (ne_of_lt h04) (ne_of_lt h12) (ne_of_lt h13) (ne_of_lt h14) true,
      by simp⟩
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h23.ne, h23.ne', h24.ne, h24.ne', h34.ne, h34.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap13 {n : ℕ} (v0 v1 v2 v3 v4 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h23 : v2 < v3) (h24 : v2 < v4) (h34 : v3 < v4) :
    (Atom.mk [] (edge v0 v1 h01) (edge v2 v3 h23) [(edge v3 v4 h34)] h13).row - (Atom.mk [(edge v0 v1 h01)] (edge v2 v3 h23) (edge v3 v4 h34) [] h34).row ∈
      below [(edge v0 v1 h01), (edge v2 v3 h23), (edge v3 v4 h34)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v0 v1 h01) (edge v3 v4 h34) [(edge v2 v3 h23)] h14)),
     (1, (Atom.mk [] (edge v0 v1 h01) (edge v3 v4 h34) [(edge v2 v4 h24)] h14)),
     (-1, (Atom.mk [] (edge v0 v1 h01) (edge v2 v4 h24) [(edge v3 v4 h34)] h14)),
     (-1, (Atom.mk [(edge v2 v3 h23)] (edge v0 v1 h01) (edge v3 v4 h34) [] h14)),
     (-1, (Atom.mk [] (edge v2 v3 h23) (edge v3 v4 h34) [(edge v0 v1 h01)] h34)),
     (1, (Atom.mk [(edge v3 v4 h34)] (edge v0 v1 h01) (edge v2 v3 h23) [] h13)),
     (1, (Atom.mk [(edge v3 v4 h34)] (edge v0 v1 h01) (edge v2 v4 h24) [] h14)),
     (-1, (Atom.mk [(edge v2 v4 h24)] (edge v0 v1 h01) (edge v3 v4 h34) [] h14))]
    [(1, separated v0 v1 v2 v3 v4 true)]
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h34,
      lt3_second h34,
      lt3_second h34,
      lt3_first h13,
      lt3_first h13,
      lt3_first h14,
      lt3_first h14,
      lt3_first h14,
      by simp⟩
  · simp only [List.forall_mem_cons]
    exact ⟨separated_N v0 v1 v2 v3 v4 h01 h23 h34 (ne_of_lt h02) (ne_of_lt h03) (ne_of_lt h04) (ne_of_lt h12) (ne_of_lt h13) (ne_of_lt h14) true,
      by simp⟩
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h23.ne, h23.ne', h24.ne, h24.ne', h34.ne, h34.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap14 {n : ℕ} (v0 v1 v2 v3 v4 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h23 : v2 < v3) (h24 : v2 < v4) (h34 : v3 < v4) :
    (Atom.mk [] (edge v0 v2 h02) (edge v0 v3 h03) [(edge v1 v4 h14)] h23).row - (Atom.mk [(edge v0 v2 h02)] (edge v0 v3 h03) (edge v1 v4 h14) [] h34).row ∈
      below [(edge v0 v2 h02), (edge v0 v3 h03), (edge v1 v4 h14)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v0 v2 h02) (edge v1 v4 h14) [(edge v0 v3 h03)] h24)),
     (-1, (Atom.mk [(edge v0 v3 h03)] (edge v0 v2 h02) (edge v1 v4 h14) [] h24)),
     (-1, (Atom.mk [(edge v0 v3 h03)] (edge v2 v3 h23) (edge v1 v4 h14) [] h34)),
     (1, (Atom.mk [(edge v2 v3 h23)] (edge v0 v3 h03) (edge v1 v4 h14) [] h34)),
     (-1, (Atom.mk [] (edge v0 v3 h03) (edge v1 v4 h14) [(edge v0 v2 h02)] h34)),
     (-1, (Atom.mk [] (edge v0 v3 h03) (edge v1 v4 h14) [(edge v2 v3 h23)] h34)),
     (1, (Atom.mk [] (edge v2 v3 h23) (edge v1 v4 h14) [(edge v0 v3 h03)] h34)),
     (1, (Atom.mk [(edge v1 v4 h14)] (edge v0 v2 h02) (edge v0 v3 h03) [] h23))]
    [(-1, separated v1 v4 v0 v2 v3 false), (-1, separated v1 v4 v0 v2 v3 true)]
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h34,
      lt3_first h23,
      lt3_first h23,
      lt3_first h23,
      lt3_first h23,
      lt3_first h23,
      lt3_first h23,
      lt3_first h24,
      by simp⟩
  · simp only [List.forall_mem_cons]
    exact ⟨separated_N v1 v4 v0 v2 v3 h14 h02 h23 (ne_of_gt h01) (ne_of_lt h12) (ne_of_lt h13) (ne_of_gt h04) (ne_of_gt h24) (ne_of_gt h34) false,
      separated_N v1 v4 v0 v2 v3 h14 h02 h23 (ne_of_gt h01) (ne_of_lt h12) (ne_of_lt h13) (ne_of_gt h04) (ne_of_gt h24) (ne_of_gt h34) true,
      by simp⟩
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h23.ne, h23.ne', h24.ne, h24.ne', h34.ne, h34.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap15 {n : ℕ} (v0 v1 v2 v3 v4 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h23 : v2 < v3) (h24 : v2 < v4) (h34 : v3 < v4) :
    (Atom.mk [] (edge v0 v2 h02) (edge v1 v3 h13) [(edge v0 v4 h04)] h23).row - (Atom.mk [(edge v0 v2 h02)] (edge v1 v3 h13) (edge v0 v4 h04) [] h34).row ∈
      below [(edge v0 v2 h02), (edge v1 v3 h13), (edge v0 v4 h04)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v0 v2 h02) (edge v0 v4 h04) [(edge v1 v3 h13)] h24)),
     (-1, (Atom.mk [(edge v1 v3 h13)] (edge v0 v2 h02) (edge v0 v4 h04) [] h24)),
     (-1, (Atom.mk [] (edge v1 v3 h13) (edge v0 v4 h04) [(edge v0 v2 h02)] h34)),
     (-1, (Atom.mk [] (edge v1 v3 h13) (edge v0 v4 h04) [(edge v2 v4 h24)] h34)),
     (1, (Atom.mk [] (edge v1 v3 h13) (edge v2 v4 h24) [(edge v0 v4 h04)] h34)),
     (1, (Atom.mk [(edge v0 v4 h04)] (edge v0 v2 h02) (edge v1 v3 h13) [] h23)),
     (-1, (Atom.mk [(edge v0 v4 h04)] (edge v1 v3 h13) (edge v2 v4 h24) [] h34)),
     (1, (Atom.mk [(edge v2 v4 h24)] (edge v1 v3 h13) (edge v0 v4 h04) [] h34))]
    [(1, separated v1 v3 v0 v2 v4 false), (1, separated v1 v3 v0 v2 v4 true)]
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h34,
      lt3_first h23,
      lt3_first h23,
      lt3_first h23,
      lt3_first h23,
      lt3_first h24,
      lt3_first h24,
      lt3_first h24,
      by simp⟩
  · simp only [List.forall_mem_cons]
    exact ⟨separated_N v1 v3 v0 v2 v4 h13 h02 h24 (ne_of_gt h01) (ne_of_lt h12) (ne_of_lt h14) (ne_of_gt h03) (ne_of_gt h23) (ne_of_lt h34) false,
      separated_N v1 v3 v0 v2 v4 h13 h02 h24 (ne_of_gt h01) (ne_of_lt h12) (ne_of_lt h14) (ne_of_gt h03) (ne_of_gt h23) (ne_of_lt h34) true,
      by simp⟩
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h23.ne, h23.ne', h24.ne, h24.ne', h34.ne, h34.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap16 {n : ℕ} (v0 v1 v2 v3 v4 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h23 : v2 < v3) (h24 : v2 < v4) (h34 : v3 < v4) :
    (Atom.mk [] (edge v0 v2 h02) (edge v1 v3 h13) [(edge v1 v4 h14)] h23).row - (Atom.mk [(edge v0 v2 h02)] (edge v1 v3 h13) (edge v1 v4 h14) [] h34).row ∈
      below [(edge v0 v2 h02), (edge v1 v3 h13), (edge v1 v4 h14)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v0 v2 h02) (edge v1 v4 h14) [(edge v1 v3 h13)] h24)),
     (1, (Atom.mk [] (edge v0 v2 h02) (edge v1 v4 h14) [(edge v3 v4 h34)] h24)),
     (-1, (Atom.mk [] (edge v0 v2 h02) (edge v3 v4 h34) [(edge v1 v4 h14)] h24)),
     (-1, (Atom.mk [(edge v1 v3 h13)] (edge v0 v2 h02) (edge v1 v4 h14) [] h24)),
     (-1, (Atom.mk [] (edge v1 v3 h13) (edge v1 v4 h14) [(edge v0 v2 h02)] h34)),
     (1, (Atom.mk [(edge v1 v4 h14)] (edge v0 v2 h02) (edge v1 v3 h13) [] h23)),
     (1, (Atom.mk [(edge v1 v4 h14)] (edge v0 v2 h02) (edge v3 v4 h34) [] h24)),
     (-1, (Atom.mk [(edge v3 v4 h34)] (edge v0 v2 h02) (edge v1 v4 h14) [] h24))]
    [(-1, separated v0 v2 v1 v3 v4 false), (-1, separated v0 v2 v1 v3 v4 true)]
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h34,
      lt3_second h34,
      lt3_second h34,
      lt3_first h23,
      lt3_first h23,
      lt3_first h24,
      lt3_first h24,
      lt3_first h24,
      by simp⟩
  · simp only [List.forall_mem_cons]
    exact ⟨separated_N v0 v2 v1 v3 v4 h02 h13 h34 (ne_of_lt h01) (ne_of_lt h03) (ne_of_lt h04) (ne_of_gt h12) (ne_of_lt h23) (ne_of_lt h24) false,
      separated_N v0 v2 v1 v3 v4 h02 h13 h34 (ne_of_lt h01) (ne_of_lt h03) (ne_of_lt h04) (ne_of_gt h12) (ne_of_lt h23) (ne_of_lt h24) true,
      by simp⟩
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h23.ne, h23.ne', h24.ne, h24.ne', h34.ne, h34.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap17 {n : ℕ} (v0 v1 v2 v3 v4 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h23 : v2 < v3) (h24 : v2 < v4) (h34 : v3 < v4) :
    (Atom.mk [] (edge v0 v2 h02) (edge v1 v3 h13) [(edge v2 v4 h24)] h23).row - (Atom.mk [(edge v0 v2 h02)] (edge v1 v3 h13) (edge v2 v4 h24) [] h34).row ∈
      below [(edge v0 v2 h02), (edge v1 v3 h13), (edge v2 v4 h24)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v0 v2 h02) (edge v2 v4 h24) [(edge v1 v3 h13)] h24)),
     (-1, (Atom.mk [(edge v1 v3 h13)] (edge v0 v2 h02) (edge v2 v4 h24) [] h24)),
     (-1, (Atom.mk [] (edge v1 v3 h13) (edge v2 v4 h24) [(edge v0 v2 h02)] h34)),
     (-1, (Atom.mk [] (edge v1 v3 h13) (edge v2 v4 h24) [(edge v0 v4 h04)] h34)),
     (1, (Atom.mk [] (edge v1 v3 h13) (edge v0 v4 h04) [(edge v2 v4 h24)] h34)),
     (1, (Atom.mk [(edge v2 v4 h24)] (edge v0 v2 h02) (edge v1 v3 h13) [] h23)),
     (-1, (Atom.mk [(edge v2 v4 h24)] (edge v1 v3 h13) (edge v0 v4 h04) [] h34)),
     (1, (Atom.mk [(edge v0 v4 h04)] (edge v1 v3 h13) (edge v2 v4 h24) [] h34))]
    [(-1, separated v1 v3 v0 v2 v4 true)]
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h34,
      lt3_first h23,
      lt3_first h23,
      lt3_first h23,
      lt3_first h23,
      lt3_first h24,
      lt3_first h24,
      lt3_first h24,
      by simp⟩
  · simp only [List.forall_mem_cons]
    exact ⟨separated_N v1 v3 v0 v2 v4 h13 h02 h24 (ne_of_gt h01) (ne_of_lt h12) (ne_of_lt h14) (ne_of_gt h03) (ne_of_gt h23) (ne_of_lt h34) true,
      by simp⟩
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h23.ne, h23.ne', h24.ne, h24.ne', h34.ne, h34.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap18 {n : ℕ} (v0 v1 v2 v3 v4 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h23 : v2 < v3) (h24 : v2 < v4) (h34 : v3 < v4) :
    (Atom.mk [] (edge v0 v2 h02) (edge v1 v3 h13) [(edge v3 v4 h34)] h23).row - (Atom.mk [(edge v0 v2 h02)] (edge v1 v3 h13) (edge v3 v4 h34) [] h34).row ∈
      below [(edge v0 v2 h02), (edge v1 v3 h13), (edge v3 v4 h34)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v0 v2 h02) (edge v3 v4 h34) [(edge v1 v3 h13)] h24)),
     (1, (Atom.mk [] (edge v0 v2 h02) (edge v3 v4 h34) [(edge v1 v4 h14)] h24)),
     (-1, (Atom.mk [] (edge v0 v2 h02) (edge v1 v4 h14) [(edge v3 v4 h34)] h24)),
     (-1, (Atom.mk [(edge v1 v3 h13)] (edge v0 v2 h02) (edge v3 v4 h34) [] h24)),
     (-1, (Atom.mk [] (edge v1 v3 h13) (edge v3 v4 h34) [(edge v0 v2 h02)] h34)),
     (1, (Atom.mk [(edge v3 v4 h34)] (edge v0 v2 h02) (edge v1 v3 h13) [] h23)),
     (1, (Atom.mk [(edge v3 v4 h34)] (edge v0 v2 h02) (edge v1 v4 h14) [] h24)),
     (-1, (Atom.mk [(edge v1 v4 h14)] (edge v0 v2 h02) (edge v3 v4 h34) [] h24))]
    [(1, separated v0 v2 v1 v3 v4 true)]
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h34,
      lt3_second h34,
      lt3_second h34,
      lt3_first h23,
      lt3_first h23,
      lt3_first h24,
      lt3_first h24,
      lt3_first h24,
      by simp⟩
  · simp only [List.forall_mem_cons]
    exact ⟨separated_N v0 v2 v1 v3 v4 h02 h13 h34 (ne_of_lt h01) (ne_of_lt h03) (ne_of_lt h04) (ne_of_gt h12) (ne_of_lt h23) (ne_of_lt h24) true,
      by simp⟩
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h23.ne, h23.ne', h24.ne, h24.ne', h34.ne, h34.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap19 {n : ℕ} (v0 v1 v2 v3 v4 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h23 : v2 < v3) (h24 : v2 < v4) (h34 : v3 < v4) :
    (Atom.mk [] (edge v0 v2 h02) (edge v2 v3 h23) [(edge v1 v4 h14)] h23).row - (Atom.mk [(edge v0 v2 h02)] (edge v2 v3 h23) (edge v1 v4 h14) [] h34).row ∈
      below [(edge v0 v2 h02), (edge v2 v3 h23), (edge v1 v4 h14)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v0 v2 h02) (edge v1 v4 h14) [(edge v2 v3 h23)] h24)),
     (-1, (Atom.mk [(edge v2 v3 h23)] (edge v0 v2 h02) (edge v1 v4 h14) [] h24)),
     (-1, (Atom.mk [(edge v2 v3 h23)] (edge v0 v3 h03) (edge v1 v4 h14) [] h34)),
     (1, (Atom.mk [(edge v0 v3 h03)] (edge v2 v3 h23) (edge v1 v4 h14) [] h34)),
     (-1, (Atom.mk [] (edge v2 v3 h23) (edge v1 v4 h14) [(edge v0 v2 h02)] h34)),
     (-1, (Atom.mk [] (edge v2 v3 h23) (edge v1 v4 h14) [(edge v0 v3 h03)] h34)),
     (1, (Atom.mk [] (edge v0 v3 h03) (edge v1 v4 h14) [(edge v2 v3 h23)] h34)),
     (1, (Atom.mk [(edge v1 v4 h14)] (edge v0 v2 h02) (edge v2 v3 h23) [] h23))]
    [(1, separated v1 v4 v0 v2 v3 true)]
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h34,
      lt3_first h23,
      lt3_first h23,
      lt3_first h23,
      lt3_first h23,
      lt3_first h23,
      lt3_first h23,
      lt3_first h24,
      by simp⟩
  · simp only [List.forall_mem_cons]
    exact ⟨separated_N v1 v4 v0 v2 v3 h14 h02 h23 (ne_of_gt h01) (ne_of_lt h12) (ne_of_lt h13) (ne_of_gt h04) (ne_of_gt h24) (ne_of_gt h34) true,
      by simp⟩
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h23.ne, h23.ne', h24.ne, h24.ne', h34.ne, h34.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap20 {n : ℕ} (v0 v1 v2 v3 v4 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h23 : v2 < v3) (h24 : v2 < v4) (h34 : v3 < v4) :
    (Atom.mk [] (edge v1 v2 h12) (edge v0 v3 h03) [(edge v0 v4 h04)] h23).row - (Atom.mk [(edge v1 v2 h12)] (edge v0 v3 h03) (edge v0 v4 h04) [] h34).row ∈
      below [(edge v1 v2 h12), (edge v0 v3 h03), (edge v0 v4 h04)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v1 v2 h12) (edge v0 v4 h04) [(edge v0 v3 h03)] h24)),
     (1, (Atom.mk [] (edge v1 v2 h12) (edge v0 v4 h04) [(edge v3 v4 h34)] h24)),
     (-1, (Atom.mk [] (edge v1 v2 h12) (edge v3 v4 h34) [(edge v0 v4 h04)] h24)),
     (-1, (Atom.mk [(edge v0 v3 h03)] (edge v1 v2 h12) (edge v0 v4 h04) [] h24)),
     (-1, (Atom.mk [] (edge v0 v3 h03) (edge v0 v4 h04) [(edge v1 v2 h12)] h34)),
     (1, (Atom.mk [(edge v0 v4 h04)] (edge v1 v2 h12) (edge v0 v3 h03) [] h23)),
     (1, (Atom.mk [(edge v0 v4 h04)] (edge v1 v2 h12) (edge v3 v4 h34) [] h24)),
     (-1, (Atom.mk [(edge v3 v4 h34)] (edge v1 v2 h12) (edge v0 v4 h04) [] h24))]
    [(-1, separated v1 v2 v0 v3 v4 false), (-1, separated v1 v2 v0 v3 v4 true)]
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h34,
      lt3_second h34,
      lt3_second h34,
      lt3_first h23,
      lt3_first h23,
      lt3_first h24,
      lt3_first h24,
      lt3_first h24,
      by simp⟩
  · simp only [List.forall_mem_cons]
    exact ⟨separated_N v1 v2 v0 v3 v4 h12 h03 h34 (ne_of_gt h01) (ne_of_lt h13) (ne_of_lt h14) (ne_of_gt h02) (ne_of_lt h23) (ne_of_lt h24) false,
      separated_N v1 v2 v0 v3 v4 h12 h03 h34 (ne_of_gt h01) (ne_of_lt h13) (ne_of_lt h14) (ne_of_gt h02) (ne_of_lt h23) (ne_of_lt h24) true,
      by simp⟩
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h23.ne, h23.ne', h24.ne, h24.ne', h34.ne, h34.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap21 {n : ℕ} (v0 v1 v2 v3 v4 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h23 : v2 < v3) (h24 : v2 < v4) (h34 : v3 < v4) :
    (Atom.mk [] (edge v1 v2 h12) (edge v0 v3 h03) [(edge v1 v4 h14)] h23).row - (Atom.mk [(edge v1 v2 h12)] (edge v0 v3 h03) (edge v1 v4 h14) [] h34).row ∈
      below [(edge v1 v2 h12), (edge v0 v3 h03), (edge v1 v4 h14)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v1 v2 h12) (edge v1 v4 h14) [(edge v0 v3 h03)] h24)),
     (-1, (Atom.mk [(edge v0 v3 h03)] (edge v1 v2 h12) (edge v1 v4 h14) [] h24)),
     (-1, (Atom.mk [] (edge v0 v3 h03) (edge v1 v4 h14) [(edge v1 v2 h12)] h34)),
     (-1, (Atom.mk [] (edge v0 v3 h03) (edge v1 v4 h14) [(edge v2 v4 h24)] h34)),
     (1, (Atom.mk [] (edge v0 v3 h03) (edge v2 v4 h24) [(edge v1 v4 h14)] h34)),
     (1, (Atom.mk [(edge v1 v4 h14)] (edge v1 v2 h12) (edge v0 v3 h03) [] h23)),
     (-1, (Atom.mk [(edge v1 v4 h14)] (edge v0 v3 h03) (edge v2 v4 h24) [] h34)),
     (1, (Atom.mk [(edge v2 v4 h24)] (edge v0 v3 h03) (edge v1 v4 h14) [] h34))]
    [(1, separated v0 v3 v1 v2 v4 false), (1, separated v0 v3 v1 v2 v4 true)]
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h34,
      lt3_first h23,
      lt3_first h23,
      lt3_first h23,
      lt3_first h23,
      lt3_first h24,
      lt3_first h24,
      lt3_first h24,
      by simp⟩
  · simp only [List.forall_mem_cons]
    exact ⟨separated_N v0 v3 v1 v2 v4 h03 h12 h24 (ne_of_lt h01) (ne_of_lt h02) (ne_of_lt h04) (ne_of_gt h13) (ne_of_gt h23) (ne_of_lt h34) false,
      separated_N v0 v3 v1 v2 v4 h03 h12 h24 (ne_of_lt h01) (ne_of_lt h02) (ne_of_lt h04) (ne_of_gt h13) (ne_of_gt h23) (ne_of_lt h34) true,
      by simp⟩
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h23.ne, h23.ne', h24.ne, h24.ne', h34.ne, h34.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap22 {n : ℕ} (v0 v1 v2 v3 v4 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h23 : v2 < v3) (h24 : v2 < v4) (h34 : v3 < v4) :
    (Atom.mk [] (edge v1 v2 h12) (edge v0 v3 h03) [(edge v2 v4 h24)] h23).row - (Atom.mk [(edge v1 v2 h12)] (edge v0 v3 h03) (edge v2 v4 h24) [] h34).row ∈
      below [(edge v1 v2 h12), (edge v0 v3 h03), (edge v2 v4 h24)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v1 v2 h12) (edge v2 v4 h24) [(edge v0 v3 h03)] h24)),
     (-1, (Atom.mk [(edge v0 v3 h03)] (edge v1 v2 h12) (edge v2 v4 h24) [] h24)),
     (-1, (Atom.mk [] (edge v0 v3 h03) (edge v2 v4 h24) [(edge v1 v2 h12)] h34)),
     (-1, (Atom.mk [] (edge v0 v3 h03) (edge v2 v4 h24) [(edge v1 v4 h14)] h34)),
     (1, (Atom.mk [] (edge v0 v3 h03) (edge v1 v4 h14) [(edge v2 v4 h24)] h34)),
     (1, (Atom.mk [(edge v2 v4 h24)] (edge v1 v2 h12) (edge v0 v3 h03) [] h23)),
     (-1, (Atom.mk [(edge v2 v4 h24)] (edge v0 v3 h03) (edge v1 v4 h14) [] h34)),
     (1, (Atom.mk [(edge v1 v4 h14)] (edge v0 v3 h03) (edge v2 v4 h24) [] h34))]
    [(-1, separated v0 v3 v1 v2 v4 true)]
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h34,
      lt3_first h23,
      lt3_first h23,
      lt3_first h23,
      lt3_first h23,
      lt3_first h24,
      lt3_first h24,
      lt3_first h24,
      by simp⟩
  · simp only [List.forall_mem_cons]
    exact ⟨separated_N v0 v3 v1 v2 v4 h03 h12 h24 (ne_of_lt h01) (ne_of_lt h02) (ne_of_lt h04) (ne_of_gt h13) (ne_of_gt h23) (ne_of_lt h34) true,
      by simp⟩
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h23.ne, h23.ne', h24.ne, h24.ne', h34.ne, h34.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap23 {n : ℕ} (v0 v1 v2 v3 v4 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h23 : v2 < v3) (h24 : v2 < v4) (h34 : v3 < v4) :
    (Atom.mk [] (edge v1 v2 h12) (edge v0 v3 h03) [(edge v3 v4 h34)] h23).row - (Atom.mk [(edge v1 v2 h12)] (edge v0 v3 h03) (edge v3 v4 h34) [] h34).row ∈
      below [(edge v1 v2 h12), (edge v0 v3 h03), (edge v3 v4 h34)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v1 v2 h12) (edge v3 v4 h34) [(edge v0 v3 h03)] h24)),
     (1, (Atom.mk [] (edge v1 v2 h12) (edge v3 v4 h34) [(edge v0 v4 h04)] h24)),
     (-1, (Atom.mk [] (edge v1 v2 h12) (edge v0 v4 h04) [(edge v3 v4 h34)] h24)),
     (-1, (Atom.mk [(edge v0 v3 h03)] (edge v1 v2 h12) (edge v3 v4 h34) [] h24)),
     (-1, (Atom.mk [] (edge v0 v3 h03) (edge v3 v4 h34) [(edge v1 v2 h12)] h34)),
     (1, (Atom.mk [(edge v3 v4 h34)] (edge v1 v2 h12) (edge v0 v3 h03) [] h23)),
     (1, (Atom.mk [(edge v3 v4 h34)] (edge v1 v2 h12) (edge v0 v4 h04) [] h24)),
     (-1, (Atom.mk [(edge v0 v4 h04)] (edge v1 v2 h12) (edge v3 v4 h34) [] h24))]
    [(1, separated v1 v2 v0 v3 v4 true)]
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h34,
      lt3_second h34,
      lt3_second h34,
      lt3_first h23,
      lt3_first h23,
      lt3_first h24,
      lt3_first h24,
      lt3_first h24,
      by simp⟩
  · simp only [List.forall_mem_cons]
    exact ⟨separated_N v1 v2 v0 v3 v4 h12 h03 h34 (ne_of_gt h01) (ne_of_lt h13) (ne_of_lt h14) (ne_of_gt h02) (ne_of_lt h23) (ne_of_lt h24) true,
      by simp⟩
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h23.ne, h23.ne', h24.ne, h24.ne', h34.ne, h34.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap24 {n : ℕ} (v0 v1 v2 v3 v4 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h23 : v2 < v3) (h24 : v2 < v4) (h34 : v3 < v4) :
    (Atom.mk [] (edge v1 v2 h12) (edge v1 v3 h13) [(edge v0 v4 h04)] h23).row - (Atom.mk [(edge v1 v2 h12)] (edge v1 v3 h13) (edge v0 v4 h04) [] h34).row ∈
      below [(edge v1 v2 h12), (edge v1 v3 h13), (edge v0 v4 h04)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v1 v2 h12) (edge v0 v4 h04) [(edge v1 v3 h13)] h24)),
     (-1, (Atom.mk [(edge v1 v3 h13)] (edge v1 v2 h12) (edge v0 v4 h04) [] h24)),
     (-1, (Atom.mk [(edge v1 v3 h13)] (edge v2 v3 h23) (edge v0 v4 h04) [] h34)),
     (1, (Atom.mk [(edge v2 v3 h23)] (edge v1 v3 h13) (edge v0 v4 h04) [] h34)),
     (-1, (Atom.mk [] (edge v1 v3 h13) (edge v0 v4 h04) [(edge v1 v2 h12)] h34)),
     (-1, (Atom.mk [] (edge v1 v3 h13) (edge v0 v4 h04) [(edge v2 v3 h23)] h34)),
     (1, (Atom.mk [] (edge v2 v3 h23) (edge v0 v4 h04) [(edge v1 v3 h13)] h34)),
     (1, (Atom.mk [(edge v0 v4 h04)] (edge v1 v2 h12) (edge v1 v3 h13) [] h23))]
    [(-1, separated v0 v4 v1 v2 v3 false), (-1, separated v0 v4 v1 v2 v3 true)]
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h34,
      lt3_first h23,
      lt3_first h23,
      lt3_first h23,
      lt3_first h23,
      lt3_first h23,
      lt3_first h23,
      lt3_first h24,
      by simp⟩
  · simp only [List.forall_mem_cons]
    exact ⟨separated_N v0 v4 v1 v2 v3 h04 h12 h23 (ne_of_lt h01) (ne_of_lt h02) (ne_of_lt h03) (ne_of_gt h14) (ne_of_gt h24) (ne_of_gt h34) false,
      separated_N v0 v4 v1 v2 v3 h04 h12 h23 (ne_of_lt h01) (ne_of_lt h02) (ne_of_lt h03) (ne_of_gt h14) (ne_of_gt h24) (ne_of_gt h34) true,
      by simp⟩
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h23.ne, h23.ne', h24.ne, h24.ne', h34.ne, h34.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap25 {n : ℕ} (v0 v1 v2 v3 v4 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h23 : v2 < v3) (h24 : v2 < v4) (h34 : v3 < v4) :
    (Atom.mk [] (edge v1 v2 h12) (edge v2 v3 h23) [(edge v0 v4 h04)] h23).row - (Atom.mk [(edge v1 v2 h12)] (edge v2 v3 h23) (edge v0 v4 h04) [] h34).row ∈
      below [(edge v1 v2 h12), (edge v2 v3 h23), (edge v0 v4 h04)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v1 v2 h12) (edge v0 v4 h04) [(edge v2 v3 h23)] h24)),
     (-1, (Atom.mk [(edge v2 v3 h23)] (edge v1 v2 h12) (edge v0 v4 h04) [] h24)),
     (-1, (Atom.mk [(edge v2 v3 h23)] (edge v1 v3 h13) (edge v0 v4 h04) [] h34)),
     (1, (Atom.mk [(edge v1 v3 h13)] (edge v2 v3 h23) (edge v0 v4 h04) [] h34)),
     (-1, (Atom.mk [] (edge v2 v3 h23) (edge v0 v4 h04) [(edge v1 v2 h12)] h34)),
     (-1, (Atom.mk [] (edge v2 v3 h23) (edge v0 v4 h04) [(edge v1 v3 h13)] h34)),
     (1, (Atom.mk [] (edge v1 v3 h13) (edge v0 v4 h04) [(edge v2 v3 h23)] h34)),
     (1, (Atom.mk [(edge v0 v4 h04)] (edge v1 v2 h12) (edge v2 v3 h23) [] h23))]
    [(1, separated v0 v4 v1 v2 v3 true)]
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h34,
      lt3_first h23,
      lt3_first h23,
      lt3_first h23,
      lt3_first h23,
      lt3_first h23,
      lt3_first h23,
      lt3_first h24,
      by simp⟩
  · simp only [List.forall_mem_cons]
    exact ⟨separated_N v0 v4 v1 v2 v3 h04 h12 h23 (ne_of_lt h01) (ne_of_lt h02) (ne_of_lt h03) (ne_of_gt h14) (ne_of_gt h24) (ne_of_gt h34) true,
      by simp⟩
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h23.ne, h23.ne', h24.ne, h24.ne', h34.ne, h34.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap26 {n : ℕ} (v0 v1 v2 v3 v4 v5 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h05 : v0 < v5) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h15 : v1 < v5) (h23 : v2 < v3) (h24 : v2 < v4) (h25 : v2 < v5) (h34 : v3 < v4) (h35 : v3 < v5) (h45 : v4 < v5) :
    (Atom.mk [] (edge v0 v1 h01) (edge v2 v3 h23) [(edge v4 v5 h45)] h13).row - (Atom.mk [(edge v0 v1 h01)] (edge v2 v3 h23) (edge v4 v5 h45) [] h35).row ∈
      below [(edge v0 v1 h01), (edge v2 v3 h23), (edge v4 v5 h45)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v0 v1 h01) (edge v4 v5 h45) [(edge v2 v3 h23)] h15)),
     (-1, (Atom.mk [(edge v2 v3 h23)] (edge v0 v1 h01) (edge v4 v5 h45) [] h15)),
     (-1, (Atom.mk [] (edge v2 v3 h23) (edge v4 v5 h45) [(edge v0 v1 h01)] h35)),
     (1, (Atom.mk [(edge v4 v5 h45)] (edge v0 v1 h01) (edge v2 v3 h23) [] h13))]
    []
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h35,
      lt3_first h13,
      lt3_first h13,
      lt3_first h15,
      by simp⟩
  · simp
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h05.ne, h05.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h15.ne, h15.ne', h23.ne, h23.ne', h24.ne, h24.ne', h25.ne, h25.ne', h34.ne, h34.ne', h35.ne, h35.ne', h45.ne, h45.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap27 {n : ℕ} (v0 v1 v2 v3 v4 v5 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h05 : v0 < v5) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h15 : v1 < v5) (h23 : v2 < v3) (h24 : v2 < v4) (h25 : v2 < v5) (h34 : v3 < v4) (h35 : v3 < v5) (h45 : v4 < v5) :
    (Atom.mk [] (edge v0 v1 h01) (edge v2 v4 h24) [(edge v3 v5 h35)] h14).row - (Atom.mk [(edge v0 v1 h01)] (edge v2 v4 h24) (edge v3 v5 h35) [] h45).row ∈
      below [(edge v0 v1 h01), (edge v2 v4 h24), (edge v3 v5 h35)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v0 v1 h01) (edge v3 v5 h35) [(edge v2 v4 h24)] h15)),
     (-1, (Atom.mk [(edge v2 v4 h24)] (edge v0 v1 h01) (edge v3 v5 h35) [] h15)),
     (-1, (Atom.mk [] (edge v2 v4 h24) (edge v3 v5 h35) [(edge v0 v1 h01)] h45)),
     (1, (Atom.mk [(edge v3 v5 h35)] (edge v0 v1 h01) (edge v2 v4 h24) [] h14))]
    []
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h45,
      lt3_first h14,
      lt3_first h14,
      lt3_first h15,
      by simp⟩
  · simp
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h05.ne, h05.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h15.ne, h15.ne', h23.ne, h23.ne', h24.ne, h24.ne', h25.ne, h25.ne', h34.ne, h34.ne', h35.ne, h35.ne', h45.ne, h45.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap28 {n : ℕ} (v0 v1 v2 v3 v4 v5 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h05 : v0 < v5) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h15 : v1 < v5) (h23 : v2 < v3) (h24 : v2 < v4) (h25 : v2 < v5) (h34 : v3 < v4) (h35 : v3 < v5) (h45 : v4 < v5) :
    (Atom.mk [] (edge v0 v1 h01) (edge v3 v4 h34) [(edge v2 v5 h25)] h14).row - (Atom.mk [(edge v0 v1 h01)] (edge v3 v4 h34) (edge v2 v5 h25) [] h45).row ∈
      below [(edge v0 v1 h01), (edge v3 v4 h34), (edge v2 v5 h25)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v0 v1 h01) (edge v2 v5 h25) [(edge v3 v4 h34)] h15)),
     (-1, (Atom.mk [(edge v3 v4 h34)] (edge v0 v1 h01) (edge v2 v5 h25) [] h15)),
     (-1, (Atom.mk [] (edge v3 v4 h34) (edge v2 v5 h25) [(edge v0 v1 h01)] h45)),
     (1, (Atom.mk [(edge v2 v5 h25)] (edge v0 v1 h01) (edge v3 v4 h34) [] h14))]
    []
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h45,
      lt3_first h14,
      lt3_first h14,
      lt3_first h15,
      by simp⟩
  · simp
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h05.ne, h05.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h15.ne, h15.ne', h23.ne, h23.ne', h24.ne, h24.ne', h25.ne, h25.ne', h34.ne, h34.ne', h35.ne, h35.ne', h45.ne, h45.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap29 {n : ℕ} (v0 v1 v2 v3 v4 v5 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h05 : v0 < v5) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h15 : v1 < v5) (h23 : v2 < v3) (h24 : v2 < v4) (h25 : v2 < v5) (h34 : v3 < v4) (h35 : v3 < v5) (h45 : v4 < v5) :
    (Atom.mk [] (edge v0 v2 h02) (edge v1 v3 h13) [(edge v4 v5 h45)] h23).row - (Atom.mk [(edge v0 v2 h02)] (edge v1 v3 h13) (edge v4 v5 h45) [] h35).row ∈
      below [(edge v0 v2 h02), (edge v1 v3 h13), (edge v4 v5 h45)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v0 v2 h02) (edge v4 v5 h45) [(edge v1 v3 h13)] h25)),
     (-1, (Atom.mk [(edge v1 v3 h13)] (edge v0 v2 h02) (edge v4 v5 h45) [] h25)),
     (-1, (Atom.mk [] (edge v1 v3 h13) (edge v4 v5 h45) [(edge v0 v2 h02)] h35)),
     (1, (Atom.mk [(edge v4 v5 h45)] (edge v0 v2 h02) (edge v1 v3 h13) [] h23))]
    []
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h35,
      lt3_first h23,
      lt3_first h23,
      lt3_first h25,
      by simp⟩
  · simp
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h05.ne, h05.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h15.ne, h15.ne', h23.ne, h23.ne', h24.ne, h24.ne', h25.ne, h25.ne', h34.ne, h34.ne', h35.ne, h35.ne', h45.ne, h45.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap30 {n : ℕ} (v0 v1 v2 v3 v4 v5 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h05 : v0 < v5) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h15 : v1 < v5) (h23 : v2 < v3) (h24 : v2 < v4) (h25 : v2 < v5) (h34 : v3 < v4) (h35 : v3 < v5) (h45 : v4 < v5) :
    (Atom.mk [] (edge v0 v2 h02) (edge v1 v4 h14) [(edge v3 v5 h35)] h24).row - (Atom.mk [(edge v0 v2 h02)] (edge v1 v4 h14) (edge v3 v5 h35) [] h45).row ∈
      below [(edge v0 v2 h02), (edge v1 v4 h14), (edge v3 v5 h35)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v0 v2 h02) (edge v3 v5 h35) [(edge v1 v4 h14)] h25)),
     (-1, (Atom.mk [(edge v1 v4 h14)] (edge v0 v2 h02) (edge v3 v5 h35) [] h25)),
     (-1, (Atom.mk [] (edge v1 v4 h14) (edge v3 v5 h35) [(edge v0 v2 h02)] h45)),
     (1, (Atom.mk [(edge v3 v5 h35)] (edge v0 v2 h02) (edge v1 v4 h14) [] h24))]
    []
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h45,
      lt3_first h24,
      lt3_first h24,
      lt3_first h25,
      by simp⟩
  · simp
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h05.ne, h05.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h15.ne, h15.ne', h23.ne, h23.ne', h24.ne, h24.ne', h25.ne, h25.ne', h34.ne, h34.ne', h35.ne, h35.ne', h45.ne, h45.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap31 {n : ℕ} (v0 v1 v2 v3 v4 v5 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h05 : v0 < v5) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h15 : v1 < v5) (h23 : v2 < v3) (h24 : v2 < v4) (h25 : v2 < v5) (h34 : v3 < v4) (h35 : v3 < v5) (h45 : v4 < v5) :
    (Atom.mk [] (edge v0 v2 h02) (edge v3 v4 h34) [(edge v1 v5 h15)] h24).row - (Atom.mk [(edge v0 v2 h02)] (edge v3 v4 h34) (edge v1 v5 h15) [] h45).row ∈
      below [(edge v0 v2 h02), (edge v3 v4 h34), (edge v1 v5 h15)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v0 v2 h02) (edge v1 v5 h15) [(edge v3 v4 h34)] h25)),
     (-1, (Atom.mk [(edge v3 v4 h34)] (edge v0 v2 h02) (edge v1 v5 h15) [] h25)),
     (-1, (Atom.mk [] (edge v3 v4 h34) (edge v1 v5 h15) [(edge v0 v2 h02)] h45)),
     (1, (Atom.mk [(edge v1 v5 h15)] (edge v0 v2 h02) (edge v3 v4 h34) [] h24))]
    []
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h45,
      lt3_first h24,
      lt3_first h24,
      lt3_first h25,
      by simp⟩
  · simp
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h05.ne, h05.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h15.ne, h15.ne', h23.ne, h23.ne', h24.ne, h24.ne', h25.ne, h25.ne', h34.ne, h34.ne', h35.ne, h35.ne', h45.ne, h45.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap32 {n : ℕ} (v0 v1 v2 v3 v4 v5 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h05 : v0 < v5) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h15 : v1 < v5) (h23 : v2 < v3) (h24 : v2 < v4) (h25 : v2 < v5) (h34 : v3 < v4) (h35 : v3 < v5) (h45 : v4 < v5) :
    (Atom.mk [] (edge v1 v2 h12) (edge v0 v3 h03) [(edge v4 v5 h45)] h23).row - (Atom.mk [(edge v1 v2 h12)] (edge v0 v3 h03) (edge v4 v5 h45) [] h35).row ∈
      below [(edge v1 v2 h12), (edge v0 v3 h03), (edge v4 v5 h45)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v1 v2 h12) (edge v4 v5 h45) [(edge v0 v3 h03)] h25)),
     (-1, (Atom.mk [(edge v0 v3 h03)] (edge v1 v2 h12) (edge v4 v5 h45) [] h25)),
     (-1, (Atom.mk [] (edge v0 v3 h03) (edge v4 v5 h45) [(edge v1 v2 h12)] h35)),
     (1, (Atom.mk [(edge v4 v5 h45)] (edge v1 v2 h12) (edge v0 v3 h03) [] h23))]
    []
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h35,
      lt3_first h23,
      lt3_first h23,
      lt3_first h25,
      by simp⟩
  · simp
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h05.ne, h05.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h15.ne, h15.ne', h23.ne, h23.ne', h24.ne, h24.ne', h25.ne, h25.ne', h34.ne, h34.ne', h35.ne, h35.ne', h45.ne, h45.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap33 {n : ℕ} (v0 v1 v2 v3 v4 v5 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h05 : v0 < v5) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h15 : v1 < v5) (h23 : v2 < v3) (h24 : v2 < v4) (h25 : v2 < v5) (h34 : v3 < v4) (h35 : v3 < v5) (h45 : v4 < v5) :
    (Atom.mk [] (edge v1 v2 h12) (edge v0 v4 h04) [(edge v3 v5 h35)] h24).row - (Atom.mk [(edge v1 v2 h12)] (edge v0 v4 h04) (edge v3 v5 h35) [] h45).row ∈
      below [(edge v1 v2 h12), (edge v0 v4 h04), (edge v3 v5 h35)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v1 v2 h12) (edge v3 v5 h35) [(edge v0 v4 h04)] h25)),
     (-1, (Atom.mk [(edge v0 v4 h04)] (edge v1 v2 h12) (edge v3 v5 h35) [] h25)),
     (-1, (Atom.mk [] (edge v0 v4 h04) (edge v3 v5 h35) [(edge v1 v2 h12)] h45)),
     (1, (Atom.mk [(edge v3 v5 h35)] (edge v1 v2 h12) (edge v0 v4 h04) [] h24))]
    []
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h45,
      lt3_first h24,
      lt3_first h24,
      lt3_first h25,
      by simp⟩
  · simp
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h05.ne, h05.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h15.ne, h15.ne', h23.ne, h23.ne', h24.ne, h24.ne', h25.ne, h25.ne', h34.ne, h34.ne', h35.ne, h35.ne', h45.ne, h45.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap34 {n : ℕ} (v0 v1 v2 v3 v4 v5 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h05 : v0 < v5) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h15 : v1 < v5) (h23 : v2 < v3) (h24 : v2 < v4) (h25 : v2 < v5) (h34 : v3 < v4) (h35 : v3 < v5) (h45 : v4 < v5) :
    (Atom.mk [] (edge v1 v2 h12) (edge v3 v4 h34) [(edge v0 v5 h05)] h24).row - (Atom.mk [(edge v1 v2 h12)] (edge v3 v4 h34) (edge v0 v5 h05) [] h45).row ∈
      below [(edge v1 v2 h12), (edge v3 v4 h34), (edge v0 v5 h05)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v1 v2 h12) (edge v0 v5 h05) [(edge v3 v4 h34)] h25)),
     (-1, (Atom.mk [(edge v3 v4 h34)] (edge v1 v2 h12) (edge v0 v5 h05) [] h25)),
     (-1, (Atom.mk [] (edge v3 v4 h34) (edge v0 v5 h05) [(edge v1 v2 h12)] h45)),
     (1, (Atom.mk [(edge v0 v5 h05)] (edge v1 v2 h12) (edge v3 v4 h34) [] h24))]
    []
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h45,
      lt3_first h24,
      lt3_first h24,
      lt3_first h25,
      by simp⟩
  · simp
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h05.ne, h05.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h15.ne, h15.ne', h23.ne, h23.ne', h24.ne, h24.ne', h25.ne, h25.ne', h34.ne, h34.ne', h35.ne, h35.ne', h45.ne, h45.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap35 {n : ℕ} (v0 v1 v2 v3 v4 v5 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h05 : v0 < v5) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h15 : v1 < v5) (h23 : v2 < v3) (h24 : v2 < v4) (h25 : v2 < v5) (h34 : v3 < v4) (h35 : v3 < v5) (h45 : v4 < v5) :
    (Atom.mk [] (edge v0 v3 h03) (edge v1 v4 h14) [(edge v2 v5 h25)] h34).row - (Atom.mk [(edge v0 v3 h03)] (edge v1 v4 h14) (edge v2 v5 h25) [] h45).row ∈
      below [(edge v0 v3 h03), (edge v1 v4 h14), (edge v2 v5 h25)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v0 v3 h03) (edge v2 v5 h25) [(edge v1 v4 h14)] h35)),
     (-1, (Atom.mk [(edge v1 v4 h14)] (edge v0 v3 h03) (edge v2 v5 h25) [] h35)),
     (-1, (Atom.mk [] (edge v1 v4 h14) (edge v2 v5 h25) [(edge v0 v3 h03)] h45)),
     (1, (Atom.mk [(edge v2 v5 h25)] (edge v0 v3 h03) (edge v1 v4 h14) [] h34))]
    []
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h45,
      lt3_first h34,
      lt3_first h34,
      lt3_first h35,
      by simp⟩
  · simp
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h05.ne, h05.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h15.ne, h15.ne', h23.ne, h23.ne', h24.ne, h24.ne', h25.ne, h25.ne', h34.ne, h34.ne', h35.ne, h35.ne', h45.ne, h45.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap36 {n : ℕ} (v0 v1 v2 v3 v4 v5 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h05 : v0 < v5) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h15 : v1 < v5) (h23 : v2 < v3) (h24 : v2 < v4) (h25 : v2 < v5) (h34 : v3 < v4) (h35 : v3 < v5) (h45 : v4 < v5) :
    (Atom.mk [] (edge v0 v3 h03) (edge v2 v4 h24) [(edge v1 v5 h15)] h34).row - (Atom.mk [(edge v0 v3 h03)] (edge v2 v4 h24) (edge v1 v5 h15) [] h45).row ∈
      below [(edge v0 v3 h03), (edge v2 v4 h24), (edge v1 v5 h15)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v0 v3 h03) (edge v1 v5 h15) [(edge v2 v4 h24)] h35)),
     (-1, (Atom.mk [(edge v2 v4 h24)] (edge v0 v3 h03) (edge v1 v5 h15) [] h35)),
     (-1, (Atom.mk [] (edge v2 v4 h24) (edge v1 v5 h15) [(edge v0 v3 h03)] h45)),
     (1, (Atom.mk [(edge v1 v5 h15)] (edge v0 v3 h03) (edge v2 v4 h24) [] h34))]
    []
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h45,
      lt3_first h34,
      lt3_first h34,
      lt3_first h35,
      by simp⟩
  · simp
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h05.ne, h05.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h15.ne, h15.ne', h23.ne, h23.ne', h24.ne, h24.ne', h25.ne, h25.ne', h34.ne, h34.ne', h35.ne, h35.ne', h45.ne, h45.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap37 {n : ℕ} (v0 v1 v2 v3 v4 v5 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h05 : v0 < v5) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h15 : v1 < v5) (h23 : v2 < v3) (h24 : v2 < v4) (h25 : v2 < v5) (h34 : v3 < v4) (h35 : v3 < v5) (h45 : v4 < v5) :
    (Atom.mk [] (edge v1 v3 h13) (edge v0 v4 h04) [(edge v2 v5 h25)] h34).row - (Atom.mk [(edge v1 v3 h13)] (edge v0 v4 h04) (edge v2 v5 h25) [] h45).row ∈
      below [(edge v1 v3 h13), (edge v0 v4 h04), (edge v2 v5 h25)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v1 v3 h13) (edge v2 v5 h25) [(edge v0 v4 h04)] h35)),
     (-1, (Atom.mk [(edge v0 v4 h04)] (edge v1 v3 h13) (edge v2 v5 h25) [] h35)),
     (-1, (Atom.mk [] (edge v0 v4 h04) (edge v2 v5 h25) [(edge v1 v3 h13)] h45)),
     (1, (Atom.mk [(edge v2 v5 h25)] (edge v1 v3 h13) (edge v0 v4 h04) [] h34))]
    []
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h45,
      lt3_first h34,
      lt3_first h34,
      lt3_first h35,
      by simp⟩
  · simp
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h05.ne, h05.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h15.ne, h15.ne', h23.ne, h23.ne', h24.ne, h24.ne', h25.ne, h25.ne', h34.ne, h34.ne', h35.ne, h35.ne', h45.ne, h45.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap38 {n : ℕ} (v0 v1 v2 v3 v4 v5 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h05 : v0 < v5) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h15 : v1 < v5) (h23 : v2 < v3) (h24 : v2 < v4) (h25 : v2 < v5) (h34 : v3 < v4) (h35 : v3 < v5) (h45 : v4 < v5) :
    (Atom.mk [] (edge v1 v3 h13) (edge v2 v4 h24) [(edge v0 v5 h05)] h34).row - (Atom.mk [(edge v1 v3 h13)] (edge v2 v4 h24) (edge v0 v5 h05) [] h45).row ∈
      below [(edge v1 v3 h13), (edge v2 v4 h24), (edge v0 v5 h05)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v1 v3 h13) (edge v0 v5 h05) [(edge v2 v4 h24)] h35)),
     (-1, (Atom.mk [(edge v2 v4 h24)] (edge v1 v3 h13) (edge v0 v5 h05) [] h35)),
     (-1, (Atom.mk [] (edge v2 v4 h24) (edge v0 v5 h05) [(edge v1 v3 h13)] h45)),
     (1, (Atom.mk [(edge v0 v5 h05)] (edge v1 v3 h13) (edge v2 v4 h24) [] h34))]
    []
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h45,
      lt3_first h34,
      lt3_first h34,
      lt3_first h35,
      by simp⟩
  · simp
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h05.ne, h05.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h15.ne, h15.ne', h23.ne, h23.ne', h24.ne, h24.ne', h25.ne, h25.ne', h34.ne, h34.ne', h35.ne, h35.ne', h45.ne, h45.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap39 {n : ℕ} (v0 v1 v2 v3 v4 v5 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h05 : v0 < v5) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h15 : v1 < v5) (h23 : v2 < v3) (h24 : v2 < v4) (h25 : v2 < v5) (h34 : v3 < v4) (h35 : v3 < v5) (h45 : v4 < v5) :
    (Atom.mk [] (edge v2 v3 h23) (edge v0 v4 h04) [(edge v1 v5 h15)] h34).row - (Atom.mk [(edge v2 v3 h23)] (edge v0 v4 h04) (edge v1 v5 h15) [] h45).row ∈
      below [(edge v2 v3 h23), (edge v0 v4 h04), (edge v1 v5 h15)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v2 v3 h23) (edge v1 v5 h15) [(edge v0 v4 h04)] h35)),
     (-1, (Atom.mk [(edge v0 v4 h04)] (edge v2 v3 h23) (edge v1 v5 h15) [] h35)),
     (-1, (Atom.mk [] (edge v0 v4 h04) (edge v1 v5 h15) [(edge v2 v3 h23)] h45)),
     (1, (Atom.mk [(edge v1 v5 h15)] (edge v2 v3 h23) (edge v0 v4 h04) [] h34))]
    []
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h45,
      lt3_first h34,
      lt3_first h34,
      lt3_first h35,
      by simp⟩
  · simp
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h05.ne, h05.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h15.ne, h15.ne', h23.ne, h23.ne', h24.ne, h24.ne', h25.ne, h25.ne', h34.ne, h34.ne', h35.ne, h35.ne', h45.ne, h45.ne'] <;> noncomm_ring

set_option maxHeartbeats 1500000 in
theorem overlap40 {n : ℕ} (v0 v1 v2 v3 v4 v5 : Fin (n+1))
    (h01 : v0 < v1) (h02 : v0 < v2) (h03 : v0 < v3) (h04 : v0 < v4) (h05 : v0 < v5) (h12 : v1 < v2) (h13 : v1 < v3) (h14 : v1 < v4) (h15 : v1 < v5) (h23 : v2 < v3) (h24 : v2 < v4) (h25 : v2 < v5) (h34 : v3 < v4) (h35 : v3 < v5) (h45 : v4 < v5) :
    (Atom.mk [] (edge v2 v3 h23) (edge v1 v4 h14) [(edge v0 v5 h05)] h34).row - (Atom.mk [(edge v2 v3 h23)] (edge v1 v4 h14) (edge v0 v5 h05) [] h45).row ∈
      below [(edge v2 v3 h23), (edge v1 v4 h14), (edge v0 v5 h05)] := by
  apply cubic_cert
    [(1, (Atom.mk [] (edge v2 v3 h23) (edge v0 v5 h05) [(edge v1 v4 h14)] h35)),
     (-1, (Atom.mk [(edge v1 v4 h14)] (edge v2 v3 h23) (edge v0 v5 h05) [] h35)),
     (-1, (Atom.mk [] (edge v1 v4 h14) (edge v0 v5 h05) [(edge v2 v3 h23)] h45)),
     (1, (Atom.mk [(edge v0 v5 h05)] (edge v2 v3 h23) (edge v1 v4 h14) [] h34))]
    []
  · simp only [List.forall_mem_cons, Atom.head, List.cons_append, List.nil_append]
    exact ⟨lt3_second h45,
      lt3_first h34,
      lt3_first h34,
      lt3_first h35,
      by simp⟩
  · simp
  · apply Prod.ext <;>
      simp [Atom.row, Atom.value, Atom.head, Atom.rest, tail, extra, label, leftMate, rightMate,
        eval, neg_one_zsmul, word_cons, OMA.S_arxiv_2603_22694.comm, quad, separated, aF, aA, edge, mul_assoc,
        h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
        h01.ne, h01.ne', h02.ne, h02.ne', h03.ne, h03.ne', h04.ne, h04.ne', h05.ne, h05.ne', h12.ne, h12.ne', h13.ne, h13.ne', h14.ne, h14.ne', h15.ne, h15.ne', h23.ne, h23.ne', h24.ne, h24.ne', h25.ne, h25.ne', h34.ne, h34.ne', h35.ne, h35.ne', h45.ne, h45.ne'] <;> noncomm_ring

set_option maxHeartbeats 3000000 in
theorem all_cubic (n : ℕ) : Cubic n := by
  intro a b c hab hbc
  rcases a with ⟨⟨v0,v1⟩,ha⟩
  rcases b with ⟨⟨v2,v3⟩,hb⟩
  rcases c with ⟨⟨v4,v5⟩,hc⟩
  change v0 < v1 at ha
  change v2 < v3 at hb
  change v4 < v5 at hc
  change v1 < v3 at hab
  change v3 < v5 at hbc
  rcases lt_trichotomy v1 v4 with h14 | h14 | h14
  · rcases lt_trichotomy v3 v4 with h34 | h34 | h34
    · rcases lt_trichotomy v0 v2 with h02 | h02 | h02
      · rcases lt_trichotomy v1 v2 with h12 | h12 | h12
        · exact overlap26 v0 v1 v2 v3 v4 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · have eq2 : v2 = v1 := by omega
          subst v2
          exact overlap7 v0 v1 v3 v4 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact overlap29 v0 v2 v1 v3 v4 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · have eq2 : v2 = v0 := by omega
        subst v2
        exact overlap6 v0 v1 v3 v4 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact overlap32 v2 v0 v1 v3 v4 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rcases lt_trichotomy v0 v2 with h02 | h02 | h02
      · rcases lt_trichotomy v1 v2 with h12 | h12 | h12
        · have eq4 : v4 = v3 := by omega
          subst v4
          exact overlap13 v0 v1 v2 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · have eq2 : v2 = v1 := by omega
          subst v2
          have eq4 : v4 = v3 := by omega
          subst v4
          exact overlap5 v0 v1 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · have eq4 : v4 = v3 := by omega
          subst v4
          exact overlap18 v0 v2 v1 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · have eq2 : v2 = v0 := by omega
        subst v2
        have eq4 : v4 = v3 := by omega
        subst v4
        exact overlap2 v0 v1 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · have eq4 : v4 = v3 := by omega
        subst v4
        exact overlap23 v2 v0 v1 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rcases lt_trichotomy v1 v2 with h12 | h12 | h12
      · rcases lt_trichotomy v2 v4 with h24 | h24 | h24
        · exact overlap27 v0 v1 v2 v4 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · have eq4 : v4 = v2 := by omega
          subst v4
          exact overlap12 v0 v1 v2 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact overlap28 v0 v1 v4 v2 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · have eq2 : v2 = v1 := by omega
        subst v2
        exact overlap9 v0 v1 v4 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · rcases lt_trichotomy v0 v2 with h02 | h02 | h02
        · exact overlap30 v0 v2 v1 v4 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · have eq2 : v2 = v0 := by omega
          subst v2
          exact overlap8 v0 v1 v4 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact overlap33 v2 v0 v1 v4 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rcases lt_trichotomy v0 v2 with h02 | h02 | h02
    · rcases lt_trichotomy v1 v2 with h12 | h12 | h12
      · have eq4 : v4 = v1 := by omega
        subst v4
        exact overlap11 v0 v1 v2 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · have eq2 : v2 = v1 := by omega
        subst v2
        have eq4 : v4 = v1 := by omega
        subst v4
        exact overlap4 v0 v1 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · have eq4 : v4 = v1 := by omega
        subst v4
        exact overlap17 v0 v2 v1 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · have eq2 : v2 = v0 := by omega
      subst v2
      have eq4 : v4 = v1 := by omega
      subst v4
      exact overlap1 v0 v1 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · have eq4 : v4 = v1 := by omega
      subst v4
      exact overlap22 v2 v0 v1 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rcases lt_trichotomy v0 v4 with h04 | h04 | h04
    · rcases lt_trichotomy v2 v4 with h24 | h24 | h24
      · rcases lt_trichotomy v0 v2 with h02 | h02 | h02
        · exact overlap35 v0 v2 v4 v1 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · have eq2 : v2 = v0 := by omega
          subst v2
          exact overlap14 v0 v4 v1 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact overlap37 v2 v0 v4 v1 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · have eq4 : v4 = v2 := by omega
        subst v4
        exact overlap16 v0 v2 v1 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · rcases lt_trichotomy v1 v2 with h12 | h12 | h12
        · exact overlap31 v0 v4 v1 v2 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · have eq2 : v2 = v1 := by omega
          subst v2
          exact overlap19 v0 v4 v1 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact overlap36 v0 v4 v2 v1 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rcases lt_trichotomy v0 v2 with h02 | h02 | h02
      · rcases lt_trichotomy v1 v2 with h12 | h12 | h12
        · have eq4 : v4 = v0 := by omega
          subst v4
          exact overlap10 v0 v1 v2 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · have eq2 : v2 = v1 := by omega
          subst v2
          have eq4 : v4 = v0 := by omega
          subst v4
          exact overlap3 v0 v1 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · have eq4 : v4 = v0 := by omega
          subst v4
          exact overlap15 v0 v2 v1 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · have eq2 : v2 = v0 := by omega
        subst v2
        have eq4 : v4 = v0 := by omega
        subst v4
        exact overlap0 v0 v1 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · have eq4 : v4 = v0 := by omega
        subst v4
        exact overlap21 v2 v0 v1 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rcases lt_trichotomy v0 v2 with h02 | h02 | h02
      · rcases lt_trichotomy v1 v2 with h12 | h12 | h12
        · exact overlap34 v4 v0 v1 v2 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · have eq2 : v2 = v1 := by omega
          subst v2
          exact overlap25 v4 v0 v1 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact overlap38 v4 v0 v2 v1 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · have eq2 : v2 = v0 := by omega
        subst v2
        exact overlap24 v4 v0 v1 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · rcases lt_trichotomy v2 v4 with h24 | h24 | h24
        · exact overlap39 v2 v4 v0 v1 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · have eq4 : v4 = v2 := by omega
          subst v4
          exact overlap20 v2 v0 v1 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact overlap40 v4 v2 v0 v1 v3 v5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end DK

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_22694.main := by
  intro n x hx hbdry
  exact DK.exact_presentation (DK.all_cubic n) hx hbdry
