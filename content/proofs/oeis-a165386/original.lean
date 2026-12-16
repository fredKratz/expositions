import OMAStatements.S_oeis_a165386
import Mathlib

/-! STATUS: NEW

A finite transfer proof of R. H. Hardin's empirical A165386 recurrence and
Colin Barker's generating function and closed form. Each colouring is checked
using the connectivity of five retained cells, the two fixed left corners
and the three cells in the current layer. A monochromatic component that
loses its final representative cannot extend to a valid colouring. Finite
transition checks and an induction on the remaining number of columns yield
the recurrence for the count in the source statement.
-/

namespace Slanted
abbrev Row := Fin 3 → Fin 4
abbrev Slot := Fin 2 ⊕ Fin 3
abbrev Expanded := Slot ⊕ Fin 3
def keep : Slot → Expanded := Sum.elim (fun a => Sum.inl (.inl a)) Sum.inr
def initialRow (c : Fin 4) : Row := ![0,c,2]
def initialIndex : Slot → Fin 3 := Sum.elim (fun j => if j=0 then 0 else 2) id
def root : Fin 4 → Slot := ![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 2]
def wire (old new : Row) : Slot → Fin 3 → Prop
  | .inl _, _ => False
  | .inr i, j => (i=j ∨ i.val=j.val+1) ∧ old i = new j

def small (repr : Slot → ℕ) (x y : Row) : Expanded → Expanded → Prop
  | .inl i, .inl j => repr i = repr j
  | .inl i, .inr j => wire x y i j
  | _, _ => False

structure Automaton (S : Type) where
  row : S → Row
  repr : S → Slot → ℕ
  initial : Fin 4 → S
  next : S → Row → Option S
  initialRow : ∀ c, row (initial c) = Slanted.initialRow c
  initialEq : ∀ c i j, repr (initial c) i = repr (initial c) j ↔ initialIndex i = initialIndex j
  none_iff : ∀ s y, next s y = none ↔
    ¬ (∀ z, ∃ i, Relation.EqvGen (small (repr s) (row s) y) z (keep i))
  some_row : ∀ s y t, next s y = some t → row t = y
  some_eq : ∀ s y t, next s y = some t → ∀ i j,
    repr t i = repr t j ↔ Relation.EqvGen (small (repr s) (row s) y) (keep i) (keep j)

def accepts {S : Type} (A : Automaton S) (s : S) : Prop :=
  A.row s 0 = 1 ∧ A.row s 2 = 3 ∧ ∀ i, A.repr s (.inr i) = A.repr s (root (A.row s i))

noncomputable def ways {S : Type} (A : Automaton S) : ℕ → S → ℕ
  | 0,s => by classical exact if accepts A s then 1 else 0
  | h+1,s => ∑ y : Row, ((A.next s y).map (ways A h)).getD 0
end Slanted

namespace StripGlue
open Relation
variable {V I J K : Type*}

def grow (old : V → V → Prop) (front : I → V) (wire : I → J → Prop) : V ⊕ J → V ⊕ J → Prop
  | .inl x, .inl y => old x y
  | .inl x, .inr y => ∃ i, front i = x ∧ wire i y
  | _, _ => False

def inc (front : I → V) : I ⊕ J → V ⊕ J := Sum.map front id

def compact (old : V → V → Prop) (front : I → V) (wire : I → J → Prop) :=
  grow (fun i j => EqvGen old (front i) (front j)) id wire

def Covers {A B : Type*} (r : A → A → Prop) (t : B → A) := ∀ x, ∃ b, EqvGen r x (t b)

variable (old : V → V → Prop) (front : I → V) (wire : I → J → Prop)

private theorem liftPath {A B : Type*} {r : A → A → Prop} {s : B → B → Prop}
    (f : A → B) (step : ∀ x y, r x y → EqvGen s (f x) (f y))
    {x y : A} (h : EqvGen r x y) : EqvGen s (f x) (f y) := by
  induction h with
  | rel x y h => exact step x y h
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

private theorem liftOld {x y : V} (h : EqvGen old x y) : EqvGen (grow old front wire) (.inl x) (.inl y) :=
  liftPath Sum.inl (fun _ _ e => .rel _ _ e) h

private def visible (s : I ⊕ J) : V ⊕ J → Prop
  | .inl x => ∃ i, EqvGen old x (front i) ∧ EqvGen (compact old front wire) s (.inl i)
  | .inr y => EqvGen (compact old front wire) s (.inr y)

private theorem at_interface (s x : I ⊕ J) :
    visible old front wire s (inc front x) ↔ EqvGen (compact old front wire) s x := by
  cases x with
  | inr => rfl
  | inl i =>
    constructor
    · rintro ⟨j,h,p⟩
      exact .trans _ _ _ p (.rel _ _ (.symm _ _ h : EqvGen old (front j) (front i)))
    · intro p; exact ⟨i,.refl _,p⟩

private theorem follows (s : I ⊕ J) {x y : V ⊕ J} (h : EqvGen (grow old front wire) x y) :
    visible old front wire s x ↔ visible old front wire s y := by
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  | rel x y h =>
    cases x with
    | inr => cases y <;> contradiction
    | inl v =>
      cases y with
      | inl w =>
        constructor
        · rintro ⟨i,p,q⟩; exact ⟨i,.trans _ _ _ (.symm _ _ (.rel _ _ h)) p,q⟩
        · rintro ⟨i,p,q⟩; exact ⟨i,.trans _ _ _ (.rel _ _ h) p,q⟩
      | inr w =>
        obtain ⟨i,rfl,e⟩ := h
        have q : EqvGen (compact old front wire) (.inl i) (.inr w) := .rel _ _ ⟨i,rfl,e⟩
        change visible old front wire s (inc front (Sum.inl i)) ↔ EqvGen (compact old front wire) s (.inr w)
        rw [at_interface]
        exact ⟨fun p => .trans _ _ _ p q,fun p => .trans _ _ _ p (.symm _ _ q)⟩

theorem projected (x y : I ⊕ J) :
    EqvGen (grow old front wire) (inc front x) (inc front y) ↔ EqvGen (compact old front wire) x y := by
  constructor
  · intro h
    exact (at_interface _ _ _ _ _).mp ((follows _ _ _ x h).mp ((at_interface _ _ _ _ _).mpr (.refl _)))
  · apply liftPath
    intro a b e
    cases a with
    | inr => cases b <;> contradiction
    | inl i =>
      cases b with
      | inl j => exact liftOld _ _ _ e
      | inr j =>
        obtain ⟨k,hk,h⟩ := e
        change k=i at hk
        exact .rel _ _ ⟨k,congrArg front hk,h⟩

theorem covered (keep : K → I ⊕ J) : Covers (grow old front wire) (inc front ∘ keep) ↔ Covers old front ∧ Covers (compact old front wire) keep := by
  constructor
  · intro h
    constructor
    · intro v
      obtain ⟨k,p⟩ := h (.inl v)
      have h₁ := (at_interface old front wire (keep k) (keep k)).mpr (.refl _)
      obtain ⟨i,q,_⟩ := (follows old front wire (keep k) p).mpr h₁
      exact ⟨i,q⟩
    · intro x
      obtain ⟨k,p⟩ := h (inc front x)
      exact ⟨k,(projected _ _ _ _ _).mp p⟩
  · rintro ⟨a,b⟩ (v|j)
    · obtain ⟨i,p⟩ := a v
      obtain ⟨k,q⟩ := b (.inl i)
      exact ⟨k,.trans _ _ _ (liftOld _ _ _ p) ((projected _ _ _ _ _).mpr q)⟩
    · obtain ⟨k,q⟩ := b (.inr j)
      exact ⟨k,(projected _ _ _ _ _).mpr q⟩
end StripGlue


namespace Slanted
open Relation
abbrev Cell (n : ℕ) := Fin 3 × Fin n
abbrev Board (n : ℕ) := Fin n → Row

def cellColor {n} (w : Board n) (p : Cell n) := w p.2 p.1

def edge {n} (w : Board n) (p q : Cell n) : Prop :=
  p.2.val+1=q.2.val ∧ (p.1=q.1 ∨ p.1.val=q.1.val+1) ∧ cellColor w p = cellColor w q

def leftRow (i : Fin 2) : Fin 3 := if i=0 then 0 else 2
def front (n : ℕ) : Slot → Cell (n+1) :=
  Sum.elim (fun i => (leftRow i,0)) (fun j => (j,Fin.last n))
def snoc {n} (w : Board n) (y : Row) : Board (n+1) := Fin.lastCases y w

def boardGrow (n : ℕ) : Cell n ⊕ Fin 3 ≃ Cell (n+1) where
  toFun := Sum.elim (fun p => (p.1,p.2.castSucc)) (fun j => (j,Fin.last n))
  invFun p := Fin.lastCases (.inr p.1) (fun j => .inl (p.1,j)) p.2
  left_inv z := by cases z with
                   | inl p => simp
                   | inr i => simp
  right_inv p := by
    obtain ⟨r,c⟩ := p
    induction c using Fin.lastCases <;> simp

theorem grow_front (n) (i : Slot) :
    boardGrow (n+1) (StripGlue.inc (front n) (keep i)) = front (n+1) i := by
  cases i <;> rfl

theorem wire_grow {n} (w : Board (n+1)) (y : Row) (p q : Cell (n+1) ⊕ Fin 3) :
    StripGlue.grow (edge w) (front n) (wire (w (Fin.last n)) y) p q ↔
      edge (snoc w y) (boardGrow _ p) (boardGrow _ q) := by
  cases p with
  | inl p =>
    cases q with
    | inl q => simp [StripGlue.grow,edge,boardGrow,cellColor,snoc]
    | inr j =>
      change (∃ i, front n i = p ∧ wire (w (Fin.last n)) y i j) ↔ _
      simp only [edge,boardGrow,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr,
        Fin.val_castSucc,Fin.val_last,cellColor,snoc,Fin.lastCases_castSucc,Fin.lastCases_last]
      constructor
      · rintro ⟨i,hi,h⟩; rcases i with a|i
        · cases h
        · subst p; exact ⟨rfl,h⟩
      · rintro ⟨e,b,c⟩
        have T : p.2 = Fin.last n := Fin.ext (by simp;omega)
        refine ⟨.inr p.1,Prod.ext rfl T.symm,b,?_⟩
        simpa only [T] using c
  | inr i =>
    cases q with
    | inl q => simp [StripGlue.grow,edge,boardGrow]; omega
    | inr j => simp [StripGlue.grow,edge,boardGrow]

private theorem reach_map {X Y : Type*} {r : X → X → Prop} {s : Y → Y → Prop} (f : X → Y)
    (h : ∀ x y, r x y → s (f x) (f y)) {x y} (p : EqvGen r x y) : EqvGen s (f x) (f y) := by
  induction p with
  | rel x y a => exact .rel _ _ (h _ _ a)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem reach_grow {n} (w : Board (n+1)) (y : Row) (p q) :
    EqvGen (edge (snoc w y)) (boardGrow _ p) (boardGrow _ q) ↔
      EqvGen (StripGlue.grow (edge w) (front n) (wire (w (Fin.last n)) y)) p q := by
  constructor
  · intro h
    have h' := reach_map (boardGrow (n+1)).symm (r := edge (snoc w y)) (s := StripGlue.grow _ _ _) (fun x z e =>
      (wire_grow w y _ _).mpr (by simpa using e)) h
    simpa using h'
  · exact reach_map _ (fun p q => (wire_grow w y p q).mp)

def cmp {n} (w : Board (n+1)) (y : Row) :=
  StripGlue.compact (edge w) (front n) (wire (w (Fin.last n)) y)

theorem canonical_proj {n} (w : Board (n+1)) (y : Row) (i j : Slot) :
    EqvGen (edge (snoc w y)) (front (n+1) i) (front (n+1) j) ↔ EqvGen (cmp w y) (keep i) (keep j) := by
  rw [←grow_front,←grow_front,reach_grow]
  exact StripGlue.projected _ _ _ _ _

theorem canonical_cover {n} (w : Board (n+1)) (y : Row) :
    StripGlue.Covers (edge (snoc w y)) (front (n+1)) ↔
      StripGlue.Covers (edge w) (front n) ∧ StripGlue.Covers (cmp w y) keep := by
  unfold cmp
  rw [←StripGlue.covered (edge w) (front n) (wire (w (Fin.last n)) y) keep]
  constructor
  · intro h p; obtain ⟨j,hj⟩ := h (boardGrow _ p)
    exact ⟨j,(reach_grow w y p _).mp (by simpa only [Function.comp_apply,grow_front] using hj)⟩
  · intro h p; obtain ⟨j,hj⟩ := h ((boardGrow _).symm p)
    exact ⟨j,by simpa only [Function.comp_apply,grow_front,Equiv.apply_symm_apply] using (reach_grow w y _ _).mpr hj⟩

theorem small_eq {S : Type} (A : Automaton S) {n} (w : Board (n+1)) (y : Row) (s : S)
    (hr : A.row s = w (Fin.last n))
    (hs : ∀ i j, A.repr s i = A.repr s j ↔ EqvGen (edge w) (front n i) (front n j)) :
    small (A.repr s) (A.row s) y = cmp w y := by
  funext a b; apply propext
  rcases a with a|a <;> rcases b with b|b
  · exact hs a b
  · simp [small,cmp,StripGlue.compact,StripGlue.grow,hr]
  · rfl
  · rfl

end Slanted


namespace Slanted
open Relation OMA.S_oeis_a165386

private theorem oriented {n} (p q : Cell n) :
    Adj p q ↔ (p.2.val+1=q.2.val ∧ (p.1=q.1 ∨ p.1.val=q.1.val+1)) ∨
      (q.2.val+1=p.2.val ∧ (q.1=p.1 ∨ q.1.val=p.1.val+1)) := by
  let u := (p.1.val : ℤ)-q.1.val
  let v := ((p.1.val : ℤ)+p.2.val)-((q.1.val : ℤ)+q.2.val)
  have hu := @Int.natAbs_eq_iff u u.natAbs |>.mp rfl
  have hv := @Int.natAbs_eq_iff v v.natAbs |>.mp rfl
  simp only [Adj,Fin.ext_iff]
  dsimp [u,v] at hu hv
  omega

private theorem adj_sym {n} {p q : Cell n} (h : Adj p q) : Adj q p := (oriented q p).mpr ((oriented p q).mp h).symm

private theorem color_eq {n} (w : Board n) {p q} (h : EqvGen (edge w) p q) :
    cellColor w p = cellColor w q := by
  induction h with
  | rel _ _ h => exact h.2.2
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem class_iff {n} (w : Board n) :
    (∀ c, ClassConnected (cellColor w) c) ↔
      ∀ p q, cellColor w p = cellColor w q → EqvGen (edge w) p q := by
  constructor
  · intro h p q he
    have t := h _ p q rfl he.symm
    induction t with
    | refl => exact .refl _
    | tail h e ih =>
      obtain ⟨adj,cx,cy⟩ := e
      have eq := cx.trans cy.symm
      apply EqvGen.trans _ _ _ (ih cx.symm)
      rcases (oriented _ _).mp adj with v|v
      · exact .rel _ _ ⟨v.1,v.2,eq⟩
      · exact .symm _ _ (.rel _ _ ⟨v.1,v.2,eq.symm⟩)
  · intro h c p q hp hq
    let r : Cell n → Cell n → Prop := fun x y => Adj x y ∧ cellColor w x=c ∧ cellColor w y=c
    let _ : Std.Symm r := ⟨fun _ _ e => ⟨adj_sym e.1,e.2.2,e.2.1⟩⟩
    have imp {x y} (p : EqvGen (edge w) x y) : cellColor w x = c → ReflTransGen r x y := by
      induction p with
      | rel x y e =>
        intro eq
        exact .single ⟨(oriented x y).mpr (.inl ⟨e.1,e.2.1⟩),eq,e.2.2.symm.trans eq⟩
      | refl => exact fun _ => .refl
      | symm x y e ih =>
        intro eq
        exact ReflTransGen.stdSymm.symm _ _ (ih ((color_eq w e).trans eq))
      | trans x y z e _ ih₁ ih₂ =>
        intro eq
        exact (ih₁ eq).trans (ih₂ ((color_eq w e).symm.trans eq))
    exact imp (h _ _ (hp.trans hq.symm)) hp

def leftOK {n} (w : Board (n+1)) : Prop := w 0 0=0 ∧ w 0 2=2
def rightOK {n} (w : Board (n+1)) : Prop := w (Fin.last n) 0=1 ∧ w (Fin.last n) 2=3

private theorem corners_iff {n} (w : Board (n+1)) :
    CornersOK (cellColor w) ↔ leftOK w ∧ rightOK w := by
  constructor
  · intro h
    exact ⟨⟨(h (0,0)).1 rfl rfl,(h (2,0)).2.2.1 rfl rfl⟩,
      (h (0,Fin.last n)).2.1 rfl rfl,(h (2,Fin.last n)).2.2.2 rfl rfl⟩
  · rintro ⟨⟨aa,bb⟩,cc,dd⟩ ⟨r,k⟩
    have z (v : k.val=0) : k=0 := Fin.ext v
    have t (v : k.val=(n+1)-1) : k=Fin.last n := Fin.ext (by simpa using v)
    exact ⟨fun e v => by dsimp at e; subst r; simpa [cellColor,z v] using aa,
      fun e v => by dsimp at e; subst r; simpa [cellColor,t v] using cc,
      fun e v => by dsimp at e; subst r; simpa [cellColor,z v] using bb,
      fun e v => by dsimp at e; subst r; simpa [cellColor,t v] using dd⟩

private theorem rootColor {n} (w : Board (n+1)) (l : leftOK w) (r : rightOK w) (c : Fin 4) :
    cellColor w (front n (root c)) = c := by fin_cases c <;> first | exact l.1 | exact r.1 | exact l.2 | exact r.2

theorem canonical_final {n} (w : Board (n+1)) :
    IsCounted (cellColor w) ↔ leftOK w ∧ StripGlue.Covers (edge w) (front n) ∧ rightOK w ∧
      ∀ i, EqvGen (edge w) (front n (.inr i)) (front n (root (w (Fin.last n) i))) := by
  rw [IsCounted,corners_iff,class_iff]
  constructor
  · rintro ⟨h,l,r⟩
    refine ⟨l,fun p => ⟨root (cellColor w p), h _ _ (rootColor w l r _).symm⟩,r,?_⟩
    intro i; exact h _ _ (rootColor w l r _).symm
  · rintro ⟨l,cover,r,s⟩
    have towards (p : Cell (n+1)) : EqvGen (edge w) p (front n (root (cellColor w p))) := by
      obtain ⟨i,path⟩ := cover p
      rw [color_eq w path]
      apply EqvGen.trans _ _ _ path
      cases i with
      | inr j => exact s j
      | inl j =>
        fin_cases j
        · change EqvGen _ (front n (.inl 0)) (front n (root (w 0 0)))
          rw [l.1]; exact .refl _
        · change EqvGen _ (front n (.inl 1)) (front n (root (w 0 2)))
          rw [l.2]; exact .refl _
    refine ⟨fun p q h => ?_,l,r⟩
    exact .trans _ _ _ (towards p) (by rw [h]; exact .symm _ _ (towards q))
end Slanted


namespace Slanted

def first {S : Type} (A : Automaton S) (x : Row) : Option S :=
  if x 0=0 ∧ x 2=2 then some (A.initial (x 1)) else none

def update {S : Type} (A : Automaton S) (s : Option S) (y : Row) := s.bind (fun t => A.next t y)

def runList {S : Type} (A : Automaton S) : List Row → Option S
  | [] => none
  | x::xs => xs.foldl (update A) (first A x)

def accepted {S : Type} (A : Automaton S) (rows : List Row) : Prop :=
  ∃ s, runList A rows = some s ∧ accepts A s

theorem run_snoc {S : Type} (A : Automaton S) {xs : List Row} (hne : xs ≠ []) (y : Row) :
    runList A (xs ++ [y]) = update A (runList A xs) y := by
  cases xs with
  | nil => contradiction
  | cons x xs => simp [runList,List.foldl_append]
end Slanted

namespace Slanted
open Relation

private def Matches {S : Type} (A : Automaton S) {n} (w : Board (n+1)) : Option S → Prop
  | none => ¬(leftOK w ∧ StripGlue.Covers (edge w) (front n))
  | some s => leftOK w ∧ StripGlue.Covers (edge w) (front n) ∧
    A.row s = w (Fin.last n) ∧
    ∀ i j, A.repr s i = A.repr s j ↔ EqvGen (edge w) (front n i) (front n j)

private theorem base_reach (w : Board 1) (p q : Cell 1) : EqvGen (edge w) p q ↔ p=q := by
  constructor
  · intro e; induction e with
    | rel x y h => obtain ⟨e,_,_⟩ := h; omega
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h k => exact h.trans k
  · rintro rfl; exact .refl _

private theorem front_base (i : Slot) : front 0 i = (initialIndex i,0) := by
  cases i <;> rfl

private theorem base_match {S : Type} (A : Automaton S) (w : Board 1) :
    Matches A w (first A (w 0)) := by
  unfold first
  split_ifs with h
  · have eq : initialRow (w 0 1) = w 0 := by
      funext i; fin_cases i <;> first | exact h.1.symm | rfl | exact h.2.symm
    refine ⟨h,fun p => ⟨.inr p.1, (base_reach w _ _).mpr (Prod.ext rfl (Fin.ext (by change p.2.val = 0; omega)))⟩,
      (A.initialRow _).trans eq,?_⟩
    intro i j
    rw [A.initialEq,base_reach,front_base,front_base,Prod.mk.injEq]; simp
  · exact fun z => h z.1

private theorem left_snoc {n} (w : Board (n+1)) (y : Row) : leftOK (snoc w y) ↔ leftOK w := by
  unfold leftOK
  have h : snoc w y 0 = w 0 := by
    exact @Fin.lastCases_castSucc (n+1) (fun _ => Row) y w 0
  rw [h]

private theorem next_match {S : Type} (A : Automaton S) {n} (w : Board (n+1)) (y : Row) {o : Option S}
    (H : Matches A w o) : Matches A (snoc w y) (update A o y) := by
  cases o with
  | none =>
    change ¬(leftOK (snoc w y) ∧ _) 
    rw [left_snoc,canonical_cover]
    exact fun p => H ⟨p.1,p.2.1⟩
  | some s =>
    obtain ⟨l,c,r,e⟩ := H
    have sc := small_eq A w y s r e
    change Matches A (snoc w y) (A.next s y)
    cases h : A.next s y with
    | none =>
      change ¬ (leftOK (snoc w y) ∧ _)
      rw [canonical_cover]
      have z := (A.none_iff s y).mp h
      rw [sc] at z
      exact fun t => z t.2.2
    | some t =>
      have ok : StripGlue.Covers (cmp w y) keep := by
        by_contra! hw
        have z : A.next s y = none := (A.none_iff s y).mpr (by rwa [sc])
        simp [h] at z
      refine ⟨(left_snoc w y).mpr l,(canonical_cover w y).mpr ⟨c,ok⟩,?_,?_⟩
      · simpa [snoc] using A.some_row _ _ _ h
      · intro i j
        rw [A.some_eq s y t h,sc,canonical_proj]

theorem accepted_iff {S : Type} (A : Automaton S) {n} (w : Board (n+1)) :
    accepted A (List.ofFn w) ↔ OMA.S_oeis_a165386.IsCounted (cellColor w) := by
  have result (n : ℕ) (w : Board (n+1)) : Matches A w (runList A (List.ofFn w)) := by
    induction n with
    | zero =>
      simpa only [List.ofFn_succ,List.ofFn_zero,runList,List.foldl_nil] using base_match A w
    | succ n ih =>
      let x : Board (n+1) := fun j => w j.castSucc
      let y := w (Fin.last (n+1))
      have e : w = snoc x y := by
        funext j
        induction j using Fin.lastCases <;> simp [snoc,x,y]
      have pl : List.ofFn w = List.ofFn x ++ [y] := (List.ofFn_succ' w).trans (List.concat_eq_append ..)
      have ne : List.ofFn x ≠ [] := by intro z; have := congrArg List.length z; simp at this
      rw [pl,run_snoc A ne,e]
      exact next_match A x y (ih x)
  have H := result n w
  rw [canonical_final]
  unfold accepted
  cases e : runList A (List.ofFn w) with
  | none =>
    rw [e] at H; change ¬(_ ∧ _) at H
    constructor
    · rintro ⟨s,hs,_⟩; contradiction
    · intro z; exact (H ⟨z.1,z.2.1⟩).elim
  | some s =>
    rw [e] at H
    obtain ⟨l,c,r,h⟩ := H
    simp only [Option.some.injEq,exists_eq_left']
    simp only [accepts,r,rightOK,l,c,true_and]
    rw [and_assoc]
    exact and_congr_right (fun _ => and_congr_right (fun _ => forall_congr' (fun i => h _ _)))

end Slanted


namespace Slanted
open OMA.S_oeis_a165386

private theorem sum_cons (n : ℕ) (f : List Row → ℕ) :
    ∑ w : Board (n+1), f (List.ofFn w) =
      ∑ x : Row, ∑ v : Board n, f (x :: List.ofFn v) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Row)
  calc
    _ = ∑ p : Row × Board n, f (List.ofFn (e p)) := by
      exact Fintype.sum_equiv e.symm _ _ (fun w => by simp)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro v _
      simp [List.ofFn_succ,e,Fin.consEquiv]

private noncomputable def value {S : Type} (A : Automaton S) (o : Option S) :=
  (o.map (ways A 0)).getD 0

private theorem completions {S : Type} (A : Automaton S) (n : ℕ) (o : Option S) :
    (∑ v : Board n, value A ((List.ofFn v).foldl (update A) o)) =
      (o.map (ways A n)).getD 0 := by
  induction n generalizing o with
  | zero => simp [value]
  | succ h ih =>
    rw [sum_cons h (fun l => value A (l.foldl (update A) o))]
    simp only [List.foldl_cons,ih]
    cases o with
    | none => simp [update]
    | some s => rfl

private theorem start_sum {S : Type} (A : Automaton S) (n : ℕ) :
    (∑ x : Row, ((first A x).map (ways A n)).getD 0) = ∑ c : Fin 4, ways A n (A.initial c) := by
  classical
  have v (x : Row) : ((first A x).map (ways A n)).getD 0 =
      if x 0=0 ∧ x 2=2 then ways A n (A.initial (x 1)) else 0 := by
    unfold first; split_ifs <;> rfl
  simp_rw [v]
  rw [←Finset.sum_filter]
  apply Finset.sum_nbij' (fun x => x 1) initialRow
  · simp
  · simp [initialRow]
  · intro x h
    obtain ⟨a,b⟩ : x 0=0 ∧ x 2=2 := by simpa using h
    funext i; fin_cases i <;> first | exact a.symm | rfl | exact b.symm
  · intro c _; rfl
  · intro x _; rfl

private theorem acceptance_value {S : Type} (A : Automaton S) (l : List Row) :
    (letI := Classical.propDecidable; if accepted A l then 1 else 0) = value A (runList A l) := by
  classical
  unfold accepted value
  cases e : runList A l with
  | none => simp
  | some s => simp [ways]

theorem source_ways {S : Type} (A : Automaton S) (n : ℕ) :
    a (n+1) = ∑ c : Fin 4, ways A n (A.initial c) := by
  classical
  let e : (Cell (n+1) → Fin 4) ≃ Board (n+1) :=
    { toFun := fun f j i => f (i,j), invFun := cellColor,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have H : a (n+1) = ∑ w : Board (n+1), (if accepted A (List.ofFn w) then 1 else 0) := by
    unfold a
    rw [Fintype.card_subtype, Finset.card_filter]
    apply Fintype.sum_equiv e
    intro f
    have ev := accepted_iff A (e f)
    change accepted A (List.ofFn (e f)) ↔ IsCounted f at ev
    by_cases p : IsCounted f
    · rw [if_pos p,if_pos (ev.mpr p)]
    · rw [if_neg p,if_neg (mt ev.mp p)]
  rw [H]
  simp_rw [acceptance_value]
  rw [sum_cons n (fun l => value A (runList A l))]
  simp only [runList,completions,start_sum]
end Slanted


namespace Slanted.Cert

abbrev State := Fin 238
def idxSlot : Slot → Fin 5 := Sum.elim (fun i => ⟨i.val,by omega⟩) (fun i => ⟨2+i.val,by omega⟩)
def idxExp : Expanded → Fin 8 :=
  Sum.elim (fun i => ⟨(idxSlot i).val,by have := (idxSlot i).isLt; omega⟩)
    (fun i => ⟨5+i.val,by omega⟩)
def encodeRow (x : Row) : Fin 64 := ⟨(x 0).val + 4*(x 1).val + 16*(x 2).val, by
  have := (x 0).isLt; have := (x 1).isLt; have := (x 2).isLt; omega⟩
def rowDigit (n i : ℕ) := (n >>> (2*i)) % 4
def partDigit (n i : ℕ) := (n >>> (3*i)) % 8
def codeRow (n : Fin 64) : Row := fun i => ⟨rowDigit n.val i.val, Nat.mod_lt _ (by decide)⟩
theorem encode_code (n : Fin 64) : encodeRow (codeRow n) = n := by
  revert n
  decide +kernel
theorem code_encode (x : Row) : codeRow (encodeRow x) = x := by
  funext i
  apply Fin.ext
  fin_cases i <;> simp [codeRow, rowDigit,encodeRow,Nat.shiftRight_eq_div_pow] <;> omega

def rowEquiv : Row ≃ Fin 64 := ⟨encodeRow,codeRow,code_encode,encode_code⟩
end Slanted.Cert


namespace Slanted.Cert
private def rowCodeData : ℕ := 0x30812e9a23eaa8a17a8006a820a338a08130810018ef7cfa69d6512abaa9a0facb1cea8a18da4914ca0813cb3cb38a2001c60c2308100245349141220bfbfebbeba65a20807b69968c3386ca2482c20400955841fefefebbaf6de7cb38fef8c3eaa68a8829558417db9d76a6599d655589143cbce34c32b2892089171851048800fef7cfeeb6cbfae78eeaa68ade75c7da6586f6d74de69649d65545ce34c3ca2482c61441f1c338a18234504c20400b28920
def rowCode (i : ℕ) := (rowCodeData >>> (6*i)) % 64
private def partCodeData : ℕ := 0x34406880d109a21344268809109221a4404880910d120a4434886890da2234434484d111a2234426884d10d221a44348849111a2134426884d10d221a4426884d109a21a4436886d10da2120406888d101a2034406888d101a2034406888d101a2034404086810102020436888d111a20b44328825105a22344468865111a2194446888d111a21b4416888d111a2234436888d111a21b44248869109121a24344828905121a2414486890d021a2434486890912234436886890d121a24344868909121a04340868109021a4424888d10da21b4446888d10da2234446886d111a2234424086810d02234416882110c22194412886510ca2084430882d111a2084430888d111a2234436888d111a21b4446888d111a21b4434086810902234446886110c22184400888d10c221844308801111a2234430886110c220044340840100021a4414886910d22194412886510ca2234416888d111a2112412484490892234416888d111a2234416888d111a2234416888d111a2194412886510ca21a4414886910d22234416888d111a2234416888d111a2234416888d111a21a0434086810882090422084410d021a04340840104021004200828105020a041408
def partCode (i : ℕ) := (partCodeData >>> (15*i)) % 32768
private def edgeBlockData : ℕ := 0xeeeeeeb2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeb3eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeedeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeedaeeeeeeeeeeeeeeeeeeeeeeeeeeeeeed9eeeeeeeeeeeeeeeeeeeeeeeeeeeeeed2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeea2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeea1eeeeeeeeeeeeeeeeeeeeeeeeeeeeeea3eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeebeeeeeeeeee39eeee7beeeeeeeeeeeeeeeeeeeeee9bea76b3c8eeeeee61eeeeee8deeeeeeee37eeee62eeeeeeeeeeeeeeeeeeeeeeee36eeee54eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee75eeee2deeeeeeeeeeeeeeee76eeeeeec6ee61e981a1eeee7feeeeeeeeeeeeee5ceeee2beeeeeeeeeeeeeeeeeeeeeeee4aeeee2aeeeeeeeeeeeeeeeeeeeeeeeeeedaeeeeeeeeee19eeeeeeeeeeb3eeeeeedeeeeeeea18de87fd5eeeeeeeeeeeeeed2eeeeeeeeee17eeeeeeeeeeeeeeeeeeddeeeeeeeeee16eeee413929b27beeeeee31eeeeee53eeeeee9b7976b3c3eeeeee61eeeeee52eeeeee3f3727ac62eeeeee2feeeeee51eeeeeee7c0bcedc2eeeeeec1eeeeee50eeeeeeee39eeee7bce75daee2deeeeee19eeee7cea76b3c8e6c6de61e95aa18de87fa7ee37eeee62cd5cd2ee2beeeeee17eeeeee36eeee54c94addee2aeeeeee16eeeeeeeeeeee7bce75daeeeeeeeeeeeeeeeeee79eeeec8e6c6deee5eeeeeee9eeeeeeeeeeeee62cd5cd2eeeeeeeeeeeeeeeeeeeeeeee54c94addeeeeeeeeeeeeeeeeee39eeee7bce75daee2deeeeee4eeeeeee79eeeec3e5bbd9ee5eeeeeee4deeeeee37eeee62cd5cd2ee2beeeeee4ceeeeeec0eeeec2e4baeceebdeeeeee4beeeeeeee29eeeeee75ee312d21a2eeee48eeeeee76eeeeeebbee615e81a1eeee47eeeeee27eeeeee5cee2f2b1fa3eeee46eeeeeebceeeeeebaeec1bde3ebeeee45eeee9aeeee7b3575daee90eeeeee89eeeeee99eeeeeeeeeeeeeeeeeeeeeeeeeeeeee91eeeeeeeeeeeeeeeeeeeeeeeeeeeeee8beeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeb2eeeeeeb0eeeeeea21d1915d6eeeeeeb1eeeeeeafeeeeeea41c1814e1eeeeeeaceeeeeeabeeeeeea31b1713d4eeeeeeaaeeeeeea9eeeeee9f1a1612e0eeeeeeeeeeeeeeeeeeeeeeee1d1915d6eeeeeeeeeeeeeeeeeeeeeeee8d9e7fd5eeeeeeeeeeeeeeeeeeeeeeee1b1713d4eeeeeeaaeeeeeeddeeeeee9f8c9d7ed3eeeeeeeeeeeeeeeeee90eeeeeeeeeeeeeeeeeeeeeeeeeeeeee8feeeeeeeeeeeeee91eeee62335cd2ee8eeeeeee87eeeeeeeeeeeeeeeeeeeeee8aeeeeeeeeeeeeeeeeeeeeeeeeeedaeeeeeeeeeeeeeeeeeeeeeeb3eeeeeedeeeeeeea1eeeeeea7eeeeeeeeeeeeeed2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeddeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeddeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee89eeeeeeeeeeeeeeeeeeeeeeeeeeeeee88eeeeeeeeeeeeeeeeeeeeeeeeeeeeee87eeeeee8beeee54324addee8aeeeeee86eeeeeeeeeeb2eeeeeeeeeeeeeeee1deeeeeeeeeeeeb3eeeeeeeeeeeeeeee8deeeeeeeeeeeeaceeeeeeeeeeeeeeee1beeeeee3e3626db54eeeeee2eeeeeee8ceeeeeeeeeeeeeeeeeeeedaeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeedaeeeeeeeeeeeeeeeeeeeeeeeeeeeeeedeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeed2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeddeeeeeeeeeeeeeeeeeeeeeeeeeeeeeedaeeeeeeeeee19eeeeeeeeeeeeeeeeeed9eeeeeeeeee9eeeeeeeeeeeeeeeeeeed2eeeeeeeeee17eeeeee36eeee54c94ad8ee2aeeeeee9deeeeeeeeeeeeeeeeeeeeeeeeeea2eeee15eeeeeeeeeeeeeeeeeeeeeeeea1eeee7feeeeeeeeeeeeeeeeeeeeeeeea3eeee13eeeeee26eeeeee4aee2e2a1ed7eeee7eeeeeeeeeb4eeeeeedaeeeeeea21d1915d6eeeeeeb3eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeedaeeeeeeeeeeeeeeeeeeeeeeb3eeeeeedeeeeeeea18d9e7fd5eeeeeeeeeeeeeed2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeddeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeea2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeea1eeeeeeeeeeeeeeaceeeeeed2eeeeeea01b1713d4eeeeeeeeeeeeeeeeeeeeee9feeeeeeeeeeeeeeb2eeeeeedaeeeeeea21d1915d6eeeeeeb3eeeeeed9eeeeeea18d9e7fd5eeeeeeaceeeeeed2eeeeeea31b1713d4553626db544f4ad82e2a49d78c9d7ed3eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeed2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee7aeeeed1ce75daee2deeeeee19eeeeee79eeeec3eeeeeeeeeeeeeeeeeeeeeeee37eeee62eeeeeeeeeeeeeeeeeeeeeeee36eeee54eeeeeeeeeeeeeeeeeeeeeeeeee77eeeeee75eed02d21a2eeee15eeeeee76eeeeeeeeee61eeeeeeeeeeeeeeeeee27eeeeeeeeee2feeeeeeeeeeeeeeeeee26eeeeeeeeee2eeeeeeeeeeeeeeeeeeeeeb4eeeeeedaeeeeeea2cf1915d6eeeeeeb3eeeeeeeeeeeeeeee8deeeeeeeeeeeeaceeeeeeeeeeeeeeee1beeeeeeeeeeeeaaeeeeeeeeeeeeeeee1aeeeeeeee7aeeee7bce75daee2deeeeee19eeeeee79eeeeeeeeeeeeeeeeeeeeeeeeeeeeee37eeeeeeeeeeeeeeeeeeeeeeeeeeeeee36eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee2deeeeeeeeeeeeeeeeeeeeeeeeeeeeee5eeeeeeeeeeeeeee37eeee62cd5cd2ee5deeeeee17eeeeeeeeeeeeeeeeeeeeee2aeeeeeeeeeeeeeeee29eeeeeeeeee31eeeeeeeeeeeeeeeeee76eeeeeeeeee61eeeeeeeeeeeeee3f37ccac62eeeeee60eeeeee1beeeeeeeeee26eeeeeeeeee2eeeeeeeeeeeeeeeeeeeeeeeeeee75eeee2deeeeeeeeeeeeeeeeeeeeeeeebbeeee5eeeeeeeeeeeeeee37eeee62cdcbd2ee5deeeeee17eeeeeeeeeeeeeeee4aeeee2aeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeea2eeee15eeeeeeeeeeeeeeeeeeeeeeeea1eeee7feeeeeeeeaceeeeeed2eeeeeea01b17cad4eeeeeeeeeeeeeeeeeeeeee9feeee12eeeeeeeeeeeeeeeeeeeeeeeeeeee19eeeeeeeeeeeeeeeeeeeeeeeeeeeeee9eeeeeeeeeeeeeeeeeeeeeeeeeeeeeee17eeeeee36eeee54c94addee2aeeeeee9deeeeeeeeeeee7beeeeeeeeeeeeeeeeeeeeee7ceeeeeec8eeeeee61eeeeee8deeeeeeeeeeeeee62eeeeeeeeeeeeeeeeeeeeeeeeeeeeee54eeeeeeeeeeeeeeeeeeeeeeee39eeeeeeceeeeeee2deeeeee19eeeeeeeaeeeeeee6eeeeeee9eeeeeee8eeeeee37eeeeeecdeeeeee2beeeeee17eeeeee36eeeeeec9eeeeee2aeeeeee16eeeeeeeeeeeeeeee75eeeeeeeeeeeeeeeeeeeeee76eeeeeec6eeeeee5aeeeeee7feeeeeeeeeeeeee5ceeeeeeeeeeeeeeeeeeeeeeeeeeeeee4aeeeeeeeeeeeeeeeeeeee39eeee7bce7572ee2deeeeee19eeee7cea7673c8e6c6c561e95a578de87f84ee37eeee62cd5c58ee2beeeeee17eeeeee36eeee54c94a44ee2aeeeeee16eeee41eeeeee7beeeeee31eeeeee53eeeeee9beeeeeec3eeeeee61eeeeee52eeeeee3feeeeee62eeeeee2feeeeee51eeeeeee7eeeeeec2eeeeeec1eeeeee50eeeeeeeeeeeeee7beeeeeeeeeeeeeeeeeeeeeeeeeeeeeec8eeeeeeeeeeeeeeeeeeeeeeeeeeeeee62eeeeeeeeeeeeeeeeeeeeeeeeeeeeee54eeeeeeeeeeeeeeeeeeeeeeeeeeeeee7beeeeeeeeeeeeeeeeeeeeeeeeeeeeeec3eeeeeeeeeeeeeeeeeeeeeeeeeeeeee62eeeeeeeeeeeeeeeeeeeeeeeeeeeeeec2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee31eeeeeeeeeeeeeeeeeeeeeeeeeeeeee61eeeeeeeeeeeeeeeeeeeeeeeeeeeeee2feeeeeeeeeeeeeeeeeeeeeeeeeeeeeec1eeeeeeeeeeeeeeee39eeeeeeeeeeeeeeeeeeeeeeeeeeeeee79eeeeeeeeeeeeeeeeeeeeeeeeeeeeee37eeeeeeeeeeeeeeeeeeeeeeeeeeeeeec0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeceeeeeeeeeeeeeeeeeeeeeee79eeeeeee6eeeeee5eeeeeee9eeeeeeeeeeeeeeecdeeeeeeeeeeeeeeeeeeeeeeeeeeeeeec9eeeeeeeeeeeeeeeeeeeeee39eeeeeeceeeeeee2deeeeee4eeeeeee79eeeeeee5eeeeee5eeeeeee4deeeeee37eeeeeecdeeeeee2beeeeee4ceeeeeec0eeeeeee4eeeeeebdeeeeee4beeeeeeeeeeeeeeeeeeeeee2deeeeeeeeeeeeeeeeeeeeeeeeeeeeee5eeeeeeeeeeeeeeeeeeeeeeeeeeeeeee2beeeeeeeeeeeeeeeeeeeeeeeeeeeeeebdeeeeeeeeeeeeeeee29eeeeeeeeeeeeeeeeeeeeeeeeeeeeee76eeeeeeeeeeeeeeeeeeeeeeeeeeeeee27eeeeeeeeeeeeeeeeeeeeeeeeeeeeeebceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee75eeeeeeeeeeeeeeeeeeeeeeeeeeeeeec6eeeeeeeeeeeeeeeeeeeeeeeeeeeeee5ceeeeeeeeeeeeeeeeeeeeeeeeeeeeee4aeeeeeeeeeeeeeeeeeeeeeeeeeeeeee75eeeeeeeeeeeeeeeeeeeeeeeeeeeeeebbeeeeeeeeeeeeeeeeeeeeeeeeeeeeee5ceeeeeeeeeeeeeeeeeeeeeeeeeeeeeebaeeeeeeeeeeeeeeeeeeeeee29eeeeee75eeeeee21eeeeee48eeeeee76eeeeeebbeeeeee81eeeeee47eeeeee27eeeeee5ceeeeee1feeeeee46eeeeeebceeeeeebaeeeeeee3eeeeee45ee413929117beeeeee31eeeeee53eeeeee9b797673c3eeeeee61eeeeee52eeeeee3f37271062eeeeee2feeeeee51eeeeeee7c0bcb8c2eeeeeec1eeeeee50eeeeeeeeeeeeee7bce7572eeeeeeeeeeeeeeeeee79eeeec8e6c6c5ee5eeeeeee9eeeeeeeeeeeee62cd5c58eeeeeeeeeeeeeeeeeeeeeeee54c94a44eeeeeeeeeeeeeeeeee39eeee7bce7572ee2deeeeee4eeeeeee79eeeec3e5bbb7ee5eeeeeee4deeeeee37eeee62cd5c58ee2beeeeee4ceeeeeec0eeeec2e4bab6eebdeeeeee4beeeeeeee29eeeeee75ee312d210aeeee48eeeeee76eeeeeebbee615e8157eeee47eeeeee27eeeeee5cee2f2b1f09eeee46eeeeeebceeeeeebaeec1bde3b5eeee45eeeeeeeeb4eeeeeedaeeeeeea2eeeeeea8eeeeeeb3eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeb3eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeb4eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeb3eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeb2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeb1eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeb4eeeeeeb0eeeeeea2eeeeeea8eeeeeeb3eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeb2eeeeeeb0eeeeeea2eeeeeea8eeeeeeb1eeeeeeafeeeeeea4eeeeeeaeeeeeeeaceeeeeeabeeeeeea3eeeeeea6eeeeeeaaeeeeeea9eeeeee9feeeeeeadeeeeeeb2eeeeeeb0eeeeeea2eeeeeed6eeeeeeb1eeeeeeafeeeeeea4eeeeeee1eeeeeeaceeeeeeabeeeeeea3eeeeeed4eeeeeeaaeeeeeea9eeeeee9feeeeeee0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeed6eeeeeeeeeeeeeeeeeeeeeeeeeeeeeed5eeeeeeeeeeeeeeeeeeeeeeeeeeeeeed4eeeeeeaaeeeeeeddeeeeee9feeeeeed3eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeea2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeea1eeeeeeeeeeeeeeaceeeeeeabeeeeeea0eeeeeea6eeeeeeeeeeeeeeeeeeeeee9feeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeea8eeeeeeeeeeeeeeeeeeeeeeeeeeeeeea7eeeeeeeeeeeeeeeeeeeeeeeeeeeeeea6eeeeeeaaeeeeeea9eeeeee9feeeeeea5eeeeeeb4eeeeeedaeeeeeea2eeeeeed6eeeeeeb3eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeedaeeeeeeeeeeeeeeeeeeeeeeb3eeeeeedeeeeeeea1eeeeeed5eeeeeeeeeeeeeed2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeddeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeea2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeea1eeeeeeeeeeeeeeaceeeeeed2eeeeeea0eeeeeed4eeeeeeeeeeeeeeeeeeeeee9feeeeeeeeeeeeeeb2eeeeeedaeeeeeea2eeeeeed6eeeeeeb3eeeeeed9eeeeeea1eeeeeed5eeeeeeaceeeeeed2eeeeeea3eeeeeed4eeeeeedbeeeeeed8eeeeeed7eeeeeed3eeeeeeeeeeeeeeeeeeeeeea2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeea4eeeeeeeeeeeeeeeeeeeeeeeeeeeeeea3eeeeeeeeeeeeeeeeeeeeeeeeeeeeee9feeeeeeeeeeeeeeeeeeeeeeeeeeeeeea2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeea1eeeeeeeeeeeeeeeeeeeeeeeeeeeeeea0eeeeeeeeeeeeeeeeeeeeeeeeeeeeee9feeeeeeeeeeeeeeeeeeeeeeeeeeeeeea2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeea1eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeea2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeea1eeeeeeeeeeeeeeaceeeeeed2eeeeeea0eeeeeea6eeeeeeeeeeeeeeeeeeeeee9feeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee9feeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee9eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee19eeeeeeeeeeeeeeeeeeeeeeeeeeeeee9eeeeeeeeeeeeeeeeeeeeeeeeeeeeeee17eeeeee36eeeeee4feeeeee2aeeeeee9deeee9c7a77b4d17875dad02d5ba2cf1915a89b7976b3c3eeeeee61eeeeee8deeeeee3f3727ac62eeeeee2feeeeee1beeeeee3e3626aa54eeeeee2eeeeeee1aeeeeeeeeeeeeee7beeeeeeeeeeeeeeeeeeeeee9b7976b3c8eeeeee61eeeeee8deeeeeeeeeeeeee62eeeeeeeeeeeeeeeeeeeeeeeeeeeeee54eeeeeeeeeeeeeeeeeeeeee9c9a77b4d1e275dad0905ba2cf8915a89b9976b3c3eeeeee61eeeeee8deeeeee3f9127ac62eeeeee2feeeeee1beeeeee3e8b26aa54eeeeee2eeeeeee1aeeeeeeeeeeeeee7beeeeeeeeeeeeeeeeeeeeee9b9976b3c8eeeeee61eeeeee8deeeeeeeeeeeeee62eeeeeeeeeeeeeeeeeeeeeeeeeeeeee54eeeeeeeeeeeeeeeeeeeeee9c9a77b47beeeeee31eeeeee1deeeeee9b9976b3eeeeeeeeeeeeeeeeeeeeeeee3f9127aceeeeeeeeeeeeeeeeeeeeeeee3e8b26aaeeeeeeeeeeeeeeeeeeeeeeee419829b23deeeeee31eeeeee1deeeeee409728b13ceeeeee30eeeeee1ceeeeee3f9127ac3beeeeee2feeeeee1beeeeee3e8b26aa3aeeeeee2eeeeeee1aeeeeeeeeee29eeeeee25ee319021a2eeee15eeeeee28eeeeee24ee309620a4eeee14eeeeee27eeeeee23ee2f951fa3eeee13eeeeee26eeeeee22ee2e8a1e9feeee12eeeeeeeeeeeeeeeeee319021a2eeeeeeeeeeeeeeeeeeeeeeee618f81a1eeeeeeeeeeee27eeeeee5cee608e80a0eeee13eeeeeeeeeeeeeeeeee2e8a1e9feeeeeeeeeeeeeeb2eeeeeeb0eeeeeea21d8915d6eeeeeeb1eeeeeeafeeeeeea41c9414e1eeeeeeaceeeeeeabeeeeeea31b8713d4eeeeeeaaeeeeeea9eeeeee9f1a9312e0eeeeeeeeeeeeeeeeeeeeeeee1d8915d6eeeeeeeeeeeeeeeeeeeeeeee8d887fd5eeeeeeeeeeeeeeeeeeeeeeee1b8713d4eeeeeeaaeeeeeeddeeeeee9f8c867ed3eeeeeeeeeeeeeeeeeeeeeeee1d191507eeeeeeeeeeeeeeeeeeeeeeee8d9e7f43eeeeeeeeeeeeeeeeeeeeeeee1b171305eeeeee0feeeeee44eeeeee088c9d7e42eeeeeeeeeeeeeeee31eeeeeeeeeeeeeeeeeeeeeeeeeeeeee61eeeeeeeeeeeeee3f9127ac62eeeeee60eeeeee1beeeeeeeeeeeeeeeeeeeeee2eeeeeeeeeeeeeeeeeee77eeeeee75ee319021a2eeee15eeeeee76eeeeeeeeeeeeeeeeeeeeeeeeeeeeee27eeeeeeeeeeeeeeeeeeeeeeeeeeeeee26eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee75eeeeeeeeeeeeeeeeeeeeee76eeeeeec6ee618f81a1eeee7feeeeeeeeeeeeee5ceeeeeeeeeeeeeeeeeeeeeeeeeeeeee4aeeeeeeeeeeeeeeeeeeeeee29eeeeee75ee319021a2eeee15eeeeee76eeeeeebbee618f81a1eeee7fee6391ccac62dfcbd2608e80a01b87caa6eeee26eeeeee4aee2e8a1e9feeee12eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee8deeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee1deeeeeeeeeeeeeeeeeeeeeeeeeeeeee8deeeeeeeeeeeeeeeeeeeeeeeeeeeeee1beeeeee55eeeeee54eeeeee2eeeeeee8ceeeeeeeeeeeeeeeeeeeeeeeeeeeeee1deeeeeeeeeeeeeeeeeeeeeeeeeeeeee8deeeeeeeeeeeeeeeeeeeeeeeeeeeeee1beeeeee3e8b26aa54eeeeee2eeeeeee8ceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee15eeeeeeeeeeeeeeeeeeeeeeeeeeeeee7feeeeeeeeeeeeeeeeeeeeeeeeeeeeee13eeeeee26eeeeee4aee2e8a1e9feeee7eeeeeeeeeb4eeeeeedaeeeeeea21d8915d6eeeeeeb3eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeedaeeeeeeeeeeeeeeeeeeeeeeb3eeeeeedeeeeeeea18d887fd5eeeeeeeeeeeeeed2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeddeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeea2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeea1eeeeeeeeeeeeeeaceeeeeed2eeeeeea01b8713d4eeeeeeeeeeeeeeeeeeeeee9feeeeeeeeeeeeeeb2eeeeeedaeeeeeea21d8915d6eeeeeeb3eeeeeed9eeeeeea18d887fd5eeeeeeaceeeeeed2eeeeeea31b8713d4558b26db54dc4ad82e8a49d78c867ed3eeeeee74eeeeee72eeeeee0a1d191507eeeeee73eeeeeeeeeeeeeeeeeeeeeeeeeeeeee10eeeeeeeeeeeeeeeeeeeeeeeeeeeeee0feeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee72eeeeeeeeeeeeeeeeeeeeee73eeeeeec5eeeeee578d9e7f43eeeeeeeeeeeeee58eeeeeeeeeeeeeeeeeeeeeeeeeeeeee44eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee0aeeeeeeeeeeeeeeeeeeeeeeeeeeeeee57eeeeeeeeeeeeee10eeeeee58eeeeee561b171305eeeeeeeeeeeeeeeeeeeeee08eeeeeeeeeeeeee11eeeeee72eeeeee0a1d191507eeeeee73eeeeeeb7eeeeee578d9e7f43eeeeee10eeeeee58eeeeee091b171305553626b8544f4ab62e2a49b58c9d7e42eeeeeeeeeeee75eeeeeeeeeeeeeeeeeeeeee76eeeeeec6ee615e81a1eeee7feeeeeeeeeeeeee5ceeeeeeeeeeeeeeeeeeeeeeeeeeeeee4aeeeeeeeeeeeeeeeeeeeeee29eeeeee75ee312d21a2eeee15eeeeee76eeeeeebbee615e81a1eeee7fee6337ccac625fcbd2605d80a01b17caa6eeee26eeeeee4aee2e2a1e9feeee12eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee7feeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee15eeeeeeeeeeeeeeeeeeeeeeeeeeeeee7feeeeeeeeeeeeeeeeeeeeeeeeeeeeee13eeeeee26eeeeee4aeeeeee49eeeeee7eee9ceeeeeed1eeeeeed0eeeeeecfeeeeee9beeeeeec3eeeeee61eeeeee8deeeeee3feeeeee62eeeeee2feeeeee1beeeeee3eeeeeee54eeeeee2eeeeeee1aeeeeeeeeeeeeee7beeeeeeeeeeeeeeeeeeeeee9beeeeeec8eeeeee61eeeeee8deeeeeeeeeeeeee62eeeeeeeeeeeeeeeeeeeeeeeeeeeeee54eeeeeeeeeeeeeeeeeeeeeeeeeeeeee7beeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee7aeeeeee78eeeeee2deeeeee19eeeeee79eeeeeeeeeeeeeeeeeeeeeeeeeeeeee37eeeeeeeeeeeeeeeeeeeeeeeeeeeeee36eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee79eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee7aeeeeeeceeeeeee2deeeeee19eeeeee79eeeeeeeeeeeeeeeeeeeeeeeeeeeeee37eeeeeeeeeeeeeeeeeeeeeeeeeeeeee36eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee77eeeeee75eeeeee5beeeeee15eeeeee76eeeeeeeeeeeeeeeeeeeeeeeeeeeeee27eeeeeeeeeeeeeeeeeeeeeeeeeeeeee26eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee76eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee75eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee9c7a7774d1787572d02d5b0acf1915859b797673c3eeeeee61eeeeee8deeeeee3f37271062eeeeee2feeeeee1beeeeee3e36260f54eeeeee2eeeeeee1aeeeeeeeeeeeeee7beeeeeeeeeeeeeeeeeeeeee9b797673c8eeeeee61eeeeee8deeeeeeeeeeeeee62eeeeeeeeeeeeeeeeeeeeeeeeeeeeee54eeeeeeeeeeeeeeeeeeeeeeee7aeeee7bce7572ee2deeeeee19eeeeee79eeeeeeeeeeeeeeeeeeeeeeeeeeeeee37eeeeeeeeeeeeeeeeeeeeeeeeeeeeee36eeeeeeeeeeeeeeeeeeeeeeeeeeee9ceeeeee7beeeeee31eeeeee1deeeeee9beeeeeeeeeeeeeeeeeeeeeeeeeeeeee3feeeeeeeeeeeeeeeeeeeeeeeeeeeeee3eeeeeeeeeeeeeeeeeeeeeeeeeeeeeee41eeeeee3deeeeee31eeeeee1deeeeee40eeeeee3ceeeeee30eeeeee1ceeeeee3feeeeee3beeeeee2feeeeee1beeeeee3eeeeeee3aeeeeee2eeeeeee1aeeeeee71eeeeee3deeeeee31eeeeee53eeeeee70eeeeee3ceeeeee30eeeeee6feeeeee63eeeeee3beeeeee2feeeeee51eeeeee55eeeeee3aeeeeee2eeeeeee6eeeeeeeeeeeeeeeeeeeeeeeeeeeeeee53eeeeeeeeeeeeeeeeeeeeeeeeeeeeee52eeeeeeeeeeeeeeeeeeeeeeeeeeeeee51eeeeee55eeeeee54eeeeee2eeeeeee50eeeeeeee9aeeeeee35eeeeee90eeeeee89eeeeee99eeeeeeeeeeeeeeeeeeeeeeeeeeeeee91eeeeeeeeeeeeeeeeeeeeeeeeeeeeee8beeeeeeeeeeeeeeeeeeeeeeeeeeeeee98eeeeee35eeeeee90eeeeee89eeeeee97eeeeee34eeeeee96eeeeee94eeeeee91eeeeee33eeeeee95eeeeee87eeeeee8beeeeee32eeeeee8aeeeeee93eeeeeeeeeeeeeeeeeeeeee90eeeeeeeeeeeeeeeeeeeeeeeeeeeeee8feeeeeeeeeeeeee91eeeeee33eeeeee8eeeeeee87eeeeeeeeeeeeeeeeeeeeee8aeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee89eeeeeeeeeeeeeeeeeeeeeeeeeeeeee88eeeeeeeeeeeeeeeeeeeeeeeeeeeeee87eeeeee8beeeeee32eeeeee8aeeeeee86eeeeee39eeeeee6deeeeee2deeeeee4eeeeeee38eeeeee6ceeeeee2ceeeeee69eeeeee37eeeeee6beeeeee2beeeeee4ceeeeee36eeeeee6aeeeeee2aeeeeee68eeeeeeeeeeeeeeeeeeeeeeeeeeeeee4eeeeeeeeeeeeeeeeeeeeeeeeeeeeeee4deeeeeeeeeeeeeeeeeeeeeeeeeeeeee4ceeeeee36eeeeee4feeeeee2aeeeeee4beeeeeeee29eeeeee25eeeeee21eeeeee15eeeeee28eeeeee24eeeeee20eeeeee14eeeeee27eeeeee23eeeeee1feeeeee13eeeeee26eeeeee22eeeeee1eeeeeee12eeeeeeeeeeeeeeeeeeeeee21eeeeeeeeeeeeeeeeeeeeeeeeeeeeee81eeeeeeeeeeeeee27eeeeee5ceeeeee80eeeeee13eeeeeeeeeeeeeeeeeeeeee1eeeeeeeeeeeeeee29eeeeee25eeeeee5beeeeee48eeeeee28eeeeee24eeeeee67eeeeee65eeeeee27eeeeee23eeeeee66eeeeee46eeeeee26eeeeee22eeeeee49eeeeee64eeeeeeeeeeeeeeeeeeeeeeeeeeeeee48eeeeeeeeeeeeeeeeeeeeeeeeeeeeee47eeeeeeeeeeeeeeeeeeeeeeeeeeeeee46eeeeee26eeeeee4aeeeeee49eeeeee45eeeeeeeeeeeeeeeeee31eeeeeeeeeeeeeeeeeeeeeeeeeeeeee61eeeeeeeeeeeeee3feeeeee62eeeeee60eeeeee1beeeeeeeeeeeeeeeeeeeeee2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee62eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee61eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee31eeeeeeeeeeeeeeeeeeeeeeeeeeeeee61eeeeeeeeeeeeee63eeeeee62eeeeee60eeeeee1beeeeeeeeeeeeeeeeeeeeee2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee2deeeeeeeeeeeeeeeeeeeeeeeeeeeeee5eeeeeeeeeeeeeee37eeeeeecdeeeeee5deeeeee17eeeeeeeeeeeeeeeeeeeeee2aeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee5eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee2deeeeeeeeeeeeeeeeeeeeeeeeeeeeee5eeeeeeeeeeeeeee37eeeeee5feeeeee5deeeeee17eeeeeeeeeeeeeeeeeeeeee2aeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee5ceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee77eeeeee75eeeeee21eeeeee15eeeeee76eeeeeeeeeeeeeeeeeeeeeeeeeeeeee27eeeeeeeeeeeeeeeeeeeeeeeeeeeeee26eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee75eeeeeeeeeeeeeeeeeeeeee76eeeeeec6eeeeee81eeeeee7feeeeeeeeeeeeee5ceeeeeeeeeeeeeeeeeeeeeeeeeeeeee4aeeeeeeeeeeeeeeeeeeeeee29eeeeee75eeeeee21eeeeee15eeeeee76eeeeeebbeeeeee81eeeeee7feeeeeecceeeeeecbeeeeee80eeeeeecaeeeeee26eeeeee4aeeeeee1eeeeeee12eeeeeeeeeeeeeeeeeeee2deeeeeeeeeeeeeeeeeeeeeeeeeeeeee5eeeeeeeeeeeeeee37eeee62cd5c58ee5deeeeee17eeeeeeeeeeeeeeeeeeeeee2aeeeeeeeeeeeeeeeeeeeeeeee75eeeeeeeeeeeeeeeeeeeeee76eeeeeec6ee615e8157eeee7feeeeeeeeeeeeee5ceeeeeeeeeeeeeeeeeeeeeeeeeeeeee4aeeeeeeeeeeeeeeeeeeeeee29eeeeee75ee312d210aeeee15eeeeee76eeeeeebbee615e8157eeee7fee6337cc10625fcb58605d80561b17ca83eeee26eeeeee4aee2e2a1e08eeee12eeeeeeeeeeeeeeeeeeeeeeeeee1deeeeeeeeeeeeeeeeeeeeeeeeeeeeee8deeeeeeeeeeeeeeeeeeeeeeeeeeeeee1beeeeee3eeeeeee54eeeeee2eeeeeee8ceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee54eeeeeeeeeeeeeeeeeeeeee7deeeeee7beeeeee31eeeeee53eeeeee7ceeeeeeeeeeeeeeeeeeeeeeeeeeeeee63eeeeeeeeeeeeeeeeeeeeeeeeeeeeee55eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee7beeeeeeeeeeeeeeeeeeeeee7ceeeeeec8eeeeee61eeeeee52eeeeeeeeeeeeee62eeeeeeeeeeeeeeeeeeeeeeeeeeeeee54eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee31eeeeeeeeeeeeeeeeeeeeeeeeeeeeee61eeeeeeeeeeeeee63eeeeee62eeeeee60eeeeee51eeeeeeeeeeeeeeeeeeeeee2eeeeeeeeeeeeeee71eeeeee7beeeeee31eeeeee53eeeeee7ceeeeeec3eeeeee61eeeeee52eeeeee63eeeeee62eeeeee2feeeeee51eeeeeec4eeeeeec2eeeeeec1eeeeee50eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee19eeeeeeeeeeeeeeeeeeeeeeeeeeeeee9eeeeeeeeeeeeeeeeeeeeeeeeeeeeeee17eeeeee36eeeeeec9eeeeee2aeeeeee9deeeeee7aeeeeee78eeeeee2deeeeee4eeeeeee79eeeeeeeeeeeeeeeeeeeeeeeeeeeeee37eeeeeeeeeeeeeeeeeeeeeeeeeeeeee36eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee78eeeeeeeeeeeeeeeeeeeeee79eeeeeec7eeeeee5eeeeeee4deeeeeeeeeeeeee5feeeeeeeeeeeeeeeeeeeeeeeeeeeeee4feeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee2deeeeeeeeeeeeeeeeeeeeeeeeeeeeee5eeeeeeeeeeeeeee37eeeeee5feeeeee5deeeeee4ceeeeeeeeeeeeeeeeeeeeee2aeeeeeeeeeeeeee39eeeeee78eeeeee2deeeeee4eeeeeee79eeeeeebfeeeeee5eeeeeee4deeeeee37eeeeee5feeeeee2beeeeee4ceeeeeec0eeeeeebeeeeeeebdeeeeee4beeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee4aeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee15eeeeeeeeeeeeeeeeeeeeeeeeeeeeee7feeeeeeeeeeeeeeeeeeeeeeeeeeeeee13eeeeee26eeeeee4aeeeeee1eeeeeee7eeeeeee77eeeeee75eeeeee5beeeeee48eeeeee76eeeeeeeeeeeeeeeeeeeeeeeeeeeeee27eeeeeeeeeeeeeeeeeeeeeeeeeeeeee26eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee75eeeeeeeeeeeeeeeeeeeeee76eeeeeec6eeeeee5aeeeeee47eeeeeeeeeeeeee5ceeeeeeeeeeeeeeeeeeeeeeeeeeeeee4aeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee5beeeeeeeeeeeeeeeeeeeeeeeeeeeeee5aeeeeeeeeeeeeee27eeeeee5ceeeeee59eeeeee46eeeeeeeeeeeeeeeeeeeeee49eeeeeeeeeeeeee29eeeeee75eeeeee5beeeeee48eeeeee76eeeeeebbeeeeee5aeeeeee47eeeeee27eeeeee5ceeeeee66eeeeee46eeeeeebceeeeeebaeeeeeeb9eeeeee45eeeeeeeeeeeeeeeeeeeeeeeeeeee19eeeeeeeeeeeeeeeeeeeeeeeeeeeeee9eeeeeeeeeeeeeeeeeeeeeeeeeeeeeee17eeeeee36eeee54c94a44ee2aeeeeee9deeeeeeeeeeee7b787572eeeeeeeeeeeeeeee7c797673c8c7c6c5615e5a57524d4743eeeeeeee625f5c58eeeeeeeeeeeeeeeeeeeeeeee544f4a44eeeeeeeeeeeeeeee713929117b787572312d5b0a534e48077c797673c3bfbbb7615e5a57524d474363372710625f5c582f2b6609514c4605c4c0bcb8c2bebab6c1bdb9b5504b45429c7a77b47beeeeee31eeeeee1deeeeee9b7976b3eeeeeeeeeeeeeeeeeeeeeeee3f3727aceeeeeeeeeeeeeeeeeeeeeeee3e3626aaeeeeeeeeeeeeeeeeeeeeeeee413929b23deeeeee31eeeeee1deeeeee403828b13ceeeeee30eeeeee1ceeeeee3f3727ac3beeeeee2feeeeee1beeeeee3e3626aa3aeeeeee2eeeeeee1aeeeeeeeeeeeeeeeeeeeeee31eeeeeeeeeeeeeeeeeeeeeeeeeeeeee61eeeeeeeeeeeeee3f3727ac62eeeeee60eeeeee1beeeeeeeeeeeeeeeeeeeeee2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee1deeeeeeeeeeeeeeeeeeeeeeeeeeeeee8deeeeeeeeeeeeeeeeeeeeeeeeeeeeee1beeeeee3e3626aa54eeeeee2eeeeeee8ceeeeee7deeeeee3deeeeee31eeeeee1deeeeee7ceeeeeeeeeeeeeeeeeeeeeeeeeeeeee63eeeeeeeeeeeeeeeeeeeeeeeeeeeeee55eeeeeeeeeeeeeeeeeeeeeeeeeeeeee71eeeeee3deeeeee31eeeeee1deeeeee70eeeeee3ceeeeee30eeeeee1ceeeeee63eeeeee3beeeeee2feeeeee1beeeeee55eeeeee3aeeeeee2eeeeeee1aeeeeeeeeeeeeeeeeeeeeee31eeeeeeeeeeeeeeeeeeeeeeeeeeeeee61eeeeeeeeeeeeee63eeeeee3beeeeee60eeeeee1beeeeeeeeeeeeeeeeeeeeee2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee1deeeeeeeeeeeeeeeeeeeeeeeeeeeeee8deeeeeeeeeeeeeeeeeeeeeeeeeeeeee1beeeeee55eeeeee3aeeeeee2eeeeeee8ceeeeeeee7aeeeeeeeeeeeeeeeeeeeeeeeeeeeeee79eeeeeeeeeeeeeeeeeeeeeeeeeeeeee37eeeeeeeeeeeeeeeeeeeeeeeeeeeeee36eeeeeeeeeeeeeeeeeeeeeeeeeeeeee39eeeeeeeeeeeeeeeeeeeeeeeeeeeeee38eeeeeeeeeeeeeeeeeeeeeeeeeeeeee37eeeeeeeeeeeeeeeeeeeeeeeeeeeeee36eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee37eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee36eeeeeeeeeeeeeeeeeeeeeeeeeeee7d9a77b43d3525b031905ba21d8915a87c9976b3eeeeeeeeeeeeeeeeeeeeeeee639127aceeeeeeeeeeeeeeeeeeeeeeee558b26aaeeeeeeeeeeeeeeeeeeeeeeee719829b23d3525b031905ba21d8915a8709728b13c3424af309667a41c9414ae639127ac3b3323ab2f9566a31b8713a6558b26aa3a3222a92e8a499f1a9312adeeeeeeeeeeeeeeee31905ba2eeeeeeeeeeeeeeeeeeeeeeee618f5aa1eeeeeeee639127ac3b3323ab608e59a01b8713a6eeeeeeeeeeeeeeee2e8a499feeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee1d8915a8eeeeeeeeeeeeeeeeeeeeeeee8d887fa7eeeeeeeeeeeeeeeeeeeeeeee1b8713a6558b26aa3a3222a92e8a499f8c867ea5eeeeeeeeeeeeeeee31eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee31eeeeeeeeeeeeeeeeeeeeeeeeeeeeee30eeeeeeeeeeeeeeeeeeeeeeeeeeeeee2feeeeeeeeeeeeeeeeeeeeeeeeeeeeee2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeee31eeeeeeeeeeeeeeeeeeeeeeeeeeeeee61eeeeeeeeeeeeeeeeeeeeeeeeeeeeee60eeeeeeeeeeeeeeeeeeeeeeeeeeeeee2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee2deeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee2deeeeeeeeeeeeeeeeeeeeeeeeeeeeee2ceeeeeeeeeeeeeeeeeeeeeeeeeeeeee2beeeeeeeeeeeeeeeeeeeeeeeeeeeeee2aeeeeeeeeeeeeeeeeeeeeeeeeeeeeee2deeeeeeeeeeeeeeeeeeeeeeeeeeeeee5eeeeeeeeeeeeeeeeeeeeeeeeeeeeeee5deeeeeeeeeeeeeeeeeeeeeeeeeeeeee2aeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee2aeeeeeeeeeeeeeeee77eeeeeeeeeeeeeeeeeeeeeeeeeeeeee76eeeeeeeeeeeeeeeeeeeeeeeeeeeeee27eeeeeeeeeeeeeeeeeeeeeeeeeeeeee26eeeeeeeeeeeeeeeeeeeeeeeeeeeeee29eeeeeeeeeeeeeeeeeeeeeeeeeeeeee28eeeeeeeeeeeeeeeeeeeeeeeeeeeeee27eeeeeeeeeeeeeeeeeeeeeeeeeeeeee26eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee27eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee26eeeeeeeeeeeeeeeeeeeeeeeeeeeeee77eeeeee25eeeeee5beeeeee15eeeeee76eeeeeeeeeeeeeeeeeeeeeeeeeeeeee27eeeeeeeeeeeeeeeeeeeeeeeeeeeeee26eeeeeeeeeeeeeeeeeeeeeeeeeeeeee29eeeeee25eeeeee5beeeeee15eeeeee28eeeeee24eeeeee67eeeeee14eeeeee27eeeeee23eeeeee66eeeeee13eeeeee26eeeeee22eeeeee49eeeeee12eeeeeeeeeeeeeeeeeeeeee5beeeeeeeeeeeeeeeeeeeeeeeeeeeeee5aeeeeeeeeeeeeee27eeeeee23eeeeee59eeeeee13eeeeeeeeeeeeeeeeeeeeee49eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee15eeeeeeeeeeeeeeeeeeeeeeeeeeeeee7feeeeeeeeeeeeeeeeeeeeeeeeeeeeee13eeeeee26eeeeee22eeeeee49eeeeee7eeeeeee77eeeeee75ee312d21a2eeee15eeeeee76eeeeeeeeeeeeeeeeeeeeeeeeeeeeee27eeeeeeeeeeeeeeeeeeeeeeeeeeeeee26eeeeeeeeeeeeeeeeeeeeeeeeeeeeee29eeeeee25ee312d21a2eeee15eeeeee28eeeeee24ee302c20a4eeee14eeeeee27eeeeee23ee2f2b1fa3eeee13eeeeee26eeeeee22ee2e2a1e9feeee12eeeeeeeeeeeeeeeeee312d21a2eeeeeeeeeeeeeeeeeeeeeeee615e81a1eeeeeeeeeeee27eeeeee5cee605d80a0eeee13eeeeeeeeeeeeeeeeee2e2a1e9feeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee15eeeeeeeeeeeeeeeeeeeeeeeeeeeeee7feeeeeeeeeeeeeeeeeeeeeeeeeeeeee13eeeeee26eeeeee4aee2e2a1e9feeee7eeeeeeeeeeeeeeeeeeeeeeeeeee1deeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee1deeeeeeeeeeeeeeeeeeeeeeeeeeeeee1ceeeeeeeeeeeeeeeeeeeeeeeeeeeeee1beeeeeeeeeeeeeeeeeeeeeeeeeeeeee1aeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee1beeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee1deeeeeeeeeeeeeeeeeeeeeeeeeeeeee8deeeeeeeeeeeeeeeeeeeeeeeeeeeeee1beeeeeeeeeeeeeeeeeeeeeeeeeeeeee8ceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee19eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee19eeeeeeeeeeeeeeeeeeeeeeeeeeeeee18eeeeeeeeeeeeeeeeeeeeeeeeeeeeee17eeeeeeeeeeeeeeeeeeeeeeeeeeeeee16eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee17eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee19eeeeeeeeeeeeeeeeeeeeeeeeeeeeee9eeeeeeeeeeeeeeeeeeeeeeeeeeeeeee17eeeeeeeeeeeeeeeeeeeeeeeeeeeeee9deeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee15eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee15eeeeeeeeeeeeeeeeeeeeeeeeeeeeee14eeeeeeeeeeeeeeeeeeeeeeeeeeeeee13eeeeeeeeeeeeeeeeeeeeeeeeeeeeee12eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee13eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee15eeeeeeeeeeeeeeeeeeeeeeeeeeeeee7feeeeeeeeeeeeeeeeeeeeeeeeeeeeee13eeeeeeeeeeeeeeeeeeeeeeeeeeeeee7eee9c7a77747beeeeee31eeeeee1deeeeee9b797673eeeeeeeeeeeeeeeeeeeeeeee3f372710eeeeeeeeeeeeeeeeeeeeeeee3e36260feeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee31eeeeeeeeeeeeeeeeeeeeeeeeeeeeee61eeeeeeeeeeeeee3f37271062eeeeee60eeeeee1beeeeeeeeeeeeeeeeeeeeee2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee1deeeeeeeeeeeeeeeeeeeeeeeeeeeeee8deeeeeeeeeeeeeeeeeeeeeeeeeeeeee1beeeeee3e36260f54eeeeee2eeeeeee8ceeeeee7d9a77743d35250e31905b0a1d8915857c997673eeeeeeeeeeeeeeeeeeeeeeee63912710eeeeeeeeeeeeeeeeeeeeeeee558b260feeeeeeeeeeeeeeeeeeeeeeee719829113d35250e31905b0a1d891585709728033c34240d309667011c941400639127103b33230c2f9566091b871383558b260f3a32220b2e8a49081a931292eeeeeeeeeeeeeeee31905b0aeeeeeeeeeeeeeeeeeeeeeeee618f5a57eeeeeeee639127103b33230c608e59561b871383eeeeeeeeeeeeeeee2e8a4908eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee1d891585eeeeeeeeeeeeeeeeeeeeeeee8d887f84eeeeeeeeeeeeeeeeeeeeeeee1b871383558b260f3a32220b2e8a49088c867e82eeee77eeeeee75ee312d210aeeee15eeeeee76eeeeeeeeeeeeeeeeeeeeeeeeeeeeee27eeeeeeeeeeeeeeeeeeeeeeeeeeeeee26eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee312d210aeeeeeeeeeeeeeeeeeeeeeeee615e8157eeeeeeeeeeee27eeeeee5cee605d8056eeee13eeeeeeeeeeeeeeeeee2e2a1e08eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee15eeeeeeeeeeeeeeeeeeeeeeeeeeeeee7feeeeeeeeeeeeeeeeeeeeeeeeeeeeee13eeeeee26eeeeee4aee2e2a1e08eeee7eee7d7a77747b787572312d5b0a534e48077c797673eeeeeeeeeeeeeeeeeeeeeeee63372710eeeeeeeeeeeeeeeeeeeeeeee5536260feeeeeeeeeeeeeeeeeeeeeeee713929113d6d250e312d5b0a534e4807703828033c6c240d302c67016f696506633727103b6b230c2f2b6609514c46055536260f3a6a220b2e2a49086e686404eeeeeeeeeeeeeeee312d5b0aeeeeeeeeeeeeeeeeeeeeeeee615e5a57eeeeeeee63372710625f5c58605d5956514c4605eeeeeeeeeeeeeeee2e2a4908eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee534e4807eeeeeeeeeeeeeeeeeeeeeeee524d4743eeeeeeeeeeeeeeeeeeeeeeee514c46055536260f544f4a442e2a4908504b4542413929113deeeeee31eeeeee1deeeeee403828033ceeeeee30eeeeee1ceeeeee3f3727103beeeeee2feeeeee1beeeeee3e36260f3aeeeeee2eeeeeee1aeeeeeeee39eeee3d35250eee2deeeeee19eeeeee38eeee3c34240dee2ceeeeee18eeeeee37eeee3b33230cee2beeeeee17eeeeee36eeee3a32220bee2aeeeeee16eeeeeeee29eeeeee25ee312d210aeeee15eeeeee28eeeeee24ee302c2001eeee14eeeeee27eeeeee23ee2f2b1f09eeee13eeeeee26eeeeee22ee2e2a1e08eeee12eeeeeeee11eeeeee0eeeeeee0a1d191507eeeeee03eeeeee0deeeeee011c181406eeeeee10eeeeee0ceeeeee091b171305eeeeee0feeeeee0beeeeee081a161204
def edgeBlock (i : ℕ) := (edgeBlockData >>> (512*i)) % 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096

def decodeEdge (b y : ℕ) := (b >>> (8*y)) % 256
def nextCode (i y : ℕ) := if i<238 then decodeEdge (edgeBlock i) y else 238
def row (s : State) : Row := fun i => ⟨rowDigit (rowCode s.val) i.val,Nat.mod_lt _ (by decide)⟩
def repr (s : State) (i : Slot) : ℕ := partDigit (partCode s.val) (idxSlot i).val
def initial (c : Fin 4) : State := ⟨c.val,by omega⟩
def next (s : State) (y : Row) : Option State :=
  let t := nextCode s.val (encodeRow y).val
  if h : t < 238 then some ⟨t,h⟩ else none
private def tableData : ℕ := 0x238a40000000000000000000000000004407000041c2400000000000000000002bc1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fff00000000000000000000000000000bff0000000000000000000000000000000000000000000000000000000000022ca50000000000000000000000000000000000000000000000000000000000000bff0000000000000000000440700005b4bf00000000000000000009247c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005fef000000000004408600000000000229660005b4bf0009247c00017f3d00000000000000000011d88a0000000000002fff000000000002c856000000000000000000000000000000000000000000000000000000000000000000041c24000000000002bc1c001a38b10000000000002ff30000000000000000000047ef000000000000000000000000000000000000000000001800000000000000000000044086000000000000000000002ff000022ca50004d7d00001132200041c24001a38b10002bc1c000000000019899a0000000000044070000023f40009f0dc0002291a0000000000000000000000000000000000000000000000000000000000000000000018000000000000002ff300000000000000000002c85600000000000000000000477e0000000000000000000220a60000000000000000000000000000000000000000000000000000000000002fff00000000000047ad000440700000000000000000002099c700003bf0000238a400000000000000000000477e000220a6000000000000000000000000000000000000000000000000000493a1002099c7000303c900000000000000000000000000000000000000000000000000000000000000000000000000000c0000000bff000000000000000000002fff00044070000047ad000000000000180000044070000023f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000229660000000000000000000f5219014f0846000a316d0019899a00002fff00017f3d00000000000493a1016a15a7000303c9001514c60005b4bf00b0e43c0009247c0141c361000000000000000000000000000000000000000000000000000000000000fb920000000000000000000000000001ed620001db22000000000000000000013d1a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017ff000000000000000000000000000005ff000000000000000000000000000000000000000000000000000000000000f59300000000000000000000000000000000000000000000000000000000000005ff00000000000000000001ed62000280c3000000000000000000041cda00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ff0000000000001ed76000000000000fb58000280c300041cda0000af3300000000000000000007cf6900000000000017ff000000000001434a00000000000000000000000000000000000000000000000000000000000000000001db220000000000013d1a000b841200000000000017f40000000000000000000023f0000000000000000000000000000000000000000000000c0000000000000000000001ed760000000000000000000017f10000f59300021a7c000079200001db22000b841200013d1a00000000000aed4c000000000001ed62000011f50004799c0000fb18000000000000000000000000000000000000000000000000000000000000000000000c0000000000000017f400000000000000000001434a00000000000000000000238e00000000000000000000ef9400000000000000000000000000000000000000000000000000000000000017ff00000000000023b90001ed620000000000000000000e610800001df10000fb9200000000000000000000238e0000ef94000000000000000000000000000000000000000000000000000216af000e6108000160d300000000000000000000000000000000000000000000000000000000000000000000000000000600000005ff0000000000000000000017ff0001ed62000023b90000000000000c000001ed62000011f5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fb5800000000000000000006dde100856f0800049541000aed4c000017ff0000af3300000000000216af0090d8a1000160d3000943a1000280c30046c60600041cda007f573d0000000000000000000000000000000000000000000000000000000000006d810000000000000000000000000000dd550000d420000000000000000000008e18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bff000000000000000000000000000002ff0000000000000000000000000000000000000000000000000000000000006a8200000000000000000000000000000000000000000000000000000000000002ff00000000000000000000dd550001142600000000000000000001d40f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017f1000000000000dd67000000000000710b000114260001d40f00004f6a000000000000000000035b9a0000000000000bff000000000000913f00000000000000000000000000000000000000000000000000000000000000000000d4200000000000008e180004f8f90000000000000bf50000000000000000000011f100000000000000000000000000000000000000000000060000000000000000000000dd67000000000000000000000bf200006a820000e4ed0000345e0000d4200004f8f900008e18000000000004921b000000000000dd55000008f60001fda1000070d60000000000000000000000000000000000000000000000000000000000000000000006000000000000000bf500000000000000000000913f00000000000000000000119d0000000000000000000067830000000000000000000000000000000000000000000000000000000000000bff00000000000011c40000dd55000000000000000000063dd100000ef200006d8100000000000000000000119d000067830000000000000000000000000000000000000000000000000000f1bc00063dd100009fdc00000000000000000000000000000000000000000000000000000000000000000000000000000300000002ff000000000000000000000bff0000dd55000011c400000000000006000000dd55000008f6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000710b0000000000000000000309ac0033dd86000209180004921b00000bff00004f6a000000000000f1bc00388dc900009fdc000400ce00011426001ba6cb0001d40f003119200000000000000000000000000000000000000000000000000000000000002eb10000000000000000000000000000620900005d5e000000000000000000003ed60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ff0000000000000000000000000000017f0000000000000000000000000000000000000000000000000000000000002d32000000000000000000000000000000000000000000000000000000000000017f0000000000000000000062090000746600000000000000000000cd1900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bf20000000000006219000000000000323f000074660000cd19000023a200000000000000000001696d00000000000005ff0000000000004075000000000000000000000000000000000000000000000000000000000000000000005d5e0000000000003ed600021a3200000000000005f60000000000000000000008f20000000000000000000000000000000000000000000003000000000000000000000062190000000000000000000005f300002d3200005ea30000161c00005d5e00021a3200003ed6000000000001dbb50000000000006209000004770000df6b0000321400000000000000000000000000000000000000000000000000000000000000000000030000000000000005f60000000000000000000040750000000000000000000008ab000000000000000000002bb300000000000000000000000000000000000000000000000000000000000005ff00000000000008ce0000620900000000000000000002a7ee0000077300002eb10000000000000000000008ab00002bb300000000000000000000000000000000000000000000000000006c080002a7ee000047a4000000000000000000000000000000000000000000000000000000000000000000000000000001800000017f0000000000000000000005ff00006209000008ce00000000000003000000620900000477000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000323f00000000000000000001527a001393dc0000e3f20001dbb5000005ff000023a20000000000006c080015707b000047a40001b19d00007466000a7f6d0000cd19001256b8000000000000000000000000000000000000000000000000000000000000136200000000000000000000000000002abe0000285c000000000000000000001b540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ff000000000000000000000000000000bf00000000000000000000000000000000000000000000000000000000000012a300000000000000000000000000000000000000000000000000000000000000bf000000000000000000002abe00002fb1000000000000000000005846000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f30000000000002acc000000000000160400002fb10000584600000fcb0000000000000000000093b600000000000002ff0000000000001c2c00000000000000000000000000000000000000000000000000000000000000000000285c0000000000001b540000dd8d00000000000002f7000000000000000000000473000000000000000000000000000000000000000000000180000000000000000000002acc0000000000000000000002f4000012a3000025ae0000090a0000285c0000dd8d00001b54000000000000ba780000000000002abe000002380000602a000015e200000000000000000000000000000000000000000000000000000000000000000000018000000000000002f7000000000000000000001c2c0000000000000000000004380000000000000000000011e400000000000000000000000000000000000000000000000000000000000002ff000000000000045700002abe000000000000000000011a2f000003b400001362000000000000000000000438000011e400000000000000000000000000000000000000000000000000002f9300011a2f00001fab000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000bf0000000000000000000002ff00002abe00000457000000000000018000002abe00000238000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000160400000000000000000000904b0007213e000061cf0000ba78000002ff00000fcb0000000000002f930007d64300001fab0000b2a200002fb10003d8de00005846000695f300000000000000000000000000000000000000000000000000000000000007c4000000000000000000000000000012440000110a000000000000000000000ba200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017f0000000000000000000000000000005f0000000000000000000000000000000000000000000000000000000000000765000000000000000000000000000000000000000000000000000000000000005f000000000000000000001244000012d5000000000000000000002524000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f40000000000001250000000000000097a000012d500002524000006e5000000000000000000003a2d000000000000017f0000000000000c1400000000000000000000000000000000000000000000000000000000000000000000110a0000000000000ba20000581e00000000000001780000000000000000000002340000000000000000000000000000000000000000000000c00000000000000000000012500000000000000000000001750000076500000e3e000003880000110a0000581e00000ba200000000000045ae0000000000001244000001190000286e000009600000000000000000000000000000000000000000000000000000000000000000000000c00000000000000178000000000000000000000c14000000000000000000000204000000000000000000000706000000000000000000000000000000000000000000000000000000000000017f000000000000021f00001244000000000000000000007168000001d5000007c4000000000000000000000204000007060000000000000000000000000000000000000000000000000000148d0000716800000dc1000000000000000000000000000000000000000000000000000000000000000000000000000000600000005f00000000000000000000017f000012440000021f00000000000000c00000124400000119000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000097a000000000000000000003bdf00027bc0000028ef000045ae0000017f000006e5000000000000148d0002bc7d00000dc100004715000012d500015944000025240002402300000000000000000000000000000000000000000000000000000000000002f70000000000000000000000000000079b000006f80000000000000000000004d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bf0000000000000000000000000000002f00000000000000000000000000000000000000000000000000000000000002c8000000000000000000000000000000000000000000000000000000000000002f00000000000000000000079b00000714000000000000000000000f2d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017500000000000007a500000000000003fd0000071400000f2d000002f40000000000000000000015ce00000000000000bf000000000000050d0000000000000000000000000000000000000000000000000000000000000000000006f800000000000004d00000217d00000000000000b90000000000000000000001150000000000000000000000000000000000000000000000600000000000000000000007a50000000000000000000000b6000002c8000004ff0000014a000006f80000217d000004d00000000000001869000000000000079b0000008a0000107b000003ea00000000000000000000000000000000000000000000000000000000000000000000006000000000000000b900000000000000000000050d0000000000000000000000ef00000000000000000000029900000000000000000000000000000000000000000000000000000000000000bf00000000000001060000079b000000000000000000002bb1000000e6000002f70000000000000000000000ef00000299000000000000000000000000000000000000000000000000000008a600002bb1000005d6000000000000000000000000000000000000000000000000000000000000000000000000000000300000002f0000000000000000000000bf0000079b0000010600000000000000600000079b0000008a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fd0000000000000000000017f60000d13e0000109200001869000000bf000002f400000000000008a60000e685000005d600001b02000007140000724d00000f2d0000b8a2000000000000000000000000000000000000000000000000000000000000010f0000000000000000000000000000030f000002ba0000000000000000000001ea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f0000000000000000000000000000001700000000000000000000000000000000000000000000000000000000000000f8000000000000000000000000000000000000000000000000000000000000001700000000000000000000030f0000027c0000000000000000000005f7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b6000000000000031700000000000001a10000027c000005f70000013c0000000000000000000007a1000000000000005f000000000000020b0000000000000000000000000000000000000000000000000000000000000000000002ba00000000000001ea00000bf6000000000000005a000000000000000000000086000000000000000000000000000000000000000000000030000000000000000000000317000000000000000000000057000000f8000001910000006c000002ba00000bf6000001ea00000000000007cf000000000000030f000000430000067100000194000000000000000000000000000000000000000000000000000000000000000000000030000000000000005a00000000000000000000020b0000000000000000000000690000000000000000000000e1000000000000000000000000000000000000000000000000000000000000005f000000000000007c0000030f000000000000000000000fe60000006f0000010f000000000000000000000069000000e10000000000000000000000000000000000000000000000000000038200000fe600000266000000000000000000000000000000000000000000000000000000000000000000000000000000180000001700000000000000000000005f0000030f0000007c00000000000000300000030f0000004300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a100000000000000000000092000003ff400000668000007cf0000005f0000013c00000000000003820000461f00000266000009a10000027c0000230b000005f70000364e00000000000000000000000000000000000000000000000000000000000000580000000000000000000000000000012c000001000000000000000000000000b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f0000000000000000000000000000000b000000000000000000000000000000000000000000000000000000000000004d000000000000000000000000000000000000000000000000000000000000000b00000000000000000000012c000000ca00000000000000000000023900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057000000000000013200000000000000a3000000ca000002390000008000000000000000000000026a000000000000002f00000000000000ca00000000000000000000000000000000000000000000000000000000000000000000010000000000000000b8000003e9000000000000002b00000000000000000000003f0000000000000000000000000000000000000000000000180000000000000000000001320000000000000000000000280000004d000000690000001d00000100000003e9000000b8000000000000022e000000000000012c000000200000025f0000009b000000000000000000000000000000000000000000000000000000000000000000000018000000000000002b0000000000000000000000ca00000000000000000000002a000000000000000000000042000000000000000000000000000000000000000000000000000000000000002f00000000000000390000012c000000000000000000000557000000340000005800000000000000000000002a000000420000000000000000000000000000000000000000000000000000015900000557000000f10000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000b00000000000000000000002f0000012c0000003900000000000000180000012c0000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a300000000000000000000033d000011ae000002510000022e0000002f00000080000000000000015900001323000000f100000322000000ca000009a40000023900000e2d00000000000000000000000000000000000000000000000000000000000000190000000000000000000000000000006b0000005500000000000000000000003f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017000000000000000000000000000000050000000000000000000000000000000000000000000000000000000000000014000000000000000000000000000000000000000000000000000000000000000500000000000000000000006b000000370000000000000000000000c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028000000000000006f000000000000003b00000037000000c4000000320000000000000000000000a700000000000000170000000000000049000000000000000000000000000000000000000000000000000000000000000000000055000000000000003f0000011e000000000000001400000000000000000000001c00000000000000000000000000000000000000000000000c00000000000000000000006f000000000000000000000011000000140000001400000005000000550000011e0000003f000000000000007c000000000000006b0000000f000000cc0000003700000000000000000000000000000000000000000000000000000000000000000000000c000000000000001400000000000000000000004900000000000000000000000e00000000000000000000000f000000000000000000000000000000000000000000000000000000000000001700000000000000190000006b000000000000000000000198000000170000001900000000000000000000000e0000000f0000000000000000000000000000000000000000000000000000007a000001980000005800000000000000000000000000000000000000000000000000000000000000000000000000000006000000050000000000000000000000170000006b00000019000000000000000c0000006b0000000f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b0000000000000000000001090000043c000000c10000007c0000001700000032000000000000007a0000047700000058000000e30000003700000240000000c40000031b0000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000220000001800000000000000000000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b00000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000020000000000000000000000220000000c00000000000000000000003b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011000000000000002400000000000000120000000c0000003b00000013000000000000000000000022000000000000000b0000000000000018000000000000000000000000000000000000000000000000000000000000000000000018000000000000001200000041000000000000000900000000000000000000000b00000000000000000000000000000000000000000000000600000000000000000000002400000000000000000000000600000004000000020000000000000018000000410000001200000000000000110000000000000022000000070000003b000000110000000000000000000000000000000000000000000000000000000000000000000000060000000000000009000000000000000000000018000000000000000000000003000000000000000000000002000000000000000000000000000000000000000000000000000000000000000b000000000000000a0000002200000000000000000000006500000009000000060000000000000000000000030000000200000000000000000000000000000000000000000000000000000026000000650000001c000000000000000000000000000000000000000000000000000000000000000000000000000000030000000200000000000000000000000b000000220000000a000000000000000600000022000000070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012000000000000000000000048000000d000000034000000110000000b000000130000000000000026000000d20000001c000000330000000c000000660000003b000000840000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000090000000500000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000090000000300000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000090000000000000003000000030000000e0000000600000000000000000000000300000000000000050000000000000007000000000000000000000000000000000000000000000000000000000000000000000005000000000000000300000009000000000000000400000000000000000000000300000000000000000000000000000000000000000000000300000000000000000000000900000000000000000000000100000001000000000000000000000005000000090000000300000000000000000000000000000009000000030000000e00000003000000000000000000000000000000000000000000000000000000000000000000000003000000000000000400000000000000000000000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000003000000090000000000000000000000120000000200000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00000012000000060000000000000000000000000000000000000000000000000000000000000000000000000000000100000001000000000000000000000005000000090000000300000000000000030000000900000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000f0000001b00000009000000000000000500000006000000000000000a0000001c000000060000000600000003000000090000000e0000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000100000000000000020000000100000000000000000000000000000000000000020000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000010000000200000001000000000000000000000000000000000000000000000000000000000000000000000002000000000000000100000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000010000000000000000000000010000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000002000000010000000000000000000000020000000200000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000200000001000000000000000000000002000000010000000000000002000000020000000000000001000000000000000100000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def table (i : ℕ) := (tableData >>> (32*i)) % 4294967296

def score (h s : ℕ) : ℕ := table (239*h+s)
end Slanted.Cert

namespace Slanted.Cert
private def shapeIDData : ℕ := 0x339ceb5add11bdd928b48d6d18dad2108a1b5ad211ad691294a393673936739367381e312318ea59cc65194631a47318d231a54456d6bded7b0ed6b54d2b5ad6b54631c51434a46348c6918d118cc79c14b52a7039a70318d231a4631a431c4c68420f34210798d0841e30b9094214b528c73198d630c7318c7318c73194b52909420c7318c7318c731863190a420c630882100000
def shapeID (i : ℕ) : ℕ := (shapeIDData >>> (5*i)) % 32
private def shapePartData : ℕ := 0x9109a2034404082890d12122424882110da2120430880110002092422482510ca20a4434882d111a209042208681040210041408
def shapePart (i : ℕ) : ℕ := (shapePartData >>> (15*i)) % 32768
private def expandedCodeData : ℕ := 0xaaaaaa1aaaaaaa1aaaaaaa1aaa8aaa1aaa8a881aaa8a881aaa8a881aaa8a221aa99a991aa99a991aa99a991aa98a991aa98a881aa98a881aa98a881aa98a221aa9999919a9999919a9999919a9899919a9898819a9898819a9898819a9892219a9909910a9909910a9909910a9809910a9808810a9808810a9808810a9802210aaaaaa10aaaaaa10aaaaaa10aa8aaa10aaaaaa10aa8a8a10aaaa3a10aa8a3a10aaaaaa10a99a9a10a9aa9a10a98a9a10a9aaaa10a98a8a10a9aa3a10a98a3a10a9999910a9999910a9999910a9899910a9999910a9898910a9993910a9893910a9999910a9929210a9889810a9829210a9888810a9828210a9883810a9823210aaaaaa1aaaaaa21aaa8aa81aaa8aa21aaa8a881aaa8a821aaa8a381aaa8a321aa99a991aa99a921aa98a981aa98a921aa98a881aa98a821aa98a381aa98a321aa9999919a9999219a9899819a9899219a9898819a9898219a9893819a9893219a9909910a9909210a9809810a9809210a9808810a9808210a9803810a9803210aaaaaa1aaaaaaa1aaaaaaa1aaa8aaa1aaaaaaa1aaa8a8a1aaaaa2a1aaa8a2a1aaaaaaa1aa99a9a1aa9aa9a1aa98a9a1aa9aaaa1aa98a8a1aa9aa2a1aa98a2a1aa9999919a9999919a9999919a9899919a9999919a9898919a9992919a9892919a9999919a9909010a9889818a9809010a9888818a9808010a9882818a9802010aaaaaaa0aaaaaaa0aaaaaaa0aa8aaaa0aaaaaaa0aa8a8aa0aaaa2aa0aa8a2aa0aaaaaaa0a99a9aa0a9aa9aa0a98a9aa0a9aaaaa0a98a8aa0a9aa2aa0a98a2aa0a9999990a9999990a9999990a9899990a9999990a9898990a9992990a9892990a9999990a9919110a9889880a9819110a9888880a9818110a9882880a9812110aaaaaaa0aaaaa110aa8aa880aa8aa110aa8a8880aa8a8110aa8a2880aa8a2110a99a9990a99a9110a98a9880a98a9110a98a8880a98a8110a98a2880a98a2110a9999990a9999110a9899880a9899110a9898880a9898110a9892880a9892110a9939990a9939110a9839880a9839110a9838880a9838110a9832880a9832110aaaaaaa0aaaaa110aa8aa880aa8aa110aaaaaaa0aaaaa110aa8aa880aa8aa110aaaaaaa0aaaaa110aa8aa880aa8aa110a9aaaaa0a9aaa110a98aa880a98aa110a9999990a9999110a9899880a9899110a9999990a9999110a9899880a9899110a9999990a9999110a9899880a9899110a9888880a9888110a9822880a9822110aaaaaa10aaaaaa10aaaaaa10aa8aaa10aaaaaa10aaaaaa10aaaaaa10aa8aaa10aaaaaa10aaaaaa10aaaaaa10aa8aaa10a9aaaa10a9aaaa10a9aaaa10a98aaa10a9999910a9999910a9999910a9899910a9999910a9999910a9999910a9899910a9999910a9999910a9999910a9899910a9888810a9888810a9888810a9822210aaaaaaaaaaaaa2aaaa8aa8aaaa8aa2aaaa8a88a8aa8a82a8aa8a08a0aa8a02a0a99a99a9a99a92a9a98a98a9a98a92a9a98a88a8a98a82a8a98a08a0a98a02a0a9999999a9999299a9899899a9899299a9898898a9898298a9890890a9890290a9919919a9919219a9819819a9819219a9818818a9818218a9810810a9810210aaaaaa10aaaaa210aa8aa810aa8aa210aaaaaa10aaaaa210aa8aa810aa8aa210aaaaaa10aaaaa210aa8aa810aa8aa210a9aaaa10a9aaa210a98aa810a98aa210a9999910a9999210a9899810a9899210a9999910a9999210a9899810a9899210a9999910a9999210a9899810a9899210a9888810a9888210a9833810a9833210aaaaaa1aaaaaa010aa8aa818aa8aa010aaaaaa1aaaaaa010aa8aa818aa8aa010aaaaaa1aaaaaa010aa8aa818aa8aa010a9aaaa1aa9aaa010a98aa818a98aa010a9999919a9999010a9899818a9899010a9999919a9999010a9899818a9899010a9999919a9999010a9899818a9899010a9888818a9888010a9822818a9822010aaaaaa1aaaaaa21aaa8aa81aaa8aa21aaa8a8818aa8a8218aa8a0810aa8a0210a99a9919a99a9219a98a9819a98a9219a98a8818a98a8218a98a0810a98a0210a9999919a9999219a9899819a9899219a9898818a9898218a9890810a9890210a9939919a9939219a9839819a9839219a9838818a9838218a9830810a9830210aaaaaa1aaaaaa21aaa8aa81aaa8aa21aaaaaaa1aaaaaa21aaa8aa81aaa8aa21aaaaaaa1aaaaaa21aaa8aa81aaa8aa21aa9aaaa1aa9aaa21aa98aa81aa98aa21aa9999919a9999219a9899819a9899219a9999919a9999219a9899819a9899219a9999919a9999219a9899819a9899219a9888818a9888218a9800810a9800210aaaaaa1aaaaaaa1aaaaaaa1aaa8aaa1aaaaaaa1aaaaaaa1aaaaaaa1aaa8aaa1aaaaaaa1aaaaaaa1aaaaaaa1aaa8aaa1aa9aaaa1aa9aaaa1aa9aaaa1aa98aaa1aa9999919a9999919a9999919a9899919a9999919a9999919a9999919a9899919a9999919a9999919a9999919a9899919a9888818a9888818a9888818a9800010aaaaaaa0aaaaaaa0aaaaaaa0aa8aaaa0aaaaaaa0aaaaaaa0aaaaaaa0aa8aaaa0aaaaaaa0aaaaaaa0aaaaaaa0aa8aaaa0a9aaaaa0a9aaaaa0a9aaaaa0a98aaaa0a9999990a9999990a9999990a9899990a9999990a9999990a9999990a9899990a9999990a9999990a9999990a9899990a9888880a9888880a9888880a9811110aaaaaaa0aaaaaaa0aaaaaaa0aa8aaaa0aa8a8880aa8a8880aa8a8880aa8a1110a99a9990a99a9990a99a9990a98a9990a98a8880a98a8880a98a8880a98a1110a9999990a9999990a9999990a9899990a9898880a9898880a9898880a9891110a9929990a9929990a9929990a9829990a9828880a9828880a9828880a9821110aaaaaaa0aaaaa2a0aa8aa8a0aa8aa2a0aaaaaaa0aaaaa2a0aa8aa8a0aa8aa2a0aaaaaaa0aaaaa2a0aa8aa8a0aa8aa2a0a9aaaaa0a9aaa2a0a98aa8a0a98aa2a0a9999990a9999290a9899890a9899290a9999990a9999290a9899890a9899290a9999990a9999290a9899890a9899290a9888880a9888280a9811810a9811210aaaaaaa0aaaaa2a0aa8aa8a0aa8aa2a0aa8a8880aa8a8280aa8a1810aa8a1210a99a9990a99a9290a98a9890a98a9290a98a8880a98a8280a98a1810a98a1210a9999990a9999290a9899890a9899290a9898880a9898280a9891810a9891210a9939990a9939290a9839890a9839290a9838880a9838280a9831810a9831210aaaaaaa0aaaaaaa0aaaaaaa0aa8aaaa0aa8a88a0aa8a88a0aa8a88a0aa8a22a0a99a99a0a99a99a0a99a99a0a98a99a0a98a88a0a98a88a0a98a88a0a98a22a0a9999990a9999990a9999990a9899990a9898890a9898890a9898890a9892290a9919910a9919910a9919910a9819910a9818810a9818810a9818810a9812210aaaaaa10aaaaaa10aaaaaa10aa8aaa10aa8a8810aa8a8810aa8a8810aa8a2210a99a9910a99a9910a99a9910a98a9910a98a8810a98a8810a98a8810a98a2210a9999910a9999910a9999910a9899910a9898810a9898810a9898810a9892210a9939910a9939910a9939910a9839910a9838810a9838810a9838810a9832210aaaaaaa0aaaaa2a0aa8aa8a0aa8aa2a0aa8a88a0aa8a82a0aa8a38a0aa8a32a0a99a99a0a99a92a0a98a98a0a98a92a0a98a88a0a98a82a0a98a38a0a98a32a0a9999990a9999290a9899890a9899290a9898890a9898290a9893890a9893290a9919910a9919210a9819810a9819210a9818810a9818210a9813810a9813210aaaaaa10aaaaa210aa8aa810aa8aa210aa8a8810aa8a8210aa8a3810aa8a3210a99a9910a99a9210a98a9810a98a9210a98a8810a98a8210a98a3810a98a3210a9999910a9999210a9899810a9899210a9898810a9898210a9893810a9893210a9949910a9949210a9849810a9849210a9848810a9848210a9843810a9843210aaaaaaaaaaaaa0a0aa8aa8a8aa8aa0a0aaaaaaaaaaaaa0a0aa8aa8a8aa8aa0a0aaaaaaaaaaaaa0a0aa8aa8a8aa8aa0a0a9aaaaaaa9aaa0a0a98aa8a8a98aa0a0a9999999a9999090a9899898a9899090a9999999a9999090a9899898a9899090a9999999a9999090a9899898a9899090a9888888a9888080a9811818a9811010aaaaaaaaaaaaa0a0aa8aa8a8aa8aa0a0aa8a8888aa8a8080aa8a1818aa8a1010a99a9999a99a9090a98a9898a98a9090a98a8888a98a8080a98a1818a98a1010a9999999a9999090a9899898a9899090a9898888a9898080a9891818a9891010a9929999a9929090a9829898a9829090a9828888a9828080a9821818a9821010aaaaaa1aaaaaa010aa8aa818aa8aa010aa8a8818aa8a8010aa8a2818aa8a2010a99a9919a99a9010a98a9818a98a9010a98a8818a98a8010a98a2818a98a2010a9999919a9999010a9899818a9899010a9898818a9898010a9892818a9892010a9939919a9939010a9839818a9839010a9838818a9838010a9832818a9832010aaaaaaaaaaaaaaaaaaaaaaaaaa8aaaaaaa8a88a8aa8a88a8aa8a88a8aa8a00a0a99a99a9a99a99a9a99a99a9a98a99a9a98a88a8a98a88a8a98a88a8a98a00a0a9999999a9999999a9999999a9899999a9898898a9898898a9898898a9890090a9919919a9919919a9919919a9819919a9818818a9818818a9818818a9810010aaaaaa1aaaaaaa1aaaaaaa1aaa8aaa1aaa8a8818aa8a8818aa8a8818aa8a0010a99a9919a99a9919a99a9919a98a9919a98a8818a98a8818a98a8818a98a0010a9999919a9999919a9999919a9899919a9898818a9898818a9898818a9890010a9929919a9929919a9929919a9829919a9828818a9828818a9828818a9820010aaaaaaaaaaaaa0a0aa8aa8a8aa8aa0a0aa8a88a8aa8a80a0aa8a28a8aa8a20a0a99a99a9a99a90a0a98a98a8a98a90a0a98a88a8a98a80a0a98a28a8a98a20a0a9999999a9999090a9899898a9899090a9898898a9898090a9892898a9892090a9919919a9919010a9819818a9819010a9818818a9818010a9812818a9812010
def expandedCode (i : ℕ) : ℕ := (expandedCodeData >>> (32*i)) % 4294967296
private def outTableData : ℕ := 0x80008000800880088008800888000048804880488068806880688068880002008200820083088308830883088800034883488348846884688468846888000248824882488368824883688800080002488348826884688268846888000800034883488348846883488468880008000348880004688800046888000800080000008800000888000008880008000800004888000068880000688800080008000200880003088800030888000800080003488800046888000468880008000800000080008000800880008008880008000000804880408068804080688800080002008200820083088200830888000800020083488340846883408468880008000124812481248128812481288800080001248148814481688144816888000800022482248224832882248328880008000224834883448468834484688800080001248248824483688244836888000800022483488344846883448468880008000224834883448468834484688800080008000800080008000800080008000800012482488244836881248248824483688124824882448368814482688344846882248348834484688224834883448468822483488344846883448468880008000248824882488368824882488248836882488248824883688268826882688468834883488348846883488348834884688348834883488468846884688468880000000800000408000120880001288800010088000108880001408800016888000100080002040800022088000328880002008800030888000340880004688800024888000368880002488800036888000248880003688800026888000468880003488800046888000348880004688800034888000468880004688800080008000000824882408368800082488240836880008248824083688040826883408468820083488340846882008348834084688200834883408468834084688800080000008800000888000240880003688800020088000308880003408800046888000200880003088800034088000468880008000800080008000800080008000800000088000008880000008800000888000000880000088800004088000068880002008800030888000200880003088800020088000308880003408800046888000000800080008008800080008000800880008000800080088040804080408068820082008200830882008200820083088200820082008308834083408340846881248124812481288124812481248128812481248124812881448144814481688224822482248328822482248224832882248224822483288344834483448468812481248124812882448244824483688224822482248328834483448344846882248224822483288344834483448468880008000800080008000800080008000124880001288800012488000128880001248800012888000144880001688800022488000328880002248800032888000224880003288800034488000468880001248800012888000244880003688800022488000328880003448800046888000224880003288800034488000468880008000800080008000800080008000800012481248124812881288128812888000148814881488168816881688168880002248224822483288328832883288800034883488348846884688468846888000248824882488368836883688368880003488348834884688468846884688800034883488348846884688468846888000800080008000800080008000800080001248800012888000128880008000800014888000168880001688800080008000224880003288800032888000800080003488800046888000468880008000800024888000368880003688800080008000348880004688800046888000800080003488800046888000468880008000800080008000800080008000800080008000000012481208128800001248120812880000124812081288020014481408168810002248220832881000224822083288100022482208328822003448340846880000124812081288120024482408368810002248220832882200344834084688100022482208328822003448340846888000800080008000800080008000800000082488240836882408368880008000200834883408468834084688800080002008348834084688340846888000800080008000800080008000800080008000000000000000004012081208120812881008100810081088140814081408168810001000100020402208220822083288200820082008308834083408340846880008000800080088240824082408368820082008200830883408340834084688200820082008308834083408340846888000800080008000800080008000800000001248120812881208128880008000100814881408168814081688800080001000224822083288220832888000800020083488340846883408468880008000
def outTable (i : ℕ) : ℕ := (outTableData >>> (16*i)) % 65536

def labelChar (q k v : ℕ) := (expandedCode (32*q+k) >>> (4*v)) % 16
def outPart (q k : ℕ) := outTable (32*q+k)
end Slanted.Cert

namespace Slanted.Merge
open Relation Cert

private theorem pathLabel {A : Type*} {r : A → A → Prop} (f : A → ℕ)
    (good : ∀ x y, r x y → f x = f y) {x y} (h : EqvGen r x y) : f x=f y := by
  induction h with
  | rel x y e => exact good x y e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ a b => exact a.trans b

private def paint (a b k : ℕ) := if k=a then b else k

private theorem join_edge {A : Type*} (r : A → A → Prop) (f : A → ℕ)
    (hf : ∀ x y, f x=f y ↔ EqvGen r x y) (p q x y : A) :
    paint (f p) (f q) (f x) = paint (f p) (f q) (f y) ↔
    EqvGen (fun a b => r a b ∨ (a=p ∧ b=q)) x y := by
  let e := fun a b => r a b ∨ (a=p ∧ b=q)
  have old {a b} (h : f a=f b) : EqvGen e a b :=
    EqvGen.mono (fun _ _ h => Or.inl h) _ _ ((hf _ _).mp h)
  have pq : EqvGen e p q := .rel _ _ (.inr ⟨rfl,rfl⟩)
  constructor
  · intro he
    by_cases hx : f x=f p
    · by_cases hy : f y=f p
      · exact old (hx.trans hy.symm)
      · simp only [paint,hx,if_pos,hy,if_false] at he
        exact .trans _ _ _ (old hx) (.trans _ _ _ pq (old he))
    · by_cases hy : f y=f p
      · simp only [paint,hx,if_false,hy,if_pos] at he
        exact .trans _ _ _ (old he) (.trans _ _ _ (.symm _ _ pq) (old hy.symm))
      · simpa only [paint,hx,hy,if_false] using (show f x=f y → EqvGen e x y from old) (by simpa [paint,hx,hy] using he)
  · apply pathLabel (fun a => paint (f p) (f q) (f a))
    intro a b h
    rcases h with h|⟨rfl,rfl⟩
    · exact congrArg _ ((hf _ _).mpr (.rel _ _ h))
    · simp [paint]

private abbrev Pair := Fin 3 × Fin 3
private def tailEnd (i : Fin 3) : Expanded := .inl (.inr i)
private def headEnd (j : Fin 3) : Expanded := .inr j
private def enabled (r s : ℕ) (e : Pair) := rowDigit r e.1.val = rowDigit s e.2.val
private def base (p : ℕ) : Expanded → Expanded → Prop
  | .inl i, .inl j => partDigit p (idxSlot i).val = partDigit p (idxSlot j).val
  | _, _ => False

private def relation (r p s : ℕ) : List Pair → Expanded → Expanded → Prop
  | [], x,y => base p x y
  | e::es,x,y => relation r p s es x y ∨
      (enabled r s e ∧ x=tailEnd e.1 ∧ y=headEnd e.2)

private def edges : List Pair := [(2,2),(2,1),(1,1),(1,0),(0,0)]

private def start (p i : ℕ) := if i<5 then partDigit p i else i+3
private def initial (p : ℕ) : Array ℕ := (Array.range 8).map (start p)
private def applyEdge (r s : ℕ) (e : Pair) (xs : Array ℕ) : Array ℕ :=
  if rowDigit r e.1.val = rowDigit s e.2.val then
    xs.map (paint (xs[2+e.1.val]?.getD 0) (xs[5+e.2.val]?.getD 0))
  else xs

private def labels (r p s : ℕ) : List Pair → Array ℕ
  | [] => initial p
  | e::es => applyEdge r s e (labels r p s es)

def finalLabel (r p s v : ℕ) : ℕ := ((labels r p s edges)[v]?).getD 0

private theorem label_size (r p s : ℕ) (es : List Pair) : (labels r p s es).size = 8 := by
  induction es with
  | nil => simp [labels,initial]
  | cons e es ih => simp [labels,applyEdge]; split <;> simp [ih]

private theorem start_eq (p : ℕ) (x y : Expanded) :
    start p (idxExp x).val = start p (idxExp y).val ↔ EqvGen (base p) x y := by
  constructor
  · intro h
    rcases x with i|i <;> rcases y with j|j
    · exact .rel _ _ (by simpa [base,start,idxExp,(idxSlot i).isLt,(idxSlot j).isLt] using h)
    · have := Nat.mod_lt (p >>> (3*(idxSlot i).val)) (by decide : 0<8)
      simp [start,idxExp,(idxSlot i).isLt,partDigit] at h; omega
    · have := Nat.mod_lt (p >>> (3*(idxSlot j).val)) (by decide : 0<8)
      simp [start,idxExp,(idxSlot j).isLt,partDigit] at h; omega
    · have e : i=j := Fin.ext (by simpa [start,idxExp] using h)
      subst j; exact .refl _
  · apply pathLabel (fun z => start p (idxExp z).val)
    rintro (i|i) (j|j) h <;> first | contradiction | simpa [base,start,idxExp,(idxSlot i).isLt,(idxSlot j).isLt] using h

private theorem sound (r p s : ℕ) (es : List Pair) (x y : Expanded) :
    ((labels r p s es)[(idxExp x).val]?).getD 0 = ((labels r p s es)[(idxExp y).val]?).getD 0 ↔
    EqvGen (relation r p s es) x y := by
  induction es generalizing x y with
  | nil =>
    change _ ↔ EqvGen (base p) x y
    simpa [labels,initial,(idxExp x).isLt,(idxExp y).isLt] using start_eq p x y
  | cons e es ih =>
    let xs := labels r p s es
    let f (v : Expanded) := xs[(idxExp v).val]?.getD 0
    have hv (v : Expanded) : (idxExp v).val < xs.size := by rw [show xs.size=8 from label_size ..]; exact (idxExp v).isLt
    by_cases h : rowDigit r e.1.val = rowDigit s e.2.val
    · have step (v : Expanded) : ((labels r p s (e::es))[(idxExp v).val]?).getD 0 =
          paint (f (tailEnd e.1)) (f (headEnd e.2)) (f v) := by
        change (((applyEdge r s e xs)[_]?).getD 0) = _
        simp only [applyEdge,if_pos h,Array.getElem?_map,Array.getElem?_eq_getElem (hv v)]
        unfold f
        rw [Array.getElem?_eq_getElem (hv v)]
        rfl
      rw [step,step]
      simpa only [relation,enabled,h,true_and] using join_edge (relation r p s es) f ih (tailEnd e.1) (headEnd e.2) x y
    · simpa only [relation,enabled,h,false_and,or_false,labels,applyEdge,if_false] using ih x y

private theorem wire_cases (r : Fin 64) (p : ℕ) (s : Fin 64) (u v : Expanded) :
    relation r.val p s.val edges u v ↔ small (fun i => partDigit p (idxSlot i).val) (codeRow r) (codeRow s) u v := by
  have disj {α β : Type} (x:α) (y:β) : (Sum.inl x : α ⊕ β) ≠ Sum.inr y := by intro e; cases e
  have disj' {α β : Type} (x:α) (y:β) : (Sum.inr y : α ⊕ β) ≠ Sum.inl x := (disj x y).symm
  rcases u with (i|i)|i <;> rcases v with (j|j)|j <;>
    fin_cases i <;> fin_cases j <;>
    simp only [edges,relation,base,small,tailEnd,headEnd,wire,enabled,codeRow]
    <;> norm_num [Fin.ext_iff,disj,disj']

theorem finalLabel_eq_iff (r : Fin 64) (p : ℕ) (s : Fin 64) (u v : Expanded) :
    finalLabel r.val p s.val (idxExp u).val = finalLabel r.val p s.val (idxExp v).val ↔
    EqvGen (small (fun i => partDigit p (idxSlot i).val) (codeRow r) (codeRow s)) u v := by
  rw [← show relation r.val p s.val edges = small (fun i => partDigit p (idxSlot i).val) (codeRow r) (codeRow s) from
    funext fun x => funext fun y => propext (wire_cases r p s x y)]
  exact sound _ _ _ _ _ _

private def bitPack (a b c d e : Bool) : ℕ :=
  a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat

def mask (r s : ℕ) : ℕ :=
  bitPack (rowDigit r 0 == rowDigit s 0) (rowDigit r 1 == rowDigit s 0)
    (rowDigit r 1 == rowDigit s 1) (rowDigit r 2 == rowDigit s 1)
    (rowDigit r 2 == rowDigit s 2)

private theorem bits_ok : ∀ a b c d e : Bool,
    let z := bitPack a b c d e
    z.testBit 0 = a ∧ z.testBit 1 = b ∧ z.testBit 2 = c ∧
    z.testBit 3 = d ∧ z.testBit 4 = e := by decide +kernel

private def byMask (m : ℕ) (e : Pair) (xs : Array ℕ) : Array ℕ :=
  if m.testBit (e.1.val+e.2.val) then
    xs.map (paint (xs[2+e.1.val]?.getD 0) (xs[5+e.2.val]?.getD 0))
  else xs

private def masked (p m : ℕ) : List Pair → Array ℕ
  | [] => initial p
  | e::es => byMask m e (masked p m es)

def finalLabelOf (p m v : ℕ) := ((masked p m edges)[v]?).getD 0

theorem finalLabelOf_mask (r p s v : ℕ) :
    finalLabelOf p (mask r s) v = finalLabel r p s v := by
  have hb := bits_ok (rowDigit r 0 == rowDigit s 0) (rowDigit r 1 == rowDigit s 0)
    (rowDigit r 1 == rowDigit s 1) (rowDigit r 2 == rowDigit s 1) (rowDigit r 2 == rowDigit s 2)
  obtain ⟨h0,h1,h2,h3,h4⟩ := hb
  have flag (e : Pair) (he : e ∈ edges) : (mask r s).testBit (e.1.val+e.2.val) =
      (rowDigit r e.1.val == rowDigit s e.2.val) := by
    simp only [edges,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl
    · exact h4
    · exact h3
    · exact h2
    · exact h1
    · exact h0
  have step (e : Pair) (he : e ∈ edges) (a : Array ℕ) : byMask (mask r s) e a = applyEdge r s e a := by
    simp only [byMask,applyEdge,flag e he,beq_iff_eq]
  have eq (es : List Pair) (sub : ∀ e ∈ es, e ∈ edges) :
      masked p (mask r s) es = labels r p s es := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [masked,labels,step _ (sub _ (List.mem_cons_self ..)),ih (fun j hj => sub j (List.mem_cons_of_mem _ hj))]
  unfold finalLabelOf finalLabel
  rw [eq _ (fun _ h => h)]

end Slanted.Merge


namespace Slanted.Cert

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def covered (q k : ℕ) : Prop := ∀ z : Expanded, ∃ i : Slot,
  labelChar q k (idxExp z).val = labelChar q k (idxExp (keep i)).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def partitionOK (q k : ℕ) : Prop := ∀ i j : Slot,
  partDigit (outPart q k) (idxSlot i).val = partDigit (outPart q k) (idxSlot j).val ↔
    labelChar q k (idxExp (keep i)).val = labelChar q k (idxExp (keep j)).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
instance (q k : ℕ) : Decidable (covered q k) := by unfold covered; infer_instance
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
instance (q k : ℕ) : Decidable (partitionOK q k) := by unfold partitionOK; infer_instance

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def checkShape (q k : ℕ) := decide ((outPart q k < 32768 ↔ covered q k) ∧
  (outPart q k < 32768 → partitionOK q k))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem checkShape_all (q : ℕ) (hq : q < 28) : (List.range 32).all (checkShape q) = true := by
  interval_cases q <;> decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem shape_spec (q k : ℕ) (hq : q<28) (hk : k<32) :
    (outPart q k < 32768 ↔ covered q k) ∧ (outPart q k < 32768 → partitionOK q k) := by
  have hh := checkShape_all q hq
  exact of_decide_eq_true (List.all_eq_true.mp hh k (List.mem_range.mpr hk))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem row_bound (s : State) : rowCode s.val < 64 := Nat.mod_lt _ (by decide)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem id_spec (s : State) : shapeID s.val < 28 ∧ shapePart (shapeID s.val) = partCode s.val := by
  revert s; decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem row_as (s : State) : row s = codeRow ⟨rowCode s.val,row_bound s⟩ := rfl
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem row_init (c : Fin 4) : row (initial c) = initialRow c := by
  revert c; decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem repr_init (c : Fin 4) (i j : Slot) : repr (initial c) i = repr (initial c) j ↔
    initialIndex i = initialIndex j := by
  revert c i j; decide +kernel
end Slanted.Cert

namespace Slanted.Cert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
def checkLabel (q k v : ℕ) := labelChar q k v == Merge.finalLabelOf (shapePart q) k v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
def testLabelRow (q : ℕ) := (List.range 32).all (fun k => (List.range 8).all (checkLabel q k))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checkLabel_all (q : ℕ) (hq : q < 28) : testLabelRow q = true := by
  interval_cases q <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem correct_label {q k v : ℕ} (hq : q<28) (hk : k<32) (hv : v<8) :
    labelChar q k v = Merge.finalLabelOf (shapePart q) k v := by
  have hh := checkLabel_all q hq
  exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp hh k (List.mem_range.mpr hk)) v (List.mem_range.mpr hv))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
def maskFor (s y : ℕ) := Merge.mask (rowCode s) y
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
def transferOK (s y : ℕ) : Prop :=
  let k := maskFor s y
  let t := nextCode s y
  let p := outPart (shapeID s) k
  k<32 ∧ (t<238 ↔ p<32768) ∧ (t<238 → rowCode t=y ∧ partCode t=p)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
instance (s y : ℕ) : Decidable (transferOK s y) := by unfold transferOK; infer_instance
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
def transferBlock (q : ℕ) := (List.range 16).all (fun u =>
  let s := q*16+u
  s ≥ 238 || (List.range 64).all (fun y => decide (transferOK s y)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem transferBlock_all (q : ℕ) (hq : q < 15) : transferBlock q = true := by
  interval_cases q <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem transfer_spec (s : State) (y : Fin 64) : transferOK s.val y.val := by
  have hq : s.val/16 < 15 := by omega
  generalize hqeq : s.val/16 = q at *
  have hh : transferBlock q = true := transferBlock_all q hq
  have hi := List.all_eq_true.mp hh (s.val%16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have he : q*16+s.val%16=s.val := by omega
  change (decide (q*16+s.val%16 ≥ 238) || _) = true at hi
  simp only [he,Nat.not_le.mpr s.isLt,decide_false,Bool.false_or] at hi
  exact of_decide_eq_true (List.all_eq_true.mp hi y.val (List.mem_range.mpr y.isLt))
end Slanted.Cert


namespace Slanted.Cert

private theorem label_rel (s : State) (y : Row) (z w : Expanded) :
    (labelChar (shapeID s.val) (maskFor s.val (encodeRow y).val) (idxExp z).val =
      labelChar (shapeID s.val) (maskFor s.val (encodeRow y).val) (idxExp w).val) ↔
    Relation.EqvGen (small (repr s) (row s) y) z w := by
  have ok := transfer_spec s (encodeRow y)
  have hm : maskFor s.val (encodeRow y).val < 32 := ok.1
  obtain ⟨hq,hp⟩ := id_spec s
  rw [correct_label hq hm (idxExp z).isLt,correct_label hq hm (idxExp w).isLt,hp]
  simp only [maskFor,Merge.finalLabelOf_mask]
  have eqr : repr s = (fun i => partDigit (partCode s.val) (idxSlot i).val) := rfl
  rw [eqr]
  simpa only [code_encode,← row_as] using Merge.finalLabel_eq_iff
    ⟨rowCode s.val,row_bound s⟩ (partCode s.val) (encodeRow y) z w

private theorem live_rel (s : State) (y : Row) :
    covered (shapeID s.val) (maskFor s.val (encodeRow y).val) ↔
    ∀ z, ∃ i, Relation.EqvGen (small (repr s) (row s) y) z (keep i) := by
  unfold covered; simp_rw [label_rel]

private theorem none_spec (s : State) (y : Row) : next s y = none ↔
    ¬ ∀ z, ∃ i, Relation.EqvGen (small (repr s) (row s) y) z (keep i) := by
  have tableOK := transfer_spec s (encodeRow y)
  have coverOK := (shape_spec _ _ (id_spec s).1 tableOK.1).1
  rw [← live_rel,← coverOK,← tableOK.2.1]
  unfold next; dsimp only; split <;> simp_all

private theorem some_spec {s t : State} {y : Row} (ht : next s y = some t) :
    row t = y ∧ ∀ i j, repr t i = repr t j ↔
      Relation.EqvGen (small (repr s) (row s) y) (keep i) (keep j) := by
  unfold next at ht; dsimp only at ht
  split at ht
  next h =>
    cases ht
    have ok := transfer_spec s (encodeRow y)
    have hp := (shape_spec _ _ (id_spec s).1 ok.1).2 (ok.2.1.mp h)
    obtain ⟨hr,ht⟩ := ok.2.2 h
    constructor
    · rw [row_as]
      exact (congrArg codeRow (Fin.ext hr)).trans (code_encode y)
    · intro i j
      rw [← label_rel]
      change partDigit (partCode _) _ = partDigit (partCode _) _ ↔ _
      rw [ht]
      exact hp i j
  next => contradiction

def auto : Automaton State where
  row := row
  repr := repr
  initial := initial
  next := next
  initialRow := row_init
  initialEq := repr_init
  none_iff := none_spec
  some_row := fun _ _ _ ht => (some_spec ht).1
  some_eq := fun _ _ _ ht => (some_spec ht).2
end Slanted.Cert


namespace Slanted.Cert

def successors (s : ℕ) := (List.range 64).map (nextCode s)
def stepV (f : ℕ → ℕ) (s : ℕ) := ((successors s).map f).sum
def W : ℕ → ℕ → ℕ
  | 0,s => score 0 s
  | h+1,s => stepV (W h) s

def admits (s : State) : Prop := row s 0 = 1 ∧ row s 2 = 3 ∧
  ∀ i, repr s (.inr i) = repr s (root (row s i))
instance decAdmits (s : State) : Decidable (admits s) := by unfold admits; infer_instance

def fits (v : ℕ → ℕ) : Prop :=
  v 9+63*v 7+363*v 5+377*v 3+60*v 1 = 12*v 8+190*v 6+456*v 4+198*v 2+8*v 0
instance (v : ℕ → ℕ) : Decidable (fits v) := by unfold fits; infer_instance

def sigma (h : ℕ) := ∑ c : Fin 4, W h c.val


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem accept_seed (s : State) : score 0 s.val = if admits s then 1 else 0 := by
  revert s
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem edge_bound_aux : (List.range 239).all (fun s =>
    (List.range 64).all (fun y => decide (nextCode s y ≤ 238))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem succ_bound {s u : ℕ} (hs : s ≤ 238) (h : u ∈ successors s) : u ≤ 238 := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp edge_bound_aux s
    (List.mem_range.mpr (by omega))) y hy)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem sentinel_seed : score 0 238 = 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem W_dead (h : ℕ) : W h 238 = 0 := by
  induction h with
  | zero => exact sentinel_seed
  | succ h ih => simp [W,stepV,successors,List.map_map,Function.comp_def,nextCode,ih]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def verifyStep (h s : ℕ) := score (h+1) s == stepV (score h) s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem verifyStep_all (h : ℕ) (hh : h < 13) : (List.range 239).all (verifyStep h) = true := by
  interval_cases h <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem step_score {h s : ℕ} (hh : h < 13) (hs : s ≤ 238) :
    score (h+1) s = stepV (score h) s := by
  have allh := verifyStep_all h hh
  exact eq_of_beq (List.all_eq_true.mp allh s (List.mem_range.mpr (by omega)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem W_score (h s : ℕ) (hh : h < 14) (hs : s ≤ 238) : W h s = score h s := by
  induction h generalizing s with
  | zero => rfl
  | succ h ih =>
    rw [W,step_score (by omega) hs]
    unfold stepV
    congr 1
    exact List.map_congr_left (fun u hu => ih u (by omega) (succ_bound hs hu))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem fits_seed_aux : (List.range 239).all (fun s =>
    decide (fits (fun j => score (4+j) s))) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem fits_sum (f : ℕ → ℕ → ℕ) (l : List ℕ) (h : ∀ i ∈ l, fits (fun j => f j i)) :
    fits (fun j => (l.map (f j)).sum) := by
  induction l with
  | nil => simp [fits]
  | cons i l ih =>
    have h₁ := h i (by simp)
    have h₂ := ih (fun i him => h i (by simp [him]))
    simp only [fits,List.map_cons,List.sum_cons] at *
    omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem W_fits (h s : ℕ) (hs : s ≤ 238) : fits (fun j => W (4+h+j) s) := by
  induction h generalizing s with
  | zero =>
    have hh := of_decide_eq_true (List.all_eq_true.mp fits_seed_aux s (List.mem_range.mpr (by omega)))
    change fits (fun j => W (4+j) s)
    unfold fits
    dsimp only
    rw [W_score (4+0) s (by decide) hs, W_score (4+1) s (by decide) hs, W_score (4+2) s (by decide) hs, W_score (4+3) s (by decide) hs, W_score (4+4) s (by decide) hs, W_score (4+5) s (by decide) hs, W_score (4+6) s (by decide) hs, W_score (4+7) s (by decide) hs, W_score (4+8) s (by decide) hs, W_score (4+9) s (by decide) hs]
    exact hh
  | succ h ih =>
    have he (j : ℕ) : W (4+(h+1)+j) s = ((successors s).map (W (4+h+j))).sum := by
      rw [show 4+(h+1)+j=(4+h+j)+1 by omega]; rfl
    simp only [he]
    exact fits_sum _ _ (fun u hu => ih u (succ_bound hs hu))
end Slanted.Cert

namespace Slanted.Cert

theorem ways_eq (A : Automaton State) (hrow : A.row = row) (hrep : A.repr = repr)
    (hnext : A.next = next) (h : ℕ) (s : State) : ways A h s = W h s.val := by
  induction h generalizing s with
  | zero =>
    have ha : accepts A s ↔ admits s := by simp [accepts,admits,hrow,hrep]
    simp only [ways,ha,W,accept_seed]
  | succ h ih =>
    rw [ways,W]
    have one (y : Row) :
        ((A.next s y).map (ways A h)).getD 0 = W h (nextCode s.val (encodeRow y).val) := by
      rw [hnext]; unfold next; dsimp only
      split
      next hl => simpa using ih ⟨_,hl⟩
      next hl =>
        have hh := succ_bound (s := s.val) s.isLt.le (List.mem_map.mpr
          ⟨(encodeRow y).val,List.mem_range.mpr (encodeRow y).isLt,rfl⟩)
        have ht : nextCode s.val (encodeRow y).val = 238 := by omega
        simp [ht,W_dead]
    simp_rw [one]
    rw [show (∑ y : Row, W h (nextCode s.val (encodeRow y).val)) =
        ∑ k : Fin 64, W h (nextCode s.val k.val) from
      Fintype.sum_equiv rowEquiv _ _ (fun _ => rfl)]
    rw [Fin.sum_univ_eq_sum_range (fun i => W h (nextCode s.val i)) 64]
    unfold stepV successors
    rw [List.map_map,← List.sum_toFinset _ List.nodup_range]
    rfl

end Slanted.Cert

namespace SlantFormulas
open OMA.S_oeis_a165386 PowerSeries
def closed (n : ℕ) : ℚ := (-314880 + 315315 * (2 : ℚ) ^ n - (139264 + 79785 * (2 : ℚ) ^ n) * (n : ℚ) +
        5 * (-5248 + 1323 * (2 : ℚ) ^ n) * (n : ℚ) ^ 2 - 3280 * (n : ℚ) ^ 3 -
        160 * (n : ℚ) ^ 4 - 16 * (n : ℚ) ^ 5) / 240

theorem source_of_rec
    (h2 : a 2 = 3)
    (h3 : a 3 = 40)
    (h4 : a 4 = 305)
    (h5 : a 5 = 1622)
    (h6 : a 6 = 6868)
    (h7 : a 7 = 25036)
    (h8 : a 8 = 82224)
    (h9 : a 9 = 250208)
    (h10 : a 10 = 718536)
    (h11 : a 11 = 1972132)
    (h12 : a 12 = 5220384)
    (rec : (∀ n : ℕ, 13 ≤ n →
      (a n : ℤ) = 12 * a (n - 1) - 63 * a (n - 2) + 190 * a (n - 3) - 363 * a (n - 4) +
        456 * a (n - 5) - 377 * a (n - 6) + 198 * a (n - 7) - 60 * a (n - 8) + 8 * a (n - 9))) : type_of% @OMA.S_oeis_a165386.main := by
  have step (k : ℕ) : (a (k+13) : ℤ) = 12*a (k+12) - 63*a (k+11) + 190*a (k+10) - 363*a (k+9) + 456*a (k+8) - 377*a (k+7) + 198*a (k+6) - 60*a (k+5) + 8*a (k+4) := by
    simpa using rec (k+13) (by omega)
  refine ⟨rec, ?_, ?_⟩
  · let F : PowerSeries ℚ := mk (fun n => if n < 2 then 0 else (a n : ℚ))
    change F*_ = _
    have lhs : F*((1-X)^6*(1-2*X)^3) = F - C (12:ℚ)*(F*X^1) + C (63:ℚ)*(F*X^2) - C (190:ℚ)*(F*X^3) + C (363:ℚ)*(F*X^4) - C (456:ℚ)*(F*X^5) + C (377:ℚ)*(F*X^6) - C (198:ℚ)*(F*X^7) + C (60:ℚ)*(F*X^8) - C (8:ℚ)*(F*X^9)  := by simp only [map_ofNat]; ring
    have rhs : (X:PowerSeries ℚ)^2*(3+4*X+14*X^2-88*X^3+108*X^4+8*X^5-98*X^6+60*X^7+9*X^8-16*X^9+4*X^10) = C (3:ℚ)*X^2 + C (4:ℚ)*X^3 + C (14:ℚ)*X^4 - C (88:ℚ)*X^5 + C (108:ℚ)*X^6 + C (8:ℚ)*X^7 - C (98:ℚ)*X^8 + C (60:ℚ)*X^9 + C (9:ℚ)*X^10 - C (16:ℚ)*X^11 + C (4:ℚ)*X^12  := by simp only [map_ofNat]; ring
    rw [lhs,rhs]
    ext n
    simp only [map_add,map_sub]
    simp only [coeff_C_mul_X_pow]
    simp only [coeff_C_mul,coeff_mul_X_pow', F, coeff_mk]
    by_cases hn : n ≤ 12
    · interval_cases n <;> norm_num [h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
    obtain ⟨k,rfl⟩ : ∃ k, n=k+13 := ⟨n-13,by omega⟩
    simp
    have hr := congrArg (Int.cast : ℤ → ℚ) (step k)
    push_cast at hr
    linarith only [hr]
  · intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      change (a n : ℚ) = closed n
      by_cases small : n ≤ 12
      · interval_cases n <;> norm_num [closed,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
      obtain ⟨k,rfl⟩ : ∃ k, n=k+13 := ⟨n-13,by omega⟩
      have er : (a (k+13) : ℚ) = 12*a (k+12) - 63*a (k+11) + 190*a (k+10) - 363*a (k+9) + 456*a (k+8) - 377*a (k+7) + 198*a (k+6) - 60*a (k+5) + 8*a (k+4) := by exact_mod_cast step k
      rw [er]
      change ∀ m < k+13, 3 < m → (a m : ℚ) = closed m at ih
      rw [ih (k+12) (by omega) (by omega),
          ih (k+11) (by omega) (by omega),
          ih (k+10) (by omega) (by omega),
          ih (k+9) (by omega) (by omega),
          ih (k+8) (by omega) (by omega),
          ih (k+7) (by omega) (by omega),
          ih (k+6) (by omega) (by omega),
          ih (k+5) (by omega) (by omega),
          ih (k+4) (by omega) (by omega)]
      norm_num [closed,pow_add,Nat.cast_add]
      ring
end SlantFormulas


namespace Slanted.Cert
open OMA.S_oeis_a165386

private def seedTotal (h : ℕ) := ∑ c : Fin 4, score h c.val

private theorem sigma_seed {h : ℕ} (bound : h < 14) : sigma h = seedTotal h := by
  unfold sigma seedTotal
  exact Finset.sum_congr rfl (fun c _ => W_score h c.val bound (by omega))

private theorem fits_congr {v w : ℕ → ℕ} (h : ∀ j, j < 10 → v j = w j) : fits v ↔ fits w := by
  unfold fits
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide),h 8 (by decide),h 9 (by decide)]

private theorem sigma_fits (k : ℕ) : fits (fun j => sigma (3+k+j)) := by
  cases k with
  | zero =>
    have cert : fits (fun j => seedTotal (3+j)) := by decide +kernel
    exact (fits_congr (v := fun j => sigma (3+0+j)) (w := fun j => seedTotal (3+j))
      (fun j hj => sigma_seed (by omega))).mpr cert
  | succ k =>
    have sums := fits_sum (fun j => W (4+k+j)) [0,1,2,3] (fun i hi =>
      W_fits k i (by simp at hi; omega))
    have eqs (j : ℕ) : sigma (3+(k+1)+j) = ([0,1,2,3].map (W (4+k+j))).sum := by
      rw [show 3+(k+1)+j = 4+k+j by omega]
      simp [sigma,Fin.sum_univ_four,Nat.add_assoc]
    change fits (fun j => sigma (3+(k+1)+j))
    exact (fits_congr (fun j _ => eqs j)).mpr sums

theorem full_of_sigma (h : ∀ n, a (n+1) = sigma n) :
    type_of% @OMA.S_oeis_a165386.main := by
  apply SlantFormulas.source_of_rec
  · rw [h 1,sigma_seed (by decide)]; decide +kernel
  · rw [h 2,sigma_seed (by decide)]; decide +kernel
  · rw [h 3,sigma_seed (by decide)]; decide +kernel
  · rw [h 4,sigma_seed (by decide)]; decide +kernel
  · rw [h 5,sigma_seed (by decide)]; decide +kernel
  · rw [h 6,sigma_seed (by decide)]; decide +kernel
  · rw [h 7,sigma_seed (by decide)]; decide +kernel
  · rw [h 8,sigma_seed (by decide)]; decide +kernel
  · rw [h 9,sigma_seed (by decide)]; decide +kernel
  · rw [h 10,sigma_seed (by decide)]; decide +kernel
  · rw [h 11,sigma_seed (by decide)]; decide +kernel
  · intro n hn
    obtain ⟨k,rfl⟩ : ∃ k, n=k+13 := ⟨n-13,by omega⟩
    have hrec := sigma_fits k
    have repl (j : ℕ) : sigma (3+k+j) = a (k+(4+j)) := by
      rw [←h,show 3+k+j+1=k+(4+j) by omega]
    have result := (fits_congr (fun j _ => repl j)).mp hrec
    unfold fits at result
    rw [show k+13-1=k+12 by omega,show k+13-2=k+11 by omega,show k+13-3=k+10 by omega,show k+13-4=k+9 by omega,show k+13-5=k+8 by omega,show k+13-6=k+7 by omega,show k+13-7=k+6 by omega,show k+13-8=k+5 by omega,show k+13-9=k+4 by omega]
    norm_num at result ⊢
    omega
end Slanted.Cert

namespace Slanted.Cert
theorem full_of_automaton (A : Automaton State) (hr : A.row = row) (hp : A.repr = repr)
    (hi : A.initial = initial) (hn : A.next = next) : type_of% @OMA.S_oeis_a165386.main := by
  apply full_of_sigma; intro n
  rw [source_ways A]
  unfold sigma
  apply Finset.sum_congr rfl
  intro c _
  simpa only [hi,initial] using ways_eq A hr hp hn n (A.initial c)
end Slanted.Cert

/-- The slanted three-row connected-colouring formulas, OEIS A165386. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a165386.main :=
  Slanted.Cert.full_of_automaton Slanted.Cert.auto rfl rfl rfl rfl
