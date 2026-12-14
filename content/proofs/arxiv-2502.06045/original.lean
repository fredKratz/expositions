import OMAStatements.S_arxiv_2502_06045

open OMA.S_arxiv_2502_06045

namespace BitMachine
open Function
open scoped Classical
abbrev Word := List Bool
abbrev Store := ℕ → Word

inductive Op (α : Type)
  | put (r : ℕ) (v : Bool) (next : α)
  | read (r : ℕ) (pop : Bool) (next : Option Bool → α)

namespace Op
variable {α β : Type}
def reg : Op α → ℕ
  | .put r _ _ | .read r _ _ => r

def eval : Op α → Store → α × Store
  | .put r b n, s => (n, update s r (b :: s r))
  | .read r p f, s => (f (s r).head?, if p then update s r (s r).tail else s)

def map (h : α → β) : Op α → Op β
  | .put r b n => .put r b (h n)
  | .read r p f => .read r p (h ∘ f)

theorem eval_map (h : α → β) (o : Op α) (s : Store) :
    (o.map h).eval s = (h (o.eval s).1, (o.eval s).2) := by cases o <;> rfl
end Op

structure Proc where
  PC : Type
  [fin : Fintype PC]
  entry : PC
  code : PC → Op (Option PC)

namespace Proc
instance (P : Proc) : Fintype P.PC := P.fin

inductive Steps (P : Proc) : Option P.PC → Store → Option P.PC → Store → ℕ → Prop
  | refl (q s) : Steps P q s q s 0
  | next {q q' s s' l t n} (h : (P.code q).eval s = (q',s'))
      (tail : Steps P q' s' l t n) : Steps P (some q) s l t (n+1)

def Runs (P : Proc) (s t : Store) (n : ℕ) := Steps P (some P.entry) s none t n

variable {P Q : Proc} {s t u : Store} {m n : ℕ}

lemma Steps.trans {a b c : Option P.PC} (h : Steps P a s b t m) (h' : Steps P b t c u n) :
    Steps P a s c u (m+n) := by
  induction h with
  | refl => simpa using h'
  | next h _ ih => rw [Nat.succ_add]; exact .next h (ih h')

lemma Steps.relabel (f : Option P.PC → Option Q.PC)
    (g : P.PC → Q.PC) (hs : ∀ x, f (some x) = some (g x))
    (hc : ∀ x, Q.code (g x) = (P.code x).map f)
    {a b : Option P.PC} (h : Steps P a s b t n) : Steps Q (f a) s (f b) t n := by
  induction h with
  | refl => exact .refl _ _
  | next h _ ih =>
    rw [hs]
    exact .next (by rw [hc,Op.eval_map,h]) ih

def put (r : ℕ) (b : Bool) : Proc where
  PC := Unit
  entry := ()
  code _ := .put r b none

lemma run_put (s : Store) (r : ℕ) (b : Bool) :
    (put r b).Runs s (update s r (b :: s r)) 1 := by
  exact Steps.next (q' := none) (s' := update s r (b :: s r)) rfl (.refl _ _)

def skip : Proc where
  PC := Unit
  entry := ()
  code _ := .read 0 false (fun _ => none)

lemma run_skip (s : Store) : skip.Runs s s 1 :=
  Steps.next (q' := none) (s' := s) rfl (.refl _ _)

def first (P Q : Proc) : Option P.PC → Option (P.PC ⊕ Q.PC)
  | none => some (.inr Q.entry)
  | some x => some (.inl x)

def seq (P Q : Proc) : Proc where
  PC := P.PC ⊕ Q.PC
  entry := .inl P.entry
  code
    | .inl p => (P.code p).map (first P Q)
    | .inr q => (Q.code q).map (Option.map Sum.inr)

lemma Runs.then_do (h : P.Runs s t m) (h' : Q.Runs t u n) : (seq P Q).Runs s u (m+n) := by
  have ha : Steps (seq P Q) (some (seq P Q).entry) s (some (Sum.inr Q.entry)) t m :=
    Steps.relabel (P := P) (Q := seq P Q) (first P Q) Sum.inl
      (fun _ => rfl) (fun _ => rfl) h
  have hb : Steps (seq P Q) (some (Sum.inr Q.entry)) t none u n :=
    Steps.relabel (P := Q) (Q := seq P Q) (Option.map Sum.inr) Sum.inr
      (fun _ => rfl) (fun _ => rfl) h'
  exact ha.trans hb

def branch (r : ℕ) (pop : Bool) (f : Option Bool → Proc) : Proc where
  PC := Option ((o : Option Bool) × (f o).PC)
  entry := none
  code
    | none => .read r pop (fun o => some (some ⟨o,(f o).entry⟩))
    | some ⟨o,q⟩ => ((f o).code q).map (Option.map fun p => some ⟨o,p⟩)

lemma run_branch (r : ℕ) (pop : Bool) (f : Option Bool → Proc) {o}
    (he : (s r).head? = o)
    (h : (f o).Runs (if pop then update s r (s r).tail else s) t n) :
    (branch r pop f).Runs s t (n+1) := by
  subst o
  let i := (s r).head?
  let inj : (f i).PC → (branch r pop f).PC := fun q => some ⟨i,q⟩
  exact Steps.next (q' := some (inj (f i).entry))
    (s' := if pop then update s r (s r).tail else s) rfl
    (Steps.relabel (P := f i) (Q := branch r pop f) (Option.map inj) inj
      (fun _ => rfl) (fun _ => rfl) h)

def jumpBack (P : Proc) : Option P.PC → Option (Option P.PC) := some

def loop (r : ℕ) (P : Proc) : Proc where
  PC := Option P.PC
  entry := none
  code
    | none => .read r false (fun o => o.map fun _ => some P.entry)
    | some q => (P.code q).map (jumpBack P)

lemma loop_end {r : ℕ} (P : Proc) (he : s r = []) : (loop r P).Runs s s 1 := by
  refine Steps.next (q' := none) (s' := s) ?_ (.refl _ _)
  change ((s r).head?.map (fun _ => some P.entry), s) = (none,s)
  simp [he]

lemma loop_more {r : ℕ} (he : s r ≠ []) (h : P.Runs s t m)
    (h' : (loop r P).Runs t u n) : (loop r P).Runs s u (m+n+1) := by
  have ha : Steps (loop r P) (some (some P.entry)) s (some (loop r P).entry) t m :=
    Steps.relabel (P := P) (Q := loop r P) (jumpBack P) some
      (fun _ => rfl) (fun _ => rfl) h
  refine Steps.next ?_ (ha.trans h')
  change ((s r).head?.map (fun _ => some P.entry),s) = (some (some P.entry),s)
  cases hx : s r with
  | nil => contradiction
  | cons => rfl

end Proc
end BitMachine

open OMA.S_arxiv_2502_06045

namespace BitMachine
open Function Turing
open scoped Classical
noncomputable section

def startStore (r : ℕ) (w : Word) : Store := fun j => if j = r then w else []

namespace Proc
variable (P : Proc)

def width := Finset.univ.sup (fun q => (P.code q).reg) + 2

lemma fits (q : P.PC) : (P.code q).reg < P.width := by
  have h : (P.code q).reg ≤ Finset.univ.sup (fun x => (P.code x).reg) :=
    Finset.le_sup (f := fun x => (P.code x).reg) (Finset.mem_univ q)
  unfold width
  omega

abbrev Cmd := TM2.Stmt (fun _ : Fin P.width => Bool) (Option P.PC) (Option Bool)

def instr (o : Op (Option P.PC)) (h : o.reg < P.width) : P.Cmd :=
  match o with
  | .put r b n => .push ⟨r,h⟩ (fun _ => b) (.goto (fun _ => n))
  | .read r true f => .pop ⟨r,h⟩ (fun _ v => v) (.goto f)
  | .read r false f => .peek ⟨r,h⟩ (fun _ v => v) (.goto f)

def program : Option P.PC → P.Cmd
  | none => .load (fun _ => none) .halt
  | some q => P.instr (P.code q) (P.fits q)

def computer : FinTM2 where
  K := Fin P.width
  k₀ := ⟨0, by unfold width; omega⟩
  k₁ := ⟨1, by unfold width; omega⟩
  Γ _ := Bool
  Λ := Option P.PC
  main := some P.entry
  σ := Option Bool
  initialState := none
  m := P.program

def cut (s : Store) : Fin P.width → Word := fun i => s i.val

lemma cut_up (s : Store) (i : ℕ) (h : i < P.width) (w : Word) :
    update (P.cut s) (⟨i,h⟩ : Fin P.width) w = P.cut (update s i w) := by
  funext x
  by_cases hx : x.val = i
  · have hi : x = ⟨i,h⟩ := Fin.ext hx
    subst x
    simp [cut]
  · have hi : x ≠ ⟨i,h⟩ := fun eq => hx (congrArg Fin.val eq)
    simp [cut,update_of_ne hi,update_of_ne hx]

def frame (q : Option P.PC) (s : Store) (v : Option Bool) : P.computer.Cfg :=
  (⟨some q,v,P.cut s⟩ : TM2.Cfg (fun _ : Fin P.width => Bool) (Option P.PC) (Option Bool))

def tick (o : Option P.computer.Cfg) : Option P.computer.Cfg := o.bind P.computer.step

lemma instr_ok (o : Op (Option P.PC)) (h : o.reg < P.width) (s : Store) (v : Option Bool) :
    ∃ v', TM2.stepAux (P.instr o h) v (P.cut s) =
      ⟨some (o.eval s).1,v',P.cut (o.eval s).2⟩ := by
  cases o with
  | put r b n =>
    change r < P.width at h
    refine ⟨v,?_⟩
    change TM2.Cfg.mk (some n) v (update (P.cut s) ⟨r,h⟩ (b :: s r)) = _
    exact congrArg (fun z => TM2.Cfg.mk (some n) v z) (P.cut_up s r h (b :: s r))
  | read r pop f =>
    refine ⟨(s r).head?,?_⟩
    cases pop with
    | false => rfl
    | true =>
      change r < P.width at h
      change TM2.Cfg.mk (some (f (s r).head?)) (s r).head?
        (update (P.cut s) ⟨r,h⟩ (s r).tail) = _
      exact congrArg (fun z => TM2.Cfg.mk (some (f (s r).head?)) (s r).head? z)
        (P.cut_up s r h (s r).tail)

lemma tick_ok (q : P.PC) {q' : Option P.PC} {s s' : Store}
    (h : (P.code q).eval s = (q',s')) (v : Option Bool) :
    ∃ v', P.tick (some (P.frame (some q) s v)) = some (P.frame q' s' v') := by
  obtain ⟨v',hv⟩ := P.instr_ok _ (P.fits q) s v
  rw [h] at hv
  exact ⟨v',congrArg some hv⟩

lemma simulate {s t : Store} {a b : Option P.PC} {n : ℕ} (h : P.Steps a s b t n)
    (v : Option Bool) :
    ∃ v', P.tick^[n] (some (P.frame a s v)) = some (P.frame b t v') := by
  induction h generalizing v with
  | refl => exact ⟨v,rfl⟩
  | next h _ ih =>
    obtain ⟨w,hw⟩ := P.tick_ok _ h v
    rw [iterate_succ_apply,hw]
    exact ih w

lemma init_correct (w : Word) :
    initList P.computer w = P.frame (some P.entry) (startStore 0 w) none := by
  unfold frame initList
  congr 1
  funext j
  by_cases he : j = P.computer.k₀
  · subst j
    rw [dif_pos rfl]
    rfl
  · have hne : (j : Fin P.width).val ≠ 0 := fun hj => he (Fin.ext hj)
    rw [dif_neg he]
    exact (if_neg hne : (if (j : Fin P.width).val = 0 then w else []) = []).symm

lemma halt_correct (w : Word) (v : Option Bool) :
    P.tick (some (P.frame none (startStore 1 w) v)) = some (haltList P.computer w) := by
  change some (TM2.Cfg.mk none none (P.cut (startStore 1 w))) = _
  unfold haltList
  congr 2
  funext j
  symm
  by_cases he : j = P.computer.k₁
  · subst j
    rw [dif_pos rfl]
    rfl
  · have hne : (j : Fin P.width).val ≠ 1 := fun hj => he (Fin.ext hj)
    erw [dif_neg he]
    exact (if_neg hne : (if (j : Fin P.width).val = 1 then w else []) = []).symm

lemma eval_to {x y : Word} {n : ℕ}
    (h : P.Runs (startStore 0 x) (startStore 1 y) n) :
    P.tick^[n+1] (some (initList P.computer x)) = some (haltList P.computer y) := by
  obtain ⟨v,hv⟩ := P.simulate h none
  rw [iterate_succ_apply',init_correct,hv,halt_correct]
end Proc

def Generates {A : Type} (input f : A → Word) : Prop :=
  ∃ (P : Proc) (bound : Polynomial ℕ), ∀ a, ∃ n ≤ bound.eval (input a).length,
    P.Runs (startStore 0 (input a)) (startStore 1 (f a)) n

theorem Generates.poly {A B : Type} {input : A → Word} {output : B → Word} {f : A → B}
    (h : Generates input (fun x => output (f x))) : PolyTime input output f := by
  obtain ⟨P,b,hP⟩ := h
  have ex : ∀ a, Nonempty (TM2OutputsInTime P.computer (input a)
      (some (output (f a))) ((b+1).eval (input a).length)) := by
    intro a
    obtain ⟨n,hn,hr⟩ := hP a
    exact ⟨⟨⟨n+1,P.eval_to hr⟩,by simpa using Nat.add_le_add_right hn 1⟩⟩
  let machine : TM2ComputableInPolyTime input output f :=
    { tm := P.computer
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool
      time := b+1
      outputsFun := fun a => by
        let result (x y : Word) := TM2OutputsInTime P.computer x (some y) ((b+1).eval (input a).length)
        change result ((input a).map id) ((output (f a)).map id)
        simp only [List.map_id]
        exact Classical.choice (ex a) }
  exact ⟨machine,fun _ => inferInstanceAs (Finite Bool)⟩
end
end BitMachine

open OMA.S_arxiv_2502_06045
namespace BitMachine.Proc

open Function
open scoped Classical
noncomputable section

variable {P Q : Proc} {a b s t u : Store} {i j k m n : ℕ}

def Within (P : Proc) (s t : Store) (n : ℕ) : Prop :=
  ∃ m ≤ n, P.Runs s t m

lemma Runs.le (h : P.Runs s t m) (hl : m ≤ n) : P.Within s t n :=
  ⟨m,hl,h⟩

lemma Within.mono (h : P.Within s t m) (hl : m ≤ n) : P.Within s t n := by
  obtain ⟨m',h',r⟩ := h
  exact ⟨m',h'.trans hl,r⟩

lemma Within.seq (h : P.Within s t m) (h' : Q.Within t u n) :
    (P.seq Q).Within s u (m+n) := by
  obtain ⟨i,hi,r⟩ := h
  obtain ⟨j,hj,r'⟩ := h'
  exact (r.then_do r').le (Nat.add_le_add hi hj)

lemma Within.branch {r : ℕ} {pop : Bool} {f : Option Bool → Proc} {o}
    (he : (s r).head? = o)
    (h : (f o).Within (if pop then update s r (s r).tail else s) t n) :
    (branch r pop f).Within s t (n+1) := by
  obtain ⟨m,hm,rh⟩ := h
  exact (run_branch _ _ _ he rh).le (Nat.succ_le_succ hm)

lemma Within.loop (he : s i ≠ []) (h : P.Within s t m)
    (h' : (loop i P).Within t u n) : (loop i P).Within s u (m+n+1) := by
  obtain ⟨a,ha,r⟩ := h
  obtain ⟨b,hb,r'⟩ := h'
  exact (loop_more he r r').le (by omega)

lemma op_growth {A : Type} (o : Op A) (s : Store) (i : ℕ) :
    ((o.eval s).2 i).length ≤ (s i).length + 1 := by
  cases o with
  | put j b p =>
    by_cases he : i = j
    · subst j; simp [Op.eval]
    · simp [Op.eval,update_of_ne he]
  | read j e p =>
    cases e
    · simp [Op.eval]
    by_cases he : i = j
    · subst j; simp [Op.eval]; omega
    · simp [Op.eval,update_of_ne he]

lemma Steps.growth {p q : Option P.PC} (h : Steps P p s q t m) (i : ℕ) :
    (t i).length ≤ (s i).length + m := by
  induction h with
  | refl => simp
  | @next l l' s s' q t n h _ ih =>
    have hu := op_growth (P.code l) s i
    rw [h] at hu
    change (s' i).length ≤ _ at hu
    omega

lemma Within.growth (h : P.Within s t m) (i : ℕ) : (t i).length ≤ (s i).length + m := by
  obtain ⟨n,hn,hr⟩ := h
  exact (Steps.growth hr i).trans (Nat.add_le_add_left hn _)

def write (i : ℕ) : Word → Proc
  | [] => skip
  | b :: xs => (write i xs).seq (put i b)

lemma write_ok (s : Store) (i : ℕ) (x : Word) :
    (write i x).Runs s (update s i (x ++ s i)) (x.length+1) := by
  induction x with
  | nil => simpa [write] using run_skip s
  | cons b x ih =>
    simpa [write] using ih.then_do (run_put _ i b)

def erase (i : ℕ) : Proc := loop i (branch i true (fun _ => skip))

lemma erase_ok (i : ℕ) (s : Store) :
    (erase i).Runs s (update s i []) (3 * (s i).length + 1) := by
  generalize h : s i = x
  induction x generalizing s with
  | nil =>
    rw [← h, update_eq_self,h]
    exact loop_end _ h
  | cons b x ih =>
    let t := update s i x
    have hr : (branch i true (fun _ => skip)).Runs s t 2 := by
      refine run_branch _ _ _ (o := some b) (by rw [h]; rfl) ?_
      simpa [t,h] using run_skip (update s i x)
    have ht := ih t (by simp [t])
    have hu := loop_more (r := i) (by simp [h]) hr ht
    rw [List.length_cons,show 3 * (x.length + 1) + 1 = 2 + (3 * x.length + 1) + 1 by omega]
    simpa [erase,t] using hu

def revTo (i j : ℕ) : Proc :=
  loop i (branch i true (fun o => put j (o.getD false)))

lemma revTo_ok (hij : i ≠ j) (s : Store) :
    (revTo i j).Runs s (update (update s i []) j ((s i).reverse ++ s j))
      (3 * (s i).length + 1) := by
  generalize h : s i = x
  induction x generalizing s with
  | nil =>
    have h₀ : update s i [] = s := by rw [← h,update_eq_self]
    simpa [revTo,h₀] using loop_end (branch i true (fun o => put j (o.getD false))) h
  | cons b x ih =>
    let t := update (update s i x) j (b :: s j)
    have hr : (branch i true (fun o => put j (o.getD false))).Runs s t 2 := by
      refine run_branch _ _ _ (o := some b) (by rw [h]; rfl) ?_
      simpa [t,h,update_of_ne hij.symm] using run_put (update s i x) j b
    have ht := ih t (by simp [t,update_of_ne hij])
    have hu := loop_more (r := i) (by simp [h]) hr ht
    rw [List.length_cons,show 3 * (x.length+1) + 1 = 2 + (3*x.length+1) + 1 by omega]
    simpa [t,revTo,update_comm hij.symm] using hu

def revTwo (i j k : ℕ) : Proc :=
  loop i (branch i true (fun o => (put j (o.getD false)).seq (put k (o.getD false))))

lemma revTwo_ok (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (s : Store) :
    (revTwo i j k).Runs s
      (update (update (update s i []) j ((s i).reverse ++ s j)) k ((s i).reverse ++ s k))
      (4 * (s i).length + 1) := by
  generalize h : s i = x
  induction x generalizing s with
  | nil =>
    have h₀ : update s i [] = s := by rw [← h,update_eq_self]
    simpa [revTwo,h₀] using loop_end
      (branch i true (fun o => (put j (o.getD false)).seq (put k (o.getD false)))) h
  | cons b x ih =>
    let t := update (update (update s i x) j (b :: s j)) k (b :: s k)
    have hr : (branch i true (fun o => (put j (o.getD false)).seq
        (put k (o.getD false)))).Runs s t 3 := by
      refine run_branch _ _ _ (o := some b) (by rw [h]; rfl) ?_
      simpa [t,h,update_of_ne hij.symm,update_of_ne hik.symm,update_of_ne hjk.symm] using
        (run_put (update s i x) j b).then_do (run_put _ k b)
    have ht := ih t (by simp [t,update_of_ne hij,update_of_ne hik])
    have hu := loop_more (r := i) (by simp [h]) hr ht
    rw [List.length_cons,show 4*(x.length+1)+1 = 3 + (4*x.length+1) + 1 by omega]
    simpa [t,revTwo,update_comm hij.symm,update_comm hik.symm,update_comm hjk.symm,
      update_of_ne hjk] using hu

def duplicate (i j k : ℕ) := (revTo i k).seq (revTwo k i j)

lemma duplicate_ok (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (s : Store) (hs : s k = []) :
    (duplicate i j k).Runs s (update s j (s i ++ s j)) (7 * (s i).length + 2) := by
  have hu := (revTo_ok hik s).then_do (revTwo_ok hik.symm hjk.symm hij _)
  have hk : update s k [] = s := by rw [← hs,update_eq_self]
  rw [show 7*(s i).length+2 = (3*(s i).length+1) + (4*(s i).length+1) by omega]
  simpa [duplicate,hs,update_of_ne hik,update_of_ne hjk,update_of_ne hij.symm,
    update_comm hik, hk] using hu

end
end BitMachine.Proc

open OMA.S_arxiv_2502_06045
namespace BitMachine

open Function Polynomial
open scoped Classical
noncomputable section

structure Context (A : Type) where
  size : A → ℕ
  dom : Finset ℕ
  val : A → Store
  small : ∀ i ∈ dom, ∃ p : Polynomial ℕ, ∀ x, (val x i).length ≤ p.eval (size x)

variable {A B : Type} {E : Context A} {D : Context B}

def Clean (s : Store) (j : ℕ) : Prop := ∀ i, j ≤ i → s i = []
def Agree (E : Context A) (x : A) (s : Store) : Prop := ∀ i ∈ E.dom, s i = E.val x i

def Build (E : Context A) (f : A → Word) : Prop :=
  ∀ (r j : ℕ), r < j → r ∉ E.dom → (∀ i ∈ E.dom, i < j) →
    ∃ (P : Proc) (b : Polynomial ℕ), ∀ x s, Agree E x s → Clean s j →
      P.Within s (update s r (f x ++ s r)) (b.eval (E.size x))

def Refines (D : Context B) (E : Context A) (π : B → A) : Prop :=
  E.dom ⊆ D.dom ∧ (∀ x, D.size x = E.size (π x)) ∧
    ∀ x, ∀ i ∈ E.dom, D.val x i = E.val (π x) i

variable {x : A} {s : Store} {r j : ℕ} {f g : A → Word}

lemma Agree.up (h : Agree E x s) (hr : r ∉ E.dom) (w : Word) : Agree E x (update s r w) :=
  fun i hi => (update_of_ne (show i ≠ r by rintro rfl; contradiction) _ _).trans (h i hi)

lemma Clean.up (h : Clean s j) (hr : r < j) (w : Word) : Clean (update s r w) j :=
  fun i hi => (update_of_ne (show i ≠ r by omega) _ _).trans (h i hi)

lemma Clean.succ (h : Clean s j) (w : Word) : Clean (update s j w) (j+1) :=
  fun i hi => (update_of_ne (show i ≠ j by omega) _ _).trans (h i (by omega))

lemma Agree.refine {y : B} {π : B → A} (h : Agree D y s)
    (hd : Refines D E π) : Agree E (π y) s :=
  fun i hi => (h _ (hd.1 hi)).trans (hd.2.2 y i hi)

lemma Build.reindex {π : B → A} (h : Build E f) (hd : Refines D E π) :
    Build D (fun x => f (π x)) := by
  intro r j hr hj hv
  obtain ⟨P,b,hp⟩ := h r j hr (fun hx => hj (hd.1 hx)) (fun i hi => hv _ (hd.1 hi))
  exact ⟨P,b,fun y s hs ht => by rw [hd.2.1]; exact hp _ _ (hs.refine hd) ht⟩

lemma Build.fixed (E : Context A) (w : Word) : Build E (fun _ => w) := by
  intro r j _ _ _
  exact ⟨Proc.write r w,C (w.length+1),fun x s _ _ =>
    (Proc.write_ok s r w).le (by rw [eval_C])⟩

lemma Build.append (hf : Build E f) (hg : Build E g) :
    Build E (fun x => f x ++ g x) := by
  intro r j hr hj hv
  obtain ⟨P,a,hp⟩ := hf r j hr hj hv
  obtain ⟨Q,b,hq⟩ := hg r j hr hj hv
  refine ⟨Q.seq P,b+a,fun x s hs ht => ?_⟩
  have hu := (hq x s hs ht).seq (hp x _ (hs.up hj _) (ht.up hr _))
  simpa [eval_add] using hu

lemma Build.read (E : Context A) (i : ℕ) (hi : i ∈ E.dom) :
    Build E (fun x => E.val x i) := by
  intro r j hr hj hv
  obtain ⟨b,hb⟩ := E.small _ hi
  refine ⟨Proc.duplicate i r j,C 7 * b + C 2,fun x s hs ht => ?_⟩
  have hir : i ≠ r := by rintro rfl; contradiction
  have hu := Proc.duplicate_ok hir (hv _ hi).ne hr.ne s (ht j le_rfl)
  rw [hs _ hi] at hu
  apply hu.le
  rw [eval_add, eval_mul, eval_C, eval_C]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 7 (hb x)) 2

lemma Build.length (h : Build E f) :
    ∃ p : Polynomial ℕ, ∀ x, (f x).length ≤ p.eval (E.size x) := by
  let r := E.dom.sup id + 1
  have hr (i) (hi : i ∈ E.dom) : i < r :=
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  obtain ⟨P,b,hb⟩ := h r (r+1) (by omega) (fun h => (hr _ h).false)
    (fun i hi => (hr _ hi).trans (Nat.lt_succ_self _))
  refine ⟨b,fun x => ?_⟩
  let s : Store := fun i => if i < r then E.val x i else []
  have hs : Agree E x s := fun _ hi => if_pos (hr _ hi)
  have ht : Clean s (r+1) := fun i hi => if_neg (by omega)
  simpa [s] using (hb x s hs ht).growth r

def source : Context Word where
  size := List.length
  dom := {0}
  val := startStore 0
  small := by
    intro i hi
    simp only [Finset.mem_singleton] at hi
    subst i
    exact ⟨X,fun x => by simp [startStore]⟩

theorem raw : Build source id := by
  simpa [source,startStore,Function.id_def] using Build.read source 0 (by simp [source])

theorem Build.generates {f : Word → Word} (h : Build source f) : Generates id f := by
  obtain ⟨P,b,hb⟩ := h 1 2 (by decide) (by simp [source]) (by simp [source])
  refine ⟨P.seq (Proc.erase 0), b + (C 3 * X + 1),fun x => ?_⟩
  have ha : Agree source x (startStore 0 x) := fun _ _ => rfl
  have hc : Clean (startStore 0 x) 2 := fun i hi => if_neg (by omega)
  have he := (hb x _ ha hc).seq ((Proc.erase_ok 0 _).le le_rfl)
  have heq : update (update (startStore 0 x) 1 (f x ++ startStore 0 x 1)) 0 [] =
      startStore 1 (f x) := by
    funext i
    by_cases h0 : i = 0
    · subst i; simp [startStore]
    by_cases h1 : i = 1
    · subst i; simp [startStore]
    simp [startStore,h0,h1,update_of_ne]
  rw [heq] at he
  simpa [Proc.Within,eval_add,eval_mul,source,startStore] using he

theorem Build.poly {Y : Type} {output : Y → Word} {reduce : Word → Y}
    (h : Build source (fun x => output (reduce x))) : PolyTime id output reduce :=
  h.generates.poly
end
end BitMachine


namespace BitMachine
open Function Polynomial
open scoped Classical
noncomputable section

variable {A B : Type} {E : Context A} {D : Context B}
variable {x : A} {s : Store} {r j : ℕ} {f g h : A → Word}

lemma Build.scratch (hf : Build E f) (j : ℕ) (hv : ∀ i ∈ E.dom, i < j) :
    ∃ (P : Proc) (b : Polynomial ℕ), ∀ x s, Agree E x s → Clean s j →
      P.Within s (update s j (f x)) (b.eval (E.size x)) := by
  obtain ⟨P,a,hp⟩ := hf j (j+1) (by omega) (fun ht => (hv _ ht).false)
    (fun i hi => (hv i hi).trans (Nat.lt_succ_self j))
  refine ⟨P,a,fun x s hs ht => ?_⟩
  simpa [ht _ le_rfl] using hp x s hs (fun i hi => ht i (by omega))

lemma Build.branch (hf : Build E f) (hg : Build E g) (hh : Build E h)
    (q : Option Bool → Bool) :
    Build E (fun x => if q (f x).head? then g x else h x) := by
  intro r j hr hj hv
  obtain ⟨P,a,hp⟩ := hf.scratch j hv
  obtain ⟨Q,b,hq⟩ := hg r j hr hj hv
  obtain ⟨R,c,hr'⟩ := hh r j hr hj hv
  obtain ⟨u,hu⟩ := hf.length
  let choose (o : Option Bool) := (Proc.erase j).seq (if q o then Q else R)
  refine ⟨P.seq (Proc.branch j false choose), a + ((C 3 * u + 1 + (b+c)) + 1),
    fun x s hs ht => ?_⟩
  have her : (Proc.erase j).Within (update s j (f x)) s ((C 3 * u + 1).eval (E.size x)) := by
    have h₀ : update s j [] = s := by rw [← ht _ le_rfl,update_eq_self]
    have he := Proc.erase_ok j (update s j (f x))
    rw [update_idem,h₀,update_self] at he
    apply he.le
    rw [eval_add,eval_one,eval_mul,eval_C]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (hu x)) _
  let v := (f x).head?
  have hres : (if q v then Q else R).Within s
      (update s r ((if q v then g x else h x) ++ s r)) ((b+c).eval (E.size x)) := by
    rw [eval_add]
    cases hqv : q v
    · exact (hr' x s hs ht).mono (Nat.le_add_left _ _)
    · exact (hq x s hs ht).mono (Nat.le_add_right _ _)
  rw [eval_add,eval_add,eval_one,eval_add]
  exact (hp x s hs ht).seq (Proc.Within.branch (f := choose) (o := v)
    (by rw [update_self]) (her.seq hres))

def scan (W : Bool → Word → Word) : Word → Word
  | [] => []
  | b :: w => scan W w ++ W b w

abbrev Slice (f : A → Word) := {z : A × Word // z.2.length ≤ (f z.1).length}

def sliceCtx (E : Context A) (f : A → Word) (hf : Build E f) (j : ℕ) :
    Context (Slice f) where
  size z := E.size z.val.1
  dom := insert j E.dom
  val z := update (E.val z.val.1) j z.val.2
  small := by
    intro i hi
    by_cases h : i = j
    · subst i
      obtain ⟨u,hu⟩ := hf.length
      exact ⟨u,fun z => by rw [update_self]; exact z.property.trans (hu z.val.1)⟩
    · obtain ⟨u,hu⟩ := E.small _ ((Finset.mem_insert.mp hi).resolve_left h)
      exact ⟨u,fun z => by rw [update_of_ne h]; exact hu _⟩

lemma slice_refines (hf : Build E f) (hj : j ∉ E.dom) :
    Refines (sliceCtx E f hf j) E (fun z => z.val.1) :=
  ⟨Finset.subset_insert _ _,fun _ => rfl,
    fun _ _ hi => update_of_ne (by rintro rfl; contradiction) _ _⟩

lemma slice_agree (hf : Build E f) (j : ℕ) (hs : Agree E x s)
    {w : Word} (hw : w.length ≤ (f x).length) :
    Agree (sliceCtx E f hf j) ⟨(x,w),hw⟩ (update s j w) := by
  intro i hi
  change update s j w i = update (E.val x) j w i
  by_cases h : i = j
  · subst i; simp
  · rw [update_of_ne h,update_of_ne h]
    exact hs i ((Finset.mem_insert.mp hi).resolve_left h)

lemma Build.scan (hf : Build E f) (W : A → Bool → Word → Word)
    (hw : ∀ (B : Type) (D : Context B) (π : B → A), Refines D E π →
      ∀ b : Bool, ∀ w : B → Word, Build D w → Build D (fun y => W (π y) b (w y))) :
    Build E (fun x => BitMachine.scan (W x) (f x)) := by
  intro r j hr hj hv
  obtain ⟨P,a,hp⟩ := hf.scratch j hv
  obtain ⟨u,hu⟩ := hf.length
  let D := sliceCtx E f hf j
  have hd : Refines D E (fun z => z.val.1) :=
    slice_refines hf (fun h => (hv _ h).false)
  have hvar : Build D (fun z => z.val.2) := by
    have hread := Build.read D j (Finset.mem_insert_self _ _)
    simpa [D,sliceCtx] using hread
  have hbody (b : Bool) :=
    hw _ D _ hd b _ hvar r (j+1) (by omega)
      (by simp [D,sliceCtx,hr.ne,hj]) (by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact Nat.lt_succ_self _
        exact (hv i hi').trans (Nat.lt_succ_self _))
  choose Q c hq using hbody
  let L := Proc.branch j true (fun o => Q (o.getD false))
  let cost := c true + c false + C 2
  refine ⟨P.seq (Proc.loop j L),a + (cost*u+1),fun x s hs ht => ?_⟩
  have loop_ok (w : Word) (hw' : w.length ≤ (f x).length)
      (s : Store) (hs : Agree E x s) (ht : Clean s j) :
      (Proc.loop j L).Within (update s j w)
        (update s r (BitMachine.scan (W x) w ++ s r))
        (cost.eval (E.size x) * w.length + 1) := by
    induction w generalizing s with
    | nil =>
      have h₀ : update s j [] = s := by rw [← ht _ le_rfl,update_eq_self]
      simpa [BitMachine.scan,h₀] using (Proc.loop_end L (ht j le_rfl)).le le_rfl
    | cons b w ih =>
      have hlen : w.length ≤ (f x).length := (Nat.le_succ _).trans hw'
      let z : Slice f := ⟨(x,w),hlen⟩
      let v := W x b w ++ s r
      let t := update s r v
      have hb : (Q b).Within (update s j w) (update t j w) ((c b).eval (E.size x)) := by
        have hm := hq b z (update s j w) (slice_agree hf j hs hlen) (ht.succ w)
        rw [update_of_ne hr.ne,update_comm hr.ne.symm] at hm
        exact hm
      have hstep : L.Within (update s j (b :: w)) (update t j w) ((c b).eval (E.size x) + 1) := by
        refine Proc.Within.branch (o := some b) (by simp) ?_
        simpa using hb
      have hnext := ih hlen t (hs.up hj _) (ht.up hr _)
      have hall := Proc.Within.loop (i := j) (by simp) hstep hnext
      have hle : (c b).eval (E.size x) + 2 ≤ cost.eval (E.size x) := by
        simp only [cost,eval_add,eval_C]
        cases b <;> omega
      have hlast := hall.mono (show _ ≤ cost.eval (E.size x) * (b::w).length + 1 by
        rw [List.length_cons,Nat.mul_succ]; omega)
      simpa [BitMachine.scan,t,v] using hlast
  rw [eval_add,eval_add,eval_mul,eval_one]
  exact (hp x s hs ht).seq ((loop_ok (f x) le_rfl s hs ht).mono
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hu x)) _))

end
end BitMachine


namespace BitMachine
open Function Polynomial
open scoped Classical
noncomputable section

namespace Proc

def move (i j k : ℕ) := (revTo i k).seq (revTo k j)

lemma move_ok {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (s : Store) (hk : s k = []) :
    (move i j k).Runs s (update (update s i []) j (s i ++ s j)) (6 * (s i).length + 2) := by
  have hu := (revTo_ok hik s).then_do (revTo_ok hjk.symm _)
  have he : update s k [] = s := by rw [← hk, update_eq_self]
  rw [show 6*(s i).length+2 = (3*(s i).length+1) + (3*(s i).length+1) by omega]
  simpa [move,hk,update_comm hik,he,update_of_ne hjk,update_of_ne hij.symm] using hu

def pop (i : ℕ) := branch i true (fun _ => skip)

lemma pop_ok (i : ℕ) (s : Store) :
    (pop i).Runs s (update s i (s i).tail) 2 :=
  run_branch i true (fun _ => skip) rfl (run_skip _)

lemma deliver {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (s : Store) (w : Word) (hi : s i = []) (hk : s k = []) :
    (move i j k).Runs (update s i w) (update s j (w ++ s j)) (6*w.length + 2) := by
  have h₀ : update s i [] = s := by rw [← hi,update_eq_self]
  have hu := move_ok hij hik hjk (update s i w) (by rw [update_of_ne hik.symm,hk])
  simpa [h₀,update_of_ne hij.symm] using hu

end Proc

variable {A B : Type} {E : Context A} {D : Context B}
variable {f g : A → Word}

lemma Build.tail (h : Build E f) : Build E (fun x => (f x).tail) := by
  intro r j hr _ hv
  obtain ⟨P,a,hp⟩ := h.scratch j hv
  obtain ⟨u,hu⟩ := h.length
  refine ⟨(P.seq (Proc.pop j)).seq (Proc.move j r (j+1)),a+C 2+(C 6*u+C 2),
    fun x s hs ht => ?_⟩
  have hm := Proc.pop_ok j (update s j (f x))
  rw [update_self,update_idem] at hm
  have hd := Proc.deliver hr.ne.symm (Nat.lt_succ_self j).ne (show r ≠ j+1 by omega)
    s (f x).tail (ht _ le_rfl) (ht _ (by omega))
  rw [eval_add,eval_add,eval_C,eval_add,eval_mul,eval_C,eval_C]
  have hx := hu x
  exact ((hp x s hs ht).seq (hm.le le_rfl)).seq (hd.le (by rw [List.length_tail];omega))

abbrev SmallWord (E : Context A) (u : Polynomial ℕ) :=
  {z : A × Word // z.2.length ≤ u.eval (E.size z.1)}

def carry (E : Context A) (u : Polynomial ℕ) (j : ℕ) : Context (SmallWord E u) where
  size z := E.size z.val.1
  dom := insert j E.dom
  val z := update (E.val z.val.1) j z.val.2
  small := by
    intro i hi
    by_cases h : i = j
    · subst i
      exact ⟨u,fun z => by rw [update_self]; exact z.property⟩
    · obtain ⟨b,hb⟩ := E.small _ ((Finset.mem_insert.mp hi).resolve_left h)
      exact ⟨b,fun z => by rw [update_of_ne h]; exact hb _⟩

def advance (j : ℕ) (Q : Proc) :=
  ((Q.seq (Proc.erase (j+1))).seq (Proc.move (j+2) (j+1) (j+3))).seq (Proc.pop j)

def state (s : Store) (j : ℕ) (clock w : Word) : Store :=
  update (update s j clock) (j+1) w

lemma run_advance {s : Store} {j : ℕ} {w w' clock : Word} {Q : Proc} {a : ℕ}
    (hs : Clean s j) (hq : Q.Within (state s j clock w)
      (update (state s j clock w) (j+2) w') a) :
    (advance j Q).Within (state s j clock w) (state s j clock.tail w')
      (a + 3*w.length + 6*w'.length + 5) := by
  let v := update s j clock
  have hc := hs.succ clock
  have he := Proc.erase_ok (j+1) (update (state s j clock w) (j+2) w')
  have hz : update v (j+1) [] = v := by
    rw [update_eq_self_iff]; exact (hc _ le_rfl).symm
  have he' : (Proc.erase (j+1)).Runs (update (state s j clock w) (j+2) w')
      (update v (j+2) w') (3*w.length + 1) := by
    unfold state at he
    rw [update_of_ne (show j+1 ≠ j+2 by omega),update_self,
        update_comm (show j+2 ≠ j+1 by omega), update_idem] at he
    exact hz ▸ he
  have hm := Proc.deliver (show j+2 ≠ j+1 by omega) (show j+2 ≠ j+3 by omega)
    (show j+1 ≠ j+3 by omega) v w' (hc _ (by omega)) (hc _ (by omega))
  rw [show v (j+1) = [] from hc _ le_rfl,List.append_nil] at hm
  have hp := Proc.pop_ok j (update v (j+1) w')
  simp only [v,update_of_ne (show j ≠ j+1 by omega),update_self,
    update_comm (show j+1 ≠ j by omega),update_idem] at hp
  apply (((hq.seq (he'.le le_rfl)).seq (hm.le le_rfl)).seq (hp.le le_rfl)).mono
  omega

lemma Build.iterate (hf : Build E f) (hg : Build E g) (G : A → Word → Word)
    (hG : ∀ (B : Type) (D : Context B) (π : B → A), Refines D E π →
      ∀ w : B → Word, Build D w → Build D (fun y => G (π y) (w y)))
    (u : Polynomial ℕ) (hu : ∀ x, ∀ i ≤ (g x).length,
      ((G x)^[i] (f x)).length ≤ u.eval (E.size x)) :
    Build E (fun x => (G x)^[(g x).length] (f x)) := by
  intro r j hr hj hv
  obtain ⟨P,a,hp⟩ := hg.scratch j hv
  obtain ⟨R,c,hr'⟩ := hf.scratch (j+1) (fun i hi => Nat.lt_succ_of_lt (hv _ hi))
  obtain ⟨b,hb⟩ := hg.length
  let D := carry E u (j+1)
  have hd : Refines D E (fun z => z.val.1) := by
    refine ⟨Finset.subset_insert _ _,fun _ => rfl,fun z i hi => ?_⟩
    exact update_of_ne (show i ≠ j+1 by have := hv _ hi; omega) _ _
  have hvar : Build D (fun z => z.val.2) := by
    simpa [D,carry] using Build.read D (j+1) (Finset.mem_insert_self _ _)
  have hlt : ∀ i ∈ D.dom, i < j+2 := by
    intro i hi
    rcases Finset.mem_insert.mp hi with h | h
    · omega
    · have := hv i h; omega
  obtain ⟨Q,e,hq⟩ := (hG _ D _ hd _ hvar).scratch (j+2) hlt
  let M := e + C 9 * u + C 6
  refine ⟨((P.seq R).seq (Proc.loop j (advance j Q))).seq (Proc.move (j+1) r (j+2)),
    a+c+(M*b+1)+(C 6*u+C 2),fun x s hs ht => ?_⟩
  let val (i : ℕ) := (G x)^[i] (f x)
  let last := val (g x).length
  have run (w : Word) (i : ℕ) (hi : i + w.length = (g x).length) :
      (Proc.loop j (advance j Q)).Within (state s j w (val i))
        (update s (j+1) last) (M.eval (E.size x) * w.length + 1) := by
    induction w generalizing i with
    | nil =>
      simp only [List.length_nil,Nat.add_zero] at hi
      subst i
      have hz : update s j [] = s := by rw [← ht _ le_rfl,update_eq_self]
      have hend := Proc.loop_end (advance j Q) (s := update s (j+1) last) (r := j)
        (by rw [update_of_ne (by omega : j ≠ j+1),ht _ le_rfl])
      simpa [state,hz,last] using hend.le le_rfl
    | cons o w ih =>
      rw [List.length_cons] at hi
      have hi' := hu x i (by omega)
      have hi'' := hu x (i+1) (by omega)
      change (val i).length ≤ _ at hi'
      change (val (i+1)).length ≤ _ at hi''
      let z : SmallWord E u := ⟨(x,val i),hi'⟩
      have ha : Agree D z (state s j (o::w) (val i)) := by
        intro l hl
        change update (update s j (o::w)) (j+1) (val i) l = update (E.val x) (j+1) (val i) l
        rcases Finset.mem_insert.mp hl with he | he
        · subst l; simp
        have := hv l he
        rw [update_of_ne (by omega : l ≠ j+1),update_of_ne (by omega : l ≠ j),
          update_of_ne (by omega : l ≠ j+1),hs l he]
      have hm := hq z _ ha ((ht.succ (o::w)).succ (val i))
      have eq : G x (val i) = val (i+1) := (iterate_succ_apply' _ _ _).symm
      change Q.Within _ (update _ (j+2) (G x (val i))) (e.eval (E.size x)) at hm
      rw [eq] at hm
      have hstep := run_advance (s := s) (j := j) (w := val i)
        (w' := val (i+1)) (clock := o::w) ht hm
      have hne : state s j (o::w) (val i) j ≠ [] := by
        simp [state]
      refine (Proc.Within.loop hne hstep (ih (i+1) (by omega))).mono ?_
      rw [List.length_cons,Nat.mul_succ]
      have hMe : M.eval (E.size x) = e.eval (E.size x) + 9 * u.eval (E.size x) + 6 := by
        simp only [M,eval_add,eval_C,eval_mul]
      omega
  have hfree : j ∉ E.dom := fun h => (hv _ h).false
  have hinit := (hp x s hs ht).seq (hr' x _ (hs.up hfree _) (ht.succ _))
  have hloop := (run (g x) 0 (by simp)).mono
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hb x)) _)
  have hfinal := Proc.deliver (show j+1 ≠ r by omega) (show j+1 ≠ j+2 by omega)
    (show r ≠ j+2 by omega) s last (ht _ (by omega)) (ht _ (by omega))
  simp only [eval_add,eval_mul,eval_one,eval_C]
  exact (hinit.seq hloop).seq (hfinal.le
    (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (hu x _ le_rfl)) 2))

end
end BitMachine

open OMA.S_arxiv_2502_06045
namespace BitMachine
open Function Polynomial
open scoped Classical
noncomputable section

variable {A B : Type} {E : Context A} {D : Context B}
variable {f g : A → Word} {m n : A → ℕ} {p q : A → Prop}

def ones (n : ℕ) : Word := List.replicate n true
def Number (E : Context A) (n : A → ℕ) := Build E (fun x => ones (n x))
def Test (E : Context A) (p : A → Prop) := Build E (fun x => if p x then [true] else [])

lemma Build.congr (h : Build E f) (he : ∀ x, f x = g x) : Build E g := funext he ▸ h

lemma Number.congr (h : Number E m) (he : ∀ x, m x = n x) : Number E n := funext he ▸ h

lemma Test.congr (h : Test E p) (he : ∀ x, p x ↔ q x) : Test E q :=
  (funext (fun x => propext (he x)) : p = q) ▸ h

lemma Number.reindex {π : B → A} (h : Number E n) (hd : Refines D E π) :
    Number D (fun x => n (π x)) := Build.reindex (f := fun x => ones (n x)) h hd

lemma Test.reindex {π : B → A} (h : Test E p) (hd : Refines D E π) :
    Test D (fun x => p (π x)) := Build.reindex h hd

lemma Test.fixed (E : Context A) (p : Prop) : Test E (fun _ => p) :=
  Build.fixed E (if p then [true] else [])

lemma Build.nonempty (h : Build E f) : Test E (fun x => f x ≠ []) := by
  have hx := h.branch (Build.fixed E [true]) (Build.fixed E []) Option.isSome
  exact hx.congr (fun x => by cases he : f x <;> simp [he])

lemma Test.ite (hp : Test E p) (hf : Build E f) (hg : Build E g) :
    Build E (fun x => if p x then f x else g x) := by
  unfold Test at hp
  exact (hp.branch hf hg Option.isSome).congr (fun x => by by_cases h : p x <;> simp [h])

lemma Test.neg (hp : Test E p) : Test E (fun x => ¬p x) :=
  (hp.ite (Build.fixed _ []) (Build.fixed _ [true])).congr (fun x => by simp)

lemma Test.and (hp : Test E p) (hq : Test E q) : Test E (fun x => p x ∧ q x) := by
  unfold Test at hq
  exact (hp.ite hq (Build.fixed _ [])).congr (fun x => by by_cases h : p x <;> simp [h])

lemma Test.or (hp : Test E p) (hq : Test E q) : Test E (fun x => p x ∨ q x) :=
  (hp.neg.and hq.neg).neg.congr (fun x => by tauto)

lemma Test.number (hp : Test E p) (hm : Number E m) (hn : Number E n) :
    Number E (fun x => if p x then m x else n x) :=
  (hp.ite hm hn).congr (fun x => by by_cases h : p x <;> simp [h])

lemma Number.fixed (E : Context A) (n : ℕ) : Number E (fun _ => n) :=
  Build.fixed _ (ones n)

lemma Number.add (hm : Number E m) (hn : Number E n) :
    Number E (fun x => m x + n x) :=
  (Build.append hm hn).congr (fun x => by simp [ones])

lemma Number.unary (hn : Number E n) : Build E (fun x => unary (n x)) :=
  Build.append hn (Build.fixed _ [false])

lemma Build.reverse (h : Build E f) : Build E (fun x => (f x).reverse) := by
  have hr := h.scan (fun _ b _ => [b]) (fun _ D _ _ b _ _ => Build.fixed D [b])
  apply hr.congr
  intro x
  generalize f x = l
  induction l with
  | nil => rfl
  | cons b w ih => simp [BitMachine.scan,ih]

lemma Build.size (h : Build E f) : Number E (fun x => (f x).length) := by
  have hr := h.scan (fun _ _ _ => [true]) (fun _ D _ _ _ _ _ => Build.fixed D [true])
  apply hr.congr
  intro x
  change BitMachine.scan (fun _ _ => [true]) (f x) = ones (f x).length
  generalize f x = l
  induction l with
  | nil => rfl
  | cons b w ih =>
    rw [BitMachine.scan,ih,List.length_cons]
    exact (List.replicate_add w.length 1 true).symm

lemma Number.bound (h : Number E n) : ∃ p : Polynomial ℕ, ∀ x, n x ≤ p.eval (E.size x) := by
  simpa [ones] using Build.length h

lemma Build.drop (h : Build E f) (hn : Number E n) :
    Build E (fun x => (f x).drop (n x)) := by
  obtain ⟨u,hu⟩ := h.length
  have hit (i : ℕ) (w : Word) : List.tail^[i] w = w.drop i := by
    induction i generalizing w with
    | zero => simp
    | succ i ih =>
      rw [iterate_succ_apply,ih]
      cases w <;> simp
  have hb := h.iterate hn (fun _ => List.tail) (fun _ _ _ _ _ hw => hw.tail)
    u (fun x i _ => by rw [hit,List.length_drop]; exact (Nat.sub_le _ _).trans (hu x))
  exact hb.congr (fun x => by simp [ones,hit])

lemma Number.sub (hm : Number E m) (hn : Number E n) : Number E (fun x => m x - n x) :=
  (Build.drop hm hn).size.congr (fun x => by simp [ones])

lemma Number.lt (hm : Number E m) (hn : Number E n) : Test E (fun x => m x < n x) := by
  apply (Build.nonempty (hn.sub hm)).congr
  intro x
  simp [ones,Nat.sub_eq_zero_iff_le]

lemma Number.le (hm : Number E m) (hn : Number E n) : Test E (fun x => m x ≤ n x) :=
  (hn.lt hm).neg.congr (fun _ => by omega)

lemma Number.eq (hm : Number E m) (hn : Number E n) : Test E (fun x => m x = n x) :=
  ((hm.le hn).and (hn.le hm)).congr (fun _ => by omega)

lemma explode (W : ℕ → Word) (n : ℕ) :
    BitMachine.scan (fun _ w => W w.length) (ones n) = (List.range n).flatMap W := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change BitMachine.scan _ (true :: ones n) = _
    rw [BitMachine.scan,ih,List.range_succ,List.flatMap_append]
    simp [ones]

lemma Number.enumerate (hn : Number E n) (W : A → ℕ → Word)
    (hw : ∀ (B : Type) (D : Context B) (π : B → A), Refines D E π →
      ∀ i : B → ℕ, Number D i → Build D (fun y => W (π y) (i y))) :
    Build E (fun x => (List.range (n x)).flatMap (W x)) := by
  have hr := Build.scan hn (fun x _ w => W x w.length)
    (fun B D π h _ _ hw' => hw B D π h _ hw'.size)
  exact hr.congr (fun x => explode (W x) (n x))

lemma Number.mul (hm : Number E m) (hn : Number E n) :
    Number E (fun x => m x * n x) := by
  have hr := hm.enumerate (fun x _ => ones (n x)) (fun _ _ _ h _ _ => hn.reindex h)
  apply hr.congr
  intro x
  change (List.range (m x)).flatMap (fun _ => ones (n x)) = ones (m x * n x)
  generalize m x = i
  induction i with
  | zero => simp [ones]
  | succ i ih =>
    rw [List.range_succ,List.flatMap_append,ih,Nat.succ_mul]
    simp [ones]

lemma Number.exists_lt (hn : Number E n) (p : A → ℕ → Prop)
    (hw : ∀ (B : Type) (D : Context B) (π : B → A), Refines D E π →
      ∀ i : B → ℕ, Number D i → Test D (fun y => p (π y) (i y))) :
    Test E (fun x => ∃ i < n x, p x i) := by
  have hr := hn.enumerate (fun x i => if p x i then [true] else [])
    (fun B D π h i hi => hw B D π h i hi)
  apply hr.nonempty.congr
  intro x
  constructor
  · intro h
    by_contra! bad
    apply h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro b hb
    obtain ⟨i,hi,hb⟩ := List.mem_flatMap.mp hb
    simp [bad i (List.mem_range.mp hi)] at hb
  · rintro ⟨i,hi,hp⟩ h
    have : true ∈ (List.range (n x)).flatMap (fun j => if p x j then [true] else []) :=
      List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by simp [hp]⟩
    simp [h] at this

end
end BitMachine

open OMA.S_arxiv_2502_06045
namespace BitMachine
open Function Computability
open scoped Classical
noncomputable section

variable {A : Type} {E : Context A} {f : A → Word} {n : A → ℕ}

def inc : Word → Word
  | [] => [true]
  | false :: w => true :: w
  | true :: w => false :: inc w

def digit (b : Bool) (w : Word) : Word := if false ∈ w then [b] else [!b]

lemma inc_scan (w p : Word) :
    scan digit (w.reverse ++ p) ++ (if false ∈ w.reverse ++ p then [] else [true]) =
      scan digit p ++ (if false ∈ p then w else inc w) := by
  induction w generalizing p with
  | nil => by_cases h : false ∈ p <;> simp [inc,h]
  | cons b w ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,ih,scan]
    cases b <;> by_cases h : false ∈ p <;> simp [inc,digit,h]

lemma inc_formula (w : Word) :
    scan digit w.reverse ++ (if false ∈ w.reverse then [] else [true]) = inc w := by
  simpa [scan] using inc_scan w []

lemma Build.has_false (hf : Build E f) : Test E (fun x => false ∈ f x) := by
  have ht := hf.scan (fun _ b _ => if b then [] else [true])
    (fun _ D _ _ b _ _ => Build.fixed D (if b then [] else [true]))
  apply ht.nonempty.congr
  intro x
  change BitMachine.scan (fun b _ => if b then [] else [true]) (f x) ≠ [] ↔ false ∈ f x
  generalize f x = w
  induction w with
  | nil => simp [BitMachine.scan]
  | cons b w ih => cases b <;> simp [BitMachine.scan,← ih]

lemma Build.inc (hf : Build E f) : Build E (fun x => BitMachine.inc (f x)) := by
  have hlow := hf.reverse.scan (fun _ => digit) (fun _ D _ _ b w hw =>
    (hw.has_false.ite (Build.fixed D [b]) (Build.fixed D [!b])).congr
      (fun y => by by_cases h : false ∈ w y <;> simp [digit,h]))
  have hcarry := hf.reverse.has_false.ite (Build.fixed _ []) (Build.fixed _ [true])
  apply (hlow.append hcarry).congr
  intro x
  rw [← inc_formula]
  by_cases h : false ∈ (f x).reverse <;> simp [h]

lemma inc_pos (p : PosNum) : inc (encodePosNum p) = encodePosNum p.succ := by
  induction p with
  | one => rfl
  | bit0 p _ => rfl
  | bit1 p ih => exact congrArg (List.cons false) ih

lemma inc_num (n : Num) : inc (encodeNum n) = encodeNum n.succ := by
  cases n with
  | zero => rfl
  | pos p => exact inc_pos p

lemma inc_nat (n : ℕ) : inc (encodeNat n) = encodeNat (n+1) := by
  unfold encodeNat
  rw [Nat.cast_succ,Num.add_one,inc_num]

lemma repeated_inc (n : ℕ) : inc^[n] [] = encodeNat n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',ih,inc_nat]

lemma inc_length (w : Word) : (inc w).length ≤ w.length + 1 := by
  induction w with
  | nil => simp [inc]
  | cons b w ih => cases b <;> simp [inc,ih]

lemma encode_length (n : ℕ) : (encodeNat n).length ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [← inc_nat]
    exact (inc_length _).trans (Nat.succ_le_succ ih)

lemma Number.binary (hn : Number E n) : Build E (fun x => encodeNat (n x)) := by
  obtain ⟨p,hp⟩ := hn.bound
  have h := (Build.fixed E []).iterate hn (fun _ => inc) (fun _ _ _ _ _ hw => hw.inc)
    p (fun x i hi => by
      rw [repeated_inc]
      simp only [ones,List.length_replicate] at hi
      exact (encode_length _).trans (hi.trans (hp x)))
  exact h.congr (fun x => by simp [ones,repeated_inc])

end
end BitMachine

open OMA.S_arxiv_2502_06045
namespace BitMachine
open scoped Classical
noncomputable section

variable {A B C : Type} {E : Context A} {D : Context B} {G : Context C} {k : ℕ}

lemma Refines.trans {π : B → A} {ρ : C → B} (h : Refines D E π) (g : Refines G D ρ) :
    Refines G E (fun x => π (ρ x)) :=
  ⟨Finset.Subset.trans h.1 g.1,fun x => (g.2.1 x).trans (h.2.1 _),
    fun x i hi => (g.2.2 x i (h.1 hi)).trans (h.2.2 _ _ hi)⟩

lemma Number.forall_lt {n : A → ℕ} (hn : Number E n) (p : A → ℕ → Prop)
    (hw : ∀ (B : Type) (D : Context B) (π : B → A), Refines D E π →
      ∀ i : B → ℕ, Number D i → Test D (fun y => p (π y) (i y))) :
    Test E (fun x => ∀ i < n x, p x i) := by
  have hr := hn.exists_lt (fun x i => ¬p x i) (fun B D π h i hi => (hw B D π h i hi).neg)
  exact hr.neg.congr (fun x => by simp)

lemma Test.iff {p q : A → Prop} (hp : Test E p) (hq : Test E q) :
    Test E (fun x => p x ↔ q x) :=
  ((hp.and hq).or (hp.neg.and hq.neg)).congr (fun _ => by tauto)

lemma flat_filter (l : List A) (p : A → Bool) (f : A → Word) :
    (l.filter p).flatMap f = l.flatMap (fun i => if p i then f i else []) := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : p x <;> simp [h,ih]

lemma length_filter (l : List A) (p : A → Bool) :
    ones (l.filter p).length = l.flatMap (fun i => if p i then [true] else []) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases h : p x
    · simp [h,ih]
    · simp only [List.filter_cons,h,ite_true,List.length_cons,List.flatMap_cons,← ih]
      rfl

lemma val_range (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp

structure Rows (k : ℕ) where
  order : Word → ℕ
  count : Word → ℕ
  threshold : Word → ℕ
  live : Word → ℕ → Prop
  row : (x : Word) → ℕ → Finset (Fin (order x))
  bit : Word → ℕ → ℕ → Prop
  spec : ∀ x i (v : Fin (order x)), bit x i v.val ↔ v ∈ row x i
  uniform : ∀ x i, i < count x → live x i → (row x i).card = k

namespace Rows
variable (R : Rows k)

structure Effective : Prop where
  order : Number source R.order
  count : Number source R.count
  threshold : Number source R.threshold
  live : ∀ (A : Type) (E : Context A) (x : A → Word), Refines E source x →
    ∀ i : A → ℕ, Number E i → Test E (fun y => R.live (x y) (i y))
  bit : ∀ (A : Type) (E : Context A) (x : A → Word), Refines E source x →
    ∀ i j : A → ℕ, Number E i → Number E j → Test E (fun y => R.bit (x y) (i y) (j y))

def first (x : Word) (i : ℕ) : Prop :=
  R.live x i ∧ ¬ ∃ j < i, R.live x j ∧ R.row x j = R.row x i

def ids (x : Word) := (List.range (R.count x)).filter (fun i => decide (R.first x i))

lemma mem_ids {x : Word} {i : ℕ} : i ∈ R.ids x ↔ i < R.count x ∧ R.first x i := by
  simp [ids]

lemma unique (x : Word) : Set.InjOn (R.row x) (↑(R.ids x).toFinset) := by
  intro i hi j hj he
  obtain ⟨_,hli,hni⟩ := R.mem_ids.mp (List.mem_toFinset.mp hi)
  obtain ⟨_,hlj,hnj⟩ := R.mem_ids.mp (List.mem_toFinset.mp hj)
  rcases lt_trichotomy i j with h | h | h
  · exact (hnj ⟨i,h,hli,he⟩).elim
  · exact h
  · exact (hni ⟨j,h,hlj,he.symm⟩).elim

def graph (x : Word) : Hypergraph k where
  order := R.order x
  edges := (R.ids x).map (R.row x)
  nodup := by
    have h : (R.ids x).Nodup := List.nodup_range.filter _
    apply h.map_on
    intro i hi j hj he
    exact R.unique x (List.mem_toFinset.mpr hi) (List.mem_toFinset.mpr hj) he
  uniform := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    obtain ⟨hb,hl,_⟩ := R.mem_ids.mp hi
    exact R.uniform x i hb hl

def instanceOf (x : Word) : Instance k := (R.graph x, R.threshold x)

lemma mem_graph (x : Word) (e : Finset (Fin (R.order x))) :
    e ∈ (R.graph x).edges.toFinset ↔ ∃ i < R.count x, R.live x i ∧ R.row x i = e := by
  change e ∈ ((R.ids x).map (R.row x)).toFinset ↔ _
  rw [List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨i,hi,he⟩
    obtain ⟨hb,hl,_⟩ := R.mem_ids.mp hi
    exact ⟨i,hb,hl,he⟩
  · intro h
    obtain ⟨hi,hl,he⟩ := Nat.find_spec h
    refine ⟨Nat.find h,R.mem_ids.mpr ⟨hi,hl,?_⟩,he⟩
    rintro ⟨j,hj,hlj,hej⟩
    exact (Nat.find_min h hj) ⟨hj.trans hi,hlj,hej.trans he⟩

lemma eq_row (x : Word) (i j : ℕ) :
    R.row x i = R.row x j ↔ ∀ v < R.order x, R.bit x i v ↔ R.bit x j v := by
  constructor
  · intro he v hv
    rw [R.spec x i ⟨v,hv⟩,R.spec x j ⟨v,hv⟩,he]
  · intro h
    ext v
    rw [← R.spec,← R.spec]
    exact h v.val v.isLt

lemma test_first (h : R.Effective) (x : A → Word) (hx : Refines E source x)
    (i : A → ℕ) (hi : Number E i) : Test E (fun y => R.first (x y) (i y)) := by
  apply (h.live _ _ x hx i hi).and
  apply Test.neg
  apply hi.exists_lt (fun y j => R.live (x y) j ∧ R.row (x y) j = R.row (x y) (i y))
  intro B D π hd j hj
  apply (h.live _ _ _ (hx.trans hd) j hj).and
  have hsize := h.order.reindex (hx.trans hd)
  have ht := hsize.forall_lt
    (fun y v => R.bit (x (π y)) (j y) v ↔ R.bit (x (π y)) (i (π y)) v)
    (fun _ _ _ he _ hv =>
      (h.bit _ _ _ ((hx.trans hd).trans he) _ _ (hj.reindex he) hv).iff
      (h.bit _ _ _ ((hx.trans hd).trans he) _ _ ((hi.reindex hd).reindex he) hv))
  exact ht.congr (fun _ => (R.eq_row _ _ _).symm)

lemma count_ok (h : R.Effective) : Number source (fun x => (R.ids x).length) := by
  have hr := h.count.enumerate (fun x i => if R.first x i then [true] else [])
    (fun _ _ _ hx _ hi => R.test_first h _ hx _ hi)
  apply hr.congr
  intro x
  unfold ids
  rw [length_filter]
  simp

def payload (x : Word) (i : ℕ) : Word :=
  (List.range (R.order x)).flatMap (fun j => if R.bit x i j then unary j else [])

lemma payload_spec (x : Word) (i : ℕ) : R.payload x i =
    ((List.finRange (R.order x)).filter (fun v => decide (v ∈ R.row x i))).flatMap
      (fun v => unary v.val) := by
  rw [payload,← val_range,List.flatMap_map,flat_filter]
  apply List.flatMap_congr
  intro v _
  simp [R.spec]

lemma payload_ok (h : R.Effective) (x : A → Word) (hx : Refines E source x)
    (i : A → ℕ) (hi : Number E i) : Build E (fun y => R.payload (x y) (i y)) := by
  apply (h.order.reindex hx).enumerate (fun y j => if R.bit (x y) (i y) j then unary j else [])
  intro B D π hd j hj
  exact (h.bit _ _ _ (hx.trans hd) _ _ (hi.reindex hd) hj).ite hj.unary (Build.fixed _ [])

lemma data_ok (h : R.Effective) :
    Build source (fun x => (R.ids x).flatMap (R.payload x)) := by
  have hr := h.count.enumerate (fun x i => if R.first x i then R.payload x i else [])
    (fun _ _ _ hx _ hi => (R.test_first h _ hx _ hi).ite
      (R.payload_ok h _ hx _ hi) (Build.fixed _ []))
  apply hr.congr
  intro x
  unfold ids
  rw [flat_filter]
  simp

theorem time (h : R.Effective) : PolyTime id encodeInstance R.instanceOf := by
  apply Build.poly
  have hm := ((h.order.unary.append (R.count_ok h).unary).append (R.data_ok h)).append
    h.threshold.binary
  apply hm.congr
  intro x
  simp only [encodeInstance,instanceOf,graph,List.length_map,List.flatMap_map]
  have he : (R.ids x).flatMap (R.payload x) = (R.ids x).flatMap (fun i =>
      ((List.finRange (R.order x)).filter (fun v => decide (v ∈ R.row x i))).flatMap
        (fun v => unary v.val)) := List.flatMap_congr (fun i _ => R.payload_spec x i)
  rw [he] <;> rfl
end Rows
end
end BitMachine


open OMA.S_arxiv_2502_06045
namespace Blocks
open Finset
open scoped Classical
noncomputable section

variable {k n : ℕ} {F : Hypergraph k} {I U : Type}
abbrev Edge (n : ℕ) := Finset (Fin n)

def Rigid (F : Hypergraph k) : Prop :=
  ∀ A B : Edge F.order, (A ∩ B).card ≤ k →
    (∀ e ∈ F.edges, e ⊆ A ∨ e ⊆ B) →
    (∀ e ∈ F.edges, e ⊆ A) ∨ (∀ e ∈ F.edges, e ⊆ B)

def picture (F : Hypergraph k) (p : Fin F.order ↪ Fin n) : Finset (Edge n) :=
  F.edges.toFinset.image (map p)

lemma size_picture (p : Fin F.order ↪ Fin n) :
    (picture F p).card = F.edges.toFinset.card :=
  card_image_of_injective _ (map_injective _)

lemma mem_picture {p : Fin F.order ↪ Fin n} {e : Edge n} :
    e ∈ picture F p ↔ ∃ f ∈ F.edges, f.map p = e := by
  simp [picture]

lemma rigid_image (h : Rigid F) (p : Fin F.order ↪ Fin n)
    (A B : Edge n) (ht : (A ∩ B).card ≤ k)
    (hc : ∀ e ∈ picture F p, e ⊆ A ∨ e ⊆ B) :
    (∀ e ∈ picture F p, e ⊆ A) ∨ (∀ e ∈ picture F p, e ⊆ B) := by
  let pre := fun s : Edge n => s.preimage p p.injective.injOn
  have hb : (pre A ∩ pre B).card ≤ k := by
    refine le_trans (card_le_card_of_injOn p ?_ p.injective.injOn) ht
    intro x hx
    exact mem_inter.mpr ⟨mem_preimage.mp (mem_inter.mp hx).1,mem_preimage.mp (mem_inter.mp hx).2⟩
  have hm (e) (he : e ∈ F.edges) : e ⊆ pre A ∨ e ⊆ pre B :=
    (hc _ (mem_picture.mpr ⟨e,he,rfl⟩)).imp
      map_subset_iff_subset_preimage.mp map_subset_iff_subset_preimage.mp
  have lift (s) (hs : ∀ e ∈ F.edges, e ⊆ pre s) :
      ∀ e ∈ picture F p, e ⊆ s := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := mem_picture.mp he
    exact map_subset_iff_subset_preimage.mpr (hs f hf)
  exact (h _ _ hb hm).imp (lift A) (lift B)

def LocalTree (d k : ℕ) (bag : I → Edge n) : Prop :=
  ∀ S : Finset I, 1 < S.card → S.card ≤ d →
    ∃ i ∈ S, (bag i ∩ (S.erase i).biUnion bag).card ≤ k ∧
      ∃ j ∈ S.erase i, bag i ∩ (S.erase i).biUnion bag ⊆ bag j

lemma one_bag (h : Rigid F) (bag : I → Edge n)
    (ht : LocalTree F.edges.toFinset.card k bag)
    (p : Fin F.order ↪ Fin n) (S : Finset I) (hs : S.card ≤ F.edges.toFinset.card)
    (hc : ∀ e ∈ picture F p, ∃ i ∈ S, e ⊆ bag i)
    (hn : S.Nonempty) :
    ∃ i ∈ S, ∀ e ∈ picture F p, e ⊆ bag i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h1 : 1 < S.card
    · obtain ⟨i,hi,hcut,j₀,hj₀,hsub₀⟩ := ht S h1 hs
      have hb (e) (he : e ∈ picture F p) :
          e ⊆ bag i ∨ e ⊆ (S.erase i).biUnion bag := by
        obtain ⟨j,hj,hb⟩ := hc e he
        by_cases heq : j = i
        · exact .inl (heq ▸ hb)
        exact .inr (fun x hx => mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨heq,hj⟩,hb hx⟩)
      rcases rigid_image h p _ _ hcut hb with hall | hall
      · exact ⟨i,hi,hall⟩
      have hrest : ∀ e ∈ picture F p, ∃ j ∈ S.erase i, e ⊆ bag j := by
        intro e he
        obtain ⟨j,hj,hsub⟩ := hc e he
        by_cases heq : j = i
        · subst j
          exact ⟨j₀,hj₀,Subset.trans (subset_inter hsub (hall e he)) hsub₀⟩
        exact ⟨j,mem_erase.mpr ⟨heq,hj⟩,hsub⟩
      obtain ⟨j,hj,hh⟩ := ih _ (erase_ssubset hi) (card_erase_le.trans hs) hrest ⟨j₀,hj₀⟩
      exact ⟨j,mem_of_mem_erase hj,hh⟩
    · obtain ⟨i,hi⟩ := hn
      have eq : S = {i} := eq_singleton_iff_unique_mem.mpr
        ⟨hi,fun _ h' => card_le_one.mp (show S.card ≤ 1 by omega) _ h' _ hi⟩
      subst S
      exact ⟨i, mem_singleton_self _, fun e he => by simpa using hc e he⟩

structure Layout (F : Hypergraph k) (I : Type) (n : ℕ) where
  emb : I → (Fin F.order ↪ Fin n)
  bag : I → Edge n
  holds : ∀ i, ∀ e ∈ picture F (emb i), e ⊆ bag i
  tree : LocalTree F.edges.toFinset.card k bag
  full : ∀ i j, ∀ e ∈ picture F (emb j), e ⊆ bag i → e ∈ picture F (emb i)

variable (L : Layout F I n)

def host [Fintype I] : Finset (Edge n) := univ.biUnion fun i => picture F (L.emb i)

lemma mem_host [Fintype I] {e : Edge n} :
    e ∈ host L ↔ ∃ i, e ∈ picture F (L.emb i) := by
  simp [host]

set_option maxHeartbeats 1200000 in
lemma capture [Fintype I] (h : Rigid F) (hn : F.edges.toFinset.Nonempty)
    (p : Fin F.order ↪ Fin n) (hp : ∀ e ∈ picture F p, e ∈ host L) :
    ∃ i, picture F p = picture F (L.emb i) := by
  have hx : ∀ e : ↥(picture F p), ∃ i, e.val ∈ picture F (L.emb i) :=
    fun e => (mem_host L).mp (hp _ e.property)
  choose owner ho using hx
  let S := univ.image owner
  have hs : S.card ≤ F.edges.toFinset.card := by
    apply card_image_le.trans
    rw [card_univ,Fintype.card_coe,size_picture]
  have hc : ∀ e ∈ picture F p, ∃ i ∈ S, e ⊆ L.bag i := by
    intro e he
    exact ⟨owner ⟨e,he⟩,mem_image_of_mem owner (mem_univ (⟨e,he⟩ : ↥(picture F p))),L.holds (owner ⟨e,he⟩) e (ho ⟨e,he⟩)⟩
  have hne : S.Nonempty := by
    obtain ⟨e,he⟩ := hn
    obtain ⟨i,hi,_⟩ := hc _ (mem_picture.mpr ⟨e,List.mem_toFinset.mp he,rfl⟩)
    exact ⟨i,hi⟩
  obtain ⟨i,_,hall⟩ := one_bag h L.bag L.tree p S hs hc hne
  refine ⟨i,eq_of_subset_of_card_le ?_ (by rw [size_picture,size_picture])⟩
  intro e he
  exact L.full i _ _ (ho ⟨e,he⟩) (hall e he)

section
variable [Fintype I]

def graph : Hypergraph k where
  order := n
  edges := (host L).toList
  nodup := nodup_toList _
  uniform := by
    intro e he
    obtain ⟨i,hi⟩ := (mem_host L).mp (mem_toList.mp he)
    obtain ⟨f,hf,rfl⟩ := mem_picture.mp hi
    rw [card_map,F.uniform _ hf]

def Cover (ends : I → Finset U) (t : ℕ) : Prop :=
  ∃ C : Finset U, C.card ≤ t ∧ ∀ i, ∃ v ∈ C, v ∈ ends i

structure Ports (L : Layout F I n) (ends : I → Finset U) where
  port : U → Edge n
  used : ∀ i, ∀ v ∈ ends i, port v ∈ picture F (L.emb i)
  assign : ∀ e ∈ host L, ∃ v, ∀ i, e ∈ picture F (L.emb i) → v ∈ ends i

set_option maxHeartbeats 1200000 in
theorem cover_iff (h : Rigid F) (hn : F.edges.toFinset.Nonempty)
    {ends : I → Finset U} (P : Ports L ends) (t : ℕ) :
    Cover ends t ↔ CanDelete F (graph L,t) := by
  change Cover ends t ↔ ∃ D : Finset (Edge n), D ⊆ (host L).toList.toFinset ∧
    D.card ≤ t ∧ ¬ HasCopy F ((host L).toList.toFinset \ D)
  rw [toList_toFinset]
  constructor
  · rintro ⟨C,hc,hend⟩
    let D := (C.image P.port) ∩ host L
    refine ⟨D,inter_subset_right, (card_le_card inter_subset_left).trans
      (card_image_le.trans hc),?_⟩
    rintro ⟨p,hp⟩
    have him (e) (he : e ∈ picture F p) : e ∈ host L \ D := by
      obtain ⟨f,hf,rfl⟩ := mem_picture.mp he
      exact hp f hf
    obtain ⟨i,hi⟩ := capture L h hn p (fun e he => (mem_sdiff.mp (him e he)).1)
    obtain ⟨v,hv,hu⟩ := hend i
    have hvp : P.port v ∈ picture F p := hi.symm ▸ P.used i v hu
    obtain ⟨hm,hd⟩ := mem_sdiff.mp (him _ hvp)
    exact hd (mem_inter.mpr ⟨mem_image_of_mem P.port hv,hm⟩)
  · rintro ⟨D,hD,hc,hfree⟩
    have ht : ∀ e : ↥D, ∃ v, ∀ i, e.val ∈ picture F (L.emb i) → v ∈ ends i :=
      fun e => P.assign e.val (hD e.property)
    choose f hf using ht
    refine ⟨univ.image f, card_image_le.trans (by rwa [card_univ,Fintype.card_coe]),?_⟩
    intro i
    by_contra! hi
    apply hfree
    refine ⟨L.emb i,fun e he => ?_⟩
    have hm : e.map (L.emb i) ∈ picture F (L.emb i) := mem_picture.mpr ⟨e,he,rfl⟩
    refine mem_sdiff.mpr ⟨(mem_host L).mpr ⟨i,hm⟩,fun hd => ?_⟩
    exact hi _ (mem_image_of_mem f (mem_univ ⟨_,hd⟩)) (hf ⟨_,hd⟩ i hm)


end
variable {d : ℕ}

def Sparse (d : ℕ) (ends : I → Finset U) : Prop :=
  ∀ S : Finset I, 1 < S.card → S.card ≤ d →
    ∃ i ∈ S, ∃ v ∈ ends i, ∀ j ∈ S.erase i, v ∉ ends j

structure Routes (d : ℕ) (I U : Type) where
  a : I → U
  b : I → U
  ne : ∀ i, a i ≠ b i
  sparse : Sparse d (fun i => {a i,b i})

def Routes.ends (R : Routes d I U) (i : I) : Finset U := {R.a i,R.b i}

lemma Routes.leaf (R : Routes d I U) (S : Finset I) (hs : 1 < S.card) (hd : S.card ≤ d) :
    ∃ i ∈ S, ∃ w ∈ R.ends i, ∃ j ∈ S.erase i,
      ∀ z ∈ R.ends i, (∃ l ∈ S.erase i, z ∈ R.ends l) → z = w ∧ z ∈ R.ends j := by
  obtain ⟨i,hi,v,hv,hout⟩ := R.sparse S hs hd
  have hpos : (S.erase i).Nonempty := by
    rw [← card_pos,card_erase_of_mem hi]; omega
  have hchoose : ∃ w ∈ R.ends i, ∀ z ∈ R.ends i, z ≠ v → z = w := by
    simp only [Routes.ends,mem_insert,mem_singleton] at hv ⊢
    rcases hv with rfl | rfl
    · exact ⟨_,.inr rfl,fun _ hz h => hz.resolve_left h⟩
    · exact ⟨_,.inl rfl,fun _ hz h => hz.resolve_right h⟩
  obtain ⟨w,hw,huniq⟩ := hchoose
  obtain ⟨j,hj,hmem⟩ : ∃ j ∈ S.erase i, (∃ l ∈ S.erase i, w ∈ R.ends l) → w ∈ R.ends j := by
    by_cases h : ∃ l ∈ S.erase i, w ∈ R.ends l
    · obtain ⟨l,hl,hw'⟩ := h
      exact ⟨l,hl,fun _ => hw'⟩
    · exact ⟨_,hpos.choose_spec,fun hx => (h hx).elim⟩
  refine ⟨i,hi,w,hw,j,hj,?_⟩
  rintro z hz ⟨l,hl,hz'⟩
  have heq := huniq z hz (by rintro rfl; exact hout l hl hz')
  subst z
  exact ⟨rfl,hmem ⟨l,hl,hz'⟩⟩

lemma Routes.common (R : Routes d I U) (hd : 2 ≤ d) {i j : I} (hne : i ≠ j)
    {x y : U} (hxi : x ∈ R.ends i) (hxj : x ∈ R.ends j)
    (hyi : y ∈ R.ends i) (hyj : y ∈ R.ends j) : x = y := by
  have hs : ({i,j} : Finset I).card = 2 := by simp [hne]
  obtain ⟨l,hl,v,hv,hout⟩ := R.sparse {i,j} (by omega) (by omega)
  have hx : x ≠ v := by
    intro he
    subst v
    rcases mem_insert.mp hl with rfl | hlj
    · exact hout j (mem_erase.mpr ⟨Ne.symm hne,by simp⟩) hxj
    · have := mem_singleton.mp hlj
      subst l
      exact hout i (mem_erase.mpr ⟨hne,by simp⟩) hxi
  have hy : y ≠ v := by
    intro he
    subst v
    rcases mem_insert.mp hl with rfl | hlj
    · exact hout j (mem_erase.mpr ⟨Ne.symm hne,by simp⟩) hyj
    · have := mem_singleton.mp hlj
      subst l
      exact hout i (mem_erase.mpr ⟨hne,by simp⟩) hyi
  simp only [Routes.ends,mem_insert,mem_singleton] at hl hv hxi hxj hyi hyj
  grind

structure Terminals (F : Hypergraph k) where
  A : Edge F.order
  B : Edge F.order
  ha : A ∈ F.edges
  hb : B ∈ F.edges
  disj : Disjoint A B
  perm : Equiv.Perm (Fin F.order)
  eq : B.map perm.toEmbedding = A

lemma Terminals.two (T : Terminals F) (hk : 0 < k) : 2 ≤ F.edges.toFinset.card := by
  have hne : T.A ≠ T.B := by
    intro h
    have hm := T.disj
    rw [← h,disjoint_self] at hm
    have ht := F.uniform _ T.ha
    change T.A = ∅ at hm
    rw [hm,card_empty] at ht
    omega
  have hs : ({T.A,T.B} : Finset (Edge F.order)) ⊆ F.edges.toFinset := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hxb
    · exact List.mem_toFinset.mpr T.ha
    · rw [mem_singleton.mp hxb]
      exact List.mem_toFinset.mpr T.hb
  simpa [hne] using card_le_card hs

abbrev Space (F : Hypergraph k) (I U : Type) := (U ⊕ I) × Fin F.order

variable (T : Terminals F) (R : Routes F.edges.toFinset.card I U)
variable (lab : Space F I U ≃ Fin n)

def fiber (u : U ⊕ I) : Fin F.order ↪ Fin n where
  toFun x := lab (u,x)
  inj' := fun _ _ h => (Prod.mk.inj (lab.injective h)).2

lemma fiber_apply (u : U ⊕ I) (x : Fin F.order) : fiber lab u x = lab (u,x) := rfl

def port (u : U) := T.A.map (fiber lab (.inl u))

def localMap (i : I) : Fin F.order ↪ Fin n where
  toFun x :=
    if x ∈ T.A then lab (.inl (R.a i),x)
    else if x ∈ T.B then lab (.inl (R.b i),T.perm x)
    else lab (.inr i,x)
  inj' := by
    intro x y h
    dsimp only at h
    split_ifs at h <;> simp [R.ne i,(R.ne i).symm] at h <;> assumption

lemma localMap_apply (i : I) (x : Fin F.order) :
    localMap T R lab i x =
      if x ∈ T.A then lab (.inl (R.a i),x)
      else if x ∈ T.B then lab (.inl (R.b i),T.perm x)
      else lab (.inr i,x) := rfl

def zone (i : I) : Edge n :=
  univ.map (fiber lab (.inr i)) ∪ (R.ends i).biUnion (port T lab)

lemma marks (i : I) (v : U) (hv : v ∈ R.ends i) :
    port T lab v ∈ picture F (localMap T R lab i) := by
  apply mem_picture.mpr
  simp only [Routes.ends,mem_insert,mem_singleton] at hv
  rcases hv with rfl | rfl
  · refine ⟨T.A,T.ha,?_⟩
    unfold port
    rw [map_eq_image,map_eq_image]
    exact image_congr (fun x hx => by change x ∈ T.A at hx; simp [localMap_apply,hx,fiber_apply])
  · refine ⟨T.B,T.hb,?_⟩
    unfold port
    rw [← T.eq,map_map,map_eq_image,map_eq_image]
    apply image_congr
    intro x hx
    change x ∈ T.B at hx
    have hxa : x ∉ T.A := fun ha => disjoint_left.mp T.disj ha hx
    simp [localMap_apply,hxa,hx,fiber_apply]

lemma holds_zone (i : I) (e : Edge n) (he : e ∈ picture F (localMap T R lab i)) :
    e ⊆ zone T R lab i := by
  obtain ⟨f,_,rfl⟩ := mem_picture.mp he
  intro x hx
  obtain ⟨v,_,rfl⟩ := mem_map.mp hx
  rw [localMap_apply]
  by_cases ha : v ∈ T.A
  · rw [if_pos ha]
    exact mem_union_right _ (mem_biUnion.mpr ⟨R.a i,by simp [Routes.ends],
      mem_map.mpr ⟨v,ha,rfl⟩⟩)
  rw [if_neg ha]
  by_cases hb : v ∈ T.B
  · rw [if_pos hb]
    have hm : T.perm v ∈ T.A := by
      rw [← T.eq]
      exact mem_map.mpr ⟨v,hb,rfl⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨R.b i,by simp [Routes.ends],
      mem_map.mpr ⟨_,hm,rfl⟩⟩)
  rw [if_neg hb]
  exact mem_union_left _ (mem_map.mpr ⟨v,mem_univ _,rfl⟩)

lemma mem_zone {i : I} {x : Fin n} :
    x ∈ zone T R lab i ↔ (∃ y, lab (.inr i,y) = x) ∨
      ∃ v ∈ R.ends i, ∃ y ∈ T.A, lab (.inl v,y) = x := by
  simp [zone,port,mem_map,fiber_apply]

lemma shared_zone {i j : I} (hne : i ≠ j) {x : Fin n}
    (hi : x ∈ zone T R lab i) (hj : x ∈ zone T R lab j) :
    ∃ v ∈ R.ends i, v ∈ R.ends j ∧ x ∈ port T lab v := by
  rcases (mem_zone T R lab).mp hi with ⟨a,rfl⟩ | ⟨v,hv,a,ha,rfl⟩ <;>
    rcases (mem_zone T R lab).mp hj with ⟨b,hb⟩ | ⟨w,hw,b,_,hb⟩
  · exact False.elim (hne (Sum.inr.inj (Prod.mk.inj (lab.injective hb.symm)).1))
  · simp at hb
  · simp at hb
  · have hwv : w = v := Sum.inl.inj (Prod.mk.inj (lab.injective hb)).1
    subst w
    exact ⟨v,hv,hw,mem_map.mpr ⟨a,ha,rfl⟩⟩

lemma local_tree : LocalTree F.edges.toFinset.card k (zone T R lab) := by
  intro S hs hd
  obtain ⟨i,hi,w,_,j,hj,h⟩ := R.leaf S hs hd
  have hsub : zone T R lab i ∩ (S.erase i).biUnion (zone T R lab) ⊆
      port T lab w ∩ zone T R lab j := by
    intro x hx
    obtain ⟨hxi,hx'⟩ := mem_inter.mp hx
    obtain ⟨l,hl,hxl⟩ := mem_biUnion.mp hx'
    obtain ⟨v,hvi,hvl,hv⟩ := shared_zone T R lab (Ne.symm (mem_erase.mp hl).1) hxi hxl
    obtain ⟨rfl,hvj⟩ := h v hvi ⟨l,hl,hvl⟩
    exact mem_inter.mpr ⟨hv,mem_union_right _ (mem_biUnion.mpr ⟨v,hvj,hv⟩)⟩
  refine ⟨i,hi,?_,j,hj,Subset.trans hsub inter_subset_right⟩
  have hcard : (port T lab w).card = k := by rw [port,card_map,F.uniform _ T.ha]
  exact (card_le_card (Subset.trans hsub inter_subset_left)).trans hcard.le

lemma card_of_picture {p : Fin F.order ↪ Fin n} {e : Edge n} (he : e ∈ picture F p) :
    e.card = k := by
  obtain ⟨f,hf,rfl⟩ := mem_picture.mp he
  rw [card_map,F.uniform _ hf]

lemma shared_edge (hk : 0 < k) {i j : I} (hne : i ≠ j) {e : Edge n}
    (he : e.card = k) (hi : e ⊆ zone T R lab i) (hj : e ⊆ zone T R lab j) :
    ∃ v ∈ R.ends i, v ∈ R.ends j ∧ e = port T lab v := by
  obtain ⟨x,hx⟩ := card_pos.mp (he.symm ▸ hk : 0 < e.card)
  obtain ⟨v,hvi,hvj,_⟩ := shared_zone T R lab hne (hi hx) (hj hx)
  refine ⟨v,hvi,hvj,eq_of_subset_of_card_le ?_ (by rw [port,card_map,F.uniform _ T.ha,he])⟩
  intro y hy
  obtain ⟨w,hwi,hwj,hwy⟩ := shared_zone T R lab hne (hi hy) (hj hy)
  rwa [R.common (T.two hk) hne hvi hvj hwi hwj]

def makeLayout (hk : 0 < k) : Layout F I n where
  emb := localMap T R lab
  bag := zone T R lab
  holds := holds_zone T R lab
  tree := local_tree T R lab
  full := by
    intro i j e he hi
    by_cases h : i = j
    · rwa [h]
    obtain ⟨v,hv,_,rfl⟩ := shared_edge T R lab hk h (card_of_picture he) hi
      (holds_zone T R lab j _ he)
    exact marks T R lab i v hv

lemma port_unique (hk : 0 < k) {u v : U} (h : port T lab u = port T lab v) : u = v := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.A.card by rwa [F.uniform _ T.ha])
  have he : lab (.inl u,x) ∈ port T lab v := by
    rw [← h]
    exact mem_map.mpr ⟨x,hx,rfl⟩
  obtain ⟨y,_,hy⟩ := mem_map.mp he
  have hm : lab (.inl v,y) = lab (.inl u,x) := hy
  exact Sum.inl.inj (Prod.mk.inj (lab.injective hm.symm)).1

variable [Fintype I]

def makePorts (hk : 0 < k) : Ports (makeLayout T R lab hk) R.ends where
  port := port T lab
  used := marks T R lab
  assign := by
    intro e he
    obtain ⟨i,hi⟩ := (mem_host _).mp he
    change e ∈ picture F (localMap T R lab i) at hi
    by_cases h : ∃ j, i ≠ j ∧ e ∈ picture F (localMap T R lab j)
    · obtain ⟨j,hij,hj⟩ := h
      obtain ⟨v,hvi,_,hv⟩ := shared_edge T R lab hk hij (card_of_picture hi)
        (holds_zone T R lab i e hi) (holds_zone T R lab j e hj)
      refine ⟨v,fun l hl => ?_⟩
      by_cases hil : i = l
      · rwa [← hil]
      obtain ⟨w,_,hwl,hw⟩ := shared_edge T R lab hk hil (card_of_picture hi)
        (holds_zone T R lab i e hi) (holds_zone T R lab l e hl)
      rwa [port_unique T lab hk (hv.symm.trans hw)]
    · refine ⟨R.a i,fun j hj => ?_⟩
      have eq : i = j := by
        by_contra hne
        exact h ⟨j,hne,hj⟩
      simp [Routes.ends,eq]

theorem disjoint_reduction (h : Rigid F) (hk : 0 < k) (t : ℕ) :
    Cover R.ends t ↔ CanDelete F (graph (makeLayout T R lab hk),t) := by
  exact cover_iff _ h ⟨T.A,List.mem_toFinset.mpr T.ha⟩ (makePorts T R lab hk) t

end
end Blocks

open OMA.S_arxiv_2502_06045
namespace Blocks
open Finset
open scoped Classical
noncomputable section

variable {k d : ℕ} {I U : Type} {F : Hypergraph k}

abbrev Tri (I : Type) := I ⊕ I ⊕ I
abbrev Ext (I U : Type) := U ⊕ I ⊕ I

def start (a : I → U) : Tri I → Ext I U
  | .inl i => .inl (a i)
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr i) => .inr (.inr i)

def finish (b : I → U) : Tri I → Ext I U
  | .inl i => .inr (.inl i)
  | .inr (.inl i) => .inr (.inr i)
  | .inr (.inr i) => .inl (b i)

def pair (a b : I → U) (i : I) : Finset U := {a i,b i}

lemma covers_pair {a b : I → U} {t : ℕ} :
    Cover (pair a b) t ↔ ∃ C : Finset U, C.card ≤ t ∧ ∀ i, a i ∈ C ∨ b i ∈ C := by
  simp [Cover,pair,and_or_left,exists_or]

lemma expand_cover [Fintype I] (a b : I → U) (t : ℕ) :
    Cover (pair a b) t ↔ Cover (pair (start a) (finish b)) (t + Fintype.card I) := by
  rw [covers_pair,covers_pair]
  constructor
  · rintro ⟨C,hc,hh⟩
    let L := univ.filter fun i => a i ∉ C
    let R := univ.filter fun i => a i ∈ C
    have he : L.card + R.card = Fintype.card I := by
      dsimp [L,R]
      rw [add_comm,card_filter_add_card_filter_not,card_univ]
    refine ⟨C.disjSum (L.disjSum R),?_,?_⟩
    · rw [card_disjSum,card_disjSum,he]
      exact Nat.add_le_add_right hc _
    · rintro (i | i | i)
      · simp [start,finish,L,Classical.em]
      · simp [start,finish,L,R]; tauto
      · simpa [start,finish,R] using hh i
  · rintro ⟨D,hd,hh⟩
    let C := D.toLeft
    let L := D.toRight.toLeft
    let R := D.toRight.toRight
    have hl (i) : a i ∈ C ∨ i ∈ L := by
      simpa [start,finish,C,L] using hh (.inl i)
    have hm (i) : i ∈ L ∨ i ∈ R := by
      simpa [start,finish,L,R] using hh (.inr (.inl i))
    have hr (i) : i ∈ R ∨ b i ∈ C := by
      simpa [start,finish,R,C] using hh (.inr (.inr i))
    have hu : L ∪ R = univ := eq_univ_of_forall fun i => mem_union.mpr (hm i)
    have hsum : C.card + (L.card + R.card) = D.card := by
      dsimp [C,L,R]
      rw [card_toLeft_add_card_toRight,card_toLeft_add_card_toRight]
    have he := card_union_add_card_inter L R
    rw [hu,card_univ] at he
    refine ⟨C ∪ (L ∩ R).image a,?_,?_⟩
    · apply (card_union_le _ _).trans
      have : ((L ∩ R).image a).card ≤ (L ∩ R).card := card_image_le
      omega
    · intro i
      rcases hl i with hi | hi
      · exact .inl (mem_union_left _ hi)
      rcases hr i with hj | hj
      · exact .inl (mem_union_right _ (mem_image_of_mem _ (mem_inter.mpr ⟨hi,hj⟩)))
      exact .inr (mem_union_left _ hj)

def Cyclic (ends : I → Finset U) (S : Finset I) : Prop :=
  ∀ i ∈ S, ∀ v ∈ ends i, ∃ j ∈ S.erase i, v ∈ ends j

lemma internal_left (a b : I → U) (j : Tri I) (i : I) :
    Sum.inr (Sum.inl i) ∈ pair (start a) (finish b) j ↔
      j = .inl i ∨ j = .inr (.inl i) := by
  rcases j with j | j | j <;> simp [pair,start,finish,eq_comm]

lemma internal_right (a b : I → U) (j : Tri I) (i : I) :
    Sum.inr (Sum.inr i) ∈ pair (start a) (finish b) j ↔
      j = .inr (.inl i) ∨ j = .inr (.inr i) := by
  rcases j with j | j | j <;> simp [pair,start,finish,eq_comm]

lemma side_eq {s : Finset I} {e : I → Finset U} (h : Cyclic e s)
    {v : U} {x y : I} (hp : ∀ j, v ∈ e j ↔ j = x ∨ j = y) : x ∈ s ↔ y ∈ s := by
  constructor
  · intro hx
    obtain ⟨j,hj,hm⟩ := h x hx v ((hp x).mpr (.inl rfl))
    have he := ((hp j).mp hm).resolve_left (mem_erase.mp hj).1
    exact he ▸ mem_of_mem_erase hj
  · intro hy
    obtain ⟨j,hj,hm⟩ := h y hy v ((hp y).mpr (.inr rfl))
    have he := ((hp j).mp hm).resolve_right (mem_erase.mp hj).1
    exact he ▸ mem_of_mem_erase hj

lemma Cyclic.other {e : I → Finset U} {s : Finset I} (h : Cyclic e s)
    (i : I) (hi : i ∈ s) {v : U} (hv : v ∈ e i) : ∃ j, j ≠ i ∧ j ∈ s ∧ v ∈ e j := by
  obtain ⟨j,hj,hv'⟩ := h i hi v hv
  exact ⟨j,(mem_erase.mp hj).1,(mem_erase.mp hj).2,hv'⟩

lemma project_cycle (a b : I → U) (hne : ∀ i, a i ≠ b i)
    {s : Finset (Tri I)} (h : Cyclic (pair (start a) (finish b)) s) :
    s.card = 3 * s.toLeft.card ∧ Cyclic (pair a b) s.toLeft := by
  have h₀ (i) : Sum.inl i ∈ s ↔ Sum.inr (Sum.inl i) ∈ s :=
    side_eq h (fun j => internal_left a b j i)
  have h₁ (i) : Sum.inl i ∈ s ↔ Sum.inr (Sum.inr i) ∈ s :=
    (h₀ i).trans (side_eq h (fun j => internal_right a b j i))
  constructor
  · have he : s.toLeft = s.toRight.toLeft := by
      ext i; simpa only [mem_toLeft,mem_toRight] using h₀ i
    have hf : s.toLeft = s.toRight.toRight := by
      ext i; simpa only [mem_toLeft,mem_toRight] using h₁ i
    have hu : s.toLeft.card + s.toRight.card = s.card := card_toLeft_add_card_toRight
    have hv : s.toRight.toLeft.card + s.toRight.toRight.card = s.toRight.card :=
      card_toLeft_add_card_toRight
    rw [← he,← hf] at hv
    omega
  · intro i hi v hv
    have hx : ∃ p ∈ s, Sum.inl v ∈ pair (start a) (finish b) p ∧
        (p = Sum.inl i ∧ v = a i ∨ p = Sum.inr (Sum.inr i) ∧ v = b i) := by
      simp only [pair,mem_insert,mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨_,mem_toLeft.mp hi,by simp [pair,start],.inl ⟨rfl,rfl⟩⟩
      · exact ⟨_,(h₁ i).mp (mem_toLeft.mp hi),by simp [pair,finish],.inr ⟨rfl,rfl⟩⟩
    obtain ⟨p,hp,hv',hp'⟩ := hx
    obtain ⟨q,hne',hq',hvq⟩ := h.other p hp hv'
    rcases q with j | j | j
    · have hvj : v = a j := by simpa [pair,start,finish] using hvq
      have hji : j ≠ i := by
        rintro rfl
        rcases hp' with ⟨rfl,_⟩ | ⟨_,hvb⟩
        · exact hne' rfl
        · exact hne _ (hvj.symm.trans hvb)
      exact ⟨j,mem_erase.mpr ⟨hji,mem_toLeft.mpr hq'⟩,by simp [pair,hvj]⟩
    · simp [pair,start,finish] at hvq
    · have hvj : v = b j := by simpa [pair,start,finish] using hvq
      have hji : j ≠ i := by
        rintro rfl
        rcases hp' with ⟨_,hva⟩ | ⟨rfl,_⟩
        · exact hne _ (hva.symm.trans hvj)
        · exact hne' rfl
      exact ⟨j,mem_erase.mpr ⟨hji,mem_toLeft.mpr ((h₁ j).mpr hq')⟩,by simp [pair,hvj]⟩

lemma stretch_sparse (a b : I → U) (hne : ∀ i, a i ≠ b i)
    (h : Sparse d (pair a b)) : Sparse (d+1) (pair (start a) (finish b)) := by
  intro S hs hd
  by_contra! hem
  have hcy : Cyclic (pair (start a) (finish b)) S := hem
  obtain ⟨he,hq⟩ := project_cycle a b hne hcy
  have h1 : 1 < S.toLeft.card := by
    have hp : S.toLeft.Nonempty := card_pos.mp (by omega)
    obtain ⟨i,hi⟩ := hp
    obtain ⟨j,hj,_⟩ := hq i hi (a i) (by simp [pair])
    have hp' := card_pos.mpr (show (S.toLeft.erase i).Nonempty from ⟨j,hj⟩)
    rw [card_erase_of_mem hi] at hp'
    omega
  obtain ⟨i,hi,v,hv,hn⟩ := h _ h1 (by omega)
  obtain ⟨j,hj,hp⟩ := hq i hi v hv
  exact hn j hj hp

def stretch (R : Routes d I U) : Routes (d+1) (Tri I) (Ext I U) where
  a := start R.a
  b := finish R.b
  ne := by rintro (i|i|i) <;> simp [start,finish]
  sparse := stretch_sparse R.a R.b R.ne R.sparse

end
end Blocks

open OMA.S_arxiv_2502_06045
namespace BitMachine
open Blocks
open scoped Classical
noncomputable section

structure Index where
  ty : Word → Type
  n : Word → ℕ
  label : ∀ x, ty x ≃ Fin (n x)
  small : Number source n

namespace Index
variable (P Q : Index)
instance (x : Word) : Fintype (P.ty x) := Fintype.ofEquiv _ (P.label x).symm

def tag (x : Word) (i : P.ty x) := (P.label x i).val

lemma card (x : Word) : Fintype.card (P.ty x) = P.n x :=
  (Fintype.card_congr (P.label x)).trans (Fintype.card_fin _)

lemma tag_lt (x : Word) (i : P.ty x) : P.tag x i < P.n x := (P.label x i).isLt

lemma recover (x : Word) {i : ℕ} (hi : i < P.n x) : ∃ v, P.tag x v = i :=
  ⟨(P.label x).symm ⟨i,hi⟩,congrArg Fin.val ((P.label x).apply_symm_apply _)⟩

abbrev sum : Index where
  ty x := P.ty x ⊕ Q.ty x
  n x := P.n x + Q.n x
  label x := ((P.label x).sumCongr (Q.label x)).trans finSumFinEquiv
  small := P.small.add Q.small

lemma left_tag (x : Word) (v : P.ty x) :
    (P.sum Q).tag x (.inl v) = P.tag x v := rfl

lemma right_tag (x : Word) (v : Q.ty x) :
    (P.sum Q).tag x (.inr v) = P.n x + Q.tag x v := rfl

def base (n : Word → ℕ) (h : Number source n) : Index where
  ty x := Fin (n x)
  n := n
  label _ := Equiv.refl _
  small := h

end Index

def Calc (f : Word → ℕ → ℕ) : Prop :=
  ∀ (A : Type) (D : Context A) (x : A → Word), Refines D source x →
    ∀ i : A → ℕ, Number D i → Number D (fun y => f (x y) (i y))

structure Drawing (d : ℕ) where
  V : Index
  I : Index
  route : ∀ x, Routes d (I.ty x) (V.ty x)
  a : Word → ℕ → ℕ
  b : Word → ℕ → ℕ
  first : Calc a
  second : Calc b
  specA : ∀ x i, V.tag x ((route x).a i) = a x (I.tag x i)
  specB : ∀ x i, V.tag x ((route x).b i) = b x (I.tag x i)
  cost : Word → ℕ
  budget : Number source cost

namespace Drawing
variable {d : ℕ} (D : Drawing d)

def yes (x : Word) := Cover (D.route x).ends (D.cost x)

def subdivide : Drawing (d+1) where
  V := D.V.sum (D.I.sum D.I)
  I := D.I.sum (D.I.sum D.I)
  route x := stretch (D.route x)
  a x i := if i < D.I.n x then D.a x i else D.V.n x + (i - D.I.n x)
  b x i := if i < D.I.n x + D.I.n x then D.V.n x + i else D.b x (i - (D.I.n x + D.I.n x))
  first := by
    intro A E x hx i hi
    have hv := D.V.small.reindex hx
    have hn := D.I.small.reindex hx
    have ha := D.first _ _ _ hx _ hi
    exact ((hi.lt hn).number ha (hv.add (hi.sub hn))).congr (fun y => by
      by_cases he : i y < D.I.n (x y) <;> simp [he])
  second := by
    intro A E x hx i hi
    have hv := D.V.small.reindex hx
    have hn := D.I.small.reindex hx
    have hm := hn.add hn
    have hb := D.second _ _ _ hx _ (hi.sub hm)
    exact ((hi.lt hm).number (hv.add hi) hb).congr (fun y => by
      by_cases he : i y < D.I.n (x y) + D.I.n (x y) <;> simp [he])
  specA := by
    intro x i
    change (D.V.sum (D.I.sum D.I)).tag x (start (D.route x).a i) = _
    rcases i with i | i | i
    · change D.V.tag x ((D.route x).a i) = if D.I.tag x i < D.I.n x then
        D.a x (D.I.tag x i) else D.V.n x + (D.I.tag x i - D.I.n x)
      rw [if_pos (D.I.tag_lt x i),D.specA]
    · change D.V.n x + D.I.tag x i = if D.I.n x + D.I.tag x i < D.I.n x then
        D.a x (D.I.n x + D.I.tag x i) else D.V.n x + (D.I.n x + D.I.tag x i - D.I.n x)
      rw [if_neg (by omega)]
      omega
    · let z := D.I.n x + D.I.tag x i
      change D.V.n x + z = if D.I.n x + z < D.I.n x then
        D.a x (D.I.n x + z) else D.V.n x + (D.I.n x + z - D.I.n x)
      rw [if_neg (by omega)]
      omega
  specB := by
    intro x i
    change (D.V.sum (D.I.sum D.I)).tag x (finish (D.route x).b i) = _
    rcases i with i | i | i
    · have := D.I.tag_lt x i
      change D.V.n x + D.I.tag x i = if D.I.tag x i < D.I.n x + D.I.n x then
        D.V.n x + D.I.tag x i else D.b x (D.I.tag x i - (D.I.n x + D.I.n x))
      rw [if_pos (by omega)]
    · have := D.I.tag_lt x i
      let z := D.I.n x + D.I.tag x i
      change D.V.n x + z = if z < D.I.n x + D.I.n x then
        D.V.n x + z else D.b x (z - (D.I.n x + D.I.n x))
      rw [if_pos (by omega)]
    · let z := D.I.n x + (D.I.n x + D.I.tag x i)
      change D.V.tag x ((D.route x).b i) = if z < D.I.n x + D.I.n x then
        D.V.n x + z else D.b x (z - (D.I.n x + D.I.n x))
      rw [if_neg (by omega),D.specB,show z - (D.I.n x + D.I.n x) = D.I.tag x i by omega]
  cost x := D.cost x + D.I.n x
  budget := D.budget.add D.I.small

lemma subdivide_correct (x : Word) : D.yes x ↔ D.subdivide.yes x := by
  have h := expand_cover (D.route x).a (D.route x).b (D.cost x)
  rw [D.I.card] at h
  exact h

def lengthen (D : Drawing 0) : (d : ℕ) → Drawing d
  | 0 => D
  | n+1 => (D.lengthen n).subdivide

lemma lengthen_correct (D : Drawing 0) (x : Word) (d : ℕ) : D.yes x ↔ (D.lengthen d).yes x := by
  induction d with
  | zero => exact Iff.rfl
  | succ d ih => exact ih.trans ((D.lengthen d).subdivide_correct x)

end Drawing
end
end BitMachine

open OMA.S_arxiv_2502_06045
namespace BitMachine
open Blocks
open scoped Classical
noncomputable section

lemma Test.some_fixed {A B : Type} {E : Context A} (s : Finset B) (p : A → B → Prop)
    (hp : ∀ b ∈ s, Test E (fun x => p x b)) : Test E (fun x => ∃ b ∈ s, p x b) := by
  induction s using Finset.induction_on with
  | empty => exact (Test.fixed E False).congr (by simp)
  | insert b s _ ih =>
    have h := hp b (Finset.mem_insert_self _ _)
    have h' := ih (fun a ha => hp a (Finset.mem_insert_of_mem ha))
    exact (h.or h').congr (fun _ => by simp)

lemma Test.any_fixed {A B : Type} [Fintype B] {E : Context A} (p : A → B → Prop)
    (hp : ∀ b, Test E (fun x => p x b)) : Test E (fun x => ∃ b, p x b) :=
  (Test.some_fixed Finset.univ p (fun b _ => hp b)).congr (by simp)

namespace Realize
variable {k : ℕ} {F : Hypergraph k}
variable (T : Terminals F) (D : Drawing F.edges.toFinset.card)

abbrev RowId (F : Hypergraph k) := ↥(F.edges.toFinset)
def rowPerm (F : Hypergraph k) : RowId F ≃ Fin F.edges.toFinset.card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe F.edges.toFinset)

def size (x : Word) := (D.V.n x + D.I.n x) * F.order
def count (x : Word) := D.I.n x * F.edges.toFinset.card

def label (x : Word) : Space F (D.I.ty x) (D.V.ty x) ≃ Fin (size D x) :=
  (((D.V.sum D.I).label x).prodCongr (Equiv.refl (Fin F.order))).trans finProdFinEquiv

def key (x : Word) : D.I.ty x × RowId F ≃ Fin (count D x) :=
  ((D.I.label x).prodCongr (rowPerm F)).trans finProdFinEquiv

def serial (F : Hypergraph k) (i : ℕ) (f : RowId F) : ℕ :=
  (rowPerm F f).val + F.edges.toFinset.card * i

lemma key_val (x : Word) (i : D.I.ty x) (f : RowId F) :
    (key D x (i,f)).val = serial F (D.I.tag x i) f := rfl

def vertex (x : Word) (i : ℕ) (v : Fin F.order) : ℕ :=
  if v ∈ T.A then v.val + F.order * D.a x i else
  if v ∈ T.B then (T.perm v).val + F.order * D.b x i else
  v.val + F.order * (D.V.n x + i)

lemma vertex_val (x : Word) (i : D.I.ty x) (v : Fin F.order) :
    (localMap T (D.route x) (label D x) i v).val = vertex T D x (D.I.tag x i) v := by
  rw [localMap_apply,vertex]
  by_cases ha : v ∈ T.A
  · rw [if_pos ha,if_pos ha,← D.specA]
    rfl
  rw [if_neg ha,if_neg ha]
  by_cases hb : v ∈ T.B
  · rw [if_pos hb,if_pos hb,← D.specB]
    rfl
  rw [if_neg hb,if_neg hb]
  rfl

def blockEdge (x : Word) (p : D.I.ty x × RowId F) :=
  p.2.val.map (localMap T (D.route x) (label D x) p.1)

def row (x : Word) (z : ℕ) : Edge (size D x) :=
  if hz : z < count D x then blockEdge T D x ((key D x).symm ⟨z,hz⟩) else ∅

lemma row_key (x : Word) (p : D.I.ty x × RowId F) :
    row T D x (key D x p).val = blockEdge T D x p := by
  rw [row,dif_pos (key D x p).isLt,Fin.eta,Equiv.symm_apply_apply]

def bit (x : Word) (z j : ℕ) : Prop :=
  ∃ i < D.I.n x, ∃ f : RowId F, serial F i f = z ∧
    ∃ v ∈ f.val, vertex T D x i v = j

lemma spec (x : Word) (z : ℕ) (v : Fin (size D x)) :
    bit T D x z v.val ↔ v ∈ row T D x z := by
  constructor
  · rintro ⟨i,hi,f,he,w,hw,hv⟩
    obtain ⟨g,rfl⟩ := D.I.recover x hi
    rw [← key_val] at he
    subst z
    rw [row_key]
    exact Finset.mem_map.mpr ⟨w,hw,Fin.ext ((vertex_val T D x g w).trans hv)⟩
  · intro hm
    by_cases hz : z < count D x
    · obtain ⟨⟨i,f⟩,he⟩ := (key D x).surjective ⟨z,hz⟩
      have hval : (key D x (i,f)).val = z := congrArg Fin.val he
      rw [← hval,row_key] at hm
      obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hm
      exact ⟨_,D.I.tag_lt x i,f,hval,w,hw,(vertex_val T D x i w).symm⟩
    · simp [row,hz] at hm

def table : Rows k where
  order := size D
  count := count D
  threshold := D.cost
  live _ _ := True
  row := row T D
  bit := bit T D
  spec := spec T D
  uniform := by
    intro x i hi _
    rw [row,dif_pos hi,blockEdge,Finset.card_map]
    exact F.uniform _ (List.mem_toFinset.mp ((key D x).symm ⟨i,hi⟩).2.property)

lemma vertex_ok {A : Type} {E : Context A} {x : A → Word} (hx : Refines E source x)
    {i : A → ℕ} (hi : Number E i) (v : Fin F.order) :
    Number E (fun y => vertex T D (x y) (i y) v) := by
  by_cases ha : v ∈ T.A
  · simpa only [vertex,if_pos ha] using
      (Number.fixed E v.val).add ((Number.fixed E F.order).mul (D.first _ _ _ hx _ hi))
  by_cases hb : v ∈ T.B
  · simpa only [vertex,if_neg ha,if_pos hb] using
      (Number.fixed E (T.perm v).val).add ((Number.fixed E F.order).mul (D.second _ _ _ hx _ hi))
  simpa only [vertex,if_neg ha,if_neg hb] using
    (Number.fixed E v.val).add ((Number.fixed E F.order).mul ((D.V.small.reindex hx).add hi))

lemma effective : (table T D).Effective where
  order := (D.V.small.add D.I.small).mul (Number.fixed _ F.order)
  count := D.I.small.mul (Number.fixed _ F.edges.toFinset.card)
  threshold := D.budget
  live := fun _ _ _ _ _ _ => Test.fixed _ True
  bit := by
    intro A E x hx z j hz hj
    apply (D.I.small.reindex hx).exists_lt
      (fun y i => ∃ f : RowId F, serial F i f = z y ∧ ∃ v ∈ f.val, vertex T D (x y) i v = j y)
    intro B G π hg i hi
    apply Test.any_fixed (fun y f => serial F (i y) f = z (π y) ∧
      ∃ v ∈ f.val, vertex T D (x (π y)) (i y) v = j (π y))
    intro f
    have hn := (Number.fixed G (rowPerm F f).val).add
      ((Number.fixed G F.edges.toFinset.card).mul hi)
    apply (hn.eq (hz.reindex hg)).and
    apply Test.some_fixed f.val (fun y v => vertex T D (x (π y)) (i y) v = j (π y))
    exact fun v _ => (vertex_ok T D (hx.trans hg) hi v).eq (hj.reindex hg)

lemma exact_edges (x : Word) (hk : 0 < k) :
    ((table T D).graph x).edges.toFinset =
      host (makeLayout T (D.route x) (label D x) hk) := by
  let L := makeLayout T (D.route x) (label D x) hk
  apply Finset.ext
  intro e
  change e ∈ ((table T D).graph x).edges.toFinset ↔ e ∈ host L
  refine ((table T D).mem_graph x e).trans (Iff.trans ?_ (mem_host L (e := e)).symm)
  constructor
  · rintro ⟨z,hz,_,he⟩
    change row T D x z = e at he
    obtain ⟨⟨i,f⟩,hi⟩ := (key D x).surjective ⟨z,hz⟩
    have heq : (key D x (i,f)).val = z := congrArg Fin.val hi
    rw [← heq,row_key] at he
    exact ⟨i,mem_picture.mpr ⟨_,List.mem_toFinset.mp f.property,he⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨f,hf,he⟩ := mem_picture.mp hi
    let p : D.I.ty x × RowId F := (i,⟨f,List.mem_toFinset.mpr hf⟩)
    exact ⟨_,(key D x p).isLt,True.intro,(row_key T D x p).trans he⟩

theorem correct (h : Rigid F) (hk : 0 < k) (x : Word) :
    D.yes x ↔ CanDelete F ((table T D).instanceOf x) := by
  have hb := disjoint_reduction T (D.route x) (label D x) h hk (D.cost x)
  let L := makeLayout T (D.route x) (label D x) hk
  change D.yes x ↔ ∃ Z : Finset (Edge (size D x)),
    Z ⊆ (host L).toList.toFinset ∧ Z.card ≤ D.cost x ∧
    ¬ HasCopy F ((host L).toList.toFinset \ Z) at hb
  rw [Finset.toList_toFinset] at hb
  have heq : ((table T D).graph x).edges.toFinset = host L := exact_edges T D x hk
  change D.yes x ↔ ∃ Z : Finset (Edge (size D x)),
    Z ⊆ ((table T D).graph x).edges.toFinset ∧ Z.card ≤ D.cost x ∧
    ¬ HasCopy F (((table T D).graph x).edges.toFinset \ Z)
  erw [heq]
  exact hb

end Realize

def GraphComplete : Prop :=
  ∀ L : Word → Prop, InNP L → ∃ D : Drawing 0, ∀ x, L x ↔ D.yes x

end
end BitMachine

namespace BitMachine
open scoped Classical
noncomputable section

lemma only_one (m n : ℕ) :
    (List.range n).flatMap (fun i => if i = m then ones i else []) =
      if m < n then ones m else [] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,ih]
    rcases lt_trichotomy n m with h | rfl | h
    · simp [h.ne,Nat.not_lt.mpr h.le,Nat.not_lt.mpr h]
    · simp
    · simp [h,h.trans (Nat.lt_succ_self _),h.ne.symm]

variable {A : Type} {E : Context A} {m n : A → ℕ}

lemma Number.search (hm : Number E m) (hn : ∀ x, n x ≤ m x)
    (ht : ∀ (B : Type) (D : Context B) (π : B → A), Refines D E π →
      ∀ i, Number D i → Test D (fun y => i y = n (π y))) : Number E n := by
  have hr := (hm.add (Number.fixed E 1)).enumerate
    (fun x i => if i = n x then ones i else [])
    (fun B D π h i hi => ((ht B D π h i hi).ite hi (Build.fixed _ [])).congr
      (fun y => by by_cases he : i y = n (π y) <;> simp [he]))
  apply hr.congr
  intro x
  simpa only [if_pos (Nat.lt_succ_of_le (hn x))] using only_one (n x) (m x+1)

lemma Number.div (hm : Number E m) (hn : Number E n) :
    Number E (fun x => m x / n x) := by
  apply hm.search (fun x => Nat.div_le_self _ _)
  intro B D π hd i hi
  have h₀ := Number.fixed D 0
  have h₁ := Number.fixed D 1
  have hx := hm.reindex hd
  have hy := hn.reindex hd
  have hz := hy.eq h₀
  apply ((hz.and (hi.eq h₀)).or
    (hz.neg.and (((hi.mul hy).le hx).and (hx.lt ((hi.add h₁).mul hy))))).congr
  intro y
  by_cases he : n (π y) = 0
  · simp [he]
  have hp : 0 < n (π y) := Nat.pos_of_ne_zero he
  simp only [he,not_false_eq_true, false_and, false_or,true_and,
    ← Nat.le_div_iff_mul_le hp, ← Nat.div_lt_iff_lt_mul hp]
  omega

lemma Number.mod (hm : Number E m) (hn : Number E n) :
    Number E (fun x => m x % n x) := by
  apply (hm.sub (hn.mul (hm.div hn))).congr
  intro x
  have h := Nat.mod_add_div (m x) (n x)
  omega

lemma Number.poly (hm : Number E m) (p : Polynomial ℕ) :
    Number E (fun x => p.eval (m x)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact (hp.add hq).congr (fun x => by rw [Polynomial.eval_add])
  | monomial i a =>
    have hi (j : ℕ) : Number E (fun x => (m x)^j) := by
      induction j with
      | zero => exact (Number.fixed _ 1).congr (fun _ => by simp)
      | succ j ih => exact (ih.mul hm).congr (fun _ => by rw [pow_succ])
    exact ((Number.fixed _ a).mul (hi i)).congr (fun _ => by rw [Polynomial.eval_monomial])
end
end BitMachine

open OMA.S_arxiv_2502_06045
namespace BitMachine
open Blocks Finset
open scoped Classical
noncomputable section

namespace Choices
variable {U C : Type}

def Solves (ok : U → C → U → C → Prop) : Prop :=
  ∃ f : U → C, ∀ u v, u ≠ v → ok u (f u) v (f v)

def bad (ok : U → C → U → C → Prop) (a b : U × C) : Prop :=
  a ≠ b ∧ (a.1 = b.1 ∨ ¬ ok a.1 a.2 b.1 b.2)

def left (ok : U → C → U → C → Prop) (d : U × C) (p : (U × C) × (U × C)) :=
  if bad ok p.1 p.2 then p.1 else d

def right (ok : U → C → U → C → Prop) (d : U × C) (p : (U × C) × (U × C)) :=
  if bad ok p.1 p.2 then p.2 else d

lemma separated (ok : U → C → U → C → Prop) {d e : U × C} (hne : d ≠ e)
    (p : (U × C) × (U × C)) : left ok d p ≠ right ok e p := by
  unfold left right
  split_ifs with h
  · exact h.1
  · exact hne

lemma tag_if {A : Type} (f : A → ℕ) (x y : A) (a b : ℕ)
    (p q : Prop) [Decidable p] [Decidable q]
    (h : q ↔ p) (hx : f x = a) (hy : f y = b) :
    f (if p then x else y) = if q then a else b := by
  by_cases hp : p
  · rw [if_pos hp,if_pos (h.mpr hp),hx]
  · rw [if_neg hp,if_neg (h.not.mpr hp),hy]

lemma conflict_iff {ok : U → C → U → C → Prop} {d e : U × C} (hd : bad ok d e)
    (S : Finset (U × C)) :
    (∀ p, left ok d p ∈ S ∨ right ok e p ∈ S) ↔ ∀ a b, bad ok a b → a ∈ S ∨ b ∈ S := by
  constructor
  · intro h a b hb
    simpa only [left,right,if_pos hb] using h (a,b)
  · intro h p
    by_cases hb : bad ok p.1 p.2
    · simpa only [left,right,if_pos hb] using h _ _ hb
    · simpa only [left,right,if_neg hb] using h _ _ hd

lemma cover_equiv [Fintype U] [Fintype C] {ok : U → C → U → C → Prop}
    {d e : U × C} (hd : bad ok d e) :
    Solves ok ↔ Cover (pair (left ok d) (right ok e))
      (Fintype.card (U × C) - Fintype.card U) := by
  rw [covers_pair]
  constructor
  · rintro ⟨f,hf⟩
    let g := fun i => (i,f i)
    have hg : Function.Injective g := fun _ _ h => congrArg Prod.fst h
    let S := univ.image g
    refine ⟨Sᶜ,?_,(conflict_iff hd _).mpr ?_⟩
    · rw [card_compl,show S.card = Fintype.card U from
        (card_image_of_injective _ hg).trans card_univ]
    · intro a b h
      by_contra! hmem
      have ha : a ∈ S := by simpa using hmem.1
      have hb : b ∈ S := by simpa using hmem.2
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      have hij : i ≠ j := fun he => h.1 (congrArg g he)
      exact h.2.elim hij (fun hn => hn (hf i j hij))
  · rintro ⟨S,hs,hc⟩
    have avoid {a b : U × C} (ha : a ∈ Sᶜ) (hb : b ∈ Sᶜ) : ¬bad ok a b :=
      fun h => ((conflict_iff hd _).mp hc _ _ h).elim (mem_compl.mp ha) (mem_compl.mp hb)
    have hinj : Set.InjOn Prod.fst (↑(Sᶜ) : Set (U × C)) := by
      intro a ha b hb heq
      by_contra hne
      exact avoid ha hb ⟨hne,.inl heq⟩
    have hcard : Fintype.card U ≤ Fintype.card (U × C) :=
      Fintype.card_le_of_injective (fun i => (i,d.2)) (fun _ _ he => congrArg Prod.fst he)
    have all : Sᶜ.image Prod.fst = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_image_iff.mpr hinj,card_compl,card_univ]
      omega
    have hrep : ∀ i, ∃ c, (i,c) ∈ Sᶜ := by
      intro i
      have hi : i ∈ Sᶜ.image Prod.fst := by rw [all]; exact mem_univ _
      obtain ⟨⟨j,c⟩,hc,hj⟩ := mem_image.mp hi
      change j = i at hj
      exact ⟨c,hj ▸ hc⟩
    choose f hf using hrep
    refine ⟨f,fun i j hij => ?_⟩
    by_contra hn
    exact avoid (hf i) (hf j) ⟨fun h => hij (congrArg Prod.fst h),.inr hn⟩
end Choices

namespace Index
variable (P Q : Index)

abbrev prod : Index where
  ty x := P.ty x × Q.ty x
  n x := P.n x * Q.n x
  label x := ((P.label x).prodCongr (Q.label x)).trans finProdFinEquiv
  small := P.small.mul Q.small

lemma tag_prod (x) (i : P.ty x) (j : Q.ty x) :
    (P.prod Q).tag x (i,j) = Q.tag x j + Q.n x * P.tag x i := rfl

lemma tag_fst (x) (p : P.ty x × Q.ty x) :
    (P.prod Q).tag x p / Q.n x = P.tag x p.1 := by
  obtain ⟨i,j⟩ := p
  have h := Q.tag_lt x j
  rw [tag_prod,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h,Nat.zero_add]

lemma tag_snd (x) (p : P.ty x × Q.ty x) :
    (P.prod Q).tag x p % Q.n x = Q.tag x p.2 := by
  obtain ⟨i,j⟩ := p
  rw [tag_prod,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Q.tag_lt x j)]

def fixed (C : Type) [Fintype C] : Index where
  ty _ := C
  n _ := Fintype.card C
  label _ := Fintype.equivFin C
  small := Number.fixed _ _

lemma tag_inj (x : Word) : Function.Injective (P.tag x) :=
  fun _ _ h => (P.label x).injective (Fin.ext h)

end Index

structure Puzzle (C : Type) where
  V : Index
  nonempty : ∀ x, 0 < V.n x
  ok : Word → ℕ → C → ℕ → C → Prop
  test : ∀ (c d : C) (A : Type) (E : Context A) (x : A → Word), Refines E source x →
    ∀ i j, Number E i → Number E j → Test E (fun y => ok (x y) (i y) c (j y) d)

namespace Puzzle
variable {C : Type} [Fintype C] (P : Puzzle C)

def allow (x : Word) (i : P.V.ty x) (c : C) (j : P.V.ty x) (d : C) :=
  P.ok x (P.V.tag x i) c (P.V.tag x j) d

def feasible (x : Word) := Choices.Solves (P.allow x)

def palette := P.V.prod (Index.fixed C)
def pairs := P.palette.prod P.palette

def initial (x : Word) (c : C) : P.V.ty x × C := ((P.V.label x).symm ⟨0,P.nonempty x⟩,c)

lemma tag_initial (x : Word) (c : C) :
    P.palette.tag x (P.initial x c) = (Fintype.equivFin C c).val := by
  change (Fintype.equivFin C c).val + Fintype.card C *
    P.V.tag x ((P.V.label x).symm ⟨0,P.nonempty x⟩) = _
  have he : P.V.tag x ((P.V.label x).symm ⟨0,P.nonempty x⟩) = 0 :=
    congrArg Fin.val ((P.V.label x).apply_symm_apply ⟨0,P.nonempty x⟩)
  rw [he,Nat.mul_zero,Nat.add_zero]

def forbids (x : Word) (a b : ℕ) : Prop :=
  a ≠ b ∧ (a / Fintype.card C = b / Fintype.card C ∨
    ∃ c d : C, a % Fintype.card C = (Fintype.equivFin C c).val ∧
      b % Fintype.card C = (Fintype.equivFin C d).val ∧
      ¬ P.ok x (a / Fintype.card C) c (b / Fintype.card C) d)

lemma forbids_spec (x : Word) (a b : P.V.ty x × C) :
    P.forbids x (P.palette.tag x a) (P.palette.tag x b) ↔ Choices.bad (P.allow x) a b := by
  have fst (p : P.V.ty x × C) :
      P.palette.tag x p / Fintype.card C = P.V.tag x p.1 :=
    P.V.tag_fst (Index.fixed C) x p
  have snd (p : P.V.ty x × C) :
      P.palette.tag x p % Fintype.card C = (Fintype.equivFin C p.2).val :=
    P.V.tag_snd (Index.fixed C) x p
  have heq : P.palette.tag x a = P.palette.tag x b ↔ a = b := (P.palette.tag_inj x).eq_iff
  simp only [forbids,Choices.bad,allow,fst,snd,ne_eq,heq,
    (P.V.tag_inj x).eq_iff,Fin.val_inj,Equiv.apply_eq_iff_eq]
  simp

lemma test_forbids {A : Type} {E : Context A} {x : A → Word} (hx : Refines E source x)
    {a b : A → ℕ} (ha : Number E a) (hb : Number E b) :
    Test E (fun y => P.forbids (x y) (a y) (b y)) := by
  have h := Number.fixed E (Fintype.card C)
  apply (ha.eq hb).neg.and
  apply ((ha.div h).eq (hb.div h)).or
  refine Test.any_fixed (fun y c => ∃ d : C,
    a y % Fintype.card C = (Fintype.equivFin C c).val ∧
    b y % Fintype.card C = (Fintype.equivFin C d).val ∧
    ¬ P.ok (x y) (a y / Fintype.card C) c (b y / Fintype.card C) d) ?_
  intro c
  refine Test.any_fixed (fun y d =>
    a y % Fintype.card C = (Fintype.equivFin C c).val ∧
    b y % Fintype.card C = (Fintype.equivFin C d).val ∧
    ¬ P.ok (x y) (a y / Fintype.card C) c (b y / Fintype.card C) d) ?_
  intro d
  exact ((ha.mod h).eq (Number.fixed _ _)).and
    (((hb.mod h).eq (Number.fixed _ _)).and
      (P.test c d _ _ _ hx _ _ (ha.div h) (hb.div h)).neg)

def atPair (x : Word) (i : ℕ) : ℕ × ℕ :=
  (i / P.palette.n x, i % P.palette.n x)

lemma tag_pair (x : Word) (p : P.pairs.ty x) :
    P.atPair x (P.pairs.tag x p) = (P.palette.tag x p.1, P.palette.tag x p.2) :=
  Prod.ext (P.palette.tag_fst P.palette x p) (P.palette.tag_snd P.palette x p)

def out (c : C) (first : Bool) (x : Word) (i : ℕ) : ℕ :=
  let p := P.atPair x i
  if P.forbids x p.1 p.2 then (if first then p.1 else p.2) else (Fintype.equivFin C c).val

lemma out_calc (c : C) (first : Bool) : Calc (P.out c first) := by
  intro A E x hx i hi
  have h := P.palette.small.reindex hx
  have hbad := P.test_forbids hx (hi.div h) (hi.mod h)
  cases first
  · exact hbad.number (hi.mod h) (Number.fixed E _)
  · exact hbad.number (hi.div h) (Number.fixed E _)

def translate (c d : C) (hne : c ≠ d) : Drawing 0 where
  V := P.palette
  I := P.pairs
  route x :=
    { a := Choices.left (P.allow x) (P.initial x c)
      b := Choices.right (P.allow x) (P.initial x d)
      ne := Choices.separated (P.allow x)
        (d := P.initial x c) (e := P.initial x d) (fun e => hne (congrArg Prod.snd e))
      sparse := by intro S hs hd; omega }
  a := P.out c true
  b := P.out d false
  first := P.out_calc c true
  second := P.out_calc d false
  specA := by
    intro x p
    change P.palette.tag x (Choices.left (P.allow x) (P.initial x c) p) = _
    simp only [out,tag_pair]
    exact Choices.tag_if (P.palette.tag x) p.1 (P.initial x c) (P.palette.tag x p.1)
      _ _ _ (P.forbids_spec x p.1 p.2) rfl (P.tag_initial x c)
  specB := by
    intro x p
    change P.palette.tag x (Choices.right (P.allow x) (P.initial x d) p) = _
    simp only [out,tag_pair]
    exact Choices.tag_if (P.palette.tag x) p.2 (P.initial x d) (P.palette.tag x p.2)
      _ _ _ (P.forbids_spec x p.1 p.2) rfl (P.tag_initial x d)
  cost x := P.palette.n x - P.V.n x
  budget := P.palette.small.sub P.V.small

lemma translate_correct (c d : C) (hne : c ≠ d) (x : Word) :
    P.feasible x ↔ (P.translate c d hne).yes x := by
  have h : Choices.bad (P.allow x) (P.initial x c) (P.initial x d) :=
    ⟨fun e => hne (congrArg Prod.snd e),.inl rfl⟩
  have hh := Choices.cover_equiv h
  rw [Fintype.card_prod,P.V.card] at hh
  exact hh

end Puzzle

def PuzzleComplete : Prop :=
  ∀ L : Word → Prop, InNP L →
    ∃ (C : Type) (_ : Fintype C) (c d : C) (P : Puzzle C), c ≠ d ∧ ∀ x, L x ↔ P.feasible x

theorem graph_of_puzzle (hc : PuzzleComplete) : GraphComplete := by
  intro L hL
  obtain ⟨C,fc,c,d,P,hne,h⟩ := hc L hL
  exact ⟨P.translate c d hne, fun x => (h x).trans (P.translate_correct c d hne x)⟩

end
end BitMachine

open OMA.S_arxiv_2502_06045
namespace Cook

open Turing Function TM2
open scoped Classical
noncomputable section

section Locality
variable {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]
abbrev Stacks {K : Type} (Γ : K → Type) := ∀ k, List (Γ k)

def depth : Stmt Γ Λ σ → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q => depth q + 1
  | .load _ q => depth q
  | .branch _ p q => max (depth p) (depth q)
  | .goto _ | .halt => 0

def join (s t : Stacks Γ) : Stacks Γ := fun k => s k ++ t k
def attach (c : Cfg Γ Λ σ) (t : Stacks Γ) : Cfg Γ Λ σ := ⟨c.l,c.var,join c.stk t⟩

lemma join_update (s t : Stacks Γ) (k : K) (w : List (Γ k)) :
    join (update s k w) t = update (join s t) k (w ++ t k) := by
  funext i
  by_cases h : i = k
  · subst i; simp [join]
  · simp [join,update_of_ne h]

lemma head_tail {A : Type} {u v : List A} (h : v ≠ [] → 0 < u.length) :
    (u ++ v).head? = u.head? ∧ (u ++ v).tail = u.tail ++ v := by
  by_cases he : v = []
  · simp [he]
  have := h he
  cases u with
  | nil => simp at this
  | cons => exact ⟨rfl,rfl⟩

lemma step_attach (q : Stmt Γ Λ σ) (v : σ) (s t : Stacks Γ)
    (h : ∀ k, t k ≠ [] → depth q ≤ (s k).length) :
    stepAux q v (join s t) = attach (stepAux q v s) t := by
  induction q generalizing v s with
  | halt => rfl
  | goto f => rfl
  | load f q ih => exact ih _ _ h
  | branch f a b ih jh =>
    simp only [stepAux]
    cases f v
    · exact jh v s (fun k hk => (le_max_right _ _).trans (h k hk))
    · exact ih v s (fun k hk => (le_max_left _ _).trans (h k hk))
  | push k f q ih =>
    simp only [stepAux]
    have hj := join_update s t k (f v :: s k)
    change join (update s k (f v :: s k)) t = update (join s t) k (f v :: join s t k) at hj
    rw [← hj]
    apply ih
    intro i hi
    have hm : depth q + 1 ≤ (s i).length := h i hi
    by_cases he : i = k
    · subst i; rw [update_self,List.length_cons]; omega
    · rw [update_of_ne he]; omega
  | peek k f q ih =>
    have hp := head_tail (u := s k) (v := t k) (fun hk =>
      lt_of_lt_of_le (Nat.succ_pos (depth q)) (h k hk))
    have he : (join s t k).head? = (s k).head? := hp.1
    simp only [stepAux,he]
    exact ih _ _ (fun i hi => Nat.le_of_succ_le (h i hi))
  | pop k f q ih =>
    have hp := head_tail (u := s k) (v := t k) (fun hk =>
      lt_of_lt_of_le (Nat.succ_pos (depth q)) (h k hk))
    have he : (join s t k).head? = (s k).head? := hp.1
    have ht : (join s t k).tail = (s k).tail ++ t k := hp.2
    simp only [stepAux,he,ht,← join_update]
    apply ih
    intro i hi
    have hm : depth q + 1 ≤ (s i).length := h i hi
    by_cases h' : i = k
    · subst i; rw [update_self,List.length_tail]; omega
    · rw [update_of_ne h']; omega

lemma step_growth (q : Stmt Γ Λ σ) (v : σ) (s : Stacks Γ) (i : K) :
    ((stepAux q v s).stk i).length ≤ (s i).length + depth q := by
  induction q generalizing v s with
  | halt => exact le_rfl
  | goto => exact le_rfl
  | load f q ih => exact ih _ _
  | branch f a b ih jh =>
    simp only [stepAux,depth]
    cases f v
    · exact (jh _ _).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih _ _).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | push k f q ih =>
    simp only [stepAux,depth]
    apply (ih _ _).trans
    by_cases he : i = k
    · subst i; rw [update_self,List.length_cons]; omega
    · rw [update_of_ne he]; omega
  | peek k f q ih =>
    simp only [stepAux,depth]
    exact (ih _ _).trans (by omega)
  | pop k f q ih =>
    simp only [stepAux,depth]
    apply (ih _ _).trans
    by_cases he : i = k
    · subst i; rw [update_self,List.length_tail]; omega
    · rw [update_of_ne he]; omega

end Locality

variable (M : FinTM2)

abbrev Conf := TM2.Cfg M.Γ M.Λ M.σ
abbrev Stk := Stacks M.Γ

instance stackIndices : Fintype M.K := M.kFin
instance states : Fintype M.σ := M.σFin
instance labels : Fintype M.Λ := M.ΛFin

def radius := Finset.univ.sup (fun q => depth (M.m q))

lemma depth_le (q : M.Λ) : depth (M.m q) ≤ radius M :=
  Finset.le_sup (f := fun r => depth (M.m r)) (Finset.mem_univ q)

def tick (c : Conf M) : Conf M :=
  match c.l with
  | none => c
  | some q => stepAux (M.m q) c.var c.stk

def clip (c : Conf M) : Conf M :=
  ⟨c.l,c.var,fun i => (c.stk i).take (radius M)⟩

lemma localized (c : Conf M) :
    tick M c = attach (tick M (clip M c)) (fun i => (c.stk i).drop (radius M)) := by
  let s : Stk M := fun i => (c.stk i).take (radius M)
  let t : Stk M := fun i => (c.stk i).drop (radius M)
  have he : join s t = c.stk := by funext i; simp [join,s,t]
  cases hc : c.l with
  | none =>
    simp only [tick,clip,hc,attach]
    rw [show join (fun i => (c.stk i).take (radius M))
      (fun i => (c.stk i).drop (radius M)) = c.stk from he]
    cases c; simp_all
  | some q =>
    have hh : ∀ k, t k ≠ [] → depth (M.m q) ≤ (s k).length := by
      intro k hk
      have h : radius M < (c.stk k).length := by
        by_contra! hn
        exact hk (List.drop_eq_nil_of_le hn)
      simpa [s,min_eq_left h.le] using depth_le M q
    have hm := step_attach (M.m q) c.var s t hh
    rw [he] at hm
    simpa only [tick,clip,hc] using hm

lemma growth (c : Conf M) (k : M.K) :
    ((tick M c).stk k).length ≤ (c.stk k).length + radius M := by
  unfold tick
  cases c.l with
  | none => exact Nat.le_add_right _ _
  | some q => exact (step_growth (M.m q) _ _ k).trans (Nat.add_le_add_left (depth_le M q) _)

lemma growth_steps (c : Conf M) (k : M.K) (t : ℕ) :
    (((tick M)^[t] c).stk k).length ≤ (c.stk k).length + radius M * t := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',Nat.mul_succ]
    exact (growth M _ k).trans (by omega)

def one (M : FinTM2) (s : Option M.Cfg) : Option M.Cfg := s.bind M.step

lemma tick_of_run (a b : Conf M) (n : ℕ)
    (h : (one M)^[n] (some a) = some b) : (tick M)^[n] a = b := by
  induction n generalizing a with
  | zero =>
    exact Option.some.inj h
  | succ n ih =>
    rw [iterate_succ_apply] at h ⊢
    obtain ⟨l,v,s⟩ := a
    cases l with
    | none =>
      have hz : (one M)^[n] none = none :=
        Function.iterate_fixed (f := one M) rfl n
      change (one M)^[n] none = some b at h
      rw [hz] at h
      contradiction
    | some l => exact ih _ h

lemma run_padded (x : List (M.Γ M.k₀)) (y : List (M.Γ M.k₁)) {b n : ℕ}
    (h : TM2OutputsInTime M x (some y) b) (hle : b ≤ n) :
    (tick M)^[n] (initList M x) = haltList M y := by
  have hh := tick_of_run M (initList M x) (haltList M y) h.steps h.evals_in_steps
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (h.steps_le_m.trans hle)
  erw [hd,Nat.add_comm,iterate_add_apply,hh]
  exact Function.iterate_fixed (f := tick M) rfl d
end
end Cook

namespace Cook
open Turing Function TM2
open scoped Classical
noncomputable section

variable (M : FinTM2)

abbrev Column := ∀ k, Option (M.Γ k)
abbrev Control := Option M.Λ × M.σ
def control (c : Conf M) : Control M := (c.l,c.var)
def column (c : Conf M) (p : ℕ) : Column M := fun k => (c.stk k)[p]?

def Fits (W : ℕ) (c : Conf M) := ∀ k, (c.stk k).length ≤ W
abbrev Frame := {c : Conf M // Fits M (radius M) c}
abbrev Cell := Frame M × Column M
abbrev Row := ℕ → Cell M

lemma cfg_ext {W : ℕ} {c d : Conf M} (hc : Fits M W c) (hd : Fits M W d)
    (he : control M c = control M d) (h : ∀ p < W, column M c p = column M d p) :
    c = d := by
  have hs : c.stk = d.stk := by
    funext k
    apply List.ext_getElem?'
    intro n hn
    exact congrFun (h n (hn.trans_le (max_le (hc k) (hd k)))) k
  obtain ⟨l,v,s⟩ := c
  obtain ⟨l',v',s'⟩ := d
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact congrArg (Cfg.mk _ _) hs

lemma frame_finite (hf : ∀ k, Finite (M.Γ k)) : Finite (Frame M) := by
  letI : ∀ k, Fintype (M.Γ k) := fun k => @Fintype.ofFinite _ (hf k)
  let pack : Frame M → Control M × (Fin (radius M) → Column M) :=
    fun z => (control M z.val, fun p => column M z.val p.val)
  apply Finite.of_injective pack
  intro a b h
  apply Subtype.ext
  exact cfg_ext M a.property b.property (Prod.mk.inj h).1
    (fun p hp => congrFun (Prod.mk.inj h).2 ⟨p,hp⟩)

lemma cell_finite (hf : ∀ k, Finite (M.Γ k)) : Finite (Cell M) := by
  letI : ∀ k, Fintype (M.Γ k) := fun k => @Fintype.ofFinite _ (hf k)
  letI : Finite (Frame M) := frame_finite M hf
  exact inferInstanceAs (Finite (Frame M × Column M))

def snap (c : Conf M) : Frame M :=
  ⟨clip M c,fun k => by simp [clip]⟩
def record (c : Conf M) : Row M := fun p => (snap M c,column M c p)

lemma snap_col (c : Conf M) (p : ℕ) (hp : p < radius M) :
    column M (snap M c).val p = column M c p := by
  funext k
  exact List.getElem?_take_of_lt hp

def Matches (W : ℕ) (r : Row M) (c : Conf M) : Prop :=
  ∀ p < W, control M (r p).1.val = control M c ∧ (r p).2 = column M c p

def Shows (p : ℕ) (a : Cell M) : Prop :=
  ∀ j : Fin (radius M), p = j.val → a.2 = column M a.1.val j.val

def Coherent (W : ℕ) (r : Row M) : Prop :=
  (∀ p < W, Shows M p (r p)) ∧ ∀ p < W, ∀ q < W, (r p).1 = (r q).1

lemma record_correct (W : ℕ) (c : Conf M) :
    Matches M W (record M c) c ∧ Coherent M W (record M c) := by
  refine ⟨fun _ _ => ⟨rfl,rfl⟩,?_,fun _ _ _ _ => rfl⟩
  intro p _ j he
  subst p
  exact (snap_col M c j.val j.isLt).symm

lemma frame_exact {W : ℕ} (hw : radius M ≤ W) {r : Row M} {c : Conf M}
    (hc : Coherent M W r) (hr : Matches M W r c) {p : ℕ} (hp : p < W) :
    (r p).1 = snap M c := by
  apply Subtype.ext
  refine cfg_ext M (r p).1.property (snap M c).property (hr p hp).1 ?_
  intro q hq
  have hqw := hq.trans_le hw
  rw [hc.2 p hp q hqw, ← hc.1 q hqw ⟨q,hq⟩ rfl, (hr q hqw).2,snap_col M c q hq]

def result (a : Cell M) := tick M a.1.val
def top (a : Cell M) (k : M.K) := (result M a).stk k
def shift (a : Cell M) (k : M.K) (q : ℕ) := radius M + (q - (top M a k).length)

def Follows (W p q : ℕ) (a b : Cell M) : Prop :=
  control M b.1.val = control M (result M a) ∧
    ∀ k,
      (∀ j : Fin (top M a k).length, q = j.val → b.2 k = (top M a k)[j.val]?) ∧
      ((top M a k).length ≤ q →
        (p = shift M a k q → b.2 k = a.2 k) ∧
        (W ≤ shift M a k q → b.2 k = none))

lemma local_control (c : Conf M) :
    control M (tick M c) = control M (tick M (snap M c).val) := by
  have h := congrArg (control M) (localized M c)
  exact h

lemma local_data (c : Conf M) (k : M.K) :
    (tick M c).stk k = (tick M (snap M c).val).stk k ++ (c.stk k).drop (radius M) :=
  congrArg (fun z => z.stk k) (localized M c)

lemma follows_true {W : ℕ} {c : Conf M} (hfit : Fits M W c) (p q : ℕ) :
    Follows M W p q (record M c p) (record M (tick M c) q) := by
  refine ⟨local_control M c,fun k => ?_⟩
  let l := (tick M (snap M c).val).stk k
  change (∀ j : Fin l.length, q = j.val → ((tick M c).stk k)[q]? = l[j.val]?) ∧
    (l.length ≤ q → (p = radius M + (q-l.length) →
      ((tick M c).stk k)[q]? = (c.stk k)[p]?) ∧
      (W ≤ radius M + (q-l.length) → ((tick M c).stk k)[q]? = none))
  rw [local_data]
  constructor
  · intro j he
    subst q
    exact List.getElem?_append_left j.isLt
  · intro he
    rw [List.getElem?_append_right he,List.getElem?_drop]
    exact ⟨fun h => by rw [h],fun h => List.getElem?_eq_none (le_trans (hfit k) h)⟩

lemma follows_sound {W : ℕ} (hw : radius M ≤ W) (hw' : 0 < W)
    {r s : Row M} {c : Conf M} (hfit : Fits M W c) (hc : Coherent M W r)
    (hr : Matches M W r c) (h : ∀ p < W, ∀ q < W, Follows M W p q (r p) (s q)) :
    Matches M W s (tick M c) := by
  have he (p) (hp : p < W) : r p = record M c p :=
    Prod.ext (frame_exact M hw hc hr hp) (hr p hp).2
  have hh (p) (hp : p < W) (q) (hq : q < W) :
      Follows M W p q (record M c p) (s q) := he p hp ▸ h p hp q hq
  intro q hq
  refine ⟨(hh 0 hw' q hq).1.trans (local_control M c).symm,?_⟩
  funext k
  let l := (tick M (snap M c).val).stk k
  change (s q).2 k = ((tick M c).stk k)[q]?
  rw [local_data]
  by_cases hl : q < l.length
  · rw [List.getElem?_append_left hl]
    exact ((hh 0 hw' q hq).2 k).1 ⟨q,hl⟩ rfl
  have hle := Nat.le_of_not_lt hl
  rw [List.getElem?_append_right hle,List.getElem?_drop]
  by_cases hm : radius M + (q - l.length) < W
  · exact (((hh _ hm q hq).2 k).2 hle).1 rfl
  have hn := Nat.le_of_not_lt hm
  exact ((((hh 0 hw' q hq).2 k).2 hle).2 hn).trans
    (List.getElem?_eq_none ((hfit k).trans hn)).symm

end
end Cook

open OMA.S_arxiv_2502_06045 Turing
namespace Cook

open Function
open scoped Classical
noncomputable section

abbrev Bits := List Bool

def header (x : Bits) := unary x.length ++ x

def ValidAt (x : Bits) (b i : ℕ) (v : Option Bool) : Prop :=
  (i < (header x).length → v = (header x)[i]?) ∧
  ((header x).length + b ≤ i → v = none)

def Gap (p q : ℕ) (a b : Option Bool) : Prop :=
  p ≤ q → a = none → b = none

lemma word_gap (w : Bits) (p q : ℕ) : Gap p q w[p]? w[q]? :=
  fun hpq he => List.getElem?_eq_none ((List.getElem?_eq_none_iff.mp he).trans hpq)

lemma word_valid (x w : Bits) (b : ℕ) (hw : w.length ≤ b) (i : ℕ) :
    ValidAt x b i (encodePair (x,w))[i]? := by
  change ValidAt x b i (header x ++ w)[i]?
  exact ⟨fun h => List.getElem?_append_left h,
    fun h => List.getElem?_eq_none (by rw [List.length_append];omega)⟩

lemma make_word (u : ℕ → Option Bool) (n : ℕ)
    (h : ∀ i < n, ∀ j < n, Gap i j (u i) (u j)) :
    ∃ w : Bits, w.length ≤ n ∧ ∀ i < n, u i = w[i]? := by
  induction n generalizing u with
  | zero => exact ⟨[],le_rfl,fun i hi => by omega⟩
  | succ n ih =>
    cases he : u 0 with
    | none =>
      refine ⟨[],Nat.zero_le _,fun i hi => ?_⟩
      simpa using h 0 (by omega) i hi (Nat.zero_le _) he
    | some b =>
      obtain ⟨w,hw,hm⟩ := ih (fun i => u (i+1))
        (fun i hi j hj hij => h _ (by omega) _ (by omega) (Nat.succ_le_succ hij))
      refine ⟨b::w,Nat.succ_le_succ hw,?_⟩
      rintro (_|i) hi
      · exact he
      · exact hm i (by omega)

lemma witness (x : Bits) {b W : ℕ} (hb : (header x).length + b ≤ W)
    (u : ℕ → Option Bool) (hv : ∀ i < W, ValidAt x b i (u i))
    (hg : ∀ i < W, ∀ j < W, Gap i j (u i) (u j)) :
    ∃ w : Bits, w.length ≤ b ∧ ∀ i < W, u i = (encodePair (x,w))[i]? := by
  let n := (header x).length
  change n + b ≤ W at hb
  have htrail : ∀ i < b, ∀ j < b, Gap i j (u (n+i)) (u (n+j)) := by
    intro i hi j hj hij
    exact hg _ (by omega) _ (by omega) (Nat.add_le_add_left hij n)
  obtain ⟨w,hw,hm⟩ := make_word (fun i => u (n+i)) b htrail
  refine ⟨w,hw,fun i hi => ?_⟩
  change u i = (header x ++ w)[i]?
  by_cases hn : i < n
  · rw [List.getElem?_append_left hn]
    exact (hv i hi).1 hn
  have hn' : (header x).length ≤ i := Nat.le_of_not_lt hn
  rw [List.getElem?_append_right hn']
  change u i = w[i-n]?
  by_cases hj : i-n < b
  · simpa only [Nat.add_sub_of_le (show n ≤ i by omega)] using hm (i-n) hj
  rw [List.getElem?_eq_none (show w.length ≤ i-n by omega)]
  exact (hv _ hi).2 (show n+b ≤ i by omega)

variable (M : FinTM2)

def initial (a : M.Γ M.k₀ ≃ Bool) (w : Bits) : Conf M :=
  initList M (w.map a.symm)

def inputCol (a : M.Γ M.k₀ ≃ Bool) (o : Option Bool) : Column M :=
  column M (initial M a o.toList) 0

lemma initial_col (a : M.Γ M.k₀ ≃ Bool) (w : Bits) (p : ℕ) :
    column M (initial M a w) p = inputCol M a w[p]? := by
  funext k
  by_cases he : k = M.k₀
  · subst k
    have hs (z : Bits) : (initial M a z).stk M.k₀ = z.map a.symm := by
      unfold initial initList
      dsimp only
      rw [dif_pos rfl]
      rfl
    change ((initial M a w).stk M.k₀)[p]? = ((initial M a w[p]?.toList).stk M.k₀)[0]?
    rw [hs,hs,List.getElem?_map,List.getElem?_map]
    cases w[p]? <;> rfl
  · have hs (z : Bits) : (initial M a z).stk k = [] := by
      unfold initial initList
      dsimp only
      rw [dif_neg he]
    change ((initial M a w).stk k)[p]? = ((initial M a w[p]?.toList).stk k)[0]?
    simp [hs]

lemma initial_fits (a : M.Γ M.k₀ ≃ Bool) (w : Bits) : Fits M w.length (initial M a w) := by
  intro k
  by_cases he : k = M.k₀
  · subst k
    have hs : (initial M a w).stk M.k₀ = w.map a.symm := by
      unfold initial initList
      dsimp only
      rw [dif_pos rfl]
      rfl
    rw [hs,List.length_map]
  · have hs : (initial M a w).stk k = [] := by
      unfold initial initList
      dsimp only
      rw [dif_neg he]
    rw [hs]
    exact Nat.zero_le _

def ending (a : M.Γ M.k₁ ≃ Bool) (b : Bool) : Conf M := haltList M [a.symm b]

lemma ending_fits (a : M.Γ M.k₁ ≃ Bool) (b : Bool) : Fits M 1 (ending M a b) := by
  intro k
  unfold ending haltList
  dsimp only
  by_cases he : k = M.k₁
  · subst k
    rw [dif_pos rfl]
    exact le_rfl
  · rw [dif_neg he]; exact Nat.zero_le _

lemma ending_col (a : M.Γ M.k₁ ≃ Bool) (b : Bool) (p : ℕ) :
    column M (ending M a b) p = if p = 0 then column M (ending M a b) 0 else (fun _ => none) := by
  split_ifs with hp
  · rw [hp]
  · funext k
    exact List.getElem?_eq_none ((ending_fits M a b k).trans (Nat.pos_of_ne_zero hp))

lemma ending_inj (a : M.Γ M.k₁ ≃ Bool) : Function.Injective (ending M a) := by
  have hs (b : Bool) : (ending M a b).stk M.k₁ = [a.symm b] := by
    unfold ending haltList
    dsimp only
    rw [dif_pos rfl]
    rfl
  intro b c h
  have he := congrArg (fun z : Conf M => z.stk M.k₁) h
  simpa [hs] using he

end
end Cook

open OMA.S_arxiv_2502_06045 Turing
namespace Cook
open Function Polynomial
open scoped Classical
noncomputable section

structure Spec where
  M : FinTM2
  input : M.Γ M.k₀ ≃ Bool
  output : M.Γ M.k₁ ≃ Bool
  limit : Polynomial ℕ
  time : Polynomial ℕ

namespace Spec
variable (P : Spec)

def budget (x : Bits) := P.limit.eval x.length
def maxInput (x : Bits) := (header x).length + P.budget x
def ticks (x : Bits) := P.time.eval (P.maxInput x)
def width (x : Bits) := P.maxInput x + radius P.M * P.ticks x + radius P.M + 2

lemma two (x : Bits) : 2 ≤ P.width x := by unfold width; omega
lemma room (x : Bits) : radius P.M ≤ P.width x := by unfold width; omega
lemma space (x : Bits) : (header x).length + P.budget x ≤ P.width x := by
  unfold width maxInput; omega

def run (x w : Bits) (t : ℕ) :=
  (tick P.M)^[t] (initial P.M P.input (encodePair (x,w)))

def accepts (x : Bits) : Prop :=
  ∃ w : Bits, w.length ≤ P.budget x ∧ P.run x w (P.ticks x) = ending P.M P.output true

lemma run_fits (x w : Bits) (hw : w.length ≤ P.budget x)
    {t} (ht : t ≤ P.ticks x) : Fits P.M (P.width x) (P.run x w t) := by
  intro k
  have h₀ := initial_fits P.M P.input (encodePair (x,w)) k
  have h₁ : (encodePair (x,w)).length ≤ P.maxInput x := by
    change (header x ++ w).length ≤ (header x).length + P.budget x
    rw [List.length_append]
    exact Nat.add_le_add_left hw _
  refine (growth_steps P.M _ k t).trans ?_
  have h₂ := Nat.mul_le_mul_left (radius P.M) ht
  unfold width
  omega

abbrev Tile := Cell P.M × Option Bool
abbrev Grid := ℕ → ℕ → P.Tile

def Check (x : Bits) (t p : ℕ) (a : P.Tile) : Prop :=
  Shows P.M p a.1 ∧
  (t = 0 → ValidAt x (P.budget x) p a.2 ∧
    control P.M a.1.1.val = (some P.M.main,P.M.initialState) ∧
    a.1.2 = inputCol P.M P.input a.2) ∧
  (t = P.ticks x →
    control P.M a.1.1.val = control P.M (ending P.M P.output true) ∧
    a.1.2 = column P.M (ending P.M P.output true) p)

def Link (x : Bits) (t p : ℕ) (a : P.Tile) (u q : ℕ) (b : P.Tile) : Prop :=
  P.Check x t p a ∧
  (t = u → a.1.1 = b.1.1 ∧ (t = 0 → Gap p q a.2 b.2)) ∧
  (t+1 = u → Follows P.M (P.width x) p q a.1 b.1)

lemma self_link {x : Bits} {t p : ℕ} {a : P.Tile} (h : P.Check x t p a) :
    P.Link x t p a t p a :=
  ⟨h,fun _ => ⟨rfl,fun _ _ => id⟩,fun h => (Nat.succ_ne_self t h).elim⟩

def Good (x : Bits) (z : P.Grid) : Prop :=
  ∀ t ≤ P.ticks x, ∀ p < P.width x, ∀ u ≤ P.ticks x, ∀ q < P.width x,
    P.Link x t p (z t p) u q (z u q)

def fill (x w : Bits) : P.Grid :=
  fun t p => (record P.M (P.run x w t) p, (encodePair (x,w))[p]?)

lemma complete (x : Bits) (h : P.accepts x) : ∃ z, P.Good x z := by
  obtain ⟨w,hw,hend⟩ := h
  refine ⟨P.fill x w,?_⟩
  intro t ht p hp u hu q hq
  refine ⟨⟨(record_correct P.M (P.width x) (P.run x w t)).2.1 p hp,?_,?_⟩,?_,?_⟩
  · rintro rfl
    exact ⟨word_valid x w _ hw p,rfl,initial_col P.M P.input (encodePair (x,w)) p⟩
  · intro he
    subst t
    change control P.M (snap P.M (P.run x w (P.ticks x))).val = _ ∧
      column P.M (P.run x w (P.ticks x)) p = _
    rw [hend]
    exact ⟨rfl,rfl⟩
  · rintro rfl
    exact ⟨rfl,fun _ => word_gap _ p q⟩
  · intro he
    subst u
    change Follows P.M (P.width x) p q (record P.M (P.run x w t) p)
      (record P.M (P.run x w (t+1)) q)
    rw [show P.run x w (t+1) = tick P.M (P.run x w t) from iterate_succ_apply' _ _ _]
    exact follows_true P.M (P.run_fits x w hw ht) p q

lemma sound (x : Bits) (z : P.Grid) (hz : P.Good x z) : P.accepts x := by
  let r (t p : ℕ) := (z t p).1
  have pos : 0 < P.width x := lt_of_lt_of_le (by decide : 0 < 2) (P.two x)
  have check (t) (ht : t ≤ P.ticks x) (p) (hp : p < P.width x) :=
    (hz t ht p hp t ht p hp).1
  have co (t) (ht : t ≤ P.ticks x) : Coherent P.M (P.width x) (r t) :=
    ⟨fun p hp => (check t ht p hp).1,
      fun p hp q hq => ((hz t ht p hp t ht q hq).2.1 rfl).1⟩
  have start (p) (hp : p < P.width x) := (check 0 (Nat.zero_le _) p hp).2.1 rfl
  obtain ⟨w,hw,hbits⟩ := witness x (P.space x) (fun p => (z 0 p).2)
    (fun p hp => (start p hp).1)
    (fun p hp q hq => ((hz 0 (Nat.zero_le _) p hp 0 (Nat.zero_le _) q hq).2.1 rfl).2 rfl)
  have ok (t : ℕ) (ht : t ≤ P.ticks x) :
      Matches P.M (P.width x) (r t) (P.run x w t) := by
    induction t with
    | zero =>
      intro p hp
      refine ⟨(start p hp).2.1,?_⟩
      exact (start p hp).2.2.trans ((congrArg (inputCol P.M P.input) (hbits p hp)).trans
        (initial_col P.M P.input (encodePair (x,w)) p).symm)
    | succ t ih =>
      have hl : t ≤ P.ticks x := Nat.le_of_succ_le ht
      rw [show P.run x w (t+1) = tick P.M (P.run x w t) from iterate_succ_apply' _ _ _]
      exact follows_sound P.M (P.room x) pos (P.run_fits x w hw hl) (co t hl)
        (ih hl) (fun p hp q hq => (hz t hl p hp _ ht q hq).2.2 rfl)
  have last (p) (hp : p < P.width x) := (check (P.ticks x) le_rfl p hp).2.2 rfl
  have hv := ok (P.ticks x) le_rfl
  refine ⟨w,hw,cfg_ext P.M (P.run_fits x w hw le_rfl)
    (fun k => (ending_fits P.M P.output true k).trans pos)
    ((hv 0 pos).1.symm.trans (last 0 pos).1) ?_⟩
  intro p hp
  exact (hv p hp).2.symm.trans (last p hp).2

end Spec

lemma eval_le (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using Nat.add_le_add hp hq
  | monomial i c =>
    rw [eval_monomial,eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab _)

theorem spec_of_np (L : Bits → Prop) (h : InNP L) :
    ∃ P : Spec, (∀ k, Finite (P.M.Γ k)) ∧ ∀ x, L x ↔ P.accepts x := by
  obtain ⟨bound,verify,⟨m,hfin⟩,hv⟩ := h
  let P : Spec := ⟨m.tm,m.inputAlphabet,m.outputAlphabet,bound,m.time⟩
  have he (x w : Bits) (hw : w.length ≤ P.budget x) :
      P.run x w (P.ticks x) = ending P.M P.output (verify (x,w)) := by
    have hlen : (encodePair (x,w)).length ≤ P.maxInput x := by
      change (header x ++ w).length ≤ (header x).length + P.budget x
      rw [List.length_append]
      exact Nat.add_le_add_left hw _
    exact run_padded m.tm _ _ (m.outputsFun (x,w)) (eval_le m.time hlen)
  refine ⟨P,hfin,fun x => (hv x).trans ?_⟩
  constructor
  · rintro ⟨w,hw,hv⟩
    exact ⟨w,hw,(he x w hw).trans (congrArg (ending P.M P.output) hv)⟩
  · rintro ⟨w,hw,hw'⟩
    exact ⟨w,hw,ending_inj P.M P.output ((he x w hw).symm.trans hw')⟩

end
end Cook

open OMA.S_arxiv_2502_06045
namespace BitMachine
open scoped Classical
noncomputable section

lemma Test.imp {A : Type} {E : Context A} {p q : A → Prop} (hp : Test E p) (hq : Test E q) :
    Test E (fun x => p x → q x) := (hp.neg.or hq).congr (fun _ => by tauto)

lemma Test.all_fixed {A B : Type} [Fintype B] {E : Context A} (p : A → B → Prop)
    (hp : ∀ b, Test E (fun x => p x b)) : Test E (fun x => ∀ b, p x b) :=
  (Test.any_fixed (fun x b => ¬p x b) (fun b => (hp b).neg)).neg.congr
    (fun _ => by simp)

lemma Build.at_pos {A : Type} {E : Context A} {f : A → Word} {n : A → ℕ}
    (hf : Build E f) (hn : Number E n) (o : Option Bool) :
    Test E (fun x => o = (f x)[n x]?) := by
  have h := (hf.drop hn).branch (Build.fixed E [true]) (Build.fixed E [])
    (fun b => decide (o = b))
  apply h.congr
  intro x
  have he : ((f x).drop (n x)).head? = (f x)[n x]? := by simp
  by_cases hb : o = (f x)[n x]? <;> simp [he,hb]

end
end BitMachine

namespace Cook
open BitMachine
open scoped Classical
noncomputable section

variable {A : Type} {E : Context A} {x : A → Word} {t u p q w : A → ℕ}

lemma header_ok : Build source header := raw.size.unary.append raw

lemma valid_ok (hx : Refines E source x) (hp : Number E p) (hw : Number E w)
    (o : Option Bool) : Test E (fun y => ValidAt (x y) (w y) (p y) o) := by
  have hh := header_ok.reindex hx
  exact ((hp.lt hh.size).imp (hh.at_pos hp o)).and
    (((hh.size.add hw).le hp).imp (Test.fixed _ (o = none)))

lemma shows_ok (M : Turing.FinTM2) (hp : Number E p) (a : Cell M) :
    Test E (fun y => Shows M (p y) a) :=
  Test.all_fixed (fun y (j : Fin (radius M)) =>
    p y = j.val → a.2 = column M a.1.val j.val)
    (fun j => (hp.eq (Number.fixed E j.val)).imp (Test.fixed E _))

lemma follows_ok (M : Turing.FinTM2) (hw : Number E w) (hp : Number E p) (hq : Number E q)
    (a b : Cell M) : Test E (fun y => Follows M (w y) (p y) (q y) a b) := by
  apply (Test.fixed E (control M b.1.val = control M (result M a))).and
  apply Test.all_fixed (fun y k =>
    (∀ j : Fin (top M a k).length, q y = j.val → b.2 k = (top M a k)[j.val]?) ∧
    ((top M a k).length ≤ q y →
      (p y = shift M a k (q y) → b.2 k = a.2 k) ∧
      (w y ≤ shift M a k (q y) → b.2 k = none)))
  intro k
  have h₁ := Test.all_fixed (E := E) (fun y (j : Fin (top M a k).length) =>
      q y = j.val → b.2 k = (top M a k)[j.val]?)
      (fun j => (hq.eq (Number.fixed E j.val)).imp (Test.fixed E _))
  have hl := Number.fixed E (top M a k).length
  have hs := (Number.fixed E (radius M)).add (hq.sub hl)
  exact h₁.and ((hl.le hq).imp (((hp.eq hs).imp (Test.fixed E (b.2 k = a.2 k))).and
    ((hw.le hs).imp (Test.fixed E (b.2 k = none)))))

namespace Spec
variable (P : Spec)

lemma budget_ok : Number source P.budget := raw.size.poly P.limit
lemma maxInput_ok : Number source P.maxInput := header_ok.size.add P.budget_ok
lemma ticks_ok : Number source P.ticks := P.maxInput_ok.poly P.time
lemma width_ok : Number source P.width := ((P.maxInput_ok.add
  ((Number.fixed source (radius P.M)).mul P.ticks_ok)).add
    (Number.fixed source (radius P.M))).add (Number.fixed source 2)

lemma check_ok (hx : Refines E source x) (ht : Number E t) (hp : Number E p) (a : P.Tile) :
    Test E (fun y => P.Check (x y) (t y) (p y) a) := by
  have hz := Number.fixed E 0
  have hc := shows_ok P.M hp a.1
  have hv := valid_ok hx hp (P.budget_ok.reindex hx) a.2
  have hstart := (ht.eq hz).imp (hv.and (Test.fixed E
    (control P.M a.1.1.val = (some P.M.main,P.M.initialState) ∧
     a.1.2 = inputCol P.M P.input a.2)))
  let fin := ending P.M P.output true
  have hcol : Test E (fun y => a.1.2 = column P.M fin (p y)) := by
    have he := hp.eq hz
    have h₁ := he.and (Test.fixed E (a.1.2 = column P.M fin 0))
    have h₂ := he.neg.and (Test.fixed E (a.1.2 = (fun _ => none)))
    apply (h₁.or h₂).congr
    intro y
    change (p y = 0 ∧ a.1.2 = column P.M fin 0 ∨ ¬p y = 0 ∧ a.1.2 = (fun _ => none)) ↔
      a.1.2 = column P.M (ending P.M P.output true) (p y)
    conv_rhs => rw [ending_col]
    by_cases h : p y = 0 <;> simp [h,fin]
  have hend := (ht.eq (P.ticks_ok.reindex hx)).imp
    ((Test.fixed E (control P.M a.1.1.val = control P.M fin)).and hcol)
  exact hc.and (hstart.and hend)

lemma link_ok (hx : Refines E source x) (ht : Number E t) (hp : Number E p)
    (hu : Number E u) (hq : Number E q) (a b : P.Tile) :
    Test E (fun y => P.Link (x y) (t y) (p y) a (u y) (q y) b) := by
  have hg := (hp.le hq).imp (Test.fixed E (a.2 = none → b.2 = none))
  have he := (ht.eq hu).imp ((Test.fixed E (a.1.1 = b.1.1)).and
    ((ht.eq (Number.fixed E 0)).imp hg))
  have hn := ((ht.add (Number.fixed E 1)).eq hu).imp
    (follows_ok P.M (P.width_ok.reindex hx) hp hq a.1 b.1)
  exact (P.check_ok hx ht hp a).and (he.and hn)
end Spec
end
end Cook

open OMA.S_arxiv_2502_06045
namespace Cook
open BitMachine
open scoped Classical
noncomputable section

namespace Spec
variable (P : Spec)

def times := Index.base (fun x => P.ticks x + 1) (P.ticks_ok.add (Number.fixed source 1))
def positions := Index.base P.width P.width_ok

abbrev Coord (x : Word) := Fin (P.ticks x + 1) × Fin (P.width x)

def puzzle : Puzzle P.Tile where
  V := P.times.prod P.positions
  nonempty x := Nat.mul_pos (Nat.succ_pos _) (lt_of_lt_of_le (by decide : 0 < 2) (P.two x))
  ok x i a j b := P.Link x (i / P.width x) (i % P.width x) a
    (j / P.width x) (j % P.width x) b
  test := by
    intro c d A E x hx i j hi hj
    have h := P.width_ok.reindex hx
    exact P.link_ok hx (hi.div h) (hi.mod h) (hj.div h) (hj.mod h) c d

lemma rule (x : Word) (i j : P.Coord x) (a b : P.Tile) :
    P.puzzle.allow x i a j b ↔ P.Link x i.1.val i.2.val a j.1.val j.2.val b := by
  let tag := (P.times.prod P.positions).tag x
  have ht (l : P.Coord x) : tag l / P.width x = l.1.val :=
    P.times.tag_fst P.positions x l
  have hp (l : P.Coord x) : tag l % P.width x = l.2.val :=
    P.times.tag_snd P.positions x l
  change P.Link x (tag i / P.width x) (tag i % P.width x) a
    (tag j / P.width x) (tag j % P.width x) b ↔ _
  rw [ht,hp,ht,hp]

lemma other (x : Word) (i : P.Coord x) : ∃ j : P.Coord x, i ≠ j := by
  have hw := P.two x
  by_cases h : i.2.val = 0
  · exact ⟨(i.1,⟨1,hw⟩),fun e =>
      (by have he : i.2.val = 1 := congrArg (fun z : P.Coord x => z.2.val) e; omega)⟩
  · exact ⟨(i.1,⟨0,by omega⟩),fun e => h (congrArg (fun z : P.Coord x => z.2.val) e)⟩

def clipIndex (n i : ℕ) (h : 0 < n) : Fin n :=
  if hi : i < n then ⟨i,hi⟩ else ⟨0,h⟩

lemma puzzle_ok (x : Word) : P.accepts x ↔ P.puzzle.feasible x := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := P.complete x h
    let f : P.Coord x → P.Tile := fun i => z i.1.val i.2.val
    refine ⟨f,fun i j _ => ?_⟩
    exact (P.rule x i j _ _).mpr (hz _ (Nat.le_of_lt_succ i.1.isLt) _ i.2.isLt
      _ (Nat.le_of_lt_succ j.1.isLt) _ j.2.isLt)
  · rintro ⟨f,hf⟩
    have hl (i j : P.Coord x) : P.Link x i.1.val i.2.val (f i) j.1.val j.2.val (f j) := by
      by_cases he : i = j
      · subst j
        obtain ⟨l,hne⟩ := P.other x i
        exact P.self_link ((P.rule x i l _ _).mp (hf i l hne)).1
      exact (P.rule x i j _ _).mp (hf i j he)
    have hw := P.two x
    let z : P.Grid := fun t p => f (clipIndex _ t (Nat.succ_pos _),
      clipIndex _ p (lt_of_lt_of_le (by decide : 0 < 2) hw))
    apply P.sound x z
    intro t ht p hp u hu q hq
    have ht' := Nat.lt_succ_of_le ht
    have hu' := Nat.lt_succ_of_le hu
    have hz (i j : ℕ) (hi : i < P.ticks x + 1) (hj : j < P.width x) :
        z i j = f (⟨i,hi⟩,⟨j,hj⟩) := by
      apply congrArg f
      apply Prod.ext
      · exact Fin.ext (by simp [clipIndex,hi])
      · exact Fin.ext (by simp [clipIndex,hj])
    rw [hz _ _ ht' hp,hz _ _ hu' hq]
    exact hl (⟨t,ht'⟩,⟨p,hp⟩) (⟨u,hu'⟩,⟨q,hq⟩)

lemma colours : ∃ a b : P.Tile, a ≠ b := by
  let c := record P.M (ending P.M P.output true) 0
  exact ⟨(c,none),(c,some true),fun h => by
    have he : (none : Option Bool) = some true := congrArg Prod.snd h
    contradiction⟩

lemma tiles_finite (hf : ∀ k, Finite (P.M.Γ k)) : Finite P.Tile := by
  letI : Finite (Cell P.M) := cell_finite P.M hf
  exact inferInstanceAs (Finite (Cell P.M × Option Bool))
end Spec

theorem puzzle_complete : PuzzleComplete := by
  intro L hL
  obtain ⟨P,hf,h⟩ := spec_of_np L hL
  letI : Finite P.Tile := P.tiles_finite hf
  obtain ⟨a,b,hne⟩ := P.colours
  exact ⟨P.Tile,Fintype.ofFinite _,a,b,P.puzzle,hne,fun x => (h x).trans (P.puzzle_ok x)⟩

theorem graph_complete : GraphComplete := graph_of_puzzle puzzle_complete

end
end Cook

open OMA.S_arxiv_2502_06045
namespace Blocks
open Finset
open scoped Classical
noncomputable section

variable {k n : ℕ} {F : Hypergraph k}
abbrev Family (n : ℕ) := Finset (Edge n)

def support (X : Family n) := X.biUnion id

lemma sub_support {X : Family n} {e : Edge n} (he : e ∈ X) : e ⊆ support X :=
  fun _ hx => mem_biUnion.mpr ⟨e,he,hx⟩

lemma support_mono {X Y : Family n} (h : X ⊆ Y) : support X ⊆ support Y := by
  intro v hv
  obtain ⟨e,he,hm⟩ := mem_biUnion.mp hv
  exact sub_support (h he) hm

def Scoped (X Y : Family n) : Prop :=
  ∃ v : Edge n, support X ∩ support Y ⊆ v ∧ (v = ∅ ∨ v ∈ X ∧ v ∈ Y)

def Free (F : Hypergraph k) (X D : Family n) := ¬HasCopy F (X \ D)

lemma free_mono {X Y D E : Family n} (h : Free F X D) (h₁ : Y ⊆ X) (h₂ : D ⊆ E) :
    Free F Y E := by
  rintro ⟨p,hp⟩
  exact h ⟨p,fun e he => sdiff_subset_sdiff h₁ h₂ (hp e he)⟩

structure Guard (F : Hypergraph k) where
  ok : ∀ {n : ℕ}, Family n → Family n → Prop
  free : ∀ {n : ℕ} {X D : Family n}, ok X D → Free F X D
  mono : ∀ {n : ℕ} {X D D' : Family n}, ok X D → D ⊆ D' → ok X D'

structure Shield (F : Hypergraph k) extends Guard F where
  join : ∀ {n : ℕ} {X Y D : Family n}, Scoped X Y → ok X D → ok Y D → ok (X ∪ Y) D

def uniformFamily (k : ℕ) (X : Family n) := ∀ e ∈ X, e.card = k

lemma Scoped.symm {X Y : Family n} (h : Scoped X Y) : Scoped Y X := by
  simpa [Scoped,inter_comm,and_comm] using h

def fee (odd : Bool) (A B : Prop) : ℕ :=
  if (if odd then A ∨ B else A ∧ B) then 0 else 1

def inside (X : Family n) (a b : Edge n) := X \ {a,b}

structure Policy (F : Hypergraph k) where
  ok : ∀ {n : ℕ}, Family n → Family n → Edge n → Edge n → Prop
  mono : ∀ {n : ℕ} {X D D' : Family n} {a b : Edge n},
    ok X D a b → D ⊆ D' → ok X D' a b

structure Cable (S : Policy F) (odd : Bool) (c : ℕ) (X O : Family n) (a b : Edge n) : Prop where
  lower : ∀ D, Free F X D →
    c + fee odd (a ∈ D) (b ∈ D) ≤ ((inside X a b) ∩ D).card
  upper : ∀ D, (odd = true → a ∈ D ∨ b ∈ D) →
    ∃ H : Family n, H.card ≤ c + fee odd (a ∈ D) (b ∈ D) ∧ S.ok O (D ∪ H) a b

structure Pins (P : Hypergraph k) where
  a : Edge P.order
  b : Edge P.order
  ha : a ∈ P.edges
  hb : b ∈ P.edges
  ne : a ≠ b

end
end Blocks

open OMA.S_arxiv_2502_06045
namespace Blocks
open Finset
open scoped Classical
noncomputable section

variable {k n m : ℕ} {F P Q : Hypergraph k} {S : Policy F}

def flag (P : Prop) : ℕ := if P then 1 else 0

def addFee (odd : Bool) (c d : ℕ) := c + d + if odd then 0 else 1

lemma min_fee (odd : Bool) (c d : ℕ) (A B J : Prop) :
    addFee odd c d + fee (!odd) A B ≤
      c + fee odd A J + (d + fee true J B) + flag J := by
  cases odd <;> by_cases a : A <;> by_cases b : B <;> by_cases j : J <;>
    simp [flag,fee,addFee,a,b,j] <;> omega

lemma select_fee (odd : Bool) (c d : ℕ) (A B J : Prop)
    (h : (!odd) = true → A ∨ B) :
    let W := ¬B ∨ (odd = true ∧ ¬A)
    (odd = true → A ∨ J ∨ W) ∧ ((J ∨ W) ∨ B) ∧
      c + fee odd A (J ∨ W) + (d + fee true (J ∨ W) B) + flag W ≤
        addFee odd c d + fee (!odd) A B := by
  cases odd <;> by_cases a : A <;> by_cases b : B <;> by_cases j : J <;>
    simp [flag,fee,addFee,a,b,j] at h ⊢ <;> omega

variable {X Y : Family n} {a j b : Edge n} {odd : Bool} {c d : ℕ}

lemma bound_inside (h : X ∩ Y ⊆ {j}) (ha : a ∈ X) (hb : b ∈ Y)
    (hna : a ≠ j) (hnb : b ≠ j) (hj : j ∈ X) (D : Family n) :
    (inside X a j ∩ D).card + (inside Y j b ∩ D).card + flag (j ∈ D) ≤
      (inside (X ∪ Y) a b ∩ D).card := by
  have hbx : b ∉ X := fun he => hnb (mem_singleton.mp (h (mem_inter.mpr ⟨he,hb⟩)))
  have hay : a ∉ Y := fun he => hna (mem_singleton.mp (h (mem_inter.mpr ⟨ha,he⟩)))
  have hd : Disjoint (inside X a j ∩ D) (inside Y j b ∩ D) := by
    rw [disjoint_left]
    intro e he he'
    have hm := mem_sdiff.mp (mem_inter.mp he).1
    exact hm.2 (mem_insert_of_mem (h (mem_inter.mpr ⟨hm.1,(mem_sdiff.mp (mem_inter.mp he').1).1⟩)))
  rw [← card_union_of_disjoint hd]
  let W := (inside X a j ∩ D) ∪ (inside Y j b ∩ D)
  have hs : W ⊆ inside (X ∪ Y) a b ∩ D := by
    simp only [W,inside,subset_iff,mem_union,mem_inter,mem_sdiff,mem_insert,mem_singleton]
    grind
  by_cases h' : j ∈ D
  · have hn : j ∉ W := by simp [W,inside]
    have hm : j ∈ inside (X ∪ Y) a b ∩ D := by simp [inside,hj,hna.symm,hnb.symm,h']
    rw [flag,if_pos h']
    simpa only [card_insert_of_notMem hn] using card_le_card (insert_subset hm hs)
  rw [flag,if_neg h',add_zero]
  exact card_le_card hs

set_option maxHeartbeats 1500000 in
lemma series {O N : Family n} {T U : Policy F} (l : Cable S odd c X O a j) (r : Cable T true d Y N j b)
    (hs : ∀ {D : Family n}, S.ok O D a j → T.ok N D j b → U.ok (O ∪ N) D a b) (h : X ∩ Y ⊆ {j}) (ha : a ∈ X) (hb : b ∈ Y)
    (hna : a ≠ j) (hnb : b ≠ j) (hj : j ∈ X) :
    Cable U (!odd) (addFee odd c d) (X ∪ Y) (O ∪ N) a b := by
  constructor
  · intro D hd
    have hl := l.lower D (free_mono hd subset_union_left (Subset.refl _))
    have hr := r.lower D (free_mono hd subset_union_right (Subset.refl _))
    exact (min_fee odd c d (a ∈ D) (b ∈ D) (j ∈ D)).trans
      ((Nat.add_le_add_right (Nat.add_le_add hl hr) _).trans (bound_inside h ha hb hna hnb hj D))
  · intro D hD
    let W := b ∉ D ∨ (odd = true ∧ a ∉ D)
    let Z := if W then ({j} : Family n) else ∅
    have hz (e : Edge n) : e ∈ D ∪ Z ↔ e ∈ D ∨ (e = j ∧ W) := by
      by_cases hw : W <;> simp [Z,hw,or_comm]
    have ha' : a ∈ D ∪ Z ↔ a ∈ D := by simp [hz,hna]
    have hb' : b ∈ D ∪ Z ↔ b ∈ D := by simp [hz,hnb]
    have hj' : j ∈ D ∪ Z ↔ j ∈ D ∨ W := by simp [hz]
    obtain ⟨h₁,h₂,h₃⟩ := select_fee odd c d (a ∈ D) (b ∈ D) (j ∈ D) hD
    obtain ⟨L,hl,hl'⟩ := l.upper (D ∪ Z) (by rw [ha',hj']; exact h₁)
    obtain ⟨R,hr,hr'⟩ := r.upper (D ∪ Z) (by rw [hb',hj']; exact fun _ => h₂)
    rw [ha',hj'] at hl
    rw [hb',hj'] at hr
    refine ⟨L ∪ R ∪ Z,?_,hs (S.mono hl' ?_) (T.mono hr' ?_)⟩
    · have hcz : Z.card = flag W := by by_cases hw : W <;> simp [Z,hw,flag]
      exact (card_union_le _ _).trans ((Nat.add_le_add ((card_union_le _ _).trans
        (Nat.add_le_add hl hr)) hcz.le).trans h₃)
    · simp only [subset_iff,mem_union]
      rintro e ((he|he)|he)
      · exact .inl he
      · exact .inr (.inr he)
      exact .inr (.inl (.inl he))
    · simp only [subset_iff,mem_union]
      rintro e ((he|he)|he)
      · exact .inl he
      · exact .inr (.inr he)
      exact .inr (.inl (.inr he))

end
end Blocks

open OMA.S_arxiv_2502_06045
namespace Blocks
open Finset
open scoped Classical
noncomputable section

variable {k n m : ℕ} {F P Q : Hypergraph k} {S : Shield F}

structure Seam (L : Pins P) (R : Pins Q) (g : ↥R.a ≃ ↥L.b) (n : ℕ) where
  left : Fin P.order ↪ Fin n
  right : Fin Q.order ↪ Fin n
  meet : ∀ x y, left x = right y ↔ ∃ hy : y ∈ R.a, (g ⟨y,hy⟩).val = x

variable {L : Pins P} {R : Pins Q} {g : ↥R.a ≃ ↥L.b}

def sew (g : ↥R.a ≃ ↥L.b) : Seam L R g (P.order + Q.order) where
  left := ⟨fun x => finSumFinEquiv (.inl x),
    fun _ _ h => Sum.inl.inj (finSumFinEquiv.injective h)⟩
  right := {
    toFun := fun y => finSumFinEquiv
      (if hy : y ∈ R.a then .inl (g ⟨y,hy⟩).val else .inr y)
    inj' := by
      intro y z h
      replace h := finSumFinEquiv.injective h
      split_ifs at h <;> simp at h <;> exact h }
  meet := by
    intro x y
    change finSumFinEquiv (.inl x : Fin P.order ⊕ Fin Q.order) = finSumFinEquiv
      (if hy : y ∈ R.a then .inl (g ⟨y,hy⟩).val else .inr y) ↔ _
    rw [Equiv.apply_eq_iff_eq]
    by_cases hy : y ∈ R.a <;> simp [hy,eq_comm]

namespace Seam
variable (B : Seam L R g n)

lemma eq : L.b.map B.left = R.a.map B.right := by
  ext v
  constructor
  · intro hv
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
    obtain ⟨⟨y,hy⟩,hg⟩ := g.surjective ⟨x,hx⟩
    exact mem_map.mpr ⟨y,hy,((B.meet x y).mpr ⟨hy,congrArg Subtype.val hg⟩).symm⟩
  · intro hv
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
    exact mem_map.mpr ⟨_,(g ⟨y,hy⟩).property,(B.meet _ _).mpr ⟨hy,rfl⟩⟩

lemma cross (p : Fin n ↪ Fin m) :
    support (picture P (B.left.trans p)) ∩ support (picture Q (B.right.trans p)) ⊆
      L.b.map (B.left.trans p) := by
  intro x hx
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
  obtain ⟨e,he,hm⟩ := mem_biUnion.mp h₁
  obtain ⟨f,hf,hm'⟩ := mem_biUnion.mp h₂
  obtain ⟨a,_,rfl⟩ := mem_picture.mp he
  obtain ⟨b,_,rfl⟩ := mem_picture.mp hf
  obtain ⟨v,_,rfl⟩ := mem_map.mp hm
  obtain ⟨w,_,hw⟩ := mem_map.mp hm'
  obtain ⟨hy,hy'⟩ := (B.meet v w).mp (p.injective hw.symm)
  exact mem_map.mpr ⟨v,hy' ▸ (g ⟨w,hy⟩).property,rfl⟩

lemma common (p : Fin n ↪ Fin m) :
    picture P (B.left.trans p) ∩ picture Q (B.right.trans p) ⊆ {L.b.map (B.left.trans p)} := by
  intro e he
  obtain ⟨hx,hy⟩ := mem_inter.mp he
  apply mem_singleton.mpr
  exact eq_of_subset_of_card_le (Subset.trans (subset_inter (sub_support hx) (sub_support hy))
    (B.cross p)) (by rw [card_map,P.uniform _ L.hb,card_of_picture hx])

abbrev together : Hypergraph k where
  order := n
  edges := (picture P B.left ∪ picture Q B.right).toList
  nodup := nodup_toList _
  uniform := fun _ he => (mem_union.mp (mem_toList.mp he)).elim card_of_picture card_of_picture

lemma outer_sub : L.a.map B.left ∩ R.b.map B.right ⊆ (L.a ∩ L.b).map B.left := by
  intro v hv
  obtain ⟨hl,hr⟩ := mem_inter.mp hv
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hl
  obtain ⟨y,_,hy⟩ := mem_map.mp hr
  obtain ⟨ha,hb⟩ := (B.meet x y).mp hy.symm
  exact mem_map.mpr ⟨_,mem_inter.mpr ⟨hx,hb ▸ (g ⟨y,ha⟩).property⟩,rfl⟩

lemma small (T : Pins P) : (T.a ∩ T.b).card < k := by
  apply lt_of_lt_of_eq _ (P.uniform T.a T.ha)
  apply card_lt_card
  refine ⟨inter_subset_left,fun hs => T.ne ?_⟩
  exact eq_of_subset_of_card_le (Subset.trans hs inter_subset_right)
    (by rw [P.uniform _ T.ha,P.uniform _ T.hb])

def outer : Pins B.together where
  a := L.a.map B.left
  b := R.b.map B.right
  ha := mem_toList.mpr (mem_union_left _ (mem_picture.mpr ⟨_,L.ha,rfl⟩))
  hb := mem_toList.mpr (mem_union_right _ (mem_picture.mpr ⟨_,R.hb,rfl⟩))
  ne := by
    intro heq
    change L.a.map B.left = R.b.map B.right at heq
    have hs := card_le_card B.outer_sub
    rw [← heq,inter_self,card_map,card_map,P.uniform _ L.ha] at hs
    exact (small L).not_ge hs

lemma size : (B.outer.a ∩ B.outer.b).card ≤ (L.a ∩ L.b).card :=
  (card_le_card B.outer_sub).trans (by rw [card_map])

lemma fewer {x : ↥L.b} {y : ↥R.a} (hx : x.val ∈ L.a) (hy : y.val ∉ R.b) (he : g y = x) :
    (B.outer.a ∩ B.outer.b).card < (L.a ∩ L.b).card := by
  rw [← card_map (f := B.left) (s := L.a ∩ L.b)]
  apply card_lt_card
  refine ⟨B.outer_sub,fun hs => ?_⟩
  have h := hs (mem_map.mpr ⟨_,mem_inter.mpr ⟨hx,x.property⟩,rfl⟩)
  obtain ⟨z,hz,hz'⟩ := mem_map.mp (mem_inter.mp h).2
  have hxy := (B.meet x y).mpr ⟨y.property,congrArg Subtype.val he⟩
  exact hy (B.right.injective (hz'.trans hxy) ▸ hz)

end Seam

end
end Blocks

open OMA.S_arxiv_2502_06045
namespace Blocks
open Finset
open scoped Classical
noncomputable section

variable {k n m : ℕ} {F P Q : Hypergraph k} {S : Shield F}

namespace Seam
variable {L : Pins P} {R : Pins Q} {g : ↥R.a ≃ ↥L.b}
variable (B : Seam L R g n)

lemma images (p : Fin B.together.order ↪ Fin m) :
    picture B.together p = picture P (B.left.trans p) ∪ picture Q (B.right.trans p) := by
  ext e
  rw [mem_picture,mem_union,mem_picture,mem_picture]
  change (∃ f ∈ (picture P B.left ∪ picture Q B.right).toList, f.map p = e) ↔ _
  simp only [mem_toList,mem_union,or_and_right,exists_or,mem_picture,
    exists_exists_and_eq_and]
  change Fin n ↪ Fin m at p
  simp only [map_map]

def bridge (L : Pins P) (R : Pins Q) : ↥R.a ≃ ↥L.b :=
  Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,P.uniform _ L.hb,Q.uniform _ R.ha])

end Seam
end
end Blocks

open OMA.S_arxiv_2502_06045
namespace Blocks
open Finset
open scoped Classical
noncomputable section

variable {k n c : ℕ} {F P : Hypergraph k} {S : Shield F} {I U : Type}

lemma bound_union (f : I → Family n) (h : ∀ i, (f i).card ≤ c) (A : Finset I) :
    (A.biUnion f).card ≤ A.card * c := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [biUnion_insert,card_insert_of_notMem hi,add_mul,one_mul,add_comm]
    exact (card_union_le _ _).trans (Nat.add_le_add (h _) ih)

lemma lower_union (f : I → Family n) (hdis : ∀ i j, i ≠ j → Disjoint (f i) (f j))
    (b : I → Prop) (h : ∀ i, c + flag (b i) ≤ (f i).card) (A : Finset I) :
    A.card * c + (A.filter b).card ≤ (A.biUnion f).card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    have hd : Disjoint (f i) (A.biUnion f) := by
      rw [disjoint_left]
      intro e he he'
      obtain ⟨j,hj,hf⟩ := mem_biUnion.mp he'
      exact disjoint_left.mp (hdis i j (by rintro rfl; contradiction)) he hf
    have hh := h i
    rw [biUnion_insert,card_union_of_disjoint hd,card_insert_of_notMem hi,add_mul,one_mul,
      filter_insert]
    by_cases hm : b i
    · rw [if_pos hm,card_insert_of_notMem (by simp [hi])]
      rw [flag,if_pos hm] at hh
      omega
    rw [if_neg hm]
    omega

variable [Fintype I] [Fintype U]

theorem link_account {S : Policy F} (p : U → Edge n) (a b : I → U) (X O : I → Family n)
    (hp : Function.Injective p)
    (hn : ∀ v i, p v ∉ inside (X i) (p (a i)) (p (b i)))
    (ho : ∀ i j, i ≠ j → Disjoint (inside (X i) (p (a i)) (p (b i)))
      (inside (X j) (p (a j)) (p (b j))))
    (h : ∀ i, Cable S true c (X i) (O i) (p (a i)) (p (b i)))
    (safe : ∀ D, (∀ i, S.ok (O i) D (p (a i)) (p (b i))) → Free F (univ.biUnion X) D) (t : ℕ) :
    Cover (pair a b) t ↔ ∃ D : Family n, D ⊆ univ.biUnion X ∧
      D.card ≤ t + Fintype.card I * c ∧ Free F (univ.biUnion X) D := by
  constructor
  · rintro ⟨C,hC,hits⟩
    let D := C.image (p)
    have hx (i : I) : p (a i) ∈ D ∨ p (b i) ∈ D := by
      obtain ⟨v,hv,he⟩ := hits i
      simp only [pair,mem_insert,mem_singleton] at he
      rcases he with rfl|rfl
      · exact .inl (mem_image_of_mem _ hv)
      exact .inr (mem_image_of_mem _ hv)
    have hh (i : I) : ∃ H : Family n, H.card ≤ c ∧ S.ok (O i) (D ∪ H) (p (a i)) (p (b i)) := by
      simpa [fee,hx i] using (h i).upper D (fun _ => hx i)
    choose f hf hf' using hh
    let Z := D ∪ univ.biUnion f
    have hz : Z.card ≤ t + Fintype.card I * c :=
      (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans hC)
        (by simpa using bound_union f hf univ))
    have hs : Free F (univ.biUnion X) Z := safe Z (fun i =>
      S.mono (hf' i) (union_subset_union (Subset.refl _) (subset_biUnion_of_mem f (mem_univ i))))
    refine ⟨Z ∩ univ.biUnion X,inter_subset_right,(card_le_card inter_subset_left).trans hz,?_⟩
    unfold Free at hs ⊢
    rwa [show univ.biUnion X \ (Z ∩ univ.biUnion X) = univ.biUnion X \ Z from by ext; simp]
  rintro ⟨D,_,hc,hd⟩
  let C := univ.filter (fun v => p v ∈ D)
  let bad := fun i => ¬ (p (a i) ∈ D ∨ p (b i) ∈ D)
  let missed := @Finset.filter I bad (fun i => Classical.propDecidable (bad i)) univ
  let f := fun i => inside (X i) (p (a i)) (p (b i)) ∩ D
  have hu : Fintype.card I * c + missed.card ≤ (univ.biUnion f).card := by
    rw [← card_univ]
    refine lower_union (c := c) f ?_ bad ?_ univ
    · exact fun i j he => Disjoint.mono inter_subset_left inter_subset_left
        (ho i j he)
    intro i
    have hi := (h i).lower D (free_mono hd (subset_biUnion_of_mem _ (mem_univ i)) (Subset.refl _))
    by_cases H : p (a i) ∈ D ∨ p (b i) ∈ D <;>
      simpa only [flag,bad,fee,f,if_true,H,not_true_eq_false,if_false,not_false_eq_true] using hi
  have hh : Disjoint (C.image (p)) (univ.biUnion f) := by
    rw [disjoint_left]
    intro e he he'
    obtain ⟨v,_,rfl⟩ := mem_image.mp he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he'
    exact hn v i (mem_inter.mp hi).1
  have hsub : C.image (p) ∪ univ.biUnion f ⊆ D := by
    intro e he
    rcases mem_union.mp he with h₁ | h₂
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp h₁
      exact (mem_filter.mp hv).2
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h₂
    exact (mem_inter.mp hi).2
  have hsz := card_le_card hsub
  rw [card_union_of_disjoint hh, card_image_of_injective _ (fun _ _ he =>
    hp he)] at hsz
  refine ⟨C ∪ missed.image a, (card_union_le _ _).trans
    ((Nat.add_le_add_left card_image_le _).trans (by omega)),?_⟩
  intro i
  by_cases hi : bad i
  · exact ⟨_,mem_union_right _ (mem_image_of_mem a (show i ∈ missed by simp [missed,hi])),
      by simp [pair]⟩
  rcases not_not.mp hi with h₁ | h₂
  · exact ⟨a i,mem_union_left _ (by simp [C,h₁]),by simp [pair]⟩
  exact ⟨b i,mem_union_left _ (by simp [C,h₂]),by simp [pair]⟩


end
end Blocks

open OMA.S_arxiv_2502_06045
namespace Cut
open Blocks Finset BitMachine
open scoped Classical
noncomputable section
variable {k : ℕ} {F : Hypergraph k}

def Complete (F : Hypergraph k) :=
  ∀ L, InNP L → ∃ R : Rows k, R.Effective ∧ ∀ x, L x ↔ CanDelete F (R.instanceOf x)

theorem hard (h : Complete F) : DeletionNPHard F := by
  intro L hL
  obtain ⟨R,hr,hx⟩ := h L hL
  exact ⟨R.instanceOf,R.time hr,hx⟩

end
end Cut

open OMA.S_arxiv_2502_06045
namespace Cut
open Blocks Finset
open scoped Classical
noncomputable section
variable {k n m : ℕ}

lemma extend_constraints {A B : Type} [Fintype A] [DecidableEq B]
    (u : A ↪ B) (S : Finset A) (g : S ↪ B) :
    ∃ f : A ↪ B, ∀ x : S, f x.val = g x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨u, fun x => False.elim (notMem_empty _ x.property)⟩
  | @insert a s ha ih =>
    let inc : s ↪ (↑(insert a s) : Set A) :=
      ⟨fun x => ⟨x.val, mem_insert_of_mem x.property⟩, fun _ _ h => Subtype.ext (congrArg (fun z : ↥(insert a s) => z.val) h)⟩
    obtain ⟨f, hf⟩ := ih (inc.trans g)
    let a' : ↥(insert a s) := ⟨a, mem_insert_self _ _⟩
    refine ⟨f.trans (Equiv.swap (f a) (g a')).toEmbedding, ?_⟩
    rintro ⟨x, hx⟩
    change Equiv.swap (f a) (g a') (f x) = _
    rcases mem_insert.mp hx with rfl | h
    · exact Equiv.swap_apply_left _ _
    · have hxa : x ≠ a := by rintro rfl; contradiction
      have eq : f x = g ⟨x,hx⟩ := hf ⟨x,h⟩
      rw [Equiv.swap_apply_of_ne_of_ne (f.injective.ne hxa) ?_]
      · exact eq
      · rw [eq]
        exact g.injective.ne (fun h => hxa (congrArg Subtype.val h))

lemma map_congr {A B : Type} {e : Finset A} {f g : A ↪ B}
    (h : ∀ v ∈ e, f v = g v) : e.map f = e.map g := by
  classical
  rw [map_eq_image, map_eq_image]
  exact image_congr h

lemma project (F : Hypergraph k) (E : Finset (Edge n)) (u : Fin n ↪ Fin m)
    (hn : F.order ≤ n) (p : Fin F.order ↪ Fin m)
    (hp : ∀ e ∈ F.edges, ∃ f ∈ E, f.map u = e.map p) :
    HasCopy F E := by
  let S := F.edges.toFinset.biUnion id
  have hpre : ∀ x : S, ∃ y, u y = p x.val := by
    intro x
    obtain ⟨e, he, hx⟩ := mem_biUnion.mp x.property
    obtain ⟨f, _, hf⟩ := hp e (List.mem_toFinset.mp he)
    have hy : p x.val ∈ f.map u := hf.symm ▸ mem_map.mpr ⟨_,hx,rfl⟩
    exact (mem_map.mp hy).imp fun _ h => h.2
  choose g hg using hpre
  have hinj : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    apply p.injective
    rw [← hg x, ← hg y, h]
  obtain ⟨q,hq⟩ := extend_constraints (Fin.castLEEmb hn) S ⟨g,hinj⟩
  refine ⟨q, fun e he => ?_⟩
  obtain ⟨f, hf, h⟩ := hp e he
  have eq : e.map q = f := by
    apply map_injective u
    rw [map_map, h]
    apply map_congr
    intro v hv
    have hs : v ∈ S := mem_biUnion.mpr ⟨e,List.mem_toFinset.mpr he,hv⟩
    exact (congrArg u (hq ⟨v,hs⟩)).trans (hg ⟨v,hs⟩)
  rwa [eq]


end
end Cut

namespace Breakup
open Finset Blocks
open scoped Classical
noncomputable section
variable {m n : ℕ} {I : Type}

abbrev Place (n m : ℕ) := Fin n ↪ Fin m

def Copy (X : Family n) (Z : Family m) := ∃ q : Place n m, ∀ e ∈ X, e.map q ∈ Z

def planted (p : I → Place n m) (A : Family n) (e : Edge m) :=
  ∃ i, ∃ f ∈ A, f.map (p i) = e

def Unique (p : I → Place n m) (R : Family n) :=
  ∀ A ∈ R, ∀ i j, A.map (p i) = A.map (p j) → i = j

structure Private (p : I → Place n m) (X Y : Family n) (Z : Family m) : Prop where
  fresh : ∀ i, ∀ x ∈ support X, x ∉ support Y → p i x ∉ support Z
  single : ∀ i, ∀ x ∈ support X, x ∉ support Y → ∀ j, ∀ y ∈ support X, p i x = p j y → i = j

structure Drops (X Y R : Family n) : Prop where
  sub : Y ⊆ X
  new : ∀ e ∈ X \ Y, ∃ x ∈ e, x ∉ support Y
  valid : ∀ {m : ℕ} {I : Type} (p : I → Place n m) (Z : Family m),
    Private p X Y Z → Unique p R →
    ∀ q : Place n m, (∀ e ∈ X, e.map q ∈ Z ∨ planted p (X \ Y) (e.map q)) → Copy Y Z

variable {X Y B R S : Family n} {Z : Family m} {p : I → Place n m}

lemma Private.unique (h : Private p X B Z) {A : Edge n} (hs : A ⊆ support X)
    (hn : ¬ A ⊆ support B) (i j : I) (he : A.map (p i) = A.map (p j)) : i = j := by
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hn
  have hh : p i x ∈ A.map (p j) := by rw [← he]; exact mem_map.mpr ⟨_,hx,rfl⟩
  obtain ⟨y,hy,hy'⟩ := mem_map.mp hh
  exact h.single i x (hs hx) hx' j y (hs hy) hy'.symm

lemma Drops.refl (X R : Family n) : Drops X X R := by
  refine ⟨Subset.refl _,by simp,?_⟩
  intro m I p Z _ _ q h
  refine ⟨q,fun e he => (h e he).resolve_right ?_⟩
  simp [planted]

def trace (R Y : Family n) := R.filter (fun A => A ⊆ support Y)

lemma Drops.trans (h : Drops X Y R) (g : Drops Y B S)
    (hs : ∀ A ∈ R, A ⊆ support X)
    (hsub : trace R B ⊆ S) : Drops X B S := by
  have hs' := support_mono h.sub
  have hs'' := support_mono g.sub
  refine ⟨Subset.trans g.sub h.sub,?_,?_⟩
  · intro e he
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    by_cases hy : e ∈ Y
    · exact g.new _ (mem_sdiff.mpr ⟨hy,hn⟩)
    obtain ⟨x,hx,hx'⟩ := h.new _ (mem_sdiff.mpr ⟨he,hy⟩)
    exact ⟨x,hx,fun hm => hx' (hs'' hm)⟩
  intro m I p Z hp hu q hq
  let Z' := Z ∪ univ.filter (planted p (Y \ B))
  have mem (e) : e ∈ Z' ↔ e ∈ Z ∨ planted p (Y \ B) e := by simp [Z']
  have hg : Private p Y B Z := ⟨fun i x hx => hp.fresh i x (hs' hx),
    fun i x hx he j y hy => hp.single i x (hs' hx) he j y (hs' hy)⟩
  have hh : Private p X Y Z' := by
    constructor
    · intro i x hx hn hm
      obtain ⟨e,he,hx'⟩ := mem_biUnion.mp hm
      have hn' : x ∉ support B := fun h' => hn (hs'' h')
      rcases (mem e).mp he with he|⟨j,f,hf,rfl⟩
      · exact hp.fresh i x hx hn' (sub_support he hx')
      obtain ⟨y,hy,heq⟩ := mem_map.mp hx'
      have hy' := sub_support (mem_sdiff.mp hf).1 hy
      have he' := hp.single i x hx hn' j y (hs' hy') heq.symm
      subst j
      exact hn ((p i).injective heq ▸ hy')
    exact fun i x hx hn => hp.single i x hx (fun h' => hn (hs'' h'))
  have hu' : Unique p R := by
    intro A ha
    by_cases ho : A ⊆ support B
    · exact hu _ (hsub (mem_filter.mpr ⟨ha,ho⟩))
    exact hp.unique (hs A ha) ho
  obtain ⟨f,hf⟩ := h.valid p Z' hh hu' q (by
    intro e he
    rcases hq e he with hold|⟨i,a,ha,heq⟩
    · exact .inl ((mem _).mpr (.inl hold))
    by_cases hy : a ∈ Y
    · exact .inl ((mem _).mpr (.inr ⟨i,a,mem_sdiff.mpr ⟨hy,(mem_sdiff.mp ha).2⟩,heq⟩))
    exact .inr ⟨i,a,mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,hy⟩,heq⟩)
  exact g.valid p Z hg hu f (fun e he => (mem _).mp (hf e he))

end
end Breakup

namespace Breakup
open Finset Blocks
open scoped Classical
noncomputable section
variable {n m l : ℕ} {α : Type} [DecidableEq α] {X Y W : Family n} {Z : Family m}

def send (p : Place n m) (X : Family n) := X.image (map p)

lemma sent_size (p : Place n m) (X : Family n) : (send p X).card = X.card :=
  card_image_of_injective _ (map_injective _)

lemma sent_sub {p : Place n m} : send p X ⊆ send p Y ↔ X ⊆ Y := by
  constructor
  · intro h e he
    obtain ⟨f,hf,he'⟩ := mem_image.mp (h (mem_image_of_mem _ he))
    rwa [← map_injective _ he']
  exact fun h => image_mono (map p) h

lemma sent_inj (p : Place n m) : Function.Injective (send p) := by
  intro X Y h
  exact Subset.antisymm (sent_sub.mp h.subset) (sent_sub.mp h.symm.subset)

lemma sent_support (p : Place n m) (X : Family n) :
    support (send p X) = (support X).map p := by
  ext v
  simp only [support,send,mem_biUnion,mem_image,mem_map,exists_exists_and_eq_and,id_eq]
  constructor
  · rintro ⟨e,he,x,hx,hv⟩
    exact ⟨x,⟨e,he,hx⟩,hv⟩
  rintro ⟨x,⟨e,he,hx⟩,hv⟩
  exact ⟨e,he,x,hx,hv⟩

lemma pre {p : Place n m} (h : Z ⊆ send p X) : ∃ Y ⊆ X, send p Y = Z := by
  refine ⟨X.filter (fun e => e.map p ∈ Z),filter_subset _ _,?_⟩
  ext e
  constructor
  · intro he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hf).2
  intro he
  obtain ⟨f,hf,rfl⟩ := mem_image.mp (h he)
  exact mem_image.mpr ⟨f,mem_filter.mpr ⟨hf,he⟩,rfl⟩

lemma rewind {p q : Place n m} {E : Family l} (h : send q X ⊆ send p Y)
    (hc : Copy Y E) : Copy X E := by
  obtain ⟨f,hf⟩ := hc
  have ha : ∀ x : ↥(support X), ∃ y, p y = q x.val := by
    have hs := support_mono h
    rw [sent_support,sent_support] at hs
    intro x
    obtain ⟨y,_,hy⟩ := mem_map.mp (hs (mem_map.mpr ⟨x.val,x.property,rfl⟩))
    exact ⟨y,hy⟩
  choose g hg using ha
  have hi : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    apply q.injective
    rw [← hg x,← hg y,hxy]
  obtain ⟨u,hu⟩ := Cut.extend_constraints (Function.Embedding.refl (Fin n)) (support X) ⟨g,hi⟩
  refine ⟨u.trans f,?_⟩
  intro e he
  rw [← map_map]
  apply hf
  obtain ⟨a,h₁,h₂⟩ := mem_image.mp (h (mem_image_of_mem _ he))
  have heq : e.map u = a := by
    apply map_injective p
    rw [map_map,h₂]
    apply Cut.map_congr
    intro x hx
    let z : ↥(support X) := ⟨x,sub_support he hx⟩
    exact (congrArg p (hu z)).trans (hg z)
  rwa [heq]

lemma squeeze {A : Finset α} {x : α} {R : α → α → Prop} (hx : x ∈ A)
    (hf : ∀ y ∈ A, ∃ z ∈ A, z ≠ x ∧ R y z)
    (hi : ∀ y ∈ A, ∀ w ∈ A, ∀ z, R y z → R w z → y = w) : False := by
  have hh : ∀ y : ↥A, ∃ z : α, z ∈ A ∧ z ≠ x ∧ R y.val z := fun y => hf _ y.property
  choose f h₁ h₂ h₃ using hh
  have hinj : Function.Injective f := by
    intro y w he
    exact Subtype.ext (hi _ y.property _ w.property _ (h₃ y) (he.symm ▸ h₃ w))
  have hle : (univ : Finset ↥A).card ≤ (A.erase x).card :=
    card_le_card_of_injOn f (fun y _ => mem_erase.mpr ⟨h₂ y,h₁ y⟩) hinj.injOn
  rw [card_univ,Fintype.card_coe] at hle
  exact (card_lt_card (erase_ssubset hx)).not_ge hle

end
end Breakup

namespace Breakup
open Finset Blocks
open scoped Classical
noncomputable section
variable {n m l : ℕ} {X B R : Family n} {Z O M Y T N : Family m}

structure Atlas (X B R : Family n) (Z O M : Family m) : Prop where
  sub : O ⊆ Z
  marks : ∀ A ∈ M, A.Nonempty ∧ A ⊆ support Z
  plants : ∃ (I : Type) (p : I → Place n m), Private p X B O ∧ Unique p R ∧
    (∀ i, ∀ x ∈ support X, p i x ∈ support Z) ∧
    (∀ i, ∀ A ∈ R, A.map (p i) ∈ M) ∧
    ∀ e ∈ Z, e ∈ O ∨ planted p (X \ B) e

namespace Atlas
lemma initial (hb : B ⊆ X) (hr : ∀ A ∈ R, A.Nonempty ∧ A ⊆ support B) :
    Atlas X B R X B R := by
  refine ⟨hb,fun A ha => ⟨(hr A ha).1,Subset.trans (hr A ha).2 (support_mono hb)⟩,
    Unit,fun _ => Function.Embedding.refl _,⟨fun _ _ _ h => h,fun i _ _ _ j _ _ _ =>
      Subsingleton.elim i j⟩,fun _ _ i j _ => Subsingleton.elim i j,fun _ _ hx => hx,
      fun _ _ ha => by simpa using ha,?_⟩
  intro e he
  by_cases h : e ∈ B
  · exact .inl h
  exact .inr ⟨(),e,mem_sdiff.mpr ⟨he,h⟩,by simp⟩

lemma zero : Atlas X B R (∅ : Family m) ∅ ∅ := by
  exact ⟨Subset.refl _,by simp,Empty,Empty.elim,
    ⟨fun i => i.elim,fun i => i.elim⟩,fun _ _ i => i.elim,
    fun i => i.elim,fun i => i.elim,by simp⟩

lemma carry (h : Atlas X B R Z O M) (u : Place m l) :
    Atlas X B R (send u Z) (send u O) (send u M) := by
  obtain ⟨I,p,hp,hu,hz,hm,ha⟩ := h.plants
  refine ⟨sent_sub.mpr h.sub,?_,I,fun i => (p i).trans u,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro A hA
    obtain ⟨a,h₁,rfl⟩ := mem_image.mp hA
    rw [sent_support]
    exact ⟨(h.marks a h₁).1.map,map_subset_map.mpr (h.marks a h₁).2⟩
  · intro i x hx he
    rw [sent_support]
    intro hh
    obtain ⟨y,hy,hh⟩ := mem_map.mp hh
    exact hp.fresh i x hx he (u.injective hh ▸ hy)
  · intro i x hx he j y hy heq
    exact hp.single i x hx he j y hy (u.injective heq)
  · intro A hA i j he
    rw [← map_map,← map_map] at he
    exact hu A hA i j (map_injective _ he)
  · intro i x hx
    rw [sent_support]
    exact mem_map.mpr ⟨_,hz i x hx,rfl⟩
  · intro i A hA
    rw [← map_map]
    exact mem_image_of_mem _ (hm i A hA)
  intro e he
  obtain ⟨a,h₁,rfl⟩ := mem_image.mp he
  rcases ha _ h₁ with h'|⟨i,f,hf,rfl⟩
  · exact .inl (mem_image_of_mem _ h')
  exact .inr ⟨i,f,hf,(map_map _ _ _).symm⟩

lemma join (h : Atlas X B R Z O M) (g : Atlas X B R Y T N)
    (hs : support Z ∩ support Y ⊆ support O ∩ support T) (hd : Disjoint M N) :
    Atlas X B R (Z ∪ Y) (O ∪ T) (M ∪ N) := by
  obtain ⟨I,p,hp,hu,hz,hm,ha⟩ := h.plants
  obtain ⟨J,q,hq,hv,hy,hn,hb⟩ := g.plants
  have hl (i) (x) (hx : x ∈ support X) (he : x ∉ support B) : p i x ∉ support Y :=
    fun h' => hp.fresh i x hx he (mem_inter.mp (hs (mem_inter.mpr ⟨hz _ _ hx,h'⟩))).1
  have hr (i) (x) (hx : x ∈ support X) (he : x ∉ support B) : q i x ∉ support Z :=
    fun h' => hq.fresh i x hx he (mem_inter.mp (hs (mem_inter.mpr ⟨h',hy _ _ hx⟩))).2
  refine ⟨union_subset_union h.sub g.sub,?_,I ⊕ J,Sum.elim p q,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro A hA
    rcases mem_union.mp hA with h'|h'
    · exact ⟨(h.marks _ h').1,Subset.trans (h.marks _ h').2 (support_mono subset_union_left)⟩
    exact ⟨(g.marks _ h').1,Subset.trans (g.marks _ h').2 (support_mono subset_union_right)⟩
  · rintro (i|i) x hx he <;> rw [support,union_biUnion]
    · exact fun hh => hl i x hx he (support_mono g.sub ((mem_union.mp hh).resolve_left
        (hp.fresh _ _ hx he)))
    exact fun hh => hr i x hx he (support_mono h.sub ((mem_union.mp hh).resolve_right
      (hq.fresh _ _ hx he)))
  · rintro (i|i) x hx he (j|j) y hy' heq
    · exact congrArg _ (hp.single _ _ hx he _ _ hy' heq)
    · exact (hl i x hx he (heq.symm ▸ hy j y hy')).elim
    · exact (hr i x hx he (heq.symm ▸ hz j y hy')).elim
    exact congrArg _ (hq.single _ _ hx he _ _ hy' heq)
  · rintro A hA (i|i) (j|j) heq
    · exact congrArg _ (hu _ hA _ _ heq)
    · exact (disjoint_left.mp hd (hm i _ hA) (heq.symm ▸ hn j _ hA)).elim
    · exact (disjoint_left.mp hd (hm j _ hA) (heq ▸ hn i _ hA)).elim
    exact congrArg _ (hv _ hA _ _ heq)
  · rintro (i|i) x hx
    · exact support_mono subset_union_left (hz i x hx)
    exact support_mono subset_union_right (hy i x hx)
  · rintro (i|i) A hA
    · exact mem_union_left _ (hm i _ hA)
    exact mem_union_right _ (hn i _ hA)
  intro e he
  rcases mem_union.mp he with he|he
  · rcases ha _ he with h'|⟨i,h'⟩
    · exact .inl (mem_union_left _ h')
    exact .inr ⟨.inl i,h'⟩
  rcases hb _ he with h'|⟨i,h'⟩
  · exact .inl (mem_union_right _ h')
  exact .inr ⟨.inr i,h'⟩

lemma project (h : Atlas X B R Z O M) (hd : Drops X B R) {D : Family m}
    (hf : ¬Copy B (O \ D)) : ¬Copy X (Z \ D) := by
  obtain ⟨I,p,hp,hu,_,_,ha⟩ := h.plants
  rintro ⟨q,hq⟩
  apply hf
  apply hd.valid p _ ⟨fun i x hx h' hh => hp.fresh i x hx h' (support_mono sdiff_subset hh),
    hp.single⟩ hu q
  intro e he
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (hq _ he)
  exact (ha _ h₁).imp_left (fun hh => mem_sdiff.mpr ⟨hh,h₂⟩)

end Atlas
end
end Breakup

namespace Breakup
open Finset Blocks OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {m n k c d : ℕ} {F P Q : Hypergraph k}
variable {B R : Family F.order} {L : Pins P} {K : Pins Q} {g : ↥K.a ≃ ↥L.b}

structure Model (F : Hypergraph k) (B R : Family F.order) (L : Pins P) where
  old : Family P.order
  marks : Family P.order
  cover : Atlas F.edges.toFinset B R P.edges.toFinset old marks
  left : L.a ∈ old
  right : L.b ∈ old

namespace Model
variable (T : Model F B R L) (U : Model F B R K)
variable (W : Seam L K g n)

def Runs (S : Policy F) (odd : Bool) (c : ℕ) : Prop :=
  ∀ {m : ℕ} (p : Place P.order m), Cable S odd c (picture P p) (send p T.old)
    (L.a.map p) (L.b.map p)

def Dist : Prop := Disjoint (send W.left T.marks) (send W.right U.marks)

def combine (hd : T.Dist U W) : Model F B R W.outer where
  old := send W.left T.old ∪ send W.right U.old
  marks := send W.left T.marks ∪ send W.right U.marks
  cover := by
    change Atlas _ _ _ (picture P W.left ∪ picture Q W.right).toList.toFinset _ _
    rw [toList_toFinset]
    refine (T.cover.carry W.left).join (U.cover.carry W.right) ?_ hd
    apply Subset.trans (show support (picture P W.left) ∩ support (picture Q W.right) ⊆
      L.b.map W.left from W.cross (Function.Embedding.refl _))
    exact subset_inter (sub_support (mem_image_of_mem _ T.right)) (by
      rw [W.eq]; exact sub_support (mem_image_of_mem _ U.left))
  left := mem_union_left _ (mem_image_of_mem _ T.left)
  right := mem_union_right _ (mem_image_of_mem _ U.right)

lemma send_more {a b : ℕ} (p : Place n m) (u : Place a n) (v : Place b n)
    (X : Family a) (Y : Family b) :
    send p (send u X ∪ send v Y) = send (u.trans p) X ∪ send (v.trans p) Y := by
  simp only [send,image_union,image_image,Function.comp_def,map_map]

lemma run {S H G : Policy F} {o : Bool} (hd : T.Dist U W) (hl : T.Runs S o c) (hr : U.Runs H true d)
    (hj : ∀ {m : ℕ} (p : Place n m) {D : Family m},
      let X := send (W.left.trans p) T.old
      let Y := send (W.right.trans p) U.old
      Scoped X Y →
      S.ok X D (L.a.map (W.left.trans p)) (L.b.map (W.left.trans p)) →
      H.ok Y D (L.b.map (W.left.trans p)) (K.b.map (W.right.trans p)) →
      G.ok (X ∪ Y) D (L.a.map (W.left.trans p)) (K.b.map (W.right.trans p))) :
    (T.combine U W hd).Runs G (!o) (addFee o c d) := by
  intro m p
  change Place n m at p
  change Cable G _ _ (picture W.together p) (send p (send W.left T.old ∪ send W.right U.old))
    ((L.a.map W.left).map p) ((K.b.map W.right).map p)
  rw [W.images p,map_map,map_map,send_more]
  have hh : L.b.map (W.left.trans p) = K.a.map (W.right.trans p) := by
    rw [← map_map,← map_map,W.eq]
  have h1 := hl (W.left.trans p)
  have h2 := hr (W.right.trans p)
  rw [← hh] at h2
  have hsc : Scoped (send (W.left.trans p) T.old) (send (W.right.trans p) U.old) := by
    refine ⟨_,?_,.inr ⟨mem_image_of_mem _ T.right,?_⟩⟩
    · apply Subset.trans _ (W.cross p)
      exact inter_subset_inter (support_mono (sent_sub.mpr T.cover.sub))
        (support_mono (sent_sub.mpr U.cover.sub))
    rw [hh]
    exact mem_image_of_mem _ U.left
  exact series h1 h2 (hj p hsc) (W.common p)
    (mem_picture.mpr ⟨_,L.ha,rfl⟩) (mem_picture.mpr ⟨_,K.hb,rfl⟩)
    ((map_injective _).ne L.ne) (hh.symm ▸ (map_injective _).ne (Ne.symm K.ne))
    (mem_picture.mpr ⟨_,L.hb,rfl⟩)

def initial (L : Pins F) (h : B ⊆ F.edges.toFinset)
    (he : ∀ A ∈ R, A.Nonempty ∧ A ⊆ support B) (ha : L.a ∈ B) (hb : L.b ∈ B) :
    Model F B R L := ⟨B,R,Atlas.initial h he,ha,hb⟩

lemma begin_run {S : Policy F} (L : Pins F) (T : Model F B R L)
    (hs : ∀ {n : ℕ} (p : Place F.order n) (D : Family n),
      L.a.map p ∈ D ∨ L.b.map p ∈ D → S.ok (send p T.old) D (L.a.map p) (L.b.map p)) :
    T.Runs S true 0 := by
  intro n p
  constructor
  · intro D hd
    by_cases h : L.a.map p ∈ D ∨ L.b.map p ∈ D
    · simp [fee,h]
    simp only [fee,if_true,if_neg h,zero_add]
    apply card_pos.mpr
    by_contra hem
    apply hd
    refine ⟨p,fun e he => ?_⟩
    have hm : e.map p ∈ picture F p := mem_picture.mpr ⟨e,he,rfl⟩
    refine mem_sdiff.mpr ⟨hm,fun h' => ?_⟩
    apply hem
    refine ⟨e.map p,mem_inter.mpr ⟨mem_sdiff.mpr ⟨hm,?_⟩,h'⟩⟩
    simp only [mem_insert,mem_singleton]
    rintro (heq|heq)
    · exact h (.inl (heq ▸ h'))
    exact h (.inr (heq ▸ h'))
  · intro D h
    refine ⟨∅,by simp,?_⟩
    rw [union_empty]
    exact hs p D (h rfl)

end Model
end
end Breakup

namespace Breakup
open Finset Blocks OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {k n m r : ℕ} {F P Q : Hypergraph k} {X Y D : Family n} {a b i j : Edge n}

def Socket (r : ℕ) (X : Family n) (a i : Edge n) : Prop :=
  ∀ q : Edge n, q.card = r → q ⊆ a → ∀ e ∈ X, e ≠ a → q ⊆ e → q = i

lemma map_sub {W V : Edge m} {p : Fin m ↪ Fin n} (hh : W ⊆ V) :
    W.map p ⊆ V.map p := map_subset_map.mpr hh

lemma pullback {e : Edge m} {q : Edge n} {p : Fin m ↪ Fin n}
    (hs : q ⊆ e.map p) : ∃ w : Edge m, w.map p = q := by
  let w := e.filter (fun x => p x ∈ q)
  refine ⟨w,?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
    exact (mem_filter.mp hx).2
  intro hv
  obtain ⟨x,hx,rfl⟩ := mem_map.mp (hs hv)
  exact mem_map.mpr ⟨x,mem_filter.mpr ⟨hx,hv⟩,rfl⟩

lemma socket_map {e w : Edge m} {Z : Family m} (hp : Socket r Z e w)
    (p : Place m n) : Socket r (send p Z) (e.map p) (w.map p) := by
  intro q hq hs f hf hne hsub
  obtain ⟨t,rfl⟩ := pullback hs
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
  rw [card_map] at hq
  exact congrArg _ (hp _ hq (map_subset_map.mp hs) a ha
    (fun he => hne (he ▸ rfl)) (map_subset_map.mp hsub))

def Separate (r : ℕ) (X Y : Family n) : Prop :=
  ∀ q : Edge n, q.card = r → ∀ e ∈ X, e ∉ Y → q ⊆ e → ∀ f ∈ Y, f ∉ X → q ⊆ f → False

lemma split (hx : Socket r X a i) (hy : Socket r Y a j)
    (hs : support X ∩ support Y ⊆ a) (ha : a ∈ X) (hb : a ∈ Y) (hd : i ≠ j) :
    Separate r X Y := by
  intro q hq e he hn hs₁ f hf hm hs₂
  have hsub := Subset.trans (subset_inter (Subset.trans hs₁ (sub_support he))
    (Subset.trans hs₂ (sub_support hf))) hs
  exact hd ((hx _ hq hsub _ he (by rintro rfl; contradiction) hs₁).symm.trans
    (hy _ hq hsub _ hf (by rintro rfl; contradiction) hs₂))

lemma exchange (hs : Separate r X Y) : Separate r Y X :=
  fun q hq e he hn h₁ f hf hm h₂ => hs q hq f hf hm h₂ e he hn h₁

lemma socket_extend (hs : Separate r X Y) (ha : a ∈ X) (hn : a ∉ Y)
    (hx : Socket r X a i) : Socket r (X ∪ Y) a i := by
  intro q hq hsub e he hne he'
  apply hx q hq hsub e _ hne he'
  by_contra ho
  exact hs q hq a ha hn hsub e ((mem_union.mp he).resolve_left ho) ho he'

structure Care (F : Hypergraph k) (B : Family F.order) (r : ℕ) where
  ok : ∀ {n : ℕ}, Family n → Family n → Prop
  free : ∀ {n : ℕ} {X D : Family n}, ok X D → ¬Copy B (X \ D)
  mono : ∀ {n : ℕ} {X D E : Family n}, ok X D → D ⊆ E → ok X E
  calm : ∀ {n : ℕ}, Family n → Family n → Edge n → Prop
  grow : ∀ {n : ℕ} {X D E : Family n} {a : Edge n}, calm X D a → D ⊆ E → calm X E a
  join : ∀ {n : ℕ} {X Y D : Family n}, Scoped X Y → Separate r X Y → ok X D → ok Y D →
    (∀ j ∈ X ∩ Y, calm X D j ∧ calm Y D j) →
    ok (X ∪ Y) D ∧ (∀ e ∈ X, calm X D e → calm (X ∪ Y) D e) ∧
      (∀ e ∈ Y, calm Y D e → calm (X ∪ Y) D e)

variable {B R : Family F.order} {L : Pins P} {K : Pins Q} {g : ↥K.a ≃ ↥L.b}

def Care.rule (S : Care F B r) : Policy F where
  ok X D a b := S.ok X D ∧ S.calm X D a ∧ S.calm X D b
  mono h hs := ⟨S.mono h.1 hs,S.grow h.2.1 hs,S.grow h.2.2 hs⟩

structure Ends (r : ℕ) (T : Model F B R L) where
  i : Edge P.order
  j : Edge P.order
  ia : i ⊆ L.a
  jb : j ⊆ L.b
  left : Socket r T.old L.a i
  right : Socket r T.old L.b j
  first : 0 < i.card ∧ i.card < k
  last : 0 < j.card ∧ j.card < k
  head : L.a ∩ L.b ⊆ i
  tail : L.a ∩ L.b ⊆ j

namespace Ends
variable {T : Model F B R L} {U : Model F B R K} {S : Care F B r}
variable (A : Ends r T) (H : Ends r U) (W : Seam L K g n)

lemma sep (hd : A.j.map W.left ≠ H.i.map W.right) (p : Place n m) :
    Separate r (send (W.left.trans p) T.old) (send (W.right.trans p) U.old) := by
  have he : L.b.map (W.left.trans p) = K.a.map (W.right.trans p) := by
    rw [← map_map,← map_map,W.eq]
  have hx := socket_map A.right (W.left.trans p)
  have hy := socket_map H.left (W.right.trans p)
  rw [← he] at hy
  apply Breakup.split hx hy _ (mem_image_of_mem _ T.right) (he.symm ▸ mem_image_of_mem _ U.left)
  · rw [← map_map,← map_map]
    exact (map_injective _).ne hd
  apply Subset.trans _ (W.cross p)
  exact inter_subset_inter (support_mono (sent_sub.mpr T.cover.sub))
    (support_mono (sent_sub.mpr U.cover.sub))

lemma tail_sub : W.outer.a ∩ W.outer.b ⊆ (K.a ∩ K.b).map W.right := by
  intro x hx
  obtain ⟨hl,hr⟩ := mem_inter.mp hx
  obtain ⟨u,_,rfl⟩ := mem_map.mp hl
  obtain ⟨v,hv,h₁⟩ := mem_map.mp hr
  obtain ⟨hv',_⟩ := (W.meet u v).mp h₁.symm
  exact mem_map.mpr ⟨v,mem_inter.mpr ⟨hv',hv⟩,h₁⟩

lemma common (p : Place n m) :
    send (W.left.trans p) T.old ∩ send (W.right.trans p) U.old ⊆ {L.b.map (W.left.trans p)} :=
  Subset.trans (inter_subset_inter (sent_sub.mpr T.cover.sub) (sent_sub.mpr U.cover.sub)) (W.common p)

def next (hd : A.j.map W.left ≠ H.i.map W.right) (ht : T.Dist U W) : Ends r (T.combine U W ht) := by
  have hs : Separate r (send W.left T.old) (send W.right U.old) :=
    A.sep H W hd (Function.Embedding.refl _)
  have he : send W.left T.old ∩ send W.right U.old ⊆ {L.b.map W.left} :=
    common (T := T) (U := U) W (Function.Embedding.refl _)
  have ha : L.a.map W.left ∈ send W.left T.old := mem_image_of_mem _ T.left
  have hb : K.b.map W.right ∈ send W.right U.old := mem_image_of_mem _ U.right
  have ha' : L.a.map W.left ∉ send W.right U.old := fun ha' =>
    L.ne (map_injective _ (mem_singleton.mp (he (mem_inter.mpr ⟨ha,ha'⟩))))
  have hb' : K.b.map W.right ∉ send W.left T.old := fun hb' =>
    K.ne (map_injective _ (W.eq.symm.trans (mem_singleton.mp (he (mem_inter.mpr ⟨hb',hb⟩))).symm))
  refine ⟨A.i.map W.left,H.j.map W.right,map_sub A.ia,map_sub H.jb,
    socket_extend hs ha ha' (socket_map A.left W.left),?_,by rw [card_map]; exact A.first,
    by rw [card_map]; exact H.last,Subset.trans W.outer_sub (map_sub A.head),
    Subset.trans (tail_sub W) (map_sub H.tail)⟩
  change Socket r (send W.left T.old ∪ send W.right U.old) (K.b.map W.right) (H.j.map W.right)
  rw [union_comm]
  exact socket_extend (exchange hs) hb hb' (socket_map H.right W.right)

lemma step {o : Bool} {c d : ℕ} (hd : A.j.map W.left ≠ H.i.map W.right) (ht : T.Dist U W)
    (hl : T.Runs S.rule o c) (hr : U.Runs S.rule true d) :
    (T.combine U W ht).Runs S.rule (!o) (addFee o c d) := by
  apply T.run U W ht hl hr
  intro m p D X Y hs hx hy
  have h := S.join hs (A.sep H W hd p) hx.1 hy.1 (by
    intro j hj
    rw [mem_singleton.mp (common (T := T) (U := U) W p hj)]
    exact ⟨hx.2.2,hy.2.1⟩)
  exact ⟨h.1,h.2.1 _ (mem_image_of_mem _ T.left) hx.2.1,
    h.2.2 _ (mem_image_of_mem _ U.right) hy.2.2⟩

end Ends
end
end Breakup

namespace Breakup
open Finset Blocks
open scoped Classical
noncomputable section
variable {n m : ℕ} {e f U : Edge n} {M : Family n}

def Turns (e : Edge n) (p : Equiv.Perm (Fin n)) :=
  e.map p.toEmbedding = e ∧
  ∀ V ⊆ e, V.Nonempty → V.card < e.card → V.map p.toEmbedding ≠ V

lemma wheel {x y z : Fin n} (hx : x ∈ e) (hy : y ∈ e) (hz : z ∈ e)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ∃ p, Turns e p ∧ p x = y ∧ p y = z := by
  let l := (e \ {x,y,z}).toList
  let w := x :: y :: z :: l
  have hw : w.Nodup := by simp [w,l,hxy,hxz,hyz,nodup_toList]
  have mem (t) : t ∈ w ↔ t ∈ e := by
    simp only [w,l,List.mem_cons,mem_toList,mem_sdiff,mem_insert,mem_singleton]
    grind
  let p := w.formPerm
  have hp : e.map p.toEmbedding = e := by
    apply eq_of_subset_of_card_le _ (by rw [card_map])
    intro v hv
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hv
    exact (mem _).mp (List.formPerm_apply_mem_of_mem ((mem _).mpr ht))
  refine ⟨p,⟨hp,?_⟩,List.formPerm_apply_head _ _ _ hw,
    List.formPerm_apply_lt_getElem w hw 1 (by simp [w])⟩
  intro V hs hn hc he
  have step (u) : p u ∈ V ↔ u ∈ V := by
    calc
      _ ↔ p.toEmbedding u ∈ V.map p.toEmbedding := by rw [he]; rfl
      _ ↔ _ := mem_map' _
  have chain (i : ℕ) : (p^i) x ∈ V ↔ x ∈ V := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ',Equiv.Perm.mul_apply,step,ih]
  have all (t) (ht : t ∈ e) : t ∈ V ↔ x ∈ V := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ((mem t).mpr ht)
    have hh := chain i
    have heq : (p^i) x = w[i] := by
      have hv := List.formPerm_pow_apply_head x (y :: z :: l) hw i
      simp only [Nat.mod_eq_of_lt (show i < (x :: y :: z :: l).length from hi)] at hv
      exact hv
    rwa [heq] at hh
  obtain ⟨t,ht⟩ := hn
  exact hc.not_ge (card_le_card (fun u hu => (all u hu).mpr ((all t (hs ht)).mp ht)))

structure Port (M : Family n) (e : Edge n) : Prop where
  bound : ∀ A ∈ M, A ⊆ e → 2 ≤ A.card ∧ A.card < e.card
  nested : ∀ A ∈ M, A ⊆ e → ∀ B ∈ M, B ⊆ e → A ⊆ B ∨ B ⊆ A

def Room (M : Family n) (e f : Edge n) :=
  2 ≤ (e \ f).card ∨ ∀ A ∈ M, A ⊆ e → 2 ≤ (A ∩ f).card

lemma Port.min {k : ℕ} (h : Port M e) (hroom : Room M e f) (hk : 3 ≤ k)
    (he : e.card = k) :
    ∃ K ⊆ e, 2 ≤ K.card ∧ (∀ A ∈ M, A ⊆ e → K ⊆ A) ∧
      (2 ≤ (e \ f).card ∨ 2 ≤ (K ∩ f).card) := by
  let W := M.filter fun A => A ⊆ e
  by_cases hn : W.Nonempty
  · obtain ⟨K,hm,hmin⟩ := exists_min_image W card hn
    obtain ⟨hm,hs⟩ := mem_filter.mp hm
    refine ⟨K,hs,(h.bound _ hm hs).1,?_,hroom.imp_right (fun hh => hh K hm hs)⟩
    intro A ha ha'
    exact (h.nested _ hm hs _ ha ha').elim id fun h' =>
      (eq_of_subset_of_card_le h' (hmin _ (mem_filter.mpr ⟨ha,ha'⟩))).symm.subset
  refine ⟨e,Subset.refl _,by omega,fun _ h₁ h₂ => (hn ⟨_,mem_filter.mpr ⟨h₁,h₂⟩⟩).elim,?_⟩
  have := card_sdiff_add_card_inter e f
  omega

def Reflect (M : Family n) (e f : Edge n) (p : Equiv.Perm (Fin n)) :=
  Turns e p ∧ ∀ A ∈ M, A ⊆ e → (¬ A.map p.toEmbedding ⊆ f) ∧ (¬ A ⊆ f.map p.toEmbedding)

lemma reflect (h : Port M e) (hroom : Room M e f) (hk : 3 ≤ e.card) (hn : ¬e ⊆ f) :
    ∃ p, Reflect M e f p := by
  obtain ⟨K,hs,hc,hK,ha⟩ := h.min hroom hk rfl
  have enough (p) (hp : Turns e p) {x y : Fin n} (hx : x ∈ K) (hy : y ∈ K)
      (h₁ : p x ∉ f) (h₂ : p.symm y ∉ f) : Reflect M e f p := by
    refine ⟨hp,?_⟩
    intro A hm hA
    have ht := hK A hm hA
    refine ⟨fun hh => h₁ (hh (mem_map.mpr ⟨x,ht hx,rfl⟩)),fun hh => h₂ ?_⟩
    obtain ⟨z,hz,heq⟩ := mem_map.mp (hh (ht hy))
    rw [← heq]
    simpa using hz
  by_cases hi : 2 ≤ (K ∩ f).card
  · obtain ⟨x,hx,z,hz,hxz⟩ := one_lt_card.mp hi
    obtain ⟨y,hy,hy'⟩ := not_subset.mp hn
    obtain ⟨hx,hx'⟩ := mem_inter.mp hx
    obtain ⟨hz,hz'⟩ := mem_inter.mp hz
    obtain ⟨p,hp,h₁,h₂⟩ := wheel (hs hx) hy (hs hz)
      (by rintro rfl; contradiction) (by rintro rfl; contradiction) hxz
    exact ⟨p,enough p hp hx hz (by rwa [h₁]) (by rwa [← h₂,p.symm_apply_apply])⟩
  obtain ⟨x,hx,z,hz,hxz⟩ := one_lt_card.mp (ha.resolve_right hi)
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
  by_cases hmid : ∃ y ∈ K, y ≠ x ∧ y ≠ z
  · obtain ⟨y,hy,hyx,hyz⟩ := hmid
    obtain ⟨p,hp,h₁,h₂⟩ := wheel hx (hs hy) hz hyx.symm hyz hxz
    exact ⟨p,enough p hp hy hy (by rwa [h₂]) (by rwa [← h₁,p.symm_apply_apply])⟩
  have he : K = {x,z} := eq_of_subset_of_card_le (by
    intro y hy
    by_contra hh
    simp only [mem_insert,mem_singleton,not_or] at hh
    exact hmid ⟨y,hy,hh⟩) (by rw [card_pair hxz]; exact hc)
  obtain ⟨y,hy,hy'⟩ := not_subset.mp (show ¬e ⊆ {x,z} by
    intro h
    have := card_le_card h
    rw [card_pair hxz] at this
    omega)
  simp only [mem_insert,mem_singleton,not_or] at hy'
  obtain ⟨p,hp,h₁,_⟩ := wheel hx hz hy hxz (Ne.symm hy'.2) (Ne.symm hy'.1)
  exact ⟨p,enough p hp (x := x) (y := z) (by simp [he]) (by simp [he])
    (by rwa [h₁]) (by rwa [← h₁,p.symm_apply_apply])⟩

end
end Breakup

namespace Breakup
open Finset Blocks OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {m n r k c d : ℕ} {F P Q : Hypergraph k}
variable {B R : Family F.order} {L : Pins P} {K : Pins Q} {g : ↥K.a ≃ ↥L.b}
variable {T : Model F B R L} {U : Model F B R K} {S : Care F B r}

def reverse (L : Pins P) : Pins P := ⟨L.b,L.a,L.hb,L.ha,L.ne.symm⟩
def Model.flip (T : Model F B R L) : Model F B R (reverse L) :=
  ⟨T.old,T.marks,T.cover,T.right,T.left⟩
def Ends.flip (A : Ends r T) : Ends r T.flip :=
  ⟨A.j,A.i,A.jb,A.ia,A.right,A.left,A.last,A.first,
    (inter_comm _ _).subset.trans A.tail,(inter_comm _ _).subset.trans A.head⟩

lemma Model.flip_runs (hl : T.Runs S.rule true c) : T.flip.Runs S.rule true c := by
  intro m p
  have h := hl p
  constructor
  · intro D hd
    simpa only [reverse,fee,if_true,inside,or_comm,Finset.pair_comm] using h.lower D hd
  intro D hd
  obtain ⟨A,hA,hA'⟩ := h.upper D (fun h => (hd h).symm)
  exact ⟨A,by simpa only [reverse,fee,if_true,or_comm] using hA,hA'.1,hA'.2.2,hA'.2.1⟩

lemma aim_at (L : Pins P) (K : Pins Q) (p : Place Q.order P.order) (hp : K.a.map p = L.b) :
    ∃ g : ↥K.a ≃ ↥L.b, ∀ e ⊆ K.a,
      e.map (sew (L := L) (R := K) g).right =
        (e.map p).map (sew (L := L) (R := K) g).left := by
  let f : ↥K.a → ↥L.b := fun x => ⟨p x.val,by
    rw [← hp]
    exact mem_map.mpr ⟨_,x.property,rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x y h => Subtype.ext (p.injective (congrArg Subtype.val h)),?_⟩
    rintro ⟨y,hy⟩
    rw [← hp] at hy
    obtain ⟨x,hx,he⟩ := mem_map.mp hy
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  let g := Equiv.ofBijective f hf
  let C := sew (L := L) (R := K) g
  refine ⟨g,fun e he => ?_⟩
  rw [map_map,map_eq_image,map_eq_image]
  apply image_congr
  intro x hx
  exact ((C.meet (p x) x).mpr ⟨he hx,rfl⟩).symm

lemma Port.push {M : Family n} {e : Edge n} {N : Family m} {p : Place n m} (h : Port M e)
    (hs : ∀ A ∈ N, A ⊆ e.map p → A ∈ send p M) : Port N (e.map p) := by
  constructor
  · intro A hA ha
    obtain ⟨V,hV,rfl⟩ := mem_image.mp (hs _ hA ha)
    rw [card_map,card_map]
    exact h.bound _ hV (map_subset_map.mp ha)
  intro A hA ha B hB hb
  obtain ⟨V,hV,rfl⟩ := mem_image.mp (hs _ hA ha)
  obtain ⟨W,hW,rfl⟩ := mem_image.mp (hs _ hB hb)
  exact (h.nested _ hV (map_subset_map.mp ha) _ hW (map_subset_map.mp hb)).imp
    map_sub map_sub

namespace Model
variable (T U) (W : Seam L K g n)
def Stops : Prop :=
  (∀ e ∈ T.marks, ¬ e.map W.left ⊆ K.b.map W.right) ∧
  (∀ e ∈ U.marks, ¬ e.map W.right ⊆ L.a.map W.left)

lemma keeps (ht : T.Dist U W) (hs : T.Stops U W) :
    (∀ e ∈ (T.combine U W ht).marks, e ⊆ W.outer.a → e ∈ send W.left T.marks) ∧
    (∀ e ∈ (T.combine U W ht).marks, e ⊆ W.outer.b → e ∈ send W.right U.marks) := by
  constructor
  · intro e he he'
    apply (mem_union.mp he).resolve_right
    rintro hh
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hh
    exact hs.2 a ha he'
  intro e he he'
  apply (mem_union.mp he).resolve_left
  rintro hh
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hh
  exact hs.1 a ha he'

lemma ports (ht : T.Dist U W) (hs : T.Stops U W)
    (hl : Port T.marks L.a) (hr : Port U.marks K.b) :
    Port (T.combine U W ht).marks W.outer.a ∧ Port (T.combine U W ht).marks W.outer.b :=
  ⟨hl.push (T.keeps U W ht hs).1,hr.push (T.keeps U W ht hs).2⟩

end Model

lemma right_sub (W : Seam L K g n) {e : Edge Q.order} {f : Edge P.order}
    (h : e.map W.right ⊆ f.map W.left) : e ⊆ K.a := by
  intro x hx
  obtain ⟨y,_,hy⟩ := mem_map.mp (h (mem_map.mpr ⟨x,hx,rfl⟩))
  exact ((W.meet y x).mp hy).choose

lemma left_sub (W : Seam L K g n) {e : Edge P.order} {f : Edge Q.order}
    (h : e.map W.left ⊆ f.map W.right) : e ⊆ L.b := by
  intro x hx
  obtain ⟨y,_,hy⟩ := mem_map.mp (h (mem_map.mpr ⟨x,hx,rfl⟩))
  obtain ⟨a,h⟩ := (W.meet x y).mp hy.symm
  exact h ▸ (g ⟨y,a⟩).property

end
end Breakup

namespace Breakup
open Finset Blocks OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {m n r k c d : ℕ} {F P Q : Hypergraph k}
variable {B R : Family F.order} {L : Pins P} {K : Pins Q} {g : ↥K.a ≃ ↥L.b}
variable {T : Model F B R L} {U : Model F B R K} {S : Care F B r}

def Trimmed (A : Ends r T) (H : Ends r U) (W : Seam L K g n) :=
  A.j.map W.left ≠ H.i.map W.right ∧ T.Dist U W ∧ T.Stops U W

lemma mirror (hk : 3 ≤ k) (A : Ends r T) (H : Ends r U)
    (hr : Room U.marks K.a K.b) (hp : Port U.marks K.a)
    (u : Place Q.order P.order) (he : K.a.map u = L.b) (hh : H.i.map u = A.j)
    (hs : L.a ∩ L.b ⊆ K.b.map u)
    (hm : ∀ V ∈ T.marks, V ⊆ L.b → V ∈ send u U.marks) :
    ∃ g : ↥K.a ≃ ↥L.b, let W := sew (L := L) (R := K) g
      Trimmed A H W ∧ (L.a ∩ L.b = (K.a ∩ K.b).map u → 0 < (L.a ∩ L.b).card →
        (W.outer.a ∩ W.outer.b).card < (L.a ∩ L.b).card) := by
  have hn : ¬ K.a ⊆ K.b := fun ha => K.ne (eq_of_subset_of_card_le ha
    (by rw [Q.uniform _ K.ha,Q.uniform _ K.hb]))
  obtain ⟨p,hp',hmv⟩ := reflect hp hr (by rwa [Q.uniform _ K.ha]) hn
  have hh' : K.a.map (p.toEmbedding.trans u) = L.b := by rw [← map_map,hp'.1,he]
  obtain ⟨g,hg⟩ := aim_at L K _ hh'
  let W := sew (L := L) (R := K) g
  have move (V) (hV : V ⊆ K.a) :
      V.map W.right = ((V.map p.toEmbedding).map u).map W.left := by rw [map_map p.toEmbedding u]; exact hg V hV
  have left (V) (hV : V ∈ T.marks) (ha : V ⊆ L.b) :
      ∃ D ∈ U.marks, D ⊆ K.a ∧ D.map u = V := by
    obtain ⟨D,hd,rfl⟩ := mem_image.mp (hm V hV ha)
    rw [← he] at ha
    exact ⟨D,hd,map_subset_map.mp ha,rfl⟩
  have cross (V) (ha : V ⊆ K.a) (hx : V.map W.right ⊆ L.a.map W.left) :
      V.map p.toEmbedding ⊆ K.b := by
    have hz := right_sub W hx
    rw [move _ ha] at hx
    have h₁ := map_subset_map.mp hx
    have h₂ : (V.map p.toEmbedding).map u ⊆ L.b := by
      rw [← he]; exact map_sub (Subset.trans (map_sub ha) hp'.1.subset)
    exact map_subset_map.mp (Subset.trans (subset_inter h₁ h₂) hs)
  refine ⟨g,⟨?_,?_,?_,?_⟩,?_⟩
  · intro h
    rw [move _ H.ia,← hh] at h
    exact hp'.2 _ H.ia (card_pos.mp H.first.1) (by rw [Q.uniform _ K.ha]; exact H.first.2)
      (map_injective _ (map_injective _ h.symm))
  · rw [Model.Dist,disjoint_left]
    intro a ha hb
    obtain ⟨e,he',rfl⟩ := mem_image.mp ha
    obtain ⟨f,hf,heq⟩ := mem_image.mp hb
    have hf' := right_sub W heq.subset
    obtain ⟨D,hd,hd',rfl⟩ := left _ he' (left_sub W heq.symm.subset)
    rw [move _ hf'] at heq
    have heq' := map_injective _ (map_injective _ heq)
    have hc : f.card = D.card := by rw [← heq',card_map]
    have hfd := (hp.nested _ hf hf' _ hd hd').elim
      (fun h => eq_of_subset_of_card_le h hc.ge)
      (fun h => (eq_of_subset_of_card_le h hc.le).symm)
    exact hp'.2 _ hf' (card_pos.mp (by have := (hp.bound _ hf hf').1; omega))
      (hp.bound _ hf hf').2 (heq'.trans hfd.symm)
  · intro e he' h
    obtain ⟨D,hd,hd',rfl⟩ := left _ he' (left_sub W h)
    have hx : (D.map u).map W.left ⊆ (K.a ∩ K.b).map W.right := by
      rw [map_inter,← W.eq,← he]
      exact subset_inter (map_sub (map_sub hd')) h
    rw [move _ inter_subset_left] at hx
    exact (hmv D hd hd').2 (Subset.trans (map_subset_map.mp (map_subset_map.mp hx))
      (map_sub inter_subset_right))
  · intro e he' h
    exact (hmv e he' (right_sub W h)).1 (cross e (right_sub W h) h)
  intro heq hpos
  have hle : (W.outer.a ∩ W.outer.b).card ≤ ((K.a ∩ K.b).map W.right).card :=
    card_le_card (Ends.tail_sub W)
  rw [heq,card_map] at hpos ⊢
  by_contra! h
  have he' := eq_of_subset_of_card_le (Ends.tail_sub W) (by rw [card_map]; exact h)
  have hv' : (K.a ∩ K.b).map W.right ⊆ L.a.map W.left := by
    rw [← he']; exact inter_subset_left
  have hs' := cross _ inter_subset_left hv'
  have hsub := subset_inter (Subset.trans (map_sub (p := p.toEmbedding)
    (show K.a ∩ K.b ⊆ K.a from inter_subset_left)) hp'.1.subset) hs'
  exact hp'.2 _ inter_subset_left (card_pos.mp hpos) (by rw [Q.uniform _ K.ha]; exact Seam.small K)
    (eq_of_subset_of_card_le hsub (by rw [card_map]))

end
end Breakup

namespace Breakup
open Finset Blocks OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {r k c : ℕ} {F P : Hypergraph k} {B R : Family F.order} {L : Pins P}
variable {T : Model F B R L} {S : Care F B r}

def Built (S : Care F B r) (R : Family F.order) : Prop :=
  ∃ (Q : Hypergraph k) (K : Pins Q) (U : Model F B R K) (_ : Ends r U) (d : ℕ),
    Disjoint K.a K.b ∧ U.Runs S.rule true d ∧ Port U.marks K.a ∧ Port U.marks K.b

lemma roomy (h : (L.a ∩ L.b).card + 1 < k) :
    Room T.marks L.a L.b ∧ Room T.marks L.b L.a := by
  have ha := card_sdiff_add_card_inter L.a L.b
  have hb := card_sdiff_add_card_inter L.b L.a
  rw [P.uniform _ L.ha] at ha
  rw [P.uniform _ L.hb,inter_comm] at hb
  exact ⟨Or.inl (by omega),Or.inl (by omega)⟩

lemma straighten {P : Hypergraph k} {L : Pins P} {T : Model F B R L} {c : ℕ} (hk : 3 ≤ k) (A : Ends r T) (hr : T.Runs S.rule true c)
    (ha : Port T.marks L.a) (hb : Port T.marks L.b)
    (hm : Room T.marks L.a L.b ∧ Room T.marks L.b L.a) :
    Built S R := by
  by_cases h : Disjoint L.a L.b
  · exact ⟨P,L,T,A,c,h,hr,ha,hb⟩
  have hp : 0 < (L.a ∩ L.b).card := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp h)
  obtain ⟨g,⟨hd,ht,hs⟩,hdec⟩ := mirror hk A A.flip hm.2 hb (Function.Embedding.refl _)
    (by simp [reverse]) (by simp [Ends.flip]) (by simpa [reverse] using
      (show L.a ∩ L.b ⊆ L.a from inter_subset_left)) (fun _ he _ => by simpa [send,Model.flip] using he)
  let W := sew (L := L) (R := reverse L) g
  let C := T.combine T.flip W ht
  let E := A.next A.flip W hd ht
  have hc : C.Runs S.rule false (addFee true c c) := A.step A.flip W hd ht hr (Model.flip_runs hr)
  have hshort : (W.outer.a ∩ W.outer.b).card < (L.a ∩ L.b).card :=
    hdec (by simp [reverse,inter_comm]) hp
  have hh : W.outer.a ∩ W.outer.b ⊆ L.b.map W.right :=
    Subset.trans (Ends.tail_sub W) (map_sub (show (reverse L).a ∩ (reverse L).b ⊆ L.b from inter_subset_left))
  obtain ⟨q,⟨hd',ht',hs'⟩,_⟩ := mirror hk E A hm.1 ha W.right rfl rfl hh
    (T.keeps T.flip W ht hs).2
  let V := sew (L := W.outer) (R := L) q
  have he : (V.outer.a ∩ V.outer.b).card < (L.a ∩ L.b).card := V.size.trans_lt hshort
  have hroom := roomy (T := C.combine T V ht') (by have := Seam.small L; omega)
  have hports := C.ports T V ht' hs' (T.ports T.flip W ht hs ha ha).1 hb
  exact straighten hk (E.next A V hd' ht') (E.step A V hd' ht' hc hr)
    hports.1 hports.2 hroom
termination_by (L.a ∩ L.b).card

end
end Breakup

namespace Breakup
open Finset Blocks OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {r k c : ℕ} {F P Q : Hypergraph k} {B R : Family F.order} {L : Pins P} {K : Pins Q}
variable {T : Model F B R L} {U : Model F B R K} {S : Care F B r}

def EmptyEnd (M : Family k) (a : Edge k) := ∀ e ∈ M, ¬ e ⊆ a

lemma exit_seam (A : Ends r T) (H : Ends r U) (hn : EmptyEnd U.marks K.a)
    (x : Fin P.order) (hx : x ∈ A.j) (hm : ∀ e ∈ T.marks, e ⊆ L.b → x ∈ e) :
    ∃ g : ↥K.a ≃ ↥L.b, let W := sew (L := L) (R := K) g
      Trimmed A H W ∧ (x ∈ L.a → (W.outer.a ∩ W.outer.b).card < (L.a ∩ L.b).card) := by
  obtain ⟨y,hy,hy'⟩ := not_subset.mp (show ¬K.a ⊆ H.i by
    intro hs
    have := card_le_card hs
    rw [Q.uniform _ K.ha] at this
    exact H.first.2.not_ge this)
  have hyb : y ∉ K.b := fun h => hy' (H.head (mem_inter.mpr ⟨hy,h⟩))
  let f := Seam.bridge L K
  let v : ↥K.a := ⟨y,hy⟩
  let w : ↥L.b := ⟨x,A.jb hx⟩
  let g := f.trans (Equiv.swap (f v) w)
  let W := sew (L := L) (R := K) g
  have he : g v = w := Equiv.swap_apply_left _ _
  have he' : W.left x = W.right y := (W.meet x y).mpr ⟨hy,congrArg Subtype.val he⟩
  have hits {a : Edge P.order} {b : Edge Q.order} (ha : x ∈ a) (hb : y ∉ b)
      (h : a.map W.left ⊆ b.map W.right) : False := by
    obtain ⟨z,hz,hz'⟩ := mem_map.mp (h (mem_map.mpr ⟨x,ha,rfl⟩))
    exact hb (W.right.injective (hz'.trans he') ▸ hz)
  refine ⟨g,⟨fun hh => hits hx hy' hh.subset,?_,?_,?_⟩,fun h => W.fewer (x := w) (y := v) h hyb he⟩
  · rw [Model.Dist,disjoint_left]
    intro a ha hb
    obtain ⟨e,_,rfl⟩ := mem_image.mp ha
    obtain ⟨f,hf,hf'⟩ := mem_image.mp hb
    exact hn _ hf (right_sub W hf'.subset)
  · exact fun e he hh => hits (hm e he (left_sub W hh)) hyb hh
  exact fun e he hh => hn e he (right_sub W hh)

lemma narrow (hk : 3 ≤ k) (A : Ends r T) (hr : T.Runs S.rule true c)
    (ha : Port T.marks L.a) (hb : Port T.marks L.b)
    (hs : ∀ V ∈ T.marks, ∀ U ∈ T.marks, V ⊆ U ∨ U ⊆ V)
    (hm : ¬Room T.marks L.b L.a) : Built S R := by
  unfold Room at hm
  push Not at hm
  obtain ⟨hl,V,hv,hv',hvc⟩ := hm
  have hn : EmptyEnd T.marks L.a := by
    intro U hu hu'
    have hlt := (ha.bound U hu hu').1
    have hlt' := (hb.bound V hv hv').1
    rcases hs V hv U hu with h|h
    · have hc := card_le_card (show V ⊆ V ∩ L.a from subset_inter (Subset.refl _) (Subset.trans h hu'))
      omega
    have hc := card_le_card (show U ⊆ V ∩ L.a from subset_inter h hu')
    omega
  let Z := T.marks.filter fun e => e ⊆ L.b
  obtain ⟨E,he,hmin⟩ := exists_min_image Z card ⟨V,mem_filter.mpr ⟨hv,hv'⟩⟩
  obtain ⟨he,he'⟩ := mem_filter.mp he
  have hc := (hb.bound E he he').1
  have hc' := card_le_card (show E \ L.a ⊆ L.b \ L.a from sdiff_subset_sdiff he' (Subset.refl _))
  have hc'' := card_sdiff_add_card_inter E L.a
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (E ∩ L.a).card by omega)
  obtain ⟨hx,hxa⟩ := mem_inter.mp hx
  have hmx (e) (h : e ∈ T.marks) (h' : e ⊆ L.b) : x ∈ e := by
    rcases hs _ he _ h with h₁|h₁
    · exact h₁ hx
    rwa [eq_of_subset_of_card_le h₁ (hmin _ (mem_filter.mpr ⟨h,h'⟩))]
  have hxj := A.tail (mem_inter.mpr ⟨hxa,he' hx⟩)
  obtain ⟨g,⟨hd,ht,hs'⟩,hdec⟩ := exit_seam A A hn x hxj hmx
  let W := sew (L := L) (R := L) g
  let C := T.combine T W ht
  let H := A.next A W hd ht
  have hc : C.Runs S.rule false (addFee true c c) := A.step A W hd ht hr hr
  have hh : ∀ e ∈ C.marks, e ⊆ W.outer.b → W.right x ∈ e := by
    intro e hem hem'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ((T.keeps T W ht hs').2 e hem hem')
    exact mem_map.mpr ⟨_,hmx _ hu (map_subset_map.mp hem'),rfl⟩
  obtain ⟨q,⟨hd',ht',hs''⟩,_⟩ := exit_seam H A hn (W.right x) (mem_map.mpr ⟨_,hxj,rfl⟩) hh
  let J := sew (L := W.outer) (R := L) q
  have hle : (J.outer.a ∩ J.outer.b).card < (L.a ∩ L.b).card := J.size.trans_lt (hdec hxa)
  have hroom := roomy (T := C.combine T J ht') (by have := Seam.small L; omega)
  have hports := C.ports T J ht' hs'' (T.ports T W ht hs' ha hb).1 hb
  exact straighten hk (H.next A J hd' ht') (H.step A J hd' ht' hc hr) hports.1 hports.2 hroom

lemma standard (hk : 3 ≤ k) (A : Ends r T) (hr : T.Runs S.rule true c)
    (ha : Port T.marks L.a) (hb : Port T.marks L.b)
    (hs : ∀ V ∈ T.marks, ∀ U ∈ T.marks, V ⊆ U ∨ U ⊆ V) : Built S R := by
  by_cases h : Room T.marks L.a L.b
  · by_cases h' : Room T.marks L.b L.a
    · exact straighten hk A hr ha hb ⟨h,h'⟩
    exact narrow hk A hr ha hb hs h'
  exact narrow hk A.flip (Model.flip_runs hr) hb ha hs h

end
end Breakup

namespace Breakup
open Finset Blocks OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {n r k c : ℕ} {F P : Hypergraph k} {B R : Family F.order} {L : Pins P}
variable {T : Model F B R L} {S : Care F B r}

lemma pick_marks {M : Family n} {e : Edge n} (hp : Port M e) (hc : 3 ≤ e.card) :
    ∃ x ∈ e, ∃ y ∈ e, ∃ z ∈ e, x ≠ y ∧
      ∀ A ∈ M, A ⊆ e → x ∈ A ∧ y ∈ A ∧ z ∉ A := by
  obtain ⟨K,hs,hm,hk,_⟩ := hp.min (f := ∅) (Or.inl (by simp; omega)) hc rfl
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hm
  let W := M.filter fun A => A ⊆ e
  by_cases hn : W.Nonempty
  · obtain ⟨A,ha,hmax⟩ := exists_max_image W card hn
    obtain ⟨ha,hA⟩ := mem_filter.mp ha
    obtain ⟨z,hz,hz'⟩ := not_subset.mp (show ¬e ⊆ A from
      fun h => (hp.bound _ ha hA).2.not_ge (card_le_card h))
    refine ⟨x,hs hx,y,hs hy,z,hz,hxy,?_⟩
    intro V hv hv'
    have hsub := (hp.nested _ hv hv' _ ha hA).elim id (fun h =>
      (eq_of_subset_of_card_le h (hmax _ (mem_filter.mpr ⟨hv,hv'⟩))).symm.subset)
    exact ⟨hk _ hv hv' hx,hk _ hv hv' hy,fun h => hz' (hsub h)⟩
  exact ⟨x,hs hx,y,hs hy,x,hs hx,hxy,fun _ h h' => (hn ⟨_,mem_filter.mpr ⟨h,h'⟩⟩).elim⟩

lemma swap_preserve {x y : Fin n} {s : Edge n} (hx : x ∈ s) (hy : y ∈ s) :
    s.map (Equiv.swap x y).toEmbedding = s := by
  apply eq_of_subset_of_card_le _ (by rw [card_map])
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
  by_cases h : a = x
  · simpa [h] using hy
  by_cases h' : a = y
  · simpa [h'] using hx
  simpa [Equiv.swap_apply_of_ne_of_ne h h'] using ha

lemma switch_perm {a b : Edge n} (hc : a.card = b.card) {x y : Fin n} (hx : x ∈ a)
    (hy : y ∈ b) : ∃ p : Equiv.Perm (Fin n), a.map p.toEmbedding = b ∧ p x = y := by
  let u := a.equivOfCardEq hc
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair (fun z : ↥a => z.val)
    (fun z => (u z).val) Subtype.val_injective (Subtype.val_injective.comp u.injective)
  have he : a.map p.toEmbedding = b := by
    apply eq_of_subset_of_card_le _ (by rw [card_map,hc])
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hz
    exact (show p t = (u ⟨t,ht⟩).val from hp ⟨t,ht⟩).symm ▸ (u _).property
  have hb : p x ∈ b := he ▸ mem_map.mpr ⟨_,hx,rfl⟩
  refine ⟨p.trans (Equiv.swap (p x) y),?_,Equiv.swap_apply_left _ _⟩
  change a.map (p.toEmbedding.trans (Equiv.swap (p x) y).toEmbedding) = _
  rw [← map_map,he,swap_preserve hb hy]

lemma mix (hk : 3 ≤ k) (A : Ends r T) (ha : Port T.marks L.a) (hb : Port T.marks L.b) :
    ∃ p : Equiv.Perm (Fin P.order), L.a.map p.toEmbedding = L.b ∧
      A.i.map p.toEmbedding ≠ A.j ∧ ∀ e ∈ T.marks, e ⊆ L.a → e.map p.toEmbedding ∉ T.marks := by
  obtain ⟨x,hx,y,hy,_,_,hxy,h₁⟩ := pick_marks ha (by rwa [P.uniform _ L.ha])
  obtain ⟨_,_,_,_,z,hz,_,h₂⟩ := pick_marks hb (by rwa [P.uniform _ L.hb])
  obtain ⟨p,hp,hpx⟩ := switch_perm ((P.uniform _ L.ha).trans (P.uniform _ L.hb).symm) hx hz
  have ok (q : Equiv.Perm (Fin P.order)) (hq : L.a.map q.toEmbedding = L.b)
      (h : q x = z ∨ q y = z) (e) (he : e ∈ T.marks) (he' : e ⊆ L.a)
      (hm : e.map q.toEmbedding ∈ T.marks) : False := by
    have h₃ := h₁ _ he he'
    apply (h₂ _ hm (Subset.trans (map_sub he') hq.subset)).2.2
    exact h.elim (fun heq => mem_map.mpr ⟨_,h₃.1,heq⟩) (fun heq => mem_map.mpr ⟨_,h₃.2.1,heq⟩)
  by_cases he : A.i.map p.toEmbedding = A.j
  · obtain ⟨v,hv,hv'⟩ : ∃ v ∈ L.a, (v ∈ A.i ↔ y ∉ A.i) := by
      by_cases hy' : y ∈ A.i
      · obtain ⟨v,hv,hv'⟩ := not_subset.mp (show ¬L.a ⊆ A.i by
          intro h
          have := card_le_card h
          rw [P.uniform _ L.ha] at this
          exact A.first.2.not_ge this)
        exact ⟨v,hv,by simp [hy',hv']⟩
      obtain ⟨v,hv⟩ := card_pos.mp A.first.1
      exact ⟨v,A.ia hv,by simp [hy',hv]⟩
    let q := (Equiv.swap y v).trans p
    have hq : L.a.map q.toEmbedding = L.b := by
      change L.a.map ((Equiv.swap y v).toEmbedding.trans p.toEmbedding) = _
      rw [← map_map,swap_preserve hy hv,hp]
    have hq' : q x = z ∨ q y = z := by
      by_cases hxv : x = v
      · right; simp [q,← hxv,hpx]
      left; simp [q,Equiv.swap_apply_of_ne_of_ne hxy hxv,hpx]
    refine ⟨q,hq,?_,ok q hq hq'⟩
    intro h
    change A.i.map ((Equiv.swap y v).toEmbedding.trans p.toEmbedding) = _ at h
    rw [← map_map,← he] at h
    have hh := map_injective _ h
    have hiff : v ∈ A.i ↔ y ∈ A.i := by
      have h' := mem_map' (Equiv.swap y v).toEmbedding (a := y) (s := A.i)
      rw [hh] at h'
      simpa using h'
    tauto
  exact ⟨p,hp,he,ok p hp (Or.inl hpx)⟩

end
end Breakup

namespace Breakup
open Finset Blocks OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {n r k c : ℕ} {F P Q : Hypergraph k} {B R : Family F.order} {L : Pins P} {K : Pins Q}
variable {T : Model F B R L} {U : Model F B R K} {S : Care F B r} {g : ↥K.a ≃ ↥L.b}

def Alike (A : Ends r T) :=
  ∃ p : Equiv.Perm (Fin P.order), L.b.map p.toEmbedding = L.a ∧
    A.j.map p.toEmbedding = A.i ∧ ∀ e ∈ T.marks, e ⊆ L.b → e.map p.toEmbedding ∈ T.marks

lemma stop_clear (hd : Disjoint L.a L.b) (hd' : Disjoint K.a K.b)
    (W : Seam L K g n) : T.Stops U W := by
  constructor
  · intro e he hs
    obtain ⟨x,hx⟩ := (T.cover.marks _ he).1
    obtain ⟨y,hy,he'⟩ := mem_map.mp (hs (mem_map.mpr ⟨_,hx,rfl⟩))
    exact disjoint_left.mp hd' ((W.meet x y).mp he'.symm).choose hy
  intro e he hs
  obtain ⟨y,hy⟩ := (U.cover.marks _ he).1
  obtain ⟨x,hx,he'⟩ := mem_map.mp (hs (mem_map.mpr ⟨_,hy,rfl⟩))
  obtain ⟨a,h⟩ := (W.meet x y).mp he'
  exact disjoint_left.mp hd hx (h ▸ (g ⟨y,a⟩).property)

lemma still (hd : Disjoint L.a L.b) (W : Seam L K g n) : Disjoint W.outer.a W.outer.b := by
  apply disjoint_iff_inter_eq_empty.mpr
  exact Subset.antisymm (Subset.trans W.outer_sub (by rw [disjoint_iff_inter_eq_empty.mp hd,map_empty])) (empty_subset _)

lemma mix_join (hk : 3 ≤ k) (A : Ends r T) (ha : Port T.marks L.a) (hb : Port T.marks L.b)
    (hd : Disjoint L.a L.b) :
    ∃ g : ↥L.a ≃ ↥L.b, Trimmed A A (sew (L := L) (R := L) g) := by
  obtain ⟨p,hp,hne,hm⟩ := mix hk A ha hb
  obtain ⟨g,hg⟩ := aim_at L L _ hp
  let W := sew (L := L) (R := L) g
  refine ⟨g,?_,?_,stop_clear hd hd W⟩
  · rw [hg _ A.ia]
    exact (map_injective _).ne hne.symm
  rw [Model.Dist,disjoint_left]
  intro e hl hr
  obtain ⟨a,h₁,rfl⟩ := mem_image.mp hl
  obtain ⟨b,h₂,he⟩ := mem_image.mp hr
  have hs := right_sub W he.subset
  rw [hg _ hs] at he
  exact hm _ h₂ hs ((map_injective _ he).symm ▸ h₁)

lemma balanced_ends (hk : 3 ≤ k) (h : Built S R) :
    ∃ (Q : Hypergraph k) (K : Pins Q) (U : Model F B R K) (A : Ends r U) (d : ℕ),
      Disjoint K.a K.b ∧ U.Runs S.rule true d ∧ Port U.marks K.a ∧ Alike A := by
  obtain ⟨P,L,T,A,c,hd,hr,ha,hb⟩ := h
  obtain ⟨g,hne,ht,hs⟩ := mix_join hk A ha hb hd
  let W := sew (L := L) (R := L) g
  let C := T.combine T W ht
  let H := A.next A W hne ht
  have hc : C.Runs S.rule false (addFee true c c) := A.step A W hne ht hr hr
  have hroom : Room T.marks L.b L.a := (roomy (T := T) (by
    rw [disjoint_iff_inter_eq_empty.mp hd,card_empty]; omega)).2
  obtain ⟨q,⟨hne',ht',hs'⟩,_⟩ := mirror hk H A.flip hroom hb W.right rfl rfl
    (by rw [disjoint_iff_inter_eq_empty.mp (still hd W)]; exact empty_subset _) (T.keeps T W ht hs).2
  let J := sew (L := W.outer) (R := reverse L) q
  let V := C.combine T.flip J ht'
  let V' := H.next A.flip J hne' ht'
  have hport := (C.ports T.flip J ht' hs' (T.ports T W ht hs ha hb).1 ha).1
  refine ⟨_,_,V,V',_,still (still hd W) J,H.step A.flip J hne' ht' hc (Model.flip_runs hr),hport,?_⟩
  let l := W.left.trans J.left
  let t := J.right
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair t l t.injective l.injective
  have he (e : Edge P.order) : (e.map t).map p.toEmbedding = (e.map W.left).map J.left := by
    rw [map_map,map_map]
    exact Cut.map_congr (fun x _ => hp x)
  refine ⟨p,he L.a,he A.i,?_⟩
  intro e hem hem'
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ((C.keeps T.flip J ht' hs').2 e hem hem')
  rw [he]
  exact mem_union_left _ (mem_image_of_mem _ (mem_union_left _ (mem_image_of_mem _ hu)))

end
end Breakup

namespace Breakup
open Finset Blocks OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {n r k : ℕ} {F P : Hypergraph k} {B R : Family F.order} {L : Pins P}
variable {T : Model F B R L}

def spins (p : Equiv.Perm (Fin n)) (i : Fin 3) :=
  if i = 0 then Equiv.refl _ else if i = 1 then p else p.symm

set_option maxHeartbeats 800000 in
lemma three_spin (p : Equiv.Perm (Fin n)) {x y z : Fin n}
    (hx : p x = y) (hy : p y = z) (hz : p z = x) {e : Edge n}
    (h : (x ∈ e ↔ y ∈ e) → (y ∈ e ↔ z ∈ e) → False) :
    Function.Injective (fun i => e.map (spins p i).toEmbedding) := by
  have test (f g : Equiv.Perm (Fin n)) (he : e.map f.toEmbedding = e.map g.toEmbedding)
      (a b : Fin n) (heq : f a = g b) : a ∈ e ↔ b ∈ e := by
    rw [← mem_map' f.toEmbedding,he,show f.toEmbedding a = g.toEmbedding b from heq,mem_map']
  have h₁ : p.symm x = z := p.symm_apply_eq.mpr hz.symm
  have h₂ : p.symm y = x := p.symm_apply_eq.mpr hx.symm
  have h₃ : p.symm z = y := p.symm_apply_eq.mpr hy.symm
  have ha : e.map (Equiv.refl (Fin n)).toEmbedding ≠ e.map p.toEmbedding :=
    fun he => h (test _ _ he _ _ hx.symm).symm (test _ _ he _ _ hy.symm).symm
  have hb : e.map (Equiv.refl (Fin n)).toEmbedding ≠ e.map p.symm.toEmbedding :=
    fun he => h (test _ _ he _ _ h₂.symm) (test _ _ he _ _ h₃.symm)
  have hc : e.map p.toEmbedding ≠ e.map p.symm.toEmbedding :=
    fun he => h (test _ _ he _ _ (hy.trans h₁.symm)).symm (test _ _ he _ _ (hz.trans h₂.symm)).symm
  intro i j he
  fin_cases i <;> fin_cases j
  · rfl
  · exact (ha he).elim
  · exact (hb he).elim
  · exact (ha he.symm).elim
  · rfl
  · exact (hc he).elim
  · exact (hb he.symm).elim
  · exact (hc he.symm).elim
  · rfl

lemma colors {M : Family n} {e a : Edge n} (hm : Port M e) (hk : 3 ≤ e.card)
    (hs : a ⊆ e) (hp : 0 < a.card) (hl : a.card < e.card) :
    ∃ f : Fin 3 → Equiv.Perm (Fin n), (∀ i, e.map (f i).toEmbedding = e) ∧
      Function.Injective (fun i => a.map (f i).toEmbedding) ∧
      ∀ V ∈ M, V ⊆ e → Function.Injective (fun i => V.map (f i).toEmbedding) := by
  obtain ⟨u,hu,v,hv,y,hy,huv,hh⟩ := pick_marks hm hk
  obtain ⟨x,hx,hxy,ht⟩ : ∃ x ∈ e, x ≠ y ∧ ∀ V ∈ M, V ⊆ e → x ∈ V ∧ y ∉ V := by
    by_cases he : u = y
    · exact ⟨v,hv,he ▸ huv.symm,fun _ hm hs => (hh _ hm hs).2⟩
    exact ⟨u,hu,he,fun _ hm hs => ⟨(hh _ hm hs).1,(hh _ hm hs).2.2⟩⟩
  obtain ⟨z,hz,hzx,hzy,hz'⟩ : ∃ z ∈ e, z ≠ x ∧ z ≠ y ∧
      ((x ∈ a ↔ y ∈ a) → (y ∈ a ↔ z ∈ a) → False) := by
    by_cases h : x ∈ a ↔ y ∈ a
    · by_cases h₁ : x ∈ a
      · obtain ⟨z,hz,hz'⟩ := not_subset.mp (show ¬e ⊆ a from fun h => hl.not_ge (card_le_card h))
        exact ⟨z,hz,fun h => hz' (h.symm ▸ h₁),fun h' => hz' (h'.symm ▸ h.mp h₁),
          fun _ h' => hz' (h'.mp (h.mp h₁))⟩
      obtain ⟨z,hz⟩ := card_pos.mp hp
      exact ⟨z,hs hz,fun h => h₁ (h ▸ hz),fun h' => h₁ (h.mpr (h' ▸ hz)),
        fun _ h' => h₁ (h.mpr (h'.mpr hz))⟩
    obtain ⟨z,hz,hz'⟩ := not_subset.mp (show ¬e ⊆ {x,y} by
      intro h
      have := card_le_card h
      rw [card_pair hxy] at this
      omega)
    exact ⟨z,hz,fun h => hz' (by simp [h]),fun h => hz' (by simp [h]),fun h' => (h h').elim⟩
  let p := (Equiv.swap x y).trans (Equiv.swap x z)
  have h₁ : p x = y := by simp [p,Equiv.swap_apply_of_ne_of_ne hxy.symm hzy.symm]
  have h₂ : p y = z := by simp [p]
  have h₃ : p z = x := by simp [p,Equiv.swap_apply_of_ne_of_ne hzx hzy]
  refine ⟨spins p,?_,three_spin _ h₁ h₂ h₃ hz',fun V hV hs' => three_spin _ h₁ h₂ h₃
    (fun h => ((ht _ hV hs').2 (h.mp (ht _ hV hs').1)).elim)⟩
  intro i
  have he : e.map p.toEmbedding = e := by
    change e.map ((Equiv.swap x y).toEmbedding.trans (Equiv.swap x z).toEmbedding) = e
    rw [← map_map,swap_preserve hx hy,swap_preserve hx hz]
  unfold spins
  split
  · simp
  split
  · exact he
  calc
    _ = (e.map p.toEmbedding).map p.symm.toEmbedding := by rw [he]
    _ = _ := by
      rw [map_map]
      apply eq_of_subset_of_card_le _ (by rw [card_map])
      intro t hm
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hm
      simpa using hx

structure Ink (A : Ends r T) where
  code : Fin 3 ↪ Edge P.order
  front : Fin 3 → Equiv.Perm (Fin P.order)
  back : Fin 3 → Equiv.Perm (Fin P.order)
  face : ∀ i, L.a.map (front i).toEmbedding = L.a
  rear : ∀ i, L.b.map (back i).toEmbedding = L.a
  first : ∀ i, A.i.map (front i).toEmbedding = code i
  second : ∀ i, A.j.map (back i).toEmbedding = code i
  paint : ∀ e ∈ T.marks, e ⊆ L.a → Function.Injective (fun i => e.map (front i).toEmbedding)
  align : ∀ e ∈ T.marks, e ⊆ L.b → ∃ f ∈ T.marks, f ⊆ L.a ∧
    ∀ i, e.map (back i).toEmbedding = f.map (front i).toEmbedding
  proper : Port T.marks L.a

lemma palette (hk : 3 ≤ k) (A : Ends r T) (h : Alike A) (hp : Port T.marks L.a) :
    Nonempty (Ink A) := by
  obtain ⟨p,he,hs,hm⟩ := h
  obtain ⟨f,hf,hc,ht⟩ := colors hp (by rwa [P.uniform _ L.ha]) A.ia A.first.1
    (by rw [P.uniform _ L.ha]; exact A.first.2)
  refine ⟨⟨⟨_,hc⟩,f,fun i => p.trans (f i),hf,?_,fun _ => rfl,?_,ht,?_,hp⟩⟩
  · intro i
    change L.b.map (p.toEmbedding.trans (f i).toEmbedding) = _
    rw [← map_map,he,hf]
  · intro i
    change A.j.map (p.toEmbedding.trans (f i).toEmbedding) = _
    rw [← map_map,hs]
    rfl
  intro e h₁ h₂
  exact ⟨_,hm _ h₁ h₂,Subset.trans (map_sub h₂) he.subset,fun i =>
    (map_map p.toEmbedding (f i).toEmbedding e).symm⟩

end
end Breakup

open OMA.S_arxiv_2502_06045
namespace ThreePorts
open Blocks Finset
open scoped Classical
noncomputable section
variable {I U : Type} {n : ℕ}

abbrev V (U : Type) (n : ℕ) := U × Fin (2*n+1)
abbrev E (U I : Type) (n : ℕ) := (U × Fin (2*n)) ⊕ I

def even (u : U) (i : Fin (n+1)) : V U n := (u,⟨2*i.val,by omega⟩)
def odd (u : U) (i : Fin n) : V U n := (u,⟨2*i.val+1,by omega⟩)

def a (f : I → U) (tag : I → Fin n) : E U I n → V U n
  | .inl (u,i) => (u,i.castSucc)
  | .inr j => even (f j) (tag j).castSucc
def b (g : I → U) (tag : I → Fin n) : E U I n → V U n
  | .inl (u,i) => (u,i.succ)
  | .inr j => even (g j) (tag j).castSucc

lemma even_inj {u v : U} {i j : Fin (n+1)} (h : even u i = even v j) :
    u = v ∧ i = j := by
  simp [even,Fin.ext_iff] at h
  exact ⟨h.1,Fin.ext h.2⟩

lemma cover_path {S : Finset (V U n)} (u : U) (i : Fin (2*n))
    (h : (∀ j, even u j ∈ S) ∨ (∀ j, odd u j ∈ S)) :
    (u,i.castSucc) ∈ S ∨ (u,i.succ) ∈ S := by
  rcases h with h|h
  · by_cases he : i.val % 2 = 0
    · left
      convert h ⟨i.val/2,by omega⟩ using 1
      simp [even,Fin.ext_iff]; omega
    right
    convert h ⟨(i.val+1)/2,by omega⟩ using 1
    simp [even,Fin.ext_iff]; omega
  by_cases he : i.val % 2 = 1
  · left
    convert h ⟨i.val/2,by omega⟩ using 1
    simp [odd,Fin.ext_iff]; omega
  right
  convert h ⟨i.val/2,by omega⟩ using 1
  simp [odd,Fin.ext_iff]; omega

def shift (j : Fin (n+1)) (i : Fin n) : Fin (2*n) :=
  ⟨if i.val < j.val then 2*i.val else 2*i.val+1,by split <;> omega⟩

lemma shift_hit {S : Finset (V U n)}
    (hh : ∀ u i, (u,Fin.castSucc i) ∈ S ∨ (u,Fin.succ i) ∈ S)
    (j : U → Fin (n+1)) (p : U × Fin n) :
    ∃ z ∈ S, z.1 = p.1 ∧
      ((shift (j p.1) p.2).val ≤ z.2.val ∧ z.2.val ≤ (shift (j p.1) p.2).val + 1) := by
  rcases hh p.1 (shift (j p.1) p.2) with ha|hb
  · exact ⟨_,ha,rfl,le_rfl,Nat.le_succ _⟩
  exact ⟨_,hb,rfl,Nat.le_succ _,le_rfl⟩

lemma shift_count [Fintype U] {S : Finset (V U n)}
    (hh : ∀ u i, (u,Fin.castSucc i) ∈ S ∨ (u,Fin.succ i) ∈ S)
    (C : Finset U) (j : U → Fin (n+1)) (hj : ∀ u ∈ C, even u (j u) ∈ S) :
    C.card + Fintype.card U * n ≤ S.card := by
  choose z hz hv hw using shift_hit hh j
  let w := fun u => even u (j u)
  have hwin : Function.Injective w := fun _ _ h => (even_inj h).1
  have hzin : Function.Injective z := by
    rintro ⟨u,i⟩ ⟨v,l⟩ h
    have he := (hv (u,i)).symm.trans ((congrArg Prod.fst h).trans (hv (v,l)))
    change u = v at he
    subst v
    have h₁ := hw (u,i)
    have h₂ := hw (u,l)
    rw [h] at h₁
    simp only [shift] at h₁ h₂
    congr 1
    apply Fin.ext
    split_ifs at h₁ h₂ <;> omega
  have hd : Disjoint (C.image w) (univ.image z) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨v,i⟩,_,he⟩ := mem_image.mp hy
    have h := hv (v,i)
    rw [he] at h
    change u = v at h
    subst v
    have ha := hw (u,i)
    rw [he] at ha
    simp only [w,even,shift] at ha
    split_ifs at ha <;> omega
  have hs : C.image w ∪ univ.image z ⊆ S := union_subset
    (image_subset_iff.mpr hj) (image_subset_iff.mpr (fun p _ => hz p))
  simpa only [card_union_of_disjoint hd,card_image_of_injective _ hwin,
    card_image_of_injective _ hzin,card_univ,Fintype.card_prod,Fintype.card_fin] using card_le_card hs

theorem covers [Fintype U] (f g : I → U) (tag : I → Fin n) (t : ℕ) :
    Cover (pair f g) t ↔
    Cover (pair (a f tag) (b g tag)) (t + Fintype.card U * n) := by
  rw [covers_pair,covers_pair]
  constructor
  · rintro ⟨C,hc,h⟩
    let z : U × Fin n → V U n := fun p =>
      if p.1 ∈ C then even p.1 p.2.castSucc else odd p.1 p.2
    let w := fun u : U => even u (Fin.last n)
    let S := C.image w ∪ univ.image z
    have he (u) (hu : u ∈ C) (i : Fin (n+1)) : even u i ∈ S := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact mem_union_left _ (mem_image_of_mem _ hu)
      · exact mem_union_right _ (mem_image.mpr ⟨(u,j),mem_univ _,by simp [z,hu]⟩)
    refine ⟨S,(card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans hc)
      (card_image_le.trans (by simp))),?_⟩
    rintro (⟨u,i⟩|j)
    · apply cover_path u i
      by_cases hu : u ∈ C
      · exact .inl (he _ hu)
      exact .inr (fun l => mem_union_right _ (mem_image.mpr ⟨(u,l),mem_univ _,by simp [z,hu]⟩))
    exact (h j).imp (fun hu => he _ hu _) (fun hv => he _ hv _)
  · rintro ⟨S,hc,h⟩
    let C := univ.filter (fun u => ∃ i, even u i ∈ S)
    have hv (u) : ∃ i : Fin (n+1), u ∈ C → even u i ∈ S := by
      by_cases hu : u ∈ C
      · obtain ⟨i,hi⟩ := (mem_filter.mp hu).2
        exact ⟨i,fun _ => hi⟩
      exact ⟨0,fun he => (hu he).elim⟩
    choose j hj using hv
    have hle := shift_count (S := S) (fun u i => h (.inl (u,i))) C j hj
    refine ⟨C,by omega,fun i => ?_⟩
    exact (h (.inr i)).imp (fun he => mem_filter.mpr ⟨mem_univ _,⟨_,he⟩⟩)
      (fun he => mem_filter.mpr ⟨mem_univ _,⟨_,he⟩⟩)

end
end ThreePorts

open OMA.S_arxiv_2502_06045
namespace ThreePorts
open Blocks Finset
open scoped Classical
noncomputable section
variable {I U : Type} {n : ℕ}

def wire (i : E U I n) : Prop := i.isLeft
def L (p : Prop) : Fin 3 := if p then 0 else 2
def R (p : Prop) : Fin 3 := if p then 1 else 2

structure Labelled (u v : I → U) (w : I → Prop) : Prop where
  apart : ∀ i, u i ≠ v i
  common : ∀ i j, i ≠ j → ∀ x y, x ∈ pair u v i → x ∈ pair u v j →
    y ∈ pair u v i → y ∈ pair u v j → x = y
  ll : ∀ i j, i ≠ j → u i = u j → L (w i) ≠ L (w j)
  rr : ∀ i j, i ≠ j → v i = v j → R (w i) ≠ R (w j)
  lr : ∀ i j, i ≠ j → u i = v j → L (w i) ≠ R (w j)

variable {f g : I → U} {tag : I → Fin n}

lemma separate (hne : ∀ i, f i ≠ g i) (i : E U I n) : a f tag i ≠ b g tag i := by
  rcases i with ⟨u,i⟩ | j
  · simp [a,b,Fin.ext_iff]
  exact fun he => hne j (even_inj he).1

lemma no_parallel (ht : Function.Injective tag)
    (i j : E U I n) (ha : a f tag i = a f tag j) (hb : b g tag i = b g tag j) : i = j := by
  rcases i with ⟨u,i⟩|i <;> rcases j with ⟨v,j⟩|j
  · simp [a] at ha
    exact congrArg Sum.inl (Prod.ext ha.1 ha.2)
  · simp [a,b,even,Fin.ext_iff] at ha hb
    omega
  · simp [a,b,even,Fin.ext_iff] at ha hb
    omega
  have he := (even_inj ha).2
  exact congrArg Sum.inr (ht (Fin.castSucc_injective _ he))

lemma no_reverse (ht : Function.Injective tag)
    (i j : E U I n) (ha : a f tag i = b g tag j) (hb : b g tag i = a f tag j) : i = j := by
  rcases i with ⟨u,i⟩|i <;> rcases j with ⟨v,j⟩|j
  · simp [a,b,Fin.ext_iff] at ha hb
    omega
  · simp [a,b,even,Fin.ext_iff] at ha hb
    omega
  · simp [a,b,even,Fin.ext_iff] at ha hb
    omega
  have he := (even_inj ha).2
  exact congrArg Sum.inr (ht (Fin.castSucc_injective _ he))

lemma labelled (hne : ∀ i, f i ≠ g i) (ht : Function.Injective tag) :
    Labelled (a f tag) (b g tag) wire := by
  refine ⟨separate hne,?_,?_,?_,?_⟩
  · intro i j hij x y hx hx' hy hy'
    have hn := mt (fun h : a f tag i = a f tag j ∧ b g tag i = b g tag j =>
      no_parallel ht i j h.1 h.2) hij
    have hr := mt (fun h : a f tag i = b g tag j ∧ b g tag i = a f tag j =>
      no_reverse ht i j h.1 h.2) hij
    simp only [pair,mem_insert,mem_singleton] at hx hx' hy hy'
    grind
  · rintro (⟨u,i⟩|i) (⟨v,j⟩|j) h he
    · exact False.elim (h (congrArg Sum.inl (by simpa [a] using he)))
    · simp [L,R,wire]
    · simp [L,R,wire]
    exact False.elim (h (congrArg Sum.inr (ht (Fin.castSucc_injective _ (even_inj he).2))))
  · rintro (⟨u,i⟩|i) (⟨v,j⟩|j) h he
    · exact False.elim (h (congrArg Sum.inl (by simpa [b] using he)))
    · simp [L,R,wire]
    · simp [L,R,wire]
    exact False.elim (h (congrArg Sum.inr (ht (Fin.castSucc_injective _ (even_inj he).2))))
  · rintro (⟨u,i⟩|i) (⟨v,j⟩|j) h he
    · simp [L,R,wire]
    · simp [L,R,wire]
    · simp [L,R,wire]
    exact False.elim (h (congrArg Sum.inr (ht (Fin.castSucc_injective _ (even_inj he).2))))

end
end ThreePorts

namespace ThreePorts
open Blocks Finset
open scoped Classical
noncomputable section
variable {I U : Type} {n d : ℕ} {f g : I → U} {tag : I → Fin n} {S : Finset (E U I n)}

lemma path_ends (h : Cyclic (pair (a f tag) (b g tag)) S) (u : U)
    (hn : ∃ z, (Sum.inl (u,z) : E U I n) ∈ S) :
    ∃ i ∈ S.toRight, u ∈ pair f g i ∧ ∃ j ∈ S.toRight, u ∈ pair f g j ∧ i ≠ j := by
  let T := univ.filter fun z => (Sum.inl (u,z) : E U I n) ∈ S
  have ht : T.Nonempty := by simpa [T,Finset.Nonempty] using hn
  obtain ⟨x,hx,hmin⟩ := exists_min_image T Fin.val ht
  obtain ⟨y,hy,hmax⟩ := exists_max_image T Fin.val ht
  have helper (z : Fin (2*n)) (hz : z ∈ T) (v : Fin (2*n+1)) (hv : v = z.castSucc ∨ v = z.succ)
      (he : ∀ w ∈ T, w ≠ z → v ≠ w.castSucc ∧ v ≠ w.succ) :
      ∃ i ∈ S.toRight, u ∈ pair f g i ∧ v.val = 2*(tag i).val := by
    have hv' : (u,v) ∈ pair (a f tag) (b g tag) (Sum.inl (u,z)) := by simpa [pair,a,b] using hv
    obtain ⟨j,hj,hj',hj''⟩ := h.other _ (mem_filter.mp hz).2 hv'
    rcases j with ⟨u',w⟩|i
    · simp only [pair,a,b,mem_insert,mem_singleton,Prod.mk.injEq] at hj''
      have hu : u = u' := by tauto
      subst u'
      have := he w (mem_filter.mpr ⟨mem_univ _,hj'⟩) (fun h => hj (by rw [h]))
      tauto
    refine ⟨i,mem_toRight.mpr hj',?_⟩
    simpa only [pair,a,b,mem_insert,mem_singleton,even,Prod.mk.injEq,Fin.ext_iff,Fin.val_castSucc,
      ← or_and_right] using hj''
  obtain ⟨i,hi,hi',hi''⟩ := helper x hx _ (.inl rfl) (by
    intro w hw hne
    have := hmin w hw
    simp only [ne_eq,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc] at *
    omega)
  obtain ⟨j,hj,hj',hj''⟩ := helper y hy _ (.inr rfl) (by
    intro w hw hne
    have := hmax w hw
    simp only [ne_eq,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc] at *
    omega)
  refine ⟨i,hi,hi',j,hj,hj',?_⟩
  rintro rfl
  have := hmin y hy
  rw [Fin.val_castSucc] at hi''
  rw [Fin.val_succ] at hj''
  omega

lemma path_sparse (hsp : Sparse d (pair f g)) (tag : I → Fin n) :
    Sparse d (pair (a f tag) (b g tag)) := by
  intro S hs hd
  by_contra! hem
  have h : Cyclic (pair (a f tag) (b g tag)) S := hem
  have cyc : Cyclic (pair f g) S.toRight := by
    intro i hi u hu
    by_cases hn : ∃ z, (Sum.inl (u,z) : E U I n) ∈ S
    · obtain ⟨j,hj,hju,k,hk,hku,hne⟩ := path_ends h u hn
      by_cases he : j = i
      · subst j
        exact ⟨k,mem_erase.mpr ⟨hne.symm,hk⟩,hku⟩
      exact ⟨j,mem_erase.mpr ⟨he,hj⟩,hju⟩
    have hv : even u (tag i).castSucc ∈ pair (a f tag) (b g tag) (.inr i) := by
      rcases mem_insert.mp hu with rfl|h'
      · simp [pair,a,b]
      rw [mem_singleton.mp h']
      simp [pair,a,b]
    obtain ⟨j,hj,hj',hj''⟩ := h.other _ (mem_toRight.mp hi) hv
    rcases j with ⟨u',w⟩|j
    · simp only [pair,mem_insert,mem_singleton,a,b,even,Prod.mk.injEq] at hj''
      have : u = u' := by tauto
      exact (hn ⟨w,this.symm ▸ hj'⟩).elim
    refine ⟨j,mem_erase.mpr ⟨fun he => hj (by rw [he]),mem_toRight.mpr hj'⟩,?_⟩
    simp only [pair,mem_insert,mem_singleton,a,b,even,Prod.mk.injEq] at *
    tauto
  have hn : S.toRight.Nonempty := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
    rcases i with ⟨u,z⟩|i
    · obtain ⟨j,hj,_⟩ := path_ends h u ⟨z,hi⟩
      exact ⟨j,hj⟩
    exact ⟨_,mem_toRight.mpr hi⟩
  obtain ⟨i,hi⟩ := hn
  obtain ⟨j,hj,_⟩ := cyc i hi (f i) (by simp [pair])
  have hc := one_lt_card.mpr ⟨i,hi,j,mem_of_mem_erase hj,(mem_erase.mp hj).1.symm⟩
  obtain ⟨e,he,v,hv,hv'⟩ := hsp _ hc (by have : S.toLeft.card + S.toRight.card = S.card := card_toLeft_add_card_toRight; omega)
  obtain ⟨q,hq,hq'⟩ := cyc e he v hv
  exact hv' q hq hq'

end
end ThreePorts

open OMA.S_arxiv_2502_06045
namespace BitMachine
open Blocks ThreePorts
open scoped Classical
noncomputable section

structure Three (d : ℕ) where
  D : Drawing d
  count : Word → ℕ
  small : Number source count
  mark : ∀ x, Labelled (D.route x).a (D.route x).b (fun i => D.I.tag x i < count x)

namespace Path
variable {d : ℕ} (D : Drawing d)

abbrev steps : Index := ⟨(fun x => Fin (2*D.I.n x)),(fun x => 2*D.I.n x),(fun _ => Equiv.refl _),
  ((Number.fixed source 2).mul D.I.small)⟩
abbrev places : Index := ⟨(fun x => Fin (2*D.I.n x+1)),(fun x => 2*D.I.n x+1),(fun _ => Equiv.refl _),
  (((Number.fixed source 2).mul D.I.small).add (Number.fixed _ 1))⟩
abbrev vertices := D.V.prod (places D)
abbrev wires := D.V.prod (steps D)
abbrev edges := (wires D).sum D.I

def routes (x : Word) : Routes d ((edges D).ty x) ((vertices D).ty x) where
  a := ThreePorts.a (D.route x).a (D.I.label x)
  b := ThreePorts.b (D.route x).b (D.I.label x)
  ne := separate (D.route x).ne
  sparse := path_sparse (D.route x).sparse _

def endpoint (f : Word → ℕ → ℕ) (δ : ℕ) (x : Word) (i : ℕ) :=
  if i < (wires D).n x then i + i / (steps D).n x + δ else
    2 * (i - (wires D).n x) + (places D).n x * f x (i - (wires D).n x)

lemma end_ok {f : Word → ℕ → ℕ} (h : Calc f) (δ : ℕ) : Calc (endpoint D f δ) := by
  intro A E x hx i hi
  have hw := (wires D).small.reindex hx
  have ht := (steps D).small.reindex hx
  have hp := (places D).small.reindex hx
  have he := h _ _ _ hx _ (hi.sub hw)
  exact ((hi.lt hw).number ((hi.add (hi.div ht)).add (Number.fixed _ δ))
    (((Number.fixed _ 2).mul (hi.sub hw)).add (hp.mul he))).congr
      (fun y => by by_cases hy : i y < (wires D).n (x y) <;> simp [endpoint,hy])

lemma on_path (f : Word → ℕ → ℕ) (δ : ℕ) (x : Word) (u : D.V.ty x)
    (i : Fin (2*D.I.n x)) :
    endpoint D f δ x ((edges D).tag x (.inl (u,i))) =
      i.val + δ + (2*D.I.n x+1) * D.V.tag x u := by
  have ht := (wires D).tag_lt x (u,i)
  unfold endpoint edges
  rw [Index.left_tag,if_pos ht]
  have hq := D.V.tag_fst (steps D) x (u,i)
  change (wires D).tag x (u,i) / (steps D).n x = D.V.tag x u at hq
  rw [hq]
  change i.val + 2*D.I.n x * D.V.tag x u + D.V.tag x u + δ = _
  rw [add_mul,one_mul]
  omega

lemma on_link (f : Word → ℕ → ℕ) (δ : ℕ) (x : Word) (i : D.I.ty x) :
    endpoint D f δ x ((edges D).tag x (.inr i)) =
      2*D.I.tag x i + (2*D.I.n x+1) * f x (D.I.tag x i) := by
  unfold endpoint edges
  rw [Index.right_tag,if_neg (by omega),Nat.add_sub_cancel_left]

def draw : Drawing d where
  V := vertices D
  I := edges D
  route := routes D
  a := endpoint D D.a 0
  b := endpoint D D.b 1
  first := end_ok D D.first _
  second := end_ok D D.second _
  specA := by
    intro x i
    rcases i with ⟨u,i⟩ | i
    · rw [on_path]; rfl
    rw [on_link,← D.specA]; rfl
  specB := by
    intro x i
    rcases i with ⟨u,i⟩ | i
    · rw [on_path]; rfl
    rw [on_link,← D.specB]; rfl
  cost x := D.cost x + D.V.n x * D.I.n x
  budget := D.budget.add (D.V.small.mul D.I.small)

lemma correct (x : Word) : D.yes x ↔ (draw D).yes x := by
  have h := ThreePorts.covers (D.route x).a (D.route x).b (D.I.label x) (D.cost x)
  rw [D.V.card] at h
  exact h

def three : Three d where
  D := draw D
  count := (wires D).n
  small := (wires D).small
  mark := by
    intro x
    change Labelled (routes D x).a (routes D x).b (fun i => (edges D).tag x i < (wires D).n x)
    have he : (fun i => (edges D).tag x i < (wires D).n x) =
        (wire : ThreePorts.E (D.V.ty x) (D.I.ty x) (D.I.n x) → Prop) := by
      funext i
      apply propext
      rcases i with ⟨u,i⟩|i
      · rw [Index.left_tag]
        exact iff_of_true ((wires D).tag_lt _ _) rfl
      rw [Index.right_tag]
      exact iff_of_false (by omega) (by simp [wire])
    rw [he]
    exact labelled (D.route x).ne (D.I.label x).injective

end Path

theorem three_complete (d : ℕ) (A : Word → Prop) (h : InNP A) :
    ∃ T : Three d, ∀ x, A x ↔ T.D.yes x := by
  obtain ⟨D,hD⟩ := Cook.graph_complete A h
  exact ⟨Path.three (D.lengthen d),fun x => (hD x).trans
    ((D.lengthen_correct x d).trans (Path.correct _ x))⟩
end
end BitMachine

namespace Breakup
open Blocks Finset OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {k n r : ℕ} {P : Hypergraph k} {T : Pins P} {F : Hypergraph k} {B R : Family F.order}
variable {J : Model F B R T} {A : Ends r J}
variable {I U : Type} {a b : I → U} {w : I → Prop}

namespace Ink
variable (K : Ink A) (hd : Disjoint T.a T.b) (M : ThreePorts.Labelled a b w)
variable (lab : Space P I U ≃ Fin n)

def site (T : Pins P) (lab : Space P I U ≃ Fin n) (u : U) :=
  T.a.map (fiber lab (.inl u))

def digit (K : Ink A) (lab : Space P I U ≃ Fin n) (u : U) (l : Fin 3) :=
  (K.code l).map (fiber lab (.inl u))

def place (K : Ink A) (M : ThreePorts.Labelled a b w) (lab : Space P I U ≃ Fin n)
    (i : I) : Fin P.order ↪ Fin n where
  toFun x :=
    if x ∈ T.a then lab (.inl (a i),K.front (ThreePorts.L (w i)) x)
    else if x ∈ T.b then lab (.inl (b i),K.back (ThreePorts.R (w i)) x)
    else lab (.inr i,x)
  inj' := by
    intro x y h
    dsimp only at h
    split_ifs at h <;> simp [M.apart i,(M.apart i).symm] at h <;> assumption

lemma place_val (i : I) (x : Fin P.order) :
    K.place M lab i x =
      if x ∈ T.a then lab (.inl (a i),K.front (ThreePorts.L (w i)) x)
      else if x ∈ T.b then lab (.inl (b i),K.back (ThreePorts.R (w i)) x)
      else lab (.inr i,x) := rfl

lemma first_map (i : I) {e : Edge P.order} (hs : e ⊆ T.a) :
    e.map (K.place M lab i) =
      (e.map (K.front (ThreePorts.L (w i))).toEmbedding).map (fiber lab (.inl (a i))) := by
  rw [map_map,map_eq_image,map_eq_image]
  apply image_congr
  intro x hx
  simp [place_val,hs hx,fiber_apply]

include hd in
lemma last_map (i : I) {e : Edge P.order} (hs : e ⊆ T.b) :
    e.map (K.place M lab i) =
      (e.map (K.back (ThreePorts.R (w i))).toEmbedding).map (fiber lab (.inl (b i))) := by
  rw [map_map,map_eq_image,map_eq_image]
  apply image_congr
  intro x hx
  have hn : x ∉ T.a := fun he => disjoint_left.mp hd he (hs hx)
  simp [place_val,hs hx,hn,fiber_apply]

lemma left_eq (i : I) : T.a.map (K.place M lab i) = site T lab (a i) := by
  rw [K.first_map M lab i (Subset.refl _),K.face]; rfl

include hd in
lemma right_eq (i : I) : T.b.map (K.place M lab i) = site T lab (b i) := by
  rw [K.last_map hd M lab i (Subset.refl _),K.rear]; rfl

def part (i : I) := picture P (K.place M lab i)

def old (i : I) := send (K.place M lab i) J.old
def marks (i : I) := send (K.place M lab i) J.marks

lemma sub (i : I) : K.old M lab i ⊆ K.part M lab i := sent_sub.mpr J.cover.sub

def index (a : I → U) (w : I → Prop) (i : I) (u : U) :=
  if u = a i then ThreePorts.L (w i) else ThreePorts.R (w i)

include hd in
lemma endpoint (i : I) (u : U) (hu : u ∈ pair a b i) :
    site T lab u ∈ K.old M lab i ∧ Socket r (K.old M lab i) (site T lab u)
      (K.digit lab u (index a w i u)) := by
  simp only [pair,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl
  · refine ⟨mem_image.mpr ⟨_,J.left,K.left_eq M lab i⟩,?_⟩
    have h := socket_map A.left (K.place M lab i)
    rw [K.left_eq M lab i,K.first_map M lab i A.ia,K.first] at h
    rw [index,if_pos rfl]
    exact h
  refine ⟨mem_image.mpr ⟨_,J.right,K.right_eq hd M lab i⟩,?_⟩
  have h := socket_map A.right (K.place M lab i)
  rw [K.right_eq hd M lab i,K.last_map hd M lab i A.jb,K.second] at h
  rw [index,if_neg (M.apart i).symm]
  exact h

include M in
lemma different {i j : I} (hne : i ≠ j) {u : U} (hi : u ∈ pair a b i) (hj : u ∈ pair a b j) :
    index a w i u ≠ index a w j u := by
  unfold index
  simp only [pair,mem_insert,mem_singleton] at hi hj
  by_cases h : u = a i <;> by_cases h' : u = a j
  · rw [if_pos h,if_pos h']
    exact M.ll i j hne (h.symm.trans h')
  · rw [if_pos h,if_neg h']
    exact M.lr i j hne (h.symm.trans (hj.resolve_left h'))
  · rw [if_neg h,if_pos h']
    exact (M.lr j i hne.symm (h'.symm.trans (hi.resolve_left h))).symm
  rw [if_neg h,if_neg h']
  exact M.rr i j hne ((hi.resolve_left h).symm.trans (hj.resolve_left h'))

include hd in
lemma locate {i : I} {z : Fin n} (hz : z ∈ support (K.part M lab i)) :
    (∃ v, lab (.inr i,v) = z) ∨ ∃ u ∈ pair a b i, z ∈ site T lab u := by
  obtain ⟨e,he,hz⟩ := mem_biUnion.mp hz
  obtain ⟨f,_,rfl⟩ := mem_picture.mp he
  obtain ⟨x,_,rfl⟩ := mem_map.mp hz
  by_cases ha : x ∈ T.a
  · exact .inr ⟨a i,by simp [pair],by rw [← K.left_eq M lab]; exact mem_map.mpr ⟨x,ha,rfl⟩⟩
  by_cases hb : x ∈ T.b
  · exact .inr ⟨b i,by simp [pair],by rw [← K.right_eq hd M lab]; exact mem_map.mpr ⟨x,hb,rfl⟩⟩
  exact .inl ⟨x,by simp [place_val,ha,hb]⟩

lemma site_inj {u v : U} {z : Fin n} (hu : z ∈ site T lab u) (hv : z ∈ site T lab v) : u = v := by
  obtain ⟨x,_,rfl⟩ := mem_map.mp hu
  obtain ⟨y,_,he⟩ := mem_map.mp hv
  exact Sum.inl.inj (Prod.mk.inj (lab.injective he.symm)).1

include hd in
lemma cross {i j : I} (hne : i ≠ j) {z : Fin n} (hi : z ∈ support (K.part M lab i))
    (hj : z ∈ support (K.part M lab j)) :
    ∃ u ∈ pair a b i, u ∈ pair a b j ∧ z ∈ site T lab u := by
  rcases K.locate hd M lab hi with ⟨x,rfl⟩ | ⟨u,hu,hx⟩ <;>
    rcases K.locate hd M lab hj with ⟨y,hy⟩ | ⟨v,hv,hz⟩
  · simp [hne.symm] at hy
  · obtain ⟨y,_,he⟩ := mem_map.mp hz
    simp [fiber_apply] at he
  · obtain ⟨x,_,he⟩ := mem_map.mp hx
    rw [← hy] at he
    simp [fiber_apply] at he
  · exact ⟨u,hu,by rwa [site_inj lab hx hz],hx⟩

include hd in
lemma divided (hp : 0 < r) {i j : I} (hne : i ≠ j) :
    Separate r (K.old M lab i) (K.old M lab j) := by
  intro q hq e he hn hs f hf ho ht
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < q.card by rwa [hq])
  obtain ⟨u,hi,hj,hu⟩ := K.cross hd M lab hne (sub_support (K.sub _ _ _ he) (hs hz)) (sub_support (K.sub _ _ _ hf) (ht hz))
  have hsub : support (K.old M lab i) ∩ support (K.old M lab j) ⊆ site T lab u := by
    intro x hx
    obtain ⟨v,hvi,hvj,hv⟩ := K.cross hd M lab hne (support_mono (K.sub _ _ _) (mem_inter.mp hx).1) (support_mono (K.sub _ _ _) (mem_inter.mp hx).2)
    rwa [M.common i j hne _ _ hi hj hvi hvj]
  obtain ⟨ha,h₁⟩ := K.endpoint hd M lab i u hi
  obtain ⟨hb,h₂⟩ := K.endpoint hd M lab j u hj
  have hneq : K.digit lab u (index a w i u) ≠ K.digit lab u (index a w j u) :=
    (map_injective _).ne (K.code.injective.ne (different M hne hi hj))
  exact Breakup.split h₁ h₂ hsub ha hb hneq q hq e he hn hs f hf ho ht

end Ink
end
end Breakup

namespace Breakup.Ink
open Blocks Finset OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {k n r h c : ℕ} {P F : Hypergraph k} {T : Pins P} {B R : Family F.order}
variable {J : Model F B R T} {A : Ends r J}
variable {I U : Type} {a b : I → U} {w : I → Prop}
variable (K : Ink A) (hd : Disjoint T.a T.b) (M : ThreePorts.Labelled a b w)
variable (lab : Space P I U ≃ Fin n)

def core (i : I) := inside (K.part M lab i) (site T lab (a i)) (site T lab (b i))

include hd in
lemma spare (hk : 0 < k) (u : U) (i : I) : site T lab u ∉ K.core M lab i := by
  intro he
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp he
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.a.card by rwa [P.uniform _ T.ha])
  rcases K.locate hd M lab (sub_support h₁ (mem_map.mpr ⟨x,hx,rfl⟩)) with ⟨y,hy⟩|⟨v,hv,hy⟩
  · simp [fiber_apply] at hy
  have he : u = v := site_inj (T := T) lab (mem_map.mpr ⟨x,hx,rfl⟩) hy
  subst v
  simp only [pair,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl <;> simp at h₂

include hd in
lemma own (hk : 0 < k) (i j : I) (hne : i ≠ j) :
    Disjoint (K.core M lab i) (K.core M lab j) := by
  rw [disjoint_left]
  intro e he he'
  have hx := (mem_sdiff.mp he).1
  have hy := (mem_sdiff.mp he').1
  have hc := card_of_picture hx
  obtain ⟨x,hx'⟩ := card_pos.mp (show 0 < e.card by rwa [hc])
  obtain ⟨v,hv,hv',_⟩ := K.cross hd M lab hne (sub_support hx hx') (sub_support hy hx')
  have heq : e = site T lab v := by
    apply eq_of_subset_of_card_le _ (by rw [site,card_map,P.uniform _ T.ha,hc])
    intro z hz
    obtain ⟨u,hu,hu',he'⟩ := K.cross hd M lab hne (sub_support hx hz) (sub_support hy hz)
    rwa [M.common i j hne v u hv hv' hu hu']
  exact K.spare hd M lab hk v i (heq ▸ he)

end
end Breakup.Ink

namespace Breakup.Ink
open Blocks Finset OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {k n r : ℕ} {P F : Hypergraph k} {T : Pins P} {B R : Family F.order}
variable {J : Model F B R T} {A : Ends r J}
variable {I U : Type} {a b : I → U} {w : I → Prop}
variable (K : Ink A) (hd : Disjoint T.a T.b) (M : ThreePorts.Labelled a b w)
variable (lab : Space P I U ≃ Fin n)

include hd in
lemma visible {i : I} {e : Edge n} {u : U} (he : e ∈ K.marks M lab i)
    (hu : u ∈ pair a b i) (hs : e ⊆ site T lab u) :
    ∃ f ∈ J.marks, f ⊆ T.a ∧
      e = (f.map (K.front (index a w i u)).toEmbedding).map (fiber lab (.inl u)) := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp he
  simp only [pair,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl
  · rw [← K.left_eq M lab] at hs
    have hs' := map_subset_map.mp hs
    rw [index,if_pos rfl]
    exact ⟨v,hv,hs',K.first_map M lab i hs'⟩
  rw [← K.right_eq hd M lab] at hs
  have hs' := map_subset_map.mp hs
  obtain ⟨f,hf,hf',he⟩ := K.align v hv hs'
  refine ⟨f,hf,hf',?_⟩
  rw [index,if_neg (M.apart i).symm,K.last_map hd M lab i hs',he]

include hd in
lemma dye {i j : I} (hne : i ≠ j) : Disjoint (K.marks M lab i) (K.marks M lab j) := by
  rw [disjoint_left]
  intro e he he'
  have h₁ := (J.cover.carry (K.place M lab i)).marks e he
  have h₂ := (J.cover.carry (K.place M lab j)).marks e he'
  obtain ⟨x,hx⟩ := h₁.1
  obtain ⟨u,hu,hv,_⟩ := K.cross hd M lab hne (h₁.2 hx) (h₂.2 hx)
  have hsub : e ⊆ site T lab u := by
    intro y hy
    obtain ⟨v,hvi,hvj,hy'⟩ := K.cross hd M lab hne (h₁.2 hy) (h₂.2 hy)
    rwa [M.common i j hne _ _ hu hv hvi hvj]
  obtain ⟨f,hf,hf',hf''⟩ := K.visible hd M lab he hu hsub
  obtain ⟨g,hg,hg',hg''⟩ := K.visible hd M lab he' hv hsub
  have heq := map_injective _ (hf''.symm.trans hg'')
  have hc := congrArg card heq
  rw [card_map,card_map] at hc
  have hfg := (K.proper.nested f hf hf' g hg hg').elim
    (fun h => eq_of_subset_of_card_le h hc.ge)
    (fun h => (eq_of_subset_of_card_le h hc.le).symm)
  subst g
  exact different M hne hu hv (K.paint _ hf hf' heq)

include hd in
lemma total (s : Finset I) :
    Atlas F.edges.toFinset B R (s.biUnion (K.part M lab)) (s.biUnion (K.old M lab))
      (s.biUnion (K.marks M lab)) := by
  induction s using Finset.induction_on with
  | empty => simpa only [biUnion_empty] using (Atlas.zero (X := F.edges.toFinset)
      (B := B) (R := R) (m := n))
  | @insert i s hi ih =>
    rw [biUnion_insert,biUnion_insert,biUnion_insert]
    apply (J.cover.carry (K.place M lab i)).join ih
    · intro x hx
      obtain ⟨hx₁,hx₂⟩ := mem_inter.mp hx
      obtain ⟨e,he,hxe⟩ := mem_biUnion.mp hx₂
      obtain ⟨j,hj,he'⟩ := mem_biUnion.mp he
      obtain ⟨u,hu,hv,hxu⟩ := K.cross hd M lab (i := i) (j := j)
        (by rintro rfl; contradiction) hx₁ (sub_support he' hxe)
      exact mem_inter.mpr ⟨sub_support (K.endpoint hd M lab i u hu).1 hxu,
        sub_support (mem_biUnion.mpr ⟨j,hj,(K.endpoint hd M lab j u hv).1⟩) hxu⟩
    rw [disjoint_left]
    intro e he he'
    obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp he'
    exact disjoint_left.mp (K.dye hd M lab (i := i) (j := j) (by rintro rfl; contradiction)) he hj'

end
end Breakup.Ink

namespace Breakup.Ink
open Blocks Finset OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {k n r c : ℕ} {P F : Hypergraph k} {T : Pins P} {B R : Family F.order}
variable {J : Model F B R T} {A : Ends r J} {S : Care F B r}
variable {I U : Type} {a b : I → U} {w : I → Prop}
variable (K : Ink A) (hd : Disjoint T.a T.b) (M : ThreePorts.Labelled a b w)
variable (lab : Space P I U ≃ Fin n)

def Good (S : Care F B r) (T : Pins P) (lab : Space P I U ≃ Fin n) (X D : Family n) :=
  S.ok X D ∧ ∀ v, site T lab v ∈ X → S.calm X D (site T lab v)

include hd in
lemma boundary (hk : 0 < k) (i : I) {e : Edge n} (he : e ∈ K.old M lab i)
    (hi : e ∉ K.core M lab i) : e = site T lab (a i) ∨ e = site T lab (b i) := by
  by_contra hn
  exact hi (mem_sdiff.mpr ⟨K.sub _ _ _ he,by simpa using hn⟩)

include hd in
lemma join_local (hk : 0 < k) (hp : 0 < r) {D : Family n} {i : I} {C : Finset I} (hi : i ∉ C)
    (h : Scoped (K.old M lab i) (C.biUnion (K.old M lab)))
    (hx : Good S T lab (K.old M lab i) D)
    (hy : Good S T lab (C.biUnion (K.old M lab)) D) :
    Good S T lab (K.old M lab i ∪ C.biUnion (K.old M lab)) D := by
  have hs : Separate r (K.old M lab i) (C.biUnion (K.old M lab)) := by
    intro q hq e he hen hqe f hf hfn hqf
    obtain ⟨j,hj,hf⟩ := mem_biUnion.mp hf
    exact K.divided hd M lab hp (i := i) (j := j) (by rintro rfl; contradiction)
      _ hq e he (fun hh => hen (mem_biUnion.mpr ⟨j,hj,hh⟩)) hqe f hf hfn hqf
  have hz := S.join h hs hx.1 hy.1 (by
    intro e he
    obtain ⟨h₁,h₂⟩ := mem_inter.mp he
    obtain ⟨j,hj,hm⟩ := mem_biUnion.mp h₂
    have hv : e ∉ K.core M lab i := by
      intro h'
      have hne : i ≠ j := by rintro rfl; contradiction
      rcases K.boundary hd M lab hk _ hm (disjoint_left.mp (K.own hd M lab hk _ _ hne) h') with h|h <;>
        exact K.spare hd M lab hk _ _ (h ▸ h')
    rcases K.boundary hd M lab hk _ h₁ hv with rfl|rfl <;> exact ⟨hx.2 _ h₁,hy.2 _ h₂⟩)
  refine ⟨hz.1,fun v hv => ?_⟩
  rcases mem_union.mp hv with hm|hm
  · exact hz.2.1 _ hm (hx.2 _ hm)
  exact hz.2.2 _ hm (hy.2 _ hm)

include hd in
lemma region (hk : 0 < k) (hp : 0 < r) (sp : Sparse B.card (pair a b))
    {D : Family n} (h : ∀ i, Good S T lab (K.old M lab i) D)
    (C : Finset I) (ha : C.Nonempty) (hs : C.card ≤ B.card) :
    Good S T lab (C.biUnion (K.old M lab)) D := by
  let V : Routes B.card I U := ⟨a,b,M.apart,sp⟩
  induction C using strongInductionOn with
  | _ C ih =>
    by_cases ht : 1 < C.card
    · obtain ⟨i,hi,u,hu,j,hj,hu'⟩ := V.leaf C ht hs
      have hrest := ih _ (erase_ssubset hi) ⟨j,hj⟩ (card_erase_le.trans hs)
      have he : C.biUnion (K.old M lab) =
          K.old M lab i ∪ (C.erase i).biUnion (K.old M lab) := by
        conv => lhs; rw [← insert_erase hi,biUnion_insert]
      rw [he]
      apply K.join_local hd M lab hk hp (notMem_erase _ _) _ (h i) hrest
      have hcross (x) (hx : x ∈ support (K.old M lab i) ∩
          support ((C.erase i).biUnion (K.old M lab))) :
          x ∈ site T lab u ∧ u ∈ V.ends j := by
        obtain ⟨hx₁,hx₂⟩ := mem_inter.mp hx
        obtain ⟨e,he,hxe⟩ := mem_biUnion.mp hx₂
        obtain ⟨l,hl,he'⟩ := mem_biUnion.mp he
        obtain ⟨v,hv,hv',hvx⟩ := K.cross hd M lab (mem_erase.mp hl).1.symm
          (support_mono (K.sub _ _ _) hx₁) (sub_support (K.sub _ _ _ he') hxe)
        obtain ⟨rfl,hv''⟩ := hu' v hv ⟨l,hl,hv'⟩
        exact ⟨hvx,hv''⟩
      by_cases hj' : u ∈ V.ends j
      · exact ⟨site T lab u,fun _ hx => (hcross _ hx).1,.inr ⟨(K.endpoint hd M lab i u hu).1,
          mem_biUnion.mpr ⟨j,hj,(K.endpoint hd M lab j u hj').1⟩⟩⟩
      exact ⟨∅,fun _ hx => (hj' (hcross _ hx).2).elim,.inl rfl⟩
    obtain ⟨i,hi⟩ := ha
    have eq : C = {i} := eq_singleton_iff_unique_mem.mpr
      ⟨hi,fun _ h' => card_le_one.mp (show C.card ≤ 1 by omega) _ h' _ hi⟩
    simpa [eq] using h i

end
end Breakup.Ink

namespace Breakup.Ink
open Blocks Finset OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {k n r c : ℕ} {P F : Hypergraph k} {T : Pins P} {B R : Family F.order}
variable {J : Model F B R T} {A : Ends r J} {S : Care F B r}
variable {I U : Type} {a b : I → U} {w : I → Prop}
variable (K : Ink A) (hd : Disjoint T.a T.b) (M : ThreePorts.Labelled a b w)
variable (lab : Space P I U ≃ Fin n)

variable [Fintype I] [Fintype U]

include hd in
lemma safe (hk : 0 < k) (hp : 0 < r) (sp : Sparse B.card (pair a b))
    (hg : Drops F.edges.toFinset B R) (hn : B.Nonempty)
    {D : Family n} (h : ∀ i, S.rule.ok (K.old M lab i) D (site T lab (a i)) (site T lab (b i))) :
    Free F (univ.biUnion (K.part M lab)) D := by
  have hlocal (i : I) : Good S T lab (K.old M lab i) D := by
    refine ⟨(h i).1,fun v hv => ?_⟩
    rcases K.boundary hd M lab hk i hv (K.spare hd M lab hk v i) with he|he
    · rw [he]; exact (h i).2.1
    rw [he]; exact (h i).2.2
  have hf : ¬Copy B (univ.biUnion (K.old M lab) \ D) := by
    rintro ⟨p,hp'⟩
    have aux (e : ↥B) : ∃ i, e.val.map p ∈ K.old M lab i := by
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp (mem_sdiff.mp (hp' _ e.property)).1
      exact ⟨i,hi⟩
    choose f hf using aux
    let C := univ.image f
    have hc : C.card ≤ B.card := card_image_le.trans (by rw [card_univ,Fintype.card_coe])
    have hl : C.Nonempty := by
      obtain ⟨e,he⟩ := hn
      exact ⟨_,mem_image_of_mem f (mem_univ (⟨e,he⟩ : ↥B))⟩
    apply S.free (K.region hd M lab hk hp sp hlocal C hl hc).1
    refine ⟨p,?_⟩
    intro e he
    let z : ↥B := ⟨e,he⟩
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨_,mem_image_of_mem f (mem_univ z),hf z⟩,
      (mem_sdiff.mp (hp' _ he)).2⟩
  rintro ⟨q,hq⟩
  exact (K.total hd M lab univ).project hg hf ⟨q,fun e he => hq _ (List.mem_toFinset.mp he)⟩

include hd in
lemma exact_cost (hk : 0 < k) (hp : 0 < r) (sp : Sparse B.card (pair a b))
    (hg : Drops F.edges.toFinset B R) (hn : B.Nonempty) (hc : J.Runs S.rule true c) (t : ℕ) :
    Cover (pair a b) t ↔ ∃ D : Family n, D ⊆ univ.biUnion (K.part M lab) ∧
      D.card ≤ t + Fintype.card I * c ∧ Free F (univ.biUnion (K.part M lab)) D := by
  have hin : Function.Injective (site T lab) := by
    intro u v he
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.a.card by rwa [P.uniform _ T.ha])
    have h' : fiber lab (.inl u) x ∈ site T lab u := mem_map.mpr ⟨x,hx,rfl⟩
    exact site_inj lab h' (he ▸ h')
  refine link_account (S := S.rule) _ a b _ (K.old M lab) hin (K.spare hd M lab hk)
    (K.own hd M lab hk) ?_ (fun _ => K.safe hd M lab hk hp sp hg hn) t
  intro i
  have hi := hc (K.place M lab i)
  rw [K.left_eq M lab,K.right_eq hd M lab] at hi
  exact hi
end
end Breakup.Ink

namespace Breakup.Write
open OMA.S_arxiv_2502_06045 Blocks BitMachine
open scoped Classical
noncomputable section
variable {k r : ℕ} {F : Hypergraph k} {T : Pins F} {P : Hypergraph k} {B R : Family P.order}
variable {J : Model P B R T} {A : Ends r J} {g : ℕ}
variable (K : Ink A) (D : Three g)

abbrev RowId (F : Hypergraph k) := ↥(F.edges.toFinset)
def rowPerm (F : Hypergraph k) : RowId F ≃ Fin F.edges.toFinset.card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe F.edges.toFinset)

def size (F : Hypergraph k) (D : Three g) (x : Word) := (D.D.V.n x + D.D.I.n x) * F.order
def count (F : Hypergraph k) (D : Three g) (x : Word) := D.D.I.n x * F.edges.toFinset.card

def label (x : Word) : Space F (D.D.I.ty x) (D.D.V.ty x) ≃ Fin (size F D x) :=
  (((D.D.V.sum D.D.I).label x).prodCongr (Equiv.refl (Fin F.order))).trans finProdFinEquiv

def key (x : Word) : D.D.I.ty x × RowId F ≃ Fin (count F D x) :=
  ((D.D.I.label x).prodCongr (rowPerm F)).trans finProdFinEquiv

def serial (F : Hypergraph k) (i : ℕ) (f : RowId F) : ℕ :=
  (rowPerm F f).val + F.edges.toFinset.card * i

lemma key_val (x : Word) (i : D.D.I.ty x) (f : RowId F) :
    (key D x (i,f)).val = serial F (D.D.I.tag x i) f := rfl

def vertex (x : Word) (i : ℕ) (v : Fin F.order) : ℕ :=
  if v ∈ T.a then (K.front (ThreePorts.L (i < D.count x)) v).val + F.order * D.D.a x i else
  if v ∈ T.b then (K.back (ThreePorts.R (i < D.count x)) v).val + F.order * D.D.b x i else
  v.val + F.order * (D.D.V.n x + i)

lemma vertex_val (x : Word) (i : D.D.I.ty x) (v : Fin F.order) :
    (K.place (D.mark x) (label D x) i v).val = vertex K D x (D.D.I.tag x i) v := by
  rw [Ink.place_val,vertex]
  by_cases ha : v ∈ T.a
  · rw [if_pos ha,if_pos ha,← D.D.specA]
    rfl
  rw [if_neg ha,if_neg ha]
  by_cases hb : v ∈ T.b
  · rw [if_pos hb,if_pos hb,← D.D.specB]
    rfl
  rw [if_neg hb,if_neg hb]
  rfl

def blockEdge (x : Word) (p : D.D.I.ty x × RowId F) :=
  p.2.val.map (K.place (D.mark x) (label D x) p.1)

def row (x : Word) (z : ℕ) : Edge (size F D x) :=
  if hz : z < count F D x then blockEdge K D x ((key D x).symm ⟨z,hz⟩) else ∅

lemma row_key (x : Word) (p : D.D.I.ty x × RowId F) :
    row K D x (key D x p).val = blockEdge K D x p := by
  rw [row,dif_pos (key D x p).isLt,Fin.eta,Equiv.symm_apply_apply]

def bit (x : Word) (z j : ℕ) : Prop :=
  ∃ i < D.D.I.n x, ∃ f : RowId F, serial F i f = z ∧
    ∃ v ∈ f.val, vertex K D x i v = j

lemma spec (x : Word) (z : ℕ) (v : Fin (size F D x)) :
    bit K D x z v.val ↔ v ∈ row K D x z := by
  constructor
  · rintro ⟨i,hi,f,he,w,hw,hv⟩
    obtain ⟨g,rfl⟩ := D.D.I.recover x hi
    rw [← key_val] at he
    subst z
    rw [row_key]
    exact Finset.mem_map.mpr ⟨w,hw,Fin.ext ((vertex_val K D x g w).trans hv)⟩
  · intro hm
    by_cases hz : z < count F D x
    · obtain ⟨⟨i,f⟩,he⟩ := (key D x).surjective ⟨z,hz⟩
      have hval : (key D x (i,f)).val = z := congrArg Fin.val he
      rw [← hval,row_key] at hm
      obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hm
      exact ⟨_,D.D.I.tag_lt x i,f,hval,w,hw,(vertex_val K D x i w).symm⟩
    · simp [row,hz] at hm

def table (c : ℕ) : Rows k where
  order := size F D
  count := count F D
  threshold := fun x => D.D.cost x + D.D.I.n x * c
  live _ _ := True
  row := row K D
  bit := bit K D
  spec := spec K D
  uniform := by
    intro x i hi _
    rw [row,dif_pos hi,blockEdge,Finset.card_map]
    exact F.uniform _ (List.mem_toFinset.mp ((key D x).symm ⟨i,hi⟩).2.property)

lemma vertex_ok {A : Type} {E : Context A} {x : A → Word} (hx : Refines E source x)
    {i : A → ℕ} (hi : Number E i) (v : Fin F.order) :
    Number E (fun y => vertex K D (x y) (i y) v) := by
  have ht := hi.lt (D.small.reindex hx)
  have front : Number E (fun y => (K.front (ThreePorts.L (i y < D.count (x y))) v).val) := by
    apply (ht.number (Number.fixed _ (K.front 0 v).val) (Number.fixed _ (K.front 2 v).val)).congr
    intro y
    by_cases h : i y < D.count (x y) <;> simp [ThreePorts.L,h]
  have back : Number E (fun y => (K.back (ThreePorts.R (i y < D.count (x y))) v).val) := by
    apply (ht.number (Number.fixed _ (K.back 1 v).val) (Number.fixed _ (K.back 2 v).val)).congr
    intro y
    by_cases h : i y < D.count (x y) <;> simp [ThreePorts.R,h]
  by_cases ha : v ∈ T.a
  · simpa only [vertex,if_pos ha] using
      front.add ((Number.fixed E F.order).mul (D.D.first _ _ _ hx _ hi))
  by_cases hb : v ∈ T.b
  · simpa only [vertex,if_neg ha,if_pos hb] using
      back.add ((Number.fixed E F.order).mul (D.D.second _ _ _ hx _ hi))
  simpa only [vertex,if_neg ha,if_neg hb] using
    (Number.fixed E v.val).add ((Number.fixed E F.order).mul ((D.D.V.small.reindex hx).add hi))

lemma effective (c : ℕ) : (table K D c).Effective where
  order := (D.D.V.small.add D.D.I.small).mul (Number.fixed _ F.order)
  count := D.D.I.small.mul (Number.fixed _ F.edges.toFinset.card)
  threshold := D.D.budget.add (D.D.I.small.mul (Number.fixed _ c))
  live := fun _ _ _ _ _ _ => Test.fixed _ True
  bit := by
    intro A E x hx z j hz hj
    apply (D.D.I.small.reindex hx).exists_lt
      (fun y i => ∃ f : RowId F, serial F i f = z y ∧ ∃ v ∈ f.val, vertex K D (x y) i v = j y)
    intro B G π hg i hi
    apply Test.any_fixed (fun y f => serial F (i y) f = z (π y) ∧
      ∃ v ∈ f.val, vertex K D (x (π y)) (i y) v = j (π y))
    intro f
    have hn := (Number.fixed G (rowPerm F f).val).add
      ((Number.fixed G F.edges.toFinset.card).mul hi)
    apply (hn.eq (hz.reindex hg)).and
    apply Test.some_fixed f.val (fun y v => vertex K D (x (π y)) (i y) v = j (π y))
    exact fun v _ => (vertex_ok K D (hx.trans hg) hi v).eq (hj.reindex hg)

lemma exact_edges (c : ℕ) (x : Word) :
    ((table K D c).graph x).edges.toFinset =
      Finset.univ.biUnion (K.part (D.mark x) (label D x)) := by
  apply Finset.ext
  intro e
  refine ((table K D c).mem_graph x e).trans (Iff.trans ?_ Finset.mem_biUnion.symm)
  constructor
  · rintro ⟨z,hz,_,he⟩
    change row K D x z = e at he
    obtain ⟨⟨i,f⟩,hi⟩ := (key (F := F) D x).surjective ⟨z,hz⟩
    have heq : (key D x (i,f)).val = z := congrArg Fin.val hi
    rw [← heq,row_key] at he
    exact ⟨i,Finset.mem_univ _,mem_picture.mpr ⟨_,List.mem_toFinset.mp f.property,he⟩⟩
  · rintro ⟨i,_,hi⟩
    obtain ⟨f,hf,he⟩ := mem_picture.mp hi
    let p : D.D.I.ty x × RowId F := (i,⟨f,List.mem_toFinset.mpr hf⟩)
    exact ⟨_,(key D x p).isLt,True.intro,(row_key K D x p).trans he⟩

theorem correct (D : Three B.card) {c : ℕ} (hk : 0 < k) (hp : 0 < r) {S : Care P B r}
    (hg : Drops P.edges.toFinset B R) (hn : B.Nonempty)
    (hd : Disjoint T.a T.b) (hc : J.Runs S.rule true c) (x : Word) :
    D.D.yes x ↔ CanDelete P ((table K D c).instanceOf x) := by
  have ht := K.exact_cost hd (D.mark x) (label D x) hk hp (D.D.route x).sparse hg hn hc (D.D.cost x)
  rw [D.D.I.card] at ht
  let E := ((table K D c).graph x).edges.toFinset
  have he : E = Finset.univ.biUnion (K.part (D.mark x) (label D x)) := exact_edges K D c x
  change D.D.yes x ↔ ∃ Z : Family (size F D x),
    Z ⊆ E ∧ Z.card ≤ D.D.cost x + D.D.I.n x * c ∧ ¬ HasCopy P (E \ Z)
  erw [he]
  exact ht

theorem complete (hk : 3 ≤ k) (hp : 0 < r) {S : Care P B r}
    (hg : Drops P.edges.toFinset B R) (hn : B.Nonempty) (h : Built S R) : Cut.Complete P := by
  obtain ⟨Q,L,T,A,c,hd,hr,hm,ha⟩ := balanced_ends hk h
  obtain ⟨K⟩ := palette hk A ha hm
  intro W hW
  obtain ⟨D,hD⟩ := three_complete B.card W hW
  exact ⟨table K D c,effective K D c,fun x =>
    (hD x).trans (correct K D (by omega) hp hg hn hd hr x)⟩
end
end Breakup.Write

namespace Breakup
open Finset Blocks
open scoped Classical
noncomputable section

variable {n : ℕ}

structure Rate where
  d : ℕ
  p : ℕ
  pos : 0 < d

namespace Rate
variable (r : Rate)
def weight (X : Family n) := (support X).card * r.d
def toll (X : Family n) := X.card * r.p
def minAt (X Y : Family n) := r.weight Y + r.toll X = r.weight X + r.toll Y
def proper (X : Family n) := r.toll X < r.weight X
def bounds (X : Family n) :=
  ∀ Y ⊆ X, Y.Nonempty → r.weight X + r.toll Y ≤ r.weight Y + r.toll X

structure Maximal (X Y : Family n) : Prop where
  sub : Y ⊂ X
  live : Y.Nonempty
  ties : r.minAt X Y
  best : ∀ Z ⊂ X, r.minAt X Z → Z.card ≤ Y.card

structure Critical (X Y : Family n) : Prop extends r.Maximal X Y where
  bound : r.bounds X

variable {r} {X Y Z A B : Family n}
lemma order {α : Type} [DecidableEq α] (v e : α → ℕ) (S : Finset α)
    (he : ∀ x ∈ S, 0 < e x) (hs : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, v y * e x ≤ v x * e y := by
  induction S using Finset.induction_on with
  | empty => simp at hs
  | @insert a S ha ih =>
    have hpa := he a (mem_insert_self _ _)
    by_cases hn : S.Nonempty
    · obtain ⟨x,hx,h⟩ := ih (fun x hx => he _ (mem_insert_of_mem hx)) hn
      have hpx := he _ (mem_insert_of_mem hx)
      rcases le_total (v a * e x) (v x * e a) with hle|hle
      · refine ⟨x,mem_insert_of_mem hx,?_⟩
        intro y hy
        rcases mem_insert.mp hy with rfl|hy
        · exact hle
        exact h _ hy
      refine ⟨a,mem_insert_self _ _,?_⟩
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact le_rfl
      apply Nat.le_of_mul_le_mul_right _ hpx
      calc
        _ = v y * e x * e a := by ac_rfl
        _ ≤ v x * e y * e a := Nat.mul_le_mul_right _ (h y hy)
        _ = v x * e a * e y := by ac_rfl
        _ ≤ v a * e x * e y := Nat.mul_le_mul_right _ hle
        _ = _ := by ac_rfl
    rw [not_nonempty_iff_eq_empty.mp hn]
    exact ⟨a,by simp,fun y hy => by simp at hy; rw [hy]⟩

lemma diff (r : Rate) (hs : Y ⊆ X) :
    (support X).card * r.d = (support Y).card * r.d +
       ((support X).card - (support Y).card) * r.d ∧
    X.card * r.p = Y.card * r.p + r.p * (X.card - Y.card) := by
  have hv := card_le_card (support_mono hs)
  have he := card_le_card hs
  rw [mul_comm r.p (X.card - Y.card),← add_mul,← add_mul,Nat.add_sub_of_le hv,Nat.add_sub_of_le he]
  exact ⟨rfl,rfl⟩

lemma choose (hc : 2 ≤ X.card) : ∃ (r : Rate) (Y : Family n), r.Critical X Y := by
  let S := X.powerset.filter fun A => A.Nonempty ∧ ¬ X ⊆ A
  have mem (A) : A ∈ S ↔ A.Nonempty ∧ A ⊂ X := by
    simp only [S,mem_filter,mem_powerset,ssubset_def]
    tauto
  have hp (A) (ha : A ∈ S) : 0 < X.card - A.card :=
    Nat.sub_pos_of_lt (card_lt_card ((mem A).mp ha).2)
  have hn : S.Nonempty := by
    obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp hc
    exact ⟨{a},(mem _).mpr ⟨singleton_nonempty _,singleton_subset_iff.mpr ha,
      fun h => hne (mem_singleton.mp (h hb)).symm⟩⟩
  obtain ⟨A,ha,hu⟩ := order (fun B => (support X).card - (support B).card)
    (fun B => X.card - B.card) S hp hn
  let r : Rate := ⟨_,(support X).card - (support A).card,hp A ha⟩
  have ratio (B : Family n) (hb : B ∈ S) :
      r.weight X + r.toll B ≤ r.weight B + r.toll X := by
    have hh : ((support X).card - (support B).card)*r.d ≤
        r.p * (X.card - B.card) := hu B hb
    have hle := ((mem _).mp hb).2.1
    obtain ⟨hv,he⟩ := diff r hle
    unfold weight toll
    omega
  have hat : r.minAt X A := by
    have eq : ((support X).card - (support A).card)*r.d = r.p * (X.card - A.card) := rfl
    have hle := ((mem _).mp ha).2.1
    obtain ⟨hv,he⟩ := diff r hle
    unfold minAt weight toll
    omega
  let T := S.filter (r.minAt X)
  obtain ⟨Y,hy,hmax⟩ := exists_max_image T card ⟨A,mem_filter.mpr ⟨ha,hat⟩⟩
  obtain ⟨hy,hyy⟩ := mem_filter.mp hy
  obtain ⟨hh,hsub⟩ := (mem _).mp hy
  refine ⟨r,Y,⟨hsub,hh,hyy,?_⟩,?_⟩
  · intro Z hz ht
    by_cases hne : Z.Nonempty
    · exact hmax Z (mem_filter.mpr ⟨(mem _).mpr ⟨hne,hz⟩,ht⟩)
    simp [not_nonempty_iff_eq_empty.mp hne]
  intro B hb hne
  by_cases h : B = X
  · rw [h]
  exact ratio B ((mem _).mpr ⟨hne,ssubset_of_subset_of_ne hb h⟩)

lemma restrict (h : r.bounds X) (hy : Y ⊆ X) (hm : r.minAt X Y) : r.bounds Y := by
  intro W hw hn
  have := h W (Subset.trans hw hy) hn
  unfold minAt at hm
  omega

lemma compare (h : r.bounds X) (g : r.minAt X Y)
    (hs : Y ⊆ X) {q : Rate} (hc : q.Critical Y Z) : q.p * r.d ≤ r.p * q.d := by
  have hle := restrict h hs g Z hc.sub.1 hc.live
  have h₁ : 0 < Y.card - Z.card := Nat.sub_pos_of_lt (card_lt_card hc.sub)
  have h₂ : ((support Y).card - (support Z).card)*r.d ≤ (Y.card - Z.card)*r.p := by
    unfold weight toll at hle
    rw [Nat.sub_mul,Nat.sub_mul]
    omega
  have h₃ : ((support Y).card - (support Z).card)*q.d = (Y.card - Z.card)*q.p := by
    have := hc.ties
    unfold minAt weight toll at this
    rw [Nat.sub_mul,Nat.sub_mul]
    omega
  have hcap : q.p * r.d ≤ r.p * q.d := by
    apply Nat.le_of_mul_le_mul_left _ h₁
    rw [← mul_assoc,← h₃,← mul_assoc,mul_right_comm]
    exact Nat.mul_le_mul_right _ h₂
  exact hcap

end Rate
end
end Breakup

namespace Breakup.Rate
open Finset Blocks
open scoped Classical
noncomputable section
variable {n : ℕ} {r : Rate} {X Y A B Q Z U : Family n}

lemma intersect (hx : r.bounds X) (ha : A ⊆ X) (hb : B ⊆ X) (ht : r.minAt X A)
    (hu : r.minAt X B) (hi : (A ∩ B).Nonempty) :
    r.minAt X (A ∪ B) ∧ r.minAt X (A ∩ B) := by
  have h₁ := hx (A ∪ B) (union_subset ha hb) (hi.mono (Subset.trans inter_subset_left subset_union_left))
  have h₂ := hx (A ∩ B) (Subset.trans inter_subset_left ha) hi
  have hs : support (A ∩ B) ⊆ support A ∩ support B :=
    subset_inter (support_mono inter_subset_left) (support_mono inter_subset_right)
  have he : support (A ∪ B) = support A ∪ support B := union_biUnion
  have hv := Nat.mul_le_mul_right r.d
    ((Nat.add_le_add_left (card_le_card hs) (support A ∪ support B).card).trans
      (card_union_add_card_inter _ _).le)
  have hc := congrArg (· * r.p) (card_union_add_card_inter A B)
  simp only [add_mul] at hv hc
  unfold minAt at *
  unfold weight toll at *
  simp only [he] at h₁ ⊢
  omega

lemma Critical.coincide (h : r.Critical X A) (g : r.Critical X B)
    (hi : (A ∩ B).Nonempty) : A = B ∨ A ∪ B = X := by
  by_cases he : A ∪ B = X
  · exact .inr he
  have hh := intersect h.bound h.sub.1 g.sub.1 h.ties g.ties hi
  have hs := ssubset_of_subset_of_ne (union_subset h.sub.1 g.sub.1) he
  exact .inl ((eq_of_subset_of_card_le subset_union_left (h.best _ hs hh.1)).trans
    (eq_of_subset_of_card_le subset_union_right (g.best _ hs hh.1)).symm)

def Shore (r : Rate) (X Q : Family n) := Q ⊆ X ∧ r.Critical X (X \ Q)

lemma twice (h : Y ⊆ X) : X \ (X \ Y) = Y := by
  ext x
  simp only [mem_sdiff]
  have hh : x ∈ Y → x ∈ X := fun hx => h hx
  tauto

lemma Critical.out (h : r.Critical X Y) : r.Shore X (X \ Y) := by
  refine ⟨sdiff_subset,?_⟩
  rw [twice h.sub.1]; exact h

namespace Shore

lemma nonempty (h : r.Shore X Q) : Q.Nonempty := by
  by_contra he
  have hne := h.2.sub.2
  rw [not_nonempty_iff_eq_empty.mp he,sdiff_empty] at hne
  exact hne (Subset.refl _)

lemma size (h : r.Shore X Q) (g : r.Shore X U) : Q.card = U.card := by
  have := h.2.best _ g.2.sub g.2.ties
  have := g.2.best _ h.2.sub h.2.ties
  have := card_sdiff_add_card_eq_card h.1
  have := card_sdiff_add_card_eq_card g.1
  omega

lemma disjoint (h : r.Shore X Q) (g : r.Shore X U) (hne : Q ≠ U)
    (hle : Q.card * 2 ≤ X.card) : Disjoint Q U := by
  by_contra he
  have hp := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp he)
  have := h.size g
  have := card_union_add_card_inter Q U
  have hlt : ¬ X ⊆ Q ∪ U := fun hs => by have := card_le_card hs; omega
  obtain ⟨e,he',hu⟩ := not_subset.mp hlt
  rw [mem_union,not_or] at hu
  have hi := h.2.coincide g.2
    ⟨e,mem_inter.mpr ⟨mem_sdiff.mpr ⟨he',hu.1⟩,mem_sdiff.mpr ⟨he',hu.2⟩⟩⟩
  rcases hi with h₁|h₁
  · apply hne
    have h₂ := congrArg (fun V => X \ V) h₁
    rw [twice h.1,twice g.1] at h₂
    exact h₂
  obtain ⟨x,hx⟩ := not_disjoint_iff_nonempty_inter.mp he
  obtain ⟨hq,hv⟩ := mem_inter.mp hx
  have hm : x ∈ (X \ Q) ∪ (X \ U) := h₁.symm ▸ h.1 hq
  exact (mem_union.mp hm).elim (fun hh => (mem_sdiff.mp hh).2 hq) (fun hh => (mem_sdiff.mp hh).2 hv)

end Shore

def inside (X Q : Family n) := support Q \ support (X \ Q)

lemma diff_union (A B : Family n) : (support (A ∪ B)).card =
    (support A).card + (support B \ support A).card := by
  rw [support,union_biUnion,← card_union_of_disjoint disjoint_sdiff_self_right]
  congr 1
  ext
  simp [support]

lemma priv (hs : Q ⊆ X) : r.weight X = r.weight (X \ Q) + (inside X Q).card * r.d ∧
    r.toll X = r.toll (X \ Q) + r.toll Q := by
  have := diff_union (X \ Q) Q
  rw [sdiff_union_of_subset hs] at this
  unfold weight toll inside
  rw [this,add_mul,← add_mul _ _ r.p,card_sdiff_add_card_eq_card hs]
  exact ⟨rfl,rfl⟩

lemma close (h : r.bounds X) (hs : Q ⊆ X) (hn : (X \ Q).Nonempty) :
    (inside X Q).card * r.d ≤ r.toll Q ∧
      (r.toll Q ≤ (inside X Q).card * r.d → r.minAt X (X \ Q)) := by
  have h₀ := h _ sdiff_subset hn
  obtain ⟨h₁,h₂⟩ := priv (r := r) hs
  unfold minAt
  omega

lemma Shore.eq (h : r.Shore X Q) : (inside X Q).card * r.d = r.toll Q := by
  have := h.2.ties
  obtain ⟨h₁,h₂⟩ := priv (r := r) h.1
  unfold minAt at *
  omega

lemma Shore.price (h : r.Shore X Q) (hz : Z ⊆ Q) (hn : Z.Nonempty) :
    r.toll Z ≤ (support Z \ support (X \ Q)).card * r.d ∧
    ((support Z \ support (X \ Q)).card * r.d ≤ r.toll Z → Z = Q) := by
  have hs : X \ Q ∪ Z ⊆ X := union_subset sdiff_subset (Subset.trans hz h.1)
  have ht := h.2.bound _ hs (hn.mono subset_union_right)
  have h₀ := h.2.ties
  have hu : r.weight (X \ Q ∪ Z) =
      r.weight (X \ Q) + (support Z \ support (X \ Q)).card * r.d := by
    rw [weight,weight,diff_union,add_mul]
  have hv := Disjoint.mono_right hz (show Disjoint (X \ Q) Q from sdiff_disjoint)
  have he : r.toll (X \ Q ∪ Z) = r.toll (X \ Q) + r.toll Z := by
    simp only [toll,card_union_of_disjoint hv,add_mul]
  unfold minAt at h₀
  refine ⟨by omega,fun hle => ?_⟩
  have hh : r.minAt X (X \ Q ∪ Z) := by unfold minAt; omega
  by_cases he' : X \ Q ∪ Z = X
  · apply Subset.antisymm hz
    intro e he''
    have hm : e ∈ X \ Q ∪ Z := he'.symm ▸ h.1 he''
    exact (mem_union.mp hm).resolve_left (fun ha => (mem_sdiff.mp ha).2 he'')
  have hle' := h.2.best _ (ssubset_of_subset_of_ne hs he') hh
  rw [card_union_of_disjoint hv] at hle'
  have := card_pos.mpr hn
  omega

end
end Breakup.Rate

namespace Breakup.Rate
open Finset Blocks
open scoped Classical
noncomputable section
variable {n m : ℕ} {r : Rate} {X Y U T Q A B : Family n} {Z : Family m}
  {I : Type} {p : I → Place n m} {q : Place n m}

lemma Shore.recover (h : r.Shore X Q) (hu : U ⊆ X) (ht : T ⊆ Q) (hn : T.Nonempty)
    (he : U.card = T.card)
    (hv : (support T \ support (X \ Q)).card ≤ (inside X U).card) :
    T = Q ∧ r.Shore X U := by
  have hlt := card_lt_card h.2.sub
  have hp := card_pos.mpr h.2.live
  have hc := card_sdiff_add_card_eq_card h.1
  have hc' := card_sdiff_add_card_eq_card hu
  have ht' := card_le_card ht
  have hne : (X \ U).Nonempty := card_pos.mp (by omega)
  obtain ⟨h₁,h₂⟩ := close h.2.bound hu hne
  obtain ⟨h₃,h₄⟩ := h.price ht hn
  have hm := Nat.mul_le_mul_right r.d hv
  have h₅ : r.toll U = r.toll T := by rw [toll,toll,he]
  have heq := h₄ (by omega)
  subst T
  have hpo := card_pos.mpr hn
  refine ⟨rfl,hu,⟨ssubset_of_subset_of_ne sdiff_subset (fun h' => ?_),hne,
    h₂ (by omega),fun W hw hm' => ?_⟩,h.2.bound⟩
  · have := congrArg card h'
    omega
  have := h.2.best W hw hm'
  omega

def root (X Q : Family n) := support Q ∩ support (X \ Q)

lemma trim_root {f g : Place n m} (he : send f U = send g Q)
    (hv : (inside X Q).map g = (inside X U).map f) :
    (root X U).map f = (root X Q).map g := by
  have hs := congrArg support he
  rw [sent_support,sent_support] at hs
  have eq (A : Family n) : root X A = support A \ inside X A := by
    ext; simp [root,inside]
  rw [eq,eq,Finset.map_sdiff,Finset.map_sdiff,hs,hv]

lemma occupied (hq : ∀ e ∈ X, e.map q ∈ Z ∨ planted p (X \ B) (e.map q))
    (hp : Private p X B Z) (h : r.Shore X Q) (hb : B ⊆ X \ Q)
    {e : Edge n} (he : e ∈ X) (i : I) (hi : e.map q ∈ send (p i) Q) :
    ∃ U, r.Shore X U ∧ e ∈ U ∧ send q U = send (p i) Q ∧
      (root X U).map q = (root X Q).map (p i) := by
  let L := send q X ∩ send (p i) Q
  obtain ⟨U,hu,hU⟩ := pre (show L ⊆ send q X from inter_subset_left)
  obtain ⟨T,ht,hT⟩ := pre (show L ⊆ send (p i) Q from inter_subset_right)
  have heq := hU.trans hT.symm
  have hm : e.map q ∈ L := mem_inter.mpr ⟨mem_image_of_mem _ he,hi⟩
  have heu : e ∈ U := by
    obtain ⟨f,hf,hf'⟩ := mem_image.mp (show e.map q ∈ send q U by rwa [hU])
    exact map_injective _ hf' ▸ hf
  have hn : T.Nonempty := by
    obtain ⟨f,hf,_⟩ := mem_image.mp (show e.map q ∈ send (p i) T by rwa [hT])
    exact ⟨_,hf⟩
  have hec : U.card = T.card := by rw [← sent_size q U,heq,sent_size]
  have hs := congrArg support heq
  rw [sent_support,sent_support] at hs
  have hv : (support T \ support (X \ Q)).map (p i) ⊆ (inside X U).map q := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    have hxs := support_mono (Subset.trans ht h.1) hx
    have hxb : x ∉ support B := fun hh => hx' (support_mono hb hh)
    have hm' : p i x ∈ (support U).map q := by rw [hs]; exact mem_map.mpr ⟨_,hx,rfl⟩
    obtain ⟨v,hv,hv'⟩ := mem_map.mp hm'
    refine mem_map.mpr ⟨v,mem_sdiff.mpr ⟨hv,?_⟩,hv'⟩
    intro h'
    obtain ⟨a,ha,hva⟩ := mem_biUnion.mp h'
    obtain ⟨ha,hnu⟩ := mem_sdiff.mp ha
    have hxa : p i x ∈ a.map q := mem_map.mpr ⟨v,hva,hv'⟩
    rcases hq a ha with hz'|⟨j,b,hb',hbe⟩
    · exact hp.fresh i x hxs hxb (sub_support hz' hxa)
    have hxb' : p i x ∈ b.map (p j) := by rwa [hbe]
    obtain ⟨y,hy,hy'⟩ := mem_map.mp hxb'
    have hij := hp.single i x hxs hxb j y (sub_support (mem_sdiff.mp hb').1 hy) hy'.symm
    subst j
    have hx'' : x ∈ b := (p i).injective hy' ▸ hy
    have hh : b ∈ Q := by
      by_contra hnb
      exact hx' (sub_support (mem_sdiff.mpr ⟨(mem_sdiff.mp hb').1,hnb⟩) hx'')
    have ha' : a.map q ∈ send q U := by
      rw [hU]
      exact mem_inter.mpr ⟨mem_image_of_mem _ ha,mem_image.mpr ⟨b,hh,hbe⟩⟩
    obtain ⟨f,hf,hf'⟩ := mem_image.mp ha'
    exact hnu (map_injective _ hf' ▸ hf)
  obtain ⟨rfl',h₁⟩ := h.recover hu ht hn hec (by simpa only [card_map] using card_le_card hv)
  subst T
  refine ⟨U,h₁,heu,heq,trim_root heq (eq_of_subset_of_card_le hv ?_)⟩
  have hh := h.eq
  have hh' := h₁.eq
  unfold toll at hh hh'
  rw [hec] at hh'
  rw [card_map,card_map]
  exact Nat.le_of_mul_le_mul_right (hh'.trans hh.symm).le r.pos

end
end Breakup.Rate

namespace Breakup.Rate
open Finset Blocks
open scoped Classical
noncomputable section
variable {n m : ℕ} {r : Rate} {X Y U T Q A B : Family n} {Z : Family m}

def shores (r : Rate) (X : Family n) := X.powerset.filter (r.Shore X)
def core (r : Rate) (X : Family n) := X \ (r.shores X).biUnion id

lemma mem_shores : Q ∈ r.shores X ↔ r.Shore X Q := by
  rw [shores,mem_filter,mem_powerset]
  exact and_iff_right_of_imp (fun h => h.1)

lemma core_sub (r : Rate) (X : Family n) : r.core X ⊆ X := sdiff_subset
lemma Shore.exclude (h : r.Shore X Q) : r.core X ⊆ X \ Q := by
  intro e he
  obtain ⟨he,hn⟩ := mem_sdiff.mp he
  exact mem_sdiff.mpr ⟨he,fun hm => hn (mem_biUnion.mpr ⟨Q,mem_shores.mpr h,hm⟩)⟩

lemma removed {e : Edge n} (he : e ∈ X \ r.core X) : ∃ Q, r.Shore X Q ∧ e ∈ Q := by
  obtain ⟨he,hn⟩ := mem_sdiff.mp he
  have hh : e ∈ (r.shores X).biUnion id := by
    by_contra hh
    exact hn (mem_sdiff.mpr ⟨he,hh⟩)
  obtain ⟨Q,hq,hm⟩ := mem_biUnion.mp hh
  exact ⟨Q,mem_shores.mp hq,hm⟩

lemma remove_many (hx : r.bounds X) (S : Finset (Family n)) (hs : S ⊆ r.shores X)
    (hn : (X \ S.biUnion id).Nonempty) : r.minAt X (X \ S.biUnion id) := by
  induction S using Finset.induction_on with
  | empty => simp [minAt]
  | @insert Q S hq ih =>
    have h : r.Shore X Q := mem_shores.mp (hs (mem_insert_self _ _))
    have he : X \ (insert Q S).biUnion id = (X \ Q) ∩ (X \ S.biUnion id) := by
      rw [biUnion_insert]
      ext
      simp
      tauto
    rw [he] at hn ⊢
    exact (intersect hx sdiff_subset sdiff_subset h.2.ties
      (ih (Subset.trans (subset_insert _ _) hs) (hn.mono inter_subset_right)) hn).2

lemma core_min (hx : r.bounds X) (hn : (r.core X).Nonempty) : r.minAt X (r.core X) :=
  remove_many hx _ (Subset.refl _) hn

lemma Shore.fresh (h : r.Shore X Q) (hp : 0 < r.p) {e : Edge n} (he : e ∈ Q) :
    ∃ x ∈ e, x ∉ support (X \ Q) := by
  have hv := (h.price (singleton_subset_iff.mpr he) (singleton_nonempty _)).1
  simp only [support, singleton_biUnion,id_eq,toll,card_singleton,one_mul] at hv
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (e \ support (X \ Q)).card from by
    have hh : 0 < (e \ support (X \ Q)).card * r.d := hp.trans_le hv
    exact Nat.pos_of_mul_pos_right hh)
  exact ⟨_,mem_sdiff.mp hx⟩

lemma strip (hp : 0 < r.p) : Drops X (r.core X) ∅ := by
  refine ⟨core_sub _ _,?_,?_⟩
  · intro e he
    obtain ⟨Q,hq,hm⟩ := removed he
    obtain ⟨x,hx,hx'⟩ := hq.fresh hp hm
    exact ⟨x,hx,fun h => hx' (support_mono hq.exclude h)⟩
  intro m I p Z hpr _ q hq
  refine ⟨q,?_⟩
  intro e he
  rcases hq _ (core_sub _ _ he) with hm|⟨i,f,hf,heq⟩
  · exact hm
  obtain ⟨Q,hQ,hm⟩ := removed hf
  obtain ⟨U,hu,he',_⟩ := occupied hq hpr hQ hQ.exclude (core_sub _ _ he)
    i (mem_image.mpr ⟨f,hm,heq⟩)
  exact False.elim ((mem_sdiff.mp (hu.exclude he)).2 he')

structure Partition (r : Rate) (X : Family n) : Prop where
  live : (r.shores X).Nonempty
  small : ∀ Q, r.Shore X Q → Q.card * 2 ≤ X.card
  empty : r.core X = ∅

namespace Partition
variable (h : r.Partition X)
include h

lemma cover {e : Edge n} (he : e ∈ X) : ∃ Q, r.Shore X Q ∧ e ∈ Q :=
  removed (mem_sdiff.mpr ⟨he,by simp [h.empty]⟩)

lemma diff (hq : r.Shore X Q) (hu : r.Shore X U) (hne : Q ≠ U) : Disjoint Q U :=
  hq.disjoint hu hne (h.small _ hq)

lemma part {e : Edge n} (hq : r.Shore X Q) (hu : r.Shore X U) (he : e ∈ Q)
    (he' : e ∈ U) : Q = U := by
  by_contra hne
  exact disjoint_left.mp (h.diff hq hu hne) he he'

lemma whole (hb : B ⊆ X) (hn : B.Nonempty)
    (hh : ∀ e ∈ B, ∀ Q, r.Shore X Q → e ∈ Q → Q ⊆ B) : r.minAt X B := by
  let S := (r.shores X).filter (fun Q => ¬Q ⊆ B)
  obtain ⟨Q,hq⟩ := h.live
  have heq : B = X \ S.biUnion id := by
    ext e
    constructor
    · intro he
      refine mem_sdiff.mpr ⟨hb he,?_⟩
      intro he'
      obtain ⟨U,hu,hm⟩ := mem_biUnion.mp he'
      exact (mem_filter.mp hu).2 (hh e he U (mem_shores.mp (mem_filter.mp hu).1) hm)
    intro he
    obtain ⟨he,he'⟩ := mem_sdiff.mp he
    obtain ⟨U,hu,hm⟩ := h.cover he
    by_contra hn'
    exact he' (mem_biUnion.mpr ⟨U,mem_filter.mpr ⟨mem_shores.mpr hu,fun hs => hn' (hs hm)⟩,hm⟩)
  rw [heq] at hn ⊢
  exact remove_many (mem_shores.mp hq).2.bound _ (filter_subset _ _) hn

lemma alone (hq : r.Shore X Q) : r.minAt X Q := by
  apply h.whole hq.1 hq.nonempty
  intro e he U hu he'
  rw [h.part hq hu he he']

lemma pair (hq : r.Shore X Q) (hu : r.Shore X U) : r.minAt X (Q ∪ U) := by
  apply h.whole (union_subset hq.1 hu.1) (hq.nonempty.mono subset_union_left)
  intro e he T ht he'
  rcases mem_union.mp he with he|he
  · rw [h.part ht hq he' he]; exact subset_union_left
  rw [h.part ht hu he' he]; exact subset_union_right

end Partition
end
end Breakup.Rate

namespace Breakup.Rate
open Finset Blocks
open scoped Classical
noncomputable section
variable {n m : ℕ} {r : Rate} {X Y U T Q A B : Family n} {Z : Family m}

lemma root_weight (h : r.Shore X Q) (hm : r.minAt X Q) :
    (root X Q).card * r.d + r.toll X = r.weight X := by
  have hc : (root X Q).card + (inside X Q).card = (support Q).card := by
    rw [root,inside,← card_union_of_disjoint (Disjoint.mono_left inter_subset_right
      disjoint_sdiff_self_right)]
    congr 1
    ext; simp; tauto
  have ht := congrArg (· * r.d) hc
  rw [add_mul] at ht
  have he := h.eq
  unfold minAt at hm
  change _ = r.weight Q at ht
  omega

namespace Partition
variable (h : r.Partition X)
include h

lemma root_pair (hq : r.Shore X Q) (hu : r.Shore X U) (hne : Q ≠ U) :
    root X Q = support Q ∩ support U := by
  have hs : U ⊆ X \ Q := fun e he => mem_sdiff.mpr
    ⟨hu.1 he,fun h' => disjoint_left.mp (h.diff hq hu hne) h' he⟩
  symm
  apply eq_of_subset_of_card_le (inter_subset_inter (Subset.refl _) (support_mono hs))
  have h₁ := h.alone hq
  have h₂ := h.alone hu
  have h₃ := h.pair hq hu
  have h₄ := root_weight hq h₁
  have hh : support (Q ∪ U) = support Q ∪ support U := union_biUnion
  have hc := congrArg (· * r.d) (card_union_add_card_inter (support Q) (support U))
  rw [add_mul,add_mul] at hc
  unfold minAt toll weight at h₁ h₂ h₃
  unfold toll weight root at h₄
  rw [hh,card_union_of_disjoint (h.diff hq hu hne),add_mul] at h₃
  exact Nat.le_of_mul_le_mul_right (by omega) r.pos

lemma same (hq : r.Shore X Q) (hu : r.Shore X U) : root X Q = root X U := by
  by_cases he : Q = U
  · rw [he]
  rw [h.root_pair hq hu he,h.root_pair hu hq (Ne.symm he),inter_comm]

lemma drop (hp : 0 < r.p) (hq : r.Shore X Q) : Drops X Q {root X Q} := by
  have aux (e) (he : e ∈ X \ Q) : ∃ U, r.Shore X U ∧ e ∈ U ∧ U ≠ Q ∧ Q ⊆ X \ U := by
    obtain ⟨he,he'⟩ := mem_sdiff.mp he
    obtain ⟨U,hu,hm⟩ := h.cover he
    have hn : U ≠ Q := by rintro rfl; contradiction
    exact ⟨U,hu,hm,hn,fun x hx =>
      mem_sdiff.mpr ⟨hq.1 hx,fun hx' => disjoint_left.mp (h.diff hu hq hn) hx' hx⟩⟩
  refine ⟨hq.1,?_,?_⟩
  · intro e he
    obtain ⟨U,hu,hm,_,hs⟩ := aux _ he
    obtain ⟨x,hx,hx'⟩ := hu.fresh hp hm
    exact ⟨x,hx,fun hx'' => hx' (support_mono hs hx'')⟩
  intro m I p Z hpriv huniq q hh
  by_contra hn
  let W := (r.shores X).filter (fun A => ¬ Copy A Z)
  have hw : Q ∈ W := mem_filter.mpr ⟨mem_shores.mpr hq,hn⟩
  let R := fun A B => ∃ i, send q A = send (p i) B ∧
    (root X Q).map q = (root X Q).map (p i)
  apply squeeze (R := R) hw
  · intro A ha
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    have hA := mem_shores.mp ha
    have hm : ¬ ∀ e ∈ A, e.map q ∈ Z := fun h' => ha' ⟨q,h'⟩
    push Not at hm
    obtain ⟨e,he,he'⟩ := hm
    obtain ⟨i,f,hf,hf'⟩ := (hh e (hA.1 he)).resolve_left he'
    obtain ⟨U,hu,hm,hne,hs⟩ := aux _ hf
    obtain ⟨T,ht,ht',heq,hr⟩ := occupied hh hpriv hu hs (hA.1 he) i (mem_image.mpr ⟨f,hm,hf'⟩)
    have heA := h.part hA ht he ht'
    subst T
    rw [h.same hA hq,h.same hu hq] at hr
    exact ⟨U,mem_filter.mpr ⟨mem_shores.mpr hu,fun h' => ha' (rewind heq.subset h')⟩,
      hne,i,heq,hr⟩
  rintro A _ B _ T ⟨i,hi,h₁⟩ ⟨j,hj,h₂⟩
  have he := huniq _ (mem_singleton_self _) i j (h₁.symm.trans h₂)
  subst j
  exact sent_inj q (hi.trans hj.symm)

end Partition
end
end Breakup.Rate

namespace Breakup.Rate
open Finset Blocks
open scoped Classical
noncomputable section
variable {n m : ℕ} {r : Rate} {X Y U T Q A B : Family n} {Z : Family m}

lemma Critical.size (h : r.Critical X Y) (g : r.Critical X A) : Y.card = A.card :=
  le_antisymm (g.best _ h.sub h.ties) (h.best _ g.sub g.ties)

lemma Critical.apart (h : r.Critical X Y) (g : r.Critical X A) (hne : Y ≠ A)
    (hs : Y.card * 2 < X.card) : Disjoint Y A := by
  by_contra hh
  have he := (h.coincide g (not_disjoint_iff_nonempty_inter.mp hh)).resolve_left hne
  have := h.size g
  have ht := card_union_le Y A
  rw [he] at ht
  omega

lemma Critical.copy (h : r.Critical X Y) (hb : B ⊆ X) {f g : Place n m}
    (he : send f Y = send g B) : r.Critical X B := by
  have hc : Y.card = B.card := by rw [← sent_size f Y,he,sent_size]
  have hv : (support Y).card = (support B).card := by
    have he' := congrArg support he
    rw [sent_support,sent_support] at he'
    rw [← card_map (s := support Y) (f := f),he',card_map]
  have hlt := card_lt_card h.sub
  have ht := h.ties
  have hn := card_pos.mpr h.live
  refine ⟨⟨ssubset_of_subset_of_ne hb (fun heq => by subst B; omega),card_pos.mp (by omega),
    ?_,fun W hw hh => (h.best _ hw hh).trans hc.le⟩,h.bound⟩
  unfold minAt weight toll at ht ⊢
  rwa [hc,hv] at ht

lemma alt (h : r.Critical X Y) (g : r.Critical X A) (hs : Y.card * 2 < X.card)
    {q p : Place n m} (he : send q (X \ A) = send p (X \ Y)) (hold : Copy A Z) : Copy Y Z := by
  by_contra hn
  let W := X.powerset.filter fun B => r.Critical X B ∧ ¬ Copy B Z
  have hw : Y ∈ W := mem_filter.mpr ⟨mem_powerset.mpr h.sub.1,h,hn⟩
  apply squeeze (R := fun B C => send q B = send p C) hw
  · intro B hb
    obtain ⟨hb,hb'⟩ := (mem_filter.mp hb).2
    have hh := hb.apart g (fun he' => hb' (he'.symm ▸ hold)) (by rw [← h.size hb]; exact hs)
    have hsub : B ⊆ X \ A := fun e he' =>
      mem_sdiff.mpr ⟨hb.sub.1 he',disjoint_left.mp hh he'⟩
    have hsend := (sent_sub (p := q)).mpr hsub
    rw [he] at hsend
    obtain ⟨C,hc,hc'⟩ := pre hsend
    have hs' := Subset.trans hc sdiff_subset
    refine ⟨C,mem_filter.mpr ⟨mem_powerset.mpr hs',hb.copy hs' hc'.symm,
      fun h' => hb' (rewind hc'.symm.subset h')⟩,?_,hc'.symm⟩
    intro hn'
    subst C
    obtain ⟨e,he'⟩ := h.live
    exact (mem_sdiff.mp (hc he')).2 he'
  intro B _ C _ T h₁ h₂
  exact sent_inj q (h₁.trans h₂.symm)

lemma big_drop (hp : 0 < r.p) (h : r.Critical X Y) (hs : Y.card * 2 < X.card) :
    Drops X Y ∅ := by
  have aux (e) (he : e ∈ X \ Y) : ∃ x ∈ e, x ∉ support Y := by
    simpa only [twice h.sub.1] using h.out.fresh hp he
  refine ⟨h.sub.1,aux,?_⟩
  intro m I p Z hpriv _ q hh
  by_cases hall : ∀ e ∈ X, e.map q ∈ Z
  · exact ⟨q,fun _ he => hall _ (h.sub.1 he)⟩
  push Not at hall
  obtain ⟨e,he,he'⟩ := hall
  obtain ⟨i,f,hf,hfe⟩ := (hh e he).resolve_left he'
  have hy : Y ⊆ X \ (X \ Y) := by rw [twice h.sub.1]
  obtain ⟨U,hu,heu,heq,_⟩ := occupied hh hpriv h.out hy he i (mem_image.mpr ⟨f,hf,hfe⟩)
  have hsu : send q (X \ (X \ U)) = send (p i) (X \ Y) := by rw [twice hu.1,heq]
  refine alt h hu.2 hs hsu ⟨q,?_⟩
  intro a ha
  obtain ⟨ha,ha'⟩ := mem_sdiff.mp ha
  rcases hh _ ha with hz|⟨j,b,hb,hbe⟩
  · exact hz
  obtain ⟨T,ht,hat,heq',_⟩ := occupied hh hpriv h.out hy ha j (mem_image.mpr ⟨b,hb,hbe⟩)
  have hn : (U ∩ T).Nonempty := by
    have hh₁ := h.size hu.2
    have hh₂ := hu.size ht
    have hh₃ := card_sdiff_add_card_eq_card hu.1
    have hh₄ := card_le_card (union_subset hu.1 ht.1)
    have hh₅ := card_union_add_card_inter U T
    exact card_pos.mp (by omega)
  obtain ⟨c,hc⟩ := hn
  have hi : c.map q ∈ send (p i) (X \ Y) := by
    rw [← heq]
    exact mem_image_of_mem _ (mem_inter.mp hc).1
  have hj : c.map q ∈ send (p j) (X \ Y) := by
    rw [← heq']
    exact mem_image_of_mem _ (mem_inter.mp hc).2
  obtain ⟨d,hd,hd'⟩ := mem_image.mp hi
  obtain ⟨l,hl,hl'⟩ := mem_image.mp hj
  obtain ⟨x,hx,hx'⟩ := aux _ hd
  have hxm : p i x ∈ l.map (p j) := by rw [hl',← hd']; exact mem_map.mpr ⟨_,hx,rfl⟩
  obtain ⟨y,hy,hy'⟩ := mem_map.mp hxm
  have hij := hpriv.single i x (sub_support (mem_sdiff.mp hd).1 hx) hx' j y
    (sub_support (mem_sdiff.mp hl).1 hy) hy'.symm
  subst j
  have het := sent_inj q (heq.trans heq'.symm)
  exact False.elim (ha' (het.symm ▸ hat))

end
end Breakup.Rate

namespace Breakup
open Finset Blocks OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {n k : ℕ} {r : Rate} {X Y U T Q A B : Family n} {F : Hypergraph k}

structure Pattern (k : ℕ) (X : Family n) : Prop where
  uni : uniformFamily k X
  many : 2 ≤ X.card
  loss : (support X).card < X.card * k

lemma max_v (hu : uniformFamily k X) : (support X).card ≤ X.card * k := by
  induction X using Finset.induction_on with
  | empty => simp [support]
  | @insert a X ha ih =>
    have h := ih (fun e he => hu e (mem_insert_of_mem he))
    have hc := hu a (mem_insert_self _ _)
    have he : support (insert a X) = a ∪ support X := by rw [support,biUnion_insert]; rfl
    rw [he,card_insert_of_notMem ha,add_mul,one_mul]
    have := card_union_le a (support X)
    omega

lemma pattern (hn : ¬IsMatching F) : Pattern k F.edges.toFinset := by
  unfold IsMatching at hn
  push Not at hn
  obtain ⟨a,ha,b,hb,hne,hd⟩ := hn
  have hu : uniformFamily k F.edges.toFinset := fun _ hf => F.uniform _ (List.mem_toFinset.mp hf)
  have ha' := List.mem_toFinset.mpr ha
  have hb' := List.mem_toFinset.mpr hb
  refine ⟨hu,one_lt_card.mpr ⟨a,ha',b,hb',hne⟩,?_⟩
  let W := F.edges.toFinset.erase a
  have hs : support F.edges.toFinset = a ∪ support W := by
    have he := congrArg support (insert_erase ha')
    rw [support,biUnion_insert] at he
    exact he.symm
  have hc := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hd)
  have hl := hc.trans_le (card_le_card (inter_subset_inter (Subset.refl a)
    (sub_support (show b ∈ W from mem_erase.mpr ⟨hne.symm,hb'⟩))))
  have hi := max_v (X := W) (k := k) (fun _ h => hu _ (mem_erase.mp h).2)
  have hm : F.edges.toFinset.card = W.card + 1 := (card_erase_add_one ha').symm
  rw [hs,hm,add_mul,one_mul]
  have ht := card_union_add_card_inter a (support W)
  rw [F.uniform _ ha] at ht
  omega

namespace Rate
def balanced (r : Rate) (k : ℕ) (X : Family n) :=
  r.weight X + r.p = k * r.d + r.toll X

lemma singleton_le (hx : Pattern k X) (h : r.bounds X) :
    r.weight X + r.p ≤ k * r.d + r.toll X := by
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < X.card by have := hx.many; omega)
  have ht := h _ (singleton_subset_iff.mpr he) (singleton_nonempty _)
  have hv : r.weight {e} = k * r.d := by simp [weight,support,hx.uni _ he]
  have he' : r.toll {e} = r.p := by simp [toll]
  rwa [hv,he'] at ht

lemma positive (hx : Pattern k X) (h : r.bounds X) : 0 < r.p := by
  obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp hx.many
  have hs : a ⊂ support X := by
    refine ⟨sub_support ha,fun h' => hne.symm (eq_of_subset_of_card_le
      (Subset.trans (sub_support hb) h') (by rw [hx.uni _ ha,hx.uni _ hb]))⟩
  have hl := Nat.mul_lt_mul_of_pos_right (card_lt_card hs) r.pos
  rw [hx.uni _ ha] at hl
  have hh := singleton_le hx h
  by_contra! hp
  have hp' := Nat.eq_zero_of_le_zero hp
  unfold weight toll at hh
  rw [hp',mul_zero] at hh
  omega

lemma capped (hx : Pattern k X) (h : r.Critical X Y) : r.p ≤ k * r.d := by
  let U := X \ Y
  have hu : r.Shore X U := h.out
  have hh := max_v (k := k) (X := U) (fun _ he => hx.uni _ (hu.1 he))
  have hm := Nat.mul_le_mul_right r.d ((card_le_card
    (show inside X U ⊆ support U from sdiff_subset)).trans hh)
  rw [hu.eq,mul_assoc] at hm
  exact Nat.le_of_mul_le_mul_left hm (card_pos.mpr hu.nonempty)

lemma inherit_pattern (hx : Pattern k X) (h : r.Critical X Y) (ha : A ⊆ X)
    (ht : r.minAt X A) (hc : 2 ≤ A.card) : Pattern k A := by
  refine ⟨fun _ he => hx.uni _ (ha he),hc,?_⟩
  have hl := singleton_le hx h.bound
  have hh := capped hx h
  have hb : r.weight A < A.card * (k*r.d) := by
    unfold minAt at ht
    by_cases he : r.p = k*r.d
    · have h₀ := Nat.mul_lt_mul_of_pos_right hx.loss r.pos
      rw [mul_assoc,← he] at h₀
      rw [← he]
      change r.weight A < r.toll A
      change r.weight X < r.toll X at h₀
      omega
    have h₀ : r.weight A + r.p ≤ k*r.d + A.card*r.p := by
      change r.weight A + r.p ≤ k*r.d + r.toll A
      omega
    have h₁ := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne hh he)
      (show 0 < A.card - 1 by omega)
    rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul] at h₁
    have h₂ := Nat.mul_le_mul_right r.p (show 1 ≤ A.card by omega)
    have h₃ := Nat.mul_le_mul_right (k*r.d) (show 1 ≤ A.card by omega)
    rw [one_mul] at h₂ h₃
    omega
  unfold weight at hb
  rw [← mul_assoc] at hb
  exact Nat.lt_of_mul_lt_mul_right hb

lemma bal_cap (hx : Pattern k X) (h : r.balanced k X) : r.p < k * r.d := by
  by_contra! he
  have hh := Nat.mul_le_mul_right r.p (show 1 ≤ X.card by have := hx.many; omega)
  rw [one_mul] at hh
  have h₀ := Nat.mul_le_mul_left (X.card - 1) he
  rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul] at h₀
  have h₁ := Nat.mul_le_mul_right (k*r.d) (show 1 ≤ X.card by have := hx.many; omega)
  rw [one_mul] at h₁
  have h₂ := Nat.mul_lt_mul_of_pos_right hx.loss r.pos
  rw [mul_assoc] at h₂
  unfold balanced weight toll at h
  omega

end Rate
end
end Breakup

namespace Breakup
open Finset Blocks
open scoped Classical
noncomputable section
variable {n k : ℕ} {r : Rate} {X Y U T Q A B : Family n} {o : Edge n}

structure Crown (X : Family n) (k j : ℕ) (o : Edge n) : Prop where
  mem : o ∈ X
  pos : 0 < j
  lt : j < k
  sites : ∀ e ∈ X, e ≠ o → (e ∩ o).card = j
  priv : ∀ e ∈ X, e ≠ o → ∀ f ∈ X, e ≠ f → e ∩ f ⊆ o

namespace Rate

lemma small_shores (h : r.Critical X Y) (hs : (X \ Y).card = 1)
    {e : Edge n} (he : e ∈ X) (hn : e ∉ r.core X) : r.Shore X {e} := by
  obtain ⟨Q,hq,hm⟩ := removed (mem_sdiff.mpr ⟨he,hn⟩)
  have heq := eq_singleton_iff_unique_mem.mpr
    ⟨hm,fun _ h' => card_le_one.mp (show Q.card ≤ 1 from (hq.size h.out).trans_le hs.le) _ h' _ hm⟩
  rwa [← heq]

lemma above_core (h : r.Critical X Y) (hs : (X \ Y).card = 1)
    (ha : A ⊆ X) (hn : A.Nonempty) (hm : r.core X ⊆ A) : r.minAt X A := by
  let S := (X \ A).image fun e => ({e} : Family n)
  have heq : X \ S.biUnion id = A := by
    ext e
    have he : e ∈ A → e ∈ X := fun he => ha he
    simp [S]
    tauto
  have hsub : S ⊆ r.shores X := by
    intro Z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    obtain ⟨he,hn'⟩ := mem_sdiff.mp he
    exact mem_shores.mpr (small_shores h hs he (fun hm' => hn' (hm hm')))
  simpa only [heq] using remove_many h.bound S hsub (by rwa [heq])

lemma singleton_bal (hx : Pattern k X) (ho : o ∈ X) (hs : r.minAt X {o}) :
    r.balanced k X := by
  simp only [balanced,weight,toll]
  unfold minAt weight toll at hs
  simpa [support,hx.uni _ ho] using hs.symm

lemma singleton_bal_aux (hx : Pattern k X) (hb : r.balanced k X) {o : Edge n}
    (ho : o ∈ X) : r.minAt X {o} := by
  unfold minAt weight toll
  simpa [support,hx.uni _ ho] using (show k*r.d + X.card*r.p = (support X).card*r.d + r.p from
    Eq.symm hb)

lemma crown (hx : Pattern k X) (h : r.Critical X Y) (hs : (X \ Y).card = 1)
    (hc : (r.core X).card ≤ 1) :
    r.balanced k X ∧ ∃ j o, Crown X k j o ∧ r.p + j * r.d = k * r.d := by
  have pick : ∃ o ∈ X, r.core X ⊆ {o} := by
    by_cases hn : (r.core X).Nonempty
    · obtain ⟨o,ho⟩ := hn
      exact ⟨o,core_sub _ _ ho,fun e he => mem_singleton.mpr (card_le_one.mp hc _ he _ ho)⟩
    obtain ⟨o,ho⟩ := card_pos.mp (show 0 < X.card by have := hx.many; omega)
    exact ⟨o,ho,by simp [not_nonempty_iff_eq_empty.mp hn]⟩
  obtain ⟨o,ho,hm⟩ := pick
  have h₀ := above_core h hs (singleton_subset_iff.mpr ho) (singleton_nonempty _) hm
  have hb := singleton_bal hx ho h₀
  have h₁ (e) (he : e ∈ X) (hne : e ≠ o) :
      r.p + (e ∩ o).card * r.d = k * r.d := by
    have ht := above_core h hs (insert_subset he (singleton_subset_iff.mpr ho))
      (insert_nonempty _ _) (Subset.trans hm (subset_insert _ _))
    have hv : support {e,o} = e ∪ o := by simp [support]
    have ha := congrArg (· * r.d) (card_union_add_card_inter e o)
    have hh := hb
    unfold minAt at ht
    unfold balanced at hh
    unfold weight toll at ht hh
    rw [hv,card_pair hne] at ht
    rw [hx.uni _ he,hx.uni _ ho,add_mul,add_mul] at ha
    rw [two_mul] at ht
    omega
  obtain ⟨e,he,hne⟩ := exists_mem_ne hx.many o
  let j := (e ∩ o).card
  have hj : r.p + j * r.d = k * r.d := h₁ e he hne
  have hp := positive hx h.bound
  have hl := bal_cap hx hb
  have hc' (f) (hf : f ∈ X) (hfo : f ≠ o) : (f ∩ o).card = j := by
    exact Nat.eq_of_mul_eq_mul_right r.pos (Nat.add_left_cancel ((h₁ _ hf hfo).trans hj.symm))
  refine ⟨hb,j,o,⟨ho,?_,?_,hc',?_⟩,hj⟩
  · by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,zero_mul] at hj
    omega
  · exact Nat.lt_of_mul_lt_mul_right (show j * r.d < k * r.d by omega)
  intro f hf hfo a ha hfa
  have ht := small_shores h hs hf (fun h' => hfo (mem_singleton.mp (hm h')))
  have hr := root_weight ht (singleton_bal_aux hx hb hf)
  have hs₁ : f ∩ o ⊆ root X {f} := by
    rw [root,show support ({f} : Family n) = f by simp [support]]
    exact inter_subset_inter (Subset.refl _) (sub_support (mem_sdiff.mpr ⟨ho,by simpa using hfo.symm⟩))
  have hs₂ : root X {f} ⊆ f ∩ o := by
    have hh := hb
    unfold balanced at hh
    have heq := eq_of_subset_of_card_le hs₁ (Nat.le_of_mul_le_mul_right
      (show (root X {f}).card * r.d ≤ (f ∩ o).card * r.d by rw [hc' _ hf hfo]; omega) r.pos)
    exact heq.symm.subset
  refine Subset.trans ?_ (Subset.trans hs₂ inter_subset_right)
  rw [root,show support ({f} : Family n) = f by simp [support]]
  exact inter_subset_inter (Subset.refl _) (sub_support (mem_sdiff.mpr ⟨ha,by simpa using hfa.symm⟩))

end Rate
end
end Breakup

namespace Breakup.Rate
open Finset Blocks
variable {n : ℕ} {r : Rate} {X Y Z : Family n}

def wide (r : Rate) (X : Family n) := r.toll X + r.d < r.weight X

lemma down (h : r.bounds X) (h' : r.wide X) (g : r.minAt X Y)
    (hs : Y ⊆ X) {q : Rate} (hc : q.Critical Y Z) : q.wide Y := by
  have hcap := compare h g hs hc
  have hh : Y.card * r.p + r.d < (support Y).card * r.d := by
    unfold minAt at g
    unfold wide at h'
    change r.toll Y + r.d < r.weight Y
    omega
  unfold wide weight toll
  refine Nat.lt_of_mul_lt_mul_right (show _ * r.d < _ * r.d from ?_)
  rw [add_mul,mul_assoc,mul_right_comm (support Y).card,mul_comm q.d r.d]
  have := Nat.mul_lt_mul_of_pos_right hh q.pos
  rw [add_mul,mul_assoc] at this
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ hcap) _).trans_lt this
end Breakup.Rate

namespace Breakup
open Finset Blocks
open scoped Classical
noncomputable section
variable {n k : ℕ} {r s : Rate} {X Y U T Q A B R : Family n}

structure Marks (k : ℕ) (r : Rate) (X R : Family n) : Prop where
  inX : ∀ J ∈ R, J ⊆ support X
  nested : ∀ J ∈ R, ∀ K ∈ R, J ⊆ K ∨ K ⊆ J
  live : ∀ J ∈ R, 2 ≤ J.card
  limit : ∀ J ∈ R, J.card * r.d + r.p ≤ k * r.d
  below : ∀ J ∈ R, ∀ e ∈ X, J ⊆ e → J.card * r.d + r.p < k * r.d

lemma blank : Marks k r X ∅ := by constructor <;> simp

lemma lift_cap {a : ℕ} (hs : s.p * r.d ≤ r.p * s.d) :
    (a*r.d+r.p ≤ k*r.d → a*s.d+s.p ≤ k*s.d) ∧
    (a*r.d+r.p < k*r.d → a*s.d+s.p < k*s.d) := by
  have h (b : ℕ) : (b*s.d)*r.d = (b*r.d)*s.d := mul_right_comm _ _ _
  constructor
  · intro he
    apply Nat.le_of_mul_le_mul_right _ r.pos
    have := Nat.mul_le_mul_right s.d he
    rw [add_mul,h,h]
    rw [add_mul] at this
    omega
  intro he
  have := Nat.mul_lt_mul_of_pos_right he s.pos
  refine Nat.lt_of_mul_lt_mul_right (show _ * r.d < _ * r.d from ?_)
  rw [add_mul,h,h]
  rw [add_mul] at this
  omega

lemma Marks.lower (h : Marks k r X R) (hs : s.p * r.d ≤ r.p * s.d) : Marks k s X R :=
  ⟨h.inX,h.nested,h.live,fun _ hj => (lift_cap hs).1 (h.limit _ hj),
    fun _ hj _ he hh => (lift_cap hs).2 (h.below _ hj _ he hh)⟩

lemma Marks.trace (h : Marks k r X R) (hs : Y ⊆ X) : Marks k r Y (trace R Y) :=
  ⟨fun _ hj => (mem_filter.mp hj).2,
    fun _ hj _ hl => h.nested _ (mem_filter.mp hj).1 _ (mem_filter.mp hl).1,
    fun _ hj => h.live _ (mem_filter.mp hj).1,
    fun _ hj => h.limit _ (mem_filter.mp hj).1,
    fun _ hj _ he => h.below _ (mem_filter.mp hj).1 _ (hs he)⟩

namespace Rate.Partition
variable (h : r.Partition X)
include h

lemma pick (hm : Marks k r X R) :
    ∃ Q, r.Shore X Q ∧ ∀ J ∈ trace R Q, J ⊆ root X Q := by
  obtain ⟨B,hb⟩ := h.live
  have hh := mem_shores.mp hb
  let W := R.filter (fun J => ¬ J ⊆ root X B)
  by_cases hn : W.Nonempty
  · obtain ⟨J,hj,hmin⟩ := exists_min_image W card hn
    obtain ⟨hj,hh'⟩ := mem_filter.mp hj
    obtain ⟨x,hx,hx'⟩ := not_subset.mp hh'
    obtain ⟨e,he,hm'⟩ := mem_biUnion.mp (hm.inX J hj hx)
    obtain ⟨U,hu,he'⟩ := h.cover he
    obtain ⟨f,hf⟩ := hu.2.live
    obtain ⟨Q,hq,hf'⟩ := h.cover (mem_sdiff.mp hf).1
    have hne : Q ≠ U := by rintro rfl; exact (mem_sdiff.mp hf).2 hf'
    have hn' : x ∉ support Q := by
      intro hxq
      apply hx'
      rw [h.same hh hq,h.root_pair hq hu hne]
      exact mem_inter.mpr ⟨hxq,sub_support he' hm'⟩
    refine ⟨Q,hq,?_⟩
    intro K hk
    obtain ⟨hk,hks⟩ := mem_filter.mp hk
    rw [h.same hq hh]
    by_contra hnot
    have hle := hmin K (mem_filter.mpr ⟨hk,hnot⟩)
    have hsub : J ⊆ K := (hm.nested J hj K hk).elim id
      (fun hs => (eq_of_subset_of_card_le hs hle).symm.subset)
    exact hn' (hks (hsub hx))
  refine ⟨B,hh,?_⟩
  intro J hj
  by_contra h'
  exact hn ⟨J,mem_filter.mpr ⟨(mem_filter.mp hj).1,h'⟩⟩

lemma add (hx : Pattern k X) (hp : r.wide X) (hq : r.Shore X Q) (hc : 2 ≤ Q.card)
    (hm : Marks k r X R) (hfit : ∀ J ∈ trace R Q, J ⊆ root X Q) :
    Marks k r Q (insert (root X Q) (trace R Q)) := by
  have hd := hm.trace hq.1
  have hw := root_weight hq (h.alone hq)
  have hv := singleton_le hx hq.2.bound
  have hl : (root X Q).card * r.d + r.p ≤ k*r.d := by omega
  have hn : 2 ≤ (root X Q).card := by
    unfold wide at hp
    exact Nat.lt_of_mul_lt_mul_right (show 1*r.d < (root X Q).card * r.d by rw [one_mul]; omega)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro J hj
    rcases mem_insert.mp hj with rfl|h'
    · exact inter_subset_left
    exact hd.inX _ h'
  · intro J hj K hk
    rcases mem_insert.mp hj with rfl|hj <;> rcases mem_insert.mp hk with rfl|hk
    · exact .inl (Subset.refl _)
    · exact .inr (hfit _ hk)
    · exact .inl (hfit _ hj)
    exact hd.nested _ hj _ hk
  · intro J hj
    rcases mem_insert.mp hj with rfl|hj
    · exact hn
    exact hd.live _ hj
  · intro J hj
    rcases mem_insert.mp hj with rfl|hj
    · exact hl
    exact hd.limit _ hj
  intro J hj e he hh
  rcases mem_insert.mp hj with rfl|hj
  · have heq : e ∩ support (X \ Q) = root X Q := by
      exact Subset.antisymm (inter_subset_inter (sub_support he) (Subset.refl _))
        (subset_inter hh inter_subset_right)
    have h₀ : (root X Q).card + (e \ support (X \ Q)).card = k := by
      rw [← heq,← card_union_of_disjoint (Disjoint.mono_left inter_subset_right
        disjoint_sdiff_self_right)]
      have hu : e ∩ support (X \ Q) ∪ (e \ support (X \ Q)) = e := by ext; simp; tauto
      rw [hu,hx.uni _ (hq.1 he)]
    have h₁ := (hq.price (singleton_subset_iff.mpr he) (singleton_nonempty _)).2
    have h₂ : ¬ (e \ support (X \ Q)).card * r.d ≤ r.p := by
      intro h'
      have he' := h₁ (by simpa [toll,support] using h')
      rw [← he',card_singleton] at hc
      omega
    rw [← h₀,add_mul]
    omega
  exact hd.below _ hj _ he hh

end Rate.Partition
end
end Breakup

namespace Breakup
open Finset Blocks
open scoped Classical
noncomputable section
variable {n k : ℕ} {r s : Rate} {X Y U T Q A B R M : Family n}

namespace Rate

def Ground (r : Rate) (k : ℕ) (X : Family n) :=
  r.balanced k X ∧ ((∃ Y, r.Critical X Y ∧ 2 ≤ (X \ Y).card) ∨
    ∃ j o, Crown X k j o ∧ r.p + j * r.d = k * r.d)

def stepDown (r : Rate) (X B : Family n) :=
  B ⊂ X ∧ 2 ≤ B.card ∧ r.minAt X B

lemma classify (hx : Pattern k X) (h : r.Critical X Y) :
    r.Ground k X ∨ (∃ B, r.stepDown X B ∧ Drops X B ∅) ∨
    (r.Partition X ∧ ∀ Q, r.Shore X Q → 2 ≤ Q.card) := by
  have hp := positive hx h.bound
  have h₁ := card_pos.mpr h.out.nonempty
  have h₂ := card_sdiff_add_card_eq_card h.sub.1
  have hc := card_pos.mpr h.live
  by_cases hbig : 2 ≤ (X \ Y).card
  · by_cases hb : r.balanced k X
    · exact .inl ⟨hb,.inl ⟨Y,h,hbig⟩⟩
    have nonsingle {A : Family n} (ha : A ⊆ X) (hn : A.Nonempty) (ht : r.minAt X A) :
        2 ≤ A.card := by
      by_contra! hl
      have := card_pos.mpr hn
      obtain ⟨e,rfl⟩ := card_eq_one.mp (show A.card = 1 by omega)
      exact hb (singleton_bal hx (singleton_subset_iff.mp ha) ht)
    by_cases hlong : Y.card * 2 < X.card
    · exact .inr (.inl ⟨Y,⟨h.sub,nonsingle h.sub.1 h.live h.ties,h.ties⟩,big_drop hp h hlong⟩)
    by_cases hn : (r.core X).Nonempty
    · have hm := core_min h.bound hn
      have hsub : r.core X ⊆ Y := by simpa only [twice h.sub.1] using h.out.exclude
      have hsub' : r.core X ⊂ X := ⟨core_sub _ _,fun ht => h.sub.2 (Subset.trans ht hsub)⟩
      exact .inr (.inl ⟨_,⟨hsub',nonsingle (core_sub _ _) hn hm,hm⟩,strip hp⟩)
    exact .inr (.inr ⟨⟨⟨_,mem_shores.mpr h.out⟩,fun Q hq => by rw [hq.size h.out]; omega,
      not_nonempty_iff_eq_empty.mp hn⟩,fun Q hq => by rw [hq.size h.out]; exact hbig⟩)
  by_cases hc' : 2 ≤ (r.core X).card
  · have hm := core_min h.bound (card_pos.mp (by omega : 0 < (r.core X).card))
    have hsub : r.core X ⊆ Y := by simpa only [twice h.sub.1] using h.out.exclude
    exact .inr (.inl ⟨_,⟨⟨core_sub _ _,fun ht => h.sub.2 (Subset.trans ht hsub)⟩,hc',hm⟩,strip hp⟩)
  obtain ⟨hb,hh⟩ := crown hx h (by omega) (by omega)
  exact .inl ⟨hb,.inr hh⟩

lemma pos_class (hx : Pattern k X) (h : r.Critical X Y) (hp : r.wide X)
    (hm : Marks k r X M) :
    r.Ground k X ∨
    ∃ B L, r.stepDown X B ∧ Drops X B L ∧ Marks k r B (L ∪ trace M B) := by
  rcases classify hx h with hg|⟨B,hb,hd⟩|⟨hp',hc⟩
  · exact .inl hg
  · exact .inr ⟨B,∅,hb,hd,by rw [empty_union]; exact hm.trace hb.1.1⟩
  obtain ⟨Q,hq,hh⟩ := hp'.pick hm
  have hsub : Q ⊂ X := ⟨hq.1,sdiff_nonempty.mp hq.2.live⟩
  refine .inr ⟨Q,{root X Q},⟨hsub,hc Q hq,hp'.alone hq⟩,hp'.drop (positive hx h.bound) hq,?_⟩
  rw [singleton_union]
  exact hp'.add hx hp hq (hc _ hq) hm hh

end Rate

def Resolved (k : ℕ) (X M : Family n) :=
  ∃ (B R : Family n) (s : Rate), Pattern k B ∧ s.Ground k B ∧ Marks k s B R ∧
    Drops X B R ∧ trace M B ⊆ R

lemma trace_step (hb : B ⊆ Y) (hh : trace (U ∪ trace M Y) B ⊆ R) :
    trace U B ⊆ R ∧ trace M B ⊆ R := by
  constructor
  · intro J hj
    obtain ⟨hj,hs⟩ := mem_filter.mp hj
    exact hh (mem_filter.mpr ⟨mem_union_left _ hj,hs⟩)
  intro J hj
  obtain ⟨hj,hs⟩ := mem_filter.mp hj
  exact hh (mem_filter.mpr ⟨mem_union_right _ (mem_filter.mpr ⟨hj,Subset.trans hs (support_mono hb)⟩),hs⟩)

theorem resolve (hx : Pattern k X) (h : r.Critical X Y) (hp : r.wide X)
    (hm : Marks k r X M) : Resolved k X M := by
  induction X using strongInductionOn generalizing r Y M with
  | _ X ih =>
    rcases Rate.pos_class hx h hp hm with hg|⟨A,L,ha,hd,hl⟩
    · exact ⟨X,M,r,hx,hg,hm,Drops.refl _ _,filter_subset _ _⟩
    obtain ⟨s,Z,hz⟩ := Rate.choose ha.2.1
    have hx' := Rate.inherit_pattern hx h ha.1.1 ha.2.2 ha.2.1
    have hp' := Rate.down h.bound hp ha.2.2 ha.1.1 hz
    have hm' := hl.lower (Rate.compare h.bound ha.2.2 ha.1.1 hz)
    obtain ⟨B,R,q,hb,hg,hr,hf,ht⟩ := ih A ha.1 hx' hz hp' hm'
    obtain ⟨h₁,h₂⟩ := trace_step hf.sub ht
    have hs : ∀ J ∈ L, J ⊆ support X := fun J hj =>
      Subset.trans (hl.inX J (mem_union_left _ hj)) (support_mono hd.sub)
    exact ⟨B,R,q,hb,hg,hr,hd.trans hf hs h₁,h₂⟩

theorem classify_all (hx : Pattern k X) :
    Resolved k X ∅ ∨
    (∃ B ⊂ X, Pattern k B ∧ Drops X B ∅) ∨
    (∃ r : Rate, r.Partition X ∧ ∀ Q, r.Shore X Q →
      Pattern k Q ∧ (Rate.root X Q).card ≤ 1) := by
  obtain ⟨r,Y,h⟩ := Rate.choose hx.many
  by_cases hp : r.wide X
  · exact .inl (resolve hx h hp blank)
  rcases Rate.classify hx h with hg|⟨B,hb,hd⟩|⟨hh,hc⟩
  · exact .inl ⟨X,∅,r,hx,hg,blank,Drops.refl _ _,filter_subset _ _⟩
  · exact .inr (.inl ⟨B,hb.1,Rate.inherit_pattern hx h hb.1.1 hb.2.2 hb.2.1,hd⟩)
  refine .inr (.inr ⟨r,hh,?_⟩)
  intro Q hq
  refine ⟨Rate.inherit_pattern hx h hq.1 (hh.alone hq) (hc Q hq),?_⟩
  have := Rate.root_weight hq (hh.alone hq)
  unfold Rate.wide at hp
  exact Nat.le_of_mul_le_mul_right (show (Rate.root X Q).card*r.d ≤ 1*r.d by rw [one_mul]; omega) r.pos

end
end Breakup

open OMA.S_arxiv_2502_06045
namespace Cut
open Blocks Finset
open scoped Classical
noncomputable section
variable {n k m : ℕ} {F : Hypergraph k} {I : Type}


structure Trim (F : Hypergraph k) where
  keep : Family F.order
  drop : Breakup.Drops F.edges.toFinset keep ∅

namespace Trim
variable (C : Trim F)
abbrev out (C : Trim F) := F.edges.toFinset \ C.keep
abbrev root (C : Trim F) := support C.keep
lemma sub : C.out ⊆ F.edges.toFinset := sdiff_subset
lemma anchor : support (F.edges.toFinset \ C.out) ⊆ C.root := by
  rw [out,Breakup.Rate.twice C.drop.sub]
lemma fresh : ∀ e ∈ C.out, ∃ x ∈ e, x ∉ C.root := C.drop.new

abbrev reduced : Hypergraph k where
  order := F.order
  edges := (F.edges.toFinset \ C.out).toList
  nodup := nodup_toList _
  uniform := fun e he => F.uniform e (List.mem_toFinset.mp (mem_sdiff.mp (mem_toList.mp he)).1)

lemma mem_reduced {e : Edge F.order} : e ∈ C.reduced.edges ↔ e ∈ F.edges ∧ e ∉ C.out := by
  change e ∈ (F.edges.toFinset \ C.out).toList ↔ _
  rw [mem_toList,mem_sdiff,List.mem_toFinset]

structure Garden (C : Trim F) (I : Type) (n m : ℕ) where
  old : Fin n ↪ Fin m
  add : I → (Fin F.order ↪ Fin m)
  avoid : ∀ i x, x ∉ C.root → ∀ y, add i x ≠ old y
  uniq : ∀ i x, x ∉ C.root → ∀ j y, add i x = add j y → i = j

end Trim
namespace Trim.Garden
variable {C : Trim F} (G : Garden C I n m)

def many (G : Garden C I n m) (t : ℕ) : Prop :=
  ∀ q : Fin F.order ↪ Fin n, ∃ f : Fin (t+1) ↪ I,
    ∀ i, ∀ x ∈ C.root, G.add (f i) x = G.old (q x)

def contains (X : Family n) (e : Edge m) : Prop :=
  (∃ f ∈ X, f.map G.old = e) ∨ (∃ i : I, ∃ f ∈ C.out, f.map (G.add i) = e)


lemma kept (e : Edge F.order) : e ∈ C.reduced.edges ↔ e ∈ C.keep := by
  change e ∈ (F.edges.toFinset \ (F.edges.toFinset \ C.keep)).toList ↔ _
  rw [mem_toList,Breakup.Rate.twice C.drop.sub]

end Trim.Garden
end
end Cut

open OMA.S_arxiv_2502_06045
namespace Cut.Trim.Garden
open Blocks Finset
open scoped Classical
noncomputable section
variable {n k m t : ℕ} {F : Hypergraph k} {I : Type}
variable {C : Trim F} (G : Garden C I n m)

lemma fresh_eq {i j : I} {e f : Edge F.order} (he : e ∈ C.out)
    (h : e.map (G.add i) = f.map (G.add j)) : i = j := by
  obtain ⟨x,hx,hx'⟩ := C.fresh _ he
  have hm : G.add i x ∈ f.map (G.add j) := h ▸ mem_map.mpr ⟨_,hx,rfl⟩
  obtain ⟨y,_,hy⟩ := mem_map.mp hm
  exact G.uniq i x hx' j y hy.symm

lemma clear (hm : G.many t) (q : Fin F.order ↪ Fin n)
    (D : Family m) (hc : D.card ≤ t) :
    ∃ i : I, (∀ x ∈ C.root, G.add i x = G.old (q x)) ∧
      ∀ e ∈ C.out, e.map (G.add i) ∉ D := by
  obtain ⟨f,hf⟩ := hm q
  by_contra! h
  choose e he hd using (fun j => h (f j) (hf j))
  let z (i : Fin (t+1)) := (e i).map (G.add (f i))
  have hz : Function.Injective z := fun i _ heq => f.injective (G.fresh_eq (he i) heq)
  have hs : (univ : Finset (Fin (t+1))).card ≤ D.card :=
    card_le_card_of_injOn z (fun i _ => hd i) hz.injOn
  rw [card_univ,Fintype.card_fin] at hs
  omega

def Good (F : Hypergraph k) (X : Family n) (t : ℕ) : Prop :=
  ∃ D ⊆ X, D.card ≤ t ∧ ¬ HasCopy F (X \ D)

lemma equivalent (X : Family n) (Y : Family m) (hm : G.many t)
    (hh : ∀ e, e ∈ Y ↔ G.contains X e) (hn : F.order ≤ n) :
    Good C.reduced X t ↔ Good F Y t := by
  constructor
  · rintro ⟨D,hD,hc,hfree⟩
    let u : Edge n ↪ Edge m := ⟨map G.old,map_injective _⟩
    refine ⟨D.map u,?_,by rwa [card_map],?_⟩
    · intro e he
      obtain ⟨f,hf,rfl⟩ := mem_map.mp he
      exact (hh _).mpr (.inl ⟨f,hD hf,rfl⟩)
    rintro ⟨p,hp⟩
    let W := Breakup.send G.old (X \ D)
    have hpr : Breakup.Private G.add F.edges.toFinset C.keep W := by
      constructor
      · intro i x _ hn hx
        obtain ⟨e,he,he'⟩ := mem_biUnion.mp hx
        obtain ⟨b,hb,rfl⟩ := mem_image.mp he
        obtain ⟨y,hy,hy'⟩ := mem_map.mp he'
        exact G.avoid i x hn y hy'.symm
      exact fun i x _ hn j y _ => G.uniq i x hn j y
    have hu : Breakup.Unique G.add ∅ := by simp [Breakup.Unique]
    obtain ⟨q,hq⟩ := C.drop.valid G.add W hpr hu p (by
      intro e he
      obtain ⟨he',hn⟩ := mem_sdiff.mp (hp _ (List.mem_toFinset.mp he))
      rcases (hh _).mp he' with ⟨a,ha,heq⟩ | h
      · exact .inl (mem_image.mpr ⟨a,mem_sdiff.mpr ⟨ha,fun h' => hn (mem_map.mpr ⟨a,h',heq⟩)⟩,heq⟩)
      exact .inr h)
    apply hfree
    exact project C.reduced _ G.old hn q (fun e he => mem_image.mp (hq _ ((kept _).mp he)))
  rintro ⟨D,_,hc,hfree⟩
  let S := X.filter fun e => e.map G.old ∈ D
  have hs : S.card ≤ D.card :=
    card_le_card_of_injOn (map G.old) (fun _ hx => (mem_filter.mp hx).2)
      (map_injective _).injOn
  refine ⟨S,filter_subset _ _,hs.trans hc,?_⟩
  rintro ⟨q,hq⟩
  obtain ⟨i,h₁,h₂⟩ := G.clear hm q D hc
  apply hfree
  refine ⟨G.add i,fun e he => mem_sdiff.mpr ?_⟩
  by_cases ho : e ∈ C.out
  · exact ⟨(hh _).mpr (.inr ⟨i,e,ho,rfl⟩),h₂ _ ho⟩
  obtain ⟨he',hd'⟩ := mem_sdiff.mp (hq e (C.mem_reduced.mpr ⟨he,ho⟩))
  have heq : e.map (G.add i) = (e.map q).map G.old := by
    rw [map_map]
    apply map_congr
    intro v hv
    exact h₁ v (C.anchor (sub_support (mem_sdiff.mpr ⟨List.mem_toFinset.mpr he,ho⟩) hv))
  rw [heq]
  exact ⟨(hh _).mpr (.inl ⟨_,he',rfl⟩),fun ht' => hd' (mem_filter.mpr ⟨he',ht'⟩)⟩

end
end Cut.Trim.Garden

namespace Cut
open Blocks Finset OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {n k d t : ℕ} {F : Hypergraph k}

def dig (n z : ℕ) : ℕ → ℕ
  | 0 => z % n
  | j+1 => dig n (z / n) j

lemma pack (f : Fin d → Fin n) :
    ∃ z < n^d, ∀ v : Fin d, dig n z v.val = (f v).val := by
  induction d with
  | zero => exact ⟨0,by simp,fun v => Fin.elim0 v⟩
  | succ d ih =>
    obtain ⟨u,hu,hv⟩ := ih (fun v => f v.succ)
    have hx := (f 0).isLt
    have hn : 0 < n := by omega
    refine ⟨(f 0).val+n*u,?_,?_⟩
    · rw [pow_succ',add_comm]
      exact (Nat.add_lt_add_left hx _).trans_le (by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left n hu)
    intro v
    refine Fin.cases ?_ (fun j => ?_) v
    · rw [Fin.val_zero,dig,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]
    rw [Fin.val_succ,dig,Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt hx,zero_add]
    exact hv j

def runs (d n t : ℕ) := n^d * (t+1)
def expanded (d n t : ℕ) := n + runs d n t * d

def valid (d n z : ℕ) :=
  (∀ i : Fin d, dig n z i.val < n) ∧
  (∀ i j : Fin d, dig n z i.val = dig n z j.val → i = j)

def code (F : Hypergraph k) (n t i : ℕ) := i < runs F.order n t ∧ valid F.order n (i / (t+1))
abbrev Idx (F : Hypergraph k) (n t : ℕ) := {i : ℕ // code F n t i}

def old (d n t : ℕ) : Fin n ↪ Fin (expanded d n t) :=
  Fin.castLEEmb (Nat.le_add_right _ _)

def addr (C : Trim F) (n t i : ℕ) (x : Fin F.order) : ℕ :=
  if x ∈ C.root then dig n (i / (t+1)) x.val else n + (x.val + F.order*i)

lemma unique {x y : Fin d} {i j : ℕ} (he : x.val + d*i = y.val + d*j) : x = y ∧ i = j := by
  have hn : 0 < d := Nat.pos_of_ne_zero fun h => by have := x.isLt; omega
  have hj := congrArg (fun z => z / d) he
  simp only [Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt x.isLt,Nat.div_eq_of_lt y.isLt,
    zero_add] at hj
  subst j
  exact ⟨Fin.ext (Nat.add_right_cancel he),rfl⟩

def add (C : Trim F) (n t : ℕ) (i : Idx F n t) : Fin F.order ↪ Fin (expanded F.order n t) where
  toFun x := ⟨addr C n t i.val x,by
    unfold addr expanded
    split
    · exact (i.property.2.1 x).trans_le (Nat.le_add_right _ _)
    apply Nat.add_lt_add_left
    rw [mul_comm _ F.order,add_comm]
    exact (Nat.add_lt_add_left x.isLt _).trans_le (by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ i.property.1)⟩
  inj' := by
    intro x y h
    replace h := congrArg Fin.val h
    simp only [addr] at h
    have hx := i.property.2.1 x
    have hy := i.property.2.1 y
    split_ifs at h
    · exact i.property.2.2 x y h
    · omega
    · omega
    exact (unique (Nat.add_left_cancel h)).1

def garden (C : Trim F) (n t : ℕ) : C.Garden (Idx F n t) n (expanded F.order n t) where
  old := old F.order n t
  add := add C n t
  avoid := by
    intro i x hx y he
    have h : addr C n t i.val x = y.val := congrArg Fin.val he
    rw [addr,if_neg hx] at h
    omega
  uniq := by
    intro i x hx j y he
    have h : addr C n t i.val x = addr C n t j.val y := congrArg Fin.val he
    rw [addr,addr,if_neg hx] at h
    split_ifs at h
    · have := j.property.2.1 y
      omega
    exact Subtype.ext (unique (Nat.add_left_cancel h)).2

lemma enough (C : Trim F) (n t : ℕ) : (garden C n t).many t := by
  intro q
  obtain ⟨z,hz,h⟩ := pack q
  have hv : valid F.order n z := by
    refine ⟨fun i => by rw [h i]; exact (q i).isLt,fun i j he => ?_⟩
    rw [h i,h j] at he
    exact q.injective (Fin.ext he)
  have he (i : Fin (t+1)) : (i.val + (t+1)*z) / (t+1) = z := by
    rw [Nat.add_mul_div_left _ _ (Nat.succ_pos _),Nat.div_eq_of_lt i.isLt,zero_add]
  let f : Fin (t+1) ↪ Idx F n t := {
    toFun i := ⟨i.val + (t+1)*z,by
      refine ⟨?_,by rwa [he]⟩
      rw [runs,mul_comm _ (t+1),add_comm]
      exact (Nat.add_lt_add_left i.isLt _).trans_le (by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hz)⟩
    inj' := fun _ _ h' => Fin.ext (Nat.add_right_cancel (congrArg Subtype.val h')) }
  refine ⟨f,fun i x hx => Fin.ext ?_⟩
  change addr C n t (i.val + (t+1)*z) x = (q x).val
  rw [addr,if_pos hx,he,h]

end
end Cut

open OMA.S_arxiv_2502_06045
namespace Cut
open Blocks Finset BitMachine
open scoped Classical
noncomputable section
variable {k : ℕ} {F : Hypergraph k}

namespace Write
variable (C : Trim F) (R : Rows k)

def eid (C : Trim F) : ↥C.out ≃ Fin C.out.card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe _)

def tag (x : Word) (i : ℕ) (e : ↥C.out) :=
  R.count x + ((eid C e).val + C.out.card*i)

def count (x : Word) :=
  R.count x + C.out.card * runs F.order (R.order x) (R.threshold x)

lemma low (x : Word) (i : ℕ) (e : ↥C.out) : R.count x ≤ tag C R x i e :=
  Nat.le_add_right _ _

lemma high (x : Word) (i : Idx F (R.order x) (R.threshold x)) (e : ↥C.out) :
    tag C R x i.val e < count C R x := by
  apply Nat.add_lt_add_left
  rw [add_comm]
  exact (Nat.add_lt_add_left (eid C e).isLt _).trans_le (by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ i.property.1)

lemma tag_inj {x : Word} {i j : ℕ} {e f : ↥C.out} (hh : tag C R x i e = tag C R x j f) :
    i = j ∧ e = f := by
  obtain ⟨h₁,h₂⟩ := unique (Nat.add_left_cancel hh)
  exact ⟨h₂,(eid C).injective h₁⟩

def selected (x : Word) (z : ℕ) :=
  F.order ≤ R.order x ∧
    ((z < R.count x ∧ R.live x z) ∨
    ∃ i < runs F.order (R.order x) (R.threshold x),
      valid F.order (R.order x) (i / (R.threshold x+1)) ∧
      ∃ e : ↥C.out, tag C R x i e = z)

def bit (x : Word) (z j : ℕ) :=
  (z < R.count x ∧ j < R.order x ∧ R.bit x z j) ∨
  ∃ i < runs F.order (R.order x) (R.threshold x),
    ∃ e : ↥C.out, tag C R x i e = z ∧
    ∃ v ∈ e.val, addr C (R.order x) (R.threshold x) i v = j

def row (x : Word) (z : ℕ) : Edge (expanded F.order (R.order x) (R.threshold x)) :=
  univ.filter (fun j => bit C R x z j.val)

lemma row_old (x : Word) {z : ℕ} (hz : z < R.count x) :
    row C R x z = (R.row x z).map (old F.order (R.order x) (R.threshold x)) := by
  ext j
  rw [row,Finset.mem_filter,and_iff_right (Finset.mem_univ _),bit]
  constructor
  · rintro (⟨_,hj,hb⟩|⟨i,_,e,rfl,_⟩)
    · exact mem_map.mpr ⟨⟨_,hj⟩,(R.spec x z ⟨_,hj⟩).mp hb,Fin.ext rfl⟩
    exact False.elim (hz.not_ge (low C R x i e))
  intro he
  obtain ⟨v,hv,rfl⟩ := mem_map.mp he
  exact .inl ⟨hz,v.isLt,(R.spec _ _ _).mpr hv⟩

lemma row_add (x : Word) (i : Idx F (R.order x) (R.threshold x)) (e : ↥C.out) :
    row C R x (tag C R x i.val e) = e.val.map (add C (R.order x) (R.threshold x) i) := by
  ext j
  rw [row,Finset.mem_filter,and_iff_right (Finset.mem_univ _),bit]
  constructor
  · rintro (⟨hz,_⟩|⟨l,hl,f,hf,v,hv,he⟩)
    · exact False.elim (hz.not_ge (low C R x i.val e))
    obtain ⟨rfl',rfl⟩ := tag_inj C R hf
    subst l
    exact mem_map.mpr ⟨v,hv,Fin.ext he⟩
  intro he
  obtain ⟨v,hv,rfl⟩ := mem_map.mp he
  exact .inr ⟨_,i.property.1,e,rfl,v,hv,rfl⟩

def rows : Rows k where
  order x := expanded F.order (R.order x) (R.threshold x)
  count := count C R
  threshold := R.threshold
  live := selected C R
  row := row C R
  bit := bit C R
  spec := by intro x z v; simp [row]
  uniform := by
    rintro x z _ ⟨_,⟨hz,h⟩|⟨i,hi,hv,e,rfl⟩⟩
    · rw [row_old C R x hz,card_map,R.uniform _ _ hz h]
    let l : Idx F (R.order x) (R.threshold x) := ⟨i,hi,hv⟩
    change (row C R x (tag C R x l.val e)).card = _
    rw [row_add C R x l e,card_map]
    exact F.uniform _ (List.mem_toFinset.mp (C.sub e.property))

lemma member (x : Word) (hn : F.order ≤ R.order x)
    (e : Edge (expanded F.order (R.order x) (R.threshold x))) :
    e ∈ ((rows C R).graph x).edges.toFinset ↔
      (garden C (R.order x) (R.threshold x)).contains (R.graph x).edges.toFinset e := by
  refine ((rows C R).mem_graph x e).trans ?_
  constructor
  · rintro ⟨z,_,hs,he⟩
    change row C R x z = e at he
    rcases hs with ⟨_,⟨hz,h⟩|⟨i,hi,hv,f,rfl⟩⟩
    · rw [row_old C R x hz] at he
      exact .inl ⟨_,(R.mem_graph x _).mpr ⟨_,hz,h,rfl⟩,he⟩
    let l : Idx F (R.order x) (R.threshold x) := ⟨i,hi,hv⟩
    exact .inr ⟨l,f.val,f.property,(row_add C R x l f).symm.trans he⟩
  rintro (⟨f,hf,rfl⟩ | ⟨l,f,hf,rfl⟩)
  · obtain ⟨z,hz,h,rfl⟩ := (R.mem_graph x f).mp hf
    exact ⟨z,hz.trans_le (Nat.le_add_right _ _),⟨hn,.inl ⟨hz,h⟩⟩,row_old C R x hz⟩
  exact ⟨_,high C R x l ⟨f,hf⟩,⟨hn,.inr ⟨_,l.property.1,l.property.2,⟨f,hf⟩,rfl⟩⟩,
    row_add C R x l ⟨f,hf⟩⟩

lemma correct (x : Word) (hne : F.edges.toFinset.Nonempty) :
    CanDelete C.reduced (R.instanceOf x) ↔ CanDelete F ((rows C R).instanceOf x) := by
  by_cases hn : F.order ≤ R.order x
  · exact (garden C _ _).equivalent _ _ (enough C (R.order x) (R.threshold x)) (member C R x hn) hn
  constructor
  · intro _
    refine ⟨∅,empty_subset _,by simp,?_⟩
    rintro ⟨p,hp⟩
    obtain ⟨e,he⟩ := hne
    obtain ⟨_,_,hs,_⟩ := ((rows C R).mem_graph x _).mp (mem_sdiff.mp
      (hp e (List.mem_toFinset.mp he))).1
    exact hn hs.1
  intro _
  refine ⟨∅,empty_subset _,by simp,?_⟩
  rintro ⟨p,_⟩
  have hi : Fintype.card (Fin F.order) ≤ Fintype.card (Fin (R.order x)) :=
    Fintype.card_le_of_injective p p.injective
  exact hn (by simpa using hi)

end Write
end
end Cut

open OMA.S_arxiv_2502_06045
namespace Cut
open Blocks Finset BitMachine
open scoped Classical
noncomputable section
variable {k : ℕ} {F : Hypergraph k}

namespace Write
variable (C : Trim F) {R : Rows k}
variable {A : Type} {E : Context A} {n t i : A → ℕ} {x : A → Word}

lemma fixedPow (hn : Number E n) (d : ℕ) : Number E (fun y => n y ^ d) := by
  induction d with
  | zero => exact (Number.fixed _ 1).congr (by simp)
  | succ d ih => exact (ih.mul hn).congr (fun y => (pow_succ _ _).symm)

lemma dig_ok (hn : Number E n) (hi : Number E i) (d : ℕ) :
    Number E (fun y => dig (n y) (i y) d) := by
  induction d generalizing i with
  | zero => exact hi.mod hn
  | succ d ih => exact ih (hi.div hn)

lemma valid_ok (hn : Number E n) (hi : Number E i) (d : ℕ) :
    Test E (fun y => valid d (n y) (i y)) := by
  have h₁ := Test.any_fixed (E := E) (fun y (v : Fin d) => ¬dig (n y) (i y) v.val < n y)
    (fun v => ((dig_ok hn hi v.val).lt hn).neg)
  have h₂ := Test.any_fixed (E := E) (fun y (v : Fin d) => ∃ w : Fin d,
    dig (n y) (i y) v.val = dig (n y) (i y) w.val ∧ v ≠ w)
    (fun v => Test.any_fixed (fun y (w : Fin d) =>
      dig (n y) (i y) v.val = dig (n y) (i y) w.val ∧ v ≠ w)
        (fun w => ((dig_ok hn hi v.val).eq (dig_ok hn hi w.val)).and (Test.fixed _ _)))
  exact (h₁.neg.and h₂.neg).congr (fun y => by simp [valid])

lemma runs_ok (hn : Number E n) (ht : Number E t) (d : ℕ) :
    Number E (fun y => runs d (n y) (t y)) :=
  (fixedPow hn d).mul (ht.add (Number.fixed _ 1))

lemma addr_ok (hn : Number E n) (ht : Number E t) (hi : Number E i) (v : Fin F.order) :
    Number E (fun y => addr C (n y) (t y) (i y) v) := by
  by_cases h : v ∈ C.root
  · simpa only [addr,if_pos h] using dig_ok hn (hi.div (ht.add (Number.fixed _ 1))) v.val
  simpa only [addr,if_neg h] using
    hn.add ((Number.fixed _ v.val).add ((Number.fixed _ F.order).mul hi))

lemma tag_ok (hr : R.Effective) (hx : Refines E source x) (hi : Number E i) (e : ↥C.out) :
    Number E (fun y => tag C R (x y) (i y) e) :=
  (hr.count.reindex hx).add ((Number.fixed _ (eid C e).val).add ((Number.fixed _ C.out.card).mul hi))

lemma speed (hr : R.Effective) : (rows C R).Effective where
  order := hr.order.add ((runs_ok hr.order hr.threshold F.order).mul (Number.fixed _ F.order))
  count := hr.count.add ((Number.fixed _ C.out.card).mul (runs_ok hr.order hr.threshold F.order))
  threshold := hr.threshold
  live := by
    intro A E x hx z hz
    have hn := hr.order.reindex hx
    have ht := hr.threshold.reindex hx
    have h₁ := (hz.lt (hr.count.reindex hx)).and (hr.live _ _ _ hx _ hz)
    apply ((Number.fixed _ F.order).le hn).and
    apply h₁.or
    apply (runs_ok hn ht F.order).exists_lt (fun y i =>
      valid F.order (R.order (x y)) (i / (R.threshold (x y)+1)) ∧
      ∃ e : ↥C.out, tag C R (x y) i e = z y)
    intro B G π h i hi
    apply (valid_ok (hn.reindex h) (hi.div ((ht.reindex h).add (Number.fixed _ 1))) F.order).and
    apply Test.any_fixed (fun y (e : ↥C.out) => tag C R (x (π y)) (i y) e = z (π y))
    exact fun e => (tag_ok C hr (hx.trans h) hi e).eq (hz.reindex h)
  bit := by
    intro A E x hx z j hz hj
    have hn := hr.order.reindex hx
    have ht := hr.threshold.reindex hx
    apply ((hz.lt (hr.count.reindex hx)).and ((hj.lt hn).and (hr.bit _ _ _ hx _ _ hz hj))).or
    apply (runs_ok hn ht F.order).exists_lt (fun y i =>
      ∃ e : ↥C.out, tag C R (x y) i e = z y ∧
      ∃ v ∈ e.val, addr C (R.order (x y)) (R.threshold (x y)) i v = j y)
    intro B G π h i hi
    apply Test.any_fixed (fun y (e : ↥C.out) => tag C R (x (π y)) (i y) e = z (π y) ∧
      ∃ v ∈ e.val, addr C (R.order (x (π y))) (R.threshold (x (π y))) (i y) v = j (π y))
    intro e
    apply ((tag_ok C hr (hx.trans h) hi e).eq (hz.reindex h)).and
    apply Test.some_fixed e.val (fun y v =>
      addr C (R.order (x (π y))) (R.threshold (x (π y))) (i y) v = j (π y))
    exact fun v _ => (addr_ok C (hn.reindex h) (ht.reindex h) hi v).eq (hj.reindex h)

end Write

theorem transfer (C : Trim F) (hn : F.edges.toFinset.Nonempty) (h : Complete C.reduced) :
    Complete F := by
  intro L hL
  obtain ⟨R,hr,hx⟩ := h L hL
  exact ⟨Write.rows C R,Write.speed C hr,fun x => (hx x).trans (Write.correct C R x hn)⟩

end
end Cut

namespace Breakup
open Finset Blocks
open scoped Classical
noncomputable section
variable {n m : ℕ} {r : Rate} {X Y U T Q A B : Family n} {R : Edge n} {Z : Family m}

def Tied (Q : Family n) (c : ℕ) :=
  ∀ V ⊆ Q, V.Nonempty → (Q \ V).Nonempty → c < (support V ∩ support (Q \ V)).card

def Anchored (R : Edge n) (X Y : Family n) :=
  ∃ p : Place n n, (∀ e ∈ X, e.map p ∈ Y) ∧ ∀ x ∈ R, p x = x

structure Clones (X Q : Family n) (R : Edge n) (d : ℕ) : Prop where
  small : Q ⊂ X
  narrow : R.card ≤ 1
  root : R ⊆ support Q
  ties : Tied Q R.card
  combine : ∀ {m : ℕ}, n ≤ m → ∀ G : Fin d → Family m, ∀ p : Fin d → Place n m,
    (∀ i, ∀ e ∈ Q, e.map (p i) ∈ G i) →
    (∀ i j, ∀ x ∈ R, p i x = p j x) →
    (∀ i j, i ≠ j → (support (G i) ∩ support (G j)).card ≤ R.card) →
    Copy X (univ.biUnion G)

lemma rewind_at {p q : Place n m} (h : send q X ⊆ send p Y)
    (hs : R ⊆ support X) (hr : R.card ≤ 1) (he : R.map q = R.map p)
    (hc : Anchored R Y U) : Anchored R X U := by
  obtain ⟨f,hf,hr'⟩ := hc
  have ha : ∀ x : ↥(support X), ∃ y, p y = q x.val := by
    have h' := support_mono h
    rw [sent_support,sent_support] at h'
    intro x
    obtain ⟨y,_,hy⟩ := mem_map.mp (h' (mem_map.mpr ⟨x.val,x.property,rfl⟩))
    exact ⟨y,hy⟩
  choose g hg using ha
  have hi : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    apply q.injective
    rw [← hg x,← hg y,hxy]
  obtain ⟨u,hu⟩ := Cut.extend_constraints (Function.Embedding.refl (Fin n)) (support X) ⟨g,hi⟩
  have hh (x) (hx : x ∈ support X) : p (u x) = q x :=
    (congrArg p (hu ⟨x,hx⟩)).trans (hg _)
  refine ⟨u.trans f,?_,?_⟩
  · intro e he
    rw [← map_map]
    apply hf
    obtain ⟨a,h₁,h₂⟩ := mem_image.mp (h (mem_image_of_mem _ he))
    have heq : e.map u = a := by
      apply map_injective p
      rw [map_map,h₂]
      exact Cut.map_congr (fun x hx => hh x (sub_support he hx))
    rwa [heq]
  intro x hx
  obtain ⟨y,hy,hy'⟩ := mem_map.mp (show q x ∈ R.map p by rw [← he]; exact mem_map.mpr ⟨_,hx,rfl⟩)
  have hxy := card_le_one.mp hr y hy x hx
  subst y
  have hu' := p.injective ((hh x (hs hx)).trans hy'.symm)
  change f (u x) = x
  rw [hu',hr' _ hx]

namespace Rate

lemma Shore.tied (h : r.Shore X Q) (hm : r.minAt X Q) (hr : (root X Q).card ≤ 1) :
    Tied Q (root X Q).card := by
  intro V hv hn hn'
  have hb := root_weight h hm
  have ha (A : Family n) (hs : A ⊆ Q) (h₁ : A.Nonempty) (h₂ : A ≠ Q) :
      (root X Q).card * r.d + r.toll A ≤ r.weight A ∧
      (root X Q ⊆ support A → (root X Q).card * r.d + r.toll A < r.weight A) := by
    constructor
    · have := h.2.bound _ (Subset.trans hs h.1) h₁
      omega
    intro h₃
    have hp := h.price hs h₁
    have he := lt_of_not_ge (mt hp.2 h₂)
    have hu : support A ∩ support (X \ Q) = root X Q :=
      Subset.antisymm (inter_subset_inter (support_mono hs) (Subset.refl _))
        (subset_inter h₃ inter_subset_right)
    have hc := card_sdiff_add_card_inter (support A) (support (X \ Q))
    rw [hu] at hc
    unfold weight
    rw [← hc,add_mul]
    omega
  have v := ha V hv hn (fun he => sdiff_nonempty.mp hn' he.ge)
  have u := ha _ sdiff_subset hn' (fun he => by
    obtain ⟨e,he'⟩ := hn
    exact (mem_sdiff.mp (show e ∈ Q \ V by rw [he]; exact hv he')).2 he')
  have hvu : support V ∪ support (Q \ V) = support Q := by
    rw [support,support,← union_biUnion,union_sdiff_of_subset hv]; rfl
  have h₁ := congrArg (· * r.d) (card_union_add_card_inter (support V) (support (Q \ V)))
  rw [hvu,add_mul,add_mul] at h₁
  have h₂ := congrArg (· * r.p) (card_sdiff_add_card_eq_card hv)
  rw [add_mul] at h₂
  have h₃ : root X Q ⊆ support V ∨ root X Q ⊆ support (Q \ V) := by
    by_cases he : root X Q ⊆ support V
    · exact .inl he
    obtain ⟨x,hx,hx'⟩ := not_subset.mp he
    refine .inr (fun y hy => ?_)
    rw [card_le_one.mp hr _ hy _ hx]
    exact (mem_union.mp (show x ∈ support V ∪ support (Q \ V) by
      rw [hvu]; exact (mem_inter.mp hx).1)).resolve_left hx'
  unfold minAt at hm
  unfold weight toll at hm u v hb
  apply Nat.lt_of_mul_lt_mul_right (show _ * r.d < _ * r.d from ?_)
  rcases h₃ with h₃|h₃
  · have := v.2 h₃
    omega
  have := u.2 h₃
  omega

end Rate
end
end Breakup

namespace Breakup
open Finset Blocks
open scoped Classical
noncomputable section
variable {n m : ℕ} {r : Rate} {X Y U T Q A B : Family n} {Z : Family m}

namespace Rate
namespace Partition
variable (h : r.Partition X)
include h

lemma simple_drop (hp : 0 < r.p) (hu : r.Shore X U) (hq : r.Shore X Q) (hr : (root X U).card ≤ 1) (hn : ¬Anchored (root X U) Q U) :
    ∃ B ⊂ X, Q ⊆ B ∧ r.minAt X B ∧ Drops X B ∅ := by
  let B := X.filter fun e => ∃ V, r.Shore X V ∧ e ∈ V ∧ ¬Anchored (root X U) V U
  have mem (V) (hv : r.Shore X V) (e) (he : e ∈ V) : e ∈ B ↔ ¬Anchored (root X U) V U := by
    refine ⟨fun he' => ?_,fun h' => mem_filter.mpr ⟨hv.1 he,V,hv,he,h'⟩⟩
    obtain ⟨T,ht,het,ht'⟩ := (mem_filter.mp he').2
    exact (h.part ht hv het he) ▸ ht'
  have hb : B ⊆ X := filter_subset _ _
  have hq' : Q ⊆ B := fun e he => (mem _ hq _ he).mpr hn
  have hne : ¬ X ⊆ B := by
    intro hs
    obtain ⟨e,he⟩ := hu.nonempty
    exact (mem _ hu _ he).mp (hs (hu.1 he))
      ⟨Function.Embedding.refl _,fun a ha => by simpa using ha,fun _ _ => rfl⟩
  have aux (e) (he : e ∈ X \ B) :
      ∃ T, r.Shore X T ∧ e ∈ T ∧ Anchored (root X U) T U ∧ B ⊆ X \ T := by
    obtain ⟨he,hn'⟩ := mem_sdiff.mp he
    obtain ⟨T,ht,he'⟩ := h.cover he
    have hc := not_not.mp ((mem _ ht e he').not.mp hn')
    exact ⟨T,ht,he',hc,fun f hf =>
      mem_sdiff.mpr ⟨hb hf,fun hf' => (mem _ ht f hf').mp hf hc⟩⟩
  refine ⟨B,⟨hb,hne⟩,hq',h.whole hb (hq.nonempty.mono hq') ?_,⟨hb,?_,?_⟩⟩
  · exact fun e he V hv he' f hf => (mem V hv f hf).mpr ((mem V hv e he').mp he)
  · intro e he
    obtain ⟨T,ht,hm,_,hs⟩ := aux _ he
    obtain ⟨x,hx,hx'⟩ := ht.fresh hp hm
    exact ⟨x,hx,fun hx'' => hx' (support_mono hs hx'')⟩
  intro m I p Z hpr _ q hq''
  refine ⟨q,?_⟩
  intro e he
  rcases hq'' _ (hb he) with hm|⟨i,f,hf,heq⟩
  · exact hm
  obtain ⟨T,ht,hm,hc,hs⟩ := aux _ hf
  obtain ⟨A,ha,he',h₁,h₂⟩ := occupied hq'' hpr ht hs (hb he) i (mem_image.mpr ⟨f,hm,heq⟩)
  rw [h.same ha hu,h.same ht hu] at h₂
  exact False.elim ((mem _ ha _ he').mp he (rewind_at h₁.subset
    (by rw [h.same hu ha]; exact inter_subset_left) hr h₂ hc))

end Partition
end Rate
end
end Breakup

namespace Breakup
open Finset Blocks
open scoped Classical
noncomputable section
variable {n m k : ℕ} {r : Rate} {X Y U T Q A B : Family n} {Z : Family m}

namespace Rate.Partition

lemma clones (h : r.Partition X) (hq : r.Shore X Q) (hr : (root X Q).card ≤ 1)
    (ht : ∀ V, r.Shore X V → Anchored (root X Q) V Q) :
    Clones X Q (root X Q) (r.shores X).card := by
  refine ⟨⟨hq.1,sdiff_nonempty.mp hq.2.live⟩,hr,inter_subset_left,hq.tied (h.alone hq) hr,?_⟩
  intro m hn G hg hc hl hh
  let f : ↥(r.shores X) ≃ Fin (r.shores X).card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe _)
  have choose (x : ↥(support X)) : ∃ V : ↥(r.shores X), x.val ∈ support V.val := by
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp x.property
    obtain ⟨V,hv,hev⟩ := h.cover he
    exact ⟨⟨V,mem_shores.mpr hv⟩,sub_support hev hx⟩
  choose owner own using choose
  have choose' (V : ↥(r.shores X)) : ∃ p : Place n m,
      (∀ e ∈ V.val, e.map p ∈ G (f V)) ∧ ∀ x ∈ root X Q, p x = hg (f V) x := by
    obtain ⟨q,h₁,h₂⟩ := ht V.val (mem_shores.mp V.property)
    refine ⟨q.trans (hg (f V)),fun e he => ?_,fun x hx => congrArg _ (h₂ x hx)⟩
    rw [← map_map]
    exact hc _ _ (h₁ _ he)
  choose p hp hr' using choose'
  let a (x : ↥(support X)) := p (owner x) x.val
  have uniq (x : ↥(support X)) (V : ↥(r.shores X)) (he : x.val ∈ support V.val) :
      a x = p V x.val := by
    by_cases hne : owner x = V
    · simp [a,hne]
    have hs := h.root_pair (mem_shores.mp (owner x).property) (mem_shores.mp V.property)
      (fun h' => hne (Subtype.ext h'))
    have hi := mem_inter.mpr ⟨own x,he⟩
    rw [← hs,h.same (mem_shores.mp (owner x).property) hq] at hi
    rw [show a x = p (owner x) x.val from rfl,hr' _ _ hi,hr' _ _ hi]
    exact hl _ _ _ hi
  have hs (x : ↥(support X)) : a x ∈ support (G (f (owner x))) := by
    obtain ⟨e,he,hxe⟩ := mem_biUnion.mp (own x)
    exact sub_support (hp (owner x) e he) (mem_map.mpr ⟨_,hxe,rfl⟩)
  have hi : Function.Injective a := by
    intro x y he
    by_cases ho : owner x = owner y
    · unfold a at he
      rw [ho] at he
      exact Subtype.ext ((p _).injective he)
    let S := support (G (f (owner x))) ∩ support (G (f (owner y)))
    have hsub : (root X Q).map (hg (f (owner x))) ⊆ S := by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
      obtain ⟨e,he',hv'⟩ := mem_biUnion.mp (mem_inter.mp hv).1
      have hv'' (j) := sub_support (hc j e he') (mem_map.mpr ⟨v,hv',rfl⟩)
      exact mem_inter.mpr ⟨hv'' _,by rw [hl _ (f (owner y)) _ hv]; exact hv'' _⟩
    have hh' := hh _ _ (f.injective.ne ho)
    have heq := eq_of_subset_of_card_le hsub (by rw [card_map]; exact hh')
    have hm : a x ∈ S := mem_inter.mpr ⟨hs x,he.symm ▸ hs y⟩
    rw [← heq] at hm
    obtain ⟨v,hv,hv'⟩ := mem_map.mp hm
    have h₁ : v = x.val := (p (owner x)).injective ((hr' _ _ hv).trans hv')
    have h₂ : v = y.val := (p (owner y)).injective ((hr' _ _ hv).trans
      ((hl _ (f (owner x)) _ hv).trans (hv'.trans he)))
    exact Subtype.ext (h₁.symm.trans h₂)
  obtain ⟨q,hq'⟩ := Cut.extend_constraints (Fin.castLEEmb hn) (support X) ⟨a,hi⟩
  refine ⟨q,?_⟩
  intro e he
  obtain ⟨V,hv,hev⟩ := h.cover he
  let i : ↥(r.shores X) := ⟨V,mem_shores.mpr hv⟩
  have heq : e.map q = e.map (p i) := by
    apply Cut.map_congr
    intro x hx
    let z : ↥(support X) := ⟨x,sub_support he hx⟩
    change q z.val = p i z.val
    apply (hq' z).trans
    exact uniq z i (sub_support hev hx)
  rw [heq]
  exact mem_biUnion.mpr ⟨_,mem_univ _,hp i _ hev⟩
end Rate.Partition

theorem schedule (hx : Pattern k X) :
    Resolved k X ∅ ∨
    (∃ B ⊂ X, Pattern k B ∧ Drops X B ∅) ∨
    ∃ B R d, Pattern k B ∧ Clones X B R d := by
  rcases classify_all hx with h|h|⟨r,h,hr⟩
  · exact .inl h
  · exact .inr (.inl h)
  obtain ⟨U,hu⟩ := h.live
  have hu' := Rate.mem_shores.mp hu
  by_cases he : ∀ V, r.Shore X V → Anchored (Rate.root X U) V U
  · exact .inr (.inr ⟨_,_,_,(hr _ hu').1,h.clones hu' (hr _ hu').2 he⟩)
  push Not at he
  obtain ⟨Q,hq,hq'⟩ := he
  obtain ⟨B,hb,hs,ht,hd⟩ := h.simple_drop (Rate.positive hx hu'.2.bound) hu' hq (hr _ hu').2 hq'
  have hc := (hr _ hq).1.many.trans (card_le_card hs)
  exact .inr (.inl ⟨B,hb,Rate.inherit_pattern hx hu'.2 hb.1 ht hc,hd⟩)

end
end Breakup

namespace Breakup
open Finset Blocks
open scoped Classical
noncomputable section
variable {n m l k d t w : ℕ} {X Q : Family n} {E : Family l}

def blocks (d t : ℕ) := d * (t+1) + 1


end
end Breakup

namespace Breakup
open Finset Blocks
open scoped Classical
noncomputable section
variable {n m l k d t w g c : ℕ} {X Q : Family n} {E : Family l}
variable {M : Fin w → Family m}

def Scatter (M : Fin w → Family m) (g c : ℕ) :=
  ∀ S : Finset (Fin w), S.Nonempty → S.card ≤ g →
    ∃ i ∈ S, ∃ V : Edge m, V.card ≤ c ∧
      ∀ j ∈ S, i ≠ j → support (M i) ∩ support (M j) ⊆ V

lemma Scatter.linear (h : Scatter M g c) (hg : 2 ≤ g) {i j} (hne : i ≠ j) :
    (support (M i) ∩ support (M j)).card ≤ c := by
  obtain ⟨u,hu,V,hv,ht⟩ := h {i,j} (insert_nonempty _ _) (by rw [card_pair hne]; exact hg)
  rcases mem_insert.mp hu with rfl|hu
  · exact (card_le_card (ht _ (by simp) hne)).trans hv
  have := mem_singleton.mp hu
  subst u
  rw [inter_comm]
  exact (card_le_card (ht _ (by simp) hne.symm)).trans hv

lemma contained (hd : Scatter M Q.card c) (ht : Tied Q c)
    (hn : Q.Nonempty) (q : Place n m) (hq : ∀ e ∈ Q, e.map q ∈ univ.biUnion M) :
    ∃ i, send q Q ⊆ M i := by
  have aux (e : ↥Q) : ∃ i, e.val.map q ∈ M i := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (hq _ e.property)
    exact ⟨i,hi⟩
  choose f hf using aux
  let S := univ.image f
  have hs : S.Nonempty := by
    obtain ⟨a,ha⟩ := hn
    exact ⟨_,mem_image_of_mem f (mem_univ (⟨a,ha⟩ : ↥Q))⟩
  obtain ⟨i,hi,V,hv,hcross⟩ := hd S hs (card_image_le.trans (by rw [card_univ,Fintype.card_coe]))
  let A := Q.filter fun e => e.map q ∈ M i
  have ha : A.Nonempty := by
    obtain ⟨a,_,ha⟩ := mem_image.mp hi
    exact ⟨_,mem_filter.mpr ⟨a.property,ha ▸ hf a⟩⟩
  refine ⟨i,?_⟩
  intro e he
  obtain ⟨a,ha',rfl⟩ := mem_image.mp he
  by_contra h
  have hne : (Q \ A).Nonempty := ⟨a,mem_sdiff.mpr ⟨ha',fun he => h (mem_filter.mp he).2⟩⟩
  have hle : (support A ∩ support (Q \ A)).map q ⊆ V := by
    intro v hmem
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hmem
    obtain ⟨b,hb,hxb⟩ := mem_biUnion.mp (mem_inter.mp hx).1
    obtain ⟨u,hu,hxu⟩ := mem_biUnion.mp (mem_inter.mp hx).2
    obtain ⟨hu,hu'⟩ := mem_sdiff.mp hu
    let z : ↥Q := ⟨u,hu⟩
    have hneq : i ≠ f z := fun he => hu' (mem_filter.mpr ⟨hu,by rw [he]; exact hf z⟩)
    exact hcross _ (mem_image_of_mem _ (mem_univ z)) hneq (mem_inter.mpr
      ⟨sub_support (mem_filter.mp hb).2 (mem_map.mpr ⟨_,hxb,rfl⟩),
        sub_support (hf z) (mem_map.mpr ⟨_,hxu,rfl⟩)⟩)
  have := (card_le_card hle).trans hv
  rw [card_map] at this
  exact (ht A (filter_subset _ _) ha hne).not_ge this
lemma plenty {D : Family m} {M : Fin w → Family m}
    (hbound : D.card ≤ w * t) (hw : blocks d t ≤ w)
    (hd : ∀ i j, i ≠ j → Disjoint (M i) (M j)) :
    ∃ f : Fin d ↪ Fin w, ∀ i, (M (f i) ∩ D).card ≤ t := by
  let N := fun i => M i ∩ D
  let S := univ.filter (fun i => (N i).card ≤ t)
  have h₁ (A : Finset (Fin w)) (ha : ∀ i ∈ A, t < (N i).card) :
      A.card * (t+1) ≤ (A.biUnion N).card := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert i A hi ih =>
      have hh : Disjoint (N i) (A.biUnion N) := by
        rw [disjoint_left]
        intro e he hf
        obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hf
        exact disjoint_left.mp (hd i j (by rintro rfl; contradiction)) (mem_inter.mp he).1
          (mem_inter.mp hj').1
      rw [card_insert_of_notMem hi,add_mul,one_mul,biUnion_insert,card_union_of_disjoint hh]
      have := ha i (mem_insert_self _ _)
      have := ih (fun j hj => ha _ (mem_insert_of_mem hj))
      omega
  have h₂ := h₁ (univ \ S) (by
    intro i hi
    have := (mem_sdiff.mp hi).2
    simpa [S] using this)
  have hs : (univ \ S).biUnion N ⊆ D := by
    intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    exact (mem_inter.mp hi).2
  have h₃ := (h₂.trans (card_le_card hs)).trans hbound
  have h₄ := congrArg (· * (t+1)) (card_sdiff_add_card_eq_card (subset_univ S))
  rw [card_univ,Fintype.card_fin,add_mul,Nat.mul_succ w] at h₄
  have hle : d ≤ S.card := by
    by_contra! h
    have := Nat.mul_le_mul_right (t+1) (le_of_lt h)
    unfold blocks at hw
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin d) ≤ Fintype.card ↥S by simpa using hle)
  exact ⟨f.trans (Function.Embedding.subtype _),fun i => (mem_filter.mp (f i).property).2⟩

end
end Breakup

namespace Breakup
open Finset Blocks OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {n m l k d t w g c : ℕ} {X Q : Family n} {E : Family l} {R : Edge n}

def need (d c m : ℕ) := if c = 0 then d else m*d+1

lemma match_root (hr : R.card ≤ 1) (p : Fin (need d R.card m) → Place n m) :
    ∃ f : Fin d ↪ Fin (need d R.card m), ∀ i j, ∀ x ∈ R, p (f i) x = p (f j) x := by
  by_cases hz : R.card = 0
  · have h : d ≤ need d R.card m := by simp [need,hz]
    exact ⟨Fin.castLEEmb h,by simp [card_eq_zero.mp hz]⟩
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
  obtain ⟨v,hv⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card
    (fun i => p i x) (n := d) (by simp [need,hz])
  let V := univ.filter fun i => p i x = v
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin d) ≤ Fintype.card ↥V by rw [Fintype.card_fin,Fintype.card_coe]; exact hv.le)
  refine ⟨f.trans (Function.Embedding.subtype _),?_⟩
  intro i j y hy
  rw [card_le_one.mp hr _ hy _ hx]
  exact (mem_filter.mp (f i).property).2.trans (mem_filter.mp (f j).property).2.symm
def Yes (X : Family n) (E : Family l) (t : ℕ) :=
  ∃ D ⊆ E, D.card ≤ t ∧ ¬ Copy X (E \ D)

lemma yes_iff (F : Hypergraph k) (H : Instance k) :
    CanDelete F H ↔ Yes F.edges.toFinset H.1.edges.toFinset H.2 := by
  simp only [CanDelete,HasCopy,Yes,Copy,List.mem_toFinset]

lemma back_copy (hu : uniformFamily k Q) {p : Place n m} (hn : n ≤ l) {u : Place l m}
    (h : send p Q ⊆ send u E) : Copy Q E := by
  let F : Hypergraph k := ⟨n,Q.toList,nodup_toList _,fun e he => hu e (mem_toList.mp he)⟩
  have hh := Cut.project F E u hn p (fun e he =>
    mem_image.mp (h (mem_image_of_mem _ (mem_toList.mp he))))
  obtain ⟨q,hq⟩ := hh
  exact ⟨q,fun e he => hq _ (mem_toList.mpr he)⟩

lemma unmap (u : Place l m) {D : Family m} (hd : (send u E ∩ D).card ≤ t)
    (hn : ¬Copy Q (send u E \ D)) : Yes Q E t := by
  let V := E.filter fun e => e.map u ∈ D
  have hc : V.card ≤ (send u E ∩ D).card :=
    card_le_card_of_injOn (map u) (fun e he => mem_inter.mpr
      ⟨mem_image_of_mem _ (mem_filter.mp he).1,(mem_filter.mp he).2⟩) (map_injective _).injOn
  refine ⟨V,filter_subset _ _,hc.trans hd,?_⟩
  rintro ⟨p,hp⟩
  apply hn
  refine ⟨p.trans u,?_⟩
  intro e he
  rw [← map_map]
  obtain ⟨he',he''⟩ := mem_sdiff.mp (hp e he)
  exact mem_sdiff.mpr ⟨mem_image_of_mem _ he',fun h => he'' (mem_filter.mpr ⟨he',h⟩)⟩

lemma multiply (hk : 2 ≤ k) (hc : Clones X Q R d) (hq : Pattern k Q) (hn : n ≤ l)
    (he : uniformFamily k E) (hw : blocks (need d R.card m) t ≤ w)
    (hm : n ≤ m) (u : Fin w → Place l m)
    (hd : Scatter (fun i => send (u i) E) Q.card R.card) :
    Yes Q E t ↔ Yes X (univ.biUnion (fun i => send (u i) E)) (w*t) := by
  let M := fun i : Fin w => send (u i) E
  constructor
  · rintro ⟨D,hd',hc',hs⟩
    let N := fun i : Fin w => send (u i) D
    have ht : univ.biUnion N ⊆ univ.biUnion M := by
      intro e he'
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp he'
      exact mem_biUnion.mpr ⟨i,mem_univ _,sent_sub.mpr hd' hi⟩
    have hcost := bound_union N (c := t) (fun i => by unfold N; rw [sent_size]; exact hc') univ
    rw [card_univ,Fintype.card_fin] at hcost
    refine ⟨_,ht,hcost,?_⟩
    rintro ⟨p,hp⟩
    obtain ⟨i,hi⟩ := contained hd hc.ties
      (card_pos.mp (show 0 < Q.card by have := hq.many; omega)) p
      (fun e he' => (mem_sdiff.mp (hp _ (hc.small.1 he'))).1)
    apply hs
    apply back_copy hq.uni (p := p) hn (u := u i)
    intro e he'
    obtain ⟨a,ha,ha'⟩ := mem_image.mp he'
    obtain ⟨b,hb,hb'⟩ := mem_image.mp (hi he')
    exact mem_image.mpr ⟨b,mem_sdiff.mpr ⟨hb,fun h' => (mem_sdiff.mp (hp a (hc.small.1 ha))).2
      (mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨b,h',hb'.trans ha'.symm⟩⟩)⟩,hb'⟩
  rintro ⟨D,hD,hl,hfree⟩
  have hdis (i j : Fin w) (hne : i ≠ j) : Disjoint (M i) (M j) := by
    rw [disjoint_left]
    intro e he₁ he₂
    have hcard : e.card = k := by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he₁
      rw [card_map,he _ ha]
    have hle := (card_le_card (subset_inter (sub_support he₁) (sub_support he₂))).trans
      ((hd.linear hq.many hne).trans hc.narrow)
    omega
  obtain ⟨f,hf⟩ := plenty hl hw hdis
  by_contra hno
  apply hfree
  let G := fun i => M (f i) \ D
  have aux (i) : ∃ p : Place n m, ∀ e ∈ Q, e.map p ∈ G i := by
    by_contra hni
    exact hno (unmap (u (f i)) (hf i) hni)
  choose p hp using aux
  obtain ⟨a,ha⟩ := match_root hc.narrow p
  obtain ⟨q,hq'⟩ := hc.combine hm (fun i => G (a i)) (fun i => p (a i)) (fun i => hp _) ha (by
    intro i j hij
    exact (card_le_card (inter_subset_inter (support_mono sdiff_subset)
      (support_mono sdiff_subset))).trans (hd.linear hq.many (f.injective.ne (a.injective.ne hij))))
  refine ⟨q,?_⟩
  intro e he'
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp (hq' _ he')
  obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨f (a i),mem_univ _,hi⟩,hni⟩

end
end Breakup

namespace LiftNet
open Finset
noncomputable section

variable {L b g : ℕ}
abbrev State (L : ℕ) := (ZMod L × ZMod L) × ZMod L × ZMod L
abbrev Vec (L : ℕ) := ZMod L × ZMod L

def top (b : ℕ) (d : ℤ) (s : State L) : State L :=
  ((s.1.1+d*(b*s.2.1),s.1.2+d*(1+b*s.2.2)),s.2)

def bot (b : ℕ) (d : ℤ) (s : State L) : State L :=
  (s.1,s.2.1+d*(1+b*s.1.1),s.2.2+d*(b*s.1.2))

lemma top_add (s : State L) (d e : ℤ) : top b d (top b e s) = top b (d+e) s := by
  ext1
  · ext1 <;> simp only [top,Int.cast_add] <;> ring
  rfl

lemma bot_add (s : State L) (d e : ℤ) : bot b d (bot b e s) = bot b (d+e) s := by
  ext1
  · rfl
  ext1 <;> simp only [bot,Int.cast_add] <;> ring

lemma top_zero (s : State L) : top b 0 s = s := by simp [top]
lemma bot_zero (s : State L) : bot b 0 s = s := by simp [bot]

def dot (r v : Vec L) := r.1*v.1+r.2*v.2
def eval (b : ℕ) (s : State L) (v : Vec L) : Vec L :=
  (v.1+b*dot s.1 v,v.2+b*dot s.2 v)

lemma top_eval (s : State L) (d : ℤ) (v : Vec L) :
    eval b (top b d s) v = ((eval b s v).1+b*d*(eval b s v).2,(eval b s v).2) := by
  ext1
  · simp only [eval,top,dot]; ring
  rfl

lemma bot_eval (s : State L) (d : ℤ) (v : Vec L) :
    eval b (bot b d s) v = ((eval b s v).1,(eval b s v).2+b*d*(eval b s v).1) := by
  ext1
  · rfl
  simp only [eval,bot,dot]; ring

lemma solve (s : State L) (h : L = b^g) : ∃ v, eval b s v = (1,0) := by
  have aux (i : ℕ) : ∃ v w : Vec L, eval b s v =
      (1+(b:ZMod L)^i*w.1,(b:ZMod L)^i*w.2) := by
    induction i with
    | zero => exact ⟨(0,0),(-1,0),by simp [eval,dot]⟩
    | succ i ih =>
      obtain ⟨v,w,hv⟩ := ih
      let u : Vec L := (v.1-(b:ZMod L)^i*w.1,v.2-(b:ZMod L)^i*w.2)
      refine ⟨u,(-dot s.1 w,-dot s.2 w),?_⟩
      rw [eval,Prod.mk.injEq] at hv
      ext1
      · simp only [eval,dot,u,pow_succ]
        simp only [dot] at hv
        rw [show v.1 - (b:ZMod L)^i * w.1 + b * (s.1.1 * (v.1 - (b:ZMod L)^i * w.1) +
          s.1.2 * (v.2 - (b:ZMod L)^i * w.2)) = (v.1+b*(s.1.1*v.1+s.1.2*v.2)) -
          (b:ZMod L)^i*w.1 - b^i*b*(s.1.1*w.1+s.1.2*w.2) by ring,hv.1]
        ring
      simp only [eval,dot,u,pow_succ]
      simp only [dot] at hv
      rw [show v.2 - (b:ZMod L)^i * w.2 + b * (s.2.1 * (v.1 - (b:ZMod L)^i * w.1) +
        s.2.2 * (v.2 - (b:ZMod L)^i * w.2)) = (v.2+b*(s.2.1*v.1+s.2.2*v.2)) -
        (b:ZMod L)^i*w.2 - b^i*b*(s.2.1*w.1+s.2.2*w.2) by ring,hv.2]
      ring
  obtain ⟨v,w,hv⟩ := aux g
  have hz : (b:ZMod L)^g = 0 := by rw [← Nat.cast_pow,← h,ZMod.natCast_self]
  exact ⟨v,by simpa only [hz,zero_mul,add_zero] using hv⟩

lemma jump {a c d : ℤ} {i : ℕ} (hb : 3 ≤ b) (h : a.natAbs < c.natAbs)
    (hc : c.natAbs ≤ b^(2*i)) (hd : d ≠ 0) (hs : d.natAbs < b) :
    c.natAbs < (a+b*d*c).natAbs ∧ (a+b*d*c).natAbs ≤ b^(2*(i+1)) := by
  have he : ((b:ℤ)*d*c).natAbs = b*d.natAbs*c.natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast]
  constructor
  · have h₁ := Int.natAbs_sub_le (a+b*d*c) a
    rw [add_sub_cancel_left,he] at h₁
    have h₂ := Nat.mul_le_mul_right c.natAbs (hb.trans
      (Nat.le_mul_of_pos_right b (Int.natAbs_pos.mpr hd)))
    omega
  apply (Int.natAbs_add_le _ _).trans
  rw [he,mul_add,mul_one,pow_add,pow_two,mul_comm (b^(2*i))]
  apply le_trans _ (Nat.mul_le_mul_left _ hc)
  have h₁ := Nat.mul_le_mul_left b (show d.natAbs + 1 ≤ b from hs)
  rw [mul_add,mul_one] at h₁
  have h₂ := Nat.mul_le_mul_right c.natAbs (show 1+b*d.natAbs ≤ b*b by omega)
  rw [add_mul,one_mul] at h₂
  omega
end
end LiftNet

namespace LiftNet
open Finset
noncomputable section

variable {L b l D g : ℕ}
abbrev Piece (D L : ℕ) := Fin D × State L

def pin (b : ℕ) (i : Piece D L) (x : Fin l) := bot b (-i.1.val : ℤ) (top b x.val i.2)
def touch (b : ℕ) (i j : Piece D L) (x : Fin l) := i ≠ j ∧ pin b i x = pin b j x

variable {i j k : Piece D L} {x y : Fin l} {t : ℕ}
lemma shared (h : touch b i j x) : j.1.val ≠ i.1.val ∧
    top b x.val j.2 = bot b ((j.1.val:ℤ)-i.1.val) (top b x.val i.2) := by
  have he := congrArg (bot b j.1.val) h.2
  unfold pin at he
  rw [bot_add,bot_add,add_neg_cancel,bot_zero,← sub_eq_add_neg] at he
  refine ⟨?_,he.symm⟩
  intro hh
  rw [hh,sub_self,bot_zero] at he
  have he' := congrArg (top b (-x.val:ℤ)) he
  rw [top_add,top_add,neg_add_cancel,top_zero,top_zero] at he'
  exact h.1 (Prod.ext (Fin.ext hh.symm) he')

lemma step {n : ℕ} {x y : Fin n} (hn : n ≤ b) (hne : x.val ≠ y.val) :
    (x.val:ℤ)-y.val ≠ 0 ∧ ((x.val:ℤ)-y.val).natAbs < b := by omega

def Seen (b t : ℕ) (i j : Piece D L) (x : Fin l) :=
  ∃ (v : Vec L) (a c : ℤ), (eval b i.2 v).2 = 0 ∧
    eval b (top b x.val j.2) v = ((a:ZMod L),(c:ZMod L)) ∧ a.natAbs < c.natAbs ∧ c.natAbs ≤ b^(2*t)

lemma start (h : touch b i j x) (hb : 3 ≤ b) (hd : D ≤ b) (hl : L = b^g) :
    Seen b 1 i j x := by
  obtain ⟨hn,he⟩ := shared h
  obtain ⟨v,hv⟩ := solve (top b x.val i.2) hl
  obtain ⟨h₁,h₂⟩ := step hd hn
  obtain ⟨ha,hc⟩ := jump (a := 0) (c := 1) (i := 0) hb (by decide) (by simp) h₁ h₂
  refine ⟨v,1,0+(b:ℤ)*(j.1.val-i.1.val)*1,?_,?_,ha,hc⟩
  · rw [top_eval] at hv
    exact (Prod.mk.inj hv).2
  rw [he,bot_eval,hv]
  simp

lemma advance (h : Seen b t i j x) (e : touch b j k y) (hne : y ≠ x)
    (hb : 3 ≤ b) (hd : D ≤ b) (hl : l ≤ b) :
    Seen b (t+2) i k y := by
  obtain ⟨v,a,c,hv,he,ha,hc⟩ := h
  obtain ⟨hn,he'⟩ := shared e
  obtain ⟨h₁,h₂⟩ := step hl (show y.val ≠ x.val from fun h => hne (Fin.ext h))
  obtain ⟨h₃,h₄⟩ := step hd hn
  obtain ⟨h₅,h₆⟩ := jump hb ha hc h₁ h₂
  obtain ⟨h₇,h₈⟩ := jump hb h₅ h₆ h₃ h₄
  refine ⟨v,_,_,hv,?_,h₇,h₈⟩
  have ht : top b y.val j.2 = top b ((y.val:ℤ)-x.val) (top b x.val j.2) := by
    rw [top_add,sub_add_cancel]
  rw [he',bot_eval,ht,top_eval,he]
  simp

lemma different (h : Seen b t i j x) (hl : b^(2*t) < L) : i ≠ j := by
  rintro rfl
  obtain ⟨v,a,c,hv,he,ha,hc⟩ := h
  rw [top_eval,hv] at he
  have ht := (ZMod.intCast_zmod_eq_zero_iff_dvd c L).mp (Prod.mk.inj he).2.symm
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ht (hc.trans_lt hl)
  rw [hz,Int.natAbs_zero] at ha
  omega
end
end LiftNet

namespace LiftNet
open Finset
open scoped Classical
noncomputable section
variable {L b l D g w m : ℕ}

def Thin (g : ℕ) (p : Fin w → Fin l ↪ Fin m) :=
  ∀ S : Finset (Fin w), S.Nonempty → S.card ≤ g →
    ∃ i ∈ S, ∃ v : Fin m, ∀ j ∈ S, i ≠ j → ∀ x y, p i x = p j y → p i x = v

lemma thin {p : Fin w → Fin l ↪ Fin m} {q : Fin w → Piece D L}
    (hl : 0 < l) (ha : 3 ≤ b) (hd : D ≤ b) (hb : l ≤ b) (he : L = b^(4*g+1))
    (hp : ∀ i j, i ≠ j → ∀ x y, p i x = p j y → touch b (q i) (q j) x) : Thin g p := by
  intro S hn hs
  by_contra h
  have more (i) (hi : i ∈ S) (x : Fin l) :
      ∃ y : Fin l, y ≠ x ∧ ∃ j ∈ S, touch b (q i) (q j) y := by
    have hh : ¬ ∀ j ∈ S, i ≠ j → ∀ y z, p i y = p j z → p i y = p i x :=
      fun hh => h ⟨i,hi,p i x,hh⟩
    push Not at hh
    obtain ⟨j,hj,hne,y,z,he',hne'⟩ := hh
    exact ⟨y,fun hy => hne' (congrArg _ hy),j,hj,hp i j hne y z he'⟩
  have fresh {t : ℕ} {x : Fin l} {i j : Fin w} (ht : t ≤ 2*g)
      (hseen : Seen b t (q i) (q j) x) : i ≠ j := by
    apply mt (congrArg q) (different hseen ?_)
    rw [he]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  have path (d : ℕ) (hle : d ≤ g) :
      ∃ A ⊆ S, A.card = d ∧ ∃ j ∈ S, ∃ x : Fin l, ∀ i ∈ A, ∃ t ≤ 2*d, Seen b t (q i) (q j) x := by
    induction d with
    | zero =>
      obtain ⟨i,hi⟩ := hn
      exact ⟨∅,empty_subset _,rfl,i,hi,⟨0,hl⟩,by simp⟩
    | succ d ih =>
      obtain ⟨A,hs',hc,j,hj,x,hx⟩ := ih (by omega)
      obtain ⟨y,hne,k,hk,ht⟩ := more _ hj x
      have hnot : j ∉ A := by
        intro ha'
        obtain ⟨t,ht',hr⟩ := hx j ha'
        exact fresh (by omega) hr rfl
      refine ⟨insert j A,insert_subset hj hs',by rw [card_insert_of_notMem hnot,hc],k,hk,y,?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact ⟨1,by omega,start ht ha hd he⟩
      obtain ⟨t,ht',hr⟩ := hx i hi
      exact ⟨t+2,by omega,advance hr ht hne ha hd hb⟩
  obtain ⟨A,hsub,hcard,j,hj,x,hx⟩ := path S.card hs
  obtain ⟨t,ht,hr⟩ := hx j ((eq_of_subset_of_card_le hsub hcard.ge).symm ▸ hj)
  exact fresh (by omega) hr rfl

end
end LiftNet

namespace LiftNet
open Finset
noncomputable section
variable {L b l D g w m : ℕ}

def space (L : ℕ) := L*(L*(L*L))
def load (L z : ℕ) : State L := ((z,(z / L : ℕ)),((z/L/L : ℕ),(z/L/L/L : ℕ)))

def code (L a c e h : ℕ) := a + L*(c + L*(e + L*h))
def raw (L b y z x : ℕ) :=
  let a := z+x*(b*(z/L/L))
  let c := z/L+x*(1+b*(z/L/L/L))
  code L (a%L) (c%L) ((z/L/L+(L-y)*(1+b*a))%L) ((z/L/L/L+(L-y)*(b*c))%L)

lemma read_code (a c e h : ℕ) (ha : a < L) (hc : c < L) (he : e < L) (hh : h < L) :
    load L (code L a c e h) = ((↑a,↑c),(↑e,↑h)) ∧ code L a c e h < space L := by
  have hp : 0 < L := by omega
  have hi {v x t : ℕ} (hv : v < L) (hx : x < t) : v+L*x < L*t := by
    rw [add_comm]
    exact (Nat.add_lt_add_left hv _).trans_le (by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left L hx)
  refine ⟨?_,hi ha (hi hc (hi he hh))⟩
  simp only [load,code,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hc,
    Nat.div_eq_of_lt he,zero_add,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero]

lemma cast_mod (a : ℕ) : ((a%L:ℕ):ZMod L) = a := by
  have he := congrArg (Nat.cast : ℕ → ZMod L) (Nat.mod_add_div a L)
  simpa using he

lemma raw_ok (hl : 0 < L) (hd : D ≤ L) (i : Fin D) (z : ℕ) (x : Fin l) :
    load L (raw L b i.val z x.val) = pin b (i,load L z) x ∧
    raw L b i.val z x.val < space L := by
  unfold raw
  dsimp only
  refine ⟨?_,?_⟩
  · rw [(read_code _ _ _ _ (Nat.mod_lt _ hl) (Nat.mod_lt _ hl) (Nat.mod_lt _ hl) (Nat.mod_lt _ hl)).1]
    simp only [cast_mod,pin,bot,top,load,Int.cast_neg,Int.cast_natCast,Nat.cast_add,Nat.cast_mul,
      Nat.cast_one,Nat.cast_sub (i.isLt.le.trans hd),ZMod.natCast_self,zero_sub]
  exact (read_code _ _ _ _ (Nat.mod_lt _ hl) (Nat.mod_lt _ hl) (Nat.mod_lt _ hl) (Nat.mod_lt _ hl)).2

lemma load_inj (hl : 0 < L) {a c : ℕ} (ha : a < space L) (hc : c < space L)
    (he : load L a = load L c) : a = c := by
  haveI : NeZero L := ⟨hl.ne'⟩
  have aux {x y : ℕ} (hx : (x:ZMod L) = y) (hy : x/L = y/L) : x = y := by
    have h := congrArg ZMod.val hx
    rw [ZMod.val_natCast,ZMod.val_natCast] at h
    calc
      _ = x % L + L*(x/L) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [h,hy,Nat.mod_add_div]
  have hv {x : ℕ} (hx : x < space L) : x/L/L/L/L = 0 := by
    apply Nat.div_eq_of_lt
    rw [Nat.div_lt_iff_lt_mul hl,Nat.div_lt_iff_lt_mul hl,Nat.div_lt_iff_lt_mul hl]
    unfold space at hx
    simpa only [mul_assoc] using hx
  simp only [load,Prod.mk.injEq] at he
  exact aux he.1.1 (aux he.1.2 (aux he.2.1 (aux he.2.2 ((hv ha).trans (hv hc).symm))))

end
end LiftNet

namespace LiftNet
open Finset
noncomputable section
variable {l D g : ℕ}

def base (l D : ℕ) := l+D+3
def size (l D g : ℕ) := (base l D)^(4*g+1)
def span (l D g : ℕ) := space (size l D g)

lemma size_ok (l D g : ℕ) : 0 < size l D g ∧ D ≤ size l D g := by
  have h : base l D ≤ size l D g := by
    simpa only [pow_one,size] using Nat.pow_le_pow_right (show 0 < base l D by unfold base; omega)
      (show 1 ≤ 4*g+1 by omega)
  unfold base at h
  omega
lemma span_pos (l D g : ℕ) : 0 < span l D g :=
  let h := (size_ok l D g).1
  Nat.mul_pos h (Nat.mul_pos h (Nat.mul_pos h h))

def loc (l D g u x : ℕ) := x+l*raw (size l D g) (base l D) (u%D) (u/D) x
def mark (l D g : ℕ) (i : Fin (span l D g*D)) : Fin D :=
  ⟨i.val%D,Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt i.isLt))⟩
def part (l D g : ℕ) (i : Fin (span l D g*D)) : Piece D (size l D g) :=
  (mark l D g i,load _ (i.val/D))

lemma part_inj : Function.Injective (part l D g) := by
  intro i j he
  have hp : 0 < D := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt i.isLt)
  have h₁ : i.val%D = j.val%D := congrArg Fin.val (Prod.mk.inj he).1
  have h₂ := load_inj (size_ok l D g).1 ((Nat.div_lt_iff_lt_mul hp).mpr i.isLt)
    ((Nat.div_lt_iff_lt_mul hp).mpr j.isLt) (Prod.mk.inj he).2
  apply Fin.ext
  rw [← Nat.mod_add_div i.val D,h₁,h₂,Nat.mod_add_div]

def place (l D g : ℕ) (i : Fin (span l D g*D)) : Fin l ↪ Fin (span l D g*l) where
  toFun x := ⟨loc l D g i.val x.val,by
    have h := (raw_ok (b := base l D) (size_ok l D g).1 (size_ok l D g).2
      (mark l D g i) (i.val/D) x).2
    unfold loc
    rw [mul_comm _ l,add_comm]
    exact (Nat.add_lt_add_left x.isLt _).trans_le (by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left l h)⟩
  inj' := fun _ _ he => (Cut.unique (congrArg Fin.val he)).1

lemma collision (i j : Fin (span l D g * D)) (h : i ≠ j) (x y : Fin l)
    (he : place l D g i x = place l D g j y) :
    touch (base l D) (part l D g i) (part l D g j) x := by
  have hv : loc l D g i.val x.val = loc l D g j.val y.val := congrArg Fin.val he
  unfold loc at hv
  obtain ⟨rfl,hv'⟩ := Cut.unique hv
  refine ⟨part_inj.ne h,?_⟩
  have hh (z : Fin (span l D g*D)) := (raw_ok (b := base l D) (size_ok l D g).1 (size_ok l D g).2
    (mark l D g z) (z.val/D) x).1
  exact (hh i).symm.trans ((congrArg (load (size l D g)) hv').trans (hh j))
lemma forest (hl : 0 < l) : Thin g (place l D g) := by
  apply thin (q := part l D g) (b := base l D) hl (by unfold base; omega)
    (by unfold base; omega) (by unfold base; omega) rfl
  exact collision
end
end LiftNet

namespace Breakup
open Finset Blocks LiftNet
open scoped Classical
noncomputable section
variable {n m l k d t w g c : ℕ} {X Q : Family n} {E : Family l} {R : Edge n}

def pad (l d t : ℕ) := l + blocks d t
def factor (a d t c : ℕ) := if c = 0 then 1 else blocks (a*d+1) t
def many (l d t g c : ℕ) :=
  let a := pad l d t
  let D := factor a d t c
  span a D g * D
def area (l d t g c : ℕ) :=
  let a := pad l d t
  span a (factor a d t c) g * a

lemma bigger (l d t g c : ℕ) : l ≤ area l d t g c :=
  (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (span_pos _ _ _))

lemma many_ok (l d t g c : ℕ) :
    blocks (need d c (area l d t g c)) t ≤ many l d t g c := by
  let a := pad l d t
  let D := factor a d t c
  let P := span a D g
  have hp : 0 < P := span_pos _ _ _
  change blocks (need d c (P*a)) t ≤ P*D
  by_cases hz : c = 0
  · have hs := (size_ok a D g).1
    have h₁ : a ≤ size a D g := by
      have h : base a D ≤ size a D g := by
        simpa only [pow_one,size] using Nat.pow_le_pow_right (show 0 < base a D by unfold base; omega)
          (show 1 ≤ 4*g+1 by omega)
      unfold base at h
      omega
    have h₂ : a ≤ P := h₁.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hs (Nat.mul_pos hs hs)))
    rw [need,if_pos hz,show D = 1 by simp [D,factor,hz],mul_one]
    exact (Nat.le_add_left _ _).trans h₂
  rw [need,if_neg hz,show D = blocks (a*d+1) t by simp [D,factor,hz]]
  unfold blocks
  rw [mul_add P _ 1,mul_one,← mul_assoc,mul_add P _ 1,mul_one,← mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_left hp _)) hp

def embed (l d t g c : ℕ) (i : Fin (many l d t g c)) : Place l (area l d t g c) :=
  (Fin.castLEEmb (show l ≤ pad l d t from Nat.le_add_right _ _)).trans
    (place _ (factor (pad l d t) d t c) g i)

lemma scattered (E : Family l) (d t g c : ℕ) :
    Scatter (fun i => send (embed l d t g c i) E) g c := by
  let a := pad l d t
  let D := factor a d t c
  have hp : 0 < a := by unfold a pad blocks; omega
  intro S hn hs
  obtain ⟨i,hi,v,hv⟩ := forest (D := D) hp S hn hs
  let V : Edge (span a D g*a) := if c = 0 then ∅ else {v}
  have hvv : V.card ≤ c := by unfold V; split <;> simp <;> omega
  refine ⟨i,hi,V,hvv,?_⟩
  intro j hj hne z hz
  rw [sent_support,sent_support] at hz
  obtain ⟨x,hx,rfl⟩ := mem_map.mp (mem_inter.mp hz).1
  obtain ⟨y,hy,he⟩ := mem_map.mp (mem_inter.mp hz).2
  let f := Fin.castLEEmb (show l ≤ a from Nat.le_add_right _ _)
  have he' : place a D g i (f x) = place a D g j (f y) := he.symm
  unfold V
  split
  · rename_i h₀
    have hh := (shared (collision _ _ hne _ _ he')).1
    have ht (p : Fin D) : p.val < D := p.isLt
    have h₁ := ht (part a D g i).1
    have h₂ := ht (part a D g j).1
    have : D = 1 := by simp [D,factor,h₀]
    omega
  exact mem_singleton.mpr (hv _ hj hne _ _ he')
end
end Breakup

namespace Breakup
open LiftNet BitMachine Cut.Write
noncomputable section
variable {A : Type} {E : Context A} {l t L y b z x : A → ℕ}

lemma raw_fast (hL : Number E L) (hb : Number E b) (hy : Number E y)
    (hz : Number E z) (hx : Number E x) :
    Number E (fun u => raw (L u) (b u) (y u) (z u) (x u)) := by
  have h₁ := hz.div hL
  have h₂ := h₁.div hL
  have h₃ := h₂.div hL
  have ho := Number.fixed E 1
  have ha := hz.add (hx.mul (hb.mul h₂))
  have hc := h₁.add (hx.mul (ho.add (hb.mul h₃)))
  have he := h₂.add ((hL.sub hy).mul (ho.add (hb.mul ha)))
  have hh := h₃.add ((hL.sub hy).mul (hb.mul hc))
  exact (ha.mod hL).add (hL.mul ((hc.mod hL).add (hL.mul ((he.mod hL).add (hL.mul (hh.mod hL))))))

lemma pad_fast (hl : Number E l) (ht : Number E t) (d : ℕ) :
    Number E (fun u => pad (l u) d (t u)) :=
  hl.add (((Number.fixed _ d).mul (ht.add (Number.fixed _ 1))).add (Number.fixed _ 1))

lemma factor_fast (hl : Number E l) (ht : Number E t) (d c : ℕ) :
    Number E (fun u => factor (l u) d (t u) c) :=
  by
  by_cases h : c = 0
  · simpa only [factor,if_pos h] using Number.fixed E 1
  simp only [factor,if_neg h]
  exact ((((hl.mul (Number.fixed _ d)).add (Number.fixed _ 1)).mul
      (ht.add (Number.fixed _ 1))).add (Number.fixed _ 1))

lemma size_fast (hl : Number E l) (ht : Number E t) (g : ℕ) :
    Number E (fun u => size (l u) (t u) g) :=
  fixedPow ((hl.add ht).add (Number.fixed _ 3)) _

lemma span_fast (hl : Number E l) (ht : Number E t) (g : ℕ) :
    Number E (fun u => span (l u) (t u) g) :=
  let h := size_fast hl ht g
  h.mul (h.mul (h.mul h))

lemma loc_fast (hl : Number E l) (ht : Number E t) (hz : Number E z) (hx : Number E x) (g : ℕ) :
    Number E (fun u => loc (l u) (t u) g (z u) (x u)) :=
  hx.add (hl.mul (raw_fast (size_fast hl ht g) ((hl.add ht).add (Number.fixed _ 3))
    (hz.mod ht) (hz.div ht) hx))

end
end Breakup

namespace Breakup
open Finset Blocks LiftNet OMA.S_arxiv_2502_06045 BitMachine
open scoped Classical
noncomputable section

variable {k n d : ℕ} {X Q : Family n}

def Hard (k : ℕ) (X : Family n) :=
  ∀ L, InNP L → ∃ R : Rows k, R.Effective ∧
    ∀ x, L x ↔ Yes X (R.graph x).edges.toFinset (R.threshold x)

lemma hard_iff (F : Hypergraph k) : Cut.Complete F ↔ Hard k F.edges.toFinset := by
  unfold Cut.Complete Hard
  simp only [yes_iff,Rows.instanceOf]

namespace Batch
variable (n d g c : ℕ) (R : Rows k)

def copies (x : Word) := many (R.order x) d (R.threshold x) g c
def width (x : Word) := area (R.order x) d (R.threshold x) g c
def atVertex (x : Word) (u j : ℕ) :=
  let a := pad (R.order x) d (R.threshold x)
  loc a (factor a d (R.threshold x) c) g u j

def bit (x : Word) (i v : ℕ) := ∃ j < R.order x,
  R.bit x (i % R.count x) j ∧ atVertex d g c R x (i / R.count x) j = v

def row (x : Word) (i : ℕ) : Edge (width d g c R x) :=
  univ.filter fun v => bit d g c R x i v.val

lemma row_eq (x : Word) (z : Fin (copies d g c R x)) (i : ℕ) (hi : i < R.count x) :
    row d g c R x (i + R.count x * z.val) = (R.row x i).map (embed (R.order x) d (R.threshold x) g c z) := by
  have hp : 0 < R.count x := by omega
  ext v
  rw [row,mem_filter,and_iff_right (mem_univ _),bit,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hi,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hi,zero_add]
  constructor
  · rintro ⟨j,hj,h₁,h₂⟩
    exact mem_map.mpr ⟨⟨j,hj⟩,(R.spec x i _).mp h₁,Fin.ext h₂⟩
  intro h
  obtain ⟨j,hj,rfl⟩ := mem_map.mp h
  exact ⟨_,j.isLt,(R.spec x i j).mpr hj,rfl⟩

lemma unpack {x : Word} {z : ℕ} (hz : z < copies d g c R x * R.count x) :
    ∃ i < R.count x, ∃ u : Fin (copies d g c R x), z = i + R.count x * u.val := by
  have h : 0 < R.count x := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hz)
  exact ⟨_,Nat.mod_lt z h,⟨_,(Nat.div_lt_iff_lt_mul h).mpr hz⟩,(Nat.mod_add_div _ _).symm⟩

def table : Rows k where
  order x := width d g c R x
  count x := copies d g c R x * R.count x
  threshold x := copies d g c R x * R.threshold x
  live x i := n ≤ R.order x ∧ R.live x (i % R.count x)
  bit := bit d g c R
  row := row d g c R
  spec := by intro x z v; simp [row]
  uniform := by
    intro x z hz h
    obtain ⟨i,hi,u,rfl⟩ := unpack d g c R hz
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi] at h
    rw [row_eq d g c R x u i hi]
    exact (card_map _).trans (R.uniform _ _ hi h.2)

lemma effective (hr : R.Effective) : (table n d g c R).Effective := by
  have ha := pad_fast hr.order hr.threshold d
  have hh := factor_fast ha hr.threshold d c
  have hspan := span_fast ha hh g
  have hc : Number source (copies d g c R) := hspan.mul hh
  refine ⟨hspan.mul ha,hc.mul hr.count,hc.mul hr.threshold,?_,?_⟩
  · intro A E x hx i hi
    exact ((Number.fixed E n).le (hr.order.reindex hx)).and
      (hr.live _ _ _ hx _ (hi.mod (hr.count.reindex hx)))
  intro A E x hx i v hi hv
  have hn := hr.order.reindex hx
  have he := hr.count.reindex hx
  apply hn.exists_lt (fun y j => R.bit (x y) (i y % R.count (x y)) j ∧
    atVertex d g c R (x y) (i y / R.count (x y)) j = v y)
  intro B D π hf j hj
  exact (hr.bit _ _ _ (hx.trans hf) _ _ ((hi.mod he).reindex hf) hj).and
    ((loc_fast (ha.reindex (hx.trans hf)) (hh.reindex (hx.trans hf)) ((hi.div he).reindex hf) hj g).eq
      (hv.reindex hf))

lemma edges (x : Word) (hn : n ≤ R.order x) :
    ((table n d g c R).graph x).edges.toFinset = univ.biUnion (fun u =>
      send (embed (R.order x) d (R.threshold x) g c u) (R.graph x).edges.toFinset) := by
  ext e
  refine ((table n d g c R).mem_graph x e).trans ?_
  constructor
  · rintro ⟨z,hz,hl,rfl⟩
    change n ≤ R.order x ∧ R.live x (z % R.count x) at hl
    obtain ⟨i,hi,u,rfl⟩ := unpack d g c R hz
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi] at hl
    exact mem_biUnion.mpr ⟨u,mem_univ _,mem_image.mpr ⟨_,
      (R.mem_graph x _).mpr ⟨i,hi,hl.2,rfl⟩,(row_eq d g c R x u i hi).symm⟩⟩
  intro h
  obtain ⟨u,_,hu⟩ := mem_biUnion.mp h
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨i,hi,hl,rfl⟩ := (R.mem_graph x a).mp ha
  refine ⟨i + R.count x * u.val,?_,⟨hn,?_⟩,row_eq d g c R x u i hi⟩
  · change _ < copies d g c R x * R.count x
    rw [mul_comm,add_comm]
    exact (Nat.add_lt_add_left hi _).trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ u.isLt)
  rwa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]

lemma correct {X Q : Family n} {V : Edge n} (hk : 2 ≤ k) (hc : Clones X Q V d) (hq : Pattern k Q) (x : Word) :
    Yes Q (R.graph x).edges.toFinset (R.threshold x) ↔
      Yes X ((table n d Q.card V.card R).graph x).edges.toFinset ((table n d Q.card V.card R).threshold x) := by
  by_cases hn : n ≤ R.order x
  · rw [edges n d Q.card V.card R x hn]
    exact multiply hk hc hq hn (fun _ he => (R.graph x).uniform _ (List.mem_toFinset.mp he))
      (many_ok _ _ _ _ _) (hn.trans (bigger _ _ _ _ _)) _ (scattered _ _ _ _ _)
  constructor
  · intro _
    refine ⟨∅,empty_subset _,by simp,?_⟩
    rintro ⟨p,hp⟩
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < Q.card by have := hq.many; omega)
    obtain ⟨i,_,h,_⟩ := ((table n d Q.card V.card R).mem_graph x _).mp (mem_sdiff.mp (hp e (hc.small.1 he))).1
    exact hn h.1
  intro _
  refine ⟨∅,empty_subset _,by simp,?_⟩
  rintro ⟨p,hp⟩
  apply hn; change n ≤ (R.graph x).order; simpa using Fintype.card_le_of_injective p p.injective
end Batch

lemma grow {V : Edge n} (hk : 2 ≤ k) (hc : Clones X Q V d) (hq : Pattern k Q) (h : Hard k Q) : Hard k X := by
  intro L hL
  obtain ⟨R,hr,hh⟩ := h L hL
  exact ⟨Batch.table _ d Q.card V.card R,Batch.effective n d Q.card V.card R hr,fun x =>
    (hh x).trans (Batch.correct n d R hk hc hq x)⟩

lemma promote (hx : Pattern k X) (h : Drops X Q ∅) (hq : Hard k Q) : Hard k X := by
  let F : Hypergraph k := ⟨n,X.toList,nodup_toList _,fun e he => hx.uni _ (mem_toList.mp he)⟩
  have he : F.edges.toFinset = X := toList_toFinset X
  let C : Cut.Trim F := ⟨Q,by rw [he]; exact h⟩
  have he' : C.reduced.edges.toFinset = Q := by
    ext e
    rw [List.mem_toFinset]
    exact Cut.Trim.Garden.kept (C := C) _
  have hne : F.edges.toFinset.Nonempty := by rw [he]; exact card_pos.mp (by have := hx.many; omega)
  have hh : Cut.Complete C.reduced := (hard_iff _).mpr (by rw [he']; exact hq)
  have := (hard_iff _).mp (Cut.transfer C hne hh)
  rwa [he] at this

theorem induction (hk : 2 ≤ k) (hx : Pattern k X)
    (base : ∀ A : Family n, Pattern k A → Resolved k A ∅ → Hard k A) : Hard k X := by
  induction X using strongInductionOn with
  | _ X ih =>
    rcases schedule hx with h|⟨B,hb,hb',hd⟩|⟨B,V,d,hb,hc⟩
    · exact base X hx h
    · exact promote hx hd (ih B hb hb')
    exact grow hk hc hb (ih B hc.small hb)

end
end Breakup

namespace Breakup
open Blocks OMA.S_arxiv_2502_06045 Finset
open scoped Classical
noncomputable section
variable {k n : ℕ} {s : Rate} {F : Hypergraph k} {B R X : Family n}

lemma Marks.port (h : Marks k s B R) {e : Edge n} (he : e ∈ B) (hc : e.card = k) :
    Port R e := by
  refine ⟨fun A ha hs => ⟨h.live _ ha,?_⟩,fun _ ha _ _ hb _ => h.nested _ ha _ hb⟩
  have h₁ := h.below _ ha _ he hs
  rw [hc]
  exact Nat.lt_of_mul_lt_mul_right (show A.card * s.d < k*s.d by omega)

lemma Marks.beginning (h : Marks k s B R) : ∀ A ∈ R, A.Nonempty ∧ A ⊆ support B :=
  fun A ha => ⟨card_pos.mp (by have := h.live _ ha; omega),h.inX _ ha⟩

lemma Pattern.live (h : Pattern k X) : X.Nonempty := card_pos.mp (by have := h.many; omega)

lemma dummy (hk : 3 ≤ k) (hu : uniformFamily k B) {e f : Edge n} (he : e ∈ B) (hf : f ∈ B)
    (hne : e ≠ f) : ∃ i ⊆ e, Socket k B e i ∧ (0 < i.card ∧ i.card < k) ∧ e ∩ f ⊆ i := by
  have hh (i : Edge n) : Socket k B e i := by
    intro q hq hs a ha hne hq'
    exact (hne ((eq_of_subset_of_card_le hq' (by rw [hu _ ha,hq])).symm.trans
      (eq_of_subset_of_card_le hs (by rw [hu _ he,hq])))).elim
  by_cases h : (e ∩ f).Nonempty
  · refine ⟨_,inter_subset_left,hh _,⟨card_pos.mpr h,?_⟩,Subset.refl _⟩
    rw [← hu _ he]
    exact card_lt_card ⟨inter_subset_left,fun h => hne (eq_of_subset_of_card_le
      (Subset.trans h inter_subset_right) (by rw [hu _ he,hu _ hf]))⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by rw [hu _ he]; omega)
  exact ⟨{x},singleton_subset_iff.mpr hx,hh _,by rw [card_singleton]; omega,
    by rw [not_nonempty_iff_eq_empty.mp h]; exact empty_subset _⟩
end
end Breakup

open OMA.S_arxiv_2502_06045
namespace Blocks
open Finset
open scoped Classical
noncomputable section

variable {n k d r : ℕ} {X Y D Z : Family n}

structure Slope (k : ℕ) where
  den : ℕ
  num : ℕ
  proper : num < k * den

namespace Slope
variable (s : Slope k)

def load (Z : Family n) : ℕ := k * s.den + Z.card * s.num
def room (Z : Family n) : ℕ := (support Z).card * s.den + s.num

def tight (s : Slope k) (Z : Family n) := s.load Z = s.room Z
end Slope
end
end Blocks

namespace Blocks.Slope
open Finset OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {n k : ℕ} {s : Slope k} {X Y Z D : Family n}

structure Flat (s : Slope k) (X : Family n) : Prop where
  uni : uniformFamily k X
  lo : ∀ Z ⊆ X, Z.Nonempty → s.load Z ≤ s.room Z

def marginal (s : Slope k) (A B : Family n) :=
  B.card * s.num ≤ (support B \ support A).card * s.den

lemma budget (hy : s.Flat Y) (h : Scoped X Y)
    {A B : Family n} (ha : A ⊆ X) (hb : B ⊆ Y) (ho : Disjoint B X) (hn : B.Nonempty) :
    s.marginal A B ∧ ((support B \ support A).card * s.den ≤ B.card * s.num →
      ∃ j ∈ X ∩ Y, s.tight (insert j B)) := by
  obtain ⟨j,hj,hj'⟩ := h
  have hs : support B ⊆ support B \ support A ∪ j := by
    intro x hx
    by_cases he : x ∈ support A
    · exact mem_union_right _ (hj (mem_inter.mpr ⟨support_mono ha he,support_mono hb hx⟩))
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,he⟩)
  unfold marginal
  rcases hj' with rfl|⟨jx,jy⟩
  · rw [union_empty] at hs
    have hem := Nat.mul_le_mul_right s.den (card_le_card hs)
    have hlo := hy.lo B hb hn
    unfold load room at hlo
    have := s.proper
    exact ⟨by omega,fun _ => by omega⟩
  have hnj : j ∉ B := fun he => disjoint_left.mp ho he jx
  have he : insert j B ⊆ Y := insert_subset jy hb
  have ht : support (insert j B) ⊆ support B \ support A ∪ j := by
    unfold support
    rw [biUnion_insert]
    exact union_subset subset_union_right hs
  have hc := (card_le_card ht).trans (card_union_le _ _)
  rw [hy.uni j jy] at hc
  have hmul := Nat.mul_le_mul_right s.den hc
  rw [add_mul] at hmul
  have hl := hy.lo _ he (insert_nonempty _ _)
  unfold load room at hl
  rw [card_insert_of_notMem hnj,add_mul,one_mul] at hl
  refine ⟨by omega,fun h' => ⟨j,mem_inter.mpr ⟨jx,jy⟩,?_⟩⟩
  unfold tight load room
  rw [card_insert_of_notMem hnj,add_mul,one_mul]
  omega

lemma level (hx : s.Flat X) (hy : s.Flat Y) (h : Scoped X Y)
    (hz : Z ⊆ X ∪ Y) (hn : (Z ∩ X).Nonempty) (hb : ¬ Z ⊆ X) :
    s.load Z ≤ s.room Z ∧ (s.tight Z →
      s.tight (Z ∩ X) ∧ ∃ j ∈ X ∩ Y, s.tight (insert j (Z \ X))) := by
  let A := Z ∩ X
  let B := Z \ X
  have hs : A ⊆ X := inter_subset_right
  have hf : B ⊆ Y := fun e he =>
    (mem_union.mp (hz (mem_sdiff.mp he).1)).resolve_left (mem_sdiff.mp he).2
  have hn' : B.Nonempty := sdiff_nonempty.mpr hb
  have he : A ∪ B = Z := by ext; simp [A,B]; tauto
  have hd : Disjoint A B := Disjoint.mono_left hs disjoint_sdiff_self_right
  have hc : Z.card = A.card + B.card := he ▸ card_union_of_disjoint hd
  have hv : support Z = support A ∪ support B := by rw [← he,support,union_biUnion]; rfl
  have hv' : (support Z).card = (support A).card + (support B \ support A).card := by
    rw [hv,← card_union_of_disjoint disjoint_sdiff_self_right]
    congr 1
    ext
    simp
  have h₀ := hx.lo A hs hn
  obtain ⟨h₁,h₂⟩ := budget hy h hs hf sdiff_disjoint hn'
  unfold marginal at h₁
  change _ ∧ (s.tight Z → s.tight A ∧ _)
  unfold load room at h₀
  constructor
  · unfold load room
    rw [hc,hv',add_mul,add_mul]
    omega
  intro ht
  unfold tight load room at ht
  rw [hc,hv',add_mul,add_mul] at ht
  exact ⟨by unfold tight load room; omega,h₂ (by omega)⟩

lemma flat_join (hx : s.Flat X) (hy : s.Flat Y) (h : Scoped X Y) : s.Flat (X ∪ Y) := by
  refine ⟨fun e he => (mem_union.mp he).elim (hx.uni e) (hy.uni e),?_⟩
  intro Z hz hn
  by_cases hb : Z ⊆ X
  · exact hx.lo _ hb hn
  by_cases ha : Z ⊆ Y
  · exact hy.lo _ ha hn
  obtain ⟨e,he,he'⟩ := not_subset.mp ha
  exact (level hx hy h hz ⟨_,mem_inter.mpr ⟨he,(mem_union.mp (hz he)).resolve_right he'⟩⟩ hb).1

lemma level_inter (hx : s.Flat X) (hy : s.Flat Y) (h : Scoped X Y)
    (hz : Z ⊆ X ∪ Y) (ht : s.tight Z) (hn : (Z ∩ X).Nonempty) : s.tight (Z ∩ X) := by
  by_cases he : Z ⊆ X
  · rwa [inter_eq_left.mpr he]
  exact ((level hx hy h hz hn he).2 ht).1

lemma joint (hx : s.Flat X) (hy : s.Flat Y) (h : Scoped X Y) {j : Edge n} (hj : j ∈ X ∩ Y) :
    support X ∩ support Y ⊆ j ∧ X ∩ Y ⊆ {j} := by
  obtain ⟨v,hv,hv'⟩ := h
  have hh : support X ∩ support Y ⊆ j := by
    have hle := Subset.trans (subset_inter (sub_support (mem_inter.mp hj).1)
      (sub_support (mem_inter.mp hj).2)) hv
    rcases hv' with rfl|⟨hv',_⟩
    · exact Subset.trans hv (empty_subset _)
    rw [eq_of_subset_of_card_le hle (by rw [hx.uni _ hv',hy.uni _ (mem_inter.mp hj).2])]
    exact hv
  refine ⟨hh,?_⟩
  intro f hf
  obtain ⟨hf₁,hf₂⟩ := mem_inter.mp hf
  exact mem_singleton.mpr (eq_of_subset_of_card_le (Subset.trans (subset_inter
    (sub_support hf₁) (sub_support hf₂)) hh) (by rw [hx.uni _ hf₁,hx.uni _ (mem_inter.mp hj).1]))

lemma lift_joint (hx : s.Flat X) (hy : s.Flat Y) (h : Scoped X Y)
    (hz : Z ⊆ X ∪ Y) (ht : s.tight Z) (hn : (Z ∩ X).Nonempty) (hb : ¬ Z ⊆ X) :
    ∃ j ∈ X ∩ Y, s.tight (insert j (Z ∩ Y)) := by
  obtain ⟨j,hj,ht'⟩ := ((level hx hy h hz hn hb).2 ht).2
  have he : insert j (Z ∩ Y) = insert j (Z \ X) := by
    ext e
    simp only [mem_insert,mem_sdiff,mem_inter]
    by_cases he : e = j
    · simp [he]
    have h₁ : e ∈ X → e ∈ Y → False := fun hx' hy' =>
      he (mem_singleton.mp ((joint hx hy h hj).2 (mem_inter.mpr ⟨hx',hy'⟩)))
    have h₂ : e ∈ Z → e ∈ X ∨ e ∈ Y := fun he' => mem_union.mp (hz he')
    tauto
  exact ⟨j,hj,he.symm ▸ ht'⟩

end
end Blocks.Slope

namespace Blocks.Slope
open Finset OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {n k d m : ℕ} {s : Slope k} {X Y Z U D : Family n} {a j : Edge n}

def chip (s : Slope k) (d : ℕ) (Z : Family n) :=
  ∃ U ⊆ Z, U.Nonempty ∧ U.card < d ∧ s.marginal (Z \ U) U

def dent (s : Slope k) (d : ℕ) (Z : Family n) (a : Edge n) :=
  ∃ U ⊆ Z, U.Nonempty ∧ U.card < d ∧ a ∉ U ∧ s.marginal (insert a (Z \ U)) U

def shallow (s : Slope k) (d : ℕ) (X D : Family n) (a : Edge n) :=
  ∀ Z ⊆ X, Disjoint Z D → s.tight Z → s.tight (insert a Z) → ¬ Z ⊆ {a} → s.dent d Z a

def cracked (s : Slope k) (d m : ℕ) (X D : Family n) :=
  s.Flat X ∧ ∀ Z ⊆ X, Disjoint Z D → s.tight Z → Z.card = m → s.chip d Z

lemma carry (hj : support X ∩ support Y ⊆ j) (hz : Z ⊆ X ∪ Y) (hu : U ⊆ Z ∩ Y)
    (hm : s.marginal (insert j ((Z ∩ Y) \ U)) U) (ha : a ∈ X) :
    s.marginal (insert a (Z \ U)) U := by
  unfold marginal at *
  refine hm.trans (Nat.mul_le_mul_right _ (card_le_card ?_))
  intro x hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  have hy := support_mono (Subset.trans hu inter_subset_right) hx
  have hnx : x ∉ support X := fun hh =>
    hn (sub_support (mem_insert_self _ _) (hj (mem_inter.mpr ⟨hh,hy⟩)))
  refine mem_sdiff.mpr ⟨hx,?_⟩
  intro he
  obtain ⟨e,he,he'⟩ := mem_biUnion.mp he
  rcases mem_insert.mp he with rfl|he
  · exact hnx (sub_support ha he')
  obtain ⟨he,hn'⟩ := mem_sdiff.mp he
  rcases mem_union.mp (hz he) with he₁|he₂
  · exact hnx (sub_support he₁ he')
  exact hn (sub_support (mem_insert_of_mem (mem_sdiff.mpr
    ⟨mem_inter.mpr ⟨he,he₂⟩,hn'⟩)) he')

lemma advance (hx : s.Flat X) (hy : s.Flat Y) (h : Scoped X Y)
    (hc : ∀ j ∈ X ∩ Y, s.shallow d X D j ∧ s.shallow d Y D j)
    (ha : a ∈ X) (hs : s.shallow d X D a) : s.shallow d (X ∪ Y) D a := by
  intro Z hz hd ht ht' hn
  by_cases he : Z ⊆ X
  · exact hs _ he hd ht ht' hn
  obtain ⟨e,he',he''⟩ := not_subset.mp he
  have hey := (mem_union.mp (hz he')).resolve_left he''
  have hzy := level_inter hy hx h.symm (show Z ⊆ Y ∪ X by rwa [union_comm]) ht
    ⟨e,mem_inter.mpr ⟨he',hey⟩⟩
  obtain ⟨j,hj,hij⟩ := lift_joint hx hy h (insert_subset (mem_union_left _ ha) hz) ht'
    ⟨a,mem_inter.mpr ⟨mem_insert_self _ _,ha⟩⟩ (fun hn' => he (Subset.trans (subset_insert _ _) hn'))
  have hj' := joint hx hy h hj
  have heq : insert j (insert a Z ∩ Y) = insert j (Z ∩ Y) := by
    ext f
    simp only [mem_insert,mem_inter]
    have he₁ : f = a → f ∈ Y → f = j := by
      rintro rfl hm
      exact mem_singleton.mp (hj'.2 (mem_inter.mpr ⟨ha,hm⟩))
    tauto
  rw [heq] at hij
  obtain ⟨U,hu,hn',hsm,hj₀,hm⟩ := (hc _ hj).2 _ inter_subset_right
    (Disjoint.mono_left inter_subset_left hd) hzy hij (fun hsub =>
      he'' (mem_singleton.mp (hsub (mem_inter.mpr ⟨he',hey⟩)) ▸ (mem_inter.mp hj).1))
  refine ⟨U,Subset.trans hu inter_subset_left,hn',hsm,?_,carry hj'.1 hz hu hm ha⟩
  intro hau
  exact hj₀ (mem_singleton.mp (hj'.2 (mem_inter.mpr ⟨ha,(mem_inter.mp (hu hau)).2⟩)) ▸ hau)

lemma cracked_join (hx : s.cracked d m X D) (hy : s.cracked d m Y D) (h : Scoped X Y)
    (hc : ∀ j ∈ X ∩ Y, s.shallow d X D j ∧ s.shallow d Y D j) :
    s.cracked d m (X ∪ Y) D := by
  refine ⟨flat_join hx.1 hy.1 h,?_⟩
  intro Z hz hd ht hm
  by_cases he : Z ⊆ X
  · exact hx.2 _ he hd ht hm
  by_cases he' : Z ⊆ Y
  · exact hy.2 _ he' hd ht hm
  obtain ⟨a,ha,ha'⟩ := not_subset.mp he'
  have hax := (mem_union.mp (hz ha)).resolve_right ha'
  obtain ⟨e,he'',hne⟩ := not_subset.mp he
  have hey := (mem_union.mp (hz he'')).resolve_left hne
  have hzy := level_inter hy.1 hx.1 h.symm (show Z ⊆ Y ∪ X by rwa [union_comm]) ht
    ⟨e,mem_inter.mpr ⟨he'',hey⟩⟩
  obtain ⟨j,hj,hij⟩ := lift_joint hx.1 hy.1 h hz ht ⟨a,mem_inter.mpr ⟨ha,hax⟩⟩ he
  have hj' := joint hx.1 hy.1 h hj
  obtain ⟨U,hu,hn',hsm,_,hm'⟩ := (hc _ hj).2 _ inter_subset_right
    (Disjoint.mono_left inter_subset_left hd) hzy hij (fun hsub =>
      hne (mem_singleton.mp (hsub (mem_inter.mpr ⟨he'',hey⟩)) ▸ (mem_inter.mp hj).1))
  have ham : a ∈ Z \ U := mem_sdiff.mpr ⟨ha,fun hu' => ha' (mem_inter.mp (hu hu')).2⟩
  have hc' := carry hj'.1 hz hu hm' hax
  rw [insert_eq_of_mem ham] at hc'
  exact ⟨U,Subset.trans hu inter_subset_left,hn',hsm,hc'⟩

end
end Blocks.Slope

namespace Blocks.Slope
open Finset OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {n k d m : ℕ} {s : Slope k} {X Y Z U D : Family n} {a b : Edge n} {F : Hypergraph k}

lemma flat_cross (hx : s.Flat X) (A : Family n) (ha : A ⊆ X) (B : Family n) (hb : B ⊆ X)
    (ht : s.tight A) (hu : s.tight B) (hi : (A ∩ B).Nonempty) :
    s.tight (A ∪ B) ∧ s.tight (A ∩ B) := by
  have h₁ := hx.lo (A ∪ B) (union_subset ha hb)
    (hi.mono (Subset.trans inter_subset_left subset_union_left))
  have h₂ := hx.lo (A ∩ B) (Subset.trans inter_subset_left ha) hi
  have hs : support (A ∩ B) ⊆ support A ∩ support B :=
    subset_inter (support_mono inter_subset_left) (support_mono inter_subset_right)
  have he : support (A ∪ B) = support A ∪ support B := union_biUnion
  have hv := Nat.mul_le_mul_right s.den
    ((Nat.add_le_add_left (card_le_card hs) (support A ∪ support B).card).trans
      (card_union_add_card_inter _ _).le)
  have hc := congrArg (· * s.num) (card_union_add_card_inter A B)
  simp only [add_mul] at hv hc
  unfold tight at *
  unfold load room at *
  simp only [he] at h₁ ⊢
  omega

structure Gap (s : Slope k) (X Y : Family n) : Prop where
  flat : s.Flat X
  top : s.tight X
  sub : Y ⊂ X
  some : Y.Nonempty
  low : s.tight Y
  biggest : ∀ W ⊂ X, s.tight W → W.card ≤ Y.card

lemma complement (hh : s.tight Z) (hu : U ⊆ Z) (hf : s.Flat Z) (hn : (Z \ U).Nonempty) :
    s.marginal (Z \ U) U ↔ s.tight (Z \ U) := by
  have hc : Z.card = (Z \ U).card + U.card := (card_sdiff_add_card_eq_card hu).symm
  have hv : (support Z).card =
      (support (Z \ U)).card + (support U \ support (Z \ U)).card := by
    rw [← card_union_of_disjoint disjoint_sdiff_self_right]
    have he : support Z = support (Z \ U) ∪ support U := by
      rw [support,support,support,← union_biUnion,sdiff_union_of_subset hu]
    rw [he]
    congr 1
    ext
    simp
  have hb := hf.lo _ sdiff_subset hn
  unfold tight at *
  unfold load room at *
  unfold marginal
  rw [hc,hv,add_mul,add_mul] at hh
  omega

namespace Gap
variable (g : s.Gap X Y)
include g in
lemma firm : ¬ s.chip (X \ Y).card X := by
  rintro ⟨U,hu,hn,hlt,hm⟩
  have hc := card_sdiff_add_card_eq_card hu
  have hc' := card_sdiff_add_card_eq_card g.sub.1
  have hp := card_pos.mpr hn
  have he := (complement g.top hu g.flat (card_pos.mp (by omega))).mp hm
  have hh := g.biggest (X \ U) (ssubset_of_subset_of_ne sdiff_subset
    (fun hh => by have := congrArg card hh; omega)) he
  omega

include g in
lemma no_cross (ha : a ∈ X \ Y) (hb : b ∈ X \ Y)
    (hz : Z ⊆ X) (ht : s.tight Z) (he : a ∈ Z) (hne : b ∉ Z) : Z ⊆ X \ Y := by
  intro e hm
  refine mem_sdiff.mpr ⟨hz hm,fun hey => ?_⟩
  have huc := (flat_cross g.flat Y g.sub.1 Z hz g.low ht ⟨e,mem_inter.mpr ⟨hey,hm⟩⟩).1
  have hle := g.biggest _ (show Y ∪ Z ⊂ X from
    ⟨union_subset g.sub.1 hz,fun h => (mem_union.mp (h (mem_sdiff.mp hb).1)).elim
      (mem_sdiff.mp hb).2 hne⟩) huc
  have hlt := card_lt_card (show Y ⊂ Y ∪ Z from
    ⟨subset_union_left,fun h => (mem_sdiff.mp ha).2 (h (mem_union_right _ he))⟩)
  omega

include g in
lemma flat_dent (ha : a ∈ X \ Y) (hb : b ∈ X \ Y)
    (hne : b ≠ a) (hd : a ∈ D ∨ b ∈ D) : s.shallow (X \ Y).card X D a := by
  intro W hw hdis ht ht' hn
  have hay := (mem_sdiff.mp ha).1
  have hs : insert a W ⊆ X \ Y := by
    by_cases he : b ∈ W
    · have hn' : a ∉ W := fun h => hd.elim (disjoint_left.mp hdis h) (disjoint_left.mp hdis he)
      exact insert_subset ha (g.no_cross hb ha hw ht he hn')
    exact g.no_cross ha hb (insert_subset hay hw) ht' (mem_insert_self _ _)
      (by simp [hne,he])
  let U := W \ {a}
  have hu : U ⊆ insert a W := Subset.trans sdiff_subset (subset_insert _ _)
  have hn' : a ∉ U := by simp [U]
  have hlt : U ⊂ insert a W := ⟨hu, fun h => hn' (h (mem_insert_self _ _))⟩
  refine ⟨U,sdiff_subset,sdiff_nonempty.mpr hn,(card_lt_card hlt).trans_le (card_le_card hs),hn',?_⟩
  have hm : (insert a W \ U) = {a} := by ext; simp [U]; tauto
  have he : insert a (W \ U) = {a} := by ext; simp [U]
  rw [he,← hm]
  have hflat : s.Flat (insert a W) := by
    have hs' := Subset.trans hs sdiff_subset
    exact ⟨fun _ h => g.flat.uni _ (hs' h),fun _ h => g.flat.lo _ (Subset.trans h hs')⟩
  apply (complement ht' hu hflat (by rw [hm]; exact singleton_nonempty _)).mpr
  rw [hm]
  simp [tight,load,room,support,g.flat.uni a hay]

end Gap
end
end Blocks.Slope

namespace Blocks.Slope
open Breakup Finset OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {n k d m : ℕ} {s : Slope k} {X Y Z U D : Family n} {a b : Edge n} {F : Hypergraph k}
lemma sent_tight {p : Fin n ↪ Fin m} : s.tight (send p X) ↔ s.tight X := by
  simp only [tight,load,room,sent_size,sent_support,card_map]

lemma flat_send (h : s.Flat X) (p : Fin n ↪ Fin m) : s.Flat (send p X) := by
  constructor
  · intro e he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    rw [card_map,h.uni _ hf]
  · intro W hw hn
    obtain ⟨B,hb,rfl⟩ := pre hw
    rw [← card_pos,sent_size] at hn
    simpa only [load,room,sent_size,sent_support,card_map] using h.lo B hb (card_pos.mp hn)
lemma Gap.image (g : s.Gap X Y) (p : Fin n ↪ Fin m) : s.Gap (send p X) (send p Y) := by
  refine ⟨flat_send g.flat p,sent_tight.mpr g.top,⟨sent_sub.mpr g.sub.1,
    sent_sub.not.mpr g.sub.2⟩,g.some.image _,sent_tight.mpr g.low,?_⟩
  intro W hw ht
  obtain ⟨Z,hz,rfl⟩ := pre hw.1
  rw [sent_size,sent_size]
  exact g.biggest Z ⟨hz,sent_sub.not.mp hw.2⟩ (sent_tight.mp ht)

lemma send_diff (p : Fin n ↪ Fin m) :
    (send p X \ send p Y).card = (X \ Y).card := by
  rw [send,send,← image_sdiff _ _ (map_injective p),card_image_of_injective _ (map_injective _)]

lemma send_member (p : Fin n ↪ Fin m) (h : a ∈ X \ Y) : a.map p ∈ send p X \ send p Y := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
  refine mem_sdiff.mpr ⟨mem_image_of_mem _ h₁,?_⟩
  intro hm
  obtain ⟨f,hf,he⟩ := mem_image.mp hm
  exact h₂ (map_injective p he ▸ hf)

end
end Blocks.Slope

namespace Blocks.Slope
open Breakup Finset OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {n k : ℕ} {s : Slope k} {r : Rate} {F : Hypergraph k}
variable {B R Y : Family F.order}

def shallowCare (F : Hypergraph k) {B Y : Family F.order} (g : s.Gap B Y) : Care F B k where
  ok := s.cracked (B \ Y).card B.card
  free := by
    intro n X D hx
    rintro ⟨p,hp⟩
    have hs : send p B ⊆ X \ D := by
      intro e he
      obtain ⟨f,hf,rfl⟩ := mem_image.mp he
      exact hp _ hf
    have hch := hx.2 _ (Subset.trans hs sdiff_subset) (Disjoint.mono_left hs sdiff_disjoint)
      (g.image p).top (sent_size p _)
    apply (g.image p).firm
    rw [send_diff]
    exact hch
  mono := fun hx hd => ⟨hx.1,fun _ hw hh => hx.2 _ hw (Disjoint.mono_right hd hh)⟩
  calm := s.shallow (B \ Y).card
  grow := fun h hd _ hw hh => h _ hw (Disjoint.mono_right hd hh)
  join := by
    intro n X Y D hs _ hx hy hc
    refine ⟨cracked_join hx hy hs hc,fun _ => advance hx.1 hy.1 hs hc,?_⟩
    intro e he hm
    rw [union_comm]
    apply advance hy.1 hx.1 hs.symm _ he hm
    exact fun j hj => (hc j (by rwa [inter_comm])).symm

lemma translate {B Y : Family n} (hb : Pattern k B) (hr : r.balanced k B) (hm : r.Critical B Y) :
    (Slope.mk r.d r.p (Rate.bal_cap hb hr)).Gap B Y := by
  let s : Slope k := ⟨_,_,Rate.bal_cap hb hr⟩
  have he (W : Family n) : s.tight W ↔ r.minAt B W := by
    change k*r.d + W.card*r.p = (support W).card*r.d + r.p ↔ _
    unfold Rate.minAt
    have h := hr
    unfold Rate.balanced at h
    unfold Rate.weight Rate.toll at h ⊢
    omega
  refine ⟨⟨hb.uni,?_⟩,Eq.symm hr,hm.sub,hm.live,(he Y).mpr hm.ties,
    fun W hw ht => hm.best W hw ((he _).mp ht)⟩
  intro W hw hn
  have h := hm.bound W hw hn
  unfold Rate.balanced at hr
  unfold Rate.weight Rate.toll at hr h
  change k*r.d + W.card*r.p ≤ (support W).card*r.d + r.p
  omega

lemma gap_built (hk : 3 ≤ k) (hd : Drops F.edges.toFinset B R)
    (hm : Marks k r B R) (g : s.Gap B Y) (hc : 2 ≤ (B \ Y).card) :
    Built (shallowCare F g) R := by
  obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp hc
  have ha' := (mem_sdiff.mp ha).1
  have hb' := (mem_sdiff.mp hb).1
  let L : Pins F := ⟨a,b,List.mem_toFinset.mp (hd.sub ha'),List.mem_toFinset.mp (hd.sub hb'),hne⟩
  let T := Model.initial L hd.sub hm.beginning ha' hb'
  obtain ⟨i,hi,h₁,h₂,h₃⟩ := dummy hk g.flat.uni ha' hb' hne
  obtain ⟨j,hj,h₄,h₅,h₆⟩ := dummy hk g.flat.uni hb' ha' hne.symm
  let A : Ends k T := ⟨i,j,hi,hj,h₁,h₄,h₂,h₅,h₃,by rw [inter_comm]; exact h₆⟩
  apply standard (c := 0) hk A _ (hm.port ha' (g.flat.uni _ ha'))
    (hm.port hb' (g.flat.uni _ hb')) hm.nested
  apply Model.begin_run
  intro n p D h
  have h₁ := (g.image p).flat_dent (send_member p ha) (send_member p hb)
    ((map_injective p).ne hne.symm) h
  have h₂ := (g.image p).flat_dent (send_member p hb) (send_member p ha)
    ((map_injective p).ne hne) h.symm
  rw [send_diff] at h₁ h₂
  refine ⟨⟨(g.image p).flat,?_⟩,h₁,h₂⟩
  intro W hw hdis ht he
  have hsub : W ⊆ send p B := hw
  have heq := eq_of_subset_of_card_le hsub (by rw [sent_size,he])
  rw [heq] at hdis
  rcases h with h|h
  · exact False.elim (disjoint_left.mp hdis (mem_image_of_mem _ ha') h)
  exact False.elim (disjoint_left.mp hdis (mem_image_of_mem _ hb') h)

end
end Blocks.Slope

namespace Breakup
open Finset Blocks OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section

def Stars :=
  ∀ {k : ℕ} (F : Hypergraph k) (B R : Family F.order) (r : Rate) (j : ℕ) (o : Edge F.order),
    3 ≤ k → Pattern k B → Crown B k j o → r.p + j * r.d = k * r.d →
      Marks k r B R → Drops F.edges.toFinset B R → Cut.Complete F

theorem conclude (stars : Stars) : ∀ k : ℕ, 3 ≤ k → ∀ F : Hypergraph k,
    ¬IsMatching F → DeletionNPHard F := by
  intro k hk F hn
  apply Cut.hard
  apply (hard_iff F).mpr
  apply induction (by omega) (pattern hn)
  rintro X hx ⟨B,R,s,hb,⟨hr,h⟩,hm,hd,_⟩
  let P : Hypergraph k := ⟨F.order,X.toList,nodup_toList _,fun e he => hx.uni _ (mem_toList.mp he)⟩
  have he : P.edges.toFinset = X := toList_toFinset X
  have h' : Drops P.edges.toFinset B R := by rw [he]; exact hd
  rw [← he,← hard_iff P]
  rcases h with ⟨Y,hy,hc⟩|⟨j,o,ho,he'⟩
  · exact Write.complete hk (by omega) h' hb.live
      (Slope.gap_built hk h' hm (Slope.translate hb hr hy) hc)
  exact stars P B R s j o hk hb ho he' hm h'

end
end Breakup

namespace Breakup
open Finset Blocks OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {n m k j h : ℕ} {F : Hypergraph k} {X Y D : Family m} {B : Family n}
variable {a q : Edge m} {o : Edge n}

def Cluster (Z : Family m) (q : Edge m) := ∀ e ∈ Z, q ⊆ e

def Cool (j h : ℕ) (X D : Family m) (a : Edge m) :=
  a ∉ D → ∀ q : Edge m, q.card = j → q ⊆ a →
    ∀ Z ⊆ X \ D, Cluster Z q → Z.card < h

def Heavy (j h : ℕ) (B : Family n) (o : Edge n) :=
  ∃ w ⊆ o, w.card = j ∧ ∃ Z ⊆ B, Cluster Z w ∧ h ≤ Z.card

lemma Heavy.block (hh : Heavy j h B o) {p : Place n m}
    (hp : ∀ e ∈ B, e.map p ∈ X \ D) (ho : o ∈ B) (hc : Cool j h X D (o.map p)) : False := by
  obtain ⟨w,hw,hw',Z,hz,ht,hle⟩ := hh
  have hs : send p Z ⊆ X \ D := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact hp _ (hz ha)
  have hg : Cluster (send p Z) (w.map p) := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact map_sub (ht _ ha)
  have := hc (mem_sdiff.mp (hp _ ho)).2 _ (by rwa [card_map]) (map_sub hw) _ hs hg
  rw [sent_size] at this
  omega

lemma Cool.grow (h₁ : Cool j h X D a) {E : Family m} (hs : D ⊆ E) :
    Cool j h X E a :=
  fun he q hq ha Z hz hg => h₁ (fun hh => he (hs hh)) _ hq ha _
    (Subset.trans hz (sdiff_subset_sdiff (Subset.refl _) hs)) hg

lemma Cool.join (hs : Separate j X Y) (ha : a ∈ X) (hx : Cool j h X D a)
    (hy : a ∈ Y → Cool j h Y D a) : Cool j h (X ∪ Y) D a := by
  intro hn q hq hqa Z hz hg
  by_cases he : Z ⊆ X \ D
  · exact hx hn q hq hqa Z he hg
  obtain ⟨e,he,he'⟩ := not_subset.mp he
  obtain ⟨hu,hd⟩ := mem_sdiff.mp (hz he)
  have heX : e ∉ X := fun hx => he' (mem_sdiff.mpr ⟨hx,hd⟩)
  have heY := (mem_union.mp hu).resolve_left heX
  have aux (f) (hf : f ∈ X ∪ Y) (hh : q ⊆ f) : f ∈ Y := by
    by_contra hnot
    exact hs _ hq f ((mem_union.mp hf).resolve_right hnot) hnot hh e heY heX (hg e he)
  apply hy (aux a (mem_union_left _ ha) hqa) hn q hq hqa Z _ hg
  intro f hf
  obtain ⟨hu,hf'⟩ := mem_sdiff.mp (hz hf)
  exact mem_sdiff.mpr ⟨aux f hu (hg f hf),hf'⟩

lemma Crown.stay (hb : Crown B k j o) (hs : Separate j X Y)
    {p : Place n m} (hp : ∀ e ∈ B, e.map p ∈ (X ∪ Y) \ D)
    (hx : o.map p ∈ X) (hf : ¬Copy B (X \ D)) : o.map p ∈ Y := by
  by_contra hn
  apply hf
  refine ⟨p,?_⟩
  intro e he
  obtain ⟨hm,hd⟩ := mem_sdiff.mp (hp e he)
  refine mem_sdiff.mpr ⟨?_,hd⟩
  by_contra hn'
  have hne : e ≠ o := by rintro rfl; contradiction
  exact hs ((e ∩ o).map p) (by rw [card_map,hb.sites e he hne]) _ hx hn (map_sub inter_subset_right)
    _ ((mem_union.mp hm).resolve_left hn') hn' (map_sub inter_subset_left)

def Crown.guard {B : Family F.order} {o : Edge F.order} (hb : Crown B k j o)
    (hh : Heavy j h B o) : Care F B j where
  ok X D := ¬Copy B (X \ D)
  free h := h
  mono := by
    intro n X D E hx he hc
    obtain ⟨p,hp⟩ := hc
    exact hx ⟨p,fun e hm => sdiff_subset_sdiff (Subset.refl _) he (hp e hm)⟩
  calm := Cool j h
  grow := fun h hs => Cool.grow h hs
  join := by
    intro n X Y D _ hs hx hy hc
    have left (a) (ha : a ∈ X) (hcalm : Cool j h X D a) :=
      Cool.join hs ha hcalm (fun hy => (hc a (mem_inter.mpr ⟨ha,hy⟩)).2)
    refine ⟨?_,left,?_⟩
    · rintro ⟨p,hp⟩
      have hxy : o.map p ∈ X ∩ Y := by
        rcases mem_union.mp (mem_sdiff.mp (hp o hb.mem)).1 with h|h
        · exact mem_inter.mpr ⟨h,hb.stay hs hp h hx⟩
        exact mem_inter.mpr ⟨hb.stay (exchange hs) (p := p) (D := D)
          (by rw [union_comm]; exact hp) h hy,h⟩
      exact hh.block hp hb.mem (left _ (mem_inter.mp hxy).1 (hc _ hxy).1)
    intro a ha he
    rw [union_comm]
    exact Cool.join (exchange hs) ha he (fun hx => (hc _ (mem_inter.mpr ⟨hx,ha⟩)).1)

end
end Breakup

namespace Breakup
open Finset Blocks OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {n m k j h : ℕ} {F : Hypergraph k} {X D : Family m} {B R : Family n}
variable {a b o w : Edge n} {s : Rate}

lemma Crown.socket (hc : Crown B k j o) (ha : a ∈ B) (hne : a ≠ o) :
    Socket j B a (a ∩ o) := by
  intro q hq hs e he hn he'
  exact eq_of_subset_of_card_le (subset_inter hs (Subset.trans (subset_inter hs he')
    (hc.priv a ha hne e he hn.symm))) (by rw [hc.sites _ ha hne,hq])

lemma hit_old (p : Place n m) (ha : a ∈ B) (hd : a.map p ∈ D) :
    ¬Copy B (send p B \ D) := by
  rintro ⟨q,hq⟩
  have hh : send q B ⊆ send p B \ D := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    exact hq _ hf
  have he := eq_of_subset_of_card_le (Subset.trans hh sdiff_subset) (by rw [sent_size,sent_size])
  exact (mem_sdiff.mp (hh (show a.map p ∈ send q B by rw [he]; exact mem_image_of_mem _ ha))).2 hd

def zone (B : Family n) (w : Edge n) := B.filter fun a => w ⊆ a

lemma clear_port (p : Place n m) (h₁ : Socket j B a w) (hs : w ⊆ b)
    (hb : b ∈ B) (hc : 2 ≤ (zone B w).card) (hd : b.map p ∈ D) :
    Cool j (zone B w).card (send p B) D (a.map p) := by
  intro _ q hq hqa Z hz hg
  by_cases h : ∀ e ∈ Z, e = a.map p
  · have h' := card_le_one.mpr (show ∀ e ∈ Z, ∀ f ∈ Z, e = f from
      fun e he f hf => (h e he).trans (h f hf).symm)
    omega
  push Not at h
  obtain ⟨e,he,hne⟩ := h
  have heq := socket_map h₁ p q hq hqa e (mem_sdiff.mp (hz he)).1 hne (hg _ he)
  subst q
  have ht : Z ⊂ send p (zone B w) := by
    constructor
    · intro e he
      obtain ⟨f,hf,rfl⟩ := mem_image.mp (mem_sdiff.mp (hz he)).1
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hf,map_subset_map.mp (hg _ he)⟩)
    exact fun ht => (mem_sdiff.mp (hz (ht (mem_image_of_mem _ (mem_filter.mpr ⟨hb,hs⟩))))).2 hd
  simpa only [sent_size] using card_lt_card ht

lemma peak {B R : Family F.order} {a b o w : Edge F.order} (hk : 3 ≤ k)
    (hb : Pattern k B) (h : Crown B k j o) (hm : Marks k s B R)
    (hd : Drops F.edges.toFinset B R)
    (h₁ : a ∈ B) (h₂ : b ∈ B) (hn : a ≠ b)
    (hs : Socket j B a w) (ht : Socket j B b w) (hw : w ⊆ o)
    (he : a ∩ b = w) (hc : w.card = j) :
    ∃ H : Care F B j, Built H R := by
  have hwa : w ⊆ a := he ▸ inter_subset_left
  have hwb : w ⊆ b := he ▸ inter_subset_right
  have hsize : 2 ≤ (zone B w).card := one_lt_card.mpr
    ⟨a,mem_filter.mpr ⟨h₁,hwa⟩,b,mem_filter.mpr ⟨h₂,hwb⟩,hn⟩
  have heavy : Heavy j (zone B w).card B o :=
    ⟨w,hw,hc,_,filter_subset _ _,fun e he => (mem_filter.mp he).2,le_rfl⟩
  let L : Pins F := ⟨a,b,List.mem_toFinset.mp (hd.sub h₁),List.mem_toFinset.mp (hd.sub h₂),hn⟩
  let T := Model.initial L hd.sub hm.beginning h₁ h₂
  have hi : 0 < w.card ∧ w.card < k := by rw [hc]; exact ⟨h.pos,h.lt⟩
  let A : Ends j T := ⟨w,w,hwa,hwb,hs,ht,hi,hi,he.subset,he.subset⟩
  refine ⟨h.guard heavy,?_⟩
  apply standard (c := 0) hk A _ (hm.port h₁ (hb.uni _ h₁)) (hm.port h₂ (hb.uni _ h₂)) hm.nested
  apply Model.begin_run
  intro m p D h'
  rcases h' with h'|h'
  · exact ⟨hit_old p h₁ h',fun hn => (hn h').elim,clear_port p ht hwa h₁ hsize h'⟩
  exact ⟨hit_old p h₂ h',clear_port p hs hwb h₂ hsize h',fun hn => (hn h').elim⟩

def Petal (B : Family n) (o a : Edge n) := a ∈ B ∧ a ≠ o

def Simple (B : Family n) (o : Edge n) :=
  ∀ a, Petal B o a → ∀ b, Petal B o b → a ≠ b → a ∩ o ≠ b ∩ o

lemma split_peak {B R : Family F.order} {o : Edge F.order} (hk : 3 ≤ k)
    (hb : Pattern k B) (h : Crown B k j o) (hm : Marks k s B R)
    (hd : Drops F.edges.toFinset B R) :
    (∃ H : Care F B j, Built H R) ∨
    Simple B o ∧ ∃ a b, Petal B o a ∧ Petal B o b ∧ a ≠ b := by
  by_cases hh : Simple B o
  · obtain ⟨a,ha,ha'⟩ := exists_mem_ne hb.many o
    by_cases hn : ∃ b, Petal B o b ∧ a ≠ b
    · obtain ⟨b,hb,hn⟩ := hn
      exact .inr ⟨hh,_,_,⟨ha,ha'⟩,hb,hn⟩
    have ho : Socket j B o (a ∩ o) := by
      intro q hq hs e he hne hs'
      have he' : a = e := by by_contra hl; exact hn ⟨e,⟨he,hne⟩,hl⟩
      subst e
      exact eq_of_subset_of_card_le (subset_inter hs' hs) (by rw [h.sites _ ha ha',hq])
    exact .inl (peak hk hb h hm hd ha h.mem ha' (h.socket ha ha') ho inter_subset_right rfl
      (h.sites _ ha ha'))
  unfold Simple at hh
  push Not at hh
  obtain ⟨a,ha,b,hb',hn,he⟩ := hh
  have heq : a ∩ b = a ∩ o := Subset.antisymm
    (subset_inter inter_subset_left (h.priv _ ha.1 ha.2 _ hb'.1 hn))
    (subset_inter inter_subset_left (by rw [he]; exact inter_subset_left))
  exact .inl (peak hk hb h hm hd ha.1 hb'.1 hn (h.socket ha.1 ha.2)
    (by rw [he]; exact h.socket hb'.1 hb'.2) inter_subset_right heq (h.sites _ ha.1 ha.2))

end
end Breakup

namespace Breakup
open Finset Blocks OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {n m k j c d : ℕ} {F P Q : Hypergraph k} {X Y D : Family m}
variable {a b w : Edge m} {l r u v : Bool}

def Near (j : ℕ) (a b : Edge m) := ∃ q : Edge m, q.card = j ∧ q ⊆ a ∧ q ⊆ b

lemma near_iff : Near j a b ↔ j ≤ (a ∩ b).card := by
  constructor
  · rintro ⟨q,hq,h₁,h₂⟩
    exact hq ▸ card_le_card (subset_inter h₁ h₂)
  intro h
  obtain ⟨q,hs,hq⟩ := exists_subset_card_eq h
  exact ⟨q,hq,Subset.trans hs inter_subset_left,Subset.trans hs inter_subset_right⟩

lemma Near.rev (h : Near j a b) : Near j b a := by
  obtain ⟨q,hq,h₁,h₂⟩ := h
  exact ⟨q,hq,h₂,h₁⟩

def Few (j : ℕ) (loose : Bool) (X D : Family m) (a : Edge m) :=
  a ∉ D → ∃ w, ∀ e ∈ X \ D, Near j a e → e = a ∨ loose = true ∧ e = w

lemma Few.grow (h : Few j l X D a) {E : Family m} (hs : D ⊆ E) : Few j l X E a := by
  intro hn
  obtain ⟨w,hw⟩ := h (fun h' => hn (hs h'))
  exact ⟨w,fun e he => hw e (sdiff_subset_sdiff (Subset.refl _) hs he)⟩

lemma Few.cool (h : Few j false X D a) : Cool j 2 X D a := by
  intro hn q hq hs Z hz hc
  obtain ⟨w,hw⟩ := h hn
  have he (e) (he : e ∈ Z) : e = a := (hw e (hz he) ⟨q,hq,hs,hc e he⟩).resolve_right (by simp)
  exact Nat.lt_succ_of_le (card_le_one.mpr fun e he' f hf => (he e he').trans (he f hf).symm)

lemma Few.more (h : Few j l X D a) (hs : Separate j X Y) (ha : a ∈ X) (hn : a ∉ Y) :
    Few j l (X ∪ Y) D a := by
  intro h'
  obtain ⟨w,hw⟩ := h h'
  refine ⟨w,?_⟩
  intro e he he'
  obtain ⟨hu,hd⟩ := mem_sdiff.mp he
  apply hw _ (mem_sdiff.mpr ⟨?_,hd⟩) he'
  by_contra hnot
  obtain ⟨q,hq,h₁,h₂⟩ := he'
  exact hs q hq a ha hn h₁ e ((mem_union.mp hu).resolve_left hnot) hnot h₂

variable {B R : Family F.order} {o : Edge F.order}

def rule (F : Hypergraph k) (B : Family F.order) (j : ℕ) (l r : Bool) : Policy F where
  ok X D a b := ¬Copy B (X \ D) ∧ Few j l X D a ∧ Few j r X D b
  mono := by
    intro m X D E a b h he
    refine ⟨?_,h.2.1.grow he,h.2.2.grow he⟩
    rintro ⟨p,hp⟩
    exact h.1 ⟨p,fun _ hm => sdiff_subset_sdiff (Subset.refl _) he (hp _ hm)⟩

lemma together (h : Crown B k j o) (hs : Separate j X Y) (hc : X ∩ Y ⊆ {w})
    (hx : (rule F B j l u).ok X D a w) (hy : (rule F B j v r).ok Y D w b)
    (ha : a ∈ X) (hb : b ∈ Y) (ha' : a ≠ w) (hb' : w ≠ b)
    (hbig : 3 ≤ B.card) (ht : u = true → v = true → 4 ≤ B.card) :
    (rule F B j l r).ok (X ∪ Y) D a b := by
  refine ⟨?_,Few.more hx.2.1 hs ha (fun hn => ha' (mem_singleton.mp (hc (mem_inter.mpr ⟨ha,hn⟩)))),?_⟩
  · rintro ⟨p,hp⟩
    have he : o.map p = w := by
      apply mem_singleton.mp
      apply hc
      rcases mem_union.mp (mem_sdiff.mp (hp o h.mem)).1 with h₁|h₁
      · exact mem_inter.mpr ⟨h₁,h.stay hs hp h₁ hx.1⟩
      exact mem_inter.mpr ⟨h.stay (exchange hs) (p := p) (D := D)
        (by rw [union_comm]; exact hp) h₁ hy.1,h₁⟩
    have hw : w ∉ D := he ▸ (mem_sdiff.mp (hp _ h.mem)).2
    obtain ⟨x,hx⟩ := hx.2.2 hw
    obtain ⟨y,hy⟩ := hy.2.1 hw
    have sub : send p B ⊆ insert w ((if u then {x} else ∅) ∪ (if v then {y} else ∅)) := by
      intro e hg
      obtain ⟨e,he',rfl⟩ := mem_image.mp hg
      apply mem_insert.mpr
      by_cases heo : e = o
      · exact .inl (heo.symm ▸ he)
      have hn : Near j w (e.map p) := by
        rw [← he]
        exact ⟨(e ∩ o).map p,by rw [card_map,h.sites e he' heo],map_sub inter_subset_right,
          map_sub inter_subset_left⟩
      obtain ⟨hm,hd⟩ := mem_sdiff.mp (hp _ he')
      rcases mem_union.mp hm with hm|hm
      · rcases hx _ (mem_sdiff.mpr ⟨hm,hd⟩) hn with h'|⟨hu,h'⟩
        · exact .inl h'
        exact .inr (mem_union_left _ (by simp [hu,h']))
      rcases hy _ (mem_sdiff.mpr ⟨hm,hd⟩) hn with h'|⟨hv,h'⟩
      · exact .inl h'
      exact .inr (mem_union_right _ (by simp [hv,h']))
    have hd := (card_le_card sub).trans (card_insert_le _ _)
    rw [sent_size] at hd
    cases u <;> cases v <;> simp at hd ht
    all_goals first | omega | have := card_insert_le x ({y} : Family m); simp at this; omega
  rw [union_comm]
  exact Few.more hy.2.2 (exchange hs) hb (fun hn => hb' (mem_singleton.mp (hc (mem_inter.mpr ⟨hn,hb⟩))).symm)

variable {L : Pins P} {K : Pins Q} {g : ↥K.a ≃ ↥L.b}
variable {T : Model F B R L} {U : Model F B R K}

lemma Ends.joinFew (h : Crown B k j o) (A : Ends j T) (H : Ends j U) (W : Seam L K g n)
    (hd : A.j.map W.left ≠ H.i.map W.right) (ht : T.Dist U W)
    (hl : T.Runs (rule F B j l u) false c) (hr : U.Runs (rule F B j v r) true d)
    (hbig : 3 ≤ B.card) (he : u = true → v = true → 4 ≤ B.card) :
    (T.combine U W ht).Runs (rule F B j l r) true (addFee false c d) := by
  apply T.run U W ht hl hr
  intro m p D X Y _ hx hy
  exact together h (A.sep H W hd p) (Ends.common (T := T) (U := U) W p) hx hy
    (mem_image_of_mem _ T.left) (mem_image_of_mem _ U.right) ((map_injective _).ne L.ne)
    (by rw [← map_map,← map_map,W.eq]; exact (map_injective _).ne ((map_injective _).ne K.ne)) hbig he

lemma Model.few_flip (hl : T.Runs (rule F B j l r) true c) : T.flip.Runs (rule F B j r l) true c := by
  intro m p
  have h := hl p
  constructor
  · intro D hd
    simpa only [reverse,fee,if_true,inside,or_comm,Finset.pair_comm] using h.lower D hd
  intro D hd
  obtain ⟨A,hA,hA'⟩ := h.upper D (fun h => (hd h).symm)
  exact ⟨A,by simpa only [reverse,fee,if_true,or_comm] using hA,hA'.1,hA'.2.2,hA'.2.1⟩

lemma Model.completeFew (hk : 3 ≤ k) (A : Ends j T) (h : Crown B k j o)
    (ht : Heavy j 2 B o) (hr : T.Runs (rule F B j false false) true c)
    (ha : Port T.marks L.a) (hb : Port T.marks L.b) (hh : (L.a ∩ L.b).card < j) :
    Built (h.guard ht) R := by
  have h' : T.Runs (h.guard ht).rule true c := by
    intro m p
    have hp := hr p
    refine ⟨hp.lower,?_⟩
    intro D hd
    obtain ⟨W,hw,hs⟩ := hp.upper D hd
    exact ⟨W,hw,hs.1,Few.cool hs.2.1,Few.cool hs.2.2⟩
  have := h.lt
  exact straighten hk A h' ha hb (roomy (by omega))

end
end Breakup

namespace Breakup
open Finset Blocks OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {n m k j c d : ℕ} {F P Q : Hypergraph k} {l r u v : Bool}
variable {B R : Family F.order} {o : Edge F.order}
variable {L : Pins P} {K : Pins Q} {g : ↥K.a ≃ ↥L.b}
variable {T : Model F B R L} {U : Model F B R K}

structure Tip (M : Family n) (a i : Edge n) : Prop extends Port M a where
  sub : ∀ e ∈ M, e ⊆ a → e ⊆ i
  common : ∃ x ∈ i, ∀ e ∈ M, e ⊆ a → x ∈ e

lemma Port.tip {M : Family n} {a i : Edge n} (h : Port M a) (hi : 0 < i.card)
    (hs : ∀ e ∈ M, e ⊆ a → e ⊆ i) : Tip M a i := by
  refine ⟨h,hs,?_⟩
  let W := M.filter (fun e => e ⊆ a)
  by_cases hn : W.Nonempty
  · obtain ⟨e,he,hmin⟩ := exists_min_image W card hn
    obtain ⟨he,he'⟩ := mem_filter.mp he
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card from lt_of_lt_of_le (by decide) (h.bound e he he').1)
    refine ⟨x,hs e he he' hx,?_⟩
    intro f hf hf'
    exact ((h.nested e he he' f hf hf').elim id (fun h' =>
      (eq_of_subset_of_card_le h' (hmin _ (mem_filter.mpr ⟨hf,hf'⟩))).symm.subset)) hx
  obtain ⟨x,hx⟩ := card_pos.mp hi
  exact ⟨x,hx,fun _ he he' => (hn ⟨_,mem_filter.mpr ⟨he,he'⟩⟩).elim⟩

lemma Tip.push {M : Family n} {a i : Edge n} {N : Family m} {p : Place n m} (h : Tip M a i)
    (hs : ∀ A ∈ N, A ⊆ a.map p → A ∈ send p M) : Tip N (a.map p) (i.map p) := by
  obtain ⟨x,hx,hx'⟩ := h.common
  refine ⟨h.toPort.push hs,?_,_,mem_map.mpr ⟨_,hx,rfl⟩,?_⟩
  · intro A hA ha
    obtain ⟨V,hV,rfl⟩ := mem_image.mp (hs _ hA ha)
    exact map_sub (h.sub V hV (map_subset_map.mp ha))
  intro A hA ha
  obtain ⟨V,hV,rfl⟩ := mem_image.mp (hs _ hA ha)
  exact mem_map.mpr ⟨_,hx' _ hV (map_subset_map.mp ha),rfl⟩

lemma align {α β : Type} (e : α ≃ β) {x y : α} {z w : β}
    (h : x ≠ y) (h' : z ≠ w) : ∃ g : α ≃ β, g x = z ∧ g y = w := by
  let p := e.trans (Equiv.swap (e x) z)
  have hp : p x = z := Equiv.swap_apply_left _ _
  have hh : z ≠ p y := hp ▸ p.injective.ne h
  exact ⟨p.trans (Equiv.swap (p y) w),by simp [hp,Equiv.swap_apply_of_ne_of_ne hh h'],
    Equiv.swap_apply_left _ _⟩

lemma tips (hk : 3 ≤ k) (A : Ends j T) (H : Ends j U)
    (ha : Tip T.marks L.b A.j) (hb : Port U.marks K.a) :
    ∃ g : ↥K.a ≃ ↥L.b, Trimmed A H (sew g) := by
  obtain ⟨x,hx,hx'⟩ := ha.common
  obtain ⟨z,hz,hz'⟩ := not_subset.mp (show ¬K.a ⊆ H.i by
    intro hs
    have := card_le_card hs
    rw [Q.uniform _ K.ha] at this
    exact H.first.2.not_ge this)
  obtain ⟨I,hi,hi',hmin,_⟩ := hb.min (f := ∅) (Or.inl (by simp [Q.uniform _ K.ha]; omega)) hk
    (Q.uniform _ K.ha)
  obtain ⟨y,hy,hzy⟩ := exists_mem_ne hi' z
  have hy' (e) (he : e ∈ U.marks) (hh : e ⊆ K.a) : y ∈ e := hmin _ he hh hy
  obtain ⟨w,hw,hw'⟩ := not_subset.mp (show ¬L.b ⊆ A.j by
    intro hs
    have := card_le_card hs
    rw [P.uniform _ L.hb] at this
    exact A.last.2.not_ge this)
  obtain ⟨g,hg,hg'⟩ := align (Seam.bridge L K)
    (show (⟨z,hz⟩ : ↥K.a) ≠ ⟨y,hi hy⟩ from fun h => hzy (congrArg Subtype.val h.symm))
    (show (⟨x,A.jb hx⟩ : ↥L.b) ≠ ⟨w,hw⟩ from fun h => hw' (by rwa [show w = x from congrArg Subtype.val h.symm]))
  let W := sew (L := L) (R := K) g
  have he : W.left x = W.right z := (W.meet x z).mpr ⟨hz,congrArg Subtype.val hg⟩
  have he' : W.left w = W.right y := (W.meet w y).mpr ⟨hi hy,congrArg Subtype.val hg'⟩
  have hits {a : Edge P.order} {b : Edge Q.order} (ha : x ∈ a) (hb : z ∉ b)
      (h : a.map W.left ⊆ b.map W.right) : False := by
    obtain ⟨t,ht,ht'⟩ := mem_map.mp (h (mem_map.mpr ⟨x,ha,rfl⟩))
    exact hb (W.right.injective (ht'.trans he) ▸ ht)
  refine ⟨g,fun hh => hits hx hz' hh.subset,?_,?_,?_⟩
  · rw [Model.Dist,disjoint_left]
    intro a ha1 hb1
    obtain ⟨e,h₁,rfl⟩ := mem_image.mp ha1
    obtain ⟨f,h₂,h₃⟩ := mem_image.mp hb1
    have h₄ := hy' f h₂ (right_sub W h₃.subset)
    have h₅ : W.right y ∈ e.map W.left := h₃ ▸ mem_map.mpr ⟨_,h₄,rfl⟩
    rw [← he'] at h₅
    exact hw' (ha.sub e h₁ (left_sub W h₃.symm.subset) ((mem_map' _).mp h₅))
  · exact fun e he hh => hits (hx' e he (left_sub W hh)) (fun h => hz' (H.head (mem_inter.mpr ⟨hz,h⟩))) hh
  intro e he hh
  obtain ⟨t,ht,ht'⟩ := mem_map.mp (hh (mem_map.mpr ⟨y,hy' e he (right_sub W hh),rfl⟩))
  exact hw' (A.tail (mem_inter.mpr ⟨W.left.injective (ht'.trans he'.symm) ▸ ht,hw⟩))

end
end Breakup

namespace Breakup
open Finset Blocks OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {n m k j c d : ℕ} {F P Q : Hypergraph k} {s : Rate}
variable {B R : Family n} {o a b : Edge n}

lemma Simple.short (h : Crown B k j o) (hs : Simple B o)
    (ha : Petal B o a) (hb : Petal B o b) (hn : a ≠ b) : (a ∩ b).card < j := by
  by_contra! he
  obtain ⟨q,hq,h₁,h₂⟩ := near_iff.mpr he
  exact hs _ ha _ hb hn (((h.socket ha.1 ha.2) _ hq h₁ b hb.1 hn.symm h₂).symm.trans
    ((h.socket hb.1 hb.2) _ hq h₂ a ha.1 hn h₁))

lemma Simple.neighbors (h : Crown B k j o) (hs : Simple B o) (ha : Petal B o a)
    (p : Place n m) {e : Edge m} (he : e ∈ send p B) (hn : Near j (a.map p) e) :
    e = a.map p ∨ e = o.map p := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp he
  by_cases h₁ : b = a
  · exact .inl (by rw [h₁])
  by_cases h₂ : b = o
  · exact .inr (by rw [h₂])
  have ht := near_iff.mp hn
  rw [← map_inter,card_map] at ht
  exact ((hs.short h ha ⟨hb,h₂⟩ (Ne.symm h₁)).not_ge ht).elim

lemma Crown.heavy (h : Crown B k j o) (ha : Petal B o a) : Heavy j 2 B o := by
  refine ⟨a ∩ o,inter_subset_right,h.sites _ ha.1 ha.2,{a,o},?_,?_,?_⟩
  · exact insert_subset ha.1 (singleton_subset_iff.mpr h.mem)
  · intro e he
    rcases mem_insert.mp he with rfl|he
    · exact inter_subset_left
    rw [mem_singleton.mp he]
    exact inter_subset_right
  simp [ha.2]

lemma Marks.short (hm : Marks k s B R) (hc : s.p + j * s.d = k * s.d)
    (he : a ∈ B) (hb : b ∈ R) (h : b ⊆ a) : b.card < j := by
  have := hm.below _ hb _ he h
  exact Nat.lt_of_mul_lt_mul_right (show b.card * s.d < j * s.d by omega)

structure Leaves (B R : Family n) (o a b : Edge n) : Prop where
  one : Petal B o a
  two : Petal B o b
  diff : a ≠ b
  clean : ∀ e ∈ R, e ⊆ o ∪ a ∪ b → e ⊆ o
  room : Room R (b ∩ o) a

lemma select_pair (h : Crown B k j o) (hm : Marks k s B R) (hg : 4 ≤ B.card) :
    ∃ a b, Leaves B R o a b := by
  obtain ⟨e,he,he'⟩ : ∃ e ∈ B, ∀ V ∈ R, ¬V ⊆ o → ∃ x ∈ V, x ∈ e ∧ x ∉ o := by
    let W := R.filter (fun V => ¬V ⊆ o)
    by_cases hn : W.Nonempty
    · obtain ⟨V,hv,hmin⟩ := exists_min_image W card hn
      obtain ⟨hv,hv'⟩ := mem_filter.mp hv
      obtain ⟨x,hx,hx'⟩ := not_subset.mp hv'
      obtain ⟨e,he,he'⟩ := mem_biUnion.mp (hm.inX _ hv hx)
      refine ⟨e,he,fun U hu hu' => ⟨x,?_,he',hx'⟩⟩
      exact ((hm.nested _ hv _ hu).elim id (fun h' =>
        (eq_of_subset_of_card_le h' (hmin _ (mem_filter.mpr ⟨hu,hu'⟩))).symm.subset)) hx
    exact ⟨o,h.mem,fun _ hv hv' => (hn ⟨_,mem_filter.mpr ⟨hv,hv'⟩⟩).elim⟩
  have ht : 1 < ((B.erase o).erase e).card := by
    by_cases hen : e ∈ B.erase o
    · rw [card_erase_of_mem hen,card_erase_of_mem h.mem]; omega
    rw [erase_eq_of_notMem hen,card_erase_of_mem h.mem]; omega
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp ht
  simp only [mem_erase] at ha hb
  have ha' : Petal B o a := ⟨ha.2.2,ha.2.1⟩
  have hb' : Petal B o b := ⟨hb.2.2,hb.2.1⟩
  have hc (V) (hv : V ∈ R) (hs : V ⊆ o ∪ a ∪ b) : V ⊆ o := by
    by_contra hnot
    obtain ⟨x,hx,h₁,h₂⟩ := he' _ hv hnot
    rcases mem_union.mp (hs hx) with hh|hh
    · exact h₂ (h.priv _ ha'.1 ha'.2 e he ha.1 (mem_inter.mpr ⟨(mem_union.mp hh).resolve_left h₂,h₁⟩))
    exact h₂ (h.priv _ hb'.1 hb'.2 e he hb.1 (mem_inter.mpr ⟨hh,h₁⟩))
  by_cases hr : Room R (b ∩ o) a
  · exact ⟨a,b,ha',hb',hn,hc,hr⟩
  refine ⟨b,a,hb',ha',hn.symm,by rw [union_right_comm]; exact hc,Or.inr ?_⟩
  unfold Room at hr
  push Not at hr
  obtain ⟨_,V,hv,hv',hv''⟩ := hr
  intro U hu hu'
  rcases hm.nested _ hv _ hu with hh|hh
  · exact (hm.live _ hv).trans (card_le_card (subset_inter hh (Subset.trans hv' inter_subset_left)))
  have := (hm.live _ hu).trans (card_le_card (subset_inter hh (Subset.trans hu' inter_subset_left)))
  omega

end
end Breakup

namespace Breakup
open Finset Blocks OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {k j : ℕ} {F : Hypergraph k} {s : Rate}
variable {B R : Family F.order} {o a b : Edge F.order}

def Link (F : Hypergraph k) (B R : Family F.order) (j : ℕ) (l r parity : Bool) :=
  ∃ (P : Hypergraph k) (L : Pins P) (T : Model F B R L) (A : Ends j T) (c : ℕ),
    T.Runs (rule F B j l r) parity c ∧ Tip T.marks L.a A.i ∧ Tip T.marks L.b A.j ∧
      (L.a ∩ L.b).card < j

def Loose (F : Hypergraph k) (B R : Family F.order) (j : ℕ) (l r : Bool) :=
  ∃ (P : Hypergraph k) (L : Pins P) (T : Model F B R L) (_ : Ends j T) (c : ℕ),
    T.Runs (rule F B j l r) true c ∧ Port T.marks L.a ∧ Port T.marks L.b ∧
      (L.a ∩ L.b).card < j

lemma middle (hb : Pattern k B) (h : Crown B k j o) (hs : Simple B o)
    (hm : Marks k s B R) (hd : Drops F.edges.toFinset B R) (ha : Petal B o a) (hc : Petal B o b)
    (hn : a ≠ b) :
    Loose F B R j true true := by
  let L : Pins F := ⟨a,b,List.mem_toFinset.mp (hd.sub ha.1),List.mem_toFinset.mp (hd.sub hc.1),hn⟩
  let T := Model.initial L hd.sub hm.beginning ha.1 hc.1
  have ht : a ∩ b ⊆ o := h.priv a ha.1 ha.2 b hc.1 hn
  have h₁ : 0 < (a ∩ o).card ∧ (a ∩ o).card < k := by
    rw [h.sites _ ha.1 ha.2]; exact ⟨h.pos,h.lt⟩
  have h₂ : 0 < (b ∩ o).card ∧ (b ∩ o).card < k := by
    rw [h.sites _ hc.1 hc.2]; exact ⟨h.pos,h.lt⟩
  let A : Ends j T := ⟨a ∩ o,b ∩ o,inter_subset_left,inter_subset_left,
    h.socket ha.1 ha.2,h.socket hc.1 hc.2,h₁,h₂,
    subset_inter inter_subset_left ht,subset_inter inter_subset_right ht⟩
  refine ⟨F,L,T,A,0,?_,?_,?_,hs.short h ha hc hn⟩
  · apply Model.begin_run
    intro m p D hp
    have few {x} (hx : Petal B o x) : Few j true (send p B) D (x.map p) :=
      fun _ => ⟨o.map p,fun _ he hn => (hs.neighbors h hx p (mem_sdiff.mp he).1 hn).imp_right
        (fun he => ⟨rfl,he⟩)⟩
    exact ⟨hp.elim (hit_old p ha.1) (hit_old p hc.1),few ha,few hc⟩
  · exact hm.port ha.1 (hb.uni _ ha.1)
  exact hm.port hc.1 (hb.uni _ hc.1)

lemma Link.join {l r u : Bool} (hk : 3 ≤ k) (h : Crown B k j o) (hg : 3 ≤ B.card)
    (hbig : u = true → 4 ≤ B.card)
    (h₁ : Link F B R j l u false) (h₂ : Loose F B R j true r) :
    Loose F B R j r l := by
  obtain ⟨P,L,T,A,c,hl,ha,hb,hx⟩ := h₁
  obtain ⟨Q,K,U,H,d,hr,he,hf,_⟩ := h₂
  obtain ⟨g,hd,ht,hs⟩ := tips hk A H hb he
  let W := sew (L := L) (R := K) g
  have hz : (T.combine U W ht).Runs (rule F B j l r) true (addFee false c d) :=
    A.joinFew h H W hd ht hl hr hg (fun h' _ => hbig h')
  have hp := T.keeps U W ht hs
  refine ⟨_,_,_,(A.next H W hd ht).flip,_,Model.few_flip hz,hf.push hp.2,ha.toPort.push hp.1,?_⟩
  rw [inter_comm]
  exact W.size.trans_lt hx

lemma Link.finish (hk : 3 ≤ k) (h : Crown B k j o) (ha : Petal B o a)
    (hl : Loose F B R j false false) : ∃ H : Care F B j, Built H R := by
  obtain ⟨P,L,T,A,c,hr,h₁,h₂,hh⟩ := hl
  exact ⟨_,Model.completeFew hk A h (h.heavy ha) hr h₁ h₂ hh⟩

end
end Breakup

namespace Breakup
open Finset Blocks OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {n k j : ℕ} {s : Rate}
variable {B R : Family n} {o a b : Edge n}

lemma blend (p q : Equiv.Perm (Fin n)) (hd : Disjoint a b)
    (hi : Disjoint (a.map p.toEmbedding) (b.map q.toEmbedding)) :
    ∃ r : Equiv.Perm (Fin n), (∀ e ⊆ a, e.map r.toEmbedding = e.map p.toEmbedding) ∧
      ∀ e ⊆ b, e.map r.toEmbedding = e.map q.toEmbedding := by
  let f : ↥a ⊕ ↥b → Fin n := Sum.elim Subtype.val Subtype.val
  let g : ↥a ⊕ ↥b → Fin n := Sum.elim (fun x => p x.val) (fun x => q x.val)
  have hne (x : ↥a) (y : ↥b) : x.val ≠ y.val :=
    fun h => disjoint_left.mp hd x.property (h.symm ▸ y.property)
  have hne' (x : ↥a) (y : ↥b) : p x.val ≠ q y.val :=
    fun h => disjoint_left.mp hi (mem_map.mpr ⟨_,x.property,h⟩) (mem_map.mpr ⟨_,y.property,rfl⟩)
  have hf : Function.Injective f := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (hne _ _ h).elim
    · exact (hne _ _ h.symm).elim
    exact congrArg Sum.inr (Subtype.ext h)
  have hg : Function.Injective g := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (Subtype.ext (p.injective h))
    · exact (hne' _ _ h).elim
    · exact (hne' _ _ h.symm).elim
    exact congrArg Sum.inr (Subtype.ext (q.injective h))
  obtain ⟨r,hr⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  refine ⟨r,?_,?_⟩
  · intro e he
    rw [map_eq_image,map_eq_image]
    exact image_congr (fun x hx => hr (.inl ⟨x,he hx⟩))
  intro e he
  rw [map_eq_image,map_eq_image]
  exact image_congr (fun x hx => hr (.inr ⟨x,he hx⟩))

lemma constrict {u v : Edge n} (hc : u.card = v.card) :
    ∃ p : Equiv.Perm (Fin n), u.map p.toEmbedding = v := by
  let e := u.equivOfCardEq hc
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair (fun z : ↥u => z.val)
    (fun z => (e z).val) Subtype.val_injective (Subtype.val_injective.comp e.injective)
  refine ⟨p,eq_of_subset_of_card_le ?_ (by rw [card_map,hc])⟩
  intro z hz
  obtain ⟨t,ht,rfl⟩ := mem_map.mp hz
  exact (show p t = (e ⟨t,ht⟩).val from hp ⟨t,ht⟩).symm ▸ (e _).property

lemma transpose (hc : b.card = o.card) (p : Equiv.Perm (Fin n))
    (hp : (b ∩ o).map p.toEmbedding = b ∩ o) :
    ∃ r : Equiv.Perm (Fin n), b.map r.toEmbedding = o ∧ o.map r.toEmbedding = b ∧
      ∀ e ⊆ b ∩ o, e.map r.toEmbedding = e.map p.toEmbedding := by
  let U := b \ o
  let V := o \ b
  have hh : U.card = V.card := by
    have h₁ := card_sdiff_add_card_inter b o
    have h₂ := card_sdiff_add_card_inter o b
    rw [inter_comm] at h₂
    unfold U V
    omega
  obtain ⟨u,hu⟩ := constrict hh
  obtain ⟨v,hv⟩ := constrict hh.symm
  have hd : Disjoint U V := Disjoint.mono_right sdiff_subset disjoint_sdiff_self_left
  obtain ⟨q,hq,hq'⟩ := blend u v hd (by rw [hu,hv]; exact hd.symm)
  have he : U.map q.toEmbedding = V := (hq U (Subset.refl _)).trans hu
  have he' : V.map q.toEmbedding = U := (hq' V (Subset.refl _)).trans hv
  have hi : Disjoint (U ∪ V) (b ∩ o) := by
    rw [disjoint_union_left]
    exact ⟨Disjoint.mono_right inter_subset_right disjoint_sdiff_self_left,
      Disjoint.mono_right inter_subset_left disjoint_sdiff_self_left⟩
  obtain ⟨r,hr,hr'⟩ := blend q p hi (by rw [map_union,he,he',hp,union_comm]; exact hi)
  have hr₁ := (hr _ subset_union_left).trans he
  have hr₂ := (hr _ subset_union_right).trans he'
  have hr₃ := (hr' _ (Subset.refl _)).trans hp
  have h₁ : U ∪ b ∩ o = b := by ext; simp [U]; tauto
  have h₂ : V ∪ b ∩ o = o := by ext; simp [V]; tauto
  refine ⟨r,?_,?_,hr'⟩
  · conv => lhs; arg 2; rw [← h₁]
    rw [map_union,hr₁,hr₃,h₂]
  conv => lhs; arg 2; rw [← h₂]
  rw [map_union,hr₂,hr₃,h₁]

end
end Breakup

namespace Breakup
open Finset Blocks OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {n m t k j : ℕ} {s : Rate}
variable {B R : Family n} {o a b S : Edge n}
variable {u v : Place n m}

def Cross (S : Edge n) (u v : Place n m) :=
  ∀ x y, u x = v y → x ∈ S ∧ y ∈ S

lemma Cross.rev (h : Cross S u v) : Cross S v u := fun _ _ hh => (h _ _ hh.symm).symm

lemma Cross.comp (h : Cross S u v) (p : Place m t) :
    Cross S (u.trans p) (v.trans p) := fun _ _ hh => h _ _ (p.injective hh)

lemma Cross.side (h : Cross S u v) (he : a.map u ⊆ b.map v) : a ⊆ S := by
  intro x hx
  obtain ⟨y,_,hy⟩ := mem_map.mp (he (mem_map.mpr ⟨_,hx,rfl⟩))
  exact (h _ _ hy.symm).1

lemma Cross.part (h : Cross S u v) {q : Edge m} (ha : q ⊆ a.map u) (hb : q ⊆ b.map v) :
    q ⊆ (a ∩ S).map u := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_map.mp (ha hz)
  obtain ⟨y,_,hy⟩ := mem_map.mp (hb hz)
  exact mem_map.mpr ⟨x,mem_inter.mpr ⟨hx,(h _ _ hy.symm).1⟩,rfl⟩

lemma across (p : Equiv.Perm (Fin n)) (hp : S.map p.toEmbedding = S) :
    ∃ u v : Place n (n + n), Cross S u v ∧
      ∀ e ⊆ S, e.map v = (e.map p.toEmbedding).map u := by
  let u : Place n (n+n) := ⟨fun x => finSumFinEquiv (.inl x),
    fun _ _ h => Sum.inl.inj (finSumFinEquiv.injective h)⟩
  let v : Place n (n+n) := ⟨fun y => finSumFinEquiv
    (if y ∈ S then .inl (p y) else .inr y),by
      intro y z h
      replace h := finSumFinEquiv.injective h
      split_ifs at h <;> simp at h <;> exact h⟩
  refine ⟨u,v,?_,?_⟩
  · intro x y h
    change finSumFinEquiv (.inl x : Fin n ⊕ Fin n) =
      finSumFinEquiv (if y ∈ S then .inl (p y) else .inr y) at h
    rw [Equiv.apply_eq_iff_eq] at h
    split_ifs at h with hy
    · rw [Sum.inl.inj h]
      exact ⟨hp ▸ mem_map.mpr ⟨y,hy,rfl⟩,hy⟩
  intro e he
  rw [map_map,map_eq_image,map_eq_image]
  apply image_congr
  intro x hx
  change finSumFinEquiv (if x ∈ S then .inl (p x) else .inr x : Fin n ⊕ Fin n) =
    finSumFinEquiv (.inl (p x))
  rw [if_pos (he hx)]

structure Clean (R : Family n) (a S : Edge n) (u v : Place n m) : Prop where
  cross : Cross S u v
  dist : Disjoint (send u R) (send v R)
  left : ∀ e ∈ R, ¬e.map u ⊆ a.map v
  right : ∀ e ∈ R, ¬e.map v ⊆ a.map u

lemma Clean.rev (h : Clean R a S u v) : Clean R a S v u :=
  ⟨h.cross.rev,h.dist.symm,h.right,h.left⟩

lemma Clean.keep (h : Clean R a S u v) :
    ∀ e ∈ send u R ∪ send v R, e ⊆ a.map u → e ∈ send u R := by
  intro e he he'
  apply (mem_union.mp he).resolve_right
  intro h'
  obtain ⟨e,hh,rfl⟩ := mem_image.mp h'
  exact h.right e hh he'

lemma cleaning (hm : Marks k s B R) (p : Equiv.Perm (Fin n))
    (hr : ∀ e ∈ R, e ⊆ S → e.map p.toEmbedding ≠ e ∧
      (¬ e.map p.toEmbedding ⊆ a) ∧ (¬ e ⊆ (a ∩ S).map p.toEmbedding))
    (hu : Cross S u v) (hv : ∀ e ⊆ S, e.map v = (e.map p.toEmbedding).map u) :
    Clean R a S u v := by
  constructor
  · exact hu
  · rw [disjoint_left]
    intro e hx1 hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hx1
    obtain ⟨y,hy,he⟩ := mem_image.mp hy
    have hys := hu.rev.side he.subset
    have hc : y.card = x.card := by simpa only [card_map] using congrArg card he
    have heq : y = x := (hm.nested y hy x hx).elim (fun h => eq_of_subset_of_card_le h hc.ge)
      (fun h => (eq_of_subset_of_card_le h hc.le).symm)
    rw [hv _ hys] at he
    exact (hr _ hy hys).1 ((map_injective _ he).trans heq.symm)
  · intro e he hh
    have hs := hu.side hh
    have h' := hu.rev.part hh (Subset.refl _)
    rw [hv _ inter_subset_right] at h'
    exact (hr _ he hs).2.2 (map_subset_map.mp h')
  intro e he hh
  have hs := hu.rev.side hh
  rw [hv _ hs] at hh
  exact (hr _ he hs).2.1 (map_subset_map.mp hh)

lemma rotate (hm : Marks k s B R) (h : Crown B k j o) (hs : Simple B o)
    (hc : s.p + j * s.d = k * s.d) (z : Leaves B R o a b) :
    ∃ p : Equiv.Perm (Fin n), (b ∩ o).map p.toEmbedding = b ∩ o ∧
      ∀ e ∈ R, e ⊆ b ∩ o → e.map p.toEmbedding ≠ e ∧
        (¬e.map p.toEmbedding ⊆ a) ∧ (¬e ⊆ a.map p.toEmbedding) := by
  have ht := h.sites _ z.two.1 z.two.2
  have hp : Port R (b ∩ o) := by
    refine ⟨fun e he he' => ⟨hm.live _ he,?_⟩,fun _ ha _ _ hb _ => hm.nested _ ha _ hb⟩
    rw [ht]
    exact hm.short hc h.mem he (Subset.trans he' inter_subset_right)
  by_cases hn : 3 ≤ (b ∩ o).card
  · have hn' : ¬ b ∩ o ⊆ a := by
      intro hh
      have := card_le_card (subset_inter hh (show b ∩ o ⊆ b from inter_subset_left))
      exact (hs.short h z.one z.two z.diff).not_ge (ht ▸ this)
    obtain ⟨p,hp',hh⟩ := reflect hp z.room hn hn'
    refine ⟨p,hp'.1,fun e he he' => ⟨hp'.2 _ he' (hm.beginning _ he).1 (hp.bound _ he he').2,hh _ he he'⟩⟩
  refine ⟨Equiv.refl _,by simp,?_⟩
  intro e he he'
  have := hp.bound _ he he'
  omega

lemma twins (hb : Pattern k B) (hm : Marks k s B R) (h : Crown B k j o) (hs : Simple B o)
    (hc : s.p + j * s.d = k * s.d) (z : Leaves B R o a b) :
    ∃ u v : Place n (n+n), Clean R a (o ∪ b) u v ∧ b.map u = o.map v ∧ o.map u = b.map v := by
  obtain ⟨p,hp,hr⟩ := rotate hm h hs hc z
  obtain ⟨r,hrb,hro,hr'⟩ := transpose ((hb.uni _ z.two.1).trans (hb.uni _ h.mem).symm) p hp
  obtain ⟨u,v,hu,hv⟩ := across r (show (o ∪ b).map r.toEmbedding = o ∪ b by rw [map_union,hrb,hro,union_comm])
  refine ⟨u,v,cleaning hm r ?_ hu hv,by rw [hv _ subset_union_left,hro],
    by rw [hv _ subset_union_right,hrb]⟩
  intro e he he'
  have heo := z.clean e he (Subset.trans he' (union_subset_union subset_union_left (Subset.refl _)))
  have ht : a ∩ (o ∪ b) ⊆ o := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_inter.mp hx
    exact (mem_union.mp hx').elim id (fun hh =>
      h.priv _ z.one.1 z.one.2 _ z.two.1 z.diff (mem_inter.mpr ⟨hx,hh⟩))
  have hrsub : e.map r.toEmbedding ⊆ b := Subset.trans (map_sub heo) hro.subset
  refine ⟨?_,?_,?_⟩
  · intro heq
    have hh : e ⊆ b ∩ o := subset_inter (heq ▸ hrsub) heo
    exact (hr _ he hh).1 ((hr' _ hh).symm.trans heq)
  · intro hh
    have hsub := Subset.trans (subset_inter hh hrsub) (h.priv _ z.one.1 z.one.2 _ z.two.1 z.diff)
    rw [← hrb] at hsub
    have he'' := subset_inter (map_subset_map.mp hsub) heo
    rw [hr' _ he''] at hh
    exact (hr _ he he'').2.1 hh
  intro hh
  have h₁ := Subset.trans hh (Subset.trans (map_sub ht) hro.subset)
  have h₂ : e ⊆ (a ∩ (o ∪ b) ∩ (b ∩ o)).map r.toEmbedding := by
    rw [map_inter,map_inter b o,hrb,hro]
    exact subset_inter hh (subset_inter heo h₁)
  rw [hr' _ inter_subset_right] at h₂
  exact (hr _ he (subset_inter h₁ heo)).2.2
    (Subset.trans h₂ (map_sub (Subset.trans inter_subset_left inter_subset_left)))

end
end Breakup

namespace Breakup
open Finset Blocks OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {n m t k j : ℕ} {s : Rate}
variable {B R : Family n} {o a b S : Edge n} {D : Family m}
variable {u v : Place n m}

structure Opp (o b : Edge n) (u v : Place n m) : Prop where
  cross : Cross (o ∪ b) u v
  beq : b.map u = o.map v
  oeq : o.map u = b.map v

namespace Opp
variable (H : Opp o b u v)
include H

lemma rev : Opp o b v u := ⟨H.cross.rev,H.oeq.symm,H.beq.symm⟩

lemma comp (p : Place m t) : Opp o b (u.trans p) (v.trans p) :=
  ⟨H.cross.comp p,by rw [← map_map,← map_map,H.beq],by rw [← map_map,← map_map,H.oeq]⟩

lemma under (h : Crown B k j o) (ha : Petal B o a) (hb : Petal B o b) (hn : a ≠ b)
    {f : Edge n} {q : Edge m} (hq : q ⊆ a.map u) (hf : q ⊆ f.map v) :
    q ⊆ (a ∩ o).map u := by
  apply Subset.trans (H.cross.part hq hf)
  apply map_sub
  intro x hx
  obtain ⟨hx,hz⟩ := mem_inter.mp hx
  exact mem_inter.mpr ⟨hx,(mem_union.mp hz).elim id
    (fun hh => h.priv _ ha.1 ha.2 _ hb.1 hn (mem_inter.mpr ⟨hx,hh⟩))⟩

lemma localize (h : Crown B k j o) (hs : Simple B o) (hb : Petal B o b)
    {e f : Edge m} (he : e ∈ send u B) (hne : e ≠ b.map u)
    (hf : f ∈ send u B ∪ send v B) (hnear : Near j e f) : f ∈ send u B := by
  by_contra hh
  obtain ⟨w,hw,rfl⟩ := mem_image.mp ((mem_union.mp hf).resolve_left hh)
  have hn₁ : w ≠ o := by
    intro heq
    apply hh
    rw [heq,← H.beq]
    exact mem_image_of_mem _ hb.1
  have hn₂ : w ≠ b := by
    intro heq
    apply hh
    rw [heq,← H.oeq]
    exact mem_image_of_mem _ h.mem
  by_cases heo : e = o.map u
  · rw [heo,H.oeq] at hnear
    have ht := near_iff.mp hnear
    rw [← map_inter,card_map] at ht
    exact (hs.short h hb ⟨hw,hn₁⟩ (Ne.symm hn₂)).not_ge ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  obtain ⟨q,hq,h₁,h₂⟩ := hnear
  have h₃ := Subset.trans (H.rev.under h ⟨hw,hn₁⟩ hb hn₂ h₂ h₁) (map_sub inter_subset_right)
  rw [← H.beq] at h₃
  have ht := near_iff.mp (show Near j (x.map u) (b.map u) from ⟨q,hq,h₁,h₃⟩)
  rw [← map_inter,card_map] at ht
  exact (hs.short h ⟨hx,fun eq => heo (by rw [eq])⟩ hb (fun eq => hne (by rw [eq]))).not_ge ht

lemma exclusive (hp : Pattern k B) (h : Crown B k j o) (hs : Simple B o) (z : Leaves B R o a b) :
    (a.map u ∩ a.map v).card < j := by
  by_contra! ht
  have hh := H.localize h hs z.two (mem_image_of_mem _ z.one.1) ((map_injective u).ne z.diff)
    (mem_union_right _ (mem_image_of_mem _ z.one.1)) (near_iff.mpr ht)
  obtain ⟨e,he,he'⟩ := mem_image.mp hh
  have hc := card_le_card (H.rev.under h z.one z.two z.diff (Subset.refl _) he'.symm.subset)
  rw [card_map,card_map,h.sites _ z.one.1 z.one.2] at hc
  rw [hp.uni _ z.one.1] at hc
  exact h.lt.not_ge hc

lemma endSocket (h : Crown B k j o) (hs : Simple B o) (z : Leaves B R o a b) :
    Socket j (send u B ∪ send v B) (a.map u) ((a ∩ o).map u) := by
  intro q hq hqa e he hn hqe
  exact socket_map (h.socket z.one.1 z.one.2) u q hq hqa e
    (H.localize h hs z.two (mem_image_of_mem _ z.one.1) ((map_injective u).ne z.diff)
      he ⟨q,hq,hqa,hqe⟩) hn hqe

lemma limited (h : Crown B k j o) (hs : Simple B o) (z : Leaves B R o a b) {l : Bool}
    (hc : a.map u ∈ D ∨ o.map u ∈ D ∨ l = true) :
    Few j l (send u B ∪ send v B) D (a.map u) := by
  intro hn
  refine ⟨o.map u,?_⟩
  intro e he ht
  have hx := H.localize h hs z.two (mem_image_of_mem _ z.one.1) ((map_injective u).ne z.diff)
    (mem_sdiff.mp he).1 ht
  apply (hs.neighbors h z.one u hx ht).imp_right
  intro heq
  exact ⟨(hc.resolve_left hn).resolve_left (heq ▸ (mem_sdiff.mp he).2),heq⟩

lemma escape (h : Crown B k j o) (hs : Simple B o) (hb : Petal B o b)
    {p : Place n m} (hp : ∀ e ∈ B, e.map p ∈ (send u B ∪ send v B) \ D)
    (hx : o.map p ∈ send u B) (hd : ¬Copy B (send u B \ D)) : o.map p = b.map u := by
  by_contra hn
  apply hd
  refine ⟨p,?_⟩
  intro e he
  refine mem_sdiff.mpr ⟨?_,(mem_sdiff.mp (hp _ he)).2⟩
  by_cases heo : e = o
  · rwa [heo]
  exact H.localize h hs hb hx hn (mem_sdiff.mp (hp _ he)).1
    ⟨(e ∩ o).map p,by rw [card_map,h.sites _ he heo],map_sub inter_subset_right,map_sub inter_subset_left⟩

lemma safe (h : Crown B k j o) (hs : Simple B o) (hb : Petal B o b)
    (hx : ¬Copy B (send u B \ D)) (hy : ¬Copy B (send v B \ D)) :
    ¬Copy B ((send u B ∪ send v B) \ D) := by
  rintro ⟨p,hp⟩
  have hy' := H.rev.escape h hs hb (p := p) (D := D) (by rw [union_comm]; exact hp)
  have hx' := H.escape h hs hb hp
  have h₁ : o.map p ∉ send u B := by
    intro he
    have hh := (hx' he hx).trans H.beq
    have hev : o.map p ∈ send v B := by rw [hh]; exact mem_image_of_mem _ h.mem
    exact hb.2 (map_injective _ ((hy' hev hy).symm.trans hh))
  have he := (mem_union.mp (mem_sdiff.mp (hp _ h.mem)).1).resolve_left h₁
  apply h₁
  rw [hy' he hy,← H.oeq]
  exact mem_image_of_mem _ h.mem

end Opp
end
end Breakup

namespace Breakup
open Finset Blocks OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {n m t k j : ℕ} {s : Rate} {F : Hypergraph k}
variable {B R : Family F.order} {o a b S : Edge F.order} {D : Family m}
variable {u v : Place F.order n}

structure Duo (F : Hypergraph k) (B R : Family F.order) (a S : Edge F.order)
    (u v : Place F.order n) : Prop where
  sub : B ⊆ F.edges.toFinset
  good : ∀ A ∈ R, A.Nonempty ∧ A ⊆ support B
  cross : Cross S u v
  dist : Disjoint (send u R) (send v R)
  root : S ⊆ support B
  pin : a ∈ B
  out : ¬ a ⊆ S

namespace Duo
variable (H : Duo F B R a S u v)

abbrev graph (F : Hypergraph k) (u v : Place F.order n) : Hypergraph k where
  order := n
  edges := (picture F u ∪ picture F v).toList
  nodup := nodup_toList _
  uniform := fun _ he => (mem_union.mp (mem_toList.mp he)).elim card_of_picture card_of_picture

def pins : Pins (graph F u v) where
  a := a.map u
  b := a.map v
  ha := mem_toList.mpr (mem_union_left _ (mem_image_of_mem _ (H.sub H.pin)))
  hb := mem_toList.mpr (mem_union_right _ (mem_image_of_mem _ (H.sub H.pin)))
  ne := fun he => H.out (H.cross.side he.subset)

def model : Model F B R H.pins where
  old := send u B ∪ send v B
  marks := send u R ∪ send v R
  cover := by
    change Atlas _ _ _ (picture F u ∪ picture F v).toList.toFinset _ _
    rw [toList_toFinset]
    have h := Atlas.initial H.sub H.good
    refine (h.carry u).join (h.carry v) ?_ H.dist
    change support (send u F.edges.toFinset) ∩ support (send v F.edges.toFinset) ⊆ _
    rw [sent_support,sent_support,sent_support,sent_support]
    intro x hx
    obtain ⟨hx,hy⟩ := mem_inter.mp hx
    obtain ⟨x,_,rfl⟩ := mem_map.mp hx
    obtain ⟨y,_,he⟩ := mem_map.mp hy
    obtain ⟨h₁,h₂⟩ := H.cross _ _ he.symm
    exact mem_inter.mpr ⟨mem_map.mpr ⟨_,H.root h₁,rfl⟩,mem_map.mpr ⟨_,H.root h₂,he⟩⟩
  left := mem_union_left _ (mem_image_of_mem _ H.pin)
  right := mem_union_right _ (mem_image_of_mem _ H.pin)

include H in
lemma lower (p : Place n m) (D : Family m) (hd : Free F (picture F (u.trans p) ∪ picture F (v.trans p)) D) :
    0 + fee false (a.map (u.trans p) ∈ D) (a.map (v.trans p) ∈ D) ≤
      ((inside (picture F (u.trans p) ∪ picture F (v.trans p)) (a.map (u.trans p)) (a.map (v.trans p))) ∩ D).card := by
  by_cases h : a.map (u.trans p) ∈ D ∧ a.map (v.trans p) ∈ D
  · simp [fee,h]
  simp only [fee,Bool.false_eq_true,if_false,if_neg h,zero_add]
  apply card_pos.mpr
  by_contra hn
  have hc := H.cross.comp p
  have aux (w : Place F.order m) (h₁ : picture F w ⊆ picture F (u.trans p) ∪ picture F (v.trans p)) :
      ∃ e ∈ F.edges, e.map w ∈ D ∧
        (e.map w = a.map (u.trans p) ∨ e.map w = a.map (v.trans p)) := by
    by_contra hh
    apply hd
    refine ⟨w,fun e he => ?_⟩
    have hm := h₁ (mem_picture.mpr ⟨_,he,rfl⟩)
    refine mem_sdiff.mpr ⟨hm,fun h' => hn ⟨e.map w,mem_inter.mpr ⟨mem_sdiff.mpr ⟨hm,?_⟩,h'⟩⟩⟩
    exact fun hy => hh ⟨e,he,h',by simpa only [mem_insert,mem_singleton] using hy⟩
  obtain ⟨e,_,he,he'⟩ := aux (u.trans p) subset_union_left
  obtain ⟨f,_,hf,hf'⟩ := aux (v.trans p) subset_union_right
  exact h ⟨(he'.resolve_right (fun heq => H.out (hc.rev.side heq.symm.subset))) ▸ he,
    (hf'.resolve_left (fun heq => H.out (hc.side heq.symm.subset))) ▸ hf⟩

lemma run {l r : Bool}
    (hu : ∀ {m : ℕ} (p : Place n m) (D : Family m),
      ∃ E : Family m, E.card ≤ 0 + fee false (a.map (u.trans p) ∈ D) (a.map (v.trans p) ∈ D) ∧
        (rule F B j l r).ok (send (u.trans p) B ∪ send (v.trans p) B) (D ∪ E)
          (a.map (u.trans p)) (a.map (v.trans p))) :
    H.model.Runs (rule F B j l r) false 0 := by
  intro m p
  change Place n m at p
  change Cable _ _ _ (send p (picture F u ∪ picture F v).toList.toFinset)
    (send p (send u B ∪ send v B)) ((a.map u).map p) ((a.map v).map p)
  rw [toList_toFinset,map_map,map_map,Model.send_more]
  change Cable _ _ _ (send p (send u F.edges.toFinset ∪ send v F.edges.toFinset)) _ _ _
  rw [Model.send_more]
  exact ⟨H.lower p,fun D _ => hu p D⟩

end Duo
end
end Breakup

namespace Breakup
open Finset Blocks OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {n m k j : ℕ} {s : Rate} {F : Hypergraph k}
variable {B R : Family F.order} {o a b : Edge F.order} {D : Family m}
variable {u v : Place F.order m}

lemma Opp.upper (H : Opp o b u v) (h : Crown B k j o) (hs : Simple B o)
    (z : Leaves B R o a b) (D : Family m) :
    ∃ E : Family m, E.card ≤ 0 + fee false (a.map u ∈ D) (a.map v ∈ D) ∧
      (rule F B j false true).ok (send u B ∪ send v B) (D ∪ E) (a.map u) (a.map v) := by
  have aux (Z : Family m) (h₁ : a.map u ∈ Z ∨ o.map u ∈ Z) (h₂ : a.map v ∈ Z ∨ o.map u ∈ Z) :
      (rule F B j false true).ok (send u B ∪ send v B) Z (a.map u) (a.map v) := by
    refine ⟨H.safe h hs z.two (h₁.elim (hit_old u z.one.1) (hit_old u h.mem)) ?_,
      H.limited h hs z (h₁.imp_right Or.inl),?_⟩
    · rw [H.oeq] at h₂
      exact h₂.elim (hit_old v z.one.1) (hit_old v z.two.1)
    rw [union_comm]
    exact H.rev.limited h hs z (.inr (.inr rfl))
  by_cases hx : a.map u ∈ D ∧ a.map v ∈ D
  · exact ⟨∅,by simp,by rw [union_empty]; exact aux D (.inl hx.1) (.inl hx.2)⟩
  refine ⟨{o.map u},by simp [fee,hx],aux _ (.inr ?_) (.inr ?_)⟩ <;> simp

lemma opposite (hb : Pattern k B) (hm : Marks k s B R) (h : Crown B k j o) (hs : Simple B o)
    (hc : s.p + j * s.d = k * s.d) (z : Leaves B R o a b) (hd : Drops F.edges.toFinset B R) :
    Link F B R j false true false := by
  obtain ⟨u,v,hu,h₁,h₂⟩ := twins hb hm h hs hc z
  have H : Opp o b u v := ⟨hu.cross,h₁,h₂⟩
  have hout : ¬a ⊆ o ∪ b := by
    intro he
    have ha : a ⊆ o := by
      intro x hx
      exact (mem_union.mp (he hx)).elim id
        (fun h' => h.priv _ z.one.1 z.one.2 _ z.two.1 z.diff (mem_inter.mpr ⟨hx,h'⟩))
    exact z.one.2 (eq_of_subset_of_card_le ha (by rw [hb.uni _ z.one.1,hb.uni _ h.mem]))
  let M : Duo F B R a (o ∪ b) u v := ⟨hd.sub,hm.beginning,hu.cross,hu.dist,
    union_subset (sub_support h.mem) (sub_support z.two.1),z.one.1,hout⟩
  have hf : 0 < (a ∩ o).card ∧ (a ∩ o).card < k := by
    rw [h.sites _ z.one.1 z.one.2]; exact ⟨h.pos,h.lt⟩
  have he : Socket j (send u B ∪ send v B) (a.map v) ((a ∩ o).map v) := by
    rw [union_comm]; exact H.rev.endSocket h hs z
  let A : Ends j M.model := ⟨(a ∩ o).map u,(a ∩ o).map v,map_sub inter_subset_left,
    map_sub inter_subset_left,H.endSocket h hs z,he,by rw [card_map]; exact hf,
    by rw [card_map]; exact hf,H.under h z.one z.two z.diff inter_subset_left inter_subset_right,
    H.rev.under h z.one z.two z.diff inter_subset_right inter_subset_left⟩
  have ht : Tip R a (a ∩ o) := (hm.port z.one.1 (hb.uni _ z.one.1)).tip hf.1 fun _ he he' =>
    subset_inter he' (z.clean _ he (Subset.trans he' (Subset.trans subset_union_right subset_union_left)))
  have hk : ∀ e ∈ send u R ∪ send v R, e ⊆ a.map v → e ∈ send v R := by
    rw [union_comm]; exact hu.rev.keep
  exact ⟨_,_,_,A,0,M.run (fun p => (H.comp p).upper h hs z),ht.push hu.keep,ht.push hk,
    H.exclusive hb h hs z⟩

lemma grand (hk : 3 ≤ k) (hb : Pattern k B) (hm : Marks k s B R) (h : Crown B k j o)
    (hs : Simple B o) (hc : s.p + j * s.d = k * s.d) (hd : Drops F.edges.toFinset B R)
    (hg : 4 ≤ B.card) : ∃ H : Care F B j, Built H R := by
  obtain ⟨a,b,z⟩ := select_pair h hm hg
  have hl := opposite hb hm h hs hc z hd
  exact Link.finish hk h z.one (Link.join hk h (by omega) (fun _ => hg) hl (Link.join hk h (by omega) (fun _ => hg) hl
    (middle hb h hs hm hd z.one z.two z.diff)))

end
end Breakup

namespace Breakup
open Finset Blocks OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {n k j : ℕ} {s : Rate}
variable {B R : Family n} {o a b u v : Edge n}

lemma cycling (a : Edge n) : ∃ p, Turns a p := by
  by_cases h : 3 ≤ a.card
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < a.card by omega)
    obtain ⟨y,hy,z,hz,hyz⟩ := one_lt_card.mp (show 1 < (a.erase x).card by
      rw [card_erase_of_mem hx]; omega)
    obtain ⟨hyx,hy⟩ := mem_erase.mp hy
    obtain ⟨hzx,hz⟩ := mem_erase.mp hz
    obtain ⟨p,hp,_⟩ := wheel hx hy hz hyx.symm hyz hzx.symm
    exact ⟨p,hp⟩
  by_cases h' : 1 < a.card
  · obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp h'
    refine ⟨Equiv.swap x y,swap_preserve hx hy,?_⟩
    intro V hv hn hc he
    have ht : V.card = 1 := by have := card_pos.mpr hn; omega
    obtain ⟨z,rfl⟩ := card_eq_one.mp ht
    have hs : a = {x,y} := (eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
      (by rw [card_pair hxy]; omega)).symm
    rw [hs] at hv
    have hz := singleton_subset_iff.mp hv
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> simp [hxy,hxy.symm] at he
  refine ⟨Equiv.refl _,by simp,?_⟩
  intro V _ hn hc
  have := card_pos.mpr hn
  omega

lemma Turns.moves {p : Equiv.Perm (Fin n)} (hp : Turns v p)
    (hn : (u ∩ v).Nonempty) (ht : ¬v ⊆ u) : u.map p.toEmbedding ≠ u := by
  intro he
  refine hp.2 _ inter_subset_right hn (card_lt_card ⟨inter_subset_right,
    fun hs => ht (Subset.trans hs inter_subset_left)⟩) ?_
  rw [map_inter,he,hp.1]

lemma combineCycles (hv : v ⊆ o) {p : Equiv.Perm (Fin n)} (hp : Turns v p) :
    ∃ r : Equiv.Perm (Fin n), o.map r.toEmbedding = o ∧ Turns v r ∧ Turns (o \ v) r ∧
      ∀ e ⊆ v, e.map r.toEmbedding = e.map p.toEmbedding := by
  obtain ⟨q,hq⟩ := cycling (o \ v)
  obtain ⟨r,hr,hr'⟩ := blend p q (show Disjoint v (o \ v) from disjoint_sdiff_self_right)
    (by rw [hp.1,hq.1]; exact disjoint_sdiff_self_right)
  have hx := (hr _ (Subset.refl _)).trans hp.1
  have hy := (hr' _ (Subset.refl _)).trans hq.1
  have he : v ∪ (o \ v) = o := by
    ext x
    simp only [mem_union,mem_sdiff]
    exact ⟨fun h => h.elim (fun hh => hv hh) And.left,fun h => or_iff_not_imp_left.mpr fun h' => ⟨h,h'⟩⟩
  refine ⟨r,?_,⟨hx,?_⟩,⟨hy,?_⟩,hr⟩
  · have hh := map_union (f := r.toEmbedding) v (o \ v)
    rwa [he,hx,hy,he] at hh
  · intro e hs hn hc
    rw [hr _ hs]; exact hp.2 _ hs hn hc
  intro e hs hn hc
  rw [hr' _ hs]; exact hq.2 _ hs hn hc

structure Swirl (o u v : Edge n) (p : Equiv.Perm (Fin n)) : Prop where
  central : o.map p.toEmbedding = o
  uu : u.map p.toEmbedding ≠ u
  uv : u.map p.toEmbedding ≠ v
  vu : v.map p.toEmbedding ≠ u
  vv : (v ∩ v.map p.toEmbedding).card ≠ (u ∩ v).card

lemma Swirl.fixed {p : Equiv.Perm (Fin n)} (ho : o.map p.toEmbedding = o)
    (hv : v.map p.toEmbedding = v) (hu : u.map p.toEmbedding ≠ u)
    (hn : ¬v ⊆ u) : Swirl o u v p := by
  have hne : v ≠ u := fun h => hn h.subset
  refine ⟨ho,hu,fun he => hne (map_injective _ (hv.trans he.symm)),hv.trans_ne hne,?_⟩
  rw [hv,inter_self]
  exact (card_lt_card (show u ∩ v ⊂ v from ⟨inter_subset_right,fun h =>
    hn (Subset.trans h inter_subset_left)⟩)).ne'

def Avoid (R : Family n) (o : Edge n) (p : Equiv.Perm (Fin n)) :=
  ∀ e ∈ R, e ⊆ o → e.map p.toEmbedding ≠ e

def First (R : Family n) (o u v : Edge n) :=
  ∀ e ∈ R, e ⊆ o → (e ∩ u).Nonempty → (e ∩ v).Nonempty

lemma exchangeSites (hk : 3 ≤ o.card) (hu : u ⊆ o) (hv : v ⊆ o) (he : u.card = v.card)
    (hj : o ⊆ u ∪ v) (hd : ¬(u ∩ v).Nonempty)
    (hm : Marks k s B R) (hl : ∀ e ∈ R, e ⊆ o → e.card < v.card) (hf : First R o u v) :
    ∃ p, Swirl o u v p ∧ Avoid R o p := by
  have hle := (card_le_card hj).trans (card_union_le _ _)
  have hu' : 1 < u.card := by omega
  have hv' : 1 < v.card := by omega
  obtain ⟨x,hx,y,hy,hm'⟩ : ∃ x ∈ u, ∃ y ∈ v, ∀ e ∈ R, e ⊆ o → x ∉ e ∧ y ∈ e := by
    let W := R.filter (fun e => e ⊆ o)
    by_cases hn : W.Nonempty
    · obtain ⟨a,ha,ha'⟩ := exists_min_image W card hn
      obtain ⟨b,hb,hb'⟩ := exists_max_image W card hn
      obtain ⟨ha,hao⟩ := mem_filter.mp ha
      obtain ⟨hb,hbo⟩ := mem_filter.mp hb
      obtain ⟨x,hx,hx'⟩ := not_subset.mp (show ¬u ⊆ b from fun hh =>
        (hl b hb hbo).not_ge (he ▸ card_le_card hh))
      have hh : (a ∩ v).Nonempty := by
        obtain ⟨t,ht⟩ := (hm.beginning a ha).1
        rcases mem_union.mp (hj (hao ht)) with h|h
        · exact hf a ha hao ⟨t,mem_inter.mpr ⟨ht,h⟩⟩
        exact ⟨t,mem_inter.mpr ⟨ht,h⟩⟩
      obtain ⟨y,hy⟩ := hh
      obtain ⟨hya,hyv⟩ := mem_inter.mp hy
      refine ⟨x,hx,y,hyv,?_⟩
      intro e hε ho
      have hw : e ∈ W := mem_filter.mpr ⟨hε,ho⟩
      have h₁ := (hm.nested _ hε _ hb).elim id (fun h =>
        (eq_of_subset_of_card_le h (hb' _ hw)).symm.subset)
      have h₂ := (hm.nested _ ha _ hε).elim id (fun h =>
        (eq_of_subset_of_card_le h (ha' _ hw)).symm.subset)
      exact ⟨fun h => hx' (h₁ h),h₂ hya⟩
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < u.card by omega)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < v.card by omega)
    exact ⟨x,hx,y,hy,fun _ he ho => (hn ⟨_,mem_filter.mpr ⟨he,ho⟩⟩).elim⟩
  obtain ⟨z,hz,hzx⟩ := exists_mem_ne hu' x
  obtain ⟨w,hw,hwy⟩ := exists_mem_ne hv' y
  have hzv : z ∉ v := fun h => hd ⟨_,mem_inter.mpr ⟨hz,h⟩⟩
  have hyu : y ∉ u := fun h => hd ⟨_,mem_inter.mpr ⟨h,hy⟩⟩
  have hwu : w ∉ u := fun h => hd ⟨_,mem_inter.mpr ⟨h,hw⟩⟩
  let p := Equiv.swap x y
  have h₁ : z ∈ u.map p.toEmbedding := mem_map.mpr
    ⟨_,hz,Equiv.swap_apply_of_ne_of_ne hzx (by rintro rfl; contradiction)⟩
  have h₂ : w ∈ v.map p.toEmbedding := mem_map.mpr
    ⟨_,hw,Equiv.swap_apply_of_ne_of_ne (by rintro rfl; contradiction) hwy⟩
  refine ⟨p,⟨swap_preserve (hu hx) (hv hy),?_,fun h => hzv (h ▸ h₁),fun h => hwu (h ▸ h₂),?_⟩,?_⟩
  · intro h
    apply hyu
    rw [← h]
    exact mem_map.mpr ⟨_,hx,Equiv.swap_apply_left _ _⟩
  · rw [not_nonempty_iff_eq_empty.mp hd,card_empty]
    exact (card_pos.mpr ⟨w,mem_inter.mpr ⟨hw,h₂⟩⟩).ne'
  intro e he he' heq
  apply (hm' e he he').1
  rw [← heq]
  exact mem_map.mpr ⟨_,(hm' e he he').2,Equiv.swap_apply_right _ _⟩

end
end Breakup

namespace Breakup
open Finset Blocks OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {n k j : ℕ} {s : Rate}
variable {B R : Family n} {o a b u v : Edge n}

def Ring (R : Family n) (o u v : Edge n) :=
  ∃ K ⊆ u ∩ v, 2 ≤ K.card ∧ ∀ e ∈ R, K ⊆ e

lemma ringSpin (hv : v ⊆ o) (hn : ¬v ⊆ u)
    (hl : ∀ e ∈ R, e ⊆ o → e.card < v.card) (hr : Ring R o u v) :
    ∃ p, Swirl o u v p ∧ Avoid R o p ∧ ∀ e ∈ R, e ⊆ o →
      (¬e.map p.toEmbedding ⊆ u) ∧ (¬e ⊆ u.map p.toEmbedding) := by
  obtain ⟨K,hs,hc,hm⟩ := hr
  obtain ⟨x,hx,z,hz,hxz⟩ := one_lt_card.mp hc
  obtain ⟨xu,xv⟩ := mem_inter.mp (hs hx)
  obtain ⟨zu,zv⟩ := mem_inter.mp (hs hz)
  obtain ⟨y,hy,hy'⟩ := not_subset.mp hn
  obtain ⟨q,hq,h₁,h₂⟩ := wheel xv hy zv
    (by rintro rfl; contradiction) (by rintro rfl; contradiction) hxz
  obtain ⟨p,hp,ht,_,hf⟩ := combineCycles hv hq
  have h₃ : p x = y := by
    have he := hf {x} (singleton_subset_iff.mpr xv)
    simp only [map_singleton,Equiv.toEmbedding_apply,singleton_inj] at he
    exact he.trans h₁
  have h₄ : p y = z := by
    have he := hf {y} (singleton_subset_iff.mpr hy)
    simp only [map_singleton,Equiv.toEmbedding_apply,singleton_inj] at he
    exact he.trans h₂
  refine ⟨p,Swirl.fixed hp ht.1 (ht.moves ⟨x,hs hx⟩ hn) hn,?_,?_⟩
  · intro e he he'
    apply ht.moves ⟨x,mem_inter.mpr ⟨hm _ he hx,xv⟩⟩
    exact fun hh => (hl _ he he').not_ge (card_le_card hh)
  intro e he _
  refine ⟨fun hh => hy' (hh (mem_map.mpr ⟨_,hm _ he hx,h₃⟩)),?_⟩
  intro hh
  obtain ⟨t,hu,heq⟩ := mem_map.mp (hh (hm _ he hz))
  exact hy' (p.injective (heq.trans h₄.symm) ▸ hu)

lemma freeSpin (hk : 3 ≤ o.card) (hu : u ⊆ o) (hv : v ⊆ o) (he : u.card = v.card)
    (hne : u ≠ v) (hm : Marks k s B R) (hl : ∀ e ∈ R, e ⊆ o → e.card < v.card)
    (hf : First R o u v) : ∃ p, Swirl o u v p ∧ Avoid R o p := by
  have hn : ¬v ⊆ u := fun h => hne (eq_of_subset_of_card_le h he.le).symm
  obtain ⟨q,hq⟩ := cycling v
  obtain ⟨p,hp,ht,ht',_⟩ := combineCycles hv hq
  have ha : Avoid R o p := by
    intro e hε ho
    by_cases hv' : (e ∩ v).Nonempty
    · exact ht.moves hv' (fun h => (hl _ hε ho).not_ge (card_le_card h))
    apply ht'.moves
    · obtain ⟨x,hx⟩ := (hm.beginning e hε).1
      exact ⟨x,mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨ho hx,fun h => hv' ⟨_,mem_inter.mpr ⟨hx,h⟩⟩⟩⟩⟩
    intro hs
    obtain ⟨x,hx,hx'⟩ := not_subset.mp (show ¬u ⊆ v from fun h =>
      hne (eq_of_subset_of_card_le h he.ge))
    exact hv' (hf e hε ho ⟨x,mem_inter.mpr ⟨hs (mem_sdiff.mpr ⟨hu hx,hx'⟩),hx⟩⟩)
  by_cases hi : (u ∩ v).Nonempty
  · exact ⟨p,Swirl.fixed hp ht.1 (ht.moves hi hn) hn,ha⟩
  by_cases hc : o ⊆ u ∪ v
  · exact exchangeSites hk hu hv he hc hi hm hl hf
  refine ⟨p,Swirl.fixed hp ht.1 (ht'.moves ?_ ?_) hn,ha⟩
  · obtain ⟨x,hx,hx'⟩ := not_subset.mp (show ¬u ⊆ v from fun h =>
      hne (eq_of_subset_of_card_le h he.ge))
    exact ⟨x,mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨hu hx,hx'⟩⟩⟩
  intro hs
  apply hc
  intro x hx
  exact mem_union.mpr (or_iff_not_imp_right.mpr fun h => hs (mem_sdiff.mpr ⟨hx,h⟩))

def Ready (R : Family n) (o a b : Edge n) :=
  EmptyEnd R a ∧ First R o (a ∩ o) (b ∩ o) ∨
    (∀ e ∈ R, e ⊆ a → e ⊆ o) ∧ Ring R o (a ∩ o) (b ∩ o)

lemma vacate (hm : Marks k s B R) (ha : EmptyEnd R a) :
    Ready R o a b ∨ Ready R o b a := by
  by_cases h : First R o (a ∩ o) (b ∩ o)
  · exact .inl (.inl ⟨ha,h⟩)
  unfold First at h
  push Not at h
  obtain ⟨e,he,he',hx,hy⟩ := h
  rcases hx with ⟨x,hx⟩
  obtain ⟨hex,hx'⟩ := mem_inter.mp hx
  have hnb (y) (hy' : y ∈ e) (hb : y ∈ b) : False :=
    (not_nonempty_iff_eq_empty.mpr hy) ⟨y,mem_inter.mpr ⟨hy',mem_inter.mpr ⟨hb,he' hy'⟩⟩⟩
  refine .inr (.inl ⟨?_,?_⟩)
  · intro f hf hf'
    rcases hm.nested e he f hf with hh|hh
    · exact hnb x hex (hf' (hh hex))
    obtain ⟨y,hn⟩ := (hm.beginning f hf).1
    exact hnb y (hh hn) (hf' hn)
  rintro f hf _ ⟨y,hy⟩
  rcases hm.nested e he f hf with hh|hh
  · exact ⟨x,mem_inter.mpr ⟨hh hex,hx'⟩⟩
  exact (hnb y (hh (mem_inter.mp hy).1) (mem_inter.mp (mem_inter.mp hy).2).1).elim

lemma prepare (hm : Marks k s B R) (h : Crown B k j o)
    (ha : Petal B o a) (hb : Petal B o b) (hn : a ≠ b) :
    Ready R o a b ∨ Ready R o b a := by
  by_cases hx : EmptyEnd R a
  · exact vacate hm hx
  by_cases hy : EmptyEnd R b
  · exact (vacate hm hy).symm
  unfold EmptyEnd at hx hy
  push Not at hx hy
  obtain ⟨x,hx,hx'⟩ := hx
  obtain ⟨y,hy,hy'⟩ := hy
  obtain ⟨K,hK,hmin⟩ := exists_min_image R card ⟨x,hx⟩
  have hall (e) (he : e ∈ R) : K ⊆ e :=
    (hm.nested K hK e he).elim id fun h => (eq_of_subset_of_card_le h (hmin _ he)).symm.subset
  have h₁ := Subset.trans (hall _ hx) hx'
  have h₂ := Subset.trans (hall _ hy) hy'
  have h₃ := Subset.trans (subset_inter h₁ h₂) (h.priv _ ha.1 ha.2 _ hb.1 hn)
  have h₄ := subset_inter h₁ h₃
  have h₅ := subset_inter h₂ h₃
  by_cases hh : ∀ e ∈ R, e ⊆ a → e ⊆ o
  · exact .inl (.inr ⟨hh,K,subset_inter h₄ h₅,hm.live _ hK,hall⟩)
  push Not at hh
  obtain ⟨e,he,hea,heo⟩ := hh
  refine .inr (.inr ⟨?_,K,subset_inter h₅ h₄,hm.live _ hK,hall⟩)
  intro f hf hfb
  rcases hm.nested e he f hf with hh|hh
  · exact (heo (Subset.trans (subset_inter hea (Subset.trans hh hfb)) (h.priv _ ha.1 ha.2 _ hb.1 hn))).elim
  exact Subset.trans (subset_inter (Subset.trans hh hea) hfb) (h.priv _ ha.1 ha.2 _ hb.1 hn)

end
end Breakup

namespace Breakup
open Finset Blocks OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {n m k j : ℕ} {s : Rate}
variable {B R : Family n} {o a b : Edge n} {u v : Place n m}

lemma vacantTip (hm : Marks k s B R) (h : Crown B k j o)
    (ha : Petal B o a) (h₁ : a.card = k) (he : EmptyEnd R a) (hx : Cross o u v) :
    Tip (send u R ∪ send v R) (a.map u) ((a ∩ o).map u) := by
  have aux (e) (hh : e ∈ send u R ∪ send v R) (hs : e ⊆ a.map u) :
      ∃ E ∈ R, E.map v = e := by
    apply mem_image.mp
    apply (mem_union.mp hh).resolve_left
    intro hn
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hn
    exact he _ hf (map_subset_map.mp hs)
  have hp : Port (send u R ∪ send v R) (a.map u) := by
    constructor
    · intro e hh hs
      obtain ⟨E,hE,rfl⟩ := aux _ hh hs
      rw [card_map,card_map,h₁]
      exact ⟨hm.live _ hE,Nat.lt_of_mul_lt_mul_right (show E.card * s.d < k*s.d by
        have := hm.below _ hE _ h.mem (hx.rev.side hs); omega)⟩
    intro e he hs f hf hs'
    obtain ⟨E,hE,rfl⟩ := aux _ he hs
    obtain ⟨G,hG,rfl⟩ := aux _ hf hs'
    exact (hm.nested E hE G hG).imp map_sub map_sub
  refine hp.tip (by rw [card_map,h.sites _ ha.1 ha.2]; exact h.pos) ?_
  intro e hh hs
  obtain ⟨E,hE,rfl⟩ := aux _ hh hs
  exact hx.part hs (Subset.refl _)

def Docked (R : Family n) (o a b : Edge n) :=
  ∃ (p : Equiv.Perm (Fin n)) (u v : Place n (n+n)),
    Swirl o (a ∩ o) (b ∩ o) p ∧ Cross o u v ∧
    (∀ e ⊆ o, e.map v = (e.map p.toEmbedding).map u) ∧
    Disjoint (send u R) (send v R) ∧
    Tip (send u R ∪ send v R) (a.map u) ((a ∩ o).map u) ∧
    Tip (send u R ∪ send v R) (a.map v) ((a ∩ o).map v)

lemma dock (hk : 3 ≤ k) (hb : Pattern k B) (hm : Marks k s B R) (h : Crown B k j o)
    (hs : Simple B o) (hc : s.p + j * s.d = k * s.d)
    (ha : Petal B o a) (he : Petal B o b) (hn : a ≠ b) (hr : Ready R o a b) :
    Docked R o a b := by
  have h₁ := h.sites _ ha.1 ha.2
  have h₂ := h.sites _ he.1 he.2
  have hl (e) (hε : e ∈ R) (ho : e ⊆ o) : e.card < (b ∩ o).card := by
    rw [h₂]; exact hm.short hc h.mem hε ho
  have hne := hs _ ha _ he hn
  rcases hr with ⟨hε,hf⟩|⟨hsub,hg⟩
  · obtain ⟨p,hp,hp'⟩ := freeSpin (by rw [hb.uni _ h.mem]; exact hk) inter_subset_right
      inter_subset_right (h₁.trans h₂.symm) hne hm hl hf
    obtain ⟨u,v,hu,hv⟩ := across p hp.central
    refine ⟨p,u,v,hp,hu,hv,?_,vacantTip hm h ha (hb.uni _ ha.1) hε hu,
      by rw [union_comm]; exact vacantTip hm h ha (hb.uni _ ha.1) hε hu.rev⟩
    rw [disjoint_left]
    intro e hx1 hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hx1
    obtain ⟨y,hy,heq⟩ := mem_image.mp hy
    have hys := hu.rev.side heq.subset
    have hc' : y.card = x.card := by simpa only [card_map] using congrArg card heq
    have eq : y = x := (hm.nested y hy x hx).elim (fun h => eq_of_subset_of_card_le h hc'.ge)
      (fun h => (eq_of_subset_of_card_le h hc'.le).symm)
    rw [hv _ hys] at heq
    exact hp' _ hy hys ((map_injective _ heq).trans eq.symm)
  have hnn : ¬b ∩ o ⊆ a ∩ o := fun hh =>
    hne (eq_of_subset_of_card_le hh (by rw [h₁,h₂])).symm
  obtain ⟨p,hp,hp',hh⟩ := ringSpin inter_subset_right hnn hl hg
  obtain ⟨u,v,hu,hv⟩ := across p hp.central
  have hl' : Clean R a o u v := by
    apply cleaning hm p _ hu hv
    intro e hε ho
    refine ⟨hp' _ hε ho,?_,(hh _ hε ho).2⟩
    intro he'
    exact (hh _ hε ho).1 (subset_inter he' (Subset.trans (map_sub ho) hp.central.subset))
  have ht : Tip R a (a ∩ o) := (hm.port ha.1 (hb.uni _ ha.1)).tip (by rw [h₁]; exact h.pos)
    (fun _ hε ho => subset_inter ho (hsub _ hε ho))
  refine ⟨p,u,v,hp,hu,hv,hl'.dist,ht.push hl'.keep,?_⟩
  rw [union_comm]
  exact ht.push hl'.rev.keep

end
end Breakup

namespace Breakup
open Blocks Finset OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {k n r q : ℕ} {F : Hypergraph k} {X D : Family n}
variable {a b j x y : Edge n}

structure Wings (r q : ℕ) (X : Family n) (a j b x y : Edge n) : Prop where
  cover : ∀ e ∈ X, e = a ∨ e = b ∨ e = j ∨ e = x ∨ e = y
  aj : (a ∩ j).card = r
  bj : (b ∩ j).card = r
  xj : (x ∩ j).card = r
  yj : (y ∩ j).card = r
  ab : (a ∩ b).card < r
  ax : (a ∩ x).card < r
  ay : (a ∩ y).card < r
  bx : (b ∩ x).card < r
  by' : (b ∩ y).card < r
  xy : (x ∩ y).card ≠ q

namespace Wings
variable (W : Wings r q X a j b x y)
include W

lemma flip : Wings r q X b j a y x where
  cover e he := by have := W.cover e he; tauto
  aj := W.bj
  bj := W.aj
  xj := W.yj
  yj := W.xj
  ab := by rw [inter_comm]; exact W.ab
  ax := W.by'
  ay := W.bx
  bx := W.ay
  by' := W.ax
  xy := by rw [inter_comm]; exact W.xy

lemma only {e : Edge n} (he : e ∈ X) (hn : Near r a e) : e = a ∨ e = j := by
  have ht := near_iff.mp hn
  rcases W.cover _ he with rfl|rfl|rfl|rfl|rfl
  · exact .inl rfl
  · exact (W.ab.not_ge ht).elim
  · exact .inr rfl
  · exact (W.ax.not_ge ht).elim
  exact (W.ay.not_ge ht).elim

lemma socket : Socket r X a (a ∩ j) := by
  intro w hw hs e he hn hf
  have h := (W.only he ⟨w,hw,hs,hf⟩).resolve_left hn
  subst e
  exact eq_of_subset_of_card_le (subset_inter hs hf) (by rw [W.aj,hw])

lemma still (h : a ∈ D ∨ j ∈ D) : Few r false X D a := by
  intro ha
  refine ⟨a,?_⟩
  intro e he hn
  obtain ⟨he,he'⟩ := mem_sdiff.mp he
  exact .inl ((W.only he hn).resolve_right (fun eq => he' (eq.symm ▸ h.resolve_left ha)))

variable {B : Family F.order} {o l w : Edge F.order}

lemma safe (h : Crown B k r o) (hl : Petal B o l) (hw : Petal B o w)
    (hne : l ≠ w) (hlw : (l ∩ w).card = q) (hq : q < r)
    (ha : a ∈ D ∨ j ∈ D) (hb : b ∈ D ∨ j ∈ D) :
    (rule F B r false false).ok X D a b := by
  have hx := W.still ha
  have hy := W.flip.still hb
  refine ⟨?_,hx,hy⟩
  rintro ⟨p,hp⟩
  have hn₁ := (map_injective p).ne hl.2
  have hn₂ := (map_injective p).ne hw.2
  have hn₃ := (map_injective p).ne hne
  by_cases hd : j ∈ D
  · have ht (e f : Edge F.order) (he : e ∈ B) (hf : f ∈ B) (hn : e ≠ f)
        (hm : Near r (e.map p) (f.map p)) : e.map p = x ∨ e.map p = y := by
      have avoid (z) (hz : Few r false X D z) : e.map p ≠ z := by
        rintro rfl
        obtain ⟨u,hu⟩ := hz (mem_sdiff.mp (hp _ he)).2
        have heq := (hu _ (hp _ hf) hm).resolve_right (by simp)
        exact hn (map_injective _ heq.symm)
      have h₁ := avoid _ hx
      have h₂ := avoid _ hy
      have h₃ : e.map p ≠ j := fun heq => (mem_sdiff.mp (hp _ he)).2 (heq.symm ▸ hd)
      exact (((W.cover _ (mem_sdiff.mp (hp _ he)).1).resolve_left h₁).resolve_left h₂).resolve_left h₃
    have near (e) (he : Petal B o e) : Near r (e.map p) (o.map p) :=
      ⟨(e ∩ o).map p,by rw [card_map,h.sites _ he.1 he.2],map_sub inter_subset_left,
        map_sub inter_subset_right⟩
    have h₁ := ht _ _ hl.1 h.mem hl.2 (near _ hl)
    have h₂ := ht _ _ hw.1 h.mem hw.2 (near _ hw)
    have h₃ := ht _ _ h.mem hl.1 hl.2.symm (near _ hl).rev
    grind
  have h₁ := ha.resolve_right hd
  have h₂ := hb.resolve_right hd
  have hm (e) (he : e ∈ X \ D) : e = j ∨ e = x ∨ e = y := by
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    exact ((W.cover _ he).resolve_left (fun eq => hn (eq.symm ▸ h₁))).resolve_left (fun eq => hn (eq.symm ▸ h₂))
  have bad (e) (he : e ∈ X \ D) (f) (hf : f ∈ X \ D) (hn : e ≠ f) : (e ∩ f).card ≠ q := by
    have h₃ : (x ∩ j).card ≠ q := W.xj.trans_ne hq.ne'
    have h₄ : (y ∩ j).card ≠ q := W.yj.trans_ne hq.ne'
    have h₅ := W.xy
    rcases hm e he with rfl|rfl|rfl <;> rcases hm f hf with rfl|rfl|rfl <;>
      first | contradiction | assumption | rw [inter_comm]; assumption
  exact bad _ (hp _ hl.1) _ (hp _ hw.1) hn₃ (by rw [← map_inter,card_map,hlw])

lemma upper (h : Crown B k r o) (hl : Petal B o l) (hw : Petal B o w)
    (hne : l ≠ w) (hlw : (l ∩ w).card = q) (hq : q < r) (D : Family n) :
    ∃ E : Family n, E.card ≤ 0 + fee false (a ∈ D) (b ∈ D) ∧
      (rule F B r false false).ok X (D ∪ E) a b := by
  by_cases he : a ∈ D ∧ b ∈ D
  · exact ⟨∅,by simp,by rw [union_empty]; exact W.safe h hl hw hne hlw hq (.inl he.1) (.inl he.2)⟩
  refine ⟨{j},by simp [fee,he],W.safe h hl hw hne hlw hq (.inr ?_) (.inr ?_)⟩ <;> simp

end Wings
end
end Breakup

namespace Breakup
open Finset Blocks OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section
variable {n m k j : ℕ} {s : Rate} {F : Hypergraph k}
variable {B R : Family n} {o a b : Edge n} {u v : Place n m} {p : Equiv.Perm (Fin n)}

lemma shorter {x y : Edge m} (hx : x.card = j) (hy : y.card = j) (hne : y ≠ x) :
    (x ∩ y).card < j := by
  apply lt_of_lt_of_eq _ hx
  apply card_lt_card
  exact ⟨inter_subset_left,fun h => hne (eq_of_subset_of_card_le (Subset.trans h inter_subset_right)
    (by rw [hx,hy])).symm⟩

lemma trio (h : Crown B k j o) (ha : Petal B o a) (hb : Petal B o b) (hn : a ≠ b)
    (hg : B.card < 4) : B.card = 3 ∧ ∀ e ∈ B, e = a ∨ e = o ∨ e = b := by
  have hs : ({a,o,b} : Family n) ⊆ B :=
    insert_subset ha.1 (insert_subset h.mem (singleton_subset_iff.mpr hb.1))
  have ht : ({a,o,b} : Family n).card = 3 := by simp [ha.2,hn,hb.2.symm]
  have he := eq_of_subset_of_card_le hs (by omega)
  rw [← he]
  exact ⟨ht,fun _ hh => by simpa only [mem_insert,mem_singleton] using hh⟩

lemma Swirl.wings (hp : Swirl o (a ∩ o) (b ∩ o) p) (hu : Cross o u v)
    (hv : ∀ e ⊆ o, e.map v = (e.map p.toEmbedding).map u)
    (h : Crown B k j o) (hs : Simple B o)
    (ha : Petal B o a) (hb : Petal B o b) (hn : a ≠ b) (hg : B.card < 4) :
    Wings j (a ∩ b).card (send u B ∪ send v B) (a.map u) (o.map u) (a.map v) (b.map u) (b.map v) := by
  have ho : o.map v = o.map u := by rw [hv _ (Subset.refl _),hp.central]
  have hc (e f : Edge n) :
      (e.map u ∩ f.map v).card = ((e ∩ o) ∩ (f ∩ o).map p.toEmbedding).card := by
    have he : e.map u ∩ f.map v = (e ∩ o).map u ∩ (f ∩ o).map v :=
      Subset.antisymm (subset_inter (hu.part inter_subset_left inter_subset_right)
        (hu.rev.part inter_subset_right inter_subset_left))
        (inter_subset_inter (map_sub inter_subset_left) (map_sub inter_subset_left))
    rw [he,hv _ inter_subset_right,← map_inter,card_map]
  have he : a ∩ o ∩ (b ∩ o) = a ∩ b := by
    have ht := h.priv _ ha.1 ha.2 _ hb.1 hn
    exact Subset.antisymm (subset_inter (Subset.trans inter_subset_left inter_subset_left)
      (Subset.trans inter_subset_right inter_subset_left))
      (subset_inter (subset_inter inter_subset_left ht) (subset_inter inter_subset_right ht))
  have hj := h.sites a ha.1 ha.2
  have hk := h.sites b hb.1 hb.2
  have hf := (trio h ha hb hn hg).2
  constructor
  · intro e he
    rcases mem_union.mp he with h₁|h₁
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h₁
      rcases hf _ hx with rfl|rfl|rfl <;> simp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h₁
    rcases hf _ hx with rfl|rfl|rfl <;> simp [ho]
  · rw [← map_inter,card_map,hj]
  · rw [← ho,← map_inter,card_map,hj]
  · rw [← map_inter,card_map,hk]
  · rw [← ho,← map_inter,card_map,hk]
  · rw [hc]
    exact shorter hj (by rw [card_map,hj]) hp.uu
  · rw [← map_inter,card_map]; exact hs.short h ha hb hn
  · rw [hc]
    exact shorter hj (by rw [card_map,hk]) hp.vu
  · rw [inter_comm,hc]
    exact shorter hk (by rw [card_map,hj]) hp.uv
  · rw [← map_inter,card_map]; exact hs.short h ha hb hn
  rw [hc,← he]
  exact hp.vv

lemma hinged {B R : Family F.order} {o a b : Edge F.order} (hk : 3 ≤ k) (hb : Pattern k B)
    (hm : Marks k s B R) (h : Crown B k j o) (hs : Simple B o)
    (hc : s.p + j * s.d = k * s.d) (hd : Drops F.edges.toFinset B R)
    (ha : Petal B o a) (he : Petal B o b) (hn : a ≠ b) (hg : B.card < 4)
    (hr : Ready R o a b) : Link F B R j false false false := by
  obtain ⟨p,u,v,hp,hu,hv,ht,h₁,h₂⟩ := dock hk hb hm h hs hc ha he hn hr
  have H := hp.wings hu hv h hs ha he hn hg
  have hout : ¬a ⊆ o := fun h' => ha.2
    (eq_of_subset_of_card_le h' (by rw [hb.uni _ ha.1,hb.uni _ h.mem]))
  let M : Duo F B R a o u v := ⟨hd.sub,hm.beginning,hu,ht,sub_support h.mem,ha.1,hout⟩
  have hsize : 0 < (a ∩ o).card ∧ (a ∩ o).card < k := by
    rw [h.sites _ ha.1 ha.2]; exact ⟨h.pos,h.lt⟩
  have ho : o.map v = o.map u := by rw [hv _ (Subset.refl _),hp.central]
  have h₃ : Socket j (send u B ∪ send v B) (a.map u) ((a ∩ o).map u) := by
    rw [map_inter]; exact H.socket
  have h₄ : Socket j (send u B ∪ send v B) (a.map v) ((a ∩ o).map v) := by
    rw [map_inter,ho]; exact H.flip.socket
  let A : Ends j M.model := ⟨(a ∩ o).map u,(a ∩ o).map v,map_sub inter_subset_left,
    map_sub inter_subset_left,h₃,h₄,by rw [card_map]; exact hsize,by rw [card_map]; exact hsize,
    hu.part inter_subset_left inter_subset_right,hu.rev.part inter_subset_right inter_subset_left⟩
  refine ⟨_,_,_,A,0,M.run ?_,h₁,h₂,H.ab⟩
  intro m t D
  have hv' (e) (he : e ⊆ o) : e.map (v.trans t) = (e.map p.toEmbedding).map (u.trans t) := by
    rw [← map_map,← map_map u t,hv _ he]
  exact (hp.wings (hu.comp t) hv' h hs ha he hn hg).upper h ha he hn rfl (hs.short h ha he hn) D

lemma smallCrown {B R : Family F.order} {o a b : Edge F.order} (hk : 3 ≤ k) (hb : Pattern k B)
    (hm : Marks k s B R) (h : Crown B k j o) (hs : Simple B o)
    (hc : s.p + j * s.d = k * s.d) (hd : Drops F.edges.toFinset B R)
    (ha : Petal B o a) (he : Petal B o b) (hn : a ≠ b) (hg : B.card < 4) :
    ∃ H : Care F B j, Built H R := by
  have hj : 3 ≤ B.card := (trio h ha he hn hg).1.ge
  have hl : Link F B R j false false false := by
    rcases prepare hm h ha he hn with h'|h'
    · exact hinged hk hb hm h hs hc hd ha he hn hg h'
    exact hinged hk hb hm h hs hc hd he ha hn.symm hg h'
  exact Link.finish hk h ha (Link.join hk h hj (by simp) hl
    (Link.join hk h hj (by simp) hl (middle hb h hs hm hd ha he hn)))

end
end Breakup

namespace Breakup
open Finset Blocks OMA.S_arxiv_2502_06045
open scoped Classical
noncomputable section

theorem stars : Stars := by
  intro k F B R s j o hk hb h hc hm hd
  have build : ∃ H : Care F B j, Built H R := by
    rcases split_peak hk hb h hm hd with h₁|⟨hs,a,b,ha,he,hn⟩
    · exact h₁
    by_cases hg : 4 ≤ B.card
    · exact grand hk hb hm h hs hc hd hg
    exact smallCrown hk hb hm h hs hc hd ha he hn (by omega)
  obtain ⟨S,hS⟩ := build
  exact Write.complete hk h.pos hd hb.live hS

end
end Breakup

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_06045.main :=
  Breakup.conclude Breakup.stars
