import OMAStatements.S_arxiv_2504_04897

/-
NP-hardness of minimum eternal vertex cover on two-terminal series-parallel graphs

For a fixed polynomial time verifier we first construct pair tests on two streams of
letters. A long path forces a current of guards. Its return route contains repeated
copies of a program that checks the tests at the least possible cost. A satisfying
periodic word gives a schedule and a strategy against every attack. Conversely a
closed play at the proposed budget must give a long interval of correct transmissions.

The main interfaces are EVC.Signal.reduced, EVC.Duo.Tool.require, EVC.Charge.Demand.lower,
EVC.Charge.Demand.upper, EVC.Site.construct, EVC.Site.program_output and EVC.Site.solved.
The proof uses the verifier and output encodings from the imported statement.

1. Polynomial time computations

A finite stack language with bounded loops. Compile it to TM2, retaining both the
abstract running time and a bound on the work required to print a result.
-/

namespace EVC.Machine
open Turing TM2 TM2.Stmt Polynomial
theorem eval_le (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add _ _ f g => rw [eval_add,eval_add]; exact Nat.add_le_add f g
  | monomial i r =>
    rw [eval_monomial,eval_monomial]
    exact Nat.mul_le_mul_left r (Nat.pow_le_pow_left h i)

theorem dead {X : Type} (f : X → Option X) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n h => rw [Function.iterate_succ_apply', h]; rfl

theorem init_single (t : FinTM2) (v : List (t.Γ t.k₀)) :
    (initList t v).stk = Function.update (fun i => ([] : List (t.Γ i))) t.k₀ v := by
  funext i
  by_cases h : i = t.k₀
  · subst i; simp [initList]
  · simp [initList,h]

theorem halt_single (t : FinTM2) (v : List (t.Γ t.k₁)) :
    (haltList t v).stk = Function.update (fun i => ([] : List (t.Γ i))) t.k₁ v := by
  funext i
  by_cases h : i = t.k₁
  · subst i; simp [haltList]
  · simp [haltList,h]
end EVC.Machine

namespace EVC.Stack
open Turing TM2 Polynomial OMA.S_arxiv_2504_04897
abbrev Word := List Bool
abbrev Store := ℕ → Word
abbrev put : Store → ℕ → Word → Store := Function.update
abbrev Test := Option Bool → Bool

inductive Cmd where
  | skip
  | push (i : ℕ) (b : Bool)
  | pop (i : ℕ)
  | seq (p q : Cmd)
  | test (i : ℕ) (f : Test) (p q : Cmd)
  | loop (i : ℕ) (f : Test) (p : Cmd)

open Cmd

inductive Run : Cmd → Store → Store → ℕ → Prop where
  | more {p s t a b} (r : Run p s t a) (le : a ≤ b) : Run p s t b
  | skip (s) : Run .skip s s 1
  | push (s : Store) (i b) : Run (.push i b) s (put s i (b::s i)) 1
  | pop (s : Store) (i) : Run (.pop i) s (put s i (s i).tail) 1
  | seq {p q s t u a b} (r : Run p s t a) (w : Run q t u b) :
      Run (.seq p q) s u (1+a+b)
  | test {p q i s t a} {f : Test} (r : Run (if f (s i).head? then p else q) s t a) :
      Run (.test i f p q) s t (1+a)
  | stop {i s} {f : Test} (p) (e : f (s i).head? = false) :
      Run (.loop i f p) s s 1
  | loop {i p s t u a b} {f : Test} (e : f (s i).head? = true)
      (r : Run p s t a) (w : Run (.loop i f p) t u b) :
      Run (.loop i f p) s u (1+a+b)

def width : Cmd → ℕ
  | .skip => 0
  | .push i _ | .pop i => i+1
  | .seq p q => max (width p) (width q)
  | .test i _ p q => max (i+1) (max (width p) (width q))
  | .loop i _ p => max (i+1) (width p)

def pcs : Cmd → List Cmd → List (List Cmd)
  | .skip,k => [.skip :: k]
  | .push i b,k => [.push i b :: k]
  | .pop i,k => [.pop i :: k]
  | .seq p q,k => (.seq p q :: k) :: (pcs p (q::k) ++ pcs q k)
  | .test i f p q,k => (.test i f p q :: k) :: (pcs p k ++ pcs q k)
  | .loop i f p,k => (.loop i f p :: k) :: pcs p (.loop i f p :: k)

theorem entry (p : Cmd) (k : List Cmd) : p::k ∈ pcs p k := by cases p <;> simp [pcs]

def advance (s : Store) (k : List Cmd) : Cmd → List Cmd × Store
  | .skip => (k,s)
  | .push i b => (k,put s i (b::s i))
  | .pop i => (k,put s i (s i).tail)
  | .seq p q => (p::q::k,s)
  | .test i f p q => ((if f (s i).head? then p else q)::k,s)
  | .loop i f p => (if f (s i).head? then p::(.loop i f p)::k else k,s)

variable (c : Cmd)
abbrev Idx := Fin (width c + 2)
def slot (i : ℕ) : Idx c := if h : i < width c + 2 then ⟨i,h⟩ else ⟨0,by omega⟩
theorem val_slot {i : ℕ} (h : i < width c + 2) : (slot c i).val = i := by simp [slot,h]
def bank (s : Store) : Idx c → Word := fun i => s i.val
theorem bank_put (s : Store) {i : ℕ} (h : i < width c + 2) (w : Word) :
    bank c (put s i w) = Function.update (bank c s) (slot c i) w := by
  funext j
  have e : j.val = i ↔ j = slot c i := by
    rw [← Fin.val_inj,val_slot c h]
  simp [bank,put,Function.update_apply,e]

abbrev Label := {l : List Cmd // l ∈ [] :: pcs c []}
noncomputable abbrev labels : Fintype (Label c) := by
  classical
  exact (List.finite_toSet ([] :: pcs c [])).fintype

noncomputable def label (l : List Cmd) : Label c := by
  classical
  exact if h : l ∈ [] :: pcs c [] then ⟨l,h⟩ else ⟨[],by simp⟩
theorem label_val {l} (h : l ∈ [] :: pcs c []) : (label c l).val = l := by
  simp [label,h]

abbrev Op := Stmt (fun _ : Idx c => Bool) (Label c) (Option Bool)
noncomputable def jump (k : List Cmd) : Op c :=
  .load (fun _ => none) (.goto fun _ => label c k)

noncomputable def code : List Cmd → Op c
  | [] => .halt
  | .skip::k => jump c k
  | .push i b::k => .push (slot c i) (fun _ => b) (jump c k)
  | .pop i::k => .pop (slot c i) (fun _ _ => none) (jump c k)
  | .seq p q::k => jump c (p::q::k)
  | .test i f p q::k => .peek (slot c i) (fun _ a => a)
      (.branch f (jump c (p::k)) (jump c (q::k)))
  | .loop i f p::k => .peek (slot c i) (fun _ a => a)
      (.branch f (jump c (p::.loop i f p::k)) (jump c k))

noncomputable abbrev machine : FinTM2 where
  K := Idx c
  k₀ := slot c 0
  k₁ := slot c 1
  Γ := fun _ => Bool
  Λ := Label c
  ΛFin := labels c
  main := label c [c]
  σ := Option Bool
  initialState := none
  m := fun l => code c l.val

noncomputable def atCode (k : List Cmd) (s : Store) : (machine c).Cfg :=
  ⟨some (label c k),none,bank c s⟩

theorem code_step (s : Store) (k : List Cmd) (p : Cmd) (bound : width p ≤ width c) :
    stepAux (code c (p::k)) none (bank c s) =
      atCode c (advance s k p).1 (advance s k p).2 := by
  cases p with
  | skip | seq => rfl
  | push i b =>
    have h : i < width c + 2 := by simp [width] at bound; omega
    simp only [code,stepAux,jump,advance,atCode,bank_put c s h]
    rw [show bank c s (slot c i) = s i by simp [bank,val_slot c h]]
  | pop i =>
    have h : i < width c + 2 := by simp [width] at bound; omega
    simp only [code,stepAux,jump,advance,atCode,bank_put c s h]
    rw [show bank c s (slot c i) = s i by simp [bank,val_slot c h]]
  | test i f p q =>
    have h : i < width c + 2 := by simp [width] at bound; omega
    simp only [code,stepAux,jump,advance,atCode]
    rw [show bank c s (slot c i) = s i by simp [bank,val_slot c h]]
    cases hf : f (s i).head? <;> rfl
  | loop i f p =>
    have h : i < width c + 2 := by simp [width] at bound; omega
    simp only [code,stepAux,jump,advance,atCode]
    rw [show bank c s (slot c i) = s i by simp [bank,val_slot c h]]
    cases hf : f (s i).head? <;> rfl

end EVC.Stack

namespace EVC.Stack
open Turing TM2 Polynomial OMA.S_arxiv_2504_04897
variable (c : Cmd)

def Way (m : FinTM2) (x y : m.Cfg) (n : ℕ) : Prop :=
  ∃ k ≤ n, (flip bind m.step)^[k] (some x) = some y

theorem Way.trans {m : FinTM2} {x y z : m.Cfg} {a b}
    (p : Way m x y a) (q : Way m y z b) : Way m x z (a+b) := by
  obtain ⟨i,hi,h⟩ := p
  obtain ⟨j,hj,g⟩ := q
  exact ⟨j+i,by omega,by rw [Function.iterate_add_apply,h,g]⟩

theorem Way.more {m : FinTM2} {x y : m.Cfg} {a b}
    (p : Way m x y a) (e : a ≤ b) : Way m x y b := by
  obtain ⟨i,hi,h⟩ := p
  exact ⟨i,hi.trans e,h⟩

def Inside (p : Cmd) (k : List Cmd) : Prop := ∀ l ∈ pcs p k, l ∈ pcs c []

theorem single {p : Cmd} (s : Store) {k : List Cmd} (h : Inside c p k)
    (w : width p ≤ width c) :
    Way (machine c) (atCode c (p::k) s)
      (atCode c (advance s k p).1 (advance s k p).2) 1 := by
  refine ⟨1,le_rfl,?_⟩
  change some (stepAux (code c (label c (p::k)).val) none (bank c s)) = _
  rw [label_val _ (List.mem_cons_of_mem _ (h _ (entry p k))),code_step c s k p w]
  rfl

theorem simulate {p : Cmd} {s t : Store} {a : ℕ} (r : Run p s t a)
    (k : List Cmd) (h : Inside c p k) (bound : width p ≤ width c) :
    Way (machine c) (atCode c (p::k) s) (atCode c k t) a := by
  induction r generalizing k with
  | more _ le ih => exact (ih k h bound).more le
  | skip | push | pop => exact single c _ h bound
  | @seq p q s t u a b _ _ ih jh =>
    have z := single c s h bound
    rw [advance] at z
    simp only [width,max_le_iff] at bound
    refine (z.trans (ih (q::k) ?_ bound.1)).trans (jh k ?_ bound.2)
    · exact fun l hl => h l (by simp [pcs,hl])
    · exact fun l hl => h l (by simp [pcs,hl])
  | @test p q i s t a f _ ih =>
    have z := single c s h bound
    rw [advance] at z
    simp only [width,max_le_iff] at bound
    refine z.trans (ih k ?_ ?_)
    · intro l hl
      apply h
      split at hl <;> simp [pcs,hl]
    · split
      · exact bound.2.1
      · exact bound.2.2
  | @stop i s f p e =>
    have z := single c s h bound
    rw [advance,e,if_neg Bool.false_ne_true] at z
    exact z
  | @loop i p s t u a b f e _ _ ih jh =>
    have z := single c s h bound
    rw [advance,e,if_pos rfl] at z
    refine (z.trans (ih (.loop i f p::k) ?_ ?_)).trans (jh k h bound)
    · exact fun l hl => h l (by simp [pcs,hl])
    · exact (le_max_right _ _).trans bound

def one (i : ℕ) (w : Word) : Store := put (fun _ => []) i w

theorem start_eq (w : Word) : initList (machine c) w = atCode c [c] (one 0 w) := by
  change Cfg.mk (some (machine c).main) (machine c).initialState
    (initList (machine c) w).stk = _
  erw [EVC.Machine.init_single]
  unfold atCode one
  rw [bank_put c _ (by omega)]
  rfl

theorem stop_eq (w : Word) :
    Way (machine c) (atCode c [] (one 1 w)) (haltList (machine c) w) 1 := by
  refine ⟨1,le_rfl,?_⟩
  change some (stepAux (code c (label c []).val) none (bank c (one 1 w))) = _
  rw [label_val _ (by simp),one,bank_put c _ (by omega)]
  have ht := EVC.Machine.halt_single (machine c) w
  exact congrArg (fun z => some (Cfg.mk (Γ := (machine c).Γ)
    (none : Option (machine c).Λ) (machine c).initialState z)) ht.symm

theorem polynomial {α : Type} {encode : α → Word} {f : Word → α} (p : Polynomial ℕ)
    (r : ∀ w : Word, Run c (one 0 w) (one 1 (encode (f w))) (p.eval w.length)) :
    Polytime id encode f := by
  have spec (w : Word) : Way (machine c) (initList (machine c) w)
      (haltList (machine c) (encode (f w))) ((p+1).eval w.length) := by
    rw [eval_add,eval_one,start_eq]
    exact (simulate c (r w) [] (fun _ h => h) le_rfl).trans (stop_eq c _)
  refine ⟨{ tm := machine c
            inputAlphabet := Equiv.refl _
            outputAlphabet := Equiv.refl _
            time := p+1
            outputsFun := ?_ },fun _ => (inferInstance : Finite Bool)⟩
  intro w
  change TM2OutputsInTime (machine c) (List.map id w)
    (some ((encode (f w)).map id)) ((p+1).eval w.length)
  erw [List.map_id,List.map_id]
  exact { steps := Classical.choose (spec w)
          steps_le_m := (Classical.choose_spec (spec w)).1
          evals_in_steps := (Classical.choose_spec (spec w)).2 }

end EVC.Stack

namespace EVC.Stack
open Cmd Function

def filled : Test := Option.isSome
def marked : Test := fun t => t.getD false
def wipe (i : ℕ) := loop i filled (pop i)
def shift (i j : ℕ) := loop i filled
  (seq (test i marked (push j true) (push j false)) (pop i))
def fork (i j k : ℕ) := loop i filled
  (seq (test i marked (seq (push j true) (push k true))
    (seq (push j false) (push k false))) (pop i))
def copy (i j k : ℕ) := seq (shift i k) (fork k i j)
def appendFrom (i j k : ℕ) := seq (shift i k) (shift k j)

def write (j : ℕ) : Word → Cmd
  | [] => skip
  | b::w => seq (write j w) (push j b)

theorem run_write (s : Store) (j : ℕ) (w : Word) :
    Run (write j w) s (put s j (w++s j)) (2*w.length+1) := by
  induction w with
  | nil => simpa [write,put] using Run.skip s
  | cons b w ih =>
    have h := Run.seq ih (Run.push _ j b)
    simp only [put,update_self,update_idem] at h
    exact h.more (by simp only [List.length_cons]; omega)

theorem run_clear (s : Store) (i : ℕ) :
    Run (wipe i) s (put s i []) (2*(s i).length+1) := by
  generalize e : s i = u
  induction u generalizing s with
  | nil =>
    have h : put s i [] = s := by rw [← e]; exact update_eq_self _ _
    rw [h]
    exact Run.stop _ (by simp [e,filled])
  | cons b w ih =>
    let t := put s i w
    have a : Run (pop i) s t 1 := by simpa [e,t] using Run.pop s i
    have z := Run.loop (f := filled) (i := i) (by simp [e,filled]) a
      (ih t (by simp [t,put]))
    simpa [wipe,t,put,Nat.mul_succ,add_assoc,add_left_comm,add_comm] using z

theorem run_shift (s : Store) (i j : ℕ) (e : i ≠ j) :
    Run (shift i j) s (put (put s i []) j ((s i).reverse ++ s j)) (5*(s i).length+1) := by
  generalize eq : s i = u
  induction u generalizing s with
  | nil =>
    have h : put s i [] = s := by rw [← eq]; exact update_eq_self _ _
    rw [h,List.reverse_nil,List.nil_append,show put s j (s j) = s from update_eq_self _ _]
    exact Run.stop _ (by simp [eq,filled])
  | cons b w ih =>
    let t := put (put s j (b::s j)) i w
    have a : Run (test i marked (push j true) (push j false)) s (put s j (b::s j)) 2 := by
      apply Run.test (a := 1)
      cases b <;> simp only [eq,List.head?_cons,marked,Option.getD_some,Bool.false_eq_true,
        if_false,if_true] <;> exact Run.push _ _ _
    have q : Run (pop i) (put s j (b::s j)) t 1 := by
      simpa [put,e,eq,t] using Run.pop (put s j (b::s j)) i
    have z := Run.loop (f := filled) (i := i) (by simp [eq,filled]) (Run.seq a q)
      (ih t (by simp [t,put]))
    have es : put (put t i []) j ((List.reverse w) ++ t j) =
        put (put s i []) j ((b::w).reverse ++ s j) := by
      funext x
      by_cases h : x = i
      · subst x; simp [put,e]
      by_cases h' : x = j
      · subst x; simp [t,put,e.symm]
      simp [t,put,h,h']
    rw [es] at z
    exact z.more (by simp only [List.length_cons]; omega)

theorem run_fork (s : Store) (i j k : ℕ) (e : i ≠ j) (f : i ≠ k) (g : j ≠ k) :
    Run (fork i j k) s (put (put (put s i []) j ((s i).reverse ++ s j))
      k ((s i).reverse ++ s k)) (7*(s i).length+1) := by
  generalize eq : s i = u
  induction u generalizing s with
  | nil =>
    have h : put s i [] = s := by rw [← eq]; exact update_eq_self _ _
    simp only [h,List.reverse_nil,List.nil_append,put,update_eq_self,
      List.length_nil,Nat.mul_zero,Nat.zero_add]
    exact Run.stop _ (by simp [eq,filled])
  | cons b w ih =>
    let z := put (put s j (b::s j)) k (b::s k)
    let t := put z i w
    have d : Run (seq (push j b) (push k b)) s z 3 := by
      simpa [z,put,g.symm] using Run.seq (Run.push s j b) (Run.push _ k b)
    have a : Run (test i marked (seq (push j true) (push k true))
        (seq (push j false) (push k false))) s z 4 := by
      apply Run.test (a := 3)
      cases b <;> simp [eq,marked] <;> exact d
    have q : Run (pop i) z t 1 := by
      simpa [t,z,put,e,f,eq] using Run.pop z i
    have h := Run.loop (f := filled) (i := i) (by simp [eq,filled]) (Run.seq a q)
      (ih t (by simp [t,put]))
    have es : put (put (put t i []) j ((List.reverse w) ++ t j)) k (w.reverse ++ t k) =
        put (put (put s i []) j ((b::w).reverse ++ s j)) k ((b::w).reverse ++ s k) := by
      funext x
      by_cases h : x = i
      · subst x; simp [put,e,f]
      by_cases h' : x = j
      · subst x; simp [t,z,put,e.symm,g]
      by_cases h'' : x = k
      · subst x; simp [t,z,put,f.symm]
      simp [t,z,put,h,h',h'']
    rw [es] at h
    exact h.more (by simp only [List.length_cons]; omega)

theorem run_copy (s : Store) (i j k : ℕ) (e : i ≠ j) (f : i ≠ k) (g : j ≠ k)
    (clean : s k = []) : Run (copy i j k) s (put s j (s i ++ s j)) (12*(s i).length+3) := by
  have h := Run.seq (run_shift s i k f) (run_fork _ k i j f.symm g.symm e)
  simp only [put,clean,update_self,update_of_ne f,update_of_ne g,update_of_ne e.symm,
    update_idem,List.append_nil,List.reverse_reverse,List.length_reverse] at h
  rw [update_comm f.symm,update_idem,update_eq_self,← clean,update_eq_self] at h
  exact h.more (by omega)

theorem run_appendFrom (s : Store) (i j k : ℕ) (e : i ≠ j) (f : i ≠ k) (g : j ≠ k)
    (clean : s k = []) :
    Run (appendFrom i j k) s (put (put s i []) j (s i ++ s j)) (10*(s i).length+3) := by
  have h := Run.seq (run_shift s i k f) (run_shift _ k j g.symm)
  simp only [put,clean,update_self,update_of_ne g,update_of_ne e.symm,
    update_idem,List.append_nil,List.reverse_reverse,List.length_reverse] at h
  rw [update_comm f,show update s k [] = s by rw [← clean,update_eq_self]] at h
  exact h.more (by omega)

end EVC.Stack

namespace EVC.Stack
open Cmd Function Polynomial OMA.S_arxiv_2504_04897

theorem Run.grows {p s t n} (r : Run p s t n) (o : ℕ) :
    (t o).length ≤ (s o).length+n := by
  induction r with
  | @push s i b =>
    by_cases h : o = i
    · subst o; simp [put]
    · simp [put,h]
  | @pop s i =>
    by_cases h : o = i
    · subst o; simp [put]; omega
    · simp [put,h]
  | _ => omega

structure Env (α : Type) where
  size : α → ℕ
  names : Type
  value : names → α → Word

variable {α : Type} {E : Env α}

def Clear (s : Store) (b : ℕ) := ∀ i, b ≤ i → s i = []
def Reads (E : Env α) (r : E.names → ℕ) (x : α) (s : Store) :=
  ∀ i, s (r i) = E.value i x

def Prints (E : Env α) (f : α → Word) : Prop :=
  ∃ P : Polynomial ℕ, ∀ (r : E.names → ℕ) (o b : ℕ),
    (∀ i, r i < b) → (∀ i, r i ≠ o) → o < b →
    ∃ c : Cmd, ∀ x s, Reads E r x s → Clear s b →
      Run c s (put s o (f x ++ s o)) (P.eval (E.size x))

theorem Clear.put_of_lt {s b j} (h : Clear s b) (l : j < b) (w : Word) : Clear (put s j w) b := by
  intro i hi
  exact (update_of_ne (show i ≠ j by omega) _ _).trans (h i hi)

theorem Clear.mono {s b d} (h : Clear s b) (l : b ≤ d) : Clear s d :=
  fun i hi => h i (l.trans hi)

theorem Reads.change {r x s j} (h : Reads E r x s) (d : ∀ i, r i ≠ j) (w : Word) :
    Reads E r x (put s j w) := fun i => (update_of_ne (d i) w s).trans (h i)

theorem Prints.congr {f g : α → Word} (h : Prints E f) (e : ∀ x, f x = g x) :
    Prints E g := (funext e : f = g) ▸ h

theorem Prints.const (E : Env α) (w : Word) : Prints E (fun _ => w) := by
  refine ⟨C (2*w.length+1),fun _ o _ _ _ _ => ⟨write o w,fun _ s _ _ => ?_⟩⟩
  rw [eval_C]
  exact run_write s o w

theorem Prints.var (E : Env α) (i : E.names) (P : Polynomial ℕ)
    (bd : ∀ x, (E.value i x).length ≤ P.eval (E.size x)) :
    Prints E (E.value i) := by
  refine ⟨C 12*P+C 3,fun r o b lr nr ob => ⟨copy (r i) o b,fun x s h z => ?_⟩⟩
  rw [← h i,eval_add,eval_mul,eval_C,eval_C]
  exact (run_copy s (r i) o b (nr i) (lr i).ne ob.ne (z b le_rfl)).more
    (by rw [h i]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (bd x)) _)

theorem Prints.append {f g} (a : Prints E f) (d : Prints E g) :
    Prints E (fun x => f x ++ g x) := by
  obtain ⟨P,ha⟩ := a
  obtain ⟨Q,hd⟩ := d
  refine ⟨1+Q+P,fun r o b lr nr ob => ?_⟩
  obtain ⟨p,hp⟩ := ha r o b lr nr ob
  obtain ⟨q,hq⟩ := hd r o b lr nr ob
  refine ⟨seq q p,fun x s h z => ?_⟩
  have t := Run.seq (hq x s h z)
    (hp x _ (h.change nr (g x ++ s o)) (z.put_of_lt ob _))
  simpa only [put,update_self,update_idem,List.append_assoc,eval_add,eval_one] using t

theorem Prints.choose {f a d} (h : Prints E f) (testFn : Test)
    (pa : Prints E a) (pd : Prints E d) :
    Prints E (fun x => if testFn (f x).head? then a x else d x) := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨A,hA⟩ := pa
  obtain ⟨D,hD⟩ := pd
  refine ⟨C 3*P+A+D+C 4,fun r o b lr nr ob => ?_⟩
  obtain ⟨p,hp⟩ := hP r b (b+1) (fun i => (lr i).trans (Nat.lt_succ_self _))
    (fun i => (lr i).ne) (Nat.lt_succ_self _)
  obtain ⟨u,hu⟩ := hA r o b lr nr ob
  obtain ⟨v,hv⟩ := hD r o b lr nr ob
  refine ⟨seq p (test b testFn (seq (wipe b) u) (seq (wipe b) v)),fun x s rd z => ?_⟩
  have zs := z b le_rfl
  have rp := hp x s rd (z.mono (Nat.le_succ _))
  rw [zs,List.append_nil] at rp
  have len := rp.grows b
  simp only [put,update_self,zs,List.length_nil,Nat.zero_add] at len
  have rwipe := run_clear (put s b (f x)) b
  simp only [put,update_self,update_idem,show update s b [] = s by rw [← zs,update_eq_self]] at rwipe
  rw [eval_add,eval_add,eval_add,eval_mul,eval_C,eval_C]
  cases e : testFn (f x).head? with
  | false =>
    have rq := Run.seq rwipe (hv x s rd z)
    have rh : Run (test b testFn (seq (wipe b) u) (seq (wipe b) v)) (put s b (f x))
        (put s o (d x++s o)) (1+(1+(2*(f x).length+1)+D.eval (E.size x))) :=
      Run.test (by simpa [put,e] using rq)
    simp [e]
    exact (rp.seq rh).more (by omega)
  | true =>
    have rq := Run.seq rwipe (hu x s rd z)
    have rh : Run (test b testFn (seq (wipe b) u) (seq (wipe b) v)) (put s b (f x))
        (put s o (a x++s o)) (1+(1+(2*(f x).length+1)+A.eval (E.size x))) :=
      Run.test (by simpa [put,e] using rq)
    simp [e]
    exact (rp.seq rh).more (by omega)

def input : Env Word := ⟨List.length,Unit,fun _ => id⟩

theorem source : Prints input id := Prints.var input () X (by intro x; simp [input])

theorem Prints.poly {β : Type} {eb : β → Word} {f : Word → β}
    (h : Prints input (fun x => eb (f x))) : Polytime id eb f := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨p,hp⟩ := hP (fun _ => 0) 1 2 (fun _ => by decide) (fun _ => by decide) (by decide)
  refine polynomial (seq p (wipe 0)) (1+P+(C 2*X+1)) ?_
  intro x
  have a := hp x (one 0 x) (fun _ => by simp [one,put,input]) (by
    intro i hi; simp [one,put,show i ≠ 0 by omega])
  change Run p _ _ (P.eval x.length) at a
  have b := Run.seq a (run_clear _ 0)
  simp only [one,put,update_self,update_of_ne (by decide : 1 ≠ (0 : ℕ)),
    update_of_ne (by decide : 0 ≠ (1 : ℕ)),List.append_nil] at b
  rw [update_comm (by decide : 1 ≠ (0 : ℕ)),update_idem,update_eq_self] at b
  simpa only [eval_add,eval_mul,eval_C,eval_X,eval_one,one,put] using b

end EVC.Stack

namespace EVC.Stack
open Cmd Function Polynomial
variable {α : Type} {E : Env α}

def Env.more (E : Env α) : Env (α × Word) where
  size x := E.size x.1 + x.2.length
  names := Option E.names
  value i x := match i with
    | none => x.2
    | some j => E.value j x.1

theorem Prints.lift {f} (h : Prints E f) : Prints E.more (fun x => f x.1) := by
  obtain ⟨P,hP⟩ := h
  refine ⟨P,fun r o b lr nr ob => ?_⟩
  obtain ⟨p,hp⟩ := hP (fun i => r (some i)) o b (fun i => lr (some i))
    (fun i => nr (some i)) ob
  exact ⟨p,fun x s rd z => (hp x.1 s (fun i => rd (some i)) z).more
    (EVC.Machine.eval_le _ (Nat.le_add_right _ _))⟩

theorem arg (E : Env α) : Prints E.more (fun x => x.2) := by
  exact Prints.var E.more none X (by intro x; simp [Env.more])

def count (b : ℕ) (p : Cmd) := loop b filled (seq (pop b) p)

theorem run_count (b o : ℕ) (ob : o < b) (p : Cmd) (u : Word) (g : ℕ → Word)
    (d : ℕ) (H : Store → Prop)
    (ok : ∀ s w v, H s → H (put (put s b w) o v))
    (body : ∀ s w, H s → w.length < u.length →
      Run p (put s b w) (put (put s b w) o (g w.length ++ s o)) d) :
    ∀ (t : Word) (s : Store), H s → t.length ≤ u.length →
      Run (count b p) (put s b t) (put (put s b []) o ((List.range t.length).flatMap g ++ s o))
        ((3+d)*t.length+1) := by
  intro t
  induction t with
  | nil =>
    intro s _ _
    have h : put (put s b []) o (s o) = put s b [] := by
      rw [show s o = put s b [] o from (update_of_ne ob.ne _ _).symm]
      exact update_eq_self _ _
    simp only [List.length_nil,List.range_zero,List.flatMap_nil,List.nil_append,h,
      Nat.mul_zero,Nat.zero_add]
    exact Run.stop _ (by simp [put,filled])
  | cons a t ih =>
    intro s h len
    have sub : t.length < u.length := len
    have rp : Run (pop b) (put s b (a::t)) (put s b t) 1 := by
      simpa [put] using Run.pop (put s b (a::t)) b
    let v := g t.length ++ s o
    let S := put (put s b t) o v
    have rr := ih S (ok s t v h) sub.le
    have init : put S b t = S := by
      have eq : S b = t := by simp [S,put,ob.ne']
      exact (congrArg (put S b) eq.symm).trans (update_eq_self _ _)
    rw [init] at rr
    have r := Run.loop (f := filled) (i := b) (by simp [put,filled]) (rp.seq (body s t h sub)) rr
    have out : put (put S b []) o ((List.range t.length).flatMap g ++ S o) =
        put (put s b []) o ((List.range (a::t).length).flatMap g ++ s o) := by
      simp only [S,put,update_self,List.length_cons,List.range_succ,List.flatMap_append,
        List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
      rw [update_comm ob.ne,update_idem,update_idem]
    rw [out] at r
    exact r.more (by rw [List.length_cons,Nat.mul_succ]; omega)

theorem Prints.range {f : α → Word} {g : α → ℕ → Word} (hf : Prints E f)
    (hg : Prints E.more (fun x => g x.1 x.2.length)) :
    Prints E (fun x => (List.range (f x).length).flatMap (g x)) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  refine ⟨1+P+((C 3+Q.comp (X+P))*P+1),fun r o b lr nr ob => ?_⟩
  obtain ⟨p,hp⟩ := hP r b (b+1) (fun i => (lr i).trans (Nat.lt_succ_self _))
    (fun i => (lr i).ne) (Nat.lt_succ_self _)
  let r' : E.more.names → ℕ := fun i => Option.elim i b r
  have lr' : ∀ i, r' i < b+1 := by
    rintro (_|i)
    · exact Nat.lt_succ_self _
    · exact (lr i).trans (Nat.lt_succ_self _)
  have nr' : ∀ i, r' i ≠ o := by
    rintro (_|i)
    · exact ob.ne'
    · exact nr i
  obtain ⟨q,hq⟩ := hQ r' o (b+1) lr' nr' (ob.trans (Nat.lt_succ_self _))
  refine ⟨seq p (count b q),fun x s rd z => ?_⟩
  have zs := z b le_rfl
  have rp := hp x s rd (z.mono (Nat.le_succ _))
  rw [zs,List.append_nil] at rp
  have len := rp.grows b
  simp only [put,update_self,zs,List.length_nil,Nat.zero_add] at len
  let H := fun t => Reads E r x t ∧ Clear t (b+1)
  let D := Q.eval (E.size x + P.eval (E.size x))
  have ok : ∀ s w v, H s → H (put (put s b w) o v) := by
    intro t w v ht
    exact ⟨(ht.1.change (fun i => (lr i).ne) w).change nr v,
      (ht.2.put_of_lt (Nat.lt_succ_self _) _).put_of_lt (by omega) _⟩
  have body (t : Store) (w : Word) (ht : H t) (l : w.length < (f x).length) :
      Run q (put t b w) (put (put t b w) o (g x w.length ++ t o)) D := by
    have a : Reads E.more r' (x,w) (put t b w) := by
      rintro (_|i)
      · exact update_self _ _ _
      · exact (update_of_ne (lr i).ne _ _).trans (ht.1 i)
    have h := hq _ _ a (ht.2.put_of_lt (Nat.lt_succ_self _) _)
    rw [show put t b w o = t o from update_of_ne ob.ne _ _] at h
    exact h.more (EVC.Machine.eval_le Q (Nat.add_le_add_left (l.le.trans len) _))
  have rc := run_count b o ob q (f x) (g x) D H ok body _ s
    ⟨rd,z.mono (Nat.le_succ _)⟩ le_rfl
  rw [show put s b [] = s by rw [← zs]; exact update_eq_self _ _] at rc
  simp only [eval_add,eval_mul,eval_C,eval_comp,eval_X,eval_one]
  exact (rp.seq rc).more (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.mul_le_mul_left (3+D) len) 1) _)

def Num (E : Env α) (f : α → ℕ) : Prop :=
  ∃ w : α → Word, Prints E w ∧ ∀ x, (w x).length = f x

theorem Prints.len {f} (h : Prints E f) : Num E (fun x => (f x).length) :=
  ⟨f,h,fun _ => rfl⟩

theorem Num.const (E : Env α) (n : ℕ) : Num E (fun _ => n) :=
  ⟨_,Prints.const E (List.replicate n true),fun _ => List.length_replicate⟩

theorem Num.lift {f} (h : Num E f) : Num E.more (fun x => f x.1) := by
  obtain ⟨w,p,e⟩ := h
  exact ⟨_,p.lift,fun x => e x.1⟩

theorem Num.add {f g} (h : Num E f) (k : Num E g) : Num E (fun x => f x + g x) := by
  obtain ⟨w,p,e⟩ := h
  obtain ⟨v,q,d⟩ := k
  exact ⟨_,p.append q,fun x => by simp [e,d]⟩

theorem Num.range {f : α → ℕ} {g : α → ℕ → Word} (h : Num E f)
    (hg : Prints E.more (fun x => g x.1 x.2.length)) :
    Prints E (fun x => (List.range (f x)).flatMap (g x)) := by
  obtain ⟨w,p,e⟩ := h
  exact (p.range (g := g) hg).congr (by intro x; rw [e])

theorem Num.mul {f g} (h : Num E f) (k : Num E g) : Num E (fun x => f x * g x) := by
  obtain ⟨w,p,e⟩ := k
  refine ⟨_,h.range (g := fun x _ => w x) p.lift,fun x => ?_⟩
  have eq (n : ℕ) : ((List.range n).flatMap (fun _ => w x)).length = n * g x := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ,ih,e,Nat.succ_mul]
  exact eq _

theorem Num.pow {f} (h : Num E f) (n : ℕ) : Num E (fun x => (f x)^n) := by
  induction n with
  | zero => simpa using Num.const E 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem Num.eval {f} (h : Num E f) (P : Polynomial ℕ) : Num E (fun x => P.eval (f x)) := by
  induction P using Polynomial.induction_on' with
  | add p q a b => simpa only [eval_add] using a.add b
  | monomial i a => simpa only [eval_monomial] using (Num.const E a).mul (h.pow i)

end EVC.Stack

namespace EVC.Stack
open Cmd Function Polynomial
variable {α : Type} {E : Env α}

def trim (i j : ℕ) := loop i filled (seq (pop i) (pop j))

theorem run_trim (s : Store) (i j : ℕ) (d : i ≠ j) (v w : Word) :
    Run (trim i j) (put (put s i v) j w) (put (put s i []) j (w.drop v.length))
      (4*v.length+1) := by
  induction v generalizing w with
  | nil =>
    simp only [List.length_nil,List.drop_zero,Nat.mul_zero,Nat.zero_add]
    exact Run.stop _ (by simp [put,filled,d])
  | cons a v ih =>
    have p := Run.seq (Run.pop (put (put s i (a::v)) j w) i) (Run.pop _ j)
    simp only [put,update_of_ne d,update_of_ne d.symm,update_self,List.tail_cons] at p
    rw [update_comm d.symm,update_idem,update_idem] at p
    have r := Run.loop (f := filled) (i := i) (by simp [d,filled]) p (ih w.tail)
    have eq : w.tail.drop v.length = w.drop (a::v).length := by
      rw [← List.drop_one,List.drop_drop,List.length_cons,Nat.add_comm 1]
    rw [eq] at r
    exact r.more (by rw [List.length_cons,Nat.mul_succ]; omega)

theorem Num.drop {f g} (h : Num E f) (q : Prints E g) :
    Prints E (fun x => (g x).drop (f x)) := by
  obtain ⟨a,⟨P,hP⟩,e⟩ := h
  obtain ⟨Q,hQ⟩ := q
  refine ⟨C 5*P+C 11*Q+C 7,fun r o b lr nr ob => ?_⟩
  obtain ⟨p,hp⟩ := hP r b (b+1) (fun i => (lr i).trans (Nat.lt_succ_self _))
    (fun i => (lr i).ne) (Nat.lt_succ_self _)
  have ne : ∀ i, r i ≠ b+1 := fun i => ((lr i).trans (Nat.lt_succ_self _)).ne
  obtain ⟨u,hu⟩ := hQ r (b+1) (b+2) (fun i => by have := lr i; omega)
    ne (Nat.lt_succ_self _)
  refine ⟨seq p (seq u (seq (trim b (b+1)) (appendFrom (b+1) o b))),fun x s rd z => ?_⟩
  have a0 : put s b [] = s := by rw [← z b le_rfl]; exact update_eq_self _ _
  have a1 : put s (b+1) [] = s := by rw [← z (b+1) (by omega)]; exact update_eq_self _ _
  have rp := hp x s rd (z.mono (Nat.le_succ _))
  rw [z b le_rfl,List.append_nil] at rp
  have lp := rp.grows b
  simp only [put,update_self,z b le_rfl,List.length_nil,Nat.zero_add,e] at lp
  have u0 : put s b (a x) (b+1) = [] :=
    (update_of_ne (Nat.succ_ne_self _) _ _).trans (z _ (by omega))
  have ru := hu x _ (rd.change (fun i => (lr i).ne) (a x))
    ((z.mono (show b ≤ b+2 by omega)).put_of_lt (by omega) _)
  rw [u0,List.append_nil] at ru
  have lu := ru.grows (b+1)
  rw [u0,show put (put s b (a x)) (b+1) (g x) (b+1) = g x from update_self _ _ _] at lu
  have rt := run_trim s b (b+1) (Nat.lt_succ_self _).ne (a x) (g x)
  rw [e,a0] at rt
  let w := (g x).drop (f x)
  have ra := run_appendFrom (put s (b+1) w) (b+1) o b (by omega) (by omega) ob.ne
    ((update_of_ne (by omega : b ≠ b+1) _ _).trans (z b le_rfl))
  simp only [put,update_self,update_idem,update_of_ne (by omega : o ≠ b+1)] at ra
  unfold put at a1
  rw [a1] at ra
  rw [eval_add,eval_add,eval_mul,eval_mul,eval_C,eval_C,eval_C]
  refine (rp.seq (ru.seq (rt.seq ra))).more ?_
  have hlen : w.length ≤ (g x).length := by simp [w]
  simp only [List.length_nil] at lu
  omega

def Pred (E : Env α) (F : α → Prop) : Prop :=
  ∀ ⦃a b : α → Word⦄, Prints E a → Prints E b →
    ∀ d : ∀ x, Decidable (F x), Prints E (fun x => @ite Word (F x) (d x) (a x) (b x))

theorem Pred.cond {F a b} [d : DecidablePred F] (h : Pred E F) (u : Prints E a)
    (v : Prints E b) : Prints E (fun x => if F x then a x else b x) := h u v d

theorem Pred.congr {F G} (h : Pred E F) (e : ∀ x, F x ↔ G x) : Pred E G := by
  have eq : F = G := funext fun x => propext (e x)
  exact eq ▸ h

theorem Pred.const (E : Env α) (p : Prop) : Pred E (fun _ => p) := by
  intro a b ha hb d
  by_cases e : p
  · exact ha.congr (by intro x; simp [e])
  · exact hb.congr (by intro x; simp [e])

theorem Pred.neg {p} (h : Pred E p) : Pred E (fun x => ¬p x) := by
  classical
  intro a b u v d
  exact (h v u (fun x => Classical.propDecidable _)).congr (by intro x; simp)

theorem Pred.and {p q} (h : Pred E p) (j : Pred E q) : Pred E (fun x => p x ∧ q x) := by
  classical
  intro a b u v d
  exact (h (j u v (fun _ => Classical.propDecidable _)) v (fun _ => Classical.propDecidable _)).congr
    (by intro x; by_cases hp : p x <;> simp [hp])

theorem Pred.or {p q} (h : Pred E p) (j : Pred E q) : Pred E (fun x => p x ∨ q x) := by
  classical
  exact (h.neg.and j.neg).neg.congr (by intro x; tauto)

theorem Pred.imp {p q} (h : Pred E p) (j : Pred E q) : Pred E (fun x => p x → q x) :=
  (h.neg.or j).congr (by intro x; simp [imp_iff_not_or])

theorem Prints.peek {f} (h : Prints E f) (P : Option Bool → Prop) :
    Pred E (fun x => P (f x).head?) := by
  classical
  intro a b u v d
  exact (h.choose (fun x => decide (P x)) u v).congr (by intro x; simp)

theorem Num.le {f g} (h : Num E f) (k : Num E g) : Pred E (fun x => f x ≤ g x) := by
  obtain ⟨w,p,e⟩ := h
  refine ((k.drop p).peek (fun o => o = none)).congr ?_
  intro x
  simp [e]

theorem Num.lt {f g} (h : Num E f) (k : Num E g) : Pred E (fun x => f x < g x) :=
  (k.le h).neg.congr (by intro x; simp)

theorem Num.eq {f g} (h : Num E f) (k : Num E g) : Pred E (fun x => f x = g x) :=
  ((h.le k).and (k.le h)).congr (fun _ => le_antisymm_iff.symm)

theorem Num.sub {f g} (h : Num E f) (k : Num E g) : Num E (fun x => f x - g x) := by
  obtain ⟨w,p,e⟩ := h
  exact ⟨_,k.drop p,fun x => by simp [e]⟩

theorem Prints.inspect {w n} (h : Prints E w) (i : Num E n) (P : Option Bool → Prop) :
    Pred E (fun x => P ((w x)[n x]?)) := by
  refine ((i.drop h).peek P).congr ?_
  intro x
  simp [List.head?_eq_getElem?]

theorem Pred.lift {p} (h : Pred E p) : Pred E.more (fun x => p x.1) := by
  classical
  have f := h (Prints.const E [true]) (Prints.const E []) (fun _ => Classical.propDecidable _)
  refine (f.lift.peek (fun o => o = some true)).congr ?_
  intro x
  by_cases e : p x.1 <;> simp [e]

end EVC.Stack

namespace EVC.Stack
open Cmd Function Polynomial

def carry (i j : ℕ) := loop i marked (seq (pop i) (push j false))
def increment (i j : ℕ) := seq (carry i j) (seq (seq (pop i) (push i true)) (shift j i))

theorem bits_split (n : ℕ) :
    ∃ a ≤ n, ∃ w : Word, marked w.head? = false ∧
      n.bits = List.replicate a true ++ w ∧
      (n+1).bits = List.replicate a false ++ true :: w.tail := by
  induction n using Nat.binaryRec' with
  | zero => exact ⟨0,le_rfl,[],rfl,rfl,rfl⟩
  | bit b n nz ih =>
    cases b with
    | false =>
      refine ⟨0,Nat.zero_le _,false::n.bits,rfl,Nat.bits_append_bit n false nz,?_⟩
      change (Nat.bit true n).bits = true :: n.bits
      exact Nat.bits_append_bit n true (fun _ => rfl)
    | true =>
      obtain ⟨a,ha,w,z,e,f⟩ := ih
      refine ⟨a+1,by simp only [Nat.bit_true]; omega,w,z,?_,?_⟩
      · rw [Nat.bits_append_bit n true nz,e,List.replicate_succ,List.cons_append]
      · rw [show Nat.bit true n + 1 = Nat.bit false (n+1) by simp only [Nat.bit_true,Nat.bit_false]; omega,
          Nat.bits_append_bit _ _ (by simp),f,List.replicate_succ,List.cons_append]

theorem bits_le (n : ℕ) : n.bits.length ≤ n := by
  induction n using Nat.binaryRec' with
  | zero => exact le_rfl
  | bit b n nz ih =>
    rw [Nat.bits_append_bit n b nz,List.length_cons]
    cases b
    · have : n ≠ 0 := by intro h; cases nz h
      simp only [Nat.bit_false]; omega
    · simp only [Nat.bit_true]; omega

theorem run_carry (s : Store) (i j : ℕ) (d : i ≠ j) (a : ℕ) (w u : Word)
    (z : marked w.head? = false) :
    Run (carry i j) (put (put s i (List.replicate a true ++ w)) j u)
      (put (put s i w) j (List.replicate a false ++ u)) (4*a+1) := by
  induction a generalizing u with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add,List.replicate_zero,List.nil_append]
    exact Run.stop _ (by simp [z,d,put])
  | succ a ih =>
    rw [List.replicate_succ,List.cons_append]
    let v := List.replicate a true ++ w
    have p := Run.seq (Run.pop (put (put s i (true::v)) j u) i) (Run.push _ j false)
    simp only [put,update_of_ne d,update_of_ne d.symm,update_self,List.tail_cons] at p
    rw [update_comm d.symm,update_idem,update_idem] at p
    have r := Run.loop (f := marked) (i := i) (by simp [d,marked]) p (ih (false :: u))
    have h : List.replicate a false ++ false::u = List.replicate (a+1) false ++ u := by
      rw [List.replicate_add,List.append_assoc]
      rfl
    rw [h] at r
    exact r.more (by rw [Nat.mul_succ]; omega)

theorem run_increment (s : Store) (i j : ℕ) (d : i ≠ j) (z : s j = []) (n : ℕ) :
    Run (increment i j) (put s i n.bits) (put s i (n+1).bits) (9*n+7) := by
  obtain ⟨a,ha,w,h,old,new⟩ := bits_split n
  have start : put (put s i n.bits) j [] = put s i n.bits := by
    have eq : put s i n.bits j = [] := (update_of_ne d.symm _ _).trans z
    exact (congrArg (put (put s i n.bits) j) eq.symm).trans (update_eq_self _ _)
  have r := run_carry s i j d a w [] h
  rw [← old,start,List.append_nil] at r
  let t := List.replicate a false
  have p := Run.seq (Run.pop (put (put s i w) j t) i) (Run.push _ i true)
  simp only [put,update_self,update_idem,update_of_ne d] at p
  rw [update_comm d.symm,update_idem] at p
  have q := run_shift (put (put s i (true::w.tail)) j t) j i d.symm
  simp only [put,t,update_of_ne d,update_self,update_idem,List.reverse_replicate,
    List.length_replicate] at q
  have hj : update (update s i (true :: w.tail)) j [] = update s i (true :: w.tail) := by
    rw [update_comm d,← z,update_eq_self]
  rw [hj,update_idem,← new] at q
  exact (r.seq (p.seq q)).more (by omega)

def binary (i j k : ℕ) := count i (increment j k)

theorem run_binary (s : Store) (i j k : ℕ) (d : i ≠ j) (e : i ≠ k) (f : j ≠ k)
    (z : s k = []) (N : ℕ) (u : Word) (n : ℕ) (b : n+u.length ≤ N) :
    Run (binary i j k) (put (put s i u) j n.bits)
      (put (put s i []) j (n+u.length).bits) ((9*N+10)*u.length+1) := by
  induction u generalizing n with
  | nil =>
    simp only [List.length_nil,Nat.add_zero,Nat.mul_zero,Nat.zero_add]
    exact Run.stop _ (by simp [d,put,filled])
  | cons a u ih =>
    simp only [List.length_cons] at b ⊢
    have p : Run (pop i) (put (put s i (a::u)) j n.bits) (put (put s i u) j n.bits) 1 := by
      have r := Run.pop (put (put s i (a::u)) j n.bits) i
      simp only [put,update_of_ne d,update_self,List.tail_cons] at r
      rw [update_comm d.symm,update_idem] at r
      exact r
    have q := run_increment (put s i u) j k f ((update_of_ne e.symm _ _).trans z) n
    have r := Run.loop (f := filled) (i := i) (by simp [put,d,filled]) (p.seq q)
      (ih (n+1) (by omega))
    rw [show n+1+u.length = n+(u.length+1) by omega] at r
    exact r.more (by rw [Nat.mul_succ]; omega)

theorem Num.bits {α : Type} {E : Env α} {f} (h : Num E f) :
    Prints E (fun x => (f x).bits) := by
  obtain ⟨a,⟨P,hP⟩,e⟩ := h
  refine ⟨1+P+(1+((C 9*P+C 10)*P+1)+(C 10*P+C 3)),fun r o b lr nr ob => ?_⟩
  obtain ⟨p,hp⟩ := hP r b (b+1) (fun i => (lr i).trans (Nat.lt_succ_self _))
    (fun i => (lr i).ne) (Nat.lt_succ_self _)
  refine ⟨seq p (seq (binary b (b+1) (b+2)) (appendFrom (b+1) o b)),fun x s rd z => ?_⟩
  have a0 : put s b [] = s := by rw [← z b le_rfl]; exact update_eq_self _ _
  have a1 : update s (b+1) [] = s := by rw [← z (b+1) (by omega)]; exact update_eq_self _ _
  have rp := hp x s rd (z.mono (Nat.le_succ _))
  rw [z b le_rfl,List.append_nil] at rp
  have lp := rp.grows b
  simp only [put,update_self,z b le_rfl,List.length_nil,Nat.zero_add] at lp
  have ru := run_binary s b (b+1) (b+2) (by omega) (by omega) (by omega)
    (z _ (by omega)) (P.eval (E.size x)) (a x) 0 (by omega)
  have u0 : put (put s b (a x)) (b+1) (Nat.bits 0) = put s b (a x) := by
    change put _ _ [] = _
    simp only [put]
    rw [update_comm (by omega : b ≠ b+1),a1]
  rw [u0,Nat.zero_add,a0] at ru
  have ra := run_appendFrom (put s (b+1) (a x).length.bits) (b+1) o b (by omega) (by omega)
    ob.ne ((update_of_ne (by omega : b ≠ b+1) _ _).trans (z b le_rfl))
  simp only [put,update_self,update_idem,update_of_ne (by omega : o ≠ b+1)] at ra
  rw [a1] at ra
  simp only [eval_add,eval_mul,eval_C,eval_one]
  rw [← e x]
  refine (rp.seq (ru.seq ra)).more (Nat.add_le_add_left (Nat.add_le_add
    (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ lp) _) _)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ ((bits_le _).trans lp)) _)) _)

end EVC.Stack

/-
2. From verifiers to pair tests

Use finite control microsteps and three-column windows to check the verifier on a
rectangular tableau. Its top row includes an existentially chosen bounded certificate.
-/

namespace EVC.Machine
open Turing TM2 TM2.Stmt

section
variable {K : Type} {Γ : K → Type} {Λ σ : Type}

abbrev Tape {K : Type} (Γ : K → Type) := ∀ k, List (Γ k)
abbrev Column {K : Type} (Γ : K → Type) := ∀ k, Option (Γ k)

def column (S : Tape Γ) (i : ℕ) : Column Γ := fun k => (S k)[i]?

structure Frame {K : Type} (Γ : K → Type) (Λ σ : Type) where
  instr : Stmt Γ Λ σ
  reg : σ
  tape : Tape Γ

def duration : Stmt Γ Λ σ → ℕ
  | push _ _ q | pop _ _ q | peek _ _ q | load _ q => duration q + 1
  | branch _ p q => max (duration p) (duration q) + 1
  | goto _ | halt => 1

variable (M : Λ → Stmt Γ Λ σ)

def command (s : σ) (top : Column Γ) : Stmt Γ Λ σ → Stmt Γ Λ σ × σ
  | push _ _ q => (q,s)
  | pop k f q | peek k f q => (q,f s (top k))
  | load f q => (q,f s)
  | branch f p q => (cond (f s) p q,s)
  | goto f => (M (f s),s)
  | halt => (halt,s)

def unpack (c : Cfg Γ Λ σ) : Frame Γ Λ σ :=
  ⟨(c.l.map M).getD halt, c.var, c.stk⟩

variable [DecidableEq K]

def writeTape (s : σ) (S : Tape Γ) : Stmt Γ Λ σ → Tape Γ
  | push k f _ => Function.update S k (f s :: S k)
  | pop k _ _ => Function.update S k (S k).tail
  | _ => S

def tick (c : Frame Γ Λ σ) : Frame Γ Λ σ :=
  let xy := command M c.reg (column c.tape 0) c.instr
  ⟨xy.1,xy.2,writeTape c.reg c.tape c.instr⟩

theorem one_command (q : Stmt Γ Λ σ) (s : σ) (S : Tape Γ) :
    ∃ m ≤ duration q, (tick M)^[m] ⟨q,s,S⟩ = unpack M (stepAux q s S) := by
  induction q generalizing s S with
  | push k f q ih =>
    obtain ⟨m,b,h⟩ := ih s (Function.update S k (f s :: S k))
    exact ⟨m+1,Nat.succ_le_succ b,by rw [Function.iterate_succ_apply]; exact h⟩
  | peek k f q ih =>
    obtain ⟨m,b,h⟩ := ih (f s (S k)[0]?) S
    refine ⟨m+1,Nat.succ_le_succ b,?_⟩
    rw [Function.iterate_succ_apply, stepAux, List.head?_eq_getElem?]
    exact h
  | pop k f q ih =>
    obtain ⟨m,b,h⟩ := ih (f s (S k)[0]?) (Function.update S k (S k).tail)
    refine ⟨m+1,Nat.succ_le_succ b,?_⟩
    rw [Function.iterate_succ_apply,stepAux, List.head?_eq_getElem?]
    exact h
  | load f q ih =>
    obtain ⟨m,b,h⟩ := ih (f s) S
    exact ⟨m+1,Nat.succ_le_succ b,by rw [Function.iterate_succ_apply]; exact h⟩
  | branch f p q hp hq =>
    rw [duration,stepAux]
    cases e : f s
    · obtain ⟨m,b,h⟩ := hq s S
      refine ⟨m+1,by omega,?_⟩
      rw [Function.iterate_succ_apply]
      simp only [tick,command,writeTape,e,cond_false] at *
      exact h
    · obtain ⟨m,b,h⟩ := hp s S
      refine ⟨m+1,by omega,?_⟩
      rw [Function.iterate_succ_apply]
      simp only [tick,command,writeTape,e,cond_true] at *
      exact h
  | goto _ | halt => exact ⟨1,le_rfl,rfl⟩

theorem tick_halt (s : σ) (S : Tape Γ) :
    tick M ⟨halt,s,S⟩ = ⟨halt,s,S⟩ := rfl

def Fits (S : Tape Γ) (w : ℕ) := ∀ k, (S k).length ≤ w

theorem grows_one (c : Frame Γ Λ σ) {w : ℕ} (h : Fits c.tape w) :
    Fits (tick M c).tape (w+1) := by
  intro i
  have hi := h i
  rcases c with ⟨q,s,T⟩
  change (T i).length ≤ w at hi
  change ((writeTape s T q) i).length ≤ w+1
  cases q with
  | push k f p =>
    by_cases z : i = k
    · subst i; simpa [writeTape] using hi
    · rw [writeTape,Function.update_of_ne z]; omega
  | pop k f p =>
    by_cases z : i = k
    · subst i; simp [writeTape]; omega
    · rw [writeTape,Function.update_of_ne z]; omega
  | _ => simpa only [writeTape] using Nat.le_succ_of_le hi

theorem grows (c : Frame Γ Λ σ) {w : ℕ} (h : Fits c.tape w) (n : ℕ) :
    Fits ((tick M)^[n] c).tape (w+n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact grows_one M _ ih
end

def factor (t : FinTM2) : ℕ :=
  let _ := t.ΛFin
  Finset.univ.sup fun l => duration (t.m l)

theorem many_commands (t : FinTM2) (n : ℕ) (c d : t.Cfg)
    (h : (flip bind t.step)^[n] (some c) = some d) :
    ∃ m ≤ n * factor t, (tick t.m)^[m] (unpack t.m c) = unpack t.m d := by
  induction n generalizing c with
  | zero =>
    have e : c = d := Option.some.inj h
    exact ⟨0,Nat.zero_le _,by rw [e]; rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    rcases c with ⟨_ | l,s,S⟩
    · change (flip bind t.step)^[n] none = some d at h
      rw [dead] at h; cases h
    obtain ⟨b,hb,eb⟩ := ih (stepAux (t.m l) s S) h
    obtain ⟨a,ha,ea⟩ := one_command t.m (t.m l) s S
    let _ := t.ΛFin
    have le : duration (t.m l) ≤ factor t :=
      Finset.le_sup (f := fun i => duration (t.m i)) (Finset.mem_univ l)
    refine ⟨b+a,by rw [Nat.succ_mul]; omega,?_⟩
    change (tick t.m)^[b+a] ⟨t.m l,s,S⟩ = _
    rw [Function.iterate_add_apply,ea,eb]

theorem pad_run (t : FinTM2) (u : List (t.Γ t.k₀)) (v : List (t.Γ t.k₁))
    {m n : ℕ} (h : TM2OutputsInTime t u (some v) m) (b : m * factor t ≤ n) :
    (tick t.m)^[n] (unpack t.m (initList t u)) = unpack t.m (haltList t v) := by
  obtain ⟨a,ha,ra⟩ := many_commands t h.steps (initList t u) (haltList t v)
    h.evals_in_steps
  have le := ha.trans ((Nat.mul_le_mul_right (factor t) h.steps_le_m).trans b)
  rw [← Nat.sub_add_cancel le,Function.iterate_add_apply,ra]
  exact Function.iterate_fixed (tick_halt t.m _ _) _

end EVC.Machine

namespace EVC.Machine
open Turing TM2 TM2.Stmt

section
variable {K : Type} {Γ : K → Type} {Λ σ : Type}

def before (S : Tape Γ) : ℕ → Option (Column Γ)
  | 0 => none
  | j+1 => some (column S j)

def emptyColumn {K : Type} (Γ : K → Type) : Column Γ := fun _ => none

theorem column_eq_empty {S : Tape Γ} {w i : ℕ} (b : Fits S w) (h : w ≤ i) :
    column S i = emptyColumn Γ := by
  funext k
  exact List.getElem?_eq_none ((b k).trans h)

variable [DecidableEq K]

def writeCell (s : σ) (l : Option (Column Γ)) (v r : Column Γ) :
    Stmt Γ Λ σ → Column Γ
  | push k f _ =>
    Function.update v k (l.elim (some (f s)) (fun a => a k))
  | pop k _ _ => Function.update v k (r k)
  | _ => v

theorem writeCell_eq (q : Stmt Γ Λ σ) (s : σ) (S : Tape Γ) (i : ℕ) :
    writeCell s (before S i) (column S i) (column S (i+1)) q =
    column (writeTape s S q) i := by
  funext j
  cases q with
  | push k f p =>
    by_cases e : j = k
    · subst j; cases i <;> simp [writeCell,column,writeTape,before]
    · simp [writeCell,column,writeTape,e]
  | pop k f p =>
    by_cases e : j = k
    · subst j; simp [writeCell,column,writeTape]
    · simp [writeCell,column,writeTape,e]
  | _ => rfl
end

open scoped Classical in
noncomputable def codebook (t : FinTM2) : Finset (Stmt t.Γ t.Λ t.σ) :=
  let _ := t.ΛFin
  insert halt (Finset.univ.biUnion (fun l => stmts₁ (t.m l)))

theorem main_mem (t : FinTM2) (l : t.Λ) : t.m l ∈ codebook t := by
  classical
  let _ := t.ΛFin
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,stmts₁_self⟩)

theorem sub_mem (t : FinTM2) {p q : Stmt t.Γ t.Λ t.σ}
    (hq : q ∈ codebook t) (h : p ∈ stmts₁ q) : p ∈ codebook t := by
  classical
  let _ := t.ΛFin
  unfold codebook at *
  rcases Finset.mem_insert.mp hq with rfl | hq
  · have hp : p = halt := Finset.mem_singleton.mp h
    subst p; exact Finset.mem_insert_self _ _
  · obtain ⟨l,hl,hs⟩ := Finset.mem_biUnion.mp hq
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨l,hl,stmts₁_trans hs h⟩)

theorem tick_mem (t : FinTM2) (c : Frame t.Γ t.Λ t.σ) (h : c.instr ∈ codebook t) :
    (tick t.m c).instr ∈ codebook t := by
  classical
  rcases c with ⟨q,s,S⟩
  change q ∈ codebook t at h
  change (command t.m s (column S 0) q).1 ∈ codebook t
  cases q with
  | push _ _ p | pop _ _ p | peek _ _ p | load _ p =>
    exact sub_mem t h (Finset.mem_insert_of_mem stmts₁_self)
  | branch f p q =>
    apply sub_mem t h
    rw [command,stmts₁]
    cases f s
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ stmts₁_self)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ stmts₁_self)
  | goto f => exact main_mem t (f s)
  | halt => exact h

structure Window (t : FinTM2) where
  cmd : Stmt t.Γ t.Λ t.σ × t.σ
  top : Column t.Γ
  prev : Option (Column t.Γ)
  now : Column t.Γ
  after : Column t.Γ

def Tile (t : FinTM2) := {z : Window t // z.cmd.1 ∈ codebook t}

theorem finite_tile (t : FinTM2) (fin : ∀ k, Finite (t.Γ k)) : Finite (Tile t) := by
  let _ := t.kFin
  let _ := t.σFin
  let _ : ∀ k, Finite (t.Γ k) := fin
  let f : Tile t → ↥(codebook t) × t.σ × Column t.Γ × Option (Column t.Γ) ×
      Column t.Γ × Column t.Γ :=
    fun z => (⟨z.val.cmd.1,z.property⟩,z.val.cmd.2,z.val.top,z.val.prev,z.val.now,z.val.after)
  apply Finite.of_injective f
  rintro ⟨⟨⟨a,s⟩,b,c,d,e⟩,h⟩ ⟨⟨⟨a',s'⟩,b',c',d',e'⟩,h'⟩
  simp [f]
  rintro rfl rfl rfl rfl rfl rfl
  rfl

end EVC.Machine

namespace EVC.Machine
open Turing TM2 TM2.Stmt
open OMA.S_arxiv_2504_04897

structure Rules where
  color : Type
  finite : Finite color
  left : color → Prop
  right : color → Prop
  across : color → color → Prop
  down : color → color → Prop
  start : Option Bool → color → Prop
  stop : Option Bool → color → Prop

def Row (r : Rules) (w : ℕ) (a : ℕ → r.color) : Prop :=
  r.left (a 0) ∧ r.right (a w) ∧ ∀ j < w, r.across (a j) (a (j+1))

def Rect (r : Rules) (w h : ℕ) (u v : List Bool) : Prop :=
  ∃ a : ℕ → ℕ → r.color,
    (∀ i ≤ h, Row r w (a i)) ∧
    (∀ i < h, ∀ j ≤ w, r.down (a i j) (a (i+1) j)) ∧
    (∀ j ≤ w, r.start u[j]? (a 0 j)) ∧
    (∀ j ≤ w, r.stop v[j]? (a h j))

variable (t : FinTM2)

def draw (c : Frame t.Γ t.Λ t.σ) (i : ℕ) : Window t :=
  ⟨(c.instr,c.reg), column c.tape 0, before c.tape i, column c.tape i, column c.tape (i+1)⟩

def horizontal (a b : Window t) : Prop :=
  a.cmd = b.cmd ∧ a.top = b.top ∧ b.prev = some a.now ∧ a.after = b.now

def vertical (a b : Window t) : Prop :=
  b.cmd = command t.m a.cmd.2 a.top a.cmd.1 ∧
  b.now = writeCell a.cmd.2 a.prev a.now a.after a.cmd.1

def coded (k : t.K) (e : t.Γ k ≃ Bool) (b : Option Bool) : Column t.Γ :=
  Function.update (emptyColumn t.Γ) k (b.map e.symm)

variable (fin : ∀ k, Finite (t.Γ k)) (input : t.Γ t.k₀ ≃ Bool) (output : t.Γ t.k₁ ≃ Bool)

def system : Rules where
  color := Tile t
  finite := finite_tile t fin
  left a := a.val.prev = none ∧ a.val.top = a.val.now
  right a := a.val.after = emptyColumn t.Γ
  across a b := horizontal t a.val b.val
  down a b := vertical t a.val b.val
  start b a := a.val.cmd = (t.m t.main,t.initialState) ∧ a.val.now = coded t t.k₀ input b
  stop b a := a.val.cmd = (halt,t.initialState) ∧ a.val.now = coded t t.k₁ output b

theorem painted (c : Frame t.Γ t.Λ t.σ) (i : ℕ) :
    vertical t (draw t c i) (draw t (tick t.m c) i) :=
  ⟨rfl,(writeCell_eq c.instr c.reg c.tape i).symm⟩

theorem shape {w : ℕ} {c : Frame t.Γ t.Λ t.σ} (fit : Fits c.tape (w+1))
    {a : ℕ → Tile t} (ha : ∀ j ≤ w, (a j).val = draw t c j) :
    Row (system t fin input output) w a := by
  change ((a 0).val.prev = none ∧ (a 0).val.top = (a 0).val.now) ∧
    (a w).val.after = emptyColumn t.Γ ∧
    ∀ j < w, horizontal t (a j).val (a (j+1)).val
  rw [ha 0 (Nat.zero_le _),ha w le_rfl]
  refine ⟨⟨rfl,rfl⟩,column_eq_empty fit le_rfl,?_⟩
  intro j hj
  rw [ha j (by omega),ha (j+1) hj]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem exact_row {w : ℕ} (c : Frame t.Γ t.Λ t.σ) (fit : Fits c.tape (w+1))
    (a : ℕ → Tile t) (row : Row (system t fin input output) w a)
    (main : ∀ j ≤ w, (a j).val.cmd = (c.instr,c.reg) ∧ (a j).val.now = column c.tape j) :
    ∀ j ≤ w, (a j).val = draw t c j := by
  have l : (a 0).val.prev = none ∧ (a 0).val.top = (a 0).val.now := row.1
  have r : (a w).val.after = emptyColumn t.Γ := row.2.1
  have h : ∀ j < w, horizontal t (a j).val (a (j+1)).val := row.2.2
  have z : ∀ j ≤ w, (a j).val.top = column c.tape 0 := by
    intro j
    induction j with
    | zero => exact fun hj => l.2.trans (main _ hj).2
    | succ j ih => intro hj; exact (h j hj).2.1.symm.trans (ih (by omega))
  intro j hj
  have b : (a j).val.prev = before c.tape j := by
    cases j with
    | zero => exact l.1
    | succ j => exact (h j hj).2.2.1.trans (congrArg some (main j (by omega)).2)
  have f : (a j).val.after = column c.tape (j+1) := by
    rcases lt_or_eq_of_le hj with jt | rfl
    · exact (h j jt).2.2.2.trans (main (j+1) jt).2
    · exact r.trans (column_eq_empty fit le_rfl).symm
  have hd := main j hj
  have ht := z j hj
  change (a j).val = Window.mk _ _ _ _ _
  rw [← hd.1,← ht,← b,← hd.2,← f]

theorem column_single (k : t.K) (e : t.Γ k ≃ Bool) (v : List Bool) (j : ℕ) :
    column (Function.update (fun i => ([] : List (t.Γ i))) k (v.map e.invFun)) j =
      coded t k e v[j]? := by
  funext i
  by_cases h : i = k
  · subst i; simp [column,coded,Equiv.invFun_as_coe]
  · simp [column,coded,h,emptyColumn]

theorem start_grid (v : List Bool) (j : ℕ) :
    column (initList t (v.map input.invFun)).stk j = coded t t.k₀ input v[j]? := by
  rw [init_single]
  exact column_single t _ input v j

theorem end_grid (v : List Bool) (j : ℕ) :
    column (haltList t (v.map output.invFun)).stk j = coded t t.k₁ output v[j]? := by
  rw [halt_single]
  exact column_single t _ output v j

end EVC.Machine

namespace EVC.Machine
open Turing TM2 TM2.Stmt
open OMA.S_arxiv_2504_04897 Polynomial

section
variable (t : FinTM2) (fin : ∀ k, Finite (t.Γ k))
    (input : t.Γ t.k₀ ≃ Bool) (output : t.Γ t.k₁ ≃ Bool)

def moment (v : List Bool) (i : ℕ) :=
  (tick t.m)^[i] (unpack t.m (initList t (v.map input.invFun)))

theorem moment_succ (v : List Bool) (i : ℕ) :
    moment t input v (i+1) = tick t.m (moment t input v i) :=
  Function.iterate_succ_apply' _ _ _

theorem moment_mem (v : List Bool) (i : ℕ) :
    (moment t input v i).instr ∈ codebook t := by
  induction i with
  | zero => exact main_mem t t.main
  | succ i ih => rw [moment_succ]; exact tick_mem t _ ih

theorem moment_size (v : List Bool) (i : ℕ) :
    Fits (moment t input v i).tape (v.length+i) := by
  apply grows
  change Fits (initList t (v.map input.invFun)).stk _
  rw [init_single]
  intro j
  by_cases h : j = t.k₀
  · subst j; simp
  · simp [h]

theorem unique_grid {w h : ℕ} (u : List Bool) (wide : u.length+h ≤ w+1)
    (a : ℕ → ℕ → Tile t)
    (rows : ∀ i ≤ h, Row (system t fin input output) w (a i))
    (links : ∀ i < h, ∀ j ≤ w, vertical t (a i j).val (a (i+1) j).val)
    (start : ∀ j ≤ w, (system t fin input output).start u[j]? (a 0 j)) :
    ∀ i ≤ h, ∀ j ≤ w, (a i j).val = draw t (moment t input u i) j := by
  intro i
  induction i with
  | zero =>
    intro hi
    refine exact_row t fin input output _ (fun k =>
      (moment_size t input u 0 k).trans (by omega)) _ (rows _ hi) ?_
    intro j hj
    exact ⟨(start j hj).1,(start j hj).2.trans (start_grid t input u j).symm⟩
  | succ i ih =>
    intro hi
    refine exact_row t fin input output _ (fun k =>
      (moment_size t input u (i+1) k).trans (by omega)) _ (rows _ hi) ?_
    intro j hj
    have h0 := links i hi j hj
    rw [ih (by omega) j hj] at h0
    have next := painted t (moment t input u i) j
    rw [moment_succ]
    exact ⟨h0.1.trans next.1.symm, h0.2.trans next.2.symm⟩

theorem rect_iff {w h : ℕ} (u : List Bool) (b : Bool) (wide : u.length+h ≤ w+1)
    (done : moment t input u h = unpack t.m (haltList t ([b].map output.invFun))) :
    Rect (system t fin input output) w h u [true] ↔ b = true := by
  constructor
  · rintro ⟨a,rows,links,start,stop⟩
    have uniq := unique_grid t fin input output u wide a rows links start
    have cell := uniq h le_rfl 0 (Nat.zero_le _)
    have eq : ((a h 0) : Tile t).val.now = coded t t.k₁ output (some true) :=
      (stop 0 (Nat.zero_le _)).2
    rw [done] at cell
    rw [cell] at eq
    change column (haltList t ([b].map output.invFun)).stk 0 = _ at eq
    rw [end_grid] at eq
    have E := congrFun eq t.k₁
    simpa [coded] using E
  · rintro rfl
    let z (i j : ℕ) : Tile t :=
      ⟨draw t (moment t input u i) j, moment_mem t input u i⟩
    refine ⟨z,?_,?_,?_,?_⟩
    · intro i hi
      exact shape t fin input output (c := moment t input u i)
        (fun k => (moment_size t input u i k).trans (by omega)) (fun _ _ => rfl)
    · intro i _ j _
      change vertical t (draw t (moment t input u i) j) (draw t (moment t input u (i+1)) j)
      rw [moment_succ]
      exact painted _ _ _
    · intro j _
      exact ⟨rfl,start_grid t input u j⟩
    · intro j _
      change (draw t (moment t input u h) j).cmd = (halt,t.initialState) ∧
        (draw t (moment t input u h) j).now = coded t t.k₁ output [true][j]?
      rw [done]
      exact ⟨rfl,end_grid t output [true] j⟩

end

def GridLanguage (r : Rules) (w h B : Polynomial ℕ) (x : List Bool) : Prop :=
  ∃ c : List Bool, c.length ≤ B.eval x.length ∧
    Rect r (w.eval x.length) (h.eval x.length) (encodePair (x,c)) [true]

theorem pair_length (u v : List Bool) :
    (encodePair (u,v)).length = 2 * u.length + 1 + v.length := by
  have p : (u.flatMap fun b => [true,b]).length = 2 * u.length := by
    induction u with
    | nil => rfl
    | cons a u h =>
      rw [List.flatMap_cons,List.length_append,h,List.length_cons]
      simp only [List.length_cons,List.length_nil]
      omega
  simp only [encodePair,List.length_append,p,List.length_cons]
  omega

theorem grid_of_np {L : List Bool → Prop} (np : InNP L) :
    ∃ (r : Rules) (w h B : Polynomial ℕ), ∀ x, L x ↔ GridLanguage r w h B x := by
  obtain ⟨f,B,⟨M,hM⟩,spec⟩ := np
  let r := system M.tm hM M.inputAlphabet M.outputAlphabet
  let a : Polynomial ℕ := C 2 * X + 1 + B
  let h := M.time.comp a * C (factor M.tm)
  let w := a + h
  refine ⟨r,w,h,B,fun x => ?_⟩
  rw [spec]
  apply exists_congr
  intro c
  apply and_congr_right
  intro hc
  have pair : (encodePair (x,c)).length ≤ a.eval x.length := by
    simp only [a,eval_add,eval_mul,eval_C,eval_X,eval_one,pair_length]
    omega
  refine (rect_iff M.tm hM M.inputAlphabet M.outputAlphabet
    (encodePair (x,c)) (f (x,c)) ?_ ?_).symm
  · rw [show w = a+h from rfl,eval_add]
    omega
  · apply pad_run M.tm _ _ (M.outputsFun (x,c))
    simp only [h,eval_mul,eval_comp,eval_C]
    exact Nat.mul_le_mul_right _ (eval_le M.time pair)

end EVC.Machine

/-
Print a graph by enumerating pairs of labels. Only evaluating a single matrix entry
and computing the two numerical parameters will be required of the construction.
-/

namespace EVC.Stack
open Cmd Function Polynomial OMA.S_arxiv_2504_04897
variable {α : Type} {E : Env α}

theorem Pred.bit {p} (h : Pred E p) [d : DecidablePred p] :
    Prints E (fun x => [decide (p x)]) := by
  refine (h.cond (Prints.const E [true]) (Prints.const E [false])).congr ?_
  intro x
  by_cases e : p x <;> simp [e]

theorem Num.some_lt {n : α → ℕ} {p : α → ℕ → Prop} (hn : Num E n)
    (hp : Pred E.more (fun x => p x.1 x.2.length)) : Pred E (fun x => ∃ i < n x, p x i) := by
  classical
  have h := hn.range (g := fun x i => if p x i then [true] else [])
    (hp.cond (Prints.const E.more [true]) (Prints.const E.more []))
  refine (h.peek (fun t => t ≠ none)).congr ?_
  intro x
  rw [Ne, List.head?_eq_none_iff,List.flatMap_eq_nil_iff]
  simp

theorem Num.replicate {n} (h : Num E n) (b : Bool) :
    Prints E (fun x => List.replicate (n x) b) := by
  refine (h.range (g := fun _ _ => [b]) (Prints.const E.more [b])).congr ?_
  intro x
  rw [← List.map_eq_flatMap]
  simp

theorem range_val (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem
  · simp
  · intro i h k; simp

def Addressable (F : Word → CoverInstance) : Prop :=
  Num input (fun x => (F x).vertexCount) ∧
  Num input (fun x => (F x).guardBudget) ∧
  ∃ p : Word → ℕ → ℕ → Prop,
    Pred input.more.more (fun x => p x.1.1 x.1.2.length x.2.length) ∧
    ∀ x (i j : Fin (F x).vertexCount), p x i.val j.val ↔ (F x).graph.Adj i j

theorem Addressable.poly {F : Word → CoverInstance} (h : Addressable F) :
    Polytime id encodeInstance F := by
  classical
  obtain ⟨n,k,p,a,e⟩ := h
  have r := n.lift.range (g := fun x j => [decide (p x.1 x.2.length j)]) a.bit
  have m := n.range (g := fun x i => (List.range (F x).vertexCount).flatMap
    fun j => [decide (p x i j)]) r
  apply Prints.poly
  refine ((((n.replicate true).append (Prints.const input [false])).append m).append k.bits).congr ?_
  intro x
  simp only [encodeInstance,range_val,List.flatMap_map]
  congr 2
  apply List.flatMap_congr
  intro i _
  rw [List.map_eq_flatMap]
  apply List.flatMap_congr
  intro j _
  simp [e]

theorem hard_of_addressable (valid yes : CoverInstance → Prop)
    (construction : ∀ L, InNP L → ∃ F, Addressable F ∧
      ∀ x, valid (F x) ∧ (L x ↔ yes (F x))) :
    NPHardOn encodeInstance valid yes := by
  intro L h
  obtain ⟨F,p,e⟩ := construction L h
  exact ⟨F,p.poly,e⟩

end EVC.Stack

namespace EVC.Stack
open Function Polynomial
variable {α : Type} {E : Env α}

theorem Num.congr {f g} (h : Num E f) (e : ∀ x, f x = g x) : Num E g :=
  (funext e : f = g) ▸ h

theorem tally (n m : ℕ) :
    ((List.range m).flatMap (fun i => if i+1 ≤ n then [true] else [])).length = min m n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append,ih,List.flatMap_singleton]
    split <;> simp only [List.length_nil,List.length_cons] <;> omega

theorem Num.div {f g} (h : Num E f) (k : Num E g) (pos : ∀ x, 0 < g x) :
    Num E (fun x => f x / g x) := by
  let body := fun x i => if (i+1)*g x ≤ f x then [true] else []
  have a := (((arg E).len.add (Num.const _ 1)).mul k.lift).le h.lift
  have p : Prints E.more (fun t => body t.1 t.2.length) :=
    a.cond (Prints.const _ [true]) (Prints.const _ [])
  refine ⟨_,h.range (g := body) p,fun x => ?_⟩
  have e (i : ℕ) : body x i = if i+1 ≤ f x / g x then [true] else [] := by
    simp only [body,Nat.le_div_iff_mul_le (pos x)]
  rw [show body x = _ from funext e,tally,min_eq_right (Nat.div_le_self _ _)]

theorem Num.mod {f g} (h : Num E f) (k : Num E g) (pos : ∀ x, 0 < g x) :
    Num E (fun x => f x % g x) := by
  refine (h.sub (k.mul (h.div k pos))).congr ?_
  intro x
  have := Nat.mod_add_div (f x) (g x)
  omega

theorem Pred.finite {T : Type} [Finite T] {p : α → T → Prop}
    (h : ∀ a, Pred E (fun x => p x a)) : Pred E (fun x => ∃ a, p x a) := by
  classical
  let _ := Fintype.ofFinite T
  have go (U : Finset T) : Pred E (fun x => ∃ a ∈ U, p x a) := by
    induction U using Finset.induction_on with
    | empty => exact (Pred.const _ False).congr (by intro; simp)
    | @insert a t _ ih => exact ((h a).or ih).congr (by intro; simp)
  exact (go Finset.univ).congr (by intro; simp)

theorem indexed_word (x : Word) (g : Bool → Word) :
    (List.range x.length).flatMap (fun i => g (x[i]?.getD false)) = x.flatMap g := by
  have e : (List.range x.length).map (fun i => x[i]?.getD false) = x := by
    apply List.ext_getElem
    · simp
    · intro i h k
      simp [List.getElem?_eq_getElem k]
  have t := congrArg (List.flatMap g) e
  rw [List.flatMap_map] at t
  exact t

theorem Prints.substitute {u : α → Word} (h : Prints E u) (g : Bool → Word) :
    Prints E (fun x => (u x).flatMap g) := by
  let f := fun x (i : ℕ) => g ((u x)[i]?.getD false)
  have z := h.lift.inspect (arg E).len (fun o => o.getD false = true)
  have p : Prints E.more (fun t => f t.1 t.2.length) := by
    refine (z.cond (Prints.const _ (g true)) (Prints.const _ (g false))).congr ?_
    intro t
    unfold f
    cases ((u t.1)[t.2.length]?).getD false <;> rfl
  exact (h.len.range (g := f) p).congr (fun x => indexed_word (u x) g)

end EVC.Stack

namespace EVC.Conflict
variable {P A : Type}
abbrev Policy (P A : Type) := P → A → P → A → Prop

def Solves (r : Policy P A) : Prop := ∃ a : P → A, ∀ i j, r i (a i) j (a j)

end EVC.Conflict
namespace EVC.Layout
abbrev Table (A : Type) := ℕ → ℕ → A → ℕ → ℕ → A → Prop

end EVC.Layout

namespace EVC.Layout
open OMA.S_arxiv_2504_04897 EVC.Machine EVC.Stack EVC.Conflict

def lead (x : Word) : Word := x.flatMap (fun b => [true,b]) ++ [false]

theorem pair (x c : Word) : encodePair (x,c) = lead x ++ c := by
  simp [lead,encodePair]

theorem solid (v : Word) (i j : ℕ) (le : i ≤ j) (blank : v[i]? = none) :
    v[j]? = none := by
  exact List.getElem?_eq_none (le_trans (List.getElem?_eq_none_iff.mp blank) le)

theorem fill (B : ℕ) (f : ℕ → Option Bool)
    (endAt : ∀ i, B ≤ i → f i = none)
    (dense : ∀ i j, i ≤ j → f i = none → f j = none) :
    ∃ u : Word, u.length ≤ B ∧ ∀ i, u[i]? = f i := by
  induction B generalizing f with
  | zero => exact ⟨[],le_rfl,fun i => by rw [endAt i (Nat.zero_le _)]; simp⟩
  | succ B ih =>
    cases h : f 0 with
    | none => exact ⟨[],Nat.zero_le _,fun i => by rw [dense 0 i (Nat.zero_le _) h]; simp⟩
    | some b =>
      obtain ⟨v,l,e⟩ := ih (fun i => f (i+1)) (fun i hi => endAt _ (Nat.succ_le_succ hi))
        (fun i j le => dense _ _ (Nat.succ_le_succ le))
      refine ⟨b::v,Nat.succ_le_succ l,?_⟩
      rintro (_ | i)
      · exact h.symm
      · simpa using e i

theorem recover (v : Word) (B w : ℕ) (a : ℕ → Option Bool)
    (forced : ∀ j ≤ w, j < v.length → a j = v[j]?)
    (cutoff : ∀ j ≤ w, v.length+B ≤ j → a j = none)
    (dense : ∀ i j, i ≤ j → j ≤ w → a i = none → a j = none) :
    ∃ u : Word, u.length ≤ B ∧ ∀ j ≤ w, (v++u)[j]? = a j := by
  let f := fun i => if v.length+i ≤ w then a (v.length+i) else none
  have last : ∀ i, B ≤ i → f i = none := by
    intro i hi
    unfold f
    split
    · exact cutoff _ (by assumption) (by omega)
    · rfl
  have no : ∀ i j, i ≤ j → f i = none → f j = none := by
    intro i j h
    unfold f
    by_cases e : v.length+j ≤ w
    · rw [if_pos e,if_pos (by omega : v.length+i ≤ w)]
      exact dense _ _ (by omega) e
    · rw [if_neg e]
      exact fun _ => rfl
  obtain ⟨u,l,e⟩ := fill B f last no
  refine ⟨u,l,fun j hj => ?_⟩
  by_cases q : j < v.length
  · exact (List.getElem?_append_left q).trans (forced j hj q).symm
  rw [List.getElem?_append_right (by omega : v.length ≤ j),e]
  simp [f,Nat.add_sub_of_le (show v.length ≤ j by omega),hj]

abbrev Pos (w h : ℕ) := Fin (h+1) × Fin (w+1)
abbrev Palette (r : Rules) := Option (r.color × Option Bool)

def good (r : Rules) (w h B : ℕ) (x : Word) (i j : ℕ)
    (a : r.color) (b : Option Bool) : Prop :=
  (j = 0 → r.left a) ∧
  (j = w → r.right a) ∧
  (i = 0 → r.start b a) ∧
  (i = 0 → j < (lead x).length → b = (lead x)[j]?) ∧
  (i = 0 → (lead x).length+B ≤ j → b = none) ∧
  (i = h → r.stop [true][j]? a)

def check (r : Rules) (w h B : ℕ) (x : Word) (i j : ℕ) (a : Palette r)
    (u v : ℕ) (b : Palette r) : Prop :=
  match a,b with
  | some (p,c),some (q,d) =>
    good r w h B x i j p c ∧
    (i = u → v = j+1 → r.across p q) ∧
    (u = i+1 → v = j → r.down p q) ∧
    (i = 0 → u = 0 → j ≤ v → c = none → d = none)
  | _,_ => False

def policy (r : Rules) (w h B : ℕ) (x : Word) : Policy (Pos w h) (Palette r) :=
  fun i a j b => check r w h B x i.1.val i.2.val a j.1.val j.2.val b

theorem realize (r : Rules) (w h B : ℕ) (x : Word) (c : Word) (len : c.length ≤ B)
    (rect : Rect r w h (encodePair (x,c)) [true]) : Solves (policy r w h B x) := by
  rw [pair] at rect
  obtain ⟨a,rows,links,start,stop⟩ := rect
  refine ⟨fun z => some (a z.1.val z.2.val,(lead x ++ c)[z.2.val]?),?_⟩
  rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩ ⟨⟨u,hu⟩,⟨v,hv⟩⟩
  simp only [policy,check,good]
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · rintro rfl; exact (rows i (by omega)).1
  · rintro rfl; exact (rows i (by omega)).2.1
  · rintro rfl; exact start j (by omega)
  · intro _ h0; exact List.getElem?_append_left h0
  · intro _ h0; exact List.getElem?_eq_none (by rw [List.length_append]; omega)
  · rintro rfl; exact stop j (by omega)
  · rintro rfl rfl; exact (rows _ (by omega)).2.2 j (by omega)
  · rintro rfl rfl; exact links i (by omega) v (by omega)
  · exact fun _ _ h0 => solid _ j v h0

theorem extract (r : Rules) (w h B : ℕ) (x : Word) (s : Solves (policy r w h B x)) :
    ∃ c : Word, c.length ≤ B ∧ Rect r w h (encodePair (x,c)) [true] := by
  obtain ⟨a,ha⟩ := s
  have is (i : Pos w h) : ∃ p, a i = some p := by
    have g := ha i i
    cases e : a i with
    | none => simp [policy,check,e] at g
    | some p => exact ⟨p,rfl⟩
  choose b hb using is
  let atPos (i j : ℕ) : Pos w h := (⟨min i h,by omega⟩,⟨min j w,by omega⟩)
  let t (i j : ℕ) := (b (atPos i j)).1
  let u (i j : ℕ) := (b (atPos i j)).2
  have rel (i j y z : ℕ) (ih : i ≤ h) (jw : j ≤ w) (yh : y ≤ h) (zw : z ≤ w) :
      good r w h B x i j (t i j) (u i j) ∧
      (i = y → z = j+1 → r.across (t i j) (t y z)) ∧
      (y = i+1 → z = j → r.down (t i j) (t y z)) ∧
      (i = 0 → y = 0 → j ≤ z → u i j = none → u y z = none) := by
    have m := ha (atPos i j) (atPos y z)
    rw [hb,hb] at m
    have p : (atPos i j).1.val = i := min_eq_left ih
    have q : (atPos i j).2.val = j := min_eq_left jw
    have e : (atPos y z).1.val = y := min_eq_left yh
    have f : (atPos y z).2.val = z := min_eq_left zw
    unfold policy at m
    rw [p,q,e,f] at m
    exact m
  have cell (i j : ℕ) (hi : i ≤ h) (hj : j ≤ w) := (rel i j i j hi hj hi hj).1
  have top (j : ℕ) (hj : j ≤ w) := cell 0 j (Nat.zero_le _) hj
  obtain ⟨c,hc,word⟩ := recover (lead x) B w (u 0)
    (fun j l => (top j l).2.2.2.1 rfl)
    (fun j l => (top j l).2.2.2.2.1 rfl)
    (fun i j d l => (rel 0 i 0 j (by omega) (by omega) (by omega) l).2.2.2 rfl rfl d)
  refine ⟨c,hc,t,?_,?_,?_,?_⟩
  · intro i hi
    refine ⟨(cell i 0 hi (Nat.zero_le _)).1 rfl,(cell i w hi le_rfl).2.1 rfl,?_⟩
    exact fun j hj => (rel i j i (j+1) hi hj.le hi hj).2.1 rfl rfl
  · exact fun i hi j hj => (rel i j (i+1) j hi.le hj hi hj).2.2.1 rfl rfl
  · intro j hj
    rw [pair,word j hj]
    exact (top j hj).2.2.1 rfl
  · exact fun j hj => (cell h j le_rfl hj).2.2.2.2.2 rfl

theorem grid_policy (r : Rules) (w h B : Polynomial ℕ) (x : Word) :
    GridLanguage r w h B x ↔ Solves (policy r (w.eval x.length) (h.eval x.length)
      (B.eval x.length) x) :=
  ⟨by rintro ⟨c,l,rect⟩; exact realize _ _ _ _ _ c l rect,extract _ _ _ _ _⟩

end EVC.Layout

namespace EVC.Layout
open EVC.Machine EVC.Stack EVC.Conflict OMA.S_arxiv_2504_04897
variable {α A : Type} {E : Env α} {l : ℕ}

def Uniform (p : Word → Table A) : Prop :=
  ∀ ⦃D : Type⦄ ⦃F : Env D⦄ ⦃x i j y z⦄, Prints F x →
    Num F i → Num F j → Num F y → Num F z → ∀ a b,
    Pred F (fun t => p (x t) (i t) (j t) a (y t) (z t) b)

theorem printable_lead {x} (h : Prints E x) : Prints E (fun t => lead (x t)) :=
  (h.substitute (fun b => [true,b])).append (Prints.const E [false])

theorem uniform_check (r : Rules) (w h B : Polynomial ℕ) :
    Uniform (fun x => check r (w.eval x.length) (h.eval x.length) (B.eval x.length) x) := by
  intro D E x i j y z px pi pj py pz a b
  have zero := Num.const E 0
  have one := Num.const E 1
  have leadx := printable_lead px
  have pw := px.len.eval w
  have ph := px.len.eval h
  have pB := px.len.eval B
  rcases a with _ | ⟨a,c⟩
  · cases b <;> exact Pred.const E False
  rcases b with _ | ⟨b,d⟩
  · exact Pred.const E False
  have p1 := (pj.eq zero).imp (Pred.const E (r.left a))
  have p2 := (pj.eq pw).imp (Pred.const E (r.right a))
  have p3 := (pi.eq zero).imp (Pred.const E (r.start c a))
  have p4 := (pi.eq zero).imp ((pj.lt leadx.len).imp (leadx.inspect pj (fun v => c = v)))
  have p5 := (pi.eq zero).imp (((leadx.len.add pB).le pj).imp (Pred.const E (c = none)))
  have p6 := (pi.eq ph).imp ((Prints.const E [true]).inspect pj (fun v => r.stop v a))
  have u := p1.and (p2.and (p3.and (p4.and (p5.and p6))))
  have x0 := (pi.eq py).imp ((pz.eq (pj.add one)).imp (Pred.const E (r.across a b)))
  have x1 := (py.eq (pi.add one)).imp ((pz.eq pj).imp (Pred.const E (r.down a b)))
  have x2 := (pi.eq zero).imp ((py.eq zero).imp ((pj.le pz).imp
    (Pred.const E (c = none → d = none))))
  exact u.and (x0.and (x1.and x2))

end EVC.Layout

/-
Use offsets with distinct positive differences to express a tableau assignment by
two words. A periodic solution suffices for completeness. A finite segment suffices
for soundness, so the eventual decoder need only work on a bounded interval.
-/

namespace EVC.Signal
variable {n : ℕ} {i j a b : Fin n}
def step (n : ℕ) := 2*n^2 + 1
def slot (n i : ℕ) := 1 + step n * i + i^2
def period (n : ℕ) := 4*(slot n n+1)
def pos {n : ℕ} (i : Fin n) := slot n i.val
def gap (i j : Fin n) := pos j - pos i

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; omega
theorem period_pos (n : ℕ) : 0 < period n := by unfold period; omega

theorem slot_mono (n : ℕ) : StrictMono (slot n) := by
  intro x y le
  have a := Nat.mul_lt_mul_of_pos_left le (step_pos n)
  have b := Nat.pow_le_pow_left (Nat.le_of_lt le) 2
  unfold slot
  omega

theorem pos_mono {n : ℕ} : StrictMono (@pos n) :=
  fun _ _ h => slot_mono n h

theorem pos_small (i : Fin n) : 2*pos i < period n := by
  have e : pos i < slot n n := slot_mono n i.isLt
  unfold period
  omega

theorem gap_small (i j : Fin n) : 2*gap i j < period n := by
  have e := pos_small j
  unfold gap
  omega

theorem gap_form (h : i < j) : gap i j =
    (j.val-i.val) * step n + (j.val^2-i.val^2) := by
  have e : i.val < j.val := h
  have a := Nat.mul_le_mul_left (step n) (Nat.le_of_lt e)
  have b := Nat.pow_le_pow_left (Nat.le_of_lt e) 2
  rw [Nat.sub_mul,mul_comm _ (step n),mul_comm _ (step n)]
  unfold gap pos slot
  omega

theorem gap_div (h : i < j) : gap i j / step n = j.val - i.val := by
  have hh := Nat.pow_le_pow_left (Nat.le_of_lt j.isLt) 2
  have le : j.val^2-i.val^2 < step n := by unfold step; omega
  rw [gap_form h,add_comm,Nat.add_mul_div_right _ _ (step_pos _),Nat.div_eq_of_lt le,zero_add]

theorem gap_uniq (h : i < j) (u : a < b) (z : gap i j = gap a b) : i = a ∧ j = b := by
  have d := congrArg (· / step n) z
  rw [gap_div h,gap_div u] at d
  rw [gap_form h,gap_form u,d] at z
  have e := Nat.add_left_cancel z
  have ib : i.val < j.val := h
  have ab : a.val < b.val := u
  have diff (x y : ℕ) (le : x < y) : y^2-x^2 = (y-x)*(x+y) := by
    rw [Nat.sub_mul]
    apply Nat.sub_eq_of_eq_add
    have he : x * (x+y) ≤ y * (x+y) := Nat.mul_le_mul_right _ le.le
    have hy : x^2 + y * (x+y) = y^2 + x * (x+y) := by ring
    omega
  rw [diff _ _ ib,diff _ _ ab,d] at e
  have hs := Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt ab) e
  exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

end EVC.Signal

namespace EVC.Signal
variable {n : ℕ} {A : Type} {i j : Fin n}

abbrev Letter (A : Type) := Bool × Bool × Option A

def allowed (p : Fin n → A → Fin n → A → Prop) (d : ℕ) (x y : Letter A) : Prop :=
  (d = 0 → x = y) ∧
  (d = 1 → x.2.1 = y.1) ∧
  (d = period n → x.1 ≠ y.1) ∧
  (∀ i, d = pos i → x.1 ≠ x.2.1 → ∃ a, y.2.2 = some a ∧ p i a i a) ∧
  ∀ i j, i < j → d = gap i j → ∀ a b, x.2.2 = some a → y.2.2 = some b →
    p i a j b ∧ p j b i a

def tick (n t : ℕ) : Bool := decide (t / period n % 2 = 0)

theorem tick_next (n t : ℕ) : tick n (t+period n) = !(tick n t) := by
  unfold tick
  rw [Nat.add_div_right _ (period_pos n)]
  exact Bool.eq_iff_iff.mpr (by simp; omega)

theorem tick_change {n t : ℕ} (ch : tick n t ≠ tick n (t+1)) :
    (t+1) % period n = 0 := by
  by_contra miss
  have d := Nat.mod_add_div (t+1) (period n)
  have p : period n * ((t+1) / period n) ≤ t := by omega
  have d1 := (Nat.le_div_iff_mul_le (period_pos n)).mpr
    (show ((t+1) / period n) * period n ≤ t by rw [Nat.mul_comm]; exact p)
  have d2 : t / period n ≤ (t+1) / period n := Nat.div_le_div_right (by omega)
  unfold tick at ch
  exact ch (by rw [Nat.le_antisymm d1 d2])

noncomputable def payload (a : Fin n → A) (u : ℕ) : Option A := by
  classical
  exact if h : ∃ i : Fin n, pos i = u then some (a h.choose) else none

theorem payload_hit (a : Fin n → A) (i : Fin n) : payload a (pos i) = some (a i) := by
  have s : ∃ j : Fin n, pos j = pos i := ⟨i,rfl⟩
  rw [payload,dif_pos s,pos_mono.injective s.choose_spec]

theorem payload_inv {a : Fin n → A} {u : ℕ} {v : A} (e : payload a u = some v) :
    ∃ i : Fin n, pos i = u ∧ a i = v := by
  unfold payload at e
  split at e
  · rename_i h
    exact ⟨_,h.choose_spec,Option.some.inj e⟩
  · contradiction

noncomputable def word (a : Fin n → A) (t : ℕ) : Letter A :=
  (tick n t,tick n (t+1),payload a ((t+1) % period n))

theorem periodic (a : Fin n → A) (t : ℕ) :
    word a (t+2*period n) = word a t := by
  unfold word
  rw [show t+2*period n+1 = t+1+period n+period n by omega,
    show t+2*period n = t+period n+period n by omega]
  simp only [tick_next,Bool.not_not,Nat.add_mod_right]

theorem coded {p : Fin n → A → Fin n → A → Prop} {a : Fin n → A}
    (check : ∀ i j, p i (a i) j (a j)) (t d : ℕ) :
    allowed p d (word a t) (word a (t+d)) := by
  refine ⟨by rintro rfl; rfl, by rintro rfl; rfl, ?_, ?_, ?_⟩
  · rintro rfl
    change tick n t ≠ tick n (t+period n)
    rw [tick_next]
    cases tick n t <;> decide
  · intro i hd diff
    have e := tick_change diff
    have w : (t+d+1) % period n = pos i := by
      rw [show t+d+1 = t+1+pos i by omega,Nat.add_mod,e,zero_add,Nat.mod_mod,
        Nat.mod_eq_of_lt (by have := pos_small i; omega)]
    exact ⟨a i,by simp only [word,w,payload_hit],check i i⟩
  intro i j h hd x y hx hy
  obtain ⟨b,hb,rfl⟩ := payload_inv hx
  obtain ⟨c,hc,rfl⟩ := payload_inv hy
  have sd : 2*d < period n := hd.symm ▸ gap_small i j
  have e : pos c = pos b + d := by
    rw [hc,show t+d+1 = t+1+d by omega,Nat.add_mod,← hb,
      Nat.mod_eq_of_lt (show d < period n by omega),
      Nat.mod_eq_of_lt (by have := pos_small b; omega)]
  have p1 := pos_mono h
  have p2 : b < c := pos_mono.lt_iff_lt.mp (by unfold gap at hd; omega)
  have p3 : gap b c = gap i j := by unfold gap at *; omega
  obtain ⟨rfl,rfl⟩ := gap_uniq p2 h p3
  exact ⟨check b c,check c b⟩

end EVC.Signal

namespace EVC.Signal
variable {n : ℕ} {A : Type} {p : Fin n → A → Fin n → A → Prop}
  {u v : ℕ → Letter A}

def Reads (p : Fin n → A → Fin n → A → Prop) (u v : ℕ → Letter A) :=
  ∀ t d : ℕ, t < 2*period n → d ≤ period n → allowed p d (u t) (v (t+d))

theorem anchor (h : Reads p u v) : ∃ t < period n, (u t).1 ≠ (u t).2.1 := by
  have hn := period_pos n
  have eq (t : ℕ) (b : t ≤ period n) : u t = v t := (h t 0 (by omega) (by omega)).1 rfl
  by_contra no
  have base (t : ℕ) (b : t ≤ period n) : (u 0).1 = (u t).1 := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have a : (u t).1 = (u t).2.1 :=
        Classical.byContradiction (fun e => no ⟨_,b,e⟩)
      rw [eq (t+1) b,ih (by omega),a]
      exact (h t 1 (by omega) (by omega)).2.1 rfl
  have s := (h 0 (period n) (by omega) le_rfl).2.2.1 rfl
  rw [zero_add,← eq _ le_rfl] at s
  exact s (base _ le_rfl)

theorem decode (h : Reads p u v) : ∃ a : Fin n → A, ∀ i j, p i (a i) j (a j) := by
  obtain ⟨t,ht,hit⟩ := anchor h
  have eq (i : Fin n) : u (t+pos i) = v (t+pos i) :=
    (h (t+pos i) 0 (by have := pos_small i; omega) (Nat.zero_le _)).1 rfl
  have ex (i : Fin n) : ∃ a, (v (t+pos i)).2.2 = some a ∧ p i a i a :=
    (h t (pos i) (by omega) (by have := pos_small i; omega)).2.2.2.1 i rfl hit
  choose a ha using ex
  have pair (i j : Fin n) (lt : i < j) : p i (a i) j (a j) ∧ p j (a j) i (a i) := by
    have s := (h (t+pos i) (gap i j) (by have := pos_small i; omega)
      (by have := gap_small i j; omega)).2.2.2.2 i j lt rfl (a i) (a j)
    rw [eq i,show t+pos i+gap i j = t+pos j by unfold gap; have := pos_mono lt; omega] at s
    exact s (ha i).1 (ha j).1
  refine ⟨a,fun i j => ?_⟩
  rcases lt_trichotomy i j with e|rfl|e
  · exact (pair _ _ e).1
  · exact (ha i).2
  · exact (pair _ _ e).2

theorem word_equiv (p : Fin n → A → Fin n → A → Prop) :
    (∃ a : Fin n → A, ∀ i j, p i (a i) j (a j)) ↔
    ∃ u : ℕ → Letter A, (∀ i, u (i+2*period n) = u i) ∧
      ∀ t d, allowed p d (u t) (u (t+d)) := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨word a,periodic a,coded ha⟩
  · rintro ⟨w,_,hw⟩
    exact decode (u := w) (v := w) (fun t d _ _ => hw t d)

end EVC.Signal

namespace EVC.Signal
open EVC.Machine EVC.Stack EVC.Layout EVC.Conflict OMA.S_arxiv_2504_04897
variable {A S : Type} {E : Env S} {f d : S → ℕ}

theorem allFin {p : S → ℕ → Prop} (nf : Num E f)
    (hp : Pred E.more (fun t => p t.1 t.2.length)) :
    Pred E (fun t => ∀ i : Fin (f t), p t i.val) := by
  refine ((nf.some_lt (p := fun t i => ¬p t i) hp.neg).neg).congr ?_
  intro t
  simp [Fin.forall_iff]

theorem slot_num (n : Num E f) (i : Num E d) : Num E (fun t => slot (f t) (d t)) :=
  let c := Num.const E
  ((c 1).add ((((c 2).mul (n.pow 2)).add (c 1)).mul i)).add (i.pow 2)

theorem per_num (n : Num E f) : Num E (fun t => period (f t)) :=
  (Num.const E 4).mul ((slot_num n n).add (Num.const E 1))

abbrev Tab (A : Type) := Word → ℕ → A → ℕ → A → Prop

def Fast (p : Tab A) : Prop := ∀ ⦃S : Type⦄ ⦃E : Env S⦄ ⦃x i j⦄,
    Prints E x → Num E i → Num E j → ∀ a b, Pred E (fun t => p (x t) (i t) a (j t) b)

def spec (p : Tab A) (f : Word → ℕ) (x : Word) (i : Fin (f x)) (a : A) (j : Fin (f x))
    (b : A) := p x i.val a j.val b

theorem rule_num [Finite A] {p : Tab A} {n : Word → ℕ} {x}
    (fast : Fast p) (size : Num E (fun t => n (x t))) (px : Prints E x)
    (pd : Num E d) (u v : Letter A) :
    Pred E (fun t => allowed (spec p n (x t)) (d t) u v) := by
  have a := (pd.eq (Num.const E 0)).imp (Pred.const E (u = v))
  have b := (pd.eq (Num.const E 1)).imp (Pred.const E (u.2.1 = v.1))
  have c := (pd.eq (per_num size)).imp (Pred.const E (u.1 ≠ v.1))
  refine a.and (b.and (c.and (Pred.and ?_ ?_)))
  · let q (t : S) (i : ℕ) := d t = slot (n (x t)) i → u.1 ≠ u.2.1 →
      ∃ y, v.2.2 = some y ∧ p (x t) i y i y
    apply allFin (p := q) size
    have i := (arg E).len
    exact (pd.lift.eq (slot_num size.lift i)).imp ((Pred.const E.more (u.1 ≠ u.2.1)).imp
      (Pred.finite (p := fun t y => v.2.2 = some y ∧ p (x t.1) t.2.length y t.2.length y)
        fun y => (Pred.const E.more (v.2.2 = some y)).and (fast px.lift i i y y)))
  let z (t : S) (i j : ℕ) (a b : A) := u.2.2 = some a → v.2.2 = some b →
    p (x t) i a j b ∧ p (x t) j b i a
  let q (t : S) (i j : ℕ) := i < j → d t = slot (n (x t)) j - slot (n (x t)) i →
    ∀ a b, z t i j a b
  apply allFin (p := fun t i => ∀ j : Fin (n (x t)), q t i j.val) size
  apply allFin (p := fun t j => q t.1 t.2.length j) size.lift
  have i := (arg E).len.lift
  have j := (arg E.more).len
  refine (i.lt j).imp ((pd.lift.lift.eq
    ((slot_num size.lift.lift j).sub (slot_num size.lift.lift i))).imp ?_)
  have e (a b : A) := (Pred.const E.more.more (u.2.2 = some a)).imp
    ((Pred.const E.more.more (v.2.2 = some b)).imp
      ((fast px.lift.lift i j a b).and (fast px.lift.lift j i b a)))
  refine (Pred.finite (E := E.more.more)
    (p := fun t a => ∃ b, ¬z t.1.1 t.1.2.length t.2.length a b)
    (fun a => Pred.finite (E := E.more.more) (p := fun t b => ¬z t.1.1 t.1.2.length t.2.length a b)
      (fun b => (e a b).neg))).neg.congr ?_
  intro t; simp

structure Tests (A : Type) where
  length : Word → ℕ
  accept : Word → ℕ → A → A → Prop
  pos : ∀ w, 0 < length w
  size : Num input length
  fast : ∀ ⦃S : Type⦄ ⦃E : Env S⦄ ⦃x d⦄, Prints E x → Num E d → ∀ a b,
    Pred E (fun t => accept (x t) (d t) a b)

def Fits (u : Tests A) (w : Word) (a b : ℕ → A) :=
  ∀ i d : ℕ, i < 2*u.length w → d ≤ u.length w → u.accept w d (a i) (b (i+d))

def Witness (u : Tests A) (w : Word) :=
  ∃ a : ℕ → A, (∀ i, a (i+2*u.length w) = a i) ∧
    ∀ i d, u.accept w d (a i) (a (i+d))

def NoGap (u : Tests A) (w : Word) := (∃ a b, Fits u w a b) → Witness u w

theorem reduced (L : Word → Prop) (hl : InNP L) :
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (u : Tests A), ∀ x,
      (L x → Witness u x) ∧ (∀ a b, Fits u x a b → L x) := by
  obtain ⟨r,w,h,B,hs⟩ := grid_of_np hl
  let _ := r.finite
  let n := fun x : Word => ((h.eval x.length)+1)*((w.eval x.length)+1)
  let p : Tab (Palette r) := fun x i a j b =>
    let u := w.eval x.length+1
    check r (w.eval x.length) (h.eval x.length) (B.eval x.length) x (i/u) (i%u) a (j/u) (j%u) b
  have fast : Fast p := by
    intro S E x i j px pi pj a b
    have dz := (px.len.eval w).add (Num.const E 1)
    have pos := fun t : S => Nat.zero_lt_succ (w.eval (x t).length)
    exact uniform_check r w h B px (pi.div dz pos) (pi.mod dz pos) (pj.div dz pos) (pj.mod dz pos) a b
  have num {S : Type} {E : Env S} {x} (px : Prints E x) : Num E (fun t => n (x t)) :=
    ((px.len.eval h).add (Num.const E 1)).mul ((px.len.eval w).add (Num.const E 1))
  let u : Tests (Letter (Palette r)) := ⟨fun x => period (n x),
    fun x => allowed (spec p n x),fun _ => period_pos _,per_num (num source),
    fun _ _ _ _ px => rule_num fast (num px) px⟩
  refine ⟨_,inferInstance,inferInstance,u,fun x => ?_⟩
  rw [hs,grid_policy]
  let e : Fin (n x) ≃ Pos (w.eval x.length) (h.eval x.length) := finProdFinEquiv.symm
  have eq (i j : Fin (n x)) (a b : Palette r) :
      spec p n x i a j b = policy r (w.eval x.length) (h.eval x.length) (B.eval x.length)
        x (e i) a (e j) b := rfl
  constructor
  · rintro ⟨a,ha⟩
    exact (word_equiv (spec p n x)).mp ⟨a ∘ e,fun i j => ha (e i) (e j)⟩
  intro a b f
  obtain ⟨y,hy⟩ := decode (p := spec p n x) (u := a) (v := b) f
  refine ⟨y ∘ e.symm,fun i j => ?_⟩
  have z := hy (e.symm i) (e.symm j)
  rw [eq,e.apply_symm_apply,e.apply_symm_apply] at z
  exact z

end EVC.Signal

/-
3. Necessary conditions on a winning family

A tower has a baseline number of guards. At baseline it cannot send a unit of net
current to the outside. An attacker can force its count to change within a bounded
number of turns. Later we add a chord to make a marker which can relay instantly.
-/

namespace EVC.Delay
open OMA.S_arxiv_2504_04897 Finset
variable {V : Type} {G : SimpleGraph V} {F : Set (Finset V)}
  {U W D : Finset V} {x y a b : V}

def Closed (G : SimpleGraph V) (F : Set (Finset V)) : Prop :=
  ∀ U ∈ F, ∀ x y, G.Adj x y → ∃ W ∈ F, defense G U W x y

def Legal (G : SimpleGraph V) (m : U ≃ W) : Prop :=
  ∀ z, (m z).val = z.val ∨ G.Adj z.val (m z).val

def Sends (m : U ≃ W) (x y : V) : Prop :=
  ∃ z, z.val = x ∧ (m z).val = y

variable {m : U ≃ W}
theorem Sends.src (s : Sends m x y) : x ∈ U := by
  obtain ⟨z,rfl,_⟩ := s
  exact z.property

theorem Sends.dst (s : Sends m x y) : y ∈ W := by
  obtain ⟨z,_,rfl⟩ := s
  exact (m z).property

theorem Sends.uniq (s : Sends m x y) (t : Sends m x a) : y = a := by
  obtain ⟨z,rfl,rfl⟩ := s
  obtain ⟨w,e,rfl⟩ := t
  rw [show w = z from Subtype.ext e]

theorem Sends.mono (s : Sends m x y) (t : Sends m a y) : x = a := by
  obtain ⟨z,rfl,rfl⟩ := s
  obtain ⟨w,_,e⟩ := t
  have h := m.injective (Subtype.ext e)
  subst w
  assumption

theorem Sends.adj (s : Sends m x y) (ok : Legal G m) (h : x ≠ y) : G.Adj x y := by
  obtain ⟨z,rfl,rfl⟩ := s
  exact (ok z).resolve_left (Ne.symm h)

theorem defense_arcs (d : defense G U W x y) :
    ∃ m : U ≃ W, Legal G m ∧ (Sends m x y ∨ Sends m y x) := by
  obtain ⟨m,ok,z,h | h⟩ := d
  · exact ⟨m,ok,Or.inl ⟨z,h⟩⟩
  · exact ⟨m,ok,Or.inr ⟨z,h⟩⟩

variable [DecidableEq V]

def mass (D U : Finset V) := (U ∩ D).card

def Sealed (D : Finset V) (m : U ≃ W) : Prop :=
  ∀ ⦃x y⦄, x ∈ D → y ∉ D → Sends m x y → Sends m y x

theorem sealed_reverse (s : Sealed D m) (eq : mass D W = mass D U)
    (xs : x ∉ D) (ys : y ∈ D) (u : Sends m x y) : Sends m y x := by
  let f : ↥(U ∩ D) → ↥(W ∩ D) := fun v =>
    let z : U := ⟨v.val,(mem_inter.mp v.property).1⟩
    let i := (mem_inter.mp v.property).2
    if h : (m z).val ∈ D then ⟨(m z).val,mem_inter.mpr ⟨(m z).property,h⟩⟩
    else ⟨z.val,mem_inter.mpr ⟨(s i h ⟨z,rfl,rfl⟩).dst,i⟩⟩
  have desc (v : ↥(U ∩ D)) :
      Sends m v.val (f v).val ∨ ((f v).val = v.val ∧ ∃ t ∉ D, Sends m v.val t ∧ Sends m t v.val) := by
    dsimp only [f]
    split
    · exact Or.inl ⟨⟨v.val,(mem_inter.mp v.property).1⟩,rfl,rfl⟩
    · rename_i h
      let z : U := ⟨v.val,(mem_inter.mp v.property).1⟩
      exact Or.inr ⟨rfl,_,h,⟨z,rfl,rfl⟩,s (mem_inter.mp v.property).2 h ⟨z,rfl,rfl⟩⟩
  have inj : Function.Injective f := by
    intro z w hz
    have e := congrArg Subtype.val hz
    rcases desc z with a | ⟨a,t,nt,_,b⟩ <;> rcases desc w with c | ⟨c,r,nr,_,d⟩
    · exact Subtype.ext (a.mono (e.symm ▸ c))
    · rw [e,c] at a
      exact False.elim (nr (a.mono d ▸ (mem_inter.mp z.property).2))
    · rw [←e,a] at c
      exact False.elim (nt (c.mono b ▸ (mem_inter.mp w.property).2))
    · exact Subtype.ext (a.symm.trans (e.trans c))
  have sur := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by simp only [Fintype.card_coe]; exact eq.symm⟩
  obtain ⟨v,hv⟩ := sur.2 ⟨y,mem_inter.mpr ⟨u.dst,ys⟩⟩
  have e : (f v).val = y := congrArg Subtype.val hv
  rcases desc v with a | ⟨a,t,_,b,c⟩
  · rw [e] at a
    exact False.elim (xs (a.mono u ▸ (mem_inter.mp v.property).2))
  · rw [e] at a
    rw [←a] at b c
    exact c.mono u ▸ b

/-- An escape with no matching exchange cannot leave fewer guards inside. -/
theorem influx (lo : mass D U ≤ mass D W) (xs : x ∈ D) (ys : y ∉ D)
    (u : Sends m x y) : ∃ a ∉ D, ∃ b ∈ D, Sends m a b := by
  by_contra bad
  let w : W := ⟨y,u.dst⟩
  let f : ↥(W ∩ D) → ↥(U ∩ D) := fun z =>
    let t : W := ⟨z.val,(mem_inter.mp z.property).1⟩
    ⟨(m.symm t).val,mem_inter.mpr ⟨(m.symm t).property, by
      by_contra h
      exact bad ⟨_,h,z.val,(mem_inter.mp z.property).2,m.symm t,rfl,
        congrArg Subtype.val (m.apply_symm_apply t)⟩⟩⟩
  have inj : Function.Injective f := by
    intro i j e
    have a := congrArg (fun v : ↥(U ∩ D) => v.val) e
    let v : ↥(W ∩ D) → ↥W := fun z => ⟨z.val,(mem_inter.mp z.property).1⟩
    have b : m.symm (v i) = m.symm (v j) := Subtype.ext a
    exact Subtype.ext (congrArg (fun t : W => t.val) (m.symm.injective b))
  have eq := le_antisymm (Finset.card_le_card_of_injective inj) lo
  have sur := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by simp only [Fintype.card_coe]; exact eq⟩
  obtain ⟨v,hv⟩ := sur.2 ⟨x,mem_inter.mpr ⟨u.src,xs⟩⟩
  let t : W := ⟨v.val,(mem_inter.mp v.property).1⟩
  have a : Sends m x v.val := ⟨m.symm t,congrArg (fun v : ↥(U ∩ D) => v.val) hv,
    congrArg Subtype.val (m.apply_symm_apply t)⟩
  exact ys (a.uniq u ▸ (mem_inter.mp v.property).2)

end EVC.Delay

namespace EVC.Delay
open OMA.S_arxiv_2504_04897 Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {F : Set (Finset V)}
  {U W A B D : Finset V} {l r a b x y : V} {k : ℕ}

theorem outnumbered {m : U ≃ W}
    (le : mass D U ≤ mass A W) (hx : x ∈ D) (hy : y ∉ A)
    (move : Sends m x y) (fromD : ∀ z, (m z).val ∈ A → z.val ∈ D) : False := by
  let v : ↥(W ∩ A) → ↥W := fun z => ⟨z.val,(mem_inter.mp z.property).1⟩
  let f : ↥(W ∩ A) → ↥(U ∩ D) := fun z =>
    ⟨(m.symm (v z)).val,mem_inter.mpr ⟨(m.symm (v z)).property,fromD _ (by
      rw [Equiv.apply_symm_apply]
      exact (mem_inter.mp z.property).2)⟩⟩
  have inj : Function.Injective f := by
    intro i j e
    have a := congrArg (fun v : ↥(U ∩ D) => v.val) e
    have b : m.symm (v i) = m.symm (v j) := Subtype.ext a
    exact Subtype.ext (congrArg (fun t : W => t.val) (m.symm.injective b))
  have eq := le_antisymm (Finset.card_le_card_of_injective inj) le
  have sur := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by simp only [Fintype.card_coe]; exact eq⟩
  obtain ⟨i,hi⟩ := sur.2 ⟨x,mem_inter.mpr ⟨move.src,hx⟩⟩
  have e : Sends m x i.val := ⟨m.symm (v i),congrArg (fun z : ↥(U ∩ D) => z.val) hi,
    congrArg Subtype.val (m.apply_symm_apply (v i))⟩
  exact hy (e.uniq move ▸ (mem_inter.mp i.property).2)

def Bound (G : SimpleGraph V) (F : Set (Finset V)) (D : Finset V) (k : ℕ) : Prop :=
  ∀ U ∈ F, k ≤ mass D U ∧ (mass D U = k →
    ∀ W ∈ F, ∀ m : U ≃ W, Legal G m → Sealed D m)

theorem beside (h : Bound G F D k) (closed : Closed G F)
    (hu : U ∈ F) (eq : mass D U = k) (hx : x ∈ D) (ha : a ∉ D)
    (e : G.Adj x a) : a ∈ U := by
  obtain ⟨W,hw,d⟩ := closed U hu x a e
  obtain ⟨m,ok,s | s⟩ := defense_arcs d
  · exact ((h _ hu).2 eq _ hw m ok hx ha s).src
  · exact s.src

structure Branch (A B D : Finset V) (l r : V) : Prop where
  sep : Disjoint A B
  lout : l ∉ A ∪ B
  rout : r ∉ A ∪ B
  diff : l ≠ r
  parts : D = insert l (insert r (A ∪ B))

theorem Branch.count (p : Branch A B D l r) (U : Finset V) :
    mass D U = mass (A ∪ B) U + (if l ∈ U then 1 else 0) + (if r ∈ U then 1 else 0) := by
  have hl := p.lout
  have hr := p.rout
  rw [p.parts]
  unfold mass
  by_cases a : l ∈ U <;> by_cases b : r ∈ U <;>
    simp [inter_insert_of_mem,inter_insert_of_notMem,a,b,p.diff,hl,hr,add_comm]

theorem union_mass (h : Disjoint A B) (U : Finset V) :
    mass (A ∪ B) U = mass A U + mass B U := by
  unfold mass
  rw [inter_union_distrib_left,card_union_of_disjoint]
  exact h.mono inter_subset_right inter_subset_right

structure Link (G : SimpleGraph V) (D : Finset V) (l r : V) : Prop where
  left : ∃ x ∈ D, G.Adj x l
  right : ∃ x ∈ D, G.Adj x r
  boundary : ∀ ⦃x y⦄, x ∈ D → y ∉ D → G.Adj x y → y = l ∨ y = r

theorem Link.forces (a : Link G A l r) (h : Bound G F A k) (closed : Closed G F)
    (hu : U ∈ F) (hl : l ∉ A) (hr : r ∉ A) (eq : mass A U = k) :
    l ∈ U ∧ r ∈ U := by
  obtain ⟨x,hx,ex⟩ := a.left
  obtain ⟨y,hy,ey⟩ := a.right
  exact ⟨beside h closed hu eq hx hl ex,beside h closed hu eq hy hr ey⟩

theorem classify (p : Branch A B D l r) (ca : Link G A l r) (cb : Link G B l r)
    (ha : Bound G F A k) (hb : Bound G F B k) (closed : Closed G F)
    (hu : U ∈ F) :
    (l ∈ U ∧ r ∈ U) ∨ (k+1 ≤ mass A U ∧ k+1 ≤ mass B U) := by
  by_cases a : mass A U = k
  · exact Or.inl (ca.forces ha closed hu (fun h => p.lout (mem_union_left _ h))
      (fun h => p.rout (mem_union_left _ h)) a)
  by_cases b : mass B U = k
  · exact Or.inl (cb.forces hb closed hu (fun h => p.lout (mem_union_right _ h))
      (fun h => p.rout (mem_union_right _ h)) b)
  have la := (ha U hu).1
  have lb := (hb U hu).1
  exact Or.inr ⟨by omega,by omega⟩

theorem fork_min (p : Branch A B D l r) (ca : Link G A l r) (cb : Link G B l r)
    (ha : Bound G F A k) (hb : Bound G F B k) (closed : Closed G F)
    (hu : U ∈ F) :
    2*k+2 ≤ mass D U ∧ (mass D U = 2*k+2 →
      (l ∈ U ∨ r ∈ U) → l ∈ U ∧ r ∈ U ∧ mass A U = k ∧ mass B U = k) := by
  have la := (ha U hu).1
  have lb := (hb U hu).1
  rw [p.count,union_mass p.sep]
  rcases classify p ca cb ha hb closed hu with ⟨h,j⟩ | ⟨h,j⟩
  · simp only [h,j,if_true,true_or,true_and,true_implies]
    omega
  · refine ⟨by omega,?_⟩
    intro e g
    rcases g with g | g <;> rw [if_pos g] at e <;> exfalso <;> omega

end EVC.Delay

namespace EVC.Delay
open OMA.S_arxiv_2504_04897 Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {F : Set (Finset V)}
  {U W A B D : Finset V} {l r a b x y : V} {k : ℕ}

theorem Branch.sub (p : Branch A B D l r) : A ∪ B ⊆ D := by
  rw [p.parts]
  exact fun _ h => mem_insert_of_mem (mem_insert_of_mem h)

theorem inside (p : Branch A B D l r) (ca : Link G A l r) (cb : Link G B l r)
    (hx : x ∈ A ∪ B) (e : G.Adj x y) : y ∈ D := by
  by_cases h : y ∈ A ∪ B
  · exact p.sub h
  have xy : y = l ∨ y = r := by
    rcases mem_union.mp hx with g | g
    · exact ca.boundary g (fun z => h (mem_union_left _ z)) e
    · exact cb.boundary g (fun z => h (mem_union_right _ z)) e
  rw [p.parts]
  rcases xy with rfl | rfl <;> simp

theorem swap_root (p : Branch A B D l r) (ca : Link G A l r) (cb : Link G B l r)
    (ha : Bound G F A k) (hb : Bound G F B k) (closed : Closed G F)
    (hu : U ∈ F) (eq : mass D U = 2*k+2) (hw : W ∈ F) {m : U ≃ W} (ok : Legal G m)
    (root : x = l ∨ x = r)
    (hy : y ∉ D) (move : Sends m x y)
    (adj : ∀ z, G.Adj x z → z = y ∨ z ∈ A ∪ B) : Sends m y x := by
  have hroot {T : Finset V} (h : x ∈ T) : l ∈ T ∨ r ∈ T :=
    root.elim (fun e => Or.inl (e ▸ h)) (fun e => Or.inr (e ▸ h))
  have xd : x ∈ D := by
    rw [p.parts]
    rcases root with e | e <;> simp [e]
  have no : x ∉ A ∪ B := root.elim (fun e => e.symm ▸ p.lout) (fun e => e.symm ▸ p.rout)
  obtain ⟨_,_,ea,eb⟩ := (fork_min p ca cb ha hb closed hu).2 eq (hroot move.src)
  have xw : x ∈ W := by
    by_contra miss
    have mm : k+1 ≤ mass A W ∧ k+1 ≤ mass B W := by
      refine (classify p ca cb ha hb closed hw).resolve_left ?_
      rintro ⟨h,j⟩
      exact root.elim (fun e => miss (e.symm ▸ h)) (fun e => miss (e.symm ▸ j))
    have le : mass D U ≤ mass (A ∪ B) W := by
      rw [union_mass p.sep]; omega
    refine outnumbered le xd (fun h => hy (p.sub h)) move ?_
    intro z hz
    rcases ok z with e | e
    · exact e ▸ p.sub hz
    · exact inside p ca cb hz e.symm
  obtain ⟨z,hz⟩ := m.surjective ⟨x,xw⟩
  have s : Sends m z.val x := ⟨z,rfl,congrArg Subtype.val hz⟩
  have ne : z.val ≠ x := by
    intro h
    rw [h] at s
    exact hy (s.uniq move ▸ xd)
  rcases adj z.val (s.adj ok ne).symm with e | h
  · exact e ▸ s
  exfalso
  apply hy
  apply p.sub
  have rev : Sends m x z.val := by
    rcases mem_union.mp h with e | e
    · exact (ha _ hu).2 ea _ hw m ok e (fun f => no (mem_union_left _ f)) s
    · exact (hb _ hu).2 eb _ hw m ok e (fun f => no (mem_union_right _ f)) s
  exact rev.uniq move ▸ h

theorem fork_bound (p : Branch A B D l r) (ca : Link G A l r) (cb : Link G B l r)
    (ha : Bound G F A k) (hb : Bound G F B k) (closed : Closed G F)
    (left : ∀ z, G.Adj l z → z = a ∨ z ∈ A ∪ B)
    (right : ∀ z, G.Adj r z → z = b ∨ z ∈ A ∪ B) : Bound G F D (2*k+2) := by
  intro U hu
  refine ⟨(fork_min p ca cb ha hb closed hu).1,?_⟩
  intro eq W hw m ok x y hx hy s
  have e := s.adj ok (fun h => hy (h ▸ hx))
  have go := swap_root p ca cb ha hb closed hu eq hw ok (x := x) (y := y)
  rw [p.parts] at hx
  rcases mem_insert.mp hx with h | h
  · subst x
    have f := (left _ e).resolve_right (fun j => hy (p.sub j))
    exact go (Or.inl rfl) hy s (f.symm ▸ left)
  rcases mem_insert.mp h with h | h
  · subst x
    have f := (right _ e).resolve_right (fun j => hy (p.sub j))
    exact go (Or.inr rfl) hy s (f.symm ▸ right)
  · exact False.elim (hy (inside p ca cb h e))

end EVC.Delay

namespace EVC.Delay
open OMA.S_arxiv_2504_04897 Finset
variable {V : Type} [DecidableEq V]

def base : ℕ → ℕ
  | 0 => 0
  | n+1 => 2*base n+2

inductive Tower (G : SimpleGraph V) : ℕ → Finset V → Prop
  | leaf (x : V) : Tower G 0 {x}
  | next {n : ℕ} {A B D : Finset V} {l r a b : V}
      (p : Branch A B D l r) (ca : Link G A l r) (cb : Link G B l r)
      (left : ∀ z, G.Adj l z → z = a ∨ z ∈ A ∪ B)
      (right : ∀ z, G.Adj r z → z = b ∨ z ∈ A ∪ B)
      (first : Tower G n A) (second : Tower G n B) : Tower G (n+1) D

/-- The attacker may choose an edge in each successive round. The defender must
keep the number in the marked region unchanged throughout. -/
def Lasts (G : SimpleGraph V) (F : Set (Finset V)) (D : Finset V) :
    ℕ → Finset V → Prop
  | 0, _ => True
  | n+1, U => ∀ x y, G.Adj x y → ∃ W ∈ F, defense G U W x y ∧
      mass D W = mass D U ∧ Lasts G F D n W

variable {G : SimpleGraph V} {F : Set (Finset V)} {n m k : ℕ}
  {U W A B D : Finset V} {l r a b x y : V}

theorem singleton_bound (x : V) (F : Set (Finset V)) : Bound G F {x} 0 := by
  intro U _
  refine ⟨Nat.zero_le _,?_⟩
  intro eq W _ f _ i j hi _ s
  have pos : 0 < mass {x} U := card_pos.mpr ⟨i,mem_inter.mpr ⟨s.src,hi⟩⟩
  omega

theorem Tower.lower (top : Tower G n D) (h : Closed G F) : Bound G F D (base n) := by
  induction top with
  | leaf x => exact singleton_bound x F
  | next p ca cb left right _ _ ha hb =>
    exact fork_bound p ca cb ha hb h left right

theorem Tower.order (top : Tower G n D) : D.card = base n + 2^n := by
  induction top with
  | leaf x => simp [base]
  | next p ca cb left right _ _ ha hb =>
    rw [p.parts,card_insert_of_notMem (by simp [p.diff,p.lout]),card_insert_of_notMem p.rout,
      card_union_of_disjoint p.sep,ha,hb,base,pow_succ]
    omega

theorem cannot_leave (bound : Bound G F D k) (hu : U ∈ F)
    (eq : mass D U = k) (last : Lasts G F D (m+1) U)
    (i : x ∈ D) (o : y ∉ D) (e : G.Adj x y) : x ∈ U := by
  obtain ⟨W,hw,d,q,_⟩ := last x y e
  obtain ⟨f,ok,u | u⟩ := defense_arcs d
  · exact u.src
  · exact (sealed_reverse ((bound U hu).2 eq _ hw f ok) q o i u).src

def Touch (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∃ x ∈ D, ∃ y ∉ D, G.Adj x y

theorem smaller (p : Branch A B D l r) (ca : Link G A l r) (cb : Link G B l r)
    (ha : Bound G F A k) (hb : Bound G F B k) (closed : Closed G F)
    (hD : Bound G F D (2*k+2)) (hit : Touch G D)
    (hu : U ∈ F) (eq : mass D U = 2*k+2)
    (last : Lasts G F D (m+1) U) : mass A U = k := by
  obtain ⟨x,hx,y,hy,e⟩ := hit
  have h := cannot_leave hD hu eq last hx hy e
  refine ((fork_min p ca cb ha hb closed hu).2 eq ?_).2.2.1
  rw [p.parts] at hx
  rcases mem_insert.mp hx with g | g
  · exact Or.inl (g ▸ h)
  rcases mem_insert.mp g with g | g
  · exact Or.inr (g ▸ h)
  · exact False.elim (hy (inside p ca cb g e))

theorem shadow (p : Branch A B D l r) (ca : Link G A l r) (cb : Link G B l r)
    (ha : Bound G F A k) (hb : Bound G F B k) (closed : Closed G F)
    (hD : Bound G F D (2*k+2)) (hit : Touch G D)
    (hu : U ∈ F) (eq : mass D U = 2*k+2)
    (last : Lasts G F D (m+1) U) : Lasts G F A m U := by
  induction m generalizing U with
  | zero => trivial
  | succ m ih =>
    have a := smaller p ca cb ha hb closed hD hit hu eq last
    intro x y e
    obtain ⟨W,hw,d,q,t⟩ := last x y e
    have b := smaller p ca cb ha hb closed hD hit hw (q.trans eq) t
    exact ⟨W,hw,d,b.trans a.symm,ih hw (q.trans eq) t⟩

theorem Tower.deadline (top : Tower G n D) (h : Closed G F) (hit : Touch G D)
    (hu : U ∈ F) (eq : mass D U = base n) : ¬Lasts G F D (n+1) U := by
  intro last
  induction top with
  | leaf x =>
    obtain ⟨v,hv,y,hy,e⟩ := hit
    have z := cannot_leave (singleton_bound x F) hu eq last hv hy e
    have pos : 0 < mass {x} U := card_pos.mpr ⟨v,mem_inter.mpr ⟨z,hv⟩⟩
    simp only [base] at eq
    omega
  | next p ca cb left right first second ih _ =>
    have ha := first.lower h
    have hb := second.lower h
    have hd := fork_bound p ca cb ha hb h left right
    have sh := shadow p ca cb ha hb h hd hit hu eq last
    have a := smaller p ca cb ha hb h hd hit hu eq last
    obtain ⟨x,hx,e⟩ := ca.left
    exact ih ⟨x,hx,_,fun t => p.lout (mem_union_left _ t),e⟩ a sh

theorem guard_bound (top : Tower G n D) {k : ℕ} (win : canGuard G k) :
    base n ≤ k := by
  obtain ⟨m,hm,F,⟨U,hu⟩,hf⟩ := win
  have h : Closed G F := fun A ha => (hf A ha).2.2
  have s : mass D U ≤ U.card := card_le_card inter_subset_left
  exact ((top.lower h U hu).1.trans s).trans ((hf U hu).1.le.trans hm)

end EVC.Delay

/-
4. Finite weighted walks and forced path current

On a fixed finite graph of states one can perturb nonnegative cycle costs by a
secondary cost which is nonnegative on the zero cycles. A second application pays
for bad transitions. A path of good transitions can be closed at zero total cost.
-/

namespace EVC.Charge
open Finset
variable {V : Type} {R : V → V → Prop} {a b c : V} {l m : List V}

inductive Walk (R : V → V → Prop) : V → V → List V → Prop where
  | stop {a : V} : Walk R a a []
  | more {a b c : V} {l : List V} (e : R a b) (rest : Walk R b c l) : Walk R a c (a::l)

theorem Walk.join (u : Walk R a b l) (v : Walk R b c m) : Walk R a c (l++m) := by
  induction u with
  | stop => exact v
  | more e _ ih => exact .more e (ih v)

theorem Walk.cut (u : Walk R a c (l++b::m)) : Walk R a b l ∧ Walk R b c (b::m) := by
  induction l generalizing a with
  | nil =>
    cases u with
    | more e rest => exact ⟨.stop,.more e rest⟩
  | cons v l ih =>
    cases u with
    | more e rest =>
      obtain ⟨h,k⟩ := ih rest
      exact ⟨.more e h,k⟩

theorem twice (h : ¬ l.Nodup) :
    ∃ (u : List V) (v : V) (p q : List V), l = u ++ v::(p ++ v::q) := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    by_cases w : x ∈ l
    · obtain ⟨p,q,rfl⟩ := List.append_of_mem w
      exact ⟨[],x,p,q,rfl⟩
    obtain ⟨u,v,p,q,rfl⟩ := ih fun d => h (List.nodup_cons.mpr ⟨w,d⟩)
    exact ⟨x::u,v,p,q,rfl⟩

def score (w : V → ℤ) (l : List V) := (l.map w).sum

theorem score_split (w : V → ℤ) (u : List V) (v : V) (p q : List V) :
    score w (u ++ v::(p ++ v::q)) = score w (v::p) + score w (u ++ v::q) := by
  simp only [score,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  omega

theorem Walk.induct {P : V → V → List V → Prop}
    (base : ∀ x y l, Walk R x y l → l.Nodup → P x y l)
    (add : ∀ x y u v p q, P v v (v::p) → P x y (u ++ v::q) → P x y (u ++ v::(p ++ v::q)))
    (h : Walk R a b l) : P a b l := by
  induction k : l.length using Nat.strong_induction_on generalizing l a b with
  | h n ih =>
    by_cases s : l.Nodup
    · exact base _ _ _ h s
    obtain ⟨u,v,p,q,rfl⟩ := twice s
    obtain ⟨i,j⟩ := h.cut
    have m : Walk R v b ((v::p) ++ v::q) := j
    obtain ⟨c,d⟩ := m.cut
    refine add _ _ _ _ _ _ (ih _ ?_ c rfl) (ih _ ?_ (i.join d) rfl) <;>
      simp only [List.length_append,List.length_cons] at * <;> omega

variable [Fintype V]

def bound (w : V → ℤ) := ∑ i, |w i|

theorem small (w : V → ℤ) (h : l.Nodup) : -bound w ≤ score w l := by
  classical
  let g (x : V) := |w x|
  have h1 : -score w l ≤ score g l := by
    clear h
    induction l with
    | nil => simp [score]
    | cons x l ih =>
      have eq (f : V → ℤ) : score f (x::l) = f x + score f l := by simp [score]
      rw [eq,eq]
      have p : -w x ≤ g x := neg_le_abs _
      omega
  have h2 : score g l ≤ bound w := by
    unfold score
    rw [← List.sum_toFinset _ h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => abs_nonneg _)
  omega

def Good (R : V → V → Prop) (w : V → ℤ) :=
  ∀ ⦃a l⦄, Walk R a a l → 0 ≤ score w l

theorem interval {w : V → ℤ} (h : Good R w) (u : Walk R a b l) :
    -bound w ≤ score w l := by
  suffices t : -bound w ≤ score w l ∧ (a = b → 0 ≤ score w l) from t.1
  refine Walk.induct (P := fun x y l => -bound w ≤ score w l ∧
    (x = y → 0 ≤ score w l)) ?_ ?_ u
  · intro x y u hu nd
    exact ⟨small w nd,fun he => h (he ▸ hu)⟩
  intro x y t v p q e f
  rw [score_split]
  exact ⟨le_trans f.1 (le_add_of_nonneg_left (e.2 rfl)),fun he => add_nonneg (e.2 rfl) (f.2 he)⟩

end EVC.Charge

namespace EVC.Charge
open Finset
variable {V : Type} {R : V → V → Prop} {a b : V} {l : List V}

def adjust (k : ℤ) (X Y : V → ℤ) (v : V) := k * X v + Y v

theorem adjust_sum (k : ℤ) (X Y : V → ℤ) (l : List V) :
    score (adjust k X Y) l = k * score X l + score Y l := by
  induction l with
  | nil => simp [score]
  | cons x l ih =>
    simp only [score,List.map_cons,List.sum_cons] at *
    rw [ih,adjust]
    ring

variable [Fintype V] {X Y Z : V → ℤ} {k j : ℤ}

theorem bound_nn (w : V → ℤ) : 0 ≤ bound w :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem perturb (gx : Good R X)
    (gy : ∀ ⦃a l⦄, Walk R a a l → score X l = 0 → 0 ≤ score Y l)
    (big : bound Y < k) (u : Walk R a a l) :
    0 ≤ score (adjust k X Y) l ∧
      (score (adjust k X Y) l = 0 → score X l = 0 ∧ score Y l = 0) := by
  suffices w : a = a → 0 ≤ score (adjust k X Y) l ∧
      (score (adjust k X Y) l = 0 → score X l = 0 ∧ score Y l = 0) from w rfl
  refine Walk.induct (P := fun a b l => a = b → 0 ≤ score (adjust k X Y) l ∧
      (score (adjust k X Y) l = 0 → score X l = 0 ∧ score Y l = 0)) ?_ ?_ u
  · rintro a _ l w h rfl
    have n := gx w
    rw [adjust_sum]
    by_cases zero : score X l = 0
    · rw [zero,mul_zero,zero_add]
      exact ⟨gy w zero,fun t => ⟨rfl,t⟩⟩
    have g := Int.mul_le_mul_of_nonneg_left (show 1 ≤ score X l by omega)
      (le_trans (bound_nn Y) big.le)
    rw [mul_one] at g
    have s := small Y h
    omega
  intro x y p v q r h m hx
  rw [score_split,score_split X,score_split Y]
  obtain ⟨h1,h2⟩ := h rfl
  obtain ⟨g1,g2⟩ := m hx
  refine ⟨add_nonneg h1 g1,fun e => ?_⟩
  obtain ⟨a,b⟩ := h2 (by omega)
  obtain ⟨c,d⟩ := g2 (by omega)
  omega

omit [Fintype V] in
theorem neg_score (w : V → ℤ) (l : List V) : score (-w) l = -score w l := by
  induction l with
  | nil => simp [score]
  | cons x l ih =>
    simp only [score,List.map_cons,List.sum_cons,Pi.neg_apply] at *
    omega

theorem charge (gx : Good R X)
    (gy : ∀ ⦃a l⦄, Walk R a a l → score X l = 0 → 0 ≤ score Y l)
    (gz : ∀ ⦃a l⦄, Walk R a a l → score X l = 0 → score Y l = 0 → score Z l = 0)
    (big : bound Y < k) (fine : bound (-Z) < j) (u : Walk R a b l) :
    score Z l ≤ j * (k * score X l + score Y l) + bound (adjust j (adjust k X Y) (-Z)) := by
  have first : Good R (adjust k X Y) := fun _ _ v => (perturb gx gy big v).1
  have second : ∀ ⦃a l⦄, Walk R a a l → score (adjust k X Y) l = 0 → 0 ≤ score (-Z) l := by
    intro a f v e
    obtain ⟨x,y⟩ := (perturb gx gy big v).2 e
    rw [neg_score,gz v x y,neg_zero]
  have g : Good R (adjust j (adjust k X Y) (-Z)) :=
    fun _ _ v => (perturb first second fine v).1
  have w := interval g u
  rw [adjust_sum,adjust_sum,neg_score] at w
  omega

end EVC.Charge

namespace EVC.Charge
open Finset
variable {A : Type} {R : A → A → Prop} {T : ℕ} {f : ℤ → A} {l : List A} {a b : A}

def total (T : ℕ) (u : ℤ → ℤ) : ℤ := ∑ i ∈ range T, u i

def Repeats (T : ℕ) (f : ℤ → A) := ∀ t, f (t+T) = f t

structure Orbit (R : A → A → Prop) (T : ℕ) (f : ℤ → A) : Prop where
  pos : 0 < T
  rep : Repeats T f
  step : ∀ t, R (f t) (f (t+1))

theorem tail_total (n : ℕ) (u : ℤ → ℤ) :
    total (n+1) u = u 0 + total n (fun t => u (t+1)) := by
  unfold total
  rw [sum_range_succ']
  simp [add_comm]

theorem Repeats.shift_one {u : ℤ → ℤ} (h : Repeats T u) :
    total T (fun t => u (t+1)) = total T u := by
  have a := tail_total T u
  unfold total at *
  rw [sum_range_succ] at a
  have b := h 0
  rw [zero_add] at b
  omega

theorem Repeats.shift {u : ℤ → ℤ} (h : Repeats T u) (z : ℤ) :
    total T (fun t => u (t+z)) = total T u := by
  have step (i : ℤ) : total T (fun t => u (t+(i+1))) = total T (fun t => u (t+i)) := by
    have w : Repeats T (fun t => u (t+i)) :=
      fun t => by dsimp; rw [add_right_comm,h]
    simpa only [add_assoc,add_comm (1:ℤ) i] using w.shift_one
  induction z using Int.induction_on with
  | zero => simp
  | succ i ih => exact (step _).trans ih
  | pred i ih =>
    have b := step (-(i:ℤ)-1)
    rw [sub_add_cancel] at b
    exact b.symm.trans ih

theorem Repeats.ext_zero {u : ℤ → ℤ} (h : Repeats T u) (p : 0 < T)
    (nn : ∀ t, 0 ≤ u t) (e : total T u = 0) (t : ℤ) : u t = 0 := by
  rw [← h.shift t] at e
  have w := (sum_eq_zero_iff_of_nonneg (s := range T) (f := fun i : ℕ => u (i+t))
    (fun _ _ => nn _)).mp e 0 (mem_range.mpr p)
  simpa using w

def trail (f : ℤ → A) (z : ℤ) (n : ℕ) : List A :=
  (List.range n).map (fun i : ℕ => f (z+i))

theorem trail_succ (f : ℤ → A) (z : ℤ) (n : ℕ) :
    trail f z (n+1) = f z :: trail f (z+1) n := by
  simp only [trail,List.range_succ_eq_map,List.map_cons,List.map_map,Function.comp_def,
    Nat.cast_zero,Nat.cast_succ,add_zero,add_assoc,add_comm (1 : ℤ)]

theorem trail_weight (f : ℤ → A) (z : ℤ) (n : ℕ) (w : A → ℤ) :
    score w (trail f z n) = total n (fun t => w (f (z+t))) := by
  induction n generalizing z with
  | zero => simp [score,trail,total]
  | succ n ih =>
    rw [trail_succ,tail_total,show ∀ x l, score w (x::l) = w x + score w l by
      intros; simp [score],ih]
    simp only [add_zero,add_assoc,add_comm (1 : ℤ)]

theorem trail_walk (h : ∀ t, R (f t) (f (t+1))) (z : ℤ) (n : ℕ) :
    Walk R (f z) (f (z+n)) (trail f z n) := by
  induction n generalizing z with
  | zero => simpa [trail] using (Walk.stop (R:=R) (a:=f z))
  | succ n ih =>
    rw [trail_succ,show z+(↑(n+1 : ℕ) : ℤ) = z+1+n by omega]
    exact .more (h _) (ih _)

theorem Orbit.walk (h : Orbit R T f) : Walk R (f 0) (f 0) (trail f 0 T) := by
  have m := trail_walk h.step 0 T
  rw [h.rep] at m
  exact m

theorem Walk.first (h : Walk R a b l) (p : 0 < l.length) : l[0]?.getD b = a := by
  cases h with
  | stop => simp at p
  | more => rfl

theorem Walk.adj (h : Walk R a b l) (i : ℕ) (hi : i < l.length) :
    R (l[i]?.getD b) (l[i+1]?.getD b) := by
  induction h generalizing i with
  | stop => simp at hi
  | @more x y z l e k ih =>
    cases i with
    | succ j => exact ih j (by simpa using hi)
    | zero =>
      cases k
      · exact e
      · exact e

def periodicList (l : List A) (a : A) (t : ℤ) := l[(t % l.length).toNat]?.getD a

theorem periodicList_at (a : A) (l : List A) (i : ℕ) (hi : i < l.length) :
    periodicList l a i = l[i]?.getD a := by
  unfold periodicList
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.toNat_natCast]

theorem Walk.repeat (h : Walk R a a l) (p : 0 < l.length) :
    Orbit R l.length (periodicList l a) := by
  have hp : (0:ℤ) < l.length := by omega
  refine ⟨p,fun t => by simp [periodicList],?_⟩
  intro t
  have n := Int.emod_nonneg t hp.ne'
  have b := Int.emod_lt_of_pos t hp
  unfold periodicList
  have w := h.adj (t % l.length).toNat (by omega)
  rw [Int.add_emod t 1]
  by_cases one : l.length = 1
  · have a0 := h.first p
    simp [one] at w a0 ⊢
    rw [a0] at w ⊢
    exact w
  rw [Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ 1) (by omega : (1:ℤ) < l.length)]
  by_cases y : t % l.length + 1 = l.length
  · rw [y,Int.emod_self,Int.toNat_zero,h.first p]
    rw [show (t % l.length).toNat+1 = l.length by omega,List.getElem?_eq_none (le_refl l.length)] at w
    exact w
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ t % l.length + 1) (by omega : t % l.length + 1 < l.length),
    show (t % l.length + 1).toNat = (t % l.length).toNat + 1 by omega]
  exact w

theorem trail_identity (l : List A) (a : A) : trail (periodicList l a) 0 l.length = l := by
  apply List.ext_getElem
  · simp [trail]
  intro i h k
  simp only [trail,List.getElem_map,List.getElem_range,zero_add,periodicList_at a l i k,
    List.getElem?_eq_getElem k,Option.getD_some]

theorem score_period (l : List A) (a : A) (w : A → ℤ) :
    score w l = total l.length (fun t => w (periodicList l a t)) := by
  simpa [trail_identity] using trail_weight (periodicList l a) 0 l.length w

end EVC.Charge

/-
Count crossings with signs. By inspecting a path from its far end one can force
net receipts at its entrance. Iterate and extract a closed play by finiteness.
-/

namespace EVC.Current
open OMA.S_arxiv_2504_04897 EVC.Delay Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {U W D : Finset V} {x y a b : V} {f : U ≃ W}

def χ (D : Finset V) (v : V) : ℤ := if v ∈ D then 1 else 0

theorem weight (U D : Finset V) :
    ∑ z : ↥U, χ D z.val = (mass D U : ℤ) := by
  change (∑ z ∈ U.attach, χ D z.val) = _
  rw [Finset.sum_attach]
  unfold χ mass
  simp

def pathFlow (x y a b : V) : ℤ :=
  (if a = x ∧ b = y then 1 else 0) - (if b = x ∧ a = y then 1 else 0)

def value (x y : V) (f : U ≃ W) : ℤ := ∑ z : ↥U, pathFlow x y z.val (f z).val

omit [DecidableEq V] in
theorem collect {g : ↥U → V} (inj : Function.Injective g) (p : ↥U → Prop)
    [DecidablePred p] {z : ↥U} (hz : p z) (uniq : ∀ j, p j → g j = g z) :
    (∑ j, if p j then (1:ℤ) else 0) = 1 := by
  rw [Finset.sum_eq_single z]
  · simp [hz]
  · intro t _ h; simp [show ¬p t from fun e => h (inj (uniq t e))]
  · simp

theorem value_one (s : Sends f x y) (ny : y ∉ U) : value x y f = 1 := by
  obtain ⟨z,rfl,rfl⟩ := s
  unfold value pathFlow
  rw [Finset.sum_sub_distrib]
  have h : ∀ j : U, j.val ≠ (f z).val := fun j e => ny (e ▸ j.property)
  simp only [h,and_false,if_false,sum_const_zero,sub_zero]
  exact collect (g := fun t => t.val) Subtype.val_injective _ (z := z)
    ⟨rfl,rfl⟩ (fun _ e => e.1)

theorem tally (f : U ≃ W) (D : Finset V) :
    (∑ z, (χ D (f z).val - χ D z.val)) = (mass D W : ℤ) - mass D U := by
  rw [Finset.sum_sub_distrib,Equiv.sum_comp f (fun z : W => χ D z.val),weight,weight]

def Boundary (G : SimpleGraph V) (D : Finset V) (x y a b : V) : Prop :=
  x ∉ D ∧ y ∈ D ∧ a ∈ D ∧ b ∉ D ∧ x ≠ b ∧
    ∀ i ∈ D, ∀ j ∉ D, G.Adj i j → (i = y ∧ j = x) ∨ (i = a ∧ j = b)

theorem step_chi (h : Boundary G D x y a b) {i j : V} (e : j = i ∨ G.Adj i j) :
    χ D j - χ D i = pathFlow x y i j - pathFlow a b i j := by
  obtain ⟨nx,hy,ha,nb,xb,c⟩ := h
  have n1 : x ≠ y := fun q => nx (q.symm ▸ hy)
  have n2 : a ≠ b := fun q => nb (q ▸ ha)
  have n3 : a ≠ x := fun q => nx (q ▸ ha)
  have n4 : y ≠ b := fun q => nb (q ▸ hy)
  rcases e with rfl | e
  · simp [pathFlow]
  by_cases hi : i ∈ D
  · by_cases hj : j ∈ D
    · have ix : i ≠ x := fun q => nx (q ▸ hi)
      have jx : j ≠ x := fun q => nx (q ▸ hj)
      have ib : i ≠ b := fun q => nb (q ▸ hi)
      have jb : j ≠ b := fun q => nb (q ▸ hj)
      simp [χ,pathFlow,ix,jx,ib,jb,hi,hj]
    rcases c i hi j hj e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp [χ,pathFlow,nx,hy,Ne.symm n1,xb,Ne.symm n3,n4]
    · simp [χ,pathFlow,nb,ha,n3,Ne.symm xb,Ne.symm n2]
  · by_cases hj : j ∈ D
    · rcases c j hj i hi e.symm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · simp [χ,pathFlow,nx,hy,n1,Ne.symm n3,n4,xb]
      · simp [χ,pathFlow,nb,ha,Ne.symm xb,n3,n2]
    have iy : i ≠ y := fun q => hi (q.symm ▸ hy)
    have jy : j ≠ y := fun q => hj (q.symm ▸ hy)
    have ia : i ≠ a := fun q => hi (q.symm ▸ ha)
    have ja : j ≠ a := fun q => hj (q.symm ▸ ha)
    simp [χ,pathFlow,iy,jy,ia,ja,hi,hj]

theorem balance (h : Boundary G D x y a b) (ok : Legal G f) :
    (mass D W : ℤ) - mass D U = value x y f - value a b f := by
  rw [← tally f, value,value,← Finset.sum_sub_distrib]
  exact sum_congr rfl fun i _ => step_chi h (ok i)

end EVC.Current

namespace EVC.Current
open OMA.S_arxiv_2504_04897 EVC.Delay Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {F : Set (Finset V)}
  {U W Z : Finset V} {x y : V} {v : ℕ → V} {D : ℕ → Finset V} {n : ℕ}

structure Track (G : SimpleGraph V) (n : ℕ) (v : ℕ → V) (D : ℕ → Finset V) : Prop where
  start : D 0 = ∅
  more : ∀ i < n, D (i+1) = insert (v (i+1)) (D i)
  new : ∀ i < n, v (i+1) ∉ D i
  edges : ∀ i < n, G.Adj (v i) (v (i+1))
  cuts : ∀ i < n, 0 < i → Boundary G (D i) (v 0) (v 1) (v i) (v (i+1))

inductive Run (G : SimpleGraph V) (F : Set (Finset V)) (x y : V) :
    Finset V → Finset V → ℕ → ℤ → Prop where
  | nil {U : Finset V} (u : U ∈ F) : Run G F x y U U 0 0
  | cons {U W Z : Finset V} {t : ℕ} {b : ℤ} (u : U ∈ F)
      (f : U ≃ W) (ok : Legal G f) (rest : Run G F x y W Z t b) :
      Run G F x y U Z (t+1) (value x y f + b)

theorem Run.first {t b} (s : Run G F x y U W t b) : U ∈ F := by
  cases s <;> assumption

theorem change_mass {q : V} {A : Finset V} (h : q ∉ A) (U : Finset V) :
    mass (insert q A) U = mass A U + (if q ∈ U then 1 else 0) := by
  unfold mass
  by_cases e : q ∈ U
  · have w : U ∩ insert q A = insert q (U ∩ A) := by
      ext i
      by_cases b : i = q <;> simp [b,e]
    rw [w,card_insert_of_notMem (by simp [h]),if_pos e]
  · have w : U ∩ insert q A = U ∩ A := by
      ext i
      by_cases b : i = q <;> simp [b,e]
    rw [w,if_neg e,Nat.add_zero]

theorem Track.flow (p : Track G n v D) {i : ℕ} (hi : i < n) {f : U ≃ W}
    (ok : Legal G f) :
    (mass (D i) W : ℤ) - mass (D i) U = value (v 0) (v 1) f - value (v i) (v (i+1)) f := by
  cases i with
  | zero => simp [p.start,mass]
  | succ j => exact balance (p.cuts _ hi (Nat.succ_pos _)) ok

theorem Track.force (p : Track G n v D) (c : Closed G F) (u : U ∈ F) (j : ℕ) (h : j ≤ n) :
    ∃ Z t b, Run G F (v 0) (v 1) U Z t b ∧ t ≤ j ∧ (j : ℤ) - mass (D j) U ≤ b := by
  induction j generalizing U with
  | zero => exact ⟨U,0,0,.nil u,le_rfl,by simp [p.start,mass]⟩
  | succ i ih =>
    have hi : i < n := h
    have r := change_mass (p.new i hi) U
    rw [← p.more i hi] at r
    by_cases q : v (i+1) ∈ U
    · rw [if_pos q] at r
      obtain ⟨Z,t,b,s,bh,bs⟩ := ih u hi.le
      exact ⟨Z,t,b,s,by omega,by omega⟩
    rw [if_neg q] at r
    obtain ⟨W,w,d⟩ := c U u _ _ (p.edges i hi)
    obtain ⟨f,ok,arc⟩ := defense_arcs d
    have e := p.flow hi ok
    rw [value_one (arc.resolve_right (fun a => q a.src)) q] at e
    obtain ⟨Z,t,b,s,bh,bs⟩ := ih w hi.le
    exact ⟨Z,t+1,_,.cons u f ok s,by omega,by omega⟩

end EVC.Current

namespace EVC.Current
open OMA.S_arxiv_2504_04897 EVC.Delay EVC.Charge Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {F : Set (Finset V)}
  {U W Z : Finset V} {x y : V} {v : ℕ → V} {D : ℕ → Finset V} {n t s : ℕ} {b a : ℤ}

theorem Run.append (h : Run G F x y U W t b) (k : Run G F x y W Z s a) :
    Run G F x y U Z (s+t) (b+a) := by
  induction h with
  | nil => simpa using k
  | cons u f ok _ ih =>
    rw [← Nat.add_assoc,Int.add_assoc]
    exact .cons u f ok (ih k)

theorem Run.last (h : Run G F x y U W t b) : W ∈ F := by
  induction h with
  | nil u => exact u
  | cons _ _ _ _ ih => exact ih

theorem recurrent {X : Type} [Finite X] (r : X → X → Prop) (tr : ∀ ⦃x y z⦄, r x y → r y z → r x z)
    (h : ∀ x, ∃ y, r x y) (z : X) : ∃ x, r x x := by
  choose f hf using h
  let g : ℕ → X := fun i => f^[i] z
  have step (i : ℕ) : r (g i) (g (i+1)) := by
    change r (f^[i] z) (f^[i+1] z)
    rw [Function.iterate_succ_apply']
    exact hf _
  have inc (i j : ℕ) (e : i < j) : r (g i) (g j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases u : i = j
      · subst j; exact step _
      exact tr (ih (by omega)) (step _)
  have no : ¬ Function.Injective g := by
    intro H
    let _ : Finite ℕ := Finite.of_injective g H
    exact not_finite ℕ
  unfold Function.Injective at no
  push Not at no
  obtain ⟨i,j,e,d⟩ := no
  rcases lt_or_gt_of_ne d with h|h
  · exact ⟨_,e ▸ inc i j h⟩
  · exact ⟨_,e ▸ inc j i h⟩

theorem Track.closed_run [Fintype V] (p : Track G n v D) (c : Closed G F) (u : U ∈ F)
    {H : ℤ} (pos : 0 < H) (holes : ∀ W ∈ F, H ≤ (n : ℤ) - mass (D n) W) :
    ∃ W t b, Run G F (v 0) (v 1) W W t b ∧ 0 < t ∧ H*t ≤ n*b := by
  let r (A B : ↥F) := ∃ t b, Run G F (v 0) (v 1) A.val B.val t b ∧ 0 < t ∧ H*t ≤ n*b
  have tr : ∀ ⦃x y z⦄, r x y → r y z → r x z := by
    rintro A B C ⟨t,b,h,d,e⟩ ⟨s,a,k,w,z⟩
    exact ⟨_,_,h.append k,by omega,by rw [Nat.cast_add,mul_add,mul_add]; omega⟩
  have h (A : ↥F) : ∃ B, r A B := by
    obtain ⟨W,t,b,g,l,k⟩ := p.force c A.property n le_rfl
    have e := (holes A.val A.property).trans k
    refine ⟨⟨W,g.last⟩,t,b,g,?_,?_⟩
    · cases g with
      | nil => omega
      | cons => omega
    exact (Int.mul_le_mul_of_nonneg_left (by omega : (t:ℤ) ≤ n) pos.le).trans
      (by rw [mul_comm H]; exact Int.mul_le_mul_of_nonneg_left e (Int.natCast_nonneg _))
  obtain ⟨W,w⟩ := recurrent r tr h ⟨U,u⟩
  exact ⟨_,w⟩

structure Round (G : SimpleGraph V) (F : Set (Finset V)) where
  src : Finset V
  dst : Finset V
  valid : src ∈ F
  travel : src ≃ dst
  ok : Legal G travel

def followed (s t : Round G F) := s.dst = t.src

def current (x y : V) (s : Round G F) := value x y s.travel

theorem Run.expand (h : Run G F x y U W t b) :
    ∃ l : List (Round G F), l.length = t ∧ score (current x y) l = b ∧
      ∀ z : Round G F, z.src = W → ∃ p : Round G F, p.src = U ∧ Walk followed p z l := by
  induction h with
  | nil => exact ⟨[],rfl,rfl,fun z w => ⟨z,w,.stop⟩⟩
  | @cons U W Z t b u f ok _ ih =>
    obtain ⟨l,rfl,rfl,h⟩ := ih
    let s : Round G F := ⟨U,W,u,f,ok⟩
    refine ⟨s::l,rfl,?_,?_⟩
    · simp [score,current,s]
    intro z w
    obtain ⟨p,e,k⟩ := h z w
    exact ⟨s,rfl,.more e.symm k⟩

theorem Track.periodic [Fintype V] (p : Track G n v D) (c : Closed G F) (u : U ∈ F)
    {H : ℤ} (pos : 0 < H) (holes : ∀ W ∈ F, H ≤ (n : ℤ) - mass (D n) W) :
    ∃ T, ∃ f : ℤ → Round G F, Orbit followed T f ∧
      H*T ≤ n * total T (fun t => current (v 0) (v 1) (f t)) := by
  obtain ⟨W,t,b,s,h,k⟩ := p.closed_run c u pos holes
  obtain ⟨l,rfl,rfl,d⟩ := s.expand
  let z : Round G F := ⟨W,W,s.first,Equiv.refl _,fun _ => .inl rfl⟩
  obtain ⟨a,e,w⟩ := d z rfl
  obtain ⟨m,j,g⟩ := d a e
  have ma : m = a := by
    have fst {x y : Round G F} {r : List (Round G F)} (g : Walk followed x y r) (h : 0 < r.length) :
        r.head? = some x := by
      cases g with
      | stop => simp at h
      | more => rfl
    exact Option.some.inj ((fst g h).symm.trans (fst w h))
  subst m
  rw [score_period l a] at k
  exact ⟨_,_,g.repeat h,k⟩

end EVC.Current

namespace EVC.Charge
open Finset
variable {A : Type} {R : A → A → Prop} {T : ℕ} {f : ℤ → A} {l : List A} {a b : A}
  {X Y W : A → ℤ} {k j : ℤ}

theorem score_join (w : A → ℤ) (p q : List A) : score w (p++q) = score w p + score w q := by
  simp [score]

theorem score_cons (w : A → ℤ) (a : A) (p : List A) : score w (a::p) = w a + score w p := by
  simp [score]

theorem Good.whole (h : Good R W) (m : Orbit R T f) :
    0 ≤ total T (fun t => W (f t)) := by
  have u := h m.walk
  rw [trail_weight] at u
  simpa only [zero_add] using u

theorem of_orbit (h : ∀ T f, Orbit R T f → 0 ≤ total T (fun t => W (f t))) :
    Good R W := by
  intro a l w
  by_cases p : 0 < l.length
  · rw [score_period l a]
    exact h _ _ (w.repeat p)
  rw [List.length_eq_zero_iff.mp (by omega : l.length = 0)]
  simp [score]

theorem second_of_orbit (h : ∀ T f, Orbit R T f → total T (fun t => X (f t)) = 0 →
    0 ≤ total T (fun t => Y (f t))) (w : Walk R a a l) (e : score X l = 0) :
    0 ≤ score Y l := by
  by_cases p : 0 < l.length
  · rw [score_period l a] at e ⊢
    exact h _ _ (w.repeat p) e
  rw [List.length_eq_zero_iff.mp (by omega : l.length = 0)]
  simp [score]

def LeanEdge (R : A → A → Prop) (W : A → ℤ) (a b : A) :=
  ∃ l, Walk R b a l ∧ W a + score W l = 0

noncomputable def toll (R : A → A → Prop) (W : A → ℤ) (a b : A) : ℤ := by
  classical
  exact if LeanEdge R W a b then 0 else 1

theorem toll_nonneg (R : A → A → Prop) (W : A → ℤ) (a b : A) : 0 ≤ toll R W a b := by
  unfold toll; split <;> omega

theorem Orbit.free (h : Orbit R T f) (z : total T (fun t => W (f t)) = 0) (t : ℤ) :
    LeanEdge R W (f t) (f (t+1)) := by
  have v : Repeats T (fun u => W (f u)) := by intro i; dsimp; rw [h.rep]
  have g := v.shift t
  rw [show (fun u => W (f (u+t))) = fun u => W (f (t+u)) by
    funext i; rw [add_comm i]] at g
  have y := trail_weight f t T W
  rw [g,z] at y
  have hp := h.pos
  cases T with
  | zero => omega
  | succ m =>
    rw [trail_succ,score_cons] at y
    have w := trail_walk h.step (t+1) m
    rw [show t+1+m = t+(↑(m+1:ℕ) : ℤ) by omega,h.rep] at w
    exact ⟨_,w,y⟩

def nextPair (R : A → A → Prop) (u v : A × A) := R u.1 u.2 ∧ u.2 = v.1
def cost (W : A → ℤ) (u : A × A) := W u.1
noncomputable def debit (R : A → A → Prop) (W : A → ℤ) (u : A × A) := -toll R W u.1 u.2

theorem scaled [Fintype A] (h : Good R W) (large : bound (debit R W) < j) (u : Orbit R T f) :
    total T (fun t => toll R W (f t) (f (t+1))) ≤ j * total T (fun t => W (f t)) := by
  have dis {m : ℕ} {p : ℤ → A × A} (hp : Orbit (nextPair R) m p) :
      Orbit R m (fun t => (p t).1) :=
    ⟨hp.pos,fun t => congrArg Prod.fst (hp.rep t),
      fun t => (hp.step t).2 ▸ (hp.step t).1⟩
  have bx : Good (nextPair R) (cost W) := of_orbit (fun _ _ a => h.whole (dis a))
  have byy : ∀ ⦃a l⦄, Walk (nextPair R) a a l → score (cost W) l = 0 →
      0 ≤ score (debit R W) l := by
    intro a l h e
    refine second_of_orbit ?_ h e
    intro m p hp z
    apply sum_nonneg
    intro i _
    have e := (dis hp).free (W:=W) z i
    unfold debit toll
    dsimp only
    rw [(hp.step i).2,if_pos e,neg_zero]
  have good : Good (nextPair R) (adjust j (cost W) (debit R W)) :=
    fun _ _ w => (perturb bx byy large w).1
  let p (t : ℤ) := (f t,f (t+1))
  have ur : Orbit (nextPair R) T p := by
    refine ⟨u.pos,?_,fun t => ⟨u.step _,rfl⟩⟩
    intro t; unfold p; rw [u.rep,add_right_comm,u.rep]
  have m := good.whole ur
  simp only [total,adjust,cost,debit,p,sum_add_distrib,sum_neg_distrib,← mul_sum] at m
  rw [← sub_eq_add_neg] at m
  exact sub_nonneg.mp m

theorem refund (_h : ∀ t, R (f t) (f (t+1))) (z : ℤ) (n : ℕ)
    (p : ∀ i : ℕ, i < n → toll R W (f (z+i)) (f (z+i+1)) = 0) :
    ∃ l, Walk R (f (z+n)) (f z) l ∧ score W (trail f z n) + score W l = 0 := by
  induction n generalizing z with
  | zero => exact ⟨[],by simpa using (Walk.stop (a:=f z) (R:=R)),by simp [score,trail]⟩
  | succ n ih =>
    have c := p 0 (Nat.succ_pos _)
    rw [Nat.cast_zero,add_zero] at c
    unfold toll at c
    split at c
    · rename_i e
      obtain ⟨l,w,j⟩ := e
      obtain ⟨m,v,k⟩ := ih (z+1) (fun i d => by
        simpa only [Nat.cast_succ,add_assoc,add_comm (1:ℤ) (i:ℤ)] using p (i+1) (by omega))
      rw [show z+(↑(n+1:ℕ):ℤ) = z+1+n by omega,trail_succ,score_cons]
      exact ⟨_,v.join w,by rw [score_join]; omega⟩
    · omega

theorem optimal_extension (h : Orbit R T f) (z : ℤ) (n : ℕ) (hn : 0 < n)
    (p : ∀ i : ℕ, i < n → toll R W (f (z+i)) (f (z+i+1)) = 0) :
    ∃ m g, Orbit R m g ∧ total m (fun t => W (g t)) = 0 ∧
      ∀ i : ℕ, i < n → g i = f (z+i) := by
  obtain ⟨l,w,s⟩ := refund h.step z n p
  let a := trail f z n
  have len : a.length = n := by simp [a,trail]
  have k := (trail_walk h.step z n).join w
  have eq : score W (a++l) = 0 := by rw [score_join]; exact s
  rw [score_period _ (f z)] at eq
  refine ⟨_,_,k.repeat (by simp [trail]; omega),eq,?_⟩
  intro i hi
  change periodicList (a++l) _ _ = _
  rw [periodicList_at _ _ _ (by rw [List.length_append,len]; omega),
    List.getElem?_append_left (by omega : i < a.length),
    List.getElem?_eq_getElem (by omega : i < a.length)]
  simp only [Option.getD_some,a,trail,List.getElem_map,List.getElem_range]

end EVC.Charge

namespace EVC.Charge
open Finset
abbrev Wire := ℤ → ℤ
abbrev Test := ℤ → ℕ → Prop

def Clear (u : Wire) (z : ℤ) (m : ℕ) := ∀ i : ℕ, i < m → u (z+i) = 0

def Penalty (T : ℕ) (b : ℤ) (P : Test) :=
  ∃ u : Wire, Repeats T u ∧ (∀ t, 0 ≤ u t) ∧ total T u ≤ b ∧
    ∀ z m, Clear u z m → P z m

variable {T : ℕ} {a b : ℤ} {P Q : Test} {u w : Wire}

theorem total_add (T : ℕ) (u w : Wire) : total T (fun t => u t+w t) = total T u + total T w := by
  simp [total,sum_add_distrib]

theorem total_sub (T : ℕ) (u w : Wire) : total T (fun t => u t-w t) = total T u - total T w := by
  simp [total,sum_sub_distrib]

theorem total_mul (T : ℕ) (a : ℤ) (u : Wire) : total T (fun t => a*u t) = a * total T u := by
  simp [total,mul_sum]

theorem total_const (T : ℕ) (a : ℤ) : total T (fun _ => a) = T*a := by
  simp [total]

theorem total_le (T : ℕ) (h : ∀ t, u t ≤ w t) : total T u ≤ total T w :=
  Finset.sum_le_sum (fun _ _ => h _)

theorem total_nn (T : ℕ) (h : ∀ t, 0 ≤ u t) : 0 ≤ total T u :=
  Finset.sum_nonneg (fun _ _ => h _)

theorem Penalty.nn (h : Penalty T a P) : 0 ≤ a := by
  obtain ⟨_,_,e,k,_⟩ := h
  exact (total_nn T e).trans k

theorem Penalty.map (h : Penalty T a P) (m : a ≤ b) (imp : ∀ z k, P z k → Q z k) :
    Penalty T b Q := by
  obtain ⟨u,r,s,d,w⟩ := h
  exact ⟨u,r,s,d.trans m,fun z k p => imp _ _ (w z k p)⟩

theorem Penalty.cost (h : Penalty T a P) (m : a ≤ b) : Penalty T b P :=
  h.map m (fun _ _ => id)

theorem Penalty.both (h : Penalty T a P) (k : Penalty T b Q) :
    Penalty T (a+b) (fun z m => P z m ∧ Q z m) := by
  obtain ⟨u,r,s,d,w⟩ := h
  obtain ⟨v,r',s',d',w'⟩ := k
  refine ⟨fun t => u t + v t,fun t => by dsimp; rw [r t,r' t],
    fun t => add_nonneg (s _) (s' _),?_,?_⟩
  · rw [total_add]; exact add_le_add d d'
  · intro z m p
    constructor
    · apply w
      intro i e
      have t : u (z+i) + v (z+i) = 0 := p i e
      have := s (z+i); have := s' (z+i)
      omega
    · apply w'
      intro i e
      have t : u (z+i) + v (z+i) = 0 := p i e
      have := s (z+i); have := s' (z+i)
      omega

theorem Penalty.shifted (h : Penalty T a P) (d : ℤ) :
    Penalty T a (fun z m => P (z+d) m) := by
  obtain ⟨u,r,s,k,f⟩ := h
  refine ⟨fun t => u (t+d),fun t => by dsimp; rw [add_right_comm,r _],fun _ => s _,
    by rw [r.shift]; exact k,?_⟩
  intro z m p
  apply f; intro i e
  rw [add_right_comm]
  exact p i e

theorem Penalty.zero (T : ℕ) (all : ∀ z m, P z m) : Penalty T 0 P :=
  ⟨fun _ => 0,fun _ => rfl,fun _ => le_rfl,by simp [total],fun z m _ => all z m⟩

theorem Penalty.monitor (r : Repeats T u) (nn : ∀ t, 0 ≤ u t) :
    Penalty T (total T u) (Clear u) := ⟨u,r,nn,le_rfl,fun _ _ => id⟩

theorem Penalty.bad (h : Penalty T a P) (m : ℕ) (no : ∀ z, ¬ P z m) : (T:ℤ) ≤ m*a := by
  obtain ⟨u,r,s,k,f⟩ := h
  have pos (t : ℤ) : 1 ≤ ∑ i ∈ range m, u (t+i) := by
    have h' : ¬ Clear u t m := fun e => no _ (f t m e)
    unfold Clear at h'
    push Not at h'
    obtain ⟨i,w,b⟩ := h'
    exact le_trans (by have := s (t+i); omega : 1 ≤ u (t+i))
      (single_le_sum (f := fun j : ℕ => u (t+j)) (fun _ _ => s _) (mem_range.mpr w))
  have g := total_le T (u:=fun _ => 1) (w:=fun t => ∑ i ∈ range m, u (t+i)) pos
  rw [total_const,mul_one] at g
  unfold total at g
  rw [sum_comm] at g
  have e (i : ℕ) : (∑ j ∈ range T, u (↑j+i)) = total T u := r.shift i
  simp only [e,sum_const,card_range,nsmul_eq_mul] at g
  exact g.trans (Int.mul_le_mul_of_nonneg_left k (Int.natCast_nonneg m))

variable {A : Type} {R : A → A → Prop} {f : ℤ → A} {W : A → ℤ} {j : ℤ}

theorem optimal [Fintype A] (good : Good R W) (large : bound (debit R W) < j)
    (h : Orbit R T f) :
    Penalty T (j * total T (fun t => W (f t))) (fun z n => 0 < n →
      ∃ m g, Orbit R m g ∧ total m (fun t => W (g t)) = 0 ∧
        ∀ i : ℕ, i < n → g i = f (z+i)) := by
  refine ⟨fun t => toll R W (f t) (f (t+1)),?_,fun _ => toll_nonneg _ _ _ _,
    scaled good large h,fun z n c hn => optimal_extension h z n hn c⟩
  intro t
  dsimp; rw [h.rep,add_right_comm,h.rep]
end EVC.Charge

/-
5. Timed streams

On an optimal trajectory a reference stream occupies one residue class and a data
stream has one pulse per wide frame in a specified set of slots. Sliding a window
by a reference period proves the rigidity of the occupied data strip.
-/

namespace EVC.Charge
open Finset
variable {T n m : ℕ} {u : Wire} {b z a : ℤ}

def count (u : Wire) (z : ℤ) (n : ℕ) : ℤ := total n (fun t => u (z+t))

def Bit (u : Wire) := ∀ t, 0 ≤ u t ∧ u t ≤ 1

def Full (u : Wire) (n : ℕ) := ∀ t, 1 ≤ count u t n

def Exact (u : Wire) (n : ℕ) := ∀ t, count u t n = 1

theorem Bit.nn (h : Bit u) (i : ℤ) : 0 ≤ u i := (h i).1

theorem count_split (u : Wire) (z : ℤ) (n m : ℕ) :
    count u z (n+m) = count u z n + count u (z+n) m := by
  simp only [count,total,sum_range_add,Nat.cast_add,add_assoc]

theorem count_same (h : Repeats T u) (t : ℤ) : count u t T = total T u := by
  simpa only [count,add_comm t] using h.shift t

theorem count_repeat (h : Repeats T u) (t : ℤ) (n : ℕ) :
    count u t (n*T) = n*total T u := by
  induction n with
  | zero => simp [count,total]
  | succ n ih => rw [Nat.succ_mul,count_split,ih,count_same h,Nat.cast_succ,add_mul,one_mul]

theorem count_blocks (u : Wire) (z : ℤ) (n m : ℕ) :
    count u z (m*n) = total m (fun t => count u (z+t*n) n) := by
  induction m with
  | zero => simp [count,total]
  | succ m ih =>
    rw [Nat.succ_mul,count_split,ih,Nat.cast_mul]
    simp only [total,sum_range_succ]

theorem count_slide (u : Wire) (z : ℤ) (n : ℕ) :
    count u z n + u (z+n) = u z + count u (z+1) n := by
  have k := count_split u z n 1
  have l := count_split u z 1 n
  rw [Nat.add_comm 1] at l
  rw [k] at l
  have e (z : ℤ) : count u z 1 = u z := by simp [count,total]
  simpa only [e,Nat.cast_one] using l

theorem Exact.shift (h : Exact u n) : Repeats n u := by
  intro t
  have := count_slide u t n
  rw [h t,h (t+1)] at this
  omega

theorem count_avg (h : Repeats T u) (n : ℕ) (z : ℤ) :
    total T (fun t => count u (z+t*n) n) = n * total T u := by
  rw [← count_blocks,Nat.mul_comm,count_repeat h]

theorem count_pos (h : 1 ≤ count u z n) :
    ∃ t, z ≤ t ∧ t < z+n ∧ 0 < u t := by
  by_contra! g
  have w : count u z n ≤ 0 := by
    unfold count total
    apply sum_nonpos
    intro i hi
    exact g (z+i) (by omega) (by have := mem_range.mp hi; omega)
  omega

theorem count_at (h : ∀ t, 0 ≤ u t) (p : z ≤ a) (q : a < z+n) :
    u a ≤ count u z n := by
  have w := single_le_sum (f := fun j : ℕ => u (z+j)) (fun _ _ => h _)
    (mem_range.mpr (by omega : (a-z).toNat < n))
  rw [show z+((a-z).toNat:ℤ)=a by omega] at w
  exact w

theorem count_unique (h : ∀ t, 0 ≤ u t) (e : count u z n = 1)
    (i : z ≤ a) (j : a < z+n) (p : 0 < u a) (k : z ≤ b) (l : b < z+n) (q : 0 < u b) : a=b := by
  by_contra ne
  let x := (a-z).toNat
  let y := (b-z).toNat
  have d : x ≠ y := by unfold x y; omega
  have sub : ({x,y} : Finset ℕ) ⊆ range n := by
    intro i w
    simp only [mem_insert,mem_singleton] at w
    apply mem_range.mpr
    rcases w with rfl|rfl <;> dsimp [x,y] <;> omega
  have w := sum_le_sum_of_subset_of_nonneg (f := fun j : ℕ => u (z+j)) sub (fun _ _ _ => h _)
  rw [sum_pair d,show z+(x:ℤ)=a by unfold x; omega,show z+(y:ℤ)=b by unfold y; omega] at w
  change u a + u b ≤ count u z n at w
  omega

theorem count_single (h : z ≤ a) (e : a < z+n) (p : u a = 1)
    (g : ∀ b, z ≤ b → b < z+n → b ≠ a → u b = 0) : count u z n = 1 := by
  unfold count total
  rw [sum_eq_single (a-z).toNat]
  · dsimp only; rwa [show z+((a-z).toNat:ℤ)=a by omega]
  · intro b hb hne
    have := mem_range.mp hb
    exact g _ (by omega) (by omega) (by omega)
  · intro w
    exact (w (mem_range.mpr (by omega))).elim

theorem mass_floor (h : Repeats T u) (n : ℕ) (z : ℤ)
    (w : ∀ i : ℤ, 1 ≤ count u (z+i*n) n) : (T:ℤ) ≤ n * total T u := by
  rw [← count_avg h n z]
  simpa only [total_const,mul_one] using
    total_le T (u:=fun _ => 1) (w:=fun i => count u (z+i*n) n) w

theorem mass_tight (h : Repeats T u) (p : 0 < T) (n : ℕ) (z : ℤ)
    (w : ∀ i : ℤ, 1 ≤ count u (z+i*n) n) (q : n * total T u ≤ (T:ℤ)) :
    count u z n = 1 := by
  let f (i : ℤ) := count u (z+i*n) n - 1
  have r : Repeats T f := by
    intro i
    have v (t : ℤ) : u (t+T*n) = u t := by
      clear w q f
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ,mul_add,mul_one,← add_assoc,h _]
        exact ih
    simp only [f,count,total]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [show z+(i+T)*n+j = z+i*n+j+T*n by ring,v]
  have nn : ∀ i, 0 ≤ f i := fun i => sub_nonneg.mpr (w i)
  have a := mass_floor h n z w
  have b : total T f = 0 := by
    unfold f
    rw [total_sub,count_avg h,total_const,mul_one]; omega
  have e := r.ext_zero p nn b 0
  simpa [f] using sub_eq_zero.mp e

end EVC.Charge

namespace EVC.Charge
open Finset
variable {A : Type} {T n m g Q w : ℕ} {u : Wire} {b z a t d i y : ℤ} {α : A → ℤ}

def On (n : ℕ) (a b : ℤ) := (n:ℤ) ∣ b-a

theorem On.self (n : ℕ) (a : ℤ) : On n a a := by simp [On]
theorem On.symm (h : On n a b) : On n b a := by
  unfold On at *; rw [← neg_sub]; exact dvd_neg.mpr h
theorem On.trans (h : On n a b) (e : On n b t) : On n a t := by
  unfold On at *
  rw [show t-a=t-b+(b-a) by omega]
  exact dvd_add e h
theorem On.move (h : On n a b) (t : ℤ) : On n (a+t) (b+t) := by
  simpa [On] using h
theorem On.weak (h : On n a b) (p : m ∣ n) : On m a b :=
  dvd_trans (by exact_mod_cast p : (m:ℤ) ∣ n) h
theorem On.mark (n : ℕ) (a i : ℤ) : On n a (a+i*n) := by
  unfold On
  exact ⟨i,by ring⟩
theorem On.index (h : On n a b) : ∃ i : ℤ, b = a + i*n := by
  obtain ⟨i,r⟩ := h
  rw [mul_comm] at r
  exact ⟨i,by omega⟩
theorem On.step (h : On n a b) (lt : a < b) : a + n ≤ b := by
  have v : (n : ℤ) ≤ b-a := Int.le_of_dvd (by omega) h
  omega
theorem On.close (h : On n a b) (l : b < a+n) (r : a < b+n) : a=b := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with t|t
  · exact (not_le.mpr l) (h.step t)
  · exact (not_le.mpr r) (h.symm.step t)

theorem divide_line (n : ℕ) (p : 0 < n) (a b : ℤ) :
    ∃ i : ℤ, a+i*n ≤ b ∧ b < a+i*n+n := by
  have e := Int.emod_add_mul_ediv (b-a) n
  have l := Int.emod_nonneg (b-a) (by omega : (n:ℤ) ≠ 0)
  have r := Int.emod_lt_of_pos (b-a) (by omega : (0:ℤ) < n)
  rw [mul_comm (n:ℤ)] at e
  exact ⟨(b-a)/n,by omega,by omega⟩

theorem On.recent (n : ℕ) (p : 0 < n) (a b : ℤ) :
    ∃ c, On n a c ∧ b ≤ c ∧ c < b+n := by
  obtain ⟨i,e,f⟩ := divide_line n p a (b-1)
  exact ⟨_,On.mark n a (i+1),by rw [add_mul,one_mul]; omega,by rw [add_mul,one_mul]; omega⟩

structure Bands (g Q w : ℕ) (α : A → ℤ) : Prop where
  short : 2*w < g
  len : g ≤ Q
  many : g ∣ Q
  width : ∀ a, 0 ≤ α a ∧ α a ≤ w

def Within (g : ℕ) (y : ℤ) (α : A → ℤ) (u : Wire) :=
  ∀ t, 0 < u t → ∃ a, On g (y+α a) t

def UniqueAt (u : Wire) (Q : ℕ) (z : ℤ) (α : A → ℤ) :=
  ∀ s, On Q z s → ∃ a, ∀ t, s ≤ t → t < s+Q → u t = if t=s+α a then 1 else 0

theorem UniqueAt.rebase (h : UniqueAt u Q z α) (p : On Q z t) : UniqueAt u Q t α :=
  fun _ q => h _ (p.trans q)

namespace Bands
variable (L : Bands g Q w α)
include L
theorem floor (slot : Within g y α u) (nn : Bit u) (gap : Full u (Q+w))
    (h : On g y z) : 1 ≤ count u z Q := by
  obtain ⟨t,l,r,s⟩ := count_pos (gap (z-w))
  obtain ⟨a,m⟩ := slot _ s
  have n := ((h.move (α a)).symm.trans m)
  have av := L.width a
  have sm := L.short
  have b : z ≤ t := by
    by_contra! x
    have := n.symm.step (by omega)
    omega
  exact le_trans (by omega : 1 ≤ u t) (count_at nn.nn b (by omega))

theorem mass (slot : Within g y α u) (nn : Bit u) (gap : Full u (Q+w)) (r : Repeats T u) :
    (T : ℤ) ≤ Q * total T u :=
  mass_floor r Q y (fun i => L.floor slot nn gap ((On.mark Q y i).weak L.many))

theorem pack (slot : Within g y α u) (nn : Bit u) (gap : Full u (Q+w)) (r : Repeats T u)
    (p : 0 < T) (k : Q * total T u ≤ (T : ℤ)) :
    ∃ z, On g y z ∧ UniqueAt u Q z α := by
  have tight (a : ℤ) (ha : On g y a) : count u a Q = 1 :=
    mass_tight r p Q a (fun i => L.floor slot nn gap
      (ha.trans ((On.mark Q a i).weak L.many))) k
  have one (a : ℤ) (ha : On g y a) : count u (a+Q) g = count u a g := by
    have b := ha.trans (show On g a (a+g) by simpa using On.mark g a 1)
    have j := count_split u a Q g
    rw [Nat.add_comm,count_split,tight _ ha,tight _ b] at j
    omega
  obtain ⟨t,_,_,ht⟩ := count_pos (show 1 ≤ count u y Q by rw [tight _ (On.self _ _)])
  obtain ⟨a,e⟩ := slot _ ht
  let z := t-α a
  have hz : On g y z := by simpa [z,sub_eq_add_neg] using e.move (-α a)
  have sn := L.short
  have le := L.len
  have pos : 1 ≤ count u z g := by
    have := L.width a
    apply le_trans (by omega : 1 ≤ u t)
    exact count_at nn.nn (by unfold z; omega) (by unfold z; omega)
  have all (i : ℤ) : 1 ≤ count u (z+i*Q) g := by
    have rule (j : ℤ) : count u (z+(j+1)*Q) g = count u (z+j*Q) g := by
      rw [add_mul,one_mul,← add_assoc]
      exact one _ (hz.trans ((On.mark Q _ _).weak L.many))
    induction i using Int.induction_on with
    | zero => simpa using pos
    | succ i ih => rw [rule]; exact ih
    | pred i ih =>
      have eq := rule (-(i:ℤ)-1)
      rw [sub_add_cancel] at eq
      rw [← eq]; exact ih
  refine ⟨z,hz,?_⟩
  intro s hs
  have h' := hz.trans (hs.weak L.many)
  obtain ⟨i,rfl⟩ := hs.index
  obtain ⟨v,l,b,q⟩ := count_pos (all i)
  obtain ⟨d,f⟩ := slot v q
  have sw := L.width d
  have eq := ((h'.move (α d)).symm.trans f).close (by omega) (by omega)
  refine ⟨d,fun j hj kj => ?_⟩
  have u1 := nn j
  split
  · rename_i w; rw [w,eq]; have := nn v; omega
  · rename_i w
    by_contra h
    have jj := count_unique nn.nn (tight _ h') l (by omega) q hj kj (by omega)
    omega
end Bands
end EVC.Charge

namespace EVC.Charge
open Finset
variable {A : Type} {T n m g Q w : ℕ} {u v : Wire} {b z a t d i y : ℤ} {α : A → ℤ}

def shift (u : Wire) (x : ℤ) : Wire := fun t => u (t-x)

theorem shift_shift (u : Wire) (a b : ℤ) :
    shift (shift u a) b = shift u (a+b) := by
  funext t; unfold shift; rw [show t-b-a=t-(a+b) by omega]

theorem shift_zero (u : Wire) : shift u 0 = u := by funext t; simp [shift]

theorem shift_add (u v : Wire) (x : ℤ) : shift (u+v) x = shift u x + shift v x := rfl

theorem shift_eq (u v : Wire) (x : ℤ) : shift u x = shift v x ↔ u=v := by
  refine ⟨fun h => ?_,congrArg (fun f => shift f x)⟩
  have m := congrArg (fun f => shift f (-x)) h
  simpa [shift_shift,shift_zero] using m

theorem count_shift (u : Wire) (d z : ℤ) (n : ℕ) :
    count (shift u d) z n = count u (z-d) n := by
  simp only [count,total,shift,add_sub_right_comm]

theorem Bit.move (h : Bit u) (d : ℤ) : Bit (shift u d) := fun _ => h _
theorem Full.move (h : Full u n) (d : ℤ) : Full (shift u d) n :=
  fun t => by rw [count_shift]; exact h _
theorem Repeats.move (h : Repeats T u) (d : ℤ) : Repeats T (EVC.Charge.shift u d) := by
  intro t; unfold EVC.Charge.shift; rw [add_sub_right_comm,h]
theorem total_shift (h : Repeats T u) (d : ℤ) : total T (shift u d) = total T u := by
  unfold shift
  simpa only [sub_eq_add_neg] using h.shift (-d)

theorem UniqueAt.move (h : UniqueAt u Q z α) (d : ℤ) : UniqueAt (shift u d) Q (z+d) α := by
  intro s k
  have e : On Q z (s-d) := by simpa [sub_eq_add_neg] using k.move (-d)
  obtain ⟨x,hx⟩ := h _ e
  refine ⟨x,fun t l r => ?_⟩
  unfold shift
  rw [hx _ (by omega) (by omega)]
  exact if_congr (by omega) rfl rfl

noncomputable def beacon (g : ℕ) (z : ℤ) : Wire :=
  fun t => if (g:ℤ) ∣ t-z then 1 else 0

theorem beacon_eq (g : ℕ) (z t : ℤ) : beacon g z t = 1 ↔ On g z t := by
  simp [beacon,On]

theorem beacon_bit (g : ℕ) (z : ℤ) : Bit (beacon g z) := by
  intro t; unfold beacon; split <;> omega

theorem beacon_same (h : On g a b) : beacon g a = beacon g b := by
  funext t
  have k : On g a t ↔ On g b t := ⟨h.symm.trans,h.trans⟩
  unfold On at k
  unfold beacon
  exact if_congr k rfl rfl

theorem beacon_move (g : ℕ) (z d : ℤ) : shift (beacon g z) d = beacon g (z+d) := by
  funext t
  unfold shift beacon
  rw [show t-d-z=t-(z+d) by omega]

theorem beacon_exact (p : 0 < g) (z : ℤ) : Exact (beacon g z) g := by
  intro a
  obtain ⟨c,h,l,r⟩ := On.recent g p z a
  refine count_single l r ((beacon_eq _ _ _).mpr h) ?_
  intro b m w ne
  have s : ¬ On g z b := fun q => ne ((q.symm.trans h).close (by omega) (by omega))
  exact if_neg s

theorem Exact.beacon_form (e : Exact u g) (h : Bit u) :
    ∃ z, u = beacon g z := by
  obtain ⟨z,l,r,q⟩ := count_pos (show 1 ≤ count u 0 g by rw [e])
  have pos : 0 < g := by omega
  have f (i : ℤ) : u (z+i*g) = 1 := by
    induction i using Int.induction_on with
    | zero => simp only [zero_mul,add_zero]; have := h z; omega
    | succ i ih => rw [add_mul,one_mul,← add_assoc,e.shift _]; exact ih
    | pred i ih =>
      have t := e.shift (z+(-(i:ℤ)-1)*g)
      rw [show z+(-(i:ℤ)-1)*g+g=z+(-(i:ℤ))*g by ring] at t
      exact t.symm.trans ih
  refine ⟨z,?_⟩
  funext t
  obtain ⟨i,b,c⟩ := divide_line g pos z t
  have j := On.mark g z i
  by_cases y : t = z+i*g
  · rw [y,f,(beacon_eq _ _ _).mpr j]
  have nt : ¬On g z t := fun s => y ((s.symm.trans j).close (by omega) c)
  unfold On at nt
  rw [beacon,if_neg nt]
  by_contra k
  have hb := h t
  exact y (count_unique h.nn (e (z+i*g)) b c (by omega) le_rfl (by omega) (by rw [f]; decide))

theorem beacon_recognize (ht : 0 < g) (r : Repeats T u)
    (budget : g * total T u < 2*(T:ℤ))
    (p : ∀ t, beacon g a t ≤ u t) (q : ∀ t, beacon g b t ≤ u t) : On g a b := by
  by_contra no
  have s (t : ℤ) : beacon g a t + beacon g b t ≤ u t := by
    have v := p t
    have w := q t
    have n := beacon_bit g a t
    have m := beacon_bit g b t
    by_cases x : beacon g a t = 1
    · have : beacon g b t ≠ 1 := fun f => no
        (((beacon_eq _ _ _).mp x).trans ((beacon_eq _ _ _).mp f).symm)
      omega
    omega
  have z (t : ℤ) : 2 ≤ count u t g := by
    have w := total_le g (u:=fun i => beacon g a (t+i)+beacon g b (t+i))
      (w:=fun i => u (t+i)) (fun i => s _)
    rw [total_add] at w
    change count (beacon g a) t g + count (beacon g b) t g ≤ count u t g at w
    rw [beacon_exact ht _ _,beacon_exact ht _ _] at w
    exact w
  have k := total_le T (u:=fun _ => 2) (w:=fun i => count u (0+i*g) g) (fun _ => z _)
  rw [total_const,count_avg r] at k
  omega

end EVC.Charge

/-
Record bounded local currents and excess guards. Series preserves integrated
current and parallel composition adds the branch currents. A pair of disjoint
marker blocks on the reference arm forces an exact period at equality.
-/

namespace EVC.Charge
open Finset
structure Meter where
  S : Type
  fs : Fintype S
  i : S → ℤ
  o : S → ℤ
  e : S → ℤ
  next : S → S → Prop

def Run (M : Meter) (T : ℕ) (u v e : Wire) :=
  ∃ f, Orbit M.next T f ∧ u = M.i ∘ f ∧ v = M.o ∘ f ∧ e = M.e ∘ f

abbrev Limit (n : ℕ) := {x : ℤ // 0 ≤ x ∧ x ≤ n}
abbrev UnitCap := {x : ℤ // -1 ≤ x ∧ x ≤ 1}
abbrev Point (n : ℕ) := UnitCap × UnitCap × Limit n
abbrev EndPt := UnitCap × Limit 6

noncomputable abbrev sizeLim (n : ℕ) : Fintype (Limit n) :=
  inferInstanceAs (Fintype (Set.Icc (0:ℤ) (n:ℤ)))
noncomputable abbrev sizeCap : Fintype UnitCap :=
  inferInstanceAs (Fintype (Set.Icc (-1:ℤ) (1:ℤ)))

noncomputable def meter (n : ℕ) (slow : Bool) : Meter where
  S := Point n
  fs := by
    let _ := sizeLim n
    let _ := sizeCap
    exact inferInstance
  i x := x.1.val
  o x := x.2.1.val
  e x := x.2.2.val
  next x y := y.2.2.val - x.2.2.val = x.1.val - x.2.1.val ∧
    (slow = true → x.2.1.val ≤ x.2.2.val)

def seq (M N : Meter) : Meter where
  S := M.S × N.S
  fs := by
    let _ := M.fs
    let _ := N.fs
    exact inferInstance
  i x := M.i x.1
  o x := N.o x.2
  e x := M.e x.1 + N.e x.2
  next x y := M.next x.1 y.1 ∧ N.next x.2 y.2 ∧ M.o x.1 = N.i x.2

def requireOne (M : Meter) : Meter :=
  { M with next := fun x y => M.next x y ∧ 1 ≤ M.e x }

noncomputable def fork (M N : Meter) : Meter where
  S := (M.S × N.S) × EndPt × EndPt
  fs := by
    let _ := M.fs
    let _ := N.fs
    let _ := sizeCap
    let _ := sizeLim 6
    exact inferInstance
  i x := x.2.1.1.val
  o x := x.2.2.1.val
  e x := M.e x.1.1 + N.e x.1.2 + x.2.1.2.val + x.2.2.2.val
  next x y := M.next x.1.1 y.1.1 ∧ N.next x.1.2 y.1.2 ∧
    y.2.1.2.val - x.2.1.2.val = x.2.1.1.val - M.i x.1.1 - N.i x.1.2 ∧
    y.2.2.2.val - x.2.2.2.val = M.o x.1.1 + N.o x.1.2 - x.2.2.1.val

variable {M N : Meter} {T n : ℕ} {u v e a b c d h l r : Wire} {w : Bool}

theorem Run.pos (p : Run M T u v e) : 0 < T := p.choose_spec.1.pos
theorem Run.rep (p : Run M T u v e) : Repeats T u ∧ Repeats T v ∧ Repeats T e := by
  obtain ⟨f,h,rfl,rfl,rfl⟩ := p
  exact ⟨fun t => congrArg M.i (h.rep t),fun t => congrArg M.o (h.rep t),
    fun t => congrArg M.e (h.rep t)⟩

def UnitFlow (u : Wire) := ∀ t, -1 ≤ u t ∧ u t ≤ 1
def Held (n : ℕ) (u : Wire) := ∀ t, 0 ≤ u t ∧ u t ≤ n
def Balanced (u v e : Wire) := ∀ t, e (t+1) - e t = u t - v t

structure Elementary (T n : ℕ) (w : Bool) (u v e : Wire) : Prop where
  pos : 0 < T
  ru : Repeats T u
  rv : Repeats T v
  re : Repeats T e
  bu : UnitFlow u
  bv : UnitFlow v
  be : Held n e
  bal : Balanced u v e
  slow : w = true → ∀ t, v t ≤ e t

theorem atom_iff : Run (meter n w) T u v e ↔ Elementary T n w u v e := by
  constructor
  · intro p
    obtain ⟨ru,rv,re⟩ := p.rep
    obtain ⟨f,h,rfl,rfl,rfl⟩ := p
    exact ⟨h.pos,ru,rv,re,fun t => (f t).1.property,fun t => (f t).2.1.property,
      fun t => (f t).2.2.property,fun t => (h.step t).1,fun g t => (h.step t).2 g⟩
  intro p
  let f (t : ℤ) : Point n := (⟨u t,p.bu t⟩,⟨v t,p.bv t⟩,⟨e t,p.be t⟩)
  refine ⟨f,⟨p.pos,?_,fun t => ⟨p.bal t,fun g => p.slow g t⟩⟩,rfl,rfl,rfl⟩
  intro t
  exact Prod.ext (Subtype.ext (p.ru _)) (Prod.ext (Subtype.ext (p.rv _)) (Subtype.ext (p.re _)))

theorem seq_iff : Run (seq M N) T u v e ↔
    ∃ a b c, Run M T u a b ∧ Run N T a v c ∧ e = b+c := by
  constructor
  · rintro ⟨f,h,rfl,rfl,rfl⟩
    refine ⟨_,_,_,⟨fun t => (f t).1,⟨h.pos,fun t => congrArg Prod.fst (h.rep t),
      fun t => (h.step t).1⟩,rfl,rfl,rfl⟩,⟨fun t => (f t).2,⟨h.pos,
      fun t => congrArg Prod.snd (h.rep t),fun t => (h.step t).2.1⟩,?_,rfl,rfl⟩,rfl⟩
    exact funext (fun t => (h.step t).2.2)
  · rintro ⟨a,b,c,⟨f,s,rfl,rfl,rfl⟩,⟨g,t,eq,rfl,rfl⟩,rfl⟩
    exact ⟨fun i => (f i,g i),⟨s.pos,fun i => Prod.ext (s.rep i) (t.rep i),
      fun i => ⟨s.step i,t.step i,congrFun eq i⟩⟩,rfl,rfl,rfl⟩

theorem req_iff : Run (requireOne M) T u v e ↔ Run M T u v e ∧ ∀ t, 1 ≤ e t := by
  constructor
  · rintro ⟨f,h,rfl,rfl,rfl⟩
    exact ⟨⟨f,⟨h.pos,h.rep,fun t => (h.step t).1⟩,rfl,rfl,rfl⟩,fun t => (h.step t).2⟩
  · rintro ⟨⟨f,h,rfl,rfl,rfl⟩,k⟩
    exact ⟨f,⟨h.pos,h.rep,fun t => ⟨h.step t,k t⟩⟩,rfl,rfl,rfl⟩

end EVC.Charge

namespace EVC.Charge
open Finset
variable {M N : Meter} {T n : ℕ} {u v e a b c d h l r : Wire} {w : Bool}

structure Junction (T : ℕ) (u v a b c d l r : Wire) : Prop where
  ru : Repeats T u
  rv : Repeats T v
  rl : Repeats T l
  rr : Repeats T r
  bu : UnitFlow u
  bv : UnitFlow v
  bl : Held 6 l
  br : Held 6 r
  left : Balanced u (a+c) l
  right : Balanced (b+d) v r

theorem fork_iff : Run (fork M N) T u v e ↔
    ∃ a b c d x y l r, Run M T a b x ∧ Run N T c d y ∧ Junction T u v a b c d l r ∧
      e = x+y+l+r := by
  constructor
  · rintro ⟨f,h,rfl,rfl,rfl⟩
    let p (t : ℤ) : M.S := (f t).1.1
    let q (t : ℤ) : N.S := (f t).1.2
    let l (t : ℤ) := (f t).2.1.2.val
    let r (t : ℤ) := (f t).2.2.2.val
    have rep (g : (fork M N).S → ℤ) : Repeats T (fun t => g (f t)) :=
      fun t => congrArg g (h.rep _)
    refine ⟨_,_,_,_,_,_,l,r,⟨p,⟨h.pos,?_,fun t => (h.step t).1⟩,rfl,rfl,rfl⟩,
      ⟨q,⟨h.pos,?_,fun t => (h.step t).2.1⟩,rfl,rfl,rfl⟩,
      ⟨rep (fork M N).i,rep (fork M N).o,rep (fun k => k.2.1.2.val),
        rep (fun k => k.2.2.2.val),fun t => (f t).2.1.1.property,fun t => (f t).2.2.1.property,
        fun t => (f t).2.1.2.property,fun t => (f t).2.2.2.property,?_,fun t => (h.step t).2.2.2⟩,rfl⟩
    · intro t; unfold p; rw [h.rep]
    · intro t; unfold q; rw [h.rep]
    · intro t; rw [Pi.add_apply,← sub_sub]
      exact (h.step t).2.2.1
  · rintro ⟨a,b,c,d,x,y,l,r,⟨f,h,rfl,rfl,rfl⟩,⟨g,k,rfl,rfl,rfl⟩,j,rfl⟩
    let F (t : ℤ) : (fork M N).S :=
      ((f t,g t),(⟨u t,j.bu t⟩,⟨l t,j.bl t⟩),(⟨v t,j.bv t⟩,⟨r t,j.br t⟩))
    refine ⟨F,⟨h.pos,?_,?_⟩,rfl,rfl,rfl⟩
    · intro t
      exact Prod.ext (Prod.ext (h.rep _) (k.rep _)) (Prod.ext
        (Prod.ext (Subtype.ext (j.ru _)) (Subtype.ext (j.rl _)))
        (Prod.ext (Subtype.ext (j.rv _)) (Subtype.ext (j.rr _))))
    · intro t
      refine ⟨h.step t,k.step t,?_,j.right t⟩
      have m := j.left t
      rw [Pi.add_apply,← sub_sub] at m
      exact m

theorem Balanced.same (p : Balanced u v e) (r : Repeats T e) : total T u = total T v := by
  have g : (fun t => e (t+1)-e t) = (fun t => u t-v t) := funext p
  have z := congrArg (total T) g
  rw [total_sub,total_sub,r.shift_one] at z
  omega

theorem Balanced.id (p : Balanced u v e) (z : ∀ t, e t = 0) : u=v := by
  funext t
  have := p t
  rw [z,z] at this
  omega

theorem plus (T : ℕ) (u v : Wire) : total T (u+v) = total T u + total T v := total_add T u v

def Conserves (M : Meter) :=
  ∀ ⦃T u v e⦄, Run M T u v e → UnitFlow u ∧ UnitFlow v ∧ Balanced u v e

theorem Conserves.atom (n : ℕ) (w : Bool) : Conserves (meter n w) := by
  intro T u v e p
  have h := atom_iff.mp p
  exact ⟨h.bu,h.bv,h.bal⟩

theorem Conserves.series (p : Conserves M) (q : Conserves N) : Conserves (seq M N) := by
  intro T u v e k
  obtain ⟨a,b,c,h,g,rfl⟩ := seq_iff.mp k
  refine ⟨(p h).1,(q g).2.1,fun t => ?_⟩
  rw [Pi.add_apply,Pi.add_apply]
  have i := (p h).2.2 t
  have j := (q g).2.2 t
  omega

theorem Conserves.parallel (p : Conserves M) (q : Conserves N) : Conserves (fork M N) := by
  intro T u v e k
  obtain ⟨a,b,c,d,x,y,l,r,h,g,j,rfl⟩ := fork_iff.mp k
  refine ⟨j.bu,j.bv,fun t => ?_⟩
  have i := (p h).2.2 t
  have w := (q g).2.2 t
  have m := j.left t
  have s := j.right t
  simp only [Pi.add_apply] at m s ⊢
  omega

theorem Conserves.req (p : Conserves M) : Conserves (requireOne M) :=
  fun _ _ _ _ h => p (req_iff.mp h).1

theorem Conserves.same (p : Conserves M) (h : Run M T u v e) : total T u = total T v :=
  (p h).2.2.same h.rep.2.2

end EVC.Charge

namespace EVC.Charge
open Finset
variable {M N : Meter} {T n m g a b : ℕ} {u v e : Wire}

def work (T n : ℕ) (u e : Wire) : ℤ := total T e - n*total T u

structure Straight (M : Meter) (n : ℕ) : Prop where
  real : Conserves M
  base : ∀ ⦃T u v e⦄, Run M T u v e → 0 ≤ work T n u e
  clean : ∀ ⦃T u v e⦄, Run M T u v e → work T n u e = 0 →
    v = shift u n ∧ (0 < n → Bit u) ∧ ∀ t, e t = count u (t-n) n

theorem Straight.fast (k : ℕ) : Straight (meter k false) 0 := by
  refine ⟨.atom _ _,?_,?_⟩
  · intro T u v e h
    have q := atom_iff.mp h
    simpa [work] using total_nn T (fun t => (q.be t).1)
  · intro T u v e h z
    have q := atom_iff.mp h
    simp only [work,Nat.cast_zero,zero_mul,sub_zero] at z
    have g := q.re.ext_zero q.pos (fun t => (q.be t).1) z
    rw [Nat.cast_zero,shift_zero]
    exact ⟨(q.bal.id g).symm,by omega,fun t => by simp [g,count,total]⟩

theorem Straight.slow (k : ℕ) : Straight (meter k true) 1 := by
  have cost {T u v e} (h : Run (meter k true) T u v e) :
      work T 1 u e = total T (fun t => e t - v t) := by
    rw [work,total_sub,(Conserves.atom k true).same h,Nat.cast_one,one_mul]
  refine ⟨.atom _ _,?_,?_⟩
  · intro T u v e h
    rw [cost h]
    exact total_nn T (fun t => sub_nonneg.mpr ((atom_iff.mp h).slow rfl t))
  · intro T u v e h z
    rw [cost h] at z
    have q := atom_iff.mp h
    have r : Repeats T (fun t => e t - v t) := by intro t; dsimp; rw [q.re,q.rv]
    have w (t : ℤ) := sub_eq_zero.mp (r.ext_zero q.pos (fun i => sub_nonneg.mpr (q.slow rfl i)) z t)
    have eq (t : ℤ) : e (t+1) = u t := by
      have p := q.bal t
      rw [w t] at p
      omega
    have eq' (t : ℤ) : e t = u (t-1) := by simpa using eq (t-1)
    refine ⟨funext (fun t => by rw [← w,eq',Nat.cast_one]; rfl),?_,?_⟩
    · intro _ t
      have j := (q.be (t+1)).1
      rw [eq] at j
      exact ⟨j,(q.bu t).2⟩
    · intro t; simp [count,total,eq']

theorem work_seq (h : Conserves M) (p : Run M T u v e) (f : Wire) (n m : ℕ) :
    work T (n+m) u (e+f) = work T n u e + work T m v f := by
  unfold work
  rw [plus,h.same p,Nat.cast_add]; ring

theorem Straight.series (p : Straight M n) (q : Straight N m) : Straight (seq M N) (n+m) := by
  refine ⟨p.real.series q.real,?_,?_⟩
  · intro T u v e h
    obtain ⟨a,b,c,x,y,rfl⟩ := seq_iff.mp h
    rw [work_seq p.real x]
    exact add_nonneg (p.base x) (q.base y)
  · intro T u v e h z
    obtain ⟨a,b,c,x,y,rfl⟩ := seq_iff.mp h
    rw [work_seq p.real x] at z
    have h1 := p.base x
    have h2 := q.base y
    obtain ⟨rfl,hb,he⟩ := p.clean x (by omega)
    obtain ⟨rfl,hc,hf⟩ := q.clean y (by omega)
    refine ⟨by rw [shift_shift,Nat.cast_add],?_,?_⟩
    · intro g
      by_cases s : n = 0
      · subst n; simpa [shift_zero] using hc (by omega)
      exact hb (by omega)
    · intro t
      rw [Pi.add_apply,he,hf,count_shift,Nat.add_comm n m,count_split,
        show t-(↑(m+n:ℕ):ℤ)=t-m-n by omega,show t-m-n+m=t-n by omega,add_comm]

structure Measured (M : Meter) (n g a : ℕ) : Prop extends Straight M n where
  lower : ∀ ⦃T u v e⦄, Run M T u v e → a * ((T:ℤ) - g*total T u) ≤ work T n u e
  full : ∀ ⦃T u v e⦄, Run M T u v e → work T n u e = 0 → 0 < a → Full u g

theorem Straight.bare (p : Straight M n) (g : ℕ) : Measured M n g 0 :=
  ⟨p,fun _ _ _ _ h => by simpa using p.base h,fun _ _ _ _ _ _ h => (by omega)⟩

theorem Straight.block (p : Straight M g) : Measured (requireOne M) g g 1 := by
  refine ⟨⟨p.real.req,fun _ _ _ _ h => p.base (req_iff.mp h).1,
    fun _ _ _ _ h => p.clean (req_iff.mp h).1⟩,?_,?_⟩
  · intro T u v e h
    obtain ⟨_,k⟩ := req_iff.mp h
    have w := total_le T (u:=fun _ => 1) (w:=e) k
    rw [total_const,mul_one] at w
    rw [Nat.cast_one,one_mul,work]; omega
  · intro T u v e h z _ t
    obtain ⟨w,k⟩ := req_iff.mp h
    have r := k (t+g); rwa [(p.clean w z).2.2,add_sub_cancel_right] at r

theorem Measured.series (p : Measured M n g a) (q : Measured N m g b) :
    Measured (seq M N) (n+m) g (a+b) := by
  refine ⟨p.toStraight.series q.toStraight,?_,?_⟩
  · intro T u v e h
    obtain ⟨i,j,k,x,y,rfl⟩ := seq_iff.mp h
    rw [work_seq p.real x,Nat.cast_add,add_mul]
    have d := q.lower y
    rw [← p.real.same x] at d
    exact add_le_add (p.lower x) d
  · intro T u v e h z pos
    obtain ⟨i,j,k,x,y,rfl⟩ := seq_iff.mp h
    rw [work_seq p.real x] at z
    have h1 := p.base x
    have h2 := q.base y
    by_cases f : 0 < a
    · exact p.full x (by omega) f
    have k := (q.full y (by omega) (by omega)).move (-(n:ℤ))
    rwa [(p.clean x (by omega)).1,shift_shift,add_neg_cancel,shift_zero] at k

end EVC.Charge

namespace EVC.Charge
variable {M N : Meter} {T n m g a b Q w δ : ℕ} {u v e x y l r : Wire}

def fee (Q L C T : ℕ) (u e : Wire) : ℤ := Q * work T L u e - C*T

theorem fee_series (h : Conserves M) (p : Run M T u v e) (f : Wire) (n m a b : ℕ) :
    fee Q (n+m) (a+b) T u (e+f) = fee Q n a T u e + fee Q m b T v f := by
  unfold fee
  rw [work_seq h p,Nat.cast_add]; ring

theorem tariff {P d X Y J W : ℤ} (pos : 0 < d) (lt : d ≤ P)
    (h : 0 ≤ X) (k : 0 ≤ Y) (b : -2*J ≤ X)
    (w : W = P*(X+Y)+d*J) : 0 ≤ W ∧ (W=0 → X=0 ∧ Y=0 ∧ J=0) := by
  have g : 0 < P := by omega
  have r : P*(X+Y) ≤ 2*W := by
    have p := mul_nonneg (show 0 ≤ P-d by omega) h
    have q := mul_nonneg pos.le (show 0 ≤ X+2*J by omega)
    have v := mul_nonneg g.le k
    rw [w]
    linarith only [p,q,v]
  have a := mul_nonneg g.le (add_nonneg h k)
  refine ⟨by omega,fun t => ?_⟩
  have e : X+Y=0 := (mul_eq_zero.mp (show P*(X+Y)=0 by omega)).resolve_left g.ne'
  rw [e,mul_zero,zero_add,t] at w
  exact ⟨by omega,by omega,(mul_eq_zero.mp w.symm).resolve_left pos.ne'⟩

structure Beam (T g Q w n δ : ℕ) (u v : Wire) : Prop where
  good : Bit u
  endGood : Bit v
  split : ∃ z d, Bit d ∧ Repeats T d ∧ Full d (Q+w) ∧ u = beacon g z + d ∧
    v = shift (beacon g (z+δ) + d) n

theorem eq_freq (r : Repeats T u) (ht : 0 < T)
    (d : Full u n) (h : n*total T u = (T:ℤ)) : Exact u n :=
  fun z => mass_tight r ht n z (fun _ => d _) h.le

theorem join_bits (p : Bit u) (q : Bit v) (b : UnitFlow (u+v)) : Bit (u+v) :=
  fun t => ⟨add_nonneg (p.nn _) (q.nn _),(b t).2⟩

theorem split_lower (ref : Measured M (n+δ) g 2) (dat : Measured N n (Q+w) 1)
    (mul : m*g=Q) (hp : 0 < m) (hn : 0 < n) (hd : 0 < δ) (sm : δ ≤ g)
    (run : Run (fork M N) T u v e) :
    0 ≤ fee Q n (m*δ) T u e ∧
    (fee Q n (m*δ) T u e = 0 → Beam T g Q w n δ u v) := by
  obtain ⟨a,b,c,d,x,y,l,r,h,k,j,rfl⟩ := fork_iff.mp run
  have h1 := ref.base h
  have h2 := dat.base k
  have h3 := ref.lower h
  have g1 := total_nn T (fun t => (j.bl t).1)
  have g2 := total_nn T (fun t => (j.br t).1)
  have eq := j.left.same j.rl
  rw [plus] at eq
  have m0 : (0:ℤ) < ↑(m*δ) := by exact_mod_cast Nat.mul_pos hp hd
  have m1 : (↑(m*δ):ℤ) ≤ Q := by exact_mod_cast (Nat.mul_le_mul_left m sm).trans_eq mul
  have e0 : (↑Q:ℤ) = m*g := by exact_mod_cast mul.symm
  have w0 : fee Q n (m*δ) T u (x+y+l+r) =
      Q*(work T (n+δ) a x + (work T n c y + total T l + total T r)) +
        (↑(m*δ):ℤ) * ((g:ℤ)*total T a - T) := by
    unfold fee work
    rw [plus,plus,plus,eq,e0,Nat.cast_mul,Nat.cast_add]; ring
  have s := tariff m0 m1 h1 (add_nonneg (add_nonneg h2 g1) g2) (by omega) w0
  refine ⟨s.1,fun z => ?_⟩
  obtain ⟨ex,ey,ej⟩ := s.2 z
  have zl := j.rl.ext_zero h.pos (fun t => (j.bl t).1) (by omega)
  have zr := j.rr.ext_zero h.pos (fun t => (j.br t).1) (by omega)
  have exy : work T n c y = 0 := by omega
  have ra := (ref.clean h ex).2.1 (by omega)
  have rc := (dat.clean k exy).2.1 hn
  have g := eq_freq h.rep.1 h.pos (ref.full h ex (by decide)) (by omega)
  obtain ⟨t,p⟩ := g.beacon_form ra
  have u0 := j.left.id zl
  have v0 := (j.right.id zr).symm
  have b1 := (ref.clean h ex).1
  have d1 := (dat.clean k exy).1
  refine ⟨by rw [u0]; exact join_bits ra rc (u0 ▸ j.bu),?_,
    ⟨t,c,rc,k.rep.1,dat.full k exy (by decide),by rw [u0,p],?_⟩⟩
  · rw [v0]
    exact join_bits (b1.symm ▸ ra.move (↑(n+δ:ℕ))) (d1.symm ▸ rc.move (↑n)) (v0 ▸ j.bv)
  · rw [v0,b1,d1,p,Nat.cast_add,add_comm (n:ℤ),← shift_shift,beacon_move,shift_add]

end EVC.Charge

namespace EVC.Charge
open Finset
variable {M N : Meter} {T n m g a b Q w δ L C : ℕ} {u v e x y l d : Wire}
  {p q r z : ℤ} {A B S : Set ℤ}

structure Sweep (M : Meter) (n C g Q w : ℕ) (p : ℤ) (A : Set ℤ) : Prop where
  real : Conserves M
  base : ∀ ⦃T u v e⦄, Run M T u v e → 0 ≤ fee Q n C T u e
  clean : ∀ ⦃T u v e⦄, Run M T u v e → fee Q n C T u e = 0 → g * total T u < 2*(T:ℤ) →
    ∃ z d, Bit d ∧ Repeats T d ∧ Full d (Q+w) ∧ u = beacon g z + d ∧
      v = shift (beacon g (z+p)+d) n ∧ ∀ t ∈ A, Bit (beacon g (z+t)+d)

theorem Bit.unshift {z : ℤ} (w : Bit (shift u z)) : Bit u :=
  (by simpa only [shift_shift,add_neg_cancel,shift_zero] using w.move (-z))

theorem Sweep.forked (ref : Measured M (n+δ) g 2) (dat : Measured N n (Q+w) 1)
    (mul : m*g=Q) (hp : 0 < m) (hn : 0 < n) (hd : 0 < δ) (sm : δ ≤ g) :
    Sweep (fork M N) n (m*δ) g Q w δ {(δ:ℤ)} := by
  have s := fun {T u v e} (h : Run (fork M N) T u v e) => split_lower ref dat mul hp hn hd sm h
  refine ⟨ref.real.parallel dat.real,fun _ _ _ _ h => (s h).1,?_⟩
  intro T u v e h k _
  obtain ⟨hu,hv,z,d,y,rd,f,rfl,rfl⟩ := (s h).2 k
  refine ⟨z,d,y,rd,f,rfl,rfl,?_⟩
  rintro t ht
  have := Set.mem_singleton_iff.mp ht
  subst t
  exact hv.unshift

theorem follow_beacon (z p a : ℤ) (hp : On g (z+p) a) (t : ℤ) :
    beacon g (a+t) = beacon g (z+(p+t)) := by
  rw [← add_assoc]; exact beacon_same (hp.symm.move t)

theorem Sweep.series (f : Sweep M n a g Q w p A) (h : Sweep N m b g Q w q B)
    (hg : 0 < g) (hp : On g (p+q) r)
    (hs : ∀ t ∈ S, (∃ i ∈ A, On g i t) ∨ (∃ i ∈ B, On g (p+i) t)) :
    Sweep (seq M N) (n+m) (a+b) g Q w r S := by
  refine ⟨f.real.series h.real,?_,?_⟩
  · intro T u v e g
    obtain ⟨x,y,z,i,j,rfl⟩ := seq_iff.mp g
    rw [fee_series f.real i]
    exact add_nonneg (f.base i) (h.base j)
  intro T u v e s k l
  obtain ⟨x,y,e0,i,j,rfl⟩ := seq_iff.mp s
  rw [fee_series f.real i] at k
  have kl := f.base i
  have kr := h.base j
  obtain ⟨z,d,hd,rd,fl,iu,ox,ck⟩ := f.clean i (by omega) l
  rw [f.real.same i] at l
  obtain ⟨z',d',hd',_,_,ix,ov,ck'⟩ := h.clean j (by omega) l
  rw [shift_add,beacon_move] at ox
  have ea : On g (z+p+n) z' := by
    refine beacon_recognize hg j.rep.1 l (fun t => ?_) (fun t => ?_)
    · rw [ox,Pi.add_apply]; exact le_add_of_nonneg_right ((hd.move _).nn _)
    · rw [ix,Pi.add_apply]; exact le_add_of_nonneg_right (hd'.nn _)
  rw [beacon_same ea] at ox
  have eq : d' = shift d n := add_left_cancel (ix.symm.trans ox)
  subst d'
  have same (t : ℤ) : beacon g (z'+t) + shift d n = shift (beacon g (z+(p+t))+d) n := by
    rw [shift_add,beacon_move]
    congr 1
    apply beacon_same
    rw [show z+(p+t)+n=z+p+n+t by omega]
    exact ea.symm.move _
  refine ⟨z,d,hd,rd,fl,iu,?_,?_⟩
  · have eq' : On g (z+(p+q)) (z+r) := by simpa only [add_comm _ z] using hp.move z
    rw [ov,same,shift_shift,Nat.cast_add,beacon_same eq']
  intro t st
  rcases hs t st with ⟨l,hl,a0⟩|⟨l,hl,a0⟩
  · have b : On g (z+l) (z+t) := by simpa only [add_comm _ z] using a0.move z
    rw [← beacon_same b]; exact ck _ hl
  · have b : On g (z+(p+l)) (z+t) := by simpa only [add_comm _ z] using a0.move z
    have c := ck' _ hl
    rw [same,beacon_same b] at c
    exact c.unshift

end EVC.Charge

namespace EVC.Charge
variable {A : Type} {M : Meter} {T n m g Q w L C : ℕ} {u v e x y l d : Wire}
  {p q r z j : ℤ} {α : A → ℤ}

def blocked (g : ℕ) (y : ℤ) (α : A → ℤ) : Set ℤ := {t | ¬ ∃ a, On g (y+α a) t}

def Packed (g Q : ℕ) (y : ℤ) (α : A → ℤ) (p : ℤ) (d : Wire) :=
  ∃ a, On g (p+y) a ∧ UniqueAt d Q a α

def Pattern (g Q n : ℕ) (y Δ : ℤ) (α : A → ℤ) (u v : Wire) :=
  ∃ z d, Packed g Q y α z d ∧ u = beacon g z + d ∧ v = shift (beacon g (z+Δ) + d) n

def annual (Q m T : ℕ) (u : Wire) : ℤ := Q * total T u - (m+1:ℤ)*T

theorem Packed.move (h : Packed g Q p α z d) (t : ℤ) : Packed g Q p α (z+t) (shift d t) := by
  obtain ⟨a,b,c⟩ := h
  exact ⟨_,by rw [add_right_comm z]; exact b.move t,c.move t⟩

theorem Pattern.move (h : Pattern g Q n p q α u v) (t : ℤ) :
    Pattern g Q n p q α (shift u t) (shift v t) := by
  obtain ⟨z,d,s,rfl,rfl⟩ := h
  refine ⟨_,_,s.move t,by rw [shift_add,beacon_move],?_⟩
  rw [show z+t+q=z+q+t by omega,← beacon_move g (z+q) t,← shift_add,shift_shift,shift_shift,add_comm (n:ℤ) t]

theorem uncovered (f : ∀ t ∈ blocked g p α, Bit (beacon g (z+t)+d)) :
    Within g (z+p) α d := by
  intro t w
  by_contra no
  have k : t-z ∈ blocked g p α := by
    rintro ⟨a,e⟩
    have v := e.move z
    rw [sub_add_cancel,show p+α a+z=z+p+α a by omega] at v
    exact no ⟨a,v⟩
  have s := (f _ k t).2
  rw [Pi.add_apply,add_sub_cancel,(beacon_eq _ _ _).mpr (On.self _ _)] at s
  omega

theorem exact_total (b : Exact u n) (h : Repeats T u) : n*total T u = (T:ℤ) := by
  rw [← count_avg h n 0,show (fun t : ℤ => count u (0+t*n) n) = fun _ => 1 from
    funext (fun _ => b _), total_const,mul_one]

theorem rate_cap (mul : m*g=Q) (hm : 1 < m) (pt : 0 < T) (k : annual Q m T u ≤ 0) :
    g*total T u < 2*(T:ℤ) := by
  have e : (Q:ℤ)=m*g := by exact_mod_cast mul.symm
  unfold annual at k
  rw [e,mul_assoc] at k
  have t : 0 < (T:ℤ) := by omega
  have m1 : (1:ℤ) < m := by omega
  by_contra! w
  have v := mul_le_mul_of_nonneg_left w (by omega : (0:ℤ) ≤ m)
  have p := mul_lt_mul_of_pos_right m1 t
  linarith only [v,p,k]

theorem Sweep.tight (s : Sweep M n C g Q w q (blocked g p α))
    (L : Bands g Q w α) (mul : m*g=Q) (hm : 1 < m)
    (h : Run M T u v e) (k : fee Q n C T u e = 0) :
    0 ≤ annual Q m T u ∧ (annual Q m T u = 0 → Pattern g Q n p q α u v) := by
  suffices j : annual Q m T u ≤ 0 → 0 ≤ annual Q m T u ∧ Pattern g Q n p q α u v by
    by_cases a : annual Q m T u ≤ 0
    · exact ⟨(j a).1,fun _ => (j a).2⟩
    exact ⟨by omega,by omega⟩
  intro j
  obtain ⟨z,d,hd,rd,f,rfl,rfl,ck⟩ := s.clean h k (rate_cap mul hm h.pos j)
  have slot := uncovered ck
  have kd := L.mass slot hd f rd
  have rp : Repeats T (beacon g z) := by
    intro t
    have a := h.rep.1 t
    rw [Pi.add_apply,Pi.add_apply,rd t] at a
    exact add_right_cancel a
  have g0 := L.short
  have e := exact_total (beacon_exact (by omega : 0<g) z) rp
  have cost : annual Q m T (beacon g z + d) = Q*total T d - T := by
    unfold annual
    rw [plus,mul_add,show (Q:ℤ)*total T (beacon g z) = m*T by
      rw [← mul,Nat.cast_mul,mul_assoc,e]]
    ring
  obtain ⟨b,wb,xb⟩ := L.pack slot hd f rd h.pos (by omega)
  exact ⟨by omega,z,d,⟨b,wb,xb⟩,rfl,rfl⟩

end EVC.Charge

/-
Pay for errors at fixed cells and compose the resulting interval guarantees.
The running cost is affine in the integrated current and in the duration.
-/

namespace EVC.Charge
variable {A : Type} {M : Meter} {T n m g Q w L C : ℕ} {u v e : Wire}
  {p q r z j k : ℤ} {α : A → ℤ}

def fixed (M : Meter) (Q n C : ℕ) (x : M.S) := (Q:ℤ) * (M.e x - n * M.i x) - C
def quota (M : Meter) (Q m : ℕ) (x : M.S) := (Q:ℤ) * M.i x - ((m:ℤ)+1)
def adjusted (M : Meter) (Q n C m : ℕ) (k : ℤ) :=
  adjust k (fixed M Q n C) (quota M Q m)

def limit (M : Meter) (Q m : ℕ) := @bound _ M.fs (quota M Q m)
noncomputable def fine (M : Meter) (Q n C m : ℕ) (k : ℤ) :=
  let _ := M.fs
  bound (debit M.next (adjusted M Q n C m k))

def EqAt (z : ℤ) (l : ℕ) (u v : Wire) := ∀ t, z ≤ t → t < z+l → u t = v t

def Piece (g Q n : ℕ) (p q : ℤ) (α : A → ℤ) (u v : Wire) (z : ℤ) (l : ℕ) :=
  0 < l → ∃ a b, Pattern g Q n p q α a b ∧ EqAt z l u a ∧ EqAt z l v b

def paid (Q n C m T : ℕ) (k : ℤ) (u e : Wire) :=
  k * fee Q n C T u e + annual Q m T u

theorem fixed_score (f : ℤ → M.S) :
    total T (fun t => fixed M Q n C (f t)) = fee Q n C T (M.i ∘ f) (M.e ∘ f) := by
  unfold fixed fee work
  rw [total_sub,total_mul,total_sub,total_mul,total_const,mul_comm (T:ℤ)]
  rfl

theorem quota_score (f : ℤ → M.S) :
    total T (fun t => quota M Q m (f t)) = annual Q m T (M.i ∘ f) := by
  unfold quota annual
  rw [total_sub,total_mul,total_const,mul_comm (T:ℤ)]
  rfl

theorem adjust_score (f : ℤ → M.S) :
    total T (fun t => adjusted M Q n C m k (f t)) = paid Q n C m T k (M.i ∘ f) (M.e ∘ f) := by
  unfold adjusted adjust paid
  rw [total_add,total_mul,fixed_score,quota_score]

theorem Sweep.price (s : Sweep M n C g Q w q (blocked g p α))
    (L : Bands g Q w α) (mul : m*g=Q) (hm : 1 < m)
    (big : limit M Q m < k) (fj : fine M Q n C m k < j) (h : Run M T u v e) :
    Penalty T (j * paid Q n C m T k u e) (Piece g Q n p q α u v) := by
  let _ := M.fs
  have gx : Good M.next (fixed M Q n C) := by
    apply of_orbit
    intro T f r
    rw [fixed_score]
    exact s.base ⟨f,r,rfl,rfl,rfl⟩
  have gy : ∀ ⦃a l⦄, Walk M.next a a l → score (fixed M Q n C) l = 0 →
      0 ≤ score (quota M Q m) l := by
    intro a l h e
    refine second_of_orbit ?_ h e
    intro T f r x
    rw [fixed_score] at x
    rw [quota_score]
    exact (s.tight L mul hm ⟨f,r,rfl,rfl,rfl⟩ x).1
  have ok : Good M.next (adjusted M Q n C m k) :=
    fun _ _ w => (perturb gx gy big w).1
  obtain ⟨f,r,rfl,rfl,rfl⟩ := h
  refine (optimal ok fj r).map (by rw [adjust_score]) ?_
  intro z l c hl
  obtain ⟨t,a,o,x,eq⟩ := c hl
  have zero : score (adjusted M Q n C m k) (trail a 0 t) = 0 := by
    rw [trail_weight]
    simpa only [zero_add] using x
  obtain ⟨b,d⟩ := (perturb gx gy big o.walk).2 zero
  rw [trail_weight] at b d
  simp only [zero_add,fixed_score,quota_score] at b d
  have a0 := (s.tight L mul hm ⟨a,o,rfl,rfl,rfl⟩ b).2 d
  refine ⟨_,_,a0.move z,?_,?_⟩
  all_goals
    intro i w v
    have g := eq (i-z).toNat (by omega)
    rw [show ((i-z).toNat:ℤ) = i-z by omega,add_sub_cancel] at g
    simp [shift,g]

end EVC.Charge

namespace EVC.Charge

abbrev Rule := Wire → Wire → Test

def invoice (D H C : ℤ) (T : ℕ) (u e : Wire) := D * total T e - H * total T u - C*T

structure Lower (M : Meter) (D H C : ℤ) (R : Rule) : Prop where
  real : Conserves M
  price : ∀ ⦃T u v e⦄, Run M T u v e → Penalty T (invoice D H C T u e) (R u v)

variable {M N : Meter} {D H C J K a b : ℤ} {R S U : Rule} {T n m : ℕ} {u v x y e : Wire}

theorem Lower.change (h : Lower M D H C R) (x : H=J) (y : C=K)
    (f : ∀ ⦃u v z l⦄, R u v z l → S u v z l) :
    Lower M D J K S := by
  subst J K
  exact ⟨h.real,fun _ _ _ _ g => (h.price g).map le_rfl (fun _ _ h => f h)⟩

theorem Lower.series (h : Lower M D H C R) (g : Lower N D J K S)
    (glue : ∀ ⦃u v w z l⦄, R u v z l → S v w z l → U u w z l) :
    Lower (seq M N) D (H+J) (C+K) U := by
  refine ⟨h.real.series g.real,?_⟩
  intro T u v e k
  obtain ⟨b,x,y,w,p,rfl⟩ := seq_iff.mp k
  refine ((h.price w).both (g.price p)).map ?_ (fun _ _ q => glue q.1 q.2)
  apply le_of_eq
  unfold invoice
  rw [plus,h.real.same w]
  ring

theorem eqat_delta (h : Balanced u v e) (c : Clear e a n) (d : Clear e (a+1) n) :
    EqAt a n u v := by
  intro t l r
  have m := h t
  have j := c (t-a).toNat (by omega)
  have k := d (t-a).toNat (by omega)
  rw [show a+1+((t-a).toNat:ℤ)=t+1 by omega] at k
  rw [show a+((t-a).toNat:ℤ)=t by omega] at j
  omega

theorem Balanced.fee (h : Balanced u v e) (r : Repeats T e) (nn : ∀ t, 0 ≤ e t) :
    Penalty T (2*total T e) (fun z m => EqAt z m u v) := by
  have p := Penalty.monitor r nn
  exact (p.both (p.shifted 1)).map (by omega) (fun _ _ q => eqat_delta h q.1 q.2)

theorem Lower.forked (h : Lower M D H C R) (g : Lower N D H K S) (big : 2 ≤ D)
    (glue : ∀ ⦃u v a b c d z l⦄, UnitFlow u → UnitFlow v →
      EqAt z l u (a+c) → EqAt z l v (b+d) → R a b z l → S c d z l → U u v z l) :
    Lower (fork M N) D H (C+K) U := by
  refine ⟨h.real.parallel g.real,?_⟩
  intro T u v e k
  obtain ⟨a,b,c,d,x,y,l,r,w,p,q,rfl⟩ := fork_iff.mp k
  have bl (t) := (q.bl t).1
  have br (t) := (q.br t).1
  have y1 := q.left.fee q.rl bl
  have y2 := q.right.fee q.rr br
  refine (((h.price w).both (g.price p)).both (y1.both y2)).map ?_ ?_
  · have m := q.left.same q.rl
    rw [plus] at m
    have cl := Int.mul_le_mul_of_nonneg_right big (total_nn T bl)
    have cr := Int.mul_le_mul_of_nonneg_right big (total_nn T br)
    unfold invoice
    rw [plus,plus,plus,m]
    linarith only [cl,cr]
  · intro z n h
    exact glue q.bu q.bv h.2.1 (fun t e f => (h.2.2 t e f).symm) h.1.1 h.1.2

def Delay (n : ℕ) (u v : Wire) (z : ℤ) (l : ℕ) :=
  ∀ t, z ≤ t → t+n < z+l → v (t+n) = u t

theorem Delay.then_delay {w : Wire} (h : Delay n u v a T) (g : Delay m v w a T) :
    Delay (n+m) u w a T := by
  intro t l r
  rw [Nat.cast_add,← add_assoc,g _ (by omega) (by omega),h t l (by omega)]

theorem Lower.extend (h : Lower M D H C (Delay n)) (g : Lower N D J K (Delay m)) :
    Lower (seq M N) D (H+J) (C+K) (Delay (n+m)) :=
  h.series g (fun _ _ _ _ _ w p => w.then_delay p)

theorem Lower.single (big : 2 ≤ D) (n : ℕ) :
    Lower (meter n true) D D 0 (Delay 1) := by
  refine ⟨Conserves.atom _ _,?_⟩
  intro T u v e h
  have f := atom_iff.mp h
  let r := fun t => e t - v t
  have rep : Repeats T r := by intro t; unfold r; rw [f.re,f.rv]
  have nn (t) : 0 ≤ r t := sub_nonneg.mpr (f.slow rfl t)
  have z := Penalty.monitor rep nn
  refine (z.both (z.shifted 1)).map ?_ ?_
  · have w := Int.mul_le_mul_of_nonneg_right big (total_nn T nn)
    unfold invoice
    rw [f.bal.same f.re]
    have p : total T r = total T e - total T v := total_sub _ _ _
    rw [p] at w ⊢
    linarith only [w]
  · rintro a m ⟨c,d⟩ t l w
    have m1 := c (t-a).toNat (by omega)
    have m2 := d (t-a).toNat (by omega)
    rw [show a+1+((t-a).toNat:ℤ)=t+1 by omega] at m2
    rw [show a+((t-a).toNat:ℤ)=t by omega] at m1
    unfold r at m1 m2
    have := f.bal t
    rw [Nat.cast_one]; omega

end EVC.Charge

namespace EVC.Charge
variable {A : Type} {M N : Meter} {T n m g Q w L C : ℕ} {u v h : Wire}
  {p q r z j k D H B : ℤ} {α : A → ℤ}

def Via (g Q n : ℕ) (p q : ℤ) (α : A → ℤ) (u v : Wire) (z : ℤ) (l : ℕ) :=
  n < l → ∃ a d, Packed g Q p α a d ∧
    ∀ t, z ≤ t → t+n < z+l →
      u t = beacon g a t + d t ∧ v (t+n) = beacon g (a+q) t + d t

theorem Piece.via (h : Piece g Q n p q α u v z T) : Via g Q n p q α u v z T := by
  intro ht
  obtain ⟨b,c,⟨a,d,ok,rfl,rfl⟩,s,t⟩ := h (by omega)
  refine ⟨a,d,ok,?_⟩
  intro i l b
  rw [s _ l (by omega),t _ (by omega) b,shift,add_sub_cancel_right]
  exact ⟨rfl,rfl⟩

theorem Via.passive (h : Via g Q n p q α u v z T) (eq : On g 0 q) :
    Delay n u v z T := by
  intro t l b
  obtain ⟨a,d,s,w⟩ := h (by omega)
  have e := eq.move a
  rw [zero_add,add_comm q] at e
  rw [(w t l b).1,(w t l b).2,← beacon_same e]

theorem Via.pre (a : Delay m u v z T) (b : Via g Q n p q α v h z T) :
    Via g Q (m+n) p q α u h z T := by
  intro k
  obtain ⟨c,d,s,y⟩ := b (by omega)
  refine ⟨_,_,s.move (-(m:ℤ)),?_⟩
  intro t l r
  have w := y (t+m) (by omega) (by omega)
  rw [a t l (by omega)] at w
  rw [Nat.cast_add,← add_assoc,show c+ -(m:ℤ)+q=c+q+ -m by omega,
    ← beacon_move g c,← beacon_move g (c+q)]
  simpa [shift] using w

theorem Sweep.lower (s : Sweep M n C g Q w q (blocked g p α))
    (L : Bands g Q w α) (mul : m*g=Q) (hm : 1 < m)
    (big : limit M Q m < k) (fj : fine M Q n C m k < j) :
    Lower M (j*k*Q) (j*Q*(k*n-1)) (j*(k*C+(m+1:ℤ))) (Via g Q n p q α) := by
  refine ⟨s.real,?_⟩
  intro T u v e h
  refine (s.price L mul hm big fj h).map ?_ (fun _ _ e => e.via)
  unfold invoice paid fee annual work
  exact le_of_eq (by ring)

theorem Lower.prepend (a : Lower M D H B (Delay m))
    (b : Lower N D j k (Via g Q n p q α)) :
    Lower (seq M N) D (H+j) (B+k) (Via g Q (m+n) p q α) :=
  a.series b (fun _ _ _ _ _ f h => Via.pre f h)

end EVC.Charge

/-
An abstract network has both necessary conditions on measurements and sufficient
conditions on a periodic schedule. The two use the same plant and cost parameters.
-/

namespace EVC.Charge
variable {T n m g Q w h k K : ℕ} {u v r s f : Wire} {x y C D H J B a : ℤ}

inductive Plant where
  | pulse
  | spot (d : ℕ)
  | join (P R : Plant)
  | both (P R : Plant)

noncomputable def core (K : ℕ) : ℕ → Meter
  | 0 => meter K false
  | d+1 => seq (meter K true) (seq (core K d) (meter K true))

noncomputable def test (K : ℕ) : Plant → Meter
  | .pulse => meter K true
  | .spot d => requireOne (core K d)
  | .join P R => seq (test K P) (test K R)
  | .both P R => fork (test K P) (test K R)

theorem core_straight (K d : ℕ) : Straight (core K d) (2*d) := by
  induction d with
  | zero => exact Straight.fast _
  | succ d ih =>
    rw [show 2*(d+1)=1+(2*d+1) by omega]
    exact (Straight.slow _).series (ih.series (Straight.slow _))

structure Train (T : ℕ) (u : Wire) : Prop where
  pos : 0 < T
  bit : Bit u
  rep : Repeats T u

theorem Train.move (t : Train T u) (d : ℤ) : Train T (shift u d) :=
  ⟨t.pos,t.bit.move d,t.rep.move d⟩

theorem Train.plus (p : Train T u) (q : Train T v) (h : Bit (u+v)) : Train T (u+v) :=
  ⟨p.pos,h,fun t => by rw [Pi.add_apply,Pi.add_apply,p.rep t,q.rep t]⟩

theorem Full.enlarge (hu : Full u n) (h : Bit u) (s : n ≤ m) : Full u m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le s
  intro t
  rw [count_split]
  exact le_add_of_le_of_nonneg (hu t) (total_nn _ (fun _ => h.nn _))

inductive Plan (h T : ℕ) : Plant → Wire → Wire → ℤ → Prop where
  | pulse {u : Wire} (hu : Train T u) (full : Full u h) :
      Plan h T .pulse u (shift u 1) (total T u)
  | spot {d : ℕ} {u : Wire} (p : 0 < d) (s : 2*d ≤ h) (hu : Train T u) (full : Full u (2*d)) :
      Plan h T (.spot d) u (shift u (2*d : ℕ)) (2*(d:ℤ) * total T u)
  | join {P R : Plant} {u v r : Wire} {x y : ℤ} (l : Plan h T P u r x) (p : Plan h T R r v y) :
      Plan h T (.join P R) u v (x+y)
  | both {P R : Plant} {u v s f : Wire} {x y : ℤ} (l : Plan h T P u v x) (p : Plan h T R s f y)
      (left : Bit (u+s)) (right : Bit (v+f)) :
      Plan h T (.both P R) (u+s) (v+f) (x+y)

variable {P R : Plant}

theorem Plan.sound (p : Plan h T P u v x) : Train T u ∧ Train T v ∧ total T u = total T v := by
  induction p with
  | pulse f => exact ⟨f,f.move _,(total_shift f.rep _).symm⟩
  | spot _ _ f => exact ⟨f,f.move _,(total_shift f.rep _).symm⟩
  | join _ _ a b => exact ⟨a.1,b.2.1,a.2.2.trans b.2.2⟩
  | both _ _ l r a b =>
    exact ⟨a.1.plus b.1 l,a.2.1.plus b.2.1 r,by rw [plus,plus,a.2.2,b.2.2]⟩

def Works (h T : ℕ) (P : Plant) (D H C : ℤ) (u v : Wire) :=
  ∃ x, Plan h T P u v x ∧ D*x = H*total T u+C*T

theorem Works.serial (p : Works h T P D H C u r) (q : Works h T R D J B r v) :
    Works h T (.join P R) D (H+J) (C+B) u v := by
  obtain ⟨x,a,b⟩ := p
  obtain ⟨y,c,d⟩ := q
  exact ⟨_,a.join c,by rw [mul_add,b,d,a.sound.2.2]; ring⟩

theorem Works.parallel (p : Works h T P D H C u v) (q : Works h T R D H B s f)
    (l : Bit (u+s)) (r : Bit (v+f)) :
    Works h T (.both P R) D H (C+B) (u+s) (v+f) := by
  obtain ⟨x,a,b⟩ := p
  obtain ⟨y,c,d⟩ := q
  exact ⟨_,a.both c l r,by rw [mul_add,b,d,plus]; ring⟩

theorem Works.price (p : Works h T P D H C u v) {E F G : ℤ}
    (eq : ∀ x : ℤ, D*x = H*total T u+C*T → E*x = F*total T u+G*T) :
    Works h T P E F G u v := by
  obtain ⟨x,a,b⟩ := p
  exact ⟨x,a,eq x b⟩

def Pass (h : ℕ) (P : Plant) (D H C : ℤ) (n : ℕ) :=
  ∀ ⦃T u⦄, Train T u → Full u h → Works h T P D H C u (shift u n)

theorem Pass.join (p : Pass h P D H C n) (q : Pass h R D J B m) :
    Pass h (.join P R) D (H+J) (C+B) (n+m) := by
  intro T u w k
  rw [Nat.cast_add,← shift_shift]
  exact (p w k).serial (q (w.move _) (k.move _))

end EVC.Charge

namespace EVC.Charge

variable {P R : Plant} {n m h K T g a b Q w d δ C : ℕ} {D : ℤ} {u v : Wire}

def line (n : ℕ) : Plant := Nat.rec (motive:=fun _ => Plant) Plant.pulse (fun _ p => Plant.join p .pulse) (n-1)

theorem line_one : line 1 = Plant.pulse := rfl

theorem line_more (n : ℕ) (pn : 0 < n) : line (n+1) = Plant.join (line n) .pulse := by
  cases n with
  | zero => omega
  | succ => rfl

theorem line_ind {motive : ℕ → Prop} (one : motive 1)
    (step : ∀ n, 0 < n → motive n → motive (n+1)) (pn : 0 < n) : motive n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n; exact one
    exact step n (by omega) (ih (by omega))

theorem weak_line (K : ℕ) (pn : 0 < n) (big : 2 ≤ D) :
    Lower (test K (line n)) D (D*n) 0 (Delay n) := by
  refine line_ind (motive:=fun n => Lower (test K (line n)) D (D*n) 0 (Delay n)) ?_ ?_ pn
  · rw [Nat.cast_one,mul_one]; exact Lower.single big K
  · intro n p ih
    rw [line_more _ p,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    exact (ih.extend (Lower.single big K)).change rfl (add_zero _) (fun _ _ _ _ h => h)

theorem line_straight (K : ℕ) (pn : 0 < n) : Straight (test K (line n)) n := by
  refine line_ind (motive:=fun n => Straight (test K (line n)) n) ?_ ?_ pn
  · exact Straight.slow _
  · intro n p ih; rw [line_more _ p]; exact ih.series (.slow _)

theorem line_pass (h : ℕ) (pn : 0 < n) (D : ℤ) : Pass h (line n) D (D*n) 0 n := by
  have base : Pass h (line 1) D D 0 1 := by
    intro T u w k
    rw [Nat.cast_one]
    exact ⟨_,.pulse w k,by simp⟩
  refine line_ind (motive:=fun n => Pass h (line n) D (D*n) 0 n) ?_ ?_ pn
  · rw [Nat.cast_one,mul_one]; exact base
  · intro n p ih
    rw [line_more _ p,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    simpa only [line_one,zero_add] using ih.join base

def Sized (h : ℕ) : Plant → Prop
  | .pulse => True
  | .spot d => 0 < d ∧ 2*d ≤ h
  | .join p q | .both p q => Sized h p ∧ Sized h q

theorem size_line (h : ℕ) (pn : 0 < n) : Sized h (line n) := by
  refine line_ind (motive:=fun n => Sized h (line n)) ?_ ?_ pn
  · trivial
  · intro n p ih; rw [line_more _ p]; exact ⟨ih,trivial⟩

structure Plank (P : Plant) (K h n g a : ℕ) : Prop where
  sz : Sized h P
  lo : Measured (test K P) n g a
  hi : ∀ ⦃T u⦄, Train T u → Full u g → Plan h T P u (shift u n) (n*total T u)

theorem Plank.join (p : Plank P K h n g a) (q : Plank R K h m g b) :
    Plank (.join P R) K h (n+m) g (a+b) := by
  refine ⟨⟨p.sz,q.sz⟩,p.lo.series q.lo,?_⟩
  intro T u w f
  have k := (p.hi w f).join (q.hi (w.move _) (f.move _))
  rw [shift_shift,total_shift w.rep] at k
  rw [Nat.cast_add,add_mul]
  exact k

theorem Plank.plain (K : ℕ) (pg : g ≤ h) (pn : 0 < n) :
    Plank (line n) K h n g 0 := by
  refine ⟨size_line _ pn,(line_straight _ pn).bare _,?_⟩
  intro T u w f
  obtain ⟨x,q,z⟩ := line_pass h pn 1 w (f.enlarge w.bit pg)
  simp at z
  rw [z] at q; exact q

theorem Plank.marked (K : ℕ) (ph : g ≤ h) (p : 0 < g) (w : Even g) :
    ∃ P, Plank P K h g g 1 := by
  obtain ⟨k,r⟩ := w
  have eq : g=2*k := by omega
  rw [eq] at ph p ⊢
  refine ⟨.spot k,⟨by omega,ph⟩,(core_straight K k).block,?_⟩
  intro T u a b
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact .spot (by omega) ph a b

theorem dual (K : ℕ) (ph : g ≤ h) (p : 0 < g) (w : Even g) (len : 2*g < n) :
    ∃ P, Plank P K h n g 2 := by
  obtain ⟨P,l⟩ := Plank.marked K ph p w
  have k := (l.join l).join (Plank.plain K ph (by omega : 0 < n-(g+g)))
  rw [show g+g+(n-(g+g))=n by omega] at k
  exact ⟨_,k⟩

theorem single (K : ℕ) (ph : g ≤ h) (p : 0 < g) (w : Even g) (len : g < n) :
    ∃ P, Plank P K h n g 1 := by
  obtain ⟨P,l⟩ := Plank.marked K ph p w
  have k := l.join (Plank.plain K ph (by omega : 0 < n-g))
  rw [show g+(n-g)=n by omega] at k
  exact ⟨_,k⟩
end EVC.Charge

namespace EVC.Charge
variable {P R : Plant} {n m h K T g a b Q w d δ C L : ℕ} {p r q z : ℤ}
   {u v : Wire} {A B S : Set ℤ}

structure Built (P : Plant) (K h n C g Q w : ℕ) (p : ℤ) (A : Set ℤ) : Prop where
  sz : Sized h P
  lo : Sweep (test K P) n C g Q w p A
  hi : ∀ ⦃T z v⦄, Train T (beacon g z) → Train T v → Full v (Q+w) →
    Bit (beacon g z+v) → Bit (beacon g (z+p)+v) →
    (∀ i ∈ A, Bit (beacon g (z+i)+v)) →
    Works h T P Q (Q*(n:ℤ)) C (beacon g z+v) (shift (beacon g (z+p)+v) n)

structure Setting (h g Q w m : ℕ) : Prop where
  pos : 0 < g
  eq : m*g=Q
  many : 1 < m
  fit : Q+w ≤ h
  even : Even g
  wide : Even (Q+w)

theorem Setting.large (r : Setting h g Q w m) : g ≤ Q := by
  have j := Nat.mul_le_mul_right g (show 1 ≤ m by have := r.many; omega)
  rwa [one_mul,r.eq] at j

theorem bridge (K : ℕ) (c : Setting h g Q w m)
    (d : 0 < δ) (sm : δ ≤ g) :
    ∃ P n C, 0 < n ∧ Built P K h n C g Q w δ {(δ:ℤ)} := by
  let n := 2*g+(Q+w)+1
  have p := c.pos
  have q := c.large
  have l := c.fit
  obtain ⟨X,f⟩ := dual K (by omega : g ≤ h) p c.even (by unfold n; omega : 2*g < n+δ)
  obtain ⟨Y,b⟩ := single K c.fit (by omega) c.wide (by unfold n; omega : Q+w < n)
  have hm := c.many
  have n0 : 0 < n := by unfold n; omega
  refine ⟨.both X Y,n,m*δ,n0,⟨f.sz,b.sz⟩,
    Sweep.forked f.lo b.lo c.eq (by omega) n0 d sm,?_⟩
  intro T z v pt dv full i o _
  have a := f.hi pt (fun t => (beacon_exact p _ t).ge)
  have y := b.hi dv full
  have e : shift (beacon g z) (↑(n+δ:ℕ)) + shift v n = shift (beacon g (z+δ)+v) n := by
    rw [Nat.cast_add,add_comm (n:ℤ),← shift_shift,beacon_move,shift_add]
  refine ⟨_,e ▸ a.both y i (e.symm ▸ o.move n),?_⟩
  have k := exact_total (beacon_exact p z) pt.rep
  rw [plus,Nat.cast_add,Nat.cast_mul]
  have f1 : (Q:ℤ)*total T (beacon g z)=m*T := by
    rw [← c.eq,Nat.cast_mul,mul_assoc,k]
  linear_combination (δ:ℤ)*f1

theorem Built.then_build (a0 : Built P K h n a g Q w p A)
    (b0 : Built R K h L b g Q w q B) (hg : 0 < g) (hp : On g (p+q) r)
    (hs : ∀ t ∈ S, (∃ i ∈ A, On g i t) ∨ (∃ i ∈ B, On g (p+i) t))
    (l : ∀ t ∈ A, t ∈ S) (o : p ∈ S) (k : ∀ t ∈ B, p+t ∈ S) :
    Built (.join P R) K h (n+L) (a+b) g Q w r S := by
  refine ⟨⟨a0.sz,b0.sz⟩,a0.lo.series b0.lo hg hp hs,?_⟩
  intro T z v f d full i e c
  have y := a0.hi f d full i (c _ o) (fun t w => c _ (l t w))
  have eq (t : ℤ) : beacon g (z+p+n+t)+shift v n =
      shift (beacon g (z+(p+t))+v) n := by
    rw [shift_add,beacon_move,show z+p+n+t=z+(p+t)+n by omega]
  have st := f.move (p+n)
  rw [beacon_move,← add_assoc] at st
  have en : On g (z+(p+q)) (z+r) := by simpa only [add_comm _ z] using hp.move z
  have st' : Bit (beacon g (z+p+n)+shift v n) := by
    rw [← beacon_move,← shift_add]; exact (c _ o).move _
  have x := b0.hi st (d.move n) (full.move n) st'
    (by rw [eq,beacon_same en]; exact e.move _)
    (fun t w => by rw [eq]; exact (c _ (k t w)).move _)
  rw [eq,beacon_same en,shift_shift,← beacon_move,← shift_add] at x
  rw [Nat.cast_add,Nat.cast_add,mul_add]
  exact y.serial x

end EVC.Charge

namespace EVC.Charge
open Finset
variable {P R : Plant} {n m h K T g a b Q w d δ C L : ℕ} {p r q z : ℤ}
   {u v : Wire} {A B S : Set ℤ}

def Fabric (K h g Q w : ℕ) (p : ℤ) (A : Set ℤ) :=
  ∃ P n C, 0 < n ∧ Built P K h n C g Q w p A

theorem Fabric.join (a0 : Fabric K h g Q w p A)
    (b0 : Fabric K h g Q w q B) (hg : 0 < g) (hp : On g (p+q) r)
    (hs : ∀ t ∈ S, (∃ i ∈ A, On g i t) ∨ (∃ i ∈ B, On g (p+i) t))
    (l : ∀ t ∈ A, t ∈ S) (o : p ∈ S) (k : ∀ t ∈ B, p+t ∈ S) :
    Fabric K h g Q w r S := by
  obtain ⟨P,n,C,f,x⟩ := a0
  obtain ⟨R,L,D,j,y⟩ := b0
  exact ⟨_,_,_,by omega,x.then_build y hg hp hs l o k⟩

theorem small_delta (hg : 0 < g) (r : ℤ) : ∃ d : ℕ, 0 < d ∧ d ≤ g ∧ On g r d := by
  obtain ⟨c,k,l,w⟩ := On.recent g hg r 1
  exact ⟨c.toNat,by omega,by omega,by rwa [Int.toNat_of_nonneg (by omega)]⟩

def avoid (g : ℕ) (s : Finset ℤ) := {t | On g 0 t ∨ ∃ i ∈ s, On g i t}

theorem probe (K : ℕ) (c : Setting h g Q w m) (t : ℤ) :
    Fabric K h g Q w 0 (avoid g {t}) := by
  obtain ⟨d,u,v,ed⟩ := small_delta c.pos t
  obtain ⟨a,w,b,ea⟩ := small_delta c.pos (-(d:ℤ))
  have k : On g 0 ((d:ℤ)+a) := by
    have := ea.move d
    rwa [neg_add_cancel,add_comm] at this
  apply Fabric.join (bridge K c u v) (bridge K c w b) c.pos k.symm
  · rintro i (e|⟨j,s,e⟩)
    · exact .inr ⟨a,rfl,k.symm.trans e⟩
    · rw [mem_singleton.mp s] at e
      exact .inl ⟨d,rfl,ed.symm.trans e⟩
  · rintro i rfl
    exact .inr ⟨t,mem_singleton_self _,ed⟩
  · exact .inr ⟨t,mem_singleton_self _,ed⟩
  · rintro i rfl; exact .inl k

theorem probes (K : ℕ) (c : Setting h g Q w m) (s : Finset ℤ) :
    Fabric K h g Q w 0 (avoid g s) := by
  induction s using Finset.induction_on with
  | empty =>
    have e := probe K c 0
    suffices avoid g {(0:ℤ)} = avoid g ∅ by rwa [← this]
    ext t
    simp [avoid]
  | @insert a s na ih =>
    apply ih.join (probe K c a) c.pos (by rw [add_zero]; exact On.self _ _)
    · rintro t (k|⟨i,e,y⟩)
      · exact .inl ⟨t,.inl k,On.self _ _⟩
      rcases mem_insert.mp e with rfl|e
      · exact .inr ⟨t,.inr ⟨i,mem_singleton_self _,y⟩,by rw [zero_add]; exact On.self _ _⟩
      · exact .inl ⟨t,.inr ⟨i,e,y⟩,On.self _ _⟩
    · rintro t (k|⟨i,e,y⟩)
      · exact .inl k
      · exact .inr ⟨i,mem_insert_of_mem e,y⟩
    · exact .inl (On.self _ _)
    · intro t k
      rw [zero_add]
      rcases k with k|⟨i,e,y⟩
      · exact .inl k
      · exact .inr ⟨i,mem_insert.mpr (.inl (mem_singleton.mp e)),y⟩

theorem complete (K : ℕ) (c : Setting h g Q w m) (zero : 0 ∈ A) (dst : q ∈ A)
    (cls : ∀ ⦃a b⦄, a ∈ A → On g a b → b ∈ A) :
    Fabric K h g Q w q A := by
  classical
  let s := (Ico (0:ℤ) g).filter (fun i => i ∈ A)
  obtain ⟨d,a,b,j⟩ := small_delta c.pos q
  apply (probes K c s).join (bridge K c a b) c.pos (by rw [zero_add]; exact j.symm)
  · intro t k
    obtain ⟨i,e,l,r⟩ := On.recent g c.pos t 0
    rw [zero_add] at r
    have v : i ∈ s := mem_filter.mpr ⟨mem_Ico.mpr ⟨l,r⟩,cls k e⟩
    exact .inl ⟨t,.inr ⟨i,v,e.symm⟩,On.self _ _⟩
  · rintro t (l|⟨i,e,h⟩)
    · exact cls zero l
    · exact cls (mem_filter.mp e).2 h
  · exact zero
  · rintro i rfl
    rw [zero_add]
    exact cls dst j

theorem blocked_cls {X : Type} {α : X → ℤ} (a : q ∈ blocked g p α) (e : On g q r) :
    r ∈ blocked g p α := fun ⟨x,h⟩ => a ⟨x,h.trans e.symm⟩

end EVC.Charge

namespace EVC.Charge
variable {X : Type} {M : Meter} {P : Plant} {n m h K T g a b Q w C L : ℕ} {p r q z : ℤ}
   {u v d : Wire} {α : X → ℤ}

namespace Bands
variable (s : Bands g Q w α)
include s

theorem qpos : 0 < Q := by have := s.len; have := s.short; omega

theorem spot (h : UniqueAt d Q z α) (k : On Q z p) :
    ∃ x, d (p+α x)=1 ∧ ∀ t, p ≤ t → t < p+Q → d t = if t=p+α x then 1 else 0 := by
  obtain ⟨x,a⟩ := h p k
  have m := s.width x
  have := s.short; have := s.len
  exact ⟨x,by rw [a _ (by omega) (by omega),if_pos rfl],a⟩

theorem read (h : UniqueAt d Q z α) (t : ℤ) (p : 0 < d t) :
    ∃ x, On Q (z+α x) t := by
  obtain ⟨i,l,r⟩ := divide_line Q s.qpos z t
  obtain ⟨x,a⟩ := h _ (On.mark Q z i)
  rw [a _ l r] at p
  split at p
  · rename_i e
    rw [e]
    exact ⟨x,(On.mark Q z i).move _⟩
  omega

theorem valid (h : UniqueAt d Q z α) : Bit d := by
  intro t
  obtain ⟨i,l,r⟩ := divide_line Q s.qpos z t
  obtain ⟨x,a⟩ := h _ (On.mark Q z i)
  rw [a _ l r]
  split <;> omega

theorem dense (h : UniqueAt d Q z α) : Full d (Q+w) := by
  intro t
  obtain ⟨i,e,l,r⟩ := On.recent Q s.qpos z t
  obtain ⟨x,a,_⟩ := s.spot h e
  have := s.width x
  exact a.ge.trans (count_at (s.valid h).nn (by omega) (by omega))

theorem amount (h : UniqueAt d Q z α) (r : Repeats T d) : Q*total T d = (T:ℤ) := by
  have k (i : ℤ) : count d (z+i*Q) Q = 1 := by
    obtain ⟨x,a,b⟩ := s.spot h (On.mark Q z i)
    have := s.width x
    have := s.short; have := s.len
    exact count_single (by omega) (by omega) a
      (fun t l r h => by rw [b t l r,if_neg h])
  rw [← count_avg r Q z,show (fun i : ℤ => count d (z+i*Q) Q) = fun _ => 1 from
    funext k,total_const,mul_one]

theorem safe (h : Packed g Q p α z d) (k : q ∈ blocked g p α) :
    Bit (beacon g (z+q) + d) := by
  obtain ⟨x,e,h⟩ := h
  intro t
  have a := s.valid h t
  have b := beacon_bit g (z+q) t
  rw [Pi.add_apply]
  by_cases u : beacon g (z+q) t = 1
  · by_cases v : 0 < d t
    · obtain ⟨i,v⟩ := s.read h t v
      have j := (((e.move (α i)).trans (v.weak s.many)).trans
        ((beacon_eq _ _ _).mp u).symm).move (-z)
      rw [show z+p+α i+ -z=p+α i by omega,show z+q+ -z=q by omega] at j
      exact (k ⟨i,j⟩).elim
    omega
  omega
end Bands

theorem Built.send (c : Built P K h n C g Q w q (blocked g p α))
    (s : Bands g Q w α) (start : 0 ∈ blocked g p α) (dst : q ∈ blocked g p α)
    (mul : m*g=Q) (pt : 0 < T) (gp : (g:ℕ) ∣ T)
    (y : Packed g Q p α z d) (rd : Repeats T d) (j k : ℤ) :
    Works h T P (j*k*Q) (j*Q*(k*n-1)) (j*(k*C+(m+1:ℤ))) (beacon g z+d)
      (shift (beacon g (z+q)+d) n) := by
  have r : Repeats T (beacon g z) := by
    intro t
    have w : On g t (t+T) := by unfold On; rw [add_sub_cancel_left]; exact_mod_cast gp
    unfold beacon
    apply if_congr _ rfl rfl
    exact ⟨fun a => On.trans a w.symm,fun a => On.trans a w⟩
  have a := exact_total (beacon_exact (by have := s.short; omega : 0 < g) z) r
  have in0 := s.safe y start
  rw [add_zero] at in0
  obtain ⟨b,w,f⟩ := y
  have x := c.hi ⟨pt,beacon_bit _ _,r⟩ ⟨pt,s.valid f,rd⟩ (s.dense f) in0
    (s.safe ⟨b,w,f⟩ dst) (fun _ a => s.safe ⟨b,w,f⟩ a)
  have e : (Q:ℤ) * total T (beacon g z+d) = (m+1:ℤ)*T := by
    rw [plus,mul_add,s.amount f rd,add_mul,one_mul,← mul,Nat.cast_mul,mul_assoc,a]
  refine x.price (fun t g => ?_)
  linear_combination (j*k)*g + j*e

end EVC.Charge

namespace EVC.Charge
variable {X : Type} {P R : Plant} {n m h K T g a b Q w d δ C L : ℕ} {p r q z : ℤ}
  {u v : Wire} {α : X → ℤ}

structure Cell (K h g Q w m : ℕ) (p q : ℤ) (α : X → ℤ) where
  net : Plant
  span : ℕ
  bill : ℕ
  len : 0 < span
  cfg : Setting h g Q w m
  bands : Bands g Q w α
  zero : 0 ∈ blocked g p α
  dst : q ∈ blocked g p α
  made : Built net K h span bill g Q w q (blocked g p α)

noncomputable def makeCell (K : ℕ) (s : Setting h g Q w m) (b : Bands g Q w α)
    (start : 0 ∈ blocked g p α) (target : q ∈ blocked g p α) : Cell K h g Q w m p q α := by
  have k : Fabric K h g Q w q (blocked g p α) :=
    complete K s start target (fun _ _ => blocked_cls)
  exact ⟨k.choose,k.choose_spec.choose,k.choose_spec.choose_spec.choose,
    k.choose_spec.choose_spec.choose_spec.1,s,b,start,target,k.choose_spec.choose_spec.choose_spec.2⟩

def scale (Q j k : ℕ) : ℤ := (j:ℤ)*k*Q
def money (C m j k : ℕ) := j*(k*C+(m+1))

namespace Cell
variable (c : Cell K h g Q w m p q α)
noncomputable def first (c : Cell K h g Q w m p q α) := limit (test K c.net) Q m
noncomputable def second (c : Cell K h g Q w m p q α) (k : ℕ) :=
  fine (test K c.net) Q c.span c.bill m k
def ready (c : Cell K h g Q w m p q α) (j k : ℕ) := c.first < k ∧ c.second k < j

variable {j k : ℕ}
theorem lower (big : c.ready j k) :
    Lower (test K c.net) (scale Q j k) (scale Q j k*c.span-j*Q) (money c.bill m j k)
      (Via g Q c.span p q α) := by
  refine (c.made.lo.lower c.bands c.cfg.eq c.cfg.many big.1 big.2).change ?_ ?_
    (fun _ _ _ _ h => h)
  · unfold scale; ring
  · simp [money]

theorem send (c : Cell K h g Q w m p q α) (j k : ℕ) (pt : 0 < T) (gp : g ∣ T)
    (y : Packed g Q p α z v) (rd : Repeats T v) :
    Works h T c.net (scale Q j k) (scale Q j k*c.span-j*Q) (money c.bill m j k)
      (beacon g z+v) (shift (beacon g (z+q)+v) c.span) := by
  have g := c.made.send c.bands c.zero c.dst c.cfg.eq pt gp y rd j k
  unfold scale money
  push_cast
  convert g using 1; ring

end Cell

def front (P R : Plant) (n : ℕ) := Nat.rec (motive:=fun _ => Plant) R
  (fun _ p => Plant.join P p) n

structure DelayUnit (P : Plant) (K h g Q : ℕ) (D H C : ℤ) (n : ℕ) (p : ℤ) (α : X → ℤ) : Prop where
  sz : Sized h P
  low : Lower (test K P) D H C (Delay n)
  hi : ∀ ⦃T z v⦄, 0 < T → g ∣ T → Packed g Q p α z v → Repeats T v →
    Works h T P D H C (beacon g z+v) (shift (beacon g z+v) n)

structure LineUnit (P : Plant) (K h g Q : ℕ) (D H C : ℤ) (n : ℕ) (p q : ℤ) (α : X → ℤ) : Prop where
  sz : Sized h P
  low : Lower (test K P) D H C (Via g Q n p q α)
  hi : ∀ ⦃T z v⦄, 0 < T → g ∣ T → Packed g Q p α z v → Repeats T v →
    Works h T P D H C (beacon g z+v) (shift (beacon g (z+q)+v) n)

variable {D H J A B : ℤ} {j k : ℕ}

theorem LineUnit.prepend (a : DelayUnit P K h g Q D H A n p α)
    (b : LineUnit R K h g Q D J B L p q α) :
    LineUnit (.join P R) K h g Q D (H+J) (A+B) (n+L) p q α := by
  refine ⟨⟨a.sz,b.sz⟩,a.low.prepend b.low,?_⟩
  intro T z v t l s r
  have f := b.hi t l (s.move n) (r.move n)
  rw [show z+n+q=z+q+n by omega,← beacon_move g (z+q) n,← shift_add,shift_shift,
    ← beacon_move g z n,← shift_add] at f
  rw [Nat.cast_add]
  exact (a.hi t l s r).serial f

end EVC.Charge

namespace EVC.Charge
variable {X : Type} {P R : Plant} {n m h K T g a b Q w d δ C L j k : ℕ}
  {p q z : ℤ} {u v : Wire} {α : X → ℤ} {D H J A B : ℤ}

theorem Cell.unit (s : Cell K h g Q w m p q α) (hs : s.ready j k) :
    LineUnit s.net K h g Q (scale Q j k) (scale Q j k*s.span-j*Q)
      (money s.bill m j k) s.span p q α :=
  ⟨s.made.sz,s.lower hs,fun _ _ _ a b c d => s.send j k a b c d⟩

theorem LineUnit.neutral (s : LineUnit P K h g Q D H A n p 0 α) :
    DelayUnit P K h g Q D H A n p α := by
  refine ⟨s.sz,s.low.change rfl rfl (fun _ _ _ _ e => e.passive (On.self _ _)),?_⟩
  intro T z v a b c d
  simpa only [add_zero] using s.hi a b c d

theorem LineUnit.repeat (f : DelayUnit P K h g Q D H A n p α)
    (s : LineUnit R K h g Q D J B L p q α) (r : ℕ) :
    LineUnit (front P R r) K h g Q D (r*H+J) (r*A+B) (r*n+L) p q α := by
  induction r with
  | zero => simpa [front] using s
  | succ r ih =>
    rw [show (r+1)*n+L=n+(r*n+L) by ring,
      show (↑(r+1:ℕ):ℤ)*H+J=H+(r*H+J) by push_cast; ring,
      show (↑(r+1:ℕ):ℤ)*A+B=A+(r*A+B) by push_cast; ring]
    exact ih.prepend f

theorem beacon_rep (z : ℤ) (gp : g ∣ T) : Repeats T (beacon g z) := by
  intro t
  have w : On g t (t+T) := by unfold On; rw [add_sub_cancel_left]; exact_mod_cast gp
  unfold beacon
  apply if_congr _ rfl rfl
  exact ⟨fun a => On.trans a w.symm,fun a => On.trans a w⟩

theorem Cell.bare (s : Cell K h g Q w m p q α) (pn : 0 < n) (big : 2 ≤ D) :
    DelayUnit (line n) K h g Q D (D*n) 0 n p α := by
  refine ⟨size_line _ pn,weak_line K pn big,?_⟩
  intro T z v t l y r
  have b := s.bands.safe y s.zero
  rw [add_zero] at b
  obtain ⟨a,i,f⟩ := y
  have bit := s.bands.valid f
  have u : Train T (beacon g z) := ⟨t,beacon_bit _ _,beacon_rep z l⟩
  apply line_pass h pn D (u.plus ⟨t,bit,r⟩ b)
  intro k
  have a0 := (s.bands.dense f).enlarge bit s.cfg.fit k
  exact a0.trans (total_le h (u:=fun t => v (k+t)) (w:=fun t => (beacon g z+v) (k+t))
    (fun t => le_add_of_nonneg_left (u.bit.nn _)))

structure Kit (K h g Q w m : ℕ) (p q : ℤ) (α : X → ℤ) where
  stay : Cell K h g Q w m p 0 α
  last : Cell K h g Q w m p q α

namespace Kit
variable (s : Kit K h g Q w m p q α)
def ok (s : Kit K h g Q w m p q α) (j k : ℕ) := s.stay.ready j k ∧ s.last.ready j k

def used (s : Kit K h g Q w m p q α) (r : ℕ) := r*s.stay.span + s.last.span

def cost (s : Kit K h g Q w m p q α) (j k r : ℕ) :=
  r * money s.stay.bill m j k + money s.last.bill m j k

def build (s : Kit K h g Q w m p q α) (n r : ℕ) : Plant :=
  .join (line (n - s.used r)) (front s.stay.net s.last.net r)

theorem make (h0 : s.ok j k) (big : 2 ≤ scale Q j k)
    (pad : s.used (k*d-1) < n) (kd : 0 < k*d) (le : d ≤ n) :
    LineUnit (s.build n (k*d-1)) K h g Q (scale Q j k) (scale Q j k*(↑(n-d:ℕ):ℤ))
      (s.cost j k (k*d-1)) n p q α := by
  let r := k*d-1
  have t := (s.last.unit h0.2).repeat (s.stay.unit h0.1).neutral r
  have b := t.prepend (s.stay.bare (show 0 < n - s.used r from Nat.sub_pos_of_lt pad) big)
  have eq : n - s.used r + (r*s.stay.span+s.last.span) = n := Nat.sub_add_cancel pad.le
  have q0 : (scale Q j k)*↑(n - s.used r : ℕ) +
        (r*(scale Q j k*s.stay.span-j*Q) + (scale Q j k*s.last.span-j*Q)) =
        scale Q j k*(↑(n-d:ℕ):ℤ) := by
    have h1 : (↑(n-s.used r:ℕ):ℤ) + (r*s.stay.span + (s.last.span:ℤ)) = n := by exact_mod_cast eq
    have h2 : (r:ℤ)+1=(k:ℤ)*d := by exact_mod_cast (show r+1=k*d by unfold r; omega)
    rw [Nat.cast_sub le]
    unfold scale
    linear_combination (j*k*Q:ℤ)*h1 - (j*Q:ℤ)*h2
  rw [eq,q0,zero_add] at b
  unfold cost
  rw [Nat.cast_add,Nat.cast_mul]
  exact b
end Kit
end EVC.Charge

/-
6. Two parallel wires

Use periods 5H and 7H and a common frame of length 35H. Pilot pulses can be
recognized after each merge. Force common phase by rotations and tuning, then
delay one data stream to prohibit a particular pair of letters at a given separation.
-/

namespace EVC.Charge
variable {m n : ℕ} {a b t : ℤ}

theorem On.cancel (h : On n (a+t) (b+t)) : On n a b := by
  simpa only [add_neg_cancel_right] using h.move (-t)

theorem On.reduce (h : On n a b) (k : ℤ) (e : On n 0 k) : On n a (b+k) := by
  exact h.trans (by simpa only [zero_add,add_comm k] using e.move b)

theorem divide_pilot (w i : ℕ) (wp : 0 < w) (l : 0 < i) (r : i ≤ 3) :
    ¬ On (700*w) 0 ((i:ℤ)*(500*w)) ∧ ¬ On (500*w) 0 ((i:ℤ)*(700*w)) := by
  have inv (m n : ℕ) (h : On (n*w) 0 ((i:ℤ)*(m*w))) : ∃ j : ℤ, (i:ℤ)*m = j*n := by
    obtain ⟨j,e⟩ := h.index
    push_cast at e
    exact ⟨j,mul_right_cancel₀ (by omega : (w:ℤ) ≠ 0)
      (by rw [mul_assoc, mul_assoc j]; simpa using e)⟩
  constructor
  · intro h; obtain ⟨j,e⟩ := inv 500 700 h; omega
  · intro h; obtain ⟨j,e⟩ := inv 700 500 h; omega

theorem common_phase {w : ℕ} (a b : ℤ) (x : On (500*w) a b) (y : On (700*w) a b)
    (p : 0 < w) : On (3500*w) a b := by
  obtain ⟨i,e⟩ := x.index
  obtain ⟨j,f⟩ := y.index
  have g : i*500=j*700 := mul_right_cancel₀ (by omega : (w:ℤ) ≠ 0)
    (by rw [mul_assoc,mul_assoc j]; push_cast at e f; omega)
  obtain ⟨k,h⟩ : ∃ k : ℤ, i=k*7 := ⟨i/7,by omega⟩
  rw [e,h]
  rw [show k*7*(↑(500*w:ℕ):ℤ)=k*(↑(3500*w:ℕ):ℤ) by push_cast; ring]
  exact On.mark _ _ _

theorem shifted_mod {H : ℕ} (i : ℕ) (_hp : 0 < H) (s : On H a b) :
    ∃ j : ℤ, 0 ≤ j ∧ j < (i:ℤ)+1 ∧ On ((i+1)*H) a (b+j*H) := by
  obtain ⟨k,e⟩ := s.symm.index
  obtain ⟨d,l,r⟩ := divide_line (i+1) (by omega) 0 k
  push_cast at l r
  refine ⟨k-d*(i+1),by omega,by omega,?_⟩
  rw [e,show b+(k-d*(i+1))*H=b+k*H + -d*(↑((i+1)*H:ℕ):ℤ) by push_cast; ring]
  exact On.mark _ _ _

theorem On.center {w : ℕ} (h : On (100*w) a b) :
    On (100*w) (a+t) (b+t) := h.move _

end EVC.Charge

namespace EVC.Charge
variable {T w g h Q : ℕ} {a b i j t z : ℤ} {u v r : Wire}

def Window (T : ℕ) (t : ℤ) := 0 ≤ t ∧ t < T

def CoveredBy (Q w : ℕ) (z : ℤ) (u : Wire) :=
  ∀ t, 0 < u t → ∃ i : ℤ, 0 ≤ i ∧ i ≤ w ∧ On Q (z+i) t

theorem CoveredBy.sparse (c : CoveredBy Q w z u) (p : 0 < u i) (q : 0 < u j)
    (l : i+w < j) (e : j+w < i+Q) : False := by
  obtain ⟨a,la,ha,k⟩ := c i p
  obtain ⟨b,lb,hb,h⟩ := c j q
  have t : On Q (i-a) (j-b) := by
    have c1 := k.move (-a)
    have c2 := h.move (-b)
    rw [add_neg_cancel_right] at c1 c2
    simpa only [sub_eq_add_neg] using c1.symm.trans c2
  have := t.step (by omega); omega

theorem four_distinct {A B C : ℕ → Prop} (p : ∀ i < 4, A i ∨ B i ∨ C i)
    (a : ∀ i j, i < j → j < 4 → A i → A j → False)
    (b : ∀ i j, i < j → j < 4 → B i → B j → False)
    (c : ∀ i j, i < j → j < 4 → C i → C j → False) : False := by
  have h0 := p 0 (by decide)
  have h1 := p 1 (by decide)
  have h2 := p 2 (by decide)
  have h3 := p 3 (by decide)
  grind

theorem identify (hg : w < g) (len : 3*g+w < Q) (lt : 4*g ≤ T)
    (sep : ∀ i : ℕ, 0 < i → i ≤ 3 → ¬ On h 0 ((i:ℤ)*g))
    (du : CoveredBy Q w i u) (dv : CoveredBy Q w j v)
    (cap : ∀ t, Window T t → On g a t →
      0 < beacon g b t + beacon h z t + u t + v t) :
    On g a b := by
  by_contra no
  obtain ⟨c,ac,lb,ub⟩ := On.recent g (by omega) a 0
  let t (k : ℕ) := c+(k:ℤ)*g
  have vis (k : ℕ) (l : k<4) : On h z (t k) ∨ 0 < u (t k) ∨ 0 < v (t k) := by
    have m := ac.trans (On.mark g c k)
    have hw : Window T (t k) := by
      have s := mul_le_mul_of_nonneg_right (show (k:ℤ) ≤ 3 by omega) (Int.natCast_nonneg g)
      have d := mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg g)
      unfold Window t; omega
    have w := cap _ hw m
    have nn : ¬On g b (t k) := fun e => no (m.trans e.symm)
    unfold On at nn
    rw [beacon,if_neg nn] at w
    by_cases f : On h z (t k)
    · exact .inl f
    unfold On at f
    rw [beacon,if_neg f] at w
    exact .inr (by omega)
  have d (k l : ℕ) (s : k<l) (x : l<4) :
      t k+w < t l ∧ t l+w < t k+Q := by
    have p := mul_le_mul_of_nonneg_right (show (k:ℤ)+1 ≤ l by omega) (Int.natCast_nonneg g)
    have q := mul_le_mul_of_nonneg_right (show (l:ℤ) ≤ 3 by omega) (Int.natCast_nonneg g)
    have nn := mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg g)
    rw [add_mul,one_mul] at p
    unfold t; omega
  refine four_distinct (A:=fun k => On h z (t k)) (B:=fun k => 0 < u (t k))
    (C:=fun k => 0 < v (t k)) vis ?_ (fun k l s x f e => du.sparse f e (d k l s x).1 (d k l s x).2)
    (fun k l s x f e => dv.sparse f e (d k l s x).1 (d k l s x).2)
  intro k l s x f e
  apply sep (l-k) (by omega) (by omega)
  have m := f.symm.trans e
  rw [On,sub_zero,Nat.cast_sub s.le]
  unfold On t at m
  convert m using 1
  ring

end EVC.Charge

namespace EVC.Duo
open EVC.Charge
variable {X : Type} {T n w : ℕ} {t z i : ℤ} {u v d : Wire}

abbrev G (w : ℕ) := 500*w
abbrev J (w : ℕ) := 700*w
abbrev H (w : ℕ) := 100*w
abbrev F (w : ℕ) := 3500*w
abbrev baseA (w : ℕ) := 10*(w:ℤ)
abbrev baseB (w : ℕ) := 30*(w:ℤ)

structure Book (X : Type) (w : ℕ) where
  hi : 2 ≤ w
  even : Even w
  a : X → ℤ
  b : X → ℤ
  left : ∀ x, 0 ≤ a x ∧ a x ≤ w
  right : ∀ x, 0 ≤ b x ∧ b x ≤ w
  ea : ∀ x, Even (a x)
  eb : ∀ x, Even (b x)
  pairs : ∀ ⦃x y s t⦄, b y - a x = b t - a s → x=s ∧ y=t

variable (B : Book X w)
theorem Book.A : Bands (G w) (F w) w B.a := by
  have := B.hi
  exact ⟨by unfold G; omega,by unfold F G; omega,⟨7,by unfold F G; ring⟩,B.left⟩

theorem Book.bandB : Bands (J w) (F w) w B.b := by
  have := B.hi
  exact ⟨by unfold J; omega,by unfold F J; omega,⟨5,by unfold F J; ring⟩,B.right⟩

theorem ga (w : ℕ) : H w ∣ G w := ⟨5,by unfold H G; ring⟩
theorem gb (w : ℕ) : H w ∣ J w := ⟨7,by unfold H J; ring⟩
theorem ha (w : ℕ) : G w ∣ F w := ⟨7,by unfold F G; ring⟩
theorem hb (w : ℕ) : J w ∣ F w := ⟨5,by unfold F J; ring⟩
theorem hh (w : ℕ) : H w ∣ F w := dvd_trans (ga _) (ha _)

structure Picture (B : Book X w) where
  l : ℤ
  r : ℤ
  x : Wire
  y : Wire
  left : UniqueAt x (F w) (l+baseA w) B.a
  right : UniqueAt y (F w) (r+baseB w) B.b

structure Dial where
  l : ℤ
  r : ℤ
  d : ℤ

def home : Dial := ⟨0,2,0⟩

variable {B} (P : Picture B) (m : Dial)
noncomputable def beamL := beacon (G w) (P.l+m.l) + shift P.x m.d
noncomputable def beamR := beacon (J w) (P.r+m.r) + P.y
noncomputable def showAt := beamL P m + beamR P m

theorem Picture.bits (t : ℤ) : 0 ≤ P.x t ∧ P.x t ≤ 1 ∧ 0 ≤ P.y t ∧ P.y t ≤ 1 :=
  ⟨(B.A.valid P.left t).1,(B.A.valid P.left t).2,B.bandB.valid P.right t⟩

theorem Picture.covers : CoveredBy (F w) w (P.l+baseA w+m.d) (shift P.x m.d) ∧
    CoveredBy (F w) w (P.r+baseB w) P.y := by
  constructor
  · intro t ht
    obtain ⟨x,k⟩ := B.A.read (P.left.move m.d) t ht
    exact ⟨_,(B.left x).1,(B.left x).2,k⟩
  intro t ht
  obtain ⟨x,k⟩ := B.bandB.read P.right t ht
  exact ⟨_,(B.right x).1,(B.right x).2,k⟩

def Same (T : ℕ) (u v : Wire) := ∀ t, Window T t → u t = v t

variable {P m} {R S : Picture B}
theorem Same.symm (h : Same T u v) : Same T v u := fun _ w => (h _ w).symm
theorem Same.trans (h : Same T u v) (g : Same T v d) : Same T u d :=
  fun _ w => (h _ w).trans (g _ w)

def Clock (P R : Picture B) := On (G w) P.l R.l ∧ On (J w) P.r R.r

theorem Clock.symm (h : Clock P R) : Clock R P := ⟨h.1.symm,h.2.symm⟩
theorem Clock.trans (h : Clock P R) (k : Clock R S) : Clock P S :=
  ⟨h.1.trans k.1,h.2.trans k.2⟩

theorem read_clock (len : F w ≤ T) (eq : Same T (showAt P m) (showAt R m)) :
    Clock P R ∧ Same T (shift P.x m.d + P.y) (shift R.x m.d + R.y) := by
  have g := B.hi
  have x := R.covers m
  have eq0 (t : ℤ) (ht : Window T t) :
      beacon (G w) (P.l+m.l) t + shift P.x m.d t + (beacon (J w) (P.r+m.r) t + P.y t) =
      beacon (G w) (R.l+m.l) t + shift R.x m.d t + (beacon (J w) (R.r+m.r) t + R.y t) :=
    eq t ht
  have l : On (G w) (P.l+m.l) (R.l+m.l) := by
    apply identify (T:=T) (z:=R.r+m.r) (g:=G w) (h:=J w) (by unfold G; omega) (by unfold G F; omega)
      (by unfold G; unfold F at len; omega) (fun i a b => (divide_pilot w i (by omega) a b).1) x.1 x.2
    intro t ht h
    have a := eq0 t ht
    rw [(beacon_eq _ _ _).mpr h] at a
    have b := (beacon_bit (J w) (P.r+m.r)).nn t
    have c := ((B.A.valid P.left).move m.d).nn t
    have d := (P.bits t).2.2.1
    omega
  have r : On (J w) (P.r+m.r) (R.r+m.r) := by
    apply identify (T:=T) (z:=R.l+m.l) (g:=J w) (h:=G w) (by unfold J; omega) (by unfold J F; omega)
      (by unfold J; unfold F at len; omega) (fun i a b => (divide_pilot w i (by omega) a b).2) x.1 x.2
    intro t ht h
    have a := eq0 t ht
    rw [(beacon_eq _ _ _).mpr h] at a
    have b := (beacon_bit (G w) (P.l+m.l)).nn t
    have c := ((B.A.valid P.left).move m.d).nn t
    have d := (P.bits t).2.2.1
    omega
  refine ⟨⟨l.cancel,r.cancel⟩,?_⟩
  intro t ht
  have e := eq0 t ht
  rw [beacon_same l,beacon_same r] at e
  rw [Pi.add_apply,Pi.add_apply]
  omega

end EVC.Duo

namespace EVC.Duo
open EVC.Charge
variable {X : Type} {T w : ℕ} {t z i : ℤ} {u v d : Wire}
  {B : Book X w} {P R S : Picture B} {m : Dial}

def Coarse (P : Picture B) := On (H w) P.l P.r
def Synced (P : Picture B) := On (F w) P.l P.r

def Phase (P R : Picture B) := On (F w) P.l R.l ∧ On (F w) P.r R.r
def DataEq (T : ℕ) (P R : Picture B) :=
  Same T P.x R.x ∧ Same T P.y R.y

theorem Synced.weak (h : Synced P) : Coarse P := On.weak h (hh w)

theorem Coarse.move (p : Coarse P) (h : Clock P R) : Coarse R :=
  ((h.1.weak (ga w)).symm.trans p).trans (h.2.weak (gb w))

theorem Synced.move (p : Synced P) (h : Phase P R) : Synced R :=
  (h.1.symm.trans p).trans h.2

theorem Phase.trans (h : Phase P R) (k : Phase R S) : Phase P S :=
  ⟨h.1.trans k.1,h.2.trans k.2⟩
theorem Phase.symm (h : Phase P R) : Phase R P := ⟨h.1.symm,h.2.symm⟩

theorem DataEq.trans (h : DataEq T P R) (k : DataEq T R S) : DataEq T P S :=
  ⟨h.1.trans k.1,h.2.trans k.2⟩

theorem phases {g : ℕ} {α : X → ℤ} {a b t : ℤ} (cfg : Bands g (F w) w α)
    (l : UniqueAt u (F w) a α) (r : UniqueAt v (F w) b α) (s : On g a b)
    (p : 0 < u t) (q : 0 < v t) : On (F w) a b := by
  obtain ⟨i,pi⟩ := cfg.read l t p
  obtain ⟨j,qj⟩ := cfg.read r t q
  have k := pi.trans qj.symm
  have o := (s.move (α i)).symm.trans (k.weak cfg.many)
  have h := cfg.width i; have := cfg.width j; have := cfg.short
  have x := o.close (by omega) (by omega)
  rw [show α i=α j by omega] at k
  exact k.cancel

theorem Picture.apart (a : On (H w) P.l R.r) {t} (p : 0 < P.x t) (q : 0 < R.y t) :
    False := by
  obtain ⟨x,k⟩ := B.A.read P.left t p
  obtain ⟨y,h⟩ := B.bandB.read R.right t q
  have d := (k.trans h.symm).weak (hh w)
  have e := (a.move (baseA w+B.a x)).symm
  rw [← add_assoc,← add_assoc] at e
  have o := e.trans d
  have l := B.left x; have r := B.right y; have := B.hi
  have := o.close (by unfold baseA baseB H; omega) (by unfold baseA baseB H; omega)
  unfold baseA baseB at this; omega

theorem frame_hit {g : ℕ} {α : X → ℤ} {a : ℤ} (cfg : Bands g (F w) w α)
    (d : UniqueAt u (F w) a α) (len : 2*F w ≤ T) :
    ∃ t, Window T t ∧ 0 < u t := by
  obtain ⟨l,k,x,y⟩ := On.recent (F w) cfg.qpos a 0
  obtain ⟨i,f,_⟩ := cfg.spot d k
  have := cfg.width i
  have := cfg.len; have := cfg.short
  exact ⟨l+α i,⟨by omega,by omega⟩,by rw [f]; decide⟩

theorem clear_read (len : 2*F w ≤ T) (h : Coarse P) (a : m.d=0)
    (eq : Same T (showAt P m) (showAt R m)) : Phase P R ∧ DataEq T P R := by
  obtain ⟨c,s⟩ := read_clock (by omega) eq
  rw [a,shift_zero,shift_zero] at s
  have both (t : ℤ) (k : Window T t) : P.x t = R.x t ∧ P.y t = R.y t := by
    have l := P.bits t; have r := R.bits t
    have u := s t k
    rw [Pi.add_apply,Pi.add_apply] at u
    have f := Picture.apart (On.trans h (c.2.weak (gb _))) (t:=t)
    have g := Picture.apart (((c.1.weak (ga _)).symm).trans h) (t:=t)
    by_cases y : 0 < P.x t
    · have : ¬0 < R.y t := f y; omega
    by_cases z : 0 < R.x t
    · have : ¬0 < P.y t := g z; omega
    omega
  obtain ⟨i,l,x⟩ := frame_hit B.A P.left len
  obtain ⟨j,r,y⟩ := frame_hit B.bandB P.right len
  exact ⟨⟨(phases B.A P.left R.left (c.1.move _) x ((both _ l).1 ▸ x)).cancel,
    (phases B.bandB P.right R.right (c.2.move _) y ((both _ r).2 ▸ y)).cancel⟩,
    fun t w => (both t w).1,fun t w => (both t w).2⟩

end EVC.Duo

namespace EVC.Charge
variable {X : Type} {w g Q : ℕ} {x y z a : ℤ} {d : Wire} {α : X → ℤ}

theorem Bands.rare (cfg : Bands g Q w α) (f : UniqueAt d Q z α) (p : 0 < d x)
    (q : 0 < d y) (s : x+w < y+Q) (r : y+w < x+Q) : x=y := by
  obtain ⟨i,e⟩ := cfg.read f x p
  obtain ⟨j,k⟩ := cfg.read f y q
  have a : On Q z (x-α i) := by simpa [sub_eq_add_neg] using e.move (-α i)
  have b : On Q z (y-α j) := by simpa [sub_eq_add_neg] using k.move (-α j)
  have h := cfg.width i
  have l := cfg.width j
  have eq := (a.symm.trans b).close (by omega) (by omega)
  have := cfg.short; have := cfg.len
  obtain ⟨_,w⟩ := f _ a
  rw [w x (by omega) (by omega)] at p
  rw [w y (by omega) (by omega)] at q
  split_ifs at p q <;> omega

theorem Bands.location (cfg : Bands g Q w α) (f : UniqueAt d Q z α) (p : 0 < d x)
    (k : On g z a) (s : x+2*w < a+g) (r : a+2*w < x+g) : ∃ i, x=a+α i := by
  obtain ⟨i,e⟩ := cfg.read f x p
  have v := cfg.width i
  exact ⟨i,((e.weak cfg.many).symm.trans (k.move _)).close (by omega) (by omega)⟩

end EVC.Charge

namespace EVC.Duo
open EVC.Charge
variable {X : Type} {T w : ℕ} {t z i : ℤ} {u v d : Wire}
  {B : Book X w} {P R S : Picture B} {m : Dial}

def xa (B : Book X w) (z : ℤ) (i : X) := z+baseA w+B.a i
def yb (B : Book X w) (z : ℤ) (i : X) := z+baseB w+B.b i
def cmp (B : Book X w) (k : ℕ) (i j : X) : Dial :=
  ⟨0,2,k*(F w:ℤ) + baseB w - baseA w + B.b j - B.a i⟩

def Capacity (T : ℕ) (P : Picture B) (m : Dial) :=
  ∀ t, Window T t → showAt P m t ≤ 1

theorem Picture.collision (a : Capacity T P m) (h : Window T t) :
    shift P.x m.d t + P.y t ≤ 1 := by
  have r := a t h
  unfold showAt beamL beamR at r
  simp only [Pi.add_apply] at r
  have := (beacon_bit (G w) (P.l+m.l)).nn t
  have := (beacon_bit (J w) (P.r+m.r)).nn t
  omega

theorem Picture.pickL (P : Picture B) (a : On (F w) P.l z) : ∃ i, P.x (xa B z i) = 1 := by
  obtain ⟨x,h,_⟩ := B.A.spot P.left (a.move _)
  exact ⟨x,h⟩

theorem Picture.pickR (P : Picture B) (a : On (F w) P.r z) : ∃ i, P.y (yb B z i) = 1 := by
  obtain ⟨x,h,_⟩ := B.bandB.spot P.right (a.move _)
  exact ⟨x,h⟩

theorem compare_once {s : ℤ} {k : ℕ} {i j x y : X} (c : Clock P R)
    (ha : On (F w) P.l z) (hb : On (F w) P.r s) (es : s=z+k*(F w:ℤ))
    (lo : 0 ≤ s) (hi : s+F w ≤ T)
    (p : P.x (xa B z i)=1) (q : P.y (yb B s j)=1)
    (cap : Capacity T P (cmp B k x y))
    (eq : Same T (shift P.x (cmp B k x y).d + P.y) (shift R.x (cmp B k x y).d + R.y)) :
    R.x (xa B z i)=1 ∧ R.y (yb B s j)=1 ∧ ¬(i=x ∧ j=y) := by
  let Δ := (cmp B k x y).d
  let u := xa B z i + Δ
  let v := yb B s j
  have ip := B.left i; have jp := B.right j
  have xp := B.left x; have yp := B.right y
  have w0 := B.hi
  have ee : u=s+30*w+B.a i+B.b y-B.a x := by
    simp only [u,xa,Δ,cmp,baseB,baseA]; omega
  have ev : v=s+30*w+B.b j := rfl
  have hu : Window T u := by unfold Window; unfold F at hi; omega
  have hv : Window T v := by unfold Window; unfold F at hi; omega
  have eu : u-Δ=xa B z i := add_sub_cancel_right _ _
  have pu : shift P.x Δ u=1 := by rw [shift,eu,p]
  have pv : P.y v=1 := q
  have ne : u ≠ v := by
    intro w
    have g := Picture.collision cap hv
    rw [w] at pu
    change shift P.x Δ v + P.y v ≤ 1 at g
    omega
  have r : 0 < R.x (u-Δ) ∨ 0 < R.y u := by
    have e := eq _ hu
    change shift P.x Δ u+P.y u=R.x (u-Δ)+R.y u at e
    have := (P.bits u).2.2.1
    omega
  have t : 0 < R.x (v-Δ) ∨ 0 < R.y v := by
    have e := eq _ hv
    change P.x (v-Δ)+P.y v=R.x (v-Δ)+R.y v at e
    have := (P.bits (v-Δ)).1
    omega
  have distx : 0 < R.x (u-Δ) → 0 < R.x (v-Δ) → False := by
    intro a b
    have := B.A.rare R.left a b (by unfold F; omega) (by unfold F; omega); omega
  have disty : 0 < R.y u → 0 < R.y v → False := by
    intro a b
    exact ne (B.bandB.rare R.right a b (by unfold F; omega) (by unfold F; omega))
  have x0 : 0 < R.x (u-Δ) := by
    rcases r with r|r
    · exact r
    obtain ⟨b,f⟩ := B.bandB.location R.right r
      ((c.2.symm.trans (hb.weak (Duo.hb w))).move (baseB w))
      (by unfold baseB J; omega) (by unfold baseB J; omega)
    have t1 := t.resolve_right (disty r)
    obtain ⟨a,g⟩ := B.A.location R.left t1
      ((c.1.symm.trans (ha.weak (Duo.ha w))).move (baseA w))
      (by unfold baseA G; dsimp only [xa,baseA] at eu; omega)
      (by unfold baseA G; dsimp only [xa,baseA] at eu; omega)
    have l := B.pairs (x:=i) (y:=b) (s:=x) (t:=y) (by unfold baseB at f; omega)
    have h := B.pairs (x:=a) (y:=j) (s:=x) (t:=y) (by
      dsimp only [xa,baseA] at eu; unfold baseA at g; omega)
    rw [l.1] at ee
    rw [h.2] at ev
    exact (ne (by omega)).elim
  have y0 := t.resolve_left (distx x0)
  have b1 := R.bits (u-Δ)
  have b2 := R.bits v
  refine ⟨by rw [← eu]; omega,by change R.y v=1; omega,?_⟩
  rintro ⟨rfl,rfl⟩
  exact ne (by omega)

end EVC.Duo

namespace EVC.Duo
open EVC.Charge
variable {X : Type} {T w n i k : ℕ} {t z s : ℤ} {f g : ℕ → X}
  {B : Book X w} {P R S : Picture B} {m : Dial} {x y : X}

def frame (w : ℕ) (z : ℤ) (i : ℕ) := z+i*(F w:ℤ)

def span (w n : ℕ) := (5*n+4)*F w

theorem spanlen (w n : ℕ) : (span w n:ℤ) = 5*(n*(F w:ℤ)) + 4*(F w:ℤ) := by
  unfold span; push_cast; ring

def Reads (P : Picture B) (z : ℤ) (n : ℕ) (f g : ℕ → X) :=
  ∀ i < 3*n, P.x (xa B (frame w z i) (f i))=1 ∧ P.y (yb B (frame w z i) (g i))=1

structure Transcript (P : Picture B) (z : ℤ) (n : ℕ) (f g : ℕ → X) : Prop where
  a : On (F w) P.l z
  b : On (F w) P.r z
  start : n*(F w:ℤ) ≤ z
  stop : z < n*(F w:ℤ)+F w
  read : Reads P z n f g

theorem frame_add (w : ℕ) (z : ℤ) (i k : ℕ) :
    frame w z (i+k) = frame w z i + k*(F w:ℤ) := by unfold frame; push_cast; ring

theorem frame_pos (w : ℕ) (z : ℤ) (i : ℕ) : On (F w) z (frame w z i) := On.mark _ _ _

theorem frame_bound (b : Transcript P z n f g) (u : i < 3*n) (c : k ≤ n) :
    0 ≤ frame w z i ∧ frame w z i + k*(F w:ℤ) + F w ≤ span w n := by
  have h := b.start
  have l := b.stop
  have p := Int.natCast_nonneg (F w)
  have s := mul_le_mul_of_nonneg_right (show (i:ℤ) ≤ 3*n by omega) p
  rw [mul_assoc] at s
  have t := mul_le_mul_of_nonneg_right (show (k:ℤ) ≤ n by omega) p
  have e := mul_nonneg (Int.natCast_nonneg i) p
  have d := mul_nonneg (Int.natCast_nonneg n) p
  unfold frame; rw [spanlen]; omega

theorem Synced.transcript (s : Synced P) (n : ℕ) :
    ∃ z f g, Transcript P z n f g := by
  obtain ⟨z,a,l,r⟩ := On.recent _ B.A.qpos P.l (n*(F w:ℤ))
  have b := (On.symm s).trans a
  choose f hf using fun i => P.pickL (a.trans (frame_pos w z i))
  choose g hg using fun i => P.pickR (b.trans (frame_pos w z i))
  exact ⟨z,f,g,a,b,l,r,fun i _ => ⟨hf i,hg i⟩⟩

theorem Transcript.data (b : Transcript P z n f g) (s : Phase P R)
    (e : DataEq (span w n) P R) : Transcript R z n f g := by
  refine ⟨s.1.symm.trans b.a,s.2.symm.trans b.b,b.start,b.stop,?_⟩
  intro i l
  obtain ⟨p,q⟩ := frame_bound b l (Nat.zero_le _)
  rw [Nat.cast_zero,zero_mul,add_zero] at q
  have h := B.hi; have x := B.left (f i); have y := B.right (g i)
  unfold F at q
  rw [← e.1 _ (by unfold Window xa baseA; omega),
      ← e.2 _ (by unfold Window yb baseB; omega)]
  exact b.read i l

theorem Transcript.synced (b : Transcript P z n f g) : Synced P :=
  b.a.trans b.b.symm

def Avoid (f g : ℕ → X) (n k : ℕ) (x y : X) :=
  ∀ i < 2*n, ¬ (f i = x ∧ g (i+k) = y)

theorem Transcript.compare (b : Transcript P z n f g) (kn : k ≤ n)
    (cap : Capacity (span w n) P (cmp B k x y))
    (eq : Same (span w n) (showAt P (cmp B k x y)) (showAt R (cmp B k x y))) :
    Transcript R z n f g ∧ Avoid f g n k x y := by
  have smooth : F w ≤ span w n := by
    unfold span
    exact Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨clk,ds⟩ := read_clock smooth eq
  have ok {s t : ℤ} (ha : On (F w) z s) (hb : On (F w) z t)
      (et : t=s+k*(F w:ℤ)) (l : 0 ≤ t) (r : t+F w ≤ span w n)
      {a c : X} (u : P.x (xa B s a)=1) (v : P.y (yb B t c)=1) :=
    compare_once clk (b.a.trans ha) (b.b.trans hb) et l r u v cap ds
  have start := b.start
  have stop := b.stop
  have wk := mul_le_mul_of_nonneg_right (show (k:ℤ) ≤ n by omega) (Int.natCast_nonneg (F w))
  have kd := mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg (F w))
  have nf := mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg (F w))
  have west (t : ℤ) (e : On (F w) z t) : On (F w) z (t-k*(F w:ℤ)) := by
    have g := On.mark (F w) t (-(k:ℤ))
    rw [neg_mul,← sub_eq_add_neg] at g
    exact e.trans g
  have e0 : z+F w ≤ span w n := by
    rw [spanlen]; omega
  obtain ⟨u,hu⟩ := P.pickL b.a
  obtain ⟨v,hv⟩ := P.pickR b.b
  obtain ⟨u0,hu0⟩ := P.pickL (b.a.trans (west z (On.self _ _)))
  have e1 : z+k*(F w:ℤ)+F w ≤ span w n := by
    rw [spanlen]; omega
  obtain ⟨v0,hv0⟩ := P.pickR (b.b.trans (On.mark _ z k))
  have pu := (ok (On.self _ _) (On.mark _ z k) rfl (by omega) e1 hu hv0).1
  have pv := (ok (west z (On.self _ _)) (On.self _ _) (by omega) (by omega) e0 hu0 hv).2.1
  have hl := (phases B.A P.left R.left (clk.1.move _) (by rw [hu]; decide : 0 < P.x (xa B z u))
    (by rw [pu]; decide)).cancel
  have hr := (phases B.bandB P.right R.right (clk.2.move _) (by rw [hv]; decide : 0 < P.y (yb B z v))
    (by rw [pv]; decide)).cancel
  refine ⟨⟨hl.symm.trans b.a,hr.symm.trans b.b,start,stop,?_⟩,?_⟩
  · intro i h
    obtain ⟨l,r⟩ := frame_bound b h kn
    have e := frame_pos w z i
    obtain ⟨p,q⟩ := b.read i h
    obtain ⟨c0,y⟩ := P.pickR (b.b.trans (e.trans (On.mark _ _ k)))
    obtain ⟨a0,x⟩ := P.pickL (b.a.trans (west _ e))
    exact ⟨(ok e (e.trans (On.mark _ _ k)) rfl (by omega) r p y).1,
      (ok (west _ e) e (by omega) l (by omega) x q).2.1⟩
  · intro i h
    obtain ⟨l,r⟩ := frame_bound b (by omega : i < 3*n) kn
    have eq := frame_add w z i k
    exact (ok (frame_pos w z i) (frame_pos w z (i+k)) eq (by omega) (by omega)
      (b.read i (by omega)).1 (b.read (i+k) (by omega)).2).2.2

end EVC.Duo

namespace EVC.Duo
open EVC.Charge
variable {X : Type} {T w : ℕ} {z a b t : ℤ} {B : Book X w} {P R S : Picture B} {m : Dial}

abbrev Lock (w : ℕ) := Bool × Fin (50*w)
abbrev Tune (X : Type) := (X × Fin 6) ⊕ (X × Fin 4)

def rotate (w : ℕ) (i : Lock w) : Dial :=
  if i.1 then ⟨40*w+i.2.val+1,40*w,0⟩ else ⟨40*w,40*w+i.2.val+1,0⟩

def tune (B : Book X w) : Tune X → Dial
  | .inl (x,i) => ⟨0,baseA w+B.a x+((i.val:ℤ)+1)*H w,0⟩
  | .inr (x,i) => ⟨baseB w+B.b x+((i.val:ℤ)+1)*H w,2,0⟩

def noMeet (P : Picture B) (m : Dial) := ¬On (H w) (P.l+m.l) (P.r+m.r)

theorem noMeet.move (v : noMeet P m) (q : Clock P R) : noMeet R m := by
  intro s
  exact v (((q.1.weak (ga w)).move m.l).trans (On.trans s ((q.2.weak (gb w)).symm.move m.r)))

theorem overlap (p : 0 < w) (h : On (H w) a b) :
    ∃ t, Window (F w) t ∧ On (G w) a t ∧ On (J w) b t := by
  obtain ⟨k,rfl⟩ := h.index
  let x := a+(3*k)*G w
  have g : On (G w) a x := On.mark _ _ _
  have j : On (J w) (a+k*H w) x := by
    have e : x=a+k*H w + (2*k)*J w := by unfold x H G J; push_cast; ring
    rw [e]
    exact On.mark _ _ _
  obtain ⟨t,k,l,r⟩ := On.recent (F w) (by unfold F; omega) x 0
  rw [zero_add] at r
  exact ⟨_,⟨l,r⟩,g.trans (k.weak (ha _)),j.trans (k.weak (hb _))⟩

theorem Capacity.noMeet (a : Capacity T P m) (h : F w ≤ T) : noMeet P m := by
  intro p
  obtain ⟨t,⟨l,r⟩,s,u⟩ := overlap (by have := B.hi; omega : 0 < w) p
  have f := a t ⟨l,by omega⟩
  simp only [showAt,beamL,beamR,Pi.add_apply,(beacon_eq _ _ _).mpr s,(beacon_eq _ _ _).mpr u] at f
  have := ((B.A.valid P.left).move m.d).nn t
  have := (P.bits t).2.2.1
  omega

theorem coarse_lock (h : ∀ i : Lock w, noMeet P (rotate w i)) : Coarse P := by
  have p := B.hi
  obtain ⟨d,e,l,r⟩ := On.recent (H w) (by unfold H; omega) (P.r-P.l) (-(50*(w:ℤ)))
  have f : On (H w) P.r (P.l+d) := by
    have := e.move P.l
    rwa [sub_add_cancel,add_comm d] at this
  have u : d < 50*(w:ℤ) := by unfold H at r; omega
  rcases lt_trichotomy 0 d with pos|zero|neg
  · let i : Fin (50*w) := ⟨(d-1).toNat,by omega⟩
    apply False.elim
    apply h (true,i)
    simp only [rotate,if_true,i]
    rw [show P.l+(40*w+((d-1).toNat:ℤ)+1)=P.l+d+40*w by omega]
    exact f.symm.move _
  · rw [← zero,add_zero] at f
    exact f.symm
  · let i : Fin (50*w) := ⟨(-d-1).toNat,by omega⟩
    apply False.elim
    apply h (false,i)
    simp only [rotate,Bool.false_eq_true,if_false,i]
    have q := f.symm.move (40*w+((-d-1).toNat:ℤ)+1)
    rwa [show P.l+d+(40*w+((-d-1).toNat:ℤ)+1)=P.l+40*w by omega] at q

def Respect (T : ℕ) (P : Picture B) (m : Dial) :=
  ∀ t, Window T t → (On (G w) (P.l+m.l) t → P.y t = 0) ∧
    (On (J w) (P.r+m.r) t → P.x t = 0)

theorem Capacity.respect (h : Capacity T P m) (d : m.d=0) : Respect T P m := by
  intro t k
  have e := h _ k
  simp only [showAt,beamL,beamR,Pi.add_apply,d,shift_zero] at e
  have := P.bits t
  have := (beacon_bit (G w) (P.l+m.l)).nn t
  have := (beacon_bit (J w) (P.r+m.r)).nn t
  constructor
  · intro w; rw [(beacon_eq _ _ _).mpr w] at e; omega
  · intro w; rw [(beacon_eq _ _ _).mpr w] at e; omega

theorem Respect.move (h : Respect T P m) (q : Clock P R) (d : DataEq T P R) :
    Respect T R m := by
  intro t k
  rw [← d.1 t k,← d.2 t k]
  exact ⟨fun u => (h _ k).1 ((q.1.move _).trans u),fun u => (h _ k).2 ((q.2.move _).trans u)⟩

theorem tuned (p : Coarse P) (len : 2*F w ≤ T) (h : ∀ i, Respect T P (tune B i)) :
    Synced P := by
  have w0 := B.hi
  have h0 : 0 < H w := by unfold H; omega
  have g : On (J w) P.l P.r := by
    obtain ⟨s,lo,hi,k⟩ := shifted_mod 6 h0 p
    rw [show (6+1)*H w=J w by unfold H J; ring] at k
    by_cases e : s = 0
    · simpa [e] using k
    let i : Fin 6 := ⟨(s-1).toNat,by omega⟩
    obtain ⟨t,b,v⟩ := frame_hit B.A P.left len
    obtain ⟨x,f⟩ := B.A.read P.left t v
    have c := (h (.inl (x,i)) t b).2
    simp only [tune,show (i.val:ℤ)+1=s by dsimp only [i]; omega] at c
    apply False.elim
    apply (ne_of_gt v)
    apply c
    rw [show P.r+(baseA w+B.a x+s*H w)=P.r+s*H w+baseA w+B.a x by omega]
    exact ((k.symm.move _).move _).trans (f.weak (hb _))
  have j : On (G w) P.r P.l := by
    obtain ⟨s,lo,hi,k⟩ := shifted_mod 4 h0 (On.symm p)
    rw [show (4+1)*H w=G w by unfold H G; ring] at k
    by_cases e : s = 0
    · simpa [e] using k
    let i : Fin 4 := ⟨(s-1).toNat,by omega⟩
    obtain ⟨t,b,v⟩ := frame_hit B.bandB P.right len
    obtain ⟨x,f⟩ := B.bandB.read P.right t v
    have c := (h (.inr (x,i)) t b).1
    simp only [tune,show (i.val:ℤ)+1=s by dsimp only [i]; omega] at c
    apply False.elim
    apply (ne_of_gt v)
    apply c
    rw [show P.l+(baseB w+B.b x+s*H w)=P.l+s*H w+baseB w+B.b x by omega]
    exact ((k.symm.move _).move _).trans (f.weak (ha _))
  exact common_phase _ _ j.symm g (by omega)

end EVC.Duo

namespace EVC.Duo
open EVC.Charge
variable {X : Type} {T w n : ℕ} {f g : ℕ → X} {z : ℤ}
  {B : Book X w} {P R S : Picture B} {m : Dial} {u v r : Wire} {l a b : List Dial}

def Seen (T : ℕ) (u : Wire) (P : Picture B) := Same T u (showAt P home)
def Visit (B : Book X w) (T : ℕ) (m : Dial) (u v : Wire) :=
  ∃ P R : Picture B, Seen T u P ∧ Capacity T P m ∧
    Same T (showAt P m) (showAt R m) ∧ Seen T v R

def Tour (B : Book X w) (T : ℕ) : List Dial → Wire → Wire → Prop
  | [],u,v => u=v
  | m::l,u,v => ∃ s, Visit B T m u s ∧ Tour B T l s v

theorem Tour.splice (h : Tour B T (a++b) u v) : ∃ s, Tour B T a u s ∧ Tour B T b s v := by
  induction a generalizing u with
  | nil => exact ⟨u,rfl,h⟩
  | cons x a ih =>
    obtain ⟨y,w,k⟩ := h
    obtain ⟨z,s,r⟩ := ih k
    exact ⟨_,⟨y,w,s⟩,r⟩

theorem Tour.start (h : Tour B T l u v) (ne : l ≠ []) : ∃ P : Picture B, Seen T u P := by
  cases l with
  | nil => contradiction
  | cons m l =>
    obtain ⟨r,⟨P,R,w,_⟩,_⟩ := h
    exact ⟨P,w⟩

theorem Seen.matching (a : Seen T u P) (b : Seen T u R) :
    Same T (showAt P home) (showAt R home) := (Same.symm a).trans b

theorem Tour.clocks (h : Tour B T l u v) (len : F w ≤ T) (s : Seen T u P) :
    ∃ R : Picture B, Seen T v R ∧ Clock P R ∧ ∀ m ∈ l, noMeet R m := by
  induction l generalizing u P with
  | nil =>
    change u=v at h
    subst v
    exact ⟨P,s,⟨On.self _ _,On.self _ _⟩,by simp⟩
  | cons m l ih =>
    obtain ⟨r,⟨U,V,q,k,t,d⟩,b⟩ := h
    have i := (read_clock len (s.matching q)).1
    have j := (read_clock len t).1
    obtain ⟨R,w,f,g⟩ := ih b d
    refine ⟨R,w,i.trans (j.trans f),?_⟩
    intro m' h'
    rcases List.mem_cons.mp h' with rfl|y
    · exact (k.noMeet len).move (j.trans f)
    exact g _ y

theorem Tour.data (h : Tour B T l u v) (len : 2*F w ≤ T) (s : Seen T u P)
    (c : Coarse P) (d : ∀ m ∈ l, m.d=0) :
    ∃ R : Picture B, Seen T v R ∧ Clock P R ∧ DataEq T P R ∧ ∀ m ∈ l, Respect T R m := by
  induction l generalizing u P with
  | nil =>
    change u=v at h; subst v
    exact ⟨P,s,⟨On.self _ _,On.self _ _⟩,⟨fun _ _ => rfl,fun _ _ => rfl⟩,by simp⟩
  | cons m l ih =>
    obtain ⟨r,⟨U,V,q,k,t,d'⟩,b⟩ := h
    have i := (read_clock (by omega) (s.matching q)).1
    have j := (read_clock (by omega) t).1
    have z := d m (by simp)
    have a1 := (clear_read len c (m:=home) rfl (s.matching q)).2
    have a2 := (clear_read len (c.move i) z t).2
    obtain ⟨R,w,f,g,h0⟩ := ih b d' (c.move (i.trans j)) (fun _ p => d _ (List.mem_cons_of_mem _ p))
    refine ⟨R,w,(i.trans j).trans f,(a1.trans a2).trans g,?_⟩
    intro m' h'
    rcases List.mem_cons.mp h' with rfl|y
    · exact (k.respect z).move (j.trans f) (a2.trans g)
    exact h0 _ y

def Compare (B : Book X w) (n : ℕ) (m : Dial) :=
  m=home ∨ ∃ k x y, k ≤ n ∧ m = cmp B k x y

theorem two_le (w n : ℕ) : 2*F w ≤ span w n :=
  Nat.mul_le_mul_right _ (by omega : 2 ≤ 5*n+4)

theorem Tour.read (h : Tour B (span w n) l u v) (s : Seen (span w n) u P)
    (t : Transcript P z n f g) (valid : ∀ m ∈ l, Compare B n m) :
    ∀ k x y, k ≤ n → cmp B k x y ∈ l → Avoid f g n k x y := by
  induction l generalizing P u with
  | nil => simp
  | cons m l ih =>
    obtain ⟨r,⟨U,V,q,cap,a,d⟩,b⟩ := h
    obtain ⟨i,j⟩ := clear_read (two_le _ _) t.synced.weak (m:=home) rfl (s.matching q)
    have u1 := t.data i j
    intro k x y le mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact (u1.compare le cap a).2
    have v1 : Transcript V z n f g := by
      rcases valid m (by simp) with rfl|⟨k',x',y',l,rfl⟩
      · obtain ⟨p,q⟩ := clear_read (two_le _ _) u1.synced.weak (m:=home) rfl a
        exact u1.data p q
      exact (u1.compare l cap a).1
    exact ih b d v1 (fun _ h => valid _ (List.mem_cons_of_mem _ h)) k x y le mem

theorem readall {c : List Dial} (h : Tour B (span w n) (a++b++c) u v)
    (fa : ∀ i, rotate w i ∈ a) (fb : ∀ i, tune B i ∈ b) (db : ∀ m ∈ b, m.d=0)
    (ok : ∀ m ∈ c, Compare B n m) :
    ∃ f g, ∀ k x y, k ≤ n → cmp B k x y ∈ c → Avoid f g n k x y := by
  obtain ⟨s,k,j⟩ := h.splice
  obtain ⟨r,l,m⟩ := k.splice
  have pos := B.hi
  have z := fa (false,⟨0,by omega⟩)
  obtain ⟨P,q⟩ := l.start (by intro e; simp [e] at z)
  have len := two_le w n
  obtain ⟨R,b,_,p⟩ := l.clocks (by omega) q
  have cr := coarse_lock (fun i => p _ (fa i))
  obtain ⟨S,d,o,_,g⟩ := m.data len b cr db
  have sy := tuned (cr.move o) len (fun i => g _ (fb i))
  obtain ⟨x,f,y,a⟩ := sy.transcript n
  exact ⟨f,y,j.read d a ok⟩

end EVC.Duo

/-
Realize an experiment by two stages, the second one returning to standard timing.
The two arms have the same cost per unit current even when their delays differ.
-/

namespace EVC.Duo
open EVC.Charge
variable {X : Type} {Q g n L T K h U : ℕ} {α : X → ℤ}
  {a b c f m i j z D R C t : ℤ} {u v d : Wire} {P : Plant}

def part (u : Wire) (a : ℤ) : Wire := fun t => u (a+t)
noncomputable def emit (g : ℕ) (y p i : ℤ) (d : Wire) := beacon g (y+p) + shift d i

theorem look (g : ℕ) (a t b : ℤ) : beacon g b (a+t) = beacon g (b-a) t := by
  unfold beacon
  rw [show t-(b-a) = a+t-b by omega]

theorem unpack {l : ℕ}
    (q : Via g Q n (a+i-f) (a+i-f-(a+j-m)) α u v z l)
    (len : (n:ℤ)+i=L+j) (margin : z ≤ b ∧ z ≤ b+L-n ∧ b+n+U ≤ z+l ∧ b+L+U ≤ z+l) (pos : 0 < U) :
    ∃ y d, UniqueAt d Q (y+a) α ∧
      Same U (part u b) (emit g y f i d) ∧
      Same U (part v (b+L)) (emit g y m j d) := by
  obtain ⟨c,d,⟨s,e,r⟩,w⟩ := q (by omega)
  let y := s-b-i-a
  have k : On g (c-b) (y+f) := by
    simpa only [show c+(a+i-f)+(-b-(a+i-f)) = c-b by omega,
      show s+(-b-(a+i-f))=y+f by unfold y; omega] using e.move (-b-(a+i-f))
  have l : On g (c+(a+i-f-(a+j-m))-(b+L-n)) (y+m) := by
    simpa only [show c-b+(m-f)=c+(a+i-f-(a+j-m))-(b+L-n) by omega,
      show y+f+(m-f)=y+m by omega] using k.move (m-f)
  refine ⟨y,shift d (-b-i),by rw [show y+a=s+(-b-i) by unfold y; omega]; exact r.move _,?_,?_⟩
  · intro t ht
    obtain ⟨lo,hi⟩ := ht
    rw [part,(w _ (by omega) (by omega)).1,look,beacon_same k,emit,Pi.add_apply,
      shift_shift,shift,show t-(-b-i+i)=b+t by omega]
  · intro t ht
    obtain ⟨lo,hi⟩ := ht
    have ht1 := (w (b+L-n+t) (by omega) (by omega)).2
    rw [show b+L-n+t+n=b+L+t by omega,look,beacon_same l] at ht1
    rw [part,ht1,emit,Pi.add_apply,shift_shift,shift,show t-(-b-i+j)=b+L-n+t by omega]

theorem feed
    (q : LineUnit P K h g Q D R C n (a+i-f) (a+i-f-(a+j-m)) α)
    (len : (n:ℤ)+i=L+j) (pos : 0 < T) (gp : g ∣ T)
    (r : UniqueAt d Q (b+a) α) (rep : Repeats T d) :
    Works h T P D R C (emit g b f i d) (shift (emit g b m j d) L) := by
  have k : Packed g Q (a+i-f) α (b+f) (shift d i) :=
    ⟨_,by rw [show b+f+(a+i-f)=b+a+i by omega]; exact On.self _ _,r.move _⟩
  have l := q.hi pos gp k (rep.move i)
  rw [shift_add,beacon_move,shift_shift,show b+f+(a+i-f-(a+j-m))+n=b+m+L by omega,
    show i+(n:ℤ)=j+L by omega] at l
  rw [emit,emit,shift_add,beacon_move,shift_shift]
  exact l

theorem congruence {x y : ℤ}
    (q : LineUnit P K h g Q D R C n a (a-b) α)
    (w : On g a x) (r : On g b y) :
    LineUnit P K h g Q D R C n x (x-y) α := by
  have co (i) : On g (i+(a-b)) (i+(x-y)) := by
    rw [On,show i+(x-y)-(i+(a-b))=x-a-(y-b) by omega]
    exact dvd_sub w r
  refine ⟨q.sz,q.low.change rfl rfl ?_,?_⟩
  · intro u v z l k s
    obtain ⟨c,d,⟨a',i,p⟩,h⟩ := k s
    have y0 := w.symm.move c
    rw [add_comm x,add_comm a] at y0
    exact ⟨c,d,⟨_,y0.trans i,p⟩,fun t b e => by rw [← beacon_same (co c)]; exact h t b e⟩
  intro T z v t l d h
  obtain ⟨a',i,p⟩ := d
  have y0 := w.move z
  rw [add_comm x,add_comm a] at y0
  rw [← beacon_same (co z)]
  exact q.hi t l ⟨_,y0.trans i,p⟩ h

theorem periodic_shift (p : Repeats T u) (d : T ∣ L) : shift u L = u := by
  obtain ⟨m,rfl⟩ := d
  induction m with
  | zero => simp [shift_zero]
  | succ m ih =>
    rw [Nat.mul_succ,Nat.cast_add,← shift_shift,ih]
    funext t
    simpa only [shift,sub_add_cancel] using (p (t-T)).symm

end EVC.Duo

namespace EVC.Duo
open EVC.Charge
variable {X : Type} {w n L T K h U M : ℕ} {B : Book X w}
  {D R C A : ℤ} {P Q : Plant} {f m : Dial}

def sideA (w : ℕ) (m : Dial) := baseA w+m.d-m.l
def sideB (w : ℕ) (m : Dial) := baseB w+0-m.r

structure Live (T : ℕ) (P : Picture B) : Prop where
  pos : 0 < T
  mult : F w ∣ T
  x : Repeats T P.x
  y : Repeats T P.y

theorem Live.frame {P : Picture B} (p : Live T P) (m : Dial) : Repeats T (showAt P m) := by
  intro t
  simp only [showAt,beamL,beamR,Pi.add_apply,(p.x.move m.d) t,p.y t,
    beacon_rep _ (dvd_trans (ha _) p.mult) t,beacon_rep _ (dvd_trans (hb _) p.mult) t]

def Across (B : Book X w) (U L M : ℕ) (f m : Dial) (u v : Wire) (z : ℤ) (l : ℕ) :=
  ∀ b, z+M ≤ b → b+L+U+M ≤ z+l → ∃ P : Picture B,
    Same U (part u b) (showAt P f) ∧ Same U (part v (b+L)) (showAt P m) ∧ Capacity U P m

structure Lane (B : Book X w) (K h U T L M : ℕ) (D R C : ℤ) (P : Plant) (f m : Dial) : Prop where
  sz : Sized h P
  lo : Lower (test K P) D R C (Across B U L M f m)
  hi : ∀ p : Picture B, Live T p → Bit (showAt p f) → Bit (showAt p m) →
    Works h T P D R C (showAt p f) (showAt p m)

theorem paths
    (l : LineUnit P K h (G w) (F w) D R C n (sideA w f) (sideA w f-sideA w m) B.a)
    (r : LineUnit Q K h (J w) (F w) D R A L (sideB w f) (sideB w f-sideB w m) B.b)
    (len : (n:ℤ)+f.d=L+m.d) (limit : n ≤ L+M) (p : 0 < U)
    (big : 2 ≤ D) (dv : T ∣ L) :
    Lane B K h U T L M D R (C+A) (.both P Q) f m := by
  refine ⟨⟨l.sz,r.sz⟩, l.low.forked r.low big ?_,?_⟩
  · intro u v a b c d z t _ flow e o li ri y begin' fin
    obtain ⟨i,x,hx,h1,h2⟩ := unpack (L:=L) (U:=U) (b:=y) (a:=baseA w) (i:=f.d)
      (j:=m.d) (f:=f.l) (m:=m.l) li len (by exact ⟨by omega,by omega,by omega,by omega⟩) p
    obtain ⟨j,g,hg,k1,k2⟩ := unpack (L:=L) (U:=U) (b:=y) (a:=baseB w) (i:=0)
      (j:=0) (f:=f.r) (m:=m.r) ri rfl (by exact ⟨by omega,by omega,by omega,by omega⟩) p
    let W : Picture B := ⟨i,j,x,g,hx,hg⟩
    have v1 : Same U (part v (y+L)) (showAt W m) := by
      intro t h
      obtain ⟨w1,w2⟩ := h
      have d1 := h2 t ⟨w1,w2⟩
      have d2 := k2 t ⟨w1,w2⟩
      rw [emit,shift_zero] at d2
      rw [part,o _ (by omega) (by omega),Pi.add_apply]
      exact congrArg₂ (· + ·) d1 d2
    refine ⟨W,?_,v1,fun t h => by rw [← v1 t h]; exact (flow _).2⟩
    intro t h
    obtain ⟨w1,w2⟩ := h
    have d1 := h1 t ⟨w1,w2⟩
    have d2 := k1 t ⟨w1,w2⟩
    rw [emit,shift_zero] at d2
    rw [part,e _ (by omega) (by omega),Pi.add_apply]
    exact congrArg₂ (· + ·) d1 d2
  intro W w0 i o
  have x := feed (i:=f.d) (j:=m.d) (f:=f.l) (m:=m.l) l len w0.pos (dvd_trans (ha _) w0.mult)
    W.left w0.x
  have y := feed (L:=L) (i:=0) (j:=0) (f:=f.r) (m:=m.r) r rfl w0.pos (dvd_trans (hb _) w0.mult)
    W.right w0.y
  simp only [emit,shift_zero] at y
  have ans : Works h T (.both P Q) D R (C+A) (showAt W f) (shift (showAt W m) L) :=
    x.parallel y i (o.move _)
  rwa [periodic_shift (w0.frame m) dv] at ans

end EVC.Duo

namespace EVC.Duo
open EVC.Charge
variable {X : Type} {w n L T K h U M : ℕ} {B : Book X w}
  {D : ℤ} {P Q : Plant} {f m : Dial} {a b : List Dial} {u v r : Wire}

theorem Tour.append (f : Tour B T a u v) (g : Tour B T b v r) :
    Tour B T (a++b) u r := by
  induction a generalizing u with
  | nil => change u=v at f; subst v; exact g
  | cons x a ih =>
    obtain ⟨s,k,w⟩ := f
    exact ⟨s,k,ih w⟩

structure Bundle where
  net : Plant
  bare : ℕ
  time : ℕ
  fee : ℕ

def Bundle.join (p q : Bundle) : Bundle :=
  ⟨.join p.net q.net,p.bare+q.bare,p.time+q.time,p.fee+q.fee⟩

def stage (p q : Plant) (E L x y : ℕ) : Bundle :=
  ⟨.join p q,E+E,L+L,x+y⟩

def Trip (B : Book X w) (U L M : ℕ) (a : List Dial) (u v : Wire) (z : ℤ) (l : ℕ) :=
  ∀ b, z+M ≤ b → b+L+U+M ≤ z+l → Tour B U a (part u b) (part v (b+L))

structure Tested (B : Book X w) (K h U T M : ℕ) (D : ℤ) (p : Bundle) (a : List Dial) : Prop where
  sz : Sized h p.net
  lo : Lower (test K p.net) D (D*p.bare) p.fee (Trip B U p.time M a)
  hi : ∀ s : Picture B, Live T s → Bit (showAt s home) → (∀ m ∈ a, Bit (showAt s m)) →
    Works h T p.net D (D*p.bare) p.fee (showAt s home) (showAt s home)
  div : T ∣ p.bare
  pos : 0 < p.bare

theorem excursion {E x y : ℕ}
    (i : Lane B K h U T L M D (D*E) x P home m) (o : Lane B K h U T L M D (D*E) y Q m home)
    (dv : T ∣ E) (pos : 0 < E) :
    Tested B K h U T M D (stage P Q E L x y) [m] := by
  refine ⟨⟨i.sz,o.sz⟩,?_,?_,dvd_add dv dv, Nat.add_pos_left pos _⟩
  · simp only [stage,Nat.cast_add,mul_add]
    apply i.lo.series o.lo
    intro u v r z l k j b left right
    obtain ⟨p,w,q,ca⟩ := k b left (by omega)
    obtain ⟨s,e,f,_⟩ := j (b+L) (by omega) (by omega)
    rw [Nat.cast_add,← add_assoc]
    exact ⟨_,⟨p,s,w,ca,q.symm.trans e,f⟩,rfl⟩
  simp only [stage,Nat.cast_add,mul_add]
  intro s l h k
  exact (i.hi s l h (k _ (by simp))).serial (o.hi s l (k _ (by simp)) h)

variable {p q : Bundle}

theorem Tested.join (i : Tested B K h U T M D p a) (o : Tested B K h U T M D q b) :
    Tested B K h U T M D (p.join q) (a++b) := by
  refine ⟨⟨i.sz,o.sz⟩,?_,?_,dvd_add i.div o.div,Nat.add_pos_left i.pos _⟩
  · simp only [Bundle.join,Nat.cast_add,mul_add]
    apply i.lo.series o.lo
    intro u v r z l k j b left right
    rw [Nat.cast_add,← add_assoc]
    exact (k b left (by omega)).append (j _ (by omega) (by omega))
  simp only [Bundle.join,Nat.cast_add,mul_add]
  intro s l h k
  exact (i.hi s l h (fun _ r => k _ (List.mem_append_left _ r))).serial
    (o.hi s l h (fun _ r => k _ (List.mem_append_right _ r)))

def Bundle.complete (p : Bundle) := Plant.both p.net (line p.bare)

def NoTest (S : Prop) (n : ℕ) : Rule := fun _ _ _ l => n ≤ l → S

def costTime (U L M : ℕ) := M+L+U+M

theorem Tested.challenge {S : Prop} (i : Tested B K h U T M D p a) (big : 2 ≤ D)
    (unsound : ∀ ⦃u v⦄, Tour B U a u v → S) :
    Lower (test K p.complete) D (D*p.bare) p.fee (NoTest S (costTime U p.time M)) := by
  rw [← add_zero (p.fee:ℤ)]
  apply i.lo.forked (weak_line K i.pos big) big
  intro u v x y c d z l _ _ _ _ w _ k
  unfold costTime at k
  exact unsound (w (z+M) le_rfl (by omega))

theorem Tested.allow (i : Tested B K h U T M D p a) (s : Picture B) (l : Live T s)
    (x : Bit (showAt s home)) (y : ∀ m ∈ a, Bit (showAt s m)) (r : Train T u) (dense : Full u h)
    (eq : showAt s home+u = beacon 2 0) :
    Works h T p.complete D (D*p.bare) p.fee (beacon 2 0) (beacon 2 0) := by
  have t := line_pass h i.pos D r dense
  rw [periodic_shift r.rep i.div] at t
  have b : Bit (showAt s home+u) := eq.symm ▸ beacon_bit _ _
  have g := (i.hi s l x y).parallel t b b
  rwa [eq,add_zero] at g

end EVC.Duo

namespace EVC.Duo
open EVC.Charge
variable {X : Type} {w n g T : ℕ} {B : Book X w} {m : Dial} {a b c : ℤ}

structure Proper (B : Book X w) (m : Dial) : Prop where
  lr : ¬On (H w) m.l m.r
  la : ∀ x, ¬On (G w) m.l (baseA w+m.d+B.a x)
  ra : ∀ x, ¬On (J w) m.r (baseA w+m.d+B.a x)
  lb : ∀ x, ¬On (G w) m.l (baseB w+B.b x)
  rb : ∀ x, ¬On (J w) m.r (baseB w+B.b x)

theorem spaced {n : ℕ} (p : a < b) (q : b < a+n) : ¬On n a b :=
  fun e => (not_le.mpr q) (e.step p)

theorem home_ok (B : Book X w) : Proper B home := by
  have := B.hi
  constructor
  · apply spaced <;> simp only [home,H] <;> omega
  · intro x; have := B.left x
    apply spaced <;> simp only [home,baseA,G] <;> omega
  · intro x; have := B.left x
    apply spaced <;> simp only [home,baseA,J] <;> omega
  · intro x; have := B.right x
    apply spaced <;> simp only [home,baseB,G] <;> omega
  · intro x; have := B.right x
    apply spaced <;> simp only [home,baseB,J] <;> omega

theorem comparison_ok (B : Book X w) (k : ℕ) (x y : X) : Proper B (cmp B k x y) := by
  have := B.hi
  have bound (z : X) : 2 < baseB w+B.b y-B.a x+B.a z ∧
      baseB w+B.b y-B.a x+B.a z < H w := by
    have := B.left z; have := B.left x; have := B.right y
    unfold baseB H; omega
  have e (z : X) : On (H w) (baseB w+B.b y-B.a x+B.a z) (baseA w+(cmp B k x y).d+B.a z) := by
    simp only [cmp]
    rw [show baseA w+(k*↑(F w)+baseB w-baseA w+B.b y-B.a x)+B.a z =
      baseB w+B.b y-B.a x+B.a z + k*↑(F w) by omega]
    exact (On.mark _ _ _).weak (hh w)
  refine ⟨(home_ok B).lr,?_,?_,(home_ok B).lb,(home_ok B).rb⟩
  · intro z h; have := bound z
    exact spaced (by simp only [cmp]; omega) (by simp only [cmp]; omega)
      ((h.weak (ga _)).trans (e z).symm)
  intro z h; have := bound z
  exact spaced (by simp only [cmp]; omega) (by simp only [cmp]; omega)
    ((h.weak (gb _)).trans (e z).symm)

theorem rotation_ok (B : Book X w) (i : Lock w) : Proper B (rotate w i) := by
  have := B.hi
  obtain ⟨f,c⟩ := i
  have key (j : ℤ) (r : 40*(w:ℤ) ≤ j) (s : j ≤ 90*(w:ℤ)) (x : X) :
      ¬On (H w) j (baseA w+0+B.a x) ∧ ¬On (H w) j (baseB w+B.b x) := by
    have := B.left x; have := B.right x
    unfold baseA baseB H
    constructor <;> intro h <;> exact spaced (by omega) (by omega) h.symm
  have limits : 40*(w:ℤ) ≤ (rotate w (f,c)).l ∧ (rotate w (f,c)).l ≤ 90*(w:ℤ) ∧
      40*(w:ℤ) ≤ (rotate w (f,c)).r ∧ (rotate w (f,c)).r ≤ 90*(w:ℤ) ∧ (rotate w (f,c)).d=0 := by
    cases f <;> simp [rotate] <;> omega
  obtain ⟨l,r,p,q,d⟩ := limits
  refine ⟨?_,fun x h => (key _ l r x).1 (by rw [d] at h; exact h.weak (ga _)),
    fun x h => (key _ p q x).1 (by rw [d] at h; exact h.weak (gb _)),
    fun x h => (key _ l r x).2 (h.weak (ga _)),fun x h => (key _ p q x).2 (h.weak (gb _))⟩
  intro h
  have h' := h.close (by unfold H; omega) (by unfold H; omega)
  cases f <;> simp [rotate] at h' <;> omega

theorem high_pilot (_p : 0 < w) {i : ℕ} (k : i < g) :
    H w ≤ ((i:ℤ)+1)*H w ∧ ((i:ℤ)+1)*H w ≤ (g:ℤ)*H w := by
  exact ⟨le_mul_of_one_le_left (by omega) (by omega),
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)⟩

theorem tune_ok (B : Book X w) (i : Tune X) : Proper B (tune B i) := by
  have p := B.hi
  rcases i with ⟨x,j⟩|⟨x,j⟩
  · have r := high_pilot (by omega : 0 < w) j.isLt
    have v := B.left x
    refine ⟨?_,(home_ok B).la,?_,(home_ok B).lb,?_⟩
    · intro h
      have e := (On.mark (H w) (baseA w+B.a x) ((j.val:ℤ)+1))
      have k := h.trans e.symm
      exact spaced (by simp only [tune,baseA]; omega) (by simp only [tune,baseA,H]; omega) k
    · intro y h; have := B.left y
      simp only [tune,baseA,H,J] at h r; exact spaced (by omega) (by omega) h.symm
    intro y h; have := B.right y
    simp only [tune,baseA,baseB,H,J] at h r; exact spaced (by omega) (by omega) h.symm
  have r := high_pilot (by omega : 0 < w) j.isLt
  have v := B.right x
  refine ⟨?_,?_,(home_ok B).ra,?_,(home_ok B).rb⟩
  · intro h
    have e := (On.mark (H w) (baseB w+B.b x) ((j.val:ℤ)+1))
    have k := h.symm.trans e.symm
    exact spaced (by simp only [tune,baseB]; omega) (by simp only [tune,baseB,H]; omega) k
  · intro y h; have := B.left y
    simp only [tune,baseA,baseB,H,G] at h r; exact spaced (by omega) (by omega) h.symm
  intro y h; have := B.right y
  simp only [tune,baseB,H,G] at h r; exact spaced (by omega) (by omega) h.symm
end EVC.Duo

namespace EVC.Duo
open EVC.Charge
variable {X : Type} {w n g Q T : ℕ} {B : Book X w} {m : Dial} {a b t z : ℤ}
  {α : X → ℤ} {f : ℤ → X}

noncomputable def flashes (Q : ℕ) (base : ℤ) (α : X → ℤ) (f : ℤ → X) : Wire := by
  classical
  exact fun t => if ∃ i : ℤ, t = base+i*Q+α (f i) then 1 else 0

theorem flashes_read (p : 0 < flashes Q z α f t) :
    ∃ i : ℤ, t=z+i*Q+α (f i) := by
  unfold flashes at p
  split at p
  · assumption
  omega

theorem flashes_unique (r : Bands g Q w α) (z : ℤ) (f : ℤ → X) :
    UniqueAt (flashes Q z α f) Q z α := by
  intro s h
  obtain ⟨i,rfl⟩ := h.index
  refine ⟨f i,fun t l k => ?_⟩
  unfold flashes
  classical
  apply if_congr _ rfl rfl
  refine ⟨?_,fun e => ⟨i,e⟩⟩
  rintro ⟨j,eq⟩
  have := r.width (f j)
  have := r.short; have := r.len
  have d := ((On.mark Q z i).symm.trans (On.mark Q z j)).close (by omega) (by omega)
  have : i=j := mul_right_cancel₀ (by omega : (Q:ℤ) ≠ 0) (add_left_cancel d)
  exact this.symm ▸ eq

theorem flashes_rep (h : Repeats n f) (α : X → ℤ) (z : ℤ) (Q : ℕ) :
    Repeats (n*Q) (flashes Q z α f) := by
  intro t
  unfold flashes
  classical
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨j,e⟩
    refine ⟨j-n,?_⟩
    have y := h (j-n)
    rw [sub_add_cancel] at y
    rw [← y,sub_mul]
    rw [Nat.cast_mul] at e
    omega
  rintro ⟨j,e⟩
  exact ⟨j+n,by rw [h,add_mul,Nat.cast_mul]; omega⟩

noncomputable def castWord (B : Book X w) (f : ℤ → X) : Picture B :=
  ⟨0,0,flashes _ (baseA w) B.a f,flashes _ (baseB w) B.b f,
    by rw [zero_add]; exact flashes_unique B.A _ _,
    by rw [zero_add]; exact flashes_unique B.bandB _ _⟩

theorem cast_live (B : Book X w) (p : 0 < n) (h : Repeats n f) :
    Live (n*F w) (castWord B f) :=
  ⟨Nat.mul_pos p B.A.qpos,dvd_mul_left _ _,flashes_rep h _ _ _,flashes_rep h _ _ _⟩

theorem beacon_on (h : 0 < beacon g a t) : On g a t :=
  (beacon_eq g a t).mp (by have := beacon_bit g a t; omega)

theorem display (h : Proper B m)
    (dis : ∀ t, 0 < shift (castWord B f).x m.d t → 0 < (castWord B f).y t → False) :
    Bit (showAt (castWord B f) m) := by
  intro t
  let p := castWord B f
  have x0 := (B.A.valid p.left).move m.d t
  have y0 := B.bandB.valid p.right t
  have l0 := beacon_bit (G w) m.l t
  have r0 := beacon_bit (J w) m.r t
  have a : p.l+m.l=m.l := zero_add _
  have b : p.r+m.r=m.r := zero_add _
  have e : showAt (castWord B f) m t =
      beacon (G w) m.l t + shift p.x m.d t + (beacon (J w) m.r t + p.y t) := by
    change showAt p m t = _
    simp only [showAt,beamL,beamR,Pi.add_apply,a,b]
  rw [e]
  have d : 0 < shift p.x m.d t → 0 < p.y t → False := dis t
  have aa (f0 : 0 < shift p.x m.d t) : ∃ i, On (F w) (baseA w+m.d+B.a i) t := by
    simpa only [show p.l=0 from rfl,zero_add] using B.A.read (p.left.move m.d) t f0
  have bb (f0 : 0 < p.y t) : ∃ i, On (F w) (baseB w+B.b i) t := by
    simpa only [show p.r=0 from rfl,zero_add] using B.bandB.read p.right t f0
  have both (u : 0 < beacon (G w) m.l t) (v : 0 < beacon (J w) m.r t) :=
    h.lr (((beacon_on u).weak (ga _)).trans ((beacon_on v).weak (gb _)).symm)
  have left (u : 0 < beacon (G w) m.l t) : ¬0 < shift p.x m.d t ∧ ¬0 < p.y t := by
    constructor
    · intro k; obtain ⟨x,w⟩ := aa k
      exact h.la _ ((beacon_on u).trans (w.weak (ha _)).symm)
    intro k; obtain ⟨x,w⟩ := bb k
    exact h.lb _ ((beacon_on u).trans (w.weak (ha _)).symm)
  have right (u : 0 < beacon (J w) m.r t) : ¬0 < shift p.x m.d t ∧ ¬0 < p.y t := by
    constructor
    · intro k; obtain ⟨x,w⟩ := aa k
      exact h.ra _ ((beacon_on u).trans (w.weak (hb _)).symm)
    intro k; obtain ⟨x,w⟩ := bb k
    exact h.rb _ ((beacon_on u).trans (w.weak (hb _)).symm)
  by_cases l : 0 < beacon (G w) m.l t
  · have := left l; have a1 : ¬0 < beacon (J w) m.r t := both l; omega
  by_cases r : 0 < beacon (J w) m.r t
  · have := right r; omega
  by_cases z : 0 < shift p.x m.d t
  · have a2 : ¬ 0 < p.y t := d z; omega
  omega

theorem plain (f : ℤ → X) (h : Proper B m) (q : m.d=0) : Bit (showAt (castWord B f) m) := by
  refine display h ?_
  rw [q,shift_zero]
  exact fun _ e g => Picture.apart (On.self _ _) e g

theorem permit (B : Book X w) (k : ℕ) (x y : X) (ok : ∀ i, ¬(f i=x ∧ f (i+k)=y)) :
    Bit (showAt (castWord B f) (cmp B k x y)) := by
  apply display (comparison_ok _ _ _ _)
  intro t s p
  obtain ⟨i,u⟩ := flashes_read (t:=t-(cmp B k x y).d) (α:=B.a) (Q:=F w) (z:=baseA w) (f:=f) s
  obtain ⟨j,v⟩ := flashes_read (α:=B.b) (Q:=F w) (z:=baseB w) (f:=f) p
  simp only [cmp] at u
  have := B.left (f i); have := B.right (f j)
  have := B.left x; have := B.right y; have := B.hi
  have eq : (i+k)*(F w:ℤ) = j*(F w:ℤ) := by
    have c := (On.mark (F w) 0 (i+k)).symm.trans (On.mark (F w) 0 j)
    rw [zero_add,zero_add] at c
    apply c.close <;> rw [add_mul] <;> unfold F at * <;> omega
  have r : i+k=j := mul_right_cancel₀ (by unfold F; omega : (F w:ℤ) ≠ 0) eq
  rw [add_mul] at eq
  have o := B.pairs (x:=f i) (y:=f j) (s:=x) (t:=y) (by omega)
  exact ok i (by rw [r]; exact o)

end EVC.Duo

namespace EVC.Duo
open EVC.Charge
variable {X : Type} {w n g Q T : ℕ} {B : Book X w} {m : Dial} {a b t z : ℤ}
  {α : X → ℤ} {f : ℤ → X}

theorem first_slots (p : 0 < showAt (castWord B f) home t) :
    ∃ j, On (H w) j t ∧ (j=0 ∨ j=2 ∨
      ∃ x, j=baseA w+B.a x ∨ j=baseB w+B.b x) := by
  set r := castWord B f
  have l : r.l=0 := rfl
  have k : r.r=0 := rfl
  simp only [showAt,home,beamL,beamR,l,k,zero_add,shift_zero,Pi.add_apply] at p
  by_cases x : 0 < beacon (G w) 0 t
  · exact ⟨_,(beacon_on x).weak (ga w),.inl rfl⟩
  by_cases y : 0 < beacon (J w) 2 t
  · exact ⟨_,(beacon_on y).weak (gb w),.inr (.inl rfl)⟩
  by_cases u : 0 < r.x t
  · obtain ⟨a,q⟩ := B.A.read r.left t u
    rw [l,zero_add] at q
    exact ⟨_,q.weak (hh _),.inr (.inr ⟨a,.inl rfl⟩)⟩
  obtain ⟨a,q⟩ := B.bandB.read r.right t (by omega)
  rw [k,zero_add] at q
  exact ⟨_,q.weak (hh _),.inr (.inr ⟨a,.inr rfl⟩)⟩

theorem first_even (p : 0 < showAt (castWord B f) home t) : On 2 0 t ∧ ¬On (H w) 4 t := by
  obtain ⟨j,r,h⟩ := first_slots p
  have hw := B.hi
  have a : On 2 0 j ∧ (j=0 ∨ j=2 ∨ 10*(w:ℤ) ≤ j ∧ j ≤ 31*w) := by
    rcases h with rfl|rfl|⟨x,e|e⟩
    · exact ⟨On.self _ _,.inl rfl⟩
    · exact ⟨by unfold On; omega,.inr (.inl rfl)⟩
    · obtain ⟨k,e'⟩ := B.ea x
      have := B.left x
      unfold On baseA at *; omega
    obtain ⟨k,e'⟩ := B.eb x
    have := B.right x
    unfold On baseB at *; omega
  refine ⟨a.1.trans (r.weak (by unfold H; omega)),?_⟩
  intro v
  have := a.2
  have := (v.trans r.symm).close (by unfold H; omega) (by unfold H; omega)
  omega

theorem backfill (v : Live T (castWord B f)) :
    ∃ u, Train T u ∧ Full u (F w+w) ∧ showAt (castWord B f) home+u=beacon 2 0 := by
  let y := showAt (castWord B f) home
  let x := beacon 2 0
  let u := x-y
  have rep := beacon_rep 0 (dvd_trans (show 2 ∣ F w by unfold F; omega) v.mult)
  have bit : Bit u := by
    intro t
    have s : 0 ≤ y t ∧ y t ≤ 1 := plain f (home_ok B) rfl t
    have r : 0 ≤ x t ∧ x t ≤ 1 := beacon_bit 2 0 t
    change 0 ≤ x t-y t ∧ x t-y t ≤ 1
    by_cases k : 0 < y t
    · have : x t=1 := (beacon_eq _ _ _).mpr (first_even k).1
      omega
    omega
  refine ⟨u,⟨v.pos,bit,?_⟩,?_,by change y+(x-y)=x; abel⟩
  · intro t; simp only [u,Pi.sub_apply,x,y,v.frame home t,rep t]
  intro t
  have hw := B.hi
  obtain ⟨a,q,l,r⟩ := On.recent (H w) (by unfold H; omega) 4 t
  have z : x a = 1 := (beacon_eq _ _ _).mpr
    ((show On 2 0 4 by unfold On; omega).trans (q.weak (by unfold H; omega)))
  have w0 : ¬0 < y a := fun p => (first_even p).2 q
  apply le_trans _ (count_at bit.nn l (by unfold H at r; unfold F; omega))
  change 1 ≤ x a - y a; omega

def circular (n : ℕ) (u : ℕ → X) (j : ℤ) := u (j%n).toNat

theorem circular_rep (n : ℕ) (u : ℕ → X) : Repeats n (circular n u) :=
  fun _ => by simp [circular]

theorem circular_add {u : ℕ → X} (p : 0 < n) (k : ∀ i, u (i+n)=u i)
    (t : ℤ) (d : ℕ) : circular n u (t+d) = u ((t%n).toNat+d) := by
  have red (i : ℕ) : u (i%n) = u i := by
    conv_rhs => rw [← Nat.mod_add_div i n]
    generalize i % n = j
    induction i/n with
    | zero => simp
    | succ l ih => rw [Nat.mul_succ,← add_assoc,k,ih]
  have e := Int.emod_nonneg t (by omega : (n:ℤ) ≠ 0)
  have eq : ((t+d)%n).toNat=((t%n).toNat+d)%n := by
    have y := Int.add_emod t d (n:ℤ)
    have j := Int.add_emod (t%n) d (n:ℤ)
    rw [Int.emod_emod] at j
    rw [y,← j,← Int.toNat_of_nonneg e]
    rw [← Nat.cast_add,← Int.natCast_emod,Int.toNat_natCast,Int.toNat_natCast]
  exact (congrArg u eq).trans (red _)
end EVC.Duo

/-
Choose cell templates and scaling constants once for the entire finite alphabet.
Restoring cells and an ordinary padding path adjust the lengths of individual wires.
-/

namespace EVC.Duo
open EVC.Charge
variable {X : Type} {w n g Q T m k j h K : ℕ} {α : X → ℤ} {a b : ℤ} {B : Book X w}
  {f v : Dial}

abbrev Code (X : Type) (w : ℕ) := (Lock w) ⊕ (Tune X) ⊕ Option (X × X)

def act (B : Book X w) (k : ℕ) : Code X w → Dial
  | .inl r => rotate w r
  | .inr (.inl i) => tune B i
  | .inr (.inr none) => home
  | .inr (.inr (some (x,y))) => cmp B k x y

theorem act_ok (B : Book X w) (k : ℕ) (c : Code X w) : Proper B (act B k c) := by
  rcases c with r|i|_|⟨x,y⟩
  · exact rotation_ok B r
  · exact tune_ok B i
  · exact home_ok B
  exact comparison_ok _ _ _ _

theorem act_same (B : Book X w) (k : ℕ) (c : Code X w) :
    On (G w) (sideA w (act B 0 c)) (sideA w (act B k c)) ∧
    On (J w) (sideB w (act B 0 c)) (sideB w (act B k c)) := by
  rcases c with r|i|_|⟨x,y⟩
  · exact ⟨On.self _ _,On.self _ _⟩
  · exact ⟨On.self _ _,On.self _ _⟩
  · exact ⟨On.self _ _,On.self _ _⟩
  refine ⟨On.weak ?_ (ha _),On.self _ _⟩
  simp only [act,sideA,cmp,Nat.cast_zero,zero_mul,zero_add,sub_zero]
  convert On.mark (F w) (baseA w + (baseB w - baseA w + B.b y - B.a x)) k using 1
  ring

def cycle (w n : ℕ) := 2*n*F w

theorem cycle_pos (hw : 2 ≤ w) (p : 0 < n) : 0 < cycle w n :=
  Nat.mul_pos (by omega) (by unfold F; omega)

theorem act_short (B : Book X w) (p : 0 < n) (s : k ≤ n) (c : Code X w) :
    0 ≤ (act B k c).d ∧ (act B k c).d ≤ cycle w n := by
  rcases c with r|i|_|⟨x,y⟩
  · obtain ⟨u,d⟩ := r; cases u <;> simp [act,rotate]
  · rcases i with ⟨x,j⟩|⟨x,j⟩ <;> simp [act,tune]
  · simp [act,home]
  have a := Nat.mul_le_mul_right (F w) (show k+1 ≤ 2*n by omega)
  rw [Nat.succ_mul] at a
  have b := B.left x; have c := B.right y; have d := B.hi
  simp only [act,cmp,baseA,baseB,cycle,← Nat.cast_mul]
  unfold F at *
  omega

def ClearSlot (g : ℕ) (a : ℤ) (α : X → ℤ) := ∀ x, ¬On g (a+α x) 0

theorem Proper.slot (p : Proper B v) : ClearSlot (G w) (sideA w v) B.a ∧
    ClearSlot (J w) (sideB w v) B.b := by
  constructor
  · intro x s
    apply p.la x
    simpa only [zero_add,sideA,show baseA w+v.d-v.l+B.a x+v.l=baseA w+v.d+B.a x by omega]
      using s.symm.move v.l
  intro x s
  apply p.rb x
  simpa only [zero_add,sideB,show baseB w+0-v.r+B.b x+v.r=baseB w+B.b x by omega]
    using s.symm.move v.r

noncomputable def equip (K : ℕ) (s : Setting h g Q w m) (p : Bands g Q w α)
    (r : ClearSlot g a α) (d : ClearSlot g b α) :
    Kit K h g Q w m a (a-b) α := by
  have z : 0 ∈ blocked g a α := by rintro ⟨x,e⟩; exact r _ e
  have dst : a-b ∈ blocked g a α := by
    rintro ⟨x,e⟩
    apply d x
    simpa only [show a+α x+(b-a)=b+α x by omega,show a-b+(b-a)=0 by omega]
      using e.move (b-a)
  exact ⟨makeCell K s p z z,makeCell K s p z dst⟩

def gauge (w : ℕ) := F w+w
theorem setA (B : Book X w) : Setting (gauge w) (G w) (F w) w 7 := by
  have h := B.hi; obtain ⟨j,q⟩ := B.even
  exact ⟨by unfold G; omega,by unfold G F; omega,by decide,le_rfl,
    ⟨250*w,by unfold G; omega⟩,⟨1750*w+j,by unfold F; omega⟩⟩

theorem setB (B : Book X w) : Setting (gauge w) (J w) (F w) w 5 := by
  have h := B.hi; obtain ⟨j,q⟩ := B.even
  exact ⟨by unfold J; omega,by unfold J F; omega,by decide,le_rfl,
    ⟨350*w,by unfold J; omega⟩,⟨1750*w+j,by unfold F; omega⟩⟩

def idle (X : Type) (w : ℕ) : Code X w := .inr (.inr none)

variable (K : ℕ) (B : Book X w)
noncomputable def armA (c d : Code X w) :=
  equip K (setA B) B.A (act_ok B 0 c).slot.1 (act_ok B 0 d).slot.1

noncomputable def armB (c d : Code X w) :=
  equip K (setB B) B.bandB (act_ok B 0 c).slot.2 (act_ok B 0 d).slot.2

end EVC.Duo

namespace EVC.Charge.Kit
variable {X : Type} {K h g Q w m k j a T d : ℕ} {p q : ℤ} {α : X → ℤ}

noncomputable def coarse (s : Kit K h g Q w m p q α) :=
  s.stay.first.toNat+s.last.first.toNat

noncomputable def extra (s : Kit K h g Q w m p q α) (k : ℕ) :=
  (s.stay.second k).toNat+(s.last.second k).toNat

def width (s : Kit K h g Q w m p q α) := s.stay.span + s.last.span

structure Ready (s : Kit K h g Q w m p q α) (j k a : ℕ) : Prop where
  cf : s.coarse < k
  ef : s.extra k < j
  wide : s.width < a

def order (k a T : ℕ) := k * (4*T) * a

theorem delivery (s : Kit K h g Q w m p q α) (r : s.Ready j k a)
    (big : 2 ≤ scale Q j k) (dp : 0 < d) (dt : d < 4*T) :
    LineUnit (s.build (order k a T+d) (k*d-1)) K h g Q (scale Q j k)
      (scale Q j k*order k a T) (s.cost j k (k*d-1)) (order k a T+d) p q α := by
  obtain ⟨u,v,o⟩ := r
  unfold coarse at u; unfold extra at v; unfold width at o
  have t : s.ok j k := ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩
  have pk : 0 < k := by omega
  have kd := Nat.mul_pos pk dp
  have pad : s.used (k*d-1) < order k a T+d := by
    have e := Nat.mul_le_mul_right s.stay.span (Nat.sub_le (k*d) 1)
    have f := Nat.le_mul_of_pos_left s.last.span kd
    have l : s.used (k*d-1) ≤ k*d*a := by
      apply le_trans _ (Nat.mul_le_mul_left _ o.le)
      unfold used; rw [Nat.mul_add]; omega
    have z : s.used (k*d-1) ≤ order k a T := l.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ dt.le))
    omega
  simpa only [Nat.add_sub_cancel] using s.make t big pad kd (Nat.le_add_left _ _)
end EVC.Charge.Kit

namespace EVC.Duo
open EVC.Charge
variable {X : Type} {w n K g Q T m k j h : ℕ} {B : Book X w}

theorem finite_bound {I : Type} [Finite I] (f : I → ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∀ i, f i < n := by
  let _ := Fintype.ofFinite I
  exact ⟨(∑ i, f i)+1,Nat.succ_pos _,fun i =>
    Nat.lt_succ_of_le (Finset.single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))⟩

structure Tool (K : ℕ) (B : Book X w) where
  j : ℕ
  k : ℕ
  a : ℕ
  jp : 0 < j
  kp : 0 < k
  ap : 0 < a
  fa : ∀ c d, (armA K B c d).Ready j k a
  fb : ∀ c d, (armB K B c d).Ready j k a

theorem toolkit [Finite X] (K : ℕ) (B : Book X w) : Nonempty (Tool K B) := by
  let _ := Fintype.ofFinite X
  obtain ⟨k,kp,f⟩ := finite_bound (fun i : Code X w × Code X w =>
    (armA K B i.1 i.2).coarse + (armB K B i.1 i.2).coarse)
  obtain ⟨j,jp,g⟩ := finite_bound (fun i : Code X w × Code X w =>
    (armA K B i.1 i.2).extra k + (armB K B i.1 i.2).extra k)
  obtain ⟨a,ap,l⟩ := finite_bound (fun i : Code X w × Code X w =>
    (armA K B i.1 i.2).width + (armB K B i.1 i.2).width)
  refine ⟨j,k,a,jp,kp,ap,?_,?_⟩
  · intro c d
    exact ⟨lt_of_le_of_lt (Nat.le_add_right _ _) (f (c,d)),
      lt_of_le_of_lt (Nat.le_add_right _ _) (g (c,d)),lt_of_le_of_lt (Nat.le_add_right _ _) (l (c,d))⟩
  intro c d
  exact ⟨lt_of_le_of_lt (Nat.le_add_left _ _) (f (c,d)),
    lt_of_le_of_lt (Nat.le_add_left _ _) (g (c,d)),lt_of_le_of_lt (Nat.le_add_left _ _) (l (c,d))⟩

namespace Tool
variable (s : Tool K B)
def denom (s : Tool K B) := s.j*s.k*F w

theorem big (s : Tool K B) : 2 ≤ scale (F w) s.j s.k := by
  have := B.hi
  have f : 2 ≤ F w := by unfold F; omega
  have b := f.trans (Nat.le_mul_of_pos_left (F w) (Nat.mul_pos s.jp s.kp))
  unfold scale; exact_mod_cast b

def base (s : Tool K B) (T : ℕ) := Kit.order s.k s.a T
def length (s : Tool K B) (T : ℕ) := s.base T + 2*T

theorem base_pos (s : Tool K B) (p : 0 < T) : 0 < s.base T :=
  Nat.mul_pos (Nat.mul_pos s.kp (by omega)) s.ap

theorem base_div (s : Tool K B) (T : ℕ) : T ∣ s.base T :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _

theorem len_div (s : Tool K B) (T : ℕ) : T ∣ s.length T :=
  dvd_add (s.base_div T) (dvd_mul_left _ _)

end Tool
end EVC.Duo

namespace EVC.Duo
open EVC.Charge
variable {X : Type} {w n K T k : ℕ} {B : Book X w}

def extraA (B : Book X w) (T k : ℕ) (c d : Code X w) :=
  2*T+(act B k d).d.toNat-(act B k c).d.toNat

theorem extraA_bound (B : Book X w) (p : 0 < n) (s : k ≤ n) (c d : Code X w) :
    0 < extraA B (cycle w n) k c d ∧ extraA B (cycle w n) k c d < 4 * cycle w n ∧
    (extraA B (cycle w n) k c d:ℤ)+(act B k c).d=2*cycle w n+(act B k d).d := by
  have := act_short B p s c
  have := act_short B p s d
  have := cycle_pos B.hi p
  unfold extraA; omega

namespace Tool
variable (s : Tool K B)
noncomputable def lanes (s : Tool K B) (T k : ℕ) (c d : Code X w) : Plant :=
  let a := extraA B T k c d
  .both ((armA K B c d).build (s.base T+a) (s.k*a-1))
    ((armB K B c d).build (s.base T+2*T) (s.k*(2*T)-1))

noncomputable def price (s : Tool K B) (T k : ℕ) (c d : Code X w) :=
  (armA K B c d).cost s.j s.k (s.k*extraA B T k c d-1) +
  (armB K B c d).cost s.j s.k (s.k*(2*T)-1)

theorem works (s : Tool K B) (p : 0 < n) (le : k ≤ n) (c d : Code X w) :
    Lane B K (gauge w) (span w n) (cycle w n) (s.length (cycle w n)) (2*cycle w n)
      (s.denom:ℤ) (s.denom * (s.base (cycle w n):ℤ)) (s.price (cycle w n) k c d)
      (s.lanes (cycle w n) k c d) (act B k c) (act B k d) := by
  have t := cycle_pos B.hi p
  obtain ⟨dp,dt,dl⟩ := extraA_bound B p le c d
  have a := congruence ((armA K B c d).delivery (s.fa c d) s.big dp dt)
    (act_same B k c).1 (act_same B k d).1
  have b := congruence ((armB K B c d).delivery (T:=cycle w n) (s.fb c d) s.big
    (show 0 < 2*cycle w n by omega) (by omega)) (act_same B k c).2 (act_same B k d).2
  have q : 0 < span w n := Nat.mul_pos (by omega) B.A.qpos
  have r : (s.denom:ℤ)=scale (F w) s.j s.k := by simp [denom,scale]
  rw [price,Nat.cast_add,r]
  apply paths (L:=s.length (cycle w n)) a b _ _ q s.big (s.len_div _)
  · unfold length base; omega
  unfold length base; omega

noncomputable def visit (s : Tool K B) (T k : ℕ) (c : Code X w) :=
  let r := idle X w
  stage (s.lanes T k r c) (s.lanes T k c r) (s.base T) (s.length T)
    (s.price T k r c) (s.price T k c r)

def GoodAt (s : Tool K B) (n : ℕ) :=
  Tested B K (gauge w) (span w n) (cycle w n) (2*cycle w n) (s.denom:ℤ)

theorem visit_test (s : Tool K B) (p : 0 < n) (le : k ≤ n) (c : Code X w) :
    s.GoodAt n (s.visit (cycle w n) k c) [act B k c] :=
  excursion (s.works p le (idle _ _) c) (s.works p le c (idle _ _))
    (s.base_div _) (s.base_pos (cycle_pos B.hi p))

end Tool
end EVC.Duo

namespace EVC.Duo
open EVC.Charge
variable {X : Type} {w n K T k : ℕ} {B : Book X w}

theorem make_book (X : Type) [Finite X] : ∃ w, Nonempty (Book X w) := by
  let _ := Fintype.ofFinite X
  let h := Fintype.card X
  let e : X ≃ Fin h := Fintype.equivFin X
  let k := h+1
  have p : 1 ≤ k := Nat.succ_pos _
  have r : k ≤ k*k := Nat.le_mul_of_pos_right _ p
  have ma (x : X) : (e x).val ≤ k := by have := (e x).isLt; unfold k; omega
  let a := fun x => (↑(2*((e x).val*k):ℕ):ℤ)
  let b := fun x => (↑(2*(e x).val:ℕ):ℤ)
  refine ⟨2*(k*k),⟨by omega,⟨k*k,by omega⟩,a,b,?_,?_,?_,?_,?_⟩⟩
  · intro x; have := Nat.mul_le_mul_right k (ma x); unfold a; omega
  · intro x; have := ma x; unfold b; omega
  · intro x; exact ⟨↑((e x).val*k),by unfold a; omega⟩
  · intro x; exact ⟨↑(e x).val,by unfold b; omega⟩
  intro x y s t eq
  unfold a b at eq
  have l : (e y).val < k := Nat.lt_succ_of_lt (e y).isLt
  have u : (e t).val < k := Nat.lt_succ_of_lt (e t).isLt
  have j : (e x).val = (e s).val := by
    rcases lt_trichotomy (e x).val (e s).val with v|v|v
    · have z := Nat.mul_le_mul_right k (Nat.succ_le_of_lt v)
      rw [Nat.succ_mul] at z; omega
    · exact v
    have z := Nat.mul_le_mul_right k (Nat.succ_le_of_lt v)
    rw [Nat.succ_mul] at z; omega
  rw [j] at eq
  exact ⟨e.injective (Fin.ext j),e.injective (Fin.ext (by omega))⟩

noncomputable def items (X : Type) [Finite X] : List X :=
  let _ := Fintype.ofFinite X
  Finset.univ.toList

theorem listed [Finite X] (x : X) : x ∈ items X := by
  simp [items]

def combine {A : Type} (a : Bundle) (f : A → Bundle) (l : List A) :=
  l.foldl (fun p i => p.join (f i)) a

theorem combine_ok {A : Type} {s : Tool K B} {a : Bundle} {f : A → Bundle}
    {u : List Dial} {l : List A} {g : A → List Dial}
    (base : s.GoodAt n a u) (step : ∀ i ∈ l, s.GoodAt n (f i) (g i)) :
    s.GoodAt n (combine a f l) (u ++ l.flatMap g) := by
  induction l generalizing a u with
  | nil => simpa [combine] using base
  | cons b l ih =>
    rw [List.flatMap_cons,← List.append_assoc]
    exact ih (Tested.join base (step b (by simp))) (fun i h => step i (List.mem_cons_of_mem b h))

end EVC.Duo

namespace EVC.Duo
open EVC.Charge
variable {X : Type} [Fintype X] {w n K T k : ℕ} {B : Book X w}

abbrev Policy (X : Type) := ℕ → X → X → Prop

noncomputable def chooseOp (w : ℕ) (r : Policy X) (k : ℕ) (z : X × X) : Code X w := by
  classical
  exact if r k z.1 z.2 then idle X w else .inr (.inr (some z))

noncomputable def initial (w : ℕ) : List Dial :=
  [home] ++ (items (Lock w)).flatMap (fun i => [rotate w i])
noncomputable def middle (B : Book X w) : List Dial :=
  (items (Tune X)).flatMap (fun i => [tune B i])
noncomputable def row (B : Book X w) (r : Policy X) (k : ℕ) :=
  [home] ++ (items (X × X)).flatMap (fun z => [act B k (chooseOp w r k z)])
noncomputable def last (B : Book X w) (r : Policy X) (n : ℕ) :=
  (List.range (n+1)).flatMap (row B r)
noncomputable def commands (B : Book X w) (r : Policy X) (n : ℕ) :=
  initial w ++ middle B ++ last B r n

namespace Tool
variable (s : Tool K B)
noncomputable def cal (s : Tool K B) (T : ℕ) :=
  combine (combine (s.visit T 0 (idle _ _)) (fun i => s.visit T 0 (.inl i)) (items (Lock w)))
    (fun i => s.visit T 0 (.inr (.inl i))) (items (Tune X))

noncomputable def group (s : Tool K B) (T : ℕ) (r : Policy X) (k : ℕ) :=
  combine (s.visit T k (idle _ _)) (fun i => s.visit T k (chooseOp w r k i)) (items (X × X))

noncomputable def plan (s : Tool K B) (n : ℕ) (r : Policy X) :=
  combine (s.cal (cycle w n)) (s.group (cycle w n) r) (List.range (n+1))

theorem plan_test (s : Tool K B) (p : 0 < n) (r : Policy X) :
    s.GoodAt n (s.plan n r) (commands B r n) := by
  have z := s.visit_test p (Nat.zero_le _) (idle _ _)
  unfold commands plan last
  apply combine_ok
  · unfold cal middle
    apply combine_ok
    · unfold initial
      exact combine_ok z (fun i _ => s.visit_test p (Nat.zero_le _) (.inl i))
    exact fun i _ => s.visit_test p (Nat.zero_le _) (.inr (.inl i))
  intro i e
  have d := Nat.le_of_lt_succ (List.mem_range.mp e)
  exact combine_ok (s.visit_test p d (idle _ _))
    (fun j _ => s.visit_test p d (chooseOp w r i j))
end Tool

variable {r : Policy X} {u v : Wire}
def Real (n : ℕ) (r : Policy X) := ∃ f g : ℕ → X,
    ∀ i k, i < 2*n → k ≤ n → r k (f i) (g (i+k))

def Periodic (n : ℕ) (r : Policy X) := ∃ f : ℕ → X,
    (∀ i, f (i+2*n) = f i) ∧ ∀ i k, r k (f i) (f (i+k))

theorem tail_spec {m : Dial} (e : m ∈ last B r n) :
    m=home ∨ ∃ k x y, k ≤ n ∧ m=cmp B k x y ∧ ¬r k x y := by
  classical
  obtain ⟨k,p,h⟩ := List.mem_flatMap.mp e
  rcases List.mem_append.mp h with a|b
  · exact .inl (List.mem_singleton.mp a)
  obtain ⟨⟨x,y⟩,_,z⟩ := List.mem_flatMap.mp b
  rw [List.mem_singleton.mp z]
  by_cases q : r k x y
  · simp only [chooseOp,if_pos q]; exact .inl rfl
  simp only [chooseOp,if_neg q]
  exact .inr ⟨_,_,_,Nat.le_of_lt_succ (List.mem_range.mp p),rfl,q⟩

theorem tour_real (e : Tour B (span w n) (commands B r n) u v) : Real n r := by
  classical
  have ok : ∀ m ∈ last B r n, Compare B n m := by
    intro m p
    rcases tail_spec p with h|⟨k,x,y,d,q,_⟩
    · exact .inl h
    exact .inr ⟨k,x,y,d,q⟩
  have a (i) : rotate w i ∈ initial w :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,listed _,List.mem_singleton_self _⟩)
  have b (i) : tune B i ∈ middle B := List.mem_flatMap.mpr ⟨i,listed _,List.mem_singleton_self _⟩
  have d : ∀ m ∈ middle B, m.d=0 := by
    intro m h
    obtain ⟨i,_,p⟩ := List.mem_flatMap.mp h
    rw [List.mem_singleton.mp p]
    rcases i with ⟨i,x⟩|⟨i,x⟩ <;> rfl
  obtain ⟨f,g,l⟩ := readall e a b d ok
  refine ⟨f,g,fun i k le q => ?_⟩
  by_contra c
  apply l k (f i) (g (i+k)) q _ i le ⟨rfl,rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨k,List.mem_range.mpr (by omega),List.mem_append_right _ ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨(f i,g (i+k)),listed _,?_⟩
  simp only [chooseOp,if_neg c]
  exact List.mem_singleton_self _

theorem commands_live (B : Book X w) (p : 0 < n) (q : Periodic n r) :
    ∃ f : ℤ → X, Live (cycle w n) (castWord B f) ∧
      ∀ m ∈ commands B r n, Bit (showAt (castWord B f) m) := by
  obtain ⟨z,u,h⟩ := q
  let f := circular (2*n) z
  refine ⟨f,cast_live B (by omega : 0 < 2*n) (circular_rep _ _),?_⟩
  intro m t
  rcases List.mem_append.mp t with l|r'
  · rcases List.mem_append.mp l with y|y
    · rcases List.mem_append.mp y with s|s
      · rw [List.mem_singleton.mp s]; exact plain _ (home_ok _) rfl
      obtain ⟨i,_,k⟩ := List.mem_flatMap.mp s
      rw [List.mem_singleton.mp k]
      apply plain f (rotation_ok B i)
      unfold rotate; split <;> rfl
    obtain ⟨i,_,k⟩ := List.mem_flatMap.mp y
    rw [List.mem_singleton.mp k]
    apply plain f (tune_ok B i)
    rcases i with ⟨i,x⟩|⟨i,x⟩ <;> rfl
  rcases tail_spec r' with rfl|⟨k,x,y,_,rfl,l⟩
  · exact plain _ (home_ok _) rfl
  refine permit B k x y ?_
  rintro i ⟨rfl,rfl⟩
  apply l
  change r k (z _) (circular _ z _)
  rw [circular_add (by omega) u i k]
  exact h _ _

end EVC.Duo

/-
7. A complete program and amplification

The program has a plain parallel bypass. An intended solution uses all even turns.
If the tests cannot be satisfied each copy pays for at least one fault per window.
Repeat enough copies and choose the path length to contradict the available budget.
-/

namespace EVC.Charge
variable {P : Plant} {D H C M K T h R : ℕ} {S W : Prop} {u v e : Wire}

def copies (P : Plant) (R : ℕ) := front P P (R-1)

theorem copies_one (P : Plant) : copies P 1=P := rfl

theorem copies_more (P : Plant) (p : 0 < R) : copies P (R+1) = Plant.join P (copies P R) := by
  cases R with
  | zero => omega
  | succ => rfl

theorem copies_sz (a : Sized h P) (b : 0 < R) : Sized h (copies P R) := by
  refine line_ind (motive:=fun r => Sized h (copies P r)) a ?_ b
  intro n p q; rw [copies_more _ p]; exact ⟨a,q⟩

structure Demand (P : Plant) (K h D H C M : ℕ) (S W : Prop) : Prop where
  sz : Sized h P
  pos : 0 < D
  strict : Conserves (test K P)
  fee : ∀ ⦃T u v e⦄, Run (test K P) T u v e → ¬ S →
    (T:ℤ) ≤ M*invoice D H C T u e
  send : W → ∃ T, 0 < T ∧ 2 ∣ T ∧ Works h T P D H C (beacon 2 0) (beacon 2 0)

theorem Demand.many (a : Demand P K h D H C M S W) (p : 0 < R) (n : ¬ S)
    (r : Run (test K (copies P R)) T u v e) :
    total T u = total T v ∧ (R:ℤ)*T ≤ M * invoice D (R*(H:ℤ)) (R*(C:ℤ)) T u e := by
  induction R generalizing u e with
  | zero => omega
  | succ k ih =>
    by_cases f : k=0
    · subst k; simp only [copies_one,Nat.zero_add,Nat.cast_one,one_mul] at *
      exact ⟨a.strict.same r,a.fee r n⟩
    rw [copies_more _ (by omega : 0 < k)] at r
    obtain ⟨b,x,y,z,j,rfl⟩ := seq_iff.mp r
    have i := a.fee z n
    have l := a.strict.same z
    obtain ⟨d,q⟩ := ih (by omega) j
    refine ⟨l.trans d,?_⟩
    have k0 := add_le_add i q
    unfold invoice at k0 ⊢
    rw [← l] at k0
    rw [plus,Nat.cast_add,Nat.cast_one]
    linear_combination k0

theorem Works.many {D H C : ℤ} (w : Works h T P D H C u u) (p : 0 < R) :
    Works h T (copies P R) D (R*H) (R*C) u u := by
  induction R with
  | zero => omega
  | succ k ih =>
    by_cases f : k=0
    · subst k; simpa [copies_one] using w
    rw [copies_more _ (by omega : 0 < k),Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,
      add_comm ((k:ℤ)*H),add_comm ((k:ℤ)*C)]
    exact w.serial (ih (by omega))

end EVC.Charge

namespace EVC.Duo.Tool
open EVC.Charge
variable {X : Type} [Fintype X] {w n K : ℕ} {B : Book X w}

noncomputable def waitTime (s : Tool K B) (n : ℕ) (r : Policy X) :=
  costTime (span w n) (s.plan n r).time (2*cycle w n)

theorem require (s : Tool K B) (p : 0 < n) (r : Policy X) :
    Demand (s.plan n r).complete K (gauge w) s.denom (s.denom*(s.plan n r).bare)
      (s.plan n r).fee (s.waitTime n r) (Real n r) (Periodic n r) := by
  have m := s.plan_test p r
  have x : 2 ≤ (s.denom:ℤ) := by simpa [denom,scale] using s.big
  have l := Tested.challenge m x (S:=Real n r) (fun _ _ t => tour_real t)
  refine ⟨⟨m.sz,size_line _ m.pos⟩,by omega,l.real,?_,?_⟩
  · intro T u v e k no
    rw [Nat.cast_mul]
    exact (l.price k).bad (s.waitTime n r) (fun z g => no (g le_rfl))
  intro q
  obtain ⟨f,h,t⟩ := commands_live B p q
  obtain ⟨u,g,y,e⟩ := backfill h
  refine ⟨_,h.pos,dvd_trans (show 2 ∣ F w by unfold F; omega) h.mult,?_⟩
  rw [Nat.cast_mul]
  exact Tested.allow m _ h (plain _ (home_ok B) rfl) t g y e

end EVC.Duo.Tool

namespace EVC.Charge
variable {P : Plant} {D H C M K T h R : ℕ} {S W : Prop} {u v e : Wire}

def times (D M : ℕ) := 2*D*(6*M+1)
def ideal (H C M : ℕ) := (6*M+1)*(H+2*C)
def half (D H C M : ℕ) := (ideal H C M+5)*(times D M * H+1)

theorem times_pos (p : 0 < D) (M : ℕ) : 0 < times D M :=
  Nat.mul_pos (by omega) (by omega)

theorem enough (D H C M : ℕ) : ideal H C M + 4 < half D H C M :=
  lt_of_lt_of_le (by omega : ideal H C M + 4 < ideal H C M+5)
    (Nat.le_mul_of_pos_right _ (by omega))

theorem deficit {A B t i q : ℤ} (ht : 0 ≤ t) (hq : 0 < q) (p : 0 ≤ B)
    (g : B*(A+4) ≤ q) (walk : (q-(A+4))*t ≤ 2*q*i) :
    B*(t-2*i) ≤ t := by
  apply le_of_mul_le_mul_left _ hq
  linear_combination B * walk + t * g

theorem overdraft {A R D H C M T i u : ℤ} (p : 1 ≤ D) (t : 0 < T) (m : 0 ≤ M)
    (many : R = 2*D*(6*M+1)) (amt : A=(6*M+1)*(H+2*C))
    (loss : R*H*(T-2*i) ≤ T) (budget : u ≤ (A+4)*T)
    (fee : R*T ≤ M*(D*u-R*H*i-R*C*T)) : False := by
  have h : 2*(D*u-R*H*i-R*C*T) ≤ 9*D*T := by
    subst R A
    linear_combination loss + 2*D * budget + T * p
  have k : 9*M*D*T < 2*R*T := by
    have d : 0 < D := by omega
    rw [many]
    have z := mul_pos d t
    have e := mul_nonneg m z.le
    linarith only [z,e]
  have r := Int.mul_le_mul_of_nonneg_left h m
  linarith only [r,k,fee]

theorem Demand.lower (a : Demand P K h D H C M S W)
    (r : Run (test K (copies P (times D M))) T u v e)
    (budget : total T e ≤ ((ideal H C M:ℤ)+4)*T)
    (walk : ((half D H C M:ℤ)-(ideal H C M+4:ℤ))*T ≤
      2*(half D H C M:ℤ)*total T v) : S := by
  by_contra n
  obtain ⟨same,fee⟩ := a.many (times_pos a.pos M) n r
  rw [invoice,same] at fee
  have p := a.pos
  have hp := enough D H C M
  have s : ((times D M:ℤ)*H)*(ideal H C M+4:ℤ) ≤ half D H C M := by
    rw [mul_comm,half,Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_mul]
    exact Int.mul_le_mul (by omega) (by omega) (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (by omega)
  have loss := deficit (A:=(ideal H C M:ℤ)) (Int.natCast_nonneg T) (by omega)
    (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) s walk
  exact overdraft (by omega) (by have := r.pos; omega) (by omega)
    (by unfold times; push_cast; rfl) (by unfold ideal; push_cast; rfl)
    loss budget fee

theorem Demand.upper (a : Demand P K h D H C M S W) (y : W) :
    ∃ T, 0 < T ∧ Plan h T (copies P (times D M)) (beacon 2 0) (beacon 2 0)
      (ideal H C M * (T:ℤ)) := by
  obtain ⟨T,p,b,q⟩ := a.send y
  obtain ⟨e,r,f⟩ := q.many (times_pos a.pos M)
  have c := exact_total (beacon_exact (by decide : 0 < 2) 0) (beacon_rep 0 b)
  have eq : e = (ideal H C M:ℤ)*T := by
    apply mul_left_cancel₀ (show (D:ℤ) ≠ 0 by have := a.pos; omega)
    unfold times at f
    unfold ideal
    push_cast at f c ⊢
    linear_combination f + (D*H*(6*M+1):ℤ)*c
  exact ⟨T,p,eq ▸ r⟩
end EVC.Charge

/-
8. Physical realization

First justify the marker block condition. Then implement local motions by
bijections, including responses to all attacks internal to a piece.
-/

namespace EVC.Delay
open OMA.S_arxiv_2504_04897 Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {F : Set (Finset V)}
  {U W A B D : Finset V} {n m : ℕ} {l r : V}

structure Marker (G : SimpleGraph V) (n : ℕ) (D : Finset V) where
  left : Finset V
  right : Finset V
  x : V
  y : V
  edge : G.Adj x y
  parts : Branch left right D x y
  a : Link G left x y
  b : Link G right x y
  tl : Tower G n left
  tr : Tower G n right

def Covered (G : SimpleGraph V) (F : Set (Finset V)) : Prop :=
  ∀ U ∈ F, G.IsVertexCover (U : Set V)

theorem Marker.guards (p : Marker G n D) (h : Closed G F) (v : Covered G F)
    (hu : U ∈ F) :
    base (n+1) ≤ mass D U ∧ (mass D U = base (n+1) →
      p.x ∈ U ∧ p.y ∈ U ∧ mass p.left U = base n ∧ mass p.right U = base n) := by
  have f := fork_min p.parts p.a p.b (p.tl.lower h) (p.tr.lower h) h hu
  exact ⟨f.1,fun e => f.2 e (v U hu p.edge)⟩

theorem Marker.child (p : Marker G n D) (h : Closed G F) (v : Covered G F)
    (hu : U ∈ F) (eq : mass D U = base (n+1)) (s : Lasts G F D m U) :
    Lasts G F p.left m U := by
  induction m generalizing U with
  | zero => trivial
  | succ m ih =>
    intro x y e
    obtain ⟨W,w,d,b,t⟩ := s x y e
    have c := b.trans eq
    have st := ((p.guards h v hu).2 eq).2.2.1
    have en := ((p.guards h v w).2 c).2.2.1
    exact ⟨W,w,d,en.trans st.symm,ih w c t⟩

theorem Marker.must (p : Marker G n D) (h : Closed G F) (v : Covered G F)
    (hu : U ∈ F) (eq : mass D U = base (n+1)) : ¬Lasts G F D (n+1) U := by
  obtain ⟨a,ha,e⟩ := p.a.left
  have outside : p.x ∉ p.left := fun he => p.parts.lout (mem_union_left _ he)
  exact fun s => p.tl.deadline h ⟨a,ha,p.x,outside,e⟩ hu
    (((p.guards h v hu).2 eq).2.2.1) (p.child h v hu eq s)

end EVC.Delay

namespace EVC.Delay
open OMA.S_arxiv_2504_04897 Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {F : Set (Finset V)}
  {U W A B D C : Finset V} {k n r d : ℕ}

theorem no_increase {m : U ≃ W}
    (closed : ∀ ⦃x y⦄, x ∉ D → y ∈ D → Sends m x y → Sends m y x) :
    mass D W ≤ mass D U := by
  let f : ↥(W ∩ D) → ↥(U ∩ D) := fun v =>
    let z : W := ⟨v.val,(mem_inter.mp v.property).1⟩
    let i := (mem_inter.mp v.property).2
    if h : (m.symm z).val ∈ D then ⟨(m.symm z).val,mem_inter.mpr ⟨(m.symm z).property,h⟩⟩
    else ⟨z.val,mem_inter.mpr ⟨(closed h i ⟨m.symm z,rfl,
      congrArg Subtype.val (m.apply_symm_apply z)⟩).src,i⟩⟩
  have desc (v : ↥(W ∩ D)) :
      Sends m (f v).val v.val ∨ ((f v).val = v.val ∧ ∃ t ∉ D, Sends m t v.val ∧ Sends m v.val t) := by
    dsimp only [f]
    split
    · let z : W := ⟨v.val,(mem_inter.mp v.property).1⟩
      exact Or.inl ⟨m.symm z,rfl,congrArg Subtype.val (m.apply_symm_apply z)⟩
    · rename_i h
      let z : W := ⟨v.val,(mem_inter.mp v.property).1⟩
      have u : Sends m (m.symm z) v.val := ⟨_,rfl,congrArg Subtype.val (m.apply_symm_apply z)⟩
      exact Or.inr ⟨rfl,_,h,u,closed h (mem_inter.mp v.property).2 u⟩
  apply Finset.card_le_card_of_injective (f := f)
  intro z w hz
  have e := congrArg Subtype.val hz
  rcases desc z with a | ⟨a,t,nt,_,b⟩ <;> rcases desc w with c | ⟨c,s,ns,_,d⟩
  · exact Subtype.ext (a.uniq (e.symm ▸ c))
  · rw [e,c] at a
    exact False.elim (ns (a.uniq d ▸ (mem_inter.mp z.property).2))
  · rw [←e,a] at c
    exact False.elim (nt (c.uniq b ▸ (mem_inter.mp w.property).2))
  · exact Subtype.ext (a.symm.trans (e.trans c))

inductive Rim (G : SimpleGraph V) (F : Set (Finset V)) (C : Finset V) (d : ℕ) :
    ℕ → Finset V → ℕ → Prop where
  | center (lo : ∀ U ∈ F, d ≤ mass C U) : Rim G F C d 0 C d
  | grow {D L : Finset V} {k n r : ℕ} (q : Rim G F C d n D k)
      (sep : Disjoint D L) (b : Bound G F L r)
      (edge : ∀ ⦃x y⦄, x ∈ D → y ∉ D → G.Adj x y → y ∈ L) :
      Rim G F C d (n+1) (D ∪ L) (k+r)

theorem Rim.lower (q : Rim G F C d n D k) (u : U ∈ F) : k ≤ mass D U := by
  induction q with
  | center lo => exact lo _ u
  | grow _ sep b _ ih =>
    rw [union_mass sep]
    exact Nat.add_le_add ih (b _ u).1

theorem Rim.core (q : Rim G F C d n D k) (u : U ∈ F) (t : mass D U = k) :
    mass C U = d := by
  induction q with
  | center => exact t
  | grow q sep b _ ih =>
    rw [union_mass sep] at t
    have h := q.lower u
    have l := (b U u).1
    exact ih (by omega)

theorem Rim.safe (q : Rim G F C d n D k) (h : Closed G F) (u : U ∈ F)
    (eq : mass D U = k) : Lasts G F C n U := by
  induction q generalizing U with
  | center => trivial
  | @grow D L k n r q sep b edge ih =>
    intro x y e
    obtain ⟨W,w,a⟩ := h U u x y e
    obtain ⟨m,ok,_⟩ := defense_arcs a
    rw [union_mass sep] at eq
    have lo := q.lower u
    have lb := (b _ u).1
    have z : mass D W ≤ mass D U := by
      apply no_increase (m := m)
      intro i j oi dj s
      have t := edge dj oi (s.adj ok (by rintro rfl; contradiction)).symm
      exact (b _ u).2 (by omega) W w m ok t (Finset.disjoint_left.mp sep dj) s
    have lw := q.lower w
    exact ⟨W,w,a,(q.core w (by omega)).trans (q.core u (by omega)).symm,ih w (by omega)⟩

theorem Marker.block (p : Marker G n C) (h : Closed G F) (v : Covered G F)
    (q : Rim G F C (base (n+1)) (n+1) D k) (u : U ∈ F) : k < mass D U := by
  apply lt_of_le_of_ne (q.lower u)
  intro e
  exact p.must h v u (q.core u e.symm) (q.safe h u e.symm)

end EVC.Delay

/-
Represent moves by sums of unit transfers with prescribed source and target
multiplicities. Matching transfers at common terminals gives a global move.
-/

namespace EVC.Transport
open Finset OMA.S_arxiv_2504_04897
abbrev Load (V : Type) := V → ℤ
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {x y i j a b : V} {p q u v : Load V}

def dot (i : V) : Load V := fun j => if i = j then 1 else 0

inductive Ship (G : SimpleGraph V) : Load V → Load V → Prop where
  | empty : Ship G 0 0
  | one (x y : V) (s : x = y ∨ G.Adj x y) : Ship G (dot x) (dot y)
  | add {p q u v : Load V} (first : Ship G p q) (second : Ship G u v) :
      Ship G (p+u) (q+v)

theorem Ship.stay (x : V) : Ship G (dot x) (dot x) := .one x x (.inl rfl)
theorem Ship.link (e : G.Adj x y) : Ship G (dot x) (dot y) := .one x y (.inr e)

theorem Ship.cast {p' q' : Load V} (h : Ship G p q) (a : p = p') (b : q = q') :
    Ship G p' q' := a ▸ b ▸ h

theorem Ship.hold (h : Ship G p q) : Ship G p p := by
  induction h with
  | empty => exact .empty
  | one x => exact .stay x
  | add _ _ s t => exact s.add t

theorem Ship.rev (h : Ship G p q) : Ship G q p := by
  induction h with
  | empty => exact .empty
  | one x y e => exact .one _ _ (e.imp Eq.symm SimpleGraph.Adj.symm)
  | add _ _ i j => exact i.add j

theorem Ship.nonneg (h : Ship G p q) : ∀ i, 0 ≤ p i ∧ 0 ≤ q i := by
  induction h with
  | empty => simp
  | one x y e => intro; simp [dot]; split_ifs <;> omega
  | add _ _ i j =>
    intro k
    exact ⟨add_nonneg (i k).1 (j k).1,add_nonneg (i k).2 (j k).2⟩

theorem Ship.same [Fintype V] (h : Ship G p q) : ∑ i,p i = ∑ i,q i := by
  induction h with
  | empty => rfl
  | one x y e => simp [dot]
  | add _ _ i j => simp only [Pi.add_apply,sum_add_distrib,i,j]

def atMost (p : Load V) := ∀ i, p i ≤ 1
def occ (U : Finset V) : Load V := fun i => if i ∈ U then 1 else 0

theorem occ_le (U : Finset V) : atMost (occ U) := by
  intro i
  unfold occ
  split <;> omega


structure Match (G : SimpleGraph V) (p q : Load V) (R : V → V → Prop) : Prop where
  src : ∀ i, (∃ j, R i j) ↔ 0 < p i
  dst : ∀ j, (∃ i, R i j) ↔ 0 < q j
  srcUni : ∀ ⦃i j k⦄, R i j → R i k → j = k
  dstUni : ∀ ⦃i j k⦄, R i j → R k j → i = k
  leg : ∀ ⦃i j⦄, R i j → i = j ∨ G.Adj i j

theorem single (e : x = y ∨ G.Adj x y) :
    Match G (dot x) (dot y) (fun a b => a = x ∧ b = y) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i; by_cases a : x = i <;> simp [dot,a,Ne.symm]
    · intro j; by_cases a : y = j <;> simp [dot,a,Ne.symm]
    · exact fun _ _ _ h k => h.2.trans k.2.symm
    · exact fun _ _ _ h k => h.1.trans k.1.symm
    · exact fun _ _ h => h.1.symm ▸ h.2.symm ▸ e

theorem merge {R S : V → V → Prop} (r : Match G p q R) (s : Match G u v S)
    (a : Ship G p q) (b : Ship G u v) (hp : atMost (p+u)) (hq : atMost (q+v)) :
    Match G (p+u) (q+v) (fun i j => R i j ∨ S i j) := by
    have h (i : V) := (a.nonneg i).1
    have hh (i : V) := (a.nonneg i).2
    have k (i : V) := (b.nonneg i).1
    have kk (i : V) := (b.nonneg i).2
    have x (i : V) : p i + u i ≤ 1 := hp i
    have y (i : V) : q i + v i ≤ 1 := hq i
    have ne {i j l} (a : R i j) (b : S i l) : False := by
      have t := (r.src i).mp ⟨_,a⟩
      have z := (s.src i).mp ⟨_,b⟩
      specialize x i; omega
    have nu {i j l} (a : R i j) (b : S l j) : False := by
      have t := (r.dst j).mp ⟨_,a⟩
      have z := (s.dst j).mp ⟨_,b⟩
      specialize y j; omega
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i
      rw [exists_or,r.src,s.src,Pi.add_apply]
      specialize h i; specialize k i; omega
    · intro i
      rw [exists_or,r.dst,s.dst,Pi.add_apply]
      specialize hh i; specialize kk i; omega
    · rintro i j l (m|m) (n|n)
      · exact r.srcUni m n
      · exact (ne m n).elim
      · exact (ne n m).elim
      · exact s.srcUni m n
    · rintro i j l (m|m) (n|n)
      · exact r.dstUni m n
      · exact (nu m n).elim
      · exact (nu n m).elim
      · exact s.dstUni m n
    · exact fun _ _ t => t.elim (fun z => r.leg z) (fun z => s.leg z)

theorem Ship.matching (h : Ship G p q) (hp : atMost p) (hq : atMost q) :
    ∃ R, Match G p q R := by
  induction h with
  | empty => exact ⟨fun _ _ => False,by constructor <;> simp⟩
  | one x y e => exact ⟨_,single e⟩
  | @add p q u v a b ih jh =>
    have h (i : V) := (a.nonneg i).1
    have hh (i : V) := (a.nonneg i).2
    have k (i : V) := (b.nonneg i).1
    have kk (i : V) := (b.nonneg i).2
    have x (i : V) : p i + u i ≤ 1 := hp i
    have y (i : V) : q i + v i ≤ 1 := hq i
    obtain ⟨R,r⟩ := ih (fun i => by specialize x i; specialize k i; omega)
      (fun i => by specialize y i; specialize kk i; omega)
    obtain ⟨S,s⟩ := jh (fun i => by specialize x i; specialize h i; omega)
      (fun i => by specialize y i; specialize hh i; omega)
    exact ⟨_,merge r s a b hp hq⟩

theorem Match.to_game {R : V → V → Prop} {U W : Finset V}
    (r : Match G (occ U) (occ W) R) (e : R x y) : defense G U W x y := by
  have hs (i : V) : (∃ j, R i j) ↔ i ∈ U := by
    rw [r.src,occ]
    by_cases h : i ∈ U <;> simp [h]
  have hd (j : V) : (∃ i, R i j) ↔ j ∈ W := by
    rw [r.dst,occ]
    by_cases h : j ∈ W <;> simp [h]
  have ex (i : ↥U) : ∃ j : ↥W, R i j := by
    obtain ⟨j,h⟩ := (hs _).mpr i.property
    exact ⟨⟨j,(hd _).mp ⟨_,h⟩⟩,h⟩
  choose f hf using ex
  have inj : Function.Injective f := by
    intro i j eq
    have w := hf i
    rw [eq] at w
    exact Subtype.ext (r.dstUni w (hf j))
  have sur : Function.Surjective f := by
    intro j
    obtain ⟨i,w⟩ := (hd _).mpr j.property
    let z : U := ⟨i,(hs _).mp ⟨_,w⟩⟩
    exact ⟨z,Subtype.ext (r.srcUni (hf z) w)⟩
  let z : U := ⟨x,(hs _).mp ⟨_,e⟩⟩
  refine ⟨Equiv.ofBijective f ⟨inj,sur⟩,fun i => ?_,z,Or.inl ⟨rfl,?_⟩⟩
  · exact (r.leg (hf i)).imp Eq.symm id
  · exact r.srcUni (hf z) e

theorem answer {U W : Finset V} (e : G.Adj x y)
    (h : Ship G (occ U - dot x) (occ W - dot y)) : defense G U W x y := by
  have hp : atMost (dot x + (occ U - dot x)) := by rw [add_sub_cancel]; exact occ_le _
  have hq : atMost (dot y + (occ W - dot y)) := by rw [add_sub_cancel]; exact occ_le _
  have up (i : V) : occ U i - dot x i ≤ 1 :=
    le_trans (sub_le_self _ ((Ship.link e).nonneg i).1) (occ_le _ i)
  have uq (i : V) : occ W i - dot y i ≤ 1 :=
    le_trans (sub_le_self _ ((Ship.link e).nonneg i).2) (occ_le _ i)
  obtain ⟨R,r⟩ := h.matching up uq
  have f := merge (single (Or.inr e)) r (.link e) h hp hq
  rw [add_sub_cancel,add_sub_cancel] at f
  exact f.to_game (Or.inl ⟨rfl,rfl⟩)

end EVC.Transport

namespace EVC.Transport
open Finset OMA.S_arxiv_2504_04897 EVC.Delay
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {x y a b : V} {D : Finset V} {p q : Load V}

def Fit (D : Finset V) (n : ℕ) (p : Load V) :=
  (∀ i, 0 ≤ p i ∧ p i ≤ occ D i) ∧ (∑ i,p i) = n

theorem Fit.absent {k} (h : Fit D k p) (a : x ∉ D) : p x = 0 := by
  have e := h.1 x
  simp only [occ,if_neg a] at e
  omega

theorem Fit.join {A B : Finset V} {m n} (f : Fit A m p) (g : Fit B n q) (sep : Disjoint A B) :
    Fit (A ∪ B) (m+n) (p+q) := by
  constructor
  · intro i
    obtain ⟨l,u⟩ := f.1 i
    obtain ⟨s,t⟩ := g.1 i
    refine ⟨add_nonneg l s,?_⟩
    have h : i ∈ A → i ∉ B := fun h => Finset.disjoint_left.mp sep h
    rw [Pi.add_apply]
    by_cases ha : i ∈ A
    · have hb := h ha
      simp [occ,ha,hb] at u t ⊢; omega
    · by_cases hb : i ∈ B <;> simp [occ,ha,hb] at u t ⊢ <;> omega
  · simp only [Pi.add_apply,sum_add_distrib,f.2,g.2,Nat.cast_add]

theorem fit_dot (x : V) : Fit {x} 1 (dot x) := by
  constructor
  · intro i
    by_cases h : i = x
    · subst i; simp [dot,occ]
    · simp [dot,occ,h,Ne.symm h]
  · simp [dot]

structure Modes (V : Type) where
  low : ℕ → Load V → Prop
  high : Load V → Prop

structure Depot (G : SimpleGraph V) (D : Finset V) (r : Bool → V) (d : ℕ)
    (T : Modes V) : Prop where
  ends : ∀ i, r i ∈ D
  start : ∃ p, T.low d p
  fit : ∀ ⦃k p⦄, T.low k p → Fit D (base d) p
  more : ∀ ⦃p⦄, T.high p → Fit D (base d+1) p
  down : ∀ ⦃k p⦄, T.low k p → T.low 0 p
  fade : ∀ ⦃k p⦄, T.low k p → T.low (k-1) p
  top : ∀ ⦃k p⦄, T.low (k+1) p → ∀ i, p (r i) = 1
  cap : ∀ ⦃p⦄, T.high p → ∀ i, p (r i) = 1
  idle : ∀ ⦃k p⦄, T.low k p → ∃ q, T.low d q ∧ Ship G p q
  enter : ∀ ⦃k p⦄, T.low k p → ∀ i, ∃ q, T.high q ∧ Ship G p (q - dot (r i))
  leave : ∀ ⦃p⦄, T.high p → ∀ i, ∃ q, T.low d q ∧ Ship G (p - dot (r i)) q
  pass : ∀ ⦃p⦄, T.high p → ∀ i, ∃ q, T.high q ∧ Ship G (p-dot (r i)) (q-dot (r (!i)))
  rush : ∀ ⦃k p⦄, T.low k p → ∀ ⦃x y⦄, x ∈ D → y ∈ D → G.Adj x y → p y = 0 →
    (0 < k ∨ ¬ G.Adj (r false) (r true)) →
    ∃ q, T.low (k-1) q ∧ Ship G (p-dot x) (q-dot y)
  load : ∀ ⦃k p⦄, T.low k p → ∀ ⦃x y⦄, x ∈ D → y ∈ D → G.Adj x y → p y = 0 →
    0 < k → (2 ≤ k ∨ G.Adj (r false) (r true)) →
    ∀ i, ∃ q, T.high q ∧ Ship G (p-dot x) (q-dot y-dot (r i))
  serve : ∀ ⦃p⦄, T.high p → ∀ ⦃x y⦄, x ∈ D → y ∈ D → G.Adj x y → p y = 0 →
    ∃ q, T.high q ∧ Ship G (p-dot x) (q-dot y)

def singletonMode (x : V) : Modes V :=
  ⟨fun k p => k = 0 ∧ p = 0,fun p => p = dot x⟩

theorem oneDepot (G : SimpleGraph V) (x : V) :
    Depot G {x} (fun _ => x) 0 (singletonMode x) := by
  refine ⟨by simp,⟨0,rfl,rfl⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro k p ⟨rfl,rfl⟩; simp [Fit,occ,base]; intro i; split <;> omega
  · rintro p rfl; exact fit_dot x
  · rintro k p ⟨_,rfl⟩; exact ⟨rfl,rfl⟩
  · rintro k p ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩
  · rintro k p ⟨h,_⟩; contradiction
  · rintro p rfl; simp [dot]
  · rintro k p ⟨rfl,rfl⟩; exact ⟨_,⟨rfl,rfl⟩,.empty⟩
  · rintro k p ⟨rfl,rfl⟩ i; exact ⟨_,rfl,by rw [sub_self]; exact .empty⟩
  · rintro p rfl i; exact ⟨_,⟨rfl,rfl⟩,by rw [sub_self]; exact .empty⟩
  · rintro p rfl i; exact ⟨_,rfl,by rw [sub_self]; exact .empty⟩
  all_goals
    intro a b
    simp only [mem_singleton]
    intros
    subst_vars
    exfalso
    exact G.irrefl (by assumption)

end EVC.Transport

/-
A pair of corresponding empty internal vertices in the two trees of a tower
can be balanced by occupied leaves. Track the depth of this defect under attacks.
-/

namespace EVC.Transport
open Finset OMA.S_arxiv_2504_04897 EVC.Delay
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {r : Bool → V} {D : Finset V}
 {k d : ℕ} {i j : Bool} {p q u : Load V} {M : Bool → Modes V}

def roots (r : Bool → V) := dot (r false) + dot (r true)

theorem roots_eq (r : Bool → V) (j : Bool) :
    roots r = dot (r j) + dot (r (!j)) := by
  cases j <;> simp [roots,add_comm]

def double (r : Bool → V) (M : Bool → Modes V) : Modes V where
  low k u := (∃ i p q, (M i).low (k-1) p ∧ (M (!i)).low (k-1) q ∧ u = roots r + (p+q)) ∨
    (k = 0 ∧ ∃ i p q, (M i).high p ∧ (M (!i)).high q ∧ u = p+q)
  high u := ∃ i p q, (M i).high p ∧ (M (!i)).low 0 q ∧ u = roots r + (p+q)

theorem orientL (h : (double r M).low k u) (j : Bool) :
    (∃ p q, (M j).low (k-1) p ∧ (M (!j)).low (k-1) q ∧ u = roots r + (p+q)) ∨
    (k = 0 ∧ ∃ p q, (M j).high p ∧ (M (!j)).high q ∧ u = p+q) := by
  have sw (i j : Bool) : i = j ∨ i = !j := by cases i <;> cases j <;> decide
  rcases h with ⟨i,p,q,a,b,e⟩ | ⟨rfl,i,p,q,a,b,e⟩
  · rcases sw i j with rfl | rfl
    · exact .inl ⟨p,q,a,b,e⟩
    · simp only [Bool.not_not] at b
      exact .inl ⟨q,p,b,a,by rw [e,add_comm p]⟩
  · rcases sw i j with rfl | rfl
    · exact .inr ⟨rfl,p,q,a,b,e⟩
    · simp only [Bool.not_not] at b
      exact .inr ⟨rfl,q,p,b,a,by rw [e,add_comm p]⟩

theorem orientH (h : (double r M).high u) (j : Bool) :
    ∃ p q, ((M j).high p ∧ (M (!j)).low 0 q ∨ (M j).low 0 p ∧ (M (!j)).high q) ∧
      u = roots r + (p+q) := by
  obtain ⟨i,p,q,a,b,e⟩ := h
  rcases show i = j ∨ i = !j by cases i <;> cases j <;> decide with rfl | rfl
  · exact ⟨p,q,.inl ⟨a,b⟩,e⟩
  · simp only [Bool.not_not] at b
    exact ⟨q,p,.inr ⟨b,a⟩,by rw [e,add_comm p]⟩

variable [Fintype V]

structure Twins (G : SimpleGraph V) (D : Finset V) (r : Bool → V) (d : ℕ) where
  A : Bool → Finset V
  B : Bool → Bool → V
  M : Bool → Modes V
  part : ∀ i, Branch (A i) (A (!i)) D (r false) (r true)
  child : ∀ i, Depot G (A i) (B i) d (M i)
  bare : ∀ i, ¬ G.Adj (B i false) (B i true)
  link : ∀ i j, G.Adj (r j) (B i j)
  classify : ∀ ⦃x y⦄, x ∈ D → y ∈ D → G.Adj x y →
    (∃ i, x ∈ A i ∧ y ∈ A i) ∨
    (∃ i j, x = r j ∧ y = B i j) ∨ (∃ i j, x = B i j ∧ y = r j) ∨
    (∃ j, x = r j ∧ y = r (!j))

namespace Twins
variable (t : Twins G D r d)
def parent := double r t.M

include t in
theorem ends (i : Bool) : r i ∈ D := by
  rw [(t.part false).parts]
  cases i <;> simp

theorem out (i j : Bool) : r j ∉ t.A i := by
  intro h
  have s := mem_union_left (t.A (!i)) h
  cases j
  · exact (t.part i).lout s
  · exact (t.part i).rout s

theorem root_add {a b} (f : Fit (t.A i) a p) (g : Fit (t.A (!i)) b q) :
    Fit D (2+a+b) (roots r+(p+q)) := by
  have h := t.part i
  have s := (fit_dot (r false)).join (fit_dot (r true)) (by simp [h.diff])
  have w : Disjoint ({r false} ∪ {r true} : Finset V) (t.A i ∪ t.A (!i)) := by
    simp [t.out,Finset.disjoint_left]
  have u := s.join (f.join g h.sep) w
  rw [h.parts]
  simpa [roots,Nat.add_assoc] using u

theorem on_root {a b} (f : Fit (t.A i) a p) (g : Fit (t.A (!i)) b q) (j : Bool) :
    (roots r+(p+q)) (r j) = 1 := by
  rw [roots_eq r j]
  have e : r (!j) ≠ r j := by
    cases j
    · exact (t.part i).diff.symm
    · exact (t.part i).diff
  simp [dot,e,f.absent (t.out _ _),g.absent (t.out _ _)]

theorem inside {a y} (f : Fit (t.A (!i)) a q) (h : y ∈ t.A i) (p : Load V) :
    (roots r+(p+q)) y = p y := by
  have e : r false ≠ y := fun v => t.out i false (v.symm ▸ h)
  have w : r true ≠ y := fun v => t.out i true (v.symm ▸ h)
  simp [roots,dot,e,w,f.absent (Finset.disjoint_left.mp (t.part i).sep h)]

theorem fit (h : t.parent.low k u) : Fit D (base (d+1)) u := by
  rcases h with ⟨i,p,q,a,b,rfl⟩ | ⟨_,i,p,q,a,b,rfl⟩
  · simpa [base,two_mul,add_comm,add_assoc,add_left_comm] using
      t.root_add ((t.child i).fit a) ((t.child (!i)).fit b)
  have z := ((t.child i).more a).join ((t.child (!i)).more b) (t.part i).sep
  refine ⟨fun x => ⟨(z.1 x).1,(z.1 x).2.trans ?_⟩,?_⟩
  · have v := (t.part i).sub
    unfold occ
    split
    · rw [if_pos (v (by assumption))]
    · split <;> omega
  · rw [z.2,base]; omega

theorem more (h : t.parent.high u) : Fit D (base (d+1)+1) u := by
  obtain ⟨i,p,q,a,b,rfl⟩ := h
  have z := t.root_add ((t.child i).more a) ((t.child (!i)).fit b)
  rw [show base (d+1)+1 = 2+(base d+1)+base d by rw [base]; omega]
  exact z

theorem cap (h : t.parent.high u) (j : Bool) : u (r j) = 1 := by
  obtain ⟨i,p,q,a,b,rfl⟩ := h
  exact t.on_root ((t.child i).more a) ((t.child (!i)).fit b) j

theorem top (h : t.parent.low (k+1) u) (j : Bool) : u (r j) = 1 := by
  rcases h with ⟨i,p,q,a,b,rfl⟩ | ⟨e,_⟩
  · exact t.on_root ((t.child i).fit a) ((t.child (!i)).fit b) j
  · contradiction

end Twins
end EVC.Transport

namespace EVC.Transport
open OMA.S_arxiv_2504_04897 Finset EVC.Delay
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {p q u v : Load V}
  {x y : V} {t : ℤ}

inductive Turn where
  | rest
  | right
  | left

def after : Turn → ℤ → ℤ
  | .rest, t => t
  | .right,t => t+1
  | .left,t => t-1

abbrev Traffic (V : Type) := ℤ → Load V × Load V

def exits (f : Traffic V) (t : ℤ) : Turn → Load V
  | .rest => 0
  | .right => (f t).1
  | .left => (f (t-1)).2

def entries (f : Traffic V) (t : ℤ) : Turn → Load V
  | .rest => 0
  | .right => (f t).2
  | .left => (f (t-1)).1

def Route (G : SimpleGraph V) (f : Traffic V) (t : ℤ) (a : Turn) (p q : Load V) :=
  Ship G (p-exits f t a) (q-entries f t a)

variable {f g : Traffic V} {a : Turn}

theorem Route.idle (h : Ship G p q) (f : Traffic V) (t : ℤ) : Route G f t .rest p q := by
  simpa [Route,exits,entries] using h

theorem Route.plus (h : Route G f t a p q) (w : Route G g t a u v) :
    Route G (f+g) t a (p+u) (q+v) := by
  have ex : exits (f+g) t a = exits f t a + exits g t a := by
    cases a <;> simp [exits]
  have en : entries (f+g) t a = entries f t a + entries g t a := by
    cases a <;> simp [entries]
  unfold Route at *
  rw [ex,en]
  exact (h.add w).cast (by abel) (by abel)

theorem Route.first (h : Route G f t a (p-dot x) (q-dot y)) (w : Route G g t a u v) :
    Route G (f+g) t a (p+u-dot x) (q+v-dot y) := by
  rw [add_sub_right_comm,add_sub_right_comm q]
  exact h.plus w

theorem Route.second (h : Route G f t a p q) (w : Route G g t a (u-dot x) (v-dot y)) :
    Route G (f+g) t a (p+u-dot x) (q+v-dot y) := by
  rw [add_sub_assoc,add_sub_assoc q]
  exact h.plus w

def Connect (G : SimpleGraph V) (f g : Traffic V) : Prop :=
  ∀ t, Ship G ((f t).1-(g t).1) ((f t).2-(g t).2)

theorem Route.close (h : Route G f t a p q) (s : Connect G f g) : Route G g t a p q := by
  have w : Ship G (exits f t a - exits g t a) (entries f t a - entries g t a) := by
    cases a
    · simp only [exits,entries,sub_self]
      exact .empty
    · exact s t
    · exact (s (t-1)).rev
  exact (Ship.add h w).cast (by abel) (by abel)

variable [Fintype V] {D J A B X Y : Finset V} {n m : ℤ → ℕ}

def Secured (D : Finset V) (p : Load V) := ∀ x ∈ D, p x = 1

structure Panel (G : SimpleGraph V) (D J : Finset V) (n : ℤ → ℕ) (f : Traffic V) where
  ready : ℤ → Load V → Prop
  active : ℤ → Load V → Prop
  inside : J ⊆ D
  start : ∀ t, ∃ p, ready t p
  sub : ∀ ⦃t p⦄, ready t p → active t p
  fit : ∀ ⦃t p⦄, active t p → Fit D (n t) p
  fixed : ∀ ⦃t p⦄, active t p → Secured J p
  go : ∀ ⦃t p⦄, ready t p → ∀ a, ∃ q, ready (after a t) q ∧ Route G f t a p q
  reset : ∀ ⦃t p⦄, active t p → ∃ q, ready t q ∧ Ship G p q
  openAttack : ∀ ⦃t p⦄, ready t p → ∀ ⦃x y⦄, x ∈ D → y ∈ D → G.Adj x y → p y = 0 →
    ∃ q, active t q ∧ Ship G (p-dot x) (q-dot y)
  reply : ∀ ⦃t p⦄, active t p → ∀ ⦃x y⦄, x ∈ D → y ∈ D → G.Adj x y → p y = 0 →
    ∃ a q, active (after a t) q ∧ Route G f t a (p-dot x) (q-dot y)

namespace Panel

def close (P : Panel G D J n f) (s : Connect G f g) (sm : X ⊆ J) :
    Panel G D X n g where
  ready := P.ready
  active := P.active
  inside := sm.trans P.inside
  start := P.start
  sub := P.sub
  fit := P.fit
  fixed := fun _ _ h i j => P.fixed h i (sm j)
  reset := P.reset
  openAttack := P.openAttack
  go := by
    intro t p h a
    obtain ⟨q,e,r⟩ := P.go h a
    exact ⟨q,e,r.close s⟩
  reply := by
    intro t p h i j hi hj e z
    obtain ⟨a,q,m,r⟩ := P.reply h hi hj e z
    exact ⟨a,q,m,r.close s⟩

def together (P : Panel G A X n f) (Q : Panel G B Y m g) (sep : Disjoint A B)
    (boundary : ∀ ⦃x y⦄, x ∈ A → y ∈ B → G.Adj x y → x ∈ X ∧ y ∈ Y) :
    Panel G (A ∪ B) (X ∪ Y) (n+m) (f+g) where
  ready t u := ∃ p q, P.ready t p ∧ Q.ready t q ∧ u = p+q
  active t u := ∃ p q, (P.active t p ∧ Q.ready t q ∨ P.ready t p ∧ Q.active t q) ∧ u = p+q
  inside := union_subset_union P.inside Q.inside
  start := by
    intro t
    obtain ⟨p,h⟩ := P.start t
    obtain ⟨q,w⟩ := Q.start t
    exact ⟨_,p,q,h,w,rfl⟩
  sub := by
    rintro t u ⟨p,q,h,w,rfl⟩
    exact ⟨p,q,.inl ⟨P.sub h,w⟩,rfl⟩
  fit := by
    rintro t u ⟨p,q,e,rfl⟩
    rcases e with ⟨h,w⟩|⟨h,w⟩
    · exact (P.fit h).join (Q.fit (Q.sub w)) sep
    · exact (P.fit (P.sub h)).join (Q.fit w) sep
  fixed := by
    rintro t u ⟨p,q,e,rfl⟩
    have z : P.active t p ∧ Q.active t q :=
      e.elim (fun a => ⟨a.1,Q.sub a.2⟩) (fun a => ⟨P.sub a.1,a.2⟩)
    intro x hx
    rw [Pi.add_apply]
    rcases mem_union.mp hx with h|h
    · rw [P.fixed z.1 _ h,(Q.fit z.2).absent (Finset.disjoint_left.mp sep (P.inside h)),add_zero]
    · rw [Q.fixed z.2 _ h,(P.fit z.1).absent (Finset.disjoint_right.mp sep (Q.inside h)),zero_add]
  go := by
    rintro t u ⟨p,q,h,w,rfl⟩ a
    obtain ⟨p',h',s⟩ := P.go h a
    obtain ⟨q',w',r⟩ := Q.go w a
    exact ⟨_,⟨p',q',h',w',rfl⟩,s.plus r⟩
  reset := by
    rintro t u ⟨p,q,e,rfl⟩
    have z : P.active t p ∧ Q.active t q :=
      e.elim (fun a => ⟨a.1,Q.sub a.2⟩) (fun a => ⟨P.sub a.1,a.2⟩)
    obtain ⟨p',h',s⟩ := P.reset z.1
    obtain ⟨q',w',r⟩ := Q.reset z.2
    exact ⟨_,⟨p',q',h',w',rfl⟩,s.add r⟩
  openAttack := by
    rintro t u ⟨p,q,h,w,rfl⟩ x y hx hy e z
    have a := (P.fit (P.sub h)).1 y
    have b := (Q.fit (Q.sub w)).1 y
    rw [Pi.add_apply] at z
    rcases mem_union.mp hx with i|i <;> rcases mem_union.mp hy with j|j
    · obtain ⟨p',h',s⟩ := P.openAttack h i j e (by omega)
      exact ⟨_,⟨p',q,.inl ⟨h',w⟩,rfl⟩,
        (s.add (Q.reset (Q.sub w)).choose_spec.2.hold).cast (by abel) (by abel)⟩
    · have v := Q.fixed (Q.sub w) _ (boundary i j e).2; omega
    · have v := P.fixed (P.sub h) _ (boundary j i e.symm).1; omega
    · obtain ⟨q',w',s⟩ := Q.openAttack w i j e (by omega)
      exact ⟨_,⟨p,q',.inr ⟨h,w'⟩,rfl⟩,
        (((P.reset (P.sub h)).choose_spec.2.hold).add s).cast (by abel) (by abel)⟩
  reply := by
    rintro t u ⟨p,q,l,rfl⟩ x y hx hy e z
    have m : P.active t p ∧ Q.active t q :=
      l.elim (fun a => ⟨a.1,Q.sub a.2⟩) (fun a => ⟨P.sub a.1,a.2⟩)
    have a := (P.fit m.1).1 y
    have b := (Q.fit m.2).1 y
    rw [Pi.add_apply] at z
    rcases mem_union.mp hx with i|i <;> rcases mem_union.mp hy with j|j
    · rcases l with ⟨h,w⟩|⟨h,w⟩
      · obtain ⟨c,p',h',s⟩ := P.reply h i j e (by omega)
        obtain ⟨q',w',r⟩ := Q.go w c
        exact ⟨c,_,⟨p',q',.inl ⟨h',w'⟩,rfl⟩,s.first r⟩
      · obtain ⟨p',h',s⟩ := P.openAttack h i j e (by omega)
        obtain ⟨q',w',r⟩ := Q.reset w
        exact ⟨.rest,_,⟨p',q',.inl ⟨h',w'⟩,rfl⟩,(Route.idle s f t).first (.idle r _ _)⟩
    · have v := Q.fixed m.2 _ (boundary i j e).2; omega
    · have v := P.fixed m.1 _ (boundary j i e.symm).1; omega
    · rcases l with ⟨h,w⟩|⟨h,w⟩
      · obtain ⟨q',w',s⟩ := Q.openAttack w i j e (by omega)
        obtain ⟨p',h',r⟩ := P.reset h
        exact ⟨.rest,_,⟨p',q',.inr ⟨h',w'⟩,rfl⟩,(Route.idle r f t).second (.idle s _ _)⟩
      · obtain ⟨c,q',w',s⟩ := Q.reply w i j e (by omega)
        obtain ⟨p',h',r⟩ := P.go h c
        exact ⟨c,_,⟨p',q',.inr ⟨h',w'⟩,rfl⟩,r.second s⟩

end Panel
end EVC.Transport

namespace EVC.Transport
open OMA.S_arxiv_2504_04897 Finset EVC.Delay
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {p q : Load V}
  {x y : V} {k : ℕ}

def occupied (p : Load V) := Finset.univ.filter (fun i => p i = 1)

theorem occupied_eq (h : Fit univ k p) : occ (occupied p) = p := by
  funext i
  have e := h.1 i
  simp only [occ,mem_univ,if_true] at e
  simp only [occ,occupied,mem_filter,mem_univ,true_and]
  split <;> omega

theorem occupied_card (h : Fit univ k p) : (occupied p).card = k := by
  have s := h.2
  conv at s =>
    lhs
    arg 2
    ext i
    rw [← congrFun (occupied_eq h) i]
  unfold occ at s; simpa using s

omit [Fintype V] in
theorem exchange {U : Finset V} (e : G.Adj x y) (h : x ∈ U) (j : y ∈ U) :
    defense G U U x y := by
  let i : U := ⟨x,h⟩
  let k : U := ⟨y,j⟩
  refine ⟨Equiv.swap i k,?_,i,.inl ⟨rfl,?_⟩⟩
  · intro l
    by_cases a : l = i
    · rw [a,Equiv.swap_apply_left]; exact .inr e
    by_cases b : l = k
    · rw [b,Equiv.swap_apply_right]; exact .inr e.symm
    rw [Equiv.swap_apply_of_ne_of_ne a b]; exact .inl rfl
  · rw [Equiv.swap_apply_left]

theorem defend (S : Set (Load V)) (ne : S.Nonempty)
    (size : ∀ p ∈ S, Fit univ k p)
    (resp : ∀ p ∈ S, ∀ x y, G.Adj x y → p y = 0 →
      ∃ q ∈ S, Ship G (p-dot x) (q-dot y)) : canGuard G k := by
  have force {p} (hp : p ∈ S) {x y} (e : G.Adj x y) (ny : y ∉ occupied p) :
      x ∈ occupied p ∧ ∃ q ∈ S, defense G (occupied p) (occupied q) x y := by
    have z : p y = 0 := by rw [← occupied_eq (size _ hp),occ,if_neg ny]
    obtain ⟨q,hq,a⟩ := resp _ hp x y e z
    have w := (a.nonneg x).1
    have b := (size _ hp).1 x
    simp only [occ,mem_univ,if_true,Pi.sub_apply,dot,if_true] at w b
    refine ⟨by simp [occupied,show p x = 1 by omega],q,hq,answer e ?_⟩
    rw [occupied_eq (size _ hp),occupied_eq (size _ hq)]
    exact a
  refine ⟨k,le_rfl,occupied '' S,ne.image _,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  refine ⟨occupied_card (size _ hp),?_,?_⟩
  · intro x y e
    by_cases b : y ∈ occupied p
    · exact .inr b
    exact .inl (force hp e b).1
  intro x y e
  by_cases h : y ∈ occupied p
  · by_cases j : x ∈ occupied p
    · exact ⟨_,⟨p,hp,rfl⟩,exchange e j h⟩
    obtain ⟨q,hq,m,ok,z,u⟩ := (force hp e.symm j).2
    exact ⟨_,⟨q,hq,rfl⟩,m,ok,z,u.symm⟩
  obtain ⟨q,hq,g⟩ := (force hp e h).2
  exact ⟨_,⟨q,hq,rfl⟩,g⟩

end EVC.Transport

namespace EVC.Transport
open OMA.S_arxiv_2504_04897 Finset EVC.Delay
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {r : Bool → V}
  {D : Finset V} {T : Modes V} {d k : ℕ}
abbrev Stream := ℤ → Bool

def mask (b : Bool) (x : V) : Load V := if b then dot x else 0

def emit (l r : V) (s w : Stream) : Traffic V := fun t => (mask (w t) r, mask (s t) l)

def lag (s : Stream) (t : ℤ) := s (t-1)

def port (r : Bool → V) : Finset V := {r false,r true}

def Normal (T : Modes V) (d : ℕ) (b : Bool) (p : Load V) := if b then T.high p else T.low d p

def Due (s : Stream) (t : ℤ) (k : ℕ) := ∃ j : ℕ, j+2 ≤ k ∧ s (t+j)

def Active (T : Modes V) (s : Stream) (t : ℤ) (p : Load V) :=
  if lag s t then T.high p else ∃ k, T.low k p ∧ Due s t k

namespace Depot
variable (a : Depot G D r d T)
include a

theorem present (b : Bool) : ∃ p, Normal T d b p := by
  obtain ⟨p,h⟩ := a.start
  cases b
  · exact ⟨p,h⟩
  · obtain ⟨q,w,_⟩ := a.enter h false
    exact ⟨q,w⟩

theorem slide {u : Load V} (b c : Bool) (i : Bool) (h : Normal T d b u) :
    ∃ v, Normal T d c v ∧ Ship G (u-mask b (r i)) (v-mask c (r (!i))) := by
  cases b <;> cases c <;> simp only [Normal,mask,if_true,Bool.false_eq_true,if_false,sub_zero] at *
  · exact a.idle h
  · exact a.enter h (!i)
  · exact a.leave h i
  · exact a.pass h i

theorem occupied {u : Load V} {b : Bool} (h : Normal T d b u) :
    Fit D (base d + b.toNat) u := by
  cases b
  · exact a.fit h
  · exact a.more h

theorem wait {p : Load V} (h : T.high p) : Ship G p p := by
  obtain ⟨q,_,m⟩ := a.leave h false
  exact (m.hold.add (.stay (r false))).cast (by abel) (by abel)

theorem inPort : port r ⊆ D := by
  intro x h
  simp only [port,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl
  · exact a.ends false
  · exact a.ends true

omit [Fintype V] a in
theorem around {p : Load V} (h : ∀ i, p (r i) = 1) : Secured (port r) p := by
  intro x m
  simp only [port,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl
  · exact h false
  · exact h true

def stage (a : Depot G D r d T) (s : Stream) (fresh : ∀ t, Due s t (d-1)) :
    Panel G D (port r) (fun t => base d + (lag s t).toNat) (emit (r false) (r true) s (lag s)) where
  ready t := Normal T d (lag s t)
  active := Active T s
  inside := a.inPort
  start := fun t => a.present _
  sub := by
    intro t p h
    unfold Normal Active at *
    split_ifs at *
    · exact h
    obtain ⟨j,w,e⟩ := fresh t
    exact ⟨d,h,j,by omega,e⟩
  fit := by
    intro t p h
    unfold Active at h
    split at h
    · rename_i e; rw [e]; exact a.more h
    · rename_i e
      rw [Bool.eq_false_iff.mpr e]
      obtain ⟨_,h,_⟩ := h
      exact a.fit h
  fixed := by
    intro t p h
    apply around
    unfold Active at h
    split at h
    · exact a.cap h
    · obtain ⟨k,h,j,b,_⟩ := h
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      exact a.top h
  go := by
    intro t p h w
    cases w with
    | rest =>
      obtain ⟨q,k,e⟩ := a.slide _ false true h
      have s : Ship G p p := by
        have m := e.hold
        cases w : lag s t
        · rw [w,mask,if_neg (by decide),sub_zero] at m
          exact m
        · rw [w,mask,if_pos rfl] at m
          exact (m.add (.stay _)).cast (by abel) (by abel)
      exact ⟨p,h,.idle s _ _⟩
    | right =>
      obtain ⟨q,k,e⟩ := a.slide _ (s t) true h
      have r : lag s (after .right t) = s t := by simp [lag,after]
      exact ⟨q,r.symm ▸ k,e⟩
    | left =>
      obtain ⟨q,k,e⟩ := a.slide _ (lag s (t-1)) false h
      exact ⟨q,k,e⟩
  reset := by
    intro t p h
    unfold Normal Active at *
    split_ifs at *
    · exact ⟨p,h,a.wait h⟩
    obtain ⟨k,h,_⟩ := h
    exact a.idle h
  openAttack := by
    intro t p h x y hx hy e z
    unfold Normal Active at *
    split_ifs at *
    · exact a.serve h hx hy e z
    obtain ⟨j,b,m⟩ := fresh t
    obtain ⟨q,w,g⟩ := a.rush h hx hy e z (.inl (by omega))
    exact ⟨q,⟨d-1,w,j,b,m⟩,g⟩
  reply := by
    intro t p h x y hx hy e z
    unfold Active at h
    split at h
    · rename_i q
      obtain ⟨p',w,g⟩ := a.serve h hx hy e z
      exact ⟨.rest,p',by simp only [Active,after,q,if_true]; exact w,.idle g _ _⟩
    rename_i q
    obtain ⟨k,a0,j,b,m⟩ := h
    have empty := Bool.eq_false_iff.mpr q
    by_cases c : s t = true
    · obtain ⟨p',w,g⟩ := a.load a0 hx hy e z (by omega) (.inl (by omega)) false
      refine ⟨.right,p',?_,?_⟩
      · simp [Active,after,lag,c,w]
      · simpa [Route,entries,exits,emit,mask,empty,c] using g
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (show j ≠ 0 by rintro rfl; simp [c] at m)
    obtain ⟨p',w,g⟩ := a.rush a0 hx hy e z (.inl (by omega))
    refine ⟨.right,p',?_,?_⟩
    · simp only [Active,after,lag,add_sub_cancel_right,if_neg c]
      exact ⟨k-1,w,l,by omega,by rwa [show t+1+(l:ℤ)=t+(↑(l+1 : ℕ) : ℤ) by omega]⟩
    · simpa [Route,entries,exits,emit,mask,empty,c] using g

end Depot
end EVC.Transport

namespace EVC.Transport
open Finset OMA.S_arxiv_2504_04897
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {D J A B X Y : Finset V} {n m : ℤ → ℕ} {f g : Traffic V} {k : ℕ}

theorem Panel.enclose (P : Panel G D J n f) (all : D = univ)
    (num : ∀ t, n t = k) (c : ∀ t, Ship G (f t).1 (f t).2) : canGuard G k := by
  have z : Connect G f 0 := fun t => by simpa using c t
  let S : Set (Load V) := {p | ∃ t, P.active t p}
  obtain ⟨p,h⟩ := P.start 0
  refine defend S ⟨p,0,P.sub h⟩ ?_ ?_
  · rintro p ⟨t,w⟩; simpa only [all,num] using P.fit w
  rintro p ⟨t,w⟩ x y e h0
  obtain ⟨a,q,j,s⟩ := P.reply w (by simp [all]) (by simp [all]) e h0
  refine ⟨q,⟨_,j⟩,?_⟩
  have m := s.close z
  cases a <;> simpa [Route,exits,entries] using m

theorem Panel.loop (P : Panel G A X n f) (Q : Panel G B Y m g) (sep : Disjoint A B)
    (all : A ∪ B = univ) (num : ∀ t, n t + m t = k)
    (boundary : ∀ ⦃x y⦄, x ∈ A → y ∈ B → G.Adj x y → x ∈ X ∧ y ∈ Y)
    (wire : ∀ t, Ship G ((f t).1+(g t).1) ((f t).2+(g t).2)) : canGuard G k :=
  (P.together Q sep boundary).enclose all num wire

end EVC.Transport

namespace EVC.Transport
open Finset OMA.S_arxiv_2504_04897
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {A B X Y C : Finset V} {n m : ℤ → ℕ} {f g : Traffic V} {s v w z : Stream}
  {x y l r a b i j : V}

abbrev UnitLink (G : SimpleGraph V) (A B : Finset V) (x y : V) : Prop :=
  G.Adj x y ∧ ∀ ⦃a b⦄, a ∈ A → b ∈ B → G.Adj a b → a = x ∧ b = y

def Channel (G : SimpleGraph V) (A : Finset V) (x y : V)
    (n : ℤ → ℕ) (s w : Stream) :=
  Nonempty (Panel G A {x,y} n (emit x y s w))

omit [Fintype V] in
theorem wire (h : G.Adj x y) (a : Bool) : Ship G (mask a x) (mask a y) := by
  cases a
  · exact .empty
  · exact .link h

theorem Channel.series (p : Channel G A x y n s w) (q : Channel G B l r m w v)
    (dis : Disjoint A B) (link : UnitLink G A B y l) :
    Channel G (A ∪ B) x r (n+m) s v := by
  obtain ⟨P⟩ := p
  obtain ⟨Q⟩ := q
  have seam (a b : V) (i : a ∈ A) (j : b ∈ B) (e : G.Adj a b) : a ∈ ({x,y} : Finset V) ∧
      b ∈ ({l,r} : Finset V) := by
    obtain ⟨rfl,rfl⟩ := link.2 i j e
    simp
  refine ⟨(P.together Q dis (fun _ _ => seam _ _)).close ?_ ?_⟩
  · intro t
    simp only [Pi.add_apply,emit,Prod.fst_add,Prod.snd_add]
    exact (wire link.1 (w t)).cast (by abel) (by abel)
  · intro a h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> simp

def Blend (w s v : Stream) := ∀ t, (s t).toNat + (v t).toNat = (w t).toNat

omit [Fintype V] in
theorem mask_blend (h : Blend w s v) (x : V) (t : ℤ) :
    mask (w t) x = mask (s t) x + mask (v t) x := by
  have e := h t
  cases x1 : w t <;> cases x2 : s t <;> cases x3 : v t <;> simp_all [mask]

structure BranchPorts (G : SimpleGraph V) (A B X Y : Finset V)
    (l x a b i j y r : V) : Prop where
  d1 : Disjoint A B
  d2 : Disjoint X (A ∪ B)
  d3 : Disjoint (X ∪ (A ∪ B)) Y
  apart : ∀ ⦃u v⦄, u ∈ A → v ∈ B → ¬G.Adj u v
  s1 : G.Adj x a
  s2 : G.Adj x i
  s3 : G.Adj b y
  s4 : G.Adj j y
  left : ∀ ⦃u v⦄, u ∈ X → v ∈ A ∪ B → G.Adj u v → u = x ∧ (v = a ∨ v = i)
  right : ∀ ⦃u v⦄, u ∈ X ∪ (A ∪ B) → v ∈ Y → G.Adj u v → (u = b ∨ u = j) ∧ v = y

theorem Channel.parallel {e h : Stream} {c d : ℤ → ℕ}
    (p : Channel G A a b n s v) (q : Channel G B i j m w z)
    (lhs : Channel G X l x c e e) (rhs : Channel G Y y r d h h)
    (bnd : BranchPorts G A B X Y l x a b i j y r)
    (beg : Blend e s w) (last : Blend h v z) :
    Channel G ((X ∪ (A ∪ B)) ∪ Y) l r ((c+(n+m))+d) e h := by
  obtain ⟨P⟩ := p
  obtain ⟨Q⟩ := q
  obtain ⟨L⟩ := lhs
  obtain ⟨R⟩ := rhs
  let M := P.together Q bnd.d1 (fun _ _ u v f => (bnd.apart u v f).elim)
  have t : ∀ ⦃u v⦄, u ∈ X → v ∈ A ∪ B → G.Adj u v →
      u ∈ ({l,x} : Finset V) ∧ v ∈ ({a,b} ∪ {i,j} : Finset V) := by
    intro u v hu hv f
    rcases bnd.left hu hv f with ⟨rfl,rfl|rfl⟩ <;> simp
  let N := L.together M bnd.d2 t
  have t' : ∀ ⦃u v⦄, u ∈ X ∪ (A ∪ B) → v ∈ Y → G.Adj u v →
      u ∈ ({l,x} ∪ ({a,b} ∪ {i,j}) : Finset V) ∧ v ∈ ({y,r} : Finset V) := by
    intro u v hu hv f
    rcases bnd.right hu hv f with ⟨rfl|rfl,rfl⟩ <;> simp
  refine ⟨(N.together R bnd.d3 t').close ?_ ?_⟩
  · intro t
    have k := (((wire bnd.s1 (s t)).add (wire bnd.s2 (w t))).add
      (wire bnd.s3 (v t))).add (wire bnd.s4 (z t))
    simp only [Pi.add_apply,emit,Prod.fst_add,Prod.snd_add,mask_blend beg x t,mask_blend last y t]
    exact k.cast (by abel) (by abel)
  · intro a h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> simp

end EVC.Transport

namespace EVC.Transport.Twins
open Finset OMA.S_arxiv_2504_04897 EVC.Delay
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {r : Bool → V} {D : Finset V}
 {k d : ℕ} {i j : Bool} {p q u v : Load V} (t : Twins G D r d)

omit [Fintype V] in
theorem keep (G : SimpleGraph V) (r : Bool → V) : Ship G (roots r) (roots r) :=
  (Ship.stay _).add (.stay _)

theorem enterLink (i j : Bool) (h : (t.M i).low k p) :
    ∃ u, (t.M i).high u ∧ Ship G (p+dot (r j)) u := by
  obtain ⟨u,a,m⟩ := (t.child i).enter h j
  exact ⟨u,a,(m.add (.link (t.link i j))).cast rfl (by abel)⟩

theorem exitLink (i j : Bool) (h : (t.M i).high p) :
    ∃ u, (t.M i).low d u ∧ Ship G p (u+dot (r j)) := by
  obtain ⟨u,a,m⟩ := (t.child i).leave h j
  exact ⟨u,a,(m.add (.link (t.link i j).symm)).cast (by abel) rfl⟩

theorem down (h : t.parent.low k u) : t.parent.low 0 u := by
  rcases h with ⟨i,p,q,a,b,rfl⟩ | ⟨_,e⟩
  · exact .inl ⟨i,p,q,(t.child i).down a,(t.child (!i)).down b,rfl⟩
  · exact .inr ⟨rfl,e⟩

theorem fade (h : t.parent.low k u) : t.parent.low (k-1) u := by
  rcases h with ⟨i,p,q,a,b,rfl⟩ | ⟨rfl,e⟩
  · exact .inl ⟨i,p,q,(t.child i).fade a,(t.child (!i)).fade b,rfl⟩
  · exact .inr ⟨rfl,e⟩

theorem rest (i : Bool) (a : (t.M i).high p) : Ship G p p :=
  (t.exitLink i false a).choose_spec.2.hold

theorem restL (i : Bool) (a : (t.M i).low k p) : Ship G p p :=
  ((t.child i).idle a).choose_spec.2.hold

theorem start : ∃ p, t.parent.low (d+1) p := by
  obtain ⟨p,a⟩ := (t.child false).start
  obtain ⟨q,b⟩ := (t.child true).start
  exact ⟨_,.inl ⟨false,p,q,a,b,rfl⟩⟩

theorem idle (h : t.parent.low k u) : ∃ v, t.parent.low (d+1) v ∧ Ship G u v := by
  rcases h with ⟨i,p,q,a,b,rfl⟩ | ⟨_,i,p,q,a,b,rfl⟩
  · obtain ⟨p',a',s⟩ := (t.child i).idle a
    obtain ⟨q',b',w⟩ := (t.child (!i)).idle b
    exact ⟨_,.inl ⟨i,p',q',a',b',rfl⟩,(keep _ _).add (s.add w)⟩
  · obtain ⟨p',a',s⟩ := t.exitLink i false a
    obtain ⟨q',b',w⟩ := t.exitLink (!i) true b
    exact ⟨_,.inl ⟨i,p',q',a',b',rfl⟩,(s.add w).cast rfl (by unfold roots; abel)⟩

theorem enter (h : t.parent.low k u) (j : Bool) :
    ∃ v, t.parent.high v ∧ Ship G u (v-dot (r j)) := by
  rcases h with ⟨i,p,q,a,b,rfl⟩ | ⟨_,i,p,q,a,b,rfl⟩
  · obtain ⟨p',a',s⟩ := t.enterLink i j a
    obtain ⟨q',b',w⟩ := (t.child (!i)).idle b
    refine ⟨_,⟨i,p',q',a',(t.child (!i)).down b',rfl⟩,
      ((s.add w).add (.stay (r (!j)))).cast ?_ ?_⟩ <;> rw [roots_eq r j] <;> abel
  · obtain ⟨q',b',w⟩ := t.exitLink (!i) (!j) b
    have s : Ship G p p := by
      obtain ⟨_,_,m⟩ := t.exitLink i j a
      exact m.hold
    refine ⟨_,⟨i,p,q',a,(t.child (!i)).down b',rfl⟩,
      (s.add w).cast rfl ?_⟩
    rw [roots_eq r j]; abel

theorem leave (h : t.parent.high u) (j : Bool) :
    ∃ v, t.parent.low (d+1) v ∧ Ship G (u-dot (r j)) v := by
  obtain ⟨i,p,q,a,b,rfl⟩ := h
  obtain ⟨p',a',s⟩ := t.exitLink i j a
  obtain ⟨q',b',w⟩ := (t.child (!i)).idle b
  refine ⟨_,.inl ⟨i,p',q',a',b',rfl⟩,
    ((s.add w).add (.stay (r (!j)))).cast ?_ ?_⟩ <;> rw [roots_eq r j] <;> abel

theorem pass (h : t.parent.high u) (j : Bool) :
    ∃ v, t.parent.high v ∧ Ship G (u-dot (r j)) (v-dot (r (!j))) := by
  obtain ⟨i,p,q,a,b,rfl⟩ := h
  obtain ⟨p',a',s⟩ := (t.child i).pass a j
  obtain ⟨q',b',w⟩ := (t.child (!i)).idle b
  have m := ((s.add w).add (.link (t.link i j).symm)).add (.link (t.link i (!j)))
  refine ⟨_,⟨i,p',q',a',(t.child (!i)).down b',rfl⟩,m.cast ?_ ?_⟩ <;>
    rw [roots_eq r j] <;> abel

end EVC.Transport.Twins

namespace EVC.Transport.Twins
open Finset OMA.S_arxiv_2504_04897 EVC.Delay
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {r : Bool → V} {D : Finset V}
 {k d : ℕ} {i j : Bool} {x y : V} {p q u v : Load V} (t : Twins G D r d)

theorem shallow (a : (t.M i).low (k-1) p) (v : p (t.B i j) = 0) : k ≤ 1 := by
  cases k with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      have s := (t.child i).top (k := n) a j
      omega

theorem rush (h : t.parent.low k u) (hx : x ∈ D) (hy : y ∈ D) (e : G.Adj x y)
    (z : u y = 0) (ok : 0 < k ∨ ¬ G.Adj (r false) (r true)) :
    ∃ v, t.parent.low (k-1) v ∧ Ship G (u-dot x) (v-dot y) := by
  rcases t.classify hx hy e with ⟨i,m,n⟩ | ⟨i,j,rfl,rfl⟩ | ⟨i,j,rfl,rfl⟩ | ⟨j,rfl,rfl⟩
  · rcases orientL h i with ⟨p,q,a,b,rfl⟩ | ⟨rfl,p,q,a,b,rfl⟩
    · rw [t.inside ((t.child _).fit b) n] at z
      obtain ⟨p',a',s⟩ := (t.child i).rush a m n e z (.inr (t.bare i))
      refine ⟨_,.inl ⟨i,p',q,a',(t.child _).fade b,rfl⟩,
        ((keep _ r).add (s.add (t.restL _ b))).cast ?_ ?_⟩ <;> abel
    · rw [Pi.add_apply,((t.child _).more b).absent (Finset.disjoint_left.mp (t.part i).sep n),
        add_zero] at z
      obtain ⟨p',a',s⟩ := (t.child i).serve a m n e z
      refine ⟨_,.inr ⟨rfl,i,p',q,a',b,rfl⟩,(s.add (t.rest _ b)).cast ?_ ?_⟩ <;> abel
  · rcases orientL h i with ⟨p,q,a,b,rfl⟩ | ⟨rfl,p,q,a,b,rfl⟩
    · rw [t.inside ((t.child _).fit b) ((t.child i).ends j)] at z
      have sh := t.shallow a z
      obtain ⟨p',a',s⟩ := (t.child i).enter a j
      obtain ⟨q',b',w⟩ := t.enterLink (!i) (!j) b
      refine ⟨_,.inr ⟨by omega,i,p',q',a',b',rfl⟩,(s.add w).cast ?_ ?_⟩
      · rw [roots_eq r j]; abel
      · abel
    · have le := ((t.child (!i)).more b).1 (t.B i j)
      rw [Pi.add_apply,(t.child i).cap a j] at z
      omega
  · rcases orientL h i with ⟨p,q,a,b,rfl⟩ | ⟨rfl,p,q,a,b,rfl⟩
    · rw [t.on_root ((t.child _).fit a) ((t.child _).fit b)] at z
      contradiction
    · obtain ⟨p',a',s⟩ := (t.child i).leave a j
      obtain ⟨q',b',w⟩ := t.exitLink (!i) (!j) b
      refine ⟨_,.inl ⟨i,p',q',(t.child _).down a',(t.child _).down b',rfl⟩,
        (s.add w).cast ?_ ?_⟩
      · abel
      · rw [roots_eq r j]; abel
  · have a : G.Adj (r false) (r true) := by cases j; exact e; exact e.symm
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt
      (ok.resolve_right (fun f => f a)))
    rw [t.top h] at z
    contradiction

omit [Fintype V] in
theorem sendAcross (j k : Bool) (e : G.Adj (r false) (r true)) :
    Ship G (roots r-dot (r j)) (roots r-dot (r k)) := by
  have m : r (!j) = r (!k) ∨ G.Adj (r (!j)) (r (!k)) := by
    cases j <;> cases k
    · exact .inl rfl
    · exact .inr e.symm
    · exact .inr e
    · exact .inl rfl
  exact (Ship.one _ _ m).cast (by rw [roots_eq r j]; abel) (by rw [roots_eq r k]; abel)

theorem boost (h : t.parent.low k u) (hx : x ∈ D) (hy : y ∈ D) (e : G.Adj x y)
    (z : u y = 0) (pos : 0 < k) (ok : 2 ≤ k ∨ G.Adj (r false) (r true)) (l : Bool) :
    ∃ v, t.parent.high v ∧ Ship G (u-dot x) (v-dot y-dot (r l)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rcases t.classify hx hy e with ⟨i,hx,hy⟩ | ⟨i,j,rfl,rfl⟩ | ⟨i,j,rfl,rfl⟩ | ⟨j,rfl,rfl⟩
  · rcases orientL h i with ⟨p,q,a,b,rfl⟩ | ⟨c,_⟩
    · rw [t.inside ((t.child _).fit b) hy] at z
      obtain ⟨p',a',s⟩ := (t.child i).rush a hx hy e z (.inr (t.bare i))
      obtain ⟨q',b',w⟩ := t.enterLink (!i) l b
      have aa : (t.M (!(!i))).low 0 p' := by simpa using (t.child i).down a'
      refine ⟨_,⟨!i,q',p',b',aa,rfl⟩,((s.add w).add (.stay (r (!l)))).cast ?_ ?_⟩ <;>
        rw [roots_eq r l] <;> abel
    · contradiction
  · rcases orientL h i with ⟨p,q,a,b,rfl⟩ | ⟨c,_⟩
    · rw [t.inside ((t.child _).fit b) ((t.child i).ends j)] at z
      have sh := t.shallow (k := n+1) a z
      obtain ⟨p',a',s⟩ := (t.child i).enter a j
      have w := sendAcross j l (ok.resolve_left (by omega))
      refine ⟨_,⟨i,p',q,a',(t.child _).down b,rfl⟩,
        (w.add (s.add (t.restL _ b))).cast ?_ ?_⟩ <;> abel
    · contradiction
  · rw [t.top h] at z; contradiction
  · rw [t.top h] at z; contradiction

theorem serve (h : t.parent.high u) (hx : x ∈ D) (hy : y ∈ D) (e : G.Adj x y)
    (z : u y = 0) : ∃ v, t.parent.high v ∧ Ship G (u-dot x) (v-dot y) := by
  rcases t.classify hx hy e with ⟨i,m,n⟩ | ⟨i,j,rfl,rfl⟩ | ⟨i,j,rfl,rfl⟩ | ⟨j,rfl,rfl⟩
  · obtain ⟨p,q,hh,rfl⟩ := orientH h i
    rcases hh with ha | ha
    · rw [t.inside ((t.child _).fit ha.2) n] at z
      obtain ⟨p',a',s⟩ := (t.child i).serve ha.1 m n e z
      refine ⟨_,⟨i,p',q,a',ha.2,rfl⟩,
        ((keep _ r).add (s.add (t.restL _ ha.2))).cast ?_ ?_⟩ <;> abel
    · rw [t.inside ((t.child _).more ha.2) n] at z
      obtain ⟨p',a',s⟩ := (t.child i).rush ha.1 m n e z (.inr (t.bare i))
      have aa : (t.M (!(!i))).low 0 p' := by simpa using a'
      refine ⟨_,⟨!i,q,p',ha.2,aa,rfl⟩,
        ((keep _ r).add (s.add (t.rest _ ha.2))).cast ?_ ?_⟩ <;> abel
  · obtain ⟨p,q,hh,rfl⟩ := orientH h i
    rcases hh with ha | ha
    · rw [t.inside ((t.child _).fit ha.2) ((t.child i).ends j),(t.child _).cap ha.1 j] at z
      contradiction
    · obtain ⟨p',a',s⟩ := (t.child i).enter ha.1 j
      obtain ⟨q',b',w⟩ := t.exitLink (!i) j ha.2
      refine ⟨_,⟨i,p',q',a',(t.child _).down b',rfl⟩,
        ((s.add w).add (.stay (r (!j)))).cast ?_ ?_⟩ <;> rw [roots_eq r j] <;> abel
  · rw [t.cap h] at z; contradiction
  · rw [t.cap h] at z; contradiction

theorem depot : Depot G D r (d+1) t.parent :=
  ⟨t.ends,t.start,fun _ _ a => t.fit a,fun _ a => t.more a,
    fun _ _ a => t.down a,fun _ _ a => t.fade a,fun _ _ a => t.top a,fun _ a => t.cap a,
    fun _ _ a => t.idle a,fun _ _ a => t.enter a,fun _ a => t.leave a,fun _ a => t.pass a,
    fun _ _ a _ _ => t.rush a,fun _ _ a _ _ => t.boost a,fun _ a _ _ => t.serve a⟩

end EVC.Transport.Twins

namespace EVC.Transport
open OMA.S_arxiv_2504_04897 Finset EVC.Delay
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {r : Bool → V}
  {A B D : Finset V} {T : Modes V} {d k : ℕ} {p q : Load V} {x y : V}

structure Level where
  on : Bool
  age : ℕ

def LegalLevel (d : ℕ) (a : Level) : Prop := a.on = false → 1 ≤ a.age ∧ a.age ≤ d

def Rule (chord : Prop) (a b : Level) (take give : Bool) : Prop :=
  a.on.toNat + take.toNat = b.on.toNat + give.toNat ∧
  (give = true → a.on = true ∨ chord)

def Alert (chord : Prop) (a b : Level) (take give : Bool) : Prop :=
  give = false ∧ (a.on = false → (take = false → b.age < a.age) ∧
    (take = true → 2 ≤ a.age ∨ chord))

def Represents (T : Modes V) (u : Level) (p : Load V) := Normal T u.age u.on p

def Relay (G : SimpleGraph V) (r : Bool → V) (T : Modes V) (d : ℕ) : Prop :=
  ∀ ⦃p k⦄, T.low k p → 0 < k → ∀ i, ∃ q, T.low d q ∧ Ship G (p-dot (r i)) (q-dot (r (!i)))

theorem Twins.relay (t : Twins G D r d) (e : G.Adj (r false) (r true)) :
    Relay G r t.parent (d+1) := by
  rintro p k (⟨i,u,v,a,b,rfl⟩|⟨rfl,_⟩) pos j
  · obtain ⟨u',a',s⟩ := (t.child _).idle a
    obtain ⟨v',b',m⟩ := (t.child _).idle b
    have w := sendAcross j (!j) e
    exact ⟨_,.inl ⟨i,u',v',a',b',rfl⟩,(w.add (s.add m)).cast (by abel) (by abel)⟩
  · omega

namespace Depot
variable (a : Depot G D r d T) {s t : Level} {b c : Bool} {P : Prop}
include a

theorem weak {m : ℕ} (h : T.low m p) (le : k ≤ m) : T.low k p := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le le
  have go (m : ℕ) (h : T.low (k+m) p) : T.low k p := by
    induction m with
    | zero => exact h
    | succ m ih => exact ih (a.fade h)
  exact go n (hn ▸ h)

theorem initLevel (z : LegalLevel d s) : ∃ p, Represents T s p := by
  obtain ⟨p,h⟩ := a.present s.on
  refine ⟨p,?_⟩
  unfold Represents Normal at *
  split_ifs at * with e
  · exact h
  exact a.weak h (z (Bool.eq_false_iff.mpr e)).2

theorem levelFit (h : Represents T s p) : Fit D (base d + s.on.toNat) p := by
  unfold Represents Normal at h
  cases e : s.on <;> rw [e] at h
  · exact a.fit h
  · exact a.more h

theorem secure (z : LegalLevel d s) (h : Represents T s p) (i : Bool) : p (r i) = 1 := by
  unfold Represents Normal at h
  split at h
  · exact a.cap h i
  rename_i e
  have le := z (Bool.eq_false_iff.mpr e)
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show s.age ≠ 0 by omega)
  rw [hm] at h
  exact a.top h _

theorem action (ch : P → Relay G r T d)
    (z : LegalLevel d s) (w : LegalLevel d t) (h : Represents T s p) (i : Bool)
    (rule : Rule P s t b c) :
    ∃ q, Represents T t q ∧ Ship G (p-mask c (r i)) (q-mask b (r (!i))) := by
  unfold Represents Normal at *
  obtain ⟨eq,hr⟩ := rule
  cases u : s.on <;> cases v : t.on <;> cases b <;> cases c <;>
    simp only [u,v,Bool.false_eq_true,if_true,if_false,mask,Bool.toNat_true,Bool.toNat_false,
      sub_zero] at h eq ⊢ <;> first | omega | skip
  · obtain ⟨q,f,m⟩ := a.idle h
    exact ⟨q,a.weak f (w v).2,m⟩
  · obtain ⟨q,f,m⟩ := ch ((hr rfl).resolve_left (by simp [u])) h (z u).1 i
    exact ⟨q,a.weak f (w v).2,m⟩
  · exact a.enter h (!i)
  · obtain ⟨q,f,m⟩ := a.leave h i
    exact ⟨q,a.weak f (w v).2,m⟩
  · exact ⟨p,h,a.wait h⟩
  · exact a.pass h i

theorem attack (ch : P → G.Adj (r false) (r true))
    (z : LegalLevel d s) (_w : LegalLevel d t) (h : Represents T s p)
    (hx : x ∈ D) (hy : y ∈ D) (e : G.Adj x y) (hole : p y = 0)
    (i : Bool) (rule : Rule P s t b c) (alarm : Alert P s t b c) :
    ∃ q, Represents T t q ∧ Ship G (p-dot x-mask c (r i)) (q-dot y-mask b (r (!i))) := by
  unfold Represents Normal at *
  obtain ⟨rfl,hc⟩ := alarm
  obtain ⟨eq,_⟩ := rule
  cases u : s.on <;> cases v : t.on <;> cases b <;>
    simp only [u,v,Bool.false_eq_true,if_true,if_false,mask,Bool.toNat_true,Bool.toNat_false,
      sub_zero] at h eq ⊢ <;> first | omega | skip
  · obtain ⟨q,f,m⟩ := a.rush h hx hy e hole (.inl (z u).1)
    have g := (hc u).1 rfl
    exact ⟨q,a.weak f (by omega),m⟩
  · have ok := ((hc u).2 rfl).imp_right ch
    exact a.load h hx hy e hole (z u).1 ok (!i)
  · exact a.serve h hx hy e hole

end Depot
end EVC.Transport

/-
The schedule can advance, reverse or pause. On a marker challenge one nearby
token can move out of step by one site. This displacement can be undone if the
attack switches. The local invariant treats every duration of an attack sequence.
-/

namespace EVC.Transport
open OMA.S_arxiv_2504_04897 Finset EVC.Delay
abbrev Trace := ℤ → Level
structure Terrain where
  height : ℤ → ℕ
  chord : ℤ → Prop

def Sound (C : Terrain) (a b : ℤ) (s : Trace) :=
  ∀ i ∈ Ico a b, LegalLevel (C.height i) (s i)

noncomputable def bill (C : Terrain) (a b : ℤ) (s : Trace) :=
  ∑ i ∈ Ico a b, (base (C.height i) + (s i).on.toNat)

def takeAt (f : Stream) (dir : Bool) (i : ℤ) := if dir then f (i+1) else f i
def giveAt (f : Stream) (dir : Bool) (i : ℤ) := if dir then f i else f (i+1)

def Regular (C : Terrain) (a b : ℤ) (s t : Trace) (dir : Bool) (f : Stream) :=
  ∀ i ∈ Ico a b, Rule (C.chord i) (s i) (t i) (takeAt f dir i) (giveAt f dir i)

def Focus (C : Terrain) (s t : Trace) (dir : Bool) (f : Stream) (i : ℤ) :=
  Alert (C.chord i) (s i) (t i) (takeAt f dir i) (giveAt f dir i)

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {D X Y : Finset V} {C : Terrain} {a b c : ℤ} {l r x y : V} {p q : Load V}
  {s t : Trace} {f : Stream} {dir : Bool}

def Post (G : SimpleGraph V) (l r : V) (a b : ℤ) (dir : Bool) (f : Stream)
    (p q : Load V) :=
  if dir then Ship G (p-mask (f a) l) (q-mask (f b) r)
  else Ship G (p-mask (f b) r) (q-mask (f a) l)

structure Tape (G : SimpleGraph V) (D : Finset V) (l r : V) (C : Terrain) (a b : ℤ) where
  plan : Trace → Load V → Prop
  span : a < b
  ends : l ∈ D ∧ r ∈ D
  start : ∀ ⦃s⦄, Sound C a b s → ∃ p, plan s p
  fit : ∀ ⦃s p⦄, Sound C a b s → plan s p → Fit D (bill C a b s) p
  fixed : ∀ ⦃s p⦄, Sound C a b s → plan s p → p l = 1 ∧ p r = 1
  passive : ∀ ⦃s p⦄, Sound C a b s → plan s p → ∀ ⦃t dir f⦄, Sound C a b t →
    Regular C a b s t dir f → ∃ q, plan t q ∧ Post G l r a b dir f p q
  attack : ∀ ⦃s p⦄, Sound C a b s → plan s p → ∀ ⦃x y⦄,
    x ∈ D → y ∈ D → G.Adj x y → p y = 0 →
    ∃ i ∈ Ico a b, ∀ ⦃t dir f⦄, Sound C a b t → Regular C a b s t dir f →
      Focus C s t dir f i → ∃ q, plan t q ∧ Post G l r a b dir f (p-dot x) (q-dot y)

namespace Tape
theorem localSound {a : ℤ} (h : Sound C a (a+1) s) : LegalLevel (C.height a) (s a) :=
  h _ (by simp)

def one {r : Bool → V} {T : Modes V} (h : Depot G D r (C.height a) T)
    (ch : C.chord a → G.Adj (r false) (r true))
    (pas : C.chord a → Relay G r T (C.height a)) :
    Tape G D (r false) (r true) C a (a+1) where
  plan s := Represents T (s a)
  span := by omega
  ends := ⟨h.ends _,h.ends _⟩
  start := fun _ p => h.initLevel (localSound p)
  fit := by
    intro s p _ u
    have eq : Ico a (a+1) = {a} := by ext i; simp; omega
    rw [bill,eq,sum_singleton]
    exact h.levelFit u
  fixed := fun _ _ w p => ⟨h.secure (localSound w) p _,h.secure (localSound w) p _⟩
  passive := by
    intro s p w g t dir f z r
    obtain ⟨q,hq,m⟩ := h.action pas (localSound w) (localSound z) g (!dir) (r a (by simp))
    refine ⟨q,hq,?_⟩
    cases dir <;> exact m
  attack := by
    intro s p w g x y hx hy e free
    refine ⟨a,by simp,?_⟩
    intro t dir f z rr ac
    obtain ⟨q,hq,m⟩ := h.attack ch (localSound w) (localSound z) g hx hy e free
      (!dir) (rr a (by simp)) ac
    refine ⟨q,hq,?_⟩
    cases dir <;> exact m

end Tape

omit [Fintype V] in
theorem post_add {u v : Load V} (e : G.Adj x y) (m : Post G l x a b dir f p q)
    (w : Post G y r b c dir f u v) :
    Post G l r a c dir f (p+u) (q+v) := by
  cases dir <;> simp only [Post,if_true,Bool.false_eq_true,if_false] at m w ⊢
  · exact ((m.add w).add (wire e (f b))).cast (by abel) (by abel)
  · exact ((m.add w).add (wire e.symm (f b))).cast (by abel) (by abel)

theorem sliceL (h : b ≤ c) : Ico a b ⊆ Ico a c := by
  intro i hi; simp at hi ⊢; omega
theorem sliceR (h : a ≤ b) : Ico b c ⊆ Ico a c := by
  intro i hi; simp at hi ⊢; omega

theorem Sound.left (h : Sound C a c s) (e : b ≤ c) : Sound C a b s :=
  fun i hi => h i (sliceL e hi)
theorem Sound.right (h : Sound C a c s) (e : a ≤ b) : Sound C b c s :=
  fun i hi => h i (sliceR e hi)
theorem Regular.left (h : Regular C a c s t dir f) (e : b ≤ c) : Regular C a b s t dir f :=
  fun i hi => h i (sliceL e hi)
theorem Regular.right (h : Regular C a c s t dir f) (e : a ≤ b) : Regular C b c s t dir f :=
  fun i hi => h i (sliceR e hi)

theorem bill_add (h : a ≤ b) (e : b ≤ c) :
    bill C a c s = bill C a b s + bill C b c s := by
  have w : Ico a c = Ico a b ∪ Ico b c := by ext; simp; omega
  have d : Disjoint (Ico a b) (Ico b c) := by
    apply Finset.disjoint_left.mpr
    simp; intros; omega
  unfold bill
  rw [w,sum_union d]

def Tape.chain (L : Tape G X l x C a b) (R : Tape G Y y r C b c)
    (sep : Disjoint X Y) (e : UnitLink G X Y x y) :
    Tape G (X ∪ Y) l r C a c where
  plan s p := ∃ q u, L.plan s q ∧ R.plan s u ∧ p = q+u
  span := lt_trans L.span R.span
  ends := ⟨mem_union_left _ L.ends.1,mem_union_right _ R.ends.2⟩
  start := by
    intro s h
    obtain ⟨q,j⟩ := L.start (h.left R.span.le)
    obtain ⟨u,k⟩ := R.start (h.right L.span.le)
    exact ⟨_,q,u,j,k,rfl⟩
  fit := by
    rintro s p h ⟨q,u,j,k,rfl⟩
    rw [bill_add L.span.le R.span.le]
    exact (L.fit (h.left R.span.le) j).join (R.fit (h.right L.span.le) k) sep
  fixed := by
    rintro s p h ⟨q,u,j,k,rfl⟩
    have v := L.fixed (h.left R.span.le) j
    have z := R.fixed (h.right L.span.le) k
    have f := L.fit (h.left R.span.le) j
    have g := R.fit (h.right L.span.le) k
    simp [v.1,z.2,f.absent (Finset.disjoint_right.mp sep R.ends.2),
      g.absent (Finset.disjoint_left.mp sep L.ends.1)]
  passive := by
    rintro s p h ⟨q,u,j,k,rfl⟩ t dir f z w
    obtain ⟨q',j',m⟩ := L.passive (h.left R.span.le) j (z.left R.span.le) (w.left R.span.le)
    obtain ⟨u',k',n⟩ := R.passive (h.right L.span.le) k (z.right L.span.le) (w.right L.span.le)
    exact ⟨_,⟨q',u',j',k',rfl⟩,post_add e.1 m n⟩
  attack := by
    rintro s p h ⟨q,u,j,k,rfl⟩ i o hi ho g z
    have fl := (L.fit (h.left R.span.le) j).1 o
    have fr := (R.fit (h.right L.span.le) k).1 o
    rw [Pi.add_apply] at z
    rcases mem_union.mp hi with m|m <;> rcases mem_union.mp ho with n|n
    · obtain ⟨v,hv,res⟩ := L.attack (h.left R.span.le) j m n g (by omega)
      refine ⟨v,sliceL R.span.le hv,?_⟩
      intro t dir f a w alarm
      obtain ⟨q',j',s⟩ := res (a.left R.span.le) (w.left R.span.le) alarm
      obtain ⟨u',k',r⟩ := R.passive (h.right L.span.le) k (a.right L.span.le) (w.right L.span.le)
      refine ⟨_,⟨q',u',j',k',rfl⟩,?_⟩
      rw [add_sub_right_comm,add_sub_right_comm q']
      exact post_add e.1 s r
    · have eq := e.2 m n g
      have v := (R.fixed (h.right L.span.le) k).1
      rw [←eq.2] at v; omega
    · have eq := e.2 n m g.symm
      have v := (L.fixed (h.left R.span.le) j).2
      rw [←eq.1] at v; omega
    · obtain ⟨v,hv,res⟩ := R.attack (h.right L.span.le) k m n g (by omega)
      refine ⟨v,sliceR L.span.le hv,?_⟩
      intro t dir f a w alarm
      obtain ⟨q',j',s⟩ := L.passive (h.left R.span.le) j (a.left R.span.le) (w.left R.span.le)
      obtain ⟨u',k',r⟩ := res (a.right L.span.le) (w.right L.span.le) alarm
      refine ⟨_,⟨q',u',j',k',rfl⟩,?_⟩
      rw [add_sub_assoc,add_sub_assoc q']
      exact post_add e.1 s r

end EVC.Transport

namespace EVC.Transport
open OMA.S_arxiv_2504_04897 Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {D : Finset V}
  {C : Terrain} {a b z : ℤ} {l r : V} {s t : Trace} {f u v : Stream} {dir : Bool}
  {p q : Load V} {j : Turn}

def External (u v : Stream) (a b z : ℤ) (dir : Bool) (f : Stream) : Turn → Prop
  | .rest => f a = false ∧ f b = false
  | .right => dir = false ∧ f a = u z ∧ f b = v z
  | .left => dir = true ∧ f a = u (z-1) ∧ f b = v (z-1)

def Action (C : Terrain) (a b : ℤ) (u v : Stream) (z : ℤ) (j : Turn) (s t : Trace) :=
  ∃ dir f, External u v a b z dir f j ∧ Regular C a b s t dir f

def Challenge (C : Terrain) (a b : ℤ) (u v : Stream) (z : ℤ) (j : Turn) (s t : Trace)
    (i : ℤ) := ∃ dir f, External u v a b z dir f j ∧ Regular C a b s t dir f ∧ Focus C s t dir f i

theorem Post.outside (m : Post G l r a b dir f p q)
    (h : External u v a b z dir f j) : Route G (emit l r u v) z j p q := by
  unfold Route
  cases j with
  | rest =>
    obtain ⟨L,R⟩ := h
    cases dir <;> simpa [Post,exits,entries,L,R,mask] using m
  | right =>
    obtain ⟨rfl,L,R⟩ := h
    simpa only [Post,exits,entries,emit,if_false,Bool.false_eq_true,L,R] using m
  | left =>
    obtain ⟨rfl,L,R⟩ := h
    simpa only [Post,exits,entries,emit,if_true,L,R] using m

theorem Route.atRest {f : Traffic V} (h : Route G f z .rest p q) : Ship G p q := by
  simpa [Route,exits,entries] using h

structure Script (C : Terrain) (a b : ℤ) (u v : Stream) where
  steady : ℤ → Trace
  busy : ℤ → Trace → Prop
  sub : ∀ z, busy z (steady z)
  ok : ∀ ⦃z s⦄, busy z s → Sound C a b s
  go : ∀ z j, Action C a b u v z j (steady z) (steady (after j z))
  reset : ∀ ⦃z s⦄, busy z s → Action C a b u v z .rest s (steady z)
  ask : ∀ z i, i ∈ Ico a b →
    ∃ t, busy z t ∧ Challenge C a b u v z .rest (steady z) t i
  more : ∀ ⦃z s⦄, busy z s → ∀ i ∈ Ico a b,
    ∃ j t, busy (after j z) t ∧ Challenge C a b u v z j s t i

variable [Fintype V]
namespace Tape
variable (P : Tape G D l r C a b) (F : Script C a b u v)

theorem passiveRun (w : Sound C a b s) (h : P.plan s p)
    (ok : Sound C a b t) (m : Action C a b u v z j s t) :
    ∃ q, P.plan t q ∧ Route G (emit l r u v) z j p q := by
  obtain ⟨dir,f,e,g⟩ := m
  obtain ⟨q,hq,k⟩ := P.passive w h ok g
  exact ⟨q,hq,k.outside e⟩

theorem strike {x y : V} (w : Sound C a b s) (h : P.plan s p) (hx : x ∈ D)
    (hy : y ∈ D) (e : G.Adj x y) (hole : p y = 0) :
    ∃ i ∈ Ico a b, ∀ ⦃u v z j t⦄, Sound C a b t → Challenge C a b u v z j s t i →
      ∃ q, P.plan t q ∧ Route G (emit l r u v) z j (p-dot x) (q-dot y) := by
  obtain ⟨i,m,res⟩ := P.attack w h hx hy e hole
  refine ⟨i,m,?_⟩
  rintro u v z j t ok ⟨dir,f,ee,g,al⟩
  obtain ⟨q,hq,k⟩ := res ok g al
  exact ⟨q,hq,k.outside ee⟩

def play :
    Panel G D {l,r} (fun t => bill C a b (F.steady t)) (emit l r u v) where
  ready z p := P.plan (F.steady z) p
  active z p := ∃ s, F.busy z s ∧ P.plan s p
  inside := by
    intro i h; simp at h
    rcases h with rfl|rfl
    · exact P.ends.1
    · exact P.ends.2
  start := fun z => P.start (F.ok (F.sub z))
  sub := fun z p h => ⟨_,F.sub z,h⟩
  fit := by
    rintro z p ⟨s,h,w⟩
    obtain ⟨q,w',m⟩ := P.passiveRun (F.ok h) w (F.ok (F.sub z)) (F.reset h)
    exact ⟨(P.fit (F.ok h) w).1,m.atRest.same.trans (P.fit (F.ok (F.sub z)) w').2⟩
  fixed := by
    rintro z p ⟨s,h,w⟩ i hi
    have e := P.fixed (F.ok h) w
    simp at hi
    rcases hi with rfl|rfl
    · exact e.1
    · exact e.2
  go := fun z _ h j => P.passiveRun (F.ok (F.sub z)) h (F.ok (F.sub _)) (F.go z j)
  reset := by
    rintro z p ⟨s,h,w⟩
    obtain ⟨q,g,m⟩ := P.passiveRun (F.ok h) w (F.ok (F.sub z)) (F.reset h)
    exact ⟨q,g,m.atRest⟩
  openAttack := by
    intro z p h x y hx hy e hole
    obtain ⟨i,hi,res⟩ := P.strike (F.ok (F.sub z)) h hx hy e hole
    obtain ⟨t,act,al⟩ := F.ask z i hi
    obtain ⟨q,w,m⟩ := res (F.ok act) al
    exact ⟨q,⟨_,act,w⟩,m.atRest⟩
  reply := by
    rintro z p ⟨s,h,w⟩ x y hx hy e hole
    obtain ⟨i,hi,res⟩ := P.strike (F.ok h) w hx hy e hole
    obtain ⟨j,t,act,al⟩ := F.more h i hi
    obtain ⟨q,w,m⟩ := res (F.ok act) al
    exact ⟨j,q,⟨_,act,w⟩,m⟩

end Tape
end EVC.Transport

namespace EVC.Transport.Zone
open Finset
variable {d h : ℕ} {s : Stream} {t i j k : ℤ} {a b : Trace}

def loc (d h : ℕ) : Terrain := ⟨fun i => if i=0 then d else h,fun i => i=0⟩
def lo (d : ℕ) := -(d:ℤ)
def hi (d : ℕ) := (d:ℤ)+1

def cut (s : Stream) (t i : ℤ) := s (if i ≤ 0 then t-i else t-i+1)
def bit (s : Stream) (t i : ℤ) : Bool :=
  if i = 0 then false else s (if i < 0 then t-i-1 else t-i)
def std (s : Stream) (d h : ℕ) (t : ℤ) : Trace := fun i => ⟨bit s t i,(loc d h).height i⟩
def inp (s : Stream) (d : ℕ) (t : ℤ) := cut s t (lo d)
def out (s : Stream) (d : ℕ) (t : ℤ) := cut s t (hi d)
def off : Stream := fun _ => false

def Dense (s : Stream) (d : ℕ) := ∀ t : ℤ, ∃ i, t ≤ i ∧ i < t + 2*d ∧ s i
def Candidate (s : Stream) (d : ℕ) (t j : ℤ) :=
  j ∈ Ico (lo d) (hi d) ∧ bit s t j = true ∧
    ∀ i, i.natAbs < j.natAbs → bit s t i = false

theorem side (p : Candidate s d t j) : j ≠ 0 := by
  rintro rfl
  have e := p.2.1
  simp [bit] at e

theorem range (p : Candidate s d t j) : j.natAbs ≤ d := by
  have h := p.1
  simp [lo,hi] at h
  omega

theorem near (p : Dense s d) (t : ℤ) : ∃ j, Candidate s d t j := by
  let S := (Ico (lo d) (hi d)).filter fun i => bit s t i = true
  have ne : S.Nonempty := by
    obtain ⟨k,a,b,e⟩ := p (t-d)
    by_cases m : k < t
    · refine ⟨t-k,mem_filter.mpr ⟨by simp [lo,hi]; omega,?_⟩⟩
      rw [bit,if_neg (by omega : t-k≠0),if_neg (by omega : ¬ t-k<0),
        show t-(t-k) = k by omega,e]
    · refine ⟨t-k-1,mem_filter.mpr ⟨by simp [lo,hi]; omega,?_⟩⟩
      rw [bit,if_neg (by omega : t-k-1≠0),if_pos (by omega : t-k-1<0),
        show t-(t-k-1)-1 = k by omega,e]
  obtain ⟨j,m,b⟩ := Finset.exists_min_image S Int.natAbs ne
  obtain ⟨a,z⟩ := mem_filter.mp m
  refine ⟨j,a,z,?_⟩
  intro i h
  apply Bool.eq_false_iff.mpr
  intro e
  have r := a
  simp [lo,hi] at r
  exact (Nat.not_le.mpr h) (b i (mem_filter.mpr ⟨by simp [lo,hi]; omega,e⟩))

theorem cut_in (n : i ≠ 0) : cut s t i = bit s (t+1) i := by
  unfold cut bit
  rw [if_neg n]
  congr 1
  split_ifs <;> omega

theorem cut_out (n : i ≠ 0) : cut s t (i+1) = bit s t i := by
  unfold cut bit
  rw [if_neg n]
  congr 1
  split_ifs <;> omega

theorem inactive (a : Trace) (C : Terrain) (x y z : ℤ) (u v : Stream) :
    Action C x y u v z .rest a a := by
  refine ⟨false,off,⟨rfl,rfl⟩,?_⟩
  intro i _
  simp [Rule,takeAt,giveAt,off]

theorem hold {C : Terrain} {x y z : ℤ} {u v : Stream} (e : (a i).on = true) :
    Challenge C x y u v z .rest a a i := by
  refine ⟨false,off,⟨rfl,rfl⟩,?_,?_⟩
  · intro j _
    simp [Rule,takeAt,giveAt,off]
  · simp [Focus,Alert,e,takeAt,giveAt,off]

theorem Rule_reverse {P : Prop} {a b : Level} {i j : Bool}
    (w : Rule P a b i j) : Rule P b a j i := by
  obtain ⟨s,e⟩ := w
  refine ⟨s.symm,?_⟩
  rintro rfl
  cases h : b.on
  · right
    rw [h] at s
    cases v : a.on <;> cases j <;> simp [v] at s
    exact (e rfl).resolve_left (by simp [v])
  · exact .inl rfl

theorem back {C : Terrain} {x y : ℤ} {u : Bool} {f : Stream}
    (m : Regular C x y a b u f) : Regular C x y b a (!u) f := by
  intro k e
  cases u <;> exact Rule_reverse (m k e)

theorem steady_go (s : Stream) (t : ℤ) (d h : ℕ) :
    Regular (loc d h) (lo d) (hi d) (std s d h t) (std s d h (t+1)) false (cut s t) := by
  intro i _
  by_cases e : i=0
  · subst i
    simp [std,Rule,bit,cut,takeAt,giveAt,loc]
  · simp [std,Rule,takeAt,giveAt,cut_in e,cut_out e,add_comm]
    exact Or.inl

theorem go (s : Stream) (d h : ℕ) (t : ℤ) (j : Turn) :
    Action (loc d h) (lo d) (hi d) (inp s d) (out s d) t j
      (std s d h t) (std s d h (after j t)) := by
  cases j
  · exact inactive _ _ _ _ _ _ _
  · exact ⟨false,_,⟨rfl,rfl,rfl⟩,steady_go s t d h⟩
  · have e := back (steady_go s (t-1) d h)
    rw [sub_add_cancel] at e
    exact ⟨true,_,⟨rfl,rfl,rfl⟩,e⟩

end EVC.Transport.Zone

namespace EVC.Transport.Zone
open Finset
variable {d h : ℕ} {s : Stream} {t i j k : ℤ} {a b : Trace}

def nxt (j : ℤ) := if j < 0 then j+1 else j-1
def edge (j : ℤ) := if j < 0 then j+1 else j
def backwards (j : ℤ) : Bool := decide (0 < j)
def jump (j i : ℤ) : Bool := decide (i = edge j)
def edit (j : ℤ) (u : Stream) (i : ℤ) :=
  if i=j then false else if i=nxt j then true else u i
def pre (s : Stream) (h : ℕ) (t j : ℤ) : Trace := fun i =>
  ⟨edit j (bit s t) i,if i=0 then j.natAbs-1 else h⟩
def shift (j : ℤ) : Turn := if j < 0 then .right else .left
def whenAt (t j : ℤ) := if j < 0 then t+1 else t-1

theorem shorter (x : j ≠ 0) : (nxt j).natAbs+1 = j.natAbs := by
  unfold nxt
  split <;> omega

theorem fill (p : Candidate s d t j) : bit s t (nxt j) = false :=
  p.2.2 _ (by have := shorter (side p); omega)

theorem pre_ok (le : 0 < h) (p : Candidate s d t j) :
    Sound (loc d h) (lo d) (hi d) (pre s h t j) := by
  intro i _
  have e := side p
  have r := range p
  have k := shorter e
  by_cases eq : i=0
  · subst i
    by_cases z : nxt j = 0
    · simp [LegalLevel,loc,pre,edit,Ne.symm e,z]
    · intro _
      simp [loc,pre]
      omega
  · simp [pre,loc,LegalLevel,eq]; omega

theorem jump_ends (p : Candidate s d t j) :
    jump j (lo d) = false ∧ jump j (hi d) = false := by
  have b := p.1
  have x := side p
  simp [lo,hi] at b
  by_cases z : j<0 <;> simp [jump,lo,hi,edge,z] <;> omega

theorem give_jump (n : j ≠ 0) :
    giveAt (jump j) (backwards j) i = decide (i=j) := by
  unfold giveAt jump backwards edge
  split_ifs <;> simp_all only [decide_eq_true_eq,not_lt] <;> simp <;> omega

theorem take_jump (n : j ≠ 0) :
    takeAt (jump j) (backwards j) i = decide (i=nxt j) := by
  unfold takeAt jump backwards edge nxt
  split_ifs <;> simp_all only [decide_eq_true_eq,not_lt] <;> simp <;> omega

theorem jumping (p : Candidate s d t j) (h : ℕ) :
    Regular (loc d h) (lo d) (hi d) (std s d h t) (pre s h t j) (backwards j) (jump j) := by
  intro i _
  have n := side p
  have e : j ≠ nxt j := by have := shorter n; omega
  rw [give_jump n,take_jump n]
  by_cases a : i=j
  · subst i; simp [Rule,std,pre,edit,e,p.2.1]
  by_cases b : i=nxt j
  · subst i; simp [Rule,std,pre,edit,a,fill p]
  simp [Rule,std,pre,edit,a,b]

theorem wake (p : Candidate s d t j) (h : ℕ) :
    Challenge (loc d h) (lo d) (hi d) (inp s d) (out s d) t .rest
      (std s d h t) (pre s h t j) 0 := by
  refine ⟨_,_,jump_ends p,jumping p h,?_⟩
  have n := side p
  have r := range p
  unfold Focus
  rw [give_jump n,take_jump n]
  simp [Alert,std,bit,pre,Ne.symm n,loc]
  intros; omega

theorem reset (p : Candidate s d t j) (h : ℕ) :
    Action (loc d h) (lo d) (hi d) (inp s d) (out s d) t .rest
      (pre s h t j) (std s d h t) :=
  ⟨_,_,jump_ends p,back (jumping p h)⟩

theorem approaching (p : Candidate s d t j) (e : nxt j ≠ 0) :
    Candidate s d (whenAt t j) (nxt j) := by
  have s0 := side p
  have sk := shorter s0
  have r := range p
  refine ⟨by simp [lo,hi]; omega,?_,?_⟩
  · have t0 : (if nxt j < 0 then whenAt t j - nxt j - 1 else whenAt t j - nxt j) =
        (if j < 0 then t-j-1 else t-j) := by
      unfold nxt at e
      unfold whenAt nxt
      split_ifs at * <;> omega
    rw [bit,if_neg e,t0]
    simpa [bit,s0] using p.2.1
  intro i b
  by_cases z : i=0
  · simp [bit,z]
  let q := if j < 0 then i-1 else i+1
  by_cases c : j<0 ∧ i=1
  · have m := p.2.2 (-1) (by omega)
    simp [bit,whenAt,c.1,c.2] at m ⊢
    simpa using m
  by_cases a : 0<j ∧ i= -1
  · have m := p.2.2 1 (by omega)
    simp [bit,whenAt,not_lt.mpr a.1.le,a.2] at m ⊢
    simpa using m
  have nq : q ≠ 0 := by unfold q; split_ifs <;> omega
  have l : q.natAbs < j.natAbs := by unfold q; split_ifs <;> omega
  have m := p.2.2 q l
  have t0 : (if i<0 then whenAt t j-i-1 else whenAt t j-i) =
      (if q<0 then t-q-1 else t-q) := by
    unfold q whenAt
    split_ifs <;> omega
  rw [bit,if_neg z,t0]
  simpa only [bit,if_neg nq] using m

end EVC.Transport.Zone

namespace EVC.Transport.Zone
open Finset
variable {d h : ℕ} {s : Stream} {t i j k : ℤ} {a b : Trace}

def roll (s : Stream) (t j : ℤ) := cut s (if j < 0 then t else t-1)
def surge (s : Stream) (t j i : ℤ) :=
  if i = edge j then false else if i = edge (nxt j) then true else roll s t j i

theorem rollOut (p : Candidate s d t j) (w : nxt j ≠ 0) (i : ℤ) :
    giveAt (roll s t j) (backwards j) i = bit s t i := by
  have x := side p
  have len : 1 < j.natAbs := by have := shorter x; omega
  by_cases b : j < 0
  · simp only [roll,if_pos b,backwards,decide_eq_false (show ¬ 0 < j by omega),
      giveAt,Bool.false_eq_true,if_false]
    by_cases z : i=0
    · subst i
      have m := p.2.2 (-1) (by omega)
      simp [cut,bit] at m ⊢
      exact m
    exact cut_out z
  · simp only [roll,if_neg b,backwards,decide_eq_true (show 0 < j by omega),
      giveAt,if_true]
    by_cases z : i=0
    · subst i
      have m := p.2.2 1 (by omega)
      simpa [bit,cut] using m
    rw [cut_in z,sub_add_cancel]

theorem rollIn (p : Candidate s d t j) (w : nxt j ≠ 0) (i : ℤ) :
    takeAt (roll s t j) (backwards j) i = bit s (whenAt t j) i := by
  have x := side p
  have len : 1 < j.natAbs := by have := shorter x; omega
  by_cases b : j < 0
  · simp only [whenAt,roll,if_pos b,backwards,decide_eq_false (show ¬ 0 < j by omega),
      takeAt,Bool.false_eq_true,if_false]
    by_cases z : i=0
    · subst i
      have m := p.2.2 (-1) (by omega)
      simpa [bit,cut] using m
    exact cut_in z
  · simp only [whenAt,roll,if_neg b,backwards,decide_eq_true (show 0 < j by omega),
      takeAt,if_true]
    by_cases z : i=0
    · subst i
      have m := p.2.2 1 (by omega)
      simpa [bit,cut] using m
    exact cut_out z

theorem surgeOut (p : Candidate s d t j) (w : nxt j ≠ 0) (i : ℤ) :
    giveAt (surge s t j) (backwards j) i = edit j (bit s t) i := by
  have x := side p
  unfold edit
  rw [← rollOut p w]
  unfold giveAt backwards surge edge
  simp only [decide_eq_true_eq]
  unfold nxt at w ⊢
  split_ifs at * <;> first | rfl | omega

theorem surgeIn (p : Candidate s d t j) (w : nxt j ≠ 0) (i : ℤ) :
    takeAt (surge s t j) (backwards j) i = edit (nxt j) (bit s (whenAt t j)) i := by
  have x := side p
  unfold edit
  rw [← rollIn p w]
  unfold takeAt backwards surge edge
  simp only [decide_eq_true_eq]
  unfold nxt at w ⊢
  split_ifs at * <;> first | rfl | omega

theorem surgeBorder (p : Candidate s d t j) (w : nxt j ≠ 0) :
    External (inp s d) (out s d) (lo d) (hi d) t (backwards j) (surge s t j) (shift j) := by
  have q := approaching p w
  obtain ⟨a,b⟩ := jump_ends p
  obtain ⟨c,e⟩ := jump_ends q
  simp only [jump,decide_eq_false_iff_not] at a b c e
  have x := side p
  by_cases g : j<0
  · simp [shift,g,External,backwards,show ¬ 0 < j by omega,surge,a,b,c,e,roll,inp,out]
  · simp [shift,g,External,backwards,show 0 < j by omega,surge,a,b,c,e,roll,inp,out]

theorem urgent (p : Candidate s d t j) (w : nxt j ≠ 0) (h : ℕ) :
    Challenge (loc d h) (lo d) (hi d) (inp s d) (out s d) t (shift j)
      (pre s h t j) (pre s h (whenAt t j) (nxt j)) 0 := by
  refine ⟨_,_,surgeBorder p w,?_,?_⟩
  · intro i _
    rw [surgeOut p w,surgeIn p w]
    simp only [Rule,pre,add_comm]
    exact ⟨True.intro,Or.inl⟩
  · have n := side p
    have z : edit j (bit s t) 0 = false := by simp [edit,Ne.symm n,Ne.symm w,bit]
    have l := shorter n
    unfold Focus
    rw [surgeOut p w,z]
    refine ⟨rfl,fun _ => ⟨fun _ => ?_,fun _ => .inr rfl⟩⟩
    simp [pre]
    omega

end EVC.Transport.Zone

namespace EVC.Transport.Zone
open Finset
variable {d h k : ℕ} {s : Stream} {t i j : ℤ} {a b : Trace}

def lowerAge (a : Trace) (i : ℤ) (k : ℕ) : Trace := fun j =>
  ⟨(a j).on,if j=i then k else (a j).age⟩

def Arrival (s : Stream) (t i : ℤ) (k : ℕ) : Prop :=
  ∃ u, t < u ∧ u < t + k ∧ bit s u i

def Busy (s : Stream) (d h : ℕ) (t : ℤ) (a : Trace) :=
  a = std s d h t ∨
  (∃ i k, i ≠ 0 ∧ k ≤ h ∧ Arrival s t i k ∧ a = lowerAge (std s d h t) i k) ∨
  ∃ j, Candidate s d t j ∧ a = pre s h t j

theorem arrive (de : Dense s d) (ht : 2*d+2 ≤ h) (x : i ≠ 0) (t : ℤ) :
    Arrival s t i (h-1) := by
  by_cases a : i<0
  · obtain ⟨v,u,w,f⟩ := de (t-i)
    refine ⟨v+i+1,by omega,by omega,?_⟩
    rw [bit,if_neg x,if_pos a,show v+i+1-i-1=v by omega,f]
  · obtain ⟨v,u,w,f⟩ := de (t-i+1)
    refine ⟨v+i,by omega,by omega,?_⟩
    rw [bit,if_neg x,if_neg a,show v+i-i=v by omega,f]

theorem busy_ok (dd : 0<d) (ht : 2*d+2 ≤ h) (f : Busy s d h t a) :
    Sound (loc d h) (lo d) (hi d) a := by
  rcases f with rfl|⟨i,k,n,l,⟨r,u,v,_⟩,rfl⟩|⟨j,p,rfl⟩
  · intro i _ _
    simp [std,loc]
    split <;> omega
  · intro j _ _
    simp [lowerAge,std,loc]
    split_ifs <;> omega
  exact pre_ok (by omega) p

theorem congruent {C : Terrain} {l r : ℤ} {m : Bool} {w : Stream} {u v : Trace}
    (x : ∀ i, (a i).on = (u i).on) (y : ∀ i, (b i).on = (v i).on)
    (f : Regular C l r u v m w) : Regular C l r a b m w := by
  intro i e
  have r := f i e
  unfold Rule
  rw [x,y]
  exact r

theorem clear (f : Busy s d h t a) :
    Action (loc d h) (lo d) (hi d) (inp s d) (out s d) t .rest a (std s d h t) := by
  rcases f with rfl|⟨i,k,_,_,_,rfl⟩|⟨j,p,rfl⟩
  · exact inactive _ _ _ _ _ _ _
  · refine ⟨false,off,⟨rfl,rfl⟩,?_⟩
    intro l _
    simp [Rule,lowerAge,takeAt,giveAt,off]
  · exact reset p _

theorem ordinary (de : Dense s d) (ht : 2*d+2 ≤ h) (f : Busy s d h t a)
    (x : i ≠ 0) (inside : i ∈ Ico (lo d) (hi d)) (empty : (a i).on = false) (old : (a i).age = h) :
    ∃ b, Busy s d h t b ∧
      Challenge (loc d h) (lo d) (hi d) (inp s d) (out s d) t .rest a b i := by
  let b := lowerAge (std s d h t) i (h-1)
  obtain ⟨dir,w,c,r⟩ := clear f
  have reg : Regular (loc d h) (lo d) (hi d) a b dir w :=
    congruent (fun _ => rfl) (fun _ => rfl) r
  refine ⟨b,.inr (.inl ⟨i,_,x,by omega,arrive de ht x t,rfl⟩),dir,w,c,reg,?_⟩
  have no : giveAt w dir i = false := by
    apply Bool.eq_false_iff.mpr
    have e := (r i inside).2
    exact fun j => (e j).elim (fun u => Bool.noConfusion (empty.symm.trans u)) x
  exact ⟨no,fun _ => ⟨fun _ => by simp [b,lowerAge,old]; omega,fun _ => .inl (by omega)⟩⟩

theorem progress (x : i ≠ 0) (z : bit s t i = false) (le : k ≤ h) (a : Arrival s t i k) :
    ∃ b, Busy s d h (t+1) b ∧
      Challenge (loc d h) (lo d) (hi d) (inp s d) (out s d) t .right
        (lowerAge (std s d h t) i k) b i := by
  obtain ⟨u,g,m,e⟩ := a
  have good := steady_go s t d h
  have hit : giveAt (cut s t) false i = false := (cut_out x).trans z
  have enough : 2 ≤ k := by omega
  by_cases q : bit s (t+1) i = true
  · refine ⟨_,.inl rfl,false,cut s t,⟨rfl,rfl,rfl⟩,?_,?_⟩
    · exact congruent (fun _ => rfl) (fun _ => rfl) good
    refine ⟨hit,fun _ => ⟨?_,fun _ => .inl ?_⟩⟩
    · change cut s t i = false → _
      rw [cut_in x,q]; intro h; contradiction
    · simpa [lowerAge] using enough
  have ugt : t+1 < u := by
    have neq : u ≠ t+1 := fun r => q (r ▸ e)
    omega
  refine ⟨_,.inr (.inl ⟨i,k-1,x,by omega,⟨u,ugt,by omega,e⟩,rfl⟩),false,
    cut s t,⟨rfl,rfl,rfl⟩,?_,?_⟩
  · exact congruent (fun _ => rfl) (fun _ => rfl) good
  exact ⟨hit,fun _ => ⟨fun _ => by simp [lowerAge]; omega,fun _ => .inl (by simp [lowerAge]; omega)⟩⟩

end EVC.Transport.Zone

namespace EVC.Transport.Zone
open Finset
variable {d h k : ℕ} {s : Stream} {t i j : ℤ} {a b : Trace}

theorem hit (de : Dense s d) (ht : 2*d+2 ≤ h) (t i : ℤ) (e : i ∈ Ico (lo d) (hi d)) :
    ∃ b, Busy s d h t b ∧
      Challenge (loc d h) (lo d) (hi d) (inp s d) (out s d) t .rest (std s d h t) b i := by
  by_cases z : i=0
  · subst i
    obtain ⟨j,w⟩ := near de t
    exact ⟨_,.inr (.inr ⟨_,w,rfl⟩),wake w h⟩
  by_cases g : (std s d h t i).on = true
  · exact ⟨_,.inl rfl,hold g⟩
  exact ordinary de ht (.inl rfl) z e (Bool.eq_false_iff.mpr g) (by simp [std,loc,z])

theorem again (de : Dense s d) (ht : 2*d+2 ≤ h) (f : Busy s d h t a)
    (i : ℤ) (e : i ∈ Ico (lo d) (hi d)) :
    ∃ m b, Busy s d h (after m t) b ∧
      Challenge (loc d h) (lo d) (hi d) (inp s d) (out s d) t m a b i := by
  by_cases high : (a i).on = true
  · exact ⟨.rest,a,f,hold high⟩
  have low := Bool.eq_false_iff.mpr high
  by_cases z : i=0
  · subst i
    rcases f with rfl | ⟨k,n,x,l,m,rfl⟩ | ⟨j,p,rfl⟩
    · exact ⟨.rest,hit de ht t _ e⟩
    · obtain ⟨b,w,dir,v,hw,g,h0⟩ := hit de ht t _ e
      refine ⟨.rest,b,w,dir,v,hw,?_,?_⟩
      · exact congruent (fun _ => rfl) (fun _ => rfl) g
      · simpa only [Focus,Alert,lowerAge,if_neg (Ne.symm x)] using h0
    · have ne : nxt j ≠ 0 := by
        intro h0
        simp [pre,edit,h0,Ne.symm (side p)] at low
      have w : after (shift j) t = whenAt t j := by unfold shift whenAt; split <;> rfl
      refine ⟨shift j,_,?_,urgent p ne h⟩
      rw [w]; exact .inr (.inr ⟨_,approaching p ne,rfl⟩)
  by_cases age : (a i).age = h
  · exact ⟨.rest,ordinary de ht f z e low age⟩
  rcases f with rfl | ⟨k,n,x,l,m,rfl⟩ | ⟨j,p,rfl⟩
  · simp [std,loc,z] at age
  · by_cases c : i=k
    · subst k
      exact ⟨.right,progress z low l m⟩
    · simp [lowerAge,c,std,loc,z] at age
  · simp [pre,z] at age

def service (s : Stream) (d h : ℕ) (dd : 0<d) (de : Dense s d) (ht : 2*d+2 ≤ h) :
    Script (loc d h) (lo d) (hi d) (inp s d) (out s d) where
  steady := std s d h
  busy := Busy s d h
  sub := fun _ => .inl rfl
  ok := fun _ _ f => busy_ok dd ht f
  go := go s d h
  reset := fun _ _ f => clear f
  ask := hit de ht
  more := fun _ _ f => again de ht f

theorem channel {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {D : Finset V}
    {l r : V} (L : Tape G D l r (loc d h) (lo d) (hi d))
    (dd : 0<d) (de : Dense s d) (ht : 2*d+2 ≤ h) :
    Channel G D l r (fun t => bill (loc d h) (lo d) (hi d) (std s d h t)) (inp s d) (out s d) :=
  ⟨Tape.play L (service s d h dd de ht)⟩

end EVC.Transport.Zone

/-
An alternating path and two storage pieces couple the forced path current to
the clock of the return schedule. Each branch pin can defend its interior locally.
-/

namespace EVC.Transport
open OMA.S_arxiv_2504_04897 Finset EVC.Delay
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {D X Y : Finset V} {n m : ℕ} {x y l r : V}

def tip (x y : V) (b : Bool) := if b then y else x

structure Roller (G : SimpleGraph V) (D : Finset V) (x y : V) (n : ℕ) where
  pos : Bool → Load V
  fit : ∀ b, Fit D n (pos b)
  ends : ∀ b, tip x y b ∈ D
  top : ∀ b, pos b (tip x y b) = 1
  go : ∀ b c, Ship G (pos b - mask c (tip x y b)) (pos (!b) - mask c (tip x y (!b)))
  serve : ∀ b, ∀ ⦃i j⦄, i ∈ D → j ∈ D → G.Adj i j → pos b j = 0 →
    ∃ c, Ship G (pos b - mask c (tip x y b) - dot i)
      (pos (!b) - mask c (tip x y (!b)) - dot j)

namespace Roller
def pair (e : G.Adj x y) : Roller G {x,y} x y 1 where
  pos b := dot (tip x y b)
  fit := by
    intro b
    refine ⟨fun i => ?_,by simp [dot]⟩
    by_cases z : tip x y b = i
    · subst i; cases b <;> simp [tip,dot,occ]
    · simp [dot,z,occ]; split <;> omega
  ends := by intro b; cases b <;> simp [tip]
  top := fun _ => by simp [dot]
  go := by
    intro b c
    cases c
    · simp only [mask,Bool.false_eq_true,if_false,sub_zero]
      cases b
      · exact .link e
      · exact .link e.symm
    · simp only [mask,if_true,sub_self]; exact .empty
  serve := by
    intro b i j hi hj g z
    refine ⟨false,?_⟩
    have ne := e.ne
    have d := g.ne
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> cases b <;>
      simp [mask,tip,dot,Ne.symm ne,ne] at z d ⊢ <;> exact .empty

omit [Fintype V] in
theorem zip {p q u v : Load V} {c d : Bool}
    (e : G.Adj x y)
    (h : Ship G (p-mask c (tip l x d)) (q-mask c (tip l x (!d))))
    (w : Ship G (u-mask c (tip y r d)) (v-mask c (tip y r (!d)))) :
    Ship G ((p+u)-mask c (tip l r d)) ((q+v)-mask c (tip l r (!d))) := by
  cases c
  · simp only [mask,Bool.false_eq_true,if_false,sub_zero] at *
    exact h.add w
  · cases d
    · exact ((h.add w).add (.link e.symm)).cast
        (by simp [tip,mask]; abel) (by simp [tip,mask]; abel)
    · exact ((h.add w).add (.link e)).cast
        (by simp [tip,mask]; abel) (by simp [tip,mask]; abel)

def chain (P : Roller G X l x n) (Q : Roller G Y y r m) (sep : Disjoint X Y)
    (edge : UnitLink G X Y x y) : Roller G (X ∪ Y) l r (n+m) where
  pos b := P.pos b + Q.pos b
  fit b := (P.fit b).join (Q.fit b) sep
  ends := by
    rintro (_|_)
    · exact mem_union_left _ (P.ends false)
    · exact mem_union_right _ (Q.ends true)
  top := by
    rintro (_|_)
    · exact (congrArg₂ (·+·) (P.top false)
        ((Q.fit false).absent (Finset.disjoint_left.mp sep (P.ends false)))).trans (add_zero _)
    · exact (congrArg₂ (·+·)
        ((P.fit true).absent (Finset.disjoint_right.mp sep (Q.ends true)))
        (Q.top true)).trans (zero_add _)
  go := fun b c => zip edge.1 (P.go b c) (Q.go b c)
  serve := by
    intro b i j hi hj e z
    rw [Pi.add_apply] at z
    have z1 := (P.fit b).1 j
    have z2 := (Q.fit b).1 j
    rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with h|h
    · obtain ⟨c,g⟩ := P.serve b a h e (by omega)
      rw [sub_right_comm,sub_right_comm (P.pos (!b))] at g
      refine ⟨c,?_⟩
      rw [sub_right_comm,sub_right_comm (P.pos (!b)+Q.pos (!b)),add_sub_right_comm,
        add_sub_right_comm (P.pos (!b))]
      exact zip edge.1 g (Q.go b c)
    · obtain ⟨rfl,rfl⟩ := edge.2 a h e
      cases b
      · have s : Q.pos false j = 1 := Q.top false
        omega
      · exact ⟨true,((P.go true true).add (Q.go true true)).cast
          (by simp [tip,mask]; abel) (by simp [tip,mask]; abel)⟩
    · obtain ⟨rfl,rfl⟩ := edge.2 h a e.symm
      cases b
      · exact ⟨true,((P.go false true).add (Q.go false true)).cast
          (by simp [tip,mask]; abel) (by simp [tip,mask]; abel)⟩
      · have s : P.pos true j = 1 := P.top true
        omega
    · obtain ⟨c,g⟩ := Q.serve b a h e (by omega)
      rw [sub_right_comm,sub_right_comm (Q.pos (!b))] at g
      refine ⟨c,?_⟩
      rw [sub_right_comm,sub_right_comm (P.pos (!b)+Q.pos (!b)),add_sub_assoc,
        add_sub_assoc (P.pos (!b))]
      exact zip edge.1 (P.go b c) g

end Roller
end EVC.Transport

namespace EVC.Transport
open OMA.S_arxiv_2504_04897 Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {D S : Finset V} {x y u v : V} {a b : Bool} {p : Load V} {n m : ℕ}

theorem occ_in (h : x ∉ S) : occ (insert x S) = dot x + occ S := by
  funext i
  by_cases w : x = i
  · subst i; simp [occ,dot,h]
  · simp [occ,dot,w,Ne.symm w]

theorem occ_out (h : x ∈ S) : occ S = dot x + occ (S.erase x) := by
  rw [← occ_in (notMem_erase _ _),insert_erase h]

theorem park (G : SimpleGraph V) (S : Finset V) : Ship G (occ S) (occ S) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show occ (∅ : Finset V) = 0 by funext i; simp [occ]]
    exact .empty
  | @insert x S h ih => rw [occ_in h]; exact (Ship.stay x).add ih

structure Pocket (G : SimpleGraph V) (S : Finset V) (x y : V) : Prop where
  dist : x ≠ y
  apart : Disjoint {x,y} S
  big : 3 ≤ S.card
  near : ∀ i ∈ S, G.Adj x i ∧ G.Adj y i
  indep : ∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j

def Stock (S : Finset V) (x y : V) (k : ℕ) (p : Load V) :=
  ∃ A : Finset V, A ⊆ S ∧ A.card = k ∧ p = dot x + dot y + occ A

namespace Pocket
variable (H : Pocket G S x y)
include H

theorem init : ∃ p, Stock S x y 2 p := by
  obtain ⟨A,sub,card⟩ := Finset.exists_subset_card_eq (show 2 ≤ S.card by have := H.big; omega)
  exact ⟨_,A,sub,card,rfl⟩

theorem fit [Fintype V] (h : Stock S x y n p) : Fit ({x,y} ∪ S) (2+n) p := by
  obtain ⟨A,h,rfl,rfl⟩ := h
  have k : Fit S A.card (occ A) := by
    refine ⟨?_,by simp [occ]⟩
    intro i
    by_cases hi : i ∈ A
    · simp [occ,hi,h hi]
    · simp [occ,hi]; split <;> omega
  exact ((fit_dot x).join (fit_dot y) (by simp [H.dist])).join k H.apart

theorem secure (h : Stock S x y n p) : Secured {x,y} p := by
  obtain ⟨A,h,rfl,rfl⟩ := h
  intro i hi
  have e : i ∉ A := fun w => Finset.disjoint_left.mp H.apart hi (h w)
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl <;> simp [dot,occ,e,H.dist,H.dist.symm]

theorem adjust (h : Stock S x y n p) (lo : 0 < n) (hi : m ≤ 3)
    (i : Bool) (flow : m+a.toNat=n+b.toNat) :
    ∃ q, Stock S x y m q ∧
      Ship G (p-mask a (tip x y i)) (q-mask b (tip x y (!i))) := by
  obtain ⟨A,h,rfl,rfl⟩ := h
  obtain ⟨l,hl⟩ := card_pos.mp lo
  have edge (i : Bool) (j : V) (hj : j ∈ S) : G.Adj (tip x y i) j := by
    cases i
    · exact (H.near _ hj).1
    · exact (H.near _ hj).2
  have both : dot x + dot y = dot (tip x y i) + dot (tip x y (!i)) := by
    cases i
    · rfl
    · exact add_comm _ _
  cases a <;> cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] at flow
  · have : m = A.card := by omega
    subst m
    exact ⟨_,⟨A,h,rfl,rfl⟩,by simp only [mask,Bool.false_eq_true,if_false,sub_zero]
                              exact ((Ship.stay x).add (.stay y)).add (park G A)⟩
  · obtain ⟨j,hj,ne⟩ := exists_mem_notMem_of_card_lt_card
      (show A.card < S.card by have := H.big; omega)
    refine ⟨_,⟨insert j A,insert_subset hj h,by rw [card_insert_of_notMem ne]; omega,rfl⟩,?_⟩
    rw [both,occ_in ne]
    exact (((Ship.stay (tip x y i)).add (.link (edge (!i) j hj))).add (park G A)).cast
      (by simp [mask]) (by simp [mask]; abel)
  · refine ⟨_,⟨A.erase l,(erase_subset _ _).trans h,by rw [card_erase_of_mem hl]; omega,rfl⟩,?_⟩
    rw [both,occ_out hl]
    exact (((Ship.stay (tip x y (!i))).add (.link (edge i l (h hl)).symm)).add
      (park G (A.erase l))).cast (by simp [mask]; abel) (by simp [mask]; abel)
  · have : m = A.card := by omega
    subst m
    refine ⟨_,⟨A,h,rfl,rfl⟩,?_⟩
    rw [both,occ_out hl]
    exact (((Ship.link (edge (!i) l (h hl))).add (.link (edge i l (h hl)).symm)).add
      (park G (A.erase l))).cast (by simp [mask]; abel) (by simp [mask]; abel)

theorem serve (h : Stock S x y n p) (lo : 0 < n)
    (hu : u ∈ ({x,y} ∪ S : Finset V)) (hv : v ∈ ({x,y} ∪ S : Finset V))
    (e : G.Adj u v) (z : p v = 0) :
    ∃ q, Stock S x y n q ∧ Ship G (p-dot u) (q-dot v) := by
  have sn := H.secure h
  rcases mem_union.mp hv with r|r
  · have := sn _ r; omega
  obtain ⟨A,h,rfl,rfl⟩ := h
  have nv : v ∉ A := by
    intro s
    simp only [Pi.add_apply,dot,occ,if_pos s] at z
    split_ifs at z <;> omega
  obtain ⟨l,hl⟩ := card_pos.mp lo
  have w : v ∉ A.erase l := fun t => nv (mem_of_mem_erase t)
  refine ⟨_,⟨insert v (A.erase l),insert_subset r ((erase_subset _ _).trans h),
    by rw [card_insert_of_notMem w,card_erase_of_mem hl]; omega,rfl⟩,?_⟩
  rw [occ_in w,occ_out hl]
  rcases mem_union.mp hu with k|k
  · simp only [mem_insert,mem_singleton] at k
    rcases k with rfl|rfl
    · exact (((Ship.stay y).add (.link (H.near l (h hl)).1.symm)).add
        (park G (A.erase l))).cast (by abel) (by abel)
    · exact (((Ship.stay x).add (.link (H.near l (h hl)).2.symm)).add
        (park G (A.erase l))).cast (by abel) (by abel)
  · exact (H.indep _ k _ r e).elim

end Pocket
end EVC.Transport

namespace EVC.Transport
open OMA.S_arxiv_2504_04897 Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {D S T : Finset V} {x y u v : V} {a b : Bool} {p : Load V} {n m : ℕ} {i o : Bool → V}

theorem Stock.parked (h : Stock S x y n p) (G : SimpleGraph V) : Ship G p p := by
  obtain ⟨A,_,_,rfl⟩ := h
  exact ((Ship.stay x).add (.stay y)).add (park G A)

abbrev safe (n : ℕ) := 1 ≤ n ∧ n ≤ 3

abbrev Flux (d c r : Bool) (n m : ℕ) :=
  m + (if d then r else c).toNat = n + (if d then c else r).toNat

abbrev House (o i : Bool → V) (d : Bool) (S : Finset V) :=
  ({i d,o d} ∪ S : Finset V)

variable [Fintype V]
structure Bank (G : SimpleGraph V) (D : Finset V) (i o : Bool → V) where
  held : ℕ → Load V → Prop
  inside : ∀ d, o d ∈ D
  init : ∃ p, held 2 p
  fit : ∀ ⦃n p⦄, safe n → held n p → Fit D 8 p
  fixed : ∀ ⦃n p⦄, held n p → ∀ d, p (i d) = 1 ∧ p (o d) = 1
  hold : ∀ ⦃n p⦄, held n p → Ship G p p
  serve : ∀ ⦃n p⦄, safe n → held n p → ∀ ⦃x y⦄, x ∈ D → y ∈ D → G.Adj x y → p y = 0 →
    ∃ q, held n q ∧ Ship G (p-dot x) (q-dot y)
  move : ∀ ⦃d c r n m p⦄, safe n → safe m → held n p → Flux d c r n m →
    ∃ q, held m q ∧ Ship G (p - mask c (i (!d)) - mask r (o d))
      (q - mask c (i d) - mask r (o (!d)))

def Bank.pair (L : Pocket G S (i false) (o false)) (R : Pocket G T (i true) (o true))
    (dis : Disjoint (House o i false S) (House o i true T))
    (sep : ∀ ⦃u v⦄, u ∈ House o i false S → v ∈ House o i true T → ¬G.Adj u v) :
    Bank G (House o i false S ∪ House o i true T) i o where
  held n p := ∃ u v, Stock S (i false) (o false) (4-n) u ∧
    Stock T (i true) (o true) n v ∧ p=u+v
  inside := by rintro (_|_) <;> simp [House]
  init := by
    obtain ⟨u,h⟩ := L.init
    obtain ⟨v,k⟩ := R.init
    exact ⟨_,u,v,h,k,rfl⟩
  fit := by
    rintro n p ⟨lo,hi⟩ ⟨u,v,h,k,rfl⟩
    have z := (L.fit h).join (R.fit k) dis
    rw [show 2+(4-n)+(2+n) = 8 by omega] at z
    exact z
  fixed := by
    rintro n p ⟨u,v,h,k,rfl⟩ d
    have left (x : V) (hx : x ∈ ({i false,o false} : Finset V)) : (u+v) x = 1 := by
      rw [Pi.add_apply,L.secure h _ hx,(R.fit k).absent (Finset.disjoint_left.mp dis
        (mem_union_left _ hx)),add_zero]
    have right (x : V) (hx : x ∈ ({i true,o true} : Finset V)) : (u+v) x = 1 := by
      rw [Pi.add_apply,R.secure k _ hx,(L.fit h).absent (Finset.disjoint_right.mp dis
        (mem_union_left _ hx)),zero_add]
    cases d
    · exact ⟨left _ (by simp),left _ (by simp)⟩
    · exact ⟨right _ (by simp),right _ (by simp)⟩
  hold := by
    rintro n p ⟨u,v,h,k,rfl⟩
    exact (h.parked G).add (k.parked G)
  serve := by
    rintro n p ⟨lo,hi⟩ ⟨u,v,h,k,rfl⟩ x y hx hy e z
    have a := (L.fit h).1 y
    have b := (R.fit k).1 y
    rw [Pi.add_apply] at z
    rcases mem_union.mp hx with s|s <;> rcases mem_union.mp hy with w|w
    · obtain ⟨q,g,r⟩ := L.serve h (by omega) s w e (by omega)
      exact ⟨_,⟨q,v,g,k,rfl⟩,(r.add (k.parked G)).cast (by abel) (by abel)⟩
    · exact (sep s w e).elim
    · exact (sep w s e.symm).elim
    · obtain ⟨q,g,r⟩ := R.serve k lo s w e (by omega)
      exact ⟨_,⟨u,q,h,g,rfl⟩,((h.parked G).add r).cast (by abel) (by abel)⟩
  move := by
    rintro d c r n m p ⟨l,h⟩ ⟨l',h'⟩ ⟨u,v,f,g,rfl⟩ w
    cases d
    · change m+c.toNat=n+r.toNat at w
      obtain ⟨u',f',s⟩ := L.adjust (a:=r) (b:=c) (m:=4-m) f (by omega) (by omega) true (by omega)
      obtain ⟨v',g',t⟩ := R.adjust g l h' false w
      refine ⟨_,⟨u',v',f',g',rfl⟩,(s.add t).cast ?_ ?_⟩ <;> simp [tip] <;> abel
    · change m+r.toNat=n+c.toNat at w
      obtain ⟨u',f',s⟩ := L.adjust (a:=c) (b:=r) (m:=4-m) f (by omega) (by omega) false (by omega)
      obtain ⟨v',g',t⟩ := R.adjust g l h' true w
      refine ⟨_,⟨u',v',f',g',rfl⟩,(s.add t).cast ?_ ?_⟩ <;> simp [tip] <;> abel

end EVC.Transport

namespace EVC.Transport
open OMA.S_arxiv_2504_04897 Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {D C : Finset V} {x y u v : V} {b c d e : Bool} {p q : Load V}
  {n k m : ℕ} {i o : Bool → V} {s : Stream} {t : ℤ}

structure Dock (G : SimpleGraph V) (D C : Finset V) (x y : V) (i : Bool → V) : Prop where
  dis : Disjoint D C
  link : ∀ b, G.Adj (tip x y b) (i b)
  only : ∀ ⦃u v⦄, u ∈ D → v ∈ C → G.Adj u v → ∃ b, u = tip x y b ∧ v = i b

namespace Dock
def reserve (b e : Bool) : ℕ := if e then if b then 1 else 3 else 2

def direction (b c : Bool) := if c then b else !b
def step (d : Bool) : Turn := if d then .right else .left
def renew (b e w : Bool) := if b == w then false else !e

theorem good (b e : Bool) : safe (reserve b e) := by cases b <;> cases e <;> decide

def alternating (s : Stream) := ∀ t, s (t+1) = !(s t)

theorem next (alt : alternating s) (d : Bool) (t : ℤ) : s (after (step d) t) = !(s t) := by
  cases d
  · have := alt (t-1); rw [sub_add_cancel] at this
    change s (t-1) = _
    rw [this,Bool.not_not]
  · exact alt t

theorem balance (b e w c : Bool) (z : e = true → b ≠ w) :
    Flux (direction b c) c (w == direction b c) (reserve b e)
      (reserve (!b) (renew b e w)) := by
  cases b <;> cases e <;> cases w <;> cases c <;> simp_all [Flux,direction,reserve,renew]

variable (A : Dock G D C x y i) (P : Roller G D x y n) (B : Bank G C i o)

def Pull (P : Roller G D x y n) (i : Bool → V) (b c : Bool) (U W : Load V) :=
  Ship G (P.pos b + mask c (i (!b)) - U) (P.pos (!b) + mask c (i b) - W)

include A
theorem free (b c : Bool) : Pull P i b c 0 0 := by
  exact (((P.go b c).add (wire (A.link b) c)).add (wire (A.link (!b)).symm c)).cast
    (by abel) (by abel)

theorem request (w : safe k) (h : B.held k p)
    (hu : u ∈ D ∪ C) (hv : v ∈ D ∪ C) (g : G.Adj u v) (z : (P.pos b + p) v = 0) :
    (∃ c, Pull P i b c (dot u) (dot v)) ∨
    ∃ q, B.held k q ∧ Ship G (P.pos b+p-dot u) (P.pos b+q-dot v) := by
  have f := (P.fit b).1 v
  have a := (B.fit w h).1 v
  rw [Pi.add_apply] at z
  rcases mem_union.mp hu with s|s <;> rcases mem_union.mp hv with l|l
  · obtain ⟨c,r⟩ := P.serve b s l g (by omega)
    exact .inl ⟨c,((r.add (wire (A.link b) c)).add (wire (A.link (!b)).symm c)).cast
      (by abel) (by abel)⟩
  · obtain ⟨j,_,rfl⟩ := A.only s l g
    have := (B.fixed h j).1; omega
  · obtain ⟨j,rfl,rfl⟩ := A.only l s g.symm
    have r : j ≠ b := by rintro rfl; have := P.top j; omega
    rw [show j = !b by cases j <;> cases b <;> simp_all] 
    exact .inl ⟨true,((P.go b true).add (.link (A.link b))).cast
      (by simp [mask]) (by simp [mask]; abel)⟩
  · obtain ⟨q,f,r⟩ := B.serve w h s l g (by omega)
    have k : Ship G (P.pos b) (P.pos b) := by simpa [mask] using (P.go b false).hold
    exact .inr ⟨q,f,(k.add r).cast (by abel) (by abel)⟩

omit A in
theorem advance {U W : Load V} (h : B.held k p) (lo : safe k) (hi : safe m)
    (z : Pull P i b c U W) (alt : alternating s)
    (w : Flux (direction b c) c (s t == direction b c) k m) :
    ∃ q, B.held m q ∧ Route G (emit (o false) (o true) s s) t (step (direction b c))
      (P.pos b+p-U) (P.pos (!b)+q-W) := by
  let d := direction b c
  obtain ⟨q,l,r⟩ := B.move lo hi h w
  have eq (i : Bool → V) : mask c (i (direction b c)) = mask c (i b) := by
    cases c <;> rfl
  rw [eq i,show mask c (i (!direction b c)) = mask c (i (!b)) by cases c <;> rfl] at r
  have ex : exits (emit (o false) (o true) s s) t (step d) = mask (s t == d) (o d) := by
    cases d
    · simpa [exits,emit,step,after] using
        congrArg (fun a => mask a (o false)) (next alt false t)
    · simp [exits,emit,step]
  have en : entries (emit (o false) (o true) s s) t (step d) = mask (s t == d) (o (!d)) := by
    cases d
    · simpa [entries,emit,step,after] using
        congrArg (fun a => mask a (o true)) (next alt false t)
    · simp [entries,emit,step]
  refine ⟨q,l,?_⟩
  unfold Route
  rw [ex,en]
  unfold Pull at z
  exact (z.add r).cast (by unfold d; abel) (by unfold d; abel)

omit A in
theorem pivot {U W : Load V} (h : B.held k p) (lo : safe k) (hi : safe m)
    (z : Pull P i b c U W) (w : Flux b c false k m) :
    ∃ q, B.held m q ∧ Ship G (P.pos b+p-U) (P.pos (!b)+q-W) := by
  obtain ⟨q,l,r⟩ := B.move lo hi h w
  simp only [mask,Bool.false_eq_true,if_false,sub_zero] at r
  unfold Pull at z
  simp only [mask] at z
  exact ⟨q,l,(z.add r).cast (by abel) (by abel)⟩

end Dock
end EVC.Transport

namespace EVC.Transport.Dock
open OMA.S_arxiv_2504_04897 Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {D C : Finset V} {x y u v : V} {b c d e : Bool} {p q : Load V}
  {n k m : ℕ} {i o : Bool → V} {s : Stream} {t : ℤ}
  (A : Dock G D C x y i) (P : Roller G D x y n) (B : Bank G C i o)

def synced (P : Roller G D x y n) (B : Bank G C i o) (s : Stream) (t : ℤ) (a : Load V) :=
  ∃ p, B.held 2 p ∧ a = P.pos (s t) + p

def running (P : Roller G D x y n) (B : Bank G C i o) (s : Stream) (t : ℤ) (a : Load V) :=
  ∃ b e p, (e = true → b ≠ s t) ∧ B.held (reserve b e) p ∧ a = P.pos b + p

include A
theorem coast (alt : alternating s) (h : B.held 2 p) (d : Bool) (t : ℤ) :
    ∃ q, synced P B s (after (step d) t) q ∧
      Route G (emit (o false) (o true) s s) t (step d) (P.pos (s t)+p) q := by
  have a : direction (s t) (s t == d) = d := by cases s t <;> cases d <;> rfl
  have k : Flux (direction (s t) (s t == d)) (s t == d)
      (s t == direction (s t) (s t == d)) 2 2 := by
    rw [a]
  obtain ⟨q,h',r⟩ := advance P B h (good false false) (good false false)
    (free A P (s t) (s t == d)) alt k
  rw [a,sub_zero,sub_zero] at r
  exact ⟨_,⟨q,h',by rw [next alt]⟩,r⟩

omit A in
theorem stopped (h : B.held k p) (b : Bool) : Ship G (P.pos b+p) (P.pos b+p) := by
  have w : Ship G (P.pos b) (P.pos b) := by simpa [mask] using (P.go b false).hold
  exact w.add (B.hold h)

def controller (A : Dock G D C x y i) (P : Roller G D x y n) (B : Bank G C i o)
    (alt : alternating s) :
    Panel G (D ∪ C) {o false,o true} (fun _ => n+8) (emit (o false) (o true) s s) where
  ready := synced P B s
  active := running P B s
  inside := by
    intro a h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact mem_union_right _ (B.inside false)
    · exact mem_union_right _ (B.inside true)
  start := by
    intro t
    obtain ⟨p,h⟩ := B.init
    exact ⟨_,p,h,rfl⟩
  sub := by rintro t a ⟨p,h,rfl⟩; exact ⟨s t,false,p,by simp,h,rfl⟩
  fit := by
    rintro t a ⟨b,e,p,_,h,rfl⟩
    exact (P.fit b).join (B.fit (good b e) h) A.dis
  fixed := by
    rintro t a ⟨b,e,p,_,h,rfl⟩
    apply Depot.around
    intro d
    rw [Pi.add_apply,(P.fit b).absent (Finset.disjoint_right.mp A.dis (B.inside d)),
      zero_add,(B.fixed h d).2]
  go := by
    rintro t a ⟨p,h,rfl⟩ (_|_|_)
    · exact ⟨_,⟨p,h,rfl⟩,.idle (stopped P B h _) _ _⟩
    · exact coast A P B alt h true t
    · exact coast A P B alt h false t
  reset := by
    rintro t a ⟨b,e,p,z,h,rfl⟩
    by_cases w : b = s t
    · subst b
      have t0 : e = false := Bool.eq_false_iff.mpr (fun k => z k rfl)
      subst e
      exact ⟨_,⟨p,h,rfl⟩,stopped P B h _⟩
    have y0 : (!b) = s t := by cases b <;> cases w0 : s t <;> simp_all
    have f : Flux b e false (reserve b e) 2 := by cases b <;> cases e <;> decide
    obtain ⟨q,m,r⟩ := pivot P B h (good b e) (good false false) (free A P b e) f
    rw [sub_zero,sub_zero,y0] at r
    exact ⟨_,⟨q,m,rfl⟩,r⟩
  openAttack := by
    rintro t a ⟨p,h,rfl⟩ u v hu hv g z
    rcases request A P B (good false false) h hu hv g z with ⟨c,r⟩|⟨q,m,r⟩
    · have f : Flux (s t) c false 2 (reserve (!(s t)) c) := by cases s t <;> cases c <;> decide
      obtain ⟨q,m,k⟩ := pivot P B h (good false false) (good _ c) r f
      exact ⟨_,⟨_,c,q,by simp,m,rfl⟩,k⟩
    · exact ⟨_,⟨s t,false,q,by simp,m,rfl⟩,r⟩
  reply := by
    rintro t a ⟨b,e,p,l,h,rfl⟩ u v hu hv g z
    rcases request A P B (good b e) h hu hv g z with ⟨c,r⟩|⟨q,m,r⟩
    · obtain ⟨q,m,k⟩ := advance P B h (good b e) (good (!b) (renew b e (s t))) r alt
        (balance b e (s t) c l)
      refine ⟨_,_,⟨_,_,q,?_,m,rfl⟩,k⟩
      rw [next alt]
      cases b <;> cases e <;> cases s t <;> decide
    · exact ⟨.rest,_,⟨b,e,q,l,m,rfl⟩,.idle r _ _⟩
end EVC.Transport.Dock

namespace EVC.Transport
open OMA.S_arxiv_2504_04897 Finset EVC.Delay
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {D A B U : Finset V} {x y i j a b l r : V}

def Cone (G : SimpleGraph V) (A : Finset V) (x : V) :=
  ∃ a b, A = {x,a,b} ∧ G.Adj x a ∧ G.Adj x b ∧ G.Adj a b

def Side (A : Finset V) (x a : V) := a ∈ A ∧ x ≠ a

theorem Cone.root (c : Cone G A x) : x ∈ A := by
  obtain ⟨a,b,rfl,_⟩ := c; simp

theorem Cone.pick (c : Cone G A x) : ∃ a, Side A x a := by
  obtain ⟨a,b,rfl,e,_⟩ := c
  exact ⟨a,by simp [Side,e.ne]⟩

theorem Cone.clique (c : Cone G A x) (hi : i ∈ A) (hj : j ∈ A) (z : i ≠ j) :
    G.Adj i j := by
  obtain ⟨a,b,rfl,e,f,g⟩ := c
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    first | contradiction | assumption | exact e.symm | exact f.symm | exact g.symm

theorem mass_two (z : i ≠ j) (hi : i ∈ A) (hj : j ∈ A) (si : i ∈ U) (sj : j ∈ U) :
    2 ≤ mass A U := by
  have h : ({i,j} : Finset V) ⊆ U ∩ A := by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl <;> simp [si,sj,hi,hj]
  simpa [mass,z] using card_le_card h

theorem Cone.cover (c : Cone G A x) (h : G.IsVertexCover (U : Set V)) :
    2 ≤ mass A U := by
  obtain ⟨a,b,rfl,e,f,g⟩ := c
  rcases h e with u|u
  · rcases h g with v|v
    · exact mass_two e.ne (by simp) (by simp) u v
    · exact mass_two f.ne (by simp) (by simp) u v
  · rcases h f with v|v
    · exact mass_two e.ne (by simp) (by simp) v u
    · exact mass_two g.ne (by simp) (by simp) u v

def twin (l a : V) := dot l + dot a

theorem Side.fit [Fintype V] (h : Side A l a) (hl : l ∈ A) : Fit A 2 (twin l a) := by
  obtain ⟨h1,h2⟩ := h
  refine ⟨?_,by simp [twin,dot,sum_add_distrib]⟩
  intro i
  by_cases e : l = i
  · subst i; simp [twin,dot,occ,hl,h2.symm]
  by_cases g : a = i
  · subst i; simp [twin,dot,occ,h1,e]
  simp [twin,dot,e,g,occ]; split <;> omega

structure Pivot (G : SimpleGraph V) (A B : Finset V) (l r : V) : Prop where
  left : Cone G A l
  right : Cone G B r
  dis : Disjoint A B
  link : G.Adj l r
  sep : ∀ ⦃x y⦄, Side A l x → Side B r y → ¬G.Adj x y

namespace Pivot
theorem rev (H : Pivot G A B l r) : Pivot G B A r l :=
  ⟨H.right,H.left,H.dis.symm,H.link.symm,fun _ _ a b e => H.sep b a e.symm⟩

theorem count (H : Pivot G A B l r) (h : G.IsVertexCover (U : Set V)) :
    4 ≤ mass (A ∪ B) U := by
  rw [union_mass H.dis]
  exact Nat.add_le_add (H.left.cover h) (H.right.cover h)

theorem respond (H : Pivot G A B l r) (ha : Side A l a)
    (hi : i ∈ A ∪ B) (hj : j ∈ A) (e : G.Adj i j) (z : (twin l a + twin r b) j = 0) :
    Side A l j ∧ Ship G (twin l a+twin r b-dot i) (twin l j+twin r b-dot j) := by
  have ne : l ≠ j ∧ a ≠ j := by
    simp only [Pi.add_apply,twin,dot] at z; split_ifs at z <;> simp_all
  refine ⟨⟨hj,ne.1⟩,?_⟩
  have dl := H.left.clique ha.1 H.left.root ha.2.symm
  unfold twin
  rcases mem_union.mp hi with u|u
  · by_cases k : l = i
    · subst i
      exact (((Ship.link dl).add (.stay r)).add (.stay b)).cast (by abel) (by abel)
    have h : i = a := by
      obtain ⟨p,q,f,_,_,_⟩ := H.left
      have h := ha.1
      have hn := ha.2
      rw [f] at u h hj
      simp only [mem_insert,mem_singleton] at u h hj
      have := e.ne
      grind only
    subst i
    exact (((Ship.stay l).add (.stay r)).add (.stay b)).cast (by abel) (by abel)
  have h : r = i := by
    by_contra g
    exact H.sep ⟨hj,ne.1⟩ ⟨u,g⟩ e.symm
  subst i
  exact (((Ship.link dl).add (.link H.link)).add (.stay b)).cast (by abel) (by abel)

end Pivot
end EVC.Transport

namespace EVC.Transport.Pivot
open OMA.S_arxiv_2504_04897 Finset EVC.Delay
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {A B : Finset V} {a b l r : V} {p : Load V}

def posted (A B : Finset V) (l r : V) (p : Load V) :=
  ∃ a b, Side A l a ∧ Side B r b ∧ p = twin l a + twin r b

omit [Fintype V] in
theorem local_move (H : Pivot G A B l r) (hp : posted A B l r p)
    {i j} (hi : i ∈ A ∪ B) (hj : j ∈ A ∪ B) (e : G.Adj i j) (z : p j = 0) :
    ∃ q, posted A B l r q ∧ Ship G (p-dot i) (q-dot j) := by
  obtain ⟨a,b,h,g,rfl⟩ := hp
  rcases mem_union.mp hj with t|t
  · obtain ⟨f,k⟩ := H.respond h hi t e z
    exact ⟨_,⟨j,b,f,g,rfl⟩,k⟩
  · rw [union_comm] at hi
    rw [add_comm] at z
    obtain ⟨f,k⟩ := H.rev.respond g hi t e z
    exact ⟨_,⟨a,j,h,f,rfl⟩,k.cast (by abel) (by abel)⟩

omit [Fintype V] in
theorem quiet (hp : posted A B l r p) (G : SimpleGraph V) : Ship G p p := by
  obtain ⟨a,b,_,_,rfl⟩ := hp
  exact ((Ship.stay l).add (.stay a)).add ((Ship.stay r).add (.stay b))

omit [Fintype V] in
theorem transmit (H : Pivot G A B l r) (hp : posted A B l r p) (c : Bool) :
    Ship G (p-mask c r) (p-mask c l) := by
  cases c
  · simpa [mask] using quiet hp G
  obtain ⟨a,b,_,_,rfl⟩ := hp
  unfold twin
  exact (((Ship.link H.link).add (.stay a)).add (.stay b)).cast
    (by simp [mask]; abel) (by simp [mask]; abel)

theorem relay (H : Pivot G A B l r) (s : Stream) :
    Channel G (A ∪ B) l r (fun _ => 4) s s := by
  refine ⟨⟨fun _ => posted A B l r,fun _ => posted A B l r,?_,?_,fun _ _ h => h,?_,?_,?_,
    fun _ p h => ⟨p,h,quiet h G⟩,fun _ _ h _ _ a b e z => local_move H h a b e z,?_⟩⟩
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact mem_union_left _ H.left.root
    · exact mem_union_right _ H.right.root
  · intro t
    obtain ⟨a,f⟩ := H.left.pick
    obtain ⟨b,g⟩ := H.right.pick
    exact ⟨_,a,b,f,g,rfl⟩
  · rintro t p ⟨a,b,h,g,rfl⟩
    exact (h.fit H.left.root).join (g.fit H.right.root) H.dis
  · rintro t p ⟨a,b,h,g,rfl⟩ i hi
    simp only [mem_insert,mem_singleton] at hi
    rw [Pi.add_apply]
    rcases hi with rfl|rfl
    · rw [(g.fit H.right.root).absent (Finset.disjoint_left.mp H.dis H.left.root)]
      simp [twin,dot,h.2.symm]
    · rw [(h.fit H.left.root).absent (Finset.disjoint_right.mp H.dis H.right.root)]
      simp [twin,dot,g.2.symm]
  · rintro t p h (_|_|_)
    · exact ⟨p,h,.idle (quiet h G) _ _⟩
    · exact ⟨p,h,H.transmit h (s t)⟩
    · exact ⟨p,h,(H.transmit h (s (t-1))).rev⟩
  · intro t p h i j a b e z
    obtain ⟨q,k,m⟩ := local_move H h a b e z
    exact ⟨.rest,q,k,.idle m _ _⟩

end EVC.Transport.Pivot

/-
9. Labelled two-terminal graphs

Propagate both the internal graph and its exact external links. Each join preserves
the required graph class. The form of a tile describes its adjacency at an offset.
-/

namespace EVC.Current
open Finset EVC.Delay EVC.Charge
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {U W D : Finset V}
  {x y a b c i j : V} {f : U ≃ W}

theorem current_formula (x y : V) (f : U ≃ W) [Decidable (Sends f x y)] [Decidable (Sends f y x)] :
    value x y f = (if Sends f x y then 1 else 0) - (if Sends f y x then 1 else 0) := by
  have s (i j : V) [Decidable (Sends f i j)] :
      (∑ z : U, if z.val=i ∧ (f z).val=j then (1:ℤ) else 0) = if Sends f i j then 1 else 0 := by
    split
    · rename_i p
      obtain ⟨z,rfl,rfl⟩ := p
      exact collect (g:=fun t => t.val) Subtype.val_injective _ (z:=z)
        ⟨rfl,rfl⟩ (fun _ e => e.1)
    rename_i p
    exact Finset.sum_eq_zero (fun z _ => if_neg (fun h => p ⟨z,h⟩))
  unfold value pathFlow
  rw [sum_sub_distrib,s,← s y x]
  congr 1
  exact sum_congr rfl (fun i _ => if_congr and_comm rfl rfl)

theorem unit (x y : V) (f : U ≃ W) : -1 ≤ value x y f ∧ value x y f ≤ 1 := by
  classical
  rw [current_formula]
  split_ifs <;> omega

theorem sealed_sign (p : Sealed D f) (l : x ∈ D) (r : y ∉ D) : value x y f ≤ 0 := by
  classical
  rw [current_formula]
  by_cases a : Sends f x y
  · rw [if_pos a,if_pos (p l r a)]; omega
  rw [if_neg a]; split <;> omega

theorem negative (x y : V) (f : U ≃ W) : value y x f = -value x y f := by
  classical
  rw [current_formula,current_formula]; omega

structure Three (G : SimpleGraph V) (D : Finset V) (x y a b c : V) : Prop where
  nx : x ∉ D
  hy : y ∈ D
  ha : a ∈ D
  nb : b ∉ D
  nc : c ∉ D
  xb : x ≠ b
  xc : x ≠ c
  bc : b ≠ c
  cut : ∀ ⦃i j⦄, i ∈ D → j ∉ D → G.Adj i j → i=y ∧ j=x ∨ i=a ∧ (j=b ∨ j=c)

def going (a b i j : V) : ℤ := if i=a ∧ j=b then 1 else 0
def exit (D : Finset V) (i j : V) : ℤ := if i∈D ∧ j∉D then 1 else 0

theorem Three.outside (h : Three G D x y a b c) (e : j=i ∨ G.Adj i j) :
    exit D i j = going y x i j + going a b i j + going a c i j := by
  obtain ⟨nx,hy,ha,nb,nc,xb,xc,bc,cut⟩ := h
  unfold exit going
  by_cases s : i∈D ∧ j∉D
  · rw [if_pos s]
    obtain ⟨l,r⟩ := s
    rcases e with rfl|p
    · contradiction
    rcases cut l r p with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩
    · simp [xb,xc]
    · simp [Ne.symm xb,bc]
    simp [Ne.symm xc,Ne.symm bc]
  rw [if_neg s,if_neg (show ¬ (i=y ∧ j=x) from by rintro ⟨rfl,rfl⟩; exact s ⟨hy,nx⟩),
    if_neg (show ¬ (i=a ∧ j=b) from by rintro ⟨rfl,rfl⟩; exact s ⟨ha,nb⟩),
    if_neg (show ¬ (i=a ∧ j=c) from by rintro ⟨rfl,rfl⟩; exact s ⟨ha,nc⟩)]
  rfl

theorem Three.delta (h : Three G D x y a b c) (e : j=i ∨ G.Adj i j) :
    χ D j - χ D i = pathFlow x y i j - (pathFlow a b i j+pathFlow a c i j) := by
  have q : χ D j - χ D i = exit D j i - exit D i j := by
    by_cases l : i∈D <;> by_cases r : j∈D <;> simp [χ,exit,l,r]
  rw [q,h.outside (e.imp Eq.symm SimpleGraph.Adj.symm),h.outside e]
  have g (a b i j : V) : pathFlow a b i j = going a b i j - going a b j i := rfl
  have z (a b i j : V) : going a b i j = going b a j i := if_congr and_comm rfl rfl
  rw [g,g,g,z x y,z x y j]
  abel

theorem Three.total (h : Three G D x y a b c) (ok : Legal G f) :
    (mass D W : ℤ) - mass D U = value x y f - (value a b f + value a c f) := by
  rw [← tally f,value,value,value,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => h.delta (ok i))
end EVC.Current

namespace EVC.Site
open OMA.S_arxiv_2504_04897 Finset SimpleGraph
variable {V : Type} [DecidableEq V] {G W : SimpleGraph V}
  {A B D : Finset V} {x y a b i j : V}

omit [DecidableEq V] in
theorem rej (d : Disjoint A B) (i : V) : i ∈ A → i ∉ B := fun e => disjoint_left.mp d e

def Edge (x y i j : V) := i=x ∧ j=y ∨ i=y ∧ j=x

omit [DecidableEq V] in
theorem edge_pair (h : x ≠ y) : (edge x y).Adj i j ↔ Edge x y i j := by
  rw [edge_adj]
  unfold Edge
  grind

def Path (D : Finset V) (G : SimpleGraph V) (x y : V) :=
  Builds (D : Set V) G x y ∨ D = {x} ∧ x=y ∧ G=⊥

theorem path_edge (h : x ≠ y) : Path {x,y} (edge x y) x y :=
  .inl (by simpa using Builds.edge x y h)

theorem Path.series (p : Path A G x y) (q : Path B W y b)
    (eq : ∀ i, i ∈ A ∧ i ∈ B ↔ i=y) : Path (A∪B) (G⊔W) x b := by
  rcases p with p|⟨rfl,rfl,rfl⟩
  · rcases q with q|⟨rfl,rfl,rfl⟩
    · apply Or.inl
      rw [coe_union]
      exact Builds.series p q (by ext i; exact eq _)
    have h : {y} ⊆ A := singleton_subset_iff.mpr ((eq y).mpr rfl).1
    rw [sup_bot_eq,union_eq_left.mpr h]
    exact .inl p
  have h : {x} ⊆ B := singleton_subset_iff.mpr ((eq x).mpr rfl).2
  rwa [bot_sup_eq,union_eq_right.mpr h]

omit [DecidableEq V] in
theorem support {S : Set V} (h : Builds S G x y) (e : G.Adj i j) : i ∈ S := by
  induction h with
  | edge s t _ =>
    rcases (edge_adj _ _ _ _).mp e with ⟨⟨rfl,_⟩|⟨rfl,_⟩,_⟩ <;> simp_all
  | series _ _ _ l r | parallel _ _ _ l r =>
    rcases e with e|e
    · exact Or.inl (l e)
    exact Or.inr (r e)

structure Tile (V : Type) where
  D : Finset V
  l : V
  r : V
  g : SimpleGraph V
  left : l ∈ D
  right : r ∈ D
  path : Path D g l r

namespace Tile
variable (P Q : Tile V)

omit [DecidableEq V] in
theorem inner (h : P.g.Adj i j) : i ∈ P.D := by
  rcases P.path with b|⟨_,_,e⟩
  · exact support b h
  rw [e] at h; cases h

def unit (x : V) : Tile V := ⟨{x},x,x,⊥,by simp,by simp,.inr ⟨rfl,rfl,rfl⟩⟩

def Inside (P : Tile V) (G : SimpleGraph V) :=
  ∀ ⦃i j⦄, i ∈ P.D → j ∈ P.D → (G.Adj i j ↔ P.g.Adj i j)

omit [DecidableEq V] in
theorem Inside.use {P : Tile V} (p : P.Inside G) (e : P.g.Adj i j) : G.Adj i j :=
  (p (P.inner e) (P.inner e.symm)).mpr e

omit [DecidableEq V] in
theorem separate (d : Disjoint P.D Q.D) : P.r ≠ Q.l := by
  intro e
  exact disjoint_left.mp d P.right (e.symm ▸ Q.left)

noncomputable def join (d : Disjoint P.D Q.D) : Tile V where
  D := P.D ∪ Q.D
  l := P.l
  r := Q.r
  g := P.g ⊔ edge P.r Q.l ⊔ Q.g
  left := mem_union_left _ P.left
  right := mem_union_right _ Q.right
  path := by
    have x := disjoint_left.mp d P.right
    have y := disjoint_right.mp d Q.left
    have p := P.path.series (path_edge (P.separate Q d)) (by
      intro i; simp only [mem_insert,mem_singleton]; have := P.right; grind)
    have r := p.series Q.path (by
      intro i; simp only [mem_union,mem_insert,mem_singleton]; have := Q.left
      have := rej d i; grind)
    have e : P.D ∪ {P.r,Q.l} ∪ Q.D = P.D ∪ Q.D := by
      ext i; simp only [mem_union,mem_insert,mem_singleton]
      have := P.right; have := Q.left; grind
    rwa [e] at r

noncomputable def thread (P : Tile V) (x y : V) := edge x P.l ⊔ P.g ⊔ edge P.r y

theorem placed (nx : x ∉ P.D) (ny : y ∉ P.D) (d : x ≠ y) :
    Builds (↑(insert x (insert y P.D)) : Set V) (P.thread x y) x y := by
  have l : x ≠ P.l := by have := P.left; grind
  have r : P.r ≠ y := by have := P.right; grind
  have e := (path_edge l).series P.path (by
    intro i; simp only [mem_insert,mem_singleton]; have := P.left; grind)
  have z := e.series (path_edge r) (by
    intro i; simp only [mem_union,mem_insert,mem_singleton]; have := P.left; have := P.right; grind)
  have t : {x,P.l} ∪ P.D ∪ {P.r,y} = insert x (insert y P.D) := by
    ext i; simp only [mem_union,mem_insert,mem_singleton]
    have := P.left; have := P.right; grind
  rw [t] at z
  rcases z with z|⟨_,c,_⟩
  · exact z
  contradiction

theorem pair (d : Disjoint P.D Q.D) (nx : x ∉ P.D ∪ Q.D) (ny : y ∉ P.D ∪ Q.D)
    (c : x ≠ y) :
    Builds (↑(insert x (insert y (P.D∪Q.D))) : Set V) (P.thread x y ⊔ Q.thread x y) x y := by
  simp only [mem_union,not_or] at nx ny
  have h := Builds.parallel (P.placed nx.1 ny.1 c) (Q.placed nx.2 ny.2 c) (by
    ext i; simp only [Set.mem_inter_iff,mem_coe,mem_insert,Set.mem_insert_iff,Set.mem_singleton_iff]
    have := rej d i; grind)
  convert h using 1
  ext i; simp; tauto

end Tile
end EVC.Site

namespace EVC.Site
open OMA.S_arxiv_2504_04897 Finset SimpleGraph
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
  {x y i j : V} {P Q X Y : Tile V}

structure Apart (X P Q Y : Tile V) : Prop where
  mid : Disjoint P.D Q.D
  fst : Disjoint X.D (P.D ∪ Q.D)
  lst : Disjoint (X.D ∪ (P.D ∪ Q.D)) Y.D

namespace Apart
variable (d : Apart X P Q Y)
include d

theorem left : X.r ∉ P.D ∪ Q.D := disjoint_left.mp d.fst X.right
theorem right : Y.l ∉ P.D ∪ Q.D :=
  fun e => disjoint_right.mp d.lst Y.left (mem_union_right _ e)
theorem neq : X.r ≠ Y.l := by
  have h := disjoint_left.mp d.lst (mem_union_left _ X.right)
  exact fun e => h (e.symm ▸ Y.left)

theorem combine (b : Builds (↑(insert X.r (insert Y.l (P.D∪Q.D))) : Set V)
    G X.r Y.l) :
    Path ((X.D ∪ (P.D∪Q.D)) ∪ Y.D) (X.g⊔G⊔Y.g) X.l Y.r := by
  have c : Path (insert X.r (insert Y.l (P.D∪Q.D))) G X.r Y.l := .inl b
  have h := X.path.series c (by
    intro i
    have u := rej d.fst i
    have v := disjoint_right.mp d.lst Y.left
    have l := X.right
    simp only [mem_insert]; simp only [mem_union] at v; grind)
  have a := h.series Y.path (by
    intro i
    have u := rej d.lst.symm i
    have v := disjoint_left.mp d.lst (mem_union_left _ X.right)
    have l := Y.left
    simp only [mem_union,mem_insert] at u ⊢; grind)
  have e : X.D ∪ insert X.r (insert Y.l (P.D∪Q.D)) ∪ Y.D = X.D ∪ (P.D∪Q.D) ∪ Y.D := by
    ext i; simp only [mem_union,mem_insert]
    have := X.right; have := Y.left; grind
  rwa [e] at a

noncomputable def fork (d : Apart X P Q Y) : Tile V where
  D := (X.D ∪ (P.D∪Q.D)) ∪ Y.D
  l := X.l
  r := Y.r
  left := mem_union_left _ (mem_union_left _ X.left)
  right := mem_union_right _ Y.right
  g := X.g ⊔ (P.thread X.r Y.l ⊔ Q.thread X.r Y.l) ⊔ Y.g
  path := d.combine (P.pair Q d.mid d.left d.right d.neq)
end Apart

noncomputable def paired (f : Bool) (G : SimpleGraph V) (x y : V) : SimpleGraph V :=
  if f then G ⊔ edge x y else G

theorem enclose {D : Finset V} (p : Builds (↑(insert x (insert y D)) : Set V) G x y)
    (e : x≠y) (f : Bool) :
    Builds (↑(insert x (insert y D)) : Set V) (paired f G x y) x y := by
  cases f
  · exact p
  have q := Builds.parallel p (Builds.edge _ _ e) (by ext; simp; tauto)
  convert q using 1
  ext; simp; tauto

noncomputable def roots (x y : V) (P Q : Tile V) (f : Bool)
    (d : Disjoint P.D Q.D) (nx : x ∉ P.D∪Q.D) (ny : y ∉ P.D∪Q.D) (e : x≠y) :
    Tile V where
  D := insert x (insert y (P.D ∪ Q.D))
  l := x
  r := y
  left := by simp
  right := by simp
  g := paired f (P.thread x y ⊔ Q.thread x y) x y
  path := .inl (enclose (P.pair Q d nx ny e) e f)

noncomputable def ringGraph (P Q : Tile V) := P.g ⊔ Q.thread P.r P.l

omit [DecidableEq V] in
theorem reverse_path {U : Set V} {W : SimpleGraph V} {a b : V} (h : Builds U W a b) : Builds U W b a := by
    induction h with
    | edge s t d => rw [Set.pair_comm,edge_comm]; exact .edge _ _ d.symm
    | series _ _ e l r => rw [Set.union_comm,sup_comm]; exact .series r l (Set.inter_comm _ _ |>.trans e)
    | parallel _ _ e l r => exact .parallel l r (e.trans (Set.pair_comm _ _))

theorem ring_built [Fintype V] (p : Builds (↑P.D : Set V) P.g P.l P.r) (dis : Disjoint P.D Q.D)
    (all : P.D ∪ Q.D=univ) (ne : P.l ≠ P.r) :
    IsTTSP (ringGraph P Q) := by
  have t := Q.placed (disjoint_left.mp dis P.right) (disjoint_left.mp dis P.left) ne.symm
  have w := Builds.parallel p (reverse_path t) (by
    ext i; simp only [Set.mem_inter_iff,mem_coe,mem_insert,Set.mem_insert_iff,Set.mem_singleton_iff]
    have := rej dis i; have := P.left; have := P.right; grind)
  refine ⟨P.l,P.r,?_⟩
  exact (show (↑P.D : Set V) ∪ ↑(insert P.r (insert P.l Q.D)) = Set.univ by
    have h : (↑P.D : Set V) ∪ ↑Q.D=Set.univ := by rw [← coe_union,all,coe_univ]
    ext i; have m : i∈(↑P.D : Set V) ∪ ↑Q.D := by rw [h]; trivial
    simp at m ⊢; tauto) ▸ w
end EVC.Site

namespace EVC.Site
open Finset EVC.Current EVC.Transport
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
  {x y a b i j : V} {P Q X Y : Tile V}

def Tile.Border (P : Tile V) (G : SimpleGraph V) (x y : V) :=
  Boundary G P.D x P.l P.r y

structure Serial (G : SimpleGraph V) (P Q : Tile V) : Prop where
  dis : Disjoint P.D Q.D
  first : P.Inside G
  last : Q.Inside G
  edge : UnitLink G P.D Q.D P.r Q.l

theorem Tile.join_serial (d : Disjoint P.D Q.D) (p : (P.join Q d).Inside G) :
    Serial G P Q := by
  have e (i j) (u : i ∈ P.D ∪ Q.D) (v : j ∈ P.D ∪ Q.D) :
      G.Adj i j ↔ (P.g.Adj i j ∨ Edge P.r Q.l i j) ∨ Q.g.Adj i j := by
    rw [p u v,← edge_pair (P.separate Q d)]; rfl
  have a := disjoint_left.mp d P.right
  have b := disjoint_right.mp d Q.left
  refine ⟨d,?_,?_,(e _ _ (mem_union_left _ P.right) (mem_union_right _ Q.left)).mpr
    (.inl (.inr (.inl ⟨rfl,rfl⟩))),?_⟩
  · intro i j u v
    rw [e _ _ (mem_union_left _ u) (mem_union_left _ v)]
    have no : ¬ Q.g.Adj i j := fun h => disjoint_left.mp d u (Q.inner h)
    unfold Edge; grind
  · intro i j u v
    rw [e _ _ (mem_union_right _ u) (mem_union_right _ v)]
    have no : ¬ P.g.Adj i j := fun h => disjoint_right.mp d u (P.inner h)
    unfold Edge; grind
  intro i j u v h
  have n1 : ¬ P.g.Adj i j := fun t => disjoint_right.mp d v (P.inner t.symm)
  have n2 : ¬ Q.g.Adj i j := fun t => disjoint_left.mp d u (Q.inner t)
  have w := (e _ _ (mem_union_left _ u) (mem_union_right _ v)).mp h
  unfold Edge at w; grind

theorem Serial.cuts (z : Serial G P Q) {d : Disjoint P.D Q.D}
    (k : (P.join Q d).Border G x y) :
    P.Border G x Q.l ∧ Q.Border G P.r y := by
  change Boundary G (P.D∪Q.D) x P.l Q.r y at k
  obtain ⟨nx,_,_,ny,xy,w⟩ := k
  simp only [mem_union,not_or] at nx ny
  have a := disjoint_left.mp d P.right
  have b := disjoint_right.mp d Q.left
  have c := disjoint_left.mp d P.left
  have e := disjoint_right.mp d Q.right
  have xq : x≠Q.l := by have := Q.left; grind
  have py : P.r≠y := by have := P.right; grind
  refine ⟨⟨nx.1,P.left,P.right,b,xq,?_⟩,⟨a,Q.left,Q.right,ny.2,py,?_⟩⟩
  · intro i u j v g
    by_cases q : j∈Q.D
    · exact .inr (z.edge.2 u q g)
    have := w _ (mem_union_left _ u) j (by simp [v,q]) g
    grind
  intro i u j v g
  by_cases q : j∈P.D
  · exact .inl (z.edge.2 q u g.symm).symm
  have := w _ (mem_union_right _ u) j (by simp [v,q]) g
  grind

omit [DecidableEq V] in
theorem Tile.thread_iff (P : Tile V) (a : x ∉ P.D) (b : y ∉ P.D) :
    (P.thread x y).Adj i j ↔ (Edge x P.l i j ∨ P.g.Adj i j) ∨ Edge P.r y i j := by
  rw [← edge_pair (show x≠P.l by have := P.left; grind),
    ← edge_pair (show P.r≠y by have := P.right; grind)]
  rfl
end EVC.Site

namespace EVC.Site
open Finset EVC.Current EVC.Transport EVC.Delay
variable {V : Type} {G : SimpleGraph V} {A B : Finset V}
  {x y a b i j : V} {P Q X Y : Tile V}

theorem Tile.out (P : Tile V) (a : x ∉ P.D) (b : y ∉ P.D)
    (h : (P.thread x y).Adj i j) (p : i ∉ P.D) :
    i=x ∧ j=P.l ∨ i=y ∧ j=P.r := by
  have u := (P.thread_iff a b).mp h
  have v : ¬ P.g.Adj i j := fun e => p (P.inner e)
  have := P.left; have := P.right
  unfold Edge at u; grind

structure Tied (G : SimpleGraph V) (P : Tile V) (x y : V) : Prop where
  inside : P.Inside G
  border : P.Border G x y
  near : G.Adj x P.l
  far : G.Adj P.r y

theorem Tied.link (p : Tied G P x y) : Link G P.D x y := by
  refine ⟨⟨_,P.left,p.near.symm⟩,⟨_,P.right,p.far⟩,?_⟩
  intro i j l r e
  have := p.border.2.2.2.2.2 i l j r e; grind

theorem tied (nx : x ∉ P.D) (ny : y ∉ P.D) (n : x ≠ y)
    (use' : ∀ ⦃i j⦄, (P.thread x y).Adj i j → G.Adj i j)
    (lim : ∀ ⦃i j⦄, i ∈ P.D → G.Adj i j → (P.thread x y).Adj i j) :
    Tied G P x y := by
  refine ⟨?_,⟨nx,P.left,P.right,ny,n,?_⟩,
    use' ((P.thread_iff nx ny).mpr (.inl (.inl (.inl ⟨rfl,rfl⟩)))),
    use' ((P.thread_iff nx ny).mpr (.inr (.inl ⟨rfl,rfl⟩)))⟩
  · intro i j l r
    refine ⟨fun e => ?_,fun e => use' (.inl (.inr e))⟩
    have := (P.thread_iff nx ny).mp (lim l e)
    unfold Edge at this; grind
  intro i u j v g
  have z := P.out nx ny (lim u g).symm v
  grind

variable [DecidableEq V]
structure Nest (G : SimpleGraph V) (P Q : Tile V) (x y : V) : Prop where
  dis : Disjoint P.D Q.D
  nx : x ∉ P.D ∪ Q.D
  ny : y ∉ P.D ∪ Q.D
  ne : x ≠ y
  sub : ∀ ⦃i j⦄, (P.thread x y).Adj i j ∨ (Q.thread x y).Adj i j → G.Adj i j
  lim : ∀ ⦃i j⦄, i ∈ P.D ∪ Q.D → G.Adj i j →
    (P.thread x y).Adj i j ∨ (Q.thread x y).Adj i j

namespace Nest
variable (n : Nest G P Q x y)
include n

theorem flip : Nest G Q P x y :=
  ⟨n.dis.symm,by rw [union_comm]; exact n.nx,by rw [union_comm]; exact n.ny,n.ne,
   fun _ _ h => n.sub h.symm,fun _ _ h g => (n.lim (by rw [union_comm]; exact h) g).symm⟩

theorem first : Tied G P x y := by
  have nx := n.nx; have ny := n.ny
  simp only [mem_union,not_or] at nx ny
  refine tied nx.1 ny.1 n.ne (fun _ _ h => n.sub (.inl h)) ?_
  intro i j u e
  rcases n.lim (mem_union_left _ u) e with p|p
  · exact p
  have := Q.out nx.2 ny.2 p (disjoint_left.mp n.dis u)
  grind

theorem apart (u : i∈P.D) (v : j∈Q.D) : ¬G.Adj i j := by
  intro g
  have h := n.first.link.boundary u (disjoint_right.mp n.dis v) g
  have := n.nx; have := n.ny
  have := mem_union_right P.D v
  grind

theorem source (l : i∉P.D∪Q.D) (r : j∈P.D∪Q.D) (e : G.Adj i j) :
    i=x ∧ (j=P.l ∨ j=Q.l) ∨ i=y ∧ (j=P.r ∨ j=Q.r) := by
  have nx := n.nx; have ny := n.ny
  simp only [mem_union,not_or] at nx ny l
  rcases n.lim r e.symm with k|k
  · have := P.out nx.1 ny.1 k.symm l.1; tauto
  have := Q.out nx.2 ny.2 k.symm l.2; tauto

end Nest

theorem inside_fork (d : Apart X P Q Y) (h : d.fork.Inside G) {m n : V} (bdr : d.fork.Border G m n) :
    X.Inside G ∧ Y.Inside G ∧ Nest G P Q X.r Y.l ∧
    ∀ ⦃i j⦄, i ∈ X.D → j ∈ Y.D → ¬ G.Adj i j := by
  have e (i j : V) (l : i ∈ (X.D ∪ (P.D ∪ Q.D)) ∪ Y.D)
      (r : j ∈ (X.D ∪ (P.D ∪ Q.D)) ∪ Y.D) :
      G.Adj i j ↔ (X.g.Adj i j ∨ ((P.thread X.r Y.l).Adj i j ∨ (Q.thread X.r Y.l).Adj i j))
        ∨ Y.g.Adj i j := h l r
  have x (i) (hi : i ∈ X.D) : i ∈ (X.D ∪ (P.D ∪ Q.D)) ∪ Y.D :=
    mem_union_left _ (mem_union_left _ hi)
  have y (i) (hi : i ∈ Y.D) : i ∈ (X.D ∪ (P.D ∪ Q.D)) ∪ Y.D := mem_union_right _ hi
  have z (i) (hi : i ∈ P.D ∪ Q.D) : i ∈ (X.D ∪ (P.D ∪ Q.D)) ∪ Y.D :=
    mem_union_left _ (mem_union_right _ hi)
  have l := d.left; have r := d.right
  simp only [mem_union,not_or] at l r
  have aux {i j} (hi : i ∉ P.D ∪ Q.D) (hj : j ∉ P.D ∪ Q.D) :
      ¬((P.thread X.r Y.l).Adj i j ∨ (Q.thread X.r Y.l).Adj i j) := by
    simp only [mem_union,not_or] at hi hj
    rintro (s|s)
    · have := P.out l.1 r.1 s hi.1; have := P.left; have := P.right; grind
    have := Q.out l.2 r.2 s hi.2; have := Q.left; have := Q.right; grind
  have a {i} (u : i ∈ X.D) := disjoint_left.mp d.fst u
  have b {i} (u : i ∈ Y.D) : i ∉ P.D∪Q.D :=
    fun h => disjoint_right.mp d.lst u (mem_union_right _ h)
  have c {i} (u : i∈X.D) := disjoint_left.mp d.lst (mem_union_left _ u)
  have j {i} (u : i∈Y.D) : i ∉ X.D := fun h => c h u
  refine ⟨?_,?_,⟨d.mid,d.left,d.right,d.neq,fun _ _ h' => h.use (.inl (.inr h')),?_⟩,?_⟩
  · intro i j u v
    have t : ¬ Y.g.Adj i j := fun g => c u (Y.inner g)
    rw [e _ _ (x i u) (x j v)]
    simp only [aux (a u) (a v),t,or_false]
  · intro i k u v
    have t : ¬ X.g.Adj i k := fun g => j u (X.inner g)
    rw [e _ _ (y i u) (y k v)]
    simp only [aux (b u) (b v),t,false_or]
  · intro i k u g
    have v : k ∈ d.fork.D := by
      by_contra out
      have k0 : i=X.l ∧ k=m ∨ i=Y.r ∧ k=n := bdr.2.2.2.2.2 i (z i u) k out g
      have := a X.left; have := b Y.right; grind only
    rcases (e _ _ (z i u) v).mp g with (k|k)|k
    · exact (a (X.inner k) u).elim
    · exact k
    exact (b (Y.inner k) u).elim
  intro i k u v g
  rcases (e _ _ (x i u) (y k v)).mp g with (t|t)|t
  · exact j v (X.inner t.symm)
  · exact aux (a u) (b v) t
  exact c u (Y.inner t)
end EVC.Site

namespace EVC.Site
open Finset EVC.Current EVC.Transport EVC.Delay
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
  {x y a b i j : V} {P Q X Y : Tile V} {d : Apart X P Q Y}

structure Joining (G : SimpleGraph V) (d : Apart X P Q Y) (x y : V) : Prop where
  l : X.Inside G
  r : Y.Inside G
  n : Nest G P Q X.r Y.l
  distant : ∀ ⦃i j⦄, i ∈ X.D → j ∈ Y.D → ¬ G.Adj i j
  s : d.fork.Border G x y

theorem joining (h : d.fork.Inside G) (s : d.fork.Border G x y) : Joining G d x y := by
  obtain ⟨a,b,c,e⟩ := inside_fork d h s
  exact ⟨a,b,c,e,s⟩

namespace Joining
variable (o : Joining G d x y)
include o

theorem ports : BranchPorts G P.D Q.D X.D Y.D X.l X.r P.l P.r Q.l Q.r Y.l Y.r := by
  have l := o.n.first; have r := o.n.flip.first
  refine ⟨d.mid,d.fst,d.lst,fun _ _ => o.n.apart,l.near,r.near,l.far,r.far,?_,?_⟩
  · intro i j u v e
    have z := o.n.source (disjoint_left.mp d.fst u) v e
    have w := disjoint_right.mp d.lst Y.left
    have := mem_union_left (P.D∪Q.D) u
    grind only
  intro i j u v e
  rcases mem_union.mp u with u|u
  · exact (o.distant u v e).elim
  have w := disjoint_right.mp d.lst v
  have z := o.n.source (fun p => w (mem_union_right _ p)) u e.symm
  have := mem_union_left (P.D∪Q.D) X.right
  grind only

theorem left : Three G X.D x X.l X.r P.l Q.l := by
  have p := mem_union_left Q.D P.left
  have q := mem_union_right P.D Q.left
  have a := disjoint_right.mp d.fst p
  have b := disjoint_right.mp d.fst q
  have z := disjoint_left.mp d.mid P.left
  have w : Y.r ∉ X.D := fun t => disjoint_right.mp d.lst Y.right (mem_union_left _ t)
  have f : x ∉ (X.D ∪ (P.D∪Q.D)) ∪ Y.D := o.s.1
  simp only [mem_union,not_or] at f
  refine ⟨f.1.1,X.left,X.right,a,b,by have := P.left; grind,by have := Q.left; grind,
    by have := Q.left; grind,?_⟩
  intro i j u v e
  by_cases r : j ∈ P.D∪Q.D
  · exact .inr (o.ports.left u r e)
  have no : j∉Y.D := fun k => o.distant u k e
  have h : j∉(X.D ∪ (P.D∪Q.D)) ∪ Y.D := by simp only [mem_union] at r ⊢; tauto
  have t : i=X.l ∧ j=x ∨ i=Y.r ∧ j=y :=
    o.s.2.2.2.2.2 _ (mem_union_left _ (mem_union_left _ u)) _ h e
  grind only

theorem right : Three G Y.D y Y.r Y.l P.r Q.r := by
  have p := mem_union_left Q.D P.right
  have q := mem_union_right P.D Q.right
  have a := disjoint_left.mp d.lst (mem_union_right _ p)
  have b := disjoint_left.mp d.lst (mem_union_right _ q)
  have z := disjoint_left.mp d.mid P.right
  have w := disjoint_left.mp d.lst (mem_union_left _ X.left)
  have f : y ∉ (X.D ∪ (P.D∪Q.D)) ∪ Y.D := o.s.2.2.2.1
  simp only [mem_union,not_or] at f
  refine ⟨f.2,Y.right,Y.left,a,b,by have := P.right; grind,by have := Q.right; grind,
    by have := Q.right; grind,?_⟩
  intro i j u v e
  by_cases r : j ∈ X.D ∪ (P.D∪Q.D)
  · exact .inr (o.ports.right r u e.symm).symm
  have h : j∉(X.D ∪ (P.D∪Q.D)) ∪ Y.D := by rw [mem_union]; tauto
  have t : i=X.l ∧ j=x ∨ i=Y.r ∧ j=y :=
    o.s.2.2.2.2.2 _ (mem_union_right _ u) _ h e
  grind only

end Joining
end EVC.Site

namespace EVC.Site
open Finset EVC.Current EVC.Transport EVC.Delay
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {x y a b i j : V}
  {P Q Z : Tile V} {d : ℕ} {f : Bool}

def two {A : Type} (l r : A) : Bool → A
  | false => l
  | true => r

def Tile.ends (P : Tile V) := two P.l P.r

structure Crown (G : SimpleGraph V) (P Q Z : Tile V) (f : Bool) : Prop where
  b : Branch P.D Q.D Z.D Z.l Z.r
  n : Nest G P Q Z.l Z.r
  edge : G.Adj Z.l Z.r ↔ f=true

theorem crown (p : Disjoint P.D Q.D) (nx : x∉P.D∪Q.D) (ny : y∉P.D∪Q.D) (ne : x≠y)
    (q : (Site.roots x y P Q f p nx ny ne).Inside G)
    (v : (Site.roots x y P Q f p nx ny ne).Border G a b) :
    Crown G P Q (Site.roots x y P Q f p nx ny ne) f := by
  have e (i j) (u : i ∈ insert x (insert y (P.D ∪ Q.D))) (t : j ∈ insert x (insert y (P.D ∪ Q.D))) :
      G.Adj i j ↔ ((P.thread x y).Adj i j ∨ (Q.thread x y).Adj i j) ∨ f=true ∧ Edge x y i j := by
    rw [q u t]
    simp only [Site.roots,paired]
    cases f
    · simp
    simp only [if_true,true_and,← edge_pair ne]; rfl
  have l := nx; have r := ny
  simp only [mem_union,not_or] at l r
  refine ⟨⟨p,nx,ny,ne,rfl⟩,⟨p,nx,ny,ne,?_,?_⟩,?_⟩
  · intro i j s
    apply q.use
    cases f
    · exact s
    exact .inl s
  · intro i j h g
    have h1 : i ∈ insert x (insert y (P.D ∪ Q.D)) := mem_insert_of_mem (mem_insert_of_mem h)
    have h2 : j ∈ insert x (insert y (P.D ∪ Q.D)) := by
      by_contra z
      have k : i=x ∧ j=a ∨ i=y ∧ j=b := v.2.2.2.2.2 _ h1 _ z g
      grind only
    have := (e _ _ h1 h2).mp g
    change (P.thread x y).Adj i j ∨ (Q.thread x y).Adj i j
    unfold Edge at this; grind only
  change G.Adj x y ↔ _
  rw [e _ _ (by simp) (by simp)]
  have o : ¬(P.thread x y).Adj x y := by
    intro h; have := P.out l.1 r.1 h l.1; have := P.left; grind
  have u : ¬(Q.thread x y).Adj x y := by
    intro h; have := Q.out l.2 r.2 h l.2; have := Q.left; grind
  simp [o,u,Edge]

theorem Crown.ordinary (c : Crown G P Q Z false) (s : Z.Border G x y)
    (u : Tower G d P.D) (v : Tower G d Q.D) : Tower G (d+1) Z.D := by
  have m := c.b.diff
  have no : ¬G.Adj Z.l Z.r := fun h => (by simpa using c.edge.mp h)
  refine .next (a:=x) (b:=y) c.b c.n.first.link c.n.flip.first.link ?_ ?_ u v
  · intro i e
    by_cases q : i ∈ Z.D
    · rw [c.b.parts] at q
      have : i≠ Z.r := fun a => no (a ▸ e)
      have w := e.ne
      simp only [mem_insert] at q; grind only
    have := s.2.2.2.2.2 _ Z.left _ q e
    grind only
  intro i e
  by_cases q : i ∈ Z.D
  · rw [c.b.parts] at q
    have : i≠ Z.l := fun a => no (a ▸ e.symm)
    have w := e.ne
    simp only [mem_insert] at q; grind only
  have := s.2.2.2.2.2 _ Z.right _ q e
  grind only

variable [Fintype V]

theorem Crown.twins (c : Crown G P Q Z f)
    {U W : Modes V} (u : Depot G P.D P.ends d U) (v : Depot G Q.D Q.ends d W)
    (pu : ¬G.Adj P.l P.r) (pv : ¬G.Adj Q.l Q.r) :
    Nonempty (Twins G Z.D Z.ends d) := by
  have p := c.b
  have n := c.n
  have l := n.first; have r := n.flip.first
  refine ⟨two P.D Q.D,two P.ends Q.ends,two U W,?_,?_,?_,?_,?_⟩
  · rintro (_|_)
    · exact p
    exact ⟨p.sep.symm,by change Z.l ∉ Q.D ∪ P.D; rw [union_comm]; exact p.lout,
      by change Z.r ∉ Q.D ∪ P.D; rw [union_comm]; exact p.rout,p.diff,
      by change Z.D=insert Z.l (insert Z.r (Q.D∪P.D)); rw [union_comm]; exact p.parts⟩
  · rintro (_|_)
    · exact u
    exact v
  · rintro (_|_)
    · exact pu
    exact pv
  · rintro (_|_) (_|_)
    · exact l.near
    · exact l.far.symm
    · exact r.near
    exact r.far.symm
  intro i j hi hj e
  by_cases a : i∈P.D∪Q.D
  · by_cases b : j∈P.D∪Q.D
    · left
      rcases mem_union.mp a with x|x <;> rcases mem_union.mp b with y|y
      · exact ⟨false,x,y⟩
      · exact (n.apart x y e).elim
      · exact (n.apart y x e.symm).elim
      exact ⟨true,x,y⟩
    right; right; left
    rcases n.source b a e.symm with ⟨h,k|k⟩|⟨h,k|k⟩
    · exact ⟨false,false,k,h⟩
    · exact ⟨true,false,k,h⟩
    · exact ⟨false,true,k,h⟩
    exact ⟨true,true,k,h⟩
  by_cases b : j∈P.D∪Q.D
  · right; left
    rcases n.source a b e with ⟨h,k|k⟩|⟨h,k|k⟩
    · exact ⟨false,false,h,k⟩
    · exact ⟨true,false,h,k⟩
    · exact ⟨false,true,h,k⟩
    exact ⟨true,true,h,k⟩
  right; right; right
  have := e.ne
  rw [p.parts] at hi hj
  simp only [mem_insert] at hi hj
  rcases hi with h|h|h
  · exact ⟨false,h,show j=Z.r by grind only⟩
  · exact ⟨true,h,show j=Z.l by grind only⟩
  contradiction
end EVC.Site

namespace EVC.Site
open Finset
structure Form where
  size : ℕ
  adj : ℕ → ℕ → ℕ → Prop

namespace Form
variable {N a b n i j : ℕ} {D A B U W : Form} {P Q X Y : Tile (Fin N)}

def unit : Form := ⟨1,fun _ _ _ => False⟩

def join (A B : Form) : Form :=
  ⟨A.size+B.size,fun a i j => (A.adj a i j ∨ Edge (a+A.size-1) (a+A.size) i j) ∨
    B.adj (a+A.size) i j⟩

def thru (A : Form) (a x y i j : ℕ) :=
  (Edge x a i j ∨ A.adj a i j) ∨ Edge (a+A.size-1) y i j

def split (U A B W : Form) : Form :=
  let k := U.size
  let m := k+A.size
  let n := m+B.size
  ⟨n+W.size,fun a i j => (U.adj a i j ∨
    (A.thru (a+k) (a+k-1) (a+n) i j ∨ B.thru (a+m) (a+k-1) (a+n) i j)) ∨ W.adj (a+n) i j⟩

def crown (A B : Form) (f : Bool) : Form :=
  let k := A.size+B.size+1
  ⟨k+1,fun a i j => (A.thru (a+1) a (a+k) i j ∨ B.thru (a+1+A.size) a (a+k) i j)
    ∨ f=true ∧ Edge a (a+k) i j⟩

structure Fits (A : Form) (a : ℕ) (P : Tile (Fin N)) : Prop where
  fst : P.l.val = a
  lst : P.r.val+1 = a+A.size
  region : ∀ i : Fin N, i ∈ P.D ↔ a ≤ i.val ∧ i.val < a+A.size
  eq : ∀ i j : Fin N, P.g.Adj i j ↔ A.adj a i.val j.val

theorem edge_val (x y i j : Fin N) : Edge x y i j ↔ Edge x.val y.val i.val j.val := by
  simp only [Edge,Fin.val_inj]

theorem unit_ok (x : Fin N) : unit.Fits x.val (Tile.unit x) := by
  refine ⟨rfl,rfl,?_,fun _ _ => Iff.rfl⟩
  intro i; simp only [Tile.unit,unit,mem_singleton]; omega

namespace Fits
variable (p : A.Fits a P) (q : B.Fits (a+A.size) Q)
include p

theorem pos : 0 < A.size := by have := (p.region P.l).mp P.left; omega

theorem right : P.r.val=a+A.size-1 := by have := p.lst; omega

theorem dis (r : B.Fits b Q) (le : a+A.size ≤ b) : Disjoint P.D Q.D := by
  apply disjoint_left.mpr
  intro i u v
  have := (p.region i).mp u; have := (r.region i).mp v; omega

theorem thru {x y : Fin N} (nx : x∉P.D) (ny : y∉P.D) (i j : Fin N) :
    (P.thread x y).Adj i j ↔ A.thru a x.val y.val i.val j.val := by
  rw [P.thread_iff nx ny,p.eq,edge_val,edge_val,p.right,p.fst]
  rfl

include q in
theorem join : (A.join B).Fits a (P.join Q (p.dis q le_rfl)) := by
  refine ⟨p.fst,?_,?_,?_⟩
  · simp only [Form.join,Tile.join]; have := q.lst; omega
  · intro i
    simp only [Tile.join,Form.join,mem_union,p.region,q.region]; omega
  intro i j
  change ((P.g.Adj i j ∨ (SimpleGraph.edge P.r Q.l).Adj i j) ∨ Q.g.Adj i j) ↔ _
  rw [p.eq,q.eq,edge_pair (P.separate Q (p.dis q le_rfl)),edge_val,p.right,q.fst]
  rfl

include q in
theorem crown (x y : Fin N) (hx : x.val+1=a) (hy : y.val=a+A.size+B.size) (f : Bool) :
    ∃ (nx : x∉P.D∪Q.D) (ny : y∉P.D∪Q.D) (ne : x≠y),
      (A.crown B f).Fits x.val (Site.roots x y P Q f (p.dis q le_rfl) nx ny ne) := by
  have nx : x∉P.D∪Q.D := by rw [mem_union,p.region,q.region]; omega
  have ny : y∉P.D∪Q.D := by rw [mem_union,p.region,q.region]; omega
  have ne : x≠y := by omega
  refine ⟨nx,ny,ne,rfl,?_,?_,?_⟩
  · simp only [Site.roots,Form.crown]; omega
  · intro i
    simp only [Site.roots,Form.crown,mem_insert,mem_union,p.region,q.region]; omega
  intro i j
  have e : (paired f (P.thread x y ⊔ Q.thread x y) x y).Adj i j ↔
      ((P.thread x y).Adj i j ∨ (Q.thread x y).Adj i j) ∨ f=true ∧ Edge x y i j := by
    cases f
    · simp [paired]
    simp only [true_and,← edge_pair ne]; rfl
  simp only [Form.crown,Site.roots,e,p.thru (by rw [p.region]; omega : x∉P.D)
    (by rw [p.region]; omega : y∉P.D),q.thru (by rw [q.region]; omega : x∉Q.D)
    (by rw [q.region]; omega : y∉Q.D),edge_val,hx,
    show x.val+(A.size+B.size+1)=y.val by omega]

end Fits

theorem split_ok (u : U.Fits a X) (p : A.Fits (a+U.size) P)
    (q : B.Fits (a+(U.size+A.size)) Q) (v : W.Fits (a+(U.size+A.size+B.size)) Y) :
    ∃ d : Apart X P Q Y, (U.split A B W).Fits a d.fork := by
  have d : Apart X P Q Y := by
    refine ⟨p.dis q (by omega),disjoint_union_right.mpr ⟨u.dis p le_rfl,u.dis q (by omega)⟩,
      disjoint_union_left.mpr ⟨u.dis v (by omega),disjoint_union_left.mpr
        ⟨p.dis v (by omega),q.dis v (by omega)⟩⟩⟩
  have l := d.left; have r := d.right
  simp only [mem_union,not_or] at l r
  refine ⟨d,u.fst,?_,?_,?_⟩
  · simp only [split,Apart.fork]; have := v.lst; omega
  · intro i
    simp only [split,Apart.fork,mem_union,u.region,p.region,q.region,v.region]; omega
  intro i j
  change ((X.g.Adj i j ∨ ((P.thread X.r Y.l).Adj i j ∨ (Q.thread X.r Y.l).Adj i j))
    ∨ Y.g.Adj i j) ↔ _
  rw [u.eq,v.eq,p.thru l.1 r.1,q.thru l.2 r.2,u.right,v.fst]
  rfl
end Form
end EVC.Site

namespace EVC.Site
open Finset EVC.Transport EVC.Delay
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {P Q Z : Tile V}
  {a b : V} {n d N l : ℕ} {f : Bool}

def Ordinary (P : Tile V) (d : ℕ) := ∀ ⦃G x y⦄, P.Inside G → P.Border G x y →
  Tower G d P.D ∧ ¬ G.Adj P.l P.r ∧ ∃ M, Depot G P.D P.ends d M

def Marked (P : Tile V) (d : ℕ) := ∀ ⦃G x y⦄, P.Inside G → P.Border G x y →
  Nonempty (Marker G (d-1) P.D) ∧ G.Adj P.l P.r ∧
    ∃ M, Depot G P.D P.ends d M ∧ Relay G P.ends M d

theorem grow (c : Crown G P Q Z f) (p : Ordinary P d) (q : Ordinary Q d) :
    Tower G d P.D ∧ Tower G d Q.D ∧ Nonempty (Twins G Z.D Z.ends d) := by
  have l := c.n.first; have r := c.n.flip.first
  obtain ⟨u,a,_,i⟩ := p l.inside l.border
  obtain ⟨v,b,_,j⟩ := q r.inside r.border
  exact ⟨u,v,c.twins i j a b⟩

theorem trunk (c : Crown G P Q Z false) (s : Z.Border G a b)
    (p : Ordinary P d) (q : Ordinary Q d) :
    Tower G (d+1) Z.D ∧ ¬G.Adj Z.l Z.r ∧ ∃ M, Depot G Z.D Z.ends (d+1) M := by
  obtain ⟨u,v,⟨t⟩⟩ := grow c p q
  exact ⟨c.ordinary s u v,fun h => Bool.false_ne_true (c.edge.mp h),_,t.depot⟩

theorem chord (c : Crown G P Q Z true) (p : Ordinary P d) (q : Ordinary Q d) :
    Nonempty (Marker G d Z.D) ∧ G.Adj Z.l Z.r ∧
      ∃ M, Depot G Z.D Z.ends (d+1) M ∧ Relay G Z.ends M (d+1) := by
  obtain ⟨u,v,⟨t⟩⟩ := grow c p q
  have e := c.edge.mpr rfl
  exact ⟨⟨P.D,Q.D,Z.l,Z.r,e,c.b,c.n.first.link,c.n.flip.first.link,u,v⟩,e,_,t.depot,t.relay e⟩

def tower : ℕ → Form
  | 0 => Form.unit
  | n+1 => (tower n).crown (tower n) false

def headpiece (n : ℕ) := (tower n).crown (tower n) true

def FitsTower (A : Form) (n : ℕ) := ∀ ⦃N l : ℕ⦄, l+A.size ≤ N →
  ∃ P : Tile (Fin N), A.Fits l P ∧ Ordinary P n

theorem make_top (d : ℕ) (p : FitsTower (tower d) d) (f : Bool)
    (s : l+((tower d).crown (tower d) f).size ≤ N) :
    ∃ Z : Tile (Fin N), ((tower d).crown (tower d) f).Fits l Z ∧
      (f=false → Ordinary Z (d+1)) ∧ (f=true → Marked Z (d+1)) := by
  simp only [Form.crown] at s
  obtain ⟨P,u,q⟩ := p (N:=N) (l:=l+1) (by omega)
  obtain ⟨Q,v,r⟩ := p (N:=N) (l:=l+1+(tower d).size) (by omega)
  let x : Fin N := ⟨l,by omega⟩
  let y : Fin N := ⟨l+1+(tower d).size+(tower d).size,by omega⟩
  obtain ⟨nx,ny,ne,z⟩ := u.crown v x y rfl rfl f
  refine ⟨_,z,?_,?_⟩
  · rintro rfl G a b w k
    exact trunk (crown _ nx ny ne w k) k q r
  rintro rfl G a b w k
  exact chord (crown _ nx ny ne w k) q r

theorem fit_tower (d : ℕ) : FitsTower (tower d) d := by
  induction d with
  | zero =>
    intro N l h
    change l+1 ≤ N at h
    let x : Fin N := ⟨l,by omega⟩
    refine ⟨_,Form.unit_ok x,?_⟩
    intro G a b _ _
    refine ⟨.leaf _,fun e => e.ne rfl,singletonMode x,?_⟩
    rw [show (Tile.unit x).ends=(fun _ => x) by funext i; cases i <;> rfl]
    exact oneDepot _ _
  | succ d ih =>
    intro N l h
    obtain ⟨P,p,k,_⟩ := make_top d ih false (N:=N) (l:=l) h
    exact ⟨P,p,k rfl⟩

theorem fit_head (d : ℕ) (s : l+(headpiece d).size ≤ N) :
    ∃ P : Tile (Fin N), (headpiece d).Fits l P ∧ Marked P (d+1) := by
  obtain ⟨P,p,_,k⟩ := make_top d (fit_tower d) true (N:=N) (l:=l) s
  exact ⟨P,p,k rfl⟩

end EVC.Site

/-
From any legal closed play on these labelled graphs derive the local measurements.
In the reverse direction realize a schedule as a family of guard placements.
-/

namespace EVC.Site
open Finset EVC.Current EVC.Delay EVC.Charge
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {F : Set (Finset V)}
  {D A B : Finset V} {P Q X Y : Tile V} {x y a b c : V} {n m T k K : ℕ}
  {M N : Meter} {f : ℤ → Round G F}

def wire (f : ℤ → Round G F) (x y : V) : Wire := fun t => current x y (f t)
def spare (f : ℤ → Round G F) (D : Finset V) (k : ℕ) : Wire :=
  fun t => (mass D (f t).src:ℤ)-k


theorem inside_mass (U D : Finset V) : mass D U ≤ D.card :=
  card_le_card inter_subset_right

theorem wire_rep (p : Orbit followed T f) (x y : V) : Repeats T (wire f x y) :=
  fun t => congrArg (current x y) (p.rep t)
theorem spare_rep (p : Orbit followed T f) (D : Finset V) (k : ℕ) : Repeats T (spare f D k) :=
  fun t => by unfold spare; rw [p.rep t]
theorem wire_unit (f : ℤ → Round G F) (x y : V) : UnitFlow (wire f x y) :=
  fun t => Current.unit x y (f t).travel
theorem spare_limit (f : ℤ → Round G F) (h : ∀ U ∈ F, k ≤ mass D U) (r : D.card ≤ K) :
    Held K (spare f D k) := by
  intro t
  have := h _ (f t).valid
  have := inside_mass (f t).src D
  unfold spare; omega

theorem spare_add (f : ℤ → Round G F) (n m : ℕ) (dis : Disjoint A B) :
    spare f (A∪B) (n+m) = spare f A n + spare f B m := by
  funext t
  rw [Pi.add_apply,spare,spare,spare,union_mass dis]
  omega

theorem in_balance (p : Orbit followed T f) (bdr : Boundary G D x y a b) (k : ℕ) :
    Balanced (wire f x y) (wire f a b) (spare f D k) := by
  intro t
  have e : (f t).dst=(f (t+1)).src := p.step t
  simp only [spare,← e,sub_sub_sub_cancel_right]
  exact balance bdr (f t).ok

theorem ThreeIn (p : Orbit followed T f) (t : Three G D x y a b c) (k : ℕ) :
    Balanced (wire f x y) (wire f a b+wire f a c) (spare f D k) := by
  intro i
  have e : (f i).dst=(f (i+1)).src := p.step i
  simp only [spare,← e,sub_sub_sub_cancel_right]
  exact t.total (f i).ok

theorem ThreeOut (p : Orbit followed T f) (t : Three G D x y a b c) (k : ℕ) :
    Balanced (wire f b a + wire f c a) (wire f y x) (spare f D k) := by
  intro i
  have l := ThreeIn p t k i
  simp only [Pi.add_apply,wire,current] at l ⊢
  rw [negative a b,negative a c,negative x y]
  omega

structure Report (G : SimpleGraph V) (F : Set (Finset V)) (P : Tile V) (x y : V) (M : Meter) (k : ℕ) : Prop where
  min : ∀ U ∈ F, k ≤ mass P.D U
  flow : ∀ ⦃T⦄ ⦃f : ℤ → Round G F⦄, Orbit followed T f →
    Charge.Run M T (wire f x P.l) (wire f P.r y) (spare f P.D k)

theorem Report.single {slow : Bool} (bdr : P.Border G x y) (sz : P.D.card ≤ K)
    (lo : ∀ U ∈ F, k ≤ mass P.D U) (h : slow=true → Bound G F P.D k) :
    Report G F P x y (meter K slow) k := by
  refine ⟨lo,?_⟩
  intro T f p
  refine atom_iff.mpr ⟨p.pos,wire_rep p _ _,wire_rep p _ _,spare_rep p _ _,
    wire_unit _ _ _,wire_unit _ _ _,spare_limit f lo sz,in_balance p bdr _,?_⟩
  intro q t
  have b := h q _ (f t).valid
  have e : (f t).dst=(f (t+1)).src := p.step t
  have w : (f t).dst ∈ F := e.symm ▸ (f (t+1)).valid
  by_cases k0 : mass P.D (f t).src=k
  · have r := sealed_sign (b.2 k0 _ w (f t).travel (f t).ok) P.right bdr.2.2.2.1
    change value P.r y (f t).travel ≤ _
    rw [spare,k0,sub_self]; exact r
  have u := wire_unit f P.r y t
  unfold spare; omega

theorem Report.join (d : Disjoint P.D Q.D)
    (p : Report G F P x Q.l M n) (q : Report G F Q P.r y N m) :
    Report G F (P.join Q d) x y (seq M N) (n+m) := by
  refine ⟨fun U u => ?_,fun _ f r => seq_iff.mpr ⟨_,_,_,p.flow r,q.flow r,spare_add f n m d⟩⟩
  rw [Tile.join,union_mass d]; exact Nat.add_le_add (p.min U u) (q.min U u)

theorem Report.forked {d : Apart X P Q Y} (o : Joining G d x y)
    (p : Report G F P X.r Y.l M n) (q : Report G F Q X.r Y.l N m)
    (u : ∀ U ∈ F, 4 ≤ mass X.D U) (v : ∀ U ∈ F, 4 ≤ mass Y.D U)
    (a : X.D.card ≤ 6) (b : Y.D.card ≤ 6) :
    Report G F d.fork x y (fork M N) (4+(n+m)+4) := by
  refine ⟨?_,?_⟩
  · intro i h
    simp only [Apart.fork,union_mass d.lst,union_mass d.fst,union_mass d.mid]
    exact Nat.add_le_add (Nat.add_le_add (u _ h) (Nat.add_le_add (p.min _ h) (q.min _ h))) (v _ h)
  intro T f r
  refine fork_iff.mpr ⟨_,_,_,_,_,_,_,_,p.flow r,q.flow r,
    ⟨wire_rep r _ _,wire_rep r _ _,spare_rep r _ _,spare_rep r _ _,
    wire_unit _ _ _,wire_unit _ _ _,spare_limit f u a,spare_limit f v b,
    ThreeIn r o.left _,ThreeOut r o.right _⟩,?_⟩
  simp only [Apart.fork,spare_add _ _ _ d.lst,spare_add _ _ _ d.fst,spare_add _ _ _ d.mid]
  abel
end EVC.Site

namespace EVC.Site
open Finset EVC.Transport EVC.Delay EVC.Charge
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {P Q X Y : Tile V}
  {x y : V} {n m d h T : ℕ} {u v w a b : Wire} {e r c : ℤ} {D : Finset V}

def sig (u : Wire) : Stream := fun t => decide (0 < u t)
theorem digit (p : Bit u) (t : ℤ) : ((sig u t).toNat:ℤ)=u t := by
  have := p t
  by_cases e : 0 < u t <;> simp [sig,e] <;> omega

theorem blend (p : Bit u) (q : Bit v) (s : Bit (u+v)) : Blend (sig (u+v)) (sig u) (sig v) := by
  intro t
  have := digit p t; have := digit q t; have k := digit s t
  rw [Pi.add_apply] at k; omega

def Power (T k : ℕ) (p : ℤ → ℕ) (e : ℤ) :=
  total T (fun t => (p t:ℤ)-k)=e

theorem Power.join {p q : ℤ → ℕ} (l : Power T n p e) (g : Power T m q r) :
    Power T (n+m) (p+q) (e+r) := by
  unfold Power at *
  rw [← l,← g,← total_add]; congr 1
  funext t; rw [Pi.add_apply]; omega

theorem Power.fixed (T n : ℕ) : Power T n (fun _ => n) 0 := by simp [Power,total]

def Feed (G : SimpleGraph V) (P : Tile V) (T n : ℕ) (u v : Wire) (e : ℤ) :=
  ∃ p, Channel G P.D P.l P.r p (sig u) (sig v) ∧ Power T n p e

theorem Feed.join (s : Serial G P Q)
    (p : Feed G P T n u v e) (q : Feed G Q T m v w r) :
    Feed G (P.join Q s.dis) T (n+m) u w (e+r) := by
  obtain ⟨_,l,x⟩ := p
  obtain ⟨_,k,y⟩ := q
  exact ⟨_,l.series k s.dis s.edge,x.join y⟩

def RelayPin (P : Tile V) :=
  ∀ ⦃G⦄, P.Inside G → ∃ A B, P.D = A∪B ∧ Pivot G A B P.l P.r

theorem RelayPin.feed (z : RelayPin P) (w : P.Inside G) (s : Stream) :
    Channel G P.D P.l P.r (fun _ => 4) s s := by
  obtain ⟨_,_,e,j⟩ := z w
  rw [e]; exact j.relay s

theorem Feed.fork {k : Apart X P Q Y} (s : Joining G k x y)
    (l : RelayPin X) (j : RelayPin Y)
    (p : Feed G P T n u v e) (q : Feed G Q T m a b r)
    (t : Train T u) (w : Train T v) (i : Train T a) (o : Train T b)
    (f : Bit (u+a)) (g : Bit (v+b)) :
    Feed G k.fork T (4+(n+m)+4) (u+a) (v+b) (e+r) := by
  obtain ⟨_,p,h⟩ := p
  obtain ⟨_,q,d⟩ := q
  refine ⟨_,p.parallel q (l.feed s.l _) (j.feed s.r _) s.ports
    (blend t.bit i.bit f) (blend w.bit o.bit g),?_⟩
  simpa only [zero_add,add_zero] using
    ((Power.fixed T 4).join (h.join d)).join (Power.fixed T 4)

def height (h : ℕ) := h+5

theorem Feed.ordinary {M : Modes V} (d0 : Depot G P.D P.ends (height h) M)
    (p : Train T u) (q : Full u h) :
    Feed G P T (base (height h)) u (shift u 1) (total T u) := by
  have k (t : ℤ) : Due (sig u) t (height h-1) := by
    obtain ⟨i,l,r,v⟩ := count_pos (q t)
    exact ⟨(i-t).toNat,by unfold height; omega,by rw [show t+((i-t).toNat:ℤ)=i by omega]; simp [sig,v]⟩
  have c := d0.stage (sig u) k
  refine ⟨fun t => base (height h)+(lag (sig u) t).toNat,⟨c⟩,?_⟩
  unfold Power
  rw [← total_shift p.rep 1]
  apply congrArg (total T)
  funext t; simp only [Nat.cast_add,add_sub_cancel_left]
  exact digit p.bit (t-1)

end EVC.Site

namespace EVC.Site
open Finset EVC.Transport EVC.Delay EVC.Charge EVC.Transport.Zone
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {P : Tile V}
  {d h T n : ℕ} {j : ℤ} {u : Wire}

def amount (d h : ℕ) : ℕ → ℕ
  | 0 => base d
  | n+1 => base h+(amount d h n+base h)

def stretch (u : Wire) (d : ℕ) := sig (Charge.shift u d)

theorem stretch_dense (q : Full u (2*d)) : Dense (stretch u d) d := by
  intro t
  obtain ⟨i,l,r,w⟩ := count_pos ((q.move d) t)
  exact ⟨i,l,by omega,by simp [stretch,sig,w]⟩

theorem stretch_in (u : Wire) (d : ℕ) : inp (stretch u d) d = sig u := by
  funext t
  simp only [inp,cut,lo,show -(d:ℤ) ≤ 0 by omega,if_true,stretch,sig,Charge.shift]
  rw [show t- -↑d-↑d=t by omega]

theorem stretch_out (u : Wire) (d : ℕ) :
    out (stretch u d) d = sig (Charge.shift u (2*d : ℕ)) := by
  funext t
  simp only [out,cut,hi,show ¬(d:ℤ)+1 ≤ 0 by omega,if_false,stretch,sig,Charge.shift]
  rw [show t-(↑d+1)+1-↑d=t-↑(2*d:ℕ) by omega]; rfl

theorem flash_power (p : Train T u) (d h : ℕ) (i : ℤ) (q : i≠0) :
    Power T (base h) (fun t => bill (loc d h) i (i+1) (std (stretch u d) d h t))
      (total T u) := by
  have eq : Ico i (i+1) = {i} := by ext; simp; omega
  let k := if i<0 then i+1+d else i+d
  have z (t : ℤ) :
      (↑(bill (loc d h) i (i+1) (std (stretch u d) d h t)):ℤ)-base h = Charge.shift u k t := by
    simp only [bill,eq,sum_singleton,loc,q,if_false,std,bit,Nat.cast_add,add_sub_cancel_left]
    exact (digit (p.bit.move d) _).trans (by
      unfold k Charge.shift; split <;> congr 1 <;> omega)
  unfold Power
  simp only [z,total_shift p.rep]

theorem zone_power (p : Train T u) (d h n : ℕ) :
    Power T (amount d h n) (fun t => bill (loc d h) (lo n) (hi n) (std (stretch u d) d h t))
      (2*(n:ℤ)*total T u) := by
  induction n with
  | zero =>
    have e : Ico (lo 0) (hi 0) = {0} := by ext; simp [lo,hi]; omega
    simp [Power,bill,e,loc,std,bit,amount,total]
  | succ n ih =>
    have a : lo (n+1)+1=lo n := by unfold lo; omega
    have b : hi n+1=hi (n+1) := by unfold hi; omega
    have l := flash_power p d h (lo (n+1)) (by unfold lo; omega)
    have r := flash_power p d h (hi n) (by unfold hi; omega)
    rw [a] at l; rw [b] at r
    have k := l.join (ih.join r)
    rw [show total T u + (2*(n:ℤ)*total T u+total T u) = 2*(↑(n+1:ℕ):ℤ)*total T u by
      push_cast; ring] at k
    have z : lo n ≤ hi n := by unfold lo hi; omega
    simp only [Power,Pi.add_apply] at k
    simp only [Power,amount,bill_add (show lo (n+1) ≤ lo n by omega)
        (show lo n ≤ hi (n+1) by omega),bill_add z (show hi n ≤ hi (n+1) by omega)]
    exact k

theorem Feed.marked (q : Tape G P.D P.l P.r (loc d (height h)) (lo d) (hi d))
    (dd : 0 < d) (sm : 2*d ≤ h) (p : Train T u) (f : Full u (2*d)) :
    Feed G P T (amount d (height h) d) u (Charge.shift u (2*d : ℕ)) (2*(d:ℤ)*total T u) := by
  have k := Zone.channel q dd (stretch_dense f) (by unfold height; omega)
  rw [stretch_in,stretch_out] at k
  exact ⟨_,k,zone_power p _ _ _⟩

theorem Feed.constant {A : ℕ} (z : Feed G P T n u u (A*(T:ℤ))) (p : 0 < T) :
    Channel G P.D P.l P.r (fun _ => n+A) (sig u) (sig u) := by
  obtain ⟨w,⟨k⟩,y⟩ := z
  have step (t : ℤ) : w (t+1)=w t := by
    obtain ⟨p,b⟩ := k.start t
    obtain ⟨q,c,r⟩ := k.go b .right
    have s := Ship.same r
    have v : (∑ i,q i) = (w (t+1):ℤ) := (k.fit (k.sub c)).2
    have d := (k.fit (k.sub b)).2
    simp only [exits,entries,emit,Pi.sub_apply,sum_sub_distrib,d,v] at s
    cases g : sig u t <;> simp [g,mask,dot] at s <;> omega
  have same (t : ℤ) : w t=w 0 := by
    induction t using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [step,ih]
    | pred i ih =>
      have h := step (-(i:ℤ)-1)
      rw [sub_add_cancel] at h
      exact h.symm.trans ih
  have e : (w 0:ℤ)-n=A := by
    apply mul_left_cancel₀ (by omega : (T:ℤ)≠0)
    unfold Power at y
    rw [mul_comm (T:ℤ) (A:ℤ),← y,← total_const]
    exact congrArg (total T) (funext (fun t => by rw [same t]))
  have eq : w=(fun _ => n+A) := funext fun t => by rw [same t]; omega
  rw [← eq]
  exact ⟨k⟩
end EVC.Site

namespace EVC.Site
open Finset EVC.Transport EVC.Delay EVC.Charge EVC.Transport.Zone
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {P Q Z : Tile V}
  {F : Set (Finset V)} {D A B : Finset V} {x y : V} {d h T n K m a N : ℕ}

theorem bound_pair (p : Bound G F A n) (q : Bound G F B m) (s : Disjoint A B) :
    Bound G F (A∪B) (n+m) := by
  intro U v
  obtain ⟨l,z⟩ := p _ v
  obtain ⟨r,w⟩ := q _ v
  rw [union_mass s]
  refine ⟨by omega,?_⟩
  intro eq U' h t e i j hi hj b
  simp only [mem_union,not_or] at hi hj
  rcases hi with k|k
  · exact z (by omega) _ h t e k hj.1 b
  exact w (by omega) _ h t e k hj.2 b

theorem surround (p : Bound G F P.D m) (q : Bound G F Z.D m)
    (s : Disjoint Q.D Z.D) (t : Disjoint P.D (Q.D∪Z.D))
    (e : Q.Border G P.r Z.l) {k : ℕ} (r : Rim G F D d n Q.D k) :
    Rim G F D d (n+1) (P.D ∪ (Q.D ∪ Z.D)) (m+(k+m)) := by
  rw [disjoint_union_right] at t
  have g := r.grow (disjoint_union_right.mpr ⟨t.1.symm,s⟩) (bound_pair p q t.2) (by
    intro i j u v w
    rcases e.2.2.2.2.2 _ u _ v w with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact mem_union_left _ P.right
    exact mem_union_right _ Z.left)
  rwa [union_left_comm,add_left_comm] at g

theorem Form.Fits.size {A : Form} {Z : Tile (Fin N)} (p : A.Fits a Z) : Z.D.card ≤ A.size := by
  let f : ↥Z.D → Fin A.size := fun x => ⟨x.val.val-a,by have := (p.region _).mp x.property; omega⟩
  have inj : Function.Injective f := by
    intro i j h
    have k : i.val.val-a=j.val.val-a := congrArg Fin.val h
    have := (p.region _).mp i.property
    have := (p.region _).mp j.property
    exact Subtype.ext (Fin.ext (by omega))
  simpa using Fintype.card_le_of_injective f inj

def cap (h : ℕ) := (tower (height h)).size + ∑ i ∈ range h, (headpiece i).size
def roundForm (h d : ℕ) : ℕ → Form
  | 0 => headpiece d
  | n+1 => (tower (height h)).join ((roundForm h d n).join (tower (height h)))

variable [Fintype V]

def Ribbon (P : Tile V) (h d n : ℕ) := ∀ ⦃G x y⦄, P.Inside G → P.Border G x y →
  Nonempty (Tape G P.D P.l P.r (loc (d+1) (height h)) (lo n) (hi n)) ∧
  ∀ ⦃F⦄, Closed G F → Covered G F →
    Report G F P x y (core (cap h) n) (amount (d+1) (height h) n) ∧
    ∃ D, Nonempty (Marker G d D) ∧ Rim G F D (base (d+1)) n P.D (amount (d+1) (height h) n)

theorem single_tape {i : ℤ} {M : Modes V} (u : Depot G P.D P.ends h M) (k : i≠0) :
    Nonempty (Tape G P.D P.l P.r (loc d h) i (i+1)) := by
  have v : Depot G P.D P.ends ((loc d h).height i) M := by simp [loc,k,u]
  exact ⟨Tape.one (a:=i) (C:=loc d h) v (by simp [loc,k]) (by simp [loc,k])⟩

theorem ribbon_zero (q : Marked P (d+1)) (size : P.D.card ≤ cap h) : Ribbon P h d 0 := by
  intro G x y r b
  obtain ⟨⟨m⟩,e,M,u,l⟩ := q r b
  constructor
  · have v : Depot G P.D P.ends ((loc (d+1) (height h)).height 0) M := by simp [loc,u]
    have t := Tape.one (a:=0) (C:=loc (d+1) (height h)) v (fun _ => e)
      (fun _ => by simp only [loc,if_true]; exact l)
    simpa only [lo,hi,Nat.cast_zero,neg_zero,Tile.ends,two] using (show Nonempty _ from ⟨t⟩)
  intro F cl cov
  have lo : ∀ U ∈ F, base (d+1) ≤ mass P.D U := fun _ v => (m.guards cl cov v).1
  exact ⟨Report.single b size lo (by simp),P.D,⟨m⟩,.center lo⟩

theorem ribbon_grow (p : Ordinary P (height h)) (r : Ribbon Q h d n)
    (q : Ordinary Z (height h)) (ps : P.D.card ≤ cap h) (qs : Z.D.card ≤ cap h)
    (s : Disjoint Q.D Z.D) (t : Disjoint P.D (Q.D∪Z.D)) :
    Ribbon (P.join (Q.join Z s) t) h d (n+1) := by
  intro G x y k b
  have w := Tile.join_serial t k
  have v := Tile.join_serial s w.last
  obtain ⟨l,e⟩ := w.cuts b
  obtain ⟨a,c⟩ := v.cuts (d:=s) e
  obtain ⟨tl,_,_,ml⟩ := p w.first l
  obtain ⟨tr,_,_,mr⟩ := q v.last c
  obtain ⟨⟨m⟩,g⟩ := r v.first a
  constructor
  · have i := single_tape (d:=d+1) (i:=lo (n+1)) ml (by unfold lo; omega)
    have j := single_tape (d:=d+1) (i:=hi n) mr (by unfold hi; omega)
    rw [show lo (n+1)+1=lo n by unfold lo; omega] at i
    rw [show hi n+1=hi (n+1) by unfold hi; omega] at j
    obtain ⟨i⟩ := i; obtain ⟨j⟩ := j
    exact ⟨i.chain (m.chain j s v.edge) t w.edge⟩
  intro F cl cov
  obtain ⟨mid,D,z,ri⟩ := g cl cov
  have f := tl.lower cl; have k := tr.lower cl
  have r1 := Report.single (slow:=true) l ps (fun _ u => (f _ u).1) (fun _ => f)
  have r2 := Report.single (slow:=true) c qs (fun _ u => (k _ u).1) (fun _ => k)
  exact ⟨Report.join t r1 (Report.join s mid r2),D,z,surround f k s t a ri⟩

end EVC.Site

namespace EVC.Site
open OMA.S_arxiv_2504_04897 Finset SimpleGraph EVC.Transport
variable {V : Type} {G : SimpleGraph V} {x y a b c d i j : V}

noncomputable def ear (x a b y : V) :=
  ((edge x a ⊔ edge a b) ⊔ edge x b) ⊔ edge b y

def earPair (x a b y i j : V) :=
  ((Edge x a i j ∨ Edge a b i j) ∨ Edge x b i j) ∨ Edge b y i j

theorem ear_iff (h : x≠a) (k : a≠b) (r : x≠b) (s : b≠y) :
    (ear x a b y).Adj i j ↔ earPair x a b y i j := by
  rw [earPair,← edge_pair h,← edge_pair k,← edge_pair r,← edge_pair s]
  rfl

theorem ear_built (h : x≠a) (k : a≠b) (r : x≠b) (s : b≠y) (p : x≠y) (q : a≠y) :
    Builds {x,a,b,y} (ear x a b y) x y := by
  have f := Builds.series (Builds.edge _ _ h) (Builds.edge _ _ k)
    (by ext; simp; grind)
  have g := Builds.parallel f (Builds.edge _ _ r) (by ext; simp; tauto)
  have z := Builds.series g (Builds.edge _ _ s) (by ext; simp; grind)
  unfold ear
  convert z using 1
  ext; simp; tauto

variable [DecidableEq V]

noncomputable def pin (x a b y c d : V) (f : Disjoint ({x,a,b} : Finset V) {y,c,d})
    (u : x≠a) (v : a≠b) (w : x≠b) (r : y≠c) (s : c≠d) (t : y≠d) : Tile V where
  D := {x,a,b}∪{y,c,d}
  l := x
  r := y
  left := by simp
  right := by simp
  g := (ear x a b y ⊔ ear y c d x) ⊔ edge x y
  path := by
    have l := disjoint_left.mp f (show x∈({x,a,b} : Finset V) by simp)
    have m := disjoint_right.mp f (show y∈({y,c,d} : Finset V) by simp)
    simp only [mem_insert,mem_singleton,not_or] at l m
    have i := ear_built u v w (Ne.symm m.2.2) l.1 (Ne.symm m.2.1)
    have j := reverse_path (ear_built r s t (Ne.symm l.2.2) m.1 (Ne.symm l.2.1))
    have g := Builds.parallel i j (by
      ext z
      have h := rej f z
      simp only [mem_insert,mem_singleton] at h
      simp; grind)
    have k := Builds.parallel g (Builds.edge _ _ l.1) (by ext; simp; tauto)
    left
    convert k using 1
    ext z; simp; tauto

theorem pin_ok (f : Disjoint ({x,a,b} : Finset V) {y,c,d})
    (u : x≠a) (v : a≠b) (w : x≠b) (r : y≠c) (s : c≠d) (t : y≠d) :
    RelayPin (pin x a b y c d f u v w r s t) := by
  intro G h
  have m := disjoint_left.mp f (show x∈({x,a,b} : Finset V) by simp)
  have n := disjoint_right.mp f (show y∈({y,c,d} : Finset V) by simp)
  simp only [mem_insert,mem_singleton,not_or] at m n
  have src {i j} (e : (ear x a b y).Adj i j) : G.Adj i j := h.use (.inl (.inl e))
  have dst {i j} (e : (ear y c d x).Adj i j) : G.Adj i j := h.use (.inl (.inr e))
  have l {i j} := fun (z : earPair x a b y i j) => src ((ear_iff u v w (Ne.symm n.2.2)).mpr z)
  have k {i j} := fun (z : earPair y c d x i j) => dst ((ear_iff r s t (Ne.symm m.2.2)).mpr z)
  refine ⟨{x,a,b},{y,c,d},rfl,⟨a,b,rfl,l ?_,l ?_,l ?_⟩,
    ⟨c,d,rfl,k ?_,k ?_,k ?_⟩,f,h.use (.inr ((edge_pair m.1).mpr (.inl ⟨rfl,rfl⟩))),?_⟩
  all_goals try solve | simp [earPair,Edge,pin]
  intro i j hi hj e
  have g : ((ear x a b y).Adj i j ∨ (ear y c d x).Adj i j) ∨ (edge x y).Adj i j :=
    (h (mem_union_left _ hi.1) (mem_union_right _ hj.1)).mp e
  have is := disjoint_left.mp f hi.1
  have js := disjoint_right.mp f hj.1
  change Side _ x i at hi; change Side _ y j at hj
  simp only [ear_iff u v w (Ne.symm n.2.2),ear_iff r s t (Ne.symm m.2.2),edge_pair m.1,earPair,Edge] at g
  simp only [Side,mem_insert,mem_singleton,not_or] at is js hi hj
  grind only

def pinForm : Form := ⟨6,fun l i j =>
  (earPair l (l+1) (l+2) (l+5) i j ∨ earPair (l+5) (l+3) (l+4) l i j) ∨ Edge l (l+5) i j⟩

theorem pin_fit {N l : ℕ} (p : l+6≤N) :
    ∃ P : Tile (Fin N), pinForm.Fits l P ∧ RelayPin P ∧ P.D.card ≤ 6 := by
  let x : Fin N := ⟨l,by omega⟩
  have hx : x.val = l := rfl
  let a : Fin N := ⟨l+1,by omega⟩
  have ha : a.val = l+1 := rfl
  let b : Fin N := ⟨l+2,by omega⟩
  have hb : b.val = l+2 := rfl
  let c : Fin N := ⟨l+3,by omega⟩
  have hc : c.val = l+3 := rfl
  let d : Fin N := ⟨l+4,by omega⟩
  have hd : d.val = l+4 := rfl
  let y : Fin N := ⟨l+5,by omega⟩
  have hy : y.val = l+5 := rfl
  have t : Disjoint ({x,a,b} : Finset (Fin N)) {y,c,d} := by
    apply Finset.disjoint_left.mpr; simp only [mem_insert,mem_singleton]; intros; omega
  have u : x≠a := by omega
  have v : a≠b := by omega
  have w : x≠b := by omega
  have r : y≠c := by omega
  have s : c≠d := by omega
  have z : y≠d := by omega
  have fit : pinForm.Fits l (pin x a b y c d t u v w r s z) := by
    refine ⟨rfl,rfl,?_,?_⟩
    · intro i; simp only [pin,pinForm,mem_union,mem_insert,mem_singleton]; omega
    intro i j
    change (((ear x a b y).Adj i j ∨ (ear y c d x).Adj i j) ∨ (edge x y).Adj i j) ↔ _
    rw [ear_iff u v w (by omega),ear_iff r s z (by omega),edge_pair (show x≠y by omega)]
    simp only [earPair,Form.edge_val]
    rfl
  exact ⟨_,fit,pin_ok _ _ _ _ _ _ _,fit.size⟩
end EVC.Site

namespace EVC.Site
open Finset EVC.Transport EVC.Delay EVC.Charge
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {P Q X Y : Tile V}
  {F : Set (Finset V)} {x y : V} {d h T n m a N : ℕ} {W R : Plant}

theorem fit_ordinary (p : a+(tower (height h)).size ≤ N) :
    ∃ P : Tile (Fin N), (tower (height h)).Fits a P ∧ Ordinary P (height h) ∧ P.D.card ≤ cap h := by
  obtain ⟨P,s,k⟩ := fit_tower _ p
  exact ⟨P,s,k,s.size.trans (Nat.le_add_right _ _)⟩

theorem fit_round (dd : d < h) (p : a+(roundForm h d n).size ≤ N) :
    ∃ P : Tile (Fin N), (roundForm h d n).Fits a P ∧ Ribbon P h d n := by
  induction n generalizing a with
  | zero =>
    obtain ⟨P,s,k⟩ := fit_head d p
    have b : (headpiece d).size ≤ ∑ i ∈ range h, (headpiece i).size :=
      single_le_sum (f:=fun i => (headpiece i).size) (fun _ _ => Nat.zero_le _) (mem_range.mpr dd)
    exact ⟨P,s,ribbon_zero k (s.size.trans (b.trans (Nat.le_add_left _ _)))⟩
  | succ n ih =>
    simp only [roundForm,Form.join] at p
    obtain ⟨P,u,w,j⟩ := fit_ordinary (h:=h) (a:=a) (N:=N) (by omega)
    obtain ⟨Q,v,r⟩ := ih (a:=a+(tower (height h)).size) (by omega)
    obtain ⟨Z,t,y,g⟩ := fit_ordinary (h:=h) (a:=a+(tower (height h)).size+(roundForm h d n).size)
      (N:=N) (by omega)
    exact ⟨_,u.join (v.join t),ribbon_grow w r y j g _ _⟩

def plot (h : ℕ) : Plant → Form
  | .pulse => tower (height h)
  | .spot d => roundForm h (d-1) d
  | .join A B => (plot h A).join (plot h B)
  | .both A B => pinForm.split (plot h A) (plot h B) pinForm

def cost (h : ℕ) : Plant → ℕ
  | .pulse => base (height h)
  | .spot d => amount d (height h) d
  | .join A B => cost h A + cost h B
  | .both A B => 4+(cost h A + cost h B)+4

structure Physical (P : Tile V) (h : ℕ) (W : Plant) : Prop where
  report : ∀ ⦃G x y⦄, P.Inside G → P.Border G x y → ∀ ⦃F⦄, Closed G F → Covered G F →
    Report G F P x y (test (cap h) W) (cost h W)
  feed : ∀ ⦃G x y⦄, P.Inside G → P.Border G x y → ∀ ⦃T u v e⦄,
    Plan h T W u v e → Feed G P T (cost h W) u v e

theorem Physical.pulse (p : Ordinary P (height h)) (k : P.D.card ≤ cap h) :
    Physical P h .pulse := by
  constructor
  · intro G x y z b F c _
    have f := (p z b).1.lower c
    exact Report.single b k (fun _ h => (f _ h).1) (fun _ => f)
  intro G x y z b T u v e a
  obtain ⟨_,_,M,q⟩ := p z b
  cases a with
  | pulse t r => exact Feed.ordinary q t r

theorem Physical.spot (p : Ribbon P h d (d+1)) :
    Physical P h (.spot (d+1)) := by
  constructor
  · intro G x y z b F c v
    obtain ⟨q,D,⟨k⟩,m⟩ := (p z b).2 c v
    refine ⟨q.min,fun T f r => req_iff.mpr ⟨q.flow r,?_⟩⟩
    intro t
    have e := k.block c v m (f t).valid
    unfold spare; rw [cost]; omega
  intro G x y z b T u v e a
  obtain ⟨t⟩ := (p z b).1
  cases a with
  | spot dd sm w g => exact Feed.marked t dd sm w g

theorem Physical.join (l : Physical P h W) (r : Physical Q h R) (d : Disjoint P.D Q.D) :
    Physical (P.join Q d) h (.join W R) := by
  constructor
  · intro G x y z b F c v
    have s := Tile.join_serial d z
    obtain ⟨a,t⟩ := s.cuts b
    exact Report.join d (l.report s.first a c v) (r.report s.last t c v)
  intro G x y z b T u v e a
  have s := Tile.join_serial d z
  obtain ⟨i,t⟩ := s.cuts b
  cases a with
  | join g k => exact Feed.join s (l.feed s.first i g) (r.feed s.last t k)

omit [Fintype V] in
theorem RelayPin.min (u : RelayPin X) (p : X.Inside G) (c : Covered G F) :
    ∀ z ∈ F, 4 ≤ mass X.D z := by
  obtain ⟨A,B,h,v⟩ := u p
  rw [h]; exact fun _ w => v.count (c _ w)

theorem Physical.both (l : Physical P h W) (r : Physical Q h R)
    (x1 : RelayPin X) (y1 : RelayPin Y) (x2 : X.D.card ≤ 6) (y2 : Y.D.card ≤ 6)
    (d : Apart X P Q Y) : Physical d.fork h (.both W R) := by
  constructor
  · intro G x y z b F c v
    have o := joining z b
    have p := o.n.first; have q := o.n.flip.first
    exact Report.forked o (l.report p.inside p.border c v) (r.report q.inside q.border c v)
      (x1.min o.l v) (y1.min o.r v) x2 y2
  intro G x y z b T u v e a
  have o := joining z b
  have p := o.n.first; have q := o.n.flip.first
  cases a with
  | both w k i j =>
    exact Feed.fork o x1 y1 (l.feed p.inside p.border w) (r.feed q.inside q.border k)
      w.sound.1 w.sound.2.1 k.sound.1 k.sound.2.1 i j

theorem manufacture (q : Sized h W) (p : a+(plot h W).size ≤ N) :
    ∃ P : Tile (Fin N), (plot h W).Fits a P ∧ Physical P h W := by
  induction W generalizing a with
  | pulse =>
    obtain ⟨P,l,w,k⟩ := fit_ordinary (h:=h) p
    exact ⟨P,l,Physical.pulse w k⟩
  | spot d =>
    obtain ⟨t,u⟩ := q
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨P,v,w⟩ := fit_round (n:=d+1) (d:=d) (h:=h) (by omega) p
      exact ⟨P,v,Physical.spot w⟩
  | join W Z ih jh =>
    simp only [plot,Form.join] at p
    obtain ⟨P,s,g⟩ := ih q.1 (a:=a) (by omega)
    obtain ⟨Q,t,k⟩ := jh q.2 (a:=a+(plot h W).size) (by omega)
    exact ⟨_,s.join t,g.join k _⟩
  | both W Z ih jh =>
    simp only [plot,Form.split] at p
    have r : pinForm.size=6 := rfl
    obtain ⟨X,u,x,px⟩ := pin_fit (l:=a) (N:=N) (by omega)
    obtain ⟨P,s,g⟩ := ih q.1 (a:=a+pinForm.size) (by omega)
    obtain ⟨Q,t,k⟩ := jh q.2 (a:=a+(pinForm.size+(plot h W).size)) (by omega)
    obtain ⟨Y,v,y,py⟩ := pin_fit (l:=a+(pinForm.size+(plot h W).size+(plot h Z).size))
      (N:=N) (by omega)
    obtain ⟨d,w⟩ := Form.split_ok u s t v
    exact ⟨_,w,g.both k x y px py d⟩

end EVC.Site

namespace EVC.Site
open OMA.S_arxiv_2504_04897 Finset SimpleGraph EVC.Transport EVC.Delay
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {x y a b c i j : V} {P : Tile V}

noncomputable def spoke (x y a : V) := edge x a ⊔ edge a y
def spokeAdj (x y a i j : V) := Edge x a i j ∨ Edge a y i j

omit [DecidableEq V] in
theorem spoke_iff (l : x≠a) (r : y≠a) :
    (spoke x y a).Adj i j ↔ spokeAdj x y a i j := by
  rw [spokeAdj,← edge_pair l,← edge_pair r.symm]; rfl

omit [DecidableEq V] in
theorem spoke_built (d : x≠y) (l : x≠a) (r : y≠a) :
    Builds {x,y,a} (spoke x y a) x y := by
  have h := Builds.series (Builds.edge _ _ l) (Builds.edge _ _ r.symm)
    (by ext; simp; grind)
  unfold spoke
  convert h using 1
  ext; simp; tauto

def Store (P : Tile V) := ∀ ⦃G⦄, P.Inside G →
  (∃ S, P.D=({P.l,P.r}∪S : Finset V) ∧ Pocket G S P.l P.r) ∧
    ∀ U : Finset V, G.IsVertexCover (U : Set V) → 2 ≤ mass P.D U

noncomputable def storeTile (x y a b c : V) (d : x≠y)
    (f : Disjoint ({x,y} : Finset V) {a,b,c}) (u : a≠b) (v : a≠c) (w : b≠c) : Tile V where
  D := {x,y} ∪ {a,b,c}
  l := x
  r := y
  g := spoke x y a ⊔ spoke x y b ⊔ spoke x y c
  left := by simp
  right := by simp
  path := by
    have l := disjoint_left.mp f (show x ∈ ({x,y} : Finset V) by simp)
    have r := disjoint_left.mp f (show y ∈ ({x,y} : Finset V) by simp)
    simp only [mem_insert,mem_singleton,not_or] at l r
    have t := Builds.parallel (spoke_built d l.1 r.1) (spoke_built d l.2.1 r.2.1)
      (by ext; simp; grind)
    have z := Builds.parallel t (spoke_built d l.2.2 r.2.2) (by ext; simp; grind)
    left; convert z using 1
    ext; simp; tauto

theorem store_ok (d : x≠y) (f : Disjoint ({x,y} : Finset V) {a,b,c})
    (u : a≠b) (v : a≠c) (w : b≠c) : Store (storeTile x y a b c d f u v w) := by
  intro G h
  have l := disjoint_left.mp f (show x ∈ ({x,y} : Finset V) by simp)
  have r := disjoint_left.mp f (show y ∈ ({x,y} : Finset V) by simp)
  simp only [mem_insert,mem_singleton,not_or] at l r
  have near (i) (e : i ∈ ({a,b,c} : Finset V)) : G.Adj x i ∧ G.Adj y i := by
    have z : (spoke x y i) ≤ (storeTile x y a b c d f u v w).g := by
      simp only [mem_insert,mem_singleton] at e
      rcases e with rfl|rfl|rfl
      · exact le_sup_of_le_left le_sup_left
      · exact le_sup_of_le_left le_sup_right
      exact le_sup_right
    have n := disjoint_right.mp f e
    simp only [mem_insert,mem_singleton,not_or] at n
    exact ⟨h.use (z ((spoke_iff (Ne.symm n.1) (Ne.symm n.2)).mpr (.inl (.inl ⟨rfl,rfl⟩)))),
      h.use (z ((spoke_iff (Ne.symm n.1) (Ne.symm n.2)).mpr (.inr (.inr ⟨rfl,rfl⟩))))⟩
  constructor
  · refine ⟨{a,b,c},rfl,d,f,by simp [u,v,w],near,?_⟩
    intro i p j q e
    have s : ((spoke x y a).Adj i j ∨ (spoke x y b).Adj i j) ∨ (spoke x y c).Adj i j :=
      (h (mem_union_right _ p) (mem_union_right _ q)).mp e
    simp only [spoke_iff l.1 r.1,spoke_iff l.2.1 r.2.1,spoke_iff l.2.2 r.2.2,spokeAdj,Edge] at s
    have i0 := disjoint_right.mp f p; have j0 := disjoint_right.mp f q
    simp only [mem_insert,mem_singleton,not_or] at i0 j0
    grind only
  intro U cov
  change 2 ≤ mass ({x,y} ∪ {a,b,c}) U
  rcases cov (near a (by simp)).1 with p|p <;> rcases cov (near b (by simp)).2 with q|q
  · exact mass_two d (by simp) (by simp) p q
  · exact mass_two l.2.1 (by simp) (by simp) p q
  · exact mass_two (Ne.symm r.1) (by simp) (by simp) p q
  exact mass_two u (by simp) (by simp) p q

def storeForm : Form := ⟨5,fun l i j =>
  (spokeAdj l (l+4) (l+1) i j ∨ spokeAdj l (l+4) (l+2) i j) ∨ spokeAdj l (l+4) (l+3) i j⟩

theorem store_fit {N l : ℕ} (p : l+5≤N) :
    ∃ P : Tile (Fin N), storeForm.Fits l P ∧ Store P := by
  let x : Fin N := ⟨l,by omega⟩
  have hx : x.val = l := rfl
  let a : Fin N := ⟨l+1,by omega⟩
  have ha : a.val = l+1 := rfl
  let b : Fin N := ⟨l+2,by omega⟩
  have hb : b.val = l+2 := rfl
  let c : Fin N := ⟨l+3,by omega⟩
  have hc : c.val = l+3 := rfl
  let y : Fin N := ⟨l+4,by omega⟩
  have hy : y.val = l+4 := rfl
  have t : Disjoint ({x,y} : Finset (Fin N)) {a,b,c} := by
    apply Finset.disjoint_left.mpr; simp only [mem_insert,mem_singleton]; intros; omega
  refine ⟨_,⟨rfl,rfl,?_,?_⟩,store_ok (by omega : x≠y) t (by omega) (by omega) (by omega)⟩
  · intro i; simp only [storeTile,storeForm,mem_union,mem_insert,mem_singleton]; omega
  intro i j
  change (((spoke x y a).Adj i j ∨ (spoke x y b).Adj i j) ∨ (spoke x y c).Adj i j) ↔ _
  rw [spoke_iff (by omega) (by omega),spoke_iff (by omega) (by omega),spoke_iff (by omega) (by omega)]
  simp only [spokeAdj,Form.edge_val]
  rfl
end EVC.Site

/-
Close the path and the return route. The lower and upper arguments concern the
same graph, vertex labels and guard budget.
-/

namespace EVC.Site
open Finset EVC.Current EVC.Transport EVC.Delay
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {P Q : Tile V}
  {x y : V} {n k a N : ℕ}

def Drivable (P : Tile V) (k : ℕ) :=
  ∀ ⦃G⦄, P.Inside G → Nonempty (Roller G P.D P.l P.r k) ∧
    ∀ U : Finset V, G.IsVertexCover (U : Set V) → k ≤ mass P.D U

theorem Drivable.join (p : Drivable P k) (q : Drivable Q n) (d : Disjoint P.D Q.D) :
    Drivable (P.join Q d) (k+n) := by
  intro G h
  have s := Tile.join_serial d h
  obtain ⟨⟨l⟩,a⟩ := p s.first
  obtain ⟨⟨r⟩,b⟩ := q s.last
  refine ⟨⟨l.chain r d s.edge⟩,fun U u => ?_⟩
  change _ ≤ mass (P.D ∪ Q.D) U
  rw [union_mass d]
  exact Nat.add_le_add (a _ u) (b _ u)

theorem couple (e : x≠y) :
    ∃ d : Disjoint (Tile.unit x).D (Tile.unit y).D,
      Drivable ((Tile.unit x).join (Tile.unit y) d) 1 := by
  have d : Disjoint (Tile.unit x).D (Tile.unit y).D := by simp [Tile.unit,e]
  refine ⟨d,fun G h => ?_⟩
  have g : G.Adj x y := (Tile.join_serial d h).edge.1
  have w : ((Tile.unit x).join (Tile.unit y) d).D = {x,y} := by simp [Tile.join,Tile.unit]
  rw [w]
  refine ⟨⟨Roller.pair g⟩,?_⟩
  intro U u
  apply card_pos.mpr
  rcases u g with k|k
  · exact ⟨x,mem_inter.mpr ⟨k,by simp⟩⟩
  exact ⟨y,mem_inter.mpr ⟨k,by simp⟩⟩

def strip (n : ℕ) : Form := ⟨n,fun a i j =>
  a ≤ i ∧ i < a+n ∧ a ≤ j ∧ j < a+n ∧ (i+1=j ∨ j+1=i)⟩

theorem strip_two : strip 2 = Form.unit.join Form.unit := by
  unfold strip Form.join Form.unit
  congr 1
  funext a i j
  exact propext (by simp only [Edge,false_or,or_false,Nat.add_sub_cancel]; omega)

theorem strip_add (p : 0 < n) (q : 0 < k) :
    strip (n+k) = (strip n).join (strip k) := by
  unfold strip Form.join
  congr 1
  funext a i j
  exact propext (by simp only [Edge]; omega)

theorem drive_pair (p : a+2 ≤ N) :
    ∃ P : Tile (Fin N), (strip 2).Fits a P ∧ Drivable P 1 := by
  let x : Fin N := ⟨a,by omega⟩
  let y : Fin N := ⟨a+1,by omega⟩
  have hx : x.val=a := rfl
  have hy : y.val=a+1 := rfl
  obtain ⟨d,c⟩ := couple (show x≠y by omega)
  have h : Form.unit.Fits (a+Form.unit.size) (Tile.unit y) := Form.unit_ok y
  rw [strip_two]
  exact ⟨_,(Form.unit_ok x).join h,c⟩

theorem drive (p : 0 < k) (h : a+2*k ≤ N) :
    ∃ P : Tile (Fin N), (strip (2*k)).Fits a P ∧ Drivable P k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : k=0
    · subst k; exact drive_pair h
    obtain ⟨P,l,y⟩ := ih (by omega) (by omega)
    obtain ⟨Q,r,z⟩ := drive_pair (N:=N) (a:=a+(strip (2*k)).size) (by unfold strip; omega)
    rw [Nat.mul_succ,strip_add (by omega) (by decide)]
    exact ⟨_,l.join r,y.join z _⟩

theorem strip_track {P : Tile (Fin N)} {G : SimpleGraph (Fin N)} {x y : Fin N}
    (p : 0 < n) (f : (strip n).Fits a P) (l : P.Inside G)
    (b : P.Border G x y) (e : G.Adj x P.l) :
    ∃ v D, Track G n v D ∧ v 0=x ∧ v 1=P.l ∧ D n=P.D := by
  have lo := f.fst
  have hi : P.r.val+1=a+n := f.lst
  have m (i : Fin N) : i∈P.D ↔ a ≤ i.val ∧ i.val < a+n := f.region _
  have path (i j : Fin N) (s : i∈P.D) (t : j∈P.D) :
      G.Adj i j ↔ i.val+1=j.val ∨ j.val+1=i.val := by
    rw [l s t,f.eq]; have := (m _).mp s; have := (m _).mp t
    simp only [strip]; tauto
  let v (i : ℕ) := if h : 0 < i ∧ i ≤ n then (⟨a+i-1,by omega⟩ : Fin N) else x
  let D (i : ℕ) := P.D.filter (fun j => j.val < a+i)
  have mv (i) (h : 0 < i) (s : i ≤ n) : (v i).val=a+i-1 := by simp [v,h,s]
  have md (j : Fin N) (i) (s : i ≤ n) : j ∈ D i ↔ a ≤ j.val ∧ j.val < a+i := by
    simp only [D,mem_filter,m]; omega
  have vi (i) (h : 0 < i) (s : i ≤ n) : v i ∈ P.D := (m _).mpr (by rw [mv _ h s]; omega)
  have v0 : v 0=x := by simp [v]
  have v1 : v 1=P.l := Fin.ext (by rw [mv 1 (by decide) p]; omega)
  have en : D n=P.D := by ext j; rw [md _ _ le_rfl,m]
  refine ⟨v,D,⟨?_,?_,?_,?_,?_⟩,v0,v1,en⟩
  · ext j; rw [md _ _ (by omega)]; simp
  · intro i h
    ext j; rw [md _ _ h,mem_insert,md _ _ h.le]
    have := mv (i+1) (by omega) h; omega
  · intro i h
    rw [md _ _ h.le,mv _ (by omega) h]; omega
  · intro i h
    by_cases g : i=0
    · subst i; rw [v0,v1]; exact e
    rw [path _ _ (vi _ (by omega) h.le) (vi _ (by omega) h),
      mv _ (by omega) h.le,mv _ (by omega) h]; omega
  intro i h s
  obtain ⟨u,_,_,_,_,z⟩ := b
  have ax := (m x).not.mp u
  have q := mv i s h.le; have r := mv (i+1) (by omega) h
  rw [v0,v1]
  refine ⟨by rw [md _ _ h.le]; omega,by rw [md _ _ h.le]; omega,
    by rw [md _ _ h.le]; omega,by rw [md _ _ h.le]; omega,by omega,?_⟩
  intro j j1 k k1 g
  rw [md _ _ h.le] at j1 k1
  have u1 := (m j).mpr (by omega)
  by_cases t : k∈P.D
  · have := (path _ _ u1 t).mp g
    have := (m k).mp t
    omega
  have := z _ u1 _ t g
  omega
end EVC.Site

namespace EVC.Site
open Finset EVC.Current EVC.Transport EVC.Delay EVC.Charge OMA.S_arxiv_2504_04897
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {P Q : Tile V} {T k m : ℕ}

omit [Fintype V] in
theorem ring_tied (d : Disjoint P.D Q.D) (l : P.l ≠ P.r) (r : Q.l ≠ Q.r) :
    Tied (ringGraph P Q) Q P.r P.l ∧ Tied (ringGraph P Q) P Q.r Q.l := by
  have x := disjoint_left.mp d P.right
  have y := disjoint_left.mp d P.left
  have a := disjoint_right.mp d Q.right
  have b := disjoint_right.mp d Q.left
  have q : Tied (ringGraph P Q) Q P.r P.l := by
    refine tied x y l.symm (fun _ _ e => .inr e) ?_
    intro i j u e
    rcases e with t|t
    · exact (disjoint_right.mp d u (P.inner t)).elim
    exact t
  refine ⟨q,?_,⟨a,P.left,P.right,b,r.symm,?_⟩,q.far,q.near⟩
  · intro i j u v
    refine ⟨?_,fun h => .inl h⟩
    rintro (e|e)
    · exact e
    have := Q.out x y e (disjoint_left.mp d u)
    grind only
  intro i u j v e
  rcases e with e|e
  · exact (v (P.inner e.symm)).elim
  have := Q.out x y e (disjoint_left.mp d u)
  tauto

theorem ring_yes (p : Channel G P.D P.l P.r (fun _ => m) (sig (beacon 2 0)) (sig (beacon 2 0)))
    (q : Channel G Q.D Q.l Q.r (fun _ => k) (sig (beacon 2 0)) (sig (beacon 2 0)))
    (d : Disjoint P.D Q.D) (all : P.D ∪ Q.D=univ) (t : Tied G P Q.r Q.l) :
    canGuard G (m+k) := by
  obtain ⟨p⟩ := p
  obtain ⟨q⟩ := q
  refine Panel.loop p q d all (fun _ => rfl) ?_ ?_
  · intro i j u v e
    have z := t.border.2.2.2.2.2 _ u _ (disjoint_right.mp d v) e
    simp only [mem_insert,mem_singleton]; tauto
  intro i
  exact ((Transport.wire t.far _).add (Transport.wire t.near _)).cast rfl (add_comm _ _)

theorem alt : Dock.alternating (sig (beacon 2 0)) := by
  intro t
  apply Bool.eq_iff_iff.mpr
  simp [sig,beacon]
  split_ifs <;> omega

end EVC.Site

namespace EVC.Site
open Finset EVC.Current EVC.Transport EVC.Delay EVC.Charge OMA.S_arxiv_2504_04897
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {P Q X Y : Tile V} {x y : V} {k n a N : ℕ}

omit [Fintype V] in
theorem reverse_pocket {S : Finset V} (p : Pocket G S x y) : Pocket G S y x :=
  ⟨p.dist.symm,by rw [pair_comm]; exact p.apart,p.big,fun _ w => (p.near _ w).symm,p.indep⟩

structure InCab (G : SimpleGraph V) (X P Y : Tile V) : Prop where
  first : Serial G X P
  last : Serial G P Y
  apart : Disjoint X.D Y.D
  sep : ∀ ⦃i j⦄, i∈X.D → j∈Y.D → ¬ G.Adj i j

omit [Fintype V] in
theorem split_cab {d : Disjoint P.D Y.D} {z : Disjoint X.D (P.D∪Y.D)}
    (h : (X.join (P.join Y d) z).Inside G) : InCab G X P Y := by
  have a := Tile.join_serial z h
  have b := Tile.join_serial d a.last
  obtain ⟨u,v⟩ := disjoint_union_right.mp z
  refine ⟨⟨u,a.first,b.first,a.edge.1,?_⟩,b,v,?_⟩
  · intro i j p q e
    exact a.edge.2 p (mem_union_left _ q) e
  intro i j p q e
  have r : j=P.l := (a.edge.2 p (mem_union_right _ q) e).2
  exact disjoint_left.mp d P.left (r ▸ q)

theorem InCab.upper (c : InCab G X P Y) (l : Store X) (r : Store Y) (p : Drivable P k) :
    Channel G (X.D ∪ (P.D ∪ Y.D)) X.l Y.r (fun _ => k+8) (sig (beacon 2 0)) (sig (beacon 2 0)) := by
  let i := two X.r Y.l
  let o := two X.l Y.r
  obtain ⟨A,x,w⟩ := (l c.first.first).1
  obtain ⟨B,y,v⟩ := (r c.last.last).1
  have x0 : House o i false A = X.D := by
    change {X.r,X.l}∪A=X.D; rw [pair_comm,x]
  have y0 : House o i true B = Y.D := y.symm
  have b : Nonempty (Bank G (X.D∪Y.D) i o) := by
    rw [← x0,← y0]
    refine ⟨Bank.pair (reverse_pocket w) v ?_ ?_⟩
    · rw [x0,y0]; exact c.apart
    rw [x0,y0]; exact fun _ _ f g => c.sep f g
  obtain ⟨b⟩ := b
  obtain ⟨z⟩ := (p c.first.last).1
  have e : Dock G P.D (X.D∪Y.D) P.l P.r i := by
    refine ⟨disjoint_union_right.mpr ⟨c.first.dis.symm,c.last.dis⟩,?_,?_⟩
    · rintro (_|_)
      · exact c.first.edge.1.symm
      exact c.last.edge.1
    intro s t u v g
    rcases mem_union.mp v with h|h
    · exact ⟨false,(c.first.edge.2 h u g.symm).symm⟩
    exact ⟨true,c.last.edge.2 u h g⟩
  rw [union_left_comm]
  exact ⟨Dock.controller e z b alt⟩

def Cab (Q : Tile V) (k : ℕ) := ∀ ⦃G x y⦄, Q.Inside G → Q.Border G x y →
  Channel G Q.D Q.l Q.r (fun _ => k+8) (sig (beacon 2 0)) (sig (beacon 2 0)) ∧
  ∃ v D L, Track G (2*k) v D ∧ Boundary G L x Q.l (v 0) (v 1) ∧
    ∀ (U : Finset V), G.IsVertexCover (U : Set V) →
      k ≤ mass (D (2*k)) U ∧ mass (D (2*k)) U+4 ≤ mass Q.D U

theorem cab {P X Y : Tile (Fin N)} (p : 0 < k) (l : Store X) (r : Store Y) (t : Drivable P k)
    (f : (strip (2*k)).Fits a P) (d : Disjoint P.D Y.D) (z : Disjoint X.D (P.D∪Y.D)) :
    Cab (X.join (P.join Y d) z) k := by
  intro G x y h b
  have c := split_cab h
  have s := Tile.join_serial z h
  obtain ⟨e,j⟩ := s.cuts b
  obtain ⟨u,_⟩ := c.last.cuts (d:=d) j
  obtain ⟨v,D,w,v0,v1,en⟩ := strip_track (by omega) f c.last.first u c.first.edge.1
  refine ⟨c.upper l r t,v,D,X.D,w,by rw [v0,v1]; exact e,?_⟩
  intro U cov
  rw [en]
  refine ⟨(t c.last.first).2 U cov,?_⟩
  change mass P.D U+4 ≤ mass (X.D ∪ (P.D ∪ Y.D)) U
  rw [union_mass z,union_mass d]
  have := (l c.first.first).2 U cov
  have := (r c.last.last).2 U cov
  omega

def cabForm (k : ℕ) := storeForm.join ((strip (2*k)).join storeForm)

theorem make_cab (p : 0 < k) (q : a+(cabForm k).size ≤ N) :
    ∃ P : Tile (Fin N), (cabForm k).Fits a P ∧ Cab P k := by
  have u : storeForm.size = 5 := rfl
  have v : (strip (2*k)).size = 2*k := rfl
  simp only [cabForm,Form.join] at q
  obtain ⟨X,x,l⟩ := store_fit (l:=a) (N:=N) (by omega)
  obtain ⟨P,f,t⟩ := drive (a:=a+storeForm.size) (N:=N) p (by omega)
  obtain ⟨Y,y,r⟩ := store_fit (l:=a+storeForm.size+(strip (2*k)).size) (N:=N) (by omega)
  exact ⟨_,x.join (f.join y),cab p l r t f _ _⟩

end EVC.Site

namespace EVC.Site
open Finset EVC.Current EVC.Transport EVC.Delay EVC.Charge OMA.S_arxiv_2504_04897
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {P Q : Tile V}
  {k t T M D H C h : ℕ} {A : Plant} {S W : Prop}

def budget (h : ℕ) (A : Plant) (D H C M : ℕ) :=
  half D H C M + 8 + (cost h (copies A (times D M)) + ideal H C M)

theorem high (a : Demand A (cap h) h D H C M S W)
    (p : Cab P (half D H C M)) (q : Physical Q h (copies A (times D M)))
    (dis : Disjoint P.D Q.D) (all : P.D∪Q.D=univ)
    (l : Tied G P Q.r Q.l) (r : Tied G Q P.r P.l) (w : W) :
    canGuard G (budget h A D H C M) := by
  obtain ⟨T,t,b⟩ := a.upper w
  exact ring_yes (p l.inside l.border).1 ((q.feed r.inside r.border b).constant t) dis all l

theorem mass_all (dis : Disjoint P.D Q.D) (all : P.D∪Q.D=univ) (U : Finset V) :
    mass P.D U + mass Q.D U=U.card := by
  rw [← union_mass dis,all]; simp [mass]

theorem low (a : Demand A (cap h) h D H C M S W)
    (p : Cab P (half D H C M)) (q : Physical Q h (copies A (times D M)))
    (dis : Disjoint P.D Q.D) (all : P.D∪Q.D=univ)
    (l : Tied G P Q.r Q.l) (r : Tied G Q P.r P.l)
    (w : canGuard G (budget h A D H C M)) : S := by
  obtain ⟨m,le,F,⟨U,u⟩,good⟩ := w
  have cl : Closed G F := fun _ t => (good _ t).2.2
  have cov : Covered G F := fun _ t => (good _ t).2.1
  have low := q.report r.inside r.border cl cov
  obtain ⟨v,L,X,track,cut,b⟩ := (p l.inside l.border).2
  let j := half D H C M
  let E := ideal H C M
  let n := cost h (copies A (times D M))
  change m ≤ j+8+(n+E) at le
  have z : E+4 < j := enough _ _ _ _
  have holes (V) (v : V ∈ F) : (j:ℤ)-(E+4:ℤ) ≤ (↑(2*j:ℕ):ℤ)-mass (L (2*j)) V := by
    have c := (good _ v).1
    have e := mass_all dis all V
    have y : n ≤ mass Q.D V := low.min V v
    have g : mass (L (2*j)) V + 4 ≤ mass P.D V := (b V (cov V v)).2
    omega
  obtain ⟨T,f,o,hp⟩ := track.periodic cl u (by omega) holes
  have step := (in_balance o cut 0).same (spare_rep o X 0)
  change ((j:ℤ)-(E+4:ℤ))*T ≤ (↑(2*j:ℕ):ℤ) * total T (wire f (v 0) (v 1)) at hp
  rw [← step,Nat.cast_mul,Nat.cast_ofNat] at hp
  apply a.lower (low.flow o) _ hp
  rw [mul_comm,← total_const]
  apply total_le
  intro t
  have w := (f t).valid
  have e := mass_all dis all (f t).src
  have k := (good _ w).1
  have f1 : j ≤ mass (L (2*j)) (f t).src := (b _ (cov _ w)).1
  have f2 : mass (L (2*j)) (f t).src + 4 ≤ mass P.D (f t).src := (b _ (cov _ w)).2
  change (mass Q.D (f t).src:ℤ)-n ≤ (E:ℤ)+4
  omega

omit [DecidableEq V] [Fintype V] in
theorem Tile.built (p : P.l≠P.r) : Builds (P.D:Set V) P.g P.l P.r := by
  rcases P.path with r|r
  · exact r
  exact (p r.2.1).elim

theorem plot_big (a : Sized h A) : 2 ≤ (plot h A).size := by
  induction A with
  | pulse => simp only [plot,height,tower,Form.crown]; omega
  | spot d =>
    have t := a.1
    cases d with
    | zero => omega
    | succ d => simp only [plot,roundForm,Form.join,height,tower,Form.crown]; omega
  | join W R l r =>
    have := l a.1
    simp only [plot,Form.join]; omega
  | both W R l r =>
    have := l a.1
    simp only [plot,Form.split]; omega

def size (h : ℕ) (A : Plant) (D H C M : ℕ) :=
  (cabForm (half D H C M)).size+(plot h (copies A (times D M))).size

def matrix (h : ℕ) (A : Plant) (D H C M : ℕ) (i j : ℕ) :=
  let a := cabForm (half D H C M)
  let b := plot h (copies A (times D M))
  a.adj 0 i j ∨ b.thru a.size (a.size-1) 0 i j

theorem construct (a : Demand A (cap h) h D H C M S W) :
    ∃ G : SimpleGraph (Fin (size h A D H C M)),
      (∀ i j, G.Adj i j ↔ matrix h A D H C M i.val j.val) ∧ IsTTSP G ∧
      (W → canGuard G (budget h A D H C M)) ∧ (canGuard G (budget h A D H C M) → S) := by
  let k := half D H C M
  let N := size h A D H C M
  have p : 0 < k := lt_of_le_of_lt (Nat.zero_le _) (enough _ _ _ _)
  have s := copies_sz a.sz (times_pos a.pos M)
  obtain ⟨P,f,l⟩ := make_cab (N:=N) (a:=0) p (by unfold N size k; omega)
  obtain ⟨Q,g,r⟩ := manufacture (a:=(cabForm k).size) (N:=N) s le_rfl
  have d := f.dis g (by omega)
  have all : P.D∪Q.D = univ := by
    ext i
    rw [mem_union,f.region,g.region]
    have b : i.val < (cabForm k).size+(plot h (copies A (times D M))).size := i.isLt
    refine ⟨fun _ => mem_univ _,fun _ => ?_⟩
    rcases lt_or_ge i.val (cabForm k).size with u|u
    · exact .inl ⟨Nat.zero_le _,by rw [zero_add]; exact u⟩
    exact .inr ⟨u,b⟩
  have v : 2 ≤ (cabForm k).size := by simp only [cabForm,Form.join,storeForm]; omega
  have z : P.l≠P.r := by have := f.fst; have := f.lst; omega
  have j : Q.l≠Q.r := by have := g.fst; have := g.lst; have := plot_big s; omega
  obtain ⟨u,t⟩ := ring_tied d z j
  refine ⟨ringGraph P Q,?_,ring_built (Tile.built z) d all z,high a l r d all t u,low a l r d all t u⟩
  intro i j
  change (P.g.Adj i j ∨ (Q.thread P.r P.l).Adj i j) ↔ _
  rw [f.eq,g.thru (disjoint_left.mp d P.right) (disjoint_left.mp d P.left),f.right,f.fst,zero_add]
  rfl

end EVC.Site

/-
10. Polynomial time output

Evaluate the size, cost and edge predicate of a variable layout. Locate each
serial joint by summing the preceding sizes. Only fixed templates, bounded loops,
polynomial arithmetic and the pair test of the original verifier are required.
-/

namespace EVC.Stack
variable {S : Type} {E : Env S}

theorem Pred.select {p} [DecidablePred p] {a b : S → ℕ} (v : Pred E p)
    (x : Num E a) (y : Num E b) : Num E (fun t => if p t then a t else b t) := by
  refine (v.cond (x.replicate true) (y.replicate true)).len.congr ?_
  intro t; split <;> simp

def prefixSum (f : ℕ → ℕ) (n : ℕ) := ∑ i ∈ Finset.range n, f i

theorem Num.sumTo {n : S → ℕ} {f : S → ℕ → ℕ} (d : Num E n)
    (q : Num E.more (fun t => f t.1 t.2.length)) :
    Num E (fun t => prefixSum (f t) (n t)) := by
  refine (d.range (g:=fun t i => List.replicate (f t i) true) (q.replicate true)).len.congr ?_
  intro t
  unfold prefixSum
  induction n t with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append,ih,List.flatMap_singleton,
      List.length_replicate,Finset.sum_range_succ]

end EVC.Stack

namespace EVC.Site
open EVC.Stack EVC.Charge EVC.Duo
variable {S : Type} {E : Env S} {a b c i j n : S → ℕ} {A B U W : S → Form}

structure Easy (E : Env S) (A : S → Form) : Prop where
  sz : Num E (fun t => (A t).size)
  query : ∀ ⦃a i j⦄, Num E a → Num E i → Num E j →
    Pred E (fun t => (A t).adj (a t) (i t) (j t))

theorem edge_fast (x : Num E a) (y : Num E b) (p : Num E i) (q : Num E j) :
    Pred E (fun t => Edge (a t) (b t) (i t) (j t)) :=
  ((p.eq x).and (q.eq y)).or ((p.eq y).and (q.eq x))

theorem Easy.thru (f : Easy E A) (d : Num E a) (x : Num E b) (y : Num E c)
    (p : Num E i) (q : Num E j) :
    Pred E (fun t => (A t).thru (a t) (b t) (c t) (i t) (j t)) :=
  ((edge_fast x d p q).or (f.query d p q)).or
    (edge_fast ((d.add f.sz).sub (Num.const E 1)) y p q)

theorem Easy.join (f : Easy E A) (g : Easy E B) :
    Easy E (fun t => (A t).join (B t)) := by
  refine ⟨f.sz.add g.sz,?_⟩
  intro a i j d p q
  have z := d.add f.sz
  exact ((f.query d p q).or (edge_fast (z.sub (Num.const E 1)) z p q)).or (g.query z p q)

theorem Easy.split (u : Easy E U) (f : Easy E A) (g : Easy E B) (v : Easy E W) :
    Easy E (fun t => (U t).split (A t) (B t) (W t)) := by
  have m := u.sz.add f.sz
  have n := m.add g.sz
  refine ⟨n.add v.sz,?_⟩
  intro a i j d p q
  have z := d.add u.sz
  have x := z.sub (Num.const E 1)
  have y := d.add n
  exact ((u.query d p q).or ((f.thru z x y p q).or
    (g.thru (d.add m) x y p q))).or (v.query y p q)

theorem Easy.crown (f : Easy E A) (g : Easy E B) (b : Bool) :
    Easy E (fun t => (A t).crown (B t) b) := by
  have one := Num.const E 1
  have k := (f.sz.add g.sz).add one
  refine ⟨k.add one,?_⟩
  intro a i j d p q
  have z := d.add one
  have y := d.add k
  exact ((f.thru z d y p q).or (g.thru (z.add f.sz) d y p q)).or
    ((Pred.const E (b=true)).and (edge_fast d y p q))

theorem easy_ear (d : Num E a) (v : Num E b) (w : Num E c) (z : Num E n)
    (p : Num E i) (q : Num E j) :
    Pred E (fun t => earPair (a t) (b t) (c t) (n t) (i t) (j t)) :=
  (((edge_fast d v p q).or (edge_fast v w p q)).or (edge_fast d w p q)).or (edge_fast w z p q)

theorem easy_pin (E : Env S) : Easy E (fun _ => pinForm) := by
  refine ⟨Num.const E 6,?_⟩
  intro a i j d p q
  have y (n) := d.add (Num.const E n)
  exact ((easy_ear d (y 1) (y 2) (y 5) p q).or
    (easy_ear (y 5) (y 3) (y 4) d p q)).or (edge_fast d (y 5) p q)

theorem easy_store (E : Env S) : Easy E (fun _ => storeForm) := by
  refine ⟨Num.const E 5,?_⟩
  intro a i j d p q
  have y (n) := d.add (Num.const E n)
  have r (n) := (edge_fast d (y n) p q).or (edge_fast (y n) (y 4) p q)
  exact ((r 1).or (r 2)).or (r 3)

theorem easy_cab (v : Num E n) : Easy E (fun t => cabForm (n t)) := by
  apply (easy_store E).join
  refine Easy.join ?_ (easy_store E)
  have k := (Num.const E 2).mul v
  refine ⟨k,?_⟩
  intro a i j d p q
  have one := Num.const E 1
  have x := d.add k
  exact (d.le p).and ((p.lt x).and ((d.le q).and ((q.lt x).and
    (((p.add one).eq q).or ((q.add one).eq p)))))

theorem easy_tower (E : Env S) (d : ℕ) : Easy E (fun _ => tower d) := by
  induction d with
  | zero => exact ⟨Num.const E 1,fun _ _ _ _ _ _ => Pred.const E False⟩
  | succ d ih => exact ih.crown ih false

theorem easy_round (E : Env S) (h d n : ℕ) : Easy E (fun _ => roundForm h d n) := by
  induction n with
  | zero => exact (easy_tower E d).crown (easy_tower E d) true
  | succ n ih =>
    have u := easy_tower E (height h)
    exact u.join (ih.join u)

theorem easy_plot (E : Env S) (h : ℕ) (P : Plant) : Easy E (fun _ => plot h P) := by
  induction P with
  | pulse => exact easy_tower E _
  | spot d => exact easy_round E _ _ _
  | join P Q f g => exact f.join g
  | both P Q f g => exact (easy_pin E).split f g (easy_pin E)

end EVC.Site

namespace EVC.Site
open EVC.Stack EVC.Charge EVC.Duo
variable {S : Type} {E : Env S} {h : ℕ} {n : S → ℕ} {P Q : S → Plant} {b c : S → Bundle}

structure Mapped (E : Env S) (h : ℕ) (P : S → Plant) : Prop where
  form : Easy E (fun t => plot h (P t))
  seats : Num E (fun t => cost h (P t))

theorem mapped_const (E : Env S) (h : ℕ) (P : Plant) : Mapped E h (fun _ => P) :=
  ⟨easy_plot E _ _,Num.const E _⟩

theorem Mapped.join (p : Mapped E h P) (q : Mapped E h Q) :
    Mapped E h (fun t => .join (P t) (Q t)) :=
  ⟨p.form.join q.form,p.seats.add q.seats⟩

theorem Mapped.both (p : Mapped E h P) (q : Mapped E h Q) :
    Mapped E h (fun t => .both (P t) (Q t)) :=
  ⟨(easy_pin E).split p.form q.form (easy_pin E),
    ((Num.const E 4).add (p.seats.add q.seats)).add (Num.const E 4)⟩

structure Listed (E : Env S) (h : ℕ) (b : S → Bundle) : Prop where
  net : Mapped E h (fun t => (b t).net)
  bare : Num E (fun t => (b t).bare)
  time : Num E (fun t => (b t).time)
  fee : Num E (fun t => (b t).fee)

theorem Listed.join (p : Listed E h b) (q : Listed E h c) :
    Listed E h (fun t => (b t).join (c t)) :=
  ⟨p.net.join q.net,p.bare.add q.bare,p.time.add q.time,p.fee.add q.fee⟩

theorem Listed.fixed {X : Type} (l : List X) {f : S → X → Bundle} (p : Listed E h b)
    (q : ∀ i, Listed E h (fun t => f t i)) :
    Listed E h (fun t => combine (b t) (f t) l) := by
  induction l generalizing b with
  | nil => exact p
  | cons i l ih => exact ih (p.join (q i))

theorem Listed.select {F : S → Prop} [DecidablePred F] (x : Pred E F)
    (p : Listed E h b) (q : Listed E h c) :
    Listed E h (fun t => if F t then b t else c t) := by
  refine ⟨⟨⟨(x.select p.net.form.sz q.net.form.sz).congr ?_,?_⟩,
    (x.select p.net.seats q.net.seats).congr ?_⟩,(x.select p.bare q.bare).congr ?_,
    (x.select p.time q.time).congr ?_,(x.select p.fee q.fee).congr ?_⟩
  · intro t; split <;> rfl
  · intro a i j d u v
    refine ((x.and (p.net.form.query d u v)).or (x.neg.and (q.net.form.query d u v))).congr ?_
    intro t; by_cases r : F t <;> simp only [r,if_pos,if_neg,true_and,false_and,not_true,
      not_false_eq_true,false_or,or_false]
  all_goals intro t; split <;> rfl

def chainB (b : Bundle) (f : ℕ → Bundle) (n : ℕ) := combine b f (List.range n)

theorem chain_next (b : Bundle) (f : ℕ → Bundle) (n : ℕ) :
    chainB b f (n+1) = (chainB b f n).join (f n) := by
  simp [chainB,combine,List.range_succ,List.foldl_append]

theorem chain_val (b : Bundle) (f : ℕ → Bundle) (n : ℕ) (v : Bundle → ℕ)
    (e : ∀ a b, v (a.join b) = v a + v b) :
    v (chainB b f n) = v b + prefixSum (fun k => v (f k)) n := by
  induction n with
  | zero => simp [chainB,combine,prefixSum]
  | succ n ih =>
    rw [chain_next,e,ih]
    simp only [prefixSum,Finset.sum_range_succ,add_assoc]

def drawn (h : ℕ) (b : Bundle) := plot h b.net

theorem chain_query (b : Bundle) (f : ℕ → Bundle) (n h a i j : ℕ) :
    (drawn h (chainB b f n)).adj a i j ↔ (drawn h b).adj a i j ∨
      ∃ k < n, let z := a+(drawn h (chainB b f k)).size
               Edge (z-1) z i j ∨ (drawn h (f k)).adj z i j := by
  induction n with
  | zero => simp [chainB,combine]
  | succ n ih =>
    rw [chain_next]
    change (((drawn h (chainB b f n)).adj a i j ∨ _) ∨ _) ↔ _
    rw [ih]
    simp only [Nat.lt_succ_iff_lt_or_eq,or_and_right,exists_or,exists_eq_left,or_assoc,drawn]

theorem num_chain {f : S → ℕ → Bundle} (v : Bundle → ℕ)
    (e : ∀ a b, v (a.join b) = v a + v b) (d : Num E n)
    (p : Num E (fun t => v (b t))) (q : Num E.more (fun t => v (f t.1 t.2.length))) :
    Num E (fun t => v (chainB (b t) (f t) (n t))) :=
  (p.add (d.sumTo (f:=fun t k => v (f t k)) q)).congr
    (fun _ => (chain_val _ _ _ v e).symm)

theorem Listed.series {f : S → ℕ → Bundle} (d : Num E n) (p : Listed E h b)
    (q : Listed E.more h (fun t => f t.1 t.2.length))
    (r : Listed E.more.more h (fun t => f t.1.1 t.2.length)) :
    Listed E h (fun t => chainB (b t) (f t) (n t)) := by
  let v := fun x => (drawn h x).size
  have u (a b : Bundle) : v (a.join b) = v a + v b := rfl
  refine ⟨⟨⟨num_chain (b:=b) (f:=f) v u d p.net.form.sz q.net.form.sz,?_⟩,
    num_chain (b:=b) (f:=f) (fun x => cost h x.net) (fun _ _ => rfl) d p.net.seats q.net.seats⟩,
    num_chain (b:=b) (f:=f) Bundle.bare (fun _ _ => rfl) d p.bare q.bare,
    num_chain (b:=b) (f:=f) Bundle.time (fun _ _ => rfl) d p.time q.time,
    num_chain (b:=b) (f:=f) Bundle.fee (fun _ _ => rfl) d p.fee q.fee⟩
  intro a i j x y z
  let atK := fun t k => a t+v (chainB (b t) (f t) k)
  have k : Num E.more (fun t => atK t.1 t.2.length) :=
    x.lift.add (num_chain (E:=E.more) (b:=fun t : S × Word => b t.1) (f:=fun t : S × Word => f t.1) v u
      (arg E).len p.net.form.sz.lift r.net.form.sz)
  have w := (edge_fast (k.sub (Num.const _ 1)) k y.lift z.lift).or
    (q.net.form.query k y.lift z.lift)
  refine ((p.net.form.query x y z).or (d.some_lt (p:=fun t m =>
    Edge (atK t m-1) (atK t m) (i t) (j t) ∨ (drawn h (f t m)).adj (atK t m) (i t) (j t)) w)).congr ?_
  exact fun t => (chain_query (b t) (f t) (n t) h (a t) (i t) (j t)).symm

end EVC.Site

namespace EVC.Site
open EVC.Stack EVC.Charge EVC.Duo
variable {S : Type} {E : Env S} {h : ℕ} {n : S → ℕ} {P Q : S → Plant}

def plainB : Bundle := ⟨.pulse,0,0,0⟩

theorem line_chain (n : ℕ) : line n = (chainB plainB (fun _ => plainB) (n-1)).net := by
  unfold line
  induction n-1 with
  | zero => rfl
  | succ k ih =>
    rw [chain_next]
    exact congrArg (fun t => Plant.join t .pulse) ih

theorem mapped_line (h : ℕ) (p : Num E n) : Mapped E h (fun t => line (n t)) := by
  have a {Y : Type} (D : Env Y) : Listed D h (fun _ => plainB) :=
    ⟨mapped_const D _ _,Num.const D _,Num.const D _,Num.const D _⟩
  simp only [line_chain]
  exact (Listed.series (f:=fun _ _ => plainB) (p.sub (Num.const E 1)) (a E) (a _) (a _)).net

theorem front_next (P Q : Plant) (n : ℕ) : front P Q (n+1) = .join P (front P Q n) := rfl

theorem front_val (P Q : Plant) (n : ℕ) (v : Plant → ℕ)
    (e : ∀ a b, v (.join a b) = v a + v b) :
    v (front P Q n) = n*v P + v Q := by
  induction n with
  | zero => simp [front]
  | succ n ih =>
    rw [front_next,e,ih,Nat.succ_mul]
    omega

def slotAt (a s k : ℕ) := a+k*s

theorem slot_next (a s k : ℕ) : slotAt a s (k+1) = slotAt (a+s) s k := by
  unfold slotAt; rw [Nat.succ_mul]; omega

theorem slot_zero (a s : ℕ) : slotAt a s 0 = a := by simp [slotAt]

theorem ex_head (p : ℕ → Prop) (n : ℕ) : (∃ i < n+1, p i) ↔ p 0 ∨ ∃ i < n, p (i+1) := by
  constructor
  · rintro ⟨_|i,h,z⟩
    · exact .inl z
    exact .inr ⟨i,by omega,z⟩
  rintro (a|⟨i,h,z⟩)
  · exact ⟨0,by omega,a⟩
  exact ⟨i+1,by omega,z⟩

def unitAt (A : Form) (a i j : ℕ) := A.adj a i j ∨ Edge (a+A.size-1) (a+A.size) i j

theorem front_query (h : ℕ) (P Q : Plant) (n a i j : ℕ) :
    (plot h (front P Q n)).adj a i j ↔
      (∃ k < n, unitAt (plot h P) (slotAt a (plot h P).size k) i j) ∨
      (plot h Q).adj (slotAt a (plot h P).size n) i j := by
  induction n generalizing a with
  | zero => simp [front,slot_zero]
  | succ n ih =>
    rw [front_next]
    change (unitAt (plot h P) a i j ∨ (plot h (front P Q n)).adj (a+(plot h P).size) i j) ↔ _
    rw [ih,ex_head]
    simp only [slot_next,slot_zero,or_assoc]

theorem Mapped.front (p : Mapped E h P) (q : Mapped E h Q)
    (r : Mapped E.more h (fun t => P t.1)) (d : Num E n) :
    Mapped E h (fun t => Charge.front (P t) (Q t) (n t)) := by
  refine ⟨⟨((d.mul p.form.sz).add q.form.sz).congr ?_,?_⟩,
    ((d.mul p.seats).add q.seats).congr ?_⟩
  · exact fun _ => (front_val _ _ _ (fun x => (plot h x).size) (fun _ _ => rfl)).symm
  · intro a i j x y z
    have k := x.lift.add ((arg E).len.mul p.form.sz.lift)
    have v := k.add r.form.sz
    have w := (r.form.query k y.lift z.lift).or
      (edge_fast (v.sub (Num.const _ 1)) v y.lift z.lift)
    have e := d.some_lt (p:=fun t m =>
      unitAt (plot h (P t)) (slotAt (a t) (plot h (P t)).size m) (i t) (j t)) w
    refine (e.or (q.form.query (x.add (d.mul p.form.sz)) y z)).congr ?_
    exact fun t => (front_query h (P t) (Q t) (n t) (a t) (i t) (j t)).symm
  exact fun _ => (front_val _ _ _ (cost h) (fun _ _ => rfl)).symm

theorem Listed.complete {b : S → Bundle} (p : Listed E h b) :
    Mapped E h (fun t => (b t).complete) := p.net.both (mapped_line _ p.bare)

end EVC.Site

namespace EVC.Site
open EVC.Stack EVC.Charge EVC.Duo
variable {S X : Type} {E : Env S} {K h g Q w m : ℕ} {p q : ℤ} {α : X → ℤ}
  {n k T : S → ℕ} {B : Book X w}

theorem mapped_kit (s : Kit K h g Q w m p q α) (d : Num E n) (r : Num E k) :
    Mapped E h (fun t => s.build (n t) (k t)) := by
  have u := (r.mul (Num.const E s.stay.span)).add (Num.const E s.last.span)
  exact (mapped_line h (d.sub u)).join ((mapped_const E h s.stay.net).front
    (mapped_const E h s.last.net) (mapped_const E.more h s.stay.net) r)

theorem kit_cost (s : Kit K h g Q w m p q α) (i j : ℕ) (r : Num E k) :
    Num E (fun t => s.cost i j (k t)) :=
  (r.mul (Num.const E (money s.stay.bill m i j))).add (Num.const E _)

theorem num_act (B : Book X w) (d : Num E k) (c : Code X w) :
    Num E (fun t => (act B (k t) c).d.toNat) := by
  rcases c with r|i|_|⟨x,y⟩
  · exact Num.const E (rotate w r).d.toNat
  · exact Num.const E (tune B i).d.toNat
  · exact Num.const E 0
  refine ((d.mul (Num.const E (F w))).add
    (Num.const E (baseB w-baseA w+B.b y-B.a x).toNat)).congr ?_
  intro t
  have := B.left x
  have := B.right y
  simp only [act,EVC.Duo.cmp,baseA,baseB,← Nat.cast_mul]
  omega

theorem num_extra (B : Book X w) (u : Num E T) (d : Num E k) (c e : Code X w) :
    Num E (fun t => extraA B (T t) (k t) c e) :=
  (((Num.const E 2).mul u).add (num_act B d e)).sub (num_act B d c)

theorem num_base (s : Tool K B) (u : Num E T) : Num E (fun t => s.base (T t)) :=
  ((Num.const E s.k).mul ((Num.const E 4).mul u)).mul (Num.const E s.a)

theorem mapped_lanes (s : Tool K B) (u : Num E T) (d : Num E k) (c e : Code X w) :
    Mapped E (gauge w) (fun t => s.lanes (T t) (k t) c e) := by
  have a := num_extra B u d c e
  have b := (Num.const E 2).mul u
  have mk := Num.const E s.k
  have one := Num.const E 1
  exact (mapped_kit (armA K B c e) ((num_base s u).add a) ((mk.mul a).sub one)).both
    (mapped_kit (armB K B c e) ((num_base s u).add b) ((mk.mul b).sub one))

theorem num_price (s : Tool K B) (u : Num E T) (d : Num E k) (c e : Code X w) :
    Num E (fun t => s.price (T t) (k t) c e) := by
  have mk := Num.const E s.k
  have one := Num.const E 1
  exact (kit_cost (armA K B c e) s.j s.k ((mk.mul (num_extra B u d c e)).sub one)).add
    (kit_cost (armB K B c e) s.j s.k ((mk.mul ((Num.const E 2).mul u)).sub one))

theorem listed_visit (s : Tool K B) (u : Num E T) (d : Num E k) (c : Code X w) :
    Listed E (gauge w) (fun t => s.visit (T t) (k t) c) := by
  have l := num_base s u
  have v := l.add ((Num.const E 2).mul u)
  let r := idle X w
  exact ⟨(mapped_lanes s u d r c).join (mapped_lanes s u d c r),l.add l,v.add v,
    (num_price s u d r c).add (num_price s u d c r)⟩

variable [Fintype X] {x : S → Word}

theorem listed_cal (s : Tool K B) (u : Num E T) :
    Listed E (gauge w) (fun t => s.cal (T t)) := by
  have q := listed_visit s u (Num.const E 0)
  have b := Listed.fixed (items (Lock w)) (f:=fun t i => s.visit (T t) 0 (.inl i))
    (q (idle X w)) (fun i => q (.inl i))
  exact Listed.fixed (items (Tune X)) (f:=fun t i => s.visit (T t) 0 (.inr (.inl i)))
    b (fun i => q (.inr (.inl i)))

theorem listed_group (s : Tool K B) (u : Num E T) (d : Num E k)
    (v : Signal.Tests X) (z : Prints E x) :
    Listed E (gauge w) (fun t => s.group (T t) (v.accept (x t)) (k t)) := by
  classical
  have y := listed_visit s u d (idle X w)
  refine Listed.fixed (items (X × X))
    (f:=fun t i => s.visit (T t) (k t) (chooseOp w (v.accept (x t)) (k t) i)) y ?_
  intro i
  have c := listed_visit s u d (.inr (.inr (some i)))
  have a := Listed.select (v.fast z d i.1 i.2) y c
  simpa only [chooseOp,apply_ite] using a

theorem num_cycle (w : ℕ) (a : Num E n) : Num E (fun t => cycle w (n t)) :=
  ((Num.const E 2).mul a).mul (Num.const E (F w))

theorem listed_plan (s : Tool K B) (v : Signal.Tests X) (z : Prints E x)
    (a : Num E (fun t => v.length (x t))) :
    Listed E (gauge w) (fun t => s.plan (v.length (x t)) (v.accept (x t))) := by
  have e := num_cycle w a
  exact Listed.series (f:=fun t i => s.group (cycle w (v.length (x t))) (v.accept (x t)) i)
    (a.add (Num.const E 1)) (listed_cal s e)
    (listed_group s e.lift (arg E).len v z.lift)
    (listed_group s e.lift.lift (arg E.more).len v z.lift.lift)

end EVC.Site

namespace EVC.Site
open EVC.Stack EVC.Charge EVC.Duo
variable {S X : Type} {E : Env S} {K h w : ℕ} {B : Book X w}

structure Output (E : Env S) (h : ℕ) (A : S → Plant) (D H C M : S → ℕ) : Prop where
  vertices : Num E (fun t => size h (A t) (D t) (H t) (C t) (M t))
  guards : Num E (fun t => budget h (A t) (D t) (H t) (C t) (M t))
  links : ∀ ⦃i j⦄, Num E i → Num E j →
    Pred E (fun t => matrix h (A t) (D t) (H t) (C t) (M t) (i t) (j t))

theorem mapped_output {A : S → Plant} {D H C M : S → ℕ}
    (x : Mapped E h A) (y : Mapped E.more h (fun t => A t.1)) (d : Num E D)
    (p : Num E H) (b : Num E C) (m : Num E M) : Output E h A D H C M := by
  have u := Num.const E 1
  have r := Num.const E 2
  have z := ((Num.const E 6).mul m).add u
  have l := (r.mul d).mul z
  have f := z.mul (p.add (r.mul b))
  have q := (f.add (Num.const E 5)).mul ((l.mul p).add u)
  have a := easy_cab q
  have g := x.front x y (l.sub u)
  refine ⟨a.sz.add g.form.sz,(q.add (Num.const E 8)).add (g.seats.add f),?_⟩
  intro i j s t
  have zero := Num.const E 0
  exact (a.query zero s t).or (g.form.thru a.sz (a.sz.sub u) zero s t)

variable [Fintype X] {x : S → Word}

theorem program_output (s : Tool K B) (v : Signal.Tests X) (z : Prints E x)
    (a : Num E (fun t => v.length (x t))) :
    Output E (gauge w) (fun t => (s.plan (v.length (x t)) (v.accept (x t))).complete)
      (fun _ => s.denom) (fun t => s.denom*(s.plan (v.length (x t)) (v.accept (x t))).bare)
      (fun t => (s.plan (v.length (x t)) (v.accept (x t))).fee)
      (fun t => s.waitTime (v.length (x t)) (v.accept (x t))) := by
  have l := listed_plan s v z a
  have j := listed_plan s v z.lift a.lift
  have m := (Num.const E 2).mul (num_cycle w a)
  have u := (((Num.const E 5).mul a).add (Num.const E 4)).mul (Num.const E (F w))
  have d := Num.const E s.denom
  exact mapped_output l.complete j.complete d (d.mul l.bare) l.fee (((m.add l.time).add u).add m)

end EVC.Site

/-
11. Assemble the many-one reduction for an arbitrary language in NP.
-/

namespace EVC.Site
open EVC.Stack EVC.Charge EVC.Duo OMA.S_arxiv_2504_04897

theorem reduction {X : Type} [Fintype X] {w : ℕ} {B : Book X w}
    (s : Tool (cap (gauge w)) B) (v : Signal.Tests X) :
    ∃ f : Word → CoverInstance, Addressable f ∧ ∀ x, IsTTSP (f x).graph ∧
      (Signal.Witness v x → canGuard (f x).graph (f x).guardBudget) ∧
      (canGuard (f x).graph (f x).guardBudget → ∃ a b, Signal.Fits v x a b) := by
  let a := fun x => s.plan (v.length x) (v.accept x)
  let m := fun x => s.waitTime (v.length x) (v.accept x)
  let k := fun x => s.denom*(a x).bare
  let n := fun x => size (gauge w) (a x).complete s.denom (k x) (a x).fee (m x)
  let b := fun x => budget (gauge w) (a x).complete s.denom (k x) (a x).fee (m x)
  let r := fun x => matrix (gauge w) (a x).complete s.denom (k x) (a x).fee (m x)
  have e (x : Word) : ∃ G : SimpleGraph (Fin (n x)),
      (∀ i j, G.Adj i j ↔ r x i.val j.val) ∧ IsTTSP G ∧
      (Signal.Witness v x → canGuard G (b x)) ∧
      (canGuard G (b x) → ∃ u z, Signal.Fits v x u z) :=
    construct (s.require (v.pos x) (v.accept x))
  choose g hg using e
  let f : Word → CoverInstance := fun x => ⟨n x,g x,b x⟩
  have l := program_output s v source v.size
  have t := program_output s v source.lift.lift v.size.lift.lift
  exact ⟨f,⟨l.vertices,l.guards,r,t.links (arg input).len.lift (arg input.more).len,
    fun x i j => ((hg x).1 i j).symm⟩,fun x => (hg x).2⟩

theorem solved : NPHardOn encodeInstance (fun i => IsTTSP i.graph)
    (fun i => canGuard i.graph i.guardBudget) := by
  apply hard_of_addressable
  intro L hl
  obtain ⟨X,fin,_,v,h⟩ := Signal.reduced L hl
  let _ := Fintype.ofFinite X
  obtain ⟨w,⟨B⟩⟩ := make_book X
  obtain ⟨s⟩ := toolkit (cap (gauge w)) B
  obtain ⟨f,p,q⟩ := reduction s v
  refine ⟨f,p,fun x => ⟨(q x).1,fun a => (q x).2.1 ((h x).1 a),?_⟩⟩
  intro a
  obtain ⟨b,c,t⟩ := (q x).2.2 a
  exact (h x).2 b c t

end EVC.Site

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_04897.main := EVC.Site.solved
