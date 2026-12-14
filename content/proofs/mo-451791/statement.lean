import Mathlib

/-!
Source: https://mathoverflow.net/questions/451791

The final edit asks whether a strict majority of the bounded arithmetic sentences are
true, for each n, when the variable names are limited to the first n. We count syntactic
sentences in the specified language with equality and strict order and all finitary
Boolean truth functions, including the two nullary functions. Reverse Polish terms use
0, 1, addition, multiplication and variables. Variable names have arbitrary positive
symbol costs, including cost one. Quantifiers charge for their sign and bound variable.
A formula consists of its maximal outer quantifier prefix and then a comparison or a
Boolean connective applied to an ordered tuple of subformulas. Length n bounds depth,
arity and the lengths of the component words, so these finite bounds preserve every
admissible sentence. The unrestricted earlier discussion of other numberings, logical
equivalence classes and provability is separate from this explicit syntactic count.

The strict-majority test always returns false. For n at least three, false sentences
strictly outnumber true ones, even though the true proportion converges to one half.
The displayed bound gives a uniform exponential rate for the relative difference.
There is no posted MathOverflow answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_451791

abbrev Short (α : Type) (n : ℕ) := {l : List α // l.length ≤ n}
abbrev Env (n : ℕ) := Fin n → ℕ
abbrev Token (n : ℕ) := Fin n ⊕ Fin 4
abbrev Term (n : ℕ) := Short (Token n) n
abbrev Prefix (n : ℕ) := Short (Bool × Fin n) n
abbrev Atom (n : ℕ) := Bool × Term n × Term n
abbrev Table (k : ℕ) := (Fin k → Bool) → Bool
abbrev Head (n : ℕ) (X : Type) := Atom n ⊕ ((k : Fin (n+1)) × Table k × (Fin k → X))

def Form (n : ℕ) : ℕ → Type
  | 0 => Empty
  | h+1 => Prefix n × Head n (Form n h)

def termRun {n : ℕ} (ρ : Env n) (s : List (Token n)) : Option (List ℕ) :=
  s.foldlM (fun stack sym => match sym with
    | .inl i => some (ρ i :: stack)
    | .inr j => if j.val < 2 then some (j.val :: stack) else
        match stack with
        | a :: b :: rest => some ((if j.val = 2 then b+a else b*a) :: rest)
        | _ => none) []

def termCost {n : ℕ} (w : Fin n → ℕ) (s : Term n) :=
  (s.val.map (Sum.elim w (fun _ => 1))).sum

def termFree {n : ℕ} (s : Term n) : Set (Fin n) := {i | Sum.inl i ∈ s.val}

def termValue {n : ℕ} (s : Term n) (ρ : Env n) := ((termRun ρ s.val).getD []).headD 0

def termOK {n : ℕ} (s : Term n) := ∃ m, termRun (fun _ => 0) s.val = some [m]

structure Info (n : ℕ) where
  size : ℕ
  free : Set (Fin n)
  well : Prop
  holds : Env n → Prop

def quantify {n : ℕ} (w : Fin n → ℕ) (q : Bool × Fin n) (f : Info n) : Info n :=
  ⟨1+w q.2+f.size, f.free \ {q.2}, f.well, fun ρ =>
    if q.1 then ∀ k, f.holds (Function.update ρ q.2 k)
    else ∃ k, f.holds (Function.update ρ q.2 k)⟩

def atomInfo {n : ℕ} (w : Fin n → ℕ) (a : Atom n) : Info n :=
  ⟨1+termCost w a.2.1+termCost w a.2.2,termFree a.2.1 ∪ termFree a.2.2,
    termOK a.2.1 ∧ termOK a.2.2,fun ρ => if a.1 then termValue a.2.1 ρ = termValue a.2.2 ρ
    else termValue a.2.1 ρ < termValue a.2.2 ρ⟩

noncomputable def boolInfo {n k : ℕ} (b : Table k) (v : Fin k → Info n) : Info n := by
  classical
  exact ⟨1+∑ i, (v i).size,⋃ i, (v i).free,∀ i, (v i).well,
    fun ρ => b (fun i => decide ((v i).holds ρ)) = true⟩

noncomputable def info {n : ℕ} (w : Fin n → ℕ) : (h : ℕ) → Form n h → Info n
  | 0, f => f.elim
  | h+1, (qs, root) => qs.val.foldr (quantify w) (match root with
    | .inl a => atomInfo w a
    | .inr ⟨_,b,v⟩ => boolInfo b (fun i => info w h (v i)))

def Bounded {n : ℕ} (w : Fin n → ℕ) (f : Form n n) :=
  let t := info w n f
  t.size ≤ n ∧ t.free = ∅ ∧ t.well

def Side {n : ℕ} (w : Fin n → ℕ) (b : Bool) := {f : Form n n //
  Bounded w f ∧ ((info w n f).holds (fun _ => 0) ↔ b = true)}

noncomputable def count {n : ℕ} (w : Fin n → ℕ) (b : Bool) := Nat.card (Side w b)

theorem main : ∀ (n : ℕ) (w : Fin n → ℕ), (∀ i, 0 < w i) →
    count w true ≤ count w false ∧
    (3 ≤ n → count w true < count w false) ∧
    (16 ≤ n → 2^n * (count w false - count w true) ≤ count w true + count w false) := by
  sorry

end OMA.S_mo_451791

