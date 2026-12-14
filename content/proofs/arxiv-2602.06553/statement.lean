import Mathlib

/-!
# Bounded-delay descent for the clean lexicographic rank

Conjecture 1 of Bérczi, https://arxiv.org/abs/2602.06553v1.
The simulator of §3 acts on the exponent list of a characteristic-three
Weierstrass polynomial and an exceptional multiplicity vector. The focused
cross regime of Appendix A.2 includes competing Frobenius-flat pure base
powers and allows mixed base terms and quadratic perturbations in the
elimination variable. The proof uses the three-pure-power cross family with
one quadratic perturbation. Ties between pure powers use the coordinate
order (x,y,w).
-/

namespace OMA.S_arxiv_2602_06553

structure Exp where
  x : ℕ
  y : ℕ
  w : ℕ
  z : ℕ
deriving DecidableEq

inductive Axis where
  | x | y | w | z
deriving DecidableEq

inductive Tag where
  | pureZ | pureBase | mixed | oblique
deriving DecidableEq

structure Term where
  tag : Tag
  exp : Exp
deriving DecidableEq

structure State where
  terms : List Term
  boundary : Exp

def degree (e : Exp) : ℕ := e.x + e.y + e.w + e.z

def base (terms : List Term) : List Term := terms.filter fun t => t.exp.z == 0

def extract (e : Exp) : Axis → ℕ
  | .x => e.x
  | .y => e.y
  | .w => e.w
  | .z => e.z

def setExponent (e : Exp) (axis : Axis) (n : ℕ) : Exp :=
  match axis with
  | .x => {e with x := n}
  | .y => {e with y := n}
  | .w => {e with w := n}
  | .z => {e with z := n}

def zPower (n : ℕ) : Exp := ⟨0, 0, 0, n⟩

def pureZ (t : Term) : Bool :=
  t.exp = zPower t.exp.z && 0 < t.exp.z

def order (s : State) : ℕ :=
  let terms := s.terms.filter pureZ
  match terms with
  | [] => ((s.terms.map fun t => degree t.exp).min?).getD 0
  | _ => ((terms.map fun t => t.exp.z).min?).getD 0

def pureMaximum (terms : List Term) (axis : Axis) : ℕ :=
  terms.foldr (fun t best =>
    max best (if t.exp = setExponent ⟨0, 0, 0, 0⟩ axis (extract t.exp axis)
              then extract t.exp axis else 0)) 0

def largestBase (x y w : ℕ) : Axis :=
  if y ≤ x ∧ w ≤ x then .x else if w ≤ y then .y else .w

def center (s : State) : Axis :=
  let x := pureMaximum s.terms .x
  let y := pureMaximum s.terms .y
  let w := pureMaximum s.terms .w
  if 0 < max x (max y w) then largestBase x y w
  else
    match (base s.terms).foldr (fun t best =>
      match best with
      | none => some t
      | some u => if degree t.exp ≤ degree u.exp then some t else some u) none with
    | none => .z
    | some t => largestBase t.exp.x t.exp.y t.exp.w

def step (s : State) : State :=
  let a := center s
  let r := order s
  let transformed := s.terms.map fun t =>
    (⟨t.tag, setExponent t.exp a (extract t.exp a + t.exp.z - r)⟩ : Term)
  ⟨transformed.filter (fun t => degree t.exp != 0),
    setExponent (zPower s.boundary.z) a (extract s.boundary a + r)⟩

def next (s : State) : ℕ → State
  | 0 => s
  | n + 1 => step (next s n)

def monomialPhase (s : State) : Bool :=
  s.terms.all fun t => t.exp.z == 0 && t.tag == .pureBase

noncomputable def leadingRank (s : State) : ℝ :=
  if monomialPhase s then 0 else (order s : ℝ) + 1 / 4

def residual (s : State) (e : Exp) : ℕ :=
  (e.x - s.boundary.x) + (e.y - s.boundary.y) + (e.w - s.boundary.w)

noncomputable def weightedOrder (s : State) : ℝ :=
  let other := s.terms.filter fun t => t.exp != zPower (order s)
  ((other.map fun t => (residual s t.exp : ℝ) /
    (if t.exp.z = 0 then order s else t.exp.z : ℕ)).min?).getD 0

def minimumDegree (terms : List Term) : ℕ :=
  ((terms.map fun t => degree t.exp).min?).getD 0

def baseInitial (s : State) : List Term :=
  (base s.terms).filter (fun t => degree t.exp == minimumDegree (base s.terms))

def initial (s : State) : List Term :=
  s.terms.filter (fun t => degree t.exp == order s)

def baseAxes : List Axis := [.x, .y, .w]

def axes : List Axis := baseAxes ++ [.z]

def jacobianDegrees (s : State) : List ℕ :=
  s.terms.flatMap fun t => (axes.filterMap fun a =>
    if extract t.exp a % 3 ≠ 0 then some (degree t.exp - 1) else none)

def baseFree (s : State) : ℕ :=
  (baseAxes.filter fun a => (baseInitial s).all fun t => extract t.exp a == 0).length

def baseHilbert (s : State) : ℕ :=
  let n := minimumDegree (base s.terms) + 1
  ((List.range n).flatMap fun x => (List.range n).flatMap fun y =>
    (List.range n).filter (fun w => x + y + w < n &&
      (baseInitial s).all (fun t => !(t.exp.x ≤ x && t.exp.y ≤ y && t.exp.w ≤ w)))).length

noncomputable def rank (s : State) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  let f1 : ℝ := minimumDegree (base s.terms)
  let f4 : ℝ := (axes.filter fun a => 0 < extract s.boundary a).length
  let mixed := s.terms.filter (fun t => t.tag == .mixed || t.tag == .oblique)
  let f5 : ℝ := (mixed.filter fun t => 3 ≤ degree t.exp && degree t.exp < 6).length
  let f7 : ℝ := if s.terms.any pureZ then
    if f1 = 0 then order s else order s / f1 else 0
  let f8 : ℝ := (((initial s).map fun t =>
      ((baseAxes.map fun a => min (extract t.exp a) (extract s.boundary a))).sum).min?).getD 0
  let f10 : ℝ := if (initial s).all (fun t => axes.all fun a => extract t.exp a % 3 == 0)
    then 1 else 0
  let f18 : ℝ := (mixed.filter fun t => 3 ≤ degree t.exp &&
      axes.any (fun a => extract t.exp a % 3 != 0)).length
  let f19 : ℝ := baseFree s
  let f20 : ℝ := (baseInitial s).length
  let f21 : ℝ := baseHilbert s
  let f22 : ℝ := (jacobianDegrees s).min?.getD 1000
  let f23 : ℝ := (jacobianDegrees s).length
  let f24 : ℝ := (((initial s).flatMap fun t => axes.filterMap fun a =>
      let n := extract t.exp a
      if n = 0 then none else some (padicValNat 3 n)).min?).getD 0
  let f25 : ℝ := degree s.boundary
  let penalty := (1 - f23) * (1 + f22 / 5)
  let phase := -5 * Real.arctan (f24 / 10 / (f21 / 25))
  let third := 50 * Real.tanh ((f21 + f19 / 10 + f20 / 20 + f10 - penalty + phase) / 5)
  let fourth := 0.15 * f1 - 1.5 * f7 - Real.exp (0.1 * f25) + 0.2 * f8
  let fifth := (f5 + f18) / 2 - f4 / 10
  (leadingRank s, weightedOrder s, third, fourth, fifth)

def RankLT (u v : ℝ × ℝ × ℝ × ℝ × ℝ) : Prop :=
  u.1 < v.1 ∨ u.1 = v.1 ∧
    (u.2.1 < v.2.1 ∨ u.2.1 = v.2.1 ∧
      (u.2.2.1 < v.2.2.1 ∨ u.2.2.1 = v.2.2.1 ∧
        (u.2.2.2.1 < v.2.2.2.1 ∨ u.2.2.2.1 = v.2.2.2.1 ∧ u.2.2.2.2 < v.2.2.2.2)))

/-- The focused base-competition regime with a monic leading term and optional z² terms. -/
def Focused (terms : List Term) : Prop :=
  terms.head? = some ⟨.pureZ, zPower 3⟩ ∧
  (∀ t ∈ terms.tail, (t.exp.z = 0 ∨ t.exp.z = 2) ∧ 3 ≤ degree t.exp) ∧
  2 ≤ ((baseAxes.filter fun a => 6 ≤ pureMaximum terms a)).length ∧
  ∀ a ∈ baseAxes, 3 ∣ pureMaximum terms a

def initialState (terms : List Term) : State := ⟨terms, ⟨0, 0, 0, 0⟩⟩

/-- A common window strictly improves the running best before the monomial phase. -/
theorem main : ∃ m : ℕ, 0 < m ∧
    ∀ terms : List Term, Focused terms → ∀ k : ℕ,
      (∀ i ≤ k, monomialPhase (next (initialState terms) i) = false) →
      ∃ j, k < j ∧ j ≤ k + m ∧
        ∀ i ≤ k, RankLT (rank (next (initialState terms) j))
          (rank (next (initialState terms) i)) := by sorry

end OMA.S_arxiv_2602_06553
