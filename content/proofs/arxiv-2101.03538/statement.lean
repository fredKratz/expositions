import Mathlib

/-!
# The proposed looping bases for the generalized singular Hecke algebra

Source: https://arxiv.org/abs/2101.03538, Remark 4 in the arXiv version
(Remark 4.5 in the journal version) and Vershinin, https://arxiv.org/abs/1304.7378, Theorem 4.4.
The two proposed bases put the ordered powers of either kind of looping
generator to the left of an element of the degree-`d` type A algebra.
-/

noncomputable section

namespace OMA.S_arxiv_2101_03538

inductive Crossing (n : ℕ)
  | braid (i : Fin (n - 1)) (inverse : Bool)
  | singular (i : Fin (n - 1))

inductive Generator (n : ℕ)
  | loop (inverse : Bool)
  | crossing (x : Crossing n)

def farApart {n : ℕ} (i j : Fin (n - 1)) : Prop :=
  i.val + 1 < j.val ∨ j.val + 1 < i.val

def adjacent {n : ℕ} (i j : Fin (n - 1)) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val

abbrev Free (n : ℕ) := FreeAlgebra ℂ (Generator n)

def t (n : ℕ) (inverse : Bool) : Free n := FreeAlgebra.ι ℂ (.loop inverse)

def g {n : ℕ} (i : Fin (n - 1)) (inverse : Bool) : Free n :=
  FreeAlgebra.ι ℂ (.crossing (.braid i inverse))

def p {n : ℕ} (i : Fin (n - 1)) : Free n :=
  FreeAlgebra.ι ℂ (.crossing (.singular i))

/-- Relations for the singular braid monoid of the annulus and the Hecke
quadratic relation. Braid indices are zero based. -/
inductive Relations (q : ℂˣ) (n : ℕ) : Free n → Free n → Prop
  | tInv (b : Bool) : Relations q n (t n b * t n (!b)) 1
  | gInv (i : Fin (n - 1)) (b : Bool) : Relations q n (g i b * g i (!b)) 1
  | gFar (i j : Fin (n - 1)) (h : farApart i j) :
      Relations q n (g i false * g j false) (g j false * g i false)
  | braid (i j : Fin (n - 1)) (h : adjacent i j) :
      Relations q n (g i false * g j false * g i false)
        (g j false * g i false * g j false)
  | pFar (i j : Fin (n - 1)) (h : farApart i j) :
      Relations q n (p i * p j) (p j * p i)
  | gPFar (i j : Fin (n - 1)) (h : farApart i j) :
      Relations q n (g i false * p j) (p j * g i false)
  | gPSame (i : Fin (n - 1)) :
      Relations q n (g i false * p i) (p i * g i false)
  | mixed (i j : Fin (n - 1)) (h : adjacent i j) :
      Relations q n (g i false * g j false * p i) (p j * g i false * g j false)
  | tGFar (i : Fin (n - 1)) (h : 0 < i.val) :
      Relations q n (t n false * g i false) (g i false * t n false)
  | tPFar (i : Fin (n - 1)) (h : 0 < i.val) :
      Relations q n (t n false * p i) (p i * t n false)
  | tBraid (i : Fin (n - 1)) (h : i.val = 0) :
      Relations q n (t n false * g i false * t n false * g i false)
        (g i false * t n false * g i false * t n false)
  | tMixed (i : Fin (n - 1)) (h : i.val = 0) :
      Relations q n (t n false * g i false * t n false * p i)
        (p i * t n false * g i false * t n false)
  | quadratic (i : Fin (n - 1)) :
      Relations q n (g i false * g i false)
        (algebraMap ℂ (Free n) ((q : ℂ) - 1) * g i false +
          algebraMap ℂ (Free n) (q : ℂ))

abbrev Hecke (q : ℂˣ) (n : ℕ) := RingQuot (Relations q n)

def word {n : ℕ} (q : ℂˣ) (w : List (Generator n)) : Hecke q n :=
  (w.map fun x => RingQuot.mkAlgHom ℂ (Relations q n) (FreeAlgebra.ι ℂ x)).prod

def crossingDegree {n : ℕ} : Crossing n → ℕ
  | .braid _ _ => 0
  | .singular _ => 1

def degree {n : ℕ} : Generator n → ℕ
  | .loop _ => 0
  | .crossing x => crossingDegree x

def component (q : ℂˣ) (n d : ℕ) : Submodule ℂ (Hecke q n) :=
  Submodule.span ℂ {v | ∃ w : List (Generator n), (w.map degree).sum = d ∧ word q w = v}

def typeA (q : ℂˣ) (n d : ℕ) : Submodule ℂ (Hecke q n) :=
  Submodule.span ℂ {v | ∃ w : List (Crossing n), (w.map crossingDegree).sum = d ∧
    word q (w.map Generator.crossing) = v}

/-- The word for a positive or negative power of either looping generator.
`prime = true` uses the conjugates of `t`. -/
def loopPower {n : ℕ} (prime : Bool) (i : Fin n) (k : ℤ) : List (Generator n) :=
  let indices := (List.finRange (n - 1)).take i.val
  let neg := decide (k < 0)
  let left := indices.reverse.map fun j => Generator.crossing (.braid j (neg && !prime))
  let right := indices.map fun j => Generator.crossing (.braid j (neg || prime))
  (List.replicate k.natAbs (left ++ [.loop neg] ++ right)).flatten

/-- A published candidate family, allowing its type A factor to vary
over the degree component as in the paper. -/
def candidates (q : ℂˣ) (n d : ℕ) (prime : Bool) : Set (Hecke q n) :=
  {v | ∃ (ks : List (Fin n × ℤ)) (a : Hecke q n),
    ks.Pairwise (fun x y => x.1 < y.1) ∧ a ∈ typeA q n d ∧
      word q (ks.flatMap fun (i, k) => loopPower prime i k) * a = v}

/-- Both candidate families span the corresponding homogeneous component.
Failure to span already refutes the proposed basis property. -/
theorem main :
    ∀ (q : ℂˣ) (n d : ℕ), 0 < n → ∀ prime : Bool,
      Submodule.span ℂ (candidates q n d prime) = component q n d := by sorry

end OMA.S_arxiv_2101_03538
