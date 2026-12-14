import Mathlib

/-!
# Maximum-distance LCD codes on `y² = x^q + x`

Expectation 1 of Marques, da Silva and Tafazolian, *Explicit LCP of MDS Codes
and LCD Codes on Hyperelliptic Curves via Mumford Representation*.
https://arxiv.org/abs/2607.16945
-/

open Polynomial

namespace OMA.S_arxiv_2607_16945

/-- Coefficients in ascending order, with trailing zeros removed by `trim`. -/
abbrev Coeffs (K : Type) := List K

namespace Coeffs

variable {K : Type} [Field K] [DecidableEq K]

def trim (p : Coeffs K) : Coeffs K :=
  (p.reverse.dropWhile (fun a => a == 0)).reverse

def degree (p : Coeffs K) : ℕ := p.length - 1

def eval (p : Coeffs K) (a : K) : K := p.foldr (fun c r => c + a * r) 0

noncomputable def toPolynomial (p : Coeffs K) : K[X] := p.foldr (fun c r => C c + X * r) 0

def addScaled (p q : Coeffs K) (c : K) (i : ℕ) : Coeffs K :=
  trim ((List.range (max p.length (q.length + i))).map fun j =>
    p[j]?.getD 0 + if i ≤ j then c * q[j-i]?.getD 0 else 0)

def mul (p q : Coeffs K) : Coeffs K :=
  (q.zipIdx).foldl (fun r (c,i) => addScaled r p c i) []

def divide (p q : Coeffs K) : Coeffs K × Coeffs K :=
  (List.range p.length).foldl (fun (d,r) _ =>
    if r.isEmpty || q.isEmpty || r.length < q.length then (d,r)
    else
      let i := r.length - q.length
      let c := r.getLastD 0 / q.getLastD 0
      (addScaled d [1] c i, addScaled r q (-c) i)) ([],p)

def remainder (p q : Coeffs K) : Coeffs K := (divide p q).2

def monicNormalize (p : Coeffs K) : Coeffs K := p.map ((p.getLastD 1)⁻¹ * ·)

end Coeffs

abbrev Pair (K : Type) := Coeffs K × Coeffs K

def curveCoeffs {K : Type} [Field K] (q : ℕ) : Coeffs K :=
  (List.range (q + 1)).map fun i => if i = 1 ∨ i = q then 1 else 0

def genus (q : ℕ) : ℕ := (q - 1) / 2

def Semireduced {K : Type} [Field K] [DecidableEq K] (q : ℕ) (d : Pair K) : Prop :=
  let u := Coeffs.toPolynomial d.1
  let v := Coeffs.toPolynomial d.2
  d.1 = Coeffs.trim d.1 ∧ d.2 = Coeffs.trim d.2 ∧ u.Monic ∧
    v.degree < u.degree ∧ u ∣ (X ^ q + X - v ^ 2)

def Reduced {K : Type} [Field K] [DecidableEq K] (q : ℕ) (d : Pair K) : Prop :=
  Semireduced q d ∧ Coeffs.degree d.1 ≤ genus q

/-- Add the class of `(a,b) − P∞` to a reduced Mumford representative. -/
def addPoint {K : Type} [Field K] [DecidableEq K] (q : ℕ) (d : Pair K) (a b : K) : Pair K :=
  let (u,v) := d
  let f := curveCoeffs q
  let l := [-a,1]
  let ua := Coeffs.eval u a
  let va := Coeffs.eval v a
  if ua = 0 ∧ va + b = 0 then
    let u₀ := (Coeffs.divide u l).1
    (u₀, Coeffs.remainder v u₀)
  else
    let c := if ua = 0 then
        Coeffs.eval (Coeffs.divide (Coeffs.addScaled f (Coeffs.mul v v) (-1) 0) u).1 a / (b + b)
      else (b - va) / ua
    let v₀ := Coeffs.addScaled v u c 0
    let u₀ := Coeffs.mul u l
    if Coeffs.degree u₀ ≤ genus q then (u₀,v₀)
    else
      let u₁ := Coeffs.monicNormalize (Coeffs.divide (Coeffs.addScaled f (Coeffs.mul v₀ v₀) (-1) 0) u₀).1
      (u₁, Coeffs.remainder (v₀.map Neg.neg) u₁)

/-- The affine curve ring `K[x,y]/(y²−x^q−x)`. -/
abbrev CurveRing (K : Type) [Field K] (q : ℕ) :=
  QuadraticAlgebra K[X] (X ^ q + X) 0

noncomputable def divisorIdeal {K : Type} [Field K] (q : ℕ) (d : Pair K) : Ideal (CurveRing K q) :=
  Ideal.span {algebraMap K[X] (CurveRing K q) (Coeffs.toPolynomial d.1),
    QuadraticAlgebra.omega - algebraMap K[X] (CurveRing K q) (Coeffs.toPolynomial d.2)}

/-- Integral ideals represent the same Jacobian class when their fractional ideals
are related by a nonzero rational function. Clearing the two denominators gives
this integral-ideal formulation. -/
def SameClass {K : Type} [Field K] {q : ℕ} (I J : Ideal (CurveRing K q)) : Prop :=
  ∃ s t : CurveRing K q, s ≠ 0 ∧ t ≠ 0 ∧
    Ideal.span {s} * I = Ideal.span {t} * J

/-- Coordinates for the rational Jacobian of `y² = x^q + x`. The representatives
are the reduced Mumford pairs. Their class law is the ideal-product law on the
complement of the rational point at infinity. The rational Jacobian has order
`(q+1)^(q−1)` over the quadratic extension, as in Remark 4. -/
structure MumfordModel (K J : Type) [Field K] [DecidableEq K] [AddCommGroup J]
    [Fintype J] (q : ℕ) where
  rep : J ≃ {d : Pair K // Reduced q d}
  rep_zero : (rep 0).val = ([1],[])
  card_eq : Fintype.card J = (q + 1) ^ (q - 1)
  class_add : ∀ x y, SameClass (divisorIdeal q (rep (x + y)).val)
    (divisorIdeal q (rep x).val * divisorIdeal q (rep y).val)
  point : (a b : K) → b ^ 2 = a ^ q + a → J
  rep_point : ∀ (a b : K) (h : b ^ 2 = a ^ q + a),
    (rep (point a b h)).val = ([-a,1], Coeffs.trim [b])
  add_point : ∀ (x : J) (a b : K) (h : b ^ 2 = a ^ q + a),
    (rep (x + point a b h)).val = addPoint q (rep x).val a b

/-- The support of the evaluation divisor in Proposition 7 at `k = 1`. -/
abbrev EvalPoint (K : Type) [Field K] (q : ℕ) :=
  {a : K × K // a.1 ^ q + a.1 = 1 ∧ a.2 ^ 2 = 1}

/-- Expectation 1 in its Mumford formulation. Proposition 7 gives the LCD
scaling from the square condition. Proposition 6 gives the MDS condition by
requiring full reduced degree after subtracting each `q`-point sub-divisor. -/
theorem main :
    ∀ (p e : ℕ), p.Prime → Odd p → 0 < e → 5 ≤ p ^ e →
      ∀ (K : Type) [Field K] [DecidableEq K], Nat.card K = p ^ (2 * e) →
      let q := p ^ e
      ∃ (J : Type) (jAdd : AddCommGroup J) (jFin : Fintype J),
        letI := jAdd
        letI := jFin
        ∃ (M : MumfordModel K J q) (a b : J) (d : Pair K),
        (M.rep a).val.2 = [] ∧ Coeffs.degree (M.rep a).val.1 = genus q ∧
        Coeffs.toPolynomial (M.rep a).val.1 ∣ ((Polynomial.X : K[X]) ^ q + (Polynomial.X : K[X])) ∧
        Semireduced q d ∧ (Coeffs.toPolynomial d.1).natDegree = q ∧
        Irreducible (Coeffs.toPolynomial d.1) ∧
        SameClass (divisorIdeal q (M.rep b).val) (divisorIdeal q d) ∧
        (∀ z : EvalPoint K q,
          let m := Coeffs.eval (M.rep a).val.1 z.val.1 * Coeffs.eval d.1 z.val.1
          m ≠ 0 ∧ IsSquare (m / (2 * z.val.2))) ∧
        (∀ S : Finset (EvalPoint K q), S.card = q →
          Coeffs.degree (M.rep (a + b - ∑ z ∈ S,
            M.point z.val.1 z.val.2 (z.property.2.trans z.property.1.symm))).val.1 = genus q) := by
  sorry

end OMA.S_arxiv_2607_16945
