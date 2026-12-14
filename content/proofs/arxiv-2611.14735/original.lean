import OMAStatements.S_arxiv_2611_14735
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Independence.Integration
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.GRewrite
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Tactic.IntervalCases
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.MvPolynomial.Coeff

section
namespace BanicIntervals

def roundUp (x d : ℤ) : ℤ := -((-x)/d)
structure Bounds where
  lo : ℤ
  hi : ℤ
deriving Repr
def encloses (b : Bounds) (unit : ℤ) (x : ℝ) : Prop :=
  (b.lo : ℝ) ≤ unit*x ∧ unit*x ≤ b.hi
def scaleRound (b : Bounds) (z d : ℤ) : Bounds :=
  ⟨b.lo*z/d, roundUp (b.hi*z) d⟩
def squareRound (b : Bounds) (unit : ℤ) : Bounds :=
  ⟨b.lo^2/unit,roundUp (b.hi^2) unit⟩

theorem floor_product (x : ℤ) {d : ℤ} (hd : 0 < d) :
    ((x/d : ℤ) : ℝ) * (d : ℝ) ≤ (x : ℝ) := by
  exact_mod_cast Int.ediv_mul_le x hd.ne'

theorem ceil_product (x : ℤ) {d : ℤ} (hd : 0 < d) :
    (x : ℝ) ≤ (roundUp x d : ℝ) * (d : ℝ) := by
  unfold roundUp
  push_cast
  have hh := floor_product (-x) hd
  push_cast at hh
  linarith

theorem scaleRound_sound (b : Bounds) {u z d : ℤ} {x : ℝ} (h : encloses b u x)
    (hz : 0 ≤ z) (hd : 0 < d) :
    encloses (scaleRound b z d) u (x*z/d) := by
  obtain ⟨l,r⟩ := h
  have z0 : (0:ℝ) ≤ z := by exact_mod_cast hz
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  rw [encloses, scaleRound]
  dsimp only
  rw [←mul_div_assoc]
  constructor
  · apply (le_div_iff₀ d0).2
    have q := floor_product (b.lo*z) hd
    push_cast at q
    nlinarith only [q,mul_le_mul_of_nonneg_right l z0]
  · apply (div_le_iff₀ d0).2
    have q := ceil_product (b.hi*z) hd
    push_cast at q
    nlinarith only [q,mul_le_mul_of_nonneg_right r z0]

theorem squareRound_sound (b : Bounds) {u : ℤ} {x : ℝ}
    (hu : 0 < u) (hl : 0 ≤ b.lo) (h : encloses b u x) :
    encloses (squareRound b u) u (x^2) := by
  obtain ⟨l,r⟩ := h
  have u0 : (0:ℝ) < u := by exact_mod_cast hu
  have lo0 : (0:ℝ) ≤ b.lo := by exact_mod_cast hl
  have left := pow_le_pow_left₀ lo0 l 2
  have right := pow_le_pow_left₀ (lo0.trans l) r 2
  have a := floor_product (b.lo^2) hu
  have c := ceil_product (b.hi^2) hu
  push_cast at a c
  refine ⟨?_,?_⟩
  · apply le_of_mul_le_mul_right (a := (u : ℝ)) _ u0
    change (((b.lo^2/u : ℤ) : ℝ) * u) ≤ _
    nlinarith only [a,left]
  · apply le_of_mul_le_mul_right (a := (u : ℝ)) _ u0
    change _ ≤ (roundUp (b.hi^2) u : ℝ)*u
    nlinarith only [c,right]

def iterateMass (b : Bounds) (z q : ℕ) : ℕ → Bounds
  | 0 => b
  | k+1 => scaleRound (iterateMass b z q k) z ((k+1)*q)

theorem iterateMass_sound (b : Bounds) (u : ℤ) (z q : ℕ) (hq : 0 < q)
    (mass : ℕ → ℝ) (h0 : encloses b u (mass 0))
    (hstep : ∀ k : ℕ, mass (k+1) = mass k * z / (((k:ℝ)+1)*q)) :
    ∀ k : ℕ, encloses (iterateMass b z q k) u (mass k) := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    rw [hstep,iterateMass]
    have hh := scaleRound_sound (iterateMass b z q k) ih (z := (z:ℤ))
      (d := (((k:ℤ)+1)*q)) (by positivity) (by positivity)
    exact_mod_cast hh

end BanicIntervals
end

section
namespace OMA.OccupancyExponential

open Filter
open scoped Topology

noncomputable def partialSum (x : ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range n, (-1:ℝ)^j * (x^j / j.factorial)

theorem bracket {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    partialSum x (2*k) ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ partialSum x (2*k+1) := by
  let terms (j : ℕ) : ℝ := x^j / j.factorial
  have anti : Antitone terms := by
    apply antitone_nat_of_succ_le
    intro j
    dsimp [terms]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    have hj : 0 < (j.factorial:ℝ) := by positivity
    have hj' : 0 < (j:ℝ)+1 := by positivity
    rw [div_le_div_iff₀ (mul_pos hj' hj) hj]
    have hle : x ≤ (j:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    nlinarith [mul_nonneg (mul_nonneg (pow_nonneg hx j) hj.le) (sub_nonneg.mpr hle)]
  have H : HasSum (fun j : ℕ => (-1:ℝ)^j * terms j) (Real.exp (-x)) := by
    rw [Real.exp_eq_exp_ℝ]
    convert! NormedSpace.expSeries_div_hasSum_exp (-x) using 1
    funext j
    simp only [terms, neg_eq_neg_one_mul x, mul_pow, mul_div_assoc]
  exact ⟨Antitone.alternating_series_le_tendsto H.tendsto_sum_nat anti k,
    Antitone.tendsto_le_alternating_series H.tendsto_sum_nat anti k⟩

end OMA.OccupancyExponential
end

section
namespace BanicIntervals

def signed (k : ℕ) (v : Bounds) : Bounds :=
  if Even k then v else ⟨-v.hi,-v.lo⟩

theorem signed_sound {u : ℤ} {x : ℝ} {v : Bounds} (k : ℕ) (h : encloses v u x) :
    encloses (signed k v) u ((-1:ℝ)^k*x) := by
  rcases h with ⟨h₁,h₂⟩
  by_cases hk : Even k
  · simpa [encloses,signed,hk,hk.neg_one_pow] using And.intro h₁ h₂
  · have ho : Odd k := Nat.not_even_iff_odd.mp hk
    simpa [encloses,signed,hk,ho.neg_one_pow] using And.intro (neg_le_neg h₂) (neg_le_neg h₁)

def signedSum (terms : ℕ → Bounds) (n : ℕ) : Bounds :=
  ⟨∑ k ∈ Finset.range n, (signed k (terms k)).lo,
   ∑ k ∈ Finset.range n, (signed k (terms k)).hi⟩

theorem signedSum_sound {u : ℤ} {f : ℕ → ℝ} {terms : ℕ → Bounds} (n : ℕ)
    (h : ∀ k, encloses (terms k) u (f k)) :
    encloses (signedSum terms n) u (∑ k ∈ Finset.range n, (-1:ℝ)^k * f k) := by
  unfold encloses signedSum
  dsimp only
  push_cast
  rw [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun k _ => (signed_sound k (h k)).1,
         Finset.sum_le_sum fun k _ => (signed_sound k (h k)).2⟩

def positiveSquares (u : ℤ) (b : Bounds) : ℕ → Bounds
  | 0 => b
  | k+1 => let prev := positiveSquares u b k
           squareRound ⟨max 0 prev.lo, prev.hi⟩ u

theorem positiveSquares_sound {u : ℤ} {b : Bounds} {x : ℝ} (hu : 0 < u)
    (hx : 0 ≤ x) (hb : encloses b u x) (k : ℕ) :
    encloses (positiveSquares u b k) u (x^(2^k)) := by
  induction k with
  | zero => simpa [positiveSquares] using hb
  | succ k ih =>
    change encloses (squareRound _ u) u _
    rw [pow_succ (2:ℕ) k, pow_mul]
    apply squareRound_sound _ hu (le_max_left _ _)
    refine ⟨?_,ih.2⟩
    simp only [Int.cast_max, Int.cast_zero, max_le_iff]
    exact ⟨mul_nonneg (by exact_mod_cast hu.le) (pow_nonneg hx _),ih.1⟩

def smallExp (u : ℤ) (z q : ℕ) : Bounds :=
  let terms := iterateMass ⟨u,u⟩ z (4096*q)
  ⟨(signedSum terms 96).lo,(signedSum terms 97).hi⟩

theorem smallExp_sound {u : ℤ} {z q : ℕ} (hu : 0 < u) (hq : 0 < q) (hz : z ≤ 400*q) :
    encloses (smallExp u z q) u (Real.exp (-(z:ℝ)/(4096*q))) := by
  let t : ℝ := (z:ℝ)/(4096*q)
  let f := fun k : ℕ => t^k/k.factorial
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]
    apply (div_le_iff₀ (by positivity)).2
    have hzn : (z:ℝ) ≤ 400*q := by exact_mod_cast hz
    linarith
  have hs (n : ℕ) : f (n+1) = f n * z / (((n:ℝ)+1)*((4096*q:ℕ):ℝ)) := by
    simp only [f,t,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,pow_succ]
    have hfac : (n.factorial:ℝ) ≠ 0 := by positivity
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    field_simp
    <;> ring
  have init : encloses (⟨u,u⟩:Bounds) u (f 0) := by simp [encloses,f]
  have hm := iterateMass_sound (⟨u,u⟩:Bounds) u z (4096*q) (by positivity) f init hs
  have b₁ := (signedSum_sound 96 hm).1
  have b₂ := (signedSum_sound 97 hm).2
  have h := OMA.OccupancyExponential.bracket ht0 ht1 48
  change OMA.OccupancyExponential.partialSum t 96 ≤ Real.exp (-t) ∧
    Real.exp (-t) ≤ OMA.OccupancyExponential.partialSum t 97 at h
  change encloses _ u (Real.exp (-(z:ℝ)/(4096*q)))
  rw [neg_div]
  exact ⟨b₁.trans (mul_le_mul_of_nonneg_left h.1 hu'.le),
         (mul_le_mul_of_nonneg_left h.2 hu'.le).trans b₂⟩

def expBounds (u : ℤ) (z q : ℕ) : Bounds := positiveSquares u (smallExp u z q) 12

theorem expBounds_sound {u : ℤ} {z q : ℕ} (hu : 0 < u) (hq : 0 < q) (hz : z ≤ 400*q) :
    encloses (expBounds u z q) u (Real.exp (-(z:ℝ)/q)) := by
  have h := positiveSquares_sound hu (Real.exp_pos _).le (smallExp_sound hu hq hz) 12
  have he : (Real.exp (-(z:ℝ)/(4096*q)))^(2^12:ℕ) = Real.exp (-(z:ℝ)/q) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  simpa only [expBounds,he] using h

end BanicIntervals
end

section
namespace BanicIntervals.SeedReplay
open BanicIntervals

def strictNat {α : Type} (v:Nat) (k:Nat→α) : α :=
  match v with | 0 => k 0 | n+1 => k (n+1)
@[simp] theorem strictNat_spec {α:Type} (v:Nat) (k:Nat→α) : strictNat v k=k v := by
  cases v <;> rfl
def strictInt {α:Type} (v:Int) (k:Int→α) : α :=
  match v with
  | .ofNat n => strictNat n (fun p => k (.ofNat p))
  | .negSucc n => strictNat n (fun p => k (.negSucc p))
@[simp] theorem strictInt_spec {α:Type} (v:Int) (k:Int→α) : strictInt v k=k v := by
  cases v <;> simp [strictInt]

def strictB {α:Type} (v:Bounds) (k:Bounds→α) : α :=
  strictInt v.lo fun l => strictInt v.hi fun h => k ⟨l,h⟩
@[simp] theorem strictB_spec {α:Type} (v:Bounds) (k:Bounds→α) : strictB v k=k v := by
  cases v; simp [strictB]

def state (u:ℤ) (z q:ℕ) : Nat→Bounds×Bounds
  | 0 => (⟨u,u⟩,⟨0,0⟩)
  | n+1 => match state u z q n with
    | (mass,total) => strictB (scaleRound mass z ((n+1)*q)) fun next =>
      let v := signed n mass
      strictB ⟨total.lo + v.lo,total.hi+v.hi⟩ fun t => (next,t)

theorem state_spec (u:ℤ) (z q k:ℕ) :
    state u z q k =
      (iterateMass ⟨u,u⟩ z q k,signedSum (iterateMass ⟨u,u⟩ z q) k) := by
  induction k with
  | zero => simp [state,iterateMass,signedSum]
  | succ k ih =>
    rw [state,ih]
    simp [iterateMass,signedSum,Finset.sum_range_succ]

def fastSmall (u:ℤ) (z q:ℕ) : Bounds :=
  match state u z (4096*q) 96 with
  | (mass,total) => strictB ⟨total.lo,total.hi+mass.hi⟩ id

theorem fastSmall_eq (u:ℤ) (z q:ℕ) : fastSmall u z q=smallExp u z q := by
  rw [fastSmall,state_spec]
  simp only [strictB_spec,id]
  change Bounds.mk _ _=Bounds.mk _ _
  congr 1
  simp only [signedSum, show (97:ℕ)=96+1 from rfl, Finset.sum_range_succ]
  simp [signed, show Even (96:ℕ) from ⟨48,rfl⟩]

def fastSqu (u:ℤ) (b:Bounds) : Nat→Bounds
  | 0 => b
  | k+1 => match fastSqu u b k with
    | ⟨l,h⟩ => strictB (squareRound ⟨max 0 l,h⟩ u) id

theorem fastSqu_eq (u:ℤ) (b:Bounds) (k:Nat) : fastSqu u b k = positiveSquares u b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fastSqu,positiveSquares,ih]
    generalize positiveSquares u b k = v
    cases v; simp 

def fastExp (u:ℤ) (z q:ℕ) := fastSqu u (fastSmall u z q) 12

theorem fastExp_eq (u:ℤ) (z q:ℕ) : fastExp u z q=expBounds u z q := by
  rw [fastExp,fastSqu_eq,fastSmall_eq]; rfl

end BanicIntervals.SeedReplay
end

section
namespace BanicIntervals

def grid : ℕ := 2^30
def unit : ℤ := 2^384

structure Endpoint where
  highMass : Array ℤ
  centeredMeanLower : ℤ
  tieLower : ℤ
  absoluteMoment : Array Bounds

def endpoint (z : ℕ) : Endpoint := Id.run do
  let kmax := if z ≤ 16*grid then 64 else 2*((z+grid-1)/grid)+16
  let seed := expBounds unit z grid
  let mut low := seed.lo
  let mut high := seed.hi
  let mut masses := #[high]
  let mut moments : Array Bounds := #[]
  let mut cdfLo := 0
  let mut cdfHi := 0
  let mut same := 0
  let mut one := 0
  for k in [0:kmax+1] do
    cdfLo := cdfLo + low
    cdfHi := cdfHi + high
    let w : ℤ := k*grid - (z:ℤ)
    let a := (2*cdfLo-unit)*w
    let b := (2*cdfHi-unit)*w
    moments := moments.push ⟨(min a b + 2*z*low)/grid,roundUp (max a b + 2*z*high) grid⟩
    let next := scaleRound ⟨low,high⟩ z ((k+1)*grid)
    same := same + low^2
    one := one + low*next.lo
    low := next.lo
    high := next.hi
    masses := masses.push high
  same := (same+low^2)/unit
  one := one/unit
  return ⟨masses,2*z*(same+one)/grid,same,moments⟩

def profileCeiling (l r : ℕ) (left right : Endpoint) : ℤ := Id.run do
  let width := roundUp ((r-l:ℕ)*unit) grid
  let center := left.centeredMeanLower
  let mut total := 0
  for k in [0:left.absoluteMoment.size] do
    let g := left.absoluteMoment[k]?.getD ⟨0,0⟩
    let x := max (g.lo-center).natAbs (g.hi-center).natAbs + (width:ℤ)
    let mass := max (left.highMass[k]?.getD 0) (right.highMass[k]?.getD 0)
    total := total + mass*x^2
  let j := left.absoluteMoment.size
  if !(2*r*(j+1)^2 ≤ grid*(j+1)*j^2) then return 2*unit
  let deviation := (j:ℤ)*unit + roundUp (r*unit) grid + center
  total := total + 2*(right.highMass[j]?.getD 0)*deviation^2
  return 2*unit - (center^2*grid)/(r*unit) - (4*right.tieLower^2)/unit
      + roundUp (2*total*grid) (l*unit^2)

def threshold : ℤ := 105226*unit/100000

end BanicIntervals
end

section
namespace BanicIntervals

def sumBounds (b : ℕ → Bounds) (n : ℕ) : Bounds :=
  ⟨∑ k ∈ Finset.range n, (b k).lo, ∑ k ∈ Finset.range n, (b k).hi⟩

theorem sumBounds_sound {b : ℕ → Bounds} {u : ℤ} {f : ℕ → ℝ}
    (n : ℕ) (h : ∀ k, encloses (b k) u (f k)) :
    encloses (sumBounds b n) u (∑ k ∈ Finset.range n, f k) := by
  unfold encloses sumBounds
  dsimp only
  push_cast
  rw [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun k _ => (h k).1, Finset.sum_le_sum fun k _ => (h k).2⟩

def gBounds (k z q : ℕ) (u : ℤ) (cdf mass : Bounds) : Bounds :=
  let w : ℤ := (k : ℤ)*q-z
  let v := w*(2*cdf.lo-u)
  let v' := w*(2*cdf.hi-u)
  ⟨(min v v'+2*z*mass.lo)/q, roundUp (max v v'+2*z*mass.hi) q⟩

theorem gBounds_sound {k z q : ℕ} {u : ℤ} {cdf mass : Bounds} {F p : ℝ}
    (hq : 0 < q) (hF : encloses cdf u F) (hp : encloses mass u p) :
    encloses (gBounds k z q u cdf mass) u
      (((k:ℝ)-z/q)*(2*F-1) + 2*(z:ℝ)/q*p) := by
  let w : ℤ := (k:ℤ)*q-z
  let a : ℤ := w*(2*cdf.lo-u)
  let b : ℤ := w*(2*cdf.hi-u)
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hqz : (0:ℤ) < q := by exact_mod_cast hq
  have hz : (0:ℝ) ≤ 2*z := by positivity
  obtain ⟨fl,fu⟩ := hF
  obtain ⟨pl,pu⟩ := hp
  have hl : (2*cdf.lo-u : ℤ) ≤ (2*u*F-u : ℝ) := by push_cast; linarith
  have hr : (2*u*F-u : ℝ) ≤ (2*cdf.hi-u : ℤ) := by push_cast; linarith
  push_cast at hl hr
  have hh : (min a b:ℤ) ≤ (w:ℝ)*(2*u*F-u) ∧
      (w:ℝ)*(2*u*F-u) ≤ (max a b:ℤ) := by
    dsimp [a,b]
    push_cast
    rcases le_or_gt (0:ℝ) w with h | h
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl h),
        (mul_le_mul_of_nonneg_left hr h).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hr h.le),
        (mul_le_mul_of_nonpos_left hl h.le).trans (le_max_left _ _)⟩
  have zlo := mul_le_mul_of_nonneg_left pl hz
  have zhi := mul_le_mul_of_nonneg_left pu hz
  have hval : (u:ℝ)*(((k:ℝ)-z/q)*(2*F-1) + 2*(z:ℝ)/q*p) =
      ((w:ℝ)*(2*u*F-u)+2*(z:ℝ)*(u*p))/q := by
    dsimp [w]
    push_cast
    field_simp
    <;> ring
  change ((_ / (q:ℤ) : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((roundUp _ (q:ℤ)):ℝ)
  rw [hval]
  refine ⟨(le_div_iff₀ hq').2 ?_, (div_le_iff₀ hq').2 ?_⟩
  · have h := floor_product (min a b+2*z*mass.lo) hqz
    push_cast only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] at h
    exact h.trans (add_le_add hh.1 zlo)
  · have h := ceil_product (max a b+2*z*mass.hi) hqz
    push_cast only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] at h
    exact (add_le_add hh.2 zhi).trans h

end BanicIntervals
end

section
namespace OMA.OccupancyAbsoluteMoment

open ProbabilityTheory
open scoped NNReal

noncomputable def mass (t : ℝ≥0) (n : ℕ) : ℝ := (poissonMeasure t).real {n}

noncomputable def cumulative (t : ℝ≥0) (k : ℕ) : ℝ := ∑ n ∈ Finset.range (k+1), mass t n

theorem mass_one (t : ℝ≥0) : HasSum (mass t) 1 := by
  change HasSum (fun n : ℕ => (poissonMeasure t).real {n}) 1
  simpa only [poissonMeasure_real_singleton] using hasSum_one_poissonMeasure t

theorem recurrence (t : ℝ≥0) (n : ℕ) : (↑(n+1):ℝ) * mass t (n+1) = t * mass t n := by
  simp only [mass,poissonMeasure_real_singleton, pow_succ, Nat.factorial_succ, Nat.cast_mul]
  have hn : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
  have hnf : (n.factorial:ℝ) ≠ 0 := by positivity
  field_simp

theorem first_moment (t : ℝ≥0) : HasSum (fun n : ℕ => (n:ℝ)*mass t n) (t:ℝ) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero, recurrence]
  simpa only [mul_one] using (mass_one t).mul_left (t:ℝ)

theorem truncated_first (t : ℝ≥0) (k : ℕ) :
    ∑ n ∈ Finset.range (k+1), (n:ℝ)*mass t n = t * ∑ n ∈ Finset.range k, mass t n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (f := mass t), recurrence, mul_add, ih]

theorem abs_first (t : ℝ≥0) (k : ℕ) :
    HasSum (fun n : ℕ => mass t n * |(k:ℝ)-(n:ℝ)|)
      (((k:ℝ)-t)*(2*cumulative t k-1)+2*t*mass t k) := by
  let corr (n : ℕ) : ℝ := if n ∈ Finset.range (k+1) then 2*((k:ℝ)-(n:ℝ))*mass t n else 0
  have hc : HasSum corr (∑ n ∈ Finset.range (k+1), corr n) :=
    hasSum_sum_of_ne_finset_zero fun n hn => by simp only [corr, if_neg hn]
  have hsum : ∑ n ∈ Finset.range (k+1), corr n =
      2*((k:ℝ)*cumulative t k - t*(cumulative t k-mass t k)) := by
    calc
      _ = ∑ n ∈ Finset.range (k+1), 2*((k:ℝ)*mass t n-(n:ℝ)*mass t n) := by
        apply Finset.sum_congr rfl
        intro n hn
        simp only [corr, if_pos hn]; ring
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, truncated_first]
        simp [cumulative, Finset.sum_range_succ]
  have combined := ((first_moment t).sub ((mass_one t).mul_left (k:ℝ))).add hc
  convert! combined using 1
  · funext n
    by_cases hn : n ≤ k
    · have hx : (n:ℝ) ≤ (k:ℝ) := by exact_mod_cast hn
      simp only [corr, Finset.mem_range, Nat.lt_succ_iff, if_pos hn, abs_of_nonneg (sub_nonneg.mpr hx)]
      ring
    · have hx : (k:ℝ) ≤ (n:ℝ) := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hn))
      simp only [corr, Finset.mem_range, Nat.lt_succ_iff, if_neg hn, abs_of_nonpos (sub_nonpos.mpr hx)]
      ring
  · rw [hsum]
    ring

theorem abs_integral (t : ℝ≥0) (k : ℕ) :
    ∫ n : ℕ, |(k:ℝ)-(n:ℝ)| ∂(poissonMeasure t) =
      (((k:ℝ)-t)*(2*cumulative t k-1)+2*t*mass t k) := by
  rw [integral_poissonMeasure]
  simpa only [mass, poissonMeasure_real_singleton, smul_eq_mul]
    using (abs_first t k).tsum_eq

end OMA.OccupancyAbsoluteMoment
end

section
namespace BanicIntervals

open ProbabilityTheory OMA.OccupancyAbsoluteMoment
open scoped NNReal

noncomputable def rationalRate (z q : ℕ) : ℝ≥0 := (z:ℝ≥0) / q

def massAt (u : ℤ) (z q : ℕ) : ℕ → Bounds := iterateMass (expBounds u z q) z q

theorem massAt_sound {u : ℤ} {z q : ℕ} (hu : 0 < u) (hq : 0 < q) (hz : z ≤ 400*q) :
    ∀ k, encloses (massAt u z q k) u (mass (rationalRate z q) k) := by
  apply iterateMass_sound _ u z q hq
  · simpa [mass,poissonMeasure_real_singleton,rationalRate, neg_div] using expBounds_sound hu hq hz
  · intro k
    have h := recurrence (rationalRate z q) k
    simp [rationalRate] at h
    have hq' : (q:ℝ) ≠ 0 := by positivity
    dsimp [rationalRate]
    field_simp at h ⊢
    nlinarith only [h]

theorem gAt_sound {u : ℤ} {z q : ℕ} (hu : 0 < u) (hq : 0 < q) (hz : z ≤ 400*q) (k : ℕ) :
    encloses (gBounds k z q u (sumBounds (massAt u z q) (k+1)) (massAt u z q k)) u
      (∫ x : ℕ, |(k:ℝ)-(x:ℝ)| ∂poissonMeasure (rationalRate z q)) := by
  rw [abs_integral]
  have h := massAt_sound hu hq hz
  have hk := gBounds_sound (k := k) (z := z) hq (sumBounds_sound (k+1) h) (h k)
  simpa [cumulative,rationalRate,mul_div_assoc] using hk

end BanicIntervals
end

section
namespace BanicIntervals
private abbrev LoopState := ℤ × ℤ × Array ℤ × Array Bounds × ℤ × ℤ × ℤ × ℤ

def endpointLength (z : ℕ) := (if z ≤ 16*grid then 64 else 2*((z+grid-1)/grid)+16)+1

def endpointMass (z k : ℕ) : Bounds := massAt unit z grid k
def endpointMoment (z k : ℕ) : Bounds :=
  gBounds k z grid unit (sumBounds (endpointMass z) (k+1)) (endpointMass z k)

private def tabulate {α : Type} (f : ℕ → α) (n : ℕ) : Array α := Array.ofFn fun k : Fin n => f k
private theorem tabulate_next {α : Type} (f : ℕ → α) (n : ℕ) :
    tabulate f (n+1) = (tabulate f n).push (f n) := Array.ofFn_succ

private def initial (z : ℕ) : LoopState :=
  let b := expBounds unit z grid
  (b.lo,b.hi,#[b.hi],#[],0,0,0,0)

private def advance (z k : ℕ) (st : LoopState) : LoopState :=
  let ⟨lo,hi,ms,gs,cl,ch,sa,ne⟩ := st
  let ca := cl+lo
  let cb := ch+hi
  let w := (k:ℤ)*grid-z
  let a := (2*ca-unit)*w
  let b := (2*cb-unit)*w
  let g : Bounds := ⟨(min a b + 2*z*lo)/grid,roundUp (max a b + 2*z*hi) grid⟩
  let o := scaleRound ⟨lo,hi⟩ z (((k:ℤ)+1)*grid)
  (o.lo,o.hi,ms.push o.hi,gs.push g,ca,cb,sa+lo^2,ne+lo*o.lo)

private def finish (z : ℕ) (st : LoopState) : Endpoint :=
  let ⟨lo,_,ms,gs,_,_,sa,ne⟩ := st
  let same := (sa+lo^2)/unit
  ⟨ms,2*z*(same+ne/unit)/grid,same,gs⟩

def lowerSquareSum (z n : ℕ) : ℤ := ∑ k ∈ Finset.range n, (endpointMass z k).lo^2
def lowerProductSum (z n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, (endpointMass z k).lo*(endpointMass z (k+1)).lo

private def canonical (z n : ℕ) : LoopState :=
  let b := endpointMass z n
  let cdf := sumBounds (endpointMass z) n
  (b.lo,b.hi,tabulate (fun k => (endpointMass z k).hi) (n+1),
    tabulate (endpointMoment z) n,cdf.lo,cdf.hi,lowerSquareSum z n,lowerProductSum z n)

private theorem canonical_zero (z : ℕ) : canonical z 0 = initial z := by
  simp [canonical,initial,endpointMass,massAt,iterateMass,tabulate_next,tabulate,
    sumBounds,lowerSquareSum,lowerProductSum]
  rw [Array.ofFn_succ]; rfl

private theorem canonical_succ (z n : ℕ) : advance z n (canonical z n) = canonical z (n+1) := by
  have hn : endpointMass z (n+1) = scaleRound (endpointMass z n) z (((n:ℤ)+1)*grid) := by rfl
  have hg : endpointMoment z n =
       let cl := (sumBounds (endpointMass z) n).lo + (endpointMass z n).lo
       let ch := (sumBounds (endpointMass z) n).hi + (endpointMass z n).hi
       let w := (n:ℤ)*grid-z
       let a := (2*cl-unit)*w
       let b := (2*ch-unit)*w
       ⟨(min a b + 2*z*(endpointMass z n).lo)/grid,
           roundUp (max a b + 2*z*(endpointMass z n).hi) grid⟩ := by
    simp only [endpointMoment,gBounds,sumBounds,Finset.sum_range_succ,mul_comm ((n:ℤ)*grid-z)]
  have hm := tabulate_next (fun k => (endpointMass z k).hi) (n+1)
  have hgm := tabulate_next (endpointMoment z) n
  dsimp only [canonical,advance]
  rw [hm,hgm,hg,hn]
  simp [lowerProductSum,lowerSquareSum,sumBounds,Finset.sum_range_succ,hn]

private theorem foldCanonical (z n : ℕ) :
    (List.range n).foldl (fun st k => advance z k st) (initial z) = canonical z n := by
  induction n with
  | zero => exact (canonical_zero z).symm
  | succ n ih => simp [List.range_succ,List.foldl_append,ih,canonical_succ]

private theorem runCanonical (z n : ℕ) :
    (forIn [:n] (initial z) fun k st => (pure (ForInStep.yield (advance z k st)) : Id (ForInStep LoopState))) =
    canonical z n := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl]
  change List.foldl _ _ _ = _
  simpa [Std.Legacy.Range.size, ←List.range_eq_range'] using foldCanonical z n

theorem endpoint_exact (z : ℕ) : endpoint z = finish z (canonical z (endpointLength z)) := by
  change finish z (forIn (m:=Id) [:(endpointLength z)] (initial z) fun k st =>
    (pure (ForInStep.yield (advance z k st)):Id (ForInStep LoopState))) = _
  rw [runCanonical]

theorem endpoint_sizes (z : ℕ) :
    (endpoint z).highMass.size = endpointLength z+1 ∧
    (endpoint z).absoluteMoment.size = endpointLength z := by
  rw [endpoint_exact]
  simp [finish,canonical,tabulate]

private theorem tabulate_lookup {α : Type} (f : ℕ → α) {k n : ℕ} (hk : k < n) :
    (tabulate f n)[k]? = some (f k) := by
  let g : Fin n → α := fun i => f i
  have hc : k < (Array.ofFn g).size := by simpa only [Array.size_ofFn] using hk
  change (Array.ofFn g)[k]? = some (f k)
  rw [Array.getElem?_eq_getElem hc]
  exact congrArg some (Array.getElem_ofFn (f:=g) hc)

theorem endpoint_mass_lookup {z k : ℕ} (hk : k ≤ endpointLength z) :
    (endpoint z).highMass[k]? = some (endpointMass z k).hi := by
  rw [endpoint_exact]
  exact tabulate_lookup (fun i => (endpointMass z i).hi) (Nat.lt_succ_of_le hk)

theorem endpoint_moment_lookup {z k : ℕ} (hk : k < endpointLength z) :
    (endpoint z).absoluteMoment[k]? = some (endpointMoment z k) := by
  rw [endpoint_exact]
  exact tabulate_lookup (endpointMoment z) hk

theorem endpoint_floors (z : ℕ) :
    (endpoint z).tieLower = lowerSquareSum z (endpointLength z+1)/unit ∧
    (endpoint z).centeredMeanLower = 2*z*(lowerSquareSum z (endpointLength z+1)/unit +
      lowerProductSum z (endpointLength z)/unit)/grid := by
  rw [endpoint_exact]
  simp [finish,canonical,lowerSquareSum,Finset.sum_range_succ]

open OMA.OccupancyAbsoluteMoment ProbabilityTheory

theorem endpoint_mass_upper {z k : ℕ} (hz : z ≤ 400*grid) (hk : k ≤ endpointLength z) :
    (unit:ℝ)*mass (rationalRate z grid) k ≤ ((endpoint z).highMass[k]?.getD 0 : ℝ) := by
  rw [endpoint_mass_lookup hk]
  exact (massAt_sound (by norm_num [unit]) (by norm_num [grid]) hz k).2

theorem endpoint_moment_encloses {z k : ℕ} (hz : z ≤ 400*grid) (hk : k < endpointLength z) :
    encloses ((endpoint z).absoluteMoment[k]?.getD ⟨0,0⟩) unit
      (∫ x : ℕ, |(k:ℝ)-(x:ℝ)| ∂(poissonMeasure (rationalRate z grid))) := by
  rw [endpoint_moment_lookup hk]
  exact gAt_sound (by norm_num [unit]) (by norm_num [grid]) hz k

theorem endpoint_mass_lower_nonneg (z k : ℕ) : 0 ≤ (endpointMass z k).lo := by
  induction k with
  | zero =>
    change 0 ≤ _^2 / unit
    exact Int.ediv_nonneg (sq_nonneg _) (by norm_num [unit])
  | succ k ih =>
    change 0 ≤ (endpointMass z k).lo*z/(((k:ℤ)+1)*grid)
    exact Int.ediv_nonneg (mul_nonneg ih (by positivity)) (by positivity [grid])

end BanicIntervals
end

section
namespace BanicIntervals.LowReplay
open SeedReplay
abbrev State := ℤ × ℤ × Array ℤ × Array Bounds × ℤ × ℤ × ℤ × ℤ

def start (b : Bounds) : State := (b.lo,b.hi,#[b.hi],#[],0,0,0,0)

def step (z k : ℕ) (st : State) : State :=
  let ⟨lo,hi,ms,gs,cl,ch,sa,ne⟩ := st
  let ca := cl+lo
  let cb := ch+hi
  let w := (k:ℤ)*grid-z
  let a := (2*ca-unit)*w
  let b := (2*cb-unit)*w
  let g : Bounds := ⟨(min a b + 2*z*lo)/grid,roundUp (max a b + 2*z*hi) grid⟩
  let o := scaleRound ⟨lo,hi⟩ z (((k:ℤ)+1)*grid)
  (o.lo,o.hi,ms.push o.hi,gs.push g,ca,cb,sa+lo^2,ne+lo*o.lo)

def finish (z : ℕ) (st : State) : Endpoint :=
  let ⟨lo,_,ms,gs,_,_,sa,ne⟩ := st
  let same := (sa+lo^2)/unit
  ⟨ms,2*z*(same+ne/unit)/grid,same,gs⟩

def stepC {α : Type} (z k : ℕ) (st : State) (cont : State → α) : α :=
  let ⟨lo,hi,ms,gs,cl,ch,sa,ne⟩ := st
  strictInt (cl+lo) fun ca => strictInt (ch+hi) fun cb =>
  strictInt ((k:ℤ)*grid-z) fun w =>
  strictInt ((2*ca-unit)*w) fun a => strictInt ((2*cb-unit)*w) fun b =>
  strictB ⟨(min a b + 2*z*lo)/grid,roundUp (max a b + 2*z*hi) grid⟩ fun g =>
  strictB (scaleRound ⟨lo,hi⟩ z (((k:ℤ)+1)*grid)) fun o =>
  strictInt (sa+lo^2) fun s => strictInt (ne+lo*o.lo) fun n =>
  cont (o.lo,o.hi,ms.push o.hi,gs.push g,ca,cb,s,n)

theorem stepC_eq {α : Type} (z k : ℕ) (st : State) (cont : State → α) :
    stepC z k st cont = cont (step z k st) := by
  rcases st with ⟨lo,hi,ms,gs,cl,ch,sa,ne⟩
  simp [stepC,step]

def rows {α : Type} (z : ℕ) : ℕ → ℕ → State → (State → α) → α
  | 0,_,st,cont => cont st
  | n+1,k,st,cont => stepC z k st (fun s => rows z n (k+1) s cont)

theorem rows_eq {α : Type} (z n k : ℕ) (s : State) (cont : State → α) :
    rows z n k s cont = cont ((List.range' k n).foldl (fun acc i => step z i acc) s) := by
  induction n generalizing k s with
  | zero => rfl
  | succ n ih => rw [rows,stepC_eq,List.range'_succ]; exact ih _ _

def epC {α : Type} (z : ℕ) (cont : Endpoint → α) : α :=
  strictB (fastExp unit z grid) fun e =>
  rows z (endpointLength z) 0 (start e) (fun s => cont (finish z s))

private theorem forIn_to_list {β : Type} (n : ℕ) (st : β) (f : ℕ → β → β) :
    (forIn (m:=Id) [:n] st (fun i v => pure (ForInStep.yield (f i v)))) =
       (List.range' 0 n).foldl (fun s k => f k s) st := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl]
  change (List.range' _ _ _).foldl _ _ = _
  simp [Std.Legacy.Range.size]

theorem epC_eq {α : Type} (z : ℕ) (cont : Endpoint → α) : epC z cont = cont (endpoint z) := by
  rw [epC,strictB_spec,fastExp_eq,rows_eq]
  change cont (finish z _) = cont (finish z (forIn (m:=Id) [:(endpointLength z)] (start (expBounds unit z grid))
    (fun k st => (pure (ForInStep.yield (step z k st)):Id (ForInStep State)))))
  rw [forIn_to_list]

def score (l r : ℕ) : ℤ := epC l (fun a => epC r (fun b => profileCeiling l r a b))
theorem score_eq (l r : ℕ) : score l r = profileCeiling l r (endpoint l) (endpoint r) := by
  simp only [score,epC_eq]

end BanicIntervals.LowReplay
end

section
namespace BanicIntervals

end BanicIntervals
end

section
namespace BanicIntervals

def smallKnot (i : ℕ) := max (grid/64) (i*grid)
end BanicIntervals
end

section
namespace BanicIntervals

private theorem selfLengthBound (z : ℕ) : 2*z+grid ≤ endpointLength z*grid := by
  have hg : 0 < grid := by norm_num [grid]
  unfold endpointLength
  split_ifs with h
  · omega
  · have hm := Nat.mod_lt (z+grid-1) hg
    have hd := Nat.mod_add_div (z+grid-1) grid
    have hceil : z ≤ grid*((z+grid-1)/grid) := by omega
    nlinarith only [hceil, Nat.zero_le grid]

theorem endpoint_geometry {l r : ℕ} (hc : (r ≤ 16*grid ∧ l ≤ r) ∨ r=l) :
    let K := (endpoint l).absoluteMoment.size
    0 < K ∧ K ≤ (endpoint r).absoluteMoment.size ∧
    2*r*(K+1)^2 ≤ grid*(K+1)*K^2 ∧ r ≤ K*grid := by
  rw [(endpoint_sizes l).2,(endpoint_sizes r).2]
  let K := endpointLength l
  have hK : 0 < K := by unfold K endpointLength; split_ifs <;> omega
  have hg : 0 < grid := by norm_num [grid]
  have h : 2*r+grid ≤ K*grid ∧ K ≤ endpointLength r := by
    rcases hc with h | h
    · have hl := h.2.trans h.1
      simp only [K,endpointLength,if_pos hl,if_pos h.1]
      omega
    · subst r
      exact ⟨selfLengthBound l,le_rfl⟩
  refine ⟨hK,h.2,?_,by change r ≤ K*grid; omega⟩
  have hd := Nat.mul_le_mul_right (K+1) h.1
  have he : 2*r*(K+1) ≤ grid*K^2 := by nlinarith only [hd,Nat.zero_le grid]
  have hf := Nat.mul_le_mul_right (K+1) he
  convert hf using 1 <;> ring

end BanicIntervals
end

section
namespace OMA.OccupancyScores

open ProbabilityTheory
open scoped NNReal

theorem poisson_factorial_moments (u : ℝ≥0) (k : ℕ) :
    HasSum (fun n : ℕ => (poissonMeasure u).real {n} * n.descFactorial k) ((u:ℝ)^k) := by
  let f (n : ℕ) := (poissonMeasure u).real {n} * (n.descFactorial k : ℝ)
  change HasSum f _
  have sum_head : ∑ j ∈ Finset.range k, f j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [f, Nat.descFactorial_of_lt (Finset.mem_range.mp hj)]
  have shift (n : ℕ) : f (n+k) = (u:ℝ)^k * (Real.exp (-u) * (u:ℝ)^n / n.factorial) := by
    have key : n.factorial * (n+k).descFactorial k = (n+k).factorial := by
      simpa using (Nat.factorial_mul_descFactorial (show k ≤ n+k by omega))
    have key' : (n.factorial:ℝ) * ((n+k).descFactorial k:ℝ) = ((n+k).factorial:ℝ) := by exact_mod_cast key
    dsimp only [f]
    rw [poissonMeasure_real_singleton, pow_add]
    have hn : (n.factorial:ℝ) ≠ 0 := by positivity
    have hk : ((n+k).factorial:ℝ) ≠ 0 := by positivity
    field_simp
    rw [← key']
    ring
  rw [← hasSum_nat_add_iff' k, sum_head, sub_zero]
  simpa only [shift, mul_one] using (hasSum_one_poissonMeasure u).mul_left ((u:ℝ)^k)

private theorem first_poly (u : ℝ) (n : ℕ) :
    ((n:ℝ)-u)^2 =
      (n.descFactorial 2:ℝ) + (1-2*u)*(n.descFactorial 1:ℝ)
        + u^2*(n.descFactorial 0:ℝ) := by
  cases n with
  | zero => simp [Nat.descFactorial]
  | succ n => simp [Nat.descFactorial]; ring

private theorem second_poly (u : ℝ) (n : ℕ) :
    (((n:ℝ)-u)^2-n)^2 =
      (n.descFactorial 4:ℝ) + (4-4*u)*(n.descFactorial 3:ℝ)
      + (6*u^2-8*u+2)*(n.descFactorial 2:ℝ)
      + (-4*u^3+4*u^2)*(n.descFactorial 1:ℝ) + u^4*(n.descFactorial 0:ℝ) := by
  rcases n with _ | _ | _ | _ | n
  all_goals simp [Nat.descFactorial] <;> ring

theorem poisson_centered_second_moment (u : ℝ≥0) :
    HasSum (fun n : ℕ => (poissonMeasure u).real {n} * ((n:ℝ)-(u:ℝ))^2) (u:ℝ) := by
  have h := ((poisson_factorial_moments u 2).add
    ((poisson_factorial_moments u 1).mul_left (1-2*(u:ℝ)))).add
    ((poisson_factorial_moments u 0).mul_left ((u:ℝ)^2))
  convert! h using 1
  · funext n
    rw [first_poly]
    ring
  · ring

theorem poisson_second_score_numerator_moment (u : ℝ≥0) :
    HasSum (fun n : ℕ => (poissonMeasure u).real {n} *
      (((n:ℝ)-(u:ℝ))^2-(n:ℝ))^2) (2*(u:ℝ)^2) := by
  have h := ((((poisson_factorial_moments u 4).add
    ((poisson_factorial_moments u 3).mul_left (4-4*(u:ℝ)))).add
    ((poisson_factorial_moments u 2).mul_left (6*(u:ℝ)^2-8*(u:ℝ)+2))).add
    ((poisson_factorial_moments u 1).mul_left (-4*(u:ℝ)^3+4*(u:ℝ)^2))).add
    ((poisson_factorial_moments u 0).mul_left ((u:ℝ)^4))
  convert! h using 1
  · funext n
    rw [second_poly]
    ring
  · ring

end OMA.OccupancyScores

namespace OMA.JointPoisson

open MeasureTheory ProbabilityTheory
open scoped NNReal

abbrev Counts (r : ℕ) := Fin r → ℕ

noncomputable def law (r : ℕ) (u : ℝ≥0) : Measure (Counts r) :=
  Measure.pi (fun _ : Fin r => poissonMeasure u)

instance (r : ℕ) (t : ℝ≥0) : IsProbabilityMeasure (law r t) := by unfold law; infer_instance

def total {r : ℕ} (x : Counts r) : ℕ := ∑ i, x i

noncomputable def coefficient {r : ℕ} (x : Counts r) : ℝ :=
  ∏ i, ((x i).factorial : ℝ)⁻¹

noncomputable def prob {r : ℕ} (x : Counts r) (t : ℝ) : ℝ :=
  coefficient x * Real.exp (-(r:ℝ)*t) * t^(total x)

theorem coefficient_nonneg {r : ℕ} (x : Counts r) : 0 ≤ coefficient x :=
  Finset.prod_nonneg fun _ _ => by positivity

theorem law_atom (r : ℕ) (t : ℝ≥0) (x : Counts r) :
    (law r t).real {x} = prob x t := by
  classical
  rw [law, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  simp only [← measureReal_def, poissonMeasure_real_singleton, div_eq_mul_inv,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum, prob, coefficient, total]
  rw [← Real.exp_nat_mul]
  ring_nf

theorem summable_atoms (r : ℕ) (t : ℝ≥0) : Summable (fun x : Counts r => prob x t) := by
  simp_rw [← law_atom]
  change Summable fun x : Counts r => ((law r t) {x}).toReal
  apply ENNReal.summable_toReal
  rw [← measure_iUnion (fun _ _ hij => Set.disjoint_singleton.mpr hij)
    (fun x : Counts r => measurableSet_singleton x)]
  apply measure_ne_top

theorem summable_powers (r : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    Summable (fun x : Counts r => coefficient x * b^(total x)) := by
  have h := (summable_atoms r ⟨b,hb⟩).mul_left (Real.exp ((r:ℝ)*b))
  convert! h using 1
  funext x
  change coefficient x * b^(total x) = Real.exp ((r:ℝ)*b) * (coefficient x * Real.exp (-(r:ℝ)*b) * b^(total x))
  rw [show -(r:ℝ)*b = -((r:ℝ)*b) by ring, Real.exp_neg]
  field_simp

theorem nat_plus_one_le_exp (n : ℕ) : (n:ℝ)+1 ≤ (2:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ]
    have hn : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    linarith

theorem summable_polynomial_powers (r d : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    Summable (fun x : Counts r => coefficient x * ((total x:ℝ)+1)^d * b^(total x)) := by
  apply Summable.of_nonneg_of_le
  · intro x
    exact mul_nonneg (mul_nonneg (coefficient_nonneg x) (by positivity)) (pow_nonneg hb _)
  · intro x
    have h := pow_le_pow_left₀ (show 0 ≤ ((total x:ℝ)+1) by positivity) (nat_plus_one_le_exp _) d
    calc
      _ ≤ coefficient x * ((2:ℝ)^total x)^d * b^total x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (coefficient_nonneg x)) (pow_nonneg hb _)
      _ = coefficient x * (2^d*b)^total x := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]; ring
  · exact summable_powers r (mul_nonneg (by positivity) hb)

noncomputable def mass (c r : ℝ) (s : ℕ) (t : ℝ) : ℝ :=
  c * Real.exp (-r*t) * t^s

noncomputable def score₁ (r : ℝ) (s : ℕ) (t : ℝ) : ℝ := (s:ℝ)/t - r

noncomputable def score₂ (r : ℝ) (s : ℕ) (t : ℝ) : ℝ :=
  (((s:ℝ)-r*t)^2-s) / t^2

theorem mass_deriv (c r : ℝ) (s : ℕ) (t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (mass c r s) (mass c r s t * score₁ r s t) t := by
  have h := (((hasDerivAt_id' t).const_mul (-r)).exp.const_mul c).mul
    ((hasDerivAt_id' t).pow s)
  convert! h using 1
  simp only [mass, score₁, Pi.pow_apply, Pi.mul_apply, mul_one]
  cases s with
  | zero => simp <;> ring
  | succ k =>
    simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
    field_simp
    ring

theorem score₁_deriv (r : ℝ) (s : ℕ) (t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (score₁ r s) (-(s:ℝ)/t^2) t := by
  convert! ((hasDerivAt_const t (s:ℝ)).div (hasDerivAt_id' t) ht).sub_const r using 1
  ring

theorem mass_deriv₂ (c r : ℝ) (s : ℕ) (t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (fun u => mass c r s u * score₁ r s u)
      (mass c r s t * score₂ r s t) t := by
  convert! (mass_deriv c r s t ht).mul (score₁_deriv r s t ht) using 1
  try dsimp [score₁,score₂]
  field_simp
  ring

variable {r : ℕ}

noncomputable def major (M b : ℝ) (d : ℕ) (x : Counts r) : ℝ :=
  M*(coefficient x * ((total x:ℝ)+1)^d * b^(total x))

private theorem major_summable (M : ℝ) (d : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    Summable (major (r := r) M b d) :=
  (summable_polynomial_powers r d hb).mul_left M

private theorem weighted_bound {f : Counts r → ℝ} {a b t A : ℝ} (d : ℕ)
    (ha : 0 < a) (ht : t ∈ Set.Ioo a b)
    (hf : ∀ x, |f x| ≤ A*((total x:ℝ)+1)^d) (x : Counts r) :
    |f x * prob x t| ≤ major A b d x := by
  obtain ⟨hta,htb⟩ := ht
  have ht0 := ha.trans hta
  have he : Real.exp (-(r:ℝ)*t) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) ht0.le]
  have hp : 0 ≤ prob x t :=
    mul_nonneg (mul_nonneg (coefficient_nonneg x) (Real.exp_pos _).le) (pow_nonneg ht0.le _)
  rw [abs_mul,abs_of_nonneg hp]
  have hb : prob x t ≤ coefficient x * b^(total x) := by
    unfold prob
    calc
      _ ≤ (coefficient x * 1) * b^(total x) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left he (coefficient_nonneg x))
          (pow_le_pow_left₀ ht0.le htb.le _) (pow_nonneg ht0.le _)
        simpa using coefficient_nonneg x
      _ = _ := by ring
  calc
    _ ≤ (A * ((total x:ℝ)+1)^d) * (coefficient x * b^(total x)) :=
      mul_le_mul (hf x) hb hp ((abs_nonneg _).trans (hf x))
    _ = _ := by dsimp [major]; ring

private theorem score_bound (r n : ℕ) {a b t : ℝ} (ha : 0 < a) (ht : t ∈ Set.Ioo a b) :
    |score₁ r n t| ≤ ((r:ℝ)+1/a)*((n:ℝ)+1) := by
  have ht0 := ha.trans ht.1
  have hn : 0 ≤ (n:ℝ) := by positivity
  have hr : 0 ≤ (r:ℝ) := by positivity
  calc
    _ ≤ |(n:ℝ)/t| + |(r:ℝ)| := abs_sub _ _
    _ ≤ (n:ℝ)/a + r := by
      rw [abs_of_nonneg (div_nonneg hn ht0.le),abs_of_nonneg hr]
      exact add_le_add (div_le_div_of_nonneg_left hn ha ht.1.le) le_rfl
    _ ≤ _ := by
      rw [div_eq_mul_inv,one_div]
      nlinarith [mul_nonneg hr hn,inv_nonneg.mpr ha.le]

private theorem score_two_bound (r n : ℕ) {a b t : ℝ} (ha : 0 < a) (ht : t ∈ Set.Ioo a b) :
    |score₂ r n t| ≤ (((r:ℝ)+1/a)^2+1/a^2)*((n:ℝ)+1)^2 := by
  have ht0 := ha.trans ht.1
  have hn : 0 ≤ (n:ℝ) := by positivity
  have hr : 0 ≤ (r:ℝ) := by positivity
  have heq : score₂ r n t = (score₁ r n t)^2-(n:ℝ)/t^2 := by
    dsimp [score₁,score₂]; field_simp [ht0.ne']
  have hsq : (score₁ r n t)^2 ≤ (((r:ℝ)+1/a)*((n:ℝ)+1))^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (score_bound r n ha ht) 2
  have hfra : (n:ℝ)/t^2 ≤ (n:ℝ)/a^2 :=
    div_le_div_of_nonneg_left hn (by positivity) (pow_le_pow_left₀ ha.le ht.1.le 2)
  rw [heq]
  calc
    _ ≤ |(score₁ r n t)^2|+|(n:ℝ)/t^2| := abs_sub _ _
    _ ≤ (((r:ℝ)+1/a)*((n:ℝ)+1))^2+(n:ℝ)/a^2 := by
      rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg (div_nonneg hn (sq_nonneg t))]
      linarith
    _ ≤ (((r:ℝ)+1/a)*((n:ℝ)+1))^2+((n:ℝ)+1)^2/a^2 := by
      gcongr
      nlinarith [sq_nonneg (n:ℝ)]
    _ = _ := by ring

private theorem weight_score_bound {f : Counts r → ℝ} {a b t A C : ℝ} (d k : ℕ)
    (ha : 0 < a) (ht : t ∈ Set.Ioo a b) (hC : 0 ≤ C)
    (hf : ∀ x, |f x| ≤ A*((total x:ℝ)+1)^d) (x : Counts r) {v : ℝ}
    (hv : |v| ≤ C*((total x:ℝ)+1)^k) :
    |f x * (prob x t * v)| ≤ major (A*C) b (d+k) x := by
  rw [← mul_assoc,abs_mul]
  calc
    _ ≤ major A b d x * (C*((total x:ℝ)+1)^k) :=
      mul_le_mul (weighted_bound d ha ht hf x) hv (abs_nonneg _) ((abs_nonneg _).trans (weighted_bound d ha ht hf x))
    _ = _ := by dsimp [major]; rw [pow_add]; ring

noncomputable def testMean (f : Counts r → ℝ) (t : ℝ) : ℝ := ∑' x, f x * prob x t

noncomputable def testFirst (f : Counts r → ℝ) (t : ℝ) : ℝ :=
  ∑' x, f x * (prob x t * score₁ r (total x) t)

noncomputable def testSecond (f : Counts r → ℝ) (t : ℝ) : ℝ :=
  ∑' x, f x * (prob x t * score₂ r (total x) t)

theorem deriv_testMean {f : Counts r → ℝ} (d : ℕ) (A t : ℝ) (ht : 0 < t)
    (hf : ∀ x, |f x| ≤ A*((total x:ℝ)+1)^d) :
    HasDerivAt (testMean f) (testFirst f t) t ∧
      HasDerivAt (testFirst f) (testSecond f t) t := by
  let a := t/2
  let b := t+1
  have ha : 0 < a := by dsimp [a]; linarith
  have htb : t ∈ Set.Ioo a b := by constructor <;> dsimp [a,b] <;> linarith
  have hb := (ha.trans htb.1).trans htb.2
  let C := (r:ℝ)+1/a
  let D := C^2+1/a^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have h₁ (x : Counts r) (y : ℝ) (hy : y ∈ Set.Ioo a b) :
      ‖f x * (prob x y * score₁ r (total x) y)‖ ≤ major (A*C) b (d+1) x := by
    apply weight_score_bound d 1 ha hy hC hf
    simpa only [pow_one] using score_bound r (total x) ha hy
  have h₂ (x : Counts r) (y : ℝ) (hy : y ∈ Set.Ioo a b) :
      ‖f x * (prob x y * score₂ r (total x) y)‖ ≤ major (A*D) b (d+2) x := by
    exact weight_score_bound d 2 ha hy hD hf x (score_two_bound r (total x) ha hy)
  constructor
  · apply hasDerivAt_tsum_of_isPreconnected (major_summable (A*C) (d+1) hb.le)
      isOpen_Ioo isPreconnected_Ioo _ h₁ htb _ htb
    · intro x y hy
      exact (mass_deriv (coefficient x) r (total x) y (ha.trans hy.1).ne').const_mul (f x)
    · exact (major_summable A d hb.le).of_norm_bounded (weighted_bound d ha htb hf)
  · apply hasDerivAt_tsum_of_isPreconnected (major_summable (A*D) (d+2) hb.le)
      isOpen_Ioo isPreconnected_Ioo _ h₂ htb _ htb
    · intro x y hy
      exact (mass_deriv₂ (coefficient x) r (total x) y (ha.trans hy.1).ne').const_mul (f x)
    · exact (major_summable (A*C) (d+1) hb.le).of_norm_bounded (fun x => h₁ x t htb)

theorem integral_eq_testMean (u : ℝ≥0) (f : Counts r → ℝ) :
    (∫ x, f x ∂(law r u)) = testMean f u := by
  classical
  calc
    _ = ∫ x, f x ∂(Measure.sum (fun y : Counts r => (law r u) {y} • Measure.dirac y)) := by
      rw [Measure.sum_smul_dirac]
    _ = ∑' x : Counts r, ((law r u) {x}).toReal • f x :=
      integral_sum_dirac (fun x => measure_ne_top _ _)
    _ = testMean f u := by
      unfold testMean
      apply tsum_congr
      intro x
      rw [← measureReal_def, law_atom, smul_eq_mul, mul_comm]

private theorem poisson_zero_atom : poissonMeasure 0 = Measure.dirac 0 := by
  apply Measure.ext_of_singleton
  intro x
  cases x with
  | zero => simp [poissonMeasure_singleton]
  | succ x => simp [poissonMeasure_singleton]

theorem total_hasLaw (r : ℕ) (u : ℝ≥0) :
    HasLaw (total (r := r)) (poissonMeasure (r*u)) (law r u) := by
  classical
  let X : Fin r → Counts r → ℕ := fun i x => x i
  have indep : iIndepFun X (law r u) :=
    iIndepFun_pi (μ := fun _ : Fin r => poissonMeasure u) (X := fun _ => id) (fun _ => aemeasurable_id)
  have eval (i : Fin r) : HasLaw (X i) (poissonMeasure u) (law r u) :=
    ⟨(measurable_pi_apply i).aemeasurable,(measurePreserving_eval (fun _ : Fin r => poissonMeasure u) i).map_eq⟩
  have hs (a : Finset (Fin r)) :
      HasLaw (∑ i ∈ a, X i) (poissonMeasure (a.card*u)) (law r u) := by
    induction a using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul, poisson_zero_atom]
      refine ⟨measurable_const.aemeasurable,?_⟩
      change (law r u).map (fun _ => 0) = _
      simp [Measure.map_const]
    | @insert i a hi ih =>
      have hi' := (indep.indepFun_finsetSum_of_notMem (fun j => measurable_pi_apply j) hi).symm
      have h := hi'.hasLaw_add_poissonMeasure (eval i) ih
      simpa [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, add_mul, add_comm] using h
  have hx : (∑ i, X i) = total := by
    funext x
    simp [Finset.sum_apply, total, X]
  simpa only [hx, Finset.card_univ, Fintype.card_fin] using hs Finset.univ

theorem derivative_integrals (u : ℝ≥0) (f : Counts r → ℝ) :
    testFirst f u = ∫ x, f x * score₁ r (total x) u ∂(law r u) ∧
    testSecond f u = ∫ x, f x * score₂ r (total x) u ∂(law r u) := by
  constructor <;> rw [integral_eq_testMean] <;> simp only [testFirst, testSecond, testMean] <;>
    apply tsum_congr <;> intro x <;> ring

theorem score_sq_integrals (r : ℕ) (u : ℝ≥0) (hu : 0 < (u:ℝ)) :
    (∫ x, (score₁ r (total x) u)^2 ∂(law r u)) = (r:ℝ)/u ∧
    (∫ x, (score₂ r (total x) u)^2 ∂(law r u)) = 2*((r:ℝ)/u)^2 := by
  have h₁ := (OMA.OccupancyScores.poisson_centered_second_moment (r*u)).tsum_eq
  have h₂ := (OMA.OccupancyScores.poisson_second_score_numerator_moment (r*u)).tsum_eq
  simp only [NNReal.coe_mul, NNReal.coe_natCast] at h₁ h₂
  have push (g : ℕ → ℝ) :
      (∫ x, g (total x) ∂(law r u)) = ∫ n, g n ∂(poissonMeasure (r*u)) :=
    (total_hasLaw r u).integral_comp (f:=g) (Measurable.of_discrete.aestronglyMeasurable)
  have std₁ : (∫ x, ((total x:ℝ)-(r:ℝ)*u)^2 ∂(law r u)) = (r:ℝ)*u := by
    rw [push (fun n => ((n:ℝ)-(r:ℝ)*u)^2), integral_poissonMeasure]
    simpa only [smul_eq_mul, poissonMeasure_real_singleton, NNReal.coe_mul, NNReal.coe_natCast] using h₁
  have std₂ : (∫ x, (((total x:ℝ)-(r:ℝ)*u)^2-(total x:ℝ))^2 ∂(law r u)) = 2*((r:ℝ)*u)^2 := by
    rw [push (fun n => (((n:ℝ)-(r:ℝ)*u)^2-(n:ℝ))^2), integral_poissonMeasure]
    simpa only [smul_eq_mul, poissonMeasure_real_singleton, NNReal.coe_mul, NNReal.coe_natCast] using h₂
  have alg (n : ℕ) : (score₁ r n u)^2 = ((n:ℝ)-(r:ℝ)*u)^2/u^2 := by
    unfold score₁
    field_simp
  constructor
  · simp_rw [alg]
    rw [integral_div, std₁]
    field_simp
  · simp_rw [score₂, div_pow]
    rw [integral_div, std₂]
    field_simp
    <;> ring

theorem integrable_polygrowth {f : Counts r → ℝ} (u : ℝ≥0) (hu : 0 < (u:ℝ))
    (d : ℕ) (A : ℝ) (hf : ∀ x, |f x| ≤ A*((total x:ℝ)+1)^d) :
    Integrable f (law r u) := by
  classical
  let a := (u:ℝ)/2
  let b := (u:ℝ)+1
  have ha : 0 < a := by dsimp [a]; linarith
  have ht : (u:ℝ) ∈ Set.Ioo a b := by constructor <;> dsimp [a,b] <;> linarith
  have hb := (ha.trans ht.1).trans ht.2
  rw [← Measure.sum_smul_dirac (μ := law r u)]
  apply integrable_sum_dirac (fun x => measure_ne_top _ _)
  apply (major_summable (r:=r) A d hb.le).of_norm_bounded
  intro x
  rw [← measureReal_def, law_atom]
  have hp : 0 ≤ prob x (u:ℝ) := by
    unfold prob
    exact mul_nonneg (mul_nonneg (coefficient_nonneg x) (Real.exp_pos _).le) (pow_nonneg hu.le _)
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp, abs_abs, mul_comm] using
    weighted_bound d ha ht hf x

theorem memLp_two_polygrowth {f : Counts r → ℝ} (u : ℝ≥0) (hu : 0 < (u:ℝ))
    (d : ℕ) (A : ℝ) (hf : ∀ x, |f x| ≤ A*((total x:ℝ)+1)^d) :
    MemLp f 2 (law r u) := by
  apply (memLp_two_iff_integrable_sq (measurable_of_countable f).aestronglyMeasurable).mpr
  apply integrable_polygrowth u hu (d*2) (A^2)
  intro x
  simpa only [abs_of_nonneg (sq_nonneg (f x)), mul_pow, ← pow_mul, sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) (hf x) 2

private theorem cauchy {μ : Measure (Counts r)} {f g : Counts r → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x*g x ∂μ| ≤ Real.sqrt (∫ x, f x^2 ∂μ) * Real.sqrt (∫ x, g x^2 ∂μ) := by
  have e : ENNReal.ofReal (2:ℝ) = 2 := by norm_num
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (e ▸ hf) (e ▸ hg)
  calc
    _ ≤ ∫ x, ‖f x*g x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ _ := by
      simpa only [norm_mul, Real.norm_eq_abs,
        Real.rpow_two, sq_abs, Real.sqrt_eq_rpow] using h

theorem derivative_norm_bounds {f : Counts r → ℝ} (u : ℝ≥0) (hu : 0 < (u:ℝ))
    (d : ℕ) (A : ℝ) (hf : ∀ x, |f x| ≤ A*((total x:ℝ)+1)^d) :
    |testFirst f u| ≤ Real.sqrt (∫ x, f x^2 ∂(law r u)) * Real.sqrt ((r:ℝ)/u) ∧
    |testSecond f u| ≤ Real.sqrt (∫ x, f x^2 ∂(law r u)) * Real.sqrt (2*((r:ℝ)/u)^2) := by
  let a := (u:ℝ)/2
  let b := (u:ℝ)+1
  have ha : 0 < a := by dsimp [a]; linarith
  have ht : (u:ℝ) ∈ Set.Ioo a b := by constructor <;> dsimp [a,b] <;> linarith
  have hl := memLp_two_polygrowth u hu d A hf
  have h₁ := memLp_two_polygrowth (r:=r) (f:=fun x => score₁ r (total x) u) u hu 1 ((r:ℝ)+1/a)
    (fun x => by simpa using score_bound r (total x) ha ht)
  have h₂ := memLp_two_polygrowth (r:=r) (f:=fun x => score₂ r (total x) u) u hu 2
    (((r:ℝ)+1/a)^2+1/a^2) (fun x => score_two_bound r (total x) ha ht)
  rw [(derivative_integrals u f).1, (derivative_integrals u f).2,
    ← (score_sq_integrals r u hu).2, ← (score_sq_integrals r u hu).1]
  exact ⟨cauchy hl h₁, cauchy hl h₂⟩

end OMA.JointPoisson
end

section
namespace OMA.JointPoisson

open MeasureTheory ProbabilityTheory
open scoped NNReal

private noncomputable def raw (k : ℕ) (v : ℝ) : ℝ :=
  match k with
  | 0 => 1
  | 1 => v
  | 2 => v^2+v
  | 3 => v^3+3*v^2+v
  | 4 => v^4+6*v^3+7*v^2+v
  | _ => 0

private theorem raw_sum (u : ℝ≥0) (k : ℕ) (hk : k ≤ 4) :
    HasSum (fun n : ℕ => (poissonMeasure u).real {n} * (n:ℝ)^k) (raw k u) := by
  have h := OMA.OccupancyScores.poisson_factorial_moments u
  interval_cases k
  · simpa [raw,Nat.descFactorial] using h 0
  · simpa [raw,Nat.descFactorial] using h 1
  · convert! (h 2).add (h 1) using 1
    · funext n; rcases n with _|n <;> simp [Nat.descFactorial] <;> ring
    · simp [raw]
  · convert! ((h 3).add ((h 2).mul_left 3)).add (h 1) using 1
    · funext n; rcases n with _|_|n <;> simp [Nat.descFactorial] <;> ring
    · simp [raw]
  · convert! (((h 4).add ((h 3).mul_left 6)).add ((h 2).mul_left 7)).add (h 1) using 1
    · funext n; rcases n with _|_|_|n <;> simp [Nat.descFactorial] <;> ring
    · simp [raw]

private theorem eval_pow_integral {r : ℕ} (u : ℝ≥0) (i : Fin r) (k : ℕ) (hk : k ≤ 4) :
    (∫ x, (x i : ℝ)^k ∂(law r u)) = raw k u := by
  have eval : HasLaw (fun x : Counts r => x i) (poissonMeasure u) (law r u) :=
    ⟨(measurable_pi_apply i).aemeasurable,(measurePreserving_eval (fun _ : Fin r => poissonMeasure u) i).map_eq⟩
  calc
    _ = ∫ n : ℕ, (n : ℝ)^k ∂(poissonMeasure u) :=
      eval.integral_comp (f:=fun (n : ℕ) => (n:ℝ)^k) (Measurable.of_discrete.aestronglyMeasurable)
    _ = _ := by
      rw [integral_poissonMeasure]
      simpa only [smul_eq_mul, poissonMeasure_real_singleton] using (raw_sum u k hk).tsum_eq

private theorem eval_le_total {r : ℕ} (x : Counts r) (i : Fin r) : (x i : ℝ) ≤ (total x:ℝ) := by
  exact_mod_cast Finset.single_le_sum (f := x) (fun j _ => Nat.zero_le (x j)) (Finset.mem_univ i)

private theorem mixed_bound {r : ℕ} (i j : Fin r) (x : Counts r) (a b : ℕ) :
    |(x i : ℝ)^a * (x j : ℝ)^b| ≤ 1*((total x:ℝ)+1)^(a+b) := by
  rw [abs_of_nonneg (by positivity),one_mul,pow_add]
  apply mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [eval_le_total x i]) _)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [eval_le_total x j]) _) <;> positivity

private theorem mixed_integral {r : ℕ} (u : ℝ≥0) {i j : Fin r} (hij : i ≠ j)
    (a b : ℕ) (ha : a ≤ 4) (hb : b ≤ 4) :
    (∫ x, (x i : ℝ)^a * (x j : ℝ)^b ∂(law r u)) = raw a u * raw b u := by
  let X : Fin r → Counts r → ℕ := fun z x => x z
  have hi : iIndepFun X (law r u) :=
    iIndepFun_pi (μ := fun _ : Fin r => poissonMeasure u) (X := fun _ => id) (fun _ => aemeasurable_id)
  have h := (hi.indepFun hij).integral_fun_comp_mul_comp (f:=fun n:ℕ => (n:ℝ)^a)
    (g:=fun n:ℕ => (n:ℝ)^b) (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
    (Measurable.of_discrete.aestronglyMeasurable) (Measurable.of_discrete.aestronglyMeasurable)
  simpa only [X, eval_pow_integral u i a ha, eval_pow_integral u j b hb] using h

private theorem difference_power {r : ℕ} (u : ℝ≥0) (hu : 0 < (u:ℝ)) {i j : Fin r} (hij : i ≠ j)
    (k : ℕ) (hk : k ≤ 4) :
    (∫ x, ((x i : ℝ)-(x j : ℝ))^k ∂(law r u)) =
    ∑ a ∈ Finset.range (k+1), ((-1:ℝ)^(a+k)*(k.choose a:ℝ))*(raw a u * raw (k-a) u) := by
  let C : ℕ → ℝ := fun a => (-1:ℝ)^(a+k)*(k.choose a:ℝ)
  let H : ℕ → Counts r → ℝ := fun a x => (x i:ℝ)^a * (x j:ℝ)^(k-a)
  have hx (x : Counts r) : ((x i:ℝ)-(x j:ℝ))^k = ∑ a ∈ Finset.range (k+1), C a*H a x := by
    rw [sub_pow]; apply Finset.sum_congr rfl
    intro a _
    dsimp [H,C]
    ring
  simp_rw [hx]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [integral_const_mul, show (∫ x, H a x ∂law r u) = _ from
      mixed_integral u hij a (k-a) (by have := Finset.mem_range.mp ha; omega) (by omega)]
  · intro a _
    exact (integrable_polygrowth u hu (a+(k-a)) 1 (mixed_bound i j · a (k-a))).const_mul (C a)

theorem difference_moments {r : ℕ} (u : ℝ≥0) (hu : 0 < (u:ℝ)) {i j : Fin r} (hij : i ≠ j) :
    (∫ x, ((x i : ℝ)-(x j : ℝ))^2 ∂(law r u)) = 2*(u:ℝ) ∧
    (∫ x, ((x i : ℝ)-(x j : ℝ))^4 ∂(law r u)) = 2*(u:ℝ)+12*(u:ℝ)^2 := by
  constructor
  · rw [difference_power u hu hij 2 (by decide)]
    norm_num [Finset.sum_range_succ, raw, Nat.choose] <;> ring
  · rw [difference_power u hu hij 4 (by decide)]
    norm_num [Finset.sum_range_succ, raw, Nat.choose] <;> ring

end OMA.JointPoisson
end

section
namespace OMA.JointPoisson
open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable def edge {r : ℕ} (i j : Fin r) (x : Counts r) : ℝ := |(x i:ℝ)-(x j:ℝ)|

noncomputable def edgePair {r : ℕ} (i j k l : Fin r) (x : Counts r) : ℝ := edge i j x * edge k l x

private theorem edge_le {r : ℕ} (i j : Fin r) (x : Counts r) : edge i j x ≤ (total x:ℝ)+1 := by
  have h (k : Fin r) : (x k : ℝ) ≤ (total x:ℝ) := by
    exact_mod_cast Finset.single_le_sum (f := x) (fun w _ => Nat.zero_le (x w)) (Finset.mem_univ k)
  apply abs_le.mpr
  constructor <;> linarith [h i,h j,Nat.cast_nonneg (α:=ℝ) (x i),Nat.cast_nonneg (α:=ℝ) (x j)]

theorem pair_bound {r : ℕ} (i j k l : Fin r) (x : Counts r) :
    |edgePair i j k l x| ≤ 1*((total x:ℝ)+1)^2 := by
  unfold edgePair
  rw [abs_mul, abs_of_nonneg (show 0 ≤ edge i j x from abs_nonneg _),
    abs_of_nonneg (show 0 ≤ edge k l x from abs_nonneg _),one_mul,sq]
  exact mul_le_mul (edge_le i j x) (edge_le k l x) (abs_nonneg _) (by positivity)

private theorem edge_pow_int {r : ℕ} (u : ℝ≥0) (hu : 0 < (u:ℝ)) (i j : Fin r) (n : ℕ) :
    Integrable (fun x => (edge i j x)^n) (law r u) := by
  apply integrable_polygrowth u hu n 1
  intro x
  rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) _),one_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (edge_le i j x) _

private theorem pair_pow_int {r : ℕ} (u : ℝ≥0) (hu : 0 < (u:ℝ)) (i j k l : Fin r) (n : ℕ) :
    Integrable (fun x => (edgePair i j k l x)^n) (law r u) := by
  apply integrable_polygrowth u hu (2*n) 1
  intro x
  simpa only [one_mul, ← pow_mul, abs_pow] using
    pow_le_pow_left₀ (abs_nonneg _) (pair_bound i j k l x) n

theorem edge_integrals {r : ℕ} (u : ℝ≥0) (hu : 0 < (u:ℝ)) {i j : Fin r} (hij : i ≠ j) :
    (∫ x, edge i j x^2 ∂law r u) = 2*(u:ℝ) ∧
    (∫ x, edge i j x^4 ∂law r u) = 2*(u:ℝ)+12*(u:ℝ)^2 := by
  have fourth (z : ℝ) : |z|^4=z^4 := by calc
    _ = (|z|^2)^2 := by ring
    _ = _ := by rw [sq_abs]; ring
  simpa only [edge,sq_abs,fourth] using difference_moments u hu hij

theorem pair_moment_bounds {r : ℕ} (u : ℝ≥0) (hu : 0 < (u:ℝ))
    {i j k l : Fin r} (hij : i ≠ j) (hkl : k ≠ l) :
    |testMean (edgePair i j k l) u| ≤ 2*(u:ℝ) ∧
    (∫ x, (edgePair i j k l x)^2 ∂law r u) ≤ 2*(u:ℝ)+12*(u:ℝ)^2 := by
  let H := edgePair i j k l
  have dom (n : ℕ) :
      2 * (∫ x, (H x)^n ∂law r u) ≤
        (∫ x, edge i j x^(2*n) ∂law r u) + (∫ x, edge k l x^(2*n) ∂law r u) := by
    rw [← integral_const_mul, ← integral_add (edge_pow_int u hu i j _) (edge_pow_int u hu k l _)]
    apply integral_mono ((pair_pow_int u hu i j k l n).const_mul 2)
      ((edge_pow_int u hu i j _).add (edge_pow_int u hu k l _))
    intro x
    dsimp [H,edgePair]
    rw [mul_pow, Nat.mul_comm 2 n, pow_mul, pow_mul]
    nlinarith [sq_nonneg ((edge i j x)^n-(edge k l x)^n)]
  have h₁ := dom 1
  have h₂ := dom 2
  norm_num only [Nat.reduceMul, pow_one, (edge_integrals u hu hij).1, (edge_integrals u hu hkl).1] at h₁
  norm_num only [Nat.reduceMul, (edge_integrals u hu hij).2, (edge_integrals u hu hkl).2] at h₂
  have hpos : 0 ≤ ∫ x, H x ∂law r u := integral_nonneg (fun x => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  change |testMean H u| ≤ _ ∧ _ ≤ _
  rw [← integral_eq_testMean, abs_of_nonneg hpos]
  exact ⟨by linarith, by dsimp [H] at h₂; linarith⟩

theorem pair_score_bounds {r : ℕ} (hr : r ≤ 4) (u : ℝ≥0) (hu : 1 ≤ (u:ℝ))
    {i j k l : Fin r} (hij : i ≠ j) (hkl : k ≠ l) :
    |testMean (edgePair i j k l) u| ≤ 2*(u:ℝ) ∧
    |testFirst (edgePair i j k l) u| ≤ 8*Real.sqrt (u:ℝ) ∧
    |testSecond (edgePair i j k l) u| ≤ 16*Real.sqrt 2 := by
  have hu' : 0 < (u:ℝ) := by linarith
  have hr' : (r:ℝ) ≤ 4 := by exact_mod_cast hr
  have hs := derivative_norm_bounds (f:=edgePair i j k l) u hu' 2 1 (pair_bound i j k l)
  have h := pair_moment_bounds u hu' hij hkl
  have hsum :
      Real.sqrt (∫ x, edgePair i j k l x^2 ∂law r u) ≤ 4*(u:ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by nlinarith [h.2,mul_nonneg hu'.le (sub_nonneg.mpr hu)]⟩
  have hd : Real.sqrt ((r:ℝ)/u) ≤ 2/Real.sqrt u := by
    rw [Real.sqrt_div (Nat.cast_nonneg _)]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
  have hd₂ : Real.sqrt (2*((r:ℝ)/u)^2) ≤ Real.sqrt 2 * (4/u) := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_sq (div_nonneg (Nat.cast_nonneg _) hu'.le)]
    gcongr
  refine ⟨h.1, hs.1.trans ?_, hs.2.trans ?_⟩
  · apply (mul_le_mul hsum hd (Real.sqrt_nonneg _) (by positivity)).trans
    have ht := Real.sq_sqrt hu'.le
    field_simp [Real.sqrt_ne_zero'.mpr hu']
    nlinarith
  · apply (mul_le_mul hsum hd₂ (Real.sqrt_nonneg _) (by positivity)).trans
    field_simp
    <;> norm_num

end OMA.JointPoisson
end

section
namespace OMA.OccupancyCurvature

end OMA.OccupancyCurvature
end

section
namespace OMA.OccupancyInterpolation

open Set

theorem cell_upper {f f₁ f₂ : ℝ → ℝ} {a b x M : ℝ}
    (hx : x ∈ Icc a b) (hM : 0 ≤ M) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f₁ t) t)
    (hdd : ∀ t ∈ Ioo a b, HasDerivAt f₁ (f₂ t) t)
    (hcurv : ∀ t ∈ Ioo a b, -M ≤ f₂ t) :
    f x ≤ max (f a) (f b) + M * (b-a)^2 / 8 := by
  let p (t : ℝ) := M / 2 * (t-a) * (t-b)
  let p₁ (t : ℝ) := M / 2 * ((t-b)+(t-a))
  have hp (t : ℝ) : HasDerivAt p (p₁ t) t := by
    convert! (((hasDerivAt_id t).sub_const a).const_mul (M/2)).mul
      ((hasDerivAt_id t).sub_const b) using 1 <;> (try simp [p₁, id]) <;> ring
  have hp₁ (t : ℝ) : HasDerivAt p₁ M t := by
    convert! (((hasDerivAt_id t).sub_const b).add
      ((hasDerivAt_id t).sub_const a)).const_mul (M/2) using 1 <;> (try simp [p₁, id]) <;> ring
  have cv : ConvexOn ℝ (Icc a b) (fun t => f t + p t) := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f' := fun t => f₁ t + p₁ t)
      (f'' := fun t => f₂ t + M) (convex_Icc a b)
    · exact hc.add (fun t _ => (hp t).continuousAt.continuousWithinAt)
    · intro t ht
      exact ((hd t (by simpa using ht)).add (hp t)).hasDerivWithinAt
    · intro t ht
      exact ((hdd t (by simpa using ht)).add (hp₁ t)).hasDerivWithinAt
    · intro t ht
      have := hcurv t (by simpa using ht)
      linarith
  have hab := hx.1.trans hx.2
  have h := cv.le_max_of_mem_Icc (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hx
  simp only [p, sub_self, mul_zero, zero_mul, add_zero] at h
  nlinarith [mul_nonneg hM (sq_nonneg (2*x-a-b))]

end OMA.OccupancyInterpolation
end

section
namespace OMA.JointPoisson
open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable def incident : Counts 3 → ℝ := edgePair 0 1 0 2
noncomputable def separate : Counts 4 → ℝ := edgePair 0 1 2 3
noncomputable def contacts (x : Counts 4) : ℝ := if x 0 = x 1 ∧ x 2 = x 3 then 1 else 0

private theorem contacts_unit (x : Counts 4) : |contacts x| ≤ 1 := by
  unfold contacts; split <;> norm_num

private theorem contacts_poly (x : Counts 4) : |contacts x| ≤ 1*((total x:ℝ)+1)^0 := by
  simpa using contacts_unit x

noncomputable def quotM {r : ℕ} (f : Counts r → ℝ) (t : ℝ) : ℝ := testMean f t/t
noncomputable def quotD {r : ℕ} (f : Counts r → ℝ) (t : ℝ) : ℝ := testFirst f t/t - testMean f t/t^2
noncomputable def quotDD {r : ℕ} (f : Counts r → ℝ) (t : ℝ) : ℝ :=
  testSecond f t/t - 2*testFirst f t/t^2 + 2*testMean f t/t^3

private theorem quot_deriv {r : ℕ} {f : Counts r → ℝ} (A : ℝ) (d : ℕ)
    (hf : ∀ x, |f x| ≤ A*((total x:ℝ)+1)^d) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (quotM f) (quotD f t) t ∧ HasDerivAt (quotD f) (quotDD f t) t := by
  have h := deriv_testMean d A t ht hf
  have id' := hasDerivAt_id t
  constructor
  · convert! h.1.div id' ht.ne' using 1
    dsimp [quotD]
    field_simp <;> ring
  · convert! (h.2.div id' ht.ne').sub (h.1.div (id'.pow 2) (pow_ne_zero 2 ht.ne')) using 1
    dsimp [quotDD]
    field_simp <;> ring

noncomputable def occupancyProfile (t : ℝ) :=
  2 + 2*quotM incident t - 3*quotM separate t - 4*testMean contacts t
noncomputable def occupancyProfileD (t : ℝ) :=
  2*quotD incident t - 3*quotD separate t - 4*testFirst contacts t
noncomputable def occupancyProfileDD (t : ℝ) :=
  2*quotDD incident t - 3*quotDD separate t - 4*testSecond contacts t

theorem profile_deriv (t : ℝ) (ht : 0 < t) :
    HasDerivAt occupancyProfile (occupancyProfileD t) t ∧ HasDerivAt occupancyProfileD (occupancyProfileDD t) t := by
  have h₃ := quot_deriv (f:=incident) 1 2 (pair_bound 0 1 0 2) t ht
  have h₄ := quot_deriv (f:=separate) 1 2 (pair_bound 0 1 2 3) t ht
  have hA := deriv_testMean 0 1 t ht contacts_poly
  constructor
  · exact (((h₃.1.const_mul 2).const_add 2).sub (h₄.1.const_mul 3)).sub (hA.1.const_mul 4)
  · exact ((h₃.2.const_mul 2).sub (h₄.2.const_mul 3)).sub (hA.2.const_mul 4)

end OMA.JointPoisson
end

section
namespace OMA.JointPoisson

open MeasureTheory ProbabilityTheory
open scoped NNReal

private theorem evalLaw {r : ℕ} (u : ℝ≥0) (i : Fin r) :
    HasLaw (fun x : Counts r => x i) (poissonMeasure u) (law r u) :=
  ⟨(measurable_pi_apply i).aemeasurable,(measurePreserving_eval (fun _ : Fin r => poissonMeasure u) i).map_eq⟩

private theorem eval_indep {r : ℕ} (u : ℝ≥0) :
    iIndepFun (fun (i:Fin r) (x:Counts r) => x i) (law r u) :=
  iIndepFun_pi (μ := fun _ : Fin r => poissonMeasure u) (X := fun _ => id) (fun _ => aemeasurable_id)

private theorem evalPair {r : ℕ} (u : ℝ≥0) {i j : Fin r} (hij : i ≠ j) :
    HasLaw (fun x : Counts r => (x i,x j)) ((poissonMeasure u).prod (poissonMeasure u)) (law r u) :=
  ((eval_indep u).indepFun hij).hasLaw_prod (evalLaw u i) (evalLaw u j)

noncomputable def oneEdge (p : ℕ×ℕ) : ℝ := |(p.1:ℝ)-p.2|
noncomputable def oneTie (p : ℕ×ℕ) : ℝ := if p.1 = p.2 then 1 else 0
noncomputable def meanEdge (u : ℝ≥0) : ℝ := ∫ x, oneEdge x ∂ (poissonMeasure u).prod (poissonMeasure u)
noncomputable def meanTie (u : ℝ≥0) : ℝ := ∫ x, oneTie x ∂ (poissonMeasure u).prod (poissonMeasure u)
noncomputable def centeredEdge (u : ℝ≥0) (n : ℕ) : ℝ := ∫ k, |(n:ℝ)-(k:ℝ)| ∂poissonMeasure u

private theorem split_four (u : ℝ≥0) (f : ℕ×ℕ → ℝ) :
    (∫ x : Counts 4, f (x 0,x 1)*f (x 2,x 3) ∂law 4 u) =
    (∫ z, f z ∂(poissonMeasure u).prod (poissonMeasure u))^2 := by
  have h := (eval_indep (r:=4) u).indepFun_prodMk_prodMk (fun i => measurable_pi_apply i)
    0 1 2 3 (by decide) (by decide) (by decide) (by decide)
  have h' := h.integral_fun_comp_mul_comp (f:=f) (g:=f)
    (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable (measurable_of_countable _).aestronglyMeasurable
  have push {i j : Fin 4} (hij : i ≠ j) :
      (∫ x : Counts 4, f (x i,x j) ∂law 4 u) = _ :=
    (evalPair u hij).integral_comp (f:=f) (measurable_of_countable _).aestronglyMeasurable
  simpa only [push (i:=0) (j:=1) (by decide), push (i:=2) (j:=3) (by decide), sq] using h'

theorem four_expectations (u : ℝ≥0) :
    testMean separate u = (meanEdge u)^2 ∧ testMean contacts u = (meanTie u)^2 := by
  constructor
  · rw [← integral_eq_testMean]; exact split_four u oneEdge
  · rw [← integral_eq_testMean]
    have eqf (x : Counts 4) : contacts x = oneTie (x 0,x 1)*oneTie (x 2,x 3) := by
      by_cases h₁ : x 0 = x 1 <;> by_cases h₂ : x 2 = x 3 <;> simp [contacts,oneTie,h₁,h₂]
    simpa only [eqf,meanTie] using split_four u oneTie

private theorem split_three (u : ℝ≥0) (hu : 0 < (u:ℝ)) :
    testMean incident u = ∫ n, centeredEdge u n ^ 2 ∂poissonMeasure u ∧
    MemLp (centeredEdge u) 2 (poissonMeasure u) := by
  let ψ := fun (x : Counts 3) => (x 0,(x 1,x 2))
  let H := fun (z : ℕ×(ℕ×ℕ)) => |(z.1:ℝ)-z.2.1| * |(z.1:ℝ)-z.2.2|
  let μ := poissonMeasure u
  have source := (eval_indep (r:=3) u).indepFun_prodMk (fun i => measurable_pi_apply i)
    1 2 0 (by decide) (by decide)
  have joint : HasLaw ψ (μ.prod (μ.prod μ)) (law 3 u) :=
    source.symm.hasLaw_prod (evalLaw u 0) (evalPair u (by decide : (1:Fin 3) ≠ 2))
  have hf : Integrable H (μ.prod (μ.prod μ)) := by
    rw [← joint.map_eq,integrable_map_measure (measurable_of_countable _).aestronglyMeasurable joint.aemeasurable]
    exact integrable_polygrowth u hu 2 1 (pair_bound 0 1 0 2)
  have factor (n : ℕ) : (∫ z, H (n,z) ∂μ.prod μ) = centeredEdge u n ^ 2 := by
    simpa only [H,centeredEdge,μ,sq] using integral_prod_mul (μ:=μ) (ν:=μ)
      (fun k : ℕ => |(n:ℝ)-(k:ℝ)|) (fun k : ℕ => |(n:ℝ)-(k:ℝ)|)
  constructor
  · rw [← integral_eq_testMean]
    calc
      _ = ∫ z, H z ∂μ.prod (μ.prod μ) := joint.integral_comp (f:=H) (measurable_of_countable _).aestronglyMeasurable
      _ = _ := by rw [integral_prod H hf]; simp_rw [factor]; rfl
  · apply (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr
    simpa only [factor] using hf.integral_prod_left

theorem meanEdge_tower (u : ℝ≥0) (hu : 0 < (u:ℝ)) :
    meanEdge u = ∫ n, centeredEdge u n ∂poissonMeasure u := by
  have h := evalPair u (by decide : (0:Fin 2) ≠ 1)
  have hf : Integrable oneEdge ((poissonMeasure u).prod (poissonMeasure u)) := by
    rw [← h.map_eq,integrable_map_measure (measurable_of_countable _).aestronglyMeasurable h.aemeasurable]
    apply integrable_polygrowth u hu 1 1
    intro x
    have e (i : Fin 2) : (x i : ℝ) ≤ (total x:ℝ) := by
      exact_mod_cast Finset.single_le_sum (f:=x) (fun j _ => Nat.zero_le (x j)) (Finset.mem_univ i)
    simp only [Function.comp_apply,oneEdge,abs_abs,pow_one,one_mul]
    apply abs_le.mpr
    constructor <;> linarith [e 0,e 1, Nat.cast_nonneg (α:=ℝ) (x 0),Nat.cast_nonneg (α:=ℝ) (x 1)]
  exact integral_prod oneEdge hf

theorem profile_variance_form (u : ℝ≥0) (hu : 0 < (u:ℝ)) :
    occupancyProfile u = 2-(meanEdge u)^2/u-4*(meanTie u)^2
      +2*variance (centeredEdge u) (poissonMeasure u)/u := by
  obtain ⟨inc, hl⟩ := split_three u hu
  have v := variance_eq_sub hl
  simp only [Pi.pow_apply, ← meanEdge_tower u hu, ← inc] at v
  simp only [occupancyProfile,quotM,(four_expectations u).1,(four_expectations u).2,v]
  ring

end OMA.JointPoisson
end

section
namespace OMA.SkellamEdge

open MeasureTheory Set Filter Real
open scoped Topology Interval

noncomputable def phi (t x : ℝ) := Real.exp (-2*t*(1-Real.cos x))
noncomputable def avg (f : ℝ → ℝ) : ℝ := (∫ x : ℝ in -Real.pi..Real.pi, f x)/(2*Real.pi)
noncomputable def p0 (t : ℝ) : ℝ := avg (phi t)
noncomputable def p1 (t : ℝ) : ℝ := avg (fun x => Real.cos x * phi t x)
noncomputable def w (t : ℝ) : ℝ := p0 t + p1 t
noncomputable def bracket (t : ℝ) : ℝ := 2-(4*t*(w t)^2 + 2*(p0 t)^2)

theorem phi_le_one {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : phi t x ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have hx : 0 ≤ 1-Real.cos x := sub_nonneg.mpr (Real.cos_le_one _)
  nlinarith [mul_nonneg ht hx]

theorem phi_t_deriv (t x : ℝ) :
    HasDerivAt (fun s => phi s x) (-2*(1-Real.cos x)*phi t x) t := by
  have h := (((hasDerivAt_id t).const_mul (-2)).mul_const (1-Real.cos x)).exp
  convert! h using 1 <;> simp [phi] <;> ring

theorem avg_weight_deriv (f : ℝ → ℝ) (hf : Continuous f) (B : ℝ) (hfB : ∀ x, |f x| ≤ B)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => avg (fun x => f x*phi s x))
      (avg (fun x => f x * (-2*(1-Real.cos x)*phi t x))) t := by
  let F (s x : ℝ) := f x * phi s x
  let G (s x : ℝ) := f x * (-2*(1-Real.cos x)*phi s x)
  have hF (s : ℝ) : Continuous (F s) := by unfold F phi; fun_prop
  have hG (s : ℝ) : Continuous (G s) := by unfold G phi; fun_prop
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume) (a := -Real.pi) (b := Real.pi) (F := F) (F' := G)
    (s := Ioi (0:ℝ)) (bound := fun _ => 4*B) (Ioi_mem_nhds ht)
    (Filter.Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    ((hF t).intervalIntegrable _ _) (hG t).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x _ s hs => by
      have hpos := Real.exp_pos (-2*s*(1-Real.cos x))
      have hu := phi_le_one (le_of_lt hs) x
      have hw := Real.cos_le_one x
      have hl := Real.neg_one_le_cos x
      have hk : 0 ≤ 1-Real.cos x := by linarith
      simp only [G,Real.norm_eq_abs, abs_mul, abs_of_nonneg hk,
        abs_of_nonneg (show 0 ≤ phi s x from le_of_lt hpos)]
      norm_num
      nlinarith [hfB x, abs_nonneg (f x),mul_nonneg (abs_nonneg (f x)) hk,
        mul_nonneg (abs_nonneg (f x)) (show 0 ≤ 1+Real.cos x by linarith),
        mul_nonneg (mul_nonneg (abs_nonneg (f x)) hk) (sub_nonneg.mpr hu)]))
    (intervalIntegrable_const) (Filter.Eventually.of_forall fun x _ s _ =>
      (phi_t_deriv s x).const_mul (f x))
  exact h.2.div_const _

theorem avg_sum (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    avg (fun x => f x+g x) = avg f + avg g := by
  simp only [avg, intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),add_div]

theorem avg_scale (c : ℝ) (f : ℝ → ℝ) : avg (fun x => c*f x) = c*avg f := by
  unfold avg
  rw [intervalIntegral.integral_const_mul]
  ring

theorem p0_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt p0 (2*(p1 t-p0 t)) t := by
  have h := avg_weight_deriv (fun _ => (1:ℝ)) continuous_const 1 (by simp) ht
  simp only [one_mul] at h
  change HasDerivAt p0 _ t at h
  apply h.congr_deriv
  have hs (x : ℝ) : -2*(1-Real.cos x)*phi t x =
      2*(Real.cos x*phi t x)+ (-2)*phi t x := by ring
  simp_rw [hs]
  rw [avg_sum _ _ (by unfold phi;fun_prop) (by unfold phi;fun_prop), avg_scale,avg_scale]
  unfold p0 p1
  ring

theorem w_as_avg (t : ℝ) :
    w t = avg (fun x => (1+Real.cos x)*phi t x) := by
  simp_rw [add_mul, one_mul]
  rw [avg_sum _ _ (by unfold phi; fun_prop) (by unfold phi;fun_prop)]
  rfl

theorem ibp (t : ℝ) : 2*t*avg (fun x => (Real.sin x)^2*phi t x) = p1 t := by
  let integrand (x : ℝ) := Real.cos x * phi t x + (-2*t)*((Real.sin x)^2*phi t x)
  have deriv (x : ℝ) : HasDerivAt (fun x => Real.sin x*phi t x) (integrand x) x := by
    have dphi := ((((Real.hasDerivAt_cos x).const_sub 1).const_mul (-2*t))).exp
    convert! (Real.hasDerivAt_sin x).mul dphi using 1 <;> simp [integrand,phi] <;> ring
  have hc : Continuous integrand := by unfold integrand phi;fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (_ : x ∈ Set.uIcc (-Real.pi) Real.pi) => deriv x) (hc.intervalIntegrable _ _)
  simp [Real.sin_pi] at h
  have hz : avg integrand = 0 := by simp [avg, h]
  unfold integrand at hz
  rw [avg_sum _ _ (by unfold phi;fun_prop) (by unfold phi;fun_prop),avg_scale] at hz
  dsimp only [p1]
  linarith

theorem w_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt w (-2*avg (fun x => (Real.sin x)^2*phi t x)) t := by
  have hw := avg_weight_deriv (fun x => 1+Real.cos x) (by fun_prop) 2
    (fun x => by rw [abs_of_nonneg (by linarith [Real.neg_one_le_cos x])]; linarith [Real.cos_le_one x]) ht
  simp_rw [←w_as_avg] at hw
  apply hw.congr_deriv
  have h (x : ℝ) : (1+Real.cos x)*(-2*(1-Real.cos x)*phi t x) =
    -2*((Real.sin x)^2*phi t x) := by
    rw [Real.sin_sq];ring
  simp_rw [h]
  exact avg_scale _ _

theorem bracket_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt bracket (4*(p0 t - p1 t)^2) t := by
  have h := ((((hasDerivAt_id t).const_mul 4).mul ((w_deriv ht).pow 2)).add
    (((p0_deriv ht).pow 2).const_mul 2))
  apply (h.const_sub 2).congr_deriv
  dsimp
  have hi := ibp t
  unfold w
  linear_combination (8*(p0 t+p1 t))*hi

theorem bracket_mono : MonotoneOn bracket (Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · exact fun t ht => (bracket_deriv ht).continuousAt.continuousWithinAt
  · exact fun t ht => (bracket_deriv (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have hv : 0 < t := interior_subset ht
    rw [(bracket_deriv hv).deriv]
    positivity

end OMA.SkellamEdge
end

section
namespace OMA.SkellamEdge

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Interval Topology

noncomputable abbrev pairLaw (r : ℝ≥0) := (poissonMeasure r).prod (poissonMeasure r)
def diff (a : ℕ × ℕ) : ℤ := (a.1:ℤ) - a.2
noncomputable def freq (j : ℤ) (x : ℝ) (a : ℕ × ℕ) : ℝ := ((diff a-j : ℤ):ℝ)*x
noncomputable def eic (x : ℝ) : ℂ := Complex.exp ((x : ℂ)*Complex.I)

lemma char_single (r : ℝ≥0) (x : ℝ) :
    (∫ k : ℕ, eic (x*(k:ℝ)) ∂poissonMeasure r) = Complex.exp ((r:ℂ)*(eic x-1)) := by
  have h := charFun_map_cast_poissonMeasure r x
  rw [charFun_apply_real,integral_map .of_discrete (by fun_prop)] at h
  simpa [eic] using h

lemma char_pair (r : ℝ≥0) (j : ℤ) (x : ℝ) :
    (∫ a, eic (freq j x a) ∂pairLaw r) = eic (-((j:ℝ)*x)) * ((phi r x : ℝ):ℂ) := by
  have h (a : ℕ × ℕ) : eic (freq j x a) =
      eic (-((j:ℝ)*x)) * (eic (x*(a.1:ℝ)) * eic ((-x)*(a.2:ℝ))) := by
    unfold eic freq diff
    rw [←Complex.exp_add,←Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [h]
  rw [integral_const_mul,pairLaw, integral_prod_mul (fun n : ℕ => eic (x*(n:ℝ))) (fun n : ℕ => eic ((-x)*(n:ℝ))), char_single, char_single,←Complex.exp_add]
  congr 1
  rw [phi,Complex.ofReal_exp]
  congr 1
  simp only [eic,Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg]
  push_cast
  ring

lemma cos_pair (r : ℝ≥0) (j : ℤ) (x : ℝ) :
    (∫ a, Real.cos (freq j x a) ∂pairLaw r) = Real.cos ((j:ℝ)*x) * phi r x := by
  have hi : Integrable (fun a => eic (freq j x a)) (pairLaw r) := by
    apply Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1
    filter_upwards with a
    simp [eic]
  have hh := integral_re hi
  change (∫ a, (eic (freq j x a)).re ∂pairLaw r) = (∫ a, eic (freq j x a) ∂pairLaw r).re at hh
  rw [char_pair] at hh
  have hre (y : ℝ) : (eic y).re = Real.cos y := Complex.exp_ofReal_mul_I_re y
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hre, Real.cos_neg] using hh

lemma avg_orthogonal (k : ℤ) :
    (∫ x : ℝ in -Real.pi..Real.pi, Real.cos ((k:ℝ)*x)) =
      if k = 0 then 2*Real.pi else 0 := by
  split_ifs with hk
  · simp [hk];ring
  have hc : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => Real.sin ((k:ℝ)*y))
      (Real.cos ((k:ℝ)*x)*(k:ℝ)) x := (hasDerivAt_const_mul _).sin
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun x : ℝ => Real.cos ((k:ℝ)*x)*(k:ℝ)) by fun_prop).intervalIntegrable (μ:=volume) (-Real.pi) Real.pi)
  rw [intervalIntegral.integral_mul_const, mul_neg,Real.sin_neg,Real.sin_int_mul_pi] at hh
  exact (mul_eq_zero.mp (by simpa using hh)).resolve_right hc

theorem fourier_mass (r : ℝ≥0) (j : ℤ) :
    avg (fun x => Real.cos ((j:ℝ)*x)*phi r x) =
      ∫ a, (if diff a = j then 1 else 0 : ℝ) ∂pairLaw r := by
  let f (x : ℝ) (a : ℕ × ℕ) := Real.cos (freq j x a)
  have hf : Integrable (Function.uncurry f) ((volume.restrict (uIoc (-Real.pi) Real.pi)).prod (pairLaw r)) := by
    have : IsFiniteMeasure (volume.restrict (uIoc (-Real.pi) Real.pi)) := by change IsFiniteMeasure (volume.restrict (Ioc _ _)); infer_instance
    have hm : Measurable (fun a : ℕ × ℕ => ((diff a-j:ℤ):ℝ)) := .of_discrete
    have hm' : AEStronglyMeasurable (Function.uncurry f) ((volume.restrict (uIoc (-Real.pi) Real.pi)).prod (pairLaw r)) :=
      (Real.continuous_cos.measurable.comp ((hm.comp measurable_snd).mul measurable_fst)).aestronglyMeasurable
    apply Integrable.of_bound hm' 1
    filter_upwards with a
    exact (Real.norm_eq_abs _).trans_le (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
  have ha (a : ℕ × ℕ) : (∫ x in -Real.pi..Real.pi, f x a) =
      (2*Real.pi)*(if diff a = j then 1 else 0 : ℝ) := by
    unfold f freq
    rw [avg_orthogonal]
    by_cases h : diff a=j <;> simp [h,sub_eq_zero]
  rw [avg]
  simp_rw [←cos_pair r j]
  change (∫ x in -Real.pi..Real.pi, (∫ a, f x a ∂pairLaw r))/(2*Real.pi) = _
  rw [intervalIntegral_integral_swap hf]
  simp_rw [ha]
  rw [integral_const_mul]
  field_simp [Real.pi_ne_zero]

theorem p0_poisson (r : ℝ≥0) :
    p0 r = ∫ a, (if diff a = 0 then 1 else 0 : ℝ) ∂pairLaw r := by
  simpa [p0] using fourier_mass r 0

theorem p1_poisson (r : ℝ≥0) :
    p1 r = ∫ a, (if diff a = 1 then 1 else 0 : ℝ) ∂pairLaw r := by
  simpa [p1] using fourier_mass r 1

end OMA.SkellamEdge
end

section
namespace OMA.SkellamEdge

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal
open OccupancyAbsoluteMoment

lemma nat_integrable (r : ℝ≥0) : Integrable (fun k : ℕ => (k:ℝ)) (poissonMeasure r) := by
  apply integrable_poissonMeasure_iff.mpr
  simpa only [Real.norm_natCast,mass,poissonMeasure_real_singleton,mul_comm] using (first_moment r).summable

lemma unit_integrable {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ} (hf : ∀ a, |f a| ≤ 1) : Integrable f μ :=
  Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (Filter.Eventually.of_forall hf)

lemma stein (r : ℝ≥0) (g : ℕ → ℝ) (hg : ∀ k, |g k| ≤ 1) :
    (∫ k : ℕ, (k:ℝ)*g k ∂poissonMeasure r) = r * (∫ k : ℕ, g (k+1) ∂poissonMeasure r) := by
  have hi := hasSum_integral_poissonMeasure (unit_integrable (poissonMeasure r) (fun k => hg (k+1)))
  have hi' : HasSum (fun k : ℕ => mass r k*g (k+1)) (∫ k, g (k+1) ∂poissonMeasure r) := by
    simpa only [mass,poissonMeasure_real_singleton,smul_eq_mul] using hi
  have hh : HasSum (fun k : ℕ => mass r k*((k:ℝ)*g k)) ((r:ℝ)*(∫ k, g (k+1) ∂poissonMeasure r)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one,Nat.cast_zero,zero_mul,mul_zero,sub_zero]
    convert! hi'.mul_left (r:ℝ) using 1
    funext k
    calc
      _ = (((k+1:ℕ):ℝ)*mass r (k+1))*g (k+1) := by ring
      _ = _ := by rw [recurrence];ring
  rw [integral_poissonMeasure]
  simpa only [mass,poissonMeasure_real_singleton,smul_eq_mul] using hh.tsum_eq

def shift1 (a : ℕ × ℕ) : ℕ × ℕ := (a.1+1,a.2)
def shift2 (a : ℕ × ℕ) : ℕ × ℕ := (a.1,a.2+1)

lemma bounded_n1 (r : ℝ≥0) (f : ℕ × ℕ → ℝ) (hf : ∀ a, |f a| ≤ 1) :
    Integrable (fun a => (a.1:ℝ)*f a) (pairLaw r) := by
  apply ((nat_integrable r).comp_fst (poissonMeasure r)).mono' Measurable.of_discrete.aestronglyMeasurable
  filter_upwards with a
  simpa only [Real.norm_eq_abs,abs_mul,Nat.abs_cast] using mul_le_of_le_one_right (by positivity : 0 ≤ (a.1:ℝ)) (hf a)

lemma bounded_n2 (r : ℝ≥0) (f : ℕ × ℕ → ℝ) (hf : ∀ a, |f a| ≤ 1) :
    Integrable (fun a => (a.2:ℝ)*f a) (pairLaw r) := by
  apply ((nat_integrable r).comp_snd (poissonMeasure r)).mono' Measurable.of_discrete.aestronglyMeasurable
  filter_upwards with a
  simpa only [Real.norm_eq_abs,abs_mul,Nat.abs_cast] using mul_le_of_le_one_right (by positivity : 0 ≤ (a.2:ℝ)) (hf a)

lemma stein_pair_first (r : ℝ≥0) (f : ℕ × ℕ → ℝ) (hf : ∀ a, |f a| ≤ 1) :
    (∫ a, (a.1:ℝ)*f a ∂pairLaw r) = r * ∫ a, f (shift1 a) ∂pairLaw r := by
  rw [integral_prod_symm _ (bounded_n1 r f hf),integral_prod_symm _ (unit_integrable (pairLaw r) (fun a => hf (shift1 a)))]
  simp_rw [show ∀ y : ℕ, (∫ x : ℕ, (x:ℝ)*f (x,y) ∂poissonMeasure r) = r*(∫ x : ℕ, f (x+1,y) ∂poissonMeasure r) from fun y => stein r _ (fun x => hf (x,y))]
  rw [integral_const_mul]
  rfl

lemma stein_pair_second (r : ℝ≥0) (f : ℕ × ℕ → ℝ) (hf : ∀ a, |f a| ≤ 1) :
    (∫ a, (a.2:ℝ)*f a ∂pairLaw r) = r * ∫ a, f (shift2 a) ∂pairLaw r := by
  rw [integral_prod _ (bounded_n2 r f hf),integral_prod _ (unit_integrable (pairLaw r) (fun a => hf (shift2 a)))]
  simp_rw [show ∀ x : ℕ, (∫ y : ℕ, (y:ℝ)*f (x,y) ∂poissonMeasure r) = r*(∫ y : ℕ, f (x,y+1) ∂poissonMeasure r) from fun x => stein r _ (fun y => hf (x,y))]
  rw [integral_const_mul]
  rfl

def gtI (a : ℕ × ℕ) : ℝ := if a.2 < a.1 then 1 else 0
def atomI (j : ℤ) (a : ℕ × ℕ) : ℝ := if diff a = j then 1 else 0
lemma gtBound (a : ℕ × ℕ) : |gtI a| ≤ 1 := by unfold gtI;split <;> norm_num
lemma atomBound (j : ℤ) (a : ℕ × ℕ) : |atomI j a| ≤ 1 := by unfold atomI;split <;> norm_num

lemma shift_indicator (a : ℕ × ℕ) : gtI (shift1 a) - gtI (shift2 a) = atomI 0 a + atomI 1 a := by
  rcases a with ⟨n,m⟩
  change ((if m < n+1 then (1:ℝ) else 0) - (if m+1 < n then (1:ℝ) else 0)) = ((if (n:ℤ)-(m:ℤ)=0 then (1:ℝ) else 0) + (if (n:ℤ)-(m:ℤ)=1 then (1:ℝ) else 0))
  by_cases h0 : n=m
  · have h1 : ¬ (m+1 < n) := by omega
    have h2 : m < n+1 := by omega
    have h3 : (n:ℤ)-(m:ℤ)=0 := by omega
    have h4 : ¬ ((n:ℤ)-(m:ℤ)=1) := by omega
    rw [if_pos h2,if_neg h1,if_pos h3,if_neg h4];norm_num
  by_cases h1 : n=m+1
  · have h2 : m < n+1 := by omega
    have h3 : ¬ (m+1 < n) := by omega
    have h4 : ¬ ((n:ℤ)-(m:ℤ)=0) := by omega
    have h5 : (n:ℤ)-(m:ℤ)=1 := by omega
    rw [if_pos h2,if_neg h3,if_neg h4,if_pos h5];norm_num
  have h4 : ¬ ((n:ℤ)-(m:ℤ)=0) := by omega
  have h5 : ¬ ((n:ℤ)-(m:ℤ)=1) := by omega
  rw [if_neg h4,if_neg h5]
  by_cases h : m < n+1
  · rw [if_pos h,if_pos (by omega : m+1 < n)];norm_num
  · rw [if_neg h,if_neg (by omega : ¬ (m+1 < n))];norm_num

theorem skellam_abs_mean (r : ℝ≥0) :
    (∫ a, |(a.1:ℝ)-(a.2:ℝ)| ∂pairLaw r) = 2*(r:ℝ)*w r := by
  let L (a : ℕ × ℕ) := (a.1:ℝ)*gtI a - (a.2:ℝ)*gtI a
  have Li : Integrable L (pairLaw r) := (bounded_n1 r gtI gtBound).sub (bounded_n2 r gtI gtBound)
  have hp (a : ℕ × ℕ) : |(a.1:ℝ)-(a.2:ℝ)| = L a + L a.swap := by
    rcases a with ⟨n,m⟩
    simp only [L,gtI,Prod.swap]
    rcases lt_trichotomy n m with hn|he|hm
    · simp [hn,not_lt.mpr hn.le,abs_of_nonpos (show (n:ℝ)-(m:ℝ) ≤ 0 by exact sub_nonpos.mpr (by exact_mod_cast hn.le))]
    · simp [he]
    · simp [hm,not_lt.mpr hm.le,abs_of_nonneg (show 0 ≤ (n:ℝ)-(m:ℝ) by exact sub_nonneg.mpr (by exact_mod_cast hm.le))]
  have hs : (∫ a, L a ∂pairLaw r) = (r:ℝ)*w r := by
    dsimp only [L]
    rw [integral_sub (bounded_n1 r gtI gtBound) (bounded_n2 r gtI gtBound),stein_pair_first r gtI gtBound,stein_pair_second r gtI gtBound,←mul_sub]
    congr 1
    rw [←integral_sub (unit_integrable _ (fun a => gtBound (shift1 a))) (unit_integrable _ (fun a => gtBound (shift2 a)))]
    simp_rw [shift_indicator]
    rw [integral_add (unit_integrable _ (atomBound 0)) (unit_integrable _ (atomBound 1)),w,p0_poisson,p1_poisson]
    rfl
  simp_rw [hp]
  change (∫ a, L a + (L ∘ Prod.swap) a ∂pairLaw r) = _
  rw [integral_add Li Li.swap]
  have hswap : (∫ a, (L ∘ Prod.swap) a ∂pairLaw r) = ∫ a, L a ∂pairLaw r := integral_prod_swap L
  rw [hswap,hs]
  ring

theorem skellam_abs_integrable (r : ℝ≥0) :
    Integrable (fun a : ℕ × ℕ => |(a.1:ℝ)-(a.2:ℝ)|) (pairLaw r) :=
  (((nat_integrable r).comp_fst (poissonMeasure r)).sub ((nat_integrable r).comp_snd (poissonMeasure r))).abs
end OMA.SkellamEdge
end

section
namespace OMA.JointPoisson
open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem meanTie_eq_p0 (u : ℝ≥0) : meanTie u = OMA.SkellamEdge.p0 u := by
  rw [OMA.SkellamEdge.p0_poisson]
  unfold meanTie
  apply integral_congr_ae
  filter_upwards with z
  simp only [oneTie, OMA.SkellamEdge.diff,sub_eq_zero,Nat.cast_inj]

private theorem contact_pair_sum (u : ℝ≥0) (φ : ℕ → ℕ) :
    (∫ z : ℕ×ℕ, (if z.2 = φ z.1 then 1 else 0 : ℝ) ∂(poissonMeasure u).prod (poissonMeasure u)) =
    ∑' n : ℕ, (poissonMeasure u).real {n} * (poissonMeasure u).real {φ n} := by
  let f (z : ℕ×ℕ) : ℝ := if z.2 = φ z.1 then 1 else 0
  have h (n : ℕ) :
      (∫ k, f (n,k) ∂(poissonMeasure u)) = (poissonMeasure u).real {φ n} := by
    convert! integral_indicator_one (μ:=poissonMeasure u) (measurableSet_singleton (φ n)) using 2
    funext k
    simp [f,Set.indicator,Pi.one_def]
  have hf : Integrable f ((poissonMeasure u).prod (poissonMeasure u)) := by
    apply OMA.SkellamEdge.unit_integrable
    intro z
    dsimp [f]; split <;> norm_num
  change (∫ z, f z ∂_) = _
  rw [integral_prod f hf]
  simp_rw [h]
  rw [integral_poissonMeasure]
  simp only [smul_eq_mul, poissonMeasure_real_singleton]

theorem p0_series (u : ℝ≥0) :
    OMA.SkellamEdge.p0 u = ∑' n : ℕ, (poissonMeasure u).real {n} ^ 2 := by
  rw [← meanTie_eq_p0,meanTie]
  have e (x : ℕ×ℕ) : oneTie x = (if x.2 = x.1 then 1 else 0 : ℝ) := by simp only [oneTie,eq_comm]
  simpa only [e,id_eq,sq] using contact_pair_sum u id

theorem p1_series (u : ℝ≥0) :
    OMA.SkellamEdge.p1 u = ∑' n : ℕ, (poissonMeasure u).real {n} * (poissonMeasure u).real {n+1} := by
  rw [OMA.SkellamEdge.p1_poisson]
  have eq (z : ℕ×ℕ) : OMA.SkellamEdge.diff z = 1 ↔ z.1 = z.2+1 := by
    unfold OMA.SkellamEdge.diff; omega
  simp_rw [eq]
  let f := fun z : ℕ×ℕ => (if z.2 = z.1+1 then 1 else 0 : ℝ)
  have h : (∫ z : ℕ×ℕ, f z.swap ∂OMA.SkellamEdge.pairLaw u) = ∫ z, f z ∂OMA.SkellamEdge.pairLaw u := integral_prod_swap f
  change (∫ z : ℕ×ℕ, f z.swap ∂_) = _
  rw [h]
  exact contact_pair_sum u (·+1)

theorem meanEdge_eq_w (u : ℝ≥0) : meanEdge u = 2*(u:ℝ)*OMA.SkellamEdge.w u :=
  OMA.SkellamEdge.skellam_abs_mean u

private theorem mean_extension_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun z => 2*z*OMA.SkellamEdge.w z) (2*OMA.SkellamEdge.p0 t) t := by
  have h := ((hasDerivAt_id t).const_mul 2).mul (OMA.SkellamEdge.w_deriv ht)
  have hi := OMA.SkellamEdge.ibp t
  apply h.congr_deriv
  dsimp only [id_eq]
  unfold OMA.SkellamEdge.w
  linear_combination -2*hi

theorem meanEdge_mono {u v : ℝ≥0} (hu : 0 < (u:ℝ)) (huv : u ≤ v) : meanEdge u ≤ meanEdge v := by
  rw [meanEdge_eq_w,meanEdge_eq_w]
  have mono : MonotoneOn (fun z : ℝ => 2*z*OMA.SkellamEdge.w z) (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun t ht => (mean_extension_deriv ht).continuousAt.continuousWithinAt
    · exact fun t ht => (mean_extension_deriv (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have h := mean_extension_deriv (show 0 < t from interior_subset ht)
      rw [h.deriv]
      let w : ℝ≥0 := ⟨t,(interior_subset ht : t ∈ Set.Ioi (0:ℝ)).le⟩
      have hz : 0 ≤ meanTie w := by
        apply integral_nonneg; intro z; dsimp [oneTie]; split <;> norm_num
      have hz' : 0 ≤ OMA.SkellamEdge.p0 t := hz.trans_eq (meanTie_eq_p0 w)
      linarith
  exact mono hu (hu.trans_le (by exact_mod_cast huv)) (by exact_mod_cast huv)

theorem meanTie_anti {u v : ℝ≥0} (huv : u ≤ v) : meanTie v ≤ meanTie u := by
  rw [meanTie_eq_p0,meanTie_eq_p0]
  unfold OMA.SkellamEdge.p0 OMA.SkellamEdge.avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    (Continuous.intervalIntegrable (by unfold OMA.SkellamEdge.phi; fun_prop) ..)
    (Continuous.intervalIntegrable (by unfold OMA.SkellamEdge.phi; fun_prop) ..)
  intro x _
  apply Real.exp_le_exp.mpr
  have hv : (u:ℝ) ≤ (v:ℝ) := by exact_mod_cast huv
  have hc := sub_nonneg.mpr (Real.cos_le_one x)
  nlinarith [mul_nonneg (sub_nonneg.mpr hv) hc]

private theorem summable_cross (u : ℝ≥0) (φ : ℕ → ℕ) :
    Summable (fun n : ℕ => (poissonMeasure u).real {n} * (poissonMeasure u).real {φ n}) := by
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg measureReal_nonneg measureReal_nonneg)
  · intro n
    exact mul_le_of_le_one_right measureReal_nonneg measureReal_le_one
  · simpa only [poissonMeasure_real_singleton] using (hasSum_one_poissonMeasure u).summable

theorem truncated_baselines (u : ℝ≥0) (b : ℕ → ℝ) (s₀ s₁ : Finset ℕ)
    (hb : ∀ n, 0 ≤ b n) (hp : ∀ n, b n ≤ (poissonMeasure u).real {n}) :
    (∑ n ∈ s₀, (b n)^2) ≤ meanTie u ∧
    2*(u:ℝ)*((∑ n ∈ s₀, (b n)^2)+(∑ n ∈ s₁, b n*b (n+1))) ≤ meanEdge u := by
  have cross (φ : ℕ → ℕ) (s : Finset ℕ) :
      (∑ n ∈ s, b n*b (φ n)) ≤ ∑' n : ℕ, (poissonMeasure u).real {n} * (poissonMeasure u).real {φ n} := by
    apply (Finset.sum_le_sum (fun n _ => mul_le_mul (hp n) (hp (φ n)) (hb _) measureReal_nonneg)).trans
    exact (summable_cross u φ).sum_le_tsum s (fun _ _ => mul_nonneg measureReal_nonneg measureReal_nonneg)
  have h₀ : (∑ n ∈ s₀, b n^2) ≤ OMA.SkellamEdge.p0 u := by
    rw [p0_series]; simpa only [id_eq,sq] using cross id s₀
  have h₁ : (∑ n ∈ s₁, b n*b (n+1)) ≤ OMA.SkellamEdge.p1 u := by
    rw [p1_series]; exact cross (·+1) s₁
  rw [meanTie_eq_p0, meanEdge_eq_w]
  exact ⟨h₀,mul_le_mul_of_nonneg_left (add_le_add h₀ h₁) (by positivity)⟩

end OMA.JointPoisson
end

section
namespace BanicIntervals
open OMA.JointPoisson OMA.OccupancyAbsoluteMoment ProbabilityTheory
open scoped NNReal

theorem endpoint_baseline_enclosures {z : ℕ} (hz : z ≤ 400*grid) :
    0 ≤ (endpoint z).tieLower ∧ 0 ≤ (endpoint z).centeredMeanLower ∧
    ((endpoint z).tieLower:ℝ)/(unit:ℝ) ≤ meanTie (rationalRate z grid) ∧
    ((endpoint z).centeredMeanLower:ℝ)/(unit:ℝ) ≤ meanEdge (rationalRate z grid) := by
  let n := endpointLength z
  let S := lowerSquareSum z (n+1)
  let N := lowerProductSum z n
  let b := fun k : ℕ => ((endpointMass z k).lo:ℝ)/(unit:ℝ)
  let t := rationalRate z grid
  have huZ : (0:ℤ) < unit := by norm_num [unit]
  have hgZ : (0:ℤ) < grid := by norm_num [grid]
  have hu : (0:ℝ) < unit := by exact_mod_cast huZ
  have hg : (0:ℝ) < grid := by exact_mod_cast hgZ
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hN : 0 ≤ N := Finset.sum_nonneg (fun k _ => mul_nonneg (endpoint_mass_lower_nonneg z k)
    (endpoint_mass_lower_nonneg z (k+1)))
  have hTL : 0 ≤ S/unit := Int.ediv_nonneg hS huZ.le
  have hOL : 0 ≤ N/unit := Int.ediv_nonneg hN huZ.le
  have h2z : 0 ≤ 2*(z:ℤ) := mul_nonneg (by decide : (0:ℤ) ≤ 2) (Int.ofNat_nonneg z)
  have hsum : 0 ≤ S/unit+N/unit := add_nonneg hTL hOL
  have hCL : 0 ≤ 2*(z:ℤ)*(S/unit+N/unit)/(grid:ℤ) := Int.ediv_nonneg (mul_nonneg h2z hsum) hgZ.le
  have hb (k : ℕ) : 0 ≤ b k := div_nonneg (by exact_mod_cast endpoint_mass_lower_nonneg z k) hu.le
  have hp (k : ℕ) : b k ≤ (poissonMeasure t).real {k} := by
    apply (div_le_iff₀ hu).2
    rw [mul_comm]
    change ((massAt unit z grid k).lo:ℝ) ≤ (unit:ℝ)*OMA.OccupancyAbsoluteMoment.mass (rationalRate z grid) k
    exact (massAt_sound huZ (by norm_num [grid]) hz k).1
  have hsbas := truncated_baselines t b (Finset.range (n+1)) (Finset.range n) hb hp
  have scaled₀ : ∑ k ∈ Finset.range (n+1), (b k)^2 = (S:ℝ)/(unit:ℝ)^2 := by
    unfold S lowerSquareSum b
    push_cast
    simp [div_pow,Finset.sum_div]
  have scaled₁ : ∑ k ∈ Finset.range n, b k*b (k+1) = (N:ℝ)/(unit:ℝ)^2 := by
    unfold N lowerProductSum b
    push_cast
    simp only [Finset.sum_div,div_mul_div_comm,pow_two]
  rw [scaled₀,scaled₁] at hsbas
  have floorQS : ((S/unit:ℤ):ℝ)/unit ≤ (S:ℝ)/(unit:ℝ)^2 := by
    have h := floor_product S huZ
    rw [pow_two, ←div_div]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ hu).2 h) hu.le
  have floorQN : ((N/unit:ℤ):ℝ)/unit ≤ (N:ℝ)/(unit:ℝ)^2 := by
    have h := floor_product N huZ
    rw [pow_two, ←div_div]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ hu).2 h) hu.le
  have hcast : (t:ℝ)=(z:ℝ)/(grid:ℝ) := by simp [t,rationalRate]
  have hfloor := floor_product (2*(z:ℤ)*(S/unit+N/unit)) hgZ
  push_cast only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] at hfloor
  have hcenter : ((2*(z:ℤ)*(S/unit+N/unit)/(grid:ℤ):ℤ):ℝ)/unit ≤ meanEdge t := by
    calc
      _ ≤ (2*(z:ℝ)*(((S/unit:ℤ):ℝ)+((N/unit:ℤ):ℝ))/(grid:ℝ))/(unit:ℝ) :=
        div_le_div_of_nonneg_right ((le_div_iff₀ hg).2 hfloor) hu.le
      _ = 2*(t:ℝ)*(((S/unit:ℤ):ℝ)/unit+((N/unit:ℤ):ℝ)/unit) := by rw [hcast]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add floorQS floorQN) (by positivity)).trans hsbas.2
  obtain ⟨hf,hc⟩ := endpoint_floors z
  rw [hf,hc]
  exact ⟨hTL,hCL,floorQS.trans hsbas.1,hcenter⟩

end BanicIntervals
end

section
namespace OMA.OccupancyAbsoluteMoment
open ProbabilityTheory
open scoped NNReal
open MeasureTheory

theorem cast_integrable (t : ℝ≥0) :
    Integrable (fun n : ℕ => (n:ℝ)) (poissonMeasure t) := by
  apply integrable_poissonMeasure_iff.mpr
  convert! (first_moment t).summable using 1
  funext n
  simp [mass, poissonMeasure_real_singleton, mul_comm]

theorem cast_integral (t : ℝ≥0) :
    ∫ n : ℕ, (n:ℝ) ∂(poissonMeasure t) = t := by
  rw [integral_poissonMeasure]
  simpa [mass, poissonMeasure_real_singleton, mul_comm] using (first_moment t).tsum_eq

theorem abs_mean_incr (s u : ℝ≥0) (k : ℕ) :
    |(∫ n : ℕ, |(k:ℝ)-n| ∂(poissonMeasure (s+u))) -
      ∫ n : ℕ, |(k:ℝ)-n| ∂(poissonMeasure s)| ≤ (u:ℝ) := by
  let μ := (poissonMeasure s).prod (poissonMeasure u)
  let A := fun p : ℕ × ℕ => |(k:ℝ)-((p.1:ℝ)+(p.2:ℝ))|
  let B := fun p : ℕ × ℕ => |(k:ℝ)-(p.1:ℝ)|
  let D := fun p : ℕ × ℕ => (p.2:ℝ)
  have hfst : Integrable (fun p : ℕ × ℕ => (p.1:ℝ)) μ := (cast_integrable s).comp_fst _
  have hD : Integrable D μ := (cast_integrable u).comp_snd _
  have hA : Integrable A μ := ((integrable_const (k:ℝ)).sub (hfst.add hD)).abs
  have hB : Integrable B μ := ((integrable_const (k:ℝ)).sub hfst).abs
  have hB0 : (∫ p, B p ∂μ) = ∫ n : ℕ, |(k:ℝ)-n| ∂(poissonMeasure s) := by
    change (∫ p, B p ∂((poissonMeasure s).prod (poissonMeasure u))) = _
    rw [integral_prod _ hB]
    simp [B]
  have hA0 : (∫ p, A p ∂μ) = ∫ n : ℕ, |(k:ℝ)-n| ∂(poissonMeasure (s+u)) := by
    rw [← poissonMeasure_conv_poissonMeasure, Measure.conv, integral_map]
    · simp [A,Nat.cast_add,μ]
    · fun_prop
    · exact Measurable.aestronglyMeasurable .of_discrete
  have hD0 : (∫ p, D p ∂μ) = u := by
    change (∫ p, D p ∂((poissonMeasure s).prod (poissonMeasure u))) = _
    rw [integral_prod _ hD]
    simp [D,cast_integral]
  rw [← hA0, ← hB0, ← hD0, ← integral_sub hA hB]
  calc
    _ ≤ ∫ p, |A p-B p| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) (fun p => A p-B p)
    _ ≤ _ := by
      apply integral_mono (hA.sub hB).abs hD
      intro p
      have h := abs_abs_sub_abs_le_abs_sub ((k:ℝ)-((p.1:ℝ)+(p.2:ℝ))) ((k:ℝ)-(p.1:ℝ))
      simpa [A,B,D, sub_add_eq_sub_sub, sub_sub_sub_cancel_left] using h

end OMA.OccupancyAbsoluteMoment
end

section
namespace OMA.OccupancyScores

noncomputable def mass (c r : ℝ) (s : ℕ) (t : ℝ) : ℝ :=
  c * Real.exp (-r*t) * t^s

noncomputable def score₁ (r : ℝ) (s : ℕ) (t : ℝ) : ℝ := (s:ℝ)/t - r

noncomputable def score₂ (r : ℝ) (s : ℕ) (t : ℝ) : ℝ :=
  (((s:ℝ)-r*t)^2-s) / t^2

theorem mass_deriv (c r : ℝ) (s : ℕ) (t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (mass c r s) (mass c r s t * score₁ r s t) t := by
  have h := (((hasDerivAt_id' t).const_mul (-r)).exp.const_mul c).mul
    ((hasDerivAt_id' t).pow s)
  convert! h using 1
  simp only [mass, score₁, Pi.pow_apply, Pi.mul_apply, mul_one]
  cases s with
  | zero => simp <;> ring
  | succ k =>
    simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
    field_simp
    ring

theorem score₁_deriv (r : ℝ) (s : ℕ) (t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (score₁ r s) (-(s:ℝ)/t^2) t := by
  convert! ((hasDerivAt_const t (s:ℝ)).div (hasDerivAt_id' t) ht).sub_const r using 1
  ring

theorem mass_deriv₂ (c r : ℝ) (s : ℕ) (t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (fun u => mass c r s u * score₁ r s u)
      (mass c r s t * score₂ r s t) t := by
  convert! (mass_deriv c r s t ht).mul (score₁_deriv r s t ht) using 1
  try dsimp [score₁,score₂]
  field_simp
  ring

theorem mass_cell_upper (c : ℝ) (hc : 0 ≤ c) (k : ℕ) {l r t : ℝ}
    (hl : 0 < l) (ht : t ∈ Set.Icc l r) (hk : (k:ℝ) ≤ l ∨ r ≤ (k:ℝ)) :
    mass c 1 k t ≤ max (mass c 1 k l) (mass c 1 k r) := by
  have hpos (x : ℝ) (hx : x ∈ Set.Icc l r) : 0 < x := hl.trans_le hx.1
  have hmass (x : ℝ) (hx : x ∈ Set.Icc l r) : 0 ≤ mass c 1 k x := by
    dsimp [mass]
    exact mul_nonneg (mul_nonneg hc (Real.exp_pos _).le) (pow_nonneg (hpos x hx).le _)
  have hcont : ContinuousOn (mass c 1 k) (Set.Icc l r) :=
    fun x hx => (mass_deriv c 1 k x (hpos x hx).ne').continuousAt.continuousWithinAt
  have hd (x : ℝ) (hx : x ∈ interior (Set.Icc l r)) :=
    (mass_deriv c 1 k x (hpos x (interior_subset hx)).ne').hasDerivWithinAt (s := interior (Set.Icc l r))
  have hlr := ht.1.trans ht.2
  rcases hk with hk | hk
  · have mono := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc l r) hcont hd (fun x hx => by
      have hxr : x ∈ Set.Icc l r := interior_subset hx
      apply mul_nonpos_of_nonneg_of_nonpos (hmass x hxr)
      apply sub_nonpos.mpr
      exact (div_le_one (hpos x hxr)).mpr (hk.trans hxr.1))
    exact (mono (Set.left_mem_Icc.mpr hlr) ht ht.1).trans (le_max_left _ _)
  · have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc l r) hcont hd (fun x hx => by
      have hxr : x ∈ Set.Icc l r := interior_subset hx
      apply mul_nonneg (hmass x hxr)
      apply sub_nonneg.mpr
      exact (one_le_div (hpos x hxr)).mpr (hxr.2.trans hk))
    exact (mono ht (Set.right_mem_Icc.mpr hlr) ht.2).trans (le_max_right _ _)

end OMA.OccupancyScores
end

section
namespace OMA.OccupancyTail

theorem geometric_tail (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (h : ∀ n, 2*a (n+1) ≤ a n) : ∑' n, a n ≤ 2*a 0 := by
  have hle (n : ℕ) : a n ≤ a 0 * (1/2:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      linarith [h n]
  have hg := (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left (a 0)
  have hs := hg.summable.of_nonneg_of_le ha hle
  have hsum := hs.tsum_le_tsum hle hg.summable
  rw [hg.tsum_eq] at hsum
  norm_num at hsum
  linarith only [hsum]

theorem half_ratio {rate c K k p q : ℝ} (hrate : 0 ≤ rate) (hc : 0 ≤ c)
    (hK : 0 < K) (hk : K ≤ k) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hcut : 2*rate*(K+1) ≤ K^2) (hrec : (k+1)*q = rate*p) :
    2*q*(k+1+c)^2 ≤ p*(k+c)^2 := by
  have hk0 := hK.trans_le hk
  have hcmp : 2*rate*(k+1) ≤ k^2 := by
    apply le_of_mul_le_mul_right (a := K+1) _ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hcut (show 0 ≤ k+1 by linarith),
      mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ k*K+k+K by positivity)]
  have hsq : ((k+1+c)*k)^2 ≤ ((k+c)*(k+1))^2 := by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith
  apply le_of_mul_le_mul_right (a := (k+1)*k^2) _ (by positivity)
  calc
    _ = (2*rate*p)*((k+1+c)*k)^2 := by linear_combination (2*(k+1+c)^2*k^2) * hrec
    _ ≤ (2*rate*p)*((k+c)*(k+1))^2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (2*rate*(k+1))*(p*(k+c)^2*(k+1)) := by ring
    _ ≤ k^2*(p*(k+c)^2*(k+1)) := mul_le_mul_of_nonneg_right hcmp (by positivity)
    _ = _ := by ring

theorem poisson_weighted_tail (p : ℕ → ℝ) (rate c : ℝ) (K : ℕ)
    (hK : 0 < K) (hrate : 0 ≤ rate) (hc : 0 ≤ c) (hp : ∀ n, 0 ≤ p n)
    (hcut : 2*rate*((K:ℝ)+1) ≤ (K:ℝ)^2)
    (hrec : ∀ n : ℕ, ((n:ℝ)+1)*p (n+1) = rate*p n) :
    ∑' j : ℕ, p (K+j)*(((K+j:ℕ):ℝ)+c)^2 ≤ 2*p K*((K:ℝ)+c)^2 := by
  have H := geometric_tail (fun j : ℕ => p (K+j)*(((K+j:ℕ):ℝ)+c)^2)
    (fun j => mul_nonneg (hp _) (sq_nonneg _)) (fun j => by
      have H := half_ratio (k := ((K+j:ℕ):ℝ)) hrate hc (by exact_mod_cast hK)
        (by exact_mod_cast Nat.le_add_right K j) (hp _) (hp _) hcut (hrec (K+j))
      simpa only [Nat.cast_add, Nat.cast_one, mul_assoc, add_assoc] using H)
  simpa [mul_assoc] using H

end OMA.OccupancyTail
end

section
namespace OMA.OccupancyProfileBound

open ProbabilityTheory MeasureTheory
open scoped NNReal

theorem poisson_variance_cell (t : ℝ≥0) (g : ℕ → ℝ) (c : ℝ)
    (P D : ℕ → ℝ) (K : ℕ) (tail : ℝ)
    (hmass : ∀ n ∈ Finset.range K, (poissonMeasure t).real {n} ≤ P n)
    (hdev : ∀ n ∈ Finset.range K, |g n - c| ≤ D n)
    (hsum : Summable (fun n : ℕ => (poissonMeasure t).real {n} * (g n-c)^2))
    (htail : ∑' j : ℕ, (poissonMeasure t).real {j+K} * (g (j+K)-c)^2 ≤ tail) :
    variance g (poissonMeasure t) ≤ (∑ n ∈ Finset.range K, P n * (D n)^2) + tail := by
  have v := variance_le_expectation_sq (μ := poissonMeasure t)
    (X := fun n => g n - c) (Measurable.aestronglyMeasurable .of_discrete)
  rw [variance_sub_const (Measurable.aestronglyMeasurable .of_discrete)] at v
  rw [integral_poissonMeasure] at v
  simp only [Pi.pow_apply, smul_eq_mul, ← poissonMeasure_real_singleton] at v
  rw [← hsum.sum_add_tsum_nat_add K] at v
  refine v.trans (add_le_add (Finset.sum_le_sum fun n hn => ?_) htail)
  apply mul_le_mul (hmass n hn) _ (sq_nonneg _) ((measureReal_nonneg).trans (hmass n hn))
  nlinarith [sq_abs (g n-c),
    mul_nonneg (sub_nonneg.mpr (hdev n hn)) (add_nonneg ((abs_nonneg _).trans (hdev n hn)) (abs_nonneg (g n-c)))]

theorem profile_upper {l r t m m₀ a a₀ V W : ℝ} (hl : 0 < l) (hl' : l ≤ t)
    (hr : t ≤ r) (hm : 0 ≤ m₀) (hm' : m₀ ≤ m) (ha : 0 ≤ a₀) (ha' : a₀ ≤ a)
    (hV : 0 ≤ V) (hW : V ≤ W) :
    2-m^2/t-4*a^2+2*V/t ≤ 2-m₀^2/r-4*a₀^2+2*W/l := by
  have ht := hl.trans_le hl'
  have hr0 := ht.trans_le hr
  have h1 : m₀^2/r ≤ m^2/t :=
    (div_le_div_of_nonneg_left (sq_nonneg _) ht hr).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hm hm' 2) ht.le)
  have h2 : V/t ≤ W/l :=
    (div_le_div_of_nonneg_left hV hl hl').trans (div_le_div_of_nonneg_right hW hl.le)
  have h3 := pow_le_pow_left₀ ha ha' 2
  simp only [mul_div_assoc] at *
  linarith

end OMA.OccupancyProfileBound
end

section
namespace OMA.JointPoisson
open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable abbrev pm (u : ℝ≥0) (k : ℕ) := (poissonMeasure u).real {k}

private theorem pm_mass (u : ℝ≥0) (k : ℕ) :
    pm u k = OMA.OccupancyScores.mass (k.factorial:ℝ)⁻¹ 1 k u := by
  simp only [pm,poissonMeasure_real_singleton,OMA.OccupancyScores.mass, neg_one_mul,div_eq_mul_inv]
  ring

private theorem pm_on_cell {l t r : ℝ≥0} (hl : 0 < (l:ℝ)) (hlt : l ≤ t) (htr : t ≤ r)
    (k : ℕ) (hk : (k:ℝ) ≤ (l:ℝ) ∨ (r:ℝ) ≤ (k:ℝ)) : pm t k ≤ max (pm l k) (pm r k) := by
  rw [pm_mass,pm_mass,pm_mass]
  exact OMA.OccupancyScores.mass_cell_upper _ (by positivity) k hl ⟨by exact_mod_cast hlt,by exact_mod_cast htr⟩ hk

private theorem pm_tail_right {t r : ℝ≥0} (ht : 0 < (t:ℝ)) (htr : t ≤ r)
    (k : ℕ) (hk : (r:ℝ) ≤ (k:ℝ)) : pm t k ≤ pm r k := by
  rw [pm_mass,pm_mass]
  let f := OMA.OccupancyScores.mass (k.factorial:ℝ)⁻¹ 1 k
  have pos (x : ℝ) (hx : x ∈ Set.Icc (t:ℝ) (r:ℝ)) : 0 < x := ht.trans_le hx.1
  have hd (x : ℝ) (hx : x ∈ Set.Icc (t:ℝ) (r:ℝ)) :=
    OMA.OccupancyScores.mass_deriv (k.factorial:ℝ)⁻¹ 1 k x (pos x hx).ne'
  have mono : MonotoneOn f (Set.Icc (t:ℝ) (r:ℝ)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    have hx' := interior_subset hx
    apply mul_nonneg
    · dsimp [OMA.OccupancyScores.mass]; positivity [pos x hx']
    · apply sub_nonneg.mpr; exact (one_le_div (pos x hx')).mpr (hx'.2.trans hk)
  exact mono ⟨le_rfl,by exact_mod_cast htr⟩ ⟨by exact_mod_cast htr,le_rfl⟩ (by exact_mod_cast htr)

theorem centeredEdge_bound (t : ℝ≥0) (k : ℕ) :
    0 ≤ centeredEdge t k ∧ centeredEdge t k ≤ (k:ℝ)+t := by
  have hn := OMA.OccupancyAbsoluteMoment.cast_integrable t
  have hc : Integrable (fun _ : ℕ => (k:ℝ)) (poissonMeasure t) := integrable_const _
  constructor
  · exact integral_nonneg (fun n => abs_nonneg _)
  · unfold centeredEdge
    calc
      _ ≤ ∫ n : ℕ, (k:ℝ)+(n:ℝ) ∂poissonMeasure t := by
        apply integral_mono (hc.sub hn).abs (hc.add hn)
        intro n
        change |(k:ℝ)-(n:ℝ)| ≤ (k:ℝ)+n
        simpa only [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)] using abs_sub (k:ℝ) (n:ℝ)
      _ = _ := by rw [integral_add hc hn,OMA.OccupancyAbsoluteMoment.cast_integral]; simp

theorem centeredEdge_cell {l t r : ℝ≥0} (hlt : l ≤ t) (htr : t ≤ r) (k : ℕ) (c lo hi : ℝ)
    (hlo : lo ≤ centeredEdge l k) (hhi : centeredEdge l k ≤ hi) :
    |centeredEdge t k-c| ≤ max |lo-c| |hi-c| + ((r:ℝ)-(l:ℝ)) := by
  obtain ⟨u,hu⟩ := exists_add_of_le hlt
  have h := OMA.OccupancyAbsoluteMoment.abs_mean_incr l u k
  change |centeredEdge (l+u) k-centeredEdge l k| ≤ (u:ℝ) at h
  rw [← hu] at h
  have htot : (u:ℝ) ≤ (r:ℝ)-(l:ℝ) := by
    have ueq := congrArg (fun z : ℝ≥0 => (z:ℝ)) hu; simp only [NNReal.coe_add] at ueq
    have ru : (t:ℝ) ≤ r := by exact_mod_cast htr
    linarith
  have left : |centeredEdge l k-c| ≤ max |lo-c| |hi-c| := by
    apply abs_le.mpr; constructor
    · linarith [(abs_le.mp (le_max_left |lo-c| |hi-c|)).1]
    · linarith [(abs_le.mp (le_max_right |lo-c| |hi-c|)).2]
  calc
    _ ≤ |centeredEdge t k-centeredEdge l k| + |centeredEdge l k-c| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

private theorem sumsq_linear (u : ℝ≥0) (hu : 0 < (u:ℝ)) (C : ℝ) (hC : 0 ≤ C) :
    Summable (fun n : ℕ => pm u n*((n:ℝ)+C)^2) := by
  have law₁ : HasLaw (total (r:=1)) (poissonMeasure u) (law 1 u) := by simpa using total_hasLaw 1 u
  have it : Integrable (fun n : ℕ => ((n:ℝ)+C)^2) (poissonMeasure u) := by
    rw [← law₁.map_eq,integrable_map_measure (measurable_of_countable _).aestronglyMeasurable law₁.aemeasurable]
    apply integrable_polygrowth u hu 2 ((C+1)^2)
    intro x
    change |((total x:ℝ)+C)^2| ≤ _
    rw [abs_of_nonneg (sq_nonneg _), ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (total x)) hC]
  simpa only [pm, poissonMeasure_real_singleton, Real.norm_eq_abs, abs_sq] using integrable_poissonMeasure_iff.mp it

private theorem actual_variance_bound {l t r : ℝ≥0} (hl : 0 < (l:ℝ)) (hlt : l ≤ t) (htr : t ≤ r)
    (K : ℕ) (hK : 0 < K) (hcut : 2*(r:ℝ)*((K:ℝ)+1) ≤ (K:ℝ)^2) (hrk : (r:ℝ) ≤ (K:ℝ))
    (c : ℝ) (hc : 0 ≤ c) (P D : ℕ → ℝ) (tailP : ℝ)
    (hP : ∀ k ∈ Finset.range K, pm t k ≤ P k)
    (hD : ∀ k ∈ Finset.range K, |centeredEdge t k - c| ≤ D k)
    (htailP : pm r K ≤ tailP) :
    variance (centeredEdge t) (poissonMeasure t) ≤
      (∑ k ∈ Finset.range K, P k*(D k)^2) + 2*tailP*((K:ℝ)+(r:ℝ)+c)^2 := by
  have ht : 0 < (t:ℝ) := hl.trans_le (by exact_mod_cast hlt)
  have tr : (t:ℝ) ≤ (r:ℝ) := by exact_mod_cast htr
  let C := (r:ℝ)+c
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have all (n : ℕ) : pm t n*(centeredEdge t n-c)^2 ≤ pm t n*((n:ℝ)+C)^2 := by
    apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
    have h := centeredEdge_bound t n
    have ha : |centeredEdge t n-c| ≤ (n:ℝ)+C := by
      dsimp [C]
      apply abs_le.mpr
      constructor <;> linarith [h.1,h.2,Nat.cast_nonneg (α:=ℝ) n,NNReal.coe_nonneg r]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hs := sumsq_linear t ht C hC
  have habs := Summable.of_nonneg_of_le (fun n => mul_nonneg measureReal_nonneg (sq_nonneg _)) all hs
  apply OMA.OccupancyProfileBound.poisson_variance_cell t (centeredEdge t) c P D K _ hP hD habs
  have hcomp := ((summable_nat_add_iff K).mpr habs).tsum_le_tsum
    (fun n : ℕ => all (n+K)) ((summable_nat_add_iff K).mpr hs)
  have recurrence (n:ℕ) : ((n:ℝ)+1)*pm t (n+1) = (t:ℝ)*pm t n := by
    simpa only [OMA.OccupancyAbsoluteMoment.mass,Nat.cast_add,Nat.cast_one,pm] using OMA.OccupancyAbsoluteMoment.recurrence t n
  have hcut' : 2*(t:ℝ)*((K:ℝ)+1) ≤ (K:ℝ)^2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left tr (by norm_num)) (by positivity)).trans hcut
  have htail := OMA.OccupancyTail.poisson_weighted_tail (pm t) t C K hK ht.le hC
    (fun _ => measureReal_nonneg) hcut' recurrence
  have hK' := (pm_tail_right ht htr K hrk).trans htailP
  apply hcomp.trans
  calc
    _ ≤ 2*pm t K*((K:ℝ)+C)^2 := by simpa only [Nat.add_comm K] using htail
    _ ≤ _ := by dsimp [C]; rw [← add_assoc]; gcongr

theorem direct_cell_ceiling {l t r : ℝ≥0} (hl : 0 < (l:ℝ)) (hlt : l ≤ t) (htr : t ≤ r)
    (K : ℕ) (hK : 0 < K) (hcut : 2*(r:ℝ)*((K:ℝ)+1) ≤ (K:ℝ)^2) (hrk : (r:ℝ) ≤ (K:ℝ))
    (noInt : ∀ k ∈ Finset.range K, (k:ℝ) ≤ (l:ℝ) ∨ (r:ℝ) ≤ (k:ℝ))
    (m₀ a₀ : ℝ) (hm₀ : 0 ≤ m₀) (hm : m₀ ≤ meanEdge l) (ha₀ : 0 ≤ a₀) (ha : a₀ ≤ meanTie r)
    (P lo hi : ℕ → ℝ) (tailP : ℝ)
    (hP : ∀ k ∈ Finset.range K, max (pm l k) (pm r k) ≤ P k)
    (hlo : ∀ k ∈ Finset.range K, lo k ≤ centeredEdge l k)
    (hhi : ∀ k ∈ Finset.range K, centeredEdge l k ≤ hi k)
    (htailP : pm r K ≤ tailP) :
    occupancyProfile t ≤ 2-m₀^2/(r:ℝ)-4*a₀^2+
      2*((∑ k ∈ Finset.range K, P k*(max |lo k-m₀| |hi k-m₀| + ((r:ℝ)-l))^2)
        + 2*tailP*((K:ℝ)+(r:ℝ)+m₀)^2)/(l:ℝ) := by
  have ht := hl.trans_le (show (l:ℝ) ≤ t by exact_mod_cast hlt)
  rw [profile_variance_form t ht]
  apply OMA.OccupancyProfileBound.profile_upper hl (by exact_mod_cast hlt) (by exact_mod_cast htr)
    hm₀ (hm.trans (meanEdge_mono hl hlt)) ha₀ (ha.trans (meanTie_anti htr)) (variance_nonneg _ _)
  exact actual_variance_bound hl hlt htr K hK hcut hrk m₀ hm₀ P _ tailP
    (fun k hk => (pm_on_cell hl hlt htr k (noInt k hk)).trans (hP k hk))
    (fun k hk => centeredEdge_cell hlt htr k m₀ _ _ (hlo k hk) (hhi k hk)) htailP

end OMA.JointPoisson
end

section
namespace BanicIntervals

def leafValue (u g l r c a total : ℤ) : ℤ :=
  2*u - (c^2*g)/(r*u) - (4*a^2)/u + roundUp (2*total*g) (l*u^2)

theorem finish_leaf (u g l r c a total : ℤ) (hu : 0 < u) (hg : 0 < g) (hl : 0 < l) (hr : 0 < r)
    {F : ℝ} (hF : F ≤ 2-((c:ℝ)/u)^2/((r:ℝ)/g)-4*((a:ℝ)/u)^2+
      2*((total:ℝ)/(u:ℝ)^3)/((l:ℝ)/g)) :
    (u:ℝ)*F ≤ (leafValue u g l r c a total:ℝ) := by
  have u0 : 0 < (u:ℝ) := by exact_mod_cast hu
  have g0 : 0 < (g:ℝ) := by exact_mod_cast hg
  have l0 : 0 < (l:ℝ) := by exact_mod_cast hl
  have r0 : 0 < (r:ℝ) := by exact_mod_cast hr
  let m := (c^2*g)/(r*u)
  let t := (4*a^2)/u
  let v := roundUp (2*total*g) (l*u^2)
  have hm : (m:ℝ) ≤ (c:ℝ)^2*g/(r*u) := by
    rw [le_div_iff₀ (mul_pos r0 u0)]
    dsimp only [m]
    exact_mod_cast Int.ediv_mul_le (c^(2:ℕ)*g) (mul_pos hr hu).ne'
  have ht : (t:ℝ) ≤ 4*(a:ℝ)^2/u := by
    rw [le_div_iff₀ u0]
    dsimp only [t]
    exact_mod_cast Int.ediv_mul_le (4*a^(2:ℕ)) hu.ne'
  have hv : (2*(total:ℝ)*g)/(l*u^2) ≤ (v:ℝ) := by
    rw [div_le_iff₀ (mul_pos l0 (sq_pos_of_pos u0))]
    simpa only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using ceil_product (2*total*g) (mul_pos hl (sq_pos_of_pos hu))
  have norm : (u:ℝ)*(2-((c:ℝ)/u)^2/((r:ℝ)/g)-4*((a:ℝ)/u)^2+2*((total:ℝ)/(u:ℝ)^3)/((l:ℝ)/g)) =
      2*u-(c:ℝ)^2*g/(r*u)-4*(a:ℝ)^2/u+2*(total:ℝ)*g/(l*u^2) := by
    field_simp <;> ring
  have h := mul_le_mul_of_nonneg_left hF u0.le
  rw [norm] at h
  change (u:ℝ)*F ≤ ((2*u-m-t+v:ℤ):ℝ)
  push_cast
  linarith

def deviation (u g l r c : ℤ) (b : Bounds) : ℤ :=
  (max (b.lo-c).natAbs (b.hi-c).natAbs : ℕ) + roundUp ((r-l)*u) g

def tailDeviation (u g r c : ℤ) (k : ℕ) : ℤ :=
  k*u+roundUp (r*u) g+c

private theorem abs_quot (a c u : ℤ) (hu : 0 < (u:ℝ)) :
    |(a:ℝ)/u-(c:ℝ)/u| = (((a-c).natAbs:ℕ):ℝ)/u := by
  rw [← sub_div,abs_div,abs_of_pos hu]
  rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]

theorem deviation_upper (u g l r c : ℤ) (hu : 0 < u) (hg : 0 < g) (b : Bounds) :
    max |(b.lo:ℝ)/u-(c:ℝ)/u| |(b.hi:ℝ)/u-(c:ℝ)/u| + ((r:ℝ)/g-(l:ℝ)/g)
      ≤ (deviation u g l r c b:ℝ)/u := by
  have u0 : 0 < (u:ℝ) := by exact_mod_cast hu
  have g0 : 0 < (g:ℝ) := by exact_mod_cast hg
  have hW : ((r:ℝ)-l)*u/g ≤ (roundUp ((r-l)*u) g:ℝ) := by
    rw [div_le_iff₀ g0]
    simpa only [Int.cast_mul,Int.cast_sub] using ceil_product ((r-l)*u) hg
  rw [abs_quot _ _ _ u0,abs_quot _ _ _ u0]
  let M := max (b.lo-c).natAbs (b.hi-c).natAbs
  have mh : max (((b.lo-c).natAbs:ℝ)/u) (((b.hi-c).natAbs:ℝ)/u) ≤ (M:ℝ)/u := by
    apply max_le <;> apply div_le_div_of_nonneg_right _ u0.le
    · exact_mod_cast le_max_left (b.lo-c).natAbs (b.hi-c).natAbs
    · exact_mod_cast le_max_right (b.lo-c).natAbs (b.hi-c).natAbs
  change _ ≤ (((M:ℤ) + roundUp ((r-l)*u) g:ℤ):ℝ)/u
  push_cast
  rw [add_div]
  apply add_le_add mh
  rw [le_div_iff₀ u0]
  linarith only [hW, show ((r:ℝ)/g-l/g)*u = ((r:ℝ)-l)*u/g by ring]

theorem tail_deviation_upper (u g r c : ℤ) (hu : 0 < u) (hg : 0 < g) (k : ℕ) :
    (k:ℝ)+(r:ℝ)/g+(c:ℝ)/u ≤ (tailDeviation u g r c k:ℝ)/u := by
  have u0 : 0 < (u:ℝ) := by exact_mod_cast hu
  have g0 : 0 < (g:ℝ) := by exact_mod_cast hg
  have h : (r:ℝ)*u/g ≤ (roundUp (r*u) g :ℝ) := by
    rw [div_le_iff₀ g0]; simpa only [Int.cast_mul] using ceil_product (r*u) hg
  unfold tailDeviation
  push_cast
  rw [le_div_iff₀ u0]
  field_simp at h ⊢
  <;> nlinarith only [h]

end BanicIntervals
end

section
namespace BanicIntervals

def leafTotal (u g l r c : ℤ) (K : ℕ) (P : ℕ → ℤ) (B : ℕ → Bounds) (tail : ℤ) :=
  (∑ k ∈ Finset.range K, P k*(deviation u g l r c (B k))^2) +
    2*tail*(tailDeviation u g r c K)^2

theorem leaf_variance_round (u g l r c : ℤ) (hu : 0 < u) (hg : 0 < g) (hlr : l ≤ r)
    (hr : 0 ≤ r) (hc : 0 ≤ c) (K : ℕ) (P : ℕ → ℤ) (B : ℕ → Bounds) (tail : ℤ)
    (hp : ∀ k ∈ Finset.range K, 0 ≤ P k) (hq : 0 ≤ tail) :
    (∑ k ∈ Finset.range K, ((P k:ℝ)/u)*
      (max |((B k).lo:ℝ)/u-c/u| |((B k).hi:ℝ)/u-c/u|+((r:ℝ)/g-l/g))^2) +
      2*((tail:ℝ)/u)*((K:ℝ)+r/g+c/u)^2 ≤
    (leafTotal u g l r c K P B tail:ℝ)/(u:ℝ)^3 := by
  have u0 : 0 < (u:ℝ) := by exact_mod_cast hu
  have g0 : 0 < (g:ℝ) := by exact_mod_cast hg
  have lr0 : (l:ℝ)/g ≤ r/g := div_le_div_of_nonneg_right (by exact_mod_cast hlr) g0.le
  have hp' (k : ℕ) (hk : k ∈ Finset.range K) : 0 ≤ (P k:ℝ)/u :=
    div_nonneg (by exact_mod_cast hp k hk) u0.le
  have hq' : 0 ≤ 2*((tail:ℝ)/u) := by positivity
  have bs (k : ℕ) (hk : k ∈ Finset.range K) := deviation_upper u g l r c hu hg (B k)
  have hu_sum := Finset.sum_le_sum (s:=Finset.range K) (fun k hk => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg ((abs_nonneg _).trans (le_max_left _ _)) (sub_nonneg.mpr lr0))
      (bs k hk) 2) (hp' k hk))
  have hs := tail_deviation_upper u g r c hu hg K
  have hs' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2) hq'
  refine (add_le_add hu_sum hs').trans_eq ?_
  unfold leafTotal
  push_cast
  rw [add_div, Finset.sum_div]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    ring
  · ring

theorem leaf_sound_normalized (u g l r c a : ℤ) (hu : 0 < u) (hg : 0 < g)
    (hl : 0 < l) (hlr : l ≤ r) (hc : 0 ≤ c)
    (K : ℕ) (P : ℕ → ℤ) (B : ℕ → Bounds) (tail : ℤ)
    (hp : ∀ k ∈ Finset.range K, 0 ≤ P k) (hq : 0 ≤ tail) {F : ℝ}
    (hF : F ≤ 2-((c:ℝ)/u)^2/((r:ℝ)/g)-4*((a:ℝ)/u)^2+
      2*((∑ k ∈ Finset.range K, ((P k:ℝ)/u)*
        (max |((B k).lo:ℝ)/u-c/u| |((B k).hi:ℝ)/u-c/u|+((r:ℝ)/g-l/g))^2)+
        2*((tail:ℝ)/u)*((K:ℝ)+r/g+c/u)^2)/((l:ℝ)/g)) :
    (u:ℝ)*F ≤ (leafValue u g l r c a (leafTotal u g l r c K P B tail):ℝ) := by
  apply finish_leaf u g l r c a _ hu hg hl (hl.trans_le hlr)
  apply hF.trans
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact leaf_variance_round u g l r c hu hg hlr (hl.le.trans hlr) hc K P B tail hp hq

end BanicIntervals
end

section
namespace BanicIntervals

def ceilingMass (e f : Endpoint) (k : ℕ) : ℤ :=
  max (e.highMass[k]?.getD 0) (f.highMass[k]?.getD 0)
def ceilingG (e : Endpoint) (k : ℕ) : Bounds := e.absoluteMoment[k]?.getD ⟨0,0⟩
def ceilingTail (e f : Endpoint) := f.highMass[e.absoluteMoment.size]?.getD 0

private theorem range_sum (K : ℕ) (f : ℕ → ℤ) :
    Id.run (forIn (m:=Id) [0:K] (0:ℤ) (fun k s => pure (ForInStep.yield (s+f k)))) =
      ∑ k ∈ Finset.range K, f k := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    List.forIn_pure_yield_eq_foldl,Id.run]
  change (List.range' 0 K).foldl (fun s k => s + f k) 0 = _
  induction K with
  | zero => simp
  | succ K ih => simp [List.range'_1_concat, List.foldl_append, Finset.sum_range_succ, ih]

theorem profileCeiling_eq {l r : ℕ} (lr : l ≤ r) (e f : Endpoint)
    (cut : 2*r*(e.absoluteMoment.size+1)^2 ≤ grid*(e.absoluteMoment.size+1)*e.absoluteMoment.size^2) :
    profileCeiling l r e f = leafValue unit grid l r e.centeredMeanLower f.tieLower
      (leafTotal unit grid l r e.centeredMeanLower e.absoluteMoment.size (ceilingMass e f) (ceilingG e) (ceilingTail e f)) := by
  simp only [profileCeiling,cut,decide_true,Bool.not_true,Bool.false_eq_true,ite_false]
  rw [show (↑(r-l):ℤ)=(r:ℤ)-l by omega]
  let term := fun k => ceilingMass e f k * deviation unit grid l r e.centeredMeanLower (ceilingG e k)^2
  have h := range_sum e.absoluteMoment.size term
  change 2*unit - _ - _ + roundUp (2*(Id.run (forIn (m:=Id) [0:e.absoluteMoment.size] (0:ℤ)
    (fun k s => pure (ForInStep.yield (s+term k))))+
    2*ceilingTail e f * (tailDeviation unit grid r e.centeredMeanLower e.absoluteMoment.size)^2)*grid) _ = _
  rw [h]
  rfl

end BanicIntervals
end

section
namespace BanicIntervals
open OMA.JointPoisson MeasureTheory
open scoped NNReal

noncomputable def leafRate (z : ℕ) : ℝ≥0 := (z:ℝ≥0)/grid

structure GoodEndpoint (z : ℕ) (e : Endpoint) : Prop where
  mass : ∀ k, k ≤ e.absoluteMoment.size →
    (unit:ℝ)*pm (leafRate z) k ≤ (e.highMass[k]?.getD 0:ℤ)
  g : ∀ k < e.absoluteMoment.size, encloses (ceilingG e k) unit (centeredEdge (leafRate z) k)
  center_nonneg : 0 ≤ e.centeredMeanLower
  center_le : (e.centeredMeanLower:ℝ) ≤ (unit:ℝ)*meanEdge (leafRate z)
  tie_nonneg : 0 ≤ e.tieLower
  tie_le : (e.tieLower:ℝ) ≤ (unit:ℝ)*meanTie (leafRate z)

theorem poisson_leaf {l r : ℕ} (hl : 0 < l) (lr : l ≤ r) (e f : Endpoint)
    (he : GoodEndpoint l e) (hf : GoodEndpoint r f) (sizes : e.absoluteMoment.size ≤ f.absoluteMoment.size)
    (hK : 0 < e.absoluteMoment.size)
    (cut : 2*r*(e.absoluteMoment.size+1)^2 ≤ grid*(e.absoluteMoment.size+1)*e.absoluteMoment.size^2)
    (boundK : r ≤ e.absoluteMoment.size*grid)
    (clean : ∀ k ∈ Finset.range e.absoluteMoment.size, k*grid ≤ l ∨ r ≤ k*grid)
    (t : ℝ≥0) (htl : leafRate l ≤ t) (htr : t ≤ leafRate r) :
    (unit:ℝ)*occupancyProfile t ≤ (profileCeiling l r e f:ℝ) := by
  let K := e.absoluteMoment.size
  let c := e.centeredMeanLower
  let a := f.tieLower
  let P := ceilingMass e f
  let B := ceilingG e
  let q := ceilingTail e f
  have gu : 0 < (grid:ℕ) := by decide
  have uu : (0:ℤ) < unit := by unfold unit; positivity
  have u0 : 0 < (unit:ℝ) := by exact_mod_cast uu
  have g0 : 0 < (grid:ℝ) := by exact_mod_cast gu
  have gr (i : ℕ) : ((leafRate i):ℝ) = (i:ℝ)/grid := by simp [leafRate]
  have pos : 0 < ((leafRate l):ℝ) := by rw [gr]; positivity
  have hrk : ((leafRate r):ℝ) ≤ K := by
    rw [gr,div_le_iff₀ g0]; exact_mod_cast boundK
  have sep (k : ℕ) (hk : k ∈ Finset.range K) : (k:ℝ) ≤ (leafRate l:ℝ) ∨ (leafRate r:ℝ) ≤ k := by
    rw [gr,gr,le_div_iff₀ g0,div_le_iff₀ g0]
    exact_mod_cast clean k hk
  have cut' : 2*((leafRate r):ℝ)*((K:ℝ)+1) ≤ (K:ℝ)^2 := by
    have step : 2*r*(K+1) ≤ grid*K^2 := by
      apply Nat.le_of_mul_le_mul_right (c:=K+1) _ (by omega)
      calc
        (2*r*(K+1))*(K+1) = 2*r*(K+1)^2 := by ring
        _ ≤ _ := cut
        _ = (grid*K^2)*(K+1) := by ring
    have h : 2*(r:ℝ)*((K:ℝ)+1) ≤ (grid:ℝ)*(K:ℝ)^2 := by exact_mod_cast step
    rw [gr]
    field_simp
    linarith only [h]
  have cm : (c:ℝ)/unit ≤ meanEdge (leafRate l) := by
    rw [div_le_iff₀ u0]; simpa only [mul_comm] using he.center_le
  have ca : (a:ℝ)/unit ≤ meanTie (leafRate r) := by
    rw [div_le_iff₀ u0]; simpa only [mul_comm] using hf.tie_le
  have lp (k : ℕ) (hk : k ∈ Finset.range K) :
      max (pm (leafRate l) k) (pm (leafRate r) k) ≤ (P k:ℝ)/unit := by
    rw [le_div_iff₀ u0]
    have hl' := he.mass k (Finset.mem_range.mp hk).le
    have hr' := hf.mass k ((Finset.mem_range.mp hk).le.trans sizes)
    dsimp only [P,ceilingMass]
    push_cast
    rw [max_mul_of_nonneg _ _ u0.le]
    exact max_le_max (by linarith only [hl']) (by linarith only [hr'])
  have lg (k : ℕ) (hk : k ∈ Finset.range K) := he.g k (Finset.mem_range.mp hk)
  have tq : pm (leafRate r) K ≤ (q:ℝ)/unit := by
    rw [le_div_iff₀ u0,mul_comm]
    exact hf.mass K sizes
  have posP (k : ℕ) (hk : k ∈ Finset.range K) : 0 ≤ P k := by
    have ep := (show 0 ≤ pm (leafRate l) k from measureReal_nonneg).trans
      ((le_max_left _ _).trans (lp k hk))
    rw [le_div_iff₀ u0,zero_mul] at ep
    exact_mod_cast ep
  have posq : 0 ≤ q := by
    have ep : 0 ≤ (q:ℝ)/unit := measureReal_nonneg.trans tq
    rw [le_div_iff₀ u0,zero_mul] at ep
    exact_mod_cast ep
  have fine := direct_cell_ceiling pos htl htr K hK cut' hrk sep ((c:ℝ)/unit) ((a:ℝ)/unit)
    (div_nonneg (by exact_mod_cast he.center_nonneg) u0.le) cm
    (div_nonneg (by exact_mod_cast hf.tie_nonneg) u0.le) ca (fun k => (P k:ℝ)/unit)
    (fun k => ((B k).lo:ℝ)/unit) (fun k => ((B k).hi:ℝ)/unit) ((q:ℝ)/unit)
    lp
    (fun k hk => (div_le_iff₀ u0).mpr (by simpa only [mul_comm] using (lg k hk).1))
    (fun k hk => (le_div_iff₀ u0).mpr (by simpa only [mul_comm] using (lg k hk).2)) tq
  rw [profileCeiling_eq lr e f cut]
  apply leaf_sound_normalized unit grid l r c a uu (by exact_mod_cast gu) (by exact_mod_cast hl)
    (by exact_mod_cast lr) he.center_nonneg K P B q posP posq
  simpa only [Int.cast_natCast,gr] using fine

end BanicIntervals
end

section
open MeasureTheory Real Set
namespace BanicFourier
noncomputable section
def latticeChar1 (j : ℤ) (x : ℝ) : ℂ := Complex.exp ((j:ℂ)*Complex.I*x)
def latticeChar (j : ℤ × ℤ) (x : ℝ × ℝ) : ℂ := latticeChar1 j.1 x.1 * latticeChar1 j.2 x.2
def square : Set (ℝ × ℝ) := Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi

@[simp] theorem norm_latticeChar1 (j : ℤ) (x : ℝ) : ‖latticeChar1 j x‖=1 := by
  simp [latticeChar1, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
@[simp] theorem norm_latticeChar (j : ℤ × ℤ) (x : ℝ × ℝ) : ‖latticeChar j x‖=1 := by
  simp [latticeChar]

theorem integral_latticeChar1 (j : ℤ) :
    ∫ x in Icc (-Real.pi) Real.pi, latticeChar1 j x =
      if j=0 then (2*Real.pi:ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  by_cases h : j=0
  · subst j
    simp [latticeChar1, intervalIntegral.integral_const]
    ring
  · rw [if_neg h]
    unfold latticeChar1
    rw [integral_exp_mul_complex (by exact mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero)]
    have he : ((j:ℂ)*Complex.I)*(Real.pi:ℝ) =
        (j:ℂ)*(2*(Real.pi:ℂ)*Complex.I) + ((j:ℂ)*Complex.I)*((-Real.pi:ℝ):ℂ) := by push_cast; ring
    rw [he,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I]; simp

theorem integral_latticeChar (j : ℤ × ℤ) :
    ∫ x in square, latticeChar j x =
      if j=0 then ((2*Real.pi:ℂ)^2) else 0 := by
  rw [square,Measure.volume_eq_prod]
  unfold latticeChar
  rw [setIntegral_prod_mul, integral_latticeChar1, integral_latticeChar1]
  cases j with
  | mk a b =>
    by_cases h : a=0 <;> by_cases g : b=0 <;> simp [h,g,Prod.ext_iff,pow_two]

theorem latticeChar_sub (z a : ℤ × ℤ) (p : ℝ × ℝ) :
    latticeChar (-a) p * latticeChar z p = latticeChar (z-a) p := by
  unfold latticeChar latticeChar1
  rcases z with ⟨z₁,z₂⟩
  rcases a with ⟨a₁,a₂⟩
  simp only [Prod.fst_neg,Prod.snd_neg,Prod.fst_sub,Prod.snd_sub,Int.cast_neg,Int.cast_sub]
  repeat rw [← Complex.exp_add]
  congr 1
  ring

def latticeTransform (μ : Measure (ℤ × ℤ)) (p : ℝ × ℝ) : ℂ :=
  ∫ z, latticeChar z p ∂μ

theorem lattice_fourier_inversion (μ : Measure (ℤ × ℤ)) [IsFiniteMeasure μ] (a : ℤ × ℤ) :
    ∫ p in square, latticeChar (-a) p*latticeTransform μ p =
      ((μ {a}).toReal : ℂ)*(2*Real.pi)^2 := by
  let ν := (volume : Measure (ℝ × ℝ)).restrict square
  have hB : IsCompact square := isCompact_Icc.prod isCompact_Icc
  let : IsFiniteMeasure ν := ⟨by
    dsimp [ν]; rw [Measure.restrict_apply_univ]; exact hB.measure_lt_top⟩
  let F := fun (p : ℝ × ℝ) (z : ℤ × ℤ) => latticeChar (z-a) p
  have hco : Continuous (Function.uncurry F) := by
    have hz (i : ℤ × ℤ → ℂ) : Continuous (fun p : (ℝ×ℝ) × (ℤ×ℤ) => i p.2) :=
      (continuous_of_discreteTopology (f:=i)).comp continuous_snd
    dsimp [Function.uncurry,F,latticeChar,latticeChar1]
    fun_prop (disch := exact hz _)
  have hi : Integrable (Function.uncurry F) (ν.prod μ) := by
    apply (integrable_const (1:ℝ)).mono' hco.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun _ => (norm_latticeChar ..).le)
  calc
    _ = ∫ p, ∫ z, F p z ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards with p
      unfold latticeTransform
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => latticeChar_sub z a p)
    _ = ∫ z, ∫ p, F p z ∂ν ∂μ := integral_integral_swap hi
    _ = ∫ z, ({a}:Set (ℤ × ℤ)).indicator (fun _ => (2*(Real.pi:ℂ))^2) z ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      dsimp only [F,ν]
      rw [integral_latticeChar]
      by_cases h : z=a <;> simp [h,Set.indicator,sub_eq_zero]
    _ = _ := by
      rw [integral_indicator (measurableSet_singleton a),setIntegral_const]
      simp [Measure.real,Complex.real_smul]
end
end BanicFourier
end

section
namespace OMA.MultinomialSharedSteps

open scoped BigOperators

variable {ι : Type*} [Fintype ι] {G : Type*} [AddCommMonoid G]

def step (w : ι → ℝ) (δ : ι → G) (f : G → ℝ) (x : G) : ℝ :=
  ∑ i, w i * f (x + δ i)

theorem step_comm (w v : ι → ℝ) (δ : ι → G) (f : G → ℝ) (x : G) :
    step w δ (step v δ f) x = step v δ (step w δ f) x := by
  simp only [step, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [add_right_comm x (δ i) (δ j)]
  ring

def walk (a b : ι → ℝ) (δ : ι → G) (f : G → ℝ) (t : ℝ) : ℕ → G → ℝ
  | 0 => f
  | k+1 => step (fun i => a i + t*b i) δ (walk a b δ f t k)

theorem step_deriv (a b : ι → ℝ) (δ : ι → G) (f : ℝ → G → ℝ)
    (df : G → ℝ) (t : ℝ) (h : ∀ x, HasDerivAt (fun s => f s x) (df x) t) (x : G) :
    HasDerivAt (fun s => step (fun i => a i + s*b i) δ (f s) x)
      (step b δ (f t) x + step (fun i => a i+t*b i) δ df x) t := by
  simp only [step, ← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  have hw : HasDerivAt (fun s : ℝ => a i + s*b i) (b i) t := by
    simpa using (((hasDerivAt_id t).mul_const (b i)).const_add (a i))
  exact hw.mul (h (x + δ i))

theorem step_count (w : ι → ℝ) (δ : ι → G) (k : ℝ) (f : G → ℝ) (x : G) :
    step w δ (fun y => k*f y) x = k * step w δ f x := by
  simp only [step, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem walk_deriv (a b : ι → ℝ) (δ : ι → G) (f : G → ℝ) (t : ℝ) (m : ℕ) (x : G) :
    HasDerivAt (fun s => walk a b δ f s (m+1) x)
      ((m+1 : ℕ) * step b δ (walk a b δ f t m) x) t := by
  induction m generalizing x with
  | zero =>
    have h := step_deriv a b δ (fun _ => f) (fun _ => 0) t
      (fun y => hasDerivAt_const t (f y)) x
    simpa [walk, step] using h
  | succ m ih =>
    have h := step_deriv a b δ (fun s => walk a b δ f s (m+1))
      (fun y => ((m+1 : ℕ) : ℝ) * step b δ (walk a b δ f t m) y) t ih x
    change HasDerivAt (fun s => step (fun i => a i + s*b i) δ
      (walk a b δ f s (m+1)) x) _ _
    convert h using 1
    rw [step_count, step_comm (fun i => a i + t*b i) b]
    simp only [walk, Nat.cast_add, Nat.cast_one]
    ring

theorem zero_kernel (δ : ι → G) (f : G → ℝ) (x : G) : step 0 δ f x = 0 := by
  simp [step]

theorem walk_deriv_two (a b : ι → ℝ) (δ : ι → G) (f : G → ℝ) (t : ℝ) (m : ℕ) (x : G) :
    HasDerivAt (fun s => ((m+2 : ℕ) : ℝ) * step b δ (walk a b δ f s (m+1)) x)
      (((m+2 : ℕ) : ℝ)*((m+1 : ℕ) : ℝ) * step b δ (step b δ (walk a b δ f t m)) x) t := by
  have h := step_deriv b 0 δ (fun s => walk a b δ f s (m+1))
    (fun y => ((m+1 : ℕ) : ℝ) * step b δ (walk a b δ f t m) y) t
    (walk_deriv a b δ f t m) x
  have h' : HasDerivAt (fun s => step b δ (walk a b δ f s (m+1)) x)
      (((m+1 : ℕ) : ℝ)*step b δ (step b δ (walk a b δ f t m)) x) t := by
    simpa only [Pi.zero_apply, mul_zero, add_zero, zero_kernel, zero_add, step_count] using h
  simpa only [mul_assoc] using h'.const_mul ((m+2 : ℕ) : ℝ)

theorem step_walk (a b c : ι → ℝ) (δ : ι → G) (f : G → ℝ) (t : ℝ) (m : ℕ) (x : G) :
    step c δ (walk a b δ f t m) x = walk a b δ (step c δ f) t m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    change step c δ (step _ δ _) x = step _ δ _ x
    rw [step_comm c]
    rw [funext ih]

def jump : Fin 6 → ℤ × ℤ := ![(0,0),(1,0),(0,1),(-1,0),(0,-1),(1,1)]

noncomputable def disjoint (p : ℝ) : Fin 6 → ℝ := ![1-4*p,p,p,p,p,0]
noncomputable def slope (p : ℝ) : Fin 6 → ℝ := ![p,-p,-p,0,0,p]

theorem shared_step (p : ℝ) (f : ℤ × ℤ → ℝ) (u v : ℤ) :
    step (slope p) jump f (u,v) =
      p*(f (u+1,v+1)-f (u+1,v)-f (u,v+1)+f (u,v)) := by
  simp [step, jump, slope, Fin.sum_univ_succ, Prod.mk_add_mk]
  ring

def absZ (j : ℤ) : ℝ := (|j| : ℤ)

theorem absZ_second (j : ℤ) :
    absZ (j+1+1) - 2*absZ (j+1) + absZ j = if j = -1 then 2 else 0 := by
  by_cases hp : 0 ≤ j
  · have h₁ : 0 ≤ j+1 := by omega
    have h₂ : 0 ≤ j+1+1 := by omega
    have hn : j ≠ -1 := by omega
    simp [absZ,abs_of_nonneg hp,abs_of_nonneg h₁,abs_of_nonneg h₂,hn]
    <;> ring
  by_cases he : j = -1
  · subst j
    norm_num [absZ]
  · have h₀ : j ≤ 0 := by omega
    have h₁ : j+1 ≤ 0 := by omega
    have h₂ : j+1+1 ≤ 0 := by omega
    simp [absZ,abs_of_nonpos h₀,abs_of_nonpos h₁,abs_of_nonpos h₂,he]
    <;> ring

def edgeProduct (x : ℤ × ℤ) : ℝ := absZ x.1 * absZ x.2

theorem shared_first_product (p : ℝ) (u v : ℤ) :
    step (slope p) jump edgeProduct (u,v) =
      p*(absZ (u+1)-absZ u)*(absZ (v+1)-absZ v) := by
  rw [shared_step]
  simp only [edgeProduct]
  ring

theorem shared_second_product (p : ℝ) (u v : ℤ) :
    step (slope p) jump (step (slope p) jump edgeProduct) (u,v) =
      if u = -1 ∧ v = -1 then 4*p^2 else 0 := by
  rw [shared_step]
  simp only [shared_first_product]
  calc
    _ = p^2 * (absZ (u+1+1)-2*absZ (u+1)+absZ u) *
      (absZ (v+1+1)-2*absZ (v+1)+absZ v) := by ring
    _ = _ := by rw [absZ_second, absZ_second]; split_ifs <;> simp_all <;> ring

theorem shared_second_derivative (p t : ℝ) (m : ℕ) (x : ℤ × ℤ) :
    HasDerivAt
      (fun s => ((m+2 : ℕ) : ℝ) * step (slope p) jump
        (walk (disjoint p) (slope p) jump edgeProduct s (m+1)) x)
      (((m+2 : ℕ) : ℝ)*((m+1 : ℕ) : ℝ) * walk (disjoint p) (slope p) jump
        (fun y => if y.1 = -1 ∧ y.2 = -1 then 4*p^2 else 0) t m x) t := by
  have h := walk_deriv_two (disjoint p) (slope p) jump edgeProduct t m x
  have hfun (g : ℤ × ℤ → ℝ) : step (slope p) jump
      (walk (disjoint p) (slope p) jump g t m) =
      walk (disjoint p) (slope p) jump (step (slope p) jump g) t m :=
    funext (step_walk _ _ _ _ _ _ _)
  rw [hfun, hfun] at h
  have hg : step (slope p) jump (step (slope p) jump edgeProduct) =
      (fun y => if y.1 = -1 ∧ y.2 = -1 then 4*p^2 else 0) := by
    funext ⟨u,v⟩
    exact shared_second_product p u v
  rwa [hg] at h

noncomputable def reflectAvg (f : ℤ × ℤ → ℝ) (x : ℤ × ℤ) : ℝ :=
  (f x + f (-x.1,x.2) + f (x.1,-x.2) + f (-x.1,-x.2))/4

theorem disjoint_step (p : ℝ) (f : ℤ × ℤ → ℝ) (u v : ℤ) :
    step (disjoint p) jump f (u,v) = (1-4*p)*f (u,v) + p*f (u+1,v) +
      p*f (u,v+1) + p*f (u-1,v) + p*f (u,v-1) := by
  simp [step,disjoint,jump,Fin.sum_univ_succ,Prod.mk_add_mk,sub_eq_add_neg]
  ring

theorem disjoint_reflect (p : ℝ) (f : ℤ × ℤ → ℝ) (u v : ℤ) :
    reflectAvg (step (disjoint p) jump f) (u,v) =
      step (disjoint p) jump (reflectAvg f) (u,v) := by
  simp only [reflectAvg, disjoint_step, neg_add, sub_eq_add_neg, neg_neg]
  ring_nf

theorem walk_reflect (p : ℝ) (f : ℤ × ℤ → ℝ) (m : ℕ) (x : ℤ × ℤ) :
    reflectAvg (walk (disjoint p) (slope p) jump f 0 m) x =
    walk (disjoint p) (slope p) jump (reflectAvg f) 0 m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rcases x with ⟨u,v⟩
    simp only [walk, zero_mul, add_zero]
    rw [disjoint_reflect, funext ih]

theorem absZ_sym_first (j : ℤ) :
    (absZ (j+1)-absZ j)+(absZ (-j+1)-absZ (-j)) = if j=0 then 2 else 0 := by
  rcases lt_trichotomy j 0 with h|h|h
  · have ha : j+1 ≤ 0 := by omega
    have hb : 0 ≤ -j+1 := by omega
    have hc : 0 ≤ -j := by omega
    simp [absZ,abs_of_nonpos ha,abs_of_nonpos h.le,abs_of_nonneg hb,
      abs_of_nonneg hc,h.ne]
  · subst j
    norm_num [absZ]
  · have ha : 0 ≤ j+1 := by omega
    have hb : -j+1 ≤ 0 := by omega
    have hc : -j ≤ 0 := by omega
    simp [absZ,abs_of_nonneg ha,abs_of_nonneg h.le,abs_of_nonpos hb,
      abs_of_nonpos hc,h.ne']

theorem reflect_first_product (p : ℝ) (u v : ℤ) :
    reflectAvg (step (slope p) jump edgeProduct) (u,v) =
      if u=0 ∧ v=0 then p else 0 := by
  simp only [reflectAvg, shared_first_product]
  calc
    _ = p/4 * ((absZ (u+1)-absZ u)+(absZ (-u+1)-absZ (-u))) *
      ((absZ (v+1)-absZ v)+(absZ (-v+1)-absZ (-v))) := by ring
    _ = _ := by rw [absZ_sym_first,absZ_sym_first]; split_ifs <;> simp_all <;> ring

theorem shared_first_at_zero (p : ℝ) (m : ℕ) :
    HasDerivAt (fun s => walk (disjoint p) (slope p) jump edgeProduct s (m+1) (0,0))
      (((m+1:ℕ):ℝ) * walk (disjoint p) (slope p) jump
        (fun x => if x.1=0 ∧ x.2=0 then p else 0) 0 m (0,0)) 0 := by
  have h := walk_deriv (disjoint p) (slope p) jump edgeProduct 0 m (0,0)
  rw [step_walk] at h
  have hr (f : ℤ × ℤ → ℝ) : reflectAvg f (0,0) = f (0,0) := by simp [reflectAvg]; ring
  have hrw := walk_reflect p (step (slope p) jump edgeProduct) m (0,0)
  rw [hr] at hrw
  have hs : reflectAvg (step (slope p) jump edgeProduct) =
      (fun x => if x.1=0 ∧ x.2=0 then p else 0) := by
    funext ⟨u,v⟩
    exact reflect_first_product p u v
  rw [hrw,hs] at h
  exact h

def disjointLabel (m : ℕ) : Fin (m+4) → ℤ × ℤ := Fin.cases (1,0)
  (Fin.cases (0,1) (Fin.cases (-1,0) (Fin.cases (0,-1) (fun _ => (0,0)))))

def adjacentLabel (m : ℕ) : Fin (m+3) → ℤ × ℤ := Fin.cases (1,1)
  (Fin.cases (-1,0) (Fin.cases (0,-1) (fun _ => (0,0))))

theorem disjoint_uniform (m : ℕ) (f : ℤ × ℤ → ℝ) (u v : ℤ) :
    step (disjoint (((m:ℝ)+4)⁻¹)) jump f (u,v) =
    (∑ i : Fin (m+4), f ((u,v)+disjointLabel m i)) / ((m:ℝ)+4) := by
  rw [disjoint_step]
  simp [disjointLabel, Fin.sum_univ_succ, Prod.mk_add_mk, sub_eq_add_neg]
  have h : (m:ℝ)+4 ≠ 0 := by positivity
  field_simp
  <;> ring

theorem adjacent_uniform (m : ℕ) (f : ℤ × ℤ → ℝ) (u v : ℤ) :
    step (fun i => disjoint (((m:ℝ)+3)⁻¹) i + slope (((m:ℝ)+3)⁻¹) i) jump f (u,v) =
    (∑ i : Fin (m+3), f ((u,v)+adjacentLabel m i)) / ((m:ℝ)+3) := by
  simp [step, disjoint, jump, slope, adjacentLabel, Fin.sum_univ_succ, Prod.mk_add_mk,
    sub_eq_add_neg]
  have h : (m:ℝ)+3 ≠ 0 := by positivity
  field_simp
  <;> ring

theorem uniform_words {L : Type*} [Fintype L] (J : L → G) (a b : ι → ℝ)
    (δ : ι → G) (t : ℝ)
    (hs : ∀ (f : G → ℝ) (x : G), step (fun i => a i+t*b i) δ f x =
        (∑ i : L, f (x + J i))/(Fintype.card L : ℝ))
    (N : ℕ) (f : G → ℝ) (x : G) :
    walk a b δ f t N x =
      (∑ l : Fin N → L, f (x + ∑ j : Fin N, J (l j)))/(Fintype.card L : ℝ)^N := by
  induction N generalizing x with
  | zero => simp [walk]
  | succ N ih =>
    change step (fun i => a i+t*b i) δ (walk a b δ f t N) x = _
    rw [hs]
    simp_rw [ih]
    let e := Fin.consEquiv (fun _ : Fin (N+1) => L)
    rw [← e.sum_comp (fun l => f (x + ∑ j : Fin (N+1), J (l j))),
      Fintype.sum_prod_type]
    simp only [e, Fin.consEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, add_assoc, Nat.succ_eq_add_one, pow_succ, div_eq_mul_inv,
      mul_inv_rev, Finset.sum_mul, mul_assoc, mul_comm]
    simp only [Finset.mul_sum]

theorem disjoint_uniform_words (m N : ℕ) (f : ℤ × ℤ → ℝ) (x : ℤ × ℤ) :
    walk (disjoint (((m:ℝ)+4)⁻¹)) (slope (((m:ℝ)+4)⁻¹)) jump f 0 N x =
      (∑ l : Fin N → Fin (m+4), f (x + ∑ j, disjointLabel m (l j)))/((m:ℝ)+4)^N := by
  have hs (g : ℤ × ℤ → ℝ) (y : ℤ × ℤ) :
      step (fun i => disjoint (((m:ℝ)+4)⁻¹) i + 0*slope (((m:ℝ)+4)⁻¹) i) jump g y =
      (∑ i, g (y+disjointLabel m i))/(Fintype.card (Fin (m+4)) : ℝ) := by
    rcases y with ⟨u,v⟩
    simpa using disjoint_uniform m g u v
  simpa using uniform_words (disjointLabel m) _ _ jump 0 hs N f x

theorem adjacent_uniform_words (m N : ℕ) (f : ℤ × ℤ → ℝ) (x : ℤ × ℤ) :
    walk (disjoint (((m:ℝ)+3)⁻¹)) (slope (((m:ℝ)+3)⁻¹)) jump f 1 N x =
      (∑ l : Fin N → Fin (m+3), f (x + ∑ j, adjacentLabel m (l j)))/((m:ℝ)+3)^N := by
  have hs (g : ℤ × ℤ → ℝ) (y : ℤ × ℤ) :
      step (fun i => disjoint (((m:ℝ)+3)⁻¹) i + 1*slope (((m:ℝ)+3)⁻¹) i) jump g y =
      (∑ i, g (y+adjacentLabel m i))/(Fintype.card (Fin (m+3)) : ℝ) := by
    rcases y with ⟨u,v⟩
    simpa using adjacent_uniform m g u v
  simpa using uniform_words (adjacentLabel m) _ _ jump 1 hs N f x

theorem walk_continuous (a b : ι → ℝ) (δ : ι → G) (f : G → ℝ) (k : ℕ) (x : G) :
    Continuous (fun s => walk a b δ f s k x) := by
  cases k with
  | zero => exact continuous_const
  | succ k =>
    exact continuous_iff_continuousAt.mpr fun t => (walk_deriv a b δ f t k x).continuousAt

theorem finite_interpolation_identity (p : ℝ) (m : ℕ) :
    walk (disjoint p) (slope p) jump edgeProduct 1 (m+2) (0,0) =
      walk (disjoint p) (slope p) jump edgeProduct 0 (m+2) (0,0) +
      ((m+2:ℕ):ℝ) * walk (disjoint p) (slope p) jump
        (fun y => if y.1=0 ∧ y.2=0 then p else 0) 0 (m+1) (0,0) +
      ∫ t : ℝ in 0..1, (1-t) * (((m+2 : ℕ) : ℝ)*((m+1 : ℕ) : ℝ) *
        walk (disjoint p) (slope p) jump
          (fun y => if y.1 = -1 ∧ y.2 = -1 then 4*p^2 else 0) t m (0,0)) := by
  let H := fun t => walk (disjoint p) (slope p) jump edgeProduct t (m+2) (0,0)
  let D := fun t => ((m+2:ℕ):ℝ) * step (slope p) jump
    (walk (disjoint p) (slope p) jump edgeProduct t (m+1)) (0,0)
  let W := fun t => ((m+2 : ℕ) : ℝ)*((m+1 : ℕ) : ℝ) * walk (disjoint p) (slope p) jump
      (fun y => if y.1 = -1 ∧ y.2 = -1 then 4*p^2 else 0) t m (0,0)
  have hH (t : ℝ) : HasDerivAt H (D t) t :=
    walk_deriv (disjoint p) (slope p) jump edgeProduct t (m+1) (0,0)
  have hD (t : ℝ) : HasDerivAt D (W t) t := shared_second_derivative p t m (0,0)
  have h0 := (hH 0).unique (shared_first_at_zero p (m+1))
  have hW : Continuous W :=
    continuous_const.mul (walk_continuous (disjoint p) (slope p) jump _ m (0,0))
  have hc : Continuous (fun t : ℝ => (1-t)*W t) :=
    (continuous_const.sub continuous_id).mul hW
  have hd (t : ℝ) : HasDerivAt (fun t => H t + (1-t)*D t) ((1-t)*W t) t := by
    have gz : HasDerivAt (fun s : ℝ => 1-s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    apply ((hH t).add (gz.mul (hD t))).congr_deriv
    change D t + (-1*D t+(1-t)*W t) = _
    ring
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ : t ∈ Set.uIcc (0:ℝ) 1) => hd t) (hc.intervalIntegrable 0 1)
  simp only [sub_self, zero_mul, add_zero, sub_zero, one_mul] at hh
  change H 1 = H 0 + _ + ∫ t : ℝ in 0..1, (1-t)*W t
  rw [hh, ← h0]
  ring

theorem walk_eigen (a b : ι → ℝ) (δ : ι → G) (t c : ℝ) (f : G → ℝ)
    (he : ∀ x, step (fun i => a i + t*b i) δ f x = c*f x)
    (m : ℕ) (x : G) : walk a b δ f t m x = c^m * f x := by
  induction m generalizing x with
  | zero => simp [walk]
  | succ m ih =>
    simp only [walk,funext ih,step_count,he,pow_succ]
    ring

noncomputable def cosinePair (r s : ℝ) (k : ℤ × ℤ) : ℝ :=
  Real.cos ((k.1:ℝ)*r)*Real.cos ((k.2:ℝ)*s)

noncomputable def disjointSymbol (p r s : ℝ) : ℝ :=
  1-2*p*(1-Real.cos r)-2*p*(1-Real.cos s)

theorem disjoint_cos_eigen (p r s : ℝ) (x : ℤ × ℤ) :
    step (disjoint p) jump (cosinePair r s) x = disjointSymbol p r s * cosinePair r s x := by
  rcases x with ⟨u,v⟩
  rw [disjoint_step]
  simp only [cosinePair,disjointSymbol,Int.cast_add,Int.cast_one,Int.cast_sub,add_mul,sub_mul,
    one_mul,Real.cos_add,Real.cos_sub]
  ring

theorem disjoint_characteristic (p r s : ℝ) (m : ℕ) :
    walk (disjoint p) (slope p) jump (cosinePair r s) 0 m (0,0) =
      (disjointSymbol p r s)^m := by
  have h := walk_eigen (disjoint p) (slope p) jump 0 (disjointSymbol p r s) (cosinePair r s)
    (by simpa using disjoint_cos_eigen p r s) m (0,0)
  simpa [cosinePair] using h

end OMA.MultinomialSharedSteps

namespace OMA.MultinomialDiscreteFourier

open MeasureTheory Real

noncomputable def kernel : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | k+2, t => 2*kernel (k+1) t-kernel k t+2*Real.cos (((k+1:ℕ):ℝ)*t)

theorem kernel_continuous (k : ℕ) : Continuous (kernel k) := by
  induction k using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_const
  | more k h₀ h₁ =>
    exact ((continuous_const.mul h₁).sub h₀).add
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))

theorem kernel_times (k : ℕ) (t : ℝ) :
    (1-Real.cos t)*kernel k t = 1-Real.cos ((k:ℝ)*t) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [kernel]
  | one => simp [kernel]
  | more k h₀ h₁ =>
    have hc : Real.cos (((k:ℝ)+2)*t) + Real.cos ((k:ℝ)*t) =
        2 * Real.cos (((k:ℝ)+1)*t) * Real.cos t := by
      have hp : ((k:ℝ)+1)*t+t=((k:ℝ)+2)*t := by ring
      have hm : ((k:ℝ)+1)*t-t=(k:ℝ)*t := by ring
      rw [← hp, ← hm, Real.cos_add, Real.cos_sub]
      ring
    simp only [Nat.cast_add, Nat.cast_one] at h₁
    simp only [kernel, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    linear_combination -h₀ + 2*h₁ + hc

theorem integral_cos_nat_succ (k : ℕ) :
    (∫ t : ℝ in -Real.pi..Real.pi, Real.cos (((k+1 : ℕ) : ℝ)*t)) = 0 := by
  let c : ℝ := (k+1:ℕ)
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hder (t : ℝ) : HasDerivAt (fun t : ℝ => Real.sin (c*t)) (Real.cos (c*t)*c) t := by
    exact (hasDerivAt_const_mul c).sin
  have hi : Continuous (fun t : ℝ => Real.cos (c*t)*c) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
    (hi.intervalIntegrable (μ := volume) (-Real.pi) Real.pi)
  rw [intervalIntegral.integral_mul_const, mul_neg, Real.sin_neg] at h
  dsimp [c] at h
  rw [Real.sin_nat_mul_pi, neg_zero, sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_right hc

theorem kernel_integral (k : ℕ) :
    (∫ t : ℝ in -Real.pi..Real.pi, kernel k t) = 2*Real.pi*(k:ℝ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [kernel]
  | one => simp [kernel]; ring
  | more k h₀ h₁ =>
    have hC : Continuous (fun t : ℝ => Real.cos (((k+1:ℕ):ℝ)*t)) := by fun_prop
    have ha := (continuous_const.mul (kernel_continuous (k+1)) :
      Continuous (fun t : ℝ => 2*kernel (k+1) t)).intervalIntegrable (μ := volume) (-Real.pi) Real.pi
    have hb := (kernel_continuous k).intervalIntegrable (μ := volume) (-Real.pi) Real.pi
    have hc := (continuous_const.mul hC :
      Continuous (fun t : ℝ => 2*Real.cos (((k+1:ℕ):ℝ)*t))).intervalIntegrable (μ := volume) (-Real.pi) Real.pi
    change (∫ t : ℝ in -Real.pi..Real.pi, (2*kernel (k+1) t-kernel k t)+
      2*Real.cos (((k+1:ℕ):ℝ)*t)) = _
    have he := intervalIntegral.integral_add (ha.sub hb) hc
    have he₂ := intervalIntegral.integral_sub ha hb
    simp only [Pi.mul_apply, Pi.sub_apply] at he he₂
    rw [he, he₂,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h₀,h₁,
      integral_cos_nat_succ]
    push_cast
    ring

theorem kernel_int_times (d : ℤ) (t : ℝ) :
    (1-Real.cos t)*kernel d.natAbs t=1-Real.cos ((d:ℝ)*t) := by
  rw [kernel_times]
  rw [Nat.cast_natAbs, Int.cast_abs]
  rcases le_total 0 (d:ℝ) with hp|hn
  · rw [abs_of_nonneg hp]
  · rw [abs_of_nonpos hn, neg_mul, Real.cos_neg]

theorem disjoint_power_difference (a b : ℝ) (m : ℕ) :
    (1-a-b)^(m+1) - ((1-a)*(1-b))^(m+1) =
      -(a*b)*((m+1:ℕ):ℝ)*(∫ u : ℝ in 0..1, (1-a-b+u*(a*b))^m) := by
  let f := fun u : ℝ => 1-a-b+u*(a*b)
  have hd (u : ℝ) : HasDerivAt f (a*b) u := by
    simpa [f] using (((hasDerivAt_id u).mul_const (a*b)).const_add (1-a-b))
  have hh (u : ℝ) : HasDerivAt (fun t => (f t)^(m+1))
      ((((m+1:ℕ):ℝ)*(a*b))*(f u)^m) u := by
    apply ((hd u).pow (m+1)).congr_deriv
    simp
    ring
  have hc : Continuous (fun u : ℝ => (((m+1:ℕ):ℝ)*(a*b))*(f u)^m) := by
    dsimp [f]; fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hh t)
    (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at h
  dsimp [f] at h
  have hOne : 1-a-b+1*(a*b)=(1-a)*(1-b) := by ring
  rw [hOne, zero_mul, add_zero] at h
  linear_combination h

end OMA.MultinomialDiscreteFourier
namespace OMA.MultinomialSharedSteps

open OMA.MultinomialDiscreteFourier

noncomputable def disjointMean (p : ℝ) (N : ℕ) :
    (ℤ × ℤ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := walk (disjoint p) (slope p) jump f 0 N (0,0)
  map_add' f g := by
    have hA (m : ℕ) (x : ℤ × ℤ) :
        walk (disjoint p) (slope p) jump (f+g) 0 m x =
        walk (disjoint p) (slope p) jump f 0 m x +
        walk (disjoint p) (slope p) jump g 0 m x := by
      induction m generalizing x with
      | zero => rfl
      | succ m ih => simp only [walk, step, ih, mul_add, Finset.sum_add_distrib]
    exact hA N (0,0)
  map_smul' c f := by
    have hA (m : ℕ) (x : ℤ × ℤ) :
        walk (disjoint p) (slope p) jump (c•f) 0 m x =
        c*walk (disjoint p) (slope p) jump f 0 m x := by
      induction m generalizing x with
      | zero => rfl
      | succ m ih => simp only [walk,funext ih,step_count]
    exact hA N (0,0)

theorem disjoint_mass (p : ℝ) (N : ℕ) :
    disjointMean p N 1 = 1 := by
  have h := disjoint_characteristic p 0 0 N
  have he : cosinePair 0 0 = 1 := by funext x; simp [cosinePair]
  simpa [disjointMean,he,disjointSymbol] using h

noncomputable def pairCov (E : (ℤ × ℤ → ℝ) →ₗ[ℝ] ℝ) (f g : ℤ × ℤ → ℝ) : ℝ :=
  E (f*g) - E f * E g

theorem cov_scale (E : (ℤ × ℤ → ℝ) →ₗ[ℝ] ℝ) (a b : ℝ) (f g : ℤ × ℤ → ℝ) :
    pairCov E (a•f) (b•g) = a*b*pairCov E f g := by
  have h : (a•f)*(b•g) = (a*b)•(f*g) := by
    funext x; simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul];ring
  simp only [pairCov,h,map_smul,smul_eq_mul]
  ring

theorem cov_complement (E : (ℤ × ℤ → ℝ) →ₗ[ℝ] ℝ) (hE : E 1=1) (f g : ℤ × ℤ → ℝ) :
    pairCov E (1-f) (1-g) = pairCov E f g := by
  have h : (1-f)*(1-g) = 1-f-g+f*g := by ring
  simp only [pairCov,h,map_sub,map_add,hE]
  ring

theorem disjoint_kernel_covariance (p r s : ℝ) (N : ℕ) :
    (1-Real.cos r)*(1-Real.cos s)*pairCov (disjointMean p N)
      (fun x => kernel x.1.natAbs r) (fun x => kernel x.2.natAbs s) =
      disjointSymbol p r s ^ N - (disjointSymbol p r 0)^N*(disjointSymbol p 0 s)^N := by
  let K : ℤ × ℤ → ℝ := fun x => kernel x.1.natAbs r
  let L : ℤ × ℤ → ℝ := fun x => kernel x.2.natAbs s
  let A : ℤ × ℤ → ℝ := fun x => Real.cos ((x.1:ℝ)*r)
  let B : ℤ × ℤ → ℝ := fun x => Real.cos ((x.2:ℝ)*s)
  have hK : (1-Real.cos r) • K = 1-A := by
    funext x;exact kernel_int_times x.1 r
  have hL : (1-Real.cos s) • L = 1-B := by
    funext x;exact kernel_int_times x.2 s
  have hA : cosinePair r 0 = A := by funext x; simp [A,cosinePair]
  have hB : cosinePair 0 s = B := by funext x; simp [B,cosinePair]
  have hAB : cosinePair r s = A*B := rfl
  have get (i j : ℝ) : disjointMean p N (cosinePair i j) = disjointSymbol p i j ^ N :=
    disjoint_characteristic p i j N
  change (1-Real.cos r)*(1-Real.cos s)*pairCov (disjointMean p N) K L = _
  rw [←cov_scale,hK,hL,cov_complement _ (disjoint_mass p N),pairCov,←hAB,←hA,←hB,
    get,get,get]

end OMA.MultinomialSharedSteps
namespace OMA.MultinomialSharedSteps

open OMA.MultinomialDiscreteFourier MeasureTheory

theorem disjoint_covariance_local (p r s : ℝ) (m : ℕ) (hr : 1-Real.cos r ≠ 0)
    (hs : 1-Real.cos s ≠ 0) :
    pairCov (disjointMean p (m+1)) (fun x => kernel x.1.natAbs r)
      (fun x => kernel x.2.natAbs s) =
    -4*p^2*((m+1:ℕ):ℝ)*∫ u : ℝ in 0..1, (1-2*p*(1-Real.cos r)-2*p*(1-Real.cos s)+
       u*((2*p*(1-Real.cos r))*(2*p*(1-Real.cos s))))^m := by
  have ht := disjoint_kernel_covariance p r s (m+1)
  have hi := disjoint_power_difference (2*p*(1-Real.cos r)) (2*p*(1-Real.cos s)) m
  simp only [disjointSymbol, Real.cos_zero, sub_self, mul_zero, sub_zero, ←mul_pow] at ht
  rw [hi] at ht
  apply mul_left_cancel₀ (mul_ne_zero hr hs)
  rw [ht]
  ring

variable {ι : Type*} [Fintype ι] {G : Type*} [AddCommMonoid G]

theorem kernel_walk_time_continuous (a b : ι → ℝ) (δ : ι → G) (s : ℝ) (k : ℕ)
    (f : ℝ → G → ℝ) (hf : ∀ x, Continuous (fun u => f u x)) (x : G) :
    Continuous (fun u => walk a b δ (f u) s k x) := by
  induction k generalizing x with
  | zero => exact hf x
  | succ k ih =>
    change Continuous (fun u => ∑ i, (a i+s*b i)*walk a b δ (f u) s k (x+δ i))
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (ih (x+δ i))

theorem walk_exchange (a b : ι → ℝ) (δ : ι → G) (s : ℝ) (k : ℕ)
    (f : ℝ → G → ℝ) (hf : ∀ x, Continuous (fun u => f u x))
    (l r : ℝ) (x : G) :
    (∫ u : ℝ in l..r, walk a b δ (f u) s k x) =
    walk a b δ (fun y => ∫ u : ℝ in l..r, f u y) s k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [walk,step]
    have h (i : ι) : Continuous (fun u => (a i+s*b i)*walk a b δ (f u) s k (x+δ i)) :=
      continuous_const.mul (kernel_walk_time_continuous a b δ s k f hf _)
    rw [intervalIntegral.integral_finsetSum (fun i _ => (h i).intervalIntegrable l r)]
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul, ih]

theorem disjoint_mean_continuous (p : ℝ) (N : ℕ) (f : ℝ → ℤ × ℤ → ℝ)
    (hf : ∀ x, Continuous (fun t => f t x)) :
    Continuous (fun t => disjointMean p N (f t)) :=
  kernel_walk_time_continuous _ _ _ _ _ f hf _

theorem disjoint_mean_exchange (p : ℝ) (N : ℕ) (f : ℝ → ℤ × ℤ → ℝ)
    (hf : ∀ x, Continuous (fun t => f t x)) (l r : ℝ) :
    (∫ t : ℝ in l..r, disjointMean p N (f t)) =
      disjointMean p N (fun x => ∫ t : ℝ in l..r, f t x) :=
  walk_exchange _ _ _ _ _ f hf _ _ _

end OMA.MultinomialSharedSteps

namespace OMA.MultinomialSharedSteps

open OMA.MultinomialDiscreteFourier MeasureTheory

theorem pairCov_comm (E : (ℤ × ℤ → ℝ) →ₗ[ℝ] ℝ) (f g : ℤ × ℤ → ℝ) :
    pairCov E f g = pairCov E g f := by rw [pairCov,pairCov,mul_comm f g,mul_comm (E f) (E g)]

theorem disjoint_cov_exchange (p : ℝ) (N : ℕ) (f : ℤ × ℤ → ℝ) (g : ℝ → ℤ × ℤ → ℝ)
    (hg : ∀ x, Continuous (fun t => g t x)) (l r : ℝ) :
    (∫ t : ℝ in l..r, pairCov (disjointMean p N) f (g t)) =
      pairCov (disjointMean p N) f (fun x => ∫ t : ℝ in l..r, g t x) := by
  have hm (x : ℤ × ℤ) : Continuous (fun t : ℝ => (f*g t) x) := continuous_const.mul (hg x)
  have hi := (disjoint_mean_continuous p N _ hm).intervalIntegrable (μ:=volume) l r
  have hc := (continuous_const.mul (disjoint_mean_continuous p N _ hg) :
    Continuous (fun t => disjointMean p N f * disjointMean p N (g t))).intervalIntegrable (μ:=volume) l r
  simp only [pairCov]
  change IntervalIntegrable (fun t => disjointMean p N f * disjointMean p N (g t)) volume l r at hc
  rw [intervalIntegral.integral_sub hi hc, intervalIntegral.integral_const_mul,
    disjoint_mean_exchange p N g hg, disjoint_mean_exchange p N _ hm]
  congr 1
  apply congrArg
  funext x
  exact intervalIntegral.integral_const_mul _ _

theorem average_kernel_cov (p : ℝ) (N : ℕ) :
    (∫ r : ℝ in -Real.pi..Real.pi, ∫ s : ℝ in -Real.pi..Real.pi,
      pairCov (disjointMean p N) (fun x => kernel x.1.natAbs r)
        (fun x => kernel x.2.natAbs s)) =
     (2*Real.pi)^2 * pairCov (disjointMean p N) (fun x => absZ x.1) (fun x => absZ x.2) := by
  let K (r : ℝ) (x : ℤ × ℤ) := kernel x.1.natAbs r
  let L (s : ℝ) (x : ℤ × ℤ) := kernel x.2.natAbs s
  have kInt (d : ℤ) : (∫ r : ℝ in -Real.pi..Real.pi, kernel d.natAbs r) = 2*Real.pi*absZ d := by
    rw [kernel_integral, Nat.cast_natAbs];rfl
  have right (r : ℝ) : (∫ s : ℝ in -Real.pi..Real.pi, pairCov (disjointMean p N) (K r) (L s)) =
      pairCov (disjointMean p N) ((2*Real.pi)•(fun x : ℤ × ℤ => absZ x.2)) (K r) := by
    rw [disjoint_cov_exchange p N (K r) L (fun _ => kernel_continuous _) _ _, pairCov_comm]
    congr 1
    funext x
    exact kInt x.2
  change (∫ r : ℝ in -Real.pi..Real.pi, ∫ s : ℝ in -Real.pi..Real.pi,
    pairCov (disjointMean p N) (K r) (L s)) = _
  simp_rw [right]
  rw [disjoint_cov_exchange p N _ K (fun _ => kernel_continuous _) _ _]
  have hleft : (fun x => ∫ r : ℝ in -Real.pi..Real.pi, K r x) =
      (2*Real.pi)•(fun x : ℤ × ℤ => absZ x.1) := funext (fun x => kInt x.1)
  rw [hleft,cov_scale,pairCov_comm (disjointMean p N) (fun x => absZ x.2),pow_two]

theorem disjoint_covariance_integral (p : ℝ) (m : ℕ) :
    (2*Real.pi)^2 * pairCov (disjointMean p (m+1)) (fun x => absZ x.1) (fun x => absZ x.2) =
    ∫ r : ℝ in -Real.pi..Real.pi, ∫ s : ℝ in -Real.pi..Real.pi,
      -4*p^2*((m+1:ℕ):ℝ)*∫ u : ℝ in 0..1, (1-2*p*(1-Real.cos r)-2*p*(1-Real.cos s)+
       u*((2*p*(1-Real.cos r))*(2*p*(1-Real.cos s))))^m := by
  have hfreq : ∀ᵐ t : ℝ, t ∈ Set.uIoc (-Real.pi) Real.pi → 1-Real.cos t ≠ 0 := by
    filter_upwards [volume.ae_ne (0:ℝ)] with t ht
    intro hm hc
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hm
    apply ht
    apply (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hm.1,Real.pi_pos])
      (by linarith [hm.2,Real.pi_pos])).mp
    linarith
  rw [←average_kernel_cov]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hfreq] with r hr
  intro hrmem
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hfreq] with s hs
  intro hsmem
  exact disjoint_covariance_local p r s m (hr hrmem) (hs hsmem)

end OMA.MultinomialSharedSteps
end

section
namespace BanicFourier

theorem complex_power_difference {a b : ℂ} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r)
    (m : ℕ) : ‖a^(m+1) - b^(m+1)‖ ≤ (m+1 : ℕ)*r^m*‖a-b‖ := by
  have hr : 0 ≤ r := (norm_nonneg _).trans ha
  induction m with
  | zero => simp
  | succ m ih =>
    have h : a^(m+1+1)-b^(m+1+1) = a*(a^(m+1)-b^(m+1)) + b^(m+1)*(a-b) := by ring
    rw [h]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 := mul_le_mul ha ih (norm_nonneg _) hr
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg b) hb (m+1)) (norm_nonneg (a-b))
    refine (add_le_add h1 h2).trans ?_
    push_cast
    rw [pow_succ]
    ring_nf
    rfl

theorem complex_power_one {b : ℂ} (hb : ‖b‖ ≤ 1) (k : ℕ) :
    ‖1-b^k‖ ≤ k*‖1-b‖ := by
  cases k with
  | zero => simp
  | succ k => simpa using complex_power_difference (a:=1) (b:=b) (r:=1) (by simp) hb k

theorem complex_damp {z : ℂ} (hz : ‖z‖^2 ≤ -z.re) :
    ‖1+z‖ ≤ Real.exp (z.re/2) ∧ ‖Complex.exp z‖ ≤ Real.exp (z.re/2) ∧ ‖z‖ ≤ 1 := by
  have hRe : z.re ≤ 0 := by nlinarith [sq_nonneg ‖z‖]
  have hn : ‖1+z‖^2 = 1 + 2*z.re + ‖z‖^2 := by
    rw [Complex.sq_norm, Complex.normSq_add,Complex.sq_norm]; simp; ring
  have he : (Real.exp (z.re/2))^2 = Real.exp z.re := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast; ring
  refine ⟨?_,?_,?_⟩
  · nlinarith [Real.add_one_le_exp z.re,Real.exp_pos (z.re/2)]
  · rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by linarith)
  · have habs : -z.re ≤ ‖z‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm z)
    nlinarith [norm_nonneg z]

theorem deleted_power_compare {N k : ℕ} (hN : 6 ≤ N) (hk : k ≤ 2)
    (z : ℂ) (hz : ‖z‖^2 ≤ -z.re) :
    ‖(1+z)^(N-k) - Complex.exp ((N:ℂ)*z)‖ ≤
      Real.exp (N*z.re/4) * (N*‖z‖^2 + 4*‖z‖) := by
  obtain ⟨hm,hb,hs⟩ := complex_damp hz
  let b := Complex.exp z
  let r := Real.exp (z.re/2)
  let d := N-k-1
  have hdk : d+1 = N-k := by dsimp [d]; omega
  have hsplit : d+1+k=N := by dsimp [d]; omega
  have hN' : (6:ℝ) ≤ N := by exact_mod_cast hN
  have hkd : (k:ℝ) ≤ 2 := by exact_mod_cast hk
  have hD : (d:ℝ) + 1 + k = N := by exact_mod_cast hsplit
  have hRe : z.re ≤ 0 := by nlinarith [sq_nonneg ‖z‖]
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hrpow : r^d ≤ Real.exp (N*z.re/4) := by
    dsimp [r]
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    have hc : (N:ℝ)/2 ≤ d := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (neg_nonneg.mpr hRe)]
  have hbpow : ‖b^(d+1)‖ ≤ Real.exp (N*z.re/4) := by
    rw [norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) hb _).trans ?_
    rw [pow_succ]
    exact (mul_le_of_le_one_right (pow_nonneg hr0 _) hr1).trans hrpow
  have hgap : ‖(1+z)-b‖ ≤ ‖z‖^2 := by
    rw [norm_sub_rev]
    convert Complex.norm_exp_sub_one_sub_id_le hs using 1
    congr 1; dsimp [b]; ring
  have hlin : ‖1-b‖ ≤ 2*‖z‖ := by
    rw [norm_sub_rev]; exact Complex.norm_exp_sub_one_le hs
  have e : b^(d+1)-b^N = b^(d+1)*(1-b^k) := by
    conv_lhs => rhs; rw [← hsplit,pow_add]
    ring
  calc
    _ = ‖(1+z)^(d+1)-b^N‖ := by rw [hdk,Complex.exp_nat_mul]
    _ ≤ ‖(1+z)^(d+1)-b^(d+1)‖ + ‖b^(d+1)-b^N‖ := by
      simpa only [dist_eq_norm] using dist_triangle ((1+z)^(d+1)) (b^(d+1)) (b^N) 
    _ ≤ (((d+1:ℕ):ℝ) * r^d * ‖(1+z)-b‖) +
          ‖b^(d+1)‖ * (k*‖1-b‖) := by
      apply add_le_add (complex_power_difference hm hb _)
      rw [e,norm_mul]
      exact mul_le_mul_of_nonneg_left (complex_power_one (hb.trans hr1) _) (norm_nonneg _)
    _ ≤ ((N:ℝ)*Real.exp (N*z.re/4)*‖z‖^2) +
          Real.exp (N*z.re/4) * (2*(2*‖z‖)) := by
      apply add_le_add
      · apply mul_le_mul _ hgap (norm_nonneg _) (by positivity)
        apply mul_le_mul _ hrpow (pow_nonneg hr0 _) (by positivity)
        push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k]
      · exact mul_le_mul hbpow (mul_le_mul hkd hlin (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring
theorem scaled_compare {N k : ℕ} (hN : 6 ≤ N) (hk : k ≤ 2) (z : ℂ) (u v : ℝ)
    (h₁ : ‖z‖^2 ≤ -z.re) (h₂ : N*z.re ≤ -u) (h₃ : N*‖z‖ ≤ v) :
    ‖(1+z)^(N-k) - Complex.exp ((N:ℂ)*z)‖ ≤
      Real.exp (-u/4) / N * (v^2 + 4*v) := by
  have hpos : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hv : 0 ≤ v := (mul_nonneg hpos.le (norm_nonneg _)).trans h₃
  have hp : (N:ℝ)*‖z‖^2 + 4*‖z‖ ≤ (v^2+4*v)/N := by
    apply (le_div_iff₀ hpos).mpr
    nlinarith [sq_le_sq' (by nlinarith [norm_nonneg z, mul_nonneg hpos.le (norm_nonneg z)] : -v ≤ (N:ℝ)*‖z‖) h₃]
  calc
    _ ≤ _ := deleted_power_compare hN hk z h₁
    _ ≤ Real.exp (-u/4) * ((v^2+4*v)/N) := mul_le_mul
        (Real.exp_le_exp.mpr (by linarith)) hp (by positivity) (Real.exp_nonneg _)
    _ = _ := by ring
end BanicFourier

namespace BanicFourier
open scoped BigOperators
noncomputable section
private def centeredUnitCharacter (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*Complex.I)-1
private theorem jump_re (t : ℝ) : (centeredUnitCharacter t).re = Real.cos t-1 := by
  simp [centeredUnitCharacter,Complex.exp_mul_I,Complex.cos_ofReal_re,Complex.sin_ofReal_re]
private theorem jump_norm (t : ℝ) : ‖centeredUnitCharacter t‖^2 = -2*(centeredUnitCharacter t).re := by
  rw [jump_re,Complex.sq_norm]
  simp [centeredUnitCharacter,Complex.normSq_apply,Complex.exp_mul_I,Complex.cos_ofReal_re,Complex.sin_ofReal_re]
  nlinarith [Real.sin_sq_add_cos_sq t]
private theorem jump_taylor (t : ℝ) : ‖centeredUnitCharacter t-(t:ℂ)*Complex.I‖ ≤ 3*t^2 := by
  have ht : ‖(t:ℂ)*Complex.I‖ = |t| := by simp
  by_cases h : |t| ≤ 1
  · have hh := Complex.norm_exp_sub_one_sub_id_le (x:=(t:ℂ)*Complex.I) (ht.trans_le h)
    change ‖centeredUnitCharacter t-(t:ℂ)*Complex.I‖ ≤ _ at hh
    rw [ht, sq_abs] at hh
    nlinarith [sq_nonneg t]
  · have hx : ‖centeredUnitCharacter t‖ ≤ 2 := by
      have := norm_sub_le (Complex.exp ((t:ℂ)*Complex.I)) 1
      norm_num [centeredUnitCharacter] at this ⊢
      exact this
    have hw := norm_sub_le (centeredUnitCharacter t) ((t:ℂ)*Complex.I)
    rw [ht] at hw
    nlinarith [mul_nonneg (show 0 ≤ |t|-1 by linarith) (show 0 ≤ |t|+2 by positivity),sq_abs t]

private def symbol {ι : Type*} [Fintype ι] (w θ : ι → ℝ) : ℂ := ∑ i, (w i : ℂ) * centeredUnitCharacter (θ i)

private theorem symbol_dissipation {ι : Type*} [Fintype ι] (w θ : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ‖symbol w θ‖^2 ≤ (∑ i, w i)*(-2*(symbol w θ).re) := by
  have h1 : ‖symbol w θ‖ ≤ ∑ i, w i*‖centeredUnitCharacter (θ i)‖ := by
    unfold symbol
    simpa [norm_mul,Real.norm_eq_abs,abs_of_nonneg,hw] using
      norm_sum_le (Finset.univ : Finset ι) (fun i => (w i : ℂ)*centeredUnitCharacter (θ i))
  have h2 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (r:=fun i => w i*‖centeredUnitCharacter (θ i)‖)
    (f:=w) (g:=fun i => w i*‖centeredUnitCharacter (θ i)‖^2) Finset.univ (fun i _ => hw i)
    (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (fun i _ => by ring_nf; rfl)
  refine ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2).trans_eq ?_
  congr 1
  rw [symbol, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [jump_norm]
  simp [Complex.mul_re]
  ring

private theorem symbol_size {ι : Type*} [Fintype ι] (w θ : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h0 : ∑ i, w i*θ i=0) : ‖symbol w θ‖ ≤ 3*∑ i,w i*(θ i)^2 := by
  have hzero : ∑ i,(w i : ℂ)*((θ i:ℂ)*Complex.I)=0 := by
    simp_rw [← mul_assoc,← Complex.ofReal_mul]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum,h0]; simp
  have eq : symbol w θ = ∑ i,(w i : ℂ)*(centeredUnitCharacter (θ i)-(θ i:ℂ)*Complex.I) := by
    simp only [mul_sub,Finset.sum_sub_distrib,hzero,sub_zero,symbol]
  rw [eq, Finset.mul_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [norm_mul]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw _)]
  have := mul_le_mul_of_nonneg_left (jump_taylor (θ i)) (hw i)
  linarith

private def weights (s : ℝ) : Fin 5 → ℝ := ![1-s,1-s,1,1,s]
private def phases (u v : ℝ) : Fin 5 → ℝ := ![u,v,-u,-v,u+v]
def fiveJumpSymbol (s u v : ℝ) : ℂ := symbol (weights s) (phases u v)

theorem fiveJump_bounds (s u v : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hu : |u| ≤ Real.pi) (hv : |v| ≤ Real.pi) :
    ‖fiveJumpSymbol s u v‖^2 ≤ 8*(-(fiveJumpSymbol s u v).re) ∧
    (fiveJumpSymbol s u v).re ≤ -(2/Real.pi^2)*(u^2+v^2) ∧
    ‖fiveJumpSymbol s u v‖ ≤ 9*(u^2+v^2) := by
  have hw (i) : 0 ≤ weights s i := by fin_cases i <;> simp [weights] <;> linarith
  have hsum : ∑ i, weights s i = 4-s := by simp [weights,Fin.sum_univ_succ]; ring
  have hzero : ∑ i, weights s i*phases u v i=0 := by simp [weights,phases,Fin.sum_univ_succ]; ring
  have h2 : (∑ i, weights s i*(phases u v i)^2) ≤ 3*(u^2+v^2) := by
    simp [weights,phases,Fin.sum_univ_succ]
    nlinarith [mul_nonneg hs0 (sq_nonneg (u-v)),mul_nonneg (sub_nonneg.mpr hs1) (sq_nonneg u),
       mul_nonneg (sub_nonneg.mpr hs1) (sq_nonneg v)]
  have hcos : (fiveJumpSymbol s u v).re ≤ -(2/Real.pi^2)*(u^2+v^2) := by
    simp [fiveJumpSymbol,symbol,weights,phases,Fin.sum_univ_succ,Complex.mul_re,jump_re]
    nlinarith [Real.cos_le_one_sub_mul_cos_sq hu,Real.cos_le_one_sub_mul_cos_sq hv,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs1) (sub_nonpos.mpr (Real.cos_le_one u)),
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs1) (sub_nonpos.mpr (Real.cos_le_one v)),
      mul_nonpos_of_nonneg_of_nonpos hs0 (sub_nonpos.mpr (Real.cos_le_one (u+v)))]
  have hneg : (fiveJumpSymbol s u v).re ≤ 0 := hcos.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))
  refine ⟨?_,hcos,?_⟩
  · have h := symbol_dissipation (weights s) (phases u v) hw
    rw [hsum] at h
    change ‖fiveJumpSymbol s u v‖^2 ≤ (4-s)*(-2*(fiveJumpSymbol s u v).re) at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hs0 hneg]
  · exact (symbol_size _ _ hw hzero).trans (by linarith)

theorem fiveJump_characteristic_compare {N n k : ℕ} (hN : 6 ≤ N) (hn : 16 ≤ n)
    (hk : k ≤ 2) (s u v : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hu : |u| ≤ Real.pi) (hv : |v| ≤ Real.pi) :
    let J := fiveJumpSymbol s u v
    let z := J / (n:ℂ)
    let W := ((N:ℝ)/n)*(u^2+v^2)
    ‖(1+z)^(N-k) - Complex.exp ((N:ℂ)*z)‖ ≤
      Real.exp (-(2/Real.pi^2)*W/4) / N * ((9*W)^2 + 4*(9*W)) := by
  let J := fiveJumpSymbol s u v
  let z := J/(n:ℂ)
  let W := ((N:ℝ)/n)*(u^2+v^2)
  have hn' : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hNn : 0 ≤ (N:ℝ)/n := by positivity
  have hre : z.re = J.re/(n:ℝ) := by
    change (J / ((n:ℝ):ℂ)).re = _
    rw [Complex.div_ofReal_re]
  have hnorm : ‖z‖ = ‖J‖/(n:ℝ) := by simp [z]
  obtain ⟨h1,h2,h3⟩ := fiveJump_bounds s u v hs0 hs1 hu hv
  change ‖J‖^2 ≤ 8*(-J.re) at h1
  change J.re ≤ -(2/Real.pi^2)*(u^2+v^2) at h2
  change ‖J‖ ≤ 9*(u^2+v^2) at h3
  have hj : J.re ≤ 0 := by nlinarith [sq_nonneg ‖J‖]
  have hz : ‖z‖^2 ≤ -z.re := by
    rw [hnorm,hre, div_pow, ← neg_div]
    have ha : ‖J‖^2 ≤ -J.re*n :=
      h1.trans (by nlinarith [mul_nonneg (neg_nonneg.mpr hj) (show 0 ≤ (n:ℝ)-8 by linarith)])
    calc
      _ ≤ (-J.re*n)/(n:ℝ)^2 := div_le_div_of_nonneg_right ha (sq_nonneg _)
      _ = _ := by field_simp
  have hReW : N*z.re ≤ -((2/Real.pi^2)*W) := by
    rw [hre]; dsimp [W]
    calc
      _ = ((N:ℝ)/n)*J.re := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hNn
      _ = _ := by ring
  have hAbsW : N*‖z‖ ≤ 9*W := by
    rw [hnorm]; dsimp [W]
    calc
      _ = ((N:ℝ)/n)*‖J‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hNn
      _ = _ := by ring
  simpa only [neg_mul] using scaled_compare hN hk z ((2/Real.pi^2)*W) (9*W) hz hReW hAbsW
end
end BanicFourier
end

section
namespace BanicFourier
open MeasureTheory Set OMA.MultinomialSharedSteps
open scoped BigOperators
noncomputable section
def walkSymbol {ι : Type*} [Fintype ι] (w : ι → ℝ) (δ : ι → ℤ × ℤ) (p : ℝ × ℝ) : ℂ :=
  ∑ i, (w i : ℂ)*latticeChar (δ i) p

theorem continuous_latticeChar (j : ℤ × ℤ) : Continuous (latticeChar j) := by
  unfold latticeChar latticeChar1; fun_prop

theorem continuous_walkSymbol {ι : Type*} [Fintype ι] (w : ι → ℝ) (δ : ι → ℤ × ℤ) :
    Continuous (walkSymbol w δ) := by
  unfold walkSymbol
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_latticeChar _))

theorem latticeChar_add (x y : ℤ × ℤ) (p : ℝ × ℝ) :
    latticeChar x p * latticeChar y p = latticeChar (x+y) p := by
  simpa [sub_neg_eq_add, add_comm] using latticeChar_sub y (-x) p

theorem walk_integral_law {ι : Type*} [Fintype ι] (a b : ι → ℝ) (δ : ι → ℤ × ℤ)
    (s : ℝ) (j x : ℤ × ℤ) (m : ℕ) :
    ∫ p in square, latticeChar (x-j) p * (walkSymbol (fun i => a i+s*b i) δ p)^m =
      (2*Real.pi:ℂ)^2*(walk a b δ (fun v => if v=j then 1 else 0) s m x : ℝ) := by
  classical
  let w := fun i => a i+s*b i
  let ψ := walkSymbol w δ
  let K : ℂ := (2*Real.pi:ℂ)^2
  have hB : IsCompact square := isCompact_Icc.prod isCompact_Icc
  induction m generalizing x with
  | zero =>
    simp only [pow_zero,mul_one,walk]
    rw [integral_latticeChar]
    by_cases h : x=j <;> simp [h,sub_eq_zero]
  | succ m ih =>
    have point (p : ℝ×ℝ) :
        latticeChar (x-j) p*(ψ p)^(m+1) =
        ∑ i, (w i:ℂ)*(latticeChar (x+δ i-j) p*(ψ p)^m) := by
      rw [pow_succ]
      change _*(_*(∑ i, (w i:ℂ)*latticeChar (δ i) p)) = _
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hh : x+δ i-j = (x-j)+δ i := by abel
      rw [hh,← latticeChar_add]; ring
    change (∫ p in square, latticeChar (x-j) p*(ψ p)^(m+1)) = _
    simp_rw [point]
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
      change (∑ i, (w i:ℂ)*(∫ p in square, latticeChar (x+δ i-j) p*(walkSymbol _ δ p)^m)) = _
      simp only [walk,step,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih (x+δ i)]
      dsimp [w]; ring
    · intro i _
      have h : Continuous (fun p => (w i:ℂ)*(latticeChar (x+δ i-j) p*(ψ p)^m)) :=
        continuous_const.mul ((continuous_latticeChar _).mul ((continuous_walkSymbol _ _).pow m))
      exact h.continuousOn.integrableOn_compact hB

theorem interpolated_symbol (p s u v : ℝ) :
    walkSymbol (fun i => disjoint p i+s*slope p i) jump (u,v) =
      1+(p:ℂ)*fiveJumpSymbol s u v := by
  change (∑ i : Fin 6, (((disjoint p i+s*slope p i):ℝ):ℂ)*latticeChar (jump i) (u,v)) =
    1+(p:ℂ)*∑ i : Fin 5, ((![1-s,1-s,1,1,s] i : ℝ):ℂ)*
      (Complex.exp (((![u,v,-u,-v,u+v] i : ℝ):ℂ)*Complex.I)-1)
  simp [Fin.sum_univ_succ, disjoint,OMA.MultinomialSharedSteps.slope,jump,latticeChar,latticeChar1,
    add_mul,Complex.exp_add,mul_comm Complex.I,Complex.exp_neg]
  ring
end
end BanicFourier
end

section
namespace OMA.PoissonJumpLaw

open MeasureTheory ProbabilityTheory BanicFourier
open scoped NNReal BigOperators

noncomputable def markedLaw {ι : Type*} [Fintype ι] (rate : ι → ℝ≥0) (J : ι → ℤ × ℤ) :
    Measure (ℤ × ℤ) :=
  (Measure.pi (fun i => poissonMeasure (rate i))).map (fun v : ι → ℕ => ∑ i, v i • J i)

instance {ι : Type*} [Fintype ι] (rate : ι → ℝ≥0) (J : ι → ℤ × ℤ) :
    IsProbabilityMeasure (markedLaw rate J) :=
  Measure.isProbabilityMeasure_map (by exact Measurable.of_discrete.aemeasurable)

theorem latticeChar_nsmul (k : ℕ) (z : ℤ × ℤ) (p : ℝ × ℝ) :
    latticeChar (k • z) p = (latticeChar z p)^k := by
  induction k with
  | zero => simp [latticeChar,latticeChar1]
  | succ k ih => rw [succ_nsmul, ←latticeChar_add, ih, pow_succ]

theorem latticeChar_sum {ι : Type*} (s : Finset ι) (z : ι → ℤ × ℤ) (p : ℝ × ℝ) :
    latticeChar (∑ i ∈ s, z i) p = ∏ i ∈ s,latticeChar (z i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [latticeChar,latticeChar1]
  | insert i s hi ih => simp only [Finset.sum_insert hi,Finset.prod_insert hi,←latticeChar_add,ih]

theorem poisson_pow_integral (u : ℝ≥0) (z : ℂ) :
    (∫ n : ℕ, z^n ∂poissonMeasure u) = Complex.exp ((u:ℂ)*(z-1)) := by
  rw [integral_poissonMeasure]
  calc
    _ = ∑' n : ℕ, (Real.exp (-(u:ℝ)):ℂ)*(((u:ℂ)*z)^n/(n.factorial:ℂ)) := by
      congr 1
      funext n
      simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,
        Complex.ofReal_natCast,mul_pow]
      ring
    _ = (Real.exp (-(u:ℝ)):ℂ)*Complex.exp ((u:ℂ)*z) := by
      rw [tsum_mul_left,(NormedSpace.expSeries_div_hasSum_exp ((u:ℂ)*z)).tsum_eq,
        Complex.exp_eq_exp_ℂ]
    _ = _ := by rw [Complex.ofReal_exp,←Complex.exp_add];congr 1;push_cast;ring

theorem marked_transform {ι : Type*} [Fintype ι] (rate : ι → ℝ≥0) (J : ι → ℤ × ℤ)
    (p : ℝ × ℝ) :
    latticeTransform (markedLaw rate J) p =
      Complex.exp (∑ i, (rate i:ℂ)*(latticeChar (J i) p-1)) := by
  classical
  rw [latticeTransform,markedLaw,integral_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable]
  simp only [latticeChar_sum,latticeChar_nsmul]
  rw [integral_fintype_prod_eq_prod (fun i (n:ℕ) => (latticeChar (J i) p)^n)]
  simp only [poisson_pow_integral,Complex.exp_sum]

end OMA.PoissonJumpLaw
end

section
namespace OMA.PoissonEdgeMix
open MeasureTheory ProbabilityTheory OMA.MultinomialSharedSteps
open scoped NNReal BigOperators

noncomputable def wt (s : ℝ) (i : Fin 6) := disjoint (1/4) i+s*MultinomialSharedSteps.slope (1/4) i

lemma wt_nonneg {s : ℝ} (h : s ∈ Set.Icc (0:ℝ) 1) (i : Fin 6) : 0 ≤ wt s i := by
  fin_cases i <;> norm_num [wt,disjoint,MultinomialSharedSteps.slope] <;> linarith [h.1,h.2]

lemma wt_mass (s : ℝ) : ∑ i, wt s i = 1 := by
  simp [wt,disjoint,MultinomialSharedSteps.slope,Fin.sum_univ_succ]
  ring

noncomputable def avg (s : ℝ) (m : ℕ) (f : ℤ × ℤ → ℝ) :=
  walk (disjoint (1/4)) (MultinomialSharedSteps.slope (1/4)) jump f s m (0,0)

def hit (j : ℤ) (y : ℤ × ℤ) : ℝ := if y.1 = j ∧ y.2 = j then 1 else 0

lemma hit_range (j : ℤ) (y : ℤ × ℤ) : 0 ≤ hit j y ∧ hit j y ≤ 1 := by
  simp [hit];split_ifs <;> norm_num

lemma walk_unit_range {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (m : ℕ)
    (f : ℤ × ℤ → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (x : ℤ × ℤ) :
    0 ≤ walk (disjoint (1/4)) (MultinomialSharedSteps.slope (1/4)) jump f s m x ∧
      walk (disjoint (1/4)) (MultinomialSharedSteps.slope (1/4)) jump f s m x ≤ 1 := by
  induction m generalizing x with
  | zero => exact hf x
  | succ m ih =>
    change 0 ≤ ∑ i, wt s i * walk _ _ jump f s m (x+jump i) ∧
      (∑ i, wt s i * walk _ _ jump f s m (x+jump i)) ≤ 1
    constructor
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (wt_nonneg hs i) (ih _).1
    · calc
        _ ≤ ∑ i, wt s i * 1 := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (ih _).2 (wt_nonneg hs i)
        _ = 1 := by simpa using wt_mass s

lemma avg_hit_range {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (m : ℕ) (j : ℤ) :
    0 ≤ avg s m (hit j) ∧ avg s m (hit j) ≤ 1 :=
  walk_unit_range hs m (hit j) (hit_range j) _

lemma avg_scale {s c : ℝ} {f : ℤ × ℤ → ℝ} (m : ℕ) :
    avg s m (fun x => c*f x) = c*avg s m f := by
  suffices h : ∀ x, walk (disjoint (1/4)) (MultinomialSharedSteps.slope (1/4)) jump (fun x => c*f x) s m x =
      c*walk (disjoint (1/4)) (MultinomialSharedSteps.slope (1/4)) jump f s m x from h _
  induction m with
  | zero => exact fun _ => rfl
  | succ m ih => intro x; simp only [walk,funext ih,step_count]

noncomputable def μ (r : ℝ≥0) (k : ℕ) : ℝ := (poissonMeasure r).real {k}

lemma mass_zero_le (r : ℝ≥0) (k : ℕ) : 0 ≤ μ r k := measureReal_nonneg

lemma mass_hasSum (r : ℝ≥0) : HasSum (μ r) 1 := by
  change HasSum (fun k => (poissonMeasure r).real {k}) 1
  simpa only [poissonMeasure_real_singleton] using hasSum_one_poissonMeasure r

lemma mass_shift (r : ℝ≥0) (k : ℕ) : μ r (k+1)*((k+1:ℕ):ℝ) = (r:ℝ)*μ r k := by
  rw [μ,μ,poissonMeasure_real_singleton,poissonMeasure_real_singleton,Nat.factorial_succ,pow_succ]
  have h1 : (k.factorial:ℝ) ≠ 0 := by positivity
  have h2 : ((k+1:ℕ):ℝ) ≠ 0 := by positivity
  push_cast
  field_simp <;> ring

noncomputable def poissonHit (r : ℝ≥0) (s : ℝ) (j : ℤ) : ℝ :=
  ∑' m : ℕ, μ r m * avg s m (hit j)

lemma poisson_hit_summable (r : ℝ≥0) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (j : ℤ) :
    Summable (fun m => μ r m * avg s m (hit j)) := by
  apply Summable.of_nonneg_of_le _ _ (mass_hasSum r).summable
  · intro m;exact mul_nonneg (mass_zero_le r m) (avg_hit_range hs m j).1
  · intro m;exact mul_le_of_le_one_right (mass_zero_le r m) (avg_hit_range hs m j).2

lemma exchange_hit (r : ℝ≥0) (j : ℤ) :
    HasSum (fun m : ℕ => μ r m * ∫ s : ℝ in 0..1, (1-s)*avg s m (hit j))
      (∫ s : ℝ in 0..1, (1-s)*poissonHit r s j) := by
  let f (m : ℕ) (s : ℝ) := μ r m * ((1-s)*avg s m (hit j))
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ:=volume) (a:=0) (b:=1) (F:=f) (f:=fun s => (1-s)*poissonHit r s j)
    (fun m _ => μ r m)
  have hm (m : ℕ) : Continuous (f m) :=
    continuous_const.mul ((continuous_const.sub continuous_id).mul
      (walk_continuous (disjoint (1/4)) (MultinomialSharedSteps.slope (1/4)) jump (hit j) m (0,0)))
  have hbound (m : ℕ) : ∀ᵐ s : ℝ, s ∈ Set.uIoc (0:ℝ) 1 → ‖f m s‖ ≤ μ r m := by
    apply ae_of_all;intro s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    obtain ⟨h₁,h₂⟩ := avg_hit_range (show s ∈ Set.Icc 0 1 from ⟨hs.1.le,hs.2⟩) m j
    have hs' : 0 ≤ 1-s := by linarith [hs.2]
    have hpos : 0 ≤ f m s := mul_nonneg (mass_zero_le r m) (mul_nonneg hs' h₁)
    rw [Real.norm_eq_abs,abs_of_nonneg hpos]
    exact mul_le_of_le_one_right (mass_zero_le r m) (mul_le_one₀ (by linarith [hs.1]) h₁ h₂)
  have hlim : ∀ᵐ t : ℝ, t ∈ Set.uIoc (0:ℝ) 1 →
      HasSum (fun n => f n t) ((1-t)*poissonHit r t j) := by
    apply ae_of_all;intro s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hz := (poisson_hit_summable r (show s ∈ Set.Icc 0 1 from ⟨hs.1.le,hs.2⟩) j).hasSum.mul_left (1-s)
    simpa only [f,poissonHit,mul_left_comm] using hz
  have hh := h (fun m => (hm m).aestronglyMeasurable) hbound
    (ae_of_all _ fun _ _ => (mass_hasSum r).summable) intervalIntegrable_const hlim
  simpa only [f,intervalIntegral.integral_const_mul] using hh

lemma avg_gain (m : ℕ) :
    avg 1 (m+2) edgeProduct - avg 0 (m+2) edgeProduct =
    (((m+2:ℕ):ℝ)/4) * avg 0 (m+1) (hit 0) +
      (((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/4) * ∫ s : ℝ in 0..1, (1-s)*avg s m (hit (-1)) := by
  have h := finite_interpolation_identity (1/4) m
  have f0 : (fun y : ℤ × ℤ => if y.1=0 ∧ y.2=0 then (1/4 : ℝ) else 0) =
      fun y => (1/4 : ℝ)*hit 0 y := by funext y; simp [hit]
  have f1 : (fun y : ℤ × ℤ => if y.1 = -1 ∧ y.2 = -1 then (4*(1/4)^2 : ℝ) else 0) =
      fun y => (1/4 : ℝ)*hit (-1) y := by funext y;simp [hit];split_ifs <;> norm_num
  rw [f0,f1] at h
  change avg 1 (m+2) edgeProduct = avg 0 (m+2) edgeProduct +
      _ * avg 0 (m+1) (fun y => (1/4 : ℝ)*hit 0 y) +
      ∫ t : ℝ in 0..1, (1-t)*((((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)) *
        avg t m (fun y => (1/4 : ℝ)*hit (-1) y)) at h
  simp_rw [avg_scale] at h
  have hfun : (fun t : ℝ => (1-t)*((((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)) *
      ((1/4)*avg t m (hit (-1))))) =
      fun t => (((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/4) * ((1-t)*avg t m (hit (-1))) := by
    funext;ring
  rw [show (∫ t : ℝ in 0..1, (1-t)*((((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)) *
      ((1/4)*avg t m (hit (-1))))) = (((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/4) *
      ∫ t : ℝ in 0..1,(1-t)*avg t m (hit (-1)) from
      congrArg (fun f : ℝ → ℝ => ∫ t : ℝ in 0..1, f t) hfun |>.trans
        (intervalIntegral.integral_const_mul _ _)] at h
  linarith

def pad (k : ℕ) (f : ℕ → ℝ) (n : ℕ) := if n < k then 0 else f (n-k)

lemma pad_hasSum {f : ℕ → ℝ} {a : ℝ} (k : ℕ) (h : HasSum f a) : HasSum (pad k f) a := by
  have hz : ∑ i ∈ Finset.range k, pad k f i = 0 :=
    Finset.sum_eq_zero (fun i hi => by simp [pad,Finset.mem_range.mp hi])
  rw [←hasSum_nat_add_iff' k,hz,sub_zero]
  simpa [pad] using h

theorem poisson_gain (r : ℝ≥0) :
    HasSum (fun m => μ r m*(avg 1 m edgeProduct - avg 0 m edgeProduct))
      (((r:ℝ)/4)*poissonHit r 0 0 +
        ((r:ℝ)^2/4)*(∫ s : ℝ in 0..1, (1-s)*poissonHit r s (-1))) := by
  let A (m : ℕ) := ((r:ℝ)/4)*(μ r m * avg 0 m (hit 0))
  let B (m : ℕ) := ((r:ℝ)^2/4)*(μ r m * ∫ s : ℝ in 0..1, (1-s)*avg s m (hit (-1)))
  have hA : HasSum A (((r:ℝ)/4)*poissonHit r 0 0) :=
    (poisson_hit_summable r (show (0:ℝ) ∈ Set.Icc 0 1 by simp) 0).hasSum.mul_left _
  have hB : HasSum B (((r:ℝ)^2/4)*(∫ s : ℝ in 0..1, (1-s)*poissonHit r s (-1))) :=
    (exchange_hit r (-1)).mul_left _
  have hs := (pad_hasSum 1 hA).add (pad_hasSum 2 hB)
  convert hs using 1
  funext n
  rcases n with _ | _ | m
  · simp [avg,walk,edgeProduct,absZ,pad]
  · have hz := mass_shift r 0
    norm_num [avg,walk,step,jump,edgeProduct,hit,absZ,Fin.sum_univ_succ,disjoint,
      MultinomialSharedSteps.slope,A,pad] at * <;> linarith
  · change μ r (m+2) * (avg 1 (m+2) edgeProduct - avg 0 (m+2) edgeProduct) =
      pad 1 A (m+2)+pad 2 B (m+2)
    rw [avg_gain]
    simp only [pad,show ¬ m+2<1 by omega,show ¬ m+2<2 by omega, ite_false,
      show m+2-1=m+1 by omega,show m+2-2=m by omega,A,B]
    have h₁ := mass_shift r (m+1)
    have h₂ := mass_shift r m
    linear_combination (avg 0 (m+1) (hit 0)/4)*h₁ +
      (((m+1:ℕ):ℝ)/4*(∫ s : ℝ in 0..1,(1-s)*avg s m (hit (-1))))*h₁ +
      ((r:ℝ)/4*(∫ s : ℝ in 0..1,(1-s)*avg s m (hit (-1))))*h₂

end OMA.PoissonEdgeMix
end

section
namespace BanicFourier
open MeasureTheory ProbabilityTheory Set OMA.MultinomialSharedSteps OMA.PoissonEdgeMix
open scoped NNReal BigOperators
noncomputable section

theorem poisson_complex_hasSum (r : ℝ≥0) (z : ℂ) :
    HasSum (fun m : ℕ => (μ r m : ℂ)*z^m) (Complex.exp ((r:ℂ)*(z-1))) := by
  have h : HasSum (fun m : ℕ => ((r:ℂ)*z)^m/(m.factorial:ℂ)) (Complex.exp ((r:ℂ)*z)) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp _
  have h' := h.mul_left (Complex.exp (-(r:ℂ)))
  rw [←Complex.exp_add,show -(r:ℂ)+(r:ℂ)*z=(r:ℂ)*(z-1) by ring] at h'
  have he (m : ℕ) : (μ r m:ℂ)*z^m = Complex.exp (-(r:ℂ))*(((r:ℂ)*z)^m/(m.factorial:ℂ)) := by
    rw [μ, poissonMeasure_real_singleton]
    push_cast
    rw [mul_pow]
    ring
  simpa only [he] using h'

theorem norm_walkSymbol_le_one {s : ℝ} (hs : s ∈ Icc 0 1) (p : ℝ × ℝ) :
    ‖walkSymbol (wt s) jump p‖ ≤ 1 := by
  unfold walkSymbol
  calc
    _ ≤ ∑ i : Fin 6, ‖(wt s i:ℂ)*latticeChar (jump i) p‖ := norm_sum_le _ _
    _ = 1 := by
      simpa only [norm_mul,norm_latticeChar,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (wt_nonneg hs _)] using wt_mass s

def atom (j v : ℤ × ℤ) : ℝ := if v=j then 1 else 0

def poissonWalkAtom (r : ℝ≥0) (s : ℝ) (j : ℤ×ℤ) : ℝ :=
  ∑' m, μ r m * avg s m (atom j)

theorem poisson_atom_summable (r : ℝ≥0) {s : ℝ} (hs : s ∈ Icc 0 1) (j : ℤ × ℤ) :
    Summable (fun m => μ r m * avg s m (atom j)) := by
  have ha (m : ℕ) : 0 ≤ avg s m (atom j) ∧ avg s m (atom j) ≤ 1 :=
    walk_unit_range hs m _ (by intro v; unfold atom; split <;> norm_num) _
  apply Summable.of_nonneg_of_le _ _ (mass_hasSum r).summable
  · intro m; exact mul_nonneg (mass_zero_le r m) (ha m).1
  · intro m; exact mul_le_of_le_one_right (mass_zero_le r m) (ha m).2

theorem poisson_walk_inversion_atom (r : ℝ≥0) {s : ℝ} (hs : s ∈ Icc 0 1) (j : ℤ×ℤ) :
    ∫ p in square, latticeChar (-j) p *
        Complex.exp (((r:ℂ)/4)*fiveJumpSymbol s p.1 p.2) =
      (2*Real.pi:ℂ)^2 * (poissonWalkAtom r s j : ℂ) := by
  let ν := (volume : Measure (ℝ × ℝ)).restrict square
  have hB : IsCompact square := isCompact_Icc.prod isCompact_Icc
  let : IsFiniteMeasure ν := ⟨by
    dsimp [ν]; rw [Measure.restrict_apply_univ]; exact hB.measure_lt_top⟩
  let χ := latticeChar (-j)
  let ψ := walkSymbol (wt s) jump
  let F := fun (m : ℕ) (p : ℝ×ℝ) => (μ r m:ℂ)*(χ p*(ψ p)^m)
  let f := fun (p : ℝ×ℝ) => χ p*Complex.exp ((r:ℂ)*(ψ p-1))
  have bound (m : ℕ) (p : ℝ×ℝ) : ‖F m p‖ ≤ μ r m := by
    simp only [F,χ,norm_mul, Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (mass_zero_le r m),
      norm_latticeChar,one_mul,norm_pow]
    exact mul_le_of_le_one_right (mass_zero_le r m)
      (pow_le_one₀ (norm_nonneg _) (norm_walkSymbol_le_one hs p))
  have h := hasSum_integral_of_dominated_convergence
    (μ:=ν) (F:=F) (f:=f) (fun m _ => μ r m)
    (fun m => (continuous_const.mul ((continuous_latticeChar _).mul
      ((continuous_walkSymbol _ _).pow m))).aestronglyMeasurable)
    (fun m => ae_of_all _ (bound m))
    (ae_of_all _ (fun _ => (mass_hasSum r).summable))
    (by simpa only [(mass_hasSum r).tsum_eq] using (integrable_const (μ:=ν) (1:ℝ)))
    (ae_of_all _ (fun p => by simpa only [F,f,mul_left_comm] using
      (poisson_complex_hasSum r (ψ p)).mul_left (χ p)))
  have hi (m : ℕ) : (∫ p, F m p ∂ν) =
      (2*Real.pi:ℂ)^2*(((μ r m*avg s m (atom j)):ℝ):ℂ) := by
    change (∫ p in square, (μ r m:ℂ)*(χ p*(ψ p)^m)) = _
    rw [integral_const_mul]
    have hwalk := walk_integral_law (disjoint (1/4)) (OMA.MultinomialSharedSteps.slope (1/4))
      jump s j 0 m
    rw [zero_sub] at hwalk
    change (μ r m:ℂ)*(∫ p in square, latticeChar (-j) p *
          (walkSymbol (fun i => disjoint (1/4) i + s*OMA.MultinomialSharedSteps.slope (1/4) i) jump p)^m) = _
    rw [hwalk]
    push_cast
    unfold avg atom
    rw [show (0:ℤ×ℤ) = (0,0) from rfl]
    ring
  simp_rw [hi] at h
  have hpo : HasSum (fun m : ℕ => (((μ r m*avg s m (atom j)):ℝ):ℂ)) (poissonWalkAtom r s j:ℂ) :=
    Complex.hasSum_ofReal.mpr (poisson_atom_summable r hs j).hasSum
  have hh := h.unique (hpo.mul_left ((2*Real.pi:ℂ)^2))
  convert hh using 2
  funext p
  dsimp [f,ψ,χ,wt]
  rw [show walkSymbol (wt s) jump p = 1+((1/4:ℝ):ℂ)*fiveJumpSymbol s p.1 p.2 from interpolated_symbol _ _ _ _]
  push_cast
  congr 2 <;> ring

theorem poisson_walk_inversion (r : ℝ≥0) {s : ℝ} (hs : s ∈ Icc 0 1) (j : ℤ) :
    ∫ p in square, latticeChar (-(j,j)) p *
        Complex.exp (((r:ℂ)/4)*fiveJumpSymbol s p.1 p.2) =
      (2*Real.pi:ℂ)^2 * (poissonHit r s j : ℂ) := by
  have he : atom (j,j) = hit j := by funext v; simp [atom, hit,Prod.ext_iff]
  simpa only [poissonWalkAtom,poissonHit,he] using poisson_walk_inversion_atom r hs (j,j)

end
end BanicFourier
end

section
noncomputable section
namespace OMA.PoissonJumpLaw
open MeasureTheory ProbabilityTheory BanicFourier OMA.PoissonEdgeMix OMA.MultinomialSharedSteps
open scoped NNReal BigOperators

lemma atom_eq_of_transform (r : ℝ≥0) {s : ℝ} (hs : s ∈ Set.Icc 0 1) (ν : Measure (ℤ×ℤ))
    [IsFiniteMeasure ν] (hν : ∀ p, latticeTransform ν p = Complex.exp
      ((r:ℂ)/4*fiveJumpSymbol s p.1 p.2)) (j : ℤ×ℤ) :
    ν.real {j} = poissonWalkAtom r s j := by
  have h1 := lattice_fourier_inversion ν j
  simp_rw [hν] at h1
  have h2 := (poisson_walk_inversion_atom r hs j).symm.trans h1
  have hpi : (2*Real.pi:ℂ)^2 ≠ 0 := by
    apply pow_ne_zero
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [mul_comm] at h2
  exact_mod_cast (mul_right_cancel₀ hpi h2).symm

def separate : Fin 4 → ℤ×ℤ := ![(1,0),(0,1),(-1,0),(0,-1)]
end OMA.PoissonJumpLaw
end
end

section
noncomputable section
namespace OMA.PoissonJumpLaw
open MeasureTheory ProbabilityTheory BanicFourier OMA.PoissonEdgeMix OMA.MultinomialSharedSteps
open scoped NNReal BigOperators

theorem walk_atom_hasSum {ι : Type*} [Fintype ι] (a b : ι → ℝ) (δ : ι → ℤ×ℤ)
    (s : ℝ) (m : ℕ) (x : ℤ×ℤ) (f : ℤ×ℤ→ℝ) :
    HasSum (fun z => walk a b δ (atom z) s m x * f z) (walk a b δ f s m x) := by
  induction m generalizing x with
  | zero =>
    have h := hasSum_ite_eq' x (f x)
    convert h using 1
    · funext z
      by_cases hz : x=z
      · subst z; simp [atom,walk]
      · simp [atom,walk,hz]
    · rfl
  | succ m ih =>
    have h := hasSum_sum (s:=Finset.univ) (fun i _ =>
      (ih (x+δ i)).mul_left (a i+s*b i))
    simpa only [walk,step,Finset.sum_mul,mul_assoc] using h

lemma edge_nonneg (x : ℤ×ℤ) : 0 ≤ edgeProduct x := by
  unfold edgeProduct absZ; positivity

lemma coord_step (x : ℤ) (v : ℤ) (hv : |v| ≤ 1) : absZ (x+v) ≤ absZ x+1 := by
  unfold absZ; exact_mod_cast (abs_add_le x v).trans (add_le_add_right hv _)

lemma walk_edge_range {s : ℝ} (hs : s ∈ Set.Icc 0 1) (m : ℕ) (x : ℤ×ℤ) :
    let w := walk (disjoint (1/4)) (MultinomialSharedSteps.slope (1/4)) jump edgeProduct s m x
    0 ≤ w ∧ w ≤ (absZ x.1 + m)*(absZ x.2 + m) := by
  dsimp only
  induction m generalizing x with
  | zero => exact ⟨edge_nonneg _,by simp [walk,edgeProduct]⟩
  | succ m ih =>
    change 0 ≤ ∑ i, wt s i * walk _ _ jump edgeProduct s m (x+jump i) ∧
      (∑ i, wt s i * walk _ _ jump edgeProduct s m (x+jump i)) ≤ _
    constructor
    · exact Finset.sum_nonneg (fun i _ => mul_nonneg (wt_nonneg hs i) (ih _).1)
    · let B := (absZ x.1 + ↑(m+1 : ℕ))*(absZ x.2+ ↑(m+1 : ℕ))
      calc
        _ ≤ ∑ i, wt s i * B := by
          apply Finset.sum_le_sum;intro i _
          apply mul_le_mul_of_nonneg_left _ (wt_nonneg hs i)
          apply (ih _).2.trans
          have h₁ : |(jump i).1| ≤ 1 := by fin_cases i <;> norm_num [jump]
          have h₂ : |(jump i).2| ≤ 1 := by fin_cases i <;> norm_num [jump]
          apply mul_le_mul
          · simp only [Prod.fst_add,Nat.cast_add,Nat.cast_one]; linarith [coord_step x.1 (jump i).1 h₁]
          · simp only [Prod.snd_add,Nat.cast_add,Nat.cast_one]; linarith [coord_step x.2 (jump i).2 h₂]
          · unfold absZ; positivity
          · unfold absZ; positivity
        _ = B := by rw [←Finset.sum_mul,wt_mass,one_mul]

lemma poisson_square_moment (r : ℝ≥0) :
    Summable (fun m : ℕ => μ r m * (m:ℝ)^2) := by
  have h1 : Summable (fun m:ℕ => μ r m * (m:ℝ)) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [mass_shift] using (mass_hasSum r).summable.mul_left (r:ℝ)
  apply (summable_nat_add_iff 1).mp
  have h := (h1.add (mass_hasSum r).summable).mul_left (r:ℝ)
  apply h.congr
  intro m
  rw [pow_two,←mul_assoc,mass_shift]
  push_cast;ring

lemma mix_edge_summable (r : ℝ≥0) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    Summable (fun m : ℕ => μ r m * avg s m edgeProduct) := by
  apply Summable.of_nonneg_of_le _ _ (poisson_square_moment r)
  · intro m;exact mul_nonneg (mass_zero_le r m) (walk_edge_range hs m (0,0)).1
  · intro m;apply mul_le_mul_of_nonneg_left _ (mass_zero_le r m)
    simpa [avg,absZ,pow_two] using (walk_edge_range hs m (0,0)).2

theorem walk_edge_expectation (r : ℝ≥0) {s : ℝ} (hs : s ∈ Set.Icc 0 1)
    (ν : Measure (ℤ×ℤ)) [IsFiniteMeasure ν] (hν : ∀ z,ν.real {z} = poissonWalkAtom r s z) :
    Integrable edgeProduct ν ∧
    (∫ z,edgeProduct z ∂ν) = ∑' m, μ r m * avg s m edgeProduct := by
  let F := fun (m:ℕ) (z:ℤ×ℤ) => μ r m * avg s m (atom z) * edgeProduct z
  have hrow (m:ℕ) : HasSum (F m) (μ r m * avg s m edgeProduct) := by
    simpa only [F,avg,mul_assoc] using (walk_atom_hasSum (disjoint (1/4))
      (MultinomialSharedSteps.slope (1/4)) jump s m (0,0) edgeProduct).mul_left (μ r m)
  have hcol (z:ℤ×ℤ) : HasSum (fun m=>F m z) (ν.real {z} * edgeProduct z) := by
    rw [hν];exact (poisson_atom_summable r hs z).hasSum.mul_right _
  have hn (q:ℕ×(ℤ×ℤ)) : 0 ≤ F q.1 q.2 := by
    have h := walk_unit_range hs q.1 (atom q.2)
      (by intro y;unfold atom;split <;> norm_num) (0,0)
    exact mul_nonneg (mul_nonneg (mass_zero_le r q.1) h.1) (edge_nonneg _)
  have hdouble : Summable (Function.uncurry F) := (summable_prod_of_nonneg hn).2
    ⟨fun m=>(hrow m).summable, by simpa only [(hrow _).tsum_eq] using mix_edge_summable r hs⟩
  have hweights : Summable (fun z=>ν.real {z} * edgeProduct z) := by
    have hh := ((summable_prod_of_nonneg (fun q => hn q.swap)).1 hdouble.prod_symm).2
    simpa only [Prod.swap, (hcol _).tsum_eq] using hh
  have hi : Integrable edgeProduct ν := by
    suffices h : Integrable edgeProduct (Measure.sum (fun z : ℤ×ℤ =>
      (ν {z}) • Measure.dirac z)) by simpa only [Measure.sum_smul_dirac] using h
    apply integrable_sum_dirac (fun _ => measure_ne_top _ _)
    simpa only [Real.norm_eq_abs,abs_of_nonneg (edge_nonneg _),measureReal_def] using hweights
  refine ⟨hi,?_⟩
  rw [integral_countable hi]
  simpa only [smul_eq_mul, (hcol _).tsum_eq, (hrow _).tsum_eq]
    using hdouble.tsum_comm

end OMA.PoissonJumpLaw
end
end

section
noncomputable section
namespace OMA.PoissonJumpLaw
open MeasureTheory ProbabilityTheory BanicFourier OMA.PoissonEdgeMix OMA.MultinomialSharedSteps
open scoped NNReal BigOperators

def G (t : ℝ≥0) (x : ℕ) := ∫ y : ℕ, |(x:ℝ)-y| ∂poissonMeasure t
def score (v : Fin 2 → ℕ) : ℝ := |(v 0:ℝ)-v 1|
def block : (Fin 2 ⊕ Fin 2) → ℤ×ℤ := Sum.elim ![(1,0),(-1,0)] ![(0,1),(0,-1)]
def wedge : Fin 3 → ℤ×ℤ := ![(1,1),(-1,0),(0,-1)]

lemma block_atom (t : ℝ≥0) (z : ℤ×ℤ) :
    (markedLaw (fun _ => t) block).real {z} = poissonWalkAtom (4*t) 0 z := by
  apply atom_eq_of_transform _ (by constructor <;> norm_num)
  intro p
  rw [marked_transform]
  change Complex.exp (∑ i:Fin 2⊕Fin 2,(t:ℂ)*(latticeChar (block i) p-1)) =
    Complex.exp (((↑(4*t:ℝ≥0)):ℂ)/4* ∑ i: Fin 5,
      ((![1-(0:ℝ),1-0,1,1,0] i:ℝ):ℂ)*(Complex.exp (((![p.1,p.2,-p.1,-p.2,p.1+p.2] i:ℝ):ℂ)*Complex.I)-1))
  congr 1
  simp [block,Fintype.sum_sum_type,Fin.sum_univ_succ,latticeChar,latticeChar1,add_mul,Complex.exp_add,
    mul_comm Complex.I,Complex.exp_neg] <;> ring

lemma wedge_atom (t : ℝ≥0) (z : ℤ×ℤ) :
    (markedLaw (fun _ => t) wedge).real {z} = poissonWalkAtom (4*t) 1 z := by
  apply atom_eq_of_transform _ (by constructor <;> norm_num)
  intro p
  rw [marked_transform]
  change Complex.exp (∑ i:Fin 3,(t:ℂ)*(latticeChar (wedge i) p-1)) =
    Complex.exp (((↑(4*t:ℝ≥0)):ℂ)/4* ∑ i: Fin 5,
      ((![1-(1:ℝ),1-1,1,1,1] i:ℝ):ℂ)*(Complex.exp (((![p.1,p.2,-p.1,-p.2,p.1+p.2] i:ℝ):ℂ)*Complex.I)-1))
  congr 1
  simp [wedge,Fin.sum_univ_succ,latticeChar,latticeChar1,add_mul,Complex.exp_add,
    mul_comm Complex.I,Complex.exp_neg] <;> ring

lemma block_value (v : (Fin 2⊕Fin 2)→ℕ) :
    edgeProduct (∑ i, v i • block i) = score (v ∘ Sum.inl)*score (v ∘ Sum.inr) := by
  simp [score,edgeProduct,absZ,Fintype.sum_sum_type,block,Fin.sum_univ_succ,
    Prod.smul_fst,Prod.smul_snd,sub_eq_add_neg]

lemma wedge_value (v : Fin 3→ℕ) :
    edgeProduct (∑ i, v i • wedge i) = |(v 0:ℝ)-v 1| * |(v 0:ℝ)-v 2| := by
  simp [wedge,edgeProduct,absZ,Fin.sum_univ_succ,Prod.smul_fst,Prod.smul_snd,sub_eq_add_neg]

lemma pair_mean (t : ℝ≥0) : (∫ x,G t x ∂poissonMeasure t) = 2*t*SkellamEdge.w t := by
  rw [←SkellamEdge.skellam_abs_mean,integral_prod _ (SkellamEdge.skellam_abs_integrable t)]
  rfl

lemma block_mean (t : ℝ≥0) :
    (∫ z,edgeProduct z ∂markedLaw (fun _ => t) block) = (2*t*SkellamEdge.w t)^2 := by
  let ν := poissonMeasure t
  let ν₂ := Measure.pi (fun _ : Fin 2 => ν)
  rw [markedLaw,integral_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable]
  simp_rw [block_value]
  rw [←(measurePreserving_sumPiEquivProdPi_symm (fun _ : (Fin 2⊕Fin 2) => ν)).integral_comp']
  change (∫ p : (Fin 2 → ℕ) × (Fin 2 → ℕ), score p.1 * score p.2 ∂ν₂.prod ν₂) = _
  rw [integral_prod_mul,←pow_two]
  congr 1
  rw [←(measurePreserving_piFinTwo (fun _ : Fin 2 => ν)).symm.integral_comp']
  exact SkellamEdge.skellam_abs_mean t

lemma wedge_factor (t : ℝ≥0) (x : ℕ) :
    (∫ v : Fin 2→ℕ, |(x:ℝ)-v 0| * |(x:ℝ)-v 1|
      ∂Measure.pi (fun _ : Fin 2 => poissonMeasure t)) = (G t x)^2 := by
  rw [←(measurePreserving_piFinTwo (fun _ : Fin 2 => poissonMeasure t)).symm.integral_comp']
  change (∫ p : ℕ×ℕ, |(x:ℝ)-p.1| * |(x:ℝ)-p.2| ∂(poissonMeasure t).prod (poissonMeasure t)) = _
  rw [pow_two]
  exact integral_prod_mul (fun y:ℕ => |(x:ℝ)-y|) (fun y:ℕ => |(x:ℝ)-y|)

lemma wedge_mean (t : ℝ≥0) :
    Integrable (fun x => (G t x)^2) (poissonMeasure t) ∧
    (∫ z,edgeProduct z ∂markedLaw (fun _ => t) wedge) = ∫ x, (G t x)^2 ∂poissonMeasure t := by
  let ν := poissonMeasure t
  let ν₂ := Measure.pi (fun _ : Fin 2 => ν)
  let ν₃ := Measure.pi (fun _ : Fin 3 => ν)
  let M := (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => ν) 0).symm
  let f : (Fin 3 → ℕ)→ℝ := fun v => edgeProduct (∑ i,v i • wedge i)
  let F : (ℕ×(Fin 2→ℕ))→ℝ := fun p => |(p.1:ℝ)-p.2 0| * |(p.1:ℝ)-p.2 1|
  have he (p:ℕ×(Fin 2→ℕ)) : f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℕ) 0).symm p) = F p := by
    simp only [f,wedge_value,F,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
      Equiv.coe_fn_mk,Fin.insertNth_zero,Fin.cons_zero]
    rfl
  have h0 := (walk_edge_expectation (4*t) (s:=1) (by constructor <;> norm_num)
    _ (wedge_atom t)).1
  have hf : Integrable f ν₃ := (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
    Measurable.of_discrete.aemeasurable).mp h0
  have hF : Integrable F (ν.prod ν₂) := by
    have hh := (M.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hf
    simpa only [Function.comp_def,he] using hh
  have hi := hF.integral_prod_left
  have hinside (x : ℕ) : (∫ y : Fin 2→ℕ, F (x,y) ∂ν₂) = (G t x)^2 := wedge_factor t x
  refine ⟨by simpa only [hinside] using hi,?_⟩
  rw [markedLaw,integral_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable]
  change (∫ v, f v ∂ν₃) = _
  rw [← M.integral_comp']
  simp only [he]
  rw [integral_prod _ hF];simp only [hinside]; rfl

end OMA.PoissonJumpLaw
end
end

section
namespace OMA.SkellamEdge

open Real Set Filter MeasureTheory
open scoped Topology Interval

noncomputable def gauss (x : ℝ) := Real.exp (-(x^2))
noncomputable def cut (R : ℝ) : ℝ := ∫ x : ℝ in -R..R, gauss x

theorem cut_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ cut R :=
  intervalIntegral.integral_nonneg (by linarith) (fun _ _ => (Real.exp_pos _).le)

theorem cut_limit : Tendsto cut atTop (𝓝 (Real.sqrt Real.pi)) := by
  have hi : Integrable gauss := by
    unfold gauss
    simpa using (integrable_exp_neg_mul_sq (b:=1) zero_lt_one)
  have h := intervalIntegral_tendsto_integral (μ:=volume) (f:=gauss) hi
    tendsto_neg_atTop_atBot (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  have hv : (∫ x : ℝ, gauss x) = Real.sqrt Real.pi := by
    simpa [gauss] using integral_gaussian (1:ℝ)
  rw [hv] at h
  exact h

theorem lower_cut {R u : ℝ} (hR : 0 ≤ R) (hu : 0 < u) (hsmall : R/u ≤ 1) :
    ((2-(R/u)^2/2)*cut R)/(2*Real.pi) ≤ u*w (u^2) := by
  let d := R/u
  have hd : 0 ≤ d := div_nonneg hR hu.le
  have hp : d ≤ Real.pi := by dsimp only [d]; linarith [Real.two_le_pi]
  have hd' : 0 ≤ 2-d^2/2 := by nlinarith [mul_nonneg hd (show 0 ≤ 1-d from sub_nonneg.mpr hsmall),sq_nonneg (1-d)]
  let f : ℝ → ℝ := fun x => (1+Real.cos x)*phi (u^2) x
  have fc : Continuous f := by unfold f phi; fun_prop
  have fn (x : ℝ) : 0 ≤ f x := mul_nonneg (by linarith [Real.neg_one_le_cos x]) (Real.exp_pos _).le
  have less (x : ℝ) (hx : x ∈ Icc (-d) d) :
      (2-d^2/2)*gauss (u*x) ≤ f x := by
    have xx : x^2 ≤ d^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ d+x by linarith [hx.1])]
    have hh := Real.one_sub_sq_div_two_le_cos (x:=x)
    have he : gauss (u*x) ≤ phi (u^2) x := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hh)]
    exact mul_le_mul (by linarith) he (Real.exp_pos _).le (by linarith [Real.neg_one_le_cos x])
  have h1 := intervalIntegral.integral_mono_on (μ:=volume) (a := -d) (b := d)
    (f:=fun x => (2-d^2/2)*gauss (u*x)) (g:=f) (by linarith)
    ((show Continuous (fun x : ℝ => (2-d^2/2)*gauss (u*x)) by unfold gauss;fun_prop).intervalIntegrable _ _)
    (fc.intervalIntegrable _ _) less
  have h2 := intervalIntegral.integral_mono_interval (a := -d) (b := d) (c := -Real.pi) (d := Real.pi)
    (f:=f) (μ:=volume) (by linarith) (by linarith) hp
    (Filter.Eventually.of_forall fn) (fc.intervalIntegrable _ _)
  have hx : u*d = R := by dsimp [d];field_simp
  have hh := h1.trans h2
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left gauss hu.ne',
    mul_neg, hx] at hh
  rw [w_as_avg,avg]
  change ((2-d^2/2)*cut R)/(2*Real.pi) ≤ u*((∫ x : ℝ in -Real.pi..Real.pi,f x)/(2*Real.pi))
  dsimp only [smul_eq_mul] at hh
  change (2 - d^2/2) * (u⁻¹ * cut R) ≤ _ at hh
  have hfinal := mul_le_mul_of_nonneg_left hh hu.le
  calc
    _ = (u*((2-d^2/2)*(u⁻¹*cut R)))/(2*Real.pi) := by field_simp
    _ ≤ _ := by rw [←mul_div_assoc]; exact div_le_div_of_nonneg_right hfinal (by positivity)

theorem bracket_le_gaussian {t : ℝ} (ht : 0 < t) :
    bracket t ≤ 2-4/Real.pi := by
  have cutBound (R : ℝ) (hR : 0 ≤ R) : bracket t ≤ 2 - 4*(cut R / Real.pi)^2 := by
    let L := fun u : ℝ => ((2-(R/u)^2/2)*cut R)/(2*Real.pi)
    have hlim : Tendsto L atTop (𝓝 (cut R / Real.pi)) := by
      have hs : Tendsto (fun u : ℝ => R/u) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      have hh := (((tendsto_const_nhds (x:=(2:ℝ))).sub ((hs.pow 2).div_const 2)).mul_const (cut R)).div_const (2*Real.pi)
      convert! hh using 1
      simp
      field_simp
    have hle : ∀ᶠ u : ℝ in atTop, bracket t ≤ 2-4*(L u)^2 := by
      filter_upwards [eventually_ge_atTop (max (max t 1) R)] with u hu
      have hu1 : 1 ≤ u := le_trans (le_trans (le_max_right t 1) (le_max_left _ _)) hu
      have hup : 0 < u := by linarith
      have hRu : R/u ≤ 1 := (div_le_one hup).mpr (le_trans (le_max_right _ _) hu)
      have htu : t ≤ u^2 := by
        have htu' := le_trans (le_trans (le_max_left t 1) (le_max_left _ R)) hu
        nlinarith [mul_nonneg (show 0 ≤ u-1 by linarith) (show 0 ≤ u by linarith)]
      have hm := bracket_mono ht (sq_pos_of_pos hup) htu
      have hlow := lower_cut hR hup hRu
      have hL : 0 ≤ L u := by
        have hnu := div_nonneg hR hup.le
        have hds : (R/u)^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hRu) (show 0 ≤ 1+R/u by linarith)]
        dsimp [L];exact div_nonneg (mul_nonneg (by linarith) (cut_nonneg hR)) (by positivity)
      change L u ≤ u*w (u^2) at hlow
      change bracket t ≤ 2-(4*u^2*(w (u^2))^2+2*(p0 (u^2))^2) at hm
      nlinarith [sq_nonneg (p0 (u^2)),mul_nonneg (sub_nonneg.mpr hlow) (by linarith : 0 ≤ u*w (u^2)+L u)]
    exact ge_of_tendsto ((tendsto_const_nhds (x:=(2:ℝ))).sub ((hlim.pow 2).const_mul 4)) hle
  have h := ge_of_tendsto ((tendsto_const_nhds (x:=(2:ℝ))).sub (((cut_limit.div_const Real.pi).pow 2).const_mul 4))
    (Filter.eventually_atTop.2 ⟨0, fun R hR => cutBound R hR⟩)
  convert! h using 1
  field_simp [ne_of_gt Real.pi_pos]
  nlinarith [Real.sq_sqrt Real.pi_pos.le]

end OMA.SkellamEdge
end

section
noncomputable section
namespace OMA.PoissonJumpLaw
open MeasureTheory ProbabilityTheory BanicFourier OMA.PoissonEdgeMix OMA.MultinomialSharedSteps
open scoped NNReal BigOperators

def tie (v:Fin 2 → ℕ) : ℝ := if (v 0:ℤ)-(v 1:ℤ)=0 then 1 else 0

lemma block_point (v : (Fin 2⊕Fin 2)→ℕ) : ∑ i, v i • block i =
    ((v (.inl 0):ℤ)-v (.inl 1),(v (.inr 0):ℤ)-v (.inr 1)) := by
  ext <;> simp [Fintype.sum_sum_type,block,Fin.sum_univ_succ,sub_eq_add_neg]

lemma block_indicator (v : (Fin 2⊕Fin 2)→ℕ) :
    ({(0,0)}:Set (ℤ×ℤ)).indicator (1:ℤ×ℤ→ℝ) (∑ i,v i • block i)
      = tie (v ∘ Sum.inl)*tie (v ∘ Sum.inr) := by
  rw [block_point]
  simp only [Set.indicator_apply,Set.mem_singleton_iff,Prod.ext_iff,Pi.one_apply,tie,Function.comp_apply]
  split_ifs <;> simp_all

theorem disjoint_origin (t : ℝ≥0) : poissonHit (4*t) 0 0 = (SkellamEdge.p0 t)^2 := by
  have ha : atom ((0,0):ℤ×ℤ) = hit 0 := by funext v;simp [atom, hit,Prod.ext_iff]
  change (∑' m, μ (4*t) m*avg 0 m (hit 0)) = _
  rw [←ha]
  change poissonWalkAtom (4*t) 0 (0,0) = _
  rw [←block_atom,←integral_indicator_one (measurableSet_singleton ((0,0):ℤ×ℤ))]
  let ν := poissonMeasure t
  let ν₂ := Measure.pi (fun _ : Fin 2 => ν)
  rw [markedLaw,integral_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable]
  simp_rw [block_indicator]
  rw [←(measurePreserving_sumPiEquivProdPi_symm (fun _ : (Fin 2⊕Fin 2) => ν)).integral_comp']
  change (∫ p : (Fin 2 → ℕ) × (Fin 2 → ℕ), tie p.1 * tie p.2 ∂ν₂.prod ν₂) = _
  rw [integral_prod_mul,←pow_two]
  congr 1
  rw [←(measurePreserving_piFinTwo (fun _ : Fin 2 => ν)).symm.integral_comp']
  exact (SkellamEdge.p0_poisson t).symm

theorem variance_shared (t : ℝ≥0) :
    variance (G t) (poissonMeasure t) = (t:ℝ)*(SkellamEdge.p0 t)^2 +
      4*(t:ℝ)^2*(∫ s:ℝ in 0..1, (1-s)*poissonHit (4*t) s (-1)) := by
  have h1 := (walk_edge_expectation (4*t) (s:=1) (by constructor <;> norm_num)
    _ (wedge_atom t)).2
  have h0 := (walk_edge_expectation (4*t) (s:=0) (by constructor <;> norm_num)
    _ (block_atom t)).2
  have hh := (poisson_gain (4*t)).tsum_eq
  simp_rw [mul_sub] at hh
  rw [(mix_edge_summable _ (show (1:ℝ) ∈ Set.Icc 0 1 by simp)).tsum_sub
    (mix_edge_summable _ (show (0:ℝ) ∈ Set.Icc 0 1 by simp)),←h1,←h0,
    (wedge_mean t).2,block_mean,disjoint_origin] at hh
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2
    (wedge_mean t).1), pair_mean]
  change (∫ x, (G t x)^2 ∂poissonMeasure t) - _ = _
  push_cast at hh
  linarith

def profile (t : ℝ≥0) := 2-(2*(t:ℝ)*SkellamEdge.w t)^2/t-4*(SkellamEdge.p0 t)^2+
  (2/(t:ℝ))*variance (G t) (poissonMeasure t)

theorem profile_identity (t : ℝ≥0) (ht : 0 < (t:ℝ)) :
    profile t = SkellamEdge.bracket t +
      8*(t:ℝ)*(∫ s:ℝ in 0..1,(1-s)*poissonHit (4*t) s (-1)) := by
  rw [profile,variance_shared,SkellamEdge.bracket]
  field_simp <;> ring

end OMA.PoissonJumpLaw
end
end

section
namespace OMA.JointPoisson
open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem agreement (u : ℝ≥0) (hu : 0 < (u:ℝ)) :
    occupancyProfile u = OMA.PoissonJumpLaw.profile u := by
  rw [profile_variance_form u hu,meanEdge_eq_w,meanTie_eq_p0]
  unfold OMA.PoissonJumpLaw.profile
  change _ = 2-(2*(u:ℝ)*OMA.SkellamEdge.w u)^2/u-4*(OMA.SkellamEdge.p0 u)^2+
    (2/(u:ℝ))*variance (centeredEdge u) (poissonMeasure u)
  ring

end OMA.JointPoisson
end

section
namespace BanicIntervals
open OMA.JointPoisson
open scoped NNReal

private theorem uPos : (0:ℝ) < unit := by unfold unit; positivity
private theorem gPos : (0:ℝ) < grid := by norm_num [grid]
private theorem rate_coe (z : ℕ) : (leafRate z:ℝ) = (z:ℝ)/grid := by simp [leafRate]

theorem good_compiled_endpoint {z : ℕ} (hz : z ≤ 400*grid) : GoodEndpoint z (endpoint z) := by
  obtain ⟨ha,hm,hA,hM⟩ := endpoint_baseline_enclosures hz
  constructor
  · intro k hk
    exact endpoint_mass_upper hz (by simpa only [(endpoint_sizes z).2] using hk)
  · intro k hk
    exact endpoint_moment_encloses hz (by simpa only [(endpoint_sizes z).2] using hk)
  · exact hm
  · rw [mul_comm]
    exact (div_le_iff₀ uPos).mp hM
  · exact ha
  · rw [mul_comm]
    exact (div_le_iff₀ uPos).mp hA

noncomputable def scaledProfile (x : ℝ) : ℝ := (unit:ℝ)*occupancyProfile (x/grid)

private theorem valid_compiled_leaf {l r : ℕ} (hl : 0 < l) (lr : l ≤ r)
    (rmax : r ≤ 400*grid) (hc : (r ≤ 16*grid ∧ l ≤ r) ∨ r=l)
    (sep : ∀ k : ℕ, k*grid ≤ l ∨ r ≤ k*grid)
    (x : ℝ) (hx : (l:ℝ) ≤ x) (hy : x ≤ (r:ℝ)) :
    scaledProfile x ≤ (profileCeiling l r (endpoint l) (endpoint r):ℝ) := by
  let t : ℝ≥0 := ⟨x/grid, div_nonneg ((Nat.cast_nonneg l).trans hx) gPos.le⟩
  obtain ⟨hK,sz,guardK,hrK⟩ := endpoint_geometry hc
  have a : leafRate l ≤ t := by
    change (leafRate l:ℝ) ≤ x/grid
    rw [rate_coe]; exact div_le_div_of_nonneg_right hx gPos.le
  have b : t ≤ leafRate r := by
    change x/grid ≤ (leafRate r:ℝ)
    rw [rate_coe]; exact div_le_div_of_nonneg_right hy gPos.le
  exact poisson_leaf hl lr _ _ (good_compiled_endpoint (lr.trans rmax)) (good_compiled_endpoint rmax)
    sz hK guardK hrK (fun k _ => sep k) t a b

theorem compact_small_leaf (i : ℕ) (hi : i < 16) (l r : ℕ) (h₁ : smallKnot i ≤ l)
    (lr : l ≤ r) (h₂ : r ≤ smallKnot (i+1)) :
    ∀ x : ℝ, (l:ℝ) ≤ x → x ≤ (r:ℝ) → scaledProfile x ≤ (profileCeiling l r (endpoint l) (endpoint r):ℝ) := by
  have hcg : 0 < grid/64 := by norm_num [grid]
  have hlo : i*grid ≤ l := (le_max_right _ _).trans h₁
  have hl : 0 < l := hcg.trans_le ((le_max_left _ _).trans h₁)
  have hnext : smallKnot (i+1)=(i+1)*grid := by
    unfold smallKnot
    apply max_eq_right
    calc
      _ ≤ grid := Nat.div_le_self _ _
      _ ≤ (i+1)*grid := by simpa using Nat.mul_le_mul_right grid (by omega : 1 ≤ i+1)
  rw [hnext] at h₂
  have h16 : r ≤ 16*grid := h₂.trans (Nat.mul_le_mul_right grid (by omega))
  apply valid_compiled_leaf hl lr (h16.trans (Nat.mul_le_mul_right grid (by decide : 16 ≤ 400))) (Or.inl ⟨h16,lr⟩)
  intro k
  rcases le_or_gt k i with h|h
  · exact Or.inl ((Nat.mul_le_mul_right grid h).trans hlo)
  · exact Or.inr (h₂.trans (Nat.mul_le_mul_right grid (by omega)))

end BanicIntervals
end

section
namespace BanicIntervals.LowReplay.Direct
open SeedReplay OMA.JointPoisson

inductive Mesh
  | leaf
  | split (left right : Mesh)

def Mesh.checked : Mesh → ℕ → ℕ → Prop
  | .leaf, l, r => decide (score l r < threshold) = true
  | .split a b, l, r =>
    let m := (l+r)/2
    a.checked l m ∧ b.checked m r

theorem Mesh.cover (p : Mesh) {l r : ℕ} (h : p.checked l r) (lr : l ≤ r)
    (P : ℝ → Prop)
    (terminal : ∀ a b : ℕ, l ≤ a → a ≤ b → b ≤ r → score a b < threshold →
      ∀ x : ℝ, (a:ℝ) ≤ x → x ≤ b → P x) :
    ∀ x : ℝ, (l:ℝ) ≤ x → x ≤ r → P x := by
  induction p generalizing l r with
  | leaf => exact terminal l r le_rfl lr le_rfl (of_decide_eq_true h)
  | split a b ha hb =>
    let m := (l+r)/2
    have lm : l ≤ m := by dsimp [m]; omega
    have mr : m ≤ r := by dsimp [m]; omega
    intro x xl xr
    rcases le_total x (m:ℝ) with hl|hr
    · exact ha h.1 lm (fun i j hi ij hj => terminal i j hi ij (hj.trans mr)) x xl hl
    · exact hb h.2 mr (fun i j hi ij hj => terminal i j (lm.trans hi) ij hj) x hr xr

theorem Mesh.low (p : Mesh) (check : p.checked (grid/64) grid) {x : ℝ}
    (hl : (1:ℝ)/64 ≤ x) (hr : x ≤ 1) : occupancyProfile x ≤ 105226/100000 := by
  have gp : (0:ℝ) < grid := by norm_num [grid]
  have up : (0:ℝ) < unit := by unfold unit; positivity
  have lower : (((grid/64:ℕ):ℝ)) ≤ x*grid := by
    rw [show (((grid/64:ℕ):ℝ))=(grid:ℝ)/64 from by norm_num [grid]]
    linarith only [mul_le_mul_of_nonneg_right hl gp.le]
  have upper : x*grid ≤ (grid:ℝ) := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hr gp.le
  have bound := p.cover check (Nat.div_le_self _ _) (fun x => scaledProfile x ≤ (threshold:ℝ))
      (fun l r ha hab hb H y yl yr => (compact_small_leaf 0 (by decide) l r
        ((show smallKnot 0 = grid/64 by decide).symm ▸ ha) hab
        ((show smallKnot (0+1) = grid by decide).symm ▸ hb) y yl yr).trans
          (Int.cast_le.mpr ((score_eq l r) ▸ H.le))) (x*grid) lower upper
  simp only [scaledProfile,mul_div_cancel_right₀ _ gp.ne'] at bound
  have cap : (threshold:ℝ) ≤ (unit:ℝ)*(105226/100000) := by
    have b := floor_product (105226*unit) (show (0:ℤ)<100000 by norm_num)
    unfold threshold; push_cast at b; linarith
  exact le_of_mul_le_mul_left (bound.trans cap) up

end BanicIntervals.LowReplay.Direct
end

section
namespace BanicIntervals.LowReplay.Direct
open Mesh

private def uniform : ℕ → Mesh
  | 0 => leaf
  | n+1 => split (uniform n) (uniform n)

private def firstMesh : Mesh :=
  let skew := split (uniform 1) leaf
  let firstEight := split (split skew (uniform 1)) skew
  let firstTwelve := split firstEight (uniform 2)
  let firstTwenty := split firstTwelve (uniform 3)
  let firstTwentyEight := split firstTwenty (uniform 3)
  split firstTwentyEight (uniform 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem firstMesh_checked : firstMesh.checked 16777216 1073741824 := by
  repeat' apply And.intro
  all_goals
    simp only [uniform, Mesh.checked, Nat.reduceAdd, Nat.reduceDiv]
    decide +kernel

theorem certified_low_profile {x : ℝ} (lo : (1:ℝ)/64 ≤ x) (hi : x ≤ 1) :
    OMA.JointPoisson.occupancyProfile x ≤ 105226/100000 :=
  firstMesh.low firstMesh_checked lo hi

end BanicIntervals.LowReplay.Direct
end

section
namespace BanicIntervals

def eagerNat {α : Type} (a : ℕ) (f : ℕ → α) : α :=
  match a with | 0 => f 0 | .succ n => f n.succ

def eagerInt {α : Type} (a : ℤ) (f : ℤ → α) : α :=
  match a with
  | .ofNat n => eagerNat n fun m => f (.ofNat m)
  | .negSucc n => eagerNat n fun m => f (.negSucc m)

@[simp] theorem eagerNat_same {α : Type} (a : ℕ) (f : ℕ → α) : eagerNat a f = f a := by
  cases a <;> rfl
@[simp] theorem eagerInt_same {α : Type} (a : ℤ) (f : ℤ → α) : eagerInt a f = f a := by
  cases a <;> simp [eagerInt]

def pointDist (c : ℤ) (b : Bounds) : ℤ := (max (b.lo-c).natAbs (b.hi-c).natAbs : ℕ)

def finishReplay (z i : ℕ) (c lo hi a b s : ℤ) : Option ℤ :=
  let tie := (a+lo^2)/unit
  let center := 2*z*(tie+b/unit)/grid
  if c = center then
    some (leafValue unit grid z z c tie (s+2*hi*(tailDeviation unit grid z c i)^2))
  else none

def replayPointAux (z : ℕ) (c : ℤ) : ℕ → ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Option ℤ
  | 0, i, lo, hi, _, _, a, b, s => finishReplay z i c lo hi a b s
  | k+1, i, lo, hi, L, H, a, b, s =>
    eagerInt (L+lo) fun L' =>
    eagerInt (H+hi) fun H' =>
    let next := scaleRound ⟨lo,hi⟩ z (((i:ℤ)+1)*grid)
    eagerInt next.lo fun lo' =>
    eagerInt next.hi fun hi' =>
    let g := gBounds i z grid unit ⟨L',H'⟩ ⟨lo,hi⟩
    eagerInt (pointDist c g) fun dist =>
    eagerInt (a+lo^2) fun a' =>
    eagerInt (b+lo*lo') fun b' =>
    eagerInt (s+hi*dist^2) fun s' =>
    replayPointAux z c k (i+1) lo' hi' L' H' a' b' s'

def replayPoint (z : ℕ) (c lo hi : ℤ) : Option ℤ :=
  replayPointAux z c (endpointLength z) 0 lo hi 0 0 0 0 0

private def pointSum (z : ℕ) (c : ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, (endpointMass z k).hi*(pointDist c (endpointMoment z k))^2

private def replayFromCanonical (z : ℕ) (c : ℤ) (k i : ℕ) : Option ℤ :=
  let m := endpointMass z i
  let d := sumBounds (endpointMass z) i
  replayPointAux z c k i m.lo m.hi d.lo d.hi (lowerSquareSum z i) (lowerProductSum z i) (pointSum z c i)

private theorem canonical_replay_step (z k i : ℕ) (c : ℤ) :
    replayFromCanonical z c (k+1) i = replayFromCanonical z c k (i+1) := by
  have hm : endpointMass z (i+1) = scaleRound (endpointMass z i) z (((i:ℤ)+1)*grid) := rfl
  simp only [replayFromCanonical,replayPointAux,eagerInt_same,
    endpointMoment,lowerSquareSum,lowerProductSum,pointSum,sumBounds,Finset.sum_range_succ,hm]

private theorem canonical_replay_end (z k i : ℕ) (c : ℤ) :
    replayFromCanonical z c k i = replayFromCanonical z c 0 (i+k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [canonical_replay_step,ih]
    congr 1 <;> omega

theorem replayPoint_exact (z : ℕ) (c lo hi v : ℤ) (hl : lo = (expBounds unit z grid).lo)
    (hh : hi = (expBounds unit z grid).hi) (hv : replayPoint z c lo hi = some v) :
    profileCeiling z z (endpoint z) (endpoint z) = v := by
  subst lo
  subst hi
  let n := endpointLength z
  have h0 : replayPoint z c (expBounds unit z grid).lo (expBounds unit z grid).hi =
      replayFromCanonical z c n 0 := by
    simp [replayPoint,replayFromCanonical,n,endpointMass,massAt,iterateMass,
      sumBounds,pointSum,lowerSquareSum,lowerProductSum]
  rw [h0,canonical_replay_end,Nat.zero_add] at hv
  dsimp only [replayFromCanonical,replayPointAux,finishReplay] at hv
  split_ifs at hv with H
  · have hS : lowerSquareSum z (n+1) = lowerSquareSum z n + (endpointMass z n).lo^2 := by
      simp [lowerSquareSum, Finset.sum_range_succ]
    have ha := (endpoint_floors z).1
    have hc := (endpoint_floors z).2
    change _ = lowerSquareSum z (n+1)/unit at ha
    change _ = 2*z*(lowerSquareSum z (n+1)/unit+lowerProductSum z n/unit)/grid at hc
    rw [hS] at ha hc
    have hcc : (endpoint z).centeredMeanLower = c := hc.trans H.symm
    have cut := (endpoint_geometry (l:=z) (r:=z) (Or.inr rfl)).2.2.1
    rw [profileCeiling_eq le_rfl _ _ cut,(endpoint_sizes z).2,ha,hcc]
    apply Eq.trans _ (Option.some.inj hv)
    apply congrArg (leafValue unit grid z z c ((lowerSquareSum z n+(endpointMass z n).lo^2)/unit))
    unfold leafTotal pointSum
    change (∑ k ∈ Finset.range n, _) + 2*ceilingTail _ _*_ =
      (∑ k ∈ Finset.range n, _) + 2*(endpointMass z n).hi*_
    have ht := endpoint_mass_lookup (z:=z) (k:=n) le_rfl
    have htail : ceilingTail (endpoint z) (endpoint z) = (endpointMass z n).hi := by
      simp only [ceilingTail, (endpoint_sizes z).2]; rw [ht]; rfl
    rw [htail]
    apply congrArg (fun a : ℤ => a + 2*(endpointMass z n).hi*(tailDeviation unit grid z c n)^2)
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hm := endpoint_mass_lookup (z:=z) hk'.le
    have hg := endpoint_moment_lookup (z:=z) hk'
    simp [ceilingMass,ceilingG,hm,hg,deviation,pointDist,roundUp]

end BanicIntervals
end

section
namespace BanicIntervals

def replayCenterAux (z : ℕ) : ℕ → ℕ → ℤ → ℤ → ℤ → ℤ
  | 0, _, lo, a, b => 2*z*((a+lo^2)/unit+b/unit)/grid
  | k+1, i, lo, a, b =>
    eagerInt (lo*z/(((i:ℤ)+1)*grid)) fun lo' =>
    eagerInt (a+lo^2) fun a' =>
    eagerInt (b+lo*lo') fun b' =>
    replayCenterAux z k (i+1) lo' a' b'

def computePointRaw (z : ℕ) : Option ℤ :=
  let b := SeedReplay.fastExp unit z grid
  eagerInt b.lo fun lo =>
  eagerInt b.hi fun hi =>
  eagerInt (replayCenterAux z (endpointLength z) 0 lo 0 0) fun center =>
  replayPoint z center lo hi

theorem computePointRaw_correct {z : ℕ} {v : ℤ} (hv : computePointRaw z = some v) :
    profileCeiling z z (endpoint z) (endpoint z) = v := by
  simp only [computePointRaw,eagerInt_same,SeedReplay.fastExp_eq] at hv
  exact replayPoint_exact z _ _ _ _ rfl rfl hv

def pointDecision (d : Option ℤ) (fee T : ℤ) : Bool :=
  match d with | some v => decide (v+fee < T) | none => false

def endpointPasses (z : ℕ) (fee : ℤ) : Bool := pointDecision (computePointRaw z) fee threshold

private theorem testOption {d : Option ℤ} {v fee T : ℤ}
    (e : ∀ k, d = some k → v = k)
    (h : pointDecision d fee T = true) : v+fee < T := by
  cases d with
  | none => cases h
  | some k =>
    have p : v=k := e k rfl
    rw [p]
    exact of_decide_eq_true h

set_option maxRecDepth 20000 in
theorem endpointPasses_correct {z : ℕ} {fee : ℤ} (h : endpointPasses z fee = true) :
    profileCeiling z z (endpoint z) (endpoint z) + fee < threshold :=
  @testOption (computePointRaw z) (profileCeiling z z (endpoint z) (endpoint z)) fee threshold
    (fun k h' => computePointRaw_correct (z:=z) (v:=k) h') h

end BanicIntervals
end

section
namespace BanicIntervals.ReducedGrid

def midKnot (i:ℕ) := (64+3*i)*(grid/64)
def highKnot (i:ℕ) := (512+3*i)*(grid/32)
def midFee (i:ℕ) := roundUp (236*9*unit) ((512*(64+3*i):ℕ):ℤ)
def highFee (i:ℕ) := roundUp (74*9*unit) ((256*(512+3*i):ℕ):ℤ)

def passes (knot : ℕ → ℕ) (fee : ℕ → ℤ) (i:ℕ) : Bool :=
  endpointPasses (knot i) (max (fee i) (fee (i-1)))

def midPass := passes midKnot midFee
def highPass := passes highKnot highFee

def run (p:ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1,i => if p i then run p n (i+1) else false

theorem run_spec {p:ℕ → Bool} {k i:ℕ} (h : run p k i = true) :
    ∀ j, i ≤ j → j < i+k → p j = true := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    simp only [run] at h
    split at h
    next hh =>
      intro j hj hi
      rcases Nat.eq_or_lt_of_le hj with hj|hj
      · simpa [←hj] using hh
      · exact ih h j (by omega) (by omega)
    next => contradiction

theorem point_pair {k : ℕ → ℕ} {f : ℕ → ℤ} (i : ℕ)
    (a : passes k f i = true) (b : passes k f (i+1) = true) :
    max (profileCeiling (k i) (k i) (endpoint (k i)) (endpoint (k i)))
        (profileCeiling (k (i+1)) (k (i+1)) (endpoint (k (i+1))) (endpoint (k (i+1))))
      + f i < threshold := by
  have ha := endpointPasses_correct (z:=k i) (fee:=max (f i) (f (i-1))) a
  have hb := endpointPasses_correct (z:=k (i+1)) (fee:=max (f (i+1)) (f ((i+1)-1))) b
  have h₁ := le_max_left (f i) (f (i-1))
  have h₂ := le_max_right (f (i+1)) (f ((i+1)-1))
  simp only [Nat.add_sub_cancel] at hb h₂
  omega

end BanicIntervals.ReducedGrid
end

section
namespace OMA.JointPoisson
open Real MeasureTheory ProbabilityTheory
open scoped NNReal

private theorem mid_quot {q q1 q2 t:ℝ} (ht:1 ≤ t) (hu:|q| ≤ 2*t)
    (h1:|q1| ≤ 8*sqrt t) (h2:|q2| ≤ 16*sqrt 2) :
    |q2/t-2*q1/t^2+2*q/t^3| ≤ (16*sqrt 2+20)/t := by
  have pos : 0 < t := by linarith
  have root : sqrt t ≤ t := (sqrt_le_iff).mpr ⟨pos.le,by nlinarith [mul_nonneg pos.le (sub_nonneg.mpr ht)]⟩
  have a : |q2/t| ≤ (16*sqrt 2)/t := by simpa only [abs_div,abs_of_pos pos] using div_le_div_of_nonneg_right h2 pos.le
  have b : |2*q1/t^2| ≤ 16/t := by
    rw [abs_div,abs_of_pos (by positivity : 0 < t^2),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      2*|q1|/t^2 ≤ (16*t)/t^2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = _ := by field_simp
  have c : |2*q/t^3| ≤ 4/t := by
    rw [abs_div,abs_of_pos (by positivity : 0 < t^3),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      2*|q|/t^3 ≤ (4*t^2)/t^3 := div_le_div_of_nonneg_right (by nlinarith [mul_nonneg pos.le (sub_nonneg.mpr ht)]) (by positivity)
      _ = _ := by field_simp
  calc
    _ ≤ |q2/t-2*q1/t^2|+|2*q/t^3| := abs_add_le _ _
    _ ≤ |q2/t|+|2*q1/t^2|+|2*q/t^3| := by gcongr;exact abs_sub _ _
    _ ≤ (16*sqrt 2)/t+16/t+4/t := by linarith
    _ = _ := by ring

private theorem mid_contacts (u : ℝ≥0) (hu : 0 < (u:ℝ)) :
    |testSecond contacts u| ≤ 4*Real.sqrt 2/(u:ℝ) := by
  have poly (x : Counts 4) : |contacts x| ≤ 1*((total x:ℝ)+1)^0 := by unfold contacts;split <;> norm_num
  have h := (derivative_norm_bounds u hu 0 1 poly).2
  have hf : (∫ x, contacts x^2 ∂law 4 u) ≤ 1 := by
    calc
      _ ≤ ∫ _x : Counts 4, (1:ℝ) ∂law 4 u := by
        apply integral_mono (memLp_two_polygrowth u hu 0 1 poly).integrable_sq (integrable_const _)
        intro x;dsimp [contacts]; split <;> norm_num
      _ = _ := by simp
  have hs : Real.sqrt (∫ x, contacts x^2 ∂law 4 u) ≤ 1 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by simpa using hf⟩
  refine h.trans ?_
  calc
    _ ≤ 1 * Real.sqrt (2*((4:ℝ)/u)^2) := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_sq (by positivity)]; ring

theorem occupancyProfile_curvature236 (t : ℝ) (ht : 1 ≤ t) : |occupancyProfileDD t| ≤ 236/t := by
  let u : ℝ≥0 := ⟨t,by linarith⟩
  have hp : 0 < (u:ℝ) := by change 0 < t; linarith
  have hu : 1 ≤ (u:ℝ) := ht
  have h3 := pair_score_bounds (r:=3) (by decide) u hu (i:=0) (j:=1) (k:=0) (l:=2) (by decide) (by decide)
  have h4 := pair_score_bounds (r:=4) (by decide) u hu (i:=0) (j:=1) (k:=2) (l:=3) (by decide) (by decide)
  have a : |quotDD incident u| ≤ (16*sqrt 2+20)/(u:ℝ) := mid_quot hu h3.1 h3.2.1 h3.2.2
  have b : |quotDD separate u| ≤ (16*sqrt 2+20)/(u:ℝ) := mid_quot hu h4.1 h4.2.1 h4.2.2
  have c := mid_contacts u hp
  have root : sqrt 2 ≤ 17/12 := (sqrt_le_iff).2 ⟨by norm_num,by norm_num⟩
  have au : (16*sqrt 2+20)/(u:ℝ) ≤ (16*(17/12)+20)/(u:ℝ) := div_le_div_of_nonneg_right (by linarith) hp.le
  have cu : (4*sqrt 2)/(u:ℝ) ≤ (4*(17/12))/(u:ℝ) := div_le_div_of_nonneg_right (by linarith) hp.le
  obtain ⟨a1,a2⟩ := abs_le.mp (a.trans au);obtain ⟨b1,b2⟩ := abs_le.mp (b.trans au);obtain ⟨c1,c2⟩ := abs_le.mp (c.trans cu)
  change |2*quotDD incident (u:ℝ)-3*quotDD separate (u:ℝ)-4*testSecond contacts (u:ℝ)| ≤ 236/(u:ℝ)
  apply abs_le.mpr
  constructor <;> field_simp [hp.ne'] at a1 a2 b1 b2 c1 c2 ⊢ <;> nlinarith

theorem occupancyProfile_cell236 {a b x : ℝ} (ha : 1 ≤ a) (hx : x ∈ Set.Icc a b) :
    occupancyProfile x ≤ max (occupancyProfile a) (occupancyProfile b) + (236/a)*(b-a)^2/8 := by
  have hap : 0 < a := by linarith
  apply OMA.OccupancyInterpolation.cell_upper (f₁:=occupancyProfileD) (f₂:=occupancyProfileDD) hx (by positivity)
  · intro z hz; exact (profile_deriv z (hap.trans_le hz.1)).1.continuousAt.continuousWithinAt
  · intro z hz; exact (profile_deriv z (hap.trans hz.1)).1
  · intro z hz; exact (profile_deriv z (hap.trans hz.1)).2
  · intro z hz
    have h := (abs_le.mp (occupancyProfile_curvature236 z (ha.trans hz.1.le))).1
    exact (neg_le_neg (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 236) hap hz.1.le)).trans h

end OMA.JointPoisson
end

section
namespace OMA.JointPoisson.Sharper
open Real ProbabilityTheory MeasureTheory
open scoped NNReal

theorem sharp_quot {r:ℕ} {f:Counts r → ℝ} (u:ℝ≥0) (hu : 16 ≤ (u:ℝ))
    {C A B:ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (poly : ∀ x, |f x| ≤ 1*((total x:ℝ)+1)^2)
    (mean : |testMean f u| ≤ 2*(u:ℝ))
    (L2 : sqrt (∫ x, f x^2 ∂law r u) ≤ C*(u:ℝ))
    (first : C*sqrt (r:ℝ) ≤ A) (second : C*(r:ℝ)*sqrt 2 ≤ B) :
    |quotDD f u| ≤ (B+A/2+1/4)/u := by
  have hp : 0<(u:ℝ) := by linarith
  have hs := derivative_norm_bounds u hp 2 1 poly
  have sq := sq_sqrt hp.le
  have root := sqrt_pos.2 hp
  have low : 4 ≤ sqrt (u:ℝ) := by nlinarith
  have h1 : |testFirst f u| ≤ A*sqrt (u:ℝ) := by
    refine hs.1.trans ((mul_le_mul_of_nonneg_right L2 (sqrt_nonneg _)).trans ?_)
    rw [sqrt_div (Nat.cast_nonneg _)]
    calc
      _ = (C*sqrt (r:ℝ))*sqrt (u:ℝ) := by field_simp; nlinarith [congrArg (fun z:ℝ => C*sqrt (r:ℝ)*z) sq]
      _ ≤ _ := mul_le_mul_of_nonneg_right first root.le
  have h2 : |testSecond f u| ≤ B := by
    refine hs.2.trans ((mul_le_mul_of_nonneg_right L2 (sqrt_nonneg _)).trans ?_)
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2),sqrt_sq (by positivity)]
    calc
      _ = C*(r:ℝ)*sqrt 2 := by field_simp <;> ring
      _ ≤ _ := second
  have firstQ : |2*testFirst f u/(u:ℝ)^2| ≤ (A/2)/u := by
    rw [abs_div,abs_of_pos (by positivity : 0<(u:ℝ)^2),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have root4 : 4*sqrt (u:ℝ) ≤ (u:ℝ) := by nlinarith [mul_nonneg root.le (sub_nonneg.2 low)]
    have key : 2*|testFirst f u| ≤ A/2*(u:ℝ) := by nlinarith [mul_le_mul_of_nonneg_left root4 hA]
    calc
      _ ≤ (A/2*(u:ℝ))/(u:ℝ)^2 := div_le_div_of_nonneg_right key (sq_nonneg _)
      _ = _ := by field_simp
  have zeroQ : |2*testMean f u/(u:ℝ)^3| ≤ (1/4:ℝ)/(u:ℝ) := by
    rw [abs_div,abs_of_pos (by positivity : 0<(u:ℝ)^3),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have key : 2*|testMean f u| ≤ (1/4:ℝ)*(u:ℝ)^2 := by nlinarith [mul_nonneg hp.le (sub_nonneg.2 hu)]
    calc
      _ ≤ ((1/4:ℝ)*(u:ℝ)^2)/(u:ℝ)^3 := div_le_div_of_nonneg_right key (by positivity)
      _ = _ := by field_simp
  have secondQ : |testSecond f u/(u:ℝ)| ≤ B/u := by
    simpa only [abs_div,abs_of_pos hp] using div_le_div_of_nonneg_right h2 hp.le
  calc
    _ ≤ |testSecond f u/u - 2*testFirst f u/(u:ℝ)^2|+|2*testMean f u/(u:ℝ)^3| := abs_add_le _ _
    _ ≤ |testSecond f u/u| + |2*testFirst f u/(u:ℝ)^2|+|2*testMean f u/(u:ℝ)^3| := by gcongr;exact abs_sub _ _
    _ ≤ B/u+(A/2)/u+(1/4:ℝ)/(u:ℝ) := by linarith
    _ = _ := by ring

end OMA.JointPoisson.Sharper
end

section
namespace OMA.JointPoisson.Sharper
open MeasureTheory ProbabilityTheory
open scoped NNReal

private noncomputable def raw (k : ℕ) (v : ℝ) : ℝ :=
  match k with
  | 0 => 1
  | 1 => v
  | 2 => v^2+v
  | 3 => v^3+3*v^2+v
  | 4 => v^4+6*v^3+7*v^2+v
  | _ => 0

private theorem raw_sum (u : ℝ≥0) (k : ℕ) (hk : k ≤ 4) :
    HasSum (fun n : ℕ => (poissonMeasure u).real {n} * (n:ℝ)^k) (raw k u) := by
  have h := OMA.OccupancyScores.poisson_factorial_moments u
  interval_cases k
  · simpa [raw,Nat.descFactorial] using h 0
  · simpa [raw,Nat.descFactorial] using h 1
  · convert! (h 2).add (h 1) using 1
    · funext n; rcases n with _|n <;> simp [Nat.descFactorial] <;> ring
    · simp [raw]
  · convert! ((h 3).add ((h 2).mul_left 3)).add (h 1) using 1
    · funext n; rcases n with _|_|n <;> simp [Nat.descFactorial] <;> ring
    · simp [raw]
  · convert! (((h 4).add ((h 3).mul_left 6)).add ((h 2).mul_left 7)).add (h 1) using 1
    · funext n; rcases n with _|_|_|n <;> simp [Nat.descFactorial] <;> ring
    · simp [raw]

private theorem raw_integral (u : ℝ≥0) {k : ℕ} (hk : k ≤ 4) :
    (∫ n : ℕ, (n:ℝ)^k ∂poissonMeasure u) = raw k u := by
  rw [integral_poissonMeasure]
  simpa only [smul_eq_mul,poissonMeasure_real_singleton] using (raw_sum u k hk).tsum_eq

private noncomputable def mon {r:ℕ} (a : Fin r → ℕ) (x : Counts r) : ℝ := ∏ i, (x i:ℝ)^(a i)

private lemma mon_int {r:ℕ} (a : Fin r → ℕ) (u : ℝ≥0) (ha : ∀ i, a i ≤ 4) :
    Integrable (mon a) (law r u) := by
  apply Integrable.fintype_prod (f := fun i (x:ℕ) => (x:ℝ)^(a i))
  intro i
  rw [integrable_poissonMeasure_iff]
  simpa only [Real.norm_eq_abs,abs_pow,Nat.abs_cast,poissonMeasure_real_singleton] using
    (raw_sum u (a i) (ha i)).summable

private lemma mon_mean {r:ℕ} (a : Fin r → ℕ) (u : ℝ≥0) (ha : ∀ i, a i ≤ 4) :
    (∫ x, mon a x ∂law r u) = ∏ i, raw (a i) u := by
  unfold law mon
  rw [integral_fin_nat_prod_eq_prod (f := fun i (x:ℕ) => (x:ℝ)^(a i))]
  simp_rw [raw_integral u (ha _)]

theorem incident_square (u : ℝ≥0) : (∫ x, incident x^2 ∂law 3 u) = (u:ℝ)+6*(u:ℝ)^2 := by
  let a0 : Fin 3 → ℕ := ![4,0,0]
  have ha0 : ∀ i, a0 i ≤ 4 := by decide
  have hi0 := (mon_int a0 u ha0).const_mul (1:ℝ)
  let a1 : Fin 3 → ℕ := ![3,1,0]
  have ha1 : ∀ i, a1 i ≤ 4 := by decide
  have hi1 := (mon_int a1 u ha1).const_mul (-2:ℝ)
  let a2 : Fin 3 → ℕ := ![3,0,1]
  have ha2 : ∀ i, a2 i ≤ 4 := by decide
  have hi2 := (mon_int a2 u ha2).const_mul (-2:ℝ)
  let a3 : Fin 3 → ℕ := ![2,2,0]
  have ha3 : ∀ i, a3 i ≤ 4 := by decide
  have hi3 := (mon_int a3 u ha3).const_mul (1:ℝ)
  let a4 : Fin 3 → ℕ := ![2,1,1]
  have ha4 : ∀ i, a4 i ≤ 4 := by decide
  have hi4 := (mon_int a4 u ha4).const_mul (4:ℝ)
  let a5 : Fin 3 → ℕ := ![2,0,2]
  have ha5 : ∀ i, a5 i ≤ 4 := by decide
  have hi5 := (mon_int a5 u ha5).const_mul (1:ℝ)
  let a6 : Fin 3 → ℕ := ![1,2,1]
  have ha6 : ∀ i, a6 i ≤ 4 := by decide
  have hi6 := (mon_int a6 u ha6).const_mul (-2:ℝ)
  let a7 : Fin 3 → ℕ := ![1,1,2]
  have ha7 : ∀ i, a7 i ≤ 4 := by decide
  have hi7 := (mon_int a7 u ha7).const_mul (-2:ℝ)
  let a8 : Fin 3 → ℕ := ![0,2,2]
  have ha8 : ∀ i, a8 i ≤ 4 := by decide
  have hi8 := (mon_int a8 u ha8).const_mul (1:ℝ)
  have eqn (x : Counts 3) : incident x^2 = (1:ℝ)*mon a0 x + (-2:ℝ)*mon a1 x + (-2:ℝ)*mon a2 x + (1:ℝ)*mon a3 x + (4:ℝ)*mon a4 x + (1:ℝ)*mon a5 x + (-2:ℝ)*mon a6 x + (-2:ℝ)*mon a7 x + (1:ℝ)*mon a8 x := by
    simp only [incident,edgePair,edge,mul_pow,sq_abs,mon,Fin.prod_univ_succ,a0,a1,a2,a3,a4,a5,a6,a7,a8,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.succ_zero_eq_one,Finset.univ_eq_empty,Finset.prod_empty]
    norm_num <;> (try simp only [show (Fin.succ 2 : Fin 4) = 3 by decide]) <;> ring
  simp_rw [eqn]
  have hiSum1 := hi0.add hi1
  have hiSum2 := hiSum1.add hi2
  have hiSum3 := hiSum2.add hi3
  have hiSum4 := hiSum3.add hi4
  have hiSum5 := hiSum4.add hi5
  have hiSum6 := hiSum5.add hi6
  have hiSum7 := hiSum6.add hi7
  have hiSum8 := hiSum7.add hi8
  have sumMean0 := integral_add hi0 hi1
  try simp only [Pi.add_apply] at sumMean0
  have sumMean1 := integral_add hiSum1 hi2
  try simp only [Pi.add_apply] at sumMean1
  have sumMean2 := integral_add hiSum2 hi3
  try simp only [Pi.add_apply] at sumMean2
  have sumMean3 := integral_add hiSum3 hi4
  try simp only [Pi.add_apply] at sumMean3
  have sumMean4 := integral_add hiSum4 hi5
  try simp only [Pi.add_apply] at sumMean4
  have sumMean5 := integral_add hiSum5 hi6
  try simp only [Pi.add_apply] at sumMean5
  have sumMean6 := integral_add hiSum6 hi7
  try simp only [Pi.add_apply] at sumMean6
  have sumMean7 := integral_add hiSum7 hi8
  try simp only [Pi.add_apply] at sumMean7
  rw [sumMean7, sumMean6, sumMean5, sumMean4, sumMean3, sumMean2, sumMean1, sumMean0]
  simp only [integral_const_mul,mon_mean a0 u ha0,mon_mean a1 u ha1,mon_mean a2 u ha2,mon_mean a3 u ha3,mon_mean a4 u ha4,mon_mean a5 u ha5,mon_mean a6 u ha6,mon_mean a7 u ha7,mon_mean a8 u ha8]
  norm_num [Fin.prod_univ_succ,a0,a1,a2,a3,a4,a5,a6,a7,a8,raw] <;> ring

theorem separate_square (u : ℝ≥0) : (∫ x, separate x^2 ∂law 4 u) = 4*(u:ℝ)^2 := by
  let a0 : Fin 4 → ℕ := ![2,0,2,0]
  have ha0 : ∀ i, a0 i ≤ 4 := by decide
  have hi0 := (mon_int a0 u ha0).const_mul (1:ℝ)
  let a1 : Fin 4 → ℕ := ![2,0,1,1]
  have ha1 : ∀ i, a1 i ≤ 4 := by decide
  have hi1 := (mon_int a1 u ha1).const_mul (-2:ℝ)
  let a2 : Fin 4 → ℕ := ![2,0,0,2]
  have ha2 : ∀ i, a2 i ≤ 4 := by decide
  have hi2 := (mon_int a2 u ha2).const_mul (1:ℝ)
  let a3 : Fin 4 → ℕ := ![1,1,2,0]
  have ha3 : ∀ i, a3 i ≤ 4 := by decide
  have hi3 := (mon_int a3 u ha3).const_mul (-2:ℝ)
  let a4 : Fin 4 → ℕ := ![1,1,1,1]
  have ha4 : ∀ i, a4 i ≤ 4 := by decide
  have hi4 := (mon_int a4 u ha4).const_mul (4:ℝ)
  let a5 : Fin 4 → ℕ := ![1,1,0,2]
  have ha5 : ∀ i, a5 i ≤ 4 := by decide
  have hi5 := (mon_int a5 u ha5).const_mul (-2:ℝ)
  let a6 : Fin 4 → ℕ := ![0,2,2,0]
  have ha6 : ∀ i, a6 i ≤ 4 := by decide
  have hi6 := (mon_int a6 u ha6).const_mul (1:ℝ)
  let a7 : Fin 4 → ℕ := ![0,2,1,1]
  have ha7 : ∀ i, a7 i ≤ 4 := by decide
  have hi7 := (mon_int a7 u ha7).const_mul (-2:ℝ)
  let a8 : Fin 4 → ℕ := ![0,2,0,2]
  have ha8 : ∀ i, a8 i ≤ 4 := by decide
  have hi8 := (mon_int a8 u ha8).const_mul (1:ℝ)
  have eqn (x : Counts 4) : separate x^2 = (1:ℝ)*mon a0 x + (-2:ℝ)*mon a1 x + (1:ℝ)*mon a2 x + (-2:ℝ)*mon a3 x + (4:ℝ)*mon a4 x + (-2:ℝ)*mon a5 x + (1:ℝ)*mon a6 x + (-2:ℝ)*mon a7 x + (1:ℝ)*mon a8 x := by
    simp only [separate,edgePair,edge,mul_pow,sq_abs,mon,Fin.prod_univ_succ,a0,a1,a2,a3,a4,a5,a6,a7,a8,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.succ_zero_eq_one,Finset.univ_eq_empty,Finset.prod_empty]
    norm_num <;> (try simp only [show (Fin.succ 2 : Fin 4) = 3 by decide]) <;> ring
  simp_rw [eqn]
  have hiSum1 := hi0.add hi1
  have hiSum2 := hiSum1.add hi2
  have hiSum3 := hiSum2.add hi3
  have hiSum4 := hiSum3.add hi4
  have hiSum5 := hiSum4.add hi5
  have hiSum6 := hiSum5.add hi6
  have hiSum7 := hiSum6.add hi7
  have hiSum8 := hiSum7.add hi8
  have sumMean0 := integral_add hi0 hi1
  try simp only [Pi.add_apply] at sumMean0
  have sumMean1 := integral_add hiSum1 hi2
  try simp only [Pi.add_apply] at sumMean1
  have sumMean2 := integral_add hiSum2 hi3
  try simp only [Pi.add_apply] at sumMean2
  have sumMean3 := integral_add hiSum3 hi4
  try simp only [Pi.add_apply] at sumMean3
  have sumMean4 := integral_add hiSum4 hi5
  try simp only [Pi.add_apply] at sumMean4
  have sumMean5 := integral_add hiSum5 hi6
  try simp only [Pi.add_apply] at sumMean5
  have sumMean6 := integral_add hiSum6 hi7
  try simp only [Pi.add_apply] at sumMean6
  have sumMean7 := integral_add hiSum7 hi8
  try simp only [Pi.add_apply] at sumMean7
  rw [sumMean7, sumMean6, sumMean5, sumMean4, sumMean3, sumMean2, sumMean1, sumMean0]
  simp only [integral_const_mul,mon_mean a0 u ha0,mon_mean a1 u ha1,mon_mean a2 u ha2,mon_mean a3 u ha3,mon_mean a4 u ha4,mon_mean a5 u ha5,mon_mean a6 u ha6,mon_mean a7 u ha7,mon_mean a8 u ha8]
  norm_num [Fin.prod_univ_succ,a0,a1,a2,a3,a4,a5,a6,a7,a8,raw] <;> ring

end OMA.JointPoisson.Sharper
end

section
namespace OMA.SkellamEdge

open MeasureTheory Real Set Filter
open scoped Topology Interval

noncomputable def scaled (u z : ℝ) : ℝ :=
  (Ioc (-Real.pi*u) (Real.pi*u)).indicator (fun y => (1+Real.cos (y/u))*phi (u^2) (y/u)) z

lemma scaled_meas (u : ℝ) : Measurable (scaled u) := by
  exact (show Continuous (fun y : ℝ => (1+Real.cos (y/u))*phi (u^2) (y/u)) by unfold phi;fun_prop).measurable.indicator measurableSet_Ioc

lemma exponent_exact {u z : ℝ} (hu : u ≠ 0) :
    -2*u^2*(1-Real.cos (z/u)) = -(z^2)*(Real.sinc (z/u/2))^2 := by
  by_cases hz : z=0
  · simp [hz]
  have hn : z/u/2 ≠ 0 := by exact div_ne_zero (div_ne_zero hz hu) (by norm_num)
  have hh := Real.sin_sq_eq_half_sub (z/u/2)
  rw [Real.sinc_of_ne_zero hn]
  have h2 : 2*(z/u/2) = z/u := by ring
  rw [h2] at hh
  field_simp [hu,hz] at hh ⊢
  nlinarith only [hh]

lemma scaled_pointwise (z : ℝ) : Tendsto (fun u : ℝ => scaled u z) atTop (𝓝 (2*gauss z)) := by
  have h0 : Tendsto (fun u : ℝ => z/u) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hhalf : Tendsto (fun u : ℝ => z/u/2) atTop (𝓝 0) := by simpa using h0.div_const 2
  have hsin := (Real.continuous_sinc.continuousAt.tendsto.comp hhalf).pow 2
  have hcos := Real.continuous_cos.continuousAt.tendsto.comp h0
  have hk : ∀ᶠ u : ℝ in atTop, scaled u z =
      (1+Real.cos (z/u))*Real.exp (-(z^2)*(Real.sinc (z/u/2))^2) := by
    filter_upwards [eventually_gt_atTop (max (|z|+1) 1)] with u hu
    have hu1 : 1 < u := lt_of_le_of_lt (le_max_right _ _) hu
    have hzu : |z|+1 < u := lt_of_le_of_lt (le_max_left _ _) hu
    have hprod : u ≤ Real.pi*u := by nlinarith [mul_nonneg (show 0 ≤ Real.pi-1 by linarith [Real.two_le_pi]) (show 0 ≤ u by linarith)]
    have hz : z ∈ Ioc (-Real.pi*u) (Real.pi*u) := by constructor <;> nlinarith [le_abs_self z,neg_abs_le z]
    rw [scaled,indicator_of_mem hz,phi,exponent_exact (by linarith : u ≠ 0)]
  apply Tendsto.congr' (Filter.EventuallyEq.symm hk)
  simpa [gauss, show (1:ℝ)+1=2 by norm_num] using (tendsto_const_nhds (x:=1)).add hcos |>.mul (Real.continuous_exp.continuousAt.tendsto.comp (hsin.const_mul (-(z^2))))

lemma scaled_bound {u : ℝ} (hu : 0 < u) (z : ℝ) :
    ‖scaled u z‖ ≤ 2*Real.exp (-(4/Real.pi^2)*z^2) := by
  by_cases hz : z ∈ Ioc (-Real.pi*u) (Real.pi*u)
  · have hz' : |z/u| ≤ Real.pi := by
      rw [abs_le]
      exact ⟨(le_div_iff₀ hu).mpr hz.1.le,(div_le_iff₀ hu).mpr hz.2⟩
    have he : phi (u^2) (z/u) ≤ Real.exp (-(4/Real.pi^2)*z^2) := by
      apply Real.exp_le_exp.mpr
      have hh := Real.cos_le_one_sub_mul_cos_sq hz'
      have heq : (u^2)*(z/u)^2 = z^2 := by field_simp
      calc
        _ ≤ -2*u^2*((2/Real.pi^2)*(z/u)^2) := by nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hh)]
        _ = _ := by linear_combination -(4/Real.pi^2)*heq
    unfold scaled;rw [indicator_of_mem hz,Real.norm_eq_abs,abs_of_nonneg]
    · exact mul_le_mul (by linarith [Real.cos_le_one (z/u)]) he (Real.exp_pos _).le (by norm_num)
    · exact mul_nonneg (by linarith [Real.neg_one_le_cos (z/u)]) (Real.exp_pos _).le
  · unfold scaled;rw [indicator_of_notMem hz, norm_zero]; positivity

lemma scaled_average {u : ℝ} (hu : 0 < u) :
    (∫ z : ℝ, scaled u z)/(2*Real.pi) = u*w (u^2) := by
  let f := fun x : ℝ => (1+Real.cos x)*phi (u^2) x
  have hb : -Real.pi*u ≤ Real.pi*u := by nlinarith [mul_nonneg Real.pi_pos.le hu.le]
  rw [w_as_avg,avg]
  change (∫ z, (Ioc (-Real.pi*u) (Real.pi*u)).indicator (fun z => f (z/u)) z)/(2*Real.pi) = u*((∫ x in -Real.pi..Real.pi, f x)/(2*Real.pi))
  rw [integral_indicator measurableSet_Ioc,←intervalIntegral.integral_of_le hb]
  have h := intervalIntegral.smul_integral_comp_mul_left (fun z : ℝ => f (z/u)) u (a := -Real.pi) (b := Real.pi)
  have he : (fun x : ℝ => f ((u*x)/u)) = f := by funext; field_simp
  rw [he] at h
  have hx : u*(-Real.pi) = -Real.pi*u := by ring
  rw [hx,mul_comm u Real.pi] at h
  rw [←h]
  simp only [smul_eq_mul];ring

theorem scaled_w_limit :
    Tendsto (fun u : ℝ => u*w (u^2)) atTop (𝓝 (Real.sqrt Real.pi/Real.pi)) := by
  have hb : Integrable (fun z : ℝ => 2*Real.exp (-(4/Real.pi^2)*z^2)) := (integrable_exp_neg_mul_sq (by positivity : (0:ℝ) < 4/Real.pi^2)).const_mul 2
  have h := tendsto_integral_filter_of_dominated_convergence (F:=scaled) (f:=fun z : ℝ => 2*gauss z) _
    (Filter.Eventually.of_forall fun u => (scaled_meas u).aestronglyMeasurable)
    ((eventually_gt_atTop (0:ℝ)).mono fun _ hu => Filter.Eventually.of_forall (scaled_bound hu)) hb
    (Filter.Eventually.of_forall scaled_pointwise)
  rw [integral_const_mul,show (∫ z : ℝ, gauss z) = Real.sqrt Real.pi by simpa [gauss] using integral_gaussian (1:ℝ)] at h
  have h' := (h.div_const (2*Real.pi)).congr' ((eventually_gt_atTop (0:ℝ)).mono fun _ hu => scaled_average hu)
  convert! h' using 1
  field_simp

lemma p0_nonneg (t : ℝ) : 0 ≤ p0 t := by
  unfold p0 avg
  apply div_nonneg _ (by positivity)
  exact intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) (fun _ _ => (Real.exp_pos _).le)

lemma p1_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ p1 t := by
  rw [←ibp t]
  apply mul_nonneg (by positivity)
  unfold avg
  apply div_nonneg _ (by positivity)
  exact intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) (fun x _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)

lemma scaled_p0_zero : Tendsto (fun u : ℝ => p0 (u^2)) atTop (𝓝 0) := by
  have hw : Tendsto (fun u : ℝ => w (u^2)) atTop (𝓝 0) := by
    apply (scaled_w_limit.div_atTop tendsto_id).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    change u*w (u^2)/u = _
    field_simp
  exact squeeze_zero (fun u => p0_nonneg (u^2)) (fun u => by unfold w;linarith [p1_nonneg (sq_nonneg u)]) hw

theorem bracket_limit : Tendsto bracket atTop (𝓝 (2-4/Real.pi)) := by
  have h := ((tendsto_const_nhds (x:=(2:ℝ))).sub (((scaled_w_limit.pow 2).const_mul 4).add ((scaled_p0_zero.pow 2).const_mul 2))).comp Real.tendsto_sqrt_atTop
  have he : 2 - (4*(Real.sqrt Real.pi / Real.pi)^2 + 2*(0:ℝ)^2) = 2-4/Real.pi := by
    field_simp [Real.pi_ne_zero];nlinarith [Real.sq_sqrt Real.pi_pos.le]
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simp only [Function.comp_apply,Real.sq_sqrt ht,mul_pow,bracket]
  ring

end OMA.SkellamEdge
end

section
namespace OMA.JointPoisson
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Interval

theorem tie_le_quarter {t : ℝ} (ht : 16 ≤ t) : OMA.SkellamEdge.p0 t ≤ 1/4 := by
  let φ := OMA.SkellamEdge.phi t
  let g (x : ℝ) := Real.exp (-(4:ℝ)*x^2)
  have hi : Integrable g := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<4)
  have hp : Real.pi^2 ≤ t := by nlinarith [Real.pi_lt_four,Real.pi_pos,sq_nonneg (4-Real.pi),mul_nonneg (show 0 ≤ 4-Real.pi by linarith [Real.pi_lt_four]) (show 0 ≤ 4+Real.pi by linarith [Real.pi_pos])]
  have hbound (x : ℝ) (hx : |x| ≤ Real.pi) : φ x ≤ g x := by
    apply Real.exp_le_exp.mpr
    have hcos := Real.cos_le_one_sub_mul_cos_sq hx
    have hc : 4 ≤ 4*t/Real.pi^2 := (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr (by linarith)
    calc
      -2*t*(1-Real.cos x) ≤ -2*t*((2/Real.pi^2)*x^2) := mul_le_mul_of_nonpos_left (by linarith) (by linarith)
      _ = -(4*t/Real.pi^2)*x^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (neg_le_neg hc) (sq_nonneg _)
  have hc : Continuous φ := by unfold φ SkellamEdge.phi;fun_prop
  have hg : Continuous g := by unfold g;fun_prop
  have hd : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have h1 := intervalIntegral.integral_mono_on (μ:=volume) hd (hc.intervalIntegrable _ _) (hg.intervalIntegrable _ _) (fun x hx => hbound x (abs_le.mpr hx))
  have h2 : (∫ x : ℝ in -Real.pi..Real.pi,g x) ≤ ∫ x : ℝ,g x := by
    rw [intervalIntegral.integral_of_le hd]
    exact setIntegral_le_integral hi (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
  have h3 : (∫ x : ℝ,g x) = Real.sqrt (Real.pi/4) := integral_gaussian 4
  change (∫ x : ℝ in -Real.pi..Real.pi,φ x)/(2*Real.pi) ≤ 1/4
  apply (div_le_iff₀ (by positivity)).mpr
  have hs : Real.sqrt (Real.pi/4) ≤ Real.pi/2 := (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith [Real.pi_gt_three,sq_nonneg (Real.pi-1)]⟩
  linarith

theorem contacts_l2_sixteen (u : ℝ≥0) (hu : 16 ≤ (u:ℝ)) :
    Real.sqrt (∫ x, contacts x ^ 2 ∂(law 4 u)) ≤ 1/4 := by
  have h (x : Counts 4) : contacts x^2 = contacts x := by unfold contacts;split <;> norm_num
  simp_rw [h]
  rw [integral_eq_testMean,(four_expectations u).2,meanTie_eq_p0,Real.sqrt_sq (SkellamEdge.p0_nonneg _)]
  exact tie_le_quarter hu

theorem contacts_second_sixteen (u : ℝ≥0) (hu : 16 ≤ (u:ℝ)) :
    |testSecond contacts u| ≤ Real.sqrt 2/u := by
  have hup : 0 < (u:ℝ) := by linarith
  have hpoly (x : Counts 4) : |contacts x| ≤ 1*((total x:ℝ)+1)^0 := by unfold contacts; split <;> norm_num
  refine (derivative_norm_bounds u hup 0 1 hpoly).2.trans ?_
  calc
    _ ≤ (1/4:ℝ)*Real.sqrt (2*((4:ℝ)/u)^2) := mul_le_mul_of_nonneg_right (contacts_l2_sixteen u hu) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_sq (by positivity)];ring

end OMA.JointPoisson
end

section
namespace OMA.JointPoisson
open Real MeasureTheory ProbabilityTheory Sharper
open scoped NNReal

theorem occupancyProfile_curvature74 (t:ℝ) (ht : 16 ≤ t) : |occupancyProfileDD t| ≤ 74/t := by
  let u : ℝ≥0 := ⟨t,by linarith⟩
  have hp : 0 < (u:ℝ) := by change 0 < t; linarith
  have hu : 16 ≤ (u:ℝ) := ht
  have h2 : sqrt 2 ≤ 10/7 := (sqrt_le_iff).2 ⟨by norm_num,by norm_num⟩
  have h3 : sqrt 3 ≤ 7/4 := (sqrt_le_iff).2 ⟨by norm_num,by norm_num⟩
  have l2i : sqrt (∫ x, incident x^2 ∂law 3 u) ≤ (5/2)*(u:ℝ) := by
    rw [incident_square]
    apply (sqrt_le_iff).mpr ⟨by positivity,?_⟩
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hu)]
  have l2s : sqrt (∫ x, separate x^2 ∂law 4 u) ≤ 2*(u:ℝ) := by
    rw [separate_square]
    apply (sqrt_le_iff).mpr ⟨by positivity,le_of_eq (by ring)⟩
  have a := sharp_quot (f:=incident) (r:=3) (C:=5/2) (A:=35/8) (B:=75/7) u hu
    (by norm_num) (by norm_num) (by norm_num) (pair_bound 0 1 0 2)
    (pair_moment_bounds (r:=3) u hp (i:=0) (j:=1) (k:=0) (l:=2) (by decide) (by decide)).1
    l2i (by norm_num only [Nat.cast_ofNat]; linarith) (by norm_num only [Nat.cast_ofNat]; linarith)
  have b := sharp_quot (f:=separate) (r:=4) (C:=2) (A:=4) (B:=80/7) u hu
    (by norm_num) (by norm_num) (by norm_num) (pair_bound 0 1 2 3)
    (pair_moment_bounds (r:=4) u hp (i:=0) (j:=1) (k:=2) (l:=3) (by decide) (by decide)).1
    l2s (by norm_num) (by norm_num only [Nat.cast_ofNat]; linarith)
  have c := contacts_second_sixteen u hu
  have a' := abs_le.mp a; have b' := abs_le.mp b
  have c' := abs_le.mp (c.trans (div_le_div_of_nonneg_right h2 hp.le))
  change |2*quotDD incident (u:ℝ)-3*quotDD separate (u:ℝ)-4*testSecond contacts (u:ℝ)| ≤ 74/(u:ℝ)
  apply abs_le.mpr
  constructor <;> rcases a' with ⟨a1,a2⟩ <;> rcases b' with ⟨b1,b2⟩ <;> rcases c' with ⟨c1,c2⟩ <;>
    field_simp [hp.ne'] at a1 a2 b1 b2 c1 c2 ⊢ <;> nlinarith

theorem occupancyProfile_cell74 {a b x : ℝ} (ha : 16 ≤ a) (hx : x ∈ Set.Icc a b) :
    occupancyProfile x ≤ max (occupancyProfile a) (occupancyProfile b) + (74/a)*(b-a)^2/8 := by
  have hap : 0 < a := by linarith
  apply OMA.OccupancyInterpolation.cell_upper (f₁:=occupancyProfileD) (f₂:=occupancyProfileDD) hx (by positivity)
  · intro z hz; exact (profile_deriv z (hap.trans_le hz.1)).1.continuousAt.continuousWithinAt
  · intro z hz; exact (profile_deriv z (hap.trans hz.1)).1
  · intro z hz; exact (profile_deriv z (hap.trans hz.1)).2
  · intro z hz
    have h := (abs_le.mp (occupancyProfile_curvature74 z (ha.trans hz.1.le))).1
    exact (neg_le_neg (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 74) hap hz.1.le)).trans h

end OMA.JointPoisson
end

section
namespace OMA.JointPoisson
open Real

theorem mid_grid_cell (i:ℕ) (x:ℝ)
    (lo : (64+3*(i:ℝ))/64 ≤ x) (hi : x ≤ (64+3*((i:ℝ)+1))/64) :
    occupancyProfile x ≤
      max (occupancyProfile ((64+3*(i:ℝ))/64)) (occupancyProfile ((64+3*((i:ℝ)+1))/64))
        + (236*9)/(512*(64+3*(i:ℝ))) := by
  have g := occupancyProfile_cell236 (by linarith [Nat.cast_nonneg (α:=ℝ) i] : 1 ≤ (64+3*(i:ℝ))/64) ⟨lo,hi⟩
  have id : ((64+3*((i:ℝ)+1))/64 - (64+3*(i:ℝ))/64) = 3/64 := by ring
  rw [id] at g
  convert! g using 2
  field_simp [show (64+3*(i:ℝ)) ≠ 0 by positivity] <;> ring

theorem high_grid_cell (i:ℕ) (x:ℝ)
    (lo : (512+3*(i:ℝ))/32 ≤ x) (hi : x ≤ (512+3*((i:ℝ)+1))/32) :
    occupancyProfile x ≤
      max (occupancyProfile ((512+3*(i:ℝ))/32)) (occupancyProfile ((512+3*((i:ℝ)+1))/32))
        + (74*9)/(256*(512+3*(i:ℝ))) := by
  have g := occupancyProfile_cell74 (by linarith [Nat.cast_nonneg (α:=ℝ) i] : 16 ≤ (512+3*(i:ℝ))/32) ⟨lo,hi⟩
  have id : ((512+3*((i:ℝ)+1))/32 - (512+3*(i:ℝ))/32) = 3/32 := by ring
  rw [id] at g
  convert! g using 2
  field_simp [show (512+3*(i:ℝ)) ≠ 0 by positivity] <;> ring

end OMA.JointPoisson
end

section
namespace BanicIntervals.ReducedGrid
open OMA.JointPoisson
open scoped NNReal

private theorem uPos : (0:ℝ) < unit := by unfold unit; positivity
private theorem gPos : (0:ℝ) < grid := by norm_num [grid]
private abbrev upper (z:ℕ) := profileCeiling z z (endpoint z) (endpoint z)

private theorem good {z : ℕ} (hz : z ≤ 400*grid) : GoodEndpoint z (endpoint z) := by
  obtain ⟨ha,hm,hA,hM⟩ := endpoint_baseline_enclosures hz
  constructor
  · intro k hk;exact endpoint_mass_upper hz (by simpa only [(endpoint_sizes z).2] using hk)
  · intro k hk;exact endpoint_moment_encloses hz (by simpa only [(endpoint_sizes z).2] using hk)
  · exact hm
  · rw [mul_comm];exact (div_le_iff₀ uPos).mp hM
  · exact ha
  · rw [mul_comm];exact (div_le_iff₀ uPos).mp hA

private theorem point (z : ℕ) (hz : 0 < z) (hmax : z ≤ 400*grid) :
    (unit:ℝ)*occupancyProfile ((z:ℝ)/grid) ≤ (upper z:ℝ) := by
  obtain ⟨hp,hs,hc,hj⟩ := endpoint_geometry (l:=z) (r:=z) (Or.inr rfl)
  simpa only [leafRate,NNReal.coe_div,NNReal.coe_natCast] using
    poisson_leaf hz le_rfl _ _ (good hmax) (good hmax) hs hp hc hj
      (fun k _ => le_total _ _) (leafRate z) le_rfl le_rfl

private theorem ceiling_le : (threshold:ℝ) ≤ (unit:ℝ)*(105226/100000) := by
  have b := floor_product (105226*unit) (show (0:ℤ)<100000 by norm_num)
  unfold threshold
  push_cast at b
  linarith

private theorem combine {a b v e : ℝ} {l r f : ℤ}
    (ha : (unit:ℝ)*a ≤ (l:ℝ)) (hb : (unit:ℝ)*b ≤ (r:ℝ))
    (h : v ≤ max a b + e) (hfee : (unit:ℝ)*e ≤ (f:ℝ))
    (ok : max l r + f < threshold) : v ≤ 105226/100000 := by
  have x := mul_le_mul_of_nonneg_left h uPos.le
  rw [mul_add,mul_max_of_nonneg _ _ uPos.le] at x
  have y : max (l:ℝ) (r:ℝ) + (f:ℝ) < (threshold:ℝ) := by exact_mod_cast ok
  exact le_of_mul_le_mul_left ((x.trans (add_le_add (max_le_max ha hb) hfee)).trans (y.le.trans ceiling_le)) uPos

private lemma rounding (v d:ℤ) (hd : 0 < d) :
    (unit:ℝ)*((v:ℝ)/(d:ℝ)) ≤ (roundUp (v*unit) d:ℝ) := by
  rw [mul_div_assoc', div_le_iff₀ (show (0:ℝ) < (d:ℝ) by exact_mod_cast hd)]
  simpa only [Int.cast_mul,mul_comm] using ceil_product (v*unit) hd

private noncomputable def mr (i:ℕ) : ℝ := (64+3*(i:ℝ))/64
private noncomputable def hr (i:ℕ) : ℝ := (512+3*(i:ℝ))/32

private lemma mid_rate (i:ℕ) : ((midKnot i:ℕ):ℝ)/grid = mr i := by
  norm_num [midKnot,grid,mr] <;> ring
private lemma high_rate (i:ℕ) : ((highKnot i:ℕ):ℝ)/grid = hr i := by
  norm_num [highKnot,grid,hr] <;> ring

private lemma mid_point (i : ℕ) (hi : i ≤ 320) : (unit:ℝ)*occupancyProfile (mr i) ≤ (upper (midKnot i):ℝ) := by
  rw [← mid_rate]
  apply point
  · unfold midKnot; exact Nat.mul_pos (by omega) (by decide)
  · calc
      midKnot i ≤ midKnot 320 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 400*grid := by decide
private lemma high_point (i : ℕ) (hi : i ≤ 4096) : (unit:ℝ)*occupancyProfile (hr i) ≤ (upper (highKnot i):ℝ) := by
  rw [← high_rate]
  apply point
  · unfold highKnot; exact Nat.mul_pos (by omega) (by decide)
  · calc
      highKnot i ≤ highKnot 4096 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 400*grid := by decide

private theorem middle_one (i:ℕ) (hi:i<320) (h₁ : midPass i=true) (h₂ : midPass (i+1)=true)
    (x:ℝ) (hl:mr i ≤ x) (hr':x ≤ mr (i+1)) : occupancyProfile x ≤ 105226/100000 := by
  have h := mid_grid_cell i x hl (by simpa only [mr,Nat.cast_add,Nat.cast_one] using hr')
  apply combine (e:=(236*9:ℝ)/(512*(64+3*(i:ℝ)))) (mid_point i hi.le) (mid_point (i+1) (by omega)) _ _ (point_pair (k:=midKnot) (f:=midFee) i h₁ h₂)
  · simpa only [mr,Nat.cast_add,Nat.cast_one] using h
  · have b := rounding (236*9) ((512*(64+3*i):ℕ):ℤ) (by positivity)
    simpa only [midFee,Int.cast_add,Int.cast_natCast,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Int.cast_mul,Int.cast_ofNat,mul_assoc] using b

private theorem high_one (i:ℕ) (hi:i<4096) (h₁ : highPass i=true) (h₂ : highPass (i+1)=true)
    (x:ℝ) (hl:hr i ≤ x) (hr':x ≤ hr (i+1)) : occupancyProfile x ≤ 105226/100000 := by
  have h := high_grid_cell i x hl (by simpa only [hr,Nat.cast_add,Nat.cast_one] using hr')
  apply combine (e:=(74*9:ℝ)/(256*(512+3*(i:ℝ)))) (high_point i hi.le) (high_point (i+1) (by omega)) _ _ (point_pair (k:=highKnot) (f:=highFee) i h₁ h₂)
  · simpa only [hr,Nat.cast_add,Nat.cast_one] using h
  · have b := rounding (74*9) ((256*(512+3*i):ℕ):ℤ) (by positivity)
    simpa only [highFee,Int.cast_add,Int.cast_natCast,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Int.cast_mul,Int.cast_ofNat,mul_assoc] using b

private theorem adjacent (q:ℕ → ℝ) (P:ℝ → Prop) (n:ℕ)
    (h : ∀ i < n, ∀ x, q i ≤ x → x ≤ q (i+1) → P x) (pos:0 < n) :
    ∀ x, q 0 ≤ x → x ≤ q n → P x := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro x hx hy
    by_cases hn : n=0
    · subst n; exact h 0 (by decide) x hx hy
    rcases le_total x (q n) with ha | ha
    · exact ih (fun i hi => h i (by omega)) (by omega) x hx ha
    · exact h n (by omega) x ha hy

theorem middle_from_knots (covered : ∀ i ≤ 320, midPass i = true) {x:ℝ} (lo:1 ≤ x) (hi:x ≤ 16) :
    occupancyProfile x ≤ 105226/100000 := by
  apply adjacent mr _ 320 (fun i j => middle_one i j (covered i (by omega)) (covered (i+1) (by omega))) (by decide) x
  · simpa only [mr,Nat.cast_zero,mul_zero,add_zero,div_self (by norm_num : (64:ℝ)≠0)] using lo
  · norm_num [mr];exact hi

theorem high_from_knots {n:ℕ} (hn : 0 < n) (hcap : n ≤ 4096) (covered : ∀ i ≤ n, highPass i = true)
    {x:ℝ} (lo:16 ≤ x) (hi:x ≤ (512+3*(n:ℝ))/32) : occupancyProfile x ≤ 105226/100000 := by
  apply adjacent hr _ n (fun i j => high_one i (by omega) (covered i (by omega)) (covered (i+1) (by omega))) hn x
  · norm_num [hr];exact lo
  · exact hi

end BanicIntervals.ReducedGrid
end

section
namespace BanicPoissonTail
open Real Set

private lemma nonneg_via_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (h0 : f 0 = 0) (h : ∀ y : ℝ, 0 ≤ y → 0 ≤ deriv f y)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    hf.continuous.continuousOn hf.differentiableOn (fun y hy => h y (interior_subset hy))
  simpa [h0] using hm (show (0 : ℝ) ∈ Ici 0 by simp) (show x ∈ Ici 0 from hx) hx

private theorem remainder1 (y : ℝ) (hy : 0 ≤ y) : 0 ≤ y - sin y := by
  apply nonneg_via_deriv (f := fun y : ℝ => y - sin y) (by fun_prop) (by norm_num) _ hy
  intro x hx
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_div_const,
    deriv_fun_pow, deriv_id'', deriv_const', Real.deriv_cos, Real.deriv_sin]
  nlinarith [Real.cos_le_one x]

private theorem remainder2 (y : ℝ) (hy : 0 ≤ y) : 0 ≤ cos y - 1 + y^2/2 := by
  apply nonneg_via_deriv (f := fun y : ℝ => cos y - 1 + y^2/2) (by fun_prop) (by norm_num) _ hy
  intro x hx
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_div_const,
    deriv_fun_pow, deriv_id'', deriv_const', Real.deriv_cos, Real.deriv_sin]
  nlinarith [remainder1 x hx]

private theorem remainder3 (y : ℝ) (hy : 0 ≤ y) : 0 ≤ sin y - y + y^3/6 := by
  apply nonneg_via_deriv (f := fun y : ℝ => sin y - y + y^3/6) (by fun_prop) (by norm_num) _ hy
  intro x hx
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_div_const,
    deriv_fun_pow, deriv_id'', deriv_const', Real.deriv_cos, Real.deriv_sin]
  nlinarith [remainder2 x hx]

private theorem remainder4 (y : ℝ) (hy : 0 ≤ y) : 0 ≤ 1 - y^2/2 + y^4/24 - cos y := by
  apply nonneg_via_deriv (f := fun y : ℝ => 1 - y^2/2 + y^4/24 - cos y) (by fun_prop) (by norm_num) _ hy
  intro x hx
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_div_const,
    deriv_fun_pow, deriv_id'', deriv_const', Real.deriv_cos, Real.deriv_sin]
  nlinarith [remainder3 x hx]

private theorem remainder5 (y : ℝ) (hy : 0 ≤ y) : 0 ≤ y - y^3/6 + y^5/120 - sin y := by
  apply nonneg_via_deriv (f := fun y : ℝ => y - y^3/6 + y^5/120 - sin y) (by fun_prop) (by norm_num) _ hy
  intro x hx
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_div_const,
    deriv_fun_pow, deriv_id'', deriv_const', Real.deriv_cos, Real.deriv_sin]
  nlinarith [remainder4 x hx]

private theorem remainder6 (y : ℝ) (hy : 0 ≤ y) : 0 ≤ cos y - 1 + y^2/2 - y^4/24 + y^6/720 := by
  apply nonneg_via_deriv (f := fun y : ℝ => cos y - 1 + y^2/2 - y^4/24 + y^6/720) (by fun_prop) (by norm_num) _ hy
  intro x hx
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_div_const,
    deriv_fun_pow, deriv_id'', deriv_const', Real.deriv_cos, Real.deriv_sin]
  nlinarith [remainder5 x hx]

theorem globalCosTaylor (x : ℝ) :
    0 ≤ cos x - 1 + x^2/2 ∧
    cos x - 1 + x^2/2 ≤ x^4/24 ∧
    |cos x - 1 + x^2/2 - x^4/24| ≤ x^6/720 := by
  have aux (y : ℝ) (hy : 0 ≤ y) := And.intro (remainder2 y hy)
      (And.intro (remainder4 y hy) (remainder6 y hy))
  rcases le_total 0 x with hx|hx
  · obtain ⟨h2,h4,h6⟩ := aux x hx
    rw [abs_le]; exact ⟨h2, by linarith, by linarith, by nlinarith [sq_nonneg (x^3)]⟩
  · obtain ⟨h2,h4,h6⟩ := aux (-x) (by linarith)
    rw [cos_neg] at h2 h4 h6
    have h02 : (-x)^2 = x^2 := by ring
    have h04 : (-x)^4 = x^4 := by ring
    have h06 : (-x)^6 = x^6 := by ring
    simp only [h02, h04, h06] at h2 h4 h6
    rw [abs_le]; exact ⟨h2, by linarith, by linarith, by nlinarith [sq_nonneg (x^3)]⟩

theorem globalSinTaylor (x : ℝ) :
    |sin x - x| ≤ |x|^3 / 6 ∧
    |sin x - x + x^3/6| ≤ |x|^5/120 := by
  rcases le_total 0 x with hx|hx
  · have h1 := remainder1 x hx
    have h3 := remainder3 x hx
    have h5 := remainder5 x hx
    rw [abs_of_nonneg hx, abs_le, abs_le]
    constructor <;> constructor <;> nlinarith [pow_nonneg hx 3, pow_nonneg hx 5]
  · have h1 := remainder1 (-x) (by linarith)
    have h3 := remainder3 (-x) (by linarith)
    have h5 := remainder5 (-x) (by linarith)
    rw [abs_of_nonpos hx, abs_le, abs_le]
    simp only [sin_neg] at h1 h3 h5
    constructor <;> constructor <;> nlinarith [pow_nonneg (neg_nonneg.mpr hx) 3,
      pow_nonneg (neg_nonneg.mpr hx) 5]

theorem exp_sub_one_le_mul (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg x) (Real.exp_pos x).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  linarith

theorem exp_quadratic_remainder (x : ℝ) (hx : 0 ≤ x) :
    |Real.exp x - 1 - x| ≤ Real.exp x * (x^2/2) := by
  have h0 : 0 ≤ Real.exp x - 1 - x := by linarith [Real.add_one_le_exp x]
  rw [abs_of_nonneg h0]
  suffices h : 0 ≤ Real.exp x * (x^2/2) - Real.exp x + 1 + x by linarith
  apply nonneg_via_deriv
    (f := fun y : ℝ => Real.exp y * (y^2/2) - Real.exp y + 1 + y)
    (by fun_prop) (by norm_num) _ hx
  intro y hy
  simp (disch := fun_prop) only [deriv_fun_sub, deriv_fun_add, deriv_fun_mul,
    deriv_div_const, deriv_fun_pow, deriv_id'', deriv_const', Real.deriv_exp]
  nlinarith [exp_sub_one_le_mul y, mul_nonneg (Real.exp_pos y).le (sq_nonneg y)]

theorem exp_cos_remainder {δ a ψ b D B η ζ : ℝ}
    (hδ : 0 ≤ δ) (hD : δ ≤ D) (hη : |δ-a| ≤ η)
    (hψ : |ψ| ≤ B) (hb : |b| ≤ B) (hζ : |ψ-b| ≤ ζ) :
    |Real.exp δ * Real.cos ψ - (1 + a - b^2/2)| ≤
      Real.exp δ * (D^2/2 + η + B^4/24 + B*ζ + D*B^2/2) := by
  have hB : 0 ≤ B := (abs_nonneg ψ).trans hψ
  have hD0 := hδ.trans hD
  have hη0 := (abs_nonneg _).trans hη
  have hζ0 := (abs_nonneg _).trans hζ
  have he := Real.one_le_exp hδ
  have he0 := (Real.exp_pos δ).le
  have he1 : |Real.exp δ-1| ≤ Real.exp δ * D := by
    rw [abs_of_nonneg (by linarith : 0 ≤ Real.exp δ-1)]
    exact (exp_sub_one_le_mul δ).trans (by nlinarith [mul_le_mul_of_nonneg_left hD he0])
  have hδ₂ := pow_le_pow_left₀ hδ hD 2
  have hψ₂ : ψ^2 ≤ B^2 := by simpa using pow_le_pow_left₀ (abs_nonneg ψ) hψ 2
  have hψ₄ : ψ^4 ≤ B^4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hψ₂) (show 0 ≤ B^2+ψ^2 by positivity)]
  obtain ⟨hc, hc', _⟩ := globalCosTaylor ψ
  have hc1 : |Real.cos ψ-1| ≤ B^2/2 := by
    rw [abs_of_nonpos (by linarith [Real.cos_le_one ψ])]
    linarith
  have hc2 : |Real.cos ψ-1+ψ^2/2| ≤ B^4/24 := by
    rw [abs_of_nonneg hc]; linarith
  have hdif : |b^2-ψ^2| ≤ ζ*(2*B) := by
    rw [show b^2-ψ^2=(ψ-b)*(-(ψ+b)) by ring, abs_mul, abs_neg]
    exact mul_le_mul hζ ((abs_add_le ψ b).trans (by linarith)) (abs_nonneg _) hζ0
  have hmix : |(Real.exp δ-1)*(Real.cos ψ-1)| ≤ (Real.exp δ*D)*(B^2/2) := by
    rw [abs_mul]
    exact mul_le_mul he1 hc1 (abs_nonneg _) (mul_nonneg he0 hD0)
  have hmain :
      |Real.exp δ * Real.cos ψ - (1 + a - b^2/2)| ≤
      |Real.exp δ-1-δ| + |δ-a| + |Real.cos ψ-1+ψ^2/2| + |(b^2-ψ^2)/2| +
      |(Real.exp δ-1)*(Real.cos ψ-1)| := by
    rw [show Real.exp δ * Real.cos ψ - (1+a-b^2/2) =
      (Real.exp δ-1-δ) + (δ-a) + (Real.cos ψ-1+ψ^2/2) + (b^2-ψ^2)/2 +
      (Real.exp δ-1)*(Real.cos ψ-1) by ring]
    grw [abs_add_le, abs_add_le, abs_add_le, abs_add_le]
  rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hmain
  have hηe := mul_le_mul_of_nonneg_right he hη0
  have hBe := mul_le_mul_of_nonneg_right he (show 0 ≤ B^4/24 by positivity)
  have hζe := mul_le_mul_of_nonneg_right he (mul_nonneg hB hζ0)
  have hexp := exp_quadratic_remainder δ hδ
  nlinarith [mul_le_mul_of_nonneg_left hδ₂ he0]

end BanicPoissonTail
end

section
namespace BanicPoissonTail
open Real
open scoped BigOperators

variable {ι : Type*}

noncomputable def average (S : Finset ι) (w x : ι → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ S, w i * f (x i)

private lemma average_mono (S : Finset ι) {w x : ι → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i)
    {f g : ℝ → ℝ} (h : ∀ y, f y ≤ g y) : average S w x f ≤ average S w x g :=
  Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h _) (hw i hi))

private lemma absoluteAverage (S : Finset ι) {w x : ι → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i)
    {f g : ℝ → ℝ} (h : ∀ y, |f y| ≤ g y) : |average S w x f| ≤ average S w x g := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [abs_mul, abs_of_nonneg (hw i hi)]
  exact mul_le_mul_of_nonneg_left (h _) (hw i hi)

private lemma average_sub (S : Finset ι) (w x : ι → ℝ) (f g : ℝ → ℝ) :
    average S w x f - average S w x g = average S w x (fun y => f y - g y) := by
  simp only [average, mul_sub, Finset.sum_sub_distrib]

theorem finiteJumpExpansion (S : Finset ι) (w x : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (shift : ℝ) :
    let A := average S w x
    let δ := A (fun y => cos y - 1 + y^2/2)
    let a := A (fun y => y^4/24)
    let ψ := shift + A (fun y => sin y - y)
    let b := shift - A (fun y => y^3/6)
    let B := |shift| + A (fun y => |y|^3/6)
    |exp δ * cos ψ - (1 + a - b^2/2)| ≤ exp δ * (a^2/2 + A (fun y => y^6/720)
      + B^4/24 + B * A (fun y => |y|^5/120) + a * B^2/2) := by
  dsimp only
  apply exp_cos_remainder
  · exact Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (globalCosTaylor _).1)
  · exact average_mono S hw (fun y => (globalCosTaylor y).2.1)
  · rw [average_sub]
    exact absoluteAverage S hw (fun y => (globalCosTaylor y).2.2)
  · exact (abs_add_le _ _).trans (add_le_add le_rfl
      (absoluteAverage S hw (fun y => (globalSinTaylor y).1)))
  · rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_neg]
    apply absoluteAverage S hw
    intro y
    rw [abs_div, abs_pow, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
  · have hid :
        shift + average S w x (fun y => sin y - y) -
          (shift - average S w x (fun y => y^3/6)) =
        average S w x (fun y => sin y - y + y^3/6) := by
      simp only [average, mul_add, Finset.sum_add_distrib]
      ring
    rw [hid]
    exact absoluteAverage S hw (fun y => (globalSinTaylor y).2)

end BanicPoissonTail
end

section
namespace BanicPoissonTail
open Real

theorem boundedJumpMoments {ι : Type*} (S : Finset ι) {w l : ι → ℝ} {r : ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i) (hl : ∀ i ∈ S, |l i| ≤ r)
    (hQ : ∑ i ∈ S, w i * (l i)^2 = r^2) (j : ℕ) :
    ∑ i ∈ S, w i * |l i|^(j+2) ≤ r^(j+2) := by
  calc
    _ ≤ ∑ i ∈ S, (w i * (l i)^2) * r^j := by
      apply Finset.sum_le_sum
      intro i hi
      have hp := pow_le_pow_left₀ (abs_nonneg (l i)) (hl i hi) j
      have hn : 0 ≤ w i * (l i)^2 := mul_nonneg (hw i hi) (sq_nonneg _)
      rw [pow_add, sq_abs]
      nlinarith [mul_le_mul_of_nonneg_left hp hn]
    _ = r^(j+2) := by rw [← Finset.sum_mul, hQ, pow_add]; ring

end BanicPoissonTail
end

section
namespace BanicPoissonTail
open Real
open scoped BigOperators
set_option maxHeartbeats 1000000 in

variable {ι : Type*}

private lemma scaledAbsoluteMoment (S : Finset ι) (w l : ι → ℝ) {h : ℝ}
    (hh : 0 < h) (k : ℕ) (c : ℝ) :
    average S (fun i => h^2*w i) (fun i => l i/h) (fun x => |x|^(k+2)/c) =
      (∑ i ∈ S, w i * |l i|^(k+2))/(c*h^k) := by
  unfold average
  rw [div_eq_mul_inv (∑ i ∈ S, w i*|l i|^(k+2)), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  rw [abs_div, abs_of_pos hh, div_pow, pow_add h]
  by_cases hc : c = 0
  · simp [hc]
  · field_simp <;> ring

theorem innerWalkExpansion (S : Finset ι) (w l : ι → ℝ) {h r z : ℝ} (hh : 0 < h)
    (hr : 0 ≤ r) (hin : r ≤ h) (hz : |z| ≤ r)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hl : ∀ i ∈ S, |l i| ≤ r)
    (hQ : ∑ i ∈ S, w i * (l i)^2 = r^2) :
    let A := average S (fun i => h^2*w i) (fun i => l i/h)
    let ψ := z/h + A (fun x => sin x - x)
    let δ := A (fun x => cos x - 1 + x^2/2)
    let a := A (fun x => x^4/24)
    let b := z/h - A (fun x => x^3/6)
    |exp δ*cos ψ - (1+a-b^2/2)| ≤ (exp (r^2/24) / h^4) *
      (r^8/1152+r^6/720+(r+r^3/6)^4/24+(r+r^3/6)*r^5/120+r^4*(r+r^3/6)^2/48) := by
  let A := average S (fun i => h^2*w i) (fun i => l i/h)
  dsimp only
  have hwm (i) (hi : i ∈ S) : 0 ≤ h^2*w i := mul_nonneg (sq_nonneg _) (hw i hi)
  have hM (k : ℕ) {c : ℝ} (hc : 0 < c) :
      A (fun x => |x|^(k+2)/c) ≤ r^(k+2)/(c*h^k) := by
    exact (scaledAbsoluteMoment S w l hh k c).le.trans
      (div_le_div_of_nonneg_right (boundedJumpMoments S hw hl hQ k) (by positivity))
  have hmon {f g : ℝ → ℝ} (hfg : ∀ x, f x ≤ g x) : A f ≤ A g :=
    Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hfg _) (hwm i hi))
  have h4 (x : ℝ) : |x|^(2+2) = x^4 := by
    change |x|^(2*2) = x^(2*2)
    rw [pow_mul,pow_mul,sq_abs]
  have h6 (x : ℝ) : |x|^(4+2) = x^6 := by
    change |x|^(2*3) = x^(2*3)
    rw [pow_mul,pow_mul,sq_abs]
  have ha : A (fun x => x^4/24) ≤ r^4/(24*h^2) := by
    simpa only [h4] using (hM 2 (c:=24) (by norm_num))
  have hη : A (fun x => x^6/720) ≤ r^6/(720*h^4) := by
    simpa only [h6] using (hM 4 (c:=720) (by norm_num))
  have hζ : A (fun x => |x|^5/120) ≤ r^5/(120*h^3) := hM 3 (by norm_num)
  have hB : |z/h| + A (fun x => |x|^3/6) ≤ (r+r^3/6)/h := by
    have hm := hM 1 (c:=6) (by norm_num)
    rw [abs_div, abs_of_pos hh]
    have hz' := div_le_div_of_nonneg_right hz hh.le
    have hid : (r+r^3/6)/h=r/h+r^3/(6*h^1) := by ring
    rw [hid]
    exact add_le_add hz' hm
  have hpos {f : ℝ → ℝ} (hf : ∀ y, 0 ≤ f y) : 0 ≤ A f :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hwm i hi) (hf _))
  have hA0 : 0 ≤ A (fun x => x^4/24) := hpos (fun x => by positivity)
  have hB0 : 0 ≤ |z/h|+A (fun x => |x|^3/6) := add_nonneg (abs_nonneg _) (hpos (fun _ => by positivity))
  have hζ0 : 0 ≤ A (fun x => |x|^5/120) := hpos (fun _ => by positivity)
  have hη0 : 0 ≤ A (fun x => x^6/720) := hpos (fun _ => by positivity)
  have hδ := hmon (fun x => (globalCosTaylor x).2.1)
  have hδ' : A (fun y => cos y - 1 + y^2/2) ≤ r^2/24 := (hδ.trans ha).trans (by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hin 2) (sq_nonneg r)])
  have hfinite := finiteJumpExpansion S (fun i => h^2*w i) (fun i => l i/h) hwm (z/h)
  dsimp only at hfinite
  refine hfinite.trans ?_
  calc
    _ ≤ exp (r^2/24)*((r^4/(24*h^2))^2/2 + r^6/(720*h^4) +
        ((r+r^3/6)/h)^4/24 + ((r+r^3/6)/h)*(r^5/(120*h^3)) +
        (r^4/(24*h^2))*((r+r^3/6)/h)^2/2) := by
      gcongr
    _ = _ := by field_simp; ring

end BanicPoissonTail
end

section
namespace BanicPoissonTail
open MeasureTheory MeasureTheory.Measure Real
open scoped ENNReal

noncomputable def diagonalCoords : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1+p.2, p.1-p.2)
  invFun p := ((p.1+p.2)/2, (p.1-p.2)/2)
  left_inv p := by ext <;> dsimp <;> ring
  right_inv p := by ext <;> dsimp <;> ring
  map_add' p q := by ext <;> dsimp <;> ring
  map_smul' s p := by ext <;> dsimp <;> ring

theorem abs_det_diagonalCoords :
    |diagonalCoords.toLinearMap.det|=2 := by
  let f := diagonalCoords.toLinearMap
  have h : f.comp f = (2:ℝ) • LinearMap.id := by
    apply LinearMap.ext
    intro p
    apply Prod.ext <;> simp [f,diagonalCoords, two_smul] <;> ring
  have hd := congrArg LinearMap.det h
  rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id] at hd
  norm_num at hd
  change |f.det|=2
  apply (sq_eq_sq₀ (abs_nonneg _) (by norm_num)).mp
  rw [sq_abs]
  nlinarith

theorem integral_diagonalCoords (f : (ℝ × ℝ) → ℝ) :
    (∫ x : ℝ × ℝ, f (diagonalCoords x)) = (1/2 : ℝ) * ∫ y : ℝ × ℝ, f y := by
  haveI : IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by rw [volume_eq_prod]; infer_instance
  have hd : diagonalCoords.toLinearMap.det ≠ 0 := by
    have h := abs_det_diagonalCoords
    intro e
    rw [e,abs_zero] at h
    norm_num at h
  have hm : MeasurableEmbedding diagonalCoords :=
    diagonalCoords.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  rw [← hm.integral_map]
  change (∫ x, f x ∂Measure.map diagonalCoords.toLinearMap volume) = _
  rw [map_linearMap_addHaar_eq_smul_addHaar volume hd, integral_smul_measure, abs_inv,
    abs_det_diagonalCoords]
  norm_num [smul_eq_mul]

end BanicPoissonTail
end

section
namespace BanicPoissonTail
open Real Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

private noncomputable def twoScale (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (a*p.1, b*p.2)
  invFun p := (p.1/a, p.2/b)
  left_inv p := by ext <;> simp [ha,hb]
  right_inv p := by ext <;> dsimp <;> field_simp
  map_add' p q := by ext <;> dsimp <;> ring
  map_smul' s p := by ext <;> dsimp <;> ring

theorem integral_twoScale {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (F : (ℝ × ℝ) → ℝ) :
    (∫ x : ℝ × ℝ, F (a*x.1, b*x.2)) = (a*b)⁻¹ * ∫ y, F y := by
  let e := twoScale a b ha.ne' hb.ne'
  have hf : e.toLinearMap = (LinearMap.mulLeft ℝ a).prodMap (LinearMap.mulLeft ℝ b) := by
    apply LinearMap.ext
    intro p
    rfl
  have hd : e.toLinearMap.det = a*b := by rw [hf, LinearMap.det_prodMap, LinearMap.det_mulLeft, LinearMap.det_mulLeft]
  have hm : MeasurableEmbedding e := e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have : IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by rw [volume_eq_prod]; infer_instance
  change (∫ x, F (e x)) = _
  rw [← hm.integral_map]
  change (∫ x, F x ∂Measure.map e.toLinearMap volume) = _
  rw [map_linearMap_addHaar_eq_smul_addHaar volume (show e.toLinearMap.det ≠ 0 by
    rw [hd]; exact (mul_pos ha hb).ne'), hd, abs_of_pos (inv_pos.mpr (mul_pos ha hb)),
    integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (mul_pos ha hb).le)]
  rfl

theorem planarRadial (f : ℝ → ℝ) :
    (∫ x : ℝ × ℝ, f (sqrt (x.1^2+x.2^2))) = 2*π*∫ r in Ioi 0, r*f r := by
  rw [← integral_comp_polarCoord_symm, polarCoord_target]
  have h (p : ℝ × ℝ) : sqrt ((polarCoord.symm p).1^2+(polarCoord.symm p).2^2) = |p.1| := by
    change sqrt ((p.1*cos p.2)^2+(p.1*sin p.2)^2) = _
    rw [show (p.1*cos p.2)^2+(p.1*sin p.2)^2=p.1^2 by
      nlinarith [congrArg (fun t : ℝ => p.1^2*t) (sin_sq_add_cos_sq p.2)], sqrt_sq_eq_abs]
  simp_rw [h, smul_eq_mul]
  calc
    _ = ∫ x in Ioi (0:ℝ) ×ˢ Ioo (-π) π, (x.1*f (|x.1|)) * (1:ℝ) := by simp
    _ = (∫ x in Ioi (0:ℝ), x*f |x|) * ∫ _ in Ioo (-π) π, (1:ℝ) := by
      rw [← setIntegral_prod_mul, volume_eq_prod]
    _ = _ := by
      simp only [integral_const, measureReal_restrict_apply MeasurableSet.univ, univ_inter,
        volume_real_Ioo_of_le (a := -π) (b := π) (by linarith [pi_nonneg]), smul_eq_mul, mul_one]
      have h' : (∫ x in Ioi (0:ℝ), x*f |x|) = ∫ x in Ioi (0:ℝ), x*f x := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        simp [abs_of_pos (show 0 < x from hx)]
      rw [h']; ring

theorem ellipticRadiusIntegral {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (f : ℝ → ℝ) :
    (sqrt (4-s^2)/(2*π)) *
        (∫ x : ℝ × ℝ, f (sqrt (2*x.1^2+2*s*x.1*x.2+2*x.2^2))) =
      ∫ r in Ioi (0:ℝ), r*f r := by
  let a := sqrt ((2+s)/2)
  let b := sqrt ((2-s)/2)
  have ha₂ : a^2=(2+s)/2 := sq_sqrt (by positivity)
  have hb₂ : b^2=(2-s)/2 := sq_sqrt (by linarith)
  have ha : 0 < a := sqrt_pos.mpr (by positivity)
  have hb : 0 < b := sqrt_pos.mpr (by linarith)
  have hdet : sqrt (4-s^2) = 2*a*b := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by nlinarith [mul_nonneg (show 0 ≤ 2-s by linarith) (show 0 ≤ 2+s by linarith)])]
    calc
      _ = 4*((2+s)/2)*((2-s)/2) := by ring
      _ = _ := by rw [←ha₂,←hb₂]; ring
  let F := fun x : ℝ × ℝ => f (sqrt (x.1^2+x.2^2))
  let G := fun x : ℝ × ℝ => F (a*x.1,b*x.2)
  have hq (x : ℝ×ℝ) : 2*x.1^2+2*s*x.1*x.2+2*x.2^2 =
      (a*(x.1+x.2))^2+(b*(x.1-x.2))^2 := by
    rw [mul_pow,mul_pow,ha₂,hb₂]; ring
  have hid (x : ℝ×ℝ) : f (sqrt (2*x.1^2+2*s*x.1*x.2+2*x.2^2)) = G (diagonalCoords x) :=
    congrArg (fun y => f (sqrt y)) (hq x)
  simp_rw [hid]
  rw [integral_diagonalCoords]
  change _*((1/2)*∫ x : ℝ×ℝ, F (a*x.1, b*x.2)) = _
  rw [integral_twoScale ha hb]
  dsimp [F]
  rw [planarRadial,hdet]
  field_simp

end BanicPoissonTail
end

section
namespace BanicPoissonTail
open MeasureTheory Real Set
open scoped BigOperators

theorem radialGaussianMoment (b : ℝ) (hb : 0 < b) (j : ℕ) :
    (∫ x in Ioi (0:ℝ), x^(2*j+1) * exp (-b*x^2)) =
      (b⁻¹)^(j+1) * (1/2) * j.factorial := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((2*j+1:ℕ) : ℝ))
      (b := b) (by norm_num) (by exact lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (Nat.cast_nonneg _)) hb
  have h₁ : (((2*j+1:ℕ):ℝ)+1)/2 = (j:ℝ)+1 := by push_cast; ring
  have h₂ : -(((2*j+1:ℕ):ℝ)+1)/2 = -((j+1:ℕ):ℝ) := by push_cast; ring
  rw [h₁, h₂, Real.Gamma_nat_eq_factorial, Real.rpow_neg hb.le,
    Real.rpow_natCast, ← inv_pow] at h
  simp_rw [Real.rpow_natCast] at h
  simpa using h

end BanicPoissonTail
end

section
namespace BanicPoissonTail
open Real Set MeasureTheory

noncomputable def radius (s : ℝ) (x : ℝ×ℝ) : ℝ :=
  sqrt (2*x.1^2+2*s*x.1*x.2+2*x.2^2)
noncomputable def normalizer (s : ℝ) : ℝ := sqrt (4-s^2)/(2*π)

theorem positiveNormalizer {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) : 0 < normalizer s := by
  unfold normalizer
  apply div_pos _ (by positivity)
  apply sqrt_pos.mpr
  nlinarith [pow_le_one₀ (n:=2) hs hs']

noncomputable def radialKernel (s b : ℝ) (j : ℕ) (x : ℝ×ℝ) :=
  (radius s x)^(2*j) * exp (-b*(radius s x)^2)

theorem ellipseMoment {s b : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hb : 0 < b) (j : ℕ) :
    normalizer s * (∫ x, radialKernel s b j x) = (b⁻¹)^(j+1)*(1/2)*j.factorial := by
  have h := ellipticRadiusIntegral hs hs' (fun r => r^(2*j)*exp (-b*r^2))
  refine h.trans ?_
  rw [← radialGaussianMoment b hb j]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp
  ring

theorem ellipseKernelIntegrable {s b : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hb : 0 < b) (j : ℕ) :
    Integrable (radialKernel s b j) := by
  by_contra hn
  have hh := ellipseMoment hs hs' hb j
  rw [integral_undef hn, mul_zero] at hh
  have hpos : 0 < (b⁻¹)^(j+1)*(1/2)*(j.factorial : ℝ) := by positivity
  linarith

theorem positiveMixtureEnvelope {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (S : Finset ℕ)
    (k : ℕ → ℕ) (b c : ℕ → ℝ) (hb : ∀ i ∈ S, 0 < b i) (F : (ℝ×ℝ) → ℝ)
    (hF : ∀ x, |F x| ≤ ∑ i ∈ S, c i*radialKernel s (b i) (k i) x) :
    |normalizer s*(∫ x, F x)| ≤
      ∑ i ∈ S, c i * (((b i)⁻¹)^(k i+1)*(1/2)*(k i).factorial) := by
  have hI (i) (hi : i ∈ S) : Integrable (fun x => c i*radialKernel s (b i) (k i) x) :=
    (ellipseKernelIntegrable hs hs' (hb i hi) _).const_mul _
  have h := integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => abs_nonneg (F x)))
    (integrable_finsetSum S hI) (Filter.Eventually.of_forall hF)
  rw [abs_mul,abs_of_pos (positiveNormalizer hs hs')]
  refine (mul_le_mul_of_nonneg_left ((abs_integral_le_integral_abs).trans h) (positiveNormalizer hs hs').le).trans_eq ?_
  rw [integral_finsetSum S hI, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_const_mul, ← ellipseMoment hs hs' (hb i hi) (k i)]
  ring

noncomputable def radialError (r : ℝ) :=
  r^12/31104+7*r^10/5184+31*r^8/1920+7*r^6/120+r^4/24

theorem integratedErrorBound {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 400 ≤ t)
    (F : (ℝ×ℝ) → ℝ) (hF : ∀ x, let r := radius s x
      |F x| ≤ exp (-(11/24)*r^2)*radialError r/t^2 +
        (r^16*exp (-((1/15):ℝ)*r^2)+r^22*exp (-((1/2):ℝ)*r^2))/t^8) :
    |normalizer s*(∫ x, F x)| ≤ 27/t^2 := by
  have ht0 : 0 < t := by linarith
  let S := Finset.range 7
  let k : ℕ → ℕ := fun i => match i with
    | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 8 | _ => 11
  let b : ℕ → ℝ := fun i => match i with
    | 5 => 1/15 | 6 => 1/2 | _ => 11/24
  let c : ℕ → ℝ := fun i => match i with
    | 0 => (1/24)/t^2 | 1 => (7/120)/t^2 | 2 => (31/1920)/t^2
    | 3 => (7/5184)/t^2 | 4 => (1/31104)/t^2 | _ => 1/t^8
  have hb (i) (hi : i ∈ S) : 0 < b i := by
    have hm : i<7 := Finset.mem_range.mp hi
    interval_cases i <;> norm_num [b]
  have hp (x) : |F x| ≤ ∑ i ∈ S, c i * radialKernel s (b i) (k i) x := by
    refine (hF x).trans_eq ?_
    norm_num [S,k,b,c,Finset.sum_range_succ,radialKernel,radialError]
    ring
  refine (positiveMixtureEnvelope hs hs' S k b c hb F hp).trans ?_
  norm_num [S,k,b,c,Finset.sum_range_succ,Nat.factorial]
  field_simp
  have hm := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 400) ht 6
  norm_num at hm
  nlinarith

end BanicPoissonTail
end

section
namespace BanicPoissonTail

noncomputable def correction (s : ℝ) : ℝ :=
  -6 * (s ^ 2 - 2 * s + 2) / ((2 - s) ^ 2 * (2 + s) ^ 3)

noncomputable def gaussianMomentCorrection (s a b : ℝ) : ℝ :=
  a^2 * (31*s/64+1/32) + a*b*(1/16-5*s/32) - a/2 +
  b^2*(1/32-s/64) + s^2*(-15*a^3/128 + 3*a^2*b/64 - 3*a*b^2/128)

theorem gaussianMomentCorrection_eq {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    gaussianMomentCorrection s (2/(2+s)) (2/(2-s)) = correction s := by
  have hm : 2-s ≠ 0 := by linarith
  have hp : 2+s ≠ 0 := by linarith
  unfold gaussianMomentCorrection correction
  field_simp
  ring

theorem correction_le {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    correction s ≤ -(1/6 : ℝ) := by
  have h₂ : s^2 ≤ 1 := pow_le_one₀ hs hs'
  have h₃ : s^3 ≤ 1 := pow_le_one₀ hs hs'
  have hsign : 125*s^3+350*s^2-740*s-2648 ≤ 0 := by linarith
  have hprod := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (5*s-2)) hsign
  have hident : 3125*((2-s)^2*(2+s)^3) =
      110592 + (5*s-2)^2*(125*s^3+350*s^2-740*s-2648) := by ring
  have hden : (2-s)^2*(2+s)^3 ≤ 36 := by linarith
  have hm : 0 < 2-s := by linarith
  have hp : 0 < 2+s := by linarith
  unfold correction
  apply (div_le_iff₀ (show 0 < (2 - s) ^ 2 * (2 + s) ^ 3 by positivity)).mpr
  nlinarith [sq_nonneg (s-1)]

theorem radialPolynomial (r : ℝ) :
    r^8/1152 + r^6/720 + (r+r^3/6)^4/24 + (r+r^3/6)*r^5/120 +
      r^4*(r+r^3/6)^2/48 =
    r^12/31104 + 7*r^10/5184 + 31*r^8/1920 + 7*r^6/120 + r^4/24 := by ring

def jumpNormSq (s u v : ℝ) := 2*u^2 + 2*s*u*v + 2*v^2

theorem jumpFormsSquared {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (u v : ℝ) :
    u^2 ≤ jumpNormSq s u v ∧ v^2 ≤ jumpNormSq s u v ∧
    (u+v)^2 ≤ jumpNormSq s u v := by
  unfold jumpNormSq
  have h₁ := mul_nonneg (sub_nonneg.mpr hs') (sq_nonneg u)
  have h₂ := mul_nonneg (sub_nonneg.mpr hs') (sq_nonneg v)
  have h₃ := mul_nonneg hs (sq_nonneg (u+v))
  have h₄ := mul_nonneg hs (sq_nonneg u)
  have h₅ := mul_nonneg hs (sq_nonneg v)
  have h₆ := mul_nonneg (sub_nonneg.mpr hs') (sq_nonneg (u-v))
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

end BanicPoissonTail
end

section
namespace BanicPoissonTail
open Real
open scoped BigOperators

private def weight5 (s : ℝ) : Fin 5 → ℝ := ![1-s,1-s,1,1,s]
private def argument5 (u v : ℝ) : Fin 5 → ℝ := ![u,v,-u,-v,u+v]

noncomputable def realPhase (s h u v : ℝ) :=
  h^2*((2-s)*(cos (u/h)-1+(cos (v/h)-1))+s*(cos ((u+v)/h)-1))
noncomputable def imagPhase (s h u v : ℝ) :=
  (u+v)/h + h^2*s*(sin ((u+v)/h)-sin (u/h)-sin (v/h))
def quarticJump (s u v : ℝ) := (2-s)*(u^4+v^4)+s*(u+v)^4
def cubicJump (s u v : ℝ) := 3*s*u*v*(u+v)
noncomputable def firstPoly (s u v : ℝ) :=
  quarticJump s u v /24 - (u+v-cubicJump s u v/6)^2/2
noncomputable def poissonIntegrand (s h : ℝ) (x : ℝ×ℝ) :=
  exp (realPhase s h x.1 x.2)*cos (imagPhase s h x.1 x.2)
noncomputable def gaussComparison (s h : ℝ) (x : ℝ×ℝ) :=
  exp (-(radius s x)^2/2)*(1+firstPoly s x.1 x.2/h^2)

private theorem radiusSq {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (u v : ℝ) :
    (radius s (u,v))^2 = jumpNormSq s u v :=
  sq_sqrt ((sq_nonneg _).trans (jumpFormsSquared hs hs' u v).1)

theorem innerFiveJump {s h : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hh : 0 < h)
    (x : ℝ×ℝ) (hin : radius s x ≤ h) :
    |poissonIntegrand s h x - gaussComparison s h x| ≤
      exp (-(11/24)*(radius s x)^2)*radialError (radius s x)/h^4 := by
  obtain ⟨u,v⟩ := x
  let r := radius s (u,v)
  have hr : 0 ≤ r := sqrt_nonneg _
  have hsq : r^2 = jumpNormSq s u v := radiusSq hs hs' u v
  have hu : |u| ≤ r := by
    apply (sq_le_sq₀ (abs_nonneg _) hr).mp
    rw [sq_abs,hsq]
    exact (jumpFormsSquared hs hs' u v).1
  have hv : |v| ≤ r := by
    apply (sq_le_sq₀ (abs_nonneg _) hr).mp
    rw [sq_abs,hsq]
    exact (jumpFormsSquared hs hs' u v).2.1
  have hz : |u+v| ≤ r := by
    apply (sq_le_sq₀ (abs_nonneg _) hr).mp
    rw [sq_abs,hsq]
    exact (jumpFormsSquared hs hs' u v).2.2
  have hw (i : Fin 5) (_hi : i ∈ Finset.univ) : 0 ≤ weight5 s i := by fin_cases i <;> simp [weight5] <;> linarith
  have hl (i : Fin 5) (_hi : i ∈ Finset.univ) : |argument5 u v i| ≤ r := by
    fin_cases i <;> simp [argument5, hu,hv,hz]
  have hsum : ∑ i ∈ Finset.univ, weight5 s i*(argument5 u v i)^2 = r^2 := by
    simp [weight5,argument5,Fin.sum_univ_succ,hsq,jumpNormSq]
    ring
  let A := average (Finset.univ : Finset (Fin 5)) (fun i => h^2*weight5 s i) (fun i => argument5 u v i/h)
  have hδ : A (fun y => cos y - 1 + y^2/2) = realPhase s h u v + r^2/2 := by
    simp [A,average,weight5,argument5,Fin.sum_univ_succ,neg_div,cos_neg,realPhase,hsq,jumpNormSq]
    field_simp
    ring
  have hψ : (u+v)/h + A (fun y => sin y-y) = imagPhase s h u v := by
    simp [A,average,weight5,argument5,Fin.sum_univ_succ,neg_div,sin_neg,imagPhase]
    field_simp
    ring
  have ha : A (fun y => y^4/24) = quarticJump s u v/(24*h^2) := by
    simp [A,average,weight5,argument5,Fin.sum_univ_succ,quarticJump]
    field_simp
    ring
  have hb : (u+v)/h - A (fun y => y^3/6) = (u+v-cubicJump s u v/6)/h := by
    simp [A,average,weight5,argument5,Fin.sum_univ_succ,cubicJump]
    field_simp
    ring
  have hraw := innerWalkExpansion Finset.univ (weight5 s) (argument5 u v) hh hr hin hz hw hl hsum
  change |exp (A (fun y => cos y-1+y^2/2))*cos ((u+v)/h+A (fun y => sin y-y)) -
    (1 + A (fun y => y^4/24) - ((u+v)/h-A (fun y => y^3/6))^2/2)| ≤ _ at hraw
  rw [hδ,hψ,ha,hb] at hraw
  let g := exp (-r^2/2)
  have hmul := mul_le_mul_of_nonneg_left hraw (show 0 ≤ g from (exp_pos _).le)
  have hx : ∀ t, g*exp (t+r^2/2) = exp t := by
    intro t
    dsimp [g]; rw [←exp_add]; congr 1; ring
  have hy : g*exp (r^2/24) = exp (-(11/24)*r^2) := by
    dsimp [g]; rw [←exp_add]; congr 1; ring
  calc
    _ = g * |exp (realPhase s h u v+r^2/2)*cos (imagPhase s h u v) -
        (1+quarticJump s u v/(24*h^2)-((u+v-cubicJump s u v/6)/h)^2/2)| := by
      have hg : |g| = g := abs_of_pos (exp_pos _)
      conv_rhs => rw [←hg, ←abs_mul, mul_sub, ←mul_assoc, hx]
      unfold poissonIntegrand gaussComparison firstPoly
      dsimp only
      congr 1
      change _ = exp (realPhase s h u v) * cos (imagPhase s h u v) - g*_
      dsimp [g,r]
      field_simp
      ring
    _ ≤ _ := hmul
    _ = _ := by
      change g*(exp (r^2/24)/h^4*_) = exp (_)*radialError r/h^4
      unfold radialError
      have hp := radialPolynomial r
      rw [hp, ←hy]
      ring

end BanicPoissonTail
end

section
namespace BanicPoissonTail
open Real

theorem axialDamping {x : ℝ} (hx : |x| ≤ π) : cos x - 1 ≤ -x^2/5 := by
  have hπ : π^2 ≤ 10 := by
    have h := pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 2
    norm_num at h
    linarith
  have h' : (1/5:ℝ) ≤ 2/π^2 := (le_div_iff₀ (by positivity)).2 (by linarith)
  nlinarith [cos_le_one_sub_mul_cos_sq hx, mul_le_mul_of_nonneg_right h' (sq_nonneg x)]

theorem planarDamping {u v s t : ℝ} (hu : |u| ≤ π) (hv : |v| ≤ π)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) :
    exp (t * ((2-s)*(cos u-1 + (cos v-1)) + s*(cos (u+v)-1))) ≤
      exp (-t*(2*u^2+2*s*u*v+2*v^2)/15) := by
  have ha := axialDamping hu
  have hb := axialDamping hv
  have hc := mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr (cos_le_one (u+v)))
  have hminor : 0 ≤ (1-s)*(u^2+v^2) + s*(u-v)^2 :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hs') (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (mul_nonneg hs (sq_nonneg _))
  have hd := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1-s by linarith)
    (show cos u-1+(cos v-1) ≤ 0 by linarith [cos_le_one u,cos_le_one v])
  have h : (2-s)*(cos u-1+(cos v-1))+s*(cos (u+v)-1) ≤
      -(2*u^2+2*s*u*v+2*v^2)/15 := by nlinarith
  exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left h ht])

end BanicPoissonTail
end

section
namespace BanicPoissonTail
open Real Set MeasureTheory

noncomputable def cutoffPoisson (s h : ℝ) (x : ℝ×ℝ) : ℝ :=
  if |x.1/h| ≤ π ∧ |x.2/h| ≤ π then poissonIntegrand s h x else 0

theorem fiveRadiusBounds {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (u v : ℝ) :
    let r := radius s (u,v)
    r^2 = jumpNormSq s u v ∧ |u| ≤ r ∧ |v| ≤ r ∧ |u+v| ≤ r := by
  let r := radius s (u,v)
  have hr : 0 ≤ r := sqrt_nonneg _
  have h := jumpFormsSquared hs hs' u v
  have hsq : r^2 = jumpNormSq s u v := sq_sqrt ((sq_nonneg _).trans h.1)
  have hg (y : ℝ) (hy : y^2 ≤ jumpNormSq s u v) : |y| ≤ r := by
    apply (sq_le_sq₀ (abs_nonneg _) hr).mp
    rwa [sq_abs,hsq]
  exact ⟨hsq,hg _ h.1, hg _ h.2.1,hg _ h.2.2⟩

theorem cutoffBound {s h : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hh : 0 < h) (x : ℝ×ℝ) :
    |cutoffPoisson s h x| ≤ exp (-((1/15):ℝ)*(radius s x)^2) := by
  obtain ⟨u,v⟩ := x
  have hx := fiveRadiusBounds hs hs' u v
  unfold cutoffPoisson
  dsimp only
  split_ifs with hUV
  · rw [poissonIntegrand,abs_mul,abs_of_pos (exp_pos _)]
    refine (mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)).trans ?_
    have hd := planarDamping hUV.1 hUV.2 hs hs' (sq_nonneg h)
    change exp (realPhase s h u v) ≤ _
    unfold realPhase
    rw [add_div]
    refine hd.trans_eq ?_
    congr 1
    rw [hx.1]
    unfold jumpNormSq
    field_simp
  · rw [abs_zero]
    exact (exp_pos _).le

theorem outerFirstPoly {s h u v : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hh : 20 ≤ h)
    (hrh : h ≤ radius s (u,v)) :
    |1+firstPoly s u v/h^2| ≤ (radius s (u,v))^6 := by
  let r := radius s (u,v)
  have hr : 2 ≤ r := by dsimp [r]; linarith
  have hr0 : 0 ≤ r := by linarith
  obtain ⟨_,hu,hv,hz⟩ := fiveRadiusBounds hs hs' u v
  change |u| ≤ r at hu
  change |v| ≤ r at hv
  change |u+v| ≤ r at hz
  have h4 (w : ℝ) (hw : |w| ≤ r) : w^4 ≤ r^4 := by
    have hz := pow_le_pow_left₀ (abs_nonneg w) hw 4
    rwa [show (4:ℕ)=2*2 by decide, pow_mul, sq_abs, ←pow_mul] at hz
  have h4u := h4 u hu
  have h4v := h4 v hv
  have h4z := h4 (u+v) hz
  have hq : quarticJump s u v ≤ 5*r^4 := by
    unfold quarticJump
    calc
      _ ≤ 2*(r^4+r^4)+1*r^4 := by
        gcongr <;> linarith
      _ = _ := by ring
  have hc : |cubicJump s u v| ≤ 3*r^3 := by
    unfold cubicJump
    simp only [abs_mul,abs_of_nonneg hs,abs_of_pos (by norm_num : (0:ℝ) < 3)]
    calc
      _ ≤ 3*1*r*r*r := by gcongr
      _ = _ := by ring
  have hr3 : r ≤ r^3/2 := by
    have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hr 2
    nlinarith [mul_nonneg hr0 (show 0 ≤ r^2-2 by nlinarith)]
  have hl : |u+v-cubicJump s u v/6| ≤ r^3 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<6)]
    linarith
  have hl2 := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs] at hl2
  have hq0 : 0 ≤ quarticJump s u v := by
    unfold quarticJump
    have : 0 ≤ 2-s := by linarith
    positivity
  have hP : |firstPoly s u v| ≤ 5*r^4/24 + r^6/2 := by
    unfold firstPoly
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ quarticJump s u v/24),
      abs_of_nonneg (by positivity : 0 ≤ (u+v-cubicJump s u v/6)^2/2)]
    nlinarith
  have hh2 : 1 ≤ h^2 := by nlinarith [sq_nonneg (h-1)]
  have h4le : r^4 ≤ r^6 := by
    have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hr 2
    nlinarith [mul_nonneg (show 0 ≤ r^4 by positivity) (show 0 ≤ r^2-1 by nlinarith)]
  have h6 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hr 6
  calc
    _ ≤ |(1:ℝ)| + |firstPoly s u v/h^2| := abs_add_le _ _
    _ ≤ 1 + |firstPoly s u v| := by
      rw [abs_one,abs_div,abs_of_nonneg (sq_nonneg h)]
      gcongr
      exact div_le_self (abs_nonneg _) hh2
    _ ≤ _ := by nlinarith

theorem fiveJumpNormalizedRemainder {s h : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hh : 20 ≤ h) :
    |normalizer s * (∫ x, cutoffPoisson s h x - gaussComparison s h x)| ≤ 27/(h^2)^2 := by
  have hh0 : 0 < h := by linarith
  have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 20) hh 2
  norm_num at ht
  apply integratedErrorBound hs hs' ht
  intro x
  obtain ⟨u,v⟩ := x
  let r := radius s (u,v)
  have hr : 0 ≤ r := sqrt_nonneg _
  change |cutoffPoisson s h (u,v)-gaussComparison s h (u,v)| ≤
      exp (-(11/24)*r^2)*radialError r/(h^2)^2 +
        (r^16*exp (-((1/15):ℝ)*r^2)+r^22*exp (-((1/2):ℝ)*r^2))/(h^2)^8
  by_cases hri : r ≤ h
  · have hg := fiveRadiusBounds hs hs' u v
    have hcut (y : ℝ) (hy : |y| ≤ r) : |y/h| ≤ π := by
      rw [abs_div,abs_of_pos hh0]
      refine le_trans ((div_le_one hh0).2 (hy.trans hri)) ?_
      linarith [pi_gt_three]
    rw [cutoffPoisson,if_pos ⟨hcut _ hg.2.1,hcut _ hg.2.2.1⟩]
    have hi := innerFiveJump hs hs' hh0 (u,v) hri
    refine hi.trans ?_
    change _/h^4 ≤ _/(h^2)^2+_
    rw [show (h^2)^2=h^4 by ring]
    apply le_add_of_nonneg_right
    positivity
  · have hrh := (lt_of_not_ge hri).le
    have hp := cutoffBound hs hs' hh0 (u,v)
    have hq := outerFirstPoly hs hs' hh hrh
    have h16 := pow_le_pow_left₀ hh0.le hrh 16
    have hb : |gaussComparison s h (u,v)| ≤ exp (-((1/2):ℝ)*r^2)*r^6 := by
      rw [gaussComparison, abs_mul,abs_of_pos (exp_pos _)]
      change exp (-r^2/2)*_ ≤ _
      rw [show -r^2/2 = -((1/2):ℝ)*r^2 by ring]
      exact mul_le_mul_of_nonneg_left hq (exp_pos _).le
    have he := (abs_sub (cutoffPoisson s h (u,v)) (gaussComparison s h (u,v))).trans (add_le_add hp hb)
    refine he.trans ((le_add_of_nonneg_left ?_).trans' ?_)
    · unfold radialError
      positivity
    · apply (le_div_iff₀ (by positivity)).2
      calc
        _ ≤ (exp (-((1/15):ℝ)*r^2)+exp (-((1/2):ℝ)*r^2)*r^6)*r^16 := by
          change (_+_)*(h^2)^8 ≤ _
          rw [show (h^2)^8 = h^16 by ring]
          exact mul_le_mul_of_nonneg_left h16 (by positivity)
        _ = _ := by ring

end BanicPoissonTail
end

section
namespace BanicPoissonTail
open Real Set MeasureTheory
open scoped Nat

private theorem unnormalizedEvenMoment {b : ℝ} (hb : 0 < b) (j : ℕ) :
    (∫ x : ℝ, x^(2*j)*exp (-b*x^2)) =
      b^(-((j:ℝ)+(1/2:ℝ))) * Gamma ((j:ℝ)+1/2) := by
  have hp := integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=((2*j:ℕ):ℝ)) (b:=b)
    (by norm_num) (lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (Nat.cast_nonneg _)) hb
  have hi : (((2*j:ℕ):ℝ)+1)/2 = (j:ℝ)+1/2 := by push_cast; ring
  have hj : -(((2*j:ℕ):ℝ)+1)/2 = -((j:ℝ)+1/2) := by push_cast; ring
  rw [hi, hj] at hp
  simp_rw [Real.rpow_natCast] at hp
  have heven := integral_comp_abs (f:=fun x : ℝ => x^(2*j) * exp (-b*x^2))
  have hpol (x : ℝ) : |x|^(2*j) = x^(2*j) := by rw [pow_mul,pow_mul,sq_abs]
  simp_rw [hpol, sq_abs] at heven
  rw [heven]
  calc
    _ = 2*(b^(-((j:ℝ)+(1/2:ℝ))) * (1/2) * Gamma ((j:ℝ)+1/2)) := by
      congr 1
      simpa using hp
    _ = _ := by ring

noncomputable def normalMoment (a : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ x : ℝ, f x * exp (-(1/(2*a))*x^2))/(∫ x : ℝ, exp (-(1/(2*a))*x^2))

theorem normalMoment_even {a : ℝ} (ha : 0 < a) (j : ℕ) :
    normalMoment a (fun x => x^(2*j)) = ((2*j-1)‼ : ℕ)*a^j := by
  let b : ℝ := 1/(2*a)
  have hb : 0 < b := by dsimp [b]; positivity
  have h0 := unnormalizedEvenMoment hb 0
  simp only [mul_zero, pow_zero, Nat.cast_zero, zero_add, one_mul, Gamma_one_half_eq] at h0
  change (∫ x : ℝ, x^(2*j)*exp (-b*x^2))/(∫ x : ℝ, exp (-b*x^2)) = _
  rw [unnormalizedEvenMoment hb j, h0, Gamma_nat_add_half, neg_add, Real.rpow_add hb,
    Real.rpow_neg hb.le, Real.rpow_natCast]
  have hb0 : b ≠ 0 := hb.ne'
  have hpow : b^(-(1/2:ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  have hpi : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hid : 2*b*a = 1 := by dsimp [b]; field_simp
  have hx : (2:ℝ)^j*b^j*a^j = 1 := by rw [←mul_pow, ←mul_pow,hid,one_pow]
  field_simp
  nlinarith [hx]

end BanicPoissonTail
end

section
namespace BanicPoissonTail
open Real Set MeasureTheory MeasureTheory.Measure
open scoped Nat

noncomputable def axisMonomial (a : ℝ) (i : ℕ) (z : ℝ) :=
  z^(2*i) * exp (-(1/(2*a))*z^2)
noncomputable def ellipseMonomial (s : ℝ) (i j : ℕ) (x : ℝ×ℝ) :=
  exp (-(radius s x)^2/2)*(x.1+x.2)^(2*i)*(x.1-x.2)^(2*j)
noncomputable def momentCoeff (a : ℝ) (i : ℕ) : ℝ := ((2*i-1)‼ : ℕ)*a^i

private theorem axisIntegral {a : ℝ} (ha : 0 < a) (i : ℕ) :
    (∫ z, axisMonomial a i z) = momentCoeff a i * (∫ z, axisMonomial a 0 z) := by
  let b := 1/(2*a)
  have hpos : 0 < b := by dsimp [b]; positivity
  have hA : 0 < ∫ z : ℝ, exp (-b*z^2) := by rw [integral_gaussian]; positivity
  have h := normalMoment_even ha i
  change (∫ z, axisMonomial a i z)/(∫ z : ℝ, exp (-b*z^2)) = momentCoeff a i at h
  simpa [axisMonomial,b] using (div_eq_iff hA.ne').mp h

private theorem preRotation {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (i j : ℕ) :
    (∫ x, ellipseMonomial s i j x) =
      (1/2)*(∫ z, axisMonomial (2/(2+s)) i z)*(∫ w, axisMonomial (2/(2-s)) j w) := by
  let F := fun x : ℝ×ℝ => axisMonomial (2/(2+s)) i x.1 * axisMonomial (2/(2-s)) j x.2
  have ha : 2+s ≠ 0 := by linarith
  have hb : 2-s ≠ 0 := by linarith
  have hf (x : ℝ×ℝ) : ellipseMonomial s i j x = F (diagonalCoords x) := by
    obtain ⟨u,v⟩ := x
    have hsq := (fiveRadiusBounds hs hs' u v).1
    unfold F ellipseMonomial axisMonomial
    change _ = ((u+v)^(2*i)*exp _)*((u-v)^(2*j)*exp _)
    have hq : -(radius s (u,v))^2/2 =
        -(1/(2*(2/(2+s))))*(u+v)^2 + -(1/(2*(2/(2-s))))*(u-v)^2 := by
      rw [hsq]
      unfold jumpNormSq
      field_simp
      ring
    rw [hq,exp_add]
    change _ = ((u+v)^(2*i)*exp (-(1/(2*(2/(2+s))))*(u+v)^2))*((u-v)^(2*j)*exp (-(1/(2*(2/(2-s))))*(u-v)^2))
    ring
  simp_rw [hf]
  rw [integral_diagonalCoords]
  dsimp [F]
  rw [volume_eq_prod,integral_prod_mul]
  ring

theorem normalizedMonomial {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (i j : ℕ) :
    normalizer s*(∫ x, ellipseMonomial s i j x) =
      momentCoeff (2/(2+s)) i * momentCoeff (2/(2-s)) j := by
  have ha : 0 < 2/(2+s) := by positivity
  have hb : 0 < 2/(2-s) := div_pos (by norm_num) (by linarith)
  have h0 := ellipseMoment hs hs' (show (0:ℝ)<1/2 by norm_num) 0
  have he (x : ℝ×ℝ) : radialKernel s (1/2) 0 x = ellipseMonomial s 0 0 x := by
    simp [radialKernel,ellipseMonomial]; ring_nf
  simp_rw [he] at h0
  rw [preRotation hs hs' 0 0] at h0
  norm_num at h0
  rw [preRotation hs hs' i j,axisIntegral ha i,axisIntegral hb j]
  linear_combination (momentCoeff (2/(2+s)) i * momentCoeff (2/(2-s)) j) * h0

theorem integrableEllipseMonomial {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (i j : ℕ) :
    Integrable (ellipseMonomial s i j) := by
  by_contra hn
  have h := normalizedMonomial hs hs' i j
  rw [integral_undef hn,mul_zero] at h
  have ha : 0 < 2/(2+s) := by positivity
  have hb : 0 < 2/(2-s) := div_pos (by norm_num) (by linarith)
  have hd (k : ℕ) : 0 < (k‼ : ℕ) := Nat.doubleFactorial_pos k
  have hc {a : ℝ} (hapos : 0 < a) (k : ℕ) : 0 < momentCoeff a k := by
    unfold momentCoeff
    exact mul_pos (Nat.cast_pos.mpr (hd _)) (pow_pos hapos _)
  linarith [mul_pos (hc ha i) (hc hb j)]

private def coordP : ℕ → ℕ
  | 0 => 3 | 1 | 2 => 2 | 3 | 4 | 5 => 1 | _ => 0
private def coordQ : ℕ → ℕ
  | 1 | 4 => 1 | 3 | 6 => 2 | _ => 0
private noncomputable def coordWeight (s h : ℝ) : ℕ → ℝ
  | 0 | 3 => (-s^2/128)/h^2
  | 1 => (s^2/64)/h^2
  | 2 => (31*s/192+1/96)/h^2
  | 4 => (1/16-5*s/32)/h^2
  | 5 => (-1/2)/h^2
  | 6 => (1/96-s/192)/h^2
  | _ => 1

private theorem gaussPolyCombination (s h : ℝ) (x : ℝ×ℝ) :
    gaussComparison s h x =
    ∑ i ∈ Finset.range 8, coordWeight s h i * ellipseMonomial s (coordP i) (coordQ i) x := by
  norm_num [Finset.sum_range_succ,gaussComparison,firstPoly,quarticJump,cubicJump,
    coordWeight,coordP,coordQ,ellipseMonomial]
  ring

theorem integrableGaussComparison {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (h : ℝ) :
    Integrable (gaussComparison s h) := by
  simp_rw [show gaussComparison s h = fun x =>
    ∑ i ∈ Finset.range 8, coordWeight s h i * ellipseMonomial s (coordP i) (coordQ i) x from
      funext (gaussPolyCombination s h)]
  apply integrable_finsetSum
  intro i hi
  exact (integrableEllipseMonomial hs hs' _ _).const_mul _

theorem gaussComparisonIntegral {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (h : ℝ) :
    normalizer s*(∫ x, gaussComparison s h x) = 1+correction s/h^2 := by
  have hi (i : ℕ) (hi : i ∈ Finset.range 8) :
      Integrable (fun x => coordWeight s h i * ellipseMonomial s (coordP i) (coordQ i) x) :=
    (integrableEllipseMonomial hs hs' _ _).const_mul _
  simp_rw [gaussPolyCombination]
  rw [integral_finsetSum _ hi,Finset.mul_sum]
  simp_rw [integral_const_mul, ←mul_assoc, mul_comm (normalizer s),mul_assoc _ (normalizer s),
    normalizedMonomial hs hs']
  rw [←gaussianMomentCorrection_eq hs hs']
  norm_num [coordP,coordQ,coordWeight,momentCoeff,Finset.sum_range_succ,Nat.doubleFactorial,
    gaussianMomentCorrection]
  ring

theorem integrableCutoffPoisson {s h : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hh : 0 < h) :
    Integrable (cutoffPoisson s h) := by
  have hC : Continuous (poissonIntegrand s h) := by
    unfold poissonIntegrand realPhase imagPhase
    fun_prop
  have hu : MeasurableSet {x : ℝ×ℝ | |x.1/h| ≤ π} :=
    measurableSet_le (continuous_fst.div_const h).abs.measurable measurable_const
  have hv : MeasurableSet {x : ℝ×ℝ | |x.2/h| ≤ π} :=
    measurableSet_le (continuous_snd.div_const h).abs.measurable measurable_const
  have hcut : Measurable (cutoffPoisson s h) :=
    Measurable.ite (hu.inter hv) hC.measurable measurable_const
  refine (ellipseKernelIntegrable hs hs' (show (0:ℝ)<1/15 by norm_num) 0).mono'
    hcut.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro x
  simpa [radialKernel,Real.norm_eq_abs] using cutoffBound hs hs' hh x

theorem normalizedCutoffExpansion {s h : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hh : 20 ≤ h) :
    |normalizer s*(∫ x, cutoffPoisson s h x) - (1+correction s/h^2)| ≤ 27/(h^2)^2 := by
  have hi := integrableCutoffPoisson hs hs' (show 0 < h by linarith)
  have he := fiveJumpNormalizedRemainder hs hs' hh
  rw [integral_sub hi (integrableGaussComparison hs hs' h),mul_sub,gaussComparisonIntegral hs hs' h] at he
  exact he

theorem normalizedCutoffDeficit {s h : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hh : 20 ≤ h) :
    normalizer s*(∫ x, cutoffPoisson s h x) ≤ 1-1/(12*h^2) := by
  have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 20) hh 2
  norm_num at ht
  have ht' : 0 < h^2 := by linarith
  have he := (abs_le.mp (normalizedCutoffExpansion hs hs' hh)).2
  have hc := div_le_div_of_nonneg_right (correction_le hs hs') ht'.le
  have hb : 27/(h^2)^2 + (-(1/6:ℝ))/h^2 ≤ -1/(12*h^2) := by
    field_simp
    nlinarith
  have hneg : (-1:ℝ)/(12*h^2) = -(1/(12*h^2)) := by ring
  rw [hneg] at hb
  calc
    _ ≤ 27/(h^2)^2+(1+correction s/h^2) := (_root_.sub_le_iff_le_add).mp he
    _ = 1+(27/(h^2)^2+correction s/h^2) := by ring
    _ ≤ 1+(27/(h^2)^2+(-(1/6))/h^2) := by gcongr
    _ ≤ _ := by linarith only [hb]

theorem localMassDeficit {s h P : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hh : 20 ≤ h)
    (inv : (∫ x, cutoffPoisson s h x) = h^2*(2*π)^2*P) :
    P ≤ (1-1/(12*h^2))/(2*π*h^2*sqrt (4-s^2)) := by
  have hd := normalizedCutoffDeficit hs hs' hh
  rw [inv] at hd
  have hD : 0 < sqrt (4-s^2) := by
    apply sqrt_pos.mpr
    nlinarith [pow_le_one₀ (n:=2) hs hs']
  have hh' : 0 < h := by linarith
  apply (le_div_iff₀ (by positivity)).2
  refine le_trans (le_of_eq ?_) hd
  unfold normalizer
  field_simp
  <;> ring

end BanicPoissonTail
end

section
namespace BanicPoissonTail
open Real Set MeasureTheory

theorem correlationIntegral :
    (∫ s in (0:ℝ)..1, (1-s)/sqrt (4-s^2)) = π/6 + sqrt 3 - 2 := by
  let F := fun s : ℝ => arcsin (s/2) + sqrt (4-s^2)
  have h0 (s : ℝ) (hs : s ∈ uIcc 0 1) : 0 < 4-s^2 := by
    rw [uIcc_of_le (by norm_num)] at hs
    nlinarith [pow_le_one₀ (n:=2) hs.1 hs.2]
  have hi : ContinuousOn (fun s : ℝ => (1-s)/sqrt (4-s^2)) (uIcc 0 1) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro s hs
    exact (sqrt_pos.mpr (h0 s hs)).ne'
  have hder (s : ℝ) (hs : s ∈ uIcc 0 1) : HasDerivAt F ((1-s)/sqrt (4-s^2)) s := by
    have hp := h0 s hs
    rw [uIcc_of_le (by norm_num)] at hs
    have hss : 0 < sqrt (4-s^2) := sqrt_pos.mpr hp
    have hh : sqrt (1-(s/2)^2) = sqrt (4-s^2)/2 := by
      rw [show 1-(s/2)^2=(4-s^2)/4 by ring, sqrt_div hp.le]
      norm_num
    have ha := (hasDerivAt_arcsin (x:=s/2) (by linarith [hs.1]) (by linarith [hs.2])).comp s
      ((hasDerivAt_id s).div_const 2)
    have hb := ((hasDerivAt_id s).pow 2).const_sub 4
    have hc := (hasDerivAt_sqrt hp.ne').comp s hb
    convert ha.add hc using 1
    all_goals try rfl
    all_goals simp only [id_eq,Function.comp_apply] at *
    all_goals try rw [hh]
    all_goals field_simp
    all_goals ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi.intervalIntegrable]
  have ha : arcsin (1/2:ℝ) = π/6 := by
    rw [←sin_pi_div_six,arcsin_sin] <;> linarith [pi_pos]
  norm_num [F,ha]

theorem integratedLocalMassDeficit {t : ℝ} (ht : 0 < t) (P : ℝ → ℝ)
    (hi : IntervalIntegrable (fun s => (1-s)*P s) volume 0 1)
    (hb : ∀ s ∈ Icc (0:ℝ) 1, P s ≤ (1-1/(12*t))/(2*π*t*sqrt (4-s^2))) :
    8*t*(∫ s in (0:ℝ)..1, (1-s)*P s) ≤
      (1-1/(12*t))*(4/π)*(π/6+sqrt 3-2) := by
  let k := (1-1/(12*t))/(2*π*t)
  have hC : ContinuousOn (fun s : ℝ => (1-s)/sqrt (4-s^2)) (uIcc 0 1) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro s hs
    rw [uIcc_of_le (by norm_num)] at hs
    apply (sqrt_pos.mpr _).ne'
    nlinarith [pow_le_one₀ (n:=2) hs.1 hs.2]
  have hm := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) hi
    ((continuousOn_const.mul hC).intervalIntegrable (μ:=volume) :
      IntervalIntegrable (fun s => k*((1-s)/sqrt (4-s^2))) volume 0 1) (by
    intro s hs
    refine (mul_le_mul_of_nonneg_left (hb s hs) (sub_nonneg.mpr hs.2)).trans_eq ?_
    dsimp [k]; ring)
  change (∫ u in (0:ℝ)..1, (1-u)*P u) ≤ (∫ u in (0:ℝ)..1, k*((1-u)/sqrt (4-u^2))) at hm
  rw [intervalIntegral.integral_const_mul,correlationIntegral] at hm
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 8*t)).trans_eq ?_
  dsimp [k]; field_simp; ring

end BanicPoissonTail
end

section
namespace BanicFourier
open MeasureTheory Set Real OMA.PoissonEdgeMix BanicPoissonTail
open scoped NNReal BigOperators
noncomputable section

lemma real_imag_fiveJumpSymbol (s x y : ℝ) :
    (fiveJumpSymbol s x y).re = (2-s)*(cos x-1+(cos y-1))+s*(cos (x+y)-1) ∧
    (fiveJumpSymbol s x y).im = s*(sin (x+y)-sin x-sin y) := by
  let T (u : ℝ) : ℂ := Complex.exp ((u:ℂ)*Complex.I)-1
  have r (u : ℝ) : (T u).re = cos u-1 := by
    simp [T, Complex.exp_mul_I,Complex.cos_ofReal_re,Complex.sin_ofReal_re]
  have i (u : ℝ) : (T u).im = sin u := by
    simp [T, Complex.exp_mul_I,Complex.cos_ofReal_re,Complex.sin_ofReal_re]
  have he : fiveJumpSymbol s x y = ((1-s:ℝ):ℂ)*T x + ((1-s:ℝ):ℂ)*T y +
    T (-x) + T (-y) + (s:ℂ)*T (x+y) := by
    change (∑ j : Fin 5, ((![1-s,1-s,1,1,s] j:ℝ):ℂ)*T (![x,y,-x,-y,x+y] j)) = _
    simp [Fin.sum_univ_succ];ring
  rw [he]
  simp [Complex.mul_re,Complex.mul_im,r,i]
  constructor <;> ring

private noncomputable def shiftedTransform (r : ℝ≥0) (s : ℝ) (p : ℝ×ℝ) : ℂ :=
  latticeChar (-((-1:ℤ),(-1:ℤ))) p *
     Complex.exp (((r:ℂ)/4)*fiveJumpSymbol s p.1 p.2)

theorem cutoff_reconstruction {r : ℝ≥0} {s h : ℝ} (hr : (r:ℝ)=4*h^2) (hh : 0 < h)
    (p : ℝ×ℝ) : poissonIntegrand s h (h*p.1,h*p.2) = (shiftedTransform r s p).re := by
  obtain ⟨x,y⟩ := p
  have hj := real_imag_fiveJumpSymbol s x y
  have hrC : ((r:ℝ):ℂ)/4 = ((h^2:ℝ):ℂ) := by rw [hr];push_cast;ring
  change poissonIntegrand s h (h*x,h*y) =
    (latticeChar (-((-1:ℤ),(-1:ℤ))) (x,y) * Complex.exp _).re
  rw [hrC]
  have hc : latticeChar (-((-1:ℤ),(-1:ℤ))) (x,y) = Complex.exp (((x+y:ℝ):ℂ)*Complex.I) := by
    unfold latticeChar latticeChar1
    norm_num
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hc,←Complex.exp_add,Complex.exp_re]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
    Complex.I_im,Complex.add_im,Complex.mul_im,mul_zero,zero_mul,sub_zero,zero_add,
    mul_one,add_zero,hj]
  dsimp [poissonIntegrand,realPhase,imagPhase]
  rw [show (h*x+h*y)/h = x+y by field_simp]
  simp [hh.ne',mul_assoc]

theorem actual_cutoff_poisson_mass {r : ℝ≥0} {s h : ℝ} (hr : (r:ℝ)=4*h^2)
    (hs : s ∈ Icc 0 1) (hh : 0 < h) :
    (∫ x : ℝ×ℝ, cutoffPoisson s h x) =
      h^2*(2*π)^2*poissonHit r s (-1) := by
  let f := shiftedTransform r s
  have hf : Continuous f := by
    unfold f shiftedTransform
    apply (continuous_latticeChar _).mul
    apply Complex.continuous_exp.comp
    apply continuous_const.mul
    have hw := continuous_walkSymbol (fun i => OMA.MultinomialSharedSteps.disjoint 1 i +
      s* OMA.MultinomialSharedSteps.slope 1 i) OMA.MultinomialSharedSteps.jump
    have hj (p : ℝ×ℝ) : fiveJumpSymbol s p.1 p.2 =
      walkSymbol (fun i => OMA.MultinomialSharedSteps.disjoint 1 i +
      s*OMA.MultinomialSharedSteps.slope 1 i) OMA.MultinomialSharedSteps.jump p - 1 := by
      have hx := interpolated_symbol 1 s p.1 p.2
      simp only [Complex.ofReal_one,one_mul] at hx; rw [hx]; ring
    simp_rw [hj]
    exact hw.sub continuous_const
  have hB : IsCompact square := isCompact_Icc.prod isCompact_Icc
  have hb : MeasurableSet square := measurableSet_Icc.prod measurableSet_Icc
  have hI : (∫ p in square, (f p).re) = (2*π)^2*poissonHit r s (-1) := by
    have he := integral_re (hf.continuousOn.integrableOn_compact (μ:=(volume:Measure (ℝ×ℝ))) hB)
    change (∫ p in square, (f p).re) = (∫ p in square, f p).re at he
    rw [he]
    have h := poisson_walk_inversion r hs (-1)
    change (∫ p in square, f p) = _ at h
    rw [h]
    rw [show (2*(π:ℂ))^2*(poissonHit r s (-1):ℂ) = (((2*π)^2*poissonHit r s (-1):ℝ):ℂ) by push_cast; rfl]
    rfl
  have he (p : ℝ×ℝ) :
      cutoffPoisson s h (h*p.1,h*p.2) = square.indicator (fun q => (f q).re) p := by
    unfold cutoffPoisson
    have hc (x : ℝ) : (h*x)/h=x := by field_simp
    simp only [hc,abs_le,Set.indicator,square,mem_prod,mem_Icc]
    split
    · exact cutoff_reconstruction hr hh p
    · rfl
  have hh' := integral_twoScale hh hh (cutoffPoisson s h)
  simp_rw [he] at hh'
  rw [integral_indicator hb,hI] at hh'
  field_simp [hh.ne'] at hh'
  linear_combination -hh'

end
end BanicFourier
end

section
namespace BanicPoissonTail
open Real Set MeasureTheory OMA.PoissonEdgeMix OMA.MultinomialSharedSteps
open scoped NNReal

theorem actualHitContinuousOn (r : ℝ≥0) (j : ℤ) :
    ContinuousOn (fun s => poissonHit r s j) (Icc 0 1) := by
  unfold poissonHit
  refine continuousOn_tsum (u:=μ r) ?_ (mass_hasSum r).summable ?_
  · intro m
    exact (continuous_const.mul (walk_continuous (disjoint (1/4))
      (OMA.MultinomialSharedSteps.slope (1/4)) jump (hit j) m (0,0))).continuousOn
  · intro m s hs
    have ha := avg_hit_range hs m j
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mass_zero_le r m) ha.1)]
    exact mul_le_of_le_one_right (mass_zero_le r m) ha.2

theorem actualPoissonMassDeficit {t s : ℝ} (ht : 400 ≤ t) (hs : s ∈ Icc 0 1)
    (r : ℝ≥0) (hr : (r:ℝ)=4*t) :
    poissonHit r s (-1) ≤ (1-1/(12*t))/(2*π*t*sqrt (4-s^2)) := by
  let h := sqrt t
  have ht' : 0 < t := by linarith
  have hh : h^2=t := sq_sqrt ht'.le
  have hpos : 0 < h := sqrt_pos.mpr ht'
  have hl : 20 ≤ h := by
    apply (sq_le_sq₀ (by norm_num) hpos.le).mp
    rw [hh]; norm_num; exact ht
  have hv := BanicFourier.actual_cutoff_poisson_mass (r:=r) (s:=s) (h:=h) (hr.trans (by rw [hh])) hs hpos
  simpa only [hh] using localMassDeficit hs.1 hs.2 hl hv

theorem actualCorrelationDeficit {t : ℝ} (ht : 400 ≤ t) (r : ℝ≥0) (hr : (r:ℝ)=4*t) :
    8*t*(∫ s in (0:ℝ)..1, (1-s)*poissonHit r s (-1)) ≤
      (1-1/(12*t))*(4/π)*(π/6+sqrt 3-2) := by
  apply integratedLocalMassDeficit (by linarith) (fun s => poissonHit r s (-1))
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (continuousOn_const.sub continuousOn_id).mul (actualHitContinuousOn r (-1))
  · intro s hs
    exact actualPoissonMassDeficit ht hs r hr

end BanicPoissonTail
end

section
namespace OMA.SkellamEdge

open MeasureTheory Real Set Filter
open scoped Topology Interval

noncomputable def envelope (z : ℝ) : ℝ := (z^2 / 2)*Real.exp (-(4/Real.pi^2)*z^2)
noncomputable def gapC : ℝ := (∫ z : ℝ, envelope z)/(2*Real.pi)

lemma envelope_nonneg (z : ℝ) : 0 ≤ envelope z := by unfold envelope;positivity
lemma envelope_int : Integrable envelope := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (by positivity : (0:ℝ) < 4/Real.pi^2) (by norm_num : (-1:ℝ) < (2:ℕ))
  have hh := h.div_const 2
  convert! hh using 1
  ext z
  simp only [envelope,Real.rpow_natCast]
  ring
lemma diff_avg (t : ℝ) : p0 t - p1 t = avg (fun x => (1-Real.cos x)*phi t x) := by
  have hf : Continuous (phi t) := by unfold phi;fun_prop
  have hg : Continuous (fun x => Real.cos x * phi t x) := Real.continuous_cos.mul hf
  unfold p0 p1 avg
  rw [←sub_div, ←intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  congr 2
  funext x;ring

lemma diff_nonneg (t : ℝ) : 0 ≤ p0 t-p1 t := by
  rw [diff_avg,avg]
  apply div_nonneg _ (by positivity)
  exact intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) (fun x _ => mul_nonneg (sub_nonneg.mpr (Real.cos_le_one x)) (Real.exp_pos _).le)

lemma scaled_gap_bound {u : ℝ} (hu : 0 < u) : u^3*(p0 (u^2)-p1 (u^2)) ≤ gapC := by
  let f (x : ℝ) := (1-Real.cos x)*phi (u^2) x
  let F (z : ℝ) := u^2*f (z/u)
  have hu0 := hu.ne'
  have hchange := intervalIntegral.smul_integral_comp_mul_left F u (a := -Real.pi) (b := Real.pi)
  have hf : (fun x : ℝ => F (u*x)) = fun x => u^2*f x := by funext; dsimp [F];field_simp
  rw [hf,intervalIntegral.integral_const_mul, show u*(-Real.pi) = -Real.pi*u by ring,mul_comm u Real.pi] at hchange
  have hab : -Real.pi*u ≤ Real.pi*u := by nlinarith [mul_pos Real.pi_pos hu]
  have hR : ∀ z ∈ Icc (-Real.pi*u) (Real.pi*u), F z ≤ envelope z := by
    intro z hz
    have hz' : |z/u| ≤ Real.pi := abs_le.mpr ⟨(le_div_iff₀ hu).mpr hz.1,(div_le_iff₀ hu).mpr hz.2⟩
    have eqsq : (u^2)*(z/u)^2 = z^2 := by field_simp
    have he : phi (u^2) (z/u) ≤ Real.exp (-(4/Real.pi^2)*z^2) := by
      apply Real.exp_le_exp.mpr
      have h := Real.cos_le_one_sub_mul_cos_sq hz'
      calc
        _ ≤ -2*u^2*((2/Real.pi^2)*(z/u)^2) := by nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr h)]
        _ = _ := by linear_combination -(4/Real.pi^2)*eqsq
    have ha : u^2*(1-Real.cos (z/u)) ≤ z^2/2 := by
      have h := Real.one_sub_sq_div_two_le_cos (x:=z/u)
      nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr h)]
    dsimp only [F,f,envelope]
    rw [←mul_assoc]
    exact mul_le_mul ha he (Real.exp_pos _).le (by positivity)
  have hfi : Continuous F := by unfold F f phi;fun_prop
  have hgi : Continuous envelope := by unfold envelope;fun_prop
  have hi := intervalIntegral.integral_mono_on (μ:=volume) hab (hfi.intervalIntegrable _ _) (hgi.intervalIntegrable _ _) hR
  have hfull : (∫ z in -Real.pi*u..Real.pi*u,envelope z) ≤ ∫ z, envelope z := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_le_integral envelope_int (Filter.Eventually.of_forall envelope_nonneg)
  rw [←hchange] at hi
  rw [diff_avg,avg,gapC]
  change u^3*((∫ x in -Real.pi..Real.pi,f x)/(2*Real.pi)) ≤ _
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  convert! hi.trans hfull using 1
  simp only [smul_eq_mul];ring

lemma derivative_budget {t : ℝ} (ht : 0 < t) : t^3 * (p0 t-p1 t)^2 ≤ gapC^2 := by
  have hs := scaled_gap_bound (Real.sqrt_pos.mpr ht)
  rw [Real.sq_sqrt ht.le] at hs
  have hh := pow_le_pow_left₀ (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (diff_nonneg t)) hs 2
  calc
    _ = ((Real.sqrt t)^3 * (p0 t-p1 t))^2 := by rw [mul_pow,←pow_mul, Nat.mul_comm 3 2, pow_mul,Real.sq_sqrt ht.le]
    _ ≤ _ := hh

noncomputable def budget (t : ℝ) : ℝ := bracket t + 2*gapC^2/t^2

lemma budget_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt budget (4*(p0 t-p1 t)^2 - 4*gapC^2/t^3) t := by
  apply ((bracket_deriv ht).add ((hasDerivAt_const t (2*gapC^2)).div ((hasDerivAt_id t).pow 2) (pow_ne_zero _ ht.ne'))).congr_deriv
  dsimp
  field_simp;ring

lemma budget_decreases : AntitoneOn budget (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun t ht => (budget_deriv ht).continuousAt.continuousWithinAt
  · exact fun t ht => (budget_deriv (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t h
    have ht : 0 < t := interior_subset h
    rw [(budget_deriv ht).deriv,sub_nonpos,le_div_iff₀ (by positivity)]
    nlinarith only [derivative_budget ht]

theorem bracket_gaussian_remainder {t : ℝ} (ht : 0 < t) :
    0 ≤ (2-4/Real.pi)-bracket t ∧ (2-4/Real.pi)-bracket t ≤ 2*gapC^2/t^2 := by
  refine ⟨sub_nonneg.mpr (bracket_le_gaussian ht), ?_⟩
  have hz : Tendsto (fun v : ℝ => 2*gapC^2/v^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0))
  have he : Tendsto budget atTop (𝓝 (2-4/Real.pi)) := by
    change Tendsto (fun u : ℝ => bracket u + 2*gapC^2/u^2) _ _
    simpa using bracket_limit.add hz
  have h := le_of_tendsto he ((eventually_ge_atTop t).mono fun v hv => budget_decreases ht (lt_of_lt_of_le ht hv) hv)
  unfold budget at h
  linarith

end OMA.SkellamEdge
end

section
namespace BanicPoissonTail
open Real Set MeasureTheory OMA.PoissonEdgeMix
open scoped NNReal

noncomputable def gaussianPlateau : ℝ := 8/3 + (4*sqrt 3-12)/π
noncomputable def gaussianOverlap : ℝ := (4/π)*(π/6+sqrt 3-2)
noncomputable def analyticProfile (t : ℝ) (r : ℝ≥0) : ℝ :=
  OMA.SkellamEdge.bracket t + 8*t*(∫ s in (0:ℝ)..1, (1-s)*poissonHit r s (-1))

theorem gaussianPlateau_decomposition : gaussianPlateau = 2-4/π+gaussianOverlap := by
  unfold gaussianPlateau gaussianOverlap
  field_simp; ring

theorem gaussianOverlap_lower : 1/5 ≤ gaussianOverlap := by
  have hs : (17/10:ℝ) ≤ sqrt 3 := by
    apply (sq_le_sq₀ (by norm_num) (sqrt_nonneg _)).mp
    rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]; norm_num
  have hpi : 1 ≤ 4/π := (le_div_iff₀ pi_pos).2 (by linarith [pi_lt_four])
  have hi : 1/5 ≤ π/6+sqrt 3-2 := by linarith [pi_gt_three]
  unfold gaussianOverlap
  calc
    (1/5:ℝ) = 1*(1/5:ℝ) := by ring
    _ ≤ _ := mul_le_mul hpi hi (by norm_num) (by positivity)

theorem largeProfileDeficit {t : ℝ} (ht : 400 ≤ t) (r : ℝ≥0) (hr : (r:ℝ)=4*t) :
    analyticProfile t r ≤ gaussianPlateau - 1/(60*t) := by
  have ht' : 0 < t := by linarith
  have h := actualCorrelationDeficit ht r hr
  have he := OMA.SkellamEdge.bracket_le_gaussian ht'
  change _ ≤ _ at h
  rw [gaussianPlateau_decomposition]
  unfold analyticProfile
  have hO := mul_le_mul_of_nonneg_right gaussianOverlap_lower (show 0 ≤ 1/(12*t) by positivity)
  unfold gaussianOverlap at *
  calc
    _ ≤ (2-4/π) + (1-1/(12*t))*(4/π)*(π/6+sqrt 3-2) := add_le_add he h
    _ = 2-4/π+(4/π)*(π/6+sqrt 3-2) - ((4/π)*(π/6+sqrt 3-2))*(1/(12*t)) := by ring
    _ ≤ _ := by
      have heq : (1/5:ℝ)*(1/(12*t)) = 1/(60*t) := by ring
      linarith only [hO,heq]

theorem correction_lower {s : ℝ} (hs : s ∈ Icc 0 1) : -2 ≤ correction s := by
  have ha : 1 ≤ (2-s)^2 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (show 1 ≤ 2-s by linarith [hs.2]) 2
  have hb : 8 ≤ (2+s)^3 := by
    norm_num1; simpa only [show (2:ℝ)^3=8 by norm_num] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (show 2 ≤ 2+s by linarith [hs.1]) 3
  have hd : 8 ≤ (2-s)^2*(2+s)^3 := by simpa using mul_le_mul ha hb (by norm_num) (sq_nonneg _)
  have hpoly := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
  unfold correction
  apply (le_div_iff₀ (by linarith)).2
  nlinarith

theorem actualPoissonMassLower {t s : ℝ} (ht : 400 ≤ t) (hs : s ∈ Icc 0 1)
    (r : ℝ≥0) (hr : (r:ℝ)=4*t) :
    (1-3/t)/(2*π*t*sqrt (4-s^2)) ≤ poissonHit r s (-1) := by
  let h := sqrt t
  have ht' : 0 < t := by linarith
  have hh : h^2=t := sq_sqrt ht'.le
  have hpos : 0 < h := sqrt_pos.mpr ht'
  have hl : 20 ≤ h := by
    apply (sq_le_sq₀ (by norm_num) hpos.le).mp
    simpa only [hh,show (20:ℝ)^2=400 by norm_num] using ht
  have hv := BanicFourier.actual_cutoff_poisson_mass (r:=r) (s:=s) (h:=h) (hr.trans (by rw [hh])) hs hpos
  have he := (abs_le.mp (normalizedCutoffExpansion hs.1 hs.2 hl)).1
  rw [hv,hh] at he
  have hc := div_le_div_of_nonneg_right (correction_lower hs) ht'.le
  have h27 : 27/t^2 ≤ 1/t := by field_simp; nlinarith
  have hd : 0 < sqrt (4-s^2) := sqrt_pos.mpr (by nlinarith [pow_le_one₀ (n:=2) hs.1 hs.2])
  apply (div_le_iff₀ (by positivity)).2
  have heq : normalizer s * (t*(2*π)^2*poissonHit r s (-1)) =
      poissonHit r s (-1)*(2*π*t*sqrt (4-s^2)) := by unfold normalizer; field_simp
  rw [heq] at he
  have ha : (-2:ℝ)/t-1/t = -(3/t) := by ring
  linarith only [he,hc,h27,ha]
theorem actualCorrelationLower {t : ℝ} (ht : 400 ≤ t) (r : ℝ≥0) (hr : (r:ℝ)=4*t) :
    (1-3/t)*gaussianOverlap ≤ 8*t*(∫ s in (0:ℝ)..1, (1-s)*poissonHit r s (-1)) := by
  have ht' : 0 < t := by linarith
  let k := (1-3/t)/(2*π*t)
  have hC : ContinuousOn (fun s : ℝ => (1-s)/sqrt (4-s^2)) (uIcc 0 1) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro s hs
    rw [uIcc_of_le (by norm_num)] at hs
    apply (sqrt_pos.mpr _).ne'
    nlinarith [pow_le_one₀ (n:=2) hs.1 hs.2]
  have hi : IntervalIntegrable (fun s => (1-s)*poissonHit r s (-1)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (continuousOn_const.sub continuousOn_id).mul (actualHitContinuousOn r (-1))
  have hm := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
    ((continuousOn_const.mul hC).intervalIntegrable (μ:=volume) :
      IntervalIntegrable (fun s => k*((1-s)/sqrt (4-s^2))) volume 0 1) hi (by
    intro s hs
    have ha := mul_le_mul_of_nonneg_left (actualPoissonMassLower ht hs r hr) (sub_nonneg.mpr hs.2)
    refine le_trans (le_of_eq ?_) ha
    dsimp [k]; ring)
  change (∫ u in (0:ℝ)..1, k*((1-u)/sqrt (4-u^2))) ≤ _ at hm
  rw [intervalIntegral.integral_const_mul,correlationIntegral] at hm
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 8*t))
  dsimp [k,gaussianOverlap]; field_simp; ring

theorem largeProfileLower {t : ℝ} (ht : 400 ≤ t) (r : ℝ≥0) (hr : (r:ℝ)=4*t) :
    gaussianPlateau - (2*OMA.SkellamEdge.gapC^2+3*gaussianOverlap)/t ≤ analyticProfile t r := by
  have ht' : 0 < t := by linarith
  have he := (OMA.SkellamEdge.bracket_gaussian_remainder ht').2
  have hc := actualCorrelationLower ht r hr
  have h2 : 2*OMA.SkellamEdge.gapC^2/t^2 ≤ 2*OMA.SkellamEdge.gapC^2/t := by
    apply div_le_div_of_nonneg_left (by positivity) ht'
    nlinarith [mul_nonneg ht'.le (show 0 ≤ t-1 by linarith)]
  unfold analyticProfile
  rw [gaussianPlateau_decomposition]
  calc
    _ = (2-4/π)-2*OMA.SkellamEdge.gapC^2/t+(1-3/t)*gaussianOverlap := by ring
    _ ≤ _ := add_le_add (by linarith only [he,h2]) hc

end BanicPoissonTail
end

section
namespace BanicPoissonTail
open Real MeasureTheory ProbabilityTheory OMA OMA.JointPoisson OMA.PoissonJumpLaw
open scoped NNReal

theorem countProfile_eq (t : ℝ≥0) (ht : 0 < (t:ℝ)) :
    occupancyProfile t = analyticProfile t (4*t) := by
  have hm : meanEdge t = 2*(t:ℝ)*SkellamEdge.w t := SkellamEdge.skellam_abs_mean t
  have ha : meanTie t = SkellamEdge.p0 t := by
    rw [SkellamEdge.p0_poisson]
    unfold meanTie
    apply integral_congr_ae
    filter_upwards with p
    simp [oneTie,SkellamEdge.diff,sub_eq_zero]
  have hb : centeredEdge t = G t := rfl
  rw [←show profile t=analyticProfile t (4*t) from profile_identity t ht]
  rw [profile_variance_form t ht,profile,hm,ha,hb]
  ring

theorem countProfileTail {t : ℝ≥0} (ht : 400 ≤ (t:ℝ)) :
    (1/60)/(t:ℝ) ≤ gaussianPlateau-occupancyProfile t ∧
      gaussianPlateau-occupancyProfile t ≤ (2*SkellamEdge.gapC^2+3*gaussianOverlap)/(t:ℝ) := by
  rw [countProfile_eq t (by linarith)]
  have hc : ((4*t:ℝ≥0):ℝ)=4*(t:ℝ) := by push_cast; rfl
  have hl := largeProfileDeficit ht (4*t) hc
  have hu := largeProfileLower ht (4*t) hc
  constructor
  · have hk : (1/60:ℝ)/(t:ℝ)=1/(60*(t:ℝ)) := by ring
    linarith only [hl,hk]
  · linarith only [hu]

end BanicPoissonTail
end

section
namespace BanicPoissonTail
open OMA OMA.JointPoisson OMA.PoissonJumpLaw
open Real Set MeasureTheory ProbabilityTheory OMA OMA.PoissonEdgeMix OMA.MultinomialSharedSteps
open scoped NNReal
noncomputable section

theorem integratedErrorBound200 {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 200 ≤ t)
    (F : (ℝ×ℝ) → ℝ) (hF : ∀ x, let r := radius s x
      |F x| ≤ exp (-(11/24)*r^2)*radialError r/t^2 +
        (r^26*exp (-((1/15):ℝ)*r^2)+r^32*exp (-((1/2):ℝ)*r^2))/t^13) :
    |normalizer s*(∫ x, F x)| ≤ 31/t^2 := by
  have ht0 : 0 < t := by linarith
  let S := Finset.range 7
  let k : ℕ → ℕ := fun i => match i with
    | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 13 | _ => 16
  let b : ℕ → ℝ := fun i => match i with
    | 5 => 1/15 | 6 => 1/2 | _ => 11/24
  let c : ℕ → ℝ := fun i => match i with
    | 0 => (1/24)/t^2 | 1 => (7/120)/t^2 | 2 => (31/1920)/t^2
    | 3 => (7/5184)/t^2 | 4 => (1/31104)/t^2 | _ => 1/t^13
  have hb (i) (hi : i ∈ S) : 0 < b i := by
    have hm : i<7 := Finset.mem_range.mp hi
    interval_cases i <;> norm_num [b]
  have hp (x) : |F x| ≤ ∑ i ∈ S, c i * radialKernel s (b i) (k i) x := by
    refine (hF x).trans_eq ?_
    norm_num [S,k,b,c,Finset.sum_range_succ,radialKernel,radialError]
    ring
  refine (positiveMixtureEnvelope hs hs' S k b c hb F hp).trans ?_
  norm_num [S,k,b,c,Finset.sum_range_succ,Nat.factorial]
  field_simp
  have hm := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 200) ht 11
  norm_num at hm
  nlinarith

theorem outerFirstPoly200 {s h u v : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hh : 2 ≤ h)
    (hrh : h ≤ radius s (u,v)) :
    |1+firstPoly s u v/h^2| ≤ (radius s (u,v))^6 := by
  let r := radius s (u,v)
  have hr : 2 ≤ r := by dsimp [r]; linarith
  have hr0 : 0 ≤ r := by linarith
  obtain ⟨_,hu,hv,hz⟩ := fiveRadiusBounds hs hs' u v
  change |u| ≤ r at hu
  change |v| ≤ r at hv
  change |u+v| ≤ r at hz
  have h4 (w : ℝ) (hw : |w| ≤ r) : w^4 ≤ r^4 := by
    have hz := pow_le_pow_left₀ (abs_nonneg w) hw 4
    rwa [show (4:ℕ)=2*2 by decide, pow_mul, sq_abs, ←pow_mul] at hz
  have h4u := h4 u hu
  have h4v := h4 v hv
  have h4z := h4 (u+v) hz
  have hq : quarticJump s u v ≤ 5*r^4 := by
    unfold quarticJump
    calc
      _ ≤ 2*(r^4+r^4)+1*r^4 := by
        gcongr <;> linarith
      _ = _ := by ring
  have hc : |cubicJump s u v| ≤ 3*r^3 := by
    unfold cubicJump
    simp only [abs_mul,abs_of_nonneg hs,abs_of_pos (by norm_num : (0:ℝ) < 3)]
    calc
      _ ≤ 3*1*r*r*r := by gcongr
      _ = _ := by ring
  have hr3 : r ≤ r^3/2 := by
    have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hr 2
    nlinarith [mul_nonneg hr0 (show 0 ≤ r^2-2 by nlinarith)]
  have hl : |u+v-cubicJump s u v/6| ≤ r^3 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<6)]
    linarith
  have hl2 := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs] at hl2
  have hq0 : 0 ≤ quarticJump s u v := by
    unfold quarticJump
    have : 0 ≤ 2-s := by linarith
    positivity
  have hP : |firstPoly s u v| ≤ 5*r^4/24 + r^6/2 := by
    unfold firstPoly
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ quarticJump s u v/24),
      abs_of_nonneg (by positivity : 0 ≤ (u+v-cubicJump s u v/6)^2/2)]
    nlinarith
  have hh2 : 1 ≤ h^2 := by nlinarith [sq_nonneg (h-1)]
  have h4le : r^4 ≤ r^6 := by
    have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hr 2
    nlinarith [mul_nonneg (show 0 ≤ r^4 by positivity) (show 0 ≤ r^2-1 by nlinarith)]
  have h6 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hr 6
  calc
    _ ≤ |(1:ℝ)| + |firstPoly s u v/h^2| := abs_add_le _ _
    _ ≤ 1 + |firstPoly s u v| := by
      rw [abs_one,abs_div,abs_of_nonneg (sq_nonneg h)]
      gcongr
      exact div_le_self (abs_nonneg _) hh2
    _ ≤ _ := by nlinarith

theorem fiveJumpNormalizedRemainder200 {s h : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hh : 2 ≤ h) (ht : 200 ≤ h^2) :
    |normalizer s * (∫ x, cutoffPoisson s h x - gaussComparison s h x)| ≤ 31/(h^2)^2 := by
  have hh0 : 0 < h := by linarith
  apply integratedErrorBound200 hs hs' ht
  intro x
  obtain ⟨u,v⟩ := x
  let r := radius s (u,v)
  have hr : 0 ≤ r := sqrt_nonneg _
  change |cutoffPoisson s h (u,v)-gaussComparison s h (u,v)| ≤
      exp (-(11/24)*r^2)*radialError r/(h^2)^2 +
        (r^26*exp (-((1/15):ℝ)*r^2)+r^32*exp (-((1/2):ℝ)*r^2))/(h^2)^13
  by_cases hri : r ≤ h
  · have hg := fiveRadiusBounds hs hs' u v
    have hcut (y : ℝ) (hy : |y| ≤ r) : |y/h| ≤ π := by
      rw [abs_div,abs_of_pos hh0]
      refine le_trans ((div_le_one hh0).2 (hy.trans hri)) ?_
      linarith [pi_gt_three]
    rw [cutoffPoisson,if_pos ⟨hcut _ hg.2.1,hcut _ hg.2.2.1⟩]
    have hi := innerFiveJump hs hs' hh0 (u,v) hri
    refine hi.trans ?_
    change _/h^4 ≤ _/(h^2)^2+_
    rw [show (h^2)^2=h^4 by ring]
    apply le_add_of_nonneg_right
    positivity
  · have hrh := (lt_of_not_ge hri).le
    have hp := cutoffBound hs hs' hh0 (u,v)
    have hq := outerFirstPoly200 hs hs' hh hrh
    have h16 := pow_le_pow_left₀ hh0.le hrh 26
    have hb : |gaussComparison s h (u,v)| ≤ exp (-((1/2):ℝ)*r^2)*r^6 := by
      rw [gaussComparison, abs_mul,abs_of_pos (exp_pos _)]
      change exp (-r^2/2)*_ ≤ _
      rw [show -r^2/2 = -((1/2):ℝ)*r^2 by ring]
      exact mul_le_mul_of_nonneg_left hq (exp_pos _).le
    have he := (abs_sub (cutoffPoisson s h (u,v)) (gaussComparison s h (u,v))).trans (add_le_add hp hb)
    refine he.trans ((le_add_of_nonneg_left ?_).trans' ?_)
    · unfold radialError
      positivity
    · apply (le_div_iff₀ (by positivity)).2
      calc
        _ ≤ (exp (-((1/15):ℝ)*r^2)+exp (-((1/2):ℝ)*r^2)*r^6)*r^26 := by
          change (_+_)*(h^2)^13 ≤ _
          rw [show (h^2)^13 = h^26 by ring]
          exact mul_le_mul_of_nonneg_left h16 (by positivity)
        _ = _ := by ring

theorem normalizedCutoffExpansion200 {s h : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hh : 2 ≤ h) (ht : 200 ≤ h^2) :
    |normalizer s*(∫ x, cutoffPoisson s h x) - (1+correction s/h^2)| ≤ 31/(h^2)^2 := by
  have hi := integrableCutoffPoisson hs hs' (show 0 < h by linarith)
  have he := fiveJumpNormalizedRemainder200 hs hs' hh ht
  rw [integral_sub hi (integrableGaussComparison hs hs' h),mul_sub,gaussComparisonIntegral hs hs' h] at he
  exact he

theorem normalizedCutoffDeficit200 {s h : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hh : 2 ≤ h) (ht : 200 ≤ h^2) :
    normalizer s*(∫ x, cutoffPoisson s h x) ≤ 1-1/(100*h^2) := by
  have ht' : 0 < h^2 := by linarith
  have he := (abs_le.mp (normalizedCutoffExpansion200 hs hs' hh ht)).2
  have hc := div_le_div_of_nonneg_right (correction_le hs hs') ht'.le
  have hb : 31/(h^2)^2 + (-(1/6:ℝ))/h^2 ≤ -1/(100*h^2) := by
    field_simp
    nlinarith
  have hneg : (-1:ℝ)/(100*h^2) = -(1/(100*h^2)) := by ring
  rw [hneg] at hb
  calc
    _ ≤ 31/(h^2)^2+(1+correction s/h^2) := (_root_.sub_le_iff_le_add).mp he
    _ = 1+(31/(h^2)^2+correction s/h^2) := by ring
    _ ≤ 1+(31/(h^2)^2+(-(1/6))/h^2) := by gcongr
    _ ≤ _ := by linarith only [hb]

theorem localMassDeficit200 {s h P : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hh : 2 ≤ h) (ht : 200 ≤ h^2)
    (inv : (∫ x, cutoffPoisson s h x) = h^2*(2*π)^2*P) :
    P ≤ (1-1/(100*h^2))/(2*π*h^2*sqrt (4-s^2)) := by
  have hd := normalizedCutoffDeficit200 hs hs' hh ht
  rw [inv] at hd
  have hD : 0 < sqrt (4-s^2) := by
    apply sqrt_pos.mpr
    nlinarith [pow_le_one₀ (n:=2) hs hs']
  have hh' : 0 < h := by linarith
  apply (le_div_iff₀ (by positivity)).2
  refine le_trans (le_of_eq ?_) hd
  unfold normalizer
  field_simp
  <;> ring

theorem integratedLocalMassDeficit200 {t : ℝ} (ht : 0 < t) (P : ℝ → ℝ)
    (hi : IntervalIntegrable (fun s => (1-s)*P s) volume 0 1)
    (hb : ∀ s ∈ Icc (0:ℝ) 1, P s ≤ (1-1/(100*t))/(2*π*t*sqrt (4-s^2))) :
    8*t*(∫ s in (0:ℝ)..1, (1-s)*P s) ≤
      (1-1/(100*t))*(4/π)*(π/6+sqrt 3-2) := by
  let k := (1-1/(100*t))/(2*π*t)
  have hC : ContinuousOn (fun s : ℝ => (1-s)/sqrt (4-s^2)) (uIcc 0 1) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro s hs
    rw [uIcc_of_le (by norm_num)] at hs
    apply (sqrt_pos.mpr _).ne'
    nlinarith [pow_le_one₀ (n:=2) hs.1 hs.2]
  have hm := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) hi
    ((continuousOn_const.mul hC).intervalIntegrable (μ:=volume) :
      IntervalIntegrable (fun s => k*((1-s)/sqrt (4-s^2))) volume 0 1) (by
    intro s hs
    refine (mul_le_mul_of_nonneg_left (hb s hs) (sub_nonneg.mpr hs.2)).trans_eq ?_
    dsimp [k]; ring)
  change (∫ u in (0:ℝ)..1, (1-u)*P u) ≤ (∫ u in (0:ℝ)..1, k*((1-u)/sqrt (4-u^2))) at hm
  rw [intervalIntegral.integral_const_mul,correlationIntegral] at hm
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 8*t)).trans_eq ?_
  dsimp [k]; field_simp; ring

theorem actualPoissonMassDeficit200 {t s : ℝ} (ht : 200 ≤ t) (hs : s ∈ Icc 0 1)
    (r : ℝ≥0) (hr : (r:ℝ)=4*t) :
    poissonHit r s (-1) ≤ (1-1/(100*t))/(2*π*t*sqrt (4-s^2)) := by
  let h := sqrt t
  have ht' : 0 < t := by linarith
  have hh : h^2=t := sq_sqrt ht'.le
  have hpos : 0 < h := sqrt_pos.mpr ht'
  have hl : 2 ≤ h := by
    apply (sq_le_sq₀ (by norm_num) hpos.le).mp
    rw [hh]; norm_num; linarith
  have hv := BanicFourier.actual_cutoff_poisson_mass (r:=r) (s:=s) (h:=h) (hr.trans (by rw [hh])) hs hpos
  simpa only [hh] using localMassDeficit200 hs.1 hs.2 hl (by rwa [hh]) hv

theorem actualCorrelationDeficit200 {t : ℝ} (ht : 200 ≤ t) (r : ℝ≥0) (hr : (r:ℝ)=4*t) :
    8*t*(∫ s in (0:ℝ)..1, (1-s)*poissonHit r s (-1)) ≤
      (1-1/(100*t))*(4/π)*(π/6+sqrt 3-2) := by
  apply integratedLocalMassDeficit200 (by linarith) (fun s => poissonHit r s (-1))
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (continuousOn_const.sub continuousOn_id).mul (actualHitContinuousOn r (-1))
  · intro s hs
    exact actualPoissonMassDeficit200 ht hs r hr

theorem largeProfileDeficit200 {t : ℝ} (ht : 200 ≤ t) (r : ℝ≥0) (hr : (r:ℝ)=4*t) :
    analyticProfile t r ≤ gaussianPlateau - 1/(500*t) := by
  have ht' : 0 < t := by linarith
  have h := actualCorrelationDeficit200 ht r hr
  have he := OMA.SkellamEdge.bracket_le_gaussian ht'
  change _ ≤ _ at h
  rw [gaussianPlateau_decomposition]
  unfold analyticProfile
  have hO := mul_le_mul_of_nonneg_right gaussianOverlap_lower (show 0 ≤ 1/(100*t) by positivity)
  unfold gaussianOverlap at *
  calc
    _ ≤ (2-4/π) + (1-1/(100*t))*(4/π)*(π/6+sqrt 3-2) := add_le_add he h
    _ = 2-4/π+(4/π)*(π/6+sqrt 3-2) - ((4/π)*(π/6+sqrt 3-2))*(1/(100*t)) := by ring
    _ ≤ _ := by
      have heq : (1/5:ℝ)*(1/(100*t)) = 1/(500*t) := by ring
      linarith only [hO,heq]

theorem middle_profile_bound (t : ℝ≥0) (h₁ : 200 ≤ (t:ℝ)) (h₂ : (t:ℝ) ≤ 400) :
    occupancyProfile t ≤ (105226:ℝ)/100000 := by
  rw [countProfile_eq t (by linarith)]
  have hrate : ((4*t:ℝ≥0):ℝ)=4*(t:ℝ) := by push_cast; rfl
  have h := largeProfileDeficit200 h₁ (4*t) hrate
  have ht : (0:ℝ) < t := by linarith
  have hl : 1/(500*400:ℝ) ≤ 1/(500*(t:ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hs : sqrt 3 ≤ (1732051:ℝ)/1000000 := by
    apply (sq_le_sq₀ (sqrt_nonneg _) (by norm_num)).mp
    rw [sq_sqrt (by norm_num)]
    norm_num
  have hp : gaussianPlateau ≤ 1052265/1000000 := by
    unfold gaussianPlateau
    rw [add_div' _ _ _ Real.pi_ne_zero,div_le_iff₀ Real.pi_pos]
    nlinarith [Real.pi_lt_d6]
  linarith

end
end BanicPoissonTail
end

section
namespace BanicEdges
open Finset
open scoped BigOperators
noncomputable section
private def countBin {N n : ℕ} (draw : Fin N → Fin n) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun j => (draw j).val = i).card

private def linearStatistic {N n : ℕ} (draw : Fin N → Fin n) : ℕ :=
  ∑ i ∈ Finset.range (n - 1),
    ((countBin draw (i + 1) : ℤ) - (countBin draw i : ℤ)).natAbs

private noncomputable def linearVariance (N n : ℕ) : ℝ :=
  let outcomes := (Finset.univ : Finset (Fin N → Fin n))
  let mean := (∑ draw ∈ outcomes, (linearStatistic draw : ℝ)) / (n : ℝ) ^ N
  (∑ draw ∈ outcomes, ((linearStatistic draw : ℝ) - mean) ^ 2) / (n : ℝ) ^ N

private def avg {α : Type} [Fintype α] (f : α→ℝ) : ℝ := (∑ x, f x) / Fintype.card α
private def cov {α : Type} [Fintype α] (f g : α→ℝ) : ℝ :=
  avg (fun x => (f x-avg f)*(g x-avg g))

private def binEdge (N n a b : ℕ) (x : Fin N→Fin n) : ℝ :=
  (((countBin x b : ℤ)-(countBin x a : ℤ)).natAbs : ℝ)

def pathCov (N n i j : ℕ) : ℝ :=
  cov (binEdge N n i (i+1)) (binEdge N n j (j+1))

private theorem avg_sum {ι α : Type} [Fintype α] (s : Finset ι) (f : ι→α→ℝ) :
    avg (fun x => ∑ i∈s, f i x) = ∑ i∈s, avg (f i) := by
  unfold avg
  rw [sum_comm]
  simp only [div_eq_mul_inv, sum_mul]

private theorem cov_sum {ι α : Type} [Fintype α] (s : Finset ι) (f : ι→α→ℝ) :
  cov (fun x => ∑ i∈s, f i x) (fun x => ∑ i∈s, f i x) =
    ∑ i∈s, ∑ j∈s, cov (f i) (f j) := by
  unfold cov
  rw [avg_sum]
  simp_rw [← sum_sub_distrib]
  simp_rw [sum_mul, mul_sum]
  rw [avg_sum]
  exact sum_congr rfl fun i _ => avg_sum _ _

theorem var_double (N n : ℕ) :
    linearVariance N n = ∑ i∈range (n-1), ∑ j∈range (n-1), pathCov N n i j := by
  unfold pathCov
  rw [←cov_sum]
  simp only [linearVariance, linearStatistic, binEdge, cov, avg, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_sum, sq]

private theorem avg_map {α : Type} [Fintype α] (e : α ≃ α) (f : α → ℝ) :
    avg (fun x => f (e x)) = avg f := by
  unfold avg
  rw [e.sum_comp]

private theorem cov_map {α : Type} [Fintype α] (e : α ≃ α) (f g : α→ℝ) :
    cov (fun x => f (e x)) (fun x => g (e x)) = cov f g := by
  simp only [cov,avg_map e]
  exact avg_map e (fun y => (f y-avg f)*(g y-avg g))

private theorem perm_count {N n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n)
    (x : Fin N→Fin n) : countBin (fun j => σ (x j)) (σ a).val = countBin x a.val := by
  unfold countBin
  simp [Fin.ext_iff.symm]

private theorem cov_perm {N n : ℕ} (σ : Equiv.Perm (Fin n)) (a b c d : Fin n) :
    cov (binEdge N n (σ a).val (σ b).val) (binEdge N n (σ c).val (σ d).val) =
      cov (binEdge N n a.val b.val) (binEdge N n c.val d.val) := by
  let e := (Equiv.refl (Fin N)).arrowCongr σ
  have transEdge (u v : Fin n) :
      (fun x => binEdge N n (σ u).val (σ v).val (e x)) = binEdge N n u.val v.val := by
    funext x
    have hx : e x = fun j => σ (x j) := rfl
    simp only [hx, binEdge, perm_count]
  have h := cov_map e (binEdge N n (σ a).val (σ b).val) (binEdge N n (σ c).val (σ d).val)
  rw [transEdge,transEdge] at h
  exact h.symm

private theorem cov_commut (N n i j : ℕ) : pathCov N n i j = pathCov N n j i := by
  unfold pathCov cov
  simp_rw [mul_comm]

private theorem realize {k n : ℕ} (hk : k ≤ n) (v : Fin k→Fin n) (hv : Function.Injective v) :
    ∃ σ : Equiv.Perm (Fin n), ∀ a : Fin k, σ (a.castLE hk) = v a :=
  Equiv.Perm.exists_extending_pair (fun a : Fin k => a.castLE hk) v
    (by intro a b h; exact Fin.ext (congrArg (fun z : Fin n => z.val) h)) hv

private theorem eq_diag {N n i : ℕ} (hi : i < n-1) :
    pathCov N n i i = pathCov N n 0 0 := by
  have hn : 2 ≤ n := by omega
  let v0 : Fin n := ⟨i,by omega⟩
  let v1 : Fin n := ⟨i+1,by omega⟩
  let a0 : Fin 2 := 0
  let a1 : Fin 2 := 1
  let v : Fin 2→Fin n := ![v0,v1]
  have hinj : Function.Injective v := by
    intro a b h
    have h' := congrArg Fin.val h
    fin_cases a <;> fin_cases b <;> first | rfl | (simp [v,v0,v1] at h')
  obtain ⟨σ,hσ⟩ := realize hn v hinj
  have h0 : σ (a0.castLE hn) = v0 := hσ a0
  have h1 : σ (a1.castLE hn) = v1 := hσ a1
  have eq := cov_perm (N:=N) σ (a0.castLE hn) (a1.castLE hn) (a0.castLE hn) (a1.castLE hn)
  rw [h0, h1] at eq
  exact eq

private theorem eq_adj {N n i : ℕ} (hi : i+1 < n-1) :
    pathCov N n i (i+1) = pathCov N n 0 1 := by
  have hn : 3 ≤ n := by omega
  let v0 : Fin n := ⟨i,by omega⟩
  let v1 : Fin n := ⟨i+1,by omega⟩
  let v2 : Fin n := ⟨i+2,by omega⟩
  let a0 : Fin 3 := 0
  let a1 : Fin 3 := 1
  let a2 : Fin 3 := 2
  let v : Fin 3→Fin n := ![v0,v1,v2]
  have hinj : Function.Injective v := by
    intro a b h
    have h' := congrArg Fin.val h
    fin_cases a <;> fin_cases b <;> first | rfl | (simp [v,v0,v1,v2] at h')
  obtain ⟨σ,hσ⟩ := realize hn v hinj
  have h0 : σ (a0.castLE hn) = v0 := hσ a0
  have h1 : σ (a1.castLE hn) = v1 := hσ a1
  have h2 : σ (a2.castLE hn) = v2 := hσ a2
  have eq := cov_perm (N:=N) σ (a0.castLE hn) (a1.castLE hn) (a1.castLE hn) (a2.castLE hn)
  rw [h0, h1, h2] at eq
  exact eq

private theorem eq_away {N n i j : ℕ} (hi : i+1 < j) (hj : j < n-1) :
    pathCov N n i j = pathCov N n 0 2 := by
  have hn : 4 ≤ n := by omega
  let v0 : Fin n := ⟨i,by omega⟩
  let v1 : Fin n := ⟨i+1,by omega⟩
  let v2 : Fin n := ⟨j,by omega⟩
  let v3 : Fin n := ⟨j+1,by omega⟩
  let a0 : Fin 4 := 0
  let a1 : Fin 4 := 1
  let a2 : Fin 4 := 2
  let a3 : Fin 4 := 3
  let v : Fin 4→Fin n := ![v0,v1,v2,v3]
  have hinj : Function.Injective v := by
    intro a b h
    have h' := congrArg Fin.val h
    fin_cases a <;> fin_cases b <;> first | rfl | (simp [v,v0,v1,v2,v3] at h' <;> omega)
  obtain ⟨σ,hσ⟩ := realize hn v hinj
  have h0 : σ (a0.castLE hn) = v0 := hσ a0
  have h1 : σ (a1.castLE hn) = v1 := hσ a1
  have h2 : σ (a2.castLE hn) = v2 := hσ a2
  have h3 : σ (a3.castLE hn) = v3 := hσ a3
  have eq := cov_perm (N:=N) σ (a0.castLE hn) (a1.castLE hn) (a2.castLE hn) (a3.castLE hn)
  rw [h0, h1, h2, h3] at eq
  exact eq
private theorem cov_ordered {N n i j : ℕ} (hi : i < n-1) (hj : j < n-1) (hle : i ≤ j) :
    pathCov N n i j = if i=j then pathCov N n 0 0 else
      if Nat.dist i j=1 then pathCov N n 0 1 else pathCov N n 0 2 := by
  by_cases h : i=j
  · subst j; simp [eq_diag hi]
  · rw [if_neg h]
    by_cases ha : j=i+1
    · subst j
      simp [Nat.dist, eq_adj hj]
    · have haway : i+1 < j := by omega
      have hdist : Nat.dist i j ≠ 1 := by unfold Nat.dist; omega
      simp [hdist, eq_away haway hj]

private theorem covariance_classes {N n i j : ℕ} (hi : i < n-1) (hj : j < n-1) :
    pathCov N n i j = if i=j then pathCov N n 0 0 else
      if Nat.dist i j=1 then pathCov N n 0 1 else pathCov N n 0 2 := by
  rcases le_total i j with h|h
  · exact cov_ordered hi hj h
  · rw [cov_commut N n i j]
    simpa only [(eq_comm : j=i ↔ i=j), Nat.dist_comm j i] using (cov_ordered (N:=N) hj hi h)
private lemma path_forward (M : ℕ) (a : ℝ) :
    (∑ i ∈ range M, ∑ j ∈ range M, if j = i+1 then a else 0) =
    ((M-1 : ℕ) : ℝ) * a := by
  cases M with
  | zero => simp
  | succ k =>
    simp only [sum_ite_eq', mem_range, Nat.succ_sub_one]
    rw [sum_range_succ]
    simp only [lt_self_iff_false, if_false, add_zero]
    calc
      _ = ∑ _i ∈ range k, a := sum_congr rfl (fun i hi => by
        have h := mem_range.mp hi
        simp [show i+1 < k+1 by omega])
      _ = _ := by simp

theorem edge_pair_multiplicity (M : ℕ) (f : ℕ → ℕ → ℝ) (P Q R : ℝ)
    (hf : ∀ i < M, ∀ j < M, f i j =
      if i = j then P else if Nat.dist i j = 1 then Q else R) :
    (∑ i ∈ range M, ∑ j ∈ range M, f i j) =
    (M:ℝ)*P + 2*((M-1:ℕ):ℝ)*Q + ((M-1:ℕ):ℝ)*((M-2:ℕ):ℝ)*R := by
  let a := Q - R
  let b := P - R
  have hsplit (i j : ℕ) (hi : i < M) (hj : j < M) : f i j =
      R + (if j = i then b else 0) + (if j = i+1 then a else 0) +
        (if i = j+1 then a else 0) := by
    rw [hf i hi j hj]
    dsimp [a,b]
    by_cases h : i=j
    · subst j
      simp
    by_cases hu : j=i+1
    · have hd : Nat.dist i j = 1 := by unfold Nat.dist; omega
      have hd' : i ≠ j+1 := by omega
      rw [if_neg h, if_pos hd, if_neg (Ne.symm h), if_pos hu, if_neg hd']; ring
    by_cases hv : i=j+1
    · have hd : Nat.dist i j = 1 := by unfold Nat.dist; omega
      rw [if_neg h, if_pos hd, if_neg (Ne.symm h), if_neg hu, if_pos hv]; ring
    · have hd : Nat.dist i j ≠ 1 := by unfold Nat.dist; omega
      rw [if_neg h, if_neg hd, if_neg (Ne.symm h), if_neg hu, if_neg hv]; ring
  have hdiag : (∑ i ∈ range M, ∑ j ∈ range M, if j=i then b else 0) = M*b := by
    simp only [sum_ite_eq', mem_range]
    calc
      _ = ∑ _i ∈ range M, b := sum_congr rfl (fun i hi => if_pos (mem_range.mp hi))
      _ = _ := by simp
  have hback : (∑ i ∈ range M, ∑ j ∈ range M, if i=j+1 then a else 0) =
      ((M-1:ℕ):ℝ)*a := by
    rw [sum_comm]
    exact path_forward M a
  calc
    _ = ∑ i ∈ range M, ∑ j ∈ range M,
        (R + (if j=i then b else 0) + (if j=i+1 then a else 0) +
        (if i=j+1 then a else 0)) := sum_congr rfl (fun i hi =>
            sum_congr rfl (fun j hj => hsplit i j (mem_range.mp hi) (mem_range.mp hj)))
    _ = _ := by
      simp only [sum_add_distrib, hdiag, hback, path_forward]
      simp only [sum_const, card_range, nsmul_eq_mul]
      dsimp [a,b]
      cases M with
      | zero => simp
      | succ m => cases m with
        | zero => simp
        | succ k => simp [Nat.cast_add, Nat.cast_one]; ring

theorem linearVariance_edge_decomposition (N n : ℕ) :
    linearVariance N n =
      ((n-1:ℕ):ℝ)*pathCov N n 0 0 +
      2*((n-2:ℕ):ℝ)*pathCov N n 0 1 +
      ((n-2:ℕ):ℝ)*((n-3:ℕ):ℝ)*pathCov N n 0 2 := by
  rw [var_double]
  have h := edge_pair_multiplicity (n-1) (pathCov N n)
    (pathCov N n 0 0) (pathCov N n 0 1) (pathCov N n 0 2)
    (fun _ hi _ hj => covariance_classes hi hj)
  have h₁ : n-1-1 = n-2 := by omega
  have h₂ : n-1-2 = n-3 := by omega
  simpa only [h₁,h₂] using h

private abbrev recoverMax {P : ℕ → ℕ → Prop} {Q : ℝ → ℝ → ℕ → Prop}
    (_ : (type_of% @OMA.S_arxiv_2611_14735.main) =
       (∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∃ k : ℕ, 0 < k ∧ ∀ N : ℕ, k ≤ N →
           (∃ n : ℕ, P N n) ∧ Q a b N)) := P

private abbrev maxP : ℕ → ℕ → Prop := recoverMax rfl
private abbrev recoverV {V : ℕ → ℕ → ℝ}
    (_ : maxP = (fun (N n : ℕ) => 2 ≤ n ∧ ∀ m : ℕ, 2 ≤ m → V N m ≤ V N n)) := V

noncomputable abbrev officialVariance : ℕ → ℕ → ℝ := recoverV rfl

theorem official_variance_decomposition (N n : ℕ) :
    officialVariance N n =
      ((n-1:ℕ):ℝ)*pathCov N n 0 0 +
      2*((n-2:ℕ):ℝ)*pathCov N n 0 1 +
      ((n-2:ℕ):ℝ)*((n-3:ℕ):ℝ)*pathCov N n 0 2 :=
  linearVariance_edge_decomposition N n

end
end BanicEdges

namespace BanicEdges
open scoped BigOperators
open Finset OMA.MultinomialSharedSteps
noncomputable section

private theorem labelSum {N n : ℕ} (x : Fin N → Fin n) (J : Fin n→ℤ×ℤ) :
    ∑ i, J (x i) = ∑ q : Fin n, countBin x q.val • J q := by
  have h := (Finset.univ : Finset (Fin N)).sum_fiberwise' x J
  simp only [Finset.sum_const] at h
  simpa [countBin,Fin.ext_iff] using h.symm

private theorem adjWord {N m : ℕ} (x : Fin N→Fin (m+3)) :
    ∑ i, adjacentLabel m (x i) =
     ((countBin x 0 : ℤ)-countBin x 1, (countBin x 0 : ℤ)-countBin x 2) := by
  rw [labelSum]
  apply Prod.ext <;> simp [adjacentLabel,Fin.sum_univ_succ,Prod.fst_sum,Prod.snd_sum,sub_eq_add_neg]

private theorem disWord {N m : ℕ} (x : Fin N→Fin (m+4)) :
    ∑ i, disjointLabel m (x i) =
     ((countBin x 0 : ℤ)-countBin x 2, (countBin x 1 : ℤ)-countBin x 3) := by
  rw [labelSum]
  apply Prod.ext <;> simp [disjointLabel,Fin.sum_univ_succ,Prod.fst_sum,Prod.snd_sum,sub_eq_add_neg]

abbrev plane := ℤ × ℤ
def coordA (z : plane) : ℝ := absZ z.1
def coordB (z : plane) : ℝ := absZ z.2

private def adjDraw {N m : ℕ} (x : Fin N → Fin (m+3)) : plane :=
  ((countBin x 0 : ℤ)-countBin x 1,(countBin x 0 : ℤ)-countBin x 2)

private def disDraw {N m : ℕ} (x : Fin N → Fin (m+4)) : plane :=
  ((countBin x 0 : ℤ)-countBin x 2,(countBin x 1 : ℤ)-countBin x 3)

def sharedMoment (N n : ℕ) (t : ℝ) (f : plane→ℝ) : ℝ :=
  walk (disjoint (n:ℝ)⁻¹) (slope (n:ℝ)⁻¹) jump f t N 0

private theorem adjMoment (N m : ℕ) (f : plane → ℝ) :
    sharedMoment N (m+3) 1 f = avg (fun x : Fin N→Fin (m+3) => f (adjDraw x)) := by
  have h := adjacent_uniform_words m N f 0
  simp only [zero_add,adjWord] at h
  simpa [sharedMoment,avg,adjDraw,Fintype.card_fun] using h

private theorem disMoment (N m : ℕ) (f : plane → ℝ) :
    sharedMoment N (m+4) 0 f = avg (fun x : Fin N→Fin (m+4) => f (disDraw x)) := by
  have h := disjoint_uniform_words m N f 0
  simp only [zero_add,disWord] at h
  simpa [sharedMoment,avg,disDraw,Fintype.card_fun] using h

private theorem symmEdge (N n a b : ℕ) : binEdge N n a b = binEdge N n b a := by
  funext x
  unfold binEdge
  rw [← neg_sub (countBin x a : ℤ) (countBin x b : ℤ), Int.natAbs_neg]

private theorem cov_adj_orientation (N m : ℕ) :
    pathCov N (m+3) 0 1 = cov (fun x : Fin N→Fin (m+3) => coordA (adjDraw x)) (fun x => coordB (adjDraw x)) := by
  let a : Fin (m+3) := ⟨0,by omega⟩
  let b : Fin (m+3) := ⟨1,by omega⟩
  let c : Fin (m+3) := ⟨2,by omega⟩
  let σ := Equiv.swap a b
  have h := cov_perm (N:=N) σ a b b c
  have cfix : σ c=c := Equiv.swap_apply_of_ne_of_ne (by simp [a,c]) (by simp [b,c])
  simp only [σ,Equiv.swap_apply_left,Equiv.swap_apply_right] at h
  change cov (binEdge N (m+3) b.val a.val) (binEdge N (m+3) a.val (σ c).val) = _ at h
  rw [cfix] at h
  change cov (binEdge N (m+3) a.val b.val) (binEdge N (m+3) b.val c.val) = _
  rw [← h, symmEdge N (m+3) a.val c.val]
  unfold binEdge coordA coordB adjDraw absZ
  simp [a,b,c]

private theorem cov_dis_orientation (N m : ℕ) :
    pathCov N (m+4) 0 2 = cov (fun x : Fin N→Fin (m+4) => coordA (disDraw x)) (fun x => coordB (disDraw x)) := by
  let a : Fin (m+4) := ⟨0,by omega⟩
  let b : Fin (m+4) := ⟨1,by omega⟩
  let c : Fin (m+4) := ⟨2,by omega⟩
  let d : Fin (m+4) := ⟨3,by omega⟩
  let σ := Equiv.swap b c
  have h := cov_perm (N:=N) σ a b c d
  have afix : σ a=a := Equiv.swap_apply_of_ne_of_ne (by simp [a,b]) (by simp [a,c])
  have dfix : σ d=d := Equiv.swap_apply_of_ne_of_ne (by simp [d,b]) (by simp [d,c])
  rw [afix,dfix] at h
  simp only [σ,Equiv.swap_apply_left,Equiv.swap_apply_right] at h
  change cov (binEdge N (m+4) a.val b.val) (binEdge N (m+4) c.val d.val) = _
  rw [← h, symmEdge N (m+4) a.val c.val, symmEdge N (m+4) b.val d.val]
  unfold binEdge coordA coordB disDraw absZ
  simp [a,b,c,d]

private theorem cov_moment {α : Type} [Fintype α] [Nonempty α] (f g : α→ℝ) :
    cov f g = avg (fun x => f x*g x) - avg f*avg g := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have expand (x : α) : (f x-avg f)*(g x-avg g) =
        f x*g x - avg f * g x - avg g * f x + avg f * avg g := by ring
  unfold cov
  simp_rw [expand]
  simp only [avg,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  field_simp
  ring

def sharedCov (N n : ℕ) (t : ℝ) : ℝ :=
  sharedMoment N n t edgeProduct - sharedMoment N n t coordA * sharedMoment N n t coordB

theorem covariance_adjacent_walk (N m : ℕ) : pathCov N (m+3) 0 1 = sharedCov N (m+3) 1 := by
  rw [cov_adj_orientation,cov_moment]
  simp only [sharedCov,adjMoment,edgeProduct,coordA,coordB]

theorem covariance_disjoint_walk (N m : ℕ) : pathCov N (m+4) 0 2 = sharedCov N (m+4) 0 := by
  rw [cov_dis_orientation,cov_moment]
  simp only [sharedCov,disMoment,edgeProduct,coordA,coordB]

end
end BanicEdges

namespace BanicEdges
open Finset OMA.MultinomialSharedSteps
open scoped BigOperators
noncomputable section

private def oneMean (N n:ℕ) : ℝ := avg (binEdge N n 0 1)

private theorem avg_edge_eq (N n : ℕ) (hn : 2 ≤ n) (a b : Fin n) (hab : a ≠ b) :
    avg (binEdge N n a.val b.val) = oneMean N n := by
  let v : Fin 2 → Fin n := ![a,b]
  have inj : Function.Injective v := by
    intro j k h; fin_cases j <;> fin_cases k <;> first | rfl | (simp [v,hab,Ne.symm hab] at h)
  obtain ⟨σ,hσ⟩ := realize hn v inj
  let e := (Equiv.refl (Fin N)).arrowCongr σ
  have ha : σ ((0:Fin 2).castLE hn) = a := hσ 0
  have hb : σ ((1:Fin 2).castLE hn) = b := hσ 1
  rw [← ha, ← hb, ← avg_map e]
  change avg (fun x : Fin N→Fin n => binEdge N n (σ ((0:Fin 2).castLE hn)).val
      (σ ((1:Fin 2).castLE hn)).val (fun i => σ (x i))) = _
  simp only [binEdge,perm_count]
  rfl

private theorem coordA_adj (N m : ℕ) :
    sharedMoment N (m+3) 1 coordA = oneMean N (m+3) := by
  rw [adjMoment]
  have h := avg_edge_eq N (m+3) (by omega) ⟨1,by omega⟩ ⟨0,by omega⟩ (by intro h; have hv := congrArg Fin.val h; simp at hv)
  rw [← h]
  congr 1
  funext x
  simp [coordA,adjDraw,binEdge,absZ]

private theorem coordB_adj (N m : ℕ) :
    sharedMoment N (m+3) 1 coordB = oneMean N (m+3) := by
  rw [adjMoment]
  have h := avg_edge_eq N (m+3) (by omega) ⟨2,by omega⟩ ⟨0,by omega⟩ (by intro h; have hv := congrArg Fin.val h; simp at hv)
  rw [← h]
  congr 1
  funext x
  simp [coordB,adjDraw,binEdge,absZ]

private theorem coordA_dis (N m : ℕ) :
    sharedMoment N (m+4) 0 coordA = oneMean N (m+4) := by
  rw [disMoment]
  have h := avg_edge_eq N (m+4) (by omega) ⟨2,by omega⟩ ⟨0,by omega⟩ (by intro h; have hv := congrArg Fin.val h; simp at hv)
  rw [← h]
  congr 1
  funext x
  simp [coordA,disDraw,binEdge,absZ]

private theorem coordB_dis (N m : ℕ) :
    sharedMoment N (m+4) 0 coordB = oneMean N (m+4) := by
  rw [disMoment]
  have h := avg_edge_eq N (m+4) (by omega) ⟨3,by omega⟩ ⟨1,by omega⟩ (by intro h; have hv := congrArg Fin.val h; simp at hv)
  rw [← h]
  congr 1
  funext x
  simp [coordB,disDraw,binEdge,absZ]

theorem covariance_difference (N m : ℕ) :
    pathCov N (m+4) 0 1 - pathCov N (m+4) 0 2 =
       sharedMoment N (m+4) 1 edgeProduct - sharedMoment N (m+4) 0 edgeProduct := by
  rw [covariance_disjoint_walk, show pathCov N (m+4) 0 1 = sharedCov N (m+4) 1 from
       covariance_adjacent_walk N (m+1)]
  unfold sharedCov
  rw [coordA_dis,coordB_dis]
  have hA : sharedMoment N (m+4) 1 coordA = oneMean N (m+4) := coordA_adj N (m+1)
  have hB : sharedMoment N (m+4) 1 coordB = oneMean N (m+4) := coordB_adj N (m+1)
  rw [hA,hB]
  ring

end
end BanicEdges

namespace BanicEdges
open Finset OMA.MultinomialSharedSteps
open scoped BigOperators
noncomputable section

private theorem absZ_sq (j : ℤ) : (absZ j)^2 = (j:ℝ)^2 := by simp [absZ,sq_abs]

private theorem square_walk (p t : ℝ) (N:ℕ) (z : plane) :
    walk (disjoint p) (slope p) jump (fun w => coordA w ^2) t N z =
      coordA z ^2 + 2*p*N := by
  induction N generalizing z with
  | zero => simp [walk]
  | succ k ih =>
    rcases z with ⟨u,v⟩
    simp only [walk,step,ih]
    simp [jump,disjoint,OMA.MultinomialSharedSteps.slope,Fin.sum_univ_succ,coordA,absZ_sq]
    ring

theorem same_edge_second_moment (N m : ℕ) :
    avg (fun x : Fin N→Fin (m+3) => (binEdge N (m+3) 0 1 x)^2) =
      2*N/(m+3) := by
  have h := adjMoment N m (fun w => coordA w ^2)
  rw [sharedMoment, square_walk] at h
  rw [← symmEdge N (m+3) 1 0]
  have e : (fun x : Fin N→Fin (m+3) => (binEdge N (m+3) 1 0 x)^2) =
      (fun x => coordA (adjDraw x) ^ 2) := by funext x; simp [binEdge,adjDraw,coordA,absZ]
  rw [e, ← h]
  simp [coordA,absZ,div_eq_mul_inv]
  ring

theorem covariance_same_exact (N m : ℕ) :
    pathCov N (m+3) 0 0 = 2*N/(m+3) - (oneMean N (m+3))^2 := by
  unfold pathCov
  rw [cov_moment]
  simp only [←sq]
  rw [same_edge_second_moment]
  rfl

end
end BanicEdges

namespace BanicEdges
open OMA.MultinomialSharedSteps
noncomputable section

def lw (p : ℝ) (g : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0 => g
  | k+1 => fun z => (1-2*p)*lw p g k z + p*lw p g k (z+1) + p*lw p g k (z-1)

private theorem first_projection (p t : ℝ) (g : ℤ→ℝ) (N:ℕ) (z : plane) :
    walk (disjoint p) (OMA.MultinomialSharedSteps.slope p) jump (fun w => g w.1) t N z =
      lw p g N z.1 := by
  induction N generalizing z with
  | zero => rfl
  | succ N ih =>
    rcases z with ⟨u,v⟩
    simp only [walk,step,ih]
    simp [jump,disjoint,OMA.MultinomialSharedSteps.slope,Fin.sum_univ_succ,lw,sub_eq_add_neg]
    ring

private theorem coord_product (p : ℝ) (g : ℤ→ℝ) (k : ℕ) (z : ℤ) :
    lw p (fun i => (i:ℝ)*g i) (k+1) z =
      (z:ℝ)*lw p g (k+1) z + ((k+1:ℕ):ℝ)*p*(lw p g k (z+1)-lw p g k (z-1)) := by
  induction k generalizing z with
  | zero => simp [lw]; push_cast; ring
  | succ k ih =>
    conv_lhs => rw [lw]
    simp only [ih]
    simp [lw, sub_eq_add_neg, add_assoc]
    ring

private theorem diff_shift (p : ℝ) (g : ℤ→ℝ) (N : ℕ) (z : ℤ) :
    lw p g N (z+1) - lw p g N (z-1) = lw p (fun j => g (j+1)-g (j-1)) N z := by
  induction N generalizing z with
  | zero => rfl
  | succ N ih =>
    simp only [lw, ← ih]
    ring

private def signR (i : ℤ) : ℝ := if 0 < i then 1 else if i < 0 then -1 else 0

private theorem absZ_sign (i : ℤ) : (i:ℝ)*signR i = absZ i := by
  by_cases h : 0 < i
  · simp [signR,h,absZ,abs_of_pos h]
  · by_cases h' : i < 0
    · simp [signR,h,h',absZ,abs_of_neg h']
    · have : i=0 := by omega
      simp [this,absZ]

private def originWeights (j : ℤ) : ℝ := if j=0 then 2 else if j=1 ∨ j= -1 then 1 else 0

private theorem sign_diff (i : ℤ) : signR (i+1) - signR (i-1) = originWeights i := by
  simp only [signR,originWeights]
  split_ifs <;> norm_num <;> omega

private theorem exact_abs_mean (p : ℝ) (k:ℕ) :
    lw p absZ (k+1) 0 = ((k+1:ℕ):ℝ)*p*lw p originWeights k 0 := by
  have h := coord_product p signR k 0
  simp only [Int.cast_zero,zero_mul,zero_add, absZ_sign] at h
  have hdiff := diff_shift p signR k 0
  simp only [sign_diff, zero_add] at hdiff
  rw [hdiff] at h
  exact h

theorem original_mean_local (k m : ℕ) :
    oneMean (k+1) (m+3) = ((k+1:ℕ):ℝ) * ((m+3:ℕ):ℝ)⁻¹ *
      lw (((m+3:ℕ):ℝ)⁻¹) originWeights k 0 := by
  rw [← coordA_adj]
  unfold sharedMoment coordA
  rw [first_projection]
  exact exact_abs_mean _ k

end
end BanicEdges

namespace BanicEdges
noncomputable section

private def pt (h j : ℤ) : ℝ := if j=h then 1 else 0
def localMass (p : ℝ) (k : ℕ) (h : ℤ) : ℝ := lw p (pt h) k 0

private theorem combine_lw (p a b c : ℝ) (f g h : ℤ → ℝ) (N:ℕ) (z:ℤ) :
    lw p (fun j => a*f j+b*g j+c*h j) N z =
      a*lw p f N z + b*lw p g N z + c*lw p h N z := by
  induction N generalizing z with
  | zero => rfl
  | succ k ih => simp only [lw,ih]; ring

private theorem reflect_lw (p : ℝ) (f : ℤ → ℝ) (N:ℕ) (z:ℤ) :
    lw p (fun j => f (-j)) N z = lw p f N (-z) := by
  induction N generalizing z with
  | zero => rfl
  | succ k ih =>
    simp only [lw,ih]
    rw [show -(z+1)= -z-1 by omega,show -(z-1)= -z+1 by omega]
    ring

private theorem localMass_reflection (p : ℝ) (N:ℕ) (j:ℤ) :
    localMass p N (-j) = localMass p N j := by
  have r := reflect_lw p (pt j) N 0
  have e : (fun k => pt j (-k)) = pt (-j) := by
    funext k; simp [pt, neg_eq_iff_eq_neg]
  simpa [e,localMass] using r

private theorem split_origin (p : ℝ) (k : ℕ) :
    lw p originWeights k 0 = 2*(localMass p k 0+localMass p k 1) := by
  have e : originWeights = fun x => 2*pt 0 x + 1*pt 1 x + 1*pt (-1) x := by
    funext x; simp only [originWeights,pt]; split_ifs <;> norm_num <;> omega
  rw [e,combine_lw]
  change 2 * localMass p k 0 + 1 * localMass p k 1 + 1 * localMass p k (-1) = _
  rw [localMass_reflection p k 1]
  ring

theorem mean_two_local_masses (k m : ℕ) :
    let p := ((m+3:ℕ):ℝ)⁻¹
    oneMean (k+1) (m+3) = 2*((k+1:ℕ):ℝ)*p*(localMass p k 0 + localMass p k 1) := by
  dsimp only
  rw [original_mean_local,split_origin]
  ring

end
end BanicEdges

namespace BanicEdges
open MeasureTheory Real
noncomputable section

def fourierAvg (f : ℝ → ℝ) : ℝ := (∫ x in -Real.pi..Real.pi, f x) / (2*Real.pi)
def marginalSymbol (p x : ℝ) : ℝ := 1-2*p*(1-Real.cos x)
def marginalCoeff (p : ℝ) (N:ℕ) (q:ℤ) : ℝ :=
  fourierAvg (fun θ => Real.cos ((q:ℝ)*θ) * marginalSymbol p θ ^ N)

private theorem int_cos_zero (q : ℤ) (hq : q ≠ 0) :
    (∫ x in -Real.pi..Real.pi, Real.cos ((q:ℝ)*x)) = 0 := by
  cases q with
  | ofNat n =>
    cases n with
    | zero => contradiction
    | succ n => simpa using OMA.MultinomialDiscreteFourier.integral_cos_nat_succ n
  | negSucc n =>
    have eq (x : ℝ) : Real.cos (((Int.negSucc n : ℤ) : ℝ)*x) =
        Real.cos (((n+1:ℕ):ℝ)*x) := by
      rw [← Real.cos_neg (((n+1:ℕ):ℝ)*x)]
      congr 1
      simp [Int.negSucc_eq]
      ring
    simp_rw [eq]
    exact OMA.MultinomialDiscreteFourier.integral_cos_nat_succ n

private lemma coeff_zero (p : ℝ) (q : ℤ) : marginalCoeff p 0 q = if q=0 then 1 else 0 := by
  by_cases h : q=0
  · subst q
    simp [marginalCoeff,fourierAvg]
    field_simp
    ring
  · simp [marginalCoeff,fourierAvg,h,int_cos_zero q h]

private lemma fft_linear3 (a b c : ℝ) (f g h : ℝ→ℝ) (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) :
    fourierAvg (fun t => a*f t+b*g t+c*h t) =
      a*fourierAvg f + b*fourierAvg g + c*fourierAvg h := by
  let I (u : ℝ→ℝ) := IntervalIntegrable u volume (-Real.pi) Real.pi
  have ia : I (fun x => a*f x) := (hf.const_mul a).intervalIntegrable _ _
  have ib : I (fun x => b*g x) := (hg.const_mul b).intervalIntegrable _ _
  have ic : I (fun x => c*h x) := (hh.const_mul c).intervalIntegrable _ _
  unfold fourierAvg
  rw [intervalIntegral.integral_add (ia.add ib) ic,
      intervalIntegral.integral_add ia ib]
  simp only [intervalIntegral.integral_const_mul]
  ring

private theorem coeff_succ (p:ℝ) (N:ℕ) (q : ℤ) :
    marginalCoeff p (N+1) q =
      (1-2*p)*marginalCoeff p N q + p*marginalCoeff p N (q+1) +
      p*marginalCoeff p N (q-1) := by
  let F := fun (j : ℤ) (x : ℝ) => Real.cos ((j:ℝ)*x) * marginalSymbol p x ^ N
  have hc (j:ℤ) : Continuous (F j) := by dsimp [F,marginalSymbol]; fun_prop
  have addcos (x : ℝ) : Real.cos (((q+1:ℤ):ℝ)*x) + Real.cos (((q-1:ℤ):ℝ)*x) =
      2*Real.cos ((q:ℝ)*x)*Real.cos x := by
    push_cast
    rw [add_mul,sub_mul,one_mul,Real.cos_add,Real.cos_sub]
    ring
  change fourierAvg _ = (1-2*p)*fourierAvg (F q) + p*fourierAvg (F (q+1)) + p*fourierAvg (F (q-1))
  rw [←fft_linear3 _ _ _ _ _ _ (hc _) (hc _) (hc _)]
  congr 1
  funext x
  dsimp [F]
  rw [pow_succ]
  unfold marginalSymbol
  linear_combination -p * (1-2*p*(1-Real.cos x))^N * addcos x

private theorem lw_coeff (p : ℝ) (N:ℕ) (q z : ℤ) :
    lw p (pt q) N z = marginalCoeff p N (z-q) := by
  induction N generalizing z with
  | zero =>
    rw [coeff_zero]; simp [lw,pt,sub_eq_zero]
  | succ N ih =>
    rw [coeff_succ]
    simp only [lw,ih,show z+1-q=z-q+1 by omega,show z-1-q=z-q-1 by omega]

theorem localMass_fourier (p : ℝ) (N:ℕ) (q : ℤ) :
    localMass p N q = fourierAvg (fun θ =>
      Real.cos ((q:ℝ)*θ)*(1-2*p*(1-Real.cos θ))^N) := by
  unfold localMass
  rw [lw_coeff]
  simp [marginalCoeff,marginalSymbol,neg_mul]

theorem mean_finite_fourier (k m : ℕ) :
    let p := ((m+3:ℕ):ℝ)⁻¹
    oneMean (k+1) (m+3) = 2*((k+1:ℕ):ℝ)*p*
      (fourierAvg (fun θ => marginalSymbol p θ^k) +
       fourierAvg (fun θ => Real.cos θ * marginalSymbol p θ^k)) := by
  dsimp only
  rw [mean_two_local_masses]
  rw [localMass_fourier,localMass_fourier]
  simp [marginalSymbol]

end
end BanicEdges

namespace BanicEdges
open OMA.MultinomialSharedSteps
noncomputable section

end
end BanicEdges
end

section
noncomputable section
namespace OMA.FiniteOneEdge
open OMA.MultinomialSharedSteps

def R (p : ℝ) : ℕ → (ℤ→ℝ) → ℤ → ℝ
  | 0,f,x => f x
  | m+1,f,x => (1-2*p)*R p m f x+p*R p m f (x+1)+p*R p m f (x-1)

lemma R_succ (p:ℝ) (m:ℕ) (f:ℤ→ℝ) (x:ℤ) : R p (m+1) f x =
    (1-2*p)*R p m f x+p*R p m f (x+1)+p*R p m f (x-1) := rfl

lemma linear_comb (p c d : ℝ) (m : ℕ) (f g : ℤ→ℝ) (x : ℤ) :
    R p m (fun z=>c*f z+d*g z) x = c*R p m f x+d*R p m g x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp only [R,ih];ring

lemma shift (p : ℝ) (m : ℕ) (f : ℤ→ℝ) (a x : ℤ) :
    R p m (fun z=>f (z+a)) x = R p m f (x+a) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [R,ih]
    rw [show x+1+a=x+a+1 by omega,show x-1+a=x+a-1 by omega]

lemma reflect (p : ℝ) (m : ℕ) (f : ℤ→ℝ) (x : ℤ) :
    R p m (fun z=>f (-z)) x = R p m f (-x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [R,ih]
    rw [show -(x+1)= -x-1 by omega,show -(x-1)= -x+1 by omega];ring

def delta (f : ℤ→ℝ) (z : ℤ) := f (z+1)-f (z-1)

lemma jump_derivative (p : ℝ) (m : ℕ) (f : ℤ→ℝ) (x : ℤ) :
    R p m (delta f) x = R p m f (x+1)-R p m f (x-1) := by
  have l := linear_comb p 1 (-1) m (fun z=>f (z+1)) (fun z=>f (z+(-1))) x
  unfold delta
  simpa only [shift,mul_one,one_mul,neg_one_mul,sub_eq_add_neg] using l

lemma stein (p : ℝ) (m : ℕ) (f : ℤ→ℝ) (x : ℤ) :
    R p (m+1) (fun z=>(z:ℝ)*f z) x =
      (x:ℝ)*R p (m+1) f x+((m+1:ℕ):ℝ)*p*R p m (delta f) x := by
  induction m generalizing x with
  | zero => simp [R,delta] <;> ring
  | succ m ih =>
    rw [R_succ p (m+1) (fun z=>(z:ℝ)*f z) x,ih,ih,ih,R_succ p (m+1) f x]
    have hd := jump_derivative p (m+1) f x
    rw [R_succ p m (delta f) x] at hd ⊢
    push_cast
    linear_combination -p*hd

def sg (x : ℤ) : ℝ := if 0 < x then 1 else if x<0 then -1 else 0

def atom (j x : ℤ) : ℝ := if x=j then 1 else 0

lemma point_sign (x : ℤ) : absZ x = (x:ℝ)*sg x := by
  unfold absZ sg
  split_ifs with h k
  · simp [abs_of_pos h]
  · simp [abs_of_neg k]
  · have : x=0 := by omega
    simp [this]

lemma point_delta (x : ℤ) :
    delta sg x = 2*atom 0 x + (atom 1 x + atom (-1) x) := by
  unfold delta sg atom
  split_ifs <;> first | norm_num; done | exfalso;omega

theorem finite_abs_mean (p : ℝ) (m : ℕ) :
    R p (m+1) absZ 0 =
      2*((m+1:ℕ):ℝ)*p*(R p m (atom 0) 0 + R p m (atom 1) 0) := by
  have hsg : absZ = fun x:ℤ=>(x:ℝ)*sg x := funext point_sign
  rw [hsg,stein]
  have hs : delta sg = fun x=>2*atom 0 x+1*(1*atom 1 x+1*atom (-1) x) := by
    funext x;simp [point_delta]
  rw [hs,linear_comb,linear_comb]
  have hs' : atom (-1) = fun x => atom 1 (-x) := by
    funext x;unfold atom;by_cases hx : x=(-1) <;> simp [hx,show -x=1 ↔ x=(-1) by omega]
  rw [hs',reflect,neg_zero]
  push_cast;ring

lemma finite_second (p : ℝ) (m : ℕ) (x : ℤ) :
    R p m (fun z => (z:ℝ)^2) x = (x:ℝ)^2+2*(m:ℝ)*p := by
  induction m generalizing x with
  | zero => simp [R]
  | succ m ih => simp [R,ih];ring

end OMA.FiniteOneEdge
end
end

section
noncomputable section
namespace OMA.FiniteOneEdge
open MeasureTheory Real Set
open scoped Interval

def symbol (p u : ℝ) := 1-2*p*(1-cos u)

def wave (j z : ℤ) (u:ℝ) := cos (((z-j:ℤ):ℝ)*u)

lemma wave_step (p : ℝ) (j z : ℤ) (u : ℝ) :
    wave j z u*symbol p u = (1-2*p)*wave j z u+p*wave j (z+1) u+p*wave j (z-1) u := by
  unfold wave symbol
  have ep : ((z+1-j:ℤ):ℝ)*u = ((z-j:ℤ):ℝ)*u+u := by push_cast;ring
  have em : ((z-1-j:ℤ):ℝ)*u = ((z-j:ℤ):ℝ)*u-u := by push_cast;ring
  rw [ep,em,Real.cos_add,Real.cos_sub];ring

theorem mass_inversion (p : ℝ) (m : ℕ) (j z : ℤ) :
    (∫ x in -π..π, wave j z x * symbol p x^m) = (2*π)*(R p m (atom j) z) := by
  induction m generalizing z with
  | zero =>
    simp only [pow_zero,mul_one]
    unfold wave
    rw [SkellamEdge.avg_orthogonal]
    by_cases h : z=j <;> simp [R,atom,h,sub_eq_zero]
  | succ m ih =>
    let f := fun z x => wave j z x*symbol p x^m
    have he (x : ℝ) : wave j z x*symbol p x^(m+1) =
        (1-2*p)*f z x+p*f (z+1) x+p*f (z-1) x := by
      dsimp [f]
      calc
        _ = ((wave j z x)*(symbol p x))*symbol p x^m := by ring
        _ = _ := by rw [wave_step];ring
    have hi (q : ℤ) : IntervalIntegrable (f q) volume (-π) π := by
      apply Continuous.intervalIntegrable
      unfold f wave symbol;fun_prop
    simp_rw [he]
    rw [intervalIntegral.integral_add (((hi z).const_mul _).add ((hi _).const_mul _)) ((hi _).const_mul _),
      intervalIntegral.integral_add ((hi _).const_mul _) ((hi _).const_mul _)]
    simp only [intervalIntegral.integral_const_mul]
    dsimp only [f]
    rw [ih,ih,ih,R];ring

theorem finite_local (p : ℝ) (m : ℕ) (j : ℤ) :
    R p m (atom j) 0 = SkellamEdge.avg (fun x=>cos ((j:ℝ)*x)*symbol p x^m) := by
  unfold SkellamEdge.avg
  have hh := mass_inversion p m j 0
  simpa only [wave,zero_sub,Int.cast_neg,neg_mul,cos_neg] using
    (eq_div_iff (show 2*π≠0 by positivity)).2 (by simpa only [mul_comm (2*π)] using hh.symm :
      R p m (atom j) 0 * (2*π) = ∫ x in -π..π,wave j 0 x*symbol p x^m)
end OMA.FiniteOneEdge
end
end

section
namespace OMA.SkellamEdge

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ProbabilityTheory
open OccupancyScores
open OccupancyAbsoluteMoment

noncomputable def centered (r : ℝ≥0) (n : ℕ) := (n:ℝ)-(r:ℝ)

lemma poisson_nat_integral (r : ℝ≥0) : (∫ n : ℕ, (n:ℝ) ∂poissonMeasure r) = r := by
  rw [integral_poissonMeasure]
  simpa only [OccupancyAbsoluteMoment.mass,poissonMeasure_real_singleton,smul_eq_mul,mul_comm] using (first_moment r).tsum_eq

lemma centered_int (r : ℝ≥0) : Integrable (centered r) (poissonMeasure r) := (nat_integrable r).sub (integrable_const _)
lemma centered_zero (r : ℝ≥0) : (∫ n, centered r n ∂poissonMeasure r) = 0 := by
  unfold centered
  rw [integral_sub (nat_integrable r) (integrable_const _),poisson_nat_integral,integral_const]
  simp

lemma centered_sq_int (r : ℝ≥0) : Integrable (fun n => (centered r n)^2) (poissonMeasure r) := by
  apply integrable_poissonMeasure_iff.mpr
  simpa only [centered, Real.norm_eq_abs, abs_sq,poissonMeasure_real_singleton] using (poisson_centered_second_moment r).summable

lemma centered_sq_integral (r : ℝ≥0) : (∫ n, (centered r n)^2 ∂poissonMeasure r) = r := by
  rw [integral_poissonMeasure]
  simpa only [centered, smul_eq_mul,poissonMeasure_real_singleton] using (poisson_centered_second_moment r).tsum_eq

lemma sq_decomp (r : ℝ≥0) (a : ℕ × ℕ) : |(a.1:ℝ)-(a.2:ℝ)|^2 =
    ((centered r a.1)^2 + (centered r a.2)^2)-2*(centered r a.1 * centered r a.2) := by
  rw [sq_abs];unfold centered;ring

lemma skellam_sq_int (r : ℝ≥0) : Integrable (fun a : ℕ × ℕ => |(a.1:ℝ)-(a.2:ℝ)|^2) (pairLaw r) := by
  simp_rw [sq_decomp r]
  exact (((centered_sq_int r).comp_fst (poissonMeasure r)).add ((centered_sq_int r).comp_snd (poissonMeasure r))).sub (((centered_int r).mul_prod (centered_int r)).const_mul 2)

theorem skellam_abs_second (r : ℝ≥0) :
    (∫ a : ℕ × ℕ, |(a.1:ℝ)-(a.2:ℝ)|^2 ∂pairLaw r) = 2*r := by
  have hL := (centered_sq_int r).comp_fst (poissonMeasure r)
  have hR := (centered_sq_int r).comp_snd (poissonMeasure r)
  have hLR := (centered_int r).mul_prod (centered_int r)
  simp_rw [sq_decomp r]
  unfold pairLaw
  have hab : Integrable (fun a : ℕ × ℕ => (centered r a.1)^2+(centered r a.2)^2) ((poissonMeasure r).prod (poissonMeasure r)) := hL.add hR
  rw [integral_sub hab (hLR.const_mul 2),integral_add hL hR,integral_const_mul,integral_prod_mul (centered r) (centered r),centered_zero]
  rw [integral_prod _ hL, integral_prod_symm _ hR]
  simp only [integral_const,probReal_univ,one_smul,zero_mul,mul_zero,sub_zero]
  rw [centered_sq_integral]
  ring

theorem skellam_abs_variance (r : ℝ≥0) :
    variance (fun a : ℕ × ℕ => |(a.1:ℝ)-(a.2:ℝ)|) (pairLaw r) = 2*r-(2*(r:ℝ)*w r)^2 := by
  have hi := (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr (skellam_sq_int r)
  rw [variance_eq_sub hi]
  simp only [Pi.pow_apply]
  rw [skellam_abs_second,skellam_abs_mean]

end OMA.SkellamEdge
end

section
noncomputable section
namespace OMA.FiniteOneEdge
open Real MeasureTheory ProbabilityTheory

theorem squared_means_compare {N t a b C H : ℝ} (hN : 1 ≤ N) (ht : 0 < t)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hnear : |a-b| ≤ C/(N*sqrt t)) (hbulk : |b| ≤ H/sqrt t) :
    |(2*t-(2*t*a)^2)-(2*t-(2*t*b)^2)| ≤
      4*C*(2*H+C)*t/N := by
  let u := sqrt t
  have hu : 0 < u := sqrt_pos.2 ht
  have hu2 : u^2 = t := sq_sqrt ht.le
  have hN0 : 0 < N := by linarith
  have hab : |a-b| ≤ C/u := le_trans hnear (div_le_div_of_nonneg_left hC hu (by nlinarith))
  have ha := (abs_sub_le _ _ _ : |a - 0| ≤ |a-b|+|b-0|)
  simp only [sub_zero] at ha
  have hadd : |a+b| ≤ (2*H+C)/u := calc
    _ ≤ |a|+|b| := abs_add_le _ _
    _ ≤ _ := by linarith only [ha,hbulk,hab,show (2*H+C)/u=H/u+H/u+C/u by ring]
  have bound := mul_le_mul hnear hadd (abs_nonneg _) (by positivity)
  have hd : |(2*t-(2*t*a)^2)-(2*t-(2*t*b)^2)| = 4*t^2*(|a-b| * |a+b|) := by
    rw [show (2*t-(2*t*a)^2)-(2*t-(2*t*b)^2) = -(4*t^2*((a-b)*(a+b))) by ring,
      abs_neg,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*t^2),abs_mul]
  rw [hd]
  calc
    _ ≤ 4*t^2*((C/(N*u))*((2*H+C)/u)) := mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by rw [←hu2]; field_simp <;> ring

def finiteVar (p : ℝ) (m : ℕ) :=
  R p (m+1) (fun z=>(z:ℝ)^2) 0 - (R p (m+1) OMA.MultinomialSharedSteps.absZ 0)^2

lemma finite_variance_identity (p : ℝ) (m : ℕ) :
    finiteVar p m = 2*((m+1:ℕ):ℝ)*p -
      (2*((m+1:ℕ):ℝ)*p*(R p m (atom 0) 0 + R p m (atom 1) 0))^2 := by
  simp [finiteVar,finite_second,finite_abs_mean]

end OMA.FiniteOneEdge
end
end

section
namespace BanicFourier
open MeasureTheory Set Real
noncomputable section

theorem absorb_quadratic (a w : ℝ) (ha : 0 < a) (hw : 0 ≤ w) :
    exp (-2*a*w) * ((9*w)^2 + 4*(9*w)) ≤ (162/a^2+36/a) * exp (-a*w) := by
  have h₁ := Real.pow_div_factorial_le_exp (a*w) (mul_nonneg ha.le hw) 1
  have h₂ := Real.pow_div_factorial_le_exp (a*w) (mul_nonneg ha.le hw) 2
  norm_num at h₁ h₂
  have hw1 : w ≤ exp (a*w)/a := (le_div_iff₀ ha).2 (by linarith)
  have hw2 : w^2 ≤ (2*exp (a*w))/a^2 := (le_div_iff₀ (sq_pos_of_pos ha)).2 (by nlinarith)
  have hpoly : (9*w)^2+4*(9*w) ≤ (162/a^2+36/a)*exp (a*w) := by
    calc
      _ = 81*w^2+36*w := by ring
      _ ≤ 81*((2*exp (a*w))/a^2) + 36*(exp (a*w)/a) := by linarith only [hw1,hw2]
      _ = _ := by ring
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hpoly (exp_nonneg _)
    _ = (162/a^2+36/a)*(exp (-2*a*w)*exp (a*w)) := by ring
    _ = _ := by rw [← exp_add]; congr 2; ring

theorem fiveJump_integrated_compare {N n k : ℕ} (hN : 6 ≤ N) (hn : 16 ≤ n)
    (hk : k ≤ 2) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (q : ℝ × ℝ → ℂ) (hq : ∀ p, ‖q p‖ ≤ 1) :
    let density := (N:ℝ)/n
    let a : ℝ := 1/(4*Real.pi^2)
    let B := (Icc (-Real.pi) Real.pi) ×ˢ (Icc (-Real.pi) Real.pi)
    let z := fun p : ℝ × ℝ => fiveJumpSymbol s p.1 p.2 / (n:ℂ)
    ‖∫ p in B, q p * ((1+z p)^(N-k) - Complex.exp ((N:ℂ)*z p))‖ ≤
        ((162/a^2+36/a)*Real.pi/a)/(N*density) := by
  let L : ℝ := (N:ℝ)/n
  let a : ℝ := 1/(4*Real.pi^2)
  let B := (Icc (-Real.pi) Real.pi) ×ˢ (Icc (-Real.pi) Real.pi)
  let z := fun p : ℝ × ℝ => fiveJumpSymbol s p.1 p.2/(n:ℂ)
  let E := fun p : ℝ × ℝ => q p*((1+z p)^(N-k)-Complex.exp ((N:ℂ)*z p))
  let C : ℝ := (162/a^2+36/a)/N
  have hpN : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hpn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ha : 0 < a := by dsimp [a]; positivity
  have hL : 0 < L := div_pos hpN hpn
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let g := fun x : ℝ => exp (-(a*L)*x^2)
  have hg : Integrable g := integrable_exp_neg_mul_sq (mul_pos ha hL)
  have hg2 : Integrable (fun p : ℝ × ℝ => C*(g p.1*g p.2)) :=
    (hg.mul_prod hg).const_mul C
  have hpoint (p : ℝ × ℝ) (hp : p∈B) : ‖E p‖ ≤ C*(g p.1*g p.2) := by
    have hu : |p.1| ≤ Real.pi := abs_le.mpr hp.1
    have hv : |p.2| ≤ Real.pi := abs_le.mpr hp.2
    let W := L*(p.1^2 + p.2^2)
    have hW : 0 ≤ W := mul_nonneg hL.le (by positivity)
    have hraw := fiveJump_characteristic_compare hN hn hk s p.1 p.2 hs0 hs1 hu hv
    have hc : -(2/Real.pi^2)*W/4 = -2*a*W := by dsimp [a]; ring
    change _ ≤ exp (-(2/Real.pi^2)*W/4) / N * ((9*W)^2+4*(9*W)) at hraw
    rw [hc] at hraw
    calc
      ‖E p‖ ≤ ‖(1+z p)^(N-k)-Complex.exp ((N:ℂ)*z p)‖ := by
          dsimp [E]
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hq _)
      _ ≤ _ := hraw
      _ = (exp (-2*a*W)*((9*W)^2+4*(9*W))) / N := by ring
      _ ≤ ((162/a^2+36/a)*exp (-a*W))/N :=
        div_le_div_of_nonneg_right (absorb_quadratic _ _ ha hW) hpN.le
      _ = C*(g p.1*g p.2) := by
        dsimp [C,g]
        rw [← exp_add]
        have he : -a*W = -(a*L)*p.1^2 + -(a*L)*p.2^2 := by dsimp [W]; ring
        rw [he]; ring
  change ‖∫ p in B, E p‖ ≤ _
  have hm : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  calc
    _ ≤ ∫ p in B, C*(g p.1*g p.2) := norm_integral_le_of_norm_le hg2.integrableOn
        ((ae_restrict_iff' hm).mpr (Filter.Eventually.of_forall hpoint))
    _ ≤ ∫ p : ℝ × ℝ, C*(g p.1*g p.2) := setIntegral_le_integral hg2
        (Filter.Eventually.of_forall (fun p => mul_nonneg hC (mul_nonneg (exp_nonneg _) (exp_nonneg _))))
    _ = C*((∫ x : ℝ, g x)*(∫ x : ℝ, g x)) := by
      rw [integral_const_mul]
      rw [Measure.volume_eq_prod]
      rw [integral_prod_mul]
    _ = _ := by
      dsimp only [g]
      rw [integral_gaussian, ← sq, Real.sq_sqrt (by positivity)]
      change ((162/a^2+36/a)/N)*(Real.pi/(a*L)) = ((162/a^2+36/a)*Real.pi/a)/(N*L)
      ring
end
end BanicFourier
end

section
namespace OMA.SkellamEdge
open MeasureTheory Real Set
open scoped Interval

noncomputable def damp : ℝ := 1/(4*Real.pi^2)
lemma damp_pos : 0 < damp := by unfold damp;positivity
noncomputable def normalC : ℝ := Real.sqrt (Real.pi/damp)/(2*Real.pi)
noncomputable def compareC : ℝ := (162/damp^2 + 36/damp)*normalC
noncomputable def binChar (N n k : ℕ) (x : ℝ) : ℝ := (1 - 2/(n:ℝ)*(1-Real.cos x))^(N-k)

lemma symbol_section (x : ℝ) : BanicFourier.fiveJumpSymbol 0 x 0 = ((-2*(1-Real.cos x):ℝ):ℂ) := by
  change (∑ i : Fin 5, ((![1-(0:ℝ),1-0,1,1,0] i:ℝ):ℂ) * (Complex.exp (((![x,0,-x,-(0:ℝ),x+0] i : ℝ):ℂ)*Complex.I)-1)) = _
  simp only [Fin.sum_univ_succ, Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_fin_one,Fin.sum_univ_zero]
  simp only [Complex.exp_ofReal_mul_I, Real.sin_neg,Real.cos_neg,Real.cos_zero,Real.sin_zero]
  push_cast
  ring

lemma characteristic_error {N n k : ℕ} (hN : 6 ≤ N) (hn : 16 ≤ n) (hk : k ≤ 2)
    (x : ℝ) (hx : |x| ≤ Real.pi) :
    |binChar N n k x-phi ((N:ℝ)/n) x| ≤
    ((162/damp^2 + 36/damp)/N)*Real.exp (-(damp*((N:ℝ)/n))*x^2) := by
  let L := (N:ℝ)/n
  let d := -2*(1-Real.cos x)/(n:ℝ)
  let W := L*x^2
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hnp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL : 0 < L := div_pos hNp hnp
  have hW : 0 ≤ W := mul_nonneg hL.le (sq_nonneg _)
  have raw := BanicFourier.fiveJump_characteristic_compare hN hn hk 0 x 0 (by norm_num) (by norm_num) hx (by simpa using Real.pi_pos.le)
  change ‖(1 + BanicFourier.fiveJumpSymbol 0 x 0/(n:ℂ))^(N-k) -
      Complex.exp ((N:ℂ)*(BanicFourier.fiveJumpSymbol 0 x 0/(n:ℂ)))‖ ≤ _ at raw
  rw [symbol_section,←Complex.ofReal_natCast n,←Complex.ofReal_div] at raw
  have hd : ((-2*(1-Real.cos x))/(n:ℝ)) = d := rfl
  rw [hd] at raw
  have h1 : (1:ℂ)+(d:ℂ) = ((1+d:ℝ):ℂ) := by push_cast;rfl
  have h2 : Complex.exp ((N:ℂ)*(d:ℂ)) = ((phi L x:ℝ):ℂ) := by
    rw [phi,Complex.ofReal_exp]
    congr 1;dsimp [d,L];push_cast;ring
  rw [h1,←Complex.ofReal_pow,h2,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at raw
  have he : 1+d = 1 - 2/(n:ℝ)*(1-Real.cos x) := by dsimp [d];ring
  rw [he] at raw
  have hraw : |binChar N n k x-phi L x| ≤ Real.exp (-(2/Real.pi^2)*W/4)/N*((9*W)^2+4*(9*W)) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), add_zero,binChar,L,W] using raw
  have ha : -(2/Real.pi^2)*W/4 = -2*damp*W := by unfold damp;ring
  rw [ha] at hraw
  refine hraw.trans ?_
  calc
    _ = (Real.exp (-2*damp*W)*((9*W)^2+4*(9*W)))/N := by ring
    _ ≤ ((162/damp^2+36/damp)*Real.exp (-damp*W))/N :=
      div_le_div_of_nonneg_right (BanicFourier.absorb_quadratic _ _ damp_pos hW) hNp.le
    _ = _ := by dsimp [W,L];ring_nf

lemma phi_decay {t : ℝ} (ht : 0 ≤ t) (x : ℝ) (hx : |x| ≤ Real.pi) :
    phi t x ≤ Real.exp (-(damp*t)*x^2) := by
  apply Real.exp_le_exp.mpr
  have h := Real.cos_le_one_sub_mul_cos_sq hx
  have hd : damp ≤ 4/Real.pi^2 := by unfold damp;field_simp; nlinarith [Real.pi_pos]
  calc
    -2*t*(1-Real.cos x) ≤ -2*t*((2/Real.pi^2)*x^2) := mul_le_mul_of_nonpos_left (by linarith) (by linarith)
    _ = -(4/Real.pi^2)*(t*x^2) := by ring
    _ ≤ -damp*(t*x^2) := mul_le_mul_of_nonneg_right (neg_le_neg hd) (mul_nonneg ht (sq_nonneg _))
    _ = _ := by ring

lemma gaussian_avg_bound {t C : ℝ} (ht : 0 < t) (hC : 0 ≤ C) (f : ℝ → ℝ)
    (h : ∀ x, |x| ≤ Real.pi → |f x| ≤ C*Real.exp (-(damp*t)*x^2)) :
    |avg f| ≤ C*normalC/Real.sqrt t := by
  let g (x : ℝ) := Real.exp (-(damp*t)*x^2)
  have hi : Integrable g := integrable_exp_neg_mul_sq (mul_pos damp_pos ht)
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hI (x : ℝ) (hx : x ∈ Ioc (-Real.pi) Real.pi) : ‖f x‖ ≤ C*g x := h x (abs_le.mpr ⟨hx.1.le,hx.2⟩)
  have bound : |(∫ x : ℝ in -Real.pi..Real.pi,f x)| ≤ C*Real.sqrt (Real.pi/(damp*t)) := by
    rw [intervalIntegral.integral_of_le hpi]
    calc
      _ ≤ ∫ x in Ioc (-Real.pi) Real.pi,C*g x := norm_integral_le_of_norm_le (hi.const_mul C).integrableOn ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hI))
      _ ≤ ∫ x, C*g x := setIntegral_le_integral (hi.const_mul C) (Filter.Eventually.of_forall fun x => mul_nonneg hC (Real.exp_pos _).le)
      _ = _ := by rw [integral_const_mul];unfold g;rw [integral_gaussian]
  unfold avg normalC
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<2*Real.pi)]
  refine (div_le_div_of_nonneg_right bound (by positivity)).trans_eq ?_
  rw [show Real.pi/(damp*t) = (Real.pi/damp)/t by ring, Real.sqrt_div (div_nonneg Real.pi_pos.le damp_pos.le)]
  ring

theorem oneDim_integrated_compare {N n k : ℕ} (hN : 6 ≤ N) (hn : 16 ≤ n) (hk : k ≤ 2) (j : ℤ) :
    |avg (fun x => Real.cos ((j:ℝ)*x)*binChar N n k x) -
      avg (fun x => Real.cos ((j:ℝ)*x)*phi ((N:ℝ)/n) x)| ≤ compareC/((N:ℝ)*Real.sqrt ((N:ℝ)/n)) := by
  let L := (N:ℝ)/n
  let c (x : ℝ) := Real.cos ((j:ℝ)*x)
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hnp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL : 0 < L := div_pos hNp hnp
  have hC : 0 ≤ (162/damp^2+36/damp)/(N:ℝ) := by have := damp_pos;positivity
  have hh := gaussian_avg_bound hL hC (fun x => c x * (binChar N n k x - phi L x))
    (fun x hx => by rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)).trans (characteristic_error hN hn hk x hx))
  have cf : Continuous (fun x => c x * binChar N n k x) := by unfold c binChar;fun_prop
  have cg : Continuous (fun x => c x * phi L x) := by unfold c phi;fun_prop
  have he : avg (fun x => c x * (binChar N n k x - phi L x)) = avg (fun x => c x*binChar N n k x) - avg (fun x => c x*phi L x) := by
    unfold avg;simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _)]
    ring
  rw [he] at hh
  convert! hh using 1
  unfold compareC;ring

theorem oneDim_poisson_mass_bound {t : ℝ} (ht : 0 < t) (j : ℤ) :
    |avg (fun x => Real.cos ((j:ℝ)*x) * phi t x)| ≤ normalC/Real.sqrt t := by
  have hh := gaussian_avg_bound ht (by norm_num : (0:ℝ) ≤ 1) (fun x => Real.cos ((j:ℝ)*x)*phi t x)
    (fun x hx => by rw [abs_mul,abs_of_pos (show 0 < phi t x from Real.exp_pos _)];exact (mul_le_of_le_one_left (show 0 ≤ phi t x from (Real.exp_pos _).le) (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)).trans (by simpa only [one_mul] using phi_decay ht.le x hx))
  simpa only [one_mul] using hh

end OMA.SkellamEdge
end

section
noncomputable section
namespace OMA.FiniteOneEdge
open MeasureTheory ProbabilityTheory Real
open scoped NNReal

lemma normalized_local {N n k : ℕ} (hN : 6 ≤ N) (hn : 16 ≤ n) (hk : k ≤ 2) (j : ℤ) :
    |R (1/(n:ℝ)) (N-k) (atom j) 0 -
        SkellamEdge.avg (fun x=>cos ((j:ℝ)*x)*SkellamEdge.phi ((N:ℝ)/n) x)| ≤
      SkellamEdge.compareC/((N:ℝ)*sqrt ((N:ℝ)/n)) := by
  rw [finite_local]
  have he (x : ℝ) : symbol (1/(n:ℝ)) x^(N-k) = SkellamEdge.binChar N n k x := by
    unfold symbol SkellamEdge.binChar;congr 1;ring
  simpa only [he] using SkellamEdge.oneDim_integrated_compare hN hn hk j

def edgeErrorC := 4*(2*SkellamEdge.compareC)*(2*(2*SkellamEdge.normalC)+2*SkellamEdge.compareC)

theorem actual_single_edge_variance {m n : ℕ} (hm : 6 ≤ m+1) (hn : 16 ≤ n) :
    let t : ℝ≥0 := ((m+1:ℕ):ℝ≥0)/n
    |finiteVar (1/(n:ℝ)) m -
      variance (fun a : ℕ×ℕ => |(a.1:ℝ)-a.2|) (SkellamEdge.pairLaw t)| ≤ edgeErrorC/n := by
  let N := m+1
  let L := (N:ℝ)/n
  let t : ℝ≥0 := (N:ℝ≥0)/n
  have hc : 0 ≤ SkellamEdge.compareC := by
    unfold SkellamEdge.compareC SkellamEdge.normalC
    have := SkellamEdge.damp_pos;positivity
  have hH : 0 ≤ SkellamEdge.normalC := by
    unfold SkellamEdge.normalC;positivity
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN' : (0:ℝ) < N := by exact_mod_cast (by dsimp [N]; omega : 0 < N)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by dsimp [N]; omega : 1 ≤ N)
  have hL : 0 < L := div_pos hN' hn'
  have hcast : (t:ℝ) = L := by rfl
  have h0 := normalized_local hm hn (k:=1) (by omega) 0
  have h1 := normalized_local hm hn (k:=1) (by omega) 1
  have g0 := SkellamEdge.oneDim_poisson_mass_bound hL 0
  have g1 := SkellamEdge.oneDim_poisson_mass_bound hL 1
  simp only [Nat.add_sub_cancel,Int.cast_zero,Int.cast_one,zero_mul,cos_zero,one_mul] at h0 h1 g0 g1
  let A := R (1/(n:ℝ)) m (atom 0) 0+R (1/(n:ℝ)) m (atom 1) 0
  let B := SkellamEdge.w L
  have H : |A - B| ≤ (2*SkellamEdge.compareC)/((N:ℝ)*sqrt L) := by
    have hh := abs_add_le (R (1/(n:ℝ)) m (atom 0) 0-SkellamEdge.p0 L)
      (R (1/(n:ℝ)) m (atom 1) 0-SkellamEdge.p1 L)
    dsimp [A,B,SkellamEdge.w]
    rw [show ∀ a b c d:ℝ, a+b-(c+d)=(a-c)+(b-d) from fun x y z w => by ring]
    change |R _ _ _ _-SkellamEdge.p0 L| ≤ SkellamEdge.compareC/((N:ℝ)*sqrt L) at h0
    change |R _ _ _ _-SkellamEdge.p1 L| ≤ SkellamEdge.compareC/((N:ℝ)*sqrt L) at h1
    linarith only [hh,h0,h1,show (2*SkellamEdge.compareC)/((N:ℝ)*sqrt L) =
      SkellamEdge.compareC/((N:ℝ)*sqrt L)+SkellamEdge.compareC/((N:ℝ)*sqrt L) by ring]
  have J : |B| ≤ (2*SkellamEdge.normalC)/sqrt L := by
    change |SkellamEdge.p0 L| ≤ _ at g0
    change |SkellamEdge.p1 L| ≤ _ at g1
    dsimp [B,SkellamEdge.w]
    linarith only [abs_add_le (SkellamEdge.p0 L) (SkellamEdge.p1 L),g0,g1,
      show 2*SkellamEdge.normalC/sqrt L=SkellamEdge.normalC/sqrt L+SkellamEdge.normalC/sqrt L by ring]
  have hs := squared_means_compare hN1 hL (mul_nonneg (by norm_num) hc) (mul_nonneg (by norm_num) hH) H J
  change |finiteVar _ m-variance _ (SkellamEdge.pairLaw t)| ≤ _
  rw [finite_variance_identity,SkellamEdge.skellam_abs_variance,hcast]
  have e : 2*((m+1:ℕ):ℝ)*(1/(n:ℝ)) = 2*L := by dsimp [L,N];ring
  rw [e]
  change |(2*L-(2*L*A)^2)-(2*L-(2*L*B)^2)| ≤ _
  apply hs.trans_eq
  dsimp [L,edgeErrorC];field_simp

end OMA.FiniteOneEdge
end
end

section
namespace BanicFourier
open MeasureTheory ProbabilityTheory Set OMA.MultinomialSharedSteps OMA.PoissonEdgeMix
open scoped NNReal BigOperators
noncomputable section

theorem continuous_fiveJumpSymbol (s : ℝ) :
    Continuous (fun p : ℝ×ℝ => fiveJumpSymbol s p.1 p.2) := by
  have h := (continuous_walkSymbol
    (fun i => disjoint 1 i + s * OMA.MultinomialSharedSteps.slope 1 i) jump).sub
    (continuous_const (y := (1:ℂ)))
  convert h using 1
  funext p
  have hh := interpolated_symbol 1 s p.1 p.2
  simp at hh
  change _ = walkSymbol _ _ p - 1
  rw [show walkSymbol (fun i => disjoint 1 i + s * OMA.MultinomialSharedSteps.slope 1 i) jump p =
      1+fiveJumpSymbol s p.1 p.2 from hh]
  ring

theorem finite_walk_inversion (n : ℕ) (m : ℕ) (s : ℝ) (j : ℤ) :
    ∫ p in square, latticeChar (-(j,j)) p *
        (1+fiveJumpSymbol s p.1 p.2 / (n:ℂ))^m =
      (2*Real.pi:ℂ)^2 * (walk (disjoint (1/(n:ℝ)))
        (OMA.MultinomialSharedSteps.slope (1/(n:ℝ))) jump (hit j) s m (0,0) : ℝ) := by
  have h := walk_integral_law (disjoint (1/(n:ℝ)))
    (OMA.MultinomialSharedSteps.slope (1/(n:ℝ))) jump s (j,j) 0 m
  have hk : (fun v : ℤ × ℤ => if v=(j,j) then (1:ℝ) else 0) = hit j := by
    funext v; simp [hit,Prod.ext_iff]
  rw [hk,zero_sub,show (0:ℤ×ℤ)=(0,0) from rfl] at h
  convert h using 2
  funext p
  have hh := interpolated_symbol (1/(n:ℝ)) s p.1 p.2
  change _ = _ * (walkSymbol _ _ (p.1,p.2))^m
  rw [hh]
  push_cast
  rw [div_eq_inv_mul,one_div]

def localErrorConstant : ℝ :=
  let a : ℝ := 1/(4*Real.pi^2)
  ((162/a^2+36/a)*Real.pi/a)/(2*Real.pi)^2

def poissonizedIntensity (N n : ℕ) : ℝ≥0 :=
  4*((N:ℝ≥0)/n)

theorem actual_local_mass_compare {N n k : ℕ} (hN : 6 ≤ N) (hn : 16 ≤ n)
    (hk : k ≤ 2) {s : ℝ} (hs : s ∈ Icc 0 1) (j : ℤ) :
    |walk (disjoint (1/(n:ℝ))) (OMA.MultinomialSharedSteps.slope (1/(n:ℝ)))
      jump (hit j) s (N-k) (0,0) - poissonHit (poissonizedIntensity N n) s j| ≤
      localErrorConstant / ((N:ℝ)*((N:ℝ)/n)) := by
  let χ := latticeChar (-(j,j))
  let z := fun p : ℝ×ℝ => fiveJumpSymbol s p.1 p.2 / (n:ℂ)
  let F := fun p : ℝ×ℝ => χ p*((1+z p)^(N-k))
  let G := fun p : ℝ×ℝ => χ p*Complex.exp ((N:ℂ)*z p)
  let K := (2*Real.pi:ℂ)^2
  let P := walk (disjoint (1/(n:ℝ))) (OMA.MultinomialSharedSteps.slope (1/(n:ℝ))) jump (hit j) s (N-k) (0,0)
  let Q := poissonHit (poissonizedIntensity N n) s j
  let a : ℝ := 1/(4*Real.pi^2)
  have hF : (∫ p in square, F p) = K*(P:ℂ) := finite_walk_inversion n (N-k) s j
  have hG : (∫ p in square, G p) = K*(Q:ℂ) := by
    convert poisson_walk_inversion (poissonizedIntensity N n) hs j using 2
    funext p
    change χ p * Complex.exp ((N:ℂ)*z p) = χ p * Complex.exp _
    dsimp [z,poissonizedIntensity]
    push_cast
    congr 2 <;> ring
  have hB : IsCompact square := isCompact_Icc.prod isCompact_Icc
  have cz : Continuous z := (continuous_fiveJumpSymbol s).div_const _
  have cF : Continuous F := (continuous_latticeChar _).mul ((continuous_const.add cz).pow _)
  have cG : Continuous G := (continuous_latticeChar _).mul
    (Complex.continuous_exp.comp (continuous_const.mul cz))
  have h := fiveJump_integrated_compare hN hn hk s hs.1 hs.2 χ (fun p => (norm_latticeChar _ p).le)
  change ‖∫ p in square, χ p * ((1+z p)^(N-k)-Complex.exp ((N:ℂ)*z p))‖ ≤
    ((162/a^2+36/a)*Real.pi/a)/((N:ℝ)*((N:ℝ)/n)) at h
  have hd (p : ℝ×ℝ) : χ p*((1+z p)^(N-k)-Complex.exp ((N:ℂ)*z p)) = F p-G p := mul_sub _ _ _
  simp_rw [hd] at h
  rw [integral_sub (cF.continuousOn.integrableOn_compact hB)
      (cG.continuousOn.integrableOn_compact hB),hF,hG,←mul_sub, norm_mul,
      show (P:ℂ)-(Q:ℂ) = ((P-Q:ℝ):ℂ) from (Complex.ofReal_sub _ _).symm,
      Complex.norm_real,Real.norm_eq_abs] at h
  have hkpos : 0 < (2*Real.pi)^2 := sq_pos_of_pos (by positivity)
  have nk : ‖K‖ = (2*Real.pi)^2 := by
    dsimp [K]; rw [norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    norm_num
  rw [nk] at h
  change |P-Q| ≤ _
  dsimp [localErrorConstant]
  subst a
  rw [div_div, mul_comm ((2*Real.pi)^2), ← div_div]
  exact (le_div_iff₀ hkpos).2 (by simpa [mul_comm] using h)
end
end BanicFourier
end

section
namespace BanicFourier
open MeasureTheory ProbabilityTheory Set Real OMA.MultinomialSharedSteps OMA.PoissonEdgeMix
open scoped NNReal BigOperators
noncomputable section

theorem perturbed_disjoint_power {N k : ℕ} (hN : 6 ≤ N) (hk : k ≤ 2)
    {D d : ℝ} (hD : 0 ≤ D) (hD1 : D ≤ 1)
    (hd : 0 ≤ d) (hsmall : d ≤ D^2) (hhalf : d ≤ D/2) :
    |(1-D+d)^(N-k)-exp (-(N:ℝ)*D)| ≤
      exp (-((N:ℝ)*D)/8)/N*(2*((N:ℝ)*D)^2+4*((N:ℝ)*D)) := by
  let T := D-d
  let W := (N:ℝ)*D
  have hN' : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hT : 0 ≤ T := by dsimp [T]; linarith
  have hT1 : T ≤ 1 := by dsimp [T]; linarith
  have hTW : (N:ℝ)*T ≤ W := mul_le_mul_of_nonneg_left (by dsimp [T];linarith) hN'.le
  have hWT : W/2 ≤ (N:ℝ)*T := by
    dsimp [T,W]; nlinarith [mul_nonneg hN'.le (sub_nonneg.mpr hhalf)]
  have hs := scaled_compare hN hk (-(T:ℂ)) (W/2) W
  have hz : ‖-(T:ℂ)‖=T := by simp [abs_of_nonneg hT]
  have he : (-(T:ℂ)).re = -T := by simp
  rw [hz,he] at hs
  have hs' := hs (by nlinarith [mul_nonneg hT (sub_nonneg.mpr hT1)]) (by linarith) hTW
  have hec : (1+ -(T:ℂ))^(N-k)-Complex.exp ((N:ℂ)* -(T:ℂ)) =
      (((1-D+d)^(N-k)-exp (-(N:ℝ)*T):ℝ):ℂ) := by
    push_cast
    dsimp [T]
    push_cast
    congr 2 <;> ring
  rw [hec,Complex.norm_real,Real.norm_eq_abs] at hs'
  have hE : |exp (-(N:ℝ)*T)-exp (-(N:ℝ)*D)| ≤ exp (-W/8)/N*W^2 := by
    have hpo : 0 ≤ (N:ℝ)*d := mul_nonneg hN'.le hd
    have hh : (-(N:ℝ)*D) = -(N:ℝ)*T+(-(N:ℝ)*d) := by dsimp [T];ring
    have hscale : exp (-(N:ℝ)*T) ≤ exp (-W/8) := exp_le_exp.mpr (by linarith [mul_nonneg hN'.le hT])
    rw [hh,exp_add,←mul_one_sub,abs_mul,abs_of_nonneg (exp_nonneg _),
      abs_of_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)))]
    have hlin : 1-exp (-(N:ℝ)*d) ≤ (N:ℝ)*d := by linarith [Real.add_one_le_exp (-(N:ℝ)*d)]
    have hpoly : (N:ℝ)*d ≤ W^2/N := by
      apply (le_div_iff₀ hN').2
      dsimp [W]; nlinarith [mul_nonneg (sq_nonneg (N:ℝ)) (sub_nonneg.mpr hsmall)]
    calc
      _ ≤ exp (-W/8)*(W^2/N) := mul_le_mul hscale (hlin.trans hpoly)
        (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))) (exp_nonneg _)
      _ = _ := by ring
  have ee : -(W/2)/4 = -W/8 := by ring
  rw [ee] at hs'
  have hh := abs_sub_le ((1-D+d)^(N-k)) (exp (-(N:ℝ)*T)) (exp (-(N:ℝ)*D))
  change _ ≤ exp (-W/8)/N*(2*W^2+4*W)
  linarith

def disjointDelta (n : ℕ) (x : ℝ) : ℝ := 2*(1/(n:ℝ))*(1-cos x)
def disjointRate (n : ℕ) (p : ℝ×ℝ) : ℝ := disjointDelta n p.1+disjointDelta n p.2
def disjointBase (n : ℕ) (t : ℝ) (p : ℝ×ℝ) : ℝ :=
  1-disjointRate n p+t*(disjointDelta n p.1*disjointDelta n p.2)

theorem disjointDelta_bounds {n : ℕ} (hn : 16 ≤ n) (x : ℝ) (hx : |x| ≤ π) :
    0 ≤ disjointDelta n x ∧ disjointDelta n x ≤ 1/4 ∧
    ((4/π^2)*x^2)/(n:ℝ) ≤ disjointDelta n x ∧ disjointDelta n x ≤ x^2/(n:ℝ) := by
  have hn' : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have he : disjointDelta n x = (2*(1-cos x))/(n:ℝ) := by unfold disjointDelta;ring
  rw [he]
  refine ⟨div_nonneg (by linarith [cos_le_one x]) hn0.le, (div_le_iff₀ hn0).2 ?_,
    div_le_div_of_nonneg_right ?_ hn0.le,div_le_div_of_nonneg_right ?_ hn0.le⟩
  · linarith [neg_one_le_cos x]
  · have hsq := cos_le_one_sub_mul_cos_sq hx
    rw [show 4 / π^2*x^2=2*(2 / π^2*x^2) by ring]
    linarith
  · linarith [one_sub_sq_div_two_le_cos (x:=x)]

theorem disjoint_power_compare {N n k : ℕ} (hN : 6 ≤ N) (hn : 16 ≤ n) (hk : k ≤ 2)
    {t : ℝ} (ht : t∈Icc 0 1) {p : ℝ×ℝ} (hp : p∈square) :
    let W := ((N:ℝ)/n)*(p.1^2+p.2^2)
    |(disjointBase n t p)^(N-k)-exp (-(N:ℝ)*disjointRate n p)| ≤
      exp (-(1/(2*π^2))*W)/N*(2*W^2+4*W) := by
  let a := disjointDelta n p.1
  let b := disjointDelta n p.2
  let D := a+b
  let d := t*(a*b)
  let U := (N:ℝ)*D
  let W := ((N:ℝ)/n)*(p.1^2+p.2^2)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨ha,ha1,hal,hau⟩ := disjointDelta_bounds hn p.1 (abs_le.mpr hp.1)
  obtain ⟨hb,hb1,hbl,hbu⟩ := disjointDelta_bounds hn p.2 (abs_le.mpr hp.2)
  change 0 ≤ a at ha; change 0 ≤ b at hb
  change a ≤ 1/4 at ha1; change b ≤ 1/4 at hb1
  have hd : 0 ≤ d := mul_nonneg ht.1 (mul_nonneg ha hb)
  have hdab : d ≤ a*b := mul_le_of_le_one_left (mul_nonneg ha hb) ht.2
  have h := perturbed_disjoint_power hN hk (D:=D) (d:=d)
      (add_nonneg ha hb) (by dsimp [D];linarith) hd
      (by dsimp [D];nlinarith [sq_nonneg a,sq_nonneg b,mul_nonneg ha hb])
      (by dsimp [D];nlinarith [mul_nonneg ha (sub_nonneg.mpr hb1)])
  have hU : 0 ≤ U := mul_nonneg hN0.le (add_nonneg ha hb)
  have hUW : U ≤ W := by
    dsimp [U,D,W]
    rw [show (N:ℝ)/n*(p.1^2+p.2^2) = (N:ℝ)*(p.1^2/n+p.2^2/n) by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add hau hbu) hN0.le
  have hWU : (4/π^2)*W ≤ U := by
    dsimp [U,D,W]
    rw [show (4/π^2)*((N:ℝ)/n*(p.1^2+p.2^2)) =
      (N:ℝ)*(((4/π^2)*p.1^2)/n+((4/π^2)*p.2^2)/n) by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add hal hbl) hN0.le
  change _ ≤ exp (-(1/(2*π^2))*W)/N*(2*W^2+4*W)
  apply h.trans
  change exp (-U/8)/N*(2*U^2+4*U) ≤ _
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · apply div_le_div_of_nonneg_right _ hN0.le
    apply exp_le_exp.mpr
    calc -U/8 ≤ -((4/π^2)*W)/8 := by linarith
         _ = _ := by ring
  · nlinarith [sq_le_sq' (by linarith : -W ≤ U) hUW]
end
end BanicFourier
end

section
namespace BanicFourier
open MeasureTheory ProbabilityTheory Set Real OMA.MultinomialSharedSteps OMA.PoissonEdgeMix
open scoped NNReal BigOperators
noncomputable section

lemma axial_symbol (x y : ℝ) : fiveJumpSymbol 0 x y =
    ((-2*(1-cos x)-2*(1-cos y):ℝ):ℂ) := by
  change (∑ i : Fin 5, ((![1-(0:ℝ),1-0,1,1,0] i:ℝ):ℂ)*
       (Complex.exp (((![x,y,-x,-y,x+y] i:ℝ):ℂ)*Complex.I)-1)) = _
  simp [Fin.sum_univ_succ,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  ring

lemma axial_poisson_integral (N n : ℕ) :
    (∫ p in square, exp (-(N:ℝ)*disjointRate n p)) =
      (2*π)^2 * poissonHit (poissonizedIntensity N n) 0 0 := by
  have h := poisson_walk_inversion (poissonizedIntensity N n) (s:=0) (by simp) 0
  have he (p : ℝ×ℝ) :
      latticeChar (-(0,0)) p * Complex.exp (((poissonizedIntensity N n:ℝ≥0):ℂ)/4*fiveJumpSymbol 0 p.1 p.2) =
        ((exp (-(N:ℝ)*disjointRate n p):ℝ):ℂ) := by
    simp only [latticeChar,latticeChar1,Prod.fst_neg,Prod.snd_neg,neg_zero,Int.cast_zero,
      zero_mul,Complex.exp_zero,one_mul]
    rw [axial_symbol,Complex.ofReal_exp]
    congr 1
    dsimp [poissonizedIntensity,disjointRate,disjointDelta]
    push_cast
    ring
  simp_rw [he] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

def disjointAverage (N n : ℕ) (p : ℝ×ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, (disjointBase n t p)^(N-1)

lemma continuous_disjointAverage (N n : ℕ) : Continuous (disjointAverage N n) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry disjointBase disjointRate disjointDelta
  fun_prop

lemma compact_square_integral (f : ℝ×ℝ → ℝ) (hf : Continuous f) :
    (∫ p in square, f p) = ∫ x in -π..π, ∫ y in -π..π, f (x,y) := by
  have hp : -π ≤ π := by linarith [pi_pos]
  have hC : IsCompact square := isCompact_Icc.prod isCompact_Icc
  have hi := hf.continuousOn.integrableOn_compact (μ:=(volume : Measure (ℝ×ℝ))) hC
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [square, setIntegral_prod _ hi]
  simp_rw [intervalIntegral.integral_of_le hp, integral_Icc_eq_integral_Ioc]

lemma disjoint_covariance_as_square {N : ℕ} (hN : 0 < N) (n : ℕ) :
    (2*π)^2 * pairCov (disjointMean (1/(n:ℝ)) N) (fun x => absZ x.1) (fun x => absZ x.2) =
      (-4*(1/(n:ℝ))^2*N)*(∫ p in square, disjointAverage N n p) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [disjoint_covariance_integral,compact_square_integral _ (continuous_disjointAverage _ _)]
  simp only [← intervalIntegral.integral_const_mul]
  apply congrArg (fun f : ℝ→ℝ => ∫ r in -π..π, f r)
  funext r
  apply congrArg (fun f : ℝ→ℝ => ∫ s in -π..π, f s)
  funext s
  dsimp [disjointAverage, disjointBase,disjointRate,disjointDelta]
  rw [←intervalIntegral.integral_const_mul]
  congr 2
  funext u
  congr 1
  ring

lemma gaussian_square_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L a c : ℝ) (hL : 0 < L) (ha : 0 < a) (hc : 0 ≤ c)
    (f : ℝ×ℝ → E) (hf : ∀ p∈square, ‖f p‖ ≤ c*exp (-a*(L*(p.1^2+p.2^2)))) :
    ‖∫ p in square, f p‖ ≤ c*(π/(a*L)) := by
  let g := fun x : ℝ => exp (-(a*L)*x^2)
  have hg : Integrable g := integrable_exp_neg_mul_sq (mul_pos ha hL)
  have hg2 : Integrable (fun p : ℝ×ℝ => c*(g p.1*g p.2)) := (hg.mul_prod hg).const_mul c
  have hp (p : ℝ×ℝ) (h : p∈square) : ‖f p‖ ≤ c*(g p.1*g p.2) := by
    convert hf p h using 2
    dsimp [g]; rw [←exp_add]; congr 1;ring
  have hm : MeasurableSet square := measurableSet_Icc.prod measurableSet_Icc
  calc
    _ ≤ ∫ p in square, c*(g p.1*g p.2) := norm_integral_le_of_norm_le hg2.integrableOn
       ((ae_restrict_iff' hm).mpr (Filter.Eventually.of_forall hp))
    _ ≤ ∫ p : ℝ×ℝ, c*(g p.1*g p.2) := setIntegral_le_integral hg2
       (ae_of_all _ (fun p => mul_nonneg hc (mul_nonneg (exp_nonneg _) (exp_nonneg _))))
    _ = c*((∫ x, g x)*(∫ y,g y)) := by
      rw [integral_const_mul,Measure.volume_eq_prod,integral_prod_mul]
    _ = _ := by dsimp only [g]; rw [integral_gaussian,←sq,Real.sq_sqrt (by positivity)]

theorem actual_disjoint_covariance_compare {N n : ℕ} (hN : 6 ≤ N) (hn : 16 ≤ n) :
    |((n:ℝ)^2/N)*pairCov (disjointMean (1/(n:ℝ)) N) (fun x => absZ x.1) (fun x => absZ x.2)
        +4*poissonHit (poissonizedIntensity N n) 0 0| ≤
      4*localErrorConstant/((N:ℝ)*((N:ℝ)/n)) := by
  let L := (N:ℝ)/n
  let a := 1/(4*π^2)
  let C := (162/a^2+36/a)/N
  let g := fun p : ℝ×ℝ => exp (-(N:ℝ)*disjointRate n p)
  let f := fun p : ℝ×ℝ => disjointAverage N n p - g p
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ha : 0 < a := by dsimp [a]; positivity
  have hL : 0 < L := div_pos hN0 hn0
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hg : Continuous g := by dsimp [g,disjointRate,disjointDelta]; fun_prop
  have hB : IsCompact square := isCompact_Icc.prod isCompact_Icc
  have hf (p : ℝ×ℝ) (hp : p∈square) : |f p| ≤ C*exp (-a*(L*(p.1^2+p.2^2))) := by
    let W := L*(p.1^2+p.2^2)
    have hW : 0 ≤ W := by dsimp [W];positivity
    have hb (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
        ‖disjointBase n t p ^(N-1)-g p‖ ≤ C*exp (-a*W) := by
      change |disjointBase n t p^(N-1)-g p| ≤ _
      have h := disjoint_power_compare hN hn (k:=1) (by decide) ht hp
      change _ ≤ exp (-(1/(2*π^2))*W)/N*(2*W^2+4*W) at h
      apply h.trans
      have he : -(1/(2*π^2))*W = -2*a*W := by dsimp [a];ring
      rw [he]
      calc
        _ ≤ exp (-2*a*W)/N*((9*W)^2+4*(9*W)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith [sq_nonneg W]
        _ = (exp (-2*a*W)*((9*W)^2+4*(9*W)))/N := by ring
        _ ≤ ((162/a^2+36/a)*exp (-a*W))/N :=
          div_le_div_of_nonneg_right (absorb_quadratic _ _ ha hW) hN0.le
        _ = _ := by dsimp [C];ring
    have hi : IntervalIntegrable (fun t => disjointBase n t p ^(N-1)) volume 0 1 :=
      (show Continuous (fun t => disjointBase n t p ^(N-1)) from by
        dsimp [disjointBase]; fun_prop).intervalIntegrable _ _
    have he : f p = ∫ t in (0:ℝ)..1, disjointBase n t p ^(N-1)-g p := by
      rw [intervalIntegral.integral_sub hi intervalIntegrable_const];simp [f,disjointAverage]
    rw [he]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1)
      (fun t ht => hb t (by rw [uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le,ht.2⟩))
    simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] using h
  have herr := gaussian_square_bound L a C hL ha hC f hf
  rw [Real.norm_eq_abs] at herr
  rw [show (∫ p in square, f p) =
    (∫ p in square, disjointAverage N n p)-(∫ p in square, g p) from
      integral_sub ((continuous_disjointAverage ..).continuousOn.integrableOn_compact hB)
        (hg.continuousOn.integrableOn_compact hB)] at herr
  have hc := disjoint_covariance_as_square (N:=N) (by omega) n
  have hz := axial_poisson_integral N n
  change (∫ p in square, g p) = _ at hz
  rw [hz] at herr
  let R := pairCov (disjointMean (1/(n:ℝ)) N) (fun x => absZ x.1) (fun x => absZ x.2)
  let Q := poissonHit (poissonizedIntensity N n) 0 0
  let I := ∫ p in square, disjointAverage N n p
  let K := (2*π)^2
  have hK : 0 < K := by dsimp [K];positivity
  change K*R = (-4*(1/(n:ℝ))^2*N)*I at hc
  change |I-K*Q| ≤ C*(π/(a*L)) at herr
  have hid : ((n:ℝ)^2/N)*R+4*Q = -(4/K)*(I-K*Q) := by
    field_simp [hK.ne',hN0.ne']
    field_simp [hn0.ne'] at hc
    linear_combination hc
  change |((n:ℝ)^2/N)*R+4*Q| ≤ _
  rw [hid,abs_mul,abs_neg,abs_of_pos (div_pos (by norm_num) hK)]
  apply (mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ 4/K)).trans
  dsimp [K,C,localErrorConstant,L,a];ring_nf;exact le_rfl
end
end BanicFourier
end

section
namespace BanicFourier
open MeasureTheory ProbabilityTheory Set Real OMA.MultinomialSharedSteps OMA.PoissonEdgeMix
open scoped NNReal BigOperators
noncomputable section

theorem poissonHit_continuousOn (r : ℝ≥0) (j : ℤ) :
    ContinuousOn (fun s => poissonHit r s j) (Icc 0 1) := by
  unfold poissonHit
  refine continuousOn_tsum ?_ (mass_hasSum r).summable ?_
  · intro m
    have hc : Continuous (fun s => avg s m (hit j)) := walk_continuous _ _ _ _ _ _
    exact (continuous_const.mul hc).continuousOn
  · intro m s hs
    obtain ⟨h₁,h₂⟩ := avg_hit_range hs m j
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mass_zero_le r _) h₁)]
    exact mul_le_of_le_one_right (mass_zero_le r _) h₂

theorem uniform_poisson_mass_bound {r : ℝ≥0} {L s : ℝ} (hL : 0 < L) (hr : (r:ℝ)=4*L)
    (hs : s∈Icc 0 1) (j : ℤ) : |poissonHit r s j| ≤ π/(8*L) := by
  let a := 2/π^2
  let f := fun p : ℝ×ℝ => latticeChar (-(j,j)) p *
         Complex.exp (((r:ℂ)/4)*fiveJumpSymbol s p.1 p.2)
  have ha : 0 < a := by dsimp [a];positivity
  have hf (p : ℝ×ℝ) (hp:p∈square) :
      ‖f p‖ ≤ 1*exp (-a*(L*(p.1^2+p.2^2))) := by
    have hh := (fiveJump_bounds s p.1 p.2 hs.1 hs.2 (abs_le.mpr hp.1) (abs_le.mpr hp.2)).2.1
    have hrc : ((r:ℝ):ℂ)/4=(L:ℂ) := by rw [hr];push_cast;ring
    simp only [f,norm_mul,norm_latticeChar,one_mul,Complex.norm_exp,hrc,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    apply exp_le_exp.mpr
    apply (mul_le_mul_of_nonneg_left hh hL.le).trans_eq
    dsimp [a];ring
  have H := gaussian_square_bound L a 1 hL ha zero_le_one f hf
  have he := poisson_walk_inversion r hs j
  change (∫ p in square, f p) = _ at he
  rw [he,norm_mul,norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos,
      Complex.norm_real,Real.norm_eq_abs,one_mul] at H
  norm_num at H
  have kk : 0<(2*π)^2 := by positivity
  calc
    _ ≤ (π/(a*L))/(2*π)^2 := (le_div_iff₀ kk).2 (by simpa [mul_comm] using H)
    _ = _ := by dsimp [a];field_simp [pi_pos.ne',hL.ne'];ring

noncomputable def finiteHit (n m : ℕ) (s : ℝ) (j : ℤ) :=
  walk (disjoint (1/(n:ℝ))) (OMA.MultinomialSharedSteps.slope (1/(n:ℝ))) jump (hit j) s m (0,0)

theorem weighted_local_compare {N n k : ℕ} (hN : 6 ≤ N) (hn : 16 ≤ n)
    (hk : k ≤ 2) (j : ℤ) :
    |(∫ s in (0:ℝ)..1, (1-s)*finiteHit n (N-k) s j) -
       ∫ s in (0:ℝ)..1, (1-s)*poissonHit (poissonizedIntensity N n) s j| ≤
      localErrorConstant/((N:ℝ)*((N:ℝ)/n)) := by
  let R := poissonizedIntensity N n
  have hm : Continuous (fun s => finiteHit n (N-k) s j) := walk_continuous _ _ _ _ _ _
  have cw : Continuous (fun s : ℝ => 1-s) := continuous_const.sub continuous_id
  have hi := (cw.mul hm).intervalIntegrable (μ:=volume) 0 1
  have hp := (cw.continuousOn.mul
      (poissonHit_continuousOn R j)).intervalIntegrable_of_Icc (μ:=volume) zero_le_one
  change IntervalIntegrable (fun s => (1-s)*finiteHit n (N-k) s j) volume 0 1 at hi
  change IntervalIntegrable (fun s => (1-s)*poissonHit (poissonizedIntensity N n) s j) volume 0 1 at hp
  rw [←intervalIntegral.integral_sub hi hp]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1)
      (f:=fun s => (1-s)*finiteHit n (N-k) s j-(1-s)*poissonHit R s j) (fun s hs => by
    rw [uIoc_of_le zero_le_one] at hs
    rw [←mul_sub, Real.norm_eq_abs, abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.2)]
    exact ((mul_le_of_le_one_left (abs_nonneg _) (by linarith [hs.1])).trans
      (actual_local_mass_compare hN hn hk ⟨hs.1.le,hs.2⟩ j)))
  simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] using h

theorem weighted_poisson_mass_bound {r : ℝ≥0} {L : ℝ} (hL : 0 < L) (hr : (r:ℝ)=4*L)
    (j : ℤ) : |∫ s in (0:ℝ)..1, (1-s)*poissonHit r s j| ≤ π/(8*L) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1)
    (f:=fun s => (1-s)*poissonHit r s j) (fun s hs => by
      rw [uIoc_of_le zero_le_one] at hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hs.1])).trans
        (uniform_poisson_mass_bound hL hr ⟨hs.1.le,hs.2⟩ j))
  simpa only [Real.norm_eq_abs,abs_one,sub_zero,mul_one] using h

end
end BanicFourier
end

section
namespace BanicFourier
open MeasureTheory ProbabilityTheory Set Real OMA.MultinomialSharedSteps OMA.PoissonEdgeMix
open scoped NNReal BigOperators
noncomputable section

def finiteGain (N n : ℕ) :=
  walk (disjoint (1/(n:ℝ))) (OMA.MultinomialSharedSteps.slope (1/(n:ℝ))) jump edgeProduct 1 N (0,0) -
    walk (disjoint (1/(n:ℝ))) (OMA.MultinomialSharedSteps.slope (1/(n:ℝ))) jump edgeProduct 0 N (0,0)

def poissonGain (r : ℝ≥0) :=
  ∑' m, μ r m*(avg 1 m edgeProduct-avg 0 m edgeProduct)

lemma finite_gain_exact {N : ℕ} (hN : 2 ≤ N) {n : ℕ} (hn : 0 < n) :
    finiteGain N n =
      ((N:ℝ)/n)*finiteHit n (N-1) 0 0 + (4*((N:ℝ)/n)^2*(1-1/(N:ℝ)))*
        ∫ s in (0:ℝ)..1, (1-s)*finiteHit n (N-2) s (-1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hN
  have h := finite_interpolation_identity (1/(n:ℝ)) m
  let p : ℝ := 1/n
  let A := disjoint p
  let B := OMA.MultinomialSharedSteps.slope p
  have scale (m : ℕ) (s c : ℝ) (f : ℤ×ℤ→ℝ) (x : ℤ×ℤ) :
      walk A B jump (fun y => c*f y) s m x = c*walk A B jump f s m x := by
    induction m generalizing x with
    | zero => rfl
    | succ m ih => simp only [walk,funext ih,step_count]
  have z : (fun y : ℤ×ℤ => if y.1=0 ∧ y.2=0 then (1/(n:ℝ)) else 0) =
    fun y => p*hit 0 y := by funext y;simp [p,hit]
  have e : (fun y : ℤ×ℤ => if y.1 = -1 ∧ y.2 = -1 then 4*(1/(n:ℝ))^2 else 0) =
    fun y => (4*p^2)*hit (-1) y := by funext y;simp [p,hit]
  rw [z,e] at h
  change walk A B jump edgeProduct 1 (m+2) (0,0) = walk A B jump edgeProduct 0 (m+2) (0,0) +
    ((m+2:ℕ):ℝ)*(walk A B jump (fun y=>p*hit 0 y) 0 (m+1) (0,0)) +
    ∫ s in 0..1, (1-s)*(((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)*
     walk A B jump (fun y=>(4*p^2)*hit (-1) y) s m (0,0)) at h
  simp_rw [scale] at h
  have hrep (s : ℝ) : (1-s)*(((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)*
     ((4*p^2)*walk A B jump (hit (-1)) s m (0,0))) =
      (((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)*(4*p^2))*((1-s)*finiteHit n m s (-1)) := by
    dsimp [finiteHit,A,B,p];ring
  simp_rw [hrep] at h
  rw [intervalIntegral.integral_const_mul] at h
  rw [show 2+m=m+2 by omega]
  change walk A B jump edgeProduct 1 (m+2) (0,0) - walk A B jump edgeProduct 0 (m+2) (0,0) = _
  rw [h]
  simp only [show m+2-1=m+1 by omega,show m+2-2=m by omega]
  change _ = (((m+2:ℕ):ℝ)/n)*walk A B jump (hit 0) 0 (m+1) (0,0) + _
  dsimp [p]
  have hp : (0:ℝ) < m+2 := by positivity
  push_cast
  have hpos : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [hp.ne',hpos] <;> ring

lemma poisson_gain_exact (N n : ℕ) :
    poissonGain (poissonizedIntensity N n) =
      ((N:ℝ)/n)*poissonHit (poissonizedIntensity N n) 0 0 +
        (4*((N:ℝ)/n)^2)*∫ s in (0:ℝ)..1, (1-s)*poissonHit (poissonizedIntensity N n) s (-1) := by
  have he := (poisson_gain (poissonizedIntensity N n)).tsum_eq
  unfold poissonGain
  rw [he]
  have hcast : ((poissonizedIntensity N n:ℝ≥0):ℝ) = 4*((N:ℝ)/n) := by
    simp [poissonizedIntensity]
  rw [hcast]
  ring

theorem actual_adjacent_gain_compare {N n : ℕ} (hN : 6 ≤ N) (hn : 16 ≤ n) :
    let L := ((N:ℝ)/n)
    |finiteGain N n-poissonGain (poissonizedIntensity N n)| ≤
      localErrorConstant/N + (4*localErrorConstant+π/2)/n := by
  dsimp only
  let L := (N:ℝ)/n
  let r := poissonizedIntensity N n
  let C := localErrorConstant
  let F := finiteHit n (N-1) 0 0
  let P := poissonHit r 0 0
  let J := ∫ s in (0:ℝ)..1, (1-s)*finiteHit n (N-2) s (-1)
  let I := ∫ s in (0:ℝ)..1, (1-s)*poissonHit r s (-1)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < L := div_pos hN0 hn0
  have hr : (r:ℝ)=4*L := by simp [r,L,poissonizedIntensity]
  have h1 : |F-P| ≤ C/((N:ℝ)*L) := actual_local_mass_compare hN hn
    (k:=1) (s:=0) (by decide) (by simp) 0
  have h2 : |J-I| ≤ C/((N:ℝ)*L) := weighted_local_compare hN hn
    (k:=2) (by decide) (-1)
  have h3 : |I| ≤ π/(8*L) := weighted_poisson_mass_bound hL hr (-1)
  have hw : 0 ≤ 1-1/(N:ℝ) := by
    have h : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    exact sub_nonneg.mpr ((div_le_iff₀ hN0).2 (by linarith))
  have ht : 1-1/(N:ℝ) ≤1 := by linarith [one_div_pos.mpr hN0]
  rw [finite_gain_exact (by omega : 2 ≤ N) (by omega : 0 < n), poisson_gain_exact]
  change |(L*F+4*L^2*(1-1/(N:ℝ))*J)-(L*P+4*L^2*I)| ≤ _
  rw [show (L*F+4*L^2*(1-1/(N:ℝ))*J)-(L*P+4*L^2*I) =
    L*(F-P)+4*L^2*(1-1/(N:ℝ))*(J-I) - (4*L^2/N)*I by ring]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_add_le _ _) (le_rfl : |4*L^2/N*I| ≤ _)).trans
  simp only [abs_mul,abs_of_pos hL,abs_of_nonneg hw,abs_of_nonneg (by positivity : 0 ≤ 4*L^2/N),
    abs_of_nonneg (by positivity : 0 ≤ 4*L^2)]
  have h4 : (1-1/(N:ℝ))*|J-I| ≤ C/((N:ℝ)*L) := (mul_le_of_le_one_left (abs_nonneg _) ht).trans h2
  have h5 := add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 hL.le)
    (mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 4*L^2)))
    (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4*L^2/N))
  calc
    _ = L*|F-P|+(4*L^2)*((1-1/(N:ℝ))*|J-I|)+(4*L^2/N)*|I| := by
      norm_num [abs_of_pos hL];ring
    _ ≤ _ := h5
    _ = _ := by dsimp [L,C];field_simp [hN0.ne',hn0.ne'];ring

end
end BanicFourier
end

section
namespace BanicFourier
open Set Real OMA.MultinomialSharedSteps OMA.PoissonEdgeMix
open scoped NNReal
noncomputable section

theorem localErrorConstant_nonneg : 0 ≤ localErrorConstant := by
  unfold localErrorConstant
  positivity

theorem disjoint_edge_constants {N n : ℕ} (hN : 6 ≤ N) (hn : 16 ≤ n) (hrange : n ≤ 64*N) :
    let R := pairCov (disjointMean (1/(n:ℝ)) N) (fun x => absZ x.1) (fun x => absZ x.2)
    let Q := poissonHit (poissonizedIntensity N n) 0 0
    (n:ℝ)*|R| ≤ 4*localErrorConstant+π/2 ∧
      |(n:ℝ)^2*R+4*N*Q| ≤ 256*localErrorConstant := by
  let R := pairCov (disjointMean (1/(n:ℝ)) N) (fun x => absZ x.1) (fun x => absZ x.2)
  let Q := poissonHit (poissonizedIntensity N n) 0 0
  let C := localErrorConstant
  let L := (N:ℝ)/n
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL : 0 < L := div_pos hN0 hn0
  have hC : 0 ≤ C := localErrorConstant_nonneg
  have err : |(n:ℝ)^2/N*R+4*Q| ≤ 4*C/(N*L) := actual_disjoint_covariance_compare hN hn
  have rate : ((poissonizedIntensity N n:ℝ≥0):ℝ)=4*L := by simp [poissonizedIntensity,L]
  have hQ : |Q| ≤ π/(8*L) := uniform_poisson_mass_bound hL rate (s:=0) (by simp) 0
  have hscale : (1:ℝ)/64 ≤ L := by
    apply (le_div_iff₀ hn0).2
    have hh : (n:ℝ) ≤ 64*(N:ℝ) := by exact_mod_cast hrange
    linarith
  have h1 : |(n:ℝ)^2/N*R| ≤ 4*C/(N*L)+4*(π/(8*L)) := by
    have hh := abs_sub ((n:ℝ)^2/N*R+4*Q) (4*Q)
    rw [add_sub_cancel_right,abs_mul 4 Q,abs_of_nonneg (by norm_num : 0 ≤ (4:ℝ))] at hh
    exact hh.trans (add_le_add err (mul_le_mul_of_nonneg_left hQ (by norm_num)))
  constructor
  · change (n:ℝ)*|R| ≤ 4*C+π/2
    have hh := mul_le_mul_of_nonneg_left h1 hL.le
    rw [abs_mul,abs_of_pos (div_pos (sq_pos_of_pos hn0) hN0)] at hh
    rw [show L*((n:ℝ)^2/N*|R|) = n*|R| by dsimp [L];field_simp <;> ring,
      show L*(4*C/(N*L)+4*(π/(8*L)))=4*C/N+π/2 by field_simp <;> ring] at hh
    have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hcc : 4*C/N ≤ 4*C := (div_le_iff₀ hN0).2 (by nlinarith [mul_nonneg (sub_nonneg.mpr hn1) hC])
    exact hh.trans (add_le_add hcc (le_rfl : π/2 ≤ π/2))
  · have hh := mul_le_mul_of_nonneg_left err hN0.le
    have eN (x : ℝ) : |(N:ℝ)*x| = (N:ℝ)*|x| := by rw [abs_mul,abs_of_pos hN0]
    rw [←eN] at hh
    rw [show (N:ℝ)*((n:ℝ)^2/N*R+4*Q)=(n:ℝ)^2*R+4*N*Q by field_simp <;> ring,
      show (N:ℝ)*(4*C/(N*L))=4*C/L by field_simp <;> ring] at hh
    exact hh.trans ((div_le_iff₀ hL).2 (by nlinarith [mul_nonneg hC (sub_nonneg.mpr hscale)]))
end
end BanicFourier
end

section
namespace OMA.PoissonJumpLaw
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal Topology
open OMA.SkellamEdge

noncomputable def oneEdgeP (r : ℝ≥0) :=
  variance (fun a : ℕ × ℕ => |(a.1:ℝ)-(a.2:ℝ)|) (pairLaw r)
noncomputable def sharedQ (r : ℝ≥0) := variance (G r) (poissonMeasure r)

lemma shared_variance_le (r : ℝ≥0) : sharedQ r ≤ 2*(r:ℝ) := by
  let ν := poissonMeasure r
  let f (a : ℕ × ℕ) := |(a.1:ℝ)-(a.2:ℝ)|^2
  have hi : Integrable f (ν.prod ν) := skellam_sq_int r
  have hL := (wedge_mean r).1
  have hpoint : ∀ᵐ x ∂ν, (G r x)^2 ≤ ∫ y, f (x,y) ∂ν := by
    filter_upwards [hi.prod_right_ae] with x hx
    let g (y : ℕ) := |(x:ℝ)-(y:ℝ)|
    have h2 : Integrable (fun y => g y ^ 2) ν := hx
    have hmem : MemLp g 2 ν := (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr h2
    have hh := variance_nonneg g ν
    rw [variance_eq_sub hmem] at hh
    exact sub_nonneg.mp hh
  have hmean := integral_mono_ae hL hi.integral_prod_left hpoint
  have hh : (∫ x, ∫ y, f (x,y) ∂ν ∂ν) = 2*(r:ℝ) := by
    rw [←integral_prod f hi]
    exact skellam_abs_second r
  have hmem : MemLp (G r) 2 ν := (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr hL
  rw [sharedQ,variance_eq_sub hmem]
  change (∫ x, (G r x)^2 ∂ν) - (∫ x, G r x ∂ν)^2 ≤ 2*(r:ℝ)
  linarith [sq_nonneg (∫ x, G r x ∂ν)]

lemma p0_vanish : Tendsto p0 atTop (𝓝 0) := by
  have h := scaled_p0_zero.comp Real.tendsto_sqrt_atTop
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simp [Real.sq_sqrt ht]

theorem endpoint_single_limit :
    Tendsto (fun r : ℝ≥0 => oneEdgeP r/(r:ℝ)) atTop (𝓝 (2-4/Real.pi)) := by
  have h := (bracket_limit.add ((p0_vanish.pow 2).const_mul 2)).comp
    (NNReal.tendsto_coe_atTop.mpr (tendsto_id : Tendsto (fun r : ℝ≥0 => r) atTop atTop))
  rw [show 2-4/Real.pi+2*(0:ℝ)^2 = 2-4/Real.pi by ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ≥0)] with r hr
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  change bracket r + 2*(p0 r)^2 = oneEdgeP r/(r:ℝ)
  dsimp only [oneEdgeP]
  rw [skellam_abs_variance,bracket]
  field_simp
  <;> ring

theorem positive_endpoint_loss :
    ∀ᶠ r : ℝ≥0 in atTop, (2-4/Real.pi)/2 ≤ (oneEdgeP r+4*sharedQ r)/(r:ℝ) ∧
      (oneEdgeP r+4*sharedQ r)/(r:ℝ) ≤ 10 := by
  have hc : 0 < 2-4/Real.pi := by
    rw [sub_pos,div_lt_iff₀ Real.pi_pos]
    nlinarith [Real.pi_gt_three]
  have hsmall := endpoint_single_limit.eventually (lt_mem_nhds (show (2-4/Real.pi)/2 < 2-4/Real.pi by linarith))
  filter_upwards [hsmall,eventually_gt_atTop (0:ℝ≥0)] with r hr hpos
  have hpos' : 0 < (r:ℝ) := by exact_mod_cast hpos
  have hq : 0 ≤ sharedQ r := variance_nonneg _ _
  have hp : oneEdgeP r ≤ 2*(r:ℝ) := by unfold oneEdgeP;rw [skellam_abs_variance];linarith [sq_nonneg (2*(r:ℝ)*w r)]
  constructor
  · change (2-4/Real.pi)/2 < oneEdgeP r/(r:ℝ) at hr
    refine hr.le.trans (div_le_div_of_nonneg_right (by linarith) hpos'.le)
  · rw [div_le_iff₀ hpos']
    linarith [shared_variance_le r]

end OMA.PoissonJumpLaw
end

section
noncomputable section
namespace BanicEdges
open MeasureTheory ProbabilityTheory Real BanicFourier OMA OMA.PoissonJumpLaw OMA.MultinomialSharedSteps
open scoped NNReal

lemma diag_actual (k m : ℕ) : pathCov (k+1) (m+4) 0 0 =
    FiniteOneEdge.finiteVar (1/((m+4:ℕ):ℝ)) k := by
  rw [show pathCov (k+1) (m+4) 0 0 = _ from covariance_same_exact (k+1) (m+1),
    mean_finite_fourier k (m+1),FiniteOneEdge.finite_variance_identity,
    FiniteOneEdge.finite_local,FiniteOneEdge.finite_local]
  simp only [Int.cast_zero,Int.cast_one,zero_mul,one_mul,cos_zero]
  simp only [fourierAvg,SkellamEdge.avg,FiniteOneEdge.symbol,marginalSymbol,one_div]
  push_cast
  ring_nf

lemma off_actual (N m : ℕ) : pathCov N (m+4) 0 2 =
    pairCov (disjointMean (1/((m+4:ℕ):ℝ)) N) (fun x => absZ x.1) (fun x => absZ x.2) := by
  rw [covariance_disjoint_walk,one_div]
  rfl

lemma adjacent_actual (N m : ℕ) : pathCov N (m+4) 0 1 - pathCov N (m+4) 0 2 =
    finiteGain N (m+4) := by
  rw [covariance_difference];simp only [finiteGain,sharedMoment,one_div];rfl

lemma poisson_gain_variance (N n : ℕ) : poissonGain (poissonizedIntensity N n) =
    sharedQ ((N:ℝ≥0)/n) := by
  rw [poisson_gain_exact,sharedQ,variance_shared]
  have he : poissonizedIntensity N n = 4*((N:ℝ≥0)/n) := rfl
  rw [he,disjoint_origin]
  push_cast
  ring

def F1constant : ℝ :=
  FiniteOneEdge.edgeErrorC + 2*(72*localErrorConstant+π)+
    5*(4*localErrorConstant+π/2)+256*localErrorConstant

theorem actual_original_F1 {N n : ℕ} (hN : 6 ≤ N) (hn : 16 ≤ n) (hrange : n ≤ 64*N) :
    let t : ℝ≥0 := (N:ℝ≥0)/n
    |officialVariance N n/N-(profile t-(oneEdgeP t+4*sharedQ t)/N)| ≤ F1constant/N := by
  dsimp only
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N≠0)
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (by omega : 4 ≤ n)
  have hn4 : n=m+4 := by omega
  let t := (N:ℝ≥0)/n
  let P := oneEdgeP t
  let Q := sharedQ t
  let z := SkellamEdge.p0 t
  let pf := pathCov N n 0 0
  let qf := pathCov N n 0 1
  let rf := pathCov N n 0 2
  let C := localErrorConstant
  have c0 : (0:ℝ) ≤ C := localErrorConstant_nonneg
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ht : 0 < (t:ℝ) := by change 0 < (N:ℝ)/n;exact div_pos hN0 hn0
  have eP : (n:ℝ)*|pf-P| ≤ FiniteOneEdge.edgeErrorC := by
    dsimp [pf,P,t,oneEdgeP]
    subst N
    rw [hn4,diag_actual,←hn4]
    have h := FiniteOneEdge.actual_single_edge_variance hN hn
    simpa only [mul_comm (n:ℝ)] using (le_div_iff₀ hn0).mp h
  have rd : pathCov N n 0 2 =
      pairCov (disjointMean (1/(n:ℝ)) N) (fun x=>absZ x.1) (fun x=>absZ x.2) := by
    rw [hn4,off_actual]
  have rr := disjoint_edge_constants hN hn hrange
  have r0 : (n:ℝ)*|rf| ≤ 4*C+π/2 := by simpa only [rf,rd] using rr.1
  have re : |(n:ℝ)^2*rf + 4*N*z^2| ≤ 256*C := by
    change |(n:ℝ)^2*pathCov N n 0 2+4*N*(SkellamEdge.p0 (t:ℝ))^2| ≤ _
    rw [rd,←disjoint_origin t];exact rr.2
  have g := actual_adjacent_gain_compare hN hn
  have hd : qf-rf = finiteGain N n := by simpa only [qf,rf,hn4] using adjacent_actual N m
  rw [poisson_gain_variance] at g
  change |finiteGain N n-Q| ≤ C/N+(4*C+π/2)/n at g
  rw [←hd] at g
  have eQ : (n:ℝ)*|qf-Q| ≤ 72*C+π := by
    have b := mul_le_mul_of_nonneg_left g hn0.le
    have hrt : (n:ℝ) ≤ 64*(N:ℝ) := by exact_mod_cast hrange
    have b1 : (n:ℝ)*C/N ≤ 64*C := (div_le_iff₀ hN0).2
      (by nlinarith [mul_le_mul_of_nonneg_right hrt c0])
    have b2 := abs_add_le (qf-rf-Q) rf
    rw [show qf-rf-Q+rf=qf-Q by ring] at b2
    have b3 := mul_le_mul_of_nonneg_left b2 hn0.le
    have e : (n:ℝ)*(C/N+(4*C+π/2)/n)=n*C/N+(4*C+π/2) := by field_simp <;> ring
    rw [e] at b
    linarith only [b,r0,b1,b3,mul_add (n:ℝ) |qf-rf-Q| |rf|]
  have v : officialVariance N n = ((n:ℝ)-1)*pf+2*((n:ℝ)-2)*qf+((n:ℝ)-2)*((n:ℝ)-3)*rf := by
    rw [official_variance_decomposition]
    simp only [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_sub (by omega : 3 ≤ n),Nat.cast_one,Nat.cast_ofNat,pf,qf,rf]
  have f : profile t=(P+2*Q)/(t:ℝ)-4*z^2 := by
    unfold profile P oneEdgeP Q sharedQ z
    rw [SkellamEdge.skellam_abs_variance]
    field_simp <;> ring
  have ne : (N:ℝ)/t=n := by change (N:ℝ)/((N:ℝ)/n)=n; field_simp
  let err := officialVariance N n - ((N:ℝ)*profile t-(P+4*Q))
  have ident : err = (((n:ℝ)-1)*(pf-P)+2*((n:ℝ)-2)*(qf-Q))+
      ((n:ℝ)^2*rf+4*N*z^2)+(-(5*(n:ℝ)-6))*rf := by
    unfold err;rw [f,v]
    have he : (N:ℝ)*((P+2*Q)/(t:ℝ))=n*(P+2*Q) := by rw [←ne];ring
    rw [mul_sub (N:ℝ) _ _,he];ring
  have hh := abs_add_le ((((n:ℝ)-1)*(pf-P)+2*((n:ℝ)-2)*(qf-Q))+((n:ℝ)^2*rf+4*N*z^2)) ((-(5*(n:ℝ)-6))*rf)
  have hu := abs_add_le (((n:ℝ)-1)*(pf-P)+2*((n:ℝ)-2)*(qf-Q)) ((n:ℝ)^2*rf+4*N*z^2)
  have hv := abs_add_le (((n:ℝ)-1)*(pf-P)) (2*((n:ℝ)-2)*(qf-Q))
  rw [←ident] at hh
  have nlo : 16 ≤ (n:ℝ) := by exact_mod_cast hn
  simp only [abs_mul,abs_neg,abs_of_nonneg (by linarith : (0:ℝ) ≤ n-1),
    abs_of_nonneg (by linarith : (0:ℝ) ≤ 2),abs_of_nonneg (by linarith : (0:ℝ) ≤ n-2),
    abs_of_nonneg (by linarith : (0:ℝ) ≤ 5*n-6)] at hh hv
  have final : |err| ≤ F1constant := by
    unfold F1constant
    nlinarith only [hh,hu,hv,eP,eQ,r0,re,abs_nonneg (pf-P),abs_nonneg (qf-Q),abs_nonneg rf]
  change |officialVariance N n/N-(profile t-(P+4*Q)/N)| ≤ _
  rw [show officialVariance N n/N-(profile t-(P+4*Q)/N)=err/N by unfold err;field_simp <;> ring,
    abs_div,abs_of_pos hN0]
  exact div_le_div_of_nonneg_right final hN0.le
end BanicEdges
end
end

section
namespace OMA.PoissonJumpLaw
open BanicPoissonTail
open scoped NNReal

theorem actual_large_profile (t : ℝ≥0) (ht : 400 ≤ (t:ℝ)) :
    gaussianPlateau-(2*OMA.SkellamEdge.gapC^2+3*gaussianOverlap)/t ≤ profile t ∧
    profile t ≤ gaussianPlateau-1/(60*(t:ℝ)) := by
  have h : profile t = analyticProfile t (4*t) := profile_identity t (by linarith)
  rw [h]
  exact ⟨largeProfileLower ht _ (by push_cast;rfl),largeProfileDeficit ht _ (by push_cast;rfl)⟩
end OMA.PoissonJumpLaw
end

section
noncomputable section
namespace BanicEdges
open MeasureTheory ProbabilityTheory Real Filter Set OMA OMA.PoissonJumpLaw
open BanicPoissonTail
open scoped NNReal Topology

def bulkLossC := 2*SkellamEdge.gapC^2+3*gaussianOverlap
def edgeLossc : ℝ := (2-4/π)/2

lemma edgeLossc_pos : 0 < edgeLossc := by
  unfold edgeLossc
  have h : 4/Real.pi<2 := (div_lt_iff₀ Real.pi_pos).2 (by linarith [Real.pi_gt_three])
  linarith

theorem original_dense_envelope : ∃ T : ℝ≥0, 400 ≤ T ∧ ∀ {N n : ℕ},
    6 ≤ N → 16 ≤ n → T ≤ (N:ℝ≥0)/n →
    let t := (N:ℝ)/n
    (1/(60*t)+edgeLossc/n-F1constant/N ≤ gaussianPlateau-officialVariance N n/N) ∧
    (gaussianPlateau-officialVariance N n/N ≤ bulkLossC/t+10/n+F1constant/N) := by
  obtain ⟨u,hu⟩ := eventually_atTop.1 positive_endpoint_loss
  refine ⟨max 400 u,le_max_left _ _,?_⟩
  intro N n hN hn hU
  let t : ℝ≥0 := (N:ℝ≥0)/n
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h400 : (400:ℝ≥0) ≤ t := (le_max_left _ _).trans hU
  have h400' : 400 ≤ (t:ℝ) := by exact_mod_cast h400
  have ht : 0<(t:ℝ) := by linarith
  have ht' : (t:ℝ)=(N:ℝ)/n := rfl
  have range : n ≤ 64*N := by
    have h := (le_div_iff₀ hn0).1 (h400'.trans_eq ht')
    exact_mod_cast (by nlinarith : (n:ℝ) ≤ 64*(N:ℝ))
  have transfer := abs_le.mp (actual_original_F1 hN hn range)
  change -(F1constant/N) ≤ _ ∧ _ ≤ F1constant/N at transfer
  have profileBounds := actual_large_profile t h400'
  have ends := hu t ((le_max_right _ _).trans hU)
  have ne : (t:ℝ)*(n:ℝ)=N := by rw [ht'];field_simp
  have rewrite_end : ((oneEdgeP t+4*sharedQ t)/(t:ℝ))/(n:ℝ) = (oneEdgeP t+4*sharedQ t)/N := by
    rw [div_div,ne]
  have low := div_le_div_of_nonneg_right ends.1 hn0.le
  have high := div_le_div_of_nonneg_right ends.2 hn0.le
  rw [rewrite_end] at low high
  change _ ≤ (oneEdgeP t+4*sharedQ t)/N at low
  dsimp only
  change 1/(60*((N:ℝ)/n))+edgeLossc/n-F1constant/N ≤ _ ∧ _ ≤ _
  rw [←ht']
  dsimp only [edgeLossc,bulkLossC]
  constructor <;> linarith only [profileBounds.1,profileBounds.2,low,high,transfer.1,transfer.2]

end BanicEdges
end
end

section
noncomputable section
namespace BanicEdges
open Real Filter Set OMA OMA.PoissonJumpLaw BanicPoissonTail
open scoped NNReal Topology

def benchmarkC : ℝ := 2*|bulkLossC|+10+|F1constant|

lemma benchmarkC_pos : 0 < benchmarkC := by
  unfold benchmarkC;positivity

theorem benchmark_and_dense : ∃ T : ℝ≥0, 400 ≤ T ∧ ∃ N₀ : ℕ, 6 ≤ N₀ ∧
    (∀ N : ℕ, N₀ ≤ N → gaussianPlateau*N-benchmarkC*sqrt N ≤ officialVariance N ⌈sqrt (N:ℝ)⌉₊) ∧
    (∀ {N n : ℕ}, 6 ≤ N → 16 ≤ n → T ≤ (N:ℝ≥0)/n →
      officialVariance N n ≤ gaussianPlateau*N-(edgeLossc/2)*N/n-(1/60)*(n:ℝ)) := by
  obtain ⟨u,hu,henv⟩ := original_dense_envelope
  have ec := edgeLossc_pos
  let T : ℝ≥0 := max u (Real.toNNReal (2*F1constant/edgeLossc))
  have hT : (400:ℝ≥0) ≤ T := hu.trans (le_max_left _ _)
  have cover : 2*F1constant/edgeLossc ≤ (T:ℝ) :=
    (Real.le_coe_toNNReal _).trans (by exact_mod_cast (le_max_right u (Real.toNNReal (2*F1constant/edgeLossc))))
  obtain ⟨k,hk⟩ := exists_nat_gt ((max 16 (2*(T:ℝ)))^2)
  refine ⟨T,hT,max 6 k,le_max_left _ _,?_,?_⟩
  · intro N hN
    have hN6 : 6 ≤ N := (le_max_left _ _).trans hN
    have hN0 : 0<(N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hs : max 16 (2*(T:ℝ)) ≤ sqrt (N:ℝ) := by
      exact (Real.le_sqrt (le_trans (by norm_num : 0 ≤ (16:ℝ)) (le_max_left _ _)) hN0.le).2
        (hk.le.trans (by exact_mod_cast (le_max_right 6 k).trans hN))
    let x := sqrt (N:ℝ)
    let m := ⌈sqrt (N:ℝ)⌉₊
    have hx : 16 ≤ x := (le_max_left _ _).trans hs
    have hx0 : 0 < x := by linarith
    have hx2 : x^2 = N := Real.sq_sqrt hN0.le
    have mx : x ≤ (m:ℝ) := Nat.le_ceil _
    have xm : (m:ℝ) ≤ 2*x := by
      have hh := Nat.ceil_lt_add_one hx0.le
      change (m:ℝ) < x+1 at hh
      linarith
    have hm0 : 0<(m:ℝ) := hx0.trans_le mx
    have hm : 16 ≤ m := by exact_mod_cast hx.trans mx
    have ht : T ≤ (N:ℝ≥0)/m := by
      have ht' : (T:ℝ) ≤ (N:ℝ)/m := (le_div_iff₀ hm0).2 (by
        have h₂ := mul_le_mul_of_nonneg_left xm (show 0 ≤ (T:ℝ) from T.2)
        have h₁ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hs) hx0.le
        nlinarith only [h₁,h₂,hx2])
      exact_mod_cast ht'
    have H := (henv hN6 hm ((le_max_left _ _).trans ht)).2
    have hpos : 0<(N:ℝ)/m := div_pos hN0 hm0
    have bench := mul_le_mul_of_nonneg_right H hN0.le
    have hx3 : (N:ℝ)/m ≤ x := (div_le_iff₀ hm0).2 (by
      have helper := mul_le_mul_of_nonneg_left mx hx0.le
      nlinarith only [hx2,helper])
    have he : (bulkLossC/((N:ℝ)/m)+10/m+F1constant/N)*(N:ℝ) =
        bulkLossC*m+10*((N:ℝ)/m)+F1constant := by field_simp <;> ring
    change (gaussianPlateau-officialVariance N m/N)*(N:ℝ) ≤ _ at bench
    rw [he,sub_mul,div_mul_cancel₀ _ hN0.ne'] at bench
    have b₁ := mul_le_mul_of_nonneg_right (le_abs_self bulkLossC) hm0.le
    have b₂ := mul_le_mul_of_nonneg_left xm (abs_nonneg bulkLossC)
    have b₃ := mul_le_mul_of_nonneg_left (show 1 ≤ x by linarith) (abs_nonneg F1constant)
    change gaussianPlateau*N-benchmarkC*x ≤ officialVariance N m
    unfold benchmarkC
    nlinarith only [bench,hx3,b₁,b₂,b₃,le_abs_self F1constant]
  · intro N n hN hn ht
    have hN0 : 0<(N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hn0 : 0<(n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    have H := (henv hN hn ((le_max_left _ _).trans ht)).1
    have hh := mul_le_mul_of_nonneg_right H hN0.le
    have hcover : 2*F1constant/edgeLossc ≤ (N:ℝ)/n :=
      cover.trans (by exact_mod_cast ht)
    have E := (div_le_iff₀ ec).1 hcover
    have he : (1/(60*((N:ℝ)/n))+edgeLossc/n-F1constant/N)*(N:ℝ)=
        (n:ℝ)/60+edgeLossc*((N:ℝ)/n)-F1constant := by field_simp <;> ring
    change _ ≤ (gaussianPlateau-officialVariance N n/N)*(N:ℝ) at hh
    rw [he,sub_mul,div_mul_cancel₀ _ hN0.ne'] at hh
    have he' : (edgeLossc/2)*(N:ℝ)/n=edgeLossc*((N:ℝ)/n)/2 := by ring
    rw [he']
    nlinarith only [hh,E]
end BanicEdges
end
end

section
namespace HistogramLocalization
open scoped BigOperators
noncomputable section
variable {α β : Type*} [Fintype α] [Fintype β]
def avg (f : α → ℝ) : ℝ := (∑ i, f i) / Fintype.card α
def var (f : α → ℝ) : ℝ := avg (fun i => (f i - avg f)^2)
theorem avg_mono {f g : α → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => h i)) (by positivity)
theorem avg_add (f g : α → ℝ) :
    avg (fun i => f i + g i) = avg f + avg g := by simp [avg,Finset.sum_add_distrib,add_div]
theorem avg_sub (f g : α → ℝ) :
    avg (fun i => f i - g i) = avg f - avg g := by simp [avg,Finset.sum_sub_distrib,sub_div]
theorem avg_smul (c : ℝ) (f : α → ℝ) :
    avg (fun i => c * f i) = c * avg f := by
  unfold avg
  rw [← Finset.mul_sum, mul_div_assoc]
theorem avg_const [Nonempty α] (c : ℝ) : avg (fun _ : α => c) = c := by
  have h : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg, mul_div_cancel_left₀ _ h]
theorem avg_moment [Nonempty α] (f : α → ℝ) (c : ℝ) :
    avg (fun i => (f i-c)^2) = avg (fun i => (f i)^2) - 2*c*avg f+c^2 := by
  have eq : (fun i => (f i-c)^2) = fun i => (f i)^2 - (2*c)*f i + c^2 := by funext; ring
  rw [eq,avg_add,avg_sub,avg_smul,avg_const]
theorem avg_square [Nonempty α] (f : α → ℝ) : (avg f)^2 ≤ avg (fun i => (f i)^2) := by
  have h := avg_mono (f:=fun _ : α => (0:ℝ)) (g:=fun i => (f i-avg f)^2) (fun i => sq_nonneg _)
  rw [avg_const,avg_moment] at h; nlinarith
theorem var_le [Nonempty α] (f : α → ℝ) (c : ℝ) : var f ≤ avg (fun i => (f i-c)^2) := by
  rw [var,avg_moment,avg_moment]; nlinarith [sq_nonneg (avg f-c)]
theorem var_eq [Nonempty α] (f : α → ℝ) : var f = avg (fun i => (f i)^2) - (avg f)^2 := by
  rw [var,avg_moment]; ring
theorem avg_cons {k : ℕ} (f : (Fin (k+1) → α) → ℝ) :
    avg f = avg (fun x : Fin k → α => avg (fun a : α => f (Fin.cons a x))) := by
  let e := Fin.consEquiv (fun _ : Fin (k+1) => α)
  have h := e.sum_comp f
  rw [Fintype.sum_prod_type] at h
  change (∑ i : α, ∑ x : Fin k → α, f (Fin.cons i x)) = ∑ z, f z at h
  rw [Finset.sum_comm] at h
  simp only [avg,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  rw [← h, ← Finset.sum_div, pow_succ, div_div, mul_comm (Fintype.card α : ℝ)]
theorem total_var {k : ℕ} [Nonempty α] (f : (Fin (k+1) → α) → ℝ) :
    var f = avg (fun x : Fin k → α => var (fun a : α => f (Fin.cons a x))) +
         var (fun x : Fin k → α => avg (fun a : α => f (Fin.cons a x))) := by
  simp only [var_eq,avg_sub]
  rw [avg_cons (fun y => (f y)^2),avg_cons f]
  ring
theorem tensor_variance [Nonempty α] (k : ℕ) (b : ℝ) (f : (Fin k → α) → ℝ)
    (h : ∀ (i : Fin k) (x : Fin k → α), ∃ c : ℝ,
        avg (fun a : α => (f (Function.update x i a)-c)^2) ≤ b) :
    var f ≤ k*b := by
  classical
  induction k with
  | zero => simp [var,avg]
  | succ k ih =>
    let g := fun x : Fin k → α => avg (fun a : α => f (Fin.cons a x))
    have ha (x : Fin k → α) : var (fun a : α => f (Fin.cons a x)) ≤ b := by
      obtain ⟨c,hc⟩ := h 0 (Fin.cons (Classical.choice (inferInstance : Nonempty α)) x)
      simp only [Fin.update_cons_zero] at hc
      exact (var_le _ c).trans hc
    have hmean := avg_mono ha
    rw [avg_const] at hmean
    have hg : var g ≤ k*b := by
      apply ih
      intro i x
      choose c hc using fun a : α => h i.succ (Fin.cons a x)
      refine ⟨avg c, ?_⟩
      have point (a : α) :
          (g (Function.update x i a) - avg c)^2 ≤
            avg (fun z : α => (f (Function.update (Fin.cons z x) i.succ a) - c z)^2) := by
        dsimp [g]; rw [← avg_sub]
        simp only [Fin.cons_update]
        exact avg_square _
      refine (avg_mono point).trans ?_
      have comm (F : α → α → ℝ) : avg (fun a => avg (fun z => F a z)) =
          avg (fun z => avg (fun a => F a z)) := by
        simp only [avg, ← Finset.sum_div]
        rw [Finset.sum_comm]
      rw [comm]
      simpa only [avg_const] using avg_mono hc
    rw [total_var]
    push_cast
    change _ + var g ≤ _
    linarith
end
end HistogramLocalization

namespace BanicSparseFinal
open Finset
def badInsertion {N n : ℕ} (x : Fin N → Fin n) (y : Fin n) : Prop :=
  y.val = 0 ∨ y.val+1=n ∨ ∃ j, Nat.dist (x j).val y.val ≤ 1

open Classical in
theorem badInsertion_count {N n : ℕ} (x : Fin N → Fin n) :
    (univ.filter (fun y => badInsertion x y)).card ≤ 3*N+2 := by
  let B (a : Fin n) := univ.filter (fun y : Fin n => Nat.dist a.val y.val ≤ 1)
  let ends := univ.filter (fun y : Fin n => y.val=0 ∨ y.val+1=n)
  have hB (a : Fin n) : (B a).card ≤ 3 := by
    let code (y : Fin n) : Fin 3 := ⟨min 2 (y.val+1-a.val), by omega⟩
    have h := card_le_card_of_injOn (s:=B a) (t:=univ) code (fun _ _ => mem_univ _) (by
      intro y hy z hz he
      have h1 := (mem_filter.mp hy).2; have h2 := (mem_filter.mp hz).2
      change Nat.dist a.val y.val ≤ 1 at h1
      change Nat.dist a.val z.val ≤ 1 at h2
      have h3 : min 2 (y.val+1-a.val) = min 2 (z.val+1-a.val) := congrArg Fin.val he
      dsimp [Nat.dist] at h1 h2
      apply Fin.ext; omega)
    simpa using h
  have he : ends.card ≤ 2 := by
    let code (y : Fin n) : Fin 2 := ⟨min 1 y.val, by omega⟩
    have h := card_le_card_of_injOn (s:=ends) (t:=univ) code (fun _ _ => mem_univ _) (by
      intro y hy z hz hh
      have hy' : y.val = 0 ∨ y.val+1=n := (mem_filter.mp hy).2
      have hz' : z.val = 0 ∨ z.val+1=n := (mem_filter.mp hz).2
      have h3 : min 1 y.val = min 1 z.val := congrArg Fin.val hh
      apply Fin.ext; omega)
    simpa using h
  have cover : univ.filter (fun y => badInsertion x y) ⊆ ends ∪ univ.biUnion (fun i => B (x i)) := by
    intro y hy
    rcases (mem_filter.mp hy).2 with h|h|⟨j,hj⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,Or.inl h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,Or.inr h⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,hj⟩⟩)
  have bc := card_biUnion_le_card_mul univ (fun i => B (x i)) 3 (fun i _ => hB _)
  simp at bc
  have h := (card_le_card cover).trans (card_union_le ..)
  omega
end BanicSparseFinal

namespace BanicSparseFinal

open scoped BigOperators

private def countBin {N n : ℕ} (draw : Fin N → Fin n) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun j => (draw j).val = i).card

private def linearStatistic {N n : ℕ} (draw : Fin N → Fin n) : ℕ :=
  ∑ i ∈ Finset.range (n - 1),
    ((countBin draw (i + 1) : ℤ) - (countBin draw i : ℤ)).natAbs

private noncomputable def linearVariance (N n : ℕ) : ℝ :=
  let outcomes := (Finset.univ : Finset (Fin N → Fin n))
  let mean := (∑ draw ∈ outcomes, (linearStatistic draw : ℝ)) / (n : ℝ) ^ N
  (∑ draw ∈ outcomes, ((linearStatistic draw : ℝ) - mean) ^ 2) / (n : ℝ) ^ N

open Finset
private def baseCount {N n : ℕ} (x : Fin N→Fin n) (i : Fin N) (k : ℕ) : ℕ :=
  (univ.filter fun j => j≠i ∧ (x j).val=k).card

private def updateBase {N n : ℕ} (x : Fin N→Fin n) (i : Fin N) : ℕ :=
  2 + ∑ j ∈ range (n-1), ((baseCount x i (j+1):ℤ)-(baseCount x i j:ℤ)).natAbs

private theorem upd_count {N n : ℕ} (x : Fin N→Fin n) (i : Fin N) (y : Fin n) (k : ℕ) :
    countBin (Function.update x i y) k = baseCount x i k + if y.val=k then 1 else 0 := by
  classical
  unfold countBin baseCount
  simp_rw [Finset.card_filter]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [ne_eq, not_true_eq_false, false_and, ite_false, add_zero, Function.update_self]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hji := (mem_erase.mp hj).1
  simp [hji]

private def edgeMark (k j : ℕ) : ℤ :=
  (if k=j+1 then 1 else 0) + (if k=j then 1 else 0)

private theorem mark_sum {n : ℕ} (y : Fin n) :
    (∑ j ∈ range (n-1), edgeMark y.val j) =
     (if 0 < y.val then 1 else 0) + (if y.val+1 < n then 1 else 0) := by
  unfold edgeMark
  rw [sum_add_distrib]
  have ht := y.isLt
  cases h : y.val with
  | zero =>
    by_cases ha : 1 < n
    · have hb : 0 < n-1 := by omega
      simp [ha,hb]
    · have hb : n-1=0 := by omega
      simp [ha,hb]
  | succ k =>
    have hk : k < n-1 := by omega
    by_cases ha : k+1+1 < n
    · have hk' : k+1 < n-1 := by omega
      simp [hk,hk',ha]
    · have hk' : ¬k+1 < n-1 := by omega
      simp [hk,hk',ha]

private theorem update_stat_bound {N n : ℕ} (x : Fin N→Fin n) (i : Fin N) (y : Fin n) :
    |(linearStatistic (Function.update x i y) : ℤ) - updateBase x i| ≤ 4 := by
  unfold linearStatistic updateBase
  push_cast
  let d (j:ℕ) : ℤ := |(baseCount x i (j+1):ℤ)-baseCount x i j|
  let e (j:ℕ) : ℤ := |(countBin (Function.update x i y) (j+1):ℤ)-countBin (Function.update x i y) j|
  change |(∑ j ∈ range (n-1), e j) - (2 + ∑ j ∈ range (n-1), d j)| ≤ 4
  have hdiff (j:ℕ) : |e j - d j| ≤ edgeMark y.val j := by
    unfold e d edgeMark
    rw [upd_count, upd_count]
    by_cases h : y.val=j+1 <;> by_cases g : y.val=j <;> simp [h,g,abs, max_def] <;> split_ifs <;> omega
  have hm := mark_sum y
  have hu := sum_le_sum (s:=range (n-1)) fun j hj => (abs_le.mp (hdiff j)).2
  have hl := sum_le_sum (s:=range (n-1)) fun j hj => (abs_le.mp (hdiff j)).1
  rw [sum_sub_distrib] at hu hl
  rw [sum_neg_distrib] at hl
  rw [abs_le]
  split_ifs at hm <;> constructor <;> omega

private theorem update_stat_good {N n : ℕ} (x : Fin N→Fin n) (i : Fin N) (y : Fin n)
    (hlo : 0 < y.val) (hhi : y.val+1 < n)
    (hsep : ∀ j, j ≠ i → 1 < Nat.dist (x j).val y.val) :
    linearStatistic (Function.update x i y) = updateBase x i := by
  have hz (k : ℕ) (hk : Nat.dist k y.val ≤ 1) : baseCount x i k = 0 := by
    unfold baseCount
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    have := hsep j h.1
    rw [h.2] at this
    omega
  apply Int.ofNat_inj.mp
  unfold linearStatistic updateBase
  push_cast
  have hpoint (j:ℕ) :
      |(countBin (Function.update x i y) (j+1):ℤ)-countBin (Function.update x i y) j| =
       edgeMark y.val j + |(baseCount x i (j+1):ℤ)-baseCount x i j| := by
    rw [upd_count,upd_count]
    unfold edgeMark
    by_cases h : y.val=j+1
    · have g : y.val≠j := by omega
      have hzero := hz j (by simp [h,Nat.dist])
      have hz2 := hz (j+1) (by simp [h,Nat.dist])
      simp [h,hzero,hz2]
    · by_cases g : y.val=j
      · have hzero := hz (j+1) (by simp [g,Nat.dist])
        have hz2 := hz j (by simp [g,Nat.dist])
        simp [g,hzero,hz2]
      · simp [h,g]
  simp_rw [hpoint]
  rw [sum_add_distrib, mark_sum, if_pos hlo, if_pos hhi]
  norm_num

end BanicSparseFinal
namespace BanicSparseFinal
open Finset HistogramLocalization
theorem linearVariance_sparse_bound {N n : ℕ} (hn : 0 < n) :
    linearVariance N n ≤ 16 * N * (3*N+2) / n := by
  classical
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let F (x : Fin N → Fin n) := (linearStatistic x : ℝ)
  have hs := tensor_variance N (16*(3*(N:ℝ)+2)/n) F (by
    intro i x
    refine ⟨(updateBase x i : ℝ), ?_⟩
    have point (y : Fin n) : (F (Function.update x i y) - (updateBase x i : ℝ))^2 ≤
        (if badInsertion x y then 16 else 0) := by
      by_cases h : badInsertion x y
      · rw [if_pos h]
        have hc : |(linearStatistic (Function.update x i y) : ℝ) - updateBase x i| ≤ 4 := by
          exact_mod_cast update_stat_bound x i y
        obtain ⟨l,r⟩ := abs_le.mp hc
        dsimp [F]
        nlinarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)]
      · have hb := h
        simp only [badInsertion,not_or,not_exists,not_le] at hb
        have ee := update_stat_good x i y (by omega) (by have := y.isLt; omega) (fun j _ => hb.2.2 j)
        simp [F,h,ee]
    refine (avg_mono point).trans ?_
    rw [avg,Fintype.card_fin]
    have hcard : (((univ.filter (fun y => badInsertion x y)).card : ℕ) : ℝ) ≤ 3*(N:ℝ)+2 := by
      exact_mod_cast badInsertion_count x
    have hsum : (∑ y : Fin n, (if badInsertion x y then (16:ℝ) else 0)) =
        (univ.filter (fun y => badInsertion x y)).card * (16:ℝ) := by rw [← sum_filter]; simp
    rw [hsum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith)
  have eq : linearVariance N n = var F := by
    simp only [linearVariance,F,var,avg,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  rw [eq]
  calc
    _ ≤ _ := hs
    _ = _ := by ring
end BanicSparseFinal

namespace BanicSparseFinal
private abbrev recoverMax {P : ℕ → ℕ → Prop} {Q : ℝ → ℝ → ℕ → Prop}
    (_ : (type_of% @OMA.S_arxiv_2611_14735.main) =
       (∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∃ k : ℕ, 0 < k ∧ ∀ N : ℕ, k ≤ N →
           (∃ n : ℕ, P N n) ∧ Q a b N)) := P
private abbrev maxP : ℕ → ℕ → Prop := recoverMax rfl
private abbrev recoverVariance {V : ℕ → ℕ → ℝ}
    (_ : maxP = (fun N n => 2 ≤ n ∧ ∀ m : ℕ, 2 ≤ m → V N m ≤ V N n)) := V
noncomputable abbrev upstreamVariance : ℕ → ℕ → ℝ := recoverVariance rfl
theorem sparse_variance_bound {N n : ℕ} (hn : 0 < n) :
    upstreamVariance N n ≤ 16 * N * (3*N+2) / n := linearVariance_sparse_bound hn
end BanicSparseFinal
namespace BanicSparseFinal
theorem variance_at_many_bins {N n : ℕ} (hN : 2 ≤ N) (hn : 64*N ≤ n) :
    upstreamVariance N n ≤ N := by
  have hn' : 0 < n := by omega
  refine (sparse_variance_bound hn').trans ?_
  apply (div_le_iff₀ (show (0:ℝ) < n by exact_mod_cast hn')).2
  have h₁ : 2 ≤ (N:ℝ) := by exact_mod_cast hN
  have h₂ : 64*(N:ℝ) ≤ n := by exact_mod_cast hn
  have h₃ : (0:ℝ) ≤ N := by positivity
  nlinarith [mul_nonneg h₃ (sub_nonneg.mpr h₂),mul_nonneg h₃ (sub_nonneg.mpr h₁)]
theorem gaussian_limit_lower : (21/20:ℝ) < 8/3 + (4*Real.sqrt 3-12)/Real.pi := by
  have h : (1732/1000:ℝ) < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg (3:ℝ)]
  have h2 : (21/20-8/3:ℝ)*Real.pi < 4*Real.sqrt 3-12 := by linarith [Real.pi_gt_d2]
  have := (lt_div_iff₀ Real.pi_pos).mpr h2
  linarith
end BanicSparseFinal
namespace MultinomialLocalization

theorem window_of_variance_bounds
    (v : ℕ → ℕ → ℝ) (L a b d K : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hK : 0 < K)
    (N₁ : ℕ)
    (hbench : ∀ N : ℕ, N₁ ≤ N → ∃ m : ℕ, 2 ≤ m ∧
      L * N - K * Real.sqrt N ≤ v N m)
    (hbound : ∀ N : ℕ, N₁ ≤ N → ∀ n : ℕ, 2 ≤ n →
      v N n ≤ max ((L-d)*N) (L*N - a*N/n - b*n)) :
    ∃ lower upper : ℝ, 0 < lower ∧ lower ≤ upper ∧
      ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        let best := fun n : ℕ => 2 ≤ n ∧ ∀ m : ℕ, 2 ≤ m → v N m ≤ v N n
        (∃ n : ℕ, best n) ∧ ∀ n : ℕ, best n →
          lower * Real.sqrt (N : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ upper * Real.sqrt (N : ℝ) := by
  obtain ⟨J, hJ⟩ := exists_nat_gt ((K/d)^2)
  refine ⟨a/K, max (a/K) (K/b), div_pos ha hK, le_max_left _ _, max N₁ (J+1), by omega, ?_⟩
  intro N hN
  have hN₁ : N₁ ≤ N := by omega
  have hJN : J < N := by omega
  have hNN : ((K/d)^2 : ℝ) < N := hJ.trans (by exact_mod_cast hJN)
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < N))
  have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ N)
  have hratio : K/d < Real.sqrt N := Real.lt_sqrt_of_sq_lt hNN
  have hKd : K < Real.sqrt N * d := (div_lt_iff₀ hd).1 hratio
  have hgap : K * Real.sqrt N < d * N := by
    have t := mul_lt_mul_of_pos_right hKd hs
    nlinarith [t, congrArg (fun x : ℝ => d*x) hsq]
  obtain ⟨m,hm,hvm⟩ := hbench N hN₁
  have in_window (n : ℕ) (hn : 2 ≤ n) (hv : v N m ≤ v N n) :
      (a/K)*Real.sqrt N ≤ (n : ℝ) ∧ (n : ℝ) ≤ (K/b)*Real.sqrt N := by
    have h := (hvm.trans hv).trans (hbound N hN₁ n hn)
    rcases (le_max_iff.mp h) with h | h
    · exfalso; nlinarith
    · have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hp : 0 ≤ a*(N : ℝ)/n := by positivity
      have hb' : 0 ≤ b*(n : ℝ) := by positivity
      have h1 : a*(N : ℝ)/n ≤ K*Real.sqrt N := by linarith
      have h2 : b*(n : ℝ) ≤ K*Real.sqrt N := by linarith
      have h3 := (div_le_iff₀ hn').mp h1
      have h4 : a*Real.sqrt N ≤ K*n := by
        apply le_of_mul_le_mul_right (a := Real.sqrt N) _ hs
        nlinarith [h3, congrArg (fun x : ℝ => a*x) hsq]
      constructor
      · calc
          a / K * Real.sqrt N = (a * Real.sqrt N)/K := by ring
          _ ≤ n := (div_le_iff₀ hK).mpr (by linarith)
      · calc
          (n : ℝ) ≤ K * Real.sqrt N / b := (le_div_iff₀ hb).mpr (by linarith)
          _ = K / b * Real.sqrt N := by ring
  obtain ⟨B, hB⟩ := exists_nat_gt ((K/b)*Real.sqrt N)
  have finite_dom (n : ℕ) (hn : 2 ≤ n) (hv : v N m ≤ v N n) : n ∈ Finset.Icc 2 B := by
    exact Finset.mem_Icc.mpr ⟨hn, by exact_mod_cast ((in_window n hn hv).2.trans hB.le)⟩
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image (Finset.Icc 2 B) (v N) ⟨m,finite_dom m hm le_rfl⟩
  have hmz := hmax m (finite_dom m hm le_rfl)
  refine ⟨⟨z,(Finset.mem_Icc.mp hz).1,?_⟩,?_⟩
  · intro k hk
    by_cases hv : v N m ≤ v N k
    · exact hmax k (finite_dom k hk hv)
    · exact (le_of_not_ge hv).trans hmz
  · intro k hk
    have hh := in_window k hk.1 (hk.2 m hm)
    exact ⟨hh.1,hh.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le)⟩

end MultinomialLocalization

namespace MultinomialLocalization

theorem original_from_variance_envelope
    (L a b d K : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hK : 0 < K)
    (N₁ : ℕ)
    (hbench : ∀ N : ℕ, N₁ ≤ N → ∃ m : ℕ, 2 ≤ m ∧
      L * N - K * Real.sqrt N ≤ BanicSparseFinal.upstreamVariance N m)
    (hbound : ∀ N : ℕ, N₁ ≤ N → ∀ n : ℕ, 2 ≤ n →
      BanicSparseFinal.upstreamVariance N n ≤ max ((L-d)*N) (L*N - a*N/n - b*n)) :
    type_of% @OMA.S_arxiv_2611_14735.main :=
  window_of_variance_bounds BanicSparseFinal.upstreamVariance L a b d K ha hb hd hK N₁ hbench hbound

end MultinomialLocalization
namespace MultinomialLocalization

theorem original_from_nonsparse
    (a b d K : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hK : 0 < K)
    (hdsmall : d ≤ 1/20) (N₁ : ℕ) (hN₁ : 4 ≤ N₁)
    (hbench : ∀ N : ℕ, N₁ ≤ N →
      (8/3 + (4*Real.sqrt 3-12)/Real.pi) * N - K * Real.sqrt N ≤
        BanicSparseFinal.upstreamVariance N ⌈Real.sqrt (N : ℝ)⌉₊)
    (hbound : ∀ N : ℕ, N₁ ≤ N → ∀ n : ℕ, 2 ≤ n → n < 64*N →
      BanicSparseFinal.upstreamVariance N n ≤
      max ((8/3 + (4*Real.sqrt 3-12)/Real.pi-d)*N)
          ((8/3 + (4*Real.sqrt 3-12)/Real.pi)*N-a*N/n-b*n)) :
    type_of% @OMA.S_arxiv_2611_14735.main := by
  apply original_from_variance_envelope (8/3 + (4*Real.sqrt 3-12)/Real.pi) a b d K ha hb hd hK N₁
  · intro N hN
    have h : 2 ≤ Real.sqrt (N : ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).2 (by exact_mod_cast hN₁.trans hN)
    have hh := h.trans (Nat.le_ceil _)
    exact ⟨_, by exact_mod_cast hh, hbench N hN⟩
  · intro N hN n hn
    by_cases h : n < 64*N
    · exact hbound N hN n hn h
    · refine (BanicSparseFinal.variance_at_many_bins (by omega) (by omega)).trans (le_trans ?_ (le_max_left _ _))
      have hG := BanicSparseFinal.gaussian_limit_lower
      have hB : 1 ≤ 8/3 + (4*Real.sqrt 3-12)/Real.pi - d := by linarith
      simpa using mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg N : (0:ℝ) ≤ N)

end MultinomialLocalization
end

section
noncomputable section
namespace BanicEdges
open Real Filter Set MeasureTheory ProbabilityTheory OMA OMA.PoissonJumpLaw
open BanicPoissonTail
open scoped NNReal Topology

theorem original_from_compact_and_small_bins
    (D : ℝ) (hD : D < gaussianPlateau)
    (compact : ∀ t : ℝ≥0, (1/64 : ℝ) ≤ (t:ℝ) → (t:ℝ) ≤ 400 →
      profile t ≤ D)
    (small : ∃ e : ℝ, 0 < e ∧ ∃ k : ℕ, ∀ {N n : ℕ}, k ≤ N → 2 ≤ n → n<16 →
      officialVariance N n ≤ (gaussianPlateau-e)*N) :
    type_of% @OMA.S_arxiv_2611_14735.main := by
  obtain ⟨T,hT,L,hL,hbench,hdense⟩ := benchmark_and_dense
  obtain ⟨e,he,k,hsmall⟩ := small
  let g := gaussianPlateau - D
  have hg : 0 < g := sub_pos.2 hD
  have hTpos : 0<(T:ℝ) := by
    have hh : 400 ≤ (T:ℝ) := by exact_mod_cast hT
    linarith
  let d := min (1/20:ℝ) (min e (min (g/2) (1/(120*(T:ℝ)))))
  have hd : 0 < d := by dsimp [d];positivity
  have d1 : d ≤ 1/20 := min_le_left _ _
  have d2 : d ≤ e := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : d ≤ g/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have d4 : d ≤ 1/(120*(T:ℝ)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨j,hj⟩ := exists_nat_gt (F1constant/d)
  let N₁ := max L (max k j)
  apply MultinomialLocalization.original_from_nonsparse (edgeLossc/2) (1/60) d benchmarkC
      (div_pos edgeLossc_pos (by norm_num)) (by norm_num) hd benchmarkC_pos d1 N₁
      (show 4 ≤ N₁ from (by omega : 4 ≤ L).trans (le_max_left _ _))
  · intro N hN
    exact hbench N ((le_max_left _ _).trans hN)
  · intro N hN n hn hn64
    change officialVariance N n ≤ max ((gaussianPlateau-d)*N)
      (gaussianPlateau*N-(edgeLossc/2)*N/n-(1/60)*n)
    have hN6 : 6 ≤ N := hL.trans ((le_max_left _ _).trans hN)
    have hNk : k ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    have hNj : j ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
    have hN0 : 0<(N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hn0 : 0<(n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    by_cases hs : n<16
    · refine (hsmall hNk hn hs).trans ((mul_le_mul_of_nonneg_right (by linarith only [d2]) hN0.le).trans (le_max_left _ _))
    have h16 : 16 ≤ n := by omega
    let t : ℝ≥0 := (N:ℝ≥0)/n
    have ht' : (t:ℝ)=(N:ℝ)/n := rfl
    have ht : 0<(t:ℝ) := by rw [ht'];exact div_pos hN0 hn0
    by_cases large : T ≤ t
    · exact (hdense hN6 h16 large).trans (le_max_right _ _)
    have htl : (1/64 : ℝ) ≤ (t:ℝ) := by
      rw [ht']
      apply (le_div_iff₀ hn0).2
      have hh : (n:ℝ)<64*(N:ℝ) := by exact_mod_cast hn64
      linarith
    have prof : profile t ≤ gaussianPlateau-2*d := by
      by_cases inCell : (t:ℝ) ≤ 400
      · have h := compact t htl inCell
        dsimp [g] at d3;linarith only [d3,h]
      · have h := (actual_large_profile t (le_of_not_ge inCell)).2
        have hle : (t:ℝ) ≤ T := by exact_mod_cast (not_le.1 large).le
        have hv : 1/(60*(T:ℝ)) ≤ 1/(60*(t:ℝ)) := by
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        have half : (2:ℝ)*(1/(120*(T:ℝ)))=1/(60*(T:ℝ)) := by ring
        linarith only [h,d4,hv,half]
    have cerr : F1constant/(N:ℝ) ≤ d := by
      apply (div_le_iff₀ hN0).2
      have hj' := (div_lt_iff₀ hd).1 hj
      have hk' := mul_le_mul_of_nonneg_right (by exact_mod_cast hNj : (j:ℝ) ≤ N) hd.le
      nlinarith only [hj',hk']
    have hcmp := (abs_le.mp (actual_original_F1 hN6 h16 hn64.le)).2
    have hp : 0 ≤ oneEdgeP t := variance_nonneg _ _
    have hq : 0 ≤ sharedQ t := variance_nonneg _ _
    have non : 0 ≤ (oneEdgeP t+4*sharedQ t)/(N:ℝ) := by positivity
    change officialVariance N n/N-(profile t-(oneEdgeP t+4*sharedQ t)/N) ≤ F1constant/N at hcmp
    exact ((div_le_iff₀ hN0).1 (by linarith only [hcmp,prof,cerr,non] :
      officialVariance N n/N ≤ gaussianPlateau-d)).trans (le_max_left _ _)

end BanicEdges
end
end

section
noncomputable section
namespace BanicEdges
open Real Filter Set MeasureTheory ProbabilityTheory OMA OMA.PoissonJumpLaw
open BanicPoissonTail
open scoped NNReal Topology

theorem checker_threshold_below_plateau : (105226/100000 : ℝ) < gaussianPlateau := by
  have hs : (17320508 : ℝ)/10000000 < sqrt 3 := by
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),sqrt_nonneg 3]
  have hp := Real.pi_gt_d6
  unfold gaussianPlateau
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ Real.pi_pos]
  linarith

end BanicEdges
end
end

section
namespace OMA.PrefixPoisson
open MeasureTheory
open scoped ENNReal

noncomputable def Eexp {α : Type*} (p : PMF α) (f : α → ℝ≥0∞) : ℝ≥0∞ := ∑' x, p x * f x

lemma Eexp_mono {α : Type*} (p : PMF α) {f g : α→ℝ≥0∞} (h : ∀x,f x ≤ g x) : Eexp p f ≤ Eexp p g :=
  ENNReal.tsum_le_tsum fun x => mul_le_mul_of_nonneg_left (h x) (by positivity)

lemma Eexp_bind {α β : Type*} (p : PMF α) (K : α→PMF β) (f : β→ℝ≥0∞) :
    Eexp (p.bind K) f = Eexp p (fun x => Eexp (K x) f) := by
  unfold Eexp
  simp only [PMF.bind_apply,←ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  simp only [mul_assoc,ENNReal.tsum_mul_left]

lemma Eexp_map {α β : Type*} (p : PMF α) (k : α→β) (f : β→ℝ≥0∞) :
    Eexp (p.map k) f = Eexp p (fun x => f (k x)) := by
  classical
  unfold Eexp
  simp only [PMF.map_apply,←ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro x
  rw [tsum_eq_single (k x)]
  · simp
  · intro b hb;simp [hb]

lemma Eexp_lintegral {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    (p : PMF α) (f : α→ℝ≥0∞) : Eexp p f = ∫⁻ x, f x ∂p.toMeasure := by
  rw [lintegral_countable']
  unfold Eexp
  apply tsum_congr
  intro x
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),mul_comm]

lemma Eexp_smul {α : Type*} (p : PMF α) (C : ℝ≥0∞) (f : α→ℝ≥0∞) :
    Eexp p (fun x => C*f x) = C*Eexp p f := by
  unfold Eexp; rw [←ENNReal.tsum_mul_left];congr 1;funext;ring

lemma Eexp_uniform {α : Type*} [Fintype α] [Nonempty α] (F : α → ℝ) (h : ∀a,0 ≤ F a) :
    Eexp (PMF.uniformOfFintype α) (fun x => ENNReal.ofReal (F x)) = ENNReal.ofReal ((∑ x,F x)/(Fintype.card α:ℝ)) := by
  unfold Eexp
  simp only [tsum_fintype,PMF.uniformOfFintype_apply,←Finset.mul_sum]
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos : 0 < (Fintype.card α : ℝ)),ENNReal.ofReal_sum_of_nonneg (fun i _ => h i)]
  simp [div_eq_mul_inv,mul_comm]

end OMA.PrefixPoisson
end

section
namespace OMA.PrefixPoisson
open Finset
open scoped BigOperators

abbrev Word (n k : ℕ) := Fin k → Fin n
noncomputable def wordE {n k : ℕ} (f : Word n k → ℝ) := (∑ w, f w)/(n:ℝ)^k
noncomputable def bump {n : ℕ} (a i : Fin n) : ℝ := if i=a then 1 else 0
noncomputable def J {n : ℕ} (a b i : Fin n) := bump a i - bump b i
noncomputable def edge {n k : ℕ} (a b : Fin n) (w : Word n k) := ∑ j, J a b (w j)

lemma j_sum {n : ℕ} (a b : Fin n) : (∑ i, J a b i) = 0 := by simp [J,bump,sum_sub_distrib]
lemma j_sq_sum {n : ℕ} (a b : Fin n) (h : a≠b) : (∑ i, (J a b i)^2) = 2 := by
  have hh (i : Fin n) : (J a b i)^2 = bump a i+bump b i := by
    by_cases ha : i=a <;> by_cases hb : i=b <;> simp_all [J,bump] <;> norm_num
  simp_rw [hh]
  norm_num [bump,sum_add_distrib]

lemma head_avg {n k : ℕ} (f : Word n (k+1) → ℝ) :
    wordE f = (∑ i : Fin n, wordE (fun w : Word n k => f (Fin.cons i w)))/(n:ℝ) := by
  unfold wordE
  let e := Fin.consEquiv (fun _ : Fin (k+1) => Fin n)
  rw [←e.sum_comp f,Fintype.sum_prod_type]
  simp only [e,Fin.consEquiv,Equiv.coe_fn_mk,←Finset.sum_div, pow_succ,div_div]

lemma edge_cons {n k : ℕ} (a b i : Fin n) (w : Word n k) : edge a b (Fin.cons i w) = J a b i + edge a b w := by simp [edge,Fin.sum_univ_succ]

theorem word_shift_square {n : ℕ} (hn : 0 < n) (a b : Fin n) (hab : a≠b) (k : ℕ) (y : ℝ) :
    wordE (fun w : Word n k => (y+edge a b w)^2) = y^2 + 2*(k:ℝ)/n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  induction k generalizing y with
  | zero => simp [wordE,edge]
  | succ k ih =>
    rw [head_avg]
    simp_rw [edge_cons,←add_assoc,ih]
    have he (i : Fin n) : (y+J a b i)^2 + 2*(k:ℝ)/n =
        (y^2+2*(k:ℝ)/n) + 2*y*J a b i + (J a b i)^2 := by ring
    simp_rw [he]
    rw [sum_add_distrib,sum_add_distrib,←mul_sum,j_sum,j_sq_sum a b hab]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_zero,add_zero,Nat.cast_succ]
    field_simp
    <;> ring

lemma word_square {n k : ℕ} (hn : 0 < n) (a b : Fin n) (hab : a≠b) :
    wordE (fun w : Word n k => (edge a b w)^2) = 2*(k:ℝ)/n := by simpa using word_shift_square hn a b hab k 0

lemma edge_append {n k l : ℕ} (a b : Fin n) (w : Word n k) (v : Word n l) :
    edge a b (Fin.append w v) = edge a b w + edge a b v := by
  simp only [edge,Fin.sum_univ_add,Fin.append_left,Fin.append_right]

noncomputable def graphTV {n k : ℕ} {ι : Type*} [Fintype ι] (A B : ι → Fin n) (w : Word n k) := ∑ i, |edge (A i) (B i) w|

lemma tv_delta {n k l : ℕ} {ι : Type*} [Fintype ι] (A B : ι → Fin n) (w : Word n k) (v : Word n l) :
    (graphTV A B (Fin.append w v)-graphTV A B w)^2 ≤ (Fintype.card ι:ℝ)*∑ i, (edge (A i) (B i) v)^2 := by
  let f (i : ι) := edge (A i) (B i) w
  let g (i : ι) := edge (A i) (B i) v
  have h : |graphTV A B (Fin.append w v)-graphTV A B w| ≤ ∑ i, |g i| := by
    simp only [graphTV,edge_append,←sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    simpa only [add_sub_cancel_left] using abs_abs_sub_abs_le_abs_sub (f i+g i) (f i)
  have hh := (sq_le_sq₀ (abs_nonneg _) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))).mpr h
  rw [sq_abs] at hh
  exact hh.trans (by simpa only [Finset.card_univ,sq_abs] using sq_sum_le_card_mul_sum_sq (s:=(univ : Finset ι)) (f:=fun i => |g i|))

lemma wordE_le {n k : ℕ} {f g : Word n k→ℝ} (h : ∀w,f w ≤ g w) :
    wordE f ≤ wordE g := div_le_div_of_nonneg_right (sum_le_sum fun w _ => h w) (by positivity)
lemma wordE_sum {n k : ℕ} {ι : Type*} [Fintype ι] (f : ι → Word n k → ℝ) :
    wordE (fun w => ∑ i, f i w) = ∑ i, wordE (f i) := by unfold wordE;rw [sum_comm,sum_div]
lemma wordE_mul {n k : ℕ} (c : ℝ) (f : Word n k → ℝ) : wordE (fun w => c*f w) = c*wordE f := by unfold wordE;rw [←mul_sum,mul_div_assoc]

theorem prefix_conditional {n k l : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] (A B : ι→Fin n)
    (hab : ∀i,A i≠B i) (w : Word n k) :
    wordE (fun v : Word n l => (graphTV A B (Fin.append w v) - graphTV A B w)^2) ≤
      (Fintype.card ι:ℝ)^2*(2*(l:ℝ)/n) := by
  apply (wordE_le (tv_delta A B w)).trans_eq
  rw [wordE_mul,wordE_sum]
  simp only [word_square hn _ _ (hab _),sum_const,card_univ,nsmul_eq_mul]
  ring

end OMA.PrefixPoisson
end

section
namespace OMA.PrefixPoisson
open Finset MvPolynomial
open MeasureTheory ProbabilityTheory OMA.JointPoisson
open scoped BigOperators NNReal

noncomputable def counts {n k : ℕ} (w : Word n k) : Fin n →₀ ℕ := ∑ i, Finsupp.single (w i) 1
noncomputable def hist {n k : ℕ} (w : Word n k) : Fin n → ℕ := counts w

lemma word_monomial {n k : ℕ} (w : Word n k) :
    (∏ j, (X (w j) : MvPolynomial (Fin n) ℕ)) = monomial (counts w) 1 := by
  have H (s : Finset (Fin k)) : (∏ j∈s, (X (w j) : MvPolynomial (Fin n) ℕ)) = monomial (∑ j∈s, Finsupp.single (w j) 1) 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [prod_insert ha,sum_insert ha,ih]; change monomial _ 1 * monomial _ 1 = _;rw [monomial_mul,one_mul]
  exact H univ

lemma word_poly (n k : ℕ) :
    (∑ w : Word n k, (monomial (counts w) 1 : MvPolynomial (Fin n) ℕ)) = (∑ i : Fin n, X i)^k := by
  simp_rw [←word_monomial]
  have h := Fintype.prod_sum (fun (_ : Fin k) (i : Fin n) => (X i : MvPolynomial (Fin n) ℕ))
  simpa using h.symm

lemma word_count (n k : ℕ) (x : Fin n → ℕ) :
    (∑ w : Word n k, if hist w=x then 1 else 0 : ℕ) =
      if total x=k then Nat.multinomial univ x else 0 := by
  let d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm x
  have hd : (d : Fin n → ℕ) = x := Finsupp.equivFunOnFinite.apply_symm_apply x
  have htest (w : Word n k) : counts w = d ↔ hist w = x := by
    rw [←hd]
    exact Finsupp.ext_iff.trans funext_iff.symm
  have hsum : d.sum (fun _ m => m) = total x := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact congrArg (fun f : Fin n→ℕ => ∑ i, f i) hd
  have hmul : d.multinomial = Nat.multinomial univ x := by
    rw [Finsupp.multinomial_eq_of_support_subset (s:=univ) (by simp),hd]
  have h := congrArg (MvPolynomial.coeff d) (word_poly n k)
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,htest,MvPolynomial.coeff_sum_X_pow_of_fintype,hsum,hmul] at h
  exact h

lemma word_atom (n k : ℕ) (x : Fin n→ℕ) :
    wordE (fun w : Word n k => if hist w=x then (1:ℝ) else 0) =
    if total x=k then (Nat.multinomial univ x:ℝ)/(n:ℝ)^k else 0 := by
  unfold wordE
  have h := congrArg (fun z : ℕ => (z:ℝ)) (word_count n k x)
  push_cast at h
  rw [h];split_ifs <;> simp

lemma factor_identity {n : ℕ} (x : Fin n→ℕ) :
    (Nat.multinomial univ x:ℝ) / ((total x).factorial:ℝ) = coefficient x := by
  have hh := Nat.multinomial_spec univ x
  have h : (∏ i, ((x i).factorial:ℝ))*(Nat.multinomial univ x:ℝ) = ((total x).factorial:ℝ) := by exact_mod_cast hh
  have hp : 0 < ∏ i, ((x i).factorial:ℝ) := prod_pos (fun _ _ => by positivity)
  have hd : 0 < ((total x).factorial:ℝ) := by positivity
  unfold coefficient
  rw [prod_inv_distrib]
  field_simp
  linarith

theorem poissonized_word_mass {n : ℕ} (hn : 0 < n) (t : ℝ≥0) (x : Fin n→ℕ) :
    (∑' k : ℕ, (poissonMeasure ((n:ℝ≥0)*t)).real {k} *
      wordE (fun w : Word n k => if hist w=x then (1:ℝ) else 0)) = (law n t).real {x} := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  simp_rw [word_atom]
  rw [tsum_eq_single (total x) (fun k hk => by simp [Ne.symm hk]),if_pos rfl,law_atom,poissonMeasure_real_singleton,prob,←factor_identity x]
  push_cast
  rw [mul_pow]
  field_simp

end OMA.PrefixPoisson
end

section
namespace OMA.PrefixPoisson
open MeasureTheory ProbabilityTheory OMA.JointPoisson
open scoped NNReal ENNReal BigOperators

noncomputable def histPMF (n k : ℕ) [NeZero n] : PMF (Counts n) :=
  (PMF.uniformOfFintype (Word n k)).map hist

lemma histPMF_atom (n k : ℕ) [NeZero n] (x : Counts n) : ((histPMF n k) x).toReal =
    wordE (fun w : Word n k => if hist w=x then (1:ℝ) else 0) := by
  classical
  rw [histPMF,PMF.map_apply,ENNReal.tsum_toReal_eq (fun w => by split_ifs <;> simp [NeZero.ne n]),tsum_fintype,wordE]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : hist w=x
  · simp [h,Fintype.card_fun]
  · simp [h,Ne.symm h]

theorem mixed_hist_law (n : ℕ) [NeZero n] (t : ℝ≥0) :
    ((poissonMeasure ((n:ℝ≥0)*t)).toPMF.bind (fun k => histPMF n k)) = (law n t).toPMF := by
  ext x
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [PMF.bind_apply, ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  simp only [ENNReal.toReal_mul,histPMF_atom,Measure.toPMF_apply]
  exact poissonized_word_mass (NeZero.pos n) t x

lemma uniform_equiv {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext y
  rw [PMF.map_apply,tsum_eq_single (e.symm y)]
  · simp [Fintype.card_congr e]
  · intro x hx
    have hy : y ≠ e x := by
      intro h
      exact hx (by rw [h,e.symm_apply_apply])
    simp [hy]

lemma uniform_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    (PMF.uniformOfFintype (α × β)).map Prod.fst = PMF.uniformOfFintype α := by
  classical
  ext a
  rw [PMF.map_apply,tsum_fintype,Fintype.sum_prod_type]
  simp only [PMF.uniformOfFintype_apply,Fintype.card_prod,Nat.cast_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp_rw [mul_ite,mul_zero]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  have hb : (Fintype.card β : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [ENNReal.mul_inv (by simp) (by simp),←mul_assoc,mul_comm _ (Fintype.card α : ℝ≥0∞)⁻¹,mul_assoc,ENNReal.mul_inv_cancel hb (by simp),mul_one]

noncomputable def forwardPair (n k l : ℕ) [NeZero n] : PMF (Counts n × Counts n) :=
  (PMF.uniformOfFintype (Word n k × Word n l)).map (fun p => (hist p.1,hist (Fin.append p.1 p.2)))

lemma forward_fst (n k l : ℕ) [NeZero n] : (forwardPair n k l).map Prod.fst = histPMF n k := by
  unfold forwardPair histPMF
  rw [PMF.map_comp]
  change (PMF.uniformOfFintype (Word n k × Word n l)).map (hist ∘ Prod.fst) = _
  rw [←PMF.map_comp,uniform_fst]

lemma forward_snd (n k l : ℕ) [NeZero n] : (forwardPair n k l).map Prod.snd = histPMF n (k+l) := by
  unfold forwardPair histPMF
  rw [PMF.map_comp]
  change (PMF.uniformOfFintype (Word n k × Word n l)).map (hist ∘ ((Fin.appendEquiv k l) : _ → Word n (k+l))) = _
  rw [←PMF.map_comp,uniform_equiv]

noncomputable def conditionalCoupling (n N k : ℕ) [NeZero n] : PMF (Counts n × Counts n) :=
  if N ≤ k then forwardPair n N (k-N) else (forwardPair n k (N-k)).map Prod.swap

lemma conditional_fst (n N k : ℕ) [NeZero n] : (conditionalCoupling n N k).map Prod.fst = histPMF n N := by
  unfold conditionalCoupling
  split_ifs with h
  · exact forward_fst _ _ _
  · rw [PMF.map_comp]
    change (forwardPair n k (N-k)).map Prod.snd = _
    rw [forward_snd, Nat.add_sub_of_le (by omega)]
lemma conditional_snd (n N k : ℕ) [NeZero n] : (conditionalCoupling n N k).map Prod.snd = histPMF n k := by
  unfold conditionalCoupling
  split_ifs with h
  · rw [forward_snd,Nat.add_sub_of_le h]
  · rw [PMF.map_comp]
    exact forward_fst _ _ _

noncomputable def coupled (n N : ℕ) [NeZero n] (t : ℝ≥0) : PMF (Counts n × Counts n) :=
  (poissonMeasure ((n:ℝ≥0)*t)).toPMF.bind (fun k => conditionalCoupling n N k)

theorem coupled_fixed (n N : ℕ) [NeZero n] (t : ℝ≥0) : (coupled n N t).map Prod.fst = histPMF n N := by
  rw [coupled,PMF.map_bind];simp_rw [conditional_fst];rw [PMF.bind_const]

theorem coupled_poisson (n N : ℕ) [NeZero n] (t : ℝ≥0) : (coupled n N t).map Prod.snd = (law n t).toPMF := by
  rw [coupled,PMF.map_bind];simp_rw [conditional_snd];exact mixed_hist_law n t

end OMA.PrefixPoisson
end

section
namespace OMA.PrefixPoisson
open MeasureTheory ProbabilityTheory OMA.JointPoisson OMA.SkellamEdge
open scoped BigOperators NNReal ENNReal

noncomputable def countTV {n : ℕ} {ι : Type*} [Fintype ι] (A B : ι → Fin n) (x : Counts n) : ℝ := ∑ i, |(x (A i):ℝ)-(x (B i):ℝ)|

lemma edge_counts {n k : ℕ} (A B : Fin n) (w : Word n k) :
    edge A B w = (hist w A : ℝ) - (hist w B:ℝ) := by
  simp only [hist,counts,Finsupp.finsetSum_apply,Finsupp.single_apply,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,edge,J,bump,Finset.sum_sub_distrib]

lemma graphTV_counts {n k : ℕ} {ι : Type*} [Fintype ι] (A B : ι → Fin n) (w : Word n k) :
    graphTV A B w = countTV A B (hist w) := by simp only [graphTV,countTV,edge_counts]

noncomputable def cost {n : ℕ} {ι : Type*} [Fintype ι] (A B : ι → Fin n) (p : Counts n × Counts n) :=
  (countTV A B p.1 - countTV A B p.2)^2

lemma cost_nonneg {n : ℕ} {ι : Type*} [Fintype ι] (A B : ι → Fin n) (p : Counts n × Counts n) :
    0 ≤ cost A B p := sq_nonneg _

lemma cost_swap {n : ℕ} {ι : Type*} [Fintype ι] (A B : ι → Fin n) (p : Counts n × Counts n) :
    cost A B p.swap = cost A B p := by unfold cost;dsimp; ring

lemma wordE_const {n k : ℕ} [NeZero n] (c : ℝ) : wordE (fun _ : Word n k => c) = c := by
  simp [wordE, Fintype.card_fun,NeZero.ne n]

lemma double_avg {n k l : ℕ} (f : Word n k × Word n l → ℝ) :
    (∑p,f p) / (Fintype.card (Word n k × Word n l) : ℝ) = wordE (fun w : Word n k => wordE (fun v : Word n l => f (w,v))) := by
  unfold wordE
  rw [Fintype.sum_prod_type,Fintype.card_prod]
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,←Finset.sum_div,div_div]
  ring

lemma Eexp_forward_bound {n : ℕ} [NeZero n] {ι : Type*} [Fintype ι] (A B : ι→Fin n)
    (hab : ∀i,A i ≠ B i) (k l : ℕ) :
    Eexp (forwardPair n k l) (fun p => ENNReal.ofReal (cost A B p)) ≤ ENNReal.ofReal ((Fintype.card ι:ℝ)^2*(2*(l:ℝ)/n)) := by
  rw [forwardPair, Eexp_map, Eexp_uniform _ (fun p => cost_nonneg _ _ _),double_avg]
  apply ENNReal.ofReal_le_ofReal
  have h (w : Word n k) : wordE (fun v : Word n l => cost A B (hist w,hist (Fin.append w v))) ≤
      (Fintype.card ι:ℝ)^2*(2*(l:ℝ)/n) := by
    unfold cost
    simp only [←graphTV_counts]
    have hswap (v : Word n l) : (graphTV A B w - graphTV A B (Fin.append w v))^2 = (graphTV A B (Fin.append w v) - graphTV A B w)^2 := by ring
    simp_rw [hswap];exact prefix_conditional (NeZero.pos n) A B hab w
  exact (wordE_le h).trans_eq (wordE_const _)

lemma Eexp_conditional_bound {n : ℕ} [NeZero n] {ι : Type*} [Fintype ι] (A B : ι→Fin n)
    (hab : ∀i,A i ≠ B i) (N k : ℕ) :
    Eexp (conditionalCoupling n N k) (fun p => ENNReal.ofReal (cost A B p)) ≤
      ENNReal.ofReal ((2*(Fintype.card ι:ℝ)^2/n)*|(k:ℝ)-N|) := by
  unfold conditionalCoupling
  split_ifs with h
  · refine (Eexp_forward_bound A B hab N (k-N)).trans_eq ?_
    rw [Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    congr 1;ring
  · rw [Eexp_map];simp_rw [cost_swap]
    refine (Eexp_forward_bound A B hab k (N-k)).trans_eq ?_
    have hh : k ≤ N := by omega
    rw [Nat.cast_sub hh,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hh))]
    congr 1;ring

theorem poisson_abs_deviation (N : ℕ) :
    (∫ k : ℕ, |(k:ℝ)-N| ∂poissonMeasure (N:ℝ≥0)) ≤ Real.sqrt (N:ℝ) := by
  let ν := poissonMeasure (N:ℝ≥0)
  let f (k:ℕ) := |(k:ℝ)-N|
  have hsq : Integrable (fun k => f k^2) ν := by
    simp only [f,sq_abs];exact centered_sq_int (N:ℝ≥0)
  have h2 := (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr hsq
  have hh := variance_nonneg f ν
  rw [variance_eq_sub h2] at hh
  have he : (∫ k, (f^2) k ∂ν) = N := by
    simp only [Pi.pow_apply,f,sq_abs];exact centered_sq_integral (N:ℝ≥0)
  rw [he] at hh
  exact Real.le_sqrt_of_sq_le (sub_nonneg.mp hh)

theorem prefix_squared_cost {n : ℕ} [NeZero n] {ι : Type*} [Fintype ι] (A B : ι→Fin n)
    (hab : ∀i,A i ≠ B i) (N : ℕ) (t : ℝ≥0) (hNt : (n:ℝ≥0)*t=N) :
    (∫ p, cost A B p ∂(coupled n N t).toMeasure) ≤ (2*(Fintype.card ι:ℝ)^2/n)*Real.sqrt (N:ℝ) := by
  let c := 2*(Fintype.card ι:ℝ)^2/n
  have hc : 0 ≤ c := by unfold c; positivity
  let ν := poissonMeasure (N:ℝ≥0)
  have hi : Integrable (fun k : ℕ => |(k:ℝ)-N|) ν := (centered_int (N:ℝ≥0)).abs
  have he : Eexp ν.toPMF (fun k : ℕ => ENNReal.ofReal |(k:ℝ)-N|) =
      ENNReal.ofReal (∫ k:ℕ, |(k:ℝ)-N| ∂ν) := by
    rw [Eexp_lintegral,Measure.toPMF_toMeasure,ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => abs_nonneg _)]
  have hcost : Eexp (coupled n N t) (fun p => ENNReal.ofReal (cost A B p)) ≤ ENNReal.ofReal (c*Real.sqrt (N:ℝ)) := by
    have hν : (poissonMeasure ((n:ℝ≥0)*t)).toPMF = ν.toPMF := congrArg (fun r : ℝ≥0 => (poissonMeasure r).toPMF) hNt
    rw [coupled,hν,Eexp_bind]
    refine (Eexp_mono _ (Eexp_conditional_bound A B hab N)).trans ?_
    change Eexp ν.toPMF (fun k : ℕ => ENNReal.ofReal (c*|(k:ℝ)-N|)) ≤ _
    simp_rw [ENNReal.ofReal_mul hc]
    rw [Eexp_smul,he]
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (poisson_abs_deviation N)) (by positivity)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (cost_nonneg A B)) Measurable.of_discrete.aestronglyMeasurable,←Eexp_lintegral]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcost).trans_eq (ENNReal.toReal_ofReal (mul_nonneg hc (Real.sqrt_nonneg _)))

end OMA.PrefixPoisson
end

section
namespace BanicShortFixed
open Real MeasureTheory ProbabilityTheory OMA.PrefixPoisson OMA.JointPoisson
open scoped BigOperators NNReal Topology
noncomputable section

lemma young_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    variance X μ ≤ (101/100:ℝ) * variance Y μ + 101 * ∫ p, (X p-Y p)^2 ∂μ := by
  let D := X-Y
  have hD : MemLp D 2 μ := hX.sub hY
  have hv := variance_nonneg (Y-(fun p => 100*D p)) μ
  rw [variance_sub hY (hD.const_mul 100),covariance_const_mul_right,variance_const_mul] at hv
  have hp : X = Y+D := by funext x;dsimp [D];ring
  have h := variance_le_expectation_sq hD.1
  change variance D μ ≤ ∫ p, (X p-Y p)^2 ∂μ at h
  calc
    _ = variance Y μ + 2*covariance Y D μ + variance D μ := by
      conv_lhs => rw [hp,variance_add hY hD]
    _ ≤ _ := by linarith

private def edge {n:ℕ} (i j:Fin n) (x:Counts n) : ℝ := |(x i:ℝ)-x j|
private lemma edge_l2 {n:ℕ} (t:ℝ≥0) (ht:0<(t:ℝ)) (i j:Fin n) :
    MemLp (edge i j) 2 (law n t) := by
  apply memLp_two_polygrowth t ht 1 1
  intro x
  have he (a:Fin n) : (x a:ℝ) ≤ total x := by
    exact_mod_cast Finset.single_le_sum (f:=x) (fun k _ => Nat.zero_le (x k)) (Finset.mem_univ a)
  simp only [edge,abs_abs,pow_one,one_mul]
  apply abs_le.mpr
  constructor <;> linarith [he i,he j,Nat.cast_nonneg (α:=ℝ) (x i),Nat.cast_nonneg (α:=ℝ) (x j)]

private lemma evalLaw {n:ℕ} (t:ℝ≥0) (i:Fin n) :
    HasLaw (fun x : Counts n => x i) (poissonMeasure t) (law n t) :=
  ⟨(measurable_pi_apply i).aemeasurable,(measurePreserving_eval (fun _ : Fin n => poissonMeasure t) i).map_eq⟩
private lemma evalIndep {n:ℕ} (t:ℝ≥0) :
    iIndepFun (fun (i:Fin n) (x:Counts n) => x i) (law n t) :=
  iIndepFun_pi (μ := fun _ : Fin n => poissonMeasure t) (X := fun _ => id) (fun _ => aemeasurable_id)
private lemma avg_edge {n:ℕ} (t:ℝ≥0) {i j:Fin n} (hij:i≠j) :
    (∫ p, edge i j p ∂law n t) = meanEdge t := by
  have h := ((evalIndep t).indepFun hij).hasLaw_prod (evalLaw t i) (evalLaw t j)
  exact h.integral_comp (f:=oneEdge) (measurable_of_countable _).aestronglyMeasurable

private lemma incident_moment {n:ℕ} (t:ℝ≥0) {i j k:Fin n} (h₁:i≠j) (h₂:i≠k) (h₃:j≠k) :
    (∫ x, edge i j x*edge i k x ∂law n t) = testMean incident t := by
  let f : Fin 3 → Fin n := ![i,j,k]
  have hf : f.Injective := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f]
  have h := (evalIndep t).precomp hf
  have H : HasLaw (fun x : Counts n => fun a => x (f a)) (law 3 t) (law n t) := by
    refine ⟨(measurable_of_countable _).aemeasurable, ?_⟩
    have hh := h.map_fun_eq_pi_map (fun a => (measurable_pi_apply (f a)).aemeasurable)
    exact hh.trans (congrArg Measure.pi (funext fun a => (evalLaw t (f a)).map_eq))
  rw [←integral_eq_testMean]
  have e0 : f 0=i := rfl
  have e1 : f 1=j := rfl
  have e2 : f 2=k := rfl
  simpa only [Function.comp_apply,incident,edgePair,OMA.JointPoisson.edge,edge,e0,e1,e2] using H.integral_comp (f:=incident) (measurable_of_countable _).aestronglyMeasurable

private lemma p_orth {n:ℕ} (t:ℝ≥0) (ht:0<(t:ℝ)) (i j k l:Fin n)
    (h₁ : i≠k) (h₂ : i≠l) (h₃ : j≠k) (h₄ : j≠l) :
    covariance (edge i j) (edge k l) (law n t) = 0 := by
  have h := (evalIndep t).indepFun_prodMk_prodMk (fun a => measurable_pi_apply a) i j k l h₁ h₂ h₃ h₄
  exact (h.comp (measurable_of_countable oneEdge) (measurable_of_countable oneEdge)).covariance_eq_zero
    (edge_l2 t ht i j) (edge_l2 t ht k l)

private lemma p_adj {n:ℕ} (t:ℝ≥0) (ht:0<(t:ℝ)) {i j k:Fin n}
    (h₁:i≠j) (h₂:i≠k) (h₃:j≠k) :
    covariance (edge i j) (edge i k) (law n t) = testMean incident t - (meanEdge t)^2 := by
  rw [covariance_eq_sub (edge_l2 t ht i j) (edge_l2 t ht i k),avg_edge t h₁,avg_edge t h₂]
  simpa only [Pi.mul_apply, ←sq] using congrArg (fun v : ℝ => v-meanEdge t*meanEdge t) (incident_moment t h₁ h₂ h₃)

private lemma p_same {n:ℕ} (t:ℝ≥0) (ht:0<(t:ℝ)) {i j:Fin n} (h:i≠j) :
    covariance (edge i j) (edge i j) (law n t) = 2*(t:ℝ) - (meanEdge t)^2 := by
  rw [covariance_self (edge_l2 t ht i j).aemeasurable,variance_eq_sub (edge_l2 t ht i j),avg_edge t h]
  simp only [Pi.pow_apply,edge,sq_abs,(difference_moments t ht h).1]

private theorem flip {n:ℕ} (a b:Fin n) : edge a b = edge b a := by
  funext x; exact abs_sub_comm _ _

private def chain {n:ℕ} (i:ℕ) (x:Counts n) : ℝ :=
  if h:i < n-1 then edge ⟨i,by omega⟩ ⟨i+1,by omega⟩ x else 0

private lemma chain_valid {n i:ℕ} (hi:i < n-1) : chain (n:=n) i = edge ⟨i,by omega⟩ ⟨i+1,by omega⟩ := by
  funext x;simp [chain,hi]

private lemma ordered {n:ℕ} (t:ℝ≥0) (ht:0<(t:ℝ)) (i j:ℕ)
    (hi:i < n-1) (hj:j < n-1) (hij:i ≤ j) :
    covariance (chain (n:=n) i) (chain j) (law n t) =
      if i=j then 2*(t:ℝ)-(meanEdge t)^2 else if Nat.dist i j=1 then testMean incident t-(meanEdge t)^2 else 0 := by
  by_cases e:i=j
  · subst j;rw [if_pos rfl,chain_valid hi];exact p_same t ht
      (show (⟨i,by omega⟩:Fin n)≠⟨i+1,by omega⟩ by simp [Fin.ext_iff])
  rw [if_neg e]
  by_cases a:Nat.dist i j=1
  · rw [if_pos a]
    have v:j=i+1 := by unfold Nat.dist at a;omega
    subst j
    rw [chain_valid hi,chain_valid hj]
    rw [flip (⟨i,by omega⟩:Fin n) ⟨i+1,by omega⟩]
    apply p_adj t ht <;> simp [Fin.ext_iff] <;> omega
  · rw [if_neg a]
    rw [chain_valid hi,chain_valid hj]
    unfold Nat.dist at a
    apply p_orth t ht <;> simp [Fin.ext_iff] <;> omega

private lemma actual_poisson_path {n:ℕ} (t:ℝ≥0) (ht:0<(t:ℝ)) :
    variance (fun x : Counts n => ∑ i ∈ Finset.range (n-1), chain i x) (law n t) =
    ((n-1:ℕ):ℝ)*(2*(t:ℝ)-(meanEdge t)^2)+
      2*(((n-1)-1:ℕ):ℝ)*(testMean incident t-(meanEdge t)^2) := by
  have L (i) (hi:i∈Finset.range (n-1)) : MemLp (chain (n:=n) i) 2 (law n t) := by
    rw [chain_valid (Finset.mem_range.mp hi)]; exact edge_l2 t ht
      (⟨i,by have := Finset.mem_range.mp hi;omega⟩:Fin n) ⟨i+1,by have := Finset.mem_range.mp hi;omega⟩
  rw [←covariance_self (measurable_of_countable _).aemeasurable,covariance_fun_sum_fun_sum' L L]
  have h := BanicEdges.edge_pair_multiplicity (n-1) (fun i j => covariance (chain (n:=n) i) (chain j) (law n t))
    (2*(t:ℝ)-(meanEdge t)^2) (testMean incident t-(meanEdge t)^2) 0 (fun i hi j hj => by
      rcases le_total i j with h|h
      · exact ordered t ht i j hi hj h
      · rw [covariance_comm,ordered t ht j i hj hi h,Nat.dist_comm]
        by_cases e:i=j
        · subst j;rfl
        · rw [if_neg e,if_neg (Ne.symm e)])
  simpa using h

private lemma incident_nonneg (t:ℝ≥0) (ht:0<(t:ℝ)) : 0 ≤ testMean incident t-(meanEdge t)^2 := by
  have h := profile_variance_form t ht
  simp only [occupancyProfile,quotM,(four_expectations t).1,(four_expectations t).2] at h
  have eq : testMean incident t - (meanEdge t)^2 = variance (centeredEdge t) (poissonMeasure t) := by
    field_simp [ht.ne'] at h
    linarith
  rw [eq];exact variance_nonneg _ _

private theorem poisson_path_upper {n:ℕ} (hn:2 ≤ n) (t:ℝ≥0) (ht:0<(t:ℝ)) :
    variance (fun x : Counts n => ∑ i ∈ Finset.range (n-1), chain i x) (law n t) ≤
    ((n-1:ℕ):ℝ)*(t:ℝ)*(occupancyProfile t+4*(meanTie t)^2) := by
  have H := incident_nonneg t ht
  have hl:(((n-1)-1:ℕ):ℝ) ≤ ((n-1:ℕ):ℝ) := by exact_mod_cast Nat.sub_le _ _
  have hh:=mul_le_mul_of_nonneg_right hl H
  rw [actual_poisson_path t ht]
  simp only [occupancyProfile,quotM,(four_expectations t).1,(four_expectations t).2]
  field_simp [ht.ne']
  nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hh)]

private def left {n:ℕ} (i:Fin (n-1)) : Fin n := ⟨i.val,by have := i.isLt;omega⟩
private def right {n:ℕ} (i:Fin (n-1)) : Fin n := ⟨i.val+1,by have := i.isLt;omega⟩
private abbrev pathTV (n:ℕ) := countTV (@left n) (@right n)

private lemma path_eq (n:ℕ) : pathTV n = fun x => ∑ i ∈ Finset.range (n-1), chain i x := by
  funext x
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp only [countTV,chain,dif_pos i.isLt,left,right,edge]

private lemma any_finite {α:Type*} [Nonempty α] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (f:α→ℝ) (μ:Measure α) [IsProbabilityMeasure μ] : MemLp f 2 μ := by
  apply MemLp.of_bound (measurable_of_finite f).aestronglyMeasurable (∑ i, |f i|)
  exact ae_of_all _ (fun a => by simpa only [Real.norm_eq_abs] using Finset.single_le_sum (f:=fun i=>|f i|) (fun i _=>abs_nonneg (f i)) (Finset.mem_univ a))

private lemma unif_int {α:Type*} [Nonempty α] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (f:α→ℝ) : (∫ x, f x ∂(PMF.uniformOfFintype α).toMeasure) = (∑ a,f a)/(Fintype.card α:ℝ) := by
  rw [integral_fintype ((any_finite f _).integrable (by norm_num))]
  simp only [Measure.real,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),PMF.uniformOfFintype_apply,
    ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,← Finset.mul_sum,div_eq_inv_mul]

private def bucket {N n:ℕ} (w:Word n N) (j:ℕ) := (Finset.univ.filter fun i => (w i).val=j).card
private def absTotal {N n:ℕ} (w:Word n N) := ∑ j∈Finset.range (n-1), ((bucket w (j+1):ℤ)-bucket w j).natAbs
private lemma hist_bucket {N n:ℕ} (w:Word n N) (j:Fin n) : hist w j = bucket w j.val := by
  classical
  simp only [hist,counts,Finsupp.finsetSum_apply,Finsupp.single_apply,bucket,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Fin.ext_iff]

private lemma real_total {N n:ℕ} (w:Word n N) : pathTV n (hist w)=(absTotal w:ℝ) := by
  rw [path_eq]
  unfold absTotal
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  have h:=Finset.mem_range.mp hi
  simp only [chain,dif_pos h,edge,hist_bucket,Nat.cast_natAbs]
  push_cast
  exact abs_sub_comm _ _

private lemma fixed_variance {n:ℕ} [NeZero n] (N:ℕ) :
    variance (pathTV n) (histPMF n N).toMeasure = BanicEdges.officialVariance N n := by
  let μ := (PMF.uniformOfFintype (Word n N)).toMeasure
  have hp : MeasurePreserving hist μ (histPMF n N).toMeasure :=
    ⟨measurable_of_finite _, PMF.toMeasure_map _ _ (measurable_of_finite _)⟩
  rw [←hp.variance_fun_comp (measurable_of_countable _).aemeasurable,variance_eq_integral (measurable_of_finite _).aemeasurable]
  simp only [real_total,μ,unif_int,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  rfl

private lemma fixed_poisson_coupling {n:ℕ} (hn:2 ≤ n) (N:ℕ) (t:ℝ≥0) (ht:0<(t:ℝ))
    (hNt : (n:ℝ≥0)*t=N) : BanicEdges.officialVariance N n ≤
      (101/100:ℝ)*(((n-1:ℕ):ℝ)*(t:ℝ)*(occupancyProfile t+4*(meanTie t)^2)) +
      101*((2*((n-1:ℕ):ℝ)^2/n)*Real.sqrt (N:ℝ)) := by
  haveI : NeZero n := ⟨by omega⟩
  let μ := (coupled n N t).toMeasure
  have hf : MeasurePreserving Prod.fst μ (histPMF n N).toMeasure := by
    refine ⟨measurable_fst,?_⟩
    change (coupled n N t).toMeasure.map Prod.fst = _
    rw [PMF.toMeasure_map _ _ measurable_fst,coupled_fixed]
  have hp : MeasurePreserving Prod.snd μ (law n t) := by
    refine ⟨measurable_snd,?_⟩
    change (coupled n N t).toMeasure.map Prod.snd = _
    rw [PMF.toMeasure_map _ _ measurable_snd,coupled_poisson,Measure.toPMF_toMeasure]
  have hX : MemLp (pathTV n) 2 (histPMF n N).toMeasure := by
    rw [histPMF,←PMF.toMeasure_map _ _ (measurable_of_finite _),memLp_map_measure_iff (measurable_of_countable _).aestronglyMeasurable (measurable_of_finite _).aemeasurable]
    exact any_finite _ _
  have hY : MemLp (pathTV n) 2 (law n t) := by
    exact memLp_finsetSum _ fun i _ => edge_l2 t ht _ _
  have h:=young_variance (hX.comp_measurePreserving hf) (hY.comp_measurePreserving hp)
  rw [←variance_map (measurable_of_countable _).aemeasurable measurable_fst.aemeasurable,hf.map_eq,fixed_variance,
    ←variance_map (measurable_of_countable _).aemeasurable measurable_snd.aemeasurable,hp.map_eq] at h
  have c := prefix_squared_cost (@left n) (@right n) (fun i => by simp [left,right,Fin.ext_iff]) N t hNt
  have v := poisson_path_upper hn t ht
  rw [←path_eq] at v
  change BanicEdges.officialVariance N n ≤ _ + 101*(∫ p, cost (@left n) (@right n) p ∂(coupled n N t).toMeasure) at h
  simp only [Fintype.card_fin] at c
  linarith

open Filter BanicPoissonTail
private lemma tie_eventual : ∃ A:ℝ, ∀ t:ℝ≥0, A ≤ (t:ℝ) → (meanTie t)^2 ≤ 1/1000 := by
  have H := (OMA.SkellamEdge.scaled_p0_zero.pow 2).comp Real.tendsto_sqrt_atTop
  obtain ⟨A,hA⟩ := eventually_atTop.1 (H.eventually (gt_mem_nhds (show (0:ℝ)^2<1/1000 by norm_num)))
  refine ⟨A,fun t ht => ?_⟩
  have he := (hA (t:ℝ) ht).le
  change OMA.SkellamEdge.p0 ((Real.sqrt (t:ℝ))^2)^2 ≤ 1/1000 at he
  have root_sq : (Real.sqrt (t:ℝ))^2=(t:ℝ) := Real.sq_sqrt (show 0 ≤ (t:ℝ) from t.2)
  rw [root_sq] at he
  simpa only [meanTie_eq_p0] using he

private lemma plateau_ge_one : 1 ≤ gaussianPlateau := by
  have h := BanicEdges.checker_threshold_below_plateau
  linarith

theorem short_small_bins : ∃ e : ℝ, 0 < e ∧ ∃ k : ℕ, ∀ {N n : ℕ}, k ≤ N → 2 ≤ n → n<16 →
    BanicEdges.officialVariance N n ≤ (gaussianPlateau-e)*N := by
  obtain ⟨T,hT⟩ := tie_eventual
  obtain ⟨a,ha⟩ := exists_nat_gt (max T 400)
  refine ⟨1/100,by norm_num, max (15*a) (10^14), ?_⟩
  intro N n hN hn hn'
  have nn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hc : (n:ℝ) ≤ 15 := by exact_mod_cast (by omega : n ≤ 15)
  have hNa : (15:ℝ)*a ≤ N := by exact_mod_cast ((le_max_left (15*a) (10^14)).trans hN)
  have hbig:(10^14:ℝ) ≤ N := by exact_mod_cast ((le_max_right (15*a) (10^14)).trans hN)
  let t:ℝ≥0 := (N:ℝ≥0)/(n:ℝ≥0)
  have nt:(n:ℝ≥0)*t=N := by dsimp [t];field_simp [show (n:ℝ≥0)≠0 by exact_mod_cast nn.ne']
  have nt' : (n:ℝ)*(t:ℝ)=N := by exact_mod_cast nt
  have at' : (a:ℝ) ≤ t := by
    change (a:ℝ) ≤ (N:ℝ)/n
    apply (le_div_iff₀ nn).2
    nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) a)]
  have ht400 : 400 ≤ (t:ℝ) := (le_max_right T 400).trans (ha.le.trans at')
  have ht : 0<(t:ℝ) := by linarith
  have pc := (countProfileTail ht400).1
  have pn : 0 ≤ (1/60:ℝ)/(t:ℝ) := by positivity
  have p := hT t ((le_max_left T 400).trans (ha.le.trans at'))
  have cap : occupancyProfile t + 4*meanTie t^2 ≤ gaussianPlateau+4/1000 := by linarith
  have hcnt : ((n-1:ℕ):ℝ)=(n:ℝ)-1 := by rw [Nat.cast_sub (by omega:1 ≤ n)];norm_num
  have rc : ((n-1:ℕ):ℝ)*(t:ℝ) ≤ (14/15)*(N:ℝ) := by
    rw [hcnt,←nt'];nlinarith [mul_le_mul_of_nonneg_right hc t.2]
  have hc' : 2*((n-1:ℕ):ℝ)^2/(n:ℝ) ≤ 30 := by
    rw [hcnt,div_le_iff₀ nn];nlinarith [mul_nonneg nn.le (sub_nonneg.mpr hc)]
  have hs : 10^7 ≤ Real.sqrt (N:ℝ) := by
    apply (sq_le_sq₀ (by norm_num) (sqrt_nonneg _)).mp
    rw [sq_sqrt (Nat.cast_nonneg _)];norm_num at hbig ⊢;exact hbig
  have sr : 101*(30*Real.sqrt (N:ℝ)) ≤ (N:ℝ)/100 := by
    nlinarith [mul_nonneg (sqrt_nonneg (N:ℝ)) (sub_nonneg.mpr hs),sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)]
  have cp := fixed_poisson_coupling hn N t ht nt
  have S := plateau_ge_one
  calc
    _ ≤ (101/100:ℝ)*(((n-1:ℕ):ℝ)*(t:ℝ)*(occupancyProfile t+4*meanTie t^2))+
      101*(2*((n-1:ℕ):ℝ)^2/n*Real.sqrt (N:ℝ)) := cp
    _ ≤ (101/100:ℝ)*((14/15*(N:ℝ))*(gaussianPlateau+4/1000)) + 101*(30*Real.sqrt (N:ℝ)) := by
      have hb := (mul_le_mul_of_nonneg_left cap (show 0 ≤ ((n-1:ℕ):ℝ)*(t:ℝ) by positivity)).trans (mul_le_mul_of_nonneg_right rc (by linarith))
      exact add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc' (Real.sqrt_nonneg _)) (by norm_num))
    _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (sub_nonneg.mpr S)]

end
end BanicShortFixed
end

section
namespace BanicEdges
open OMA OMA.PoissonJumpLaw BanicPoissonTail
open scoped NNReal

theorem original_from_compact_profile
    (compact : ∀ t : ℝ≥0, (1/64 : ℝ) ≤ (t:ℝ) → (t:ℝ) ≤ 400 →
      profile t ≤ (105226/100000:ℝ)) :
    type_of% @OMA.S_arxiv_2611_14735.main :=
  original_from_compact_and_small_bins _ checker_threshold_below_plateau compact
    BanicShortFixed.short_small_bins

end BanicEdges
end

section
namespace BanicEdges
open BanicIntervals
open BanicIntervals.ReducedGrid
open OMA.JointPoisson
open scoped NNReal

theorem original_from_reduced_tests
    (mid : ∀ i < 321, midPass i = true)
    (high : ∀ i < 1964, highPass i = true) :
    type_of% @OMA.S_arxiv_2611_14735.main := by
  apply original_from_compact_profile
  intro t hlu hru
  rw [← agreement t (by linarith)]
  by_cases top : 200 ≤ (t:ℝ)
  · exact BanicPoissonTail.middle_profile_bound t top hru
  by_cases below : (t:ℝ) ≤ 1
  · exact LowReplay.Direct.certified_low_profile hlu below
  by_cases middle : (t:ℝ) ≤ 16
  · exact middle_from_knots (fun i hi => mid i (by omega)) (le_of_not_ge below) middle
  apply high_from_knots (n:=1963) (by decide) (by decide) (fun i hi => high i (by omega))
      (le_of_not_ge middle)
  have h : (t:ℝ) ≤ 200 := (lt_of_not_ge top).le
  exact h.trans (by norm_num)

end BanicEdges
end

section
namespace BanicIntervals

private def mag (a b : ℕ) : ℕ := (((a:ℤ)-b)/(grid:ℤ)).natAbs
private def un : ℕ := unit.toNat
private theorem unit_cast : (un:ℤ) = unit := by rfl

def unsignedDist (z i c lo hi L H : ℕ) : ℕ :=
  if H < L then (pointDist c (gBounds i z grid unit ⟨L,H⟩ ⟨lo,hi⟩)).toNat else
  let v := i*grid
  if v ≤ z then
    let d := z-v
    let a := d*un+2*z*lo
    let b := d*un+2*z*hi
    max (mag a (2*d*H+c*grid)) (mag (2*d*L+c*grid) b)
  else
    let d := v-z
    let N := d*un+c*grid
    max (mag (2*d*L+2*z*lo) N) (mag N (2*d*H+2*z*hi))

private theorem floorShift (a c : ℤ) :
    (a/(grid:ℤ)-c).natAbs = ((a-c*grid)/(grid:ℤ)).natAbs := by
  rw [Int.sub_mul_ediv_right _ _ (by norm_num [grid] : (grid:ℤ) ≠ 0)]
private theorem ceilShift (a c : ℤ) :
    (roundUp a grid-c).natAbs = ((c*grid-a)/(grid:ℤ)).natAbs := by
  have h := Int.add_mul_ediv_right (-a) c (by norm_num [grid] : (grid:ℤ) ≠ 0)
  rw [show c*(grid:ℤ)-a = -a+c*grid by ring,h]
  dsimp [roundUp]
  rw [show -(-a/(grid:ℤ))-c = -((-a/(grid:ℤ))+c) by ring,Int.natAbs_neg]

private theorem mag_floor {p m : ℕ} {x c : ℤ} (h : (p:ℤ)-m=x-c*grid) :
    mag p m = (x/(grid:ℤ)-c).natAbs := by rw [mag,h,floorShift]
private theorem mag_ceil {p m : ℕ} {x c : ℤ} (h : (p:ℤ)-m=c*grid-x) :
    mag p m = (roundUp x grid-c).natAbs := by rw [mag,h,ceilShift]

theorem unsignedDist_exact (z i c lo hi L H : ℕ) :
    (unsignedDist z i c lo hi L H : ℤ) =
      pointDist c (gBounds i z grid unit ⟨L,H⟩ ⟨lo,hi⟩) := by
  by_cases hLH : H < L
  · simp only [unsignedDist,if_pos hLH,pointDist,Int.toNat_natCast]
  · by_cases hz : i*grid ≤ z
    · simp only [unsignedDist,if_neg hLH,if_pos hz]
      have hCDF : (2:ℤ)*L-unit ≤ 2*H-unit := by
        have : (L:ℤ) ≤ H := by exact_mod_cast Nat.le_of_not_gt hLH
        omega
      have hw : (i:ℤ)*grid-z = -((z-i*grid:ℕ):ℤ) := by
        rw [Nat.cast_sub hz]; push_cast; ring
      have hmul := mul_le_mul_of_nonpos_left hCDF (neg_nonpos.mpr (Int.ofNat_nonneg (z-i*grid)))
      simp only [pointDist,gBounds,hw,min_eq_right hmul,max_eq_left hmul]
      apply congrArg Int.ofNat
      apply congrArg₂ max
      · apply mag_floor
        push_cast [Nat.cast_sub hz,unit_cast]
        ring
      · apply mag_ceil
        push_cast [Nat.cast_sub hz,unit_cast]
        ring
    · simp only [unsignedDist,if_neg hLH,if_neg hz]
      have hCDF : (2:ℤ)*L-unit ≤ 2*H-unit := by
        have : (L:ℤ) ≤ H := by exact_mod_cast Nat.le_of_not_gt hLH
        omega
      have hz' : z ≤ i*grid := Nat.le_of_not_ge hz
      have hw : (i:ℤ)*grid-z = ((i*grid-z:ℕ):ℤ) := by
        rw [Nat.cast_sub hz']; push_cast; rfl
      have hmul := mul_le_mul_of_nonneg_left hCDF (Int.ofNat_nonneg (i*grid-z))
      simp only [pointDist,gBounds,hw,min_eq_left hmul,max_eq_right hmul]
      apply congrArg Int.ofNat
      apply congrArg₂ max
      · apply mag_floor
        push_cast [Nat.cast_sub hz',unit_cast]
        ring
      · apply mag_ceil
        push_cast [Nat.cast_sub hz',unit_cast]
        ring

end BanicIntervals
end

section
namespace BanicIntervals

def replayCeil (a d : ℕ) : ℕ := (a+d-1)/d

theorem replayCeil_cast (a d : ℕ) : (replayCeil a d : ℤ) = roundUp a d := by
  cases d with
  | zero => simp [replayCeil,roundUp]
  | succ d =>
    cases a with
    | zero =>
      have h : d / (d+1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [replayCeil,roundUp,h]
    | succ a =>
      have h : (a+1+(d+1)-1)/(d+1) = a/(d+1)+1 := by
        rw [show a+1+(d+1)-1 = a+(d+1) by omega, Nat.add_div_right _ (by omega)]
      unfold replayCeil
      rw [h]
      change ((a/(d+1)+1:ℕ):ℤ) = -(Int.negSucc a / ((d+1:ℕ):ℤ))
      rw [Int.negSucc_ediv_ofNat_succ]
      rfl

def unsignedFold (z c : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Option ℤ
  | 0,i,lo,hi,_,_,a,b,s => finishReplay z i c lo hi a b s
  | k+1,i,lo,hi,L,H,a,b,s =>
    eagerNat (L+lo) fun L' =>
    eagerNat (H+hi) fun H' =>
    eagerNat (lo*z/((i+1)*grid)) fun lo' =>
    eagerNat (replayCeil (hi*z) ((i+1)*grid)) fun hi' =>
    eagerNat (unsignedDist z i c lo hi L' H') fun d =>
    unsignedFold z c k (i+1) lo' hi' L' H' (a+lo*lo) (b+lo*lo') (s+hi*(d*d))

theorem unsignedFold_exact (z c k i lo hi L H a b s : ℕ) :
    unsignedFold z c k i lo hi L H a b s = replayPointAux z c k i lo hi L H a b s := by
  induction k generalizing i lo hi L H a b s with
  | zero => rfl
  | succ k ih =>
    simp only [unsignedFold,replayPointAux,eagerNat_same,eagerInt_same]
    rw [ih]
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,Int.natCast_ediv,
      replayCeil_cast,unsignedDist_exact,scaleRound,pow_two]

end BanicIntervals
end

section
namespace BanicIntervals

def unsignedCenterAux (z : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ
  | 0,_,lo,a,b => 2*z*(((a:ℤ)+(lo:ℤ)^2)/unit + (b:ℤ)/unit)/grid
  | k+1,i,lo,a,b =>
    eagerNat (lo*z/((i+1)*grid)) fun lo' =>
    unsignedCenterAux z k (i+1) lo' (a+lo*lo) (b+lo*lo')

theorem unsignedCenterAux_eq (z k i lo a b : ℕ) :
    unsignedCenterAux z k i lo a b = replayCenterAux z k i lo a b := by
  induction k generalizing i lo a b with
  | zero => rfl
  | succ k ih =>
    simp only [unsignedCenterAux,replayCenterAux,eagerNat_same,eagerInt_same]
    rw [ih]
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Int.natCast_ediv,pow_two]

def checkedCenter (z : ℕ) (lo : ℤ) : ℤ :=
  if 0 ≤ lo then unsignedCenterAux z (endpointLength z) 0 lo.toNat 0 0
  else replayCenterAux z (endpointLength z) 0 lo 0 0

theorem checkedCenter_eq (z : ℕ) (lo : ℤ) :
    checkedCenter z lo = replayCenterAux z (endpointLength z) 0 lo 0 0 := by
  unfold checkedCenter
  split_ifs with h
  · rw [unsignedCenterAux_eq,Int.toNat_of_nonneg h]
    rfl
  · rfl

def fasterPointRaw (z : ℕ) : Option ℤ :=
  let seed := SeedReplay.fastExp unit z grid
  eagerInt seed.lo fun lo =>
  eagerInt seed.hi fun hi =>
  eagerInt (checkedCenter z lo) fun c =>
  if 0 ≤ lo ∧ 0 ≤ hi ∧ 0 ≤ c then
    unsignedFold z c.toNat (endpointLength z) 0 lo.toNat hi.toNat 0 0 0 0 0
  else replayPoint z c lo hi

theorem fasterPointRaw_eq (z : ℕ) : fasterPointRaw z = computePointRaw z := by
  simp only [fasterPointRaw,computePointRaw,eagerInt_same,checkedCenter_eq]
  split_ifs with h
  · rw [unsignedFold_exact]
    simp only [Int.toNat_of_nonneg h.1,Int.toNat_of_nonneg h.2.1,Int.toNat_of_nonneg h.2.2]
    rfl
  · rfl

def fastEndpointPasses (z : ℕ) (fee : ℤ) : Bool :=
  pointDecision (fasterPointRaw z) fee threshold

theorem fastEndpointPasses_eq (z : ℕ) (fee : ℤ) : fastEndpointPasses z fee = endpointPasses z fee := by
  simp only [fastEndpointPasses,endpointPasses,fasterPointRaw_eq]

end BanicIntervals
end

section
namespace BanicIntervals.ReducedGrid

def midFast (i:ℕ) : Bool := fastEndpointPasses (midKnot i) (max (midFee i) (midFee (i-1)))
def highFast (i:ℕ) : Bool := fastEndpointPasses (highKnot i) (max (highFee i) (highFee (i-1)))

theorem midFast_eq : midFast = midPass := by
  funext i; exact fastEndpointPasses_eq (midKnot i) (max (midFee i) (midFee (i-1)))
theorem highFast_eq : highFast = highPass := by
  funext i; exact fastEndpointPasses_eq (highKnot i) (max (highFee i) (highFee (i-1)))

end BanicIntervals.ReducedGrid
end

section
namespace BanicIntervals.ReducedGrid

def testTree (p : ℕ → Bool) : ℕ → ℕ → ℕ → Prop
  | 0,a,n => run p n a = true
  | k+1,a,n => testTree p k a (n/2) ∧ testTree p k (a+n/2) (n-n/2)

theorem testTree_spec {p : ℕ → Bool} {a n d : ℕ} (h : testTree p d a n) :
    ∀ i, a ≤ i → i < a+n → p i = true := by
  induction d generalizing a n with
  | zero =>
    rw [testTree] at h
    exact run_spec h
  | succ d ih =>
    rw [testTree] at h
    obtain ⟨left,right⟩ := h
    intro i h₁ h₂
    by_cases ht : i < a+n/2
    · exact ih left i h₁ ht
    · apply ih right i (by omega)
      omega

end BanicIntervals.ReducedGrid
end

section
namespace BanicIntervals.ReducedGrid
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem midLeaf {p : ℕ → Bool} {a n : ℕ} (h : run p n a = true) : testTree p 0 a n := h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem midNumericScale : unit = (2:ℤ)^384 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem midBlock0 : testTree midFast 4 0 40 := by
  repeat' apply And.intro
  all_goals apply midLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem midBlock1 : testTree midFast 4 40 40 := by
  repeat' apply And.intro
  all_goals apply midLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem midBlock2 : testTree midFast 4 80 40 := by
  repeat' apply And.intro
  all_goals apply midLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem midBlock3 : testTree midFast 4 120 40 := by
  repeat' apply And.intro
  all_goals apply midLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem midBlock4 : testTree midFast 4 160 40 := by
  repeat' apply And.intro
  all_goals apply midLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem midBlock5 : testTree midFast 4 200 40 := by
  repeat' apply And.intro
  all_goals apply midLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem midBlock6 : testTree midFast 4 240 40 := by
  repeat' apply And.intro
  all_goals apply midLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem midBlock7 : testTree midFast 4 280 41 := by
  repeat' apply And.intro
  all_goals apply midLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem mid_checks_complete : ∀ i<321, midPass i=true := by
  have h : testTree midFast 7 0 321 := ⟨⟨⟨midBlock0,midBlock1⟩,⟨midBlock2,midBlock3⟩⟩,⟨⟨midBlock4,midBlock5⟩,⟨midBlock6,midBlock7⟩⟩⟩
  rw [←midFast_eq]
  intro i hi
  exact testTree_spec h i (Nat.zero_le i) hi
end BanicIntervals.ReducedGrid
end

section
namespace BanicIntervals.ReducedGrid
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem highLeaf {p : ℕ → Bool} {a n : ℕ} (h : run p n a = true) : testTree p 0 a n := h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem highNumericScale : unit = (2:ℤ)^384 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock0 : testTree highFast 4 0 61 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock1 : testTree highFast 4 61 61 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock2 : testTree highFast 4 122 61 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock3 : testTree highFast 4 183 62 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock4 : testTree highFast 4 245 61 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock5 : testTree highFast 4 306 62 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock6 : testTree highFast 4 368 61 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock7 : testTree highFast 4 429 62 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock8 : testTree highFast 4 491 61 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock9 : testTree highFast 4 552 61 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock10 : testTree highFast 4 613 61 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock11 : testTree highFast 4 674 62 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock12 : testTree highFast 4 736 61 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock13 : testTree highFast 4 797 62 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock14 : testTree highFast 4 859 61 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock15 : testTree highFast 4 920 62 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock16 : testTree highFast 4 982 61 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock17 : testTree highFast 4 1043 61 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock18 : testTree highFast 4 1104 61 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock19 : testTree highFast 4 1165 62 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock20 : testTree highFast 4 1227 61 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock21 : testTree highFast 4 1288 62 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock22 : testTree highFast 4 1350 61 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock23 : testTree highFast 4 1411 62 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock24 : testTree highFast 4 1473 61 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock25 : testTree highFast 4 1534 61 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock26 : testTree highFast 4 1595 61 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock27 : testTree highFast 4 1656 62 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock28 : testTree highFast 4 1718 61 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock29 : testTree highFast 4 1779 62 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock30 : testTree highFast 4 1841 61 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem highBlock31 : testTree highFast 4 1902 62 := by
  repeat' apply And.intro
  all_goals apply highLeaf
  all_goals decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem high_checks_complete : ∀ i<1964, highPass i=true := by
  have h : testTree highFast 9 0 1964 := ⟨⟨⟨⟨⟨highBlock0,highBlock1⟩,⟨highBlock2,highBlock3⟩⟩,⟨⟨highBlock4,highBlock5⟩,⟨highBlock6,highBlock7⟩⟩⟩,⟨⟨⟨highBlock8,highBlock9⟩,⟨highBlock10,highBlock11⟩⟩,⟨⟨highBlock12,highBlock13⟩,⟨highBlock14,highBlock15⟩⟩⟩⟩,⟨⟨⟨⟨highBlock16,highBlock17⟩,⟨highBlock18,highBlock19⟩⟩,⟨⟨highBlock20,highBlock21⟩,⟨highBlock22,highBlock23⟩⟩⟩,⟨⟨⟨highBlock24,highBlock25⟩,⟨highBlock26,highBlock27⟩⟩,⟨⟨highBlock28,highBlock29⟩,⟨highBlock30,highBlock31⟩⟩⟩⟩⟩
  rw [←highFast_eq]
  intro i hi
  exact testTree_spec h i (Nat.zero_le i) hi
end BanicIntervals.ReducedGrid
end

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14735.main :=
  BanicEdges.original_from_reduced_tests
    BanicIntervals.ReducedGrid.mid_checks_complete
    BanicIntervals.ReducedGrid.high_checks_complete
