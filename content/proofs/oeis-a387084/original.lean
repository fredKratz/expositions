import OMAStatements.S_oeis_a387084
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Data.Nat.Choose.Basic

/-! # Generalized binomial series and their normalized square roots over ℚ -/

namespace Conjectures.FormalBinomial
open PowerSeries

/-- The generalized binomial expansion of (1 + cX)^r. -/
noncomputable def binom (c r : ℚ) : ℚ⟦X⟧ := rescale c (PowerSeries.binomialSeries ℚ r)

theorem binom_coeff (c r : ℚ) (n : ℕ) :
    coeff n (binom c r) = c ^ n * Ring.choose r n := by
  simp [binom, coeff_rescale, smul_eq_mul]

theorem binom_add (c r s : ℚ) :
    binom c (r + s) = binom c r * binom c s := by
  simp [binom]

private theorem binom_one (c : ℚ) : binom c 1 = 1 + C c * X := by
  have h : PowerSeries.binomialSeries ℚ (1 : ℚ) = 1 + X := by
    ext n
    rw [binomialSeries_coeff, smul_eq_mul, mul_one, map_add, coeff_one, coeff_X,
      show (1 : ℚ) = ((1 : ℕ) : ℚ) by rfl, Ring.choose_natCast]
    rcases n with _ | _ | n <;> simp [Nat.choose]
  simp [binom, h, rescale_X]

theorem binom_zero (c : ℚ) : binom c 0 = 1 := by
  ext n
  cases n <;> simp [binom_coeff, coeff_one]

/-- Square root with constant term one. -/
noncomputable def root (c : ℚ) : ℚ⟦X⟧ := binom c (1 / 2)

theorem root_sq (c : ℚ) : root c ^ 2 = 1 + C c * X := by
  rw [root, pow_two, ← binom_add, show (1 / 2 + 1 / 2 : ℚ) = 1 by norm_num, binom_one]

theorem root_constant (c : ℚ) : constantCoeff (R := ℚ) (root c) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, root, binom_coeff, Ring.choose_zero_right]
  simp

end Conjectures.FormalBinomial

/-!
# Checking polynomial identities by integer coefficient arithmetic

These coefficient lists are in ascending order. Trailing zeros are allowed.
The interpretation lemmas transfer calculations on lists to ℚ[X]. A final
zero check reduces inside Lean's kernel.
-/

namespace Conjectures.IntegerPolynomial
open scoped Polynomial
abbrev Coeffs := List ℤ
abbrev Poly := Polynomial ℚ
private noncomputable abbrev T : Poly := Polynomial.X

noncomputable def value : Coeffs → Poly
  | [] => 0
  | c::cs => (c:Poly)+T*value cs

def add : Coeffs → Coeffs → Coeffs
  | [],b => b
  | a,[] => a
  | a::as,b::bs => (a+b)::add as bs

def scale (c : ℤ) (a : Coeffs) : Coeffs := a.map (c*·)

def mul : Coeffs → Coeffs → Coeffs
  | [],_ => []
  | a::as,b => add (scale a b) (0::mul as b)

def pow (a : Coeffs) : ℕ → Coeffs
  | 0 => [1]
  | n+1 => mul a (pow a n)

def weight (k : ℕ) : Coeffs → Coeffs
  | [] => []
  | a::as => (k*a)::weight (k+1) as

def deriv (a : Coeffs) : Coeffs := weight 1 a.tail

theorem value_add (a b : Coeffs) : value (add a b) = value a + value b := by
  induction a generalizing b with
  | nil => simp [add,value]
  | cons c cs ih =>
    cases b with
    | nil => simp [add,value]
    | cons d ds => simp only [add,value,Int.cast_add,ih]; ring

theorem value_scale (c : ℤ) (a : Coeffs) : value (scale c a) = c*value a := by
  induction a with
  | nil => simp [scale,value]
  | cons d ds ih =>
    change (↑(c*d):Poly)+T*value (scale c ds) = c*((d:Poly)+T*value ds)
    rw [ih,Int.cast_mul]; ring

theorem value_mul (a b : Coeffs) : value (mul a b) = value a * value b := by
  induction a with
  | nil => simp [mul,value]
  | cons c cs ih =>
    simp only [mul,value_add,value_scale,value,Int.cast_zero,zero_add,ih]
    ring

theorem value_pow (a : Coeffs) (n : ℕ) : value (pow a n) = (value a)^n := by
  induction n with
  | zero => simp [pow,value]
  | succ n ih => rw [pow,value_mul,ih,pow_succ']

private theorem value_weight (k : ℕ) (a : Coeffs) :
    value (weight k a) = (k:Poly)*value a + T*(value a).derivative := by
  induction a generalizing k with
  | nil => simp [weight,value]
  | cons c cs ih =>
    simp only [weight,value,Int.cast_mul,Int.cast_natCast,ih,Nat.cast_succ,
      map_add,Polynomial.derivative_intCast,Polynomial.derivative_mul,Polynomial.derivative_X]
    ring

theorem value_deriv (a : Coeffs) : value (deriv a) = (value a).derivative := by
  cases a with
  | nil => simp [deriv,weight,value]
  | cons c cs =>
    simp [deriv,value_weight,value,Polynomial.derivative_mul]

theorem value_zero {a : Coeffs} (h : a.all (· == 0) = true) : value a = 0 := by
  induction a with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    simp [value,h.1,ih h.2]

def equal : Coeffs → Coeffs → Bool
  | [],bs => bs.all (· == 0)
  | as,[] => as.all (· == 0)
  | a::as,b::bs => (a==b) && equal as bs

theorem value_eq {as bs : Coeffs} (h : equal as bs = true) : value as = value bs := by
  induction as generalizing bs with
  | nil => exact (value_zero h).symm
  | cons a as ih =>
    cases bs with
    | nil => exact value_zero h
    | cons b bs =>
      simp only [equal,Bool.and_eq_true,beq_iff_eq] at h
      simp only [value,h.1,ih h.2]

end Conjectures.IntegerPolynomial

/-!
# A rational parameter for OEIS A387084

For the unique solution of g = 1 + Xg⁵, put z = (5−4g)^(−1/2), with
constant term one. Both X and the target generating function are rational
in z. The operator 8X d/dX in this parameter has polynomial coefficients.
-/

namespace A387084
open PowerSeries Conjectures.FormalBinomial
open scoped PowerSeries
noncomputable section

private def approximant : ℕ → ℚ⟦X⟧
  | 0 => 0
  | n+1 => 1+X*(approximant n)^5

private abbrev Agree (n : ℕ) (a b : ℚ⟦X⟧) := X^n ∣ a-b
private theorem coefficients (n : ℕ) (a b : ℚ⟦X⟧) :
    Agree n a b ↔ ∀ i<n, coeff i a = coeff i b := by
  simp only [Agree,X_pow_dvd_iff,map_sub,sub_eq_zero]

private theorem improve {n : ℕ} {a b : ℚ⟦X⟧} (h : Agree n a b) :
    Agree (n+1) (1+X*a^5) (1+X*b^5) := by
  obtain ⟨q,hq⟩ := h
  refine ⟨q*(a^4+a^3*b+a^2*b^2+a*b^3+b^4), ?_⟩
  rw [pow_succ]
  linear_combination X*(a^4+a^3*b+a^2*b^2+a*b^3+b^4)*hq

private theorem consecutive (n : ℕ) : Agree n (approximant n) (approximant (n+1)) := by
  induction n with
  | zero => simp [Agree]
  | succ n h => exact improve h

/-- The normalized order-five Fuss–Catalan generating series. -/
def g : ℚ⟦X⟧ := mk fun n => coeff n (approximant (n+1))

private theorem close (n : ℕ) : Agree n (approximant n) g := by
  apply (coefficients ..).mpr
  intro i hi
  rw [g,coeff_mk]
  induction n,hi using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact (((coefficients ..).mp (consecutive n)) i hn).symm.trans ih

theorem g_equation : g = 1+X*g^5 := by
  ext n
  change coeff n (mk _) = _
  rw [coeff_mk]
  exact (coefficients ..).mp (improve (close n)) n (by omega)

theorem g_zero : constantCoeff g = 1 := by
  simpa using congrArg (constantCoeff (R := ℚ)) g_equation

private theorem hasSub : HasSubst (g-1) :=
  HasSubst.of_constantCoeff_zero' (by simp [g_zero])

private def rad : ℚ⟦X⟧ := (root (-4)).subst (g-1)

private theorem rad_sq : rad^2 = 5-4*g := by
  have h := congrArg (substAlgHom hasSub) (root_sq (-4))
  rw [map_pow,map_add,map_one,map_mul,substAlgHom_X] at h
  simp only [coe_substAlgHom] at h
  change rad^2 = 1+(C (-4)).subst (g-1)*(g-1) at h
  rw [subst_C] at h
  change rad^2 = 1+C (-4)*(g-1) at h
  simp only [map_neg,map_ofNat] at h
  linear_combination h

private theorem rad_zero : constantCoeff rad = 1 := by
  have h : constantCoeff ((root (-4)-1).subst (g-1)) = 0 :=
    constantCoeff_subst_eq_zero (by change constantCoeff (g-1) = 0; simp [g_zero]) _ (by simp [root_constant])
  rw [← coe_substAlgHom hasSub,map_sub,map_one,map_sub,map_one,sub_eq_zero] at h
  simpa only [rad,coe_substAlgHom] using h

/-- The normalized reciprocal square root 1/√(5−4g). -/
def z : ℚ⟦X⟧ := rad⁻¹

theorem z_zero : constantCoeff z = 1 := by simp [z,constantCoeff_inv,rad_zero]

private theorem square_relation : (5-4*g)*z^2=1 := by
  rw [← rad_sq,← mul_pow, z, PowerSeries.mul_inv_cancel _ (by simp [rad_zero]),one_pow]

theorem four_g : 4*g*z^2=5*z^2-1 := by linear_combination -square_relation
theorem four_g_sub : 4*(g-1)*z^2=z^2-1 := by linear_combination four_g

theorem parameter_equation : X*(5*z^2-1)^5=256*z^8*(z^2-1) := by
  rw [← four_g,← four_g_sub]
  linear_combination -(1024*z^10)*g_equation

abbrev E : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧ := (X : ℚ⟦X⟧) • derivative ℚ
abbrev D : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧ := (8 : ℚ⟦X⟧) • E

private theorem eX : E X=X := by simp [E,Derivation.smul_apply,smul_eq_mul]

private theorem eg : E g = g*(g-1)*z^2 := by
  have hd := congrArg E g_equation
  simp only [map_add,Derivation.map_one_eq_zero,Derivation.leibniz,Derivation.leibniz_pow,
    eX,zero_add,smul_eq_mul,nsmul_eq_mul] at hd
  change E g = X*(5*(g^4*(E g)))+g^5*X at hd
  have h : (5-4*g)*E g = g*(g-1) := by
    linear_combination g*hd + (g+5*E g)*(-g_equation)
  linear_combination z^2*h - (E g)*square_relation

theorem velocity : D z = z*(5*z^4-6*z^2+1) := by
  have e4 : E 4=0 := E.map_natCast 4
  have e5 : E 5=0 := E.map_natCast 5
  have hd := congrArg E square_relation
  simp only [map_sub,Derivation.map_one_eq_zero,e4,e5,
    Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul] at hd
  have h : E z = 2*(E g)*z^3 := by
    apply mul_left_cancel₀ (a := (2:ℚ⟦X⟧)) (by
      intro he
      have := congrArg (constantCoeff (R := ℚ)) he
      norm_num [map_ofNat] at this)
    linear_combination z*hd - 2*(E z)*square_relation
  change 8*E z = _
  rw [h,eg]
  calc
    _ = z*(4*g*z^2)*(4*(g-1)*z^2) := by ring
    _ = _ := by rw [four_g,four_g_sub]; ring

theorem z_ne : z ≠ 0 := by
  intro h
  have := z_zero
  simp [h] at this

end
end A387084

/-! # Euler derivatives in the rational parameter for A387084 -/

namespace A387084
open PowerSeries
open scoped PowerSeries Polynomial
noncomputable section

abbrev Poly := Polynomial ℚ
abbrev ev := Polynomial.aeval z (R := ℚ)
def Q : Poly := 5*Polynomial.X^4-6*Polynomial.X^2+1
def numerator : Poly := 256*Polynomial.X^8*(Polynomial.X^2-1)
def denominator : Poly := (5*Polynomial.X^2-1)^5
def seed : Poly := 5*Polynomial.X^2-1

theorem param : X*ev denominator = ev numerator := by
  simpa only [ev,denominator,numerator,map_pow,map_sub,map_mul,map_ofNat,map_one,
    Polynomial.aeval_X] using parameter_equation

theorem denom_ne : ev denominator ≠ 0 := by
  intro h
  have v := congrArg (constantCoeff (R := ℚ)) h
  norm_num [ev,denominator,map_ofNat,z_zero] at v

def iter (S : ℚ⟦X⟧) : ℕ → ℚ⟦X⟧
  | 0 => S
  | j+1 => D (iter S j)

theorem coeff_D (S : ℚ⟦X⟧) (n : ℕ) :
    coeff n (D S) = (8*(n:ℚ))*coeff n S := by
  change coeff n (8*(X*(d⁄dX ℚ S))) = _
  rw [← map_ofNat (C (R := ℚ)) 8,coeff_C_mul]
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [← pow_one (X : ℚ⟦X⟧),coeff_X_pow_mul,coeff_derivative]
    push_cast
    ring

theorem coeff_iter (S : ℚ⟦X⟧) (n j : ℕ) :
    coeff n (iter S j) = (8*(n:ℚ))^j * coeff n S := by
  induction j with
  | zero => simp [iter]
  | succ j ih => rw [iter, coeff_D,ih,pow_succ]; ring

/-- The polynomial for a scaled derivative. Weight 0 represents 4B, weight 1 represents 4zA. -/
def step (w : ℕ) (p : Poly) : Poly :=
  Polynomial.X*Q*p.derivative-(w:Poly)*Q*p

theorem increase (W S : ℚ⟦X⟧) (w : ℕ) (p : Poly)
    (hW : D W = W*ev ((w:Poly)*Q)) (hS : W*S=ev p) :
    W*D S = ev (step w p) := by
  have h := congrArg D hS
  rw [Derivation.leibniz,Derivation.map_aeval,smul_eq_mul,smul_eq_mul,hW] at h
  have hz : D z = z*ev Q := by
    simpa only [ev,Q,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,Polynomial.aeval_X] using velocity
  rw [hz] at h
  simp only [step,map_sub,map_mul,Polynomial.aeval_X] at hW ⊢
  rw [map_mul] at h
  linear_combination h - ev ((w:Poly))*ev Q*hS

def basis (w : ℕ) : ℕ → Poly
  | 0 => seed
  | j+1 => step w (basis w j)

theorem iter_eq (W S : ℚ⟦X⟧) (w : ℕ) (hW : D W = W*ev ((w:Poly)*Q))
    (hs : W*S=ev seed) (j : ℕ) : W*iter S j=ev (basis w j) := by
  induction j with
  | zero => exact hs
  | succ j ih => exact increase W (iter S j) w (basis w j) hW ih

def combine {R : Type*} [Ring R] (v : ℕ → R) (j : ℕ) : List ℤ → R
  | [] => 0
  | c::cs => (c:R)*v j + combine v (j+1) cs

theorem combine_step (W S : ℚ⟦X⟧) (P : ℕ → Poly) (hp : ∀ j, W*iter S j=ev (P j))
    (cs : List ℤ) (j : ℕ) : W*combine (iter S) j cs = ev (combine P j cs) := by
  induction cs generalizing j with
  | nil => simp [combine]
  | cons c cs ih =>
    simp only [combine,map_add,map_mul,map_intCast,mul_add]
    rw [mul_left_comm W, hp, ih]

theorem combine_coeff (S : ℚ⟦X⟧) (n : ℕ) (cs : List ℤ) (j : ℕ) :
    coeff n (combine (iter S) j cs) =
      combine (fun i => (8*(n:ℚ))^i) j cs * coeff n S := by
  induction cs generalizing j with
  | nil => simp [combine]
  | cons c cs ih =>
    simp only [combine,map_add]
    rw [← map_intCast (C (R := ℚ)) c,coeff_C_mul,coeff_iter,ih]
    ring

/-- Replacing X by its rational parametrization after clearing a common denominator. -/
theorem clear_shift (W S : ℚ⟦X⟧) (w k l : ℕ) (cs : List ℤ)
    (hW : D W = W*ev ((w:Poly)*Q)) (hs : W*S=ev seed) :
    (ev denominator)^(k+l)*(W*(X^k*combine (iter S) 0 cs)) =
      ev (numerator^k*denominator^l*combine (basis w) 0 cs) := by
  rw [map_mul,map_mul,map_pow,map_pow,← combine_step W S _ (iter_eq W S w hW hs)]
  have h : X^k * (ev denominator)^k = (ev numerator)^k := by rw [← mul_pow,param]
  rw [← h,pow_add]
  ring


end
end A387084

/-! # Integer coefficient verification of the A387084 differential operators -/

namespace A387084.Certificate
open Conjectures.IntegerPolynomial
open scoped Polynomial

def q : Coeffs := [1,0,-6,0,5]
def seedCoeffs : Coeffs := [-1,0,5]
def num : Coeffs := [0,0,0,0,0,0,0,0,-256,0,256]
def den : Coeffs := pow seedCoeffs 5

theorem q_value : value q=Q := by simp [q,Q,value]; ring
theorem seed_value : value seedCoeffs=seed := by simp [seedCoeffs,seed,value]; ring
theorem num_value : value num=numerator := by simp [num,numerator,value]; ring
theorem den_value : value den=denominator := by rw [den,value_pow,seed_value]; rfl

def denseStep (w : ℕ) (p : Coeffs) : Coeffs :=
  add (mul (0::q) (deriv p)) (scale (-(w:ℤ)) (mul q p))

theorem step_value (w : ℕ) (p : Coeffs) : value (denseStep w p)=step w (value p) := by
  simp only [denseStep,value_add,value_mul,value_scale,value_deriv,value,Int.cast_zero,
    zero_add,q_value,step,Int.cast_neg,Int.cast_natCast]
  ring

end A387084.Certificate

/-! # A polynomial certificate for the binomial recurrence

The operators are written in ascending powers of 8X d/dX. The listed
polynomials are integer coefficient lists in ascending degree. Lean checks
each derivative and each cancellation using exact coefficient arithmetic.
-/

namespace A387084.BinomialCertificate
open A387084 A387084.Certificate Conjectures.IntegerPolynomial
noncomputable section

private def d0 : Coeffs :=
  [-1, 0, 5]

private theorem basis0 : basis 0 0=value d0 := seed_value.symm

private def d1 : Coeffs :=
  [0, 0, 10, 0, -60, 0, 50]

private theorem basis1 : basis 0 1=value d1 := by
  rw [show basis 0 1=step 0 (basis 0 0) by rfl,basis0,← step_value]
  exact value_eq (by decide +kernel)

private def d2 : Coeffs :=
  [0, 0, 20, 0, -360, 0, 1840, 0, -3000, 0, 1500]

private theorem basis2 : basis 0 2=value d2 := by
  rw [show basis 0 2=step 0 (basis 0 1) by rfl,basis1,← step_value]
  exact value_eq (by decide +kernel)

private def d3 : Coeffs :=
  [0, 0, 40, 0, -1680, 0, 19880, 0, -97440, 0, 214200, 0, -210000, 0, 75000]

private theorem basis3 : basis 0 3=value d3 := by
  rw [show basis 0 3=step 0 (basis 0 2) by rfl,basis2,← step_value]
  exact value_eq (by decide +kernel)

private def d4 : Coeffs :=
  [0, 0, 80, 0, -7200, 0, 160000, 0, -1528800, 0, 7415520, 0, -19269600, 0, 26880000, 0,
    -18900000, 0, 5250000]

private theorem basis4 : basis 0 4=value d4 := by
  rw [show basis 0 4=step 0 (basis 0 3) by rfl,basis3,← step_value]
  exact value_eq (by decide +kernel)

def c0 : List ℤ :=
  [0, -12288, 11264, -3072, 256]

def c1 : List ℤ :=
  [-491520, -640000, -280000, -50000, -3125]

private def v0 : Coeffs :=
  [0, 0, 0, 0, 0, 0, 0, 0, -125829120, 0, 1257246720, 0, -4287897600, 0, 6650880000, 0,
    -4838400000, 0, 1344000000]

private theorem block0 : combine (basis 0) 0 c0=value v0 := by
  have h := @value_eq (add (scale (0) d0) (add (scale (-12288) d1) (add (scale (11264) d2) (add (scale (-3072) d3) (add (scale (256) d4) ([])))))) v0 (by decide +kernel)
  simp only [value_add,value_scale,show value []=0 by rfl] at h
  simpa only [c0,combine,Nat.reduceAdd,basis0,basis1,basis2,basis3,basis4] using h

private def v1 : Coeffs :=
  [491520, 0, -16707600, 0, 245700000, 0, -2041200000, 0, 10489500000, 0, -34303500000, 0,
    70717500000, 0, -87750000000, 0, 59062500000, 0, -16406250000]

private theorem block1 : combine (basis 0) 0 c1=value v1 := by
  have h := @value_eq (add (scale (-491520) d0) (add (scale (-640000) d1) (add (scale (-280000) d2) (add (scale (-50000) d3) (add (scale (-3125) d4) ([])))))) v1 (by decide +kernel)
  simp only [value_add,value_scale,show value []=0 by rfl] at h
  simpa only [c1,combine,Nat.reduceAdd,basis0,basis1,basis2,basis3,basis4] using h

private def carry0 : Coeffs :=
  [491520, 0, -4419600, 0, 12330000, 0, -13650000, 0, 5250000]

private theorem cancel0 : value v0 = numerator*value carry0 := by
  have h := @value_eq v0 (add (mul num carry0) (scale (-1) ([]))) (by decide +kernel)
  simpa [value_add,value_mul,value_scale,num_value,den_value,sub_eq_add_neg,show value [] = 0 by rfl] using h

private theorem cancel1 : value v1 = 0 - denominator*value carry0 := by
  have h := @value_eq v1 (add ([]) (scale (-1) (mul den carry0))) (by decide +kernel)
  simpa [value_add,value_mul,value_scale,num_value,den_value,sub_eq_add_neg,show value [] = 0 by rfl] using h

theorem certificate :
    numerator^0*denominator^1*combine (basis 0) 0 c0 +
    numerator^1*denominator^0*combine (basis 0) 0 c1 = 0 := by
  rw [block0,block1,cancel0,cancel1]
  ring

end
end A387084.BinomialCertificate

/-! # A polynomial certificate for the Mathar recurrence

The operators are written in ascending powers of 8X d/dX. The listed
polynomials are integer coefficient lists in ascending degree. Lean checks
each derivative and each cancellation using exact coefficient arithmetic.
-/

namespace A387084.RecurrenceCertificate
open A387084 A387084.Certificate Conjectures.IntegerPolynomial
noncomputable section

private def d0 : Coeffs :=
  [-1, 0, 5]

private theorem basis0 : basis 1 0=value d0 := seed_value.symm

private def d1 : Coeffs :=
  [1, 0, -1, 0, -25, 0, 25]

private theorem basis1 : basis 1 1=value d1 := by
  rw [show basis 1 1=step 1 (basis 1 0) by rfl,basis0,← step_value]
  exact value_eq (by decide +kernel)

private def d2 : Coeffs :=
  [-1, 0, 5, 0, -74, 0, 570, 0, -1125, 0, 625]

private theorem basis2 : basis 1 2=value d2 := by
  rw [show basis 1 2=step 1 (basis 1 1) by rfl,basis1,← step_value]
  exact value_eq (by decide +kernel)

private def d3 : Coeffs :=
  [1, 0, -1, 0, -247, 0, 4207, 0, -26085, 0, 67125, 0, -73125, 0, 28125]

private theorem basis3 : basis 1 3=value d3 := by
  rw [show basis 1 3=step 1 (basis 1 2) by rfl,basis2,← step_value]
  exact value_eq (by decide +kernel)

private def d4 : Coeffs :=
  [-1, 0, 5, 0, -740, 0, 25476, 0, -312510, 0, 1804870, 0, -5342100, 0, 8212500, 0, -6215625, 0,
    1828125]

private theorem basis4 : basis 1 4=value d4 := by
  rw [show basis 1 4=step 1 (basis 1 3) by rfl,basis3,← step_value]
  exact value_eq (by decide +kernel)

private def d5 : Coeffs :=
  [1, 0, -1, 0, -2245, 0, 140725, 0, -2962950, 0, 30006150, 0, -167163930, 0, 540560250, 0,
    -1027624875, 0, 1124296875, 0, -652640625, 0, 155390625]

private theorem basis5 : basis 1 5=value d5 := by
  rw [show basis 1 5=step 1 (basis 1 4) by rfl,basis4,← step_value]
  exact value_eq (by decide +kernel)

def c0 : List ℤ :=
  [0, -239767388160, 127875940352, 223782895616, -127875940352, 15984492544]

def c1 : List ℤ :=
  [-362528290897920, -426550726164480, -199343882240000, -78454353920000, 3596288000000,
    -1005260800000]

def c2 : List ℤ :=
  [10236862464000000, 16355720192000000, 9217640000000000, 1686493000000000, 230755000000000,
    16756875000000]

def c3 : List ℤ :=
  [-283776000000000000, -375485600000000000, -170325000000000000, -33222265625000000,
    -2932617187500000, -76019287109375]

def c4 : List ℤ :=
  [-120000000000000000, -171250000000000000, -87890625000000000, -20751953125000000,
    -2288818359375000, -95367431640625]

private def v0 : Coeffs :=
  [0, 0, 0, 0, 0, 0, 0, 0, -13379979328880640, 0, 263934981816975360, 0, -2005268655998238720, 0,
    7596694019506176000, 0, -15631233260716032000, 0, 17737541812224000000, 0,
    -10432129204224000000, 0, 2483840286720000000]

private theorem block0 : combine (basis 1) 0 c0=value v0 := by
  have h := @value_eq (add (scale (0) d0) (add (scale (-239767388160) d1) (add (scale (127875940352) d2) (add (scale (223782895616) d3) (add (scale (-127875940352) d4) (add (scale (15984492544) d5) ([]))))))) v0 (by decide +kernel)
  simp only [value_add,value_scale,show value []=0 by rfl] at h
  simpa only [c0,combine,Nat.reduceAdd,basis0,basis1,basis2,basis3,basis4,basis5] using h

private def v1 : Coeffs :=
  [52265544253440, 0, -2285369084805120, 0, 44388998234112000, 0, -504193540964352000, 0,
    4125405214003200000, 0, -29064012464640000000, 0, 154568590508544000000, 0,
    -516076042867200000000, 0, 1010677826342400000000, 0, -1123637112000000000000, 0,
    656074036800000000000, 0, -156208104000000000000]

private theorem block1 : combine (basis 1) 0 c1=value v1 := by
  have h := @value_eq (add (scale (-362528290897920) d0) (add (scale (-426550726164480) d1) (add (scale (-199343882240000) d2) (add (scale (-78454353920000) d3) (add (scale (3596288000000) d4) (add (scale (-1005260800000) d5) ([]))))))) v1 (by decide +kernel)
  simp only [value_add,value_scale,show value []=0 by rfl] at h
  simpa only [c1,combine,Nat.reduceAdd,basis0,basis1,basis2,basis3,basis4,basis5] using h

private def v2 : Coeffs :=
  [-1626287397000000, 0, 80367317253000000, 0, -1715940020175000000, 0, 20994849470175000000, 0,
    -176125042736250000000, 0, 1038258949256250000000, 0, -4157186165643750000000, 0,
    11000608592343750000000, 0, -18654068124140625000000, 0, 19261551181640625000000, 0,
    -10936217373046875000000, 0, 2603861279296875000000]

private theorem block2 : combine (basis 1) 0 c2=value v2 := by
  have h := @value_eq (add (scale (10236862464000000) d0) (add (scale (16355720192000000) d1) (add (scale (9217640000000000) d2) (add (scale (1686493000000000) d3) (add (scale (230755000000000) d4) (add (scale (16756875000000) d5) ([]))))))) v2 (by decide +kernel)
  simp only [value_add,value_scale,show value []=0 by rfl] at h
  simpa only [c2,combine,Nat.reduceAdd,basis0,basis1,basis2,basis3,basis4,basis5] using h

private def v3 : Coeffs :=
  [48249732275390625, 0, -1876384201025390625, 0, 32537889627685546875, 0, -331647631131591796875,
    0, 2199931967834472656250, 0, -9910536620178222656250, 0, 30803395240173339843750, 0,
    -66111499717712402343750, 0, 96347359119415283203125, 0, -90829437732696533203125, 0,
    49613275051116943359375, 0, -11812684535980224609375]

private theorem block3 : combine (basis 1) 0 c3=value v3 := by
  have h := @value_eq (add (scale (-283776000000000000) d0) (add (scale (-375485600000000000) d1) (add (scale (-170325000000000000) d2) (add (scale (-33222265625000000) d3) (add (scale (-2932617187500000) d4) (add (scale (-76019287109375) d5) ([]))))))) v3 (by decide +kernel)
  simp only [value_add,value_scale,show value []=0 by rfl] at h
  simpa only [c3,combine,Nat.reduceAdd,basis0,basis1,basis2,basis3,basis4,basis5] using h

private def v4 : Coeffs :=
  [18082122802734375, 0, -858799896240234375, 0, 17818714141845703125, 0, -213412891387939453125,
    0, 1638039207458496093750, 0, -8440535545349121093750, 0, 29686577796936035156250, 0,
    -70932412147521972656250, 0, 112228381633758544921875, 0, -111405551433563232421875, 0,
    62240660190582275390625, 0, -14819204807281494140625]

private theorem block4 : combine (basis 1) 0 c4=value v4 := by
  have h := @value_eq (add (scale (-120000000000000000) d0) (add (scale (-171250000000000000) d1) (add (scale (-87890625000000000) d2) (add (scale (-20751953125000000) d3) (add (scale (-2288818359375000) d4) (add (scale (-95367431640625) d5) ([]))))))) v4 (by decide +kernel)
  simp only [value_add,value_scale,show value []=0 by rfl] at h
  simpa only [c4,combine,Nat.reduceAdd,basis0,basis1,basis2,basis3,basis4,basis5] using h

private def carry0 : Coeffs :=
  [52265544253440, 0, -978730478469120, 0, 6854350209024000, 0, -22820235804672000, 0,
    38239269120000000, 0, -31048003584000000, 0, 9702501120000000]

private def carry1 : Coeffs :=
  [-1626287397000000, 0, 39710132328000000, 0, -316614862725000000, 0, 1119085573800000000, 0,
    -1922442721875000000, 0, 1573597350000000000, 0, -491749171875000000]

private def carry2 : Coeffs :=
  [48249732275390625, 0, -670140894140625000, 0, 3721934205322265625, 0, -10751887119140625000, 0,
    16823730926513671875, 0, -13339313964843750000, 0, 4168535614013671875]

private def carry3 : Coeffs :=
  [18082122802734375, 0, -406746826171875000, 0, 3129512786865234375, 0, -10885711669921875000, 0,
    18578052520751953125, 0, -15174865722656250000, 0, 4742145538330078125]

private theorem cancel0 : value v0 = numerator*value carry0 := by
  have h := @value_eq v0 (add (mul num carry0) (scale (-1) ([]))) (by decide +kernel)
  simpa [value_add,value_mul,value_scale,num_value,den_value,sub_eq_add_neg,show value [] = 0 by rfl] using h

private theorem cancel1 : value v1 = numerator*value carry1 - denominator*value carry0 := by
  have h := @value_eq v1 (add (mul num carry1) (scale (-1) (mul den carry0))) (by decide +kernel)
  simpa [value_add,value_mul,value_scale,num_value,den_value,sub_eq_add_neg,show value [] = 0 by rfl] using h

private theorem cancel2 : value v2 = numerator*value carry2 - denominator*value carry1 := by
  have h := @value_eq v2 (add (mul num carry2) (scale (-1) (mul den carry1))) (by decide +kernel)
  simpa [value_add,value_mul,value_scale,num_value,den_value,sub_eq_add_neg,show value [] = 0 by rfl] using h

private theorem cancel3 : value v3 = numerator*value carry3 - denominator*value carry2 := by
  have h := @value_eq v3 (add (mul num carry3) (scale (-1) (mul den carry2))) (by decide +kernel)
  simpa [value_add,value_mul,value_scale,num_value,den_value,sub_eq_add_neg,show value [] = 0 by rfl] using h

private theorem cancel4 : value v4 = 0 - denominator*value carry3 := by
  have h := @value_eq v4 (add ([]) (scale (-1) (mul den carry3))) (by decide +kernel)
  simpa [value_add,value_mul,value_scale,num_value,den_value,sub_eq_add_neg,show value [] = 0 by rfl] using h

theorem certificate :
    numerator^0*denominator^4*combine (basis 1) 0 c0 +
    numerator^1*denominator^3*combine (basis 1) 0 c1 +
    numerator^2*denominator^2*combine (basis 1) 0 c2 +
    numerator^3*denominator^1*combine (basis 1) 0 c3 +
    numerator^4*denominator^0*combine (basis 1) 0 c4 = 0 := by
  rw [block0,block1,block2,block3,block4,cancel0,cancel1,cancel2,cancel3,cancel4]
  ring

end
end A387084.RecurrenceCertificate

/-! # Identifying the binomial input series in A387084 -/

namespace A387084
open PowerSeries BinomialCertificate
open scoped PowerSeries
noncomputable section

private def candidate : ℚ⟦X⟧ := g*z^2

/-- The generating series B has coefficient binomial(5n,n), as in OEIS A001449. -/
def B : ℚ⟦X⟧ := mk fun n => (Nat.choose (5*n) n : ℚ)

private theorem binomial_differential :
    combine (iter candidate) 0 c0 + X*combine (iter candidate) 0 c1 = 0 := by
  have hW : D 4 = 4*ev (((0:ℕ):Poly)*Q) := by simp only [Nat.cast_zero,zero_mul,map_zero,mul_zero]; exact D.map_natCast 4
  have hs : 4*candidate=ev seed := by
    simp only [candidate,ev,seed,map_sub,map_mul,map_pow,map_ofNat,map_one,Polynomial.aeval_X]
    linear_combination four_g
  have h := congrArg ev certificate
  simp only [map_add,map_zero] at h
  rw [← clear_shift 4 candidate 0 0 1 c0 hW hs, ← clear_shift 4 candidate 0 1 0 c1 hW hs] at h
  have four_ne : (4:ℚ⟦X⟧) ≠ 0 := by
    intro hf
    have := congrArg (constantCoeff (R := ℚ)) hf
    norm_num [map_ofNat] at this
  apply mul_left_cancel₀ (a := ev denominator*4) (mul_ne_zero denom_ne four_ne)
  rw [mul_zero]
  simpa only [Nat.reduceAdd,pow_zero,pow_one,one_mul,mul_add,mul_assoc] using h

private theorem candidate_rec (n : ℕ) :
    (4*(n:ℚ)+4)*(4*n+3)*(4*n+2)*(4*n+1)*coeff (n+1) candidate =
      5*(5*n+4)*(5*n+3)*(5*n+2)*(5*n+1)*coeff n candidate := by
  have h := congrArg (coeff (n+1)) binomial_differential
  rw [map_add, ← pow_one (X : ℚ⟦X⟧),coeff_X_pow_mul,combine_coeff,combine_coeff,map_zero] at h
  simp only [c0,c1,combine,Nat.reduceAdd,Int.cast_ofNat,Int.cast_neg,
    Nat.cast_succ] at h
  linear_combination (1/4096:ℚ)*h

private theorem choose_rec (n : ℕ) :
    (4*(n:ℚ)+4)*(4*n+3)*(4*n+2)*(4*n+1)*(Nat.choose (5*(n+1)) (n+1):ℚ) =
      5*(5*n+4)*(5*n+3)*(5*n+2)*(5*n+1)*(Nat.choose (5*n) n:ℚ) := by
  have h₀ := Nat.choose_mul_factorial_mul_factorial (n := 5*n) (k := n) (by omega)
  have h₁ := Nat.choose_mul_factorial_mul_factorial (n := 5*(n+1)) (k := n+1) (by omega)
  rw [show 5*n-n=4*n by omega] at h₀
  rw [show 5*(n+1)-(n+1)=4*n+4 by omega,
    show 5*(n+1)=5*n+5 by omega] at h₁
  have h0 : (Nat.choose (5*n) n:ℚ)*n.factorial*(4*n).factorial=(5*n).factorial := by exact_mod_cast h₀
  have h1 : (Nat.choose (5*n+5) (n+1):ℚ)*(n+1).factorial*(4*n+4).factorial=(5*n+5).factorial := by
    exact_mod_cast h₁
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] at h1
  rw [show 5*(n+1)=5*n+5 by omega]
  apply mul_left_cancel₀ (a := ((n:ℚ)+1)*n.factorial*(4*n).factorial) (by positivity)
  linear_combination h1 - (5*((n:ℚ)+1)*(5*n+4)*(5*n+3)*(5*n+2)*(5*n+1))*h0

theorem binomial_series : g*z^2 = B := by
  change candidate=B
  ext n
  rw [B,coeff_mk]
  induction n with
  | zero => norm_num [coeff_zero_eq_constantCoeff_apply,candidate,g_zero,z_zero]
  | succ n ih =>
    have hc := candidate_rec n
    rw [ih] at hc
    apply mul_left_cancel₀ (a := (4*(n:ℚ)+4)*(4*n+3)*(4*n+2)*(4*n+1)) (by positivity)
    exact hc.trans (choose_rec n).symm

end
end A387084

/-! # Mathar’s conjectured recurrence for Manyama’s sequence A387084

The original generating function is B/√(1+4(B−1)/5), with
B = ∑ binomial(5n,n) Xⁿ. The square root has constant term one.
-/

namespace A387084
open PowerSeries RecurrenceCertificate
open scoped PowerSeries
noncomputable section

/-- The explicit series in the rational parameter. -/
def F : ℚ⟦X⟧ := g*z

/-- The squaring identity for the normalized quotient, with the factor five cleared. -/
def Normalized (S : ℚ⟦X⟧) : Prop :=
  constantCoeff S = 1 ∧ S^2*(1+4*B)=5*B^2

theorem normalized : Normalized F := by
  constructor
  · simp [F,g_zero,z_zero]
  · rw [← binomial_series]
    change (g*z)^2*(1+4*(g*z^2))=5*(g*z^2)^2
    linear_combination (g*z)^2*four_g

/-- The original normalized radical and the literal quotient by that radical. -/
theorem original_quotient :
    constantCoeff z = 1 ∧ z^2=1+C (4/5:ℚ)*(B-1) ∧ F=B*z⁻¹ := by
  refine ⟨z_zero,?_,?_⟩
  · have hc : (5:ℚ⟦X⟧)*C (4/5:ℚ)=4 := by
      rw [← map_ofNat (C (R := ℚ)) 5,← map_mul]
      norm_num [map_ofNat]
    have h5 : (5:ℚ⟦X⟧) ≠ 0 := by
      intro he
      have := congrArg (constantCoeff (R := ℚ)) he
      norm_num [map_ofNat] at this
    apply mul_left_cancel₀ h5
    rw [← binomial_series]
    linear_combination -four_g - (g*z^2-1)*hc
  · rw [← binomial_series]
    change g*z = g*z^2*z⁻¹
    linear_combination -(g*z)*(PowerSeries.mul_inv_cancel z (by simp [z_zero]))

theorem normalized_unique {S : ℚ⟦X⟧} (hs : Normalized S) : S=F := by
  have nonzero : 1+4*B≠0 := by
    intro hz
    have := congrArg (constantCoeff (R := ℚ)) hz
    rw [← binomial_series] at this
    norm_num [map_ofNat,g_zero,z_zero] at this
  have he : S^2=F^2 := mul_right_cancel₀ nonzero (hs.2.trans normalized.2.symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · exact h
  · have hz := hs.1
    rw [h,map_neg,normalized.1] at hz
    norm_num at hz

/-- The five polynomial coefficients in R. J. Mathar's recurrence. -/
def p0 (n : ℚ) := 3902464*n*(8*n-5)*(8*n-3)*(8*n-1)*(8*n+1)
def p1 (n : ℚ) := 80*(-12565760000*n^5+68448000000*n^4-163457516000*n^3
  +200475354000*n^2-122843089511*n+29804717943)
def p2 (n : ℚ) := 125000*(134055000*n^5-1109795000*n^4+3726971625*n^3
  -6307124125*n^2+5325821766*n-1769460798)
def p3 (n : ℚ) := 48828125*(-1556875*n^5+15845625*n^4-60659875*n^3
  +103818375*n^2-67764178*n+1391424)
def p4 (n : ℚ) := -152587890625*(5*n-16)*(n-3)*(5*n-19)*(5*n-18)*(5*n-17)

def recurrenceAt (S : ℚ⟦X⟧) (n : ℕ) : Prop :=
  p0 n*coeff n S + p1 n*coeff (n-1) S + p2 n*coeff (n-2) S +
    p3 n*coeff (n-3) S + p4 n*coeff (n-4) S=0

private theorem differential :
    combine (iter F) 0 c0 + X*combine (iter F) 0 c1 + X^2*combine (iter F) 0 c2 +
      X^3*combine (iter F) 0 c3 + X^4*combine (iter F) 0 c4 = 0 := by
  have hW : D (4*z) = (4*z)*ev (((1:ℕ):Poly)*Q) := by
    have h4 : D 4=0 := D.map_natCast 4
    simp only [Derivation.leibniz,smul_eq_mul,h4,mul_zero,add_zero,Nat.cast_one,one_mul,
      ev,Q,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,Polynomial.aeval_X]
    rw [velocity]
    ring
  have hs : (4*z)*F=ev seed := by
    simp only [F,ev,seed,map_sub,map_mul,map_pow,map_ofNat,map_one,Polynomial.aeval_X]
    linear_combination four_g
  have h := congrArg ev certificate
  simp only [map_add,map_zero] at h
  rw [← clear_shift (4*z) F 1 0 4 c0 hW hs,← clear_shift (4*z) F 1 1 3 c1 hW hs,
    ← clear_shift (4*z) F 1 2 2 c2 hW hs,← clear_shift (4*z) F 1 3 1 c3 hW hs,
    ← clear_shift (4*z) F 1 4 0 c4 hW hs] at h
  have four_ne : (4:ℚ⟦X⟧) ≠ 0 := by
    intro hf
    have := congrArg (constantCoeff (R := ℚ)) hf
    norm_num [map_ofNat] at this
  apply mul_left_cancel₀ (a := (ev denominator)^4*(4*z))
    (mul_ne_zero (pow_ne_zero _ denom_ne) (mul_ne_zero four_ne z_ne))
  rw [mul_zero]
  simpa only [Nat.reduceAdd,pow_zero,pow_one,one_mul,mul_add,mul_assoc] using h

/-- Mathar’s recurrence for every index at which all five terms are defined. -/
theorem recurrence (m : ℕ) (hm : 4 ≤ m) : recurrenceAt F m := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 4 n]
  change p0 _ * _ + _ + _ + _ + _ = _
  rw [show n+4-1=n+3 by omega,show n+4-2=n+2 by omega,
    show n+4-3=n+1 by omega,show n+4-4=n by omega]
  have shift (k l : ℕ) (S : ℚ⟦X⟧) (hk : n+4=l+k) :
      coeff (n+4) (X^k*S)=coeff l S := hk ▸ coeff_X_pow_mul S k l
  have shift₁ (S : ℚ⟦X⟧) : coeff (n+4) (X*S)=coeff (n+3) S := by
    simpa only [pow_one] using shift 1 (n+3) S rfl
  have h := congrArg (coeff (n+4)) differential
  simp only [map_add,map_zero,shift₁,
    shift 2 (n+2) _ rfl,shift 3 (n+1) _ rfl,shift 4 n _ rfl,combine_coeff] at h
  simp only [c0,c1,c2,c3,c4,combine,Nat.reduceAdd,Int.cast_ofNat,Int.cast_neg,
    Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at h
  simp only [p0,p1,p2,p3,p4,Nat.cast_add,Nat.cast_ofNat]
  linear_combination (1/32768:ℚ)*h

theorem recurrence_of_normalized {S : ℚ⟦X⟧} (hs : Normalized S) (n : ℕ) (hn : 4 ≤ n) :
    recurrenceAt S n := normalized_unique hs ▸ recurrence n hn

end
end A387084

theorem OMA.solution : type_of% @OMA.S_oeis_a387084.main := by
  refine ⟨A387084.F,A387084.normalized,?_,A387084.recurrence⟩
  intro T hT
  exact A387084.normalized_unique hT
