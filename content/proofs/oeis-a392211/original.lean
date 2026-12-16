import OMAStatements.S_oeis_a392211
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Derivation.Basic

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
# Fixed points of coefficientwise contracting maps

If agreement through degree n−1 implies that the next iterates agree through
degree n, iteration starting at zero determines a unique formal power series.
-/

namespace Conjectures.SeriesFixedPoint
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]

abbrev Agree (n : ℕ) (a b : R⟦X⟧) := X^n ∣ a-b

theorem coefficients (n : ℕ) (a b : R⟦X⟧) :
    Agree n a b ↔ ∀ i<n, coeff i a=coeff i b := by
  simp only [Agree,X_pow_dvd_iff,map_sub,sub_eq_zero]

def approximant (f : R⟦X⟧ → R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => 0
  | n+1 => f (approximant f n)

def limit (f : R⟦X⟧ → R⟦X⟧) : R⟦X⟧ := mk fun n => coeff n (approximant f (n+1))

def Contracting (f : R⟦X⟧ → R⟦X⟧) := ∀ n a b, Agree n a b → Agree (n+1) (f a) (f b)

private theorem consecutive {f : R⟦X⟧ → R⟦X⟧} (hf : Contracting f) (n : ℕ) :
    Agree n (approximant f n) (approximant f (n+1)) := by
  induction n with
  | zero => simp [Agree]
  | succ n h => exact hf n _ _ h

private theorem close {f : R⟦X⟧ → R⟦X⟧} (hf : Contracting f) (n : ℕ) :
    Agree n (approximant f n) (limit f) := by
  apply (coefficients ..).mpr
  intro i hi
  rw [limit,coeff_mk]
  induction n,hi using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact (((coefficients ..).mp (consecutive hf n)) i hn).symm.trans ih

theorem fixed {f : R⟦X⟧ → R⟦X⟧} (hf : Contracting f) : limit f=f (limit f) := by
  ext n
  change coeff n (mk _) = _
  rw [coeff_mk]
  exact (coefficients ..).mp (hf n _ _ (close hf n)) n (by omega)

theorem unique {f : R⟦X⟧ → R⟦X⟧} (hf : Contracting f) {a : R⟦X⟧} (ha : a=f a) :
    a=limit f := by
  have h (n : ℕ) : Agree n a (limit f) := by
    induction n with
    | zero => simp [Agree]
    | succ n ih => simpa only [← ha, ← fixed hf] using hf n _ _ ih
  ext n
  exact (coefficients ..).mp (h (n+1)) n (by omega)

end
end Conjectures.SeriesFixedPoint

/-!
# Manyama’s algebraic generating series A392211

The rational parametrization is X = t(1−4t²)/(1+t²)² and
A = (t+t²)/(1+t²). The parameter is odd. The listed quartic singles out
the desired series with constant coefficient zero. The construction also
recovers the square root relating A(X) and A(−X).
-/

namespace A392211
open PowerSeries Conjectures.SeriesFixedPoint
open scoped PowerSeries
noncomputable section

private def update (u : ℚ⟦X⟧) := 1+X^2*(2*u^2+X^2*u^4+4*u^3)

private theorem contracts : Contracting update := by
  rintro n a b ⟨c,hc⟩
  let p := 2*(a+b)+X^2*(a^3+a^2*b+a*b^2+b^3)+4*(a^2+a*b+b^2)
  refine ⟨X*c*p,?_⟩
  simp only [update,pow_succ X n]
  dsimp only [p]
  linear_combination X^2*(2*(a+b)+X^2*(a^3+a^2*b+a*b^2+b^3)+4*(a^2+a*b+b^2))*hc

private def u : ℚ⟦X⟧ := limit update
private theorem eu : u=1+X^2*(2*u^2+X^2*u^4+4*u^3) := fixed contracts

/-- Odd parameter with leading term X. -/
def t : ℚ⟦X⟧ := X*u

def d : ℚ⟦X⟧ := 1+t^2
def v : ℚ⟦X⟧ := 1-15*t^2+4*t^4
def r : ℚ⟦X⟧ := t*(1-4*t^2)

theorem t_zero : constantCoeff t = 0 := by simp [t]
theorem d_zero : constantCoeff d = 1 := by simp [d,t_zero]
theorem v_zero : constantCoeff v = 1 := by simp [v,t_zero,map_ofNat]

theorem d_ne : d ≠ 0 := by
  intro h
  have := d_zero
  simp [h] at this

theorem v_ne : v ≠ 0 := by
  intro h
  have := v_zero
  simp [h] at this

theorem parameter_equation : X*d^2=r := by
  dsimp [d,r,t]
  linear_combination -X*eu

private theorem u_even : rescale (-1) u=u := by
  apply unique contracts
  have h := congrArg (rescale (-1:ℚ)) eu
  simp only [map_add,map_mul,map_pow,map_ofNat,map_one,rescale_neg_one_X,even_two.neg_pow] at h
  exact h

theorem t_odd : rescale (-1) t = -t := by
  simp only [t,map_mul,rescale_neg_one_X,u_even,neg_mul]

/-- The zero-constant branch of the source's quartic equation. -/
def F : ℚ⟦X⟧ := (t+t^2)*d⁻¹

theorem F_zero : constantCoeff F=0 := by simp [F,t_zero]
theorem F_eq : d*F=t+t^2 := by
  rw [F,mul_left_comm,PowerSeries.mul_inv_cancel _ (by simp [d_zero]),mul_one]

theorem F_neg : d*rescale (-1) F=t^2-t := by
  have h := congrArg (rescale (-1:ℚ)) F_eq
  have hd : rescale (-1) d = d := by simp [d,t_odd]
  simp only [map_mul,hd,map_add,map_pow,t_odd,even_two.neg_pow] at h
  linear_combination h

def quartic (S : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  25*S^4-35*S^3+(7+20*X)*S^2+(3-14*X)*S-(3*X-4*X^2)

theorem algebraic : quartic F=0 := by
  apply mul_left_cancel₀ (a := d^4) (pow_ne_zero _ d_ne)
  rw [mul_zero]
  calc
    d^4*quartic F =
        25*(d*F)^4-35*d*(d*F)^3+7*d^2*(d*F)^2+20*(X*d^2)*(d*F)^2+
        3*d^3*(d*F)-14*(X*d^2)*d*(d*F)-3*(X*d^2)*d^2+4*(X*d^2)^2 := by
          dsimp [quartic]; ring
    _ = 0 := by rw [F_eq,parameter_equation]; dsimp [d,r]; ring

theorem unique_quartic {S : ℚ⟦X⟧} (hc : constantCoeff S=0) (hs : quartic S=0) : S=F := by
  let H := 25*(S^3+S^2*F+S*F^2+F^3)-35*(S^2+S*F+F^2)+(7+20*X)*(S+F)+(3-14*X)
  have hH : H≠0 := by
    intro h
    have := congrArg (constantCoeff (R := ℚ)) h
    norm_num [H,hc,F_zero,map_ofNat] at this
  have h : (S-F)*H=0 := by
    calc _ = quartic S-quartic F := by dsimp [H,quartic]; ring
         _ = 0 := by rw [hs,algebraic,sub_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hH)

/-- The square root in the original functional equation, normalized at X=0. -/
theorem original_radical : ∃! R : ℚ⟦X⟧,
    constantCoeff R=1 ∧ R^2=1+4*rescale (-1) F-4*(rescale (-1) F)^2 ∧ 2*F=1-R := by
  refine ⟨1-2*F,⟨by simp [F_zero,map_ofNat],?_,by ring⟩,?_⟩
  · apply mul_left_cancel₀ (a := d^2) (pow_ne_zero _ d_ne)
    calc
      d^2*(1-2*F)^2=(d-2*(d*F))^2 := by ring
      _ = d^2+4*d*(d*rescale (-1) F)-4*(d*rescale (-1) F)^2 := by
        rw [F_eq,F_neg]; dsimp [d]; ring
      _ = _ := by ring
  · rintro R ⟨_,_,h⟩
    linear_combination h

abbrev E : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧ := (X : ℚ⟦X⟧) • derivative ℚ

theorem velocity : v*E t=r*d := by
  have ex : E X=X := by simp [E,Derivation.smul_apply,smul_eq_mul]
  have e4 : E 4=0 := E.map_natCast 4
  have h := congrArg E parameter_equation
  simp only [d,r,Derivation.leibniz,Derivation.leibniz_pow,map_add,map_sub,ex,
    Derivation.map_one_eq_zero,e4,smul_eq_mul,nsmul_eq_mul,zero_add,add_zero,mul_zero] at h
  have hp := parameter_equation
  dsimp only [d,r,v] at hp ⊢
  linear_combination -(1+t^2)*h + (4*t*(E t)+1+t^2)*hp

end
end A392211

/-! # Euler derivatives in the rational parameter for A392211 -/

namespace A392211
open PowerSeries
open scoped PowerSeries Polynomial
noncomputable section

abbrev Poly := Polynomial ℚ
abbrev ev := Polynomial.aeval t (R := ℚ)
private abbrev T : Poly := Polynomial.X
def pd : Poly := 1+T^2
def pv : Poly := 1-15*T^2+4*T^4
def pr : Poly := T*(1-4*T^2)
def pF : Poly := T+T^2

theorem eval_d : ev pd=d := by simp only [ev,pd,T,map_add,map_one,map_pow,Polynomial.aeval_X,d]
theorem eval_v : ev pv=v := by simp only [ev,pv,T,map_add,map_sub,map_mul,map_ofNat,
    map_one,map_pow,Polynomial.aeval_X,v]
theorem eval_r : ev pr=r := by simp only [ev,pr,T,map_mul,map_sub,map_ofNat,map_one,
    map_pow,Polynomial.aeval_X,r]
theorem eval_F : ev pF=d*F := by
  simpa only [ev,pF,T,map_add,map_pow,Polynomial.aeval_X] using F_eq.symm

def iter (S : ℚ⟦X⟧) : ℕ → ℚ⟦X⟧
  | 0 => S
  | i+1 => E (iter S i)

private theorem coeff_E (n : ℕ) (S : ℚ⟦X⟧) : coeff n (E S)=n*coeff n S := by
  change coeff n (X*(d⁄dX ℚ S)) = _
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n => rw [← pow_one (X : ℚ⟦X⟧),coeff_X_pow_mul,coeff_derivative]; push_cast; ring

theorem coeff_iter (n j : ℕ) (S : ℚ⟦X⟧) :
    coeff n (iter S j)=(n:ℚ)^j * coeff n S := by
  induction j with
  | zero => simp [iter]
  | succ j ih => rw [iter,coeff_E,ih,pow_succ]; ring

def step (b : ℕ) (P : Poly) : Poly :=
  pr*(P.derivative*pd*pv-P*pd.derivative*pv-(b:Poly)*P*pd*pv.derivative)

def basis : ℕ → Poly
  | 0 => pF
  | j+1 => step (2*j) (basis j)

private theorem weighted_power (b : ℕ) :
    v*E (v^b)=(b:ℚ⟦X⟧)*v^b*E v := by
  cases b with
  | zero => simp only [pow_zero,Derivation.map_one_eq_zero,mul_zero,Nat.cast_zero,zero_mul]
  | succ b =>
    rw [Derivation.leibniz_pow]
    simp only [nsmul_eq_mul,smul_eq_mul,Nat.add_sub_cancel,pow_succ,Nat.cast_succ]
    ring

private theorem increase (S : ℚ⟦X⟧) (b : ℕ) (P : Poly) (hp : d*v^b*S=ev P) :
    d*v^(b+2)*E S=ev (step b P) := by
  have dd : E d=ev pd.derivative*E t := by
    conv_lhs => rw [← eval_d]
    rw [Derivation.map_aeval,smul_eq_mul]
  have dv : E v=ev pv.derivative*E t := by
    conv_lhs => rw [← eval_v]
    rw [Derivation.map_aeval,smul_eq_mul]
  have h := congrArg E hp
  simp only [Derivation.leibniz,Derivation.map_aeval,smul_eq_mul,dd] at h
  have hw := weighted_power b
  rw [dv] at hw
  simp only [step,map_mul,map_sub,map_natCast,eval_d,eval_v,eval_r,pow_add]
  linear_combination v^2*h - S*d*v*hw -
    r*(v*ev pd.derivative+(b:ℚ⟦X⟧)*d*ev pv.derivative)*hp +
    (v*ev P.derivative - S*v^b*(v*ev pd.derivative+(b:ℚ⟦X⟧)*d*ev pv.derivative))*velocity

theorem weighted_iter (j : ℕ) : d*v^(2*j)*iter F j=ev (basis j) := by
  induction j with
  | zero => simpa only [Nat.mul_zero,pow_zero,mul_one,iter,basis] using eval_F.symm
  | succ j ih =>
    rw [Nat.mul_succ]
    exact increase _ _ _ ih

def scaled (j : ℕ) : Poly := pv^(8-2*j)*basis j

theorem fixed_weight (j : ℕ) (hj : j ≤ 4) : (d*v^8)*iter F j=ev (scaled j) := by
  rw [scaled,map_mul,map_pow,eval_v,← weighted_iter j]
  calc
    _ = d*(v^(8-2*j)*v^(2*j))*iter F j := by
      rw [← pow_add,show 8-2*j+2*j=8 by omega]
    _ = _ := by ring

def combine {R : Type*} [Ring R] (f : ℕ → R) (j : ℕ) : List ℤ → R
  | [] => 0
  | c::cs => (c:R)*f j+combine f (j+1) cs

theorem combine_weight (j : ℕ) (cs : List ℤ) (hlen : j+cs.length≤5) :
    (d*v^8)*combine (iter F) j cs=ev (combine scaled j cs) := by
  induction cs generalizing j with
  | nil => simp [combine]
  | cons c cs ih =>
    simp only [List.length_cons] at hlen
    simp only [combine,map_add,map_mul,map_intCast,mul_add]
    rw [mul_left_comm (d*v^8),fixed_weight j (by omega),ih (j+1) (by omega)]

theorem combine_coeff (n j : ℕ) (cs : List ℤ) :
    coeff n (combine (iter F) j cs)=combine (fun i => (n:ℚ)^i) j cs * coeff n F := by
  induction cs generalizing j with
  | nil => simp [combine]
  | cons c cs ih =>
    simp only [combine,map_add]
    rw [← map_intCast (C (R := ℚ)) c,coeff_C_mul,coeff_iter,ih]
    ring

theorem clear_shift (k l : ℕ) (cs : List ℤ) (h : cs.length≤5) :
    (d^2)^(k+l)*((d*v^8)*(X^k*combine (iter F) 0 cs)) =
      ev (pr^k*(pd^2)^l*combine scaled 0 cs) := by
  rw [map_mul,map_mul,map_pow,map_pow,map_pow,eval_d,eval_r,
    ← combine_weight 0 cs (by omega)]
  have hX : X^k*(d^2)^k=r^k := by rw [← mul_pow,parameter_equation]
  rw [← hX,pow_add]
  ring

/-- A constant correction accounts for the low degrees below the recurrence's starting index. -/
theorem clear_corrected (k l : ℕ) (cs : List ℤ) (e : ℤ) (h : cs.length≤5) :
    (d^2)^(k+l)*((d*v^8)*(X^k*(combine (iter F) 0 cs-(e:ℚ⟦X⟧)))) =
      ev (pr^k*(pd^2)^l*(combine scaled 0 cs-(e:Poly)*pd*pv^8)) := by
  have hc := clear_shift k l cs h
  simp only [map_mul,map_pow,map_sub,map_intCast,eval_d,eval_r,eval_v] at hc ⊢
  have hX : X^k*(d^2)^k=r^k := by rw [← mul_pow,parameter_equation]
  rw [pow_add] at hc ⊢
  linear_combination hc - (d^2)^l*(d*v^8)*(e:ℚ⟦X⟧)*hX

end
end A392211

/-! # Polynomial arithmetic used to check the certificate for A392211 -/

namespace A392211.Certificate
open Conjectures.IntegerPolynomial
open scoped Polynomial

def dn : Coeffs := [1,0,1]
def vn : Coeffs := [1,0,-15,0,4]
def rn : Coeffs := [0,1,0,-4]
def fn : Coeffs := [0,1,1]

theorem dd_value : value dn=pd := by simp [dn,pd,value]; ring
theorem vv_value : value vn=pv := by simp [vn,pv,value]; ring
theorem rr_value : value rn=pr := by simp [rn,pr,value]; ring
theorem ff_value : value fn=pF := by simp [fn,pF,value]; ring

def denseStep (b : ℕ) (p : Coeffs) : Coeffs :=
  mul rn (add (mul (mul (deriv p) dn) vn)
    (add (scale (-1) (mul (mul p (deriv dn)) vn))
      (scale (-(b:ℤ)) (mul (mul p dn) (deriv vn)))))

theorem step_value (b : ℕ) (p : Coeffs) : value (denseStep b p)=step b (value p) := by
  simp only [denseStep,value_add,value_mul,value_scale,value_deriv,dd_value,vv_value,
    rr_value,step,Int.cast_neg,Int.cast_one,Int.cast_natCast]
  ring

end A392211.Certificate

/-!
# The polynomial certificate for Mathar’s A392211 recurrence

Each cᵢ is the coefficient list of the ith shift as a polynomial in X d/dX.
Below degree five the differential identity has residual terms in degrees
three and four. The corresponding blocks subtract these terms explicitly.
-/

namespace A392211.RecurrenceCertificate
open A392211 A392211.Certificate Conjectures.IntegerPolynomial
noncomputable section

private def vp0 : Coeffs :=
  [1]

private theorem vp0_value : value vp0=pv^0 := by simp [vp0,value]

private def vp2 : Coeffs :=
  [1, 0, -30, 0, 233, 0, -120, 0, 16]

private theorem vp2_value : value vp2=pv^2 := by
  have h := @value_eq vp2 (mul vn vn) (by decide +kernel)
  simp only [value_mul,vv_value] at h
  rw [h]
  ring

private def vp4 : Coeffs :=
  [1, 0, -60, 0, 1366, 0, -14220, 0, 61521, 0, -56880, 0, 21856, 0, -3840, 0, 256]

private theorem vp4_value : value vp4=pv^4 := by
  have h := @value_eq vp4 (mul vp2 vp2) (by decide +kernel)
  simp only [value_mul,vp2_value,vp2_value] at h
  rw [h]
  ring

private def vp6 : Coeffs :=
  [1, 0, -90, 0, 3399, 0, -69300, 0, 813615, 0, -5380650, 0, 17790905, 0, -21522600, 0,
    13017840, 0, -4435200, 0, 870144, 0, -92160, 0, 4096]

private theorem vp6_value : value vp6=pv^6 := by
  have h := @value_eq vp6 (mul vp4 vp2) (by decide +kernel)
  simp only [value_mul,vp4_value,vp2_value] at h
  rw [h]
  ring

private def vp8 : Coeffs :=
  [1, 0, -120, 0, 6332, 0, -192360, 0, 3695398, 0, -46345320, 0, 377153084, 0, -1907683800, 0,
    5462672545, 0, -7630735200, 0, 6034449344, 0, -2966100480, 0, 946021888, 0, -196976640, 0,
    25935872, 0, -1966080, 0, 65536]

private theorem vp8_value : value vp8=pv^8 := by
  have h := @value_eq vp8 (mul vp6 vp2) (by decide +kernel)
  simp only [value_mul,vp6_value,vp2_value] at h
  rw [h]
  ring

private def p0 : Coeffs :=
  [0, 1, 1]

private theorem basis0 : basis 0=value p0 := ff_value.symm

def s0 : Coeffs :=
  [0, 1, 1, -120, -120, 6332, 6332, -192360, -192360, 3695398, 3695398, -46345320, -46345320,
    377153084, 377153084, -1907683800, -1907683800, 5462672545, 5462672545, -7630735200,
    -7630735200, 6034449344, 6034449344, -2966100480, -2966100480, 946021888, 946021888,
    -196976640, -196976640, 25935872, 25935872, -1966080, -1966080, 65536, 65536]

theorem scaled0 : scaled 0=value s0 := by
  have h := @value_eq (mul vp8 p0) s0 (by decide +kernel)
  simpa only [scaled,Nat.reduceMul,Nat.reduceSub,basis0,value_mul,vp8_value] using h

private def p1 : Coeffs :=
  [0, 1, 2, -20, -38, 83, 128, -80, -32, 16]

private theorem basis1 : basis 1=value p1 := by
  rw [show basis 1=step 0 (basis 0) by rfl,basis0,← step_value]
  exact value_eq (by decide +kernel)

def s1 : Coeffs :=
  [0, 1, 2, -110, -218, 5282, 10346, -144830, -279314, 2488948, 4698582, -27678210, -50657838,
    198532334, 346406830, -890132650, -1433858470, 2363584795, 3293311120, -3560530600,
    -3827750080, 3176517344, 2525284608, -1771405440, -1017526272, 637170688, 256815104,
    -148305920, -39796736, 21635072, 3473408, -1802240, -131072, 65536]

theorem scaled1 : scaled 1=value s1 := by
  have h := @value_eq (mul vp6 p1) s1 (by decide +kernel)
  simpa only [scaled,Nat.reduceMul,Nat.reduceSub,basis1,value_mul,vp6_value] using h

private def p2 : Coeffs :=
  [0, 1, 4, -20, -108, 206, 1132, -2660, -7236, 12521, 18336, -17840, -7552, 5216, 4608, -1280,
    -1024, 256]

private theorem basis2 : basis 2=value p2 := by
  rw [show basis 2=step 2 (basis 1) by rfl,basis1,← step_value]
  exact value_eq (by decide +kernel)

def s2 : Coeffs :=
  [0, 1, 4, -80, -348, 2772, 13076, -56560, -279564, 799438, 3780652, -8619280, -33960916,
    69837284, 204272860, -378536400, -783261380, 1187071545, 1678534880, -1944597600,
    -1737007360, 1638110144, 1156435456, -817745920, -562419712, 274267648, 192651264,
    -67133440, -42008576, 11845632, 5111808, -1310720, -262144, 65536]

theorem scaled2 : scaled 2=value s2 := by
  have h := @value_eq (mul vp4 p2) s2 (by decide +kernel)
  simpa only [scaled,Nat.reduceMul,Nat.reduceSub,basis2,value_mul,vp4_value] using h

private def p3 : Coeffs :=
  [0, 1, 8, 40, -104, -591, 640, -8200, -25600, 106515, 265400, -599360, -1208408, 1988555,
    2427008, -2836640, -1781120, 1041840, 2437120, -1331200, 112640, 125184, -65536, 40960,
    -32768, 4096]

private theorem basis3 : basis 3=value p3 := by
  rw [show basis 3=step 4 (basis 2) by rfl,basis2,← step_value]
  exact value_eq (by decide +kernel)

def s3 : Coeffs :=
  [0, 1, 8, 10, -344, -1558, 5624, 18730, -69992, 210028, 1195128, -5633850, -15213672,
    45761894, 103599688, -215057170, -388408024, 623101795, 770618944, -941739880, -798577408,
    655023584, 816970752, -484291200, -292773888, 204356608, 11190272, -26900480, 2031616,
    -1957888, 2883584, 163840, -524288, 65536]

theorem scaled3 : scaled 3=value s3 := by
  have h := @value_eq (mul vp2 p3) s3 (by decide +kernel)
  simpa only [scaled,Nat.reduceMul,Nat.reduceSub,basis3,value_mul,vp2_value] using h

private def p4 : Coeffs :=
  [0, 1, 16, 280, 720, 1452, -11248, -128440, -120240, 736438, 1615024, -2364280, -9149584,
    18919244, 45328816, -108301320, -166613648, 300982545, 366063488, -393648480, -569721856,
    354689984, 590239744, -598750720, 503422976, -284682752, 339640320, -76226560, -37486592,
    34455552, -23592960, 4587520, -1048576, 65536]

private theorem basis4 : basis 4=value p4 := by
  rw [show basis 4=step 6 (basis 3) by rfl,basis3,← step_value]
  exact value_eq (by decide +kernel)

def s4 : Coeffs :=
  [0, 1, 16, 280, 720, 1452, -11248, -128440, -120240, 736438, 1615024, -2364280, -9149584,
    18919244, 45328816, -108301320, -166613648, 300982545, 366063488, -393648480, -569721856,
    354689984, 590239744, -598750720, 503422976, -284682752, 339640320, -76226560, -37486592,
    34455552, -23592960, 4587520, -1048576, 65536]

theorem scaled4 : scaled 4=value s4 := by
  have h := @value_eq (mul vp0 p4) s4 (by decide +kernel)
  simpa only [scaled,Nat.reduceMul,Nat.reduceSub,basis4,value_mul,vp0_value] using h

def weight : Coeffs :=
  [1, 0, -119, 0, 6212, 0, -186028, 0, 3503038, 0, -42649922, 0, 330807764, 0, -1530530716, 0,
    3554988745, 0, -2168062655, 0, -1596285856, 0, 3068348864, 0, -2020078592, 0, 749045248, 0,
    -171040768, 0, 23969792, 0, -1900544, 0, 65536]

theorem weight_value : value weight=pd*pv^8 := by
  have h := @value_eq weight (mul dn vp8) (by decide +kernel)
  simpa only [value_mul,dd_value,vp8_value] using h

end
end A392211.RecurrenceCertificate

/-! # Checking the cancellations between the six shifts of Mathar’s recurrence -/

namespace A392211.RecurrenceCertificate
open A392211 A392211.Certificate Conjectures.IntegerPolynomial
noncomputable section

def c0 : List ℤ :=
  [0, -246424473600, 430902535680, -215110974720, 30632912640]

def c1 : List ℤ :=
  [0, 775523972928, -1226594799424, 512081651712, -61010825216]

def c2 : List ℤ :=
  [0, 279965082210, -86579762955, 2279192383230, -1127075797485]

def c3 : List ℤ :=
  [489273420000, -1997330284232, 5636627204216, -7617157280968, 2244769385584]

def c4 : List ℤ :=
  [-433778616000, -722700072000, 1848832008000, 2280453792000, 765822816000]

def c5 : List ℤ :=
  [0, 612666252800, 381317657600, -2450665011200, -1525270630400]

private def v0 : Coeffs :=
  [0, 0, 0, -939404966400, -179674767360, 272469647116800, 1530630829486080, 3354289237440000,
    -40262285138964480, -291477926278540800, 263634677415567360, 4245996903934118400,
    841835650074624000, -28094497212631564800, -18238303595354296320, 99181747688112345600,
    94275471252328796160, -195749062607845440000, -242822524460641320960, 229989826145236838400,
    349100947397839749120, -206943373928412979200, -281639572141768704000,
    169983736195623321600, 86795484399576023040, -91511837415043891200, 27725413278107566080,
    11069785662750720000, -9880058594831892480, 1249538747085619200, 3746643585269760,
    -15391210969497600]

private theorem block0 : combine scaled 0 c0-((0:ℤ):A392211.Poly)*pd*pv^8=value v0 := by
  have h := @value_eq (add (add (scale (0) s0) (add (scale (-246424473600) s1) (add (scale (430902535680) s2) (add (scale (-215110974720) s3) (add (scale (30632912640) s4) ([])))))) (scale (0) weight)) v0 (by decide +kernel)
  simp only [value_add,value_scale,weight_value,show value []=0 by rfl] at h
  simp only [c0,combine,Nat.reduceAdd,scaled0,scaled1,scaled2,scaled3,scaled4]
  push_cast at h ⊢
  linear_combination h

private def v1 : Coeffs :=
  [0, 0, -234851241600, 857732388480, 37706881756800, -190214090578560, -4449185602097280,
    -25515415416432000, 97791368189105280, 1012273143154623360, -479995928600342400,
    -13633495899612170880, -4862503452569193600, 90584082634138335360, 68372724189191107200,
    -329527707449172155520, -339978668284584044160, 677676689851649808000,
    867445555610323368960, -834274428134960417280, -1212085392610234675200,
    767953597364822845440, 922285753998799257600, -582190853852589957120,
    -279893310530951577600, 279741871691158487040, -52130171993822330880, -41793864816967680000,
    23991619229901127680, -856033796767088640, -660349520235724800, 14053087452856320,
    15391210969497600]

private theorem block1 : combine scaled 0 c1-((0:ℤ):A392211.Poly)*pd*pv^8=value v1 := by
  have h := @value_eq (add (add (scale (0) s0) (add (scale (775523972928) s1) (add (scale (-1226594799424) s2) (add (scale (512081651712) s3) (add (scale (-61010825216) s4) ([])))))) (scale (0) weight)) v1 (by decide +kernel)
  simp only [value_add,value_scale,weight_value,show value []=0 by rfl] at h
  simp only [c1,combine,Nat.reduceAdd,scaled0,scaled1,scaled2,scaled3,scaled4]
  push_cast at h ⊢
  linear_combination h

private def v2 : Coeffs :=
  [0, 1345501905000, 413937418680, -316659077470200, -1626439384433760, -3948719329698600,
    27259928293541880, 151800497303131800, -77999221519090080, 276276150615967800,
    1891783113752568360, -17178582360615371400, -35604708383139719520, 132512363943377500200,
    264330529194469197480, -584525335968537173400, -1031086119513578603040,
    1639883561671756380000, 2120492496301612986240, -2531196129844534857600,
    -2099238510883965463680, 1840649018304824140800, 1803656190333073336320,
    -854086790792421465600, -1470861528730840565760, 941266580254600243200,
    -302076040879360081920, -11106339983168716800, 39376070372470456320, -38264949464516198400,
    33693150727593000960, -5188142325271756800, -27127802670612480, 88178812846080000]

private theorem block2 : combine scaled 0 c2-((0:ℤ):A392211.Poly)*pd*pv^8=value v2 := by
  have h := @value_eq (add (add (scale (0) s0) (add (scale (279965082210) s1) (add (scale (-86579762955) s2) (add (scale (2279192383230) s3) (add (scale (-1127075797485) s4) ([])))))) (scale (0) weight)) v2 (by decide +kernel)
  simp only [value_add,value_scale,weight_value,show value []=0 by rfl] at h
  simp only [c2,combine,Nat.reduceAdd,scaled0,scaled1,scaled2,scaled3,scaled4]
  push_cast at h ⊢
  linear_combination h

private def v3 : Coeffs :=
  [-171245697000, -1243817555400, 14398411533000, 262427199682080, 1587916717004880,
    23299847535829440, 19906673421407280, -554638460433276000, -1448683554221258880,
    1396259947700085360, 15559059914227753920, 21629983884616727520, -74223301980131922000,
    -124463133305668343040, 218766506735113655760, 105854152433634682080,
    -508663167908356761240, 572332779968866575000, 879259622287856728440,
    -1293201319382538890880, -801745071323519612160, 1648137135353952368640,
    -996420348601566144000, -177616339420219115520, 1117054666970235002880,
    -1459496011712109711360, 1584727490485067796480, -144771564345470976000,
    -324008787744932167680, 128505068996831477760, -44464645080418222080, 4299607239591198720,
    -212531777175552000, -81514827310694400, 20842264854528000]

private theorem block3 : combine scaled 0 c3-((171245697000:ℤ):A392211.Poly)*pd*pv^8=value v3 := by
  have h := @value_eq (add (add (scale (489273420000) s0) (add (scale (-1997330284232) s1) (add (scale (5636627204216) s2) (add (scale (-7617157280968) s3) (add (scale (2244769385584) s4) ([])))))) (scale (-171245697000) weight)) v3 (by decide +kernel)
  simp only [value_add,value_scale,weight_value,show value []=0 by rfl] at h
  simp only [c3,combine,Nat.reduceAdd,scaled0,scaled1,scaled2,scaled3,scaled4]
  push_cast at h ⊢
  linear_combination h

private def v4 : Coeffs :=
  [151822515600, 3738629928000, 17946065307600, 220878807600000, 276246300811200,
    -3879997929744000, -10080355645012800, 27890984666160000, 48579015196744800,
    -880780794006336000, -521821792068679200, 9512698214122320000, 2449034139580478400,
    -59116195444720368000, 2316137512252958400, 197593595578874640000, -57972402011653254000,
    -231603418185387240000, 62202230901003618000, -161048078354639040000, 365153198580493094400,
    -119313232787682048000, 476343988941928934400, -507989697091537920000,
    393359770175976652800, -115763306164371456000, 159560602186062028800, -51214839789404160000,
    -13504362367716556800, 16936463589113856000, -12162777501224140800, 3618878383718400000,
    -1824274366621286400, 245014850961408000, -18478274995814400]

private theorem block4 : combine scaled 0 c4-((-151822515600:ℤ):A392211.Poly)*pd*pv^8=value v4 := by
  have h := @value_eq (add (add (scale (-433778616000) s0) (add (scale (-722700072000) s1) (add (scale (1848832008000) s2) (add (scale (2280453792000) s3) (add (scale (765822816000) s4) ([])))))) (scale (151822515600) weight)) v4 (by decide +kernel)
  simp only [value_add,value_scale,weight_value,show value []=0 by rfl] at h
  simp only [c4,combine,Nat.reduceAdd,scaled0,scaled1,scaled2,scaled3,scaled4]
  push_cast at h ⊢
  linear_combination h

private def v5 : Coeffs :=
  [0, -2981951731200, -41259047040000, -549481127040000, -521425877990400, 5896558826265600,
    14698458769996800, 39705024001920000, 77196534699340800, 191758746647654400,
    -1071915055842278400, -2831342945318784000, 7252960696371072000, 7260210984829363200,
    -32902219341562752000, 2525056021471872000, 28840767833748864000, -85353623103242304000,
    210880801699593216000, -14616903675028992000, -181459148943495168000, 424543706791697203200,
    -914271066233782272000, 702991095378223104000, -888230131806476697600,
    428364726475712102400, -314663736899587276800, 65728999983022080000, 11797658645771059200,
    -29983886764041830400, 32996213073012326400, -9002698785423360000, 2703952906813440000,
    -195425188655923200]

private theorem block5 : combine scaled 0 c5-((0:ℤ):A392211.Poly)*pd*pv^8=value v5 := by
  have h := @value_eq (add (add (scale (0) s0) (add (scale (612666252800) s1) (add (scale (381317657600) s2) (add (scale (-2450665011200) s3) (add (scale (-1525270630400) s4) ([])))))) (scale (0) weight)) v5 (by decide +kernel)
  simp only [value_add,value_scale,weight_value,show value []=0 by rfl] at h
  simp only [c5,combine,Nat.reduceAdd,scaled0,scaled1,scaled2,scaled3,scaled4]
  push_cast at h ⊢
  linear_combination h

private def carry0 : Coeffs :=
  [0, 0, -939404966400, -179674767360, 268712027251200, 1529912130416640, 4429137346444800,
    -34142636617297920, -273761376892761600, 127064130946375680, 3150951396363072000,
    1350092173860126720, -15490691627179276800, -12837934899913789440, 37218981179395238400,
    42923731652673638400, -46873137890264486400, -71127597849946767360, 42497274584178892800,
    64590555998052679680, -36954275591697408000, -23277348149557985280, 22166633828833689600,
    -6313908198655918080, -2845302099709132800, 2469780483483893760, -311422736085811200,
    -936660896317440, 3847802742374400]

private def carry1 : Coeffs :=
  [0, -1174256208000, 678057621120, 299843074243200, 1342050920787840, 1715808690856320,
    -51230203764512640, -159979787220090240, 867661097938769280, 1487942702443290240,
    -8592773708721513600, -8373282854141927040, 46202301378005120640, 44268142094023155840,
    -126120547910445486720, -150831967067144707200, 175076428765354581120,
    250087667324789698560, -168709621122709309440, -210567587624679989760,
    127891278870586214400, 70770760729697064960, -58903786869964308480, 7723422354097520640,
    10691340147915325440, -5071875684102635520, -403788117890826240, 239816724352204800,
    -3279106639134720, -4809753427968000]

private def carry2 : Coeffs :=
  [171245697000, 1091995039800, -18479532855000, -278664368244480, -1708316877983880,
    -22400153044751880, -11281096972938120, 598942907632434240, 1400850699418181400,
    -2621126972326182360, -17132556799418082600, -16204801213943586240, 92991655833887761800,
    157202605475538093480, -283227678366226448760, -433238063288957500800,
    499664723491374024960, 442862931643337349120, -393761455921284057600,
    -362238318920093890560, 165326447424814694400, 382872064401196584960,
    -254083644904351027200, 81401774152518696960, 6077730390985605120, -14393838961309777920,
    11024069291018158080, -8318800667274117120, 1234275710730240000, 7601727327436800,
    -20842264854528000]

private def carry3 : Coeffs :=
  [-151822515600, -3738629928000, -14660468545200, -172142500704000, 284815875447600,
    4501893156830400, 364740243200400, -54095792999616000, -47922401433178800,
    1000540244674632000, 590182027920495600, -10093748066963616000, 69470881338378000,
    64014590969390184000, -28905617592836706000, -226403781437987136000, 190299720138480192000,
    295984809231145728000, -441752957750994816000, 259662424674683904000, -17616337445680742400,
    -274962855878836224000, 236825894831875891200, -319559868538011648000, 19089341360318054400,
    75583901501659545600, -24118903341573734400, 7686962945458176000, 1005617062005964800,
    -245014850961408000, 18478274995814400]

private def carry4 : Coeffs :=
  [0, 2981951731200, 41259047040000, 543517223577600, 438907783910400, -6986575225152000,
    -15617533384857600, -26275390775193600, -46400375713536000, -132221389872115200,
    1180333340654208000, 3122061115838208000, -9567227001965952000, -13372111826633664000,
    50856340004840448000, 21097106515957248000, -120986220841463808000, 56531521897961472000,
    -19764700021506048000, -119543246636851200000, 341974769827971072000,
    -241988735415956275200, 250086226599346176000, -99470377909459353600, 46082908779813273600,
    12564764759162880000, -27588307259385446400, 8611848408111513600, -2703952906813440000,
    195425188655923200]

private theorem cancel0 : value v0 = pr*value carry0 := by
  have h := @value_eq v0 (add (mul rn carry0) (scale (-1) ([]))) (by decide +kernel)
  simpa [value_add,value_mul,value_scale,rr_value,dd_value,sub_eq_add_neg,pow_two,
    show value []=0 by rfl] using h

private theorem cancel1 : value v1 = pr*value carry1 - pd^2*value carry0 := by
  have h := @value_eq v1 (add (mul rn carry1) (scale (-1) (mul (mul dn dn) carry0))) (by decide +kernel)
  simpa [value_add,value_mul,value_scale,rr_value,dd_value,sub_eq_add_neg,pow_two,
    show value []=0 by rfl] using h

private theorem cancel2 : value v2 = pr*value carry2 - pd^2*value carry1 := by
  have h := @value_eq v2 (add (mul rn carry2) (scale (-1) (mul (mul dn dn) carry1))) (by decide +kernel)
  simpa [value_add,value_mul,value_scale,rr_value,dd_value,sub_eq_add_neg,pow_two,
    show value []=0 by rfl] using h

private theorem cancel3 : value v3 = pr*value carry3 - pd^2*value carry2 := by
  have h := @value_eq v3 (add (mul rn carry3) (scale (-1) (mul (mul dn dn) carry2))) (by decide +kernel)
  simpa [value_add,value_mul,value_scale,rr_value,dd_value,sub_eq_add_neg,pow_two,
    show value []=0 by rfl] using h

private theorem cancel4 : value v4 = pr*value carry4 - pd^2*value carry3 := by
  have h := @value_eq v4 (add (mul rn carry4) (scale (-1) (mul (mul dn dn) carry3))) (by decide +kernel)
  simpa [value_add,value_mul,value_scale,rr_value,dd_value,sub_eq_add_neg,pow_two,
    show value []=0 by rfl] using h

private theorem cancel5 : value v5 = 0 - pd^2*value carry4 := by
  have h := @value_eq v5 (add ([]) (scale (-1) (mul (mul dn dn) carry4))) (by decide +kernel)
  simpa [value_add,value_mul,value_scale,rr_value,dd_value,sub_eq_add_neg,pow_two,
    show value []=0 by rfl] using h

theorem certificate :
    pr^0*(pd^2)^5*(combine scaled 0 c0-((0:ℤ):A392211.Poly)*pd*pv^8) +
    pr^1*(pd^2)^4*(combine scaled 0 c1-((0:ℤ):A392211.Poly)*pd*pv^8) +
    pr^2*(pd^2)^3*(combine scaled 0 c2-((0:ℤ):A392211.Poly)*pd*pv^8) +
    pr^3*(pd^2)^2*(combine scaled 0 c3-((171245697000:ℤ):A392211.Poly)*pd*pv^8) +
    pr^4*(pd^2)^1*(combine scaled 0 c4-((-151822515600:ℤ):A392211.Poly)*pd*pv^8) +
    pr^5*(pd^2)^0*(combine scaled 0 c5-((0:ℤ):A392211.Poly)*pd*pv^8)=0 := by
  rw [block0,block1,block2,block3,block4,block5,
    cancel0,cancel1,cancel2,cancel3,cancel4,cancel5]
  ring

end
end A392211.RecurrenceCertificate

/-! # Mathar’s five-shift recurrence for Manyama’s A392211 -/

namespace A392211
open PowerSeries RecurrenceCertificate
open scoped PowerSeries
noncomputable section

/-- The six coefficients printed in OEIS A392211. -/
def p0 (n : ℚ) := 3840*n*(7977321*n-32086520)*(n-1)*(n-2)
def p1 (n : ℚ) := -64*(n-1)*(n-2)*(953294144*n^2-8954569952*n+20118837885)
def p2 (n : ℚ) := -15*(n-2)*(75138386499*n^3-602776477876*n^2
  +1515217257713*n-1239100034728)
def p3 (n : ℚ) := 8*(280596173198*n^4-4319298738497*n^3+24426073694308*n^2
  -60489429217342*n+55587559491135)
def p4 (n : ℚ) := 24000*(2*n-9)*(15954642*n^3-135968929*n^2+388189337*n-380277463)
def p5 (n : ℚ) := -12800*(29790442*n-101087659)*(n-5)*(2*n-9)*(2*n-11)

def recurrenceAt (S : ℚ⟦X⟧) (n : ℕ) : Prop :=
  p0 n*coeff n S + p1 n*coeff (n-1) S + p2 n*coeff (n-2) S + p3 n*coeff (n-3) S
    + p4 n*coeff (n-4) S + p5 n*coeff (n-5) S=0

private theorem differential :
    combine (iter F) 0 c0 + X*combine (iter F) 0 c1 + X^2*combine (iter F) 0 c2 +
      X^3*(combine (iter F) 0 c3-171245697000) +
      X^4*(combine (iter F) 0 c4+151822515600) + X^5*combine (iter F) 0 c5=0 := by
  have h := congrArg ev certificate
  simp only [map_add,map_zero] at h
  rw [← clear_corrected 0 5 c0 0 (by decide),← clear_corrected 1 4 c1 0 (by decide),
    ← clear_corrected 2 3 c2 0 (by decide),← clear_corrected 3 2 c3 171245697000 (by decide),
    ← clear_corrected 4 1 c4 (-151822515600) (by decide),← clear_corrected 5 0 c5 0 (by decide)] at h
  apply mul_left_cancel₀ (a := (d^2)^5*(d*v^8))
    (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ d_ne)) (mul_ne_zero d_ne (pow_ne_zero _ v_ne)))
  rw [mul_zero]
  simpa only [Nat.reduceAdd,pow_zero,pow_one,one_mul,mul_add,mul_assoc,Int.cast_zero,
    Int.cast_neg,Int.cast_ofNat,sub_zero,sub_neg_eq_add] using h

/-- The claimed recurrence holds from n=5, with a(0)=0 as in the generating function. -/
theorem recurrence (m : ℕ) (hm : 5 ≤ m) : recurrenceAt F m := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 5 n]
  change p0 _ * _ + _ + _ + _ + _ + _ = _
  rw [show n+5-1=n+4 by omega,show n+5-2=n+3 by omega,show n+5-3=n+2 by omega,
    show n+5-4=n+1 by omega,show n+5-5=n by omega]
  have shift (k l : ℕ) (S : ℚ⟦X⟧) (hk : n+5=l+k) :
      coeff (n+5) (X^k*S)=coeff l S := hk ▸ coeff_X_pow_mul S k l
  have shift₁ (S : ℚ⟦X⟧) : coeff (n+5) (X*S)=coeff (n+4) S := by
    simpa only [pow_one] using shift 1 (n+4) S rfl
  have h := congrArg (coeff (n+5)) differential
  simp only [map_add,map_zero,shift₁,shift 2 (n+3) _ rfl,shift 3 (n+2) _ rfl,
    shift 4 (n+1) _ rfl,shift 5 n _ rfl,map_sub,combine_coeff] at h
  rw [← map_ofNat (C (R := ℚ)) 171245697000, ← map_ofNat (C (R := ℚ)) 151822515600,
    coeff_C,coeff_C] at h
  simp only [Nat.add_eq_zero_iff,Nat.reduceEqDiff, and_false,↓reduceIte,
    c0,c1,c2,c3,c4,c5,combine,Nat.reduceAdd,Int.cast_ofNat,Int.cast_neg,
    Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at h
  simp only [p0,p1,p2,p3,p4,p5,Nat.cast_add,Nat.cast_ofNat]
  linear_combination h

theorem recurrence_of_quartic {S : ℚ⟦X⟧} (hc : constantCoeff S=0) (hs : quartic S=0)
    (n : ℕ) (hn : 5 ≤ n) : recurrenceAt S n := unique_quartic hc hs ▸ recurrence n hn

end
end A392211

theorem OMA.solution : type_of% @OMA.S_oeis_a392211.main := by
  refine ⟨A392211.F,A392211.F_zero,A392211.algebraic,?_,A392211.original_radical.exists,
    A392211.recurrence⟩
  intro T hc hs
  exact A392211.unique_quartic hc hs
