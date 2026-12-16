import OMAStatements.S_oeis_a129393
import Mathlib

open OMA.S_oeis_a129393
open PowerSeries

namespace P129393
noncomputable section

/-! ### Part 1: Conjectured sequences `q11` and `q2` -/

def q11 : ℕ → ℤ
  | 0 => 1
  | 1 => 5
  | 2 => -15
  | n + 3 => -2 * q11 (n + 2) - q11 (n + 1) + 4 * q11 n

def q2 : ℕ → ℤ
  | 0 => 0
  | 1 => 3
  | 2 => -5
  | 3 => 7
  | n + 4 => -2 * q2 (n + 3) - q2 (n + 2) + 4 * q2 (n + 1)

lemma q34 (n : ℕ) : 2 * q2 (n + 1) = q11 (n + 1) + q11 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      have hx : q2 (m + 4) = -2 * q2 (m + 3) - q2 (m + 2) + 4 * q2 (m + 1) := rfl
      have hs1 : q11 (m + 4) = -2 * q11 (m + 3) - q11 (m + 2) + 4 * q11 (m + 1) := rfl
      have hs0 : q11 (m + 3) = -2 * q11 (m + 2) - q11 (m + 1) + 4 * q11 m := rfl
      linarith

/-! ### Part 2: Uniqueness of `T` satisfying `IsA129392 T` -/

def alpha : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => alpha (n + 1) - alpha n

lemma q33 (n : ℕ) : alpha (n + 6) = alpha n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have h6 : alpha (m + 7) = alpha (m + 6) - alpha (m + 5) := rfl
    have h5 : alpha (m + 6) = alpha (m + 5) - alpha (m + 4) := rfl
    have h4 : alpha (m + 5) = alpha (m + 4) - alpha (m + 3) := rfl
    have h3 : alpha (m + 4) = alpha (m + 3) - alpha (m + 2) := rfl
    have h2 : alpha (m + 3) = alpha (m + 2) - alpha (m + 1) := rfl
    have h1 : alpha (m + 2) = alpha (m + 1) - alpha m := rfl
    linarith

lemma q29 (r : ℕ) : alpha (r + 1) - 2 * alpha r ≠ 0 := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rcases Nat.lt_or_ge r 6 with hr | hr
    · interval_cases r <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, r = m + 6 := ⟨r - 6, by omega⟩
      rw [show m + 6 + 1 = (m + 1) + 6 by omega, q33 (m + 1), q33 m]
      exact ih m (by omega)

lemma unique_A129392 {T1 T2 : ℕ → ℕ → ℤ} (h1 : IsA129392 T1) (h2 : IsA129392 T2) : T1 = T2 := by
  rcases h1 with ⟨h1_out, h1_edge, h1_sym, h1_rec⟩
  rcases h2 with ⟨h2_out, h2_edge, h2_sym, h2_rec⟩
  funext r
  induction r with
  | zero =>
    funext c
    cases c with
    | zero => rw [(h1_edge 0).1, (h2_edge 0).1]
    | succ c => rw [h1_out 0 (c + 1) (by omega), h2_out 0 (c + 1) (by omega)]
  | succ r ihr =>
    let d : ℕ → ℤ := fun c => T1 (r + 1) c - T2 (r + 1) c
    have hd0 : d 0 = 0 := by
      show T1 (r + 1) 0 - T2 (r + 1) 0 = 0
      rw [(h1_edge (r + 1)).1, (h2_edge (r + 1)).1, sub_self]
    have hd_rec : ∀ c, 1 ≤ c → c < 2 * (r + 1) → d (c + 1) = d c - d (c - 1) := by
      intro c hc1 hc2
      have e1 := h1_rec (r + 1) c (by omega) hc1 hc2
      have e2 := h2_rec (r + 1) c (by omega) hc1 hc2
      simp only [Nat.add_sub_cancel] at e1 e2
      have hprev : T1 r (c - 1) = T2 r (c - 1) := congrFun ihr (c - 1)
      show T1 (r + 1) (c + 1) - T2 (r + 1) (c + 1) =
        (T1 (r + 1) c - T2 (r + 1) c) - (T1 (r + 1) (c - 1) - T2 (r + 1) (c - 1))
      linarith
    have hd_alpha : ∀ c, c ≤ 2 * (r + 1) → d c = alpha c * d 1 := by
      intro c
      induction c using Nat.strong_induction_on with
      | _ c ihc =>
        intro hc
        match c with
        | 0 => simp [hd0, alpha]
        | 1 => simp [alpha]
        | k + 2 =>
          have hk1 : d (k + 1) = alpha (k + 1) * d 1 := ihc (k + 1) (by omega) (by omega)
          have hk0 : d k = alpha k * d 1 := ihc k (by omega) (by omega)
          have hstep := hd_rec (k + 1) (by omega) (by omega)
          have ha : alpha (k + 2) = alpha (k + 1) - alpha k := rfl
          rw [show k + 1 - 1 = k by omega] at hstep
          rw [hstep, hk1, hk0, ha]
          ring
    have hd_sym : d (r + 2) = d r := by
      show T1 (r + 1) (r + 2) - T2 (r + 1) (r + 2) = T1 (r + 1) r - T2 (r + 1) r
      have s1 := h1_sym (r + 1) r (by omega)
      have s2 := h2_sym (r + 1) r (by omega)
      rw [show 2 * (r + 1) - r = r + 2 by omega] at s1 s2
      rw [s1, s2]
    have hmid := hd_rec (r + 1) (by omega) (by omega)
    rw [show r + 1 - 1 = r by omega, hd_sym] at hmid
    have ha1 := hd_alpha (r + 1) (by omega)
    have ha0 := hd_alpha r (by omega)
    have hprod : (alpha (r + 1) - 2 * alpha r) * d 1 = 0 := by linarith
    have hd1 : d 1 = 0 := by
      rcases mul_eq_zero.mp hprod with hdet | hd1
      · exact absurd hdet (q29 r)
      · exact hd1
    funext c
    rcases le_or_gt c (2 * (r + 1)) with hc | hc
    · have hdc := hd_alpha c hc
      rw [hd1, mul_zero] at hdc
      exact sub_eq_zero.mp hdc
    · rw [h1_out (r + 1) c hc, h2_out (r + 1) c hc]

/-! ### Part 3: Quadratic extension `q0 = ℤ[[Y]][t] / (t^2 - (1 - Y)t + 1)` -/

/-- Elements `re + im * t` of `ℤ[[Y]][t] / (t^2 - (1 - Y) * t + 1)`. -/
structure q0 where
  re : PowerSeries ℤ
  im : PowerSeries ℤ

namespace q0

lemma ext_eq {p q : q0} (hre : p.re = q.re) (him : p.im = q.im) : p = q := by
  cases p; cases q; simp only at hre him; subst hre; subst him; rfl

def zero : q0 := ⟨0, 0⟩
def one : q0 := ⟨1, 0⟩
def add (p q : q0) : q0 := ⟨p.re + q.re, p.im + q.im⟩
def neg (p : q0) : q0 := ⟨-p.re, -p.im⟩
def mul (p q : q0) : q0 :=
  ⟨p.re * q.re - p.im * q.im,
   p.re * q.im + p.im * q.re + (1 - (PowerSeries.X : PowerSeries ℤ)) * p.im * q.im⟩

instance : Zero q0 := ⟨zero⟩
instance : One q0 := ⟨one⟩
instance : Add q0 := ⟨add⟩
instance : Neg q0 := ⟨neg⟩
instance : Mul q0 := ⟨mul⟩
instance : Sub q0 := ⟨fun p q => add p (neg q)⟩

@[simp] lemma zero_re : (0 : q0).re = 0 := rfl
@[simp] lemma zero_im : (0 : q0).im = 0 := rfl
@[simp] lemma one_re : (1 : q0).re = 1 := rfl
@[simp] lemma one_im : (1 : q0).im = 0 := rfl
@[simp] lemma add_re (p q : q0) : (p + q).re = p.re + q.re := rfl
@[simp] lemma add_im (p q : q0) : (p + q).im = p.im + q.im := rfl
@[simp] lemma neg_re (p : q0) : (-p).re = -p.re := rfl
@[simp] lemma neg_im (p : q0) : (-p).im = -p.im := rfl
@[simp] lemma sub_re (p q : q0) : (p - q).re = p.re - q.re := sub_eq_add_neg _ _
@[simp] lemma sub_im (p q : q0) : (p - q).im = p.im - q.im := sub_eq_add_neg _ _
@[simp] lemma mul_re (p q : q0) : (p * q).re = p.re * q.re - p.im * q.im := rfl
@[simp] lemma mul_im (p q : q0) :
    (p * q).im = p.re * q.im + p.im * q.re + (1 - (PowerSeries.X : PowerSeries ℤ)) * p.im * q.im := rfl

instance : CommRing q0 where
  add_assoc a b c := by apply ext_eq <;> simp <;> ring
  zero_add a := by apply ext_eq <;> simp
  add_zero a := by apply ext_eq <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply ext_eq <;> simp
  add_comm a b := by apply ext_eq <;> simp <;> ring
  mul_assoc a b c := by apply ext_eq <;> simp <;> ring
  one_mul a := by apply ext_eq <;> simp
  mul_one a := by apply ext_eq <;> simp
  left_distrib a b c := by apply ext_eq <;> simp <;> ring
  right_distrib a b c := by apply ext_eq <;> simp <;> ring
  zero_mul a := by apply ext_eq <;> simp
  mul_zero a := by apply ext_eq <;> simp
  mul_comm a b := by apply ext_eq <;> simp <;> ring
  sub_eq_add_neg _ _ := rfl

@[simp] lemma q39 : (2 : q0).re = 2 := by
  have h : (2 : q0) = 1 + 1 := by norm_num
  rw [h, add_re, one_re]; norm_num
@[simp] lemma q40 : (2 : q0).im = 0 := by
  have h : (2 : q0) = 1 + 1 := by norm_num
  rw [h, add_im, one_im, add_zero]
@[simp] lemma q41 : (3 : q0).re = 3 := by
  have h : (3 : q0) = 2 + 1 := by norm_num
  rw [h, add_re, q39, one_re]; norm_num
@[simp] lemma q42 : (3 : q0).im = 0 := by
  have h : (3 : q0) = 2 + 1 := by norm_num
  rw [h, add_im, q40, one_im, add_zero]
@[simp] lemma q43 : (4 : q0).re = 4 := by
  have h : (4 : q0) = 3 + 1 := by norm_num
  rw [h, add_re, q41, one_re]; norm_num
@[simp] lemma q44 : (4 : q0).im = 0 := by
  have h : (4 : q0) = 3 + 1 := by norm_num
  rw [h, add_im, q42, one_im, add_zero]

def ofPS (f : PowerSeries ℤ) : q0 := ⟨f, 0⟩

@[simp] lemma ofPS_re (f : PowerSeries ℤ) : (ofPS f).re = f := rfl
@[simp] lemma ofPS_im (f : PowerSeries ℤ) : (ofPS f).im = 0 := rfl

lemma q19 : ofPS 0 = 0 := rfl
lemma ofPS_one : ofPS 1 = 1 := rfl
lemma ofPS_add (f g : PowerSeries ℤ) : ofPS (f + g) = ofPS f + ofPS g := by apply ext_eq <;> simp
lemma ofPS_sub (f g : PowerSeries ℤ) : ofPS (f - g) = ofPS f - ofPS g := by apply ext_eq <;> simp
lemma ofPS_mul (f g : PowerSeries ℤ) : ofPS (f * g) = ofPS f * ofPS g := by apply ext_eq <;> simp
lemma ofPS_pow (f : PowerSeries ℤ) (n : ℕ) : ofPS (f ^ n) = (ofPS f) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, ofPS_mul, ih]

def t : q0 := ⟨0, 1⟩
def tb : q0 := ⟨1 - PowerSeries.X, -1⟩
def w : q0 := ofPS PowerSeries.X * t
def v : q0 := ofPS PowerSeries.X * tb

lemma t_add_tb : t + tb = ofPS (1 - PowerSeries.X) := by apply ext_eq <;> simp [t, tb]
lemma t_mul_tb : t * tb = 1 := by apply ext_eq <;> simp [t, tb] <;> ring
lemma w_eq : w = ⟨0, PowerSeries.X⟩ := by apply ext_eq <;> simp [w, t]
lemma v_eq : v = ⟨PowerSeries.X * (1 - PowerSeries.X), -PowerSeries.X⟩ := by
  apply ext_eq <;> simp [v, tb] <;> ring

lemma mul_ofPS_coeff_re_eq_zero {p q : q0} {N : ℕ}
    (hre : ∀ k ≤ N, p.re.coeff k = q.re.coeff k)
    (him : ∀ k ≤ N, p.im.coeff k = q.im.coeff k)
    (c : q0) :
    (∀ k ≤ N, (c * p).re.coeff k = (c * q).re.coeff k) ∧
    (∀ k ≤ N, (c * p).im.coeff k = (c * q).im.coeff k) := by
  have hmul : ∀ (f g1 g2 : PowerSeries ℤ),
      (∀ k ≤ N, g1.coeff k = g2.coeff k) → ∀ k ≤ N, (f * g1).coeff k = (f * g2).coeff k := by
    intro f g1 g2 hg k hk
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    have h2 : ij.2 ≤ N := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      omega
    rw [hg ij.2 h2]
  constructor
  · intro k hk
    simp only [mul_re, map_sub]
    rw [hmul c.re p.re q.re hre k hk, hmul c.im p.im q.im him k hk]
  · intro k hk
    simp only [mul_im, map_add]
    rw [hmul c.re p.im q.im him k hk, hmul c.im p.re q.re hre k hk,
      hmul ((1 - PowerSeries.X) * c.im) p.im q.im him k hk]

/-- Formal power series `∑_{r ≥ 0} a(r) * (Y * u)^r` in `q0`. -/
def sumPow (a : ℕ → ℤ) (u : q0) : q0 :=
  ⟨PowerSeries.mk fun n => ∑ r ∈ Finset.range (n + 1), a r * ((u ^ r).re.coeff (n - r)),
   PowerSeries.mk fun n => ∑ r ∈ Finset.range (n + 1), a r * ((u ^ r).im.coeff (n - r))⟩

def partSum (a : ℕ → ℤ) (u : q0) (N : ℕ) : q0 :=
  ∑ r ∈ Finset.range (N + 1), ofPS (PowerSeries.C (a r) * PowerSeries.X ^ r) * u ^ r

lemma sum_re (s : Finset ℕ) (f : ℕ → q0) :
    (∑ r ∈ s, f r).re = ∑ r ∈ s, (f r).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma q45 (s : Finset ℕ) (f : ℕ → q0) :
    (∑ r ∈ s, f r).im = ∑ r ∈ s, (f r).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma partSum_coeff_re' (a : ℕ → ℤ) (u : q0) (N k : ℕ) (hk : k ≤ N) :
    (partSum a u N).re.coeff k = (sumPow a u).re.coeff k := by
  unfold partSum sumPow
  rw [sum_re, map_sum, coeff_mk]
  have hterm : ∀ r,
      ((ofPS (PowerSeries.C (a r) * PowerSeries.X ^ r) * u ^ r).re).coeff k =
        if r ≤ k then a r * ((u ^ r).re.coeff (k - r)) else 0 := by
    intro r
    have h1 : (ofPS (PowerSeries.C (a r) * PowerSeries.X ^ r) * u ^ r).re =
        PowerSeries.C (a r) * ((u ^ r).re * PowerSeries.X ^ r) := by
      simp
      ring
    rw [h1, coeff_C_mul, coeff_mul_X_pow']
    split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

lemma partSum_coeff_im' (a : ℕ → ℤ) (u : q0) (N k : ℕ) (hk : k ≤ N) :
    (partSum a u N).im.coeff k = (sumPow a u).im.coeff k := by
  unfold partSum sumPow
  rw [q45, map_sum, coeff_mk]
  have hterm : ∀ r,
      ((ofPS (PowerSeries.C (a r) * PowerSeries.X ^ r) * u ^ r).im).coeff k =
        if r ≤ k then a r * ((u ^ r).im.coeff (k - r)) else 0 := by
    intro r
    have h1 : (ofPS (PowerSeries.C (a r) * PowerSeries.X ^ r) * u ^ r).im =
        PowerSeries.C (a r) * ((u ^ r).im * PowerSeries.X ^ r) := by
      simp
      ring
    rw [h1, coeff_C_mul, coeff_mul_X_pow']
    split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

lemma q10 (a : ℕ → ℤ) (u : q0) :
    (ofPS PowerSeries.X * u) * sumPow a u =
      sumPow (fun r => if r = 0 then 0 else a (r - 1)) u := by
  apply ext_eq <;> ext k
  · have h1 := (mul_ofPS_coeff_re_eq_zero
      (fun j hj => (partSum_coeff_re' a u (k + 1) j (by omega)).symm)
      (fun j hj => (partSum_coeff_im' a u (k + 1) j (by omega)).symm)
      (ofPS PowerSeries.X * u)).1 k (by omega)
    rw [h1, ← partSum_coeff_re' (fun r => if r = 0 then 0 else a (r - 1)) u (k + 1) k (by omega)]
    -- Compare (Y*u) * partSum a u (k+1) and partSum (shift a) u (k+1) at coeff k
    have hdiff : (ofPS PowerSeries.X * u) * partSum a u (k + 1) -
        partSum (fun r => if r = 0 then 0 else a (r - 1)) u (k + 1) =
        ofPS (PowerSeries.C (a (k + 1)) * PowerSeries.X ^ (k + 2)) * u ^ (k + 2) := by
      have hterm : ∀ r,
          (ofPS PowerSeries.X * u) * (ofPS (PowerSeries.C (a r) * PowerSeries.X ^ r) * u ^ r) =
            ofPS (PowerSeries.C (a r) * PowerSeries.X ^ (r + 1)) * u ^ (r + 1) := by
        intro r
        rw [pow_succ, pow_succ]
        have : PowerSeries.X * (PowerSeries.C (a r) * PowerSeries.X ^ r) =
            PowerSeries.C (a r) * (PowerSeries.X ^ r * PowerSeries.X) := by ring
        rw [mul_assoc, ← mul_assoc u, mul_comm u (ofPS _), mul_assoc, ← mul_assoc (ofPS PowerSeries.X),
          ← ofPS_mul, this, mul_comm u (u ^ r)]
      have hpart_lhs : (ofPS PowerSeries.X * u) * partSum a u (k + 1) =
          (∑ r ∈ Finset.range (k + 1), ofPS (PowerSeries.C (a r) * PowerSeries.X ^ (r + 1)) * u ^ (r + 1)) +
          ofPS (PowerSeries.C (a (k + 1)) * PowerSeries.X ^ (k + 2)) * u ^ (k + 2) := by
        unfold partSum
        rw [Finset.mul_sum]
        simp_rw [hterm]
        rw [Finset.sum_range_succ]
      have hpart_shift : partSum (fun r => if r = 0 then 0 else a (r - 1)) u (k + 1) =
          ∑ r ∈ Finset.range (k + 1), ofPS (PowerSeries.C (a r) * PowerSeries.X ^ (r + 1)) * u ^ (r + 1) := by
        unfold partSum
        rw [Finset.sum_range_succ']
        simp [q19]
      rw [hpart_lhs, hpart_shift]
      ring
    have hzero : ((ofPS (PowerSeries.C (a (k + 1)) * PowerSeries.X ^ (k + 2)) * u ^ (k + 2)).re).coeff k = 0 := by
      have : (ofPS (PowerSeries.C (a (k + 1)) * PowerSeries.X ^ (k + 2)) * u ^ (k + 2)).re =
          PowerSeries.C (a (k + 1)) * ((u ^ (k + 2)).re * PowerSeries.X ^ (k + 2)) := by
        simp; ring
      rw [this, coeff_C_mul, coeff_mul_X_pow']
      rw [if_neg (by omega), mul_zero]
    have hsub_c : (((ofPS PowerSeries.X * u) * partSum a u (k + 1) -
        partSum (fun r => if r = 0 then 0 else a (r - 1)) u (k + 1)).re).coeff k = 0 := by
      rw [hdiff]; exact hzero
    simp only [sub_re, map_sub] at hsub_c
    linarith
  · have h1 := (mul_ofPS_coeff_re_eq_zero
      (fun j hj => (partSum_coeff_re' a u (k + 1) j (by omega)).symm)
      (fun j hj => (partSum_coeff_im' a u (k + 1) j (by omega)).symm)
      (ofPS PowerSeries.X * u)).2 k (by omega)
    rw [h1, ← partSum_coeff_im' (fun r => if r = 0 then 0 else a (r - 1)) u (k + 1) k (by omega)]
    have hdiff : (ofPS PowerSeries.X * u) * partSum a u (k + 1) -
        partSum (fun r => if r = 0 then 0 else a (r - 1)) u (k + 1) =
        ofPS (PowerSeries.C (a (k + 1)) * PowerSeries.X ^ (k + 2)) * u ^ (k + 2) := by
      have hterm : ∀ r,
          (ofPS PowerSeries.X * u) * (ofPS (PowerSeries.C (a r) * PowerSeries.X ^ r) * u ^ r) =
            ofPS (PowerSeries.C (a r) * PowerSeries.X ^ (r + 1)) * u ^ (r + 1) := by
        intro r
        rw [pow_succ, pow_succ]
        have : PowerSeries.X * (PowerSeries.C (a r) * PowerSeries.X ^ r) =
            PowerSeries.C (a r) * (PowerSeries.X ^ r * PowerSeries.X) := by ring
        rw [mul_assoc, ← mul_assoc u, mul_comm u (ofPS _), mul_assoc, ← mul_assoc (ofPS PowerSeries.X),
          ← ofPS_mul, this, mul_comm u (u ^ r)]
      have hpart_lhs : (ofPS PowerSeries.X * u) * partSum a u (k + 1) =
          (∑ r ∈ Finset.range (k + 1), ofPS (PowerSeries.C (a r) * PowerSeries.X ^ (r + 1)) * u ^ (r + 1)) +
          ofPS (PowerSeries.C (a (k + 1)) * PowerSeries.X ^ (k + 2)) * u ^ (k + 2) := by
        unfold partSum
        rw [Finset.mul_sum]
        simp_rw [hterm]
        rw [Finset.sum_range_succ]
      have hpart_shift : partSum (fun r => if r = 0 then 0 else a (r - 1)) u (k + 1) =
          ∑ r ∈ Finset.range (k + 1), ofPS (PowerSeries.C (a r) * PowerSeries.X ^ (r + 1)) * u ^ (r + 1) := by
        unfold partSum
        rw [Finset.sum_range_succ']
        simp [q19]
      rw [hpart_lhs, hpart_shift]
      ring
    have hzero : ((ofPS (PowerSeries.C (a (k + 1)) * PowerSeries.X ^ (k + 2)) * u ^ (k + 2)).im).coeff k = 0 := by
      have : (ofPS (PowerSeries.C (a (k + 1)) * PowerSeries.X ^ (k + 2)) * u ^ (k + 2)).im =
          PowerSeries.C (a (k + 1)) * ((u ^ (k + 2)).im * PowerSeries.X ^ (k + 2)) := by
        simp; ring
      rw [this, coeff_C_mul, coeff_mul_X_pow']
      rw [if_neg (by omega), mul_zero]
    have hsub_c : (((ofPS PowerSeries.X * u) * partSum a u (k + 1) -
        partSum (fun r => if r = 0 then 0 else a (r - 1)) u (k + 1)).im).coeff k = 0 := by
      rw [hdiff]; exact hzero
    simp only [sub_im, map_sub] at hsub_c
    linarith

lemma q16 (c : ℤ) (k : ℕ) (u : q0) :
    sumPow (fun r => if r = k then c else 0) u =
      ofPS (PowerSeries.C c * PowerSeries.X ^ k) * u ^ k := by
  apply ext_eq <;> ext n
  · rw [← partSum_coeff_re' _ u (max n k) n (le_max_left n k)]
    unfold partSum
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      simp [hbk, q19]
    · intro hk
      exfalso
      exact hk (Finset.mem_range.mpr (by omega))
  · rw [← partSum_coeff_im' _ u (max n k) n (le_max_left n k)]
    unfold partSum
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      simp [hbk, q19]
    · intro hk
      exfalso
      exact hk (Finset.mem_range.mpr (by omega))

lemma q26 (u : q0) :
    let z := ofPS PowerSeries.X * u
    ((1 - z) * (1 + 3 * z + 4 * z ^ 2)) * sumPow q2 u = z * (3 + z) := by
  intro z
  set s0 := sumPow q2 u
  have h1 : z * s0 = sumPow (fun r => if r = 0 then 0 else q2 (r - 1)) u :=
    q10 q2 u
  have h2 : z ^ 2 * s0 = sumPow (fun r => if r < 2 then 0 else q2 (r - 2)) u := by
    rw [pow_two, mul_assoc, h1, q10]
    congr 1
    funext r
    rcases r with _ | _ | r <;> simp
  have h3 : z ^ 3 * s0 = sumPow (fun r => if r < 3 then 0 else q2 (r - 3)) u := by
    rw [pow_succ, mul_comm (z ^ 2) z, mul_assoc, h2, q10]
    congr 1
    funext r
    rcases r with _ | _ | _ | r <;> simp
  have hexp : ((1 - z) * (1 + 3 * z + 4 * z ^ 2)) * s0 =
      s0 + 2 * (z * s0) + (z ^ 2 * s0) - 4 * (z ^ 3 * s0) := by ring
  rw [hexp, h1, h2, h3]
  have hcomb :
      s0 + 2 * sumPow (fun r => if r = 0 then 0 else q2 (r - 1)) u +
        sumPow (fun r => if r < 2 then 0 else q2 (r - 2)) u -
        4 * sumPow (fun r => if r < 3 then 0 else q2 (r - 3)) u =
      sumPow (fun r => q2 r + 2 * (if r = 0 then 0 else q2 (r - 1)) +
        (if r < 2 then 0 else q2 (r - 2)) - 4 * (if r < 3 then 0 else q2 (r - 3))) u := by
    have h2c : ∀ (F : PowerSeries ℤ) (k : ℕ), ((2 : PowerSeries ℤ) * F).coeff k = 2 * F.coeff k := by
      intro F k
      have : (2 : PowerSeries ℤ) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
      rw [this, coeff_C_mul]
    have h4c : ∀ (F : PowerSeries ℤ) (k : ℕ), ((4 : PowerSeries ℤ) * F).coeff k = 4 * F.coeff k := by
      intro F k
      have : (4 : PowerSeries ℤ) = PowerSeries.C 4 := (map_ofNat PowerSeries.C 4).symm
      rw [this, coeff_C_mul]
    apply ext_eq <;> ext k <;>
      simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, q39, q40, q43, q44,
        zero_mul, sub_zero, add_zero, mul_zero, map_sub, map_add, h2c, h4c, s0, sumPow, coeff_mk] <;>
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] <;>
      (apply Finset.sum_congr rfl; intro r _; ring)
  rw [hcomb]
  have hfn : (fun r => q2 r + 2 * (if r = 0 then 0 else q2 (r - 1)) +
      (if r < 2 then 0 else q2 (r - 2)) - 4 * (if r < 3 then 0 else q2 (r - 3))) =
      (fun r => (if r = 1 then 3 else 0) + (if r = 2 then 1 else 0)) := by
    funext r
    match r with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | m + 4 =>
      simp only [Nat.succ_ne_zero, ite_false, show ¬ m + 4 < 2 by omega,
        show ¬ m + 4 < 3 by omega, show m + 4 ≠ 1 by omega, show m + 4 ≠ 2 by omega,
        show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
        show m + 4 - 3 = m + 1 by omega]
      have hx : q2 (m + 4) = -2 * q2 (m + 3) - q2 (m + 2) + 4 * q2 (m + 1) := rfl
      linarith
  rw [hfn]
  have hsplit : sumPow (fun r => (if r = 1 then (3 : ℤ) else 0) + (if r = 2 then 1 else 0)) u =
      sumPow (fun r => if r = 1 then (3 : ℤ) else 0) u +
      sumPow (fun r => if r = 2 then (1 : ℤ) else 0) u := by
    apply ext_eq <;> ext k <;> simp [sumPow, Finset.sum_add_distrib, add_mul]
  rw [hsplit, q16, q16]
  have h3q : ofPS (PowerSeries.C 3 * PowerSeries.X ^ 1) * u ^ 1 = 3 * z := by
    have : ofPS (PowerSeries.C 3) = (3 : q0) := by apply ext_eq <;> simp
    rw [pow_one, pow_one, ofPS_mul, this, mul_assoc]
  have h1q : ofPS (PowerSeries.C 1 * PowerSeries.X ^ 2) * u ^ 2 = z ^ 2 := by
    rw [map_one, one_mul, pow_two, pow_two, ofPS_mul]
    ring
  rw [h3q, h1q]
  ring

lemma q21 (u : q0) :
    let z := ofPS PowerSeries.X * u
    (1 - z) * sumPow (fun r => if r = 0 then 0 else 1) u = z := by
  intro z
  set g := sumPow (fun r => if r = 0 then 0 else 1) u
  have h1 : z * g = sumPow (fun r => if r < 2 then 0 else 1) u := by
    rw [q10]
    congr 1
    funext r
    rcases r with _ | _ | r <;> simp
  rw [sub_mul, one_mul, h1]
  have hsub : g - sumPow (fun r => if r < 2 then 0 else 1) u =
      sumPow (fun r => if r = 1 then (1 : ℤ) else 0) u := by
    apply ext_eq <;> ext k
    · simp only [sub_re, map_sub, g, sumPow, coeff_mk, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r _
      rcases r with _ | _ | r <;> simp
    · simp only [sub_im, map_sub, g, sumPow, coeff_mk, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r _
      rcases r with _ | _ | r <;> simp
  rw [hsub, q16]
  rw [map_one, one_mul, pow_one, pow_one]

/-- The main algebraic kernel identity in `q0`! -/
lemma kernel_identity :
    sumPow q2 t + sumPow q2 tb =
      ofPS PowerSeries.X +
        (1 - t) * sumPow (fun r => if r = 0 then 0 else 1) t +
        (1 - tb) * sumPow (fun r => if r = 0 then 0 else 1) tb := by
  set U := sumPow q2 t
  set V := sumPow q2 tb
  set Gw := sumPow (fun r => if r = 0 then 0 else 1) t
  set Gv := sumPow (fun r => if r = 0 then 0 else 1) tb
  have hU : (1 - w) * (1 + 3 * w + 4 * w ^ 2) * U = w * (3 + w) := q26 t
  have hV : (1 - v) * (1 + 3 * v + 4 * v ^ 2) * V = v * (3 + v) := q26 tb
  have hGw : (1 - w) * Gw = w := q21 t
  have hGv : (1 - v) * Gv = v := q21 tb
  set Dw := (1 - w) * (1 + 3 * w + 4 * w ^ 2)
  set Dv := (1 - v) * (1 + 3 * v + 4 * v ^ 2)
  set D := Dw * Dv
  have hmul : D * (U + V) = D * (ofPS PowerSeries.X + (1 - t) * Gw + (1 - tb) * Gv) := by
    have hL : D * (U + V) = Dv * (w * (3 + w)) + Dw * (v * (3 + v)) := by
      calc D * (U + V)
          = Dv * (Dw * U) + Dw * (Dv * V) := by ring
        _ = Dv * (w * (3 + w)) + Dw * (v * (3 + v)) := by rw [hU, hV]
    have hR : D * (ofPS PowerSeries.X + (1 - t) * Gw + (1 - tb) * Gv) =
        D * ofPS PowerSeries.X +
        (1 - t) * (1 + 3 * w + 4 * w ^ 2) * Dv * w +
        (1 - tb) * (1 + 3 * v + 4 * v ^ 2) * Dw * v := by
      calc D * (ofPS PowerSeries.X + (1 - t) * Gw + (1 - tb) * Gv)
          = D * ofPS PowerSeries.X +
            (1 - t) * (1 + 3 * w + 4 * w ^ 2) * Dv * ((1 - w) * Gw) +
            (1 - tb) * (1 + 3 * v + 4 * v ^ 2) * Dw * ((1 - v) * Gv) := by ring
        _ = D * ofPS PowerSeries.X +
            (1 - t) * (1 + 3 * w + 4 * w ^ 2) * Dv * w +
            (1 - tb) * (1 + 3 * v + 4 * v ^ 2) * Dw * v := by rw [hGw, hGv]
    rw [hL, hR]
    dsimp only [D, Dw, Dv]
    rw [w_eq, v_eq]
    apply ext_eq <;> simp [t, tb, ofPS, pow_two, pow_three] <;> ring
  -- Now cancel `D`: `D.im = 0` and `D.re.coeff 0 = 1`, so `D.re ≠ 0`!
  have hDim : D.im = 0 := by
    dsimp only [D, Dw, Dv]
    rw [w_eq, v_eq]
    simp [pow_two]
    ring
  have hDre0 : D.re.coeff 0 = 1 := by
    have hconst : ∀ (p q : q0), (p * q).re.coeff 0 = p.re.coeff 0 * q.re.coeff 0 - p.im.coeff 0 * q.im.coeff 0 := by
      intro p q
      simp [PowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_mul]
    have hconst_im : ∀ (p q : q0), (p * q).im.coeff 0 =
        p.re.coeff 0 * q.im.coeff 0 + p.im.coeff 0 * q.re.coeff 0 + p.im.coeff 0 * q.im.coeff 0 := by
      intro p q
      simp [PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_mul, map_sub]
    have hw_re : PowerSeries.constantCoeff w.re = 0 := by simp [w_eq]
    have hw_im : PowerSeries.constantCoeff w.im = 0 := by simp [w_eq]
    have hv_re : PowerSeries.constantCoeff v.re = 0 := by simp [v_eq, map_mul]
    have hv_im : PowerSeries.constantCoeff v.im = 0 := by simp [v_eq]
    have hDw_re : Dw.re.coeff 0 = 1 := by
      dsimp only [Dw]
      simp [pow_two, PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_sub, map_mul,
        hw_re, hw_im]
    have hDw_im : Dw.im.coeff 0 = 0 := by
      dsimp only [Dw]
      simp [pow_two, PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_sub, map_mul,
        hw_re, hw_im]
    have hDv_re : Dv.re.coeff 0 = 1 := by
      dsimp only [Dv]
      simp [pow_two, PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_sub, map_mul,
        hv_re, hv_im]
    have hDv_im : Dv.im.coeff 0 = 0 := by
      dsimp only [Dv]
      simp [pow_two, PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_sub, map_mul,
        hv_re, hv_im]
    dsimp only [D]
    rw [hconst, hDw_re, hDv_re, hDw_im, hDv_im]
    norm_num
  have hDre_ne : D.re ≠ 0 := by
    intro h0
    rw [h0] at hDre0
    simp at hDre0
  have hdiff : D * ((U + V) - (ofPS PowerSeries.X + (1 - t) * Gw + (1 - tb) * Gv)) = 0 := by
    rw [mul_sub, hmul, sub_self]
  set Q := (U + V) - (ofPS PowerSeries.X + (1 - t) * Gw + (1 - tb) * Gv)
  have hQre : Q.re = 0 := by
    have h := congrArg q0.re hdiff
    simp [hDim] at h
    exact h.resolve_left hDre_ne
  have hQim : Q.im = 0 := by
    have h := congrArg q0.im hdiff
    simp [hDim] at h
    exact h.resolve_left hDre_ne
  have hQ0 : Q = 0 := by
    apply ext_eq
    · exact hQre
    · exact hQim
  exact sub_eq_zero.mp hQ0

end q0

/-! ### Part 4: Chebyshev polynomials `q1` and the exact kernel vanishing -/

def q1 : ℕ → Polynomial ℤ
  | 0 => 2
  | 1 => 1 - Polynomial.X
  | n + 2 => (1 - Polynomial.X) * q1 (n + 1) - q1 n

def q4 (P : Polynomial ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun k => P.coeff k

lemma polyToPS_add (P Q : Polynomial ℤ) : q4 (P + Q) = q4 P + q4 Q := by
  ext k; simp [q4]

lemma q36 (P Q : Polynomial ℤ) : q4 (P - Q) = q4 P - q4 Q := by
  ext k; simp [q4]

lemma q20 (P : Polynomial ℤ) :
    q4 ((1 - Polynomial.X) * P) = (1 - PowerSeries.X) * q4 P := by
  ext k
  cases k with
  | zero =>
    simp [q4, sub_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_sub]
  | succ k =>
    simp only [q4, sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
      coeff_mk, map_sub, PowerSeries.coeff_succ_X_mul]

lemma q17 (r : ℕ) :
    q0.t ^ r + q0.tb ^ r = q0.ofPS (q4 (q1 r)) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    match r with
    | 0 =>
      apply q0.ext_eq <;> ext k
      · simp [q1, q4, PowerSeries.coeff_zero_eq_constantCoeff]
        cases k <;> simp
      · simp
    | 1 =>
      rw [pow_one, pow_one, q0.t_add_tb]
      congr 1
      ext k
      cases k with
      | zero => simp [q1, q4]
      | succ k =>
        cases k with
        | zero => simp [q1, q4, Polynomial.coeff_one]
        | succ k =>
          simp [q1, q4, Polynomial.coeff_one, Polynomial.coeff_X, PowerSeries.coeff_X,
            show (1 : ℕ) ≠ k + 1 + 1 by omega]
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      have hid : q0.t ^ (m + 2) + q0.tb ^ (m + 2) =
          (q0.t + q0.tb) * (q0.t ^ (m + 1) + q0.tb ^ (m + 1)) -
          (q0.t * q0.tb) * (q0.t ^ m + q0.tb ^ m) := by ring
      rw [hid, q0.t_add_tb, q0.t_mul_tb, one_mul, h1, h0,
        ← q0.ofPS_mul, ← q0.ofPS_sub]
      congr 1
      have hc : q1 (m + 2) = (1 - Polynomial.X) * q1 (m + 1) - q1 m := rfl
      rw [hc, q36, q20]

def q6 : ℕ → Polynomial ℤ
  | 0 => Polynomial.X
  | r + 1 => Polynomial.C (1 - q2 (r + 1)) * q1 (r + 1) - q1 (r + 2)

lemma q7 (r k : ℕ) (hk : r < k) : (q1 r).coeff k = 0 := by
  induction r using Nat.strong_induction_on generalizing k with
  | _ r ih =>
    match r with
    | 0 =>
      have hk0 : k ≠ 0 := by omega
      rw [q1, show (2 : Polynomial ℤ) = Polynomial.C 2 by simp, Polynomial.coeff_C, if_neg hk0]
    | 1 =>
      have hk0 : k ≠ 0 := by omega
      have hk1 : (1 : ℕ) ≠ k := by omega
      simp [q1, Polynomial.coeff_one, Polynomial.coeff_X, hk0, hk1]
    | m + 2 =>
      have hc : q1 (m + 2) = (1 - Polynomial.X) * q1 (m + 1) - q1 m := rfl
      rw [hc, sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_sub]
      cases k with
      | zero => omega
      | succ k =>
        rw [Polynomial.coeff_X_mul, ih (m + 1) (by omega) (k + 1) (by omega),
          ih (m + 1) (by omega) k (by omega), ih m (by omega) (k + 1) (by omega)]
        norm_num

lemma q24 (r k : ℕ) (hk : r + 1 < k) : (q6 r).coeff k = 0 := by
  cases r with
  | zero =>
    have : (1 : ℕ) ≠ k := by omega
    simp [q6, Polynomial.coeff_X, this]
  | succ r =>
    simp only [q6, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rw [q7 (r + 1) k (by omega), q7 (r + 2) k (by omega)]
    ring

lemma q25 (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (q6 m).coeff (n - m) = 0 := by
  have hker := congrArg (fun q : q0 => q.re.coeff n) q0.kernel_identity
  have hsum_re : ∀ a : ℕ → ℤ,
      (q0.sumPow a q0.t + q0.sumPow a q0.tb).re.coeff n =
        ∑ r ∈ Finset.range (n + 1), a r * (q1 r).coeff (n - r) := by
    intro a
    simp only [q0.add_re, map_add, q0.sumPow, coeff_mk, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [← mul_add, ← map_add, ← q0.add_re, q17 r]
    simp [q4]
  have htsum_re : ∀ a : ℕ → ℤ,
      (q0.t * q0.sumPow a q0.t + q0.tb * q0.sumPow a q0.tb).re.coeff n =
        ∑ r ∈ Finset.range (n + 1), a r * (q1 (r + 1)).coeff (n - r) := by
    intro a
    -- Compare via partSum up to n
    have ht1 := (q0.mul_ofPS_coeff_re_eq_zero
      (fun j hj => (q0.partSum_coeff_re' a q0.t n j hj).symm)
      (fun j hj => (q0.partSum_coeff_im' a q0.t n j hj).symm) q0.t).1 n le_rfl
    have htb1 := (q0.mul_ofPS_coeff_re_eq_zero
      (fun j hj => (q0.partSum_coeff_re' a q0.tb n j hj).symm)
      (fun j hj => (q0.partSum_coeff_im' a q0.tb n j hj).symm) q0.tb).1 n le_rfl
    simp only [q0.add_re, map_add]
    rw [ht1, htb1, ← map_add, ← q0.add_re]
    unfold q0.partSum
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, q0.sum_re, map_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have hr' : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hterm :
        q0.t * (q0.ofPS (PowerSeries.C (a r) * PowerSeries.X ^ r) * q0.t ^ r) +
        q0.tb * (q0.ofPS (PowerSeries.C (a r) * PowerSeries.X ^ r) * q0.tb ^ r) =
        q0.ofPS (PowerSeries.C (a r) * PowerSeries.X ^ r) *
          (q0.t ^ (r + 1) + q0.tb ^ (r + 1)) := by
      rw [pow_succ', pow_succ']
      ring
    rw [hterm, q17 (r + 1), ← q0.ofPS_mul]
    simp only [q0.ofPS_re]
    have hmul : PowerSeries.C (a r) * PowerSeries.X ^ r * q4 (q1 (r + 1)) =
        PowerSeries.C (a r) * (q4 (q1 (r + 1)) * PowerSeries.X ^ r) := by ring
    rw [hmul, coeff_C_mul, coeff_mul_X_pow', if_pos hr']
    simp [q4]
  have h1 : (q0.sumPow q2 q0.t + q0.sumPow q2 q0.tb).re.coeff n =
      ∑ r ∈ Finset.range (n + 1), q2 r * (q1 r).coeff (n - r) := hsum_re q2
  have h2 : (q0.ofPS PowerSeries.X +
        (1 - q0.t) * q0.sumPow (fun r => if r = 0 then 0 else 1) q0.t +
        (1 - q0.tb) * q0.sumPow (fun r => if r = 0 then 0 else 1) q0.tb).re.coeff n =
      (PowerSeries.X : PowerSeries ℤ).coeff n +
        (∑ r ∈ Finset.range (n + 1), (if r = 0 then (0 : ℤ) else 1) * (q1 r).coeff (n - r)) -
        (∑ r ∈ Finset.range (n + 1), (if r = 0 then (0 : ℤ) else 1) * (q1 (r + 1)).coeff (n - r)) := by
    have hrearr :
        q0.ofPS PowerSeries.X +
          (1 - q0.t) * q0.sumPow (fun r => if r = 0 then 0 else 1) q0.t +
          (1 - q0.tb) * q0.sumPow (fun r => if r = 0 then 0 else 1) q0.tb =
        q0.ofPS PowerSeries.X +
          (q0.sumPow (fun r => if r = 0 then 0 else 1) q0.t +
           q0.sumPow (fun r => if r = 0 then 0 else 1) q0.tb) -
          (q0.t * q0.sumPow (fun r => if r = 0 then 0 else 1) q0.t +
           q0.tb * q0.sumPow (fun r => if r = 0 then 0 else 1) q0.tb) := by ring
    rw [hrearr, q0.sub_re, q0.add_re, q0.ofPS_re, map_sub, map_add, hsum_re, htsum_re]
  rw [h1, h2] at hker
  have hX : (PowerSeries.X : PowerSeries ℤ).coeff n = (q6 0).coeff n := by
    simp [q6, Polynomial.coeff_X, PowerSeries.coeff_X, eq_comm]
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero]
  rw [← hX]
  have htail :
      ∑ k ∈ Finset.range n, (q6 (k + 1)).coeff (n - (k + 1)) =
        (∑ r ∈ Finset.range (n + 1), (if r = 0 then (0 : ℤ) else 1) * (q1 r).coeff (n - r)) -
        (∑ r ∈ Finset.range (n + 1), q2 r * (q1 r).coeff (n - r)) -
        (∑ r ∈ Finset.range (n + 1), (if r = 0 then (0 : ℤ) else 1) * (q1 (r + 1)).coeff (n - r)) := by
    rw [Finset.sum_range_succ' (fun r => (if r = 0 then (0 : ℤ) else 1) * (q1 r).coeff (n - r)),
      Finset.sum_range_succ' (fun r => q2 r * (q1 r).coeff (n - r)),
      Finset.sum_range_succ' (fun r => (if r = 0 then (0 : ℤ) else 1) * (q1 (r + 1)).coeff (n - r))]
    simp only [ite_true, zero_mul, add_zero, show q2 0 = 0 from rfl, Nat.succ_ne_zero, ite_false,
      one_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [q6, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    ring
  linarith

/-! ### Part 5: Construct the triangle `T0` and verify `IsA129392 T0` -/

/-- The polynomial `L_r(v)` with `L_0 = 1` and `X * L_{r+1} = L_r + H_{r+1}`. -/
def q15 (r : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (r + 1),
    Polynomial.C (∑ j ∈ Finset.range (r + 1), (q6 (r - j)).coeff (k + 1 + j)) * Polynomial.X ^ k

lemma q13 (r k : ℕ) :
    (q15 r).coeff k =
      if k ≤ r then ∑ j ∈ Finset.range (r + 1), (q6 (r - j)).coeff (k + 1 + j) else 0 := by
  unfold q15
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

lemma q9 (r k : ℕ) (hk : r < k) : (q15 r).coeff k = 0 := by
  rw [q13, if_neg (by omega)]

lemma q38 : q15 0 = 1 := by
  ext k
  rw [q13]
  cases k with
  | zero => simp [q6]
  | succ k => simp [Polynomial.coeff_one]

lemma q30 (r : ℕ) :
    Polynomial.X * q15 (r + 1) = q15 r + q6 (r + 1) := by
  ext k
  cases k with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, Polynomial.coeff_add, q13, if_pos (Nat.zero_le r)]
    have hdiag := q25 (r + 1)
    rw [Finset.sum_range_succ] at hdiag
    simp only [Nat.sub_self] at hdiag
    have hreidx :
        ∑ j ∈ Finset.range (r + 1), (q6 (r - j)).coeff (0 + 1 + j) =
          ∑ m ∈ Finset.range (r + 1), (q6 m).coeff (r + 1 - m) := by
      refine Finset.sum_bij (fun j _ => r - j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_range] at hj ⊢
        omega
      · intro j1 hj1 j2 hj2 heq
        simp only [Finset.mem_range] at hj1 hj2
        omega
      · intro m hm
        simp only [Finset.mem_range] at hm
        refine ⟨r - m, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        simp only [Finset.mem_range] at hj
        congr 1
        omega
    rw [hreidx]
    linarith
  | succ k =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_add]
    rcases le_or_gt k (r + 1) with hkr | hkr
    · rw [q13, if_pos hkr]
      rw [Finset.sum_range_succ' (fun j => (q6 (r + 1 - j)).coeff (k + 1 + j))]
      simp only [Nat.sub_zero, add_zero]
      have hshift :
          ∑ j ∈ Finset.range (r + 1), (q6 (r + 1 - (j + 1))).coeff (k + 1 + (j + 1)) =
            ∑ j ∈ Finset.range (r + 1), (q6 (r - j)).coeff (k + 1 + 1 + j) := by
        apply Finset.sum_congr rfl
        intro j _
        have h1 : r + 1 - (j + 1) = r - j := by omega
        have h2 : k + 1 + (j + 1) = k + 1 + 1 + j := by omega
        rw [h1, h2]
      rw [hshift]
      rcases le_or_gt (k + 1) r with hkr2 | hkr2
      · rw [q13, if_pos hkr2]
      · rw [q9 r (k + 1) hkr2, zero_add]
        have hzero :
            ∑ j ∈ Finset.range (r + 1), (q6 (r - j)).coeff (k + 1 + 1 + j) = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          exact q24 _ _ (by omega)
        rw [hzero, zero_add]
    · rw [q9 (r + 1) k hkr, q9 r (k + 1) (by omega),
        q24 (r + 1) (k + 1) (by omega), zero_add]

/-- Lift a polynomial `P(v)` of degree `≤ r` to `t^r * P(1 - t - t^{-1}) ∈ ℤ[t]`. -/
def q3 (r : ℕ) (P : Polynomial ℤ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (r + 1),
    Polynomial.C (P.coeff k) * Polynomial.X ^ (r - k) * (Polynomial.X - Polynomial.X ^ 2 - 1) ^ k

lemma q37 (r : ℕ) (P Q : Polynomial ℤ) :
    q3 r (P + Q) = q3 r P + q3 r Q := by
  unfold q3
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Polynomial.coeff_add, map_add]
  ring

lemma q18 (r : ℕ) (P Q : Polynomial ℤ) :
    q3 r (P - Q) = q3 r P - q3 r Q := by
  unfold q3
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Polynomial.coeff_sub, map_sub]
  ring

lemma q32 (r : ℕ) (c : ℤ) (P : Polynomial ℤ) :
    q3 r (Polynomial.C c * P) = Polynomial.C c * q3 r P := by
  unfold q3
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Polynomial.coeff_C_mul, map_mul]
  ring

lemma q8 (r : ℕ) (P : Polynomial ℤ) (hdeg : ∀ k, r < k → P.coeff k = 0) :
    q3 (r + 1) P = Polynomial.X * q3 r P := by
  unfold q3
  rw [Finset.sum_range_succ, hdeg (r + 1) (by omega), map_zero, zero_mul, zero_mul, add_zero,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : r + 1 - k = (r - k) + 1 := by omega
  rw [hsub, pow_succ]
  ring

lemma q22 (r : ℕ) (P : Polynomial ℤ) :
    q3 (r + 1) (Polynomial.X * P) = (Polynomial.X - Polynomial.X ^ 2 - 1) * q3 r P := by
  unfold q3
  rw [Finset.sum_range_succ', Polynomial.coeff_X_mul_zero, map_zero, zero_mul, zero_mul, add_zero,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.coeff_X_mul, show r + 1 - (k + 1) = r - k by omega, pow_succ]
  ring

lemma q23 (r : ℕ) : q3 r (q1 r) = Polynomial.X ^ (2 * r) + 1 := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    match r with
    | 0 =>
      simp [q3, q1]
      norm_num
    | 1 =>
      simp only [q3, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have h0 : (q1 1).coeff 0 = 1 := by simp [q1, Polynomial.coeff_one]
      have h1 : (q1 1).coeff 1 = -1 := by simp [q1, Polynomial.coeff_one]
      rw [h0, h1]
      simp [map_neg]
      ring
    | m + 2 =>
      have hc : q1 (m + 2) = q1 (m + 1) - Polynomial.X * q1 (m + 1) - q1 m := by
        show (1 - Polynomial.X) * q1 (m + 1) - q1 m = _
        ring
      rw [hc, q18, q18,
        q8 (m + 1) (q1 (m + 1)) (q7 (m + 1)),
        q22 (m + 1) (q1 (m + 1)),
        q8 (m + 1) (q1 m) (fun k hk => q7 m k (by omega)),
        q8 m (q1 m) (q7 m),
        ih (m + 1) (by omega), ih m (by omega)]
      have he1 : 2 * (m + 2) = 2 * (m + 1) + 2 := by omega
      have he2 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [he1, he2, pow_add, pow_add]
      ring

/-- Row polynomial `P_r(t) = ∑_{c=0..2r} T(r, c) t^c`. -/
def q5 (r : ℕ) : Polynomial ℤ := q3 r (q15 r)

lemma q31 : q5 0 = 1 := by
  simp [q5, q3, q38]

lemma q27 (r : ℕ) :
    (Polynomial.X - Polynomial.X ^ 2 - 1) * q5 (r + 1) =
      Polynomial.X ^ 2 * q5 r +
        Polynomial.C (1 - q2 (r + 1)) * Polynomial.X * (Polynomial.X ^ (2 * (r + 1)) + 1) -
        (Polynomial.X ^ (2 * (r + 2)) + 1) := by
  have h1 := congrArg (q3 (r + 2)) (q30 r)
  rw [q22 (r + 1) (q15 (r + 1)), q37] at h1
  have hL : q3 (r + 2) (q15 r) = Polynomial.X ^ 2 * q5 r := by
    rw [q8 (r + 1) (q15 r) (fun k hk => q9 r k (by omega)),
      q8 r (q15 r) (q9 r)]
    unfold q5
    ring
  have hH : q3 (r + 2) (q6 (r + 1)) =
      Polynomial.C (1 - q2 (r + 1)) * Polynomial.X * (Polynomial.X ^ (2 * (r + 1)) + 1) -
      (Polynomial.X ^ (2 * (r + 2)) + 1) := by
    simp only [q6]
    rw [q18, q32,
      q8 (r + 1) (q1 (r + 1)) (q7 (r + 1)),
      q23 (r + 1), q23 (r + 2)]
    ring
  rw [hL, hH] at h1
  simpa only [q5, add_sub_assoc] using h1

lemma q14 (r k : ℕ) (hk : k ≤ r) :
    ∀ c ≤ 2 * r,
      (Polynomial.X ^ (r - k) * (Polynomial.X - Polynomial.X ^ 2 - 1) ^ k : Polynomial ℤ).coeff
          (2 * r - c) =
        (Polynomial.X ^ (r - k) * (Polynomial.X - Polynomial.X ^ 2 - 1) ^ k : Polynomial ℤ).coeff c := by
  have hQ : ∀ m : ℕ,
      (∀ d, 2 * m < d → ((Polynomial.X - Polynomial.X ^ 2 - 1 : Polynomial ℤ) ^ m).coeff d = 0) ∧
      (∀ d ≤ 2 * m, ((Polynomial.X - Polynomial.X ^ 2 - 1 : Polynomial ℤ) ^ m).coeff (2 * m - d) =
        ((Polynomial.X - Polynomial.X ^ 2 - 1 : Polynomial ℤ) ^ m).coeff d) := by
    intro m
    induction m with
    | zero =>
      constructor
      · intro d hd; simp [Polynomial.coeff_one, show d ≠ 0 by omega]
      · intro d hd
        have hd0 : d = 0 := by omega
        subst hd0
        rfl
    | succ m ihm =>
      set q : Polynomial ℤ := (Polynomial.X - Polynomial.X ^ 2 - 1) ^ m
      have hmul_coeff : ∀ d, ((Polynomial.X - Polynomial.X ^ 2 - 1) * q).coeff d =
          (if 1 ≤ d then q.coeff (d - 1) else 0) -
          (if 2 ≤ d then q.coeff (d - 2) else 0) - q.coeff d := by
        intro d
        have h1 : (Polynomial.X - Polynomial.X ^ 2 - 1) * q =
            Polynomial.X * q - Polynomial.X ^ 2 * q - q := by ring
        rw [h1, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
        cases d with
        | zero => simp
        | succ d => simp [Polynomial.coeff_X_mul]
      have hpow : (Polynomial.X - Polynomial.X ^ 2 - 1 : Polynomial ℤ) ^ (m + 1) =
          (Polynomial.X - Polynomial.X ^ 2 - 1) * q := by rw [pow_succ']
      rw [hpow]
      constructor
      · intro d hd
        rw [hmul_coeff]
        have h0 : q.coeff d = 0 := ihm.1 d (by omega)
        split_ifs with h1 h2
        · rw [ihm.1 (d - 1) (by omega), ihm.1 (d - 2) (by omega), h0]; ring
        · rw [ihm.1 (d - 1) (by omega), h0]; ring
        · rw [ihm.1 (d - 2) (by omega), h0]; ring
        · rw [h0]; ring
      · intro d hd
        rw [hmul_coeff, hmul_coeff]
        have heq_a : (if 1 ≤ 2 * (m + 1) - d then q.coeff (2 * (m + 1) - d - 1) else 0) =
            if 1 ≤ d then q.coeff (d - 1) else 0 := by
          by_cases h1 : 1 ≤ d
          · by_cases h2 : 1 ≤ 2 * (m + 1) - d
            · rw [if_pos h2, if_pos h1]
              have : 2 * (m + 1) - d - 1 = 2 * m - (d - 1) := by omega
              rw [this, ihm.2 (d - 1) (by omega)]
            · rw [if_neg h2, if_pos h1]
              exact (ihm.1 (d - 1) (by omega)).symm
          · rw [if_neg h1, if_pos (by omega)]
            exact ihm.1 (2 * (m + 1) - d - 1) (by omega)
        have heq_b : (if 2 ≤ 2 * (m + 1) - d then q.coeff (2 * (m + 1) - d - 2) else 0) =
            q.coeff d := by
          by_cases h2 : 2 ≤ 2 * (m + 1) - d
          · rw [if_pos h2]
            have : 2 * (m + 1) - d - 2 = 2 * m - d := by omega
            rw [this, ihm.2 d (by omega)]
          · rw [if_neg h2]
            exact (ihm.1 d (by omega)).symm
        have heq_c : q.coeff (2 * (m + 1) - d) =
            if 2 ≤ d then q.coeff (d - 2) else 0 := by
          by_cases h2 : 2 ≤ d
          · rw [if_pos h2]
            have : 2 * (m + 1) - d = 2 * m - (d - 2) := by omega
            rw [this, ihm.2 (d - 2) (by omega)]
          · rw [if_neg h2]
            exact ihm.1 (2 * (m + 1) - d) (by omega)
        linarith
  intro c hc
  rw [Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
  by_cases h1 : r - k ≤ 2 * r - c
  · by_cases h2 : r - k ≤ c
    · rw [if_pos h1, if_pos h2]
      have hle : c - (r - k) ≤ 2 * k := by omega
      have heq : 2 * r - c - (r - k) = 2 * k - (c - (r - k)) := by omega
      rw [heq, (hQ k).2 (c - (r - k)) hle]
    · rw [if_pos h1, if_neg h2]
      exact (hQ k).1 (2 * r - c - (r - k)) (by omega)
  · by_cases h2 : r - k ≤ c
    · rw [if_neg h1, if_pos h2]
      exact ((hQ k).1 (c - (r - k)) (by omega)).symm
    · rw [if_neg h1, if_neg h2]

lemma q35 (r k : ℕ) (hk : k ≤ r) (c : ℕ) (hc : 2 * r < c) :
    (Polynomial.X ^ (r - k) * (Polynomial.X - Polynomial.X ^ 2 - 1) ^ k : Polynomial ℤ).coeff c = 0 := by
  have hQ : ∀ m d, 2 * m < d →
      ((Polynomial.X - Polynomial.X ^ 2 - 1 : Polynomial ℤ) ^ m).coeff d = 0 := by
    intro m
    induction m with
    | zero => intro d hd; simp [Polynomial.coeff_one, show d ≠ 0 by omega]
    | succ m ihm =>
      intro d hd
      have hpow : (Polynomial.X - Polynomial.X ^ 2 - 1 : Polynomial ℤ) ^ (m + 1) =
          Polynomial.X * (Polynomial.X - Polynomial.X ^ 2 - 1) ^ m -
          Polynomial.X ^ 2 * (Polynomial.X - Polynomial.X ^ 2 - 1) ^ m -
          (Polynomial.X - Polynomial.X ^ 2 - 1) ^ m := by
        rw [pow_succ']; ring
      rw [hpow, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
      cases d with
      | zero => omega
      | succ d =>
        rw [Polynomial.coeff_X_mul, ihm d (by omega), ihm (d + 1) (by omega)]
        split_ifs
        · rw [ihm (d + 1 - 2) (by omega)]; ring
        · ring
  rw [Polynomial.coeff_X_pow_mul']
  split_ifs with h
  · exact hQ k (c - (r - k)) (by omega)
  · rfl

/-- The constructed triangle `T0 r c = (q5 r).coeff c`. -/
def T0 (r c : ℕ) : ℤ := (q5 r).coeff c

lemma T0_isA129392 : IsA129392 T0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Out of bounds: c > 2 * r
    intro r c hc
    unfold T0 q5 q3
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro k hk
    have hk' : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_assoc, Polynomial.coeff_C_mul, q35 r k hk' c hc, mul_zero]
  · -- Edges: T0 r 0 = 1 and T0 r (2 * r) = 1
    intro r
    have hsym : ∀ c ≤ 2 * r, T0 r (2 * r - c) = T0 r c := by
      intro c hc
      unfold T0 q5 q3
      rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        q14 r k hk' c hc]
    have h0 : T0 r 0 = 1 := by
      cases r with
      | zero => simp [T0, q31]
      | succ r =>
        have hrec := congrArg (fun p : Polynomial ℤ => p.coeff 0) (q27 r)
        have hL : ((Polynomial.X - Polynomial.X ^ 2 - 1) * q5 (r + 1)).coeff 0 =
            -(q5 (r + 1)).coeff 0 := by
          have : (Polynomial.X - Polynomial.X ^ 2 - 1) * q5 (r + 1) =
              Polynomial.X * q5 (r + 1) - Polynomial.X ^ 2 * q5 (r + 1) - q5 (r + 1) := by ring
          rw [this, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero,
            Polynomial.coeff_X_pow_mul']
          simp
        have hR : (Polynomial.X ^ 2 * q5 r +
            Polynomial.C (1 - q2 (r + 1)) * Polynomial.X * (Polynomial.X ^ (2 * (r + 1)) + 1) -
            (Polynomial.X ^ (2 * (r + 2)) + 1)).coeff 0 = -1 := by
          simp [Polynomial.coeff_X_pow, mul_assoc]
        rw [hL, hR] at hrec
        unfold T0
        linarith
    refine ⟨h0, ?_⟩
    have := hsym 0 (Nat.zero_le _)
    simpa using this.trans h0
  · -- Symmetry
    intro r c hc
    unfold T0 q5 q3
    rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      q14 r k hk' c hc]
  · -- Interior recurrence: 1 ≤ r, 1 ≤ c < 2 * r
    intro r c hr hc1 hc2
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    have hrec := congrArg (fun p : Polynomial ℤ => p.coeff (c + 1)) (q27 m)
    have hL : ((Polynomial.X - Polynomial.X ^ 2 - 1) * q5 (m + 1)).coeff (c + 1) =
        T0 (m + 1) c - T0 (m + 1) (c - 1) - T0 (m + 1) (c + 1) := by
      have : (Polynomial.X - Polynomial.X ^ 2 - 1) * q5 (m + 1) =
          Polynomial.X * q5 (m + 1) - Polynomial.X ^ 2 * q5 (m + 1) - q5 (m + 1) := by ring
      rw [this, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
        Polynomial.coeff_X_pow_mul', if_pos (by omega), show c + 1 - 2 = c - 1 by omega]
      rfl
    have hR : (Polynomial.X ^ 2 * q5 m +
        Polynomial.C (1 - q2 (m + 1)) * Polynomial.X * (Polynomial.X ^ (2 * (m + 1)) + 1) -
        (Polynomial.X ^ (2 * (m + 2)) + 1)).coeff (c + 1) = T0 m (c - 1) := by
      have h1 : (Polynomial.X ^ 2 * q5 m).coeff (c + 1) = T0 m (c - 1) := by
        rw [Polynomial.coeff_X_pow_mul', if_pos (by omega), show c + 1 - 2 = c - 1 by omega]
        rfl
      have h2 : (Polynomial.C (1 - q2 (m + 1)) * Polynomial.X *
          (Polynomial.X ^ (2 * (m + 1)) + 1)).coeff (c + 1) = 0 := by
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, Polynomial.coeff_add,
          Polynomial.coeff_X_pow, Polynomial.coeff_one, if_neg (by omega), if_neg (by omega)]
        ring
      have h3 : (Polynomial.X ^ (2 * (m + 2)) + 1 : Polynomial ℤ).coeff (c + 1) = 0 := by
        rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one,
          if_neg (by omega), if_neg (by omega)]
        ring
      rw [Polynomial.coeff_sub, Polynomial.coeff_add, h1, h2, h3]
      ring
    rw [hL, hR] at hrec
    simp only [Nat.add_sub_cancel]
    linarith

/-! ### Part 6: Row sum of `T0` equals `q11`, control lemmas, and main theorem -/

lemma q12 (r : ℕ) : rowSum T0 r = (q5 r).eval 1 := by
  unfold rowSum T0
  have hne : q5 r ≠ 0 := by
    intro h0
    have h1 := (T0_isA129392.2.1 r).1
    unfold T0 at h1
    rw [h0] at h1
    simp at h1
  rw [Polynomial.eval_eq_sum_range' (n := 2 * r + 1)]
  · apply Finset.sum_congr rfl
    intro c _
    simp
  · rw [Polynomial.natDegree_lt_iff_degree_lt hne, Polynomial.degree_lt_iff_coeff_zero]
    intro c hc
    exact T0_isA129392.1 r c (by omega)

lemma q28 (r : ℕ) : rowSum T0 r = q11 r := by
  induction r with
  | zero =>
    rw [q12, q31]
    simp [q11]
  | succ r ih =>
    have hev := congrArg (Polynomial.eval 1) (q27 r)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
      one_pow] at hev
    rw [← q12 (r + 1), ← q12 r, ih] at hev
    have hx := q34 r
    linarith

lemma rowSum_eq_sSeq {T : ℕ → ℕ → ℤ} (hT : IsA129392 T) (r : ℕ) : rowSum T r = q11 r := by
  rw [unique_A129392 hT T0_isA129392]
  exact q28 r

/-! ### Control lemmas for the listed OEIS A129393 terms -/

lemma control_0 {T : ℕ → ℕ → ℤ} (hT : IsA129392 T) : rowSum T 0 = 1 := by
  rw [rowSum_eq_sSeq hT]; rfl
lemma control_1 {T : ℕ → ℕ → ℤ} (hT : IsA129392 T) : rowSum T 1 = 5 := by
  rw [rowSum_eq_sSeq hT]; rfl
lemma control_2 {T : ℕ → ℕ → ℤ} (hT : IsA129392 T) : rowSum T 2 = -15 := by
  rw [rowSum_eq_sSeq hT]; rfl
lemma control_3 {T : ℕ → ℕ → ℤ} (hT : IsA129392 T) : rowSum T 3 = 29 := by
  rw [rowSum_eq_sSeq hT]; rfl
lemma control_4 {T : ℕ → ℕ → ℤ} (hT : IsA129392 T) : rowSum T 4 = -23 := by
  rw [rowSum_eq_sSeq hT]; rfl
lemma control_5 {T : ℕ → ℕ → ℤ} (hT : IsA129392 T) : rowSum T 5 = -43 := by
  rw [rowSum_eq_sSeq hT]; rfl
lemma control_6 {T : ℕ → ℕ → ℤ} (hT : IsA129392 T) : rowSum T 6 = 225 := by
  rw [rowSum_eq_sSeq hT]; rfl

end
end P129393

theorem OMA.solution : type_of% @OMA.S_oeis_a129393.main := by
  refine ⟨⟨P129393.T0, P129393.T0_isA129392, fun T hT => P129393.unique_A129392 hT P129393.T0_isA129392⟩, ?_⟩
  intro T hT
  have hrec : ∀ n : ℕ,
      rowSum T (n + 3) = -2 * rowSum T (n + 2) - rowSum T (n + 1) + 4 * rowSum T n := by
    intro n
    simp only [P129393.rowSum_eq_sSeq hT]
    rfl
  refine ⟨hrec, ?_⟩
  have hp : ((X - 1) * (4 * X ^ 2 + 3 * X + 1) : PowerSeries ℤ) =
      -1 - C 2 * X ^ 1 - X ^ 2 + C 4 * X ^ 3 := by
    simp only [map_ofNat]
    ring
  have hq : ∀ F : PowerSeries ℤ,
      (-1 - C 2 * X ^ 1 - X ^ 2 + C 4 * X ^ 3) * F =
        -F - C 2 * (F * X ^ 1) - F * X ^ 2 + C 4 * (F * X ^ 3) := fun F => by ring
  have hr : (4 * X ^ 2 - 7 * X - 1 : PowerSeries ℤ) =
      -1 - C 7 * X ^ 1 + C 4 * X ^ 2 := by
    simp only [map_ofNat]
    ring
  rw [hp, hq, hr]
  clear hp hq hr
  ext n
  simp only [map_sub, map_add, map_neg, coeff_mul_X_pow', coeff_C_mul, coeff_mk, coeff_C_mul_X_pow,
    coeff_X_pow, coeff_one, coeff_C]
  rcases Nat.lt_or_ge n 3 with hn | hn
  · interval_cases n <;>
      simp [P129393.control_0 hT, P129393.control_1 hT, P129393.control_2 hT]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have h := hrec m
    simp (disch := omega) only [if_pos, if_neg]
    rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
      show m + 3 - 3 = m by omega]
    linarith

