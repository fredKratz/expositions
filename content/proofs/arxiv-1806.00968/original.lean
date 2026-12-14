import OMAStatements.S_arxiv_1806_00968

-- We work in Laurent polynomials in z with formal series parameter s.
-- The map tr k extracts the whole series on the z^k track.

noncomputable section
namespace Orthant
open PowerSeries

abbrev K := AlgebraicClosure ℚ
abbrev L := LaurentPolynomial K
abbrev R := PowerSeries L
abbrev B := PowerSeries K
def E := FractionRing R
instance fieldE : Field E := inferInstanceAs (Field (FractionRing R))

def S : R := X
def Z : R := C (LaurentPolynomial.T 1)
def W : R := C (LaurentPolynomial.T (-1))
def liftB : B →+* R := PowerSeries.map LaurentPolynomial.C
def incl : R →+* E := algebraMap R (FractionRing R)

theorem incl_inj : Function.Injective incl := IsFractionRing.injective R (FractionRing R)

instance charR : CharZero R := Algebra.charZero_of_charZero ℚ R
instance charE : CharZero E := charZero_of_injective_ringHom incl_inj

@[simp] theorem ZW : Z * W = 1 := by
  simp only [Z, W, ← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel,
    LaurentPolynomial.T_zero, map_one]

@[simp] theorem WZ : W * Z = 1 := by rw [mul_comm, ZW]

theorem Z_ne : Z ≠ 0 := left_ne_zero_of_mul_eq_one ZW
@[simp] theorem cc_S : constantCoeff S = 0 := constantCoeff_X

@[simp] theorem cc_Z : constantCoeff Z = LaurentPolynomial.T 1 := constantCoeff_C _
@[simp] theorem cc_W : constantCoeff W = LaurentPolynomial.T (-1) := constantCoeff_C _

def tr (k : ℤ) : R →+ B where
  toFun f := mk fun n => (coeff n f).coeff k
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp

@[simp] theorem coeff_tr (k : ℤ) (f : R) (n : ℕ) :
    coeff n (tr k f) = (coeff n f).coeff k := by
  exact coeff_mk n (fun j => (coeff j f).coeff k)

theorem ext_tr {f g : R} (h : ∀ i, tr i f = tr i g) : f = g := by
  apply PowerSeries.ext
  intro n
  apply LaurentPolynomial.ext
  intro i
  rw [← coeff_tr, ← coeff_tr, h]

theorem tr_C (k : ℤ) (a : L) : tr k (C a) = C (a.coeff k) := by
  ext n
  rw [coeff_tr, coeff_C, coeff_C]
  split <;> simp

@[simp] theorem tr_one (k : ℤ) : tr k 1 = if k = 0 then 1 else 0 := by
  have h : tr k (C (LaurentPolynomial.C (1 : K))) = _ := tr_C k _
  rw [LaurentPolynomial.C_apply] at h
  split at h <;> simp_all

@[simp] theorem tr_liftB (k : ℤ) (b : B) :
    tr k (liftB b) = if k = 0 then b else 0 := by
  apply PowerSeries.ext
  intro n
  rw [coeff_tr, liftB, coeff_map, LaurentPolynomial.C_apply]
  split <;> simp

@[simp] theorem liftB_X : liftB X = S := map_X _

theorem liftB_inj : Function.Injective liftB := by
  intro a b h
  simpa using congrArg (tr 0) h

theorem tr_mul_lift (k : ℤ) (b : B) (f : R) :
    tr k (liftB b * f) = b * tr k f := by
  apply PowerSeries.ext
  intro n
  rw [coeff_tr, coeff_mul, coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_tr, liftB, coeff_map, ← LaurentPolynomial.smul_eq_C_mul]
  rfl

@[simp] theorem tr_mul_S (k : ℤ) (f : R) : tr k (S * f) = X * tr k f :=
  by simpa only [liftB_X] using tr_mul_lift k X f

theorem mono_shift (k j : ℤ) (p : L) :
    (LaurentPolynomial.T j * p).coeff k = p.coeff (k-j) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  | C_mul_T n a =>
    rw [mul_left_comm, ← LaurentPolynomial.T_add, ← LaurentPolynomial.single_eq_C_mul_T,
      ← LaurentPolynomial.single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> first | rfl | omega

theorem tr_shift (k j : ℤ) (f : R) :
    tr k (C (LaurentPolynomial.T j) * f) = tr (k-j) f := by
  ext n
  rw [coeff_tr, coeff_C_mul, mono_shift, coeff_tr]

@[simp] theorem tr_Z (k : ℤ) (f : R) : tr k (Z * f) = tr (k-1) f := tr_shift _ _ _
@[simp] theorem tr_W (k : ℤ) (f : R) : tr k (W * f) = tr (k+1) f := by
  simpa only [W, sub_neg_eq_add] using tr_shift k (-1) f

theorem tr_Zpow (k : ℤ) (n : ℕ) (f : R) :
    tr k (Z ^ n * f) = tr (k-n) f := by
  simp only [Z, ← map_pow, LaurentPolynomial.T_pow, mul_one, tr_shift]

theorem tr_Wpow (k : ℤ) (n : ℕ) (f : R) :
    tr k (W ^ n * f) = tr (k+n) f := by
  simp only [W, ← map_pow, LaurentPolynomial.T_pow, mul_neg, mul_one, tr_shift, sub_neg_eq_add]

def Pos (f : R) := ∀ k : ℤ, k < 0 → tr k f = 0
def Neg (f : R) := ∀ k : ℤ, 0 < k → tr k f = 0

theorem pos_iff {f : R} : Pos f ↔ ∀ n, ∀ k : ℤ, k < 0 → (coeff n f).coeff k = 0 := by
  constructor
  · intro h n k hk
    rw [← coeff_tr, h k hk, map_zero]
  · intro h k hk
    apply PowerSeries.ext
    intro n
    rw [coeff_tr, h n k hk, map_zero]

def rev : R →+* R := PowerSeries.map LaurentPolynomial.invert.toRingEquiv.toRingHom

@[simp] theorem tr_rev (k : ℤ) (f : R) : tr k (rev f) = tr (-k) f := by
  ext n
  rw [coeff_tr, rev, coeff_map, coeff_tr]
  exact LaurentPolynomial.invert_apply _ _

@[simp] theorem rev_rev (f : R) : rev (rev f) = f := by
  apply ext_tr
  intro i
  simp

@[simp] theorem rev_Z : rev Z = W := by simp [rev, Z, W]
@[simp] theorem rev_W : rev W = Z := by simp [rev, Z, W]
@[simp] theorem rev_S : rev S = S := map_X _

theorem Neg.rev {f : R} (h : Neg f) : Pos (rev f) := by
  intro k hk
  rw [tr_rev, h _ (by omega)]

theorem Pos.rev {f : R} (h : Pos f) : Neg (rev f) := by
  intro k hk
  rw [tr_rev, h _ (by omega)]

theorem neg_iff {f : R} : Neg f ↔ Pos (rev f) :=
  ⟨Neg.rev, fun h => by simpa using h.rev⟩

theorem toe_laurent (p : Polynomial K) (k : ℤ) :
    (Polynomial.toLaurent p).coeff k = if 0 ≤ k then p.coeff k.toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, Polynomial.coeff_add]
    split <;> simp
  | monomial n a =>
    rw [Polynomial.toLaurent_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Polynomial.coeff_monomial]
    split_ifs <;> first | rfl | omega

theorem coeff_truncLP (p : L) (k : ℕ) :
    (LaurentPolynomial.trunc p).coeff k = p.coeff k := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  | C_mul_T n a =>
    rw [LaurentPolynomial.trunc_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split
    · rw [Polynomial.coeff_monomial]
      split_ifs <;> first | rfl | omega
    · rw [Polynomial.coeff_zero]
      split_ifs <;> first | rfl | omega

abbrev BP := PowerSeries (Polynomial K)
def up : BP →+* R := PowerSeries.map Polynomial.toLaurent
def down (f : R) : BP := mk fun n => LaurentPolynomial.trunc (coeff n f)

@[simp] theorem down_up (p : BP) : down (up p) = p := by
  apply PowerSeries.ext
  intro n
  simp [down, up]

theorem pos_up (p : BP) : Pos (up p) := by
  rw [pos_iff]
  intro n k hk
  rw [up, coeff_map, toe_laurent, if_neg (by omega)]

theorem Pos.up_down {f : R} (h : Pos f) : up (down f) = f := by
  apply PowerSeries.ext
  intro n
  apply LaurentPolynomial.ext
  intro k
  rw [up, coeff_map, down, coeff_mk, toe_laurent]
  split
  · rw [coeff_truncLP, Int.toNat_of_nonneg (by omega)]
  · exact (pos_iff.mp h n k (by omega)).symm

theorem pos_iff_up {f : R} : Pos f ↔ ∃ p, f = up p :=
  ⟨fun h => ⟨_, h.up_down.symm⟩, by rintro ⟨p,rfl⟩; exact pos_up p⟩

end Orthant
end

-- Positive and negative supports, inverses and the Laurent splitting.

noncomputable section
namespace Orthant
open PowerSeries

variable {f g : R}

theorem Pos.add (h : Pos f) (k : Pos g) : Pos (f+g) := by
  intro i hi
  rw [map_add, h i hi, k i hi, add_zero]

theorem Pos.neg (h : Pos f) : Pos (-f) := by
  intro i hi
  rw [map_neg, h i hi, neg_zero]

theorem Pos.sub (h : Pos f) (k : Pos g) : Pos (f-g) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem Pos.mul (h : Pos f) (k : Pos g) : Pos (f*g) := by
  rw [← h.up_down, ← k.up_down, ← map_mul]
  exact pos_up _

theorem Pos.pow (h : Pos f) (n : ℕ) : Pos (f^n) := by
  rw [← h.up_down, ← map_pow]
  exact pos_up _

theorem Neg.add (h : Neg f) (k : Neg g) : Neg (f+g) :=
  neg_iff.mpr (by rw [map_add]; exact h.rev.add k.rev)

theorem Neg.sub (h : Neg f) (k : Neg g) : Neg (f-g) :=
  neg_iff.mpr (by rw [map_sub]; exact h.rev.sub k.rev)

theorem Neg.mul (h : Neg f) (k : Neg g) : Neg (f*g) :=
  neg_iff.mpr (by rw [map_mul]; exact h.rev.mul k.rev)

theorem Neg.pow (h : Neg f) (n : ℕ) : Neg (f^n) :=
  neg_iff.mpr (by rw [map_pow]; exact h.rev.pow _)

@[simp] theorem pos_zero : Pos 0 := fun _ _ => map_zero _
@[simp] theorem neg_zeroR : Neg 0 := fun _ _ => map_zero _
@[simp] theorem pos_one : Pos 1 := by intro k h; rw [tr_one, if_neg h.ne]
@[simp] theorem neg_one : Neg 1 := by intro k h; rw [tr_one, if_neg h.ne']
@[simp] theorem pos_Z : Pos Z := by
  intro k h
  rw [← mul_one Z, tr_Z, tr_one, if_neg (by omega)]
@[simp] theorem neg_W : Neg W := by
  rw [neg_iff, rev_W]; exact pos_Z
@[simp] theorem pos_lift (b : B) : Pos (liftB b) := by
  intro k hk; rw [tr_liftB, if_neg hk.ne]
@[simp] theorem neg_lift (b : B) : Neg (liftB b) := by
  intro k hk; rw [tr_liftB, if_neg hk.ne']
@[simp] theorem pos_S : Pos S := by simpa only [liftB_X] using pos_lift X
@[simp] theorem neg_S : Neg S := by simpa only [liftB_X] using neg_lift X

theorem const_map {A B : Type*} [Semiring A] [Semiring B] (h : A →+* B)
    (f : PowerSeries A) : constantCoeff (PowerSeries.map h f) = h (constantCoeff f) := by
  rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff]

def recip {A : Type*} [Ring A] (a : PowerSeries A) := a.invOfUnit 1

@[simp] theorem cc_recip {A : Type*} [Ring A] (a : PowerSeries A) :
    constantCoeff (recip a) = 1 := by simp [recip, constantCoeff_invOfUnit]

theorem mul_recip {A : Type*} [Ring A] {a : PowerSeries A} (h : constantCoeff a = 1) :
    a * recip a = 1 := mul_invOfUnit _ 1 h

theorem recip_unique {A : Type*} [CommRing A] {a b : PowerSeries A} (h : constantCoeff a = 1)
    (hb : a * b = 1) : recip a = b := by
  calc
    recip a = recip a * (a*b) := by rw [hb, mul_one]
    _ = b := by rw [mul_left_comm, ← mul_assoc, mul_recip h, one_mul]

theorem recip_map {A B : Type*} [CommRing A] [CommRing B] (h : A →+* B)
    {a : PowerSeries A} (ha : constantCoeff a = 1) :
    recip (PowerSeries.map h a) = PowerSeries.map h (recip a) := by
  apply recip_unique
  · rw [const_map, ha, map_one]
  · rw [← map_mul, mul_recip ha, map_one]

theorem Pos.recip (h : Pos f) (h0 : constantCoeff f = 1) : Pos (recip f) := by
  obtain ⟨p, rfl⟩ := pos_iff_up.mp h
  have h1 : constantCoeff p = 1 := by
    apply Polynomial.toLaurent_injective
    rw [map_one]
    exact (const_map _ _).symm.trans h0
  rw [up, recip_map _ h1]
  exact pos_up _

theorem Neg.recip (h : Neg f) (h0 : constantCoeff f = 1) : Neg (recip f) := by
  rw [neg_iff, Orthant.rev, ← recip_map _ h0]
  apply h.rev.recip
  rw [Orthant.rev, const_map, h0, map_one]

def high (f : R) : R := mk fun n =>
  AddMonoidAlgebra.ofCoeff ((coeff n f).coeff.filter (fun i => 0 < i))

def low (f : R) : R := f - high f

@[simp] theorem tr_high (i : ℤ) (f : R) : tr i (high f) = if 0 < i then tr i f else 0 := by
  apply PowerSeries.ext
  intro n
  rw [coeff_tr, high, coeff_mk, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply]
  split <;> simp

theorem high_pos (f : R) : Pos (high f) := by
  intro i hi; rw [tr_high, if_neg (by omega)]

theorem low_neg (f : R) : Neg (low f) := by
  intro i hi; rw [low, map_sub, tr_high, if_pos hi, sub_self]

end Orthant
end

-- On positive support we may evaluate z at any power series.

noncomputable section
namespace Orthant
open PowerSeries

variable {f g : R}

theorem ct_up (p : BP) : tr 0 (up p) = PowerSeries.map Polynomial.constantCoeff p := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_tr, up, coeff_map, toe_laurent, le_refl, if_true, Int.toNat_zero]
  rfl

theorem Pos.ct_mul (h : Pos f) (k : Pos g) : tr 0 (f*g) = tr 0 f * tr 0 g := by
  obtain ⟨p, rfl⟩ := pos_iff_up.mp h
  obtain ⟨q, rfl⟩ := pos_iff_up.mp k
  rw [← map_mul, ct_up, ct_up, ct_up, map_mul]

theorem Neg.ct_mul (h : Neg f) (k : Neg g) : tr 0 (f*g) = tr 0 f * tr 0 g := by
  simpa only [← map_mul, tr_rev, neg_zero] using h.rev.ct_mul k.rev

@[simp] theorem ct_Z : tr 0 Z = 0 := by
  rw [← mul_one Z, tr_Z, tr_one, if_neg (by decide)]

@[simp] theorem ct_W : tr 0 W = 0 := by
  rw [← mul_one W, tr_W, tr_one, if_neg (by decide)]

@[simp] theorem ct_one : tr 0 1 = 1 := by simp

theorem Pos.ct_pow (h : Pos f) (n : ℕ) : tr 0 (f^n) = tr 0 f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, (h.pow n).ct_mul h, ih, pow_succ]

theorem Neg.ct_pow (h : Neg f) (n : ℕ) : tr 0 (f^n) = tr 0 f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, (h.pow n).ct_mul h, ih, pow_succ]

open scoped PowerSeries.WithPiTopology in
theorem eval_exists (b : B) : ∃ φ : BP →+* B,
    φ X = X ∧ ∀ a : Polynomial K, φ (C a) = Polynomial.aeval b a := by
  let : UniformSpace K := ⊥
  let : UniformSpace (Polynomial K) := ⊥
  let ψ : Polynomial K →+* B := (Polynomial.aeval b).toRingHom
  have hc : Continuous ψ := continuous_of_discreteTopology
  have ht : HasEval (X : B) := HasEval.X
  refine ⟨PowerSeries.eval₂Hom hc ht, ?_, fun a => ?_⟩
  · rw [PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]
  · rw [PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C]
    rfl

def evP (b : B) : BP →+* B := (eval_exists b).choose
@[simp] theorem evP_X (b : B) : evP b X = X := (eval_exists b).choose_spec.1
@[simp] theorem evP_C (b : B) (a : Polynomial K) :
    evP b (C a) = Polynomial.aeval b a := (eval_exists b).choose_spec.2 _

theorem hom_ps_ext {A D : Type*} [CommRing A] [CommRing D]
    (φ ψ : PowerSeries A →+* PowerSeries D) (xφ : φ X = X) (xψ : ψ X = X)
    (h : ∀ a, φ (C a) = ψ (C a)) (p : PowerSeries A) : φ p = ψ p := by
  apply PowerSeries.ext
  intro n
  induction n generalizing p with
  | zero => rw [eq_X_mul_shift_add_const p, map_add φ, map_add ψ, map_mul φ, map_mul ψ, xφ, xψ, h,
      map_add, map_add, coeff_zero_X_mul, coeff_zero_X_mul]
  | succ n ih => rw [eq_X_mul_shift_add_const p, map_add φ, map_add ψ, map_mul φ, map_mul ψ, xφ, xψ, h,
      map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, ih]

def ev (b : B) (f : R) := evP b (down f)

@[simp] theorem ev_up (b : B) (p : BP) : ev b (up p) = evP b p := by simp [ev]

@[simp] theorem ev_lift (b c : B) : ev b (liftB c) = c := by
  have he : liftB c = up (PowerSeries.map Polynomial.C c) := by
    apply PowerSeries.ext
    intro i
    simp [liftB, up]
  rw [he, ev_up]
  refine hom_ps_ext ((evP b).comp (PowerSeries.map Polynomial.C)) (RingHom.id _) ?_ rfl ?_ c
  · simp
  · intro a
    simp

theorem ev_add (b : B) (h : Pos f) (k : Pos g) :
    ev b (f+g) = ev b f + ev b g := by
  obtain ⟨p, rfl⟩ := pos_iff_up.mp h
  obtain ⟨q, rfl⟩ := pos_iff_up.mp k
  rw [← map_add, ev_up, ev_up, ev_up, map_add]

theorem ev_mul (b : B) (h : Pos f) (k : Pos g) :
    ev b (f*g) = ev b f * ev b g := by
  obtain ⟨p, rfl⟩ := pos_iff_up.mp h
  obtain ⟨q, rfl⟩ := pos_iff_up.mp k
  rw [← map_mul, ev_up, ev_up, ev_up, map_mul]

theorem ev_pow (b : B) (h : Pos f) (n : ℕ) :
    ev b (f^n) = ev b f ^ n := by
  obtain ⟨p, rfl⟩ := pos_iff_up.mp h
  rw [← map_pow, ev_up, ev_up, map_pow]

@[simp] theorem ev_Z (b : B) : ev b Z = b := by
  have h : Z = up (C Polynomial.X) := by simp [Z, up]
  rw [h, ev_up, evP_C, Polynomial.aeval_X]

@[simp] theorem ev_S (b : B) : ev b S = X := by rw [← liftB_X, ev_lift]
@[simp] theorem ev_zero (b : B) : ev b 0 = 0 := by simpa using ev_lift b 0
@[simp] theorem ev_one (b : B) : ev b 1 = 1 := by simpa using ev_lift b 1

theorem ev_cc (b : B) (p : Polynomial K) (hf : constantCoeff f = Polynomial.toLaurent p) :
    constantCoeff (ev b f) = Polynomial.eval (constantCoeff b) p := by
  unfold ev
  have h : constantCoeff (down f) = p := by
    rw [← coeff_zero_eq_constantCoeff, down, coeff_mk, coeff_zero_eq_constantCoeff, hf,
      Polynomial.trunc_toLaurent]
  rw [eq_X_mul_shift_add_const (down f), map_add, map_mul, evP_X, evP_C, h,
    map_add, map_mul, constantCoeff_X, zero_mul, zero_add]
  clear h hf
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, map_mul, map_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [show algebraMap K B a = C a from rfl, constantCoeff_C]

end Orthant
end

-- Adic approximation and the fixed point construction.

noncomputable section
namespace Orthant
open PowerSeries

section Adic
variable {A : Type*} [CommRing A]
def EqN (n : ℕ) (f g : PowerSeries A) := X ^ n ∣ f - g

variable {n : ℕ} {f g a b : PowerSeries A}

theorem eqN_iff : EqN n f g ↔ ∀ m < n, coeff m f = coeff m g := by
  simp only [EqN, X_pow_dvd_iff, map_sub, sub_eq_zero]

theorem EqN.refl (f : PowerSeries A) : EqN n f f := by simp [EqN]

theorem EqN.symm (h : EqN n f g) : EqN n g f := by
  rw [eqN_iff] at h ⊢
  exact fun i hi => (h i hi).symm

theorem EqN.trans (h : EqN n f g) (k : EqN n g a) : EqN n f a := by
  rw [eqN_iff] at h k ⊢
  exact fun i hi => (h i hi).trans (k i hi)

theorem EqN.add (h : EqN n f g) (k : EqN n a b) : EqN n (f+a) (g+b) := by
  rw [eqN_iff] at h k ⊢
  intro i hi
  rw [map_add, map_add, h i hi, k i hi]

theorem EqN.sub (h : EqN n f g) (k : EqN n a b) : EqN n (f-a) (g-b) := by
  rw [eqN_iff] at h k ⊢
  intro i hi
  rw [map_sub, map_sub, h i hi, k i hi]

theorem EqN.mul (h : EqN n f g) (k : EqN n a b) : EqN n (f*a) (g*b) := by
  unfold EqN at *
  rw [show f*a-g*b = (f-g)*a+g*(a-b) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right k _)

theorem EqN.mul_X (h : EqN n f g) : EqN (n+1) (X*f) (X*g) := by
  unfold EqN at *
  rw [← mul_sub, pow_succ']
  exact mul_dvd_mul_left _ h

theorem EqN.pow (h : EqN n f g) (k : ℕ) : EqN n (f^k) (g^k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact EqN.refl _
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem EqN.recip (h : EqN n f g) (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    EqN n (recip f) (recip g) := by
  unfold EqN at *
  have e : Orthant.recip f - Orthant.recip g = -((f-g)*(Orthant.recip f*Orthant.recip g)) := by
    linear_combination Orthant.recip g * (mul_recip hf) - Orthant.recip f * (mul_recip hg)
  rw [e]
  exact dvd_neg.mpr (dvd_mul_of_dvd_left h _)

theorem adic_fixed (F : PowerSeries A → PowerSeries A)
    (hF : ∀ n f g, EqN n f g → EqN (n+1) (F f) (F g)) :
    ∃ f, f = F f := by
  let a : ℕ → PowerSeries A := fun i => F^[i] 0
  have ha (i : ℕ) : a (i+1) = F (a i) := Function.iterate_succ_apply' _ _ _
  have hab (i j : ℕ) (h : i ≤ j) : EqN i (a i) (a j) := by
    induction i generalizing j with
    | zero => simp [EqN]
    | succ i ih =>
      cases j with
      | zero => omega
      | succ j => rw [ha, ha]; exact hF _ _ _ (ih j (by omega))
  let p := mk fun i => coeff i (a (i+1))
  have hp (n : ℕ) : EqN n p (a n) := by
    rw [eqN_iff]
    intro m hm
    rw [show p = mk (fun i => coeff i (a (i+1))) from rfl, coeff_mk]
    exact eqN_iff.mp (hab _ n hm) m (by omega)
  exact ⟨p, PowerSeries.ext fun i => eqN_iff.mp
    ((hp (i+1)).trans (by rw [ha]; exact (hF i _ _ (hp i)).symm)) i (by omega)⟩

end Adic

theorem EqN.high {n : ℕ} {f g : R} (h : EqN n f g) : EqN n (high f) (high g) := by
  rw [eqN_iff] at h ⊢
  intro i hi
  simp only [Orthant.high, coeff_mk, h i hi]

theorem EqN.low {n : ℕ} {f g : R} (h : EqN n f g) : EqN n (low f) (low g) := h.sub h.high

end Orthant
end

-- Solve the kernel with opposite supports and the required normalization.

noncomputable section
namespace Orthant
open PowerSeries

structure Pair (a b : R) : Prop where
  pa : Pos a
  nb : Neg b
  ca : constantCoeff a = 1
  cb : constantCoeff b = 1
  ta : tr 0 a = 1

def Regular (G : R → R → R) :=
  ∀ {n : ℕ} {a b c d : R}, EqN n a c → EqN n b d → EqN n (G a b) (G c d)

variable {F G : R → R → R}

theorem Regular.add (f : Regular F) (g : Regular G) :
    Regular (fun a b => F a b + G a b) :=
  fun h k => (f h k).add (g h k)

theorem Regular.mul (f : Regular F) (g : Regular G) :
    Regular (fun a b => F a b * G a b) :=
  fun h k => (f h k).mul (g h k)

theorem Regular.pow (f : Regular F) (i : ℕ) :
    Regular (fun a b => (F a b)^i) :=
  fun h k => (f h k).pow i

theorem pair_solve (G : R → R → R) (hg : Regular G) :
    ∃ a b, Pair a b ∧ a*b = 1 + S * G a b := by
  let a := fun f => 1 + S * high f
  let b := fun f => 1 + S * low f
  have h : ∃ f, f = G (a f) (b f) - S * (high f * low f) := by
    apply adic_fixed
    intro n f g he
    exact (hg ((EqN.refl _).add he.high.mul_X)
      ((EqN.refl _).add he.low.mul_X)).sub (he.high.mul he.low).mul_X
  obtain ⟨f, hf⟩ := h
  refine ⟨a f, b f, ⟨pos_one.add (pos_S.mul (high_pos _)),
    neg_one.add (neg_S.mul (low_neg _)), ?_, ?_, ?_⟩, ?_⟩
  · simp [a]
  · simp [b]
  · simp [a]
  · have e : high f + low f = f := by simp [low]
    dsimp only [a,b] at hf ⊢
    linear_combination S * hf + S * e

theorem pair_shift (G : R → R → R) (hg : Regular G) :
    ∃ a b, Pair a b ∧ tr 0 b = 1 ∧
      (1+Z)*a*b*(1-S*G a b) = Z*a + b := by
  let H := fun f => W * low f
  let a := fun f => 1 + S * high f
  let b := fun f => 1 + S * H f
  have h : ∃ f, f = (1+Z) * (a f * b f * G (a f) (b f) - S * (high f * H f)) := by
    apply adic_fixed
    intro n f g he
    have hh : EqN n (H f) (H g) := (EqN.refl _).mul he.low
    have ha : EqN (n+1) (a f) (a g) := (EqN.refl _).add he.high.mul_X
    have hb : EqN (n+1) (b f) (b g) := (EqN.refl _).add hh.mul_X
    exact (EqN.refl _).mul (((ha.mul hb).mul (hg ha hb)).sub (he.high.mul hh).mul_X)
  obtain ⟨f, hf⟩ := h
  refine ⟨a f, b f, ⟨pos_one.add (pos_S.mul (high_pos _)),
    neg_one.add (neg_S.mul (neg_W.mul (low_neg _))), ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [a]
  · simp [b]
  · simp [a]
  · simp [b, H, low_neg f (1 : ℤ) (by decide)]
  · have e : high f + Z * H f = f := by simp [H, ← mul_assoc, low]
    dsimp only [a,b] at hf ⊢
    linear_combination S * hf + S * e

end Orthant
end

-- Differentiate Laurent polynomials coefficient by coefficient.

noncomputable section
namespace Orthant
open PowerSeries

def lpD : L →+ L where
  toFun p := p.coeff.sum fun n a => LaurentPolynomial.C ((n : K)*a) * LaurentPolynomial.T (n-1)
  map_zero' := by simp
  map_add' p q := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
    · intro; simp
    · intro i a b; simp only [mul_add, map_add, add_mul]

theorem lpD_mono (i : ℤ) (a : K) :
    lpD (LaurentPolynomial.C a * LaurentPolynomial.T i) =
    LaurentPolynomial.C ((i : K)*a) * LaurentPolynomial.T (i-1) := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  change (AddMonoidAlgebra.single i a : L).coeff.sum (fun n b =>
    LaurentPolynomial.C ((n : K)*b) * LaurentPolynomial.T (n-1)) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  simp

theorem lpD_coeff (k : ℤ) (p : L) :
    (lpD p).coeff k = ((k:K)+1) * p.coeff (k+1) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp,
      hq, mul_add]
  | C_mul_T i a =>
    rw [lpD_mono, ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : i = k+1
    · subst i; simp
    · rw [if_neg h, if_neg (by omega), mul_zero]

theorem lpD_prod (p q : L) : lpD (p*q) = p*lpD q + q*lpD p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p r hp hr =>
    rw [add_mul, map_add, hp, hr, add_mul, map_add, mul_add]
    ring
  | C_mul_T i a =>
    induction q using LaurentPolynomial.induction_on' with
    | add q r hq hr =>
      rw [mul_add, map_add, hq, hr, map_add, mul_add, add_mul]
      ring
    | C_mul_T j b =>
      have m (i j : ℤ) (a b : K) :
          LaurentPolynomial.C a * LaurentPolynomial.T i *
          (LaurentPolynomial.C b * LaurentPolynomial.T j) =
          LaurentPolynomial.C (a*b) * LaurentPolynomial.T (i+j) := by
        rw [map_mul, LaurentPolynomial.T_add]
        ring
      rw [m, lpD_mono, lpD_mono, lpD_mono, m, m, ← add_sub_assoc, ← add_sub_assoc, add_comm j i,
        ← add_mul, ← map_add]
      push_cast
      congr 2
      ring

def dz : R →+ R where
  toFun f := mk fun n => lpD (coeff n f)
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp

@[simp] theorem coeff_dz (n : ℕ) (f : R) : coeff n (dz f) = lpD (coeff n f) :=
  coeff_mk n (fun k => lpD (coeff k f))

theorem dz_prod (f g : R) : dz (f*g) = f*dz g + g*dz f := by
  apply PowerSeries.ext
  intro n
  rw [coeff_dz, coeff_mul, map_sum, map_add, mul_comm g, coeff_mul, coeff_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by rw [lpD_prod, coeff_dz, coeff_dz, mul_comm (lpD _)]

theorem tr_dz (i : ℤ) (f : R) : tr i (dz f) = C ((i:K)+1) * tr (i+1) f := by
  ext n
  rw [coeff_tr, coeff_dz, lpD_coeff, coeff_C_mul, coeff_tr]

theorem dz_lift (b : B) : dz (liftB b) = 0 := by
  apply ext_tr
  intro i
  rw [tr_dz, tr_liftB, map_zero]
  split
  · have : i = -1 := by omega
    simp [this]
  · simp

@[simp] theorem dz_S : dz S = 0 := by rw [← liftB_X, dz_lift]

@[simp] theorem dz_Z : dz Z = 1 := by
  apply ext_tr
  intro i
  rw [tr_dz, ← mul_one Z, tr_Z, tr_one, tr_one]
  by_cases hi : i = 0
  · simp [hi]
  · rw [if_neg hi, if_neg (by omega), mul_zero]

@[simp] theorem dz_one : dz 1 = 0 := by simpa using dz_lift 1

theorem Pos.dz {f : R} (h : Pos f) : Pos (dz f) := by
  intro i hi
  rw [tr_dz]
  by_cases he : i = -1
  · subst i; simp
  · rw [h _ (by omega), mul_zero]

end Orthant
end

-- A two-sided bound on Laurent support gives a polynomial in z.

noncomputable section
namespace Orthant
open PowerSeries

def line : Polynomial B →+* R := Polynomial.eval₂RingHom liftB Z
def pack (d : ℕ) (f : R) : Polynomial B :=
  ∑ i ∈ Finset.range (d+1), Polynomial.monomial i (tr i f)

@[simp] theorem line_C (b : B) : line (Polynomial.C b) = liftB b := by simp [line]
@[simp] theorem line_X : line Polynomial.X = Z := by simp [line]

theorem line_mono (n : ℕ) (b : B) :
    line (Polynomial.monomial n b) = Z^n*liftB b := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, line_X, line_C, mul_comm]

theorem pos_line (p : Polynomial B) : Pos (line p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial i a => rw [line_mono]; exact (pos_Z.pow _).mul (pos_lift _)

theorem tr_line (k : ℤ) (p : Polynomial B) :
    tr k (line p) = if 0 ≤ k then p.coeff k.toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, Polynomial.coeff_add]
    split <;> simp
  | monomial n a =>
    rw [line_mono, tr_Zpow, tr_liftB, Polynomial.coeff_monomial]
    split_ifs <;> first | rfl | omega

@[simp] theorem trNat_line (k : ℕ) (p : Polynomial B) :
    tr k (line p) = p.coeff k := by simp [tr_line]

theorem coeff_pack (d k : ℕ) (f : R) :
    (pack d f).coeff k = if k ≤ d then tr k f else 0 := by
  rw [pack, Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_monomial]

theorem line_pack (d : ℕ) (f : R) (hf : Pos f) (hb : Neg (W^d*f)) : line (pack d f) = f := by
  apply ext_tr
  intro k
  rw [tr_line]
  split
  · next hk =>
    rw [coeff_pack, Int.toNat_of_nonneg hk]
    split
    · rfl
    · have e := hb (k-d) (by omega)
      rw [tr_Wpow, sub_add_cancel] at e
      exact e.symm
  · exact (hf k (by omega)).symm

theorem cc_line (p : Polynomial B) :
    constantCoeff (line p) = Polynomial.toLaurent (p.map constantCoeff) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.map_add, map_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, line_C, line_X, liftB, const_map, cc_Z,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.toLaurent_C, Polynomial.toLaurent_X]

theorem ev_line (b : B) (p : Polynomial B) : ev b (line p) = Polynomial.eval b p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, ev_add b (pos_line p) (pos_line q), hp, hq, Polynomial.eval_add]
  | monomial n a =>
    rw [line_mono, ev_mul b (pos_Z.pow n) (pos_lift a), ev_pow b pos_Z, ev_Z, ev_lift,
      ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, mul_comm]

theorem dz_pow (f : R) (n : ℕ) : dz (f^n) = n * f^(n-1) * dz f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, dz_prod, ih, Nat.succ_sub_one, Nat.cast_succ]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one, pow_succ]
      ring

theorem dz_line (p : Polynomial B) :
    dz (line p) = line (Polynomial.derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.derivative_add, map_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_mul,
      Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X_pow]
    simp only [map_mul, map_pow, line_C, line_X, dz_prod, dz_lift, dz_pow, dz_Z,
      mul_one, mul_zero, add_zero, map_natCast]

end Orthant
end

-- Lift distinct simple roots modulo s and count them in a field.

noncomputable section
namespace Orthant
open Polynomial PowerSeries

theorem EqN.poly_eval {n : ℕ} {a b : B} (h : EqN n a b) (p : Polynomial B) :
    EqN n (p.eval a) (p.eval b) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval_add, eval_add]; exact hp.add hq
  | monomial i c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, eval_mul, eval_mul, eval_C, eval_C,
      eval_pow, eval_pow, eval_X, eval_X]
    exact (EqN.refl _).mul (h.pow _)

theorem lift_simple (p : Polynomial B) (k : K)
    (h : (p.map PowerSeries.constantCoeff).eval k = 0)
    (hs : (Polynomial.derivative (p.map PowerSeries.constantCoeff)).eval k ≠ 0) :
    ∃ b : B, PowerSeries.constantCoeff b = k ∧ p.eval b = 0 := by
  let a : B := PowerSeries.C k
  let t : B := PowerSeries.X
  have ca : PowerSeries.constantCoeff a = k := PowerSeries.constantCoeff_C _
  have hz : t ∣ p.eval a := by
    rw [show t = PowerSeries.X from rfl, PowerSeries.X_dvd_iff,
      ← Polynomial.eval_map_apply, ca]
    exact h
  have hu : IsUnit (p.derivative.eval a) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero,
      ← Polynomial.eval_map_apply, ca, ← Polynomial.derivative_map]
    exact hs
  obtain ⟨d, hd⟩ := hz
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp hu
  let q := divX (divX (taylor a p))
  have he (x : B) : p.eval (x + a) =
      x * (x * q.eval x + p.derivative.eval a) + p.eval a := by
    rw [← Polynomial.taylor_eval]
    have hh (g : Polynomial B) :
        g.eval x = x * (divX g).eval x + g.coeff 0 := by
      simpa only [eval_add, eval_mul, eval_X, eval_C] using
        congrArg (Polynomial.eval x) (Polynomial.X_mul_divX_add g).symm
    rw [hh (taylor a p), hh (divX (taylor a p)), coeff_divX, taylor_coeff_zero,
      Nat.zero_add, taylor_coeff_one]
  obtain ⟨v,hv⟩ := adic_fixed (A := K)
    (fun v => (0 - u)*(t*(v^2*q.eval (t*v))+d)) (by
      intro n f g hfg
      exact (EqN.refl _).mul ((((hfg.pow 2).mul ((EqN.refl _).mul hfg |>.poly_eval q)).mul_X).add
        (EqN.refl _)))
  refine ⟨t*v + a, ?_, ?_⟩
  · rw [map_add, map_mul, ca]
    simp [t]
  · rw [he, hd]
    linear_combination t * p.derivative.eval a * hv - t * (t*(v^2*q.eval (t*v))+d) * hu

def embedB : B →+* E := incl.comp liftB
theorem embedB_inj : Function.Injective embedB := incl_inj.comp liftB_inj

theorem zero_by_lifts (J : Polynomial B) (hsep : (J.map PowerSeries.constantCoeff).Separable)
    (p : Polynomial E) (hd : p.natDegree < (J.map PowerSeries.constantCoeff).natDegree)
    (hz : ∀ b : B, J.eval b = 0 → p.eval (embedB b) = 0) : p = 0 := by
  let q := J.map PowerSeries.constantCoeff
  have he (k : q.rootSet K) : ∃ b : B,
      PowerSeries.constantCoeff b = k.val ∧ J.eval b = 0 := by
    have hk : aeval k.val q = 0 := (Polynomial.mem_rootSet.mp k.property).2
    have hk' := hsep.aeval_derivative_ne_zero hk
    apply lift_simple
    · simpa [Polynomial.aeval_def] using hk
    · simpa [Polynomial.aeval_def] using hk'
  choose b hb hroot using he
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
    (f := fun k => embedB (b k)) _ (fun k => hz _ (hroot k)) _
  · intro i j h
    apply Subtype.ext
    exact (hb i).symm.trans ((congrArg PowerSeries.constantCoeff (embedB_inj h)).trans (hb j))
  · rw [Polynomial.card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)]
    exact hd

end Orthant
end

-- Field derivations extend across embeddings in characteristic zero.
-- An element killed by every derivation over the base is algebraic.

noncomputable section
namespace Orthant
section
open Algebra
variable {A F : Type} [CommRing A] [IsDomain A] [CharZero A] [Field F]

theorem smooth_field {M : Type} [Field M] [CharZero M] [Algebra M F] :
    FormallySmooth M F := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' M F
  have := hx.isAlgebraic_field
  exact FormallySmooth.of_algebraicIndependent_of_isSeparable hx.1

theorem smooth_embedding [Algebra A F] (hi : Function.Injective (algebraMap A F)) :
    FormallySmooth A F := by
  let M := FractionRing A
  let j : M →+* F := IsFractionRing.lift hi
  let : Algebra M F := j.toAlgebra
  let : IsScalarTower A M F := IsScalarTower.of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap hi x).symm
  have : FormallySmooth A M := FormallySmooth.of_isLocalization (nonZeroDivisors A)
  have : FormallySmooth M F := smooth_field
  exact FormallySmooth.comp A M F

theorem dual_mul (x y : TrivSqZeroExt F F) :
    (x*y).snd = x.fst * y.snd + y.fst * x.snd := by
  change x.fst * y.snd + x.snd * y.fst = _
  rw [mul_comm x.snd]

set_option maxHeartbeats 800000 in
theorem extend_d (i : A →+* F) (hi : Function.Injective i) (d : A →+ A)
    (hd : ∀ a b, d (a*b) = a*d b + b*d a) :
    ∃ D : Derivation ℤ F F, ∀ a, D (i a) = i (d a) := by
  let : Algebra A F := i.toAlgebra
  have : FormallySmooth A F := smooth_embedding hi
  have hd1 : d 1 = 0 := by
    have h := hd 1 1
    simp only [one_mul] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  let j : A →+* TrivSqZeroExt F F := {
    toFun a := (i a, i (d a))
    map_one' := by apply TrivSqZeroExt.ext <;> simp [hd1]
    map_zero' := by apply TrivSqZeroExt.ext <;> simp
    map_add' a b := by
      apply TrivSqZeroExt.ext
      · exact map_add i a b
      · change i (d (a+b)) = i (d a) + i (d b)
        rw [map_add, map_add]
    map_mul' a b := by
      apply TrivSqZeroExt.ext
      · exact map_mul i a b
      · change i (d (a*b)) = i a * i (d b) + i (d a) * i b
        rw [hd, map_add, map_mul, map_mul, mul_comm (i b)] }
  let : Algebra A (TrivSqZeroExt F F) := j.toAlgebra
  let π : TrivSqZeroExt F F →ₐ[A] F :=
    ⟨(TrivSqZeroExt.fstHom F F F).toRingHom, fun _ => rfl⟩
  have sur : Function.Surjective π := fun x => ⟨TrivSqZeroExt.inl x,rfl⟩
  have nil : IsNilpotent (RingHom.ker π.toRingHom) := by
    refine ⟨2, ?_⟩
    refine (pow_two (RingHom.ker π.toRingHom)).trans ?_
    apply le_bot_iff.mp
    apply Ideal.mul_le.mpr
    intro x hx y hy
    change x.fst = 0 at hx
    change y.fst = 0 at hy
    rw [Ideal.mem_bot]
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_mul, hx, zero_mul, TrivSqZeroExt.fst_zero]
    · rw [dual_mul, hx, hy, zero_mul, zero_mul, zero_add, TrivSqZeroExt.snd_zero]
  let e := FormallySmooth.liftOfSurjective (AlgHom.id A F) π sur nil
  have he (x : F) : (e x).fst = x :=
    FormallySmooth.liftOfSurjective_apply (AlgHom.id A F) π sur nil x
  let D : F →+ F := {
    toFun x := (e x).snd
    map_zero' := by simp
    map_add' a b := by simp }
  have hD (a b : F) : D (a*b) = a • D b + b • D a := by
    change (e (a*b)).snd = a * (e b).snd + b * (e a).snd
    rw [map_mul, dual_mul, he, he]
  refine ⟨Derivation.mk' D.toIntLinearMap hD, fun a => ?_⟩
  exact congrArg TrivSqZeroExt.snd (e.commutes a)
end

theorem alg_of_killed {M F : Type} [Field M] [CharZero M] [Field F] [CharZero F]
    [Algebra M F] {a : F}
    (h : ∀ D : Derivation ℤ F F, (∀ r, D (algebraMap M F r) = 0) → D a = 0) :
    IsAlgebraic M a := by
  by_contra ha
  have hg : Function.Injective (Polynomial.aeval (R := M) a) :=
    transcendental_iff_injective.mp ha
  obtain ⟨D,hD⟩ := extend_d (A := Polynomial M) (Polynomial.aeval (R := M) a).toRingHom hg
    Polynomial.derivative.toAddMonoidHom (by
      intro p q
      change Polynomial.derivative (p*q) = p*Polynomial.derivative q+q*Polynomial.derivative p
      rw [Polynomial.derivative_mul, add_comm, mul_comm (Polynomial.derivative p)])
  change ∀ p : Polynomial M,
    D (Polynomial.aeval a p) = Polynomial.aeval a (Polynomial.derivative p) at hD
  have hv := h D (fun r => by simpa using hD (Polynomial.C r))
  have hc := hD Polynomial.X
  rw [Polynomial.aeval_X, hv, Polynomial.derivative_X, map_one] at hc
  exact zero_ne_one hc

end Orthant
end

-- Fixed means killed by all derivations fixing s and z.
-- Tangent calculations use only sums and products at the given point.

noncomputable section
namespace Orthant
open PowerSeries

def Fixed (f : R) : Prop :=
  ∀ D : Derivation ℤ E E, D (incl S) = 0 → D (incl Z) = 0 → D (incl f) = 0

variable {f g : R}

theorem Fixed.add (hf : Fixed f) (hg : Fixed g) : Fixed (f+g) := by
  intro D ds dz
  rw [map_add, map_add, hf D ds dz, hg D ds dz, zero_add]

theorem Fixed.sub (hf : Fixed f) (hg : Fixed g) : Fixed (f-g) := by
  intro D ds dz
  rw [map_sub, map_sub, hf D ds dz, hg D ds dz, sub_zero]

theorem Fixed.mul (hf : Fixed f) (hg : Fixed g) : Fixed (f*g) := by
  intro D ds dz
  rw [map_mul, D.leibniz, hf D ds dz, hg D ds dz, smul_zero, smul_zero, zero_add]

theorem Fixed.pow (hf : Fixed f) (n : ℕ) : Fixed (f^n) := by
  intro D ds dz
  rw [map_pow, D.leibniz_pow, hf D ds dz, nsmul_eq_mul, smul_eq_mul, mul_zero, mul_zero]

theorem Fixed.cancel (hf : Fixed f) (hn : f ≠ 0) (h : Fixed (f*g)) : Fixed g := by
  intro D ds dz
  have e := h D ds dz
  rw [map_mul, D.leibniz, hf D ds dz, smul_zero, add_zero, smul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left ((map_ne_zero_iff incl incl_inj).mpr hn)

theorem fixed_zero : Fixed 0 := by intro D _ _; simp
theorem fixed_one : Fixed 1 := by intro D _ _; simp
theorem fixed_S : Fixed S := fun _ ds _ => ds
theorem fixed_Z : Fixed Z := fun _ _ dz => dz
theorem fixed_W : Fixed W := fixed_Z.cancel Z_ne (by rw [ZW]; exact fixed_one)

theorem fixed_nat (n : ℕ) : Fixed n := by intro D _ _; rw [map_natCast, D.map_natCast]

theorem Fixed.recip (hf : Fixed f) (hc : constantCoeff f = 1) : Fixed (recip f) := by
  exact hf.cancel (left_ne_zero_of_mul_eq_one (mul_recip hc)) (by
    rw [mul_recip hc]; exact fixed_one)

theorem fixed_of_pow {m : ℕ} (hm : m ≠ 0) (hf : f ≠ 0) (h : Fixed (f^m)) : Fixed f := by
  intro D ds dz
  have e := h D ds dz
  rw [map_pow, D.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
  have h1 : (m : E) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have h2 : incl f ≠ 0 := (map_ne_zero_iff incl incl_inj).mpr hf
  exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left h1)).resolve_left (pow_ne_zero _ h2)

structure Point where
  val : R → E
  zero : val 0 = 0
  one : val 1 = 1
  add : ∀ {f g}, Pos f → Pos g → val (f+g) = val f + val g
  mul : ∀ {f g}, Pos f → Pos g → val (f*g) = val f * val g
  s : val S = incl S

def mainPoint : Point :=
  ⟨incl, map_zero _, map_one _, fun _ _ => map_add _ _ _, fun _ _ => map_mul _ _ _, rfl⟩

def backPoint : Point :=
  ⟨incl.comp rev, map_zero _, map_one _, fun _ _ => map_add _ _ _, fun _ _ => map_mul _ _ _, by
    simp⟩

def near (b : B) : Point where
  val f := embedB (ev b f)
  zero := by simp
  one := by simp
  add h k := by rw [ev_add b h k, map_add]
  mul h k := by rw [ev_mul b h k, map_mul]
  s := by simp [embedB]

def origin : Point where
  val f := embedB (tr 0 f)
  zero := by simp
  one := by simp
  add _ _ := by simp
  mul h k := by rw [h.ct_mul k, map_mul]
  s := by rw [← liftB_X, tr_liftB, if_pos rfl]; rfl

theorem pos_nat (n : ℕ) : Pos n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact ih.add pos_one

theorem neg_nat (n : ℕ) : Neg n := by
  rw [neg_iff, map_natCast]; exact pos_nat _

theorem dz_nat (n : ℕ) : dz n = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, map_add, ih, dz_one, zero_add]

theorem Point.nat (p : Point) (n : ℕ) : p.val n = n := by
  induction n with
  | zero => simp only [Nat.cast_zero, p.zero]
  | succ n ih => rw [Nat.cast_succ, p.add (pos_nat n) pos_one, ih, p.one, Nat.cast_succ]

theorem Point.sub (p : Point) (hf : Pos f) (hg : Pos g) :
    p.val (f-g) = p.val f - p.val g := by
  apply eq_sub_of_add_eq
  rw [← p.add (hf.sub hg) hg, sub_add_cancel]

theorem Point.pow (p : Point) (h : Pos f) (n : ℕ) : p.val (f^n) = p.val f ^ n := by
  induction n with
  | zero => rw [pow_zero, p.one, pow_zero]
  | succ n ih => rw [pow_succ, p.mul (h.pow n) h, ih, pow_succ]

structure Tangent (p : Point) where
  val : R → E
  one : val 1 = 0
  add : ∀ {f g}, Pos f → Pos g → val (f+g) = val f + val g
  mul : ∀ {f g}, Pos f → Pos g → val (f*g) = p.val f * val g + p.val g * val f
  s : val S = 0

variable {p : Point}

def Tangent.infield (p : Point) (D : Derivation ℤ E E) (ds : D (incl S) = 0) : Tangent p where
  val f := D (p.val f)
  one := by rw [p.one, D.map_one_eq_zero]
  add h k := by rw [p.add h k, map_add]
  mul h k := by rw [p.mul h k, D.leibniz, smul_eq_mul, smul_eq_mul]
  s := by rw [p.s, ds]

def Tangent.inz (p : Point) : Tangent p where
  val f := p.val (dz f)
  one := by rw [dz_one, p.zero]
  add h k := by rw [map_add, p.add h.dz k.dz]
  mul h k := by
    rw [dz_prod, p.add (h.mul k.dz) (k.mul h.dz), p.mul h k.dz, p.mul k h.dz]
  s := by rw [dz_S, p.zero]

def Tangent.cross (δ γ : Tangent p) (x : R) : Tangent p where
  val f := δ.val f * γ.val x - γ.val f * δ.val x
  one := by simp [δ.one, γ.one]
  add h k := by rw [δ.add h k, γ.add h k]; ring
  mul h k := by rw [δ.mul h k, γ.mul h k]; ring
  s := by simp [δ.s, γ.s]

theorem Tangent.sub (δ : Tangent p) (hf : Pos f) (hg : Pos g) :
    δ.val (f-g) = δ.val f - δ.val g := by
  apply eq_sub_of_add_eq
  rw [← δ.add (hf.sub hg) hg, sub_add_cancel]

theorem Tangent.zero (δ : Tangent p) : δ.val 0 = 0 := by
  simpa only [sub_self] using δ.sub pos_one pos_one

theorem Tangent.nat (δ : Tangent p) (n : ℕ) : δ.val n = 0 := by
  induction n with
  | zero => rw [Nat.cast_zero, δ.zero]
  | succ n ih => rw [Nat.cast_succ, δ.add (pos_nat n) pos_one, ih, δ.one, zero_add]

theorem Tangent.pow (δ : Tangent p) (h : Pos f) (n : ℕ) :
    δ.val (f^n) = n * p.val f ^ (n-1) * δ.val f := by
  induction n with
  | zero => simp [δ.one]
  | succ n ih =>
    rw [pow_succ, δ.mul (h.pow n) h, p.pow h n, ih, Nat.succ_sub_one, Nat.cast_succ]
    cases n with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one, pow_succ]; ring

structure InVar (x f : R) : Prop where
  pos : Pos f
  flat : ∀ {p : Point} (δ : Tangent p), δ.val x = 0 → δ.val f = 0

variable {x : R}
theorem iv_var (h : Pos x) : InVar x x := ⟨h, fun _ h => h⟩
theorem iv_S (x : R) : InVar x S := ⟨pos_S, fun δ _ => δ.s⟩
theorem iv_nat (x : R) (n : ℕ) : InVar x n := ⟨pos_nat _, fun δ _ => δ.nat _⟩
theorem iv_one (x : R) : InVar x 1 := ⟨pos_one, fun δ _ => δ.one⟩
theorem iv_zero (x : R) : InVar x 0 := ⟨pos_zero, fun δ _ => δ.zero⟩

theorem InVar.add (h : InVar x f) (k : InVar x g) : InVar x (f+g) :=
  ⟨h.pos.add k.pos, fun δ ex => by rw [δ.add h.pos k.pos, h.flat δ ex, k.flat δ ex, add_zero]⟩

theorem InVar.sub (h : InVar x f) (k : InVar x g) : InVar x (f-g) :=
  ⟨h.pos.sub k.pos, fun δ ex => by rw [δ.sub h.pos k.pos, h.flat δ ex, k.flat δ ex, sub_zero]⟩

theorem InVar.mul (h : InVar x f) (k : InVar x g) : InVar x (f*g) :=
  ⟨h.pos.mul k.pos, fun δ ex => by
    rw [δ.mul h.pos k.pos, h.flat δ ex, k.flat δ ex, mul_zero, mul_zero, add_zero]⟩

theorem InVar.pow (h : InVar x f) (n : ℕ) : InVar x (f^n) :=
  ⟨h.pos.pow n, fun δ ex => by rw [δ.pow h.pos, h.flat δ ex, mul_zero]⟩

theorem InVar.recip (h : InVar x f) (hc : constantCoeff f = 1) : InVar x (recip f) := by
  refine ⟨h.pos.recip hc, ?_⟩
  intro p δ hx
  have he := δ.mul h.pos (h.pos.recip hc)
  rw [mul_recip hc, δ.one, h.flat δ hx, mul_zero, add_zero] at he
  have hn := p.mul h.pos (h.pos.recip hc)
  rw [mul_recip hc, p.one] at hn
  exact (mul_eq_zero.mp he.symm).resolve_left (left_ne_zero_of_mul_eq_one hn.symm)

end Orthant
end

-- Differentiate a rational invariant at a stationary point.

noncomputable section
namespace Orthant
open PowerSeries

section Coeff
variable {F : Type} [Field F]

def cdiff (D : Derivation ℤ F F) (p : Polynomial F) : Polynomial F :=
  letI : Differential F := ⟨D⟩
  Differential.mapCoeffs p

@[simp] theorem coeff_cdiff (D : Derivation ℤ F F) (p : Polynomial F) (i : ℕ) :
    (cdiff D p).coeff i = D (p.coeff i) := rfl

theorem diff_eval (D : Derivation ℤ F F) (p : Polynomial F) (a : F) :
    D (p.eval a) = (cdiff D p).eval a + (Polynomial.derivative p).eval a * D a := by
  let : Differential F := ⟨D⟩
  have h := Differential.deriv_aeval_eq a p
  rw [Polynomial.coe_aeval_eq_eval] at h
  exact h

end Coeff

def crit (e m : ℕ) (p : Polynomial B) : Polynomial B :=
  (Polynomial.X + (e : Polynomial B)) * Polynomial.derivative p - (m : Polynomial B) * p

def slope (e m : ℕ) (f : R) : R := (Z+e) * dz f - m*f

theorem line_crit (e m : ℕ) (p : Polynomial B) :
    line (crit e m p) = slope e m (line p) := by
  simp only [crit, slope, map_mul, map_add, map_sub, line_X, map_natCast, dz_line]

def drift (D : Derivation ℤ E E) (p : Point) (f : R) :=
  D (p.val f) - p.val (dz f) * D (p.val Z)

section Rule
variable {a f q : R} {m e : ℕ} {p : Point}

theorem flat_weight (h : InVar (q*a) (f*a^m)) (ha : Pos a) (hf : Pos f) (hq : Pos q)
    (na : p.val a ≠ 0) (δ : Tangent p) (hx : δ.val (q*a) = 0) :
    p.val q * δ.val f = m * p.val f * δ.val q := by
  have hu := h.flat δ hx
  rw [δ.mul hf (ha.pow _), δ.pow ha, p.pow ha] at hu
  rw [δ.mul hq ha] at hx
  cases m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero, mul_zero, one_mul, zero_add] at hu ⊢
    rw [hu, mul_zero]
  | succ n =>
    rw [Nat.succ_sub_one, pow_succ] at hu
    apply mul_left_cancel₀ (pow_ne_zero (n+1) na)
    rw [pow_succ]
    linear_combination p.val q * hu - p.val f * (↑(n+1):E) * p.val a^n * hx

set_option maxHeartbeats 800000 in
theorem critical_chain (h : InVar ((Z+e)*a) (f*a^m)) (ha : Pos a) (hf : Pos f)
    (na : p.val a ≠ 0) (D : Derivation ℤ E E) (ds : D (incl S) = 0) :
    p.val (Z+e) * drift D p f * p.val (dz ((Z+e)*a)) =
      p.val (slope e m f) * drift D p ((Z+e)*a) := by
  let x := (Z+e)*a
  let δ := Tangent.infield p D ds
  let γ := Tangent.inz p
  have ht := flat_weight h ha hf (pos_Z.add (pos_nat _)) na (δ.cross γ x)
    (by change δ.val x * γ.val x - γ.val x * δ.val x = 0; ring)
  change p.val (Z+e) * (D (p.val f) * p.val (dz x) - p.val (dz f) * D (p.val x)) =
     m * p.val f * (D (p.val (Z+e)) * p.val (dz x) - p.val (dz (Z+e)) * D (p.val x)) at ht
  rw [p.add pos_Z (pos_nat e), p.nat, map_add D, D.map_natCast, map_add dz, dz_Z, dz_nat,
    add_zero, add_zero, p.one] at ht
  rw [slope, p.sub ((pos_Z.add (pos_nat e)).mul hf.dz) ((pos_nat m).mul hf),
    p.mul (pos_Z.add (pos_nat e)) hf.dz, p.mul (pos_nat m) hf, p.nat,
    p.add pos_Z (pos_nat e), p.nat, drift, drift]
  dsimp only [x] at ht
  linear_combination ht

theorem point_unit {a : R} (hc : constantCoeff a = 1) (b : B) :
    (near b).val a ≠ 0 := by
  change embedB (ev b a) ≠ 0
  apply (map_ne_zero_iff embedB embedB_inj).mpr
  have h := ev_cc b 1 (f := a) (by rw [hc, map_one])
  rw [Polynomial.eval_one] at h
  exact fun he => zero_ne_one ((congrArg constantCoeff he).symm.trans h)

theorem cc_dz (a : R) : constantCoeff (dz a) = lpD (constantCoeff a) := by
  rw [← coeff_zero_eq_constantCoeff, coeff_dz, coeff_zero_eq_constantCoeff]

theorem cc_dz_one (hc : constantCoeff a = 1) : constantCoeff (dz a) = 0 := by
  rw [cc_dz, hc]
  have ee := cc_dz 1
  rw [dz_one, map_zero, map_one] at ee
  exact ee.symm

theorem cc_dx (e : ℕ) (hc : constantCoeff a = 1) : constantCoeff (dz ((Z+e)*a)) = 1 := by
  rw [dz_prod, map_add dz, dz_Z, dz_nat, map_add, map_mul, map_mul, cc_dz_one hc, hc]
  simp

theorem drift_root (h : InVar ((Z+e)*a) (f*a^m)) (ha : Pos a) (hf : Pos f)
    (hc : constantCoeff a = 1) (D : Derivation ℤ E E) (ds : D (incl S) = 0)
    (b : B) (hb : b + e ≠ 0) (hr : ev b (slope e m f) = 0) :
    drift D (near b) f = 0 := by
  have he := critical_chain h ha hf (point_unit hc b) D ds
  have hv : (near b).val (slope e m f) = 0 := by
    change embedB _ = _
    rw [hr, map_zero]
  have hq : (near b).val (Z+e) ≠ 0 := by
    rw [(near b).add pos_Z (pos_nat _), (near b).nat]
    change embedB (ev b Z) + _ ≠ _
    rw [ev_Z, ← map_natCast embedB, ← map_add]
    exact (map_ne_zero_iff embedB embedB_inj).mpr hb
  rw [hv, zero_mul] at he
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (point_unit (cc_dx _ hc) _))).resolve_left hq

end Rule

theorem drift_line (D : Derivation ℤ E E) (b : B) (q : Polynomial B) :
    drift D (near b) (line q) = (cdiff D (q.map embedB)).eval (embedB b) := by
  change D (embedB (ev b (line q))) -
    embedB (ev b (dz (line q))) * D (embedB (ev b Z)) = _
  rw [dz_line, ev_line, ev_line, ev_Z, ← Polynomial.eval_map_apply,
    diff_eval, Polynomial.derivative_map, Polynomial.eval_map_apply,
    add_sub_cancel_right]

end Orthant
end

-- The critical values constrain the coefficients of the bounded polynomial.
-- The coefficient at zero is fixed. If zero is also a critical point, use
-- the differentiated stationary equation to handle the extra multiplicity.

noncomputable section
namespace Orthant
open PowerSeries
instance charB : CharZero B := Algebra.charZero_of_charZero ℚ B


def StablePoly (p : Polynomial B) := ∀ i, Fixed (liftB (p.coeff i))

theorem eval_crit (e m : ℕ) (p : Polynomial B) (b : B) :
    (crit e m p).eval b =
      (b + e) * p.derivative.eval b - m * p.eval b := by
  simp [crit, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub]

theorem eval_der_zero {M : Type} [CommRing M] (p : Polynomial M) :
    p.derivative.eval 0 = p.coeff 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
  simp

theorem divX_zero_of_stationary (D : Derivation ℤ E E) (p : Polynomial B)
    {e m : ℕ} (he : (0 : B) + e ≠ 0) (h : (crit e m p).eval 0 = 0)
    (h0 : D (embedB (p.coeff 0)) = 0) :
    (Polynomial.divX (cdiff D (p.map embedB))).eval 0 = 0 := by
  rw [eval_crit, eval_der_zero, ← Polynomial.coeff_zero_eq_eval_zero] at h
  have hh := congrArg (fun b => D (embedB b)) h
  rw [map_sub embedB, map_mul embedB, map_mul embedB, map_zero embedB,
    map_add embedB, map_zero embedB, zero_add, map_natCast, map_natCast, map_sub D,
    D.leibniz, D.leibniz, D.map_natCast, D.map_natCast, h0, map_zero] at hh
  simp only [smul_eq_mul, mul_zero, add_zero, sub_zero] at hh
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX, coeff_cdiff, Polynomial.coeff_map]
  have hn := (map_ne_zero_iff embedB embedB_inj).mpr he
  rw [map_add, map_zero, zero_add, map_natCast] at hn
  exact (mul_eq_zero.mp hh).resolve_left hn

theorem divX_of_eval {p : Polynomial E} {x : E} (hx : x ≠ 0)
    (h : p.eval x = 0) (hc : p.coeff 0 = 0) : (Polynomial.divX p).eval x = 0 := by
  have e := congrArg (Polynomial.eval x) (Polynomial.X_mul_divX_add p)
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    hc, h, add_zero] at e
  exact (mul_eq_zero.mp e).resolve_left hx

theorem crit_ne_pole {e m : ℕ} {p : Polynomial B} {b : B}
    (hm : m ≠ 0) (hp : p.eval (-(e:B)) ≠ 0) (hb : (crit e m p).eval b = 0) :
    b + e ≠ 0 := by
  intro h
  have hbe : b = -e := eq_neg_of_add_eq_zero_left h
  rw [eval_crit, h, zero_mul, zero_sub, neg_eq_zero, hbe] at hb
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr hm) hp) hb

set_option maxHeartbeats 800000 in
theorem stabilize {e m n : ℕ} {p : Polynomial B} {a : R}
    (hm : m ≠ 0) (hn : 0 < n)
    (h : InVar ((Z+e)*a) (line p * a^m)) (ha : Pos a) (hc : constantCoeff a = 1)
    (hp : p.eval (-(e:B)) ≠ 0)
    (h0 : Fixed (liftB (p.coeff 0)))
    (ht : ∀ i, n < i → Fixed (liftB (p.coeff i)))
    (hdeg : n ≤ ((crit e m p).map constantCoeff).natDegree)
    (hsep : ((crit e m p).map constantCoeff).Separable) :
    StablePoly p := by
  intro i D ds dZ
  let q := cdiff D (p.map embedB)
  have hq (j : ℕ) : q.coeff j = D (embedB (p.coeff j)) := by
    rw [show q = cdiff D (p.map embedB) from rfl, coeff_cdiff, Polynomial.coeff_map]
  have h00 : D (embedB (p.coeff 0)) = 0 := h0 D ds dZ
  have q0 : q.coeff 0 = 0 := (hq 0).trans h00
  have hd : (Polynomial.divX q).natDegree < n := by
    have hd' : (Polynomial.divX q).natDegree ≤ n-1 := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [Polynomial.coeff_divX, hq]
      exact ht _ (by omega) D ds dZ
    omega
  have hdv : Polynomial.divX q = 0 := by
    apply zero_by_lifts (crit e m p) hsep _ (lt_of_lt_of_le hd hdeg)
    intro b hb
    have hb' := crit_ne_pole hm hp hb
    by_cases he : b = 0
    · subst b
      rw [map_zero]
      exact divX_zero_of_stationary D p hb' hb h00
    apply divX_of_eval ((map_ne_zero_iff embedB embedB_inj).mpr he) _ q0
    rw [show q = cdiff D (p.map embedB) from rfl, ← drift_line]
    apply drift_root h ha (pos_line p) hc D ds b hb'
    rw [← line_crit, ev_line, hb]
  have hq0 := (Polynomial.X_mul_divX_add q).symm
  rw [hdv, q0, mul_zero, map_zero, zero_add] at hq0
  change D (embedB (p.coeff i)) = 0
  rw [← hq, hq0, Polynomial.coeff_zero]

theorem StablePoly.fixed_line {p : Polynomial B} (h : StablePoly p) : Fixed (line p) := by
  rw [p.as_sum_range_C_mul_X_pow]
  intro D ds dZ
  rw [map_sum, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_mul line, map_pow line, line_C, line_X]
  exact ((h i).mul (fixed_Z.pow i)) D ds dZ

theorem StablePoly.eval {p : Polynomial B} (h : StablePoly p)
    (b : B) (hb : Fixed (liftB b)) : Fixed (liftB (p.eval b)) := by
  rw [p.as_sum_range_C_mul_X_pow, Polynomial.eval_finsetSum]
  intro D ds dZ
  rw [map_sum, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    map_mul liftB, map_pow liftB]
  exact ((h i).mul (hb.pow i)) D ds dZ

end Orthant
end

-- Recover the separated series and their boundary normalization.

noncomputable section
namespace Orthant
open PowerSeries

def cpol (e m : ℕ) (p : Polynomial K) :=
  (Polynomial.X+(e : Polynomial K))*p.derivative-(m : Polynomial K)*p

theorem crit_reduce (e m : ℕ) (p : Polynomial B) :
    (crit e m p).map constantCoeff = cpol e m (p.map constantCoeff) := by
  simp only [crit, cpol, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_natCast, Polynomial.derivative_map]

theorem cc_slope {f : R} (e m : ℕ) (p : Polynomial K)
    (hc : constantCoeff f = p.toLaurent) :
    constantCoeff (slope e m f) = (cpol e m p).toLaurent := by
  have ht : constantCoeff (dz f) = p.derivative.toLaurent := by
    let q := p.map (PowerSeries.C : K →+* B)
    have he : q.map constantCoeff = p := by
      apply Polynomial.ext
      intro i
      simp [q]
    rw [cc_dz, hc, ← he, ← cc_line, ← cc_dz, dz_line, cc_line, Polynomial.derivative_map q constantCoeff]
  simp only [slope, cpol, map_sub, map_add, map_mul, map_natCast, ht, hc, cc_Z,
    Polynomial.toLaurent_X]

theorem slope_ne {f : R} {e m : ℕ} {p : Polynomial K}
    (hc : constantCoeff f = p.toLaurent) (hn : cpol e m p ≠ 0) :
    slope e m f ≠ 0 := by
  intro he
  have h := cc_slope e m p hc
  rw [he, map_zero] at h
  exact hn (Polynomial.toLaurent_injective (h.symm.trans (map_zero _).symm))

theorem var_ne (e : ℕ) : Z+e ≠ 0 := by
  intro h
  have hn : tr 1 (e : R) = 0 := (neg_nat _ : Neg (e : R)) 1 (by decide)
  have t := congrArg (tr 1) h
  rw [map_add, hn, add_zero, map_zero, ← mul_one Z, tr_Z, sub_self, ct_one] at t
  exact one_ne_zero t

section
variable {a f : R} {e m : ℕ}

theorem recover (p : Point) (hin : Function.Injective p.val)
    (ha : Pos a) (hc : constantCoeff a = 1) (hf : Pos f)
    (hv : InVar ((Z+e)*a) (f*a^m)) (hj : slope e m f ≠ 0)
    (D : Derivation ℤ E E) (ds : D (incl S) = 0)
    (hz : D (p.val Z) = 0) (ht : D (p.val f) = 0) : D (p.val a) = 0 := by
  have nz (x : R) (h : x ≠ 0) : p.val x ≠ 0 := fun hx => h (hin (hx.trans p.zero.symm))
  have na := nz a (left_ne_zero_of_mul_eq_one (mul_recip hc))
  have eq := critical_chain hv ha hf na D ds
  rw [drift, ht, hz, mul_zero, sub_zero, mul_zero, zero_mul,
    drift, hz, mul_zero, sub_zero] at eq
  have ex := (mul_eq_zero.mp eq.symm).resolve_left (nz _ hj)
  rw [p.mul (pos_Z.add (pos_nat _)) ha, D.leibniz, smul_eq_mul, smul_eq_mul] at ex
  have hd : D (p.val (Z+e)) = 0 := by
    rw [p.add pos_Z (pos_nat _), p.nat, map_add, hz, D.map_natCast, zero_add]
  rw [hd, mul_zero, add_zero] at ex
  exact (mul_eq_zero.mp ex).resolve_left (nz _ (var_ne _))

theorem fixed_endpoint (ha : Pos a) (ht : tr 0 a = 1) (hf : Pos f)
    (hv : InVar ((Z+e)*a) (f*a^m)) : Fixed (liftB (tr 0 f)) := by
  intro D ds dZ
  have he : (Tangent.infield origin D ds).val ((Z+e)*a) = 0 := by
    change D (origin.val ((Z+e)*a)) = 0
    rw [origin.mul (pos_Z.add (pos_nat _)) ha, origin.add pos_Z (pos_nat _), origin.nat]
    change D ((embedB (tr 0 Z) + _) * embedB (tr 0 a)) = 0
    rw [ht, ct_Z, map_one, map_zero, zero_add, mul_one, D.map_natCast]
  have h := hv.flat (Tangent.infield origin D ds) he
  change D (embedB (tr 0 (f*a^m))) = 0 at h
  rw [hf.ct_mul (ha.pow _), ha.ct_pow, ht, one_pow, mul_one] at h
  exact h

theorem fixed_special (ha : Pos a) (hc : constantCoeff a = 1) (hf : Pos f)
    (hv : InVar ((Z+e)*a) (f*a^m)) (hm : m ≠ 0)
    (hp : ev (-(e:B)) f ≠ 0) (ht : Fixed (liftB (ev (-(e:B)) f))) :
    Fixed (liftB (ev (-(e:B)) a)) := by
  let b : B := -(e:B)
  have hn : liftB (ev b a) ≠ 0 := by
    intro h
    have h' : embedB (ev b a) = 0 := (congrArg incl h).trans (map_zero _)
    exact point_unit hc b h'
  apply fixed_of_pow hm hn
  apply ht.cancel ((map_ne_zero_iff liftB liftB_inj).mpr hp)
  intro D ds dZ
  have he : (Tangent.infield (near b) D ds).val ((Z+e)*a) = 0 := by
    change D ((near b).val ((Z+e)*a)) = 0
    rw [(near b).mul (pos_Z.add (pos_nat _)) ha, (near b).add pos_Z (pos_nat _), (near b).nat]
    change D ((embedB (ev b Z)+_)*_) = 0
    rw [ev_Z, show b = -(e:B) from rfl, map_neg, map_natCast, neg_add_cancel, zero_mul, map_zero]
  have h := hv.flat (Tangent.infield (near b) D ds) he
  change D (incl (liftB (ev b (f*a^m)))) = 0 at h
  rw [ev_mul b hf (ha.pow _), ev_pow b ha, map_mul liftB, map_pow liftB] at h
  exact h

end

theorem chart_eq {a f : R} (h : constantCoeff a = 1) (m : ℕ) :
    f * (recip a)^m * a^m = f := by
  rw [mul_assoc, ← mul_pow, mul_comm (recip a), mul_recip h, one_pow, mul_one]

theorem rev_injective : Function.Injective rev :=
  Function.LeftInverse.injective (g := rev) rev_rev

theorem rev_cc {a : R} (h : constantCoeff a = 1) :
    constantCoeff (rev a) = 1 := by rw [rev, const_map, h, map_one]

theorem rev_recip {a : R} (h : constantCoeff a = 1) : rev (recip a) = recip (rev a) :=
  (recip_map _ h).symm

theorem back_recover {b g : R} {e n : ℕ} (hb : Neg b) (hc : constantCoeff b = 1)
    (hg : Neg g) (hv : InVar ((Z+e)*rev b) (rev g * (rev b)^n))
    (hj : slope e n (rev g) ≠ 0) (ht : Fixed g) : Fixed b := by
  intro D ds dZ
  have hz : D (backPoint.val Z) = 0 := by
    change D (incl (rev Z)) = 0
    rw [rev_Z]
    exact fixed_W D ds dZ
  have hg' : D (backPoint.val (rev g)) = 0 := by
    change D (incl (rev (rev g))) = 0
    rw [rev_rev]
    exact ht D ds dZ
  have h := recover backPoint (incl_inj.comp rev_injective)
    hb.rev (rev_cc hc) hg.rev hv hj D ds hz hg'
  change D (incl (rev (rev b))) = 0 at h
  rwa [rev_rev] at h

end Orthant
end

-- Combine the two charts of the same rational invariant.

noncomputable section
namespace Orthant
open PowerSeries

structure Profile (e m n j : ℕ) (p q : Polynomial K) : Prop where
  mp : m ≠ 0
  jp : 0 < j
  sep : (cpol e m p).Separable
  deg : j ≤ (cpol e m p).natDegree
  other : cpol e n q ≠ 0

theorem endpoint_poly {j e m n : ℕ} {a b u v : R}
    (hab : Pair a b) (he : e = 0 ∨ e = 1 ∧ tr 0 b = 1)
    (hu : Pos u) (hv : Neg v)
    (hf : InVar ((Z+e)*a) (u*a^m))
    (hg : InVar ((Z+e)*rev b) (rev v * (rev b)^n))
    (heq : u = Z^(j+e)*v)
    (p : Polynomial B) (hp : line p = u) :
    Fixed (liftB (p.coeff 0)) ∧ ∀ i, j < i → Fixed (liftB (p.coeff i)) := by
  constructor
  · rw [← trNat_line 0, hp, Nat.cast_zero]
    exact fixed_endpoint hab.pa hab.ta hu hf
  · intro i hi
    rw [← trNat_line, hp, heq, tr_Zpow]
    rcases he with he | ⟨he,hb⟩
    · rw [hv _ (by omega), map_zero]
      exact fixed_zero
    · by_cases h : i = j+e
      · rw [h, sub_self]
        have h0 := fixed_endpoint hab.nb.rev
          (by rw [tr_rev, neg_zero, hb]) hv.rev hg
        rw [tr_rev, neg_zero] at h0
        exact h0
      · rw [hv _ (by omega), map_zero]
        exact fixed_zero

set_option maxHeartbeats 1400000 in
theorem chart_conclusion {e m n j : ℕ} {a b u v : R} {p q : Polynomial K}
    (pr : Profile e m n j p q) (hab : Pair a b)
    (he : e = 0 ∨ e = 1 ∧ tr 0 b = 1)
    (hu : Pos u) (hv : Neg v)
    (hf : InVar ((Z+e)*a) (u*a^m))
    (hg : InVar ((Z+e)*rev b) (rev v * (rev b)^n))
    (heq : u = Z^(j+e)*v)
    (hp : constantCoeff u = p.toLaurent)
    (hq : constantCoeff (rev v) = q.toLaurent)
    (hn : ev (-(e:B)) u ≠ 0) :
    Fixed a ∧ Fixed b ∧ Fixed (liftB (ev (-(e:B)) a)) := by
  have hb : Neg (W^(j+e)*u) := by
    rw [heq, ← mul_assoc, ← mul_pow, WZ, one_pow, one_mul]
    exact hv
  let t := pack (j+e) u
  have ht : line t = u := line_pack _ u hu hb
  have ht0 : t.map constantCoeff = p := Polynomial.toLaurent_injective
    ((cc_line t).symm.trans ((congrArg constantCoeff ht).trans hp))
  have hj : (crit e m t).map constantCoeff = cpol e m p := by rw [crit_reduce, ht0]
  have ht' := endpoint_poly hab he hu hv hf hg heq t ht
  have hst : StablePoly t := by
    apply stabilize (e := e) (m := m) (n := j) (a := a) pr.mp pr.jp
    · rw [ht]; exact hf
    · exact hab.pa
    · exact hab.ca
    · rw [← ev_line, ht]; exact hn
    · exact ht'.1
    · exact ht'.2
    · rw [hj]; exact pr.deg
    · rw [hj]; exact pr.sep
  have hfu : Fixed u := ht ▸ hst.fixed_line
  have hfv : Fixed v := by
    rw [show v = W^(j+e)*u by rw [heq, ← mul_assoc, ← mul_pow, WZ, one_pow, one_mul]]
    exact (fixed_W.pow _).mul hfu
  have hnu : slope e m u ≠ 0 := by
    apply slope_ne hp
    have h := pr.deg
    have := pr.jp
    intro hz
    rw [hz, Polynomial.natDegree_zero] at h
    omega
  refine ⟨?_, back_recover hab.nb hab.cb hv hg (slope_ne hq pr.other) hfv,
    fixed_special hab.pa hab.ca hu hf pr.mp hn ?_⟩
  · intro D ds dZ
    exact recover mainPoint incl_inj hab.pa hab.ca hu hf hnu D ds dZ (hfu D ds dZ)
  · rw [← ht, ev_line]
    apply hst.eval
    rw [map_neg, map_natCast, ← zero_sub]
    exact fixed_zero.sub (fixed_nat _)

theorem standard_cross {a b f g : R} {m n : ℕ}
    (h : f * (W*b)^n = g * (Z*a)^m) :
    f * b^n = Z^(m+n)*g*a^m := by
  have he : (W*b)^n * Z^n = b^n := by
    rw [← mul_pow, mul_right_comm, WZ, one_mul]
  rw [← he, ← mul_assoc, h, pow_add, mul_pow Z]
  ring

theorem shifted_cross {a b f g : R} {m : ℕ}
    (h : f*((W+1)*b)^m = g*((Z+1)*a)^m) :
    f * b^m = Z^m*g*a^m := by
  have he : ((W+1)*b)^m * Z^m = (Z+1)^m*b^m := by
    rw [← mul_pow, mul_right_comm, add_mul, WZ, one_mul, add_comm, mul_pow]
  apply mul_left_cancel₀ (pow_ne_zero m (show Z+1 ≠ 0 by simpa using var_ne 1))
  rw [show (Z+1)^m*(f*b^m) = f*((Z+1)^m*b^m) by ring, ← he, ← mul_assoc, h, mul_pow (Z+1)]
  ring

set_option maxHeartbeats 1200000 in
theorem charts {e m n j : ℕ} {a b f g : R} {p q : Polynomial K}
    (pr : Profile e m n j p q) (hab : Pair a b)
    (he : e = 0 ∨ e = 1 ∧ tr 0 b = 1)
    (hf : InVar ((Z+e)*a) f)
    (hg : InVar ((Z+e)*rev b) (rev g))
    (heq : f*b^n = Z^(j+e)*g*a^m)
    (hp : constantCoeff f = p.toLaurent)
    (hq : constantCoeff (rev g) = q.toLaurent)
    (hn : ev (-(e:B)) f ≠ 0) :
    Fixed a ∧ Fixed b ∧ Fixed (liftB (ev (-(e:B)) a)) := by
  let u := f * recip a ^m
  let v := g * recip b ^n
  have eu : u*a^m = f := chart_eq hab.ca _
  have evv : v*b^n = g := chart_eq hab.cb _
  have hu : Pos u := hf.pos.mul ((hab.pa.recip hab.ca).pow _)
  have hv : Neg v := (neg_iff.mpr hg.pos).mul ((hab.nb.recip hab.cb).pow _)
  apply chart_conclusion pr hab he hu hv
  · rw [eu]; exact hf
  · rw [← map_pow, ← map_mul, evv]; exact hg
  · apply mul_right_cancel₀ (pow_ne_zero m (left_ne_zero_of_mul_eq_one (mul_recip hab.ca)))
    apply mul_right_cancel₀ (pow_ne_zero n (left_ne_zero_of_mul_eq_one (mul_recip hab.cb)))
    rw [eu, heq]
    rw [show Z^(j+e)*v*a^m*b^n = Z^(j+e)*(v*b^n)*a^m by ring, evv]
  · simp [u, hp]
  · simp only [v, map_mul, map_pow, rev_recip hab.cb, cc_recip, one_pow, mul_one, hq]
  · intro h
    apply hn
    rw [← eu, ev_mul _ hu (hab.pa.pow _), h, zero_mul]

end Orthant
end

-- Verify the five distinct initial critical polynomials by Bezout identities.

noncomputable section
namespace Orthant
open Polynomial

theorem bezout_separable (p a b : Polynomial K) (n : ℕ) (hn : n ≠ 0)
    (he : a*p+b*p.derivative = n) : p.Separable := by
  have hu : IsUnit (n : Polynomial K) := by
    rw [← map_natCast (Polynomial.C : K →+* Polynomial K)]
    exact IsUnit.map _ (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn))
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp hu
  exact ⟨u*a,u*b,by rw [mul_assoc, mul_assoc, ← mul_add, he, mul_comm, hu]⟩

theorem profile13 : Profile 1 2 2 1 X X := by
  have h : cpol 1 2 X = 1-X := by simp [cpol]; ring
  have hn : (1-X : Polynomial K).coeff 1 ≠ 0 := by simp [coeff_one]
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · rw [h]; apply bezout_separable _ 0 (-1) 1 (by decide); simp
  · rw [h]; exact le_natDegree_of_ne_zero hn
  · rw [h]; exact fun he => hn (by rw [he, coeff_zero])

theorem profile245 : Profile 0 1 1 2 (X^2+1) (X^2+1) := by
  have h : cpol 0 1 (X^2+1) = X^2-1 := by
    simp [cpol]; ring
  have hn : (X^2-1 : Polynomial K).coeff 2 ≠ 0 := by simp [coeff_one]
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · rw [h]
    apply bezout_separable _ (-2) X 2 (by decide)
    simp
    ring
  · rw [h]; exact le_natDegree_of_ne_zero hn
  · rw [h]; exact fun he => hn (by rw [he, coeff_zero])

theorem profileG1 : Profile 1 3 3 2 (X^2) X := by
  have h : cpol 1 3 (X^2) = 2*X-X^2 := by simp [cpol]; ring
  have hn : (2*X-X^2 : Polynomial K).coeff 2 ≠ 0 := by
    rw [coeff_sub, coeff_mul_X, coeff_X_pow]
    norm_num [coeff_one]
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · rw [h]
    apply bezout_separable _ 2 (1-X) 2 (by decide)
    simp
    ring
  · rw [h]; exact le_natDegree_of_ne_zero hn
  · intro he
    have hh := congrArg (Polynomial.eval (0:K)) he
    norm_num [cpol, eval_sub, eval_mul, eval_add] at hh

theorem profileG23 : Profile 0 1 2 3 (X^3+1) (X^3+1) := by
  have h : cpol 0 1 (X^3+1) = 2*X^3-1 := by simp [cpol, map_ofNat]; ring
  have hn : (2*X^3-1 : Polynomial K).coeff 3 ≠ 0 := by
    rw [coeff_sub, coeff_mul_X_pow]
    norm_num [coeff_one]
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · rw [h]
    apply bezout_separable _ (-3) X 3 (by decide)
    simp [map_ofNat]
    ring
  · rw [h]; exact le_natDegree_of_ne_zero hn
  · intro he
    have hh := congrArg (Polynomial.eval (0:K)) he
    norm_num [cpol, eval_sub, eval_mul, eval_add] at hh

theorem profileG4 : Profile 0 3 2 5 (X^5+X) (X^4+1) := by
  have h : cpol 0 3 (X^5+X) = 2*X^5-2*X := by simp [cpol, map_ofNat]; ring
  have hn : (2*X^5-2*X : Polynomial K).coeff 5 ≠ 0 := by
    rw [coeff_sub, coeff_mul_X_pow, coeff_mul_X]
    norm_num [coeff_one]
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · rw [h]
    apply bezout_separable _ (-25*X^3) (5*X^4-4) 8 (by decide)
    simp [map_ofNat]
    ring
  · rw [h]; exact le_natDegree_of_ne_zero hn
  · intro he
    have hh := congrArg (Polynomial.eval (0:K)) he
    norm_num [cpol, eval_sub, eval_mul, eval_add] at hh

end Orthant
end

-- The two forms of kernel certificates for a finite step set.

noncomputable section
namespace Orthant
open PowerSeries

abbrev Steps := Finset (ℤ × ℤ)

def kernel (T : Steps) (x y : R) :=
  ∑ d ∈ T, x^(1-d.1).toNat * y^(1-d.2).toNat

def tailTerm (T : Steps) (x y : R) :=
  ∑ d ∈ T, x^(-d.1).toNat * y^(-d.2).toNat

def Plain (T : Steps) : Prop :=
  (1,1) ∈ T ∧ (∀ d ∈ T, d.1 ≤ 1 ∧ d.2 ≤ 1) ∧
  ∃ i j : ℕ, i ≠ 0 ∧ j ≠ 0 ∧ ∃ a b : R,
    Pair a b ∧ Fixed a ∧ Fixed b ∧
    a*b = kernel T (S^i*(Z*a)) (S^j*(W*b))

def Offset (T : Steps) : Prop :=
  ∃ U : Steps, T = insert (1,0) (insert (0,1) U) ∧
    (∀ d ∈ U, d.1 ≤ 0 ∧ d.2 ≤ 0) ∧ ∃ a b : R,
      Pair a b ∧ Fixed a ∧ Fixed b ∧ Fixed (liftB (ev (-1) a)) ∧
      (1+Z)*a*b*(1-S*tailTerm U (S*((Z+1)*a)) (S*((W+1)*b))) = Z*a+b

theorem quotient_cross {a b c d x y : R} {m n : ℕ} (hc : constantCoeff c = 1)
    (hd : constantCoeff d = 1) (h : a*d*y^n = b*c*x^m) :
    (a*recip c)*y^n = (b*recip d)*x^m := by
  calc
    _ = (a*d*y^n)*(recip c*recip d) := by
      rw [show a*d*y^n*(recip c*recip d) = a*recip c*y^n*(d*recip d) by ring,
        mul_recip hd, mul_one]
    _ = _ := by
      rw [h, show b*c*x^m*(recip c*recip d) = b*recip d*x^m*(c*recip c) by ring,
        mul_recip hc, mul_one]

theorem pole_check {f : R} (k : K) (b : B) (p : Polynomial K)
    (hc : constantCoeff f = p.toLaurent) (hk : constantCoeff b = k) (h : p.eval k ≠ 0) :
    ev b f ≠ 0 := by
  intro e
  have he := ev_cc b p hc
  rw [e, map_zero, hk] at he
  exact h he.symm

theorem zprod (a b : R) : Z*a*(W*b) = a*b := by
  rw [mul_mul_mul_comm, ZW, one_mul]

theorem shifted_kernel {a b g : R} (h : (1+Z)*a*b*(1-S*g) = Z*a+b) :
    ((Z+1)*a)*((W+1)*b) = ((Z+1)*a) + ((W+1)*b) + S*((Z+1)*a)*((W+1)*b)*g := by
  have he : W+1 = W*(Z+1) := by rw [mul_add, WZ, mul_one, add_comm]
  rw [he]
  have hh : W*(Z+1)*(Z*a+b) = (Z+1)*a+W*(Z+1)*b := by
    rw [mul_add, show W*(Z+1)*(Z*a) = W*Z*((Z+1)*a) by ring, WZ, one_mul]
  rw [← hh]
  linear_combination W*(Z+1)*h

end Orthant
end

-- Concrete identities. Each follows by multiplying out one multiple
-- of the model kernel. G1 uses the transposed step set.

noncomputable section
namespace Orthant
open PowerSeries

def K1 : Steps := {(-2,-1), (-1,-2), (0,1), (1,0)}

set_option maxHeartbeats 3000000 in
theorem identityK1 (x y : R)
    (hk : x*y = x+y+S*x*y*(S^3*x*y^2 + S^3*x^2*y)) :
    (0 - 1 + x + S^4*x^4)*(1)*y^2 = (0 - 1 + y + S^4*y^4)*(1)*x^2 := by
  linear_combination (y - x) * hk

set_option maxHeartbeats 700000 in
theorem frameK1 : Offset K1 := by
  let H := fun (x y : R) => S^3*x*y^2 + S^3*x^2*y
  let F := fun (u : R) => 0 - 1 + u + S^4*u^4
  let G := fun (u : R) => 0 - 1 + u + S^4*u^4
  have hf (u : R) (hu : Pos u) : InVar u (F u) := by
    have v := iv_var hu
    exact ((((iv_zero u).sub (iv_one u)).add v).add (((iv_S u).pow 4).mul (v.pow 4)))
  have hg (u : R) (hu : Pos u) : InVar u (G u) := by
    have v := iv_var hu
    exact ((((iv_zero u).sub (iv_one u)).add v).add (((iv_S u).pow 4).mul (v.pow 4)))
  have hgr (u : R) : rev (G u) = G (rev u) := by
    simp [G]
  have hreg : Regular (fun a b => H ((Z+1)*a) ((W+1)*b)) := by
    intro l a b c d h1 h2
    have hs := EqN.refl (n:=l) S
    have hx1 := (EqN.refl (Z+1)).mul h1
    have hy1 := (EqN.refl (W+1)).mul h2
    exact ((((hs.pow 3).mul hx1).mul (hy1.pow 2)).add (((hs.pow 3).mul (hx1.pow 2)).mul hy1))
  obtain ⟨a,b,hab,ht,hk⟩ := pair_shift _ hreg
  let x := ((Z+1)*a)
  let y := ((W+1)*b)
  have hxy : x*y=x+y+S*x*y*H x y := shifted_kernel hk
  have hx : Pos x := (pos_Z.add pos_one).mul hab.pa
  have hy : Pos (rev y) := ((neg_W.add neg_one).mul hab.nb).rev
  have hff : InVar ((Z+(1:ℕ))*a) (F x) := by simpa only [Nat.cast_one] using hf x hx
  have hgg : InVar ((Z+(1:ℕ))*rev b) (rev (G y)) := by
    rw [hgr]; simpa only [y,map_mul,map_add,rev_W,map_one,Nat.cast_one] using hg (rev y) hy
  have hc : F x * y^2 = G y * x^2 := by
    simpa only [mul_one] using identityK1 x y hxy
  have hp : constantCoeff (F x) = Polynomial.toLaurent (Polynomial.X : Polynomial K) := by
    simp [F,x,hab.ca]
  have hq : constantCoeff (rev (G y)) = Polynomial.toLaurent (Polynomial.X : Polynomial K) := by
    rw [hgr]
    simp [G,y,rev_cc hab.cb]
  have hn : ev (-((1:ℕ):B)) (F x) ≠ 0 := by
    apply pole_check (-(1:K)) _ _ hp
    · simp
    · norm_num [Polynomial.eval_add, Polynomial.eval_pow]
  have hcross : F x*b^2 = Z^2*G y*a^2 := shifted_cross hc
  obtain ⟨fa,fb,fn⟩ := charts profile13 hab (Or.inr ⟨rfl,ht⟩) hff hgg hcross hp hq hn
  let U : Steps := {(-2,-1), (-1,-2)}
  refine ⟨U,by decide,by decide,a,b,hab,fa,fb,?_,?_⟩
  · simpa only [Nat.cast_one] using fn
  · have hu : tailTerm U (S*x) (S*y) = H x y := by
      norm_num [tailTerm, U, H, Finset.sum_insert]; norm_num [show Int.toNat 2 = 2 by rfl, show Int.toNat 3 = 3 by rfl]; ring
    change (1+Z)*a*b*(1-S*tailTerm U (S*x) (S*y)) = Z*a+b
    rw [hu]
    exact hk

end Orthant
end

noncomputable section
namespace Orthant
open PowerSeries

def K2 : Steps := {(-2,0), (-1,-1), (0,-2), (1,1)}

set_option maxHeartbeats 3000000 in
theorem identityK2 (x y : R)
    (hk : x*y = 1+S*(S^3*x*y^3 + S^3*x^2*y^2 + S^3*x^3*y)) :
    (1 + x^2 - S^4*x^4)*(1)*y^1 = (1 + y^2 - S^4*y^4)*(1)*x^1 := by
  linear_combination (- y + x) * hk

set_option maxHeartbeats 700000 in
theorem frameK2 : Plain K2 := by
  let H := fun (x y : R) => S^3*x*y^3 + S^3*x^2*y^2 + S^3*x^3*y
  let F := fun (u : R) => 1 + u^2 - S^4*u^4
  let G := fun (u : R) => 1 + u^2 - S^4*u^4
  have hf (u : R) (hu : Pos u) : InVar u (F u) := by
    have v := iv_var hu
    exact (((iv_one u).add (v.pow 2)).sub (((iv_S u).pow 4).mul (v.pow 4)))
  have hg (u : R) (hu : Pos u) : InVar u (G u) := by
    have v := iv_var hu
    exact (((iv_one u).add (v.pow 2)).sub (((iv_S u).pow 4).mul (v.pow 4)))
  have hgr (u : R) : rev (G u) = G (rev u) := by
    simp [G]
  have hreg : Regular (fun a b => H (Z*a) (W*b)) := by
    intro l a b c d h1 h2
    have hs := EqN.refl (n:=l) S
    have hx1 := (EqN.refl (Z)).mul h1
    have hy1 := (EqN.refl (W)).mul h2
    exact (((((hs.pow 3).mul hx1).mul (hy1.pow 3)).add (((hs.pow 3).mul (hx1.pow 2)).mul (hy1.pow 2))).add (((hs.pow 3).mul (hx1.pow 3)).mul hy1))
  obtain ⟨a,b,hab,hk⟩ := pair_solve _ hreg
  let x := (Z*a)
  let y := (W*b)
  have hxy : x*y=1+S*H x y := (zprod a b).trans hk
  have hx : Pos x := pos_Z.mul hab.pa
  have hy : Pos (rev y) := (neg_W.mul hab.nb).rev
  have hff : InVar ((Z+(0:ℕ))*a) (F x) := by simpa only [Nat.cast_zero, add_zero] using hf x hx
  have hgg : InVar ((Z+(0:ℕ))*rev b) (rev (G y)) := by
    rw [hgr]; simpa only [y,map_mul,rev_W,Nat.cast_zero,add_zero] using hg (rev y) hy
  have hc : F x * y^1 = G y * x^1 := by
    simpa only [mul_one] using identityK2 x y hxy
  have hp : constantCoeff (F x) = Polynomial.toLaurent (Polynomial.X^2+1 : Polynomial K) := by
    simp [F,x,hab.ca]; ring
  have hq : constantCoeff (rev (G y)) = Polynomial.toLaurent (Polynomial.X^2+1 : Polynomial K) := by
    rw [hgr]
    simp [G,y,rev_cc hab.cb]; ring
  have hn : ev (-((0:ℕ):B)) (F x) ≠ 0 := by
    apply pole_check (-(0:K)) _ _ hp
    · simp
    · norm_num [Polynomial.eval_add, Polynomial.eval_pow]
  have hcross : F x*b^1 = Z^(1+1:ℕ)*G y*a^1 := standard_cross hc
  obtain ⟨fa,fb,_⟩ := charts profile245 hab (Or.inl rfl) hff hgg hcross hp hq hn
  refine ⟨by decide,by decide,1,1,by decide,by decide,a,b,hab,fa,fb,?_⟩
  change a*b = kernel K2 (S^1*x) (S^1*y)
  rw [hk]
  change 1+S*H x y = kernel K2 (S^1*x) (S^1*y)
  norm_num [K2, kernel, H, Finset.sum_insert]; norm_num [show Int.toNat 2 = 2 by rfl, show Int.toNat 3 = 3 by rfl]; ring

end Orthant
end

noncomputable section
namespace Orthant
open PowerSeries

def K3 : Steps := {(-2,-1), (-1,-2), (-1,-1), (0,1), (1,0)}

set_option maxHeartbeats 3000000 in
theorem identityK3 (x y : R)
    (hk : x*y = x+y+S*x*y*(S^2*x*y + S^3*x*y^2 + S^3*x^2*y)) :
    (0 - 1 + x + S^3*x^3 + S^4*x^4)*(1)*y^2 = (0 - 1 + y + S^3*y^3 + S^4*y^4)*(1)*x^2 := by
  linear_combination (y - x) * hk

set_option maxHeartbeats 700000 in
theorem frameK3 : Offset K3 := by
  let H := fun (x y : R) => S^2*x*y + S^3*x*y^2 + S^3*x^2*y
  let F := fun (u : R) => 0 - 1 + u + S^3*u^3 + S^4*u^4
  let G := fun (u : R) => 0 - 1 + u + S^3*u^3 + S^4*u^4
  have hf (u : R) (hu : Pos u) : InVar u (F u) := by
    have v := iv_var hu
    exact (((((iv_zero u).sub (iv_one u)).add v).add (((iv_S u).pow 3).mul (v.pow 3))).add (((iv_S u).pow 4).mul (v.pow 4)))
  have hg (u : R) (hu : Pos u) : InVar u (G u) := by
    have v := iv_var hu
    exact (((((iv_zero u).sub (iv_one u)).add v).add (((iv_S u).pow 3).mul (v.pow 3))).add (((iv_S u).pow 4).mul (v.pow 4)))
  have hgr (u : R) : rev (G u) = G (rev u) := by
    simp [G]
  have hreg : Regular (fun a b => H ((Z+1)*a) ((W+1)*b)) := by
    intro l a b c d h1 h2
    have hs := EqN.refl (n:=l) S
    have hx1 := (EqN.refl (Z+1)).mul h1
    have hy1 := (EqN.refl (W+1)).mul h2
    exact (((((hs.pow 2).mul hx1).mul hy1).add (((hs.pow 3).mul hx1).mul (hy1.pow 2))).add (((hs.pow 3).mul (hx1.pow 2)).mul hy1))
  obtain ⟨a,b,hab,ht,hk⟩ := pair_shift _ hreg
  let x := ((Z+1)*a)
  let y := ((W+1)*b)
  have hxy : x*y=x+y+S*x*y*H x y := shifted_kernel hk
  have hx : Pos x := (pos_Z.add pos_one).mul hab.pa
  have hy : Pos (rev y) := ((neg_W.add neg_one).mul hab.nb).rev
  have hff : InVar ((Z+(1:ℕ))*a) (F x) := by simpa only [Nat.cast_one] using hf x hx
  have hgg : InVar ((Z+(1:ℕ))*rev b) (rev (G y)) := by
    rw [hgr]; simpa only [y,map_mul,map_add,rev_W,map_one,Nat.cast_one] using hg (rev y) hy
  have hc : F x * y^2 = G y * x^2 := by
    simpa only [mul_one] using identityK3 x y hxy
  have hp : constantCoeff (F x) = Polynomial.toLaurent (Polynomial.X : Polynomial K) := by
    simp [F,x,hab.ca]
  have hq : constantCoeff (rev (G y)) = Polynomial.toLaurent (Polynomial.X : Polynomial K) := by
    rw [hgr]
    simp [G,y,rev_cc hab.cb]
  have hn : ev (-((1:ℕ):B)) (F x) ≠ 0 := by
    apply pole_check (-(1:K)) _ _ hp
    · simp
    · norm_num [Polynomial.eval_add, Polynomial.eval_pow]
  have hcross : F x*b^2 = Z^2*G y*a^2 := shifted_cross hc
  obtain ⟨fa,fb,fn⟩ := charts profile13 hab (Or.inr ⟨rfl,ht⟩) hff hgg hcross hp hq hn
  let U : Steps := {(-2,-1), (-1,-2), (-1,-1)}
  refine ⟨U,by decide,by decide,a,b,hab,fa,fb,?_,?_⟩
  · simpa only [Nat.cast_one] using fn
  · have hu : tailTerm U (S*x) (S*y) = H x y := by
      norm_num [tailTerm, U, H, Finset.sum_insert]; norm_num [show Int.toNat 2 = 2 by rfl, show Int.toNat 3 = 3 by rfl]; ring
    change (1+Z)*a*b*(1-S*tailTerm U (S*x) (S*y)) = Z*a+b
    rw [hu]
    exact hk

end Orthant
end

noncomputable section
namespace Orthant
open PowerSeries

def K4 : Steps := {(-2,0), (-1,-1), (-1,0), (0,-2), (0,-1), (1,1)}

set_option maxHeartbeats 3000000 in
theorem identityK4 (x y : R)
    (hk : x*y = 1+S*(S^2*x*y^2 + S^2*x^2*y + S^3*x*y^3 + S^3*x^2*y^2 + S^3*x^3*y)) :
    (1 + x^2 - S^3*x^3 - S^4*x^4)*(1)*y^1 = (1 + y^2 - S^3*y^3 - S^4*y^4)*(1)*x^1 := by
  linear_combination (- y + x) * hk

set_option maxHeartbeats 700000 in
theorem frameK4 : Plain K4 := by
  let H := fun (x y : R) => S^2*x*y^2 + S^2*x^2*y + S^3*x*y^3 + S^3*x^2*y^2 + S^3*x^3*y
  let F := fun (u : R) => 1 + u^2 - S^3*u^3 - S^4*u^4
  let G := fun (u : R) => 1 + u^2 - S^3*u^3 - S^4*u^4
  have hf (u : R) (hu : Pos u) : InVar u (F u) := by
    have v := iv_var hu
    exact ((((iv_one u).add (v.pow 2)).sub (((iv_S u).pow 3).mul (v.pow 3))).sub (((iv_S u).pow 4).mul (v.pow 4)))
  have hg (u : R) (hu : Pos u) : InVar u (G u) := by
    have v := iv_var hu
    exact ((((iv_one u).add (v.pow 2)).sub (((iv_S u).pow 3).mul (v.pow 3))).sub (((iv_S u).pow 4).mul (v.pow 4)))
  have hgr (u : R) : rev (G u) = G (rev u) := by
    simp [G]
  have hreg : Regular (fun a b => H (Z*a) (W*b)) := by
    intro l a b c d h1 h2
    have hs := EqN.refl (n:=l) S
    have hx1 := (EqN.refl (Z)).mul h1
    have hy1 := (EqN.refl (W)).mul h2
    exact (((((((hs.pow 2).mul hx1).mul (hy1.pow 2)).add (((hs.pow 2).mul (hx1.pow 2)).mul hy1)).add (((hs.pow 3).mul hx1).mul (hy1.pow 3))).add (((hs.pow 3).mul (hx1.pow 2)).mul (hy1.pow 2))).add (((hs.pow 3).mul (hx1.pow 3)).mul hy1))
  obtain ⟨a,b,hab,hk⟩ := pair_solve _ hreg
  let x := (Z*a)
  let y := (W*b)
  have hxy : x*y=1+S*H x y := (zprod a b).trans hk
  have hx : Pos x := pos_Z.mul hab.pa
  have hy : Pos (rev y) := (neg_W.mul hab.nb).rev
  have hff : InVar ((Z+(0:ℕ))*a) (F x) := by simpa only [Nat.cast_zero, add_zero] using hf x hx
  have hgg : InVar ((Z+(0:ℕ))*rev b) (rev (G y)) := by
    rw [hgr]; simpa only [y,map_mul,rev_W,Nat.cast_zero,add_zero] using hg (rev y) hy
  have hc : F x * y^1 = G y * x^1 := by
    simpa only [mul_one] using identityK4 x y hxy
  have hp : constantCoeff (F x) = Polynomial.toLaurent (Polynomial.X^2+1 : Polynomial K) := by
    simp [F,x,hab.ca]; ring
  have hq : constantCoeff (rev (G y)) = Polynomial.toLaurent (Polynomial.X^2+1 : Polynomial K) := by
    rw [hgr]
    simp [G,y,rev_cc hab.cb]; ring
  have hn : ev (-((0:ℕ):B)) (F x) ≠ 0 := by
    apply pole_check (-(0:K)) _ _ hp
    · simp
    · norm_num [Polynomial.eval_add, Polynomial.eval_pow]
  have hcross : F x*b^1 = Z^(1+1:ℕ)*G y*a^1 := standard_cross hc
  obtain ⟨fa,fb,_⟩ := charts profile245 hab (Or.inl rfl) hff hgg hcross hp hq hn
  refine ⟨by decide,by decide,1,1,by decide,by decide,a,b,hab,fa,fb,?_⟩
  change a*b = kernel K4 (S^1*x) (S^1*y)
  rw [hk]
  change 1+S*H x y = kernel K4 (S^1*x) (S^1*y)
  norm_num [K4, kernel, H, Finset.sum_insert]; norm_num [show Int.toNat 2 = 2 by rfl, show Int.toNat 3 = 3 by rfl]; ring

end Orthant
end

noncomputable section
namespace Orthant
open PowerSeries

def K5 : Steps := {(-2,-1), (-2,0), (-1,-2), (-1,-1), (0,-2), (0,1), (1,0), (1,1)}

set_option maxHeartbeats 3000000 in
theorem identityK5 (x y : R)
    (hk : x*y = 1+S*(y + x + S^3*x*y^3 + S^3*x^2*y^2 + S^3*x^3*y + S^4*x^2*y^3 + S^4*x^3*y^2)) :
    (1 + x^2 - S^4*x^4)*(1 + S*y)*y^1 = (1 + y^2 - S^4*y^4)*(1 + S*x)*x^1 := by
  linear_combination (- y + x) * hk

set_option maxHeartbeats 700000 in
theorem frameK5 : Plain K5 := by
  let H := fun (x y : R) => y + x + S^3*x*y^3 + S^3*x^2*y^2 + S^3*x^3*y + S^4*x^2*y^3 + S^4*x^3*y^2
  let F := fun (u : R) => (1 + u^2 - S^4*u^4) * recip (1 + S*u)
  let G := fun (u : R) => (1 + u^2 - S^4*u^4) * recip (1 + S*u)
  have hf (u : R) (hu : Pos u) : InVar u (F u) := by
    have v := iv_var hu
    exact ((((iv_one u).add (v.pow 2)).sub (((iv_S u).pow 4).mul (v.pow 4))).mul (((iv_one u).add ((iv_S u).mul v)).recip (by simp)))
  have hg (u : R) (hu : Pos u) : InVar u (G u) := by
    have v := iv_var hu
    exact ((((iv_one u).add (v.pow 2)).sub (((iv_S u).pow 4).mul (v.pow 4))).mul (((iv_one u).add ((iv_S u).mul v)).recip (by simp)))
  have hgr (u : R) : rev (G u) = G (rev u) := by
    have hd : constantCoeff (1 + S*u) = 1 := by simp
    simp only [G, map_add, map_sub, map_mul, map_pow, rev_S, map_one, rev_recip hd]
  have hreg : Regular (fun a b => H (Z*a) (W*b)) := by
    intro l a b c d h1 h2
    have hs := EqN.refl (n:=l) S
    have hx1 := (EqN.refl (Z)).mul h1
    have hy1 := (EqN.refl (W)).mul h2
    exact ((((((hy1.add hx1).add (((hs.pow 3).mul hx1).mul (hy1.pow 3))).add (((hs.pow 3).mul (hx1.pow 2)).mul (hy1.pow 2))).add (((hs.pow 3).mul (hx1.pow 3)).mul hy1)).add (((hs.pow 4).mul (hx1.pow 2)).mul (hy1.pow 3))).add (((hs.pow 4).mul (hx1.pow 3)).mul (hy1.pow 2)))
  obtain ⟨a,b,hab,hk⟩ := pair_solve _ hreg
  let x := (Z*a)
  let y := (W*b)
  have hxy : x*y=1+S*H x y := (zprod a b).trans hk
  have hx : Pos x := pos_Z.mul hab.pa
  have hy : Pos (rev y) := (neg_W.mul hab.nb).rev
  have hff : InVar ((Z+(0:ℕ))*a) (F x) := by simpa only [Nat.cast_zero, add_zero] using hf x hx
  have hgg : InVar ((Z+(0:ℕ))*rev b) (rev (G y)) := by
    rw [hgr]; simpa only [y,map_mul,rev_W,Nat.cast_zero,add_zero] using hg (rev y) hy
  have hc : F x * y^1 = G y * x^1 := by
    have hc1 : constantCoeff (1 + S*x : R) = 1 := by simp
    have hc2 : constantCoeff (1 + S*y : R) = 1 := by simp
    have h1 : recip (1 : R) = 1 := recip_unique (by simp) (by simp)
    simpa only [h1,mul_one] using quotient_cross hc1 hc2 (identityK5 x y hxy)
  have hp : constantCoeff (F x) = Polynomial.toLaurent (Polynomial.X^2+1 : Polynomial K) := by
    simp [F,x,hab.ca]; ring
  have hq : constantCoeff (rev (G y)) = Polynomial.toLaurent (Polynomial.X^2+1 : Polynomial K) := by
    rw [hgr]
    simp [G,y,rev_cc hab.cb]; ring
  have hn : ev (-((0:ℕ):B)) (F x) ≠ 0 := by
    apply pole_check (-(0:K)) _ _ hp
    · simp
    · norm_num [Polynomial.eval_add, Polynomial.eval_pow]
  have hcross : F x*b^1 = Z^(1+1:ℕ)*G y*a^1 := standard_cross hc
  obtain ⟨fa,fb,_⟩ := charts profile245 hab (Or.inl rfl) hff hgg hcross hp hq hn
  refine ⟨by decide,by decide,1,1,by decide,by decide,a,b,hab,fa,fb,?_⟩
  change a*b = kernel K5 (S^1*x) (S^1*y)
  rw [hk]
  change 1+S*H x y = kernel K5 (S^1*x) (S^1*y)
  norm_num [K5, kernel, H, Finset.sum_insert]; norm_num [show Int.toNat 2 = 2 by rfl, show Int.toNat 3 = 3 by rfl]; ring

end Orthant
end

noncomputable section
namespace Orthant
open PowerSeries

def G1 : Steps := {(-2,-1), (-1,0), (0,1), (1,0)}
def G1turn : Steps := {(-1,-2), (0,-1), (1,0), (0,1)}

set_option maxHeartbeats 3000000 in
theorem identityG1 (x y : R)
    (hk : x*y = x+y+S*x*y*(S*y + S^3*x*y^2)) :
    (1 - 2*x + x^2 - 2*S^2*x^2 + S^4*x^4)*(1)*y^3 = (0 - 1 + y - S^2*y^2 + S^4*y^4 + S^4*y^5 + S^6*y^6)*(1)*x^3 := by
  linear_combination (- y^2 + x*y - x^2 + x*y^2 + S^2*x*y^3) * hk

set_option maxHeartbeats 700000 in
theorem frameG1 : Offset G1turn := by
  let H := fun (x y : R) => S*y + S^3*x*y^2
  let F := fun (u : R) => 1 - 2*u + u^2 - 2*S^2*u^2 + S^4*u^4
  let G := fun (u : R) => 0 - 1 + u - S^2*u^2 + S^4*u^4 + S^4*u^5 + S^6*u^6
  have hf (u : R) (hu : Pos u) : InVar u (F u) := by
    have v := iv_var hu
    exact (((((iv_one u).sub ((iv_nat u 2).mul v)).add (v.pow 2)).sub (((iv_nat u 2).mul ((iv_S u).pow 2)).mul (v.pow 2))).add (((iv_S u).pow 4).mul (v.pow 4)))
  have hg (u : R) (hu : Pos u) : InVar u (G u) := by
    have v := iv_var hu
    exact (((((((iv_zero u).sub (iv_one u)).add v).sub (((iv_S u).pow 2).mul (v.pow 2))).add (((iv_S u).pow 4).mul (v.pow 4))).add (((iv_S u).pow 4).mul (v.pow 5))).add (((iv_S u).pow 6).mul (v.pow 6)))
  have hgr (u : R) : rev (G u) = G (rev u) := by
    simp [G]
  have hreg : Regular (fun a b => H ((Z+1)*a) ((W+1)*b)) := by
    intro l a b c d h1 h2
    have hs := EqN.refl (n:=l) S
    have hx1 := (EqN.refl (Z+1)).mul h1
    have hy1 := (EqN.refl (W+1)).mul h2
    exact ((hs.mul hy1).add (((hs.pow 3).mul hx1).mul (hy1.pow 2)))
  obtain ⟨a,b,hab,ht,hk⟩ := pair_shift _ hreg
  let x := ((Z+1)*a)
  let y := ((W+1)*b)
  have hxy : x*y=x+y+S*x*y*H x y := shifted_kernel hk
  have hx : Pos x := (pos_Z.add pos_one).mul hab.pa
  have hy : Pos (rev y) := ((neg_W.add neg_one).mul hab.nb).rev
  have hff : InVar ((Z+(1:ℕ))*a) (F x) := by simpa only [Nat.cast_one] using hf x hx
  have hgg : InVar ((Z+(1:ℕ))*rev b) (rev (G y)) := by
    rw [hgr]; simpa only [y,map_mul,map_add,rev_W,map_one,Nat.cast_one] using hg (rev y) hy
  have hc : F x * y^3 = G y * x^3 := by
    simpa only [mul_one] using identityG1 x y hxy
  have hp : constantCoeff (F x) = Polynomial.toLaurent (Polynomial.X^2 : Polynomial K) := by
    simp [F,x,hab.ca, map_ofNat]; ring_nf
    rw [pow_two, ← LaurentPolynomial.T_add]; rfl
  have hq : constantCoeff (rev (G y)) = Polynomial.toLaurent (Polynomial.X : Polynomial K) := by
    rw [hgr]
    simp [G,y,rev_cc hab.cb]
  have hn : ev (-((1:ℕ):B)) (F x) ≠ 0 := by
    apply pole_check (-(1:K)) _ _ hp
    · simp
    · norm_num [Polynomial.eval_add, Polynomial.eval_pow]
  have hcross : F x*b^3 = Z^3*G y*a^3 := shifted_cross hc
  obtain ⟨fa,fb,fn⟩ := charts profileG1 hab (Or.inr ⟨rfl,ht⟩) hff hgg hcross hp hq hn
  let U : Steps := {(-1,-2), (0,-1)}
  refine ⟨U,by decide,by decide,a,b,hab,fa,fb,?_,?_⟩
  · simpa only [Nat.cast_one] using fn
  · have hu : tailTerm U (S*x) (S*y) = H x y := by
      norm_num [tailTerm, U, H, Finset.sum_insert]; norm_num [show Int.toNat 2 = 2 by rfl, show Int.toNat 3 = 3 by rfl]; ring
    change (1+Z)*a*b*(1-S*tailTerm U (S*x) (S*y)) = Z*a+b
    rw [hu]
    exact hk

end Orthant
end

noncomputable section
namespace Orthant
open PowerSeries

def G2 : Steps := {(-2,-1), (-1,1), (0,-1), (1,1)}

set_option maxHeartbeats 3000000 in
theorem identityG2 (x y : R)
    (hk : x*y = 1+S*(S^3*x^2 + S^3*x*y^2 + S^7*x^3*y^2)) :
    (1 + x^3 + S^4*x^2 - S^8*x^4 - S^12*x^6)*(1)*y^2 = (1 + y^3 - S^4*y^4)*(1 + 2*S^4*x^2 + S^8*x^4)*x^1 := by
  linear_combination (x - y^2 + x^2*y + S^4*x^3 - S^4*x^2*y^2) * hk

set_option maxHeartbeats 700000 in
theorem frameG2 : Plain G2 := by
  let H := fun (x y : R) => S^3*x^2 + S^3*x*y^2 + S^7*x^3*y^2
  let F := fun (u : R) => (1 + u^3 + S^4*u^2 - S^8*u^4 - S^12*u^6) * recip (1 + 2*S^4*u^2 + S^8*u^4)
  let G := fun (u : R) => 1 + u^3 - S^4*u^4
  have hf (u : R) (hu : Pos u) : InVar u (F u) := by
    have v := iv_var hu
    exact ((((((iv_one u).add (v.pow 3)).add (((iv_S u).pow 4).mul (v.pow 2))).sub (((iv_S u).pow 8).mul (v.pow 4))).sub (((iv_S u).pow 12).mul (v.pow 6))).mul ((((iv_one u).add (((iv_nat u 2).mul ((iv_S u).pow 4)).mul (v.pow 2))).add (((iv_S u).pow 8).mul (v.pow 4))).recip (by simp)))
  have hg (u : R) (hu : Pos u) : InVar u (G u) := by
    have v := iv_var hu
    exact (((iv_one u).add (v.pow 3)).sub (((iv_S u).pow 4).mul (v.pow 4)))
  have hgr (u : R) : rev (G u) = G (rev u) := by
    simp [G]
  have hreg : Regular (fun a b => H (Z*a) (W*b)) := by
    intro l a b c d h1 h2
    have hs := EqN.refl (n:=l) S
    have hx1 := (EqN.refl (Z)).mul h1
    have hy1 := (EqN.refl (W)).mul h2
    exact ((((hs.pow 3).mul (hx1.pow 2)).add (((hs.pow 3).mul hx1).mul (hy1.pow 2))).add (((hs.pow 7).mul (hx1.pow 3)).mul (hy1.pow 2)))
  obtain ⟨a,b,hab,hk⟩ := pair_solve _ hreg
  let x := (Z*a)
  let y := (W*b)
  have hxy : x*y=1+S*H x y := (zprod a b).trans hk
  have hx : Pos x := pos_Z.mul hab.pa
  have hy : Pos (rev y) := (neg_W.mul hab.nb).rev
  have hff : InVar ((Z+(0:ℕ))*a) (F x) := by simpa only [Nat.cast_zero, add_zero] using hf x hx
  have hgg : InVar ((Z+(0:ℕ))*rev b) (rev (G y)) := by
    rw [hgr]; simpa only [y,map_mul,rev_W,Nat.cast_zero,add_zero] using hg (rev y) hy
  have hc : F x * y^2 = G y * x^1 := by
    have hc1 : constantCoeff (1 + 2*S^4*x^2 + S^8*x^4 : R) = 1 := by simp
    have hc2 : constantCoeff (1 : R) = 1 := by simp
    have h1 : recip (1 : R) = 1 := recip_unique (by simp) (by simp)
    simpa only [h1,mul_one] using quotient_cross hc1 hc2 (identityG2 x y hxy)
  have hp : constantCoeff (F x) = Polynomial.toLaurent (Polynomial.X^3+1 : Polynomial K) := by
    simp [F,x,hab.ca]; ring
  have hq : constantCoeff (rev (G y)) = Polynomial.toLaurent (Polynomial.X^3+1 : Polynomial K) := by
    rw [hgr]
    simp [G,y,rev_cc hab.cb]; ring
  have hn : ev (-((0:ℕ):B)) (F x) ≠ 0 := by
    apply pole_check (-(0:K)) _ _ hp
    · simp
    · norm_num [Polynomial.eval_add, Polynomial.eval_pow]
  have hcross : F x*b^2 = Z^(1+2:ℕ)*G y*a^1 := standard_cross hc
  obtain ⟨fa,fb,_⟩ := charts profileG23 hab (Or.inl rfl) hff hgg hcross hp hq hn
  refine ⟨by decide,by decide,2,1,by decide,by decide,a,b,hab,fa,fb,?_⟩
  change a*b = kernel G2 (S^2*x) (S^1*y)
  rw [hk]
  change 1+S*H x y = kernel G2 (S^2*x) (S^1*y)
  norm_num [G2, kernel, H, Finset.sum_insert]; norm_num [show Int.toNat 2 = 2 by rfl, show Int.toNat 3 = 3 by rfl]; ring

end Orthant
end

noncomputable section
namespace Orthant
open PowerSeries

def G3 : Steps := {(-2,-1), (-1,0), (-1,1), (0,-1), (1,1)}

set_option maxHeartbeats 3000000 in
theorem identityG3 (x y : R)
    (hk : x*y = 1+S*(S^3*x^2 + S^3*x*y^2 + S^4*x^2*y + S^7*x^3*y^2)) :
    (1 + x^3 + S*x^2 + S^4*x^2 - S^5*x^4 - S^6*x^3 - S^8*x^4 - S^12*x^6)*(1)*y^2 = (1 + S*y + y^3 - S^4*y^4)*(1 + 2*S^4*x^2 + S^8*x^4)*x^1 := by
  linear_combination (x - y^2 + x^2*y + S*x*y + S^4*x^3 - S^4*x^2*y^2) * hk

set_option maxHeartbeats 700000 in
theorem frameG3 : Plain G3 := by
  let H := fun (x y : R) => S^3*x^2 + S^3*x*y^2 + S^4*x^2*y + S^7*x^3*y^2
  let F := fun (u : R) => (1 + u^3 + S*u^2 + S^4*u^2 - S^5*u^4 - S^6*u^3 - S^8*u^4 - S^12*u^6) * recip (1 + 2*S^4*u^2 + S^8*u^4)
  let G := fun (u : R) => 1 + S*u + u^3 - S^4*u^4
  have hf (u : R) (hu : Pos u) : InVar u (F u) := by
    have v := iv_var hu
    exact (((((((((iv_one u).add (v.pow 3)).add ((iv_S u).mul (v.pow 2))).add (((iv_S u).pow 4).mul (v.pow 2))).sub (((iv_S u).pow 5).mul (v.pow 4))).sub (((iv_S u).pow 6).mul (v.pow 3))).sub (((iv_S u).pow 8).mul (v.pow 4))).sub (((iv_S u).pow 12).mul (v.pow 6))).mul ((((iv_one u).add (((iv_nat u 2).mul ((iv_S u).pow 4)).mul (v.pow 2))).add (((iv_S u).pow 8).mul (v.pow 4))).recip (by simp)))
  have hg (u : R) (hu : Pos u) : InVar u (G u) := by
    have v := iv_var hu
    exact ((((iv_one u).add ((iv_S u).mul v)).add (v.pow 3)).sub (((iv_S u).pow 4).mul (v.pow 4)))
  have hgr (u : R) : rev (G u) = G (rev u) := by
    simp [G]
  have hreg : Regular (fun a b => H (Z*a) (W*b)) := by
    intro l a b c d h1 h2
    have hs := EqN.refl (n:=l) S
    have hx1 := (EqN.refl (Z)).mul h1
    have hy1 := (EqN.refl (W)).mul h2
    exact (((((hs.pow 3).mul (hx1.pow 2)).add (((hs.pow 3).mul hx1).mul (hy1.pow 2))).add (((hs.pow 4).mul (hx1.pow 2)).mul hy1)).add (((hs.pow 7).mul (hx1.pow 3)).mul (hy1.pow 2)))
  obtain ⟨a,b,hab,hk⟩ := pair_solve _ hreg
  let x := (Z*a)
  let y := (W*b)
  have hxy : x*y=1+S*H x y := (zprod a b).trans hk
  have hx : Pos x := pos_Z.mul hab.pa
  have hy : Pos (rev y) := (neg_W.mul hab.nb).rev
  have hff : InVar ((Z+(0:ℕ))*a) (F x) := by simpa only [Nat.cast_zero, add_zero] using hf x hx
  have hgg : InVar ((Z+(0:ℕ))*rev b) (rev (G y)) := by
    rw [hgr]; simpa only [y,map_mul,rev_W,Nat.cast_zero,add_zero] using hg (rev y) hy
  have hc : F x * y^2 = G y * x^1 := by
    have hc1 : constantCoeff (1 + 2*S^4*x^2 + S^8*x^4 : R) = 1 := by simp
    have hc2 : constantCoeff (1 : R) = 1 := by simp
    have h1 : recip (1 : R) = 1 := recip_unique (by simp) (by simp)
    simpa only [h1,mul_one] using quotient_cross hc1 hc2 (identityG3 x y hxy)
  have hp : constantCoeff (F x) = Polynomial.toLaurent (Polynomial.X^3+1 : Polynomial K) := by
    simp [F,x,hab.ca]; ring
  have hq : constantCoeff (rev (G y)) = Polynomial.toLaurent (Polynomial.X^3+1 : Polynomial K) := by
    rw [hgr]
    simp [G,y,rev_cc hab.cb]; ring
  have hn : ev (-((0:ℕ):B)) (F x) ≠ 0 := by
    apply pole_check (-(0:K)) _ _ hp
    · simp
    · norm_num [Polynomial.eval_add, Polynomial.eval_pow]
  have hcross : F x*b^2 = Z^(1+2:ℕ)*G y*a^1 := standard_cross hc
  obtain ⟨fa,fb,_⟩ := charts profileG23 hab (Or.inl rfl) hff hgg hcross hp hq hn
  refine ⟨by decide,by decide,2,1,by decide,by decide,a,b,hab,fa,fb,?_⟩
  change a*b = kernel G3 (S^2*x) (S^1*y)
  rw [hk]
  change 1+S*H x y = kernel G3 (S^2*x) (S^1*y)
  norm_num [G3, kernel, H, Finset.sum_insert]; norm_num [show Int.toNat 2 = 2 by rfl, show Int.toNat 3 = 3 by rfl]; ring

end Orthant
end

noncomputable section
namespace Orthant
open PowerSeries

def G4 : Steps := {(-2,-1), (-2,0), (1,0), (1,1)}

set_option maxHeartbeats 3000000 in
theorem identityG4 (x y : R)
    (hk : x*y = 1+S*(S^2*y + S^5*x^3*y + S^8*x^3*y^2)) :
    (x - S^3 + x^5 + S^3*x^4 - 2*S^6*x^7 - 3*S^9*x^6 + S^12*x^9)*(1 + 3*S^3*y + 3*S^6*y^2 + S^9*y^3)*y^2 = (1 + y^4 + 6*S^3*y + 12*S^6*y^2 + 11*S^9*y^3 + 6*S^12*y^4 + 3*S^15*y^5 + S^18*y^6)*(1)*x^3 := by
  linear_combination (- x*y^2 + x^3 - x^2*y^3 + x^4*y + S^3*y^2 - S^3*x*y^3 + 5*S^3*x^3*y + 3*S^3*x^4*y^2 + 2*S^6*y^3 + 7*S^6*x^3*y^2 + 2*S^6*x^4*y^3 - S^6*x^6*y + S^9*y^4 + 3*S^9*x^3*y^3 - 2*S^9*x^6*y^2 - S^12*x^6*y^3) * hk

set_option maxHeartbeats 700000 in
theorem frameG4 : Plain G4 := by
  let H := fun (x y : R) => S^2*y + S^5*x^3*y + S^8*x^3*y^2
  let F := fun (u : R) => u - S^3 + u^5 + S^3*u^4 - 2*S^6*u^7 - 3*S^9*u^6 + S^12*u^9
  let G := fun (u : R) => (1 + u^4 + 6*S^3*u + 12*S^6*u^2 + 11*S^9*u^3 + 6*S^12*u^4 + 3*S^15*u^5 + S^18*u^6) * recip (1 + 3*S^3*u + 3*S^6*u^2 + S^9*u^3)
  have hf (u : R) (hu : Pos u) : InVar u (F u) := by
    have v := iv_var hu
    exact ((((((v.sub ((iv_S u).pow 3)).add (v.pow 5)).add (((iv_S u).pow 3).mul (v.pow 4))).sub (((iv_nat u 2).mul ((iv_S u).pow 6)).mul (v.pow 7))).sub (((iv_nat u 3).mul ((iv_S u).pow 9)).mul (v.pow 6))).add (((iv_S u).pow 12).mul (v.pow 9)))
  have hg (u : R) (hu : Pos u) : InVar u (G u) := by
    have v := iv_var hu
    exact (((((((((iv_one u).add (v.pow 4)).add (((iv_nat u 6).mul ((iv_S u).pow 3)).mul v)).add (((iv_nat u 12).mul ((iv_S u).pow 6)).mul (v.pow 2))).add (((iv_nat u 11).mul ((iv_S u).pow 9)).mul (v.pow 3))).add (((iv_nat u 6).mul ((iv_S u).pow 12)).mul (v.pow 4))).add (((iv_nat u 3).mul ((iv_S u).pow 15)).mul (v.pow 5))).add (((iv_S u).pow 18).mul (v.pow 6))).mul (((((iv_one u).add (((iv_nat u 3).mul ((iv_S u).pow 3)).mul v)).add (((iv_nat u 3).mul ((iv_S u).pow 6)).mul (v.pow 2))).add (((iv_S u).pow 9).mul (v.pow 3))).recip (by simp)))
  have hgr (u : R) : rev (G u) = G (rev u) := by
    have hd : constantCoeff (1 + 3*S^3*u + 3*S^6*u^2 + S^9*u^3) = 1 := by simp
    simp only [G, map_add, map_mul, map_pow, rev_S, map_one, map_ofNat, rev_recip hd]
  have hreg : Regular (fun a b => H (Z*a) (W*b)) := by
    intro l a b c d h1 h2
    have hs := EqN.refl (n:=l) S
    have hx1 := (EqN.refl (Z)).mul h1
    have hy1 := (EqN.refl (W)).mul h2
    exact ((((hs.pow 2).mul hy1).add (((hs.pow 5).mul (hx1.pow 3)).mul hy1)).add (((hs.pow 8).mul (hx1.pow 3)).mul (hy1.pow 2)))
  obtain ⟨a,b,hab,hk⟩ := pair_solve _ hreg
  let x := (Z*a)
  let y := (W*b)
  have hxy : x*y=1+S*H x y := (zprod a b).trans hk
  have hx : Pos x := pos_Z.mul hab.pa
  have hy : Pos (rev y) := (neg_W.mul hab.nb).rev
  have hff : InVar ((Z+(0:ℕ))*a) (F x) := by simpa only [Nat.cast_zero, add_zero] using hf x hx
  have hgg : InVar ((Z+(0:ℕ))*rev b) (rev (G y)) := by
    rw [hgr]; simpa only [y,map_mul,rev_W,Nat.cast_zero,add_zero] using hg (rev y) hy
  have hc : F x * y^2 = G y * x^3 := by
    have hc1 : constantCoeff (1 : R) = 1 := by simp
    have hc2 : constantCoeff (1 + 3*S^3*y + 3*S^6*y^2 + S^9*y^3 : R) = 1 := by simp
    have h1 : recip (1 : R) = 1 := recip_unique (by simp) (by simp)
    simpa only [h1,mul_one] using quotient_cross hc1 hc2 (identityG4 x y hxy)
  have hp : constantCoeff (F x) = Polynomial.toLaurent (Polynomial.X^5+Polynomial.X : Polynomial K) := by
    simp [F,x,hab.ca, map_ofNat]; ring
  have hq : constantCoeff (rev (G y)) = Polynomial.toLaurent (Polynomial.X^4+1 : Polynomial K) := by
    rw [hgr]
    simp [G,y,rev_cc hab.cb, map_ofNat]; ring
  have hn : ev (-((0:ℕ):B)) (F x) ≠ 0 := by
    have h0 : ev 0 x = 0 := by
      rw [show x = Z*a from rfl, ev_mul 0 pos_Z hab.pa, ev_Z, zero_mul]
    rw [Nat.cast_zero, neg_zero]
    let M := 1+x^4+S^3*x^3-2*S^6*x^6-3*S^9*x^5+S^12*x^8
    have hm : Pos M :=
      ((((pos_one.add (hx.pow 4)).add ((pos_S.pow 3).mul (hx.pow 3))).sub
        (((pos_nat 2).mul (pos_S.pow 6)).mul (hx.pow 6))).sub
        (((pos_nat 3).mul (pos_S.pow 9)).mul (hx.pow 5))).add ((pos_S.pow 12).mul (hx.pow 8))
    have hev : ev 0 (F x) = -(PowerSeries.X : B)^3 := by
      apply eq_neg_of_add_eq_zero_left
      rw [← ev_S 0, ← ev_pow 0 pos_S, ← ev_add 0 (hf x hx).pos (pos_S.pow 3),
        show F x + S^3 = x*M by dsimp [F,M]; ring, ev_mul 0 hx hm, h0, zero_mul]
    rw [hev]
    exact neg_ne_zero.mpr (pow_ne_zero _ PowerSeries.X_ne_zero)
  have hcross : F x*b^2 = Z^(3+2:ℕ)*G y*a^3 := standard_cross hc
  obtain ⟨fa,fb,_⟩ := charts profileG4 hab (Or.inl rfl) hff hgg hcross hp hq hn
  refine ⟨by decide,by decide,1,3,by decide,by decide,a,b,hab,fa,fb,?_⟩
  change a*b = kernel G4 (S^1*x) (S^3*y)
  rw [hk]
  change 1+S*H x y = kernel G4 (S^1*x) (S^3*y)
  norm_num [G4, kernel, H, Finset.sum_insert]; norm_num [show Int.toNat 2 = 2 by rfl, show Int.toNat 3 = 3 by rfl]; ring

end Orthant
end

-- Endpoint recurrences from constant terms for the unshifted kernels.

noncomputable section
namespace Orthant
open PowerSeries

def moment (w x y : R) (p : ℤ × ℤ) : B :=
  if 0 ≤ p.1 ∧ 0 ≤ p.2 then tr 0 (w*x^p.1.toNat*y^p.2.toNat) else 0

def Represents (T : Steps) (r : ℕ) (w x y : R) : Prop :=
  ∀ i j : ℕ, tr 0 (w*x^i*y^j) =
    (if i = 0 ∧ j = 0 then 1 else 0) +
    X^r * ∑ d ∈ T, moment w x y (((i:ℤ),(j:ℤ)) - d)

def Realized (T : Steps) : Prop :=
  ∃ (r : ℕ) (w x y : R), r ≠ 0 ∧ Fixed w ∧ Fixed x ∧ Fixed y ∧
    constantCoeff x = 0 ∧ constantCoeff y = 0 ∧ Represents T r w x y

theorem mom_nonneg (w x y : R) (i j : ℕ) :
    moment w x y (i,j) = tr 0 (w*x^i*y^j) := by simp [moment]

theorem mom_swap (w x y : R) (p : ℤ × ℤ) :
    moment w y x p = moment w x y p.swap := by
  simp only [moment, Prod.fst_swap, Prod.snd_swap]
  rw [if_congr and_comm rfl rfl, mul_right_comm]

theorem turn_realized (T : Steps) (h : Realized (T.image Prod.swap)) : Realized T := by
  obtain ⟨r,w,x,y,hr,hw,hx,hy,cx,cy,h⟩ := h
  refine ⟨r,w,y,x,hr,hw,hy,hx,cy,cx,?_⟩
  intro i j
  rw [mul_right_comm w, h, if_congr and_comm rfl rfl, Finset.sum_image (Prod.swap_injective.injOn)]
  congr 2
  apply Finset.sum_congr rfl
  intro d _
  rw [mom_swap]
  rfl

theorem scaled_tr (r : ℕ) (f : R) : tr 0 (S^r*f) = X^r * tr 0 f := by
  rw [← liftB_X, ← map_pow, tr_mul_lift]

theorem boundary_power {w x y : R} {r : ℕ} (hx : Pos x) (hy : Neg y)
    (cx : tr 0 x = 0) (cy : tr 0 y = 0) (hxy : x*y = S^r*w) (p q : ℤ)
    (hp : -1 ≤ p) (hq : -1 ≤ q) :
    tr 0 (x^(p+1).toNat*y^(q+1).toNat) =
      (if p = -1 ∧ q = -1 then 1 else 0) + X^r * moment w x y (p,q) := by
  rcases eq_or_lt_of_le hp with hp|hp
  · subst p
    rcases eq_or_lt_of_le hq with hq|hq
    · subst q; norm_num [moment]
    · have hqn : (q+1).toNat ≠ 0 := by omega
      have hne : q ≠ -1 := by omega
      simp [hne, moment, hy.ct_pow, cy, hqn]
  rcases eq_or_lt_of_le hq with hq|hq
  · subst q
    have hpn : (p+1).toNat ≠ 0 := by omega
    have hne : p ≠ -1 := by omega
    simp [hne, moment, hx.ct_pow, cx, hpn]
  have hp0 : 0 ≤ p := by omega
  have hq0 : 0 ≤ q := by omega
  have hne : p ≠ -1 := by omega
  simp only [moment, hp0, hq0, and_self, if_true, hne, false_and, if_false, zero_add]
  rw [show (p+1).toNat = p.toNat+1 by omega, show (q+1).toNat = q.toNat+1 by omega,
    pow_succ, pow_succ, ← scaled_tr, show x^p.toNat*x*(y^q.toNat*y) =
      x*y*(x^p.toNat*y^q.toNat) by ring, hxy]
  ring_nf

theorem kernel_moment {w x y : R} {r : ℕ} (hx : Pos x) (hy : Neg y)
    (cx : tr 0 x = 0) (cy : tr 0 y = 0) (hxy : x*y = S^r*w) (i j : ℕ)
    (d : ℤ × ℤ) (hd : d.1 ≤ 1 ∧ d.2 ≤ 1) :
    tr 0 (x^(1-d.1).toNat*y^(1-d.2).toNat*x^i*y^j) =
      (if d = (1,1) then (if i=0 ∧ j=0 then 1 else 0) else 0) +
      X^r * moment w x y (((i:ℤ),(j:ℤ))-d) := by
  have h := boundary_power hx hy cx cy hxy (i-d.1) (j-d.2) (by omega) (by omega)
  have e : (i:ℤ)-d.1 = -1 ∧ (j:ℤ)-d.2 = -1 ↔ d=(1,1) ∧ (i=0 ∧ j=0) := by
    rw [Prod.ext_iff]; simp only; omega
  rw [if_congr e rfl rfl, ite_and] at h
  rw [mul_right_comm (x^_), ← pow_add, mul_assoc, ← pow_add,
    show (1-d.1).toNat + i = (i-d.1+1 : ℤ).toNat by omega,
    show (1-d.2).toNat + j = (j-d.2+1 : ℤ).toNat by omega]
  exact h

theorem plain_realized {T : Steps} (h : Plain T) : Realized T := by
  obtain ⟨hne,hd,i,j,hi,hj,a,b,hab,fa,fb,hk⟩ := h
  let x := S^i*(Z*a)
  let y := S^j*(W*b)
  have hx : Pos x := (pos_S.pow i).mul (pos_Z.mul hab.pa)
  have hy : Neg y := (neg_S.pow j).mul (neg_W.mul hab.nb)
  have cx : tr 0 x = 0 := by rw [show x = S^i*(Z*a) from rfl, scaled_tr,
    pos_Z.ct_mul hab.pa, ct_Z, zero_mul, mul_zero]
  have cy : tr 0 y = 0 := by rw [show y = S^j*(W*b) from rfl, scaled_tr,
    neg_W.ct_mul hab.nb, ct_W, zero_mul, mul_zero]
  have hxy : x*y = S^(i+j)*(a*b) := by
    dsimp only [x,y]
    rw [mul_mul_mul_comm, zprod, pow_add]
  refine ⟨i+j,a*b,x,y,by omega,fa.mul fb,(fixed_S.pow _).mul (fixed_Z.mul fa),
    (fixed_S.pow _).mul (fixed_W.mul fb),by simp [x,hi],by simp [y,hj],?_⟩
  intro p q
  change a*b = kernel T x y at hk
  conv_lhs => rw [hk, kernel, Finset.sum_mul, Finset.sum_mul, map_sum]
  have eq := Finset.sum_congr (s₁ := T) rfl (fun d hd' =>
    kernel_moment hx hy cx cy hxy p q d (hd d hd'))
  rw [eq, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hne, Finset.mul_sum]

end Orthant
end

-- For shifted kernels, evaluate the boundary normalization at minus one.

noncomputable section
namespace Orthant
open PowerSeries

theorem equal_ct_of_both {f : R} (hf : Pos f) (hg : Neg f) : f = liftB (tr 0 f) := by
  apply ext_tr
  intro k
  rw [tr_liftB]
  split
  · subst k; rfl
  · rcases lt_or_gt_of_ne (show k ≠ 0 from by assumption) with h|h
    · exact hf _ h
    · exact hg _ h

theorem shifted_ct {a b u : R} (hab : Pair a b) (h : (1+Z)*u = Z*a+b) :
    tr 0 u = ev (-1) a := by
  let v := high u + liftB (tr 0 u)
  have hv : Pos v := (high_pos _).add (pos_lift _)
  have tv : tr 0 v = tr 0 u := by simp [v]
  have hl (i : ℤ) (hi : 0 ≤ i) : tr i (u-v) = 0 := by
    rw [map_sub]
    rcases hi.eq_or_lt with rfl|hil
    · rw [tv, sub_self]
    · rw [show v = high u + liftB (tr 0 u) from rfl, map_add, tr_high, if_pos hil, tr_liftB,
        if_neg hil.ne', add_zero, sub_self]
  have hn : Neg ((1+Z)*(u-v)) := by
    intro i hi
    rw [add_mul, one_mul, map_add, tr_Z, hl _ hi.le, hl _ (by omega), zero_add]
  have he : (1+Z)*v-Z*a = b - (1+Z)*(u-v) := by linear_combination h
  have hp : Pos ((1+Z)*v-Z*a) :=
    ((pos_one.add pos_Z).mul hv).sub (pos_Z.mul hab.pa)
  have hh := equal_ct_of_both hp (by rw [he]; exact hab.nb.sub hn)
  rw [map_sub, (pos_one.add pos_Z).ct_mul hv, pos_Z.ct_mul hab.pa, map_add, ct_one,
    ct_Z, add_zero, one_mul, zero_mul, sub_zero, tv] at hh
  have e : ev (-1) ((1+Z)*v) = ev (-1) (Z*a) + ev (-1) (liftB (tr 0 u)) := by
    rw [← ev_add _ (pos_Z.mul hab.pa) (pos_lift _), ← hh, add_sub_cancel]
  rw [ev_mul _ (pos_one.add pos_Z) hv, ev_mul _ pos_Z hab.pa, ev_add _ pos_one pos_Z,
    ev_one, ev_Z, ev_lift, add_neg_cancel, zero_mul, neg_one_mul] at e
  exact (neg_add_eq_zero.mp e.symm).symm

theorem step_x {a b u : R} (h : (1+Z)*u = Z*a+b) :
    u*(S*((Z+1)*a)) = S*(a*b) + Z*(S*a^2) := by
  linear_combination S*a*h

theorem step_y {a b u : R} (h : (1+Z)*u = Z*a+b) :
    u*(S*((W+1)*b)) = S*(a*b) + W*(S*b^2) := by
  have h1 : (W+1)*u = a+W*b := by
    rw [show W+1 = W*(1+Z) by rw [mul_add, WZ, mul_one], mul_assoc, h, mul_add, ← mul_assoc, WZ, one_mul]
  linear_combination S*b*h1

theorem mom_left (w x y : R) (i j : ℕ) :
    moment w x y (((i:ℤ),(j:ℤ))-(1,0)) =
      if i = 0 then 0 else tr 0 (w*x^(i-1)*y^j) := by
  cases i with
  | zero => simp [moment]
  | succ i =>
    have he : (((↑(i+1):ℤ), (j:ℤ)) - ((1,0) : ℤ × ℤ)) = ((i:ℤ),(j:ℤ)) := by ext <;> simp
    rw [he, mom_nonneg, if_neg (Nat.succ_ne_zero i), Nat.succ_sub_one]

theorem mom_below (w x y : R) (i j : ℕ) :
    moment w x y (((i:ℤ),(j:ℤ))-(0,1)) =
      if j = 0 then 0 else tr 0 (w*x^i*y^(j-1)) := by
  cases j with
  | zero => simp [moment]
  | succ j =>
    have he : (((i:ℤ), (↑(j+1):ℤ)) - ((0,1) : ℤ × ℤ)) = ((i:ℤ),(j:ℤ)) := by ext <;> simp
    rw [he, mom_nonneg, if_neg (Nat.succ_ne_zero j), Nat.succ_sub_one]

theorem axes_y {a b u y : R} (hab : Pair a b) (h : (1+Z)*u = Z*a+b)
    (ey : y = S*((W+1)*b)) (j : ℕ) :
    tr 0 (u*y^(j+1)) = X*tr 0 (a*b*y^j) := by
  have hy : Neg y := by rw [ey]; exact neg_S.mul ((neg_W.add neg_one).mul hab.nb)
  have sy : u*y = S*(a*b) + W*(S*b^2) := by rw [ey]; exact step_y h
  rw [pow_succ', ← mul_assoc, sy, add_mul, map_add, mul_assoc S, tr_mul_S, mul_assoc W,
    neg_W.ct_mul ((neg_S.mul (hab.nb.pow 2)).mul (hy.pow j)), ct_W, zero_mul, add_zero]

theorem axes_x {a b u x : R} (hab : Pair a b) (h : (1+Z)*u = Z*a+b)
    (ex : x = S*((Z+1)*a)) (i : ℕ) :
    tr 0 (u*x^(i+1)) = X*tr 0 (a*b*x^i) := by
  have hx : Pos x := by rw [ex]; exact pos_S.mul ((pos_Z.add pos_one).mul hab.pa)
  have sx : u*x = S*(a*b) + Z*(S*a^2) := by rw [ex]; exact step_x h
  rw [pow_succ', ← mul_assoc, sx, add_mul, map_add, mul_assoc S, tr_mul_S, mul_assoc Z,
    pos_Z.ct_mul ((pos_S.mul (hab.pa.pow 2)).mul (hx.pow i)), ct_Z, zero_mul, add_zero]

theorem axes_inside {a b u x y : R} (h : (1+Z)*u = Z*a+b)
    (ex : x = S*((Z+1)*a)) (ey : y = S*((W+1)*b)) (i j : ℕ) :
    tr 0 (u*x^(i+1)*y^(j+1)) =
      X * (tr 0 (a*b*x^i*y^(j+1)) + tr 0 (a*b*x^(i+1)*y^j)) := by
  have hxy : u*x*y = S*(a*b)*(x+y) := by
    have he : Z*a*y = b*x := by
      rw [ex,ey]
      linear_combination S*a*b*ZW
    have sx : u*x = S*(a*b) + Z*(S*a^2) := by rw [ex]; exact step_x h
    rw [sx]
    linear_combination S*a*he
  rw [← map_add, ← tr_mul_S]
  apply congrArg (tr 0)
  rw [pow_succ' x i, pow_succ' y j]
  linear_combination (x^i*y^j)*hxy

theorem axes_moment {a b u x y : R} (hab : Pair a b) (h : (1+Z)*u = Z*a+b)
    (ex : x = S*((Z+1)*a)) (ey : y = S*((W+1)*b)) (i j : ℕ) :
    tr 0 (u*x^i*y^j) =
      (if i=0 ∧ j=0 then ev (-1) a else 0) +
      X * (moment (a*b) x y (((i:ℤ),(j:ℤ))-(1,0)) + moment (a*b) x y (((i:ℤ),(j:ℤ))-(0,1))) := by
  rw [mom_left, mom_below]
  cases i <;> cases j <;>
    simp only [Nat.succ_ne_zero, and_false, false_and, and_self, if_false, if_true,
      Nat.succ_sub_one, zero_add, add_zero, mul_zero, pow_zero, mul_one]
  · exact shifted_ct hab h
  · exact axes_y hab h ey _
  · exact axes_x hab h ex _
  · exact axes_inside h ex ey _ _

end Orthant
end

-- Combine the two axial steps and the remaining nonpositive steps.

noncomputable section
namespace Orthant
open PowerSeries

theorem tail_mom {w x y : R} {i j : ℕ} {U : Steps}
    (hU : ∀ d ∈ U, d.1 ≤ 0 ∧ d.2 ≤ 0) :
    tr 0 (w*tailTerm U x y*x^i*y^j) = ∑ d ∈ U, moment w x y (((i:ℤ),(j:ℤ))-d) := by
  rw [tailTerm, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨hu,hv⟩ := hU d hd
  rw [moment, if_pos (by simp only [Prod.fst_sub, Prod.snd_sub]; constructor <;> omega)]
  simp only [Prod.fst_sub, Prod.snd_sub]
  rw [show (i-d.1:ℤ).toNat = (-d.1).toNat+i by omega,
      show (j-d.2:ℤ).toNat = (-d.2).toNat+j by omega, pow_add, pow_add]
  ring_nf

theorem shifted_line {a b x y : R} {U : Steps} (hab : Pair a b)
    (hU : ∀ d ∈ U, d.1 ≤ 0 ∧ d.2 ≤ 0)
    (h : (1+Z)*a*b*(1-S*tailTerm U x y) = Z*a+b)
    (ex : x = S*((Z+1)*a)) (ey : y = S*((W+1)*b)) (i j : ℕ) :
    tr 0 (a*b*x^i*y^j) =
      (if i=0 ∧ j=0 then ev (-1) a else 0) +
      X * ∑ d ∈ insert (1,0) (insert (0,1) U), moment (a*b) x y (((i:ℤ),(j:ℤ))-d) := by
  let u := a*b*(1-S*tailTerm U x y)
  have hu : (1+Z)*u = Z*a+b := by
    dsimp only [u]
    rw [← h]; ring
  have n10 : (1,0) ∉ U := fun hd => by have hh := hU (1,0) hd; norm_num at hh
  have n01 : (0,1) ∉ U := fun hd => by have hh := hU (0,1) hd; norm_num at hh
  have ht : (1,0) ∉ insert (0,1) U := by simp [n10]
  rw [Finset.sum_insert ht, Finset.sum_insert n01]
  have hh := axes_moment hab hu ex ey i j
  rw [show u*x^i*y^j = a*b*x^i*y^j - S*(a*b*tailTerm U x y*x^i*y^j) by dsimp [u]; ring,
    map_sub, tr_mul_S, tail_mom hU] at hh
  linear_combination hh

theorem scale_moment (w x y : R) (p : ℤ × ℤ) (c : B) :
    moment (liftB c * w) x y p = c * moment w x y p := by
  unfold moment
  split
  · rw [mul_assoc (liftB c), mul_assoc (liftB c), tr_mul_lift]
  · rw [mul_zero]

theorem offset_realized {T : Steps} (h : Offset T) : Realized T := by
  obtain ⟨U,rfl,hU,a,b,hab,fa,fb,fn,h⟩ := h
  let x := S*((Z+1)*a)
  let y := S*((W+1)*b)
  let c := ev (-1) a
  have cc : constantCoeff c = 1 := by
    simpa only [Polynomial.eval_one] using
      ev_cc (-1) (1 : Polynomial K) (f:=a) (by rw [hab.ca, map_one])
  have hr : Fixed (liftB (recip c)) := by
    rw [liftB, ← recip_map _ cc]
    apply fn.recip
    change constantCoeff (liftB c) = 1
    rw [liftB, const_map, cc, map_one]
  refine ⟨1,liftB (recip c)*(a*b),x,y,one_ne_zero,hr.mul (fa.mul fb),
    fixed_S.mul ((fixed_Z.add fixed_one).mul fa),
    fixed_S.mul ((fixed_W.add fixed_one).mul fb),by simp [x],by simp [y],?_⟩
  intro i j
  rw [mul_assoc (liftB _), mul_assoc (liftB _), tr_mul_lift, shifted_line hab hU h
    (show x = _ from rfl) (show y = _ from rfl), pow_one]
  simp only [scale_moment, ← Finset.mul_sum]
  have hc : recip c * c = 1 := by rw [mul_comm, mul_recip cc]
  rw [mul_add, mul_left_comm (recip c) X]
  congr 1
  split
  · exact hc
  · rw [mul_zero]

end Orthant
end

-- Count exactly the words in the statement. Split off the last step.

noncomputable section
namespace Orthant
open PowerSeries

def location {T : Steps} {n : ℕ} (w : Fin n → ↥T) (j : ℕ) : ℤ × ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < j), (w i).val

def Valid {T : Steps} {n : ℕ} (w : Fin n → ↥T) : Prop :=
  ∀ j ≤ n, 0 ≤ (location w j).1 ∧ 0 ≤ (location w j).2

def number (T : Steps) (term : ℤ × ℤ → Prop) (n : ℕ) :=
  Nat.card {w : Fin n → ↥T // Valid w ∧ term (location w n)}

def walkSeries (T : Steps) (term : ℤ × ℤ → Prop) : PowerSeries ℚ :=
  mk fun n => (number T term n : ℚ)

def endpoint (T : Steps) (p : ℤ × ℤ) (n : ℕ) : ℕ := number T (· = p) n

theorem loc_before {T : Steps} {n : ℕ} (w : Fin n → ↥T) (a : ↥T)
    {j : ℕ} (hj : j ≤ n) :
    location (Fin.snoc w a : Fin (n+1) → ↥T) j = location w j := by
  unfold location
  simp only [Finset.sum_filter, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.snoc_castSucc,
    Fin.val_last, if_neg (not_lt.mpr hj), add_zero]

theorem loc_end {T : Steps} {n : ℕ} (w : Fin n → ↥T) :
    location w n = ∑ i, (w i).val := by
  rw [location, Finset.filter_true_of_mem (fun i _ => i.isLt)]

theorem loc_snoc {T : Steps} {n : ℕ} (w : Fin n → ↥T) (a : ↥T) :
    location (Fin.snoc w a : Fin (n+1) → ↥T) (n+1) = location w n + a.val := by
  rw [loc_end, loc_end, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem valid_snoc {T : Steps} {n : ℕ} (w : Fin n → ↥T) (a : ↥T)
    {p : ℤ × ℤ} (hp : 0 ≤ p.1 ∧ 0 ≤ p.2) :
    (Valid (Fin.snoc w a : Fin (n+1) → ↥T) ∧
      location (Fin.snoc w a : Fin (n+1) → ↥T) (n+1) = p) ↔
        (Valid w ∧ location w n = p - a.val) := by
  rw [loc_snoc, ← eq_sub_iff_add_eq]
  constructor
  · rintro ⟨h,he⟩
    refine ⟨fun i hi => ?_,he⟩
    have t := h i (by omega)
    rwa [loc_before w a hi] at t
  · rintro ⟨h,he⟩
    refine ⟨fun i hi => ?_,he⟩
    rcases eq_or_lt_of_le hi with rfl|hlt
    · rw [loc_snoc, he, sub_add_cancel]; exact hp
    · rw [loc_before w a (by omega)]; exact h _ (by omega)

theorem count_as_sum {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    Nat.card {a // P a} = ∑ a : α, if P a then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter]
  simp

theorem endpoint_zero (T : Steps) (p : ℤ × ℤ) :
    endpoint T p 0 = if p = (0,0) then 1 else 0 := by
  classical
  unfold endpoint number
  rw [count_as_sum, Fintype.sum_unique]
  simp [Valid, location, Prod.ext_iff, eq_comm]

theorem endpoint_out {T : Steps} {p : ℤ × ℤ} (hp : ¬(0 ≤ p.1 ∧ 0 ≤ p.2)) (n : ℕ) :
    endpoint T p n = 0 := by
  classical
  unfold endpoint number
  rw [count_as_sum]
  apply Finset.sum_eq_zero
  intro w _
  rw [if_neg]
  rintro ⟨h,rfl⟩
  exact hp (h _ le_rfl)

theorem endpoint_step (T : Steps) {p : ℤ × ℤ} (hp : 0 ≤ p.1 ∧ 0 ≤ p.2) (n : ℕ) :
    endpoint T p (n+1) = ∑ d ∈ T, endpoint T (p-d) n := by
  classical
  unfold endpoint number
  rw [count_as_sum, ← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+1) => ↥T)),
    Fintype.sum_prod_type]
  conv_rhs => rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro d _
  rw [count_as_sum]
  apply Finset.sum_congr rfl
  intro w _
  exact if_congr (valid_snoc w d hp) rfl rfl

theorem sum_pairs {p : ℤ × ℤ} {N : ℕ}
    (hx : 0 ≤ p.1 ∧ p.1 ≤ N) (hy : 0 ≤ p.2 ∧ p.2 ≤ N) :
    (∑ i ∈ Finset.range (N+1), ∑ j ∈ Finset.range (N+1),
      if p = ((i:ℤ),(j:ℤ)) then (1:ℕ) else 0) = 1 := by
  rw [Finset.sum_eq_single_of_mem p.1.toNat (Finset.mem_range.mpr (by omega))]
  · rw [Finset.sum_eq_single_of_mem p.2.toNat (Finset.mem_range.mpr (by omega))]
    · rw [if_pos]; ext <;> simp <;> omega
    · intro j _ hj
      rw [if_neg]
      intro he; have := congrArg Prod.snd he; simp only at this; omega
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    intro he; have := congrArg Prod.fst he; simp only at this; omega

theorem total_box {T : Steps} (hd : ∀ d ∈ T, d.1 ≤ 1 ∧ d.2 ≤ 1) {n N : ℕ} (hn : n ≤ N) :
    number T (fun _ => True) n =
      ∑ i ∈ Finset.range (N+1), ∑ j ∈ Finset.range (N+1), endpoint T (i,j) n := by
  classical
  unfold endpoint number
  simp_rw [count_as_sum]
  conv_rhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := Finset.range (N+1))]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : Valid w
  · simp only [h, true_and, if_true]
    have hp := h n le_rfl
    symm
    apply sum_pairs
    · refine ⟨hp.1, ?_⟩
      rw [loc_end, Prod.fst_sum]
      calc
        _ ≤ ∑ _ : Fin n, (1:ℤ) := Finset.sum_le_sum fun i _ => (hd _ (w i).property).1
        _ ≤ N := by simp; exact hn
    · refine ⟨hp.2, ?_⟩
      rw [loc_end, Prod.snd_sum]
      calc
        _ ≤ ∑ _ : Fin n, (1:ℤ) := Finset.sum_le_sum fun i _ => (hd _ (w i).property).2
        _ ≤ N := by simp; exact hn
  · simp [h]

end Orthant
end

-- Encode a rational series in the variable t = s^r.
-- Uniqueness of the endpoint recurrence identifies every moment.

noncomputable section
namespace Orthant
open PowerSeries

def encode (r : ℕ) (hr : r ≠ 0) : PowerSeries ℚ →+* B :=
  (PowerSeries.expand r hr).toRingHom.comp (PowerSeries.map (algebraMap ℚ K))

theorem encode_coeff {r : ℕ} (hr : r ≠ 0) (f : PowerSeries ℚ) (m : ℕ) :
    coeff m (encode r hr f) = if r ∣ m then algebraMap ℚ K (coeff (m/r) f) else 0 := by
  change coeff m (PowerSeries.expand r hr (PowerSeries.map (algebraMap ℚ K) f)) = _
  rw [coeff_expand, coeff_map]

theorem encode_inj {r : ℕ} (hr : r ≠ 0) : Function.Injective (encode r hr) := by
  intro f g h
  ext m
  have e := congrArg (coeff (r*m)) h
  rw [encode_coeff, encode_coeff, if_pos (dvd_mul_right _ _), if_pos (dvd_mul_right _ _),
    Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hr)] at e
  exact (algebraMap ℚ K).injective e

theorem encode_X {r : ℕ} (hr : r ≠ 0) : encode r hr X = X^r := by
  change PowerSeries.expand r hr (PowerSeries.map (algebraMap ℚ K) X) = _
  rw [map_X, expand_X]

def finalAt (T : Steps) (p : ℤ × ℤ) := walkSeries T (· = p)

theorem finalAt_coeff (T : Steps) (p : ℤ × ℤ) (n : ℕ) :
    coeff n (finalAt T p) = (endpoint T p n : ℚ) := by
  exact coeff_mk n (fun j => (endpoint T p j : ℚ))

theorem finalAt_out {T : Steps} {p : ℤ × ℤ} (hp : ¬(0 ≤ p.1 ∧ 0 ≤ p.2)) :
    finalAt T p = 0 := by
  ext n
  rw [finalAt_coeff, endpoint_out hp, Nat.cast_zero, map_zero]

theorem finalAt_eq (T : Steps) (i j : ℕ) :
    finalAt T (i,j) = (if i = 0 ∧ j = 0 then 1 else 0) +
      X * ∑ d ∈ T, finalAt T (((i:ℤ),(j:ℤ))-d) := by
  ext n
  rw [finalAt_coeff, map_add]
  cases n with
  | zero =>
    simp [endpoint_zero, Prod.ext_iff, apply_ite, coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [endpoint_step _ (by simp), coeff_succ_X_mul, map_sum, Nat.cast_sum]
    simp only [finalAt_coeff]
    split <;> simp [coeff_one]

theorem EqN.sum {α A : Type} [CommRing A] {n : ℕ} {f g : α → PowerSeries A}
    (s : Finset α) (h : ∀ i ∈ s, EqN n (f i) (g i)) :
    EqN n (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [eqN_iff]
  intro m hm
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun i hi => eqN_iff.mp (h i hi) _ hm

theorem EqN.mul_Xpow {A : Type} [CommRing A] {n r : ℕ} {f g : PowerSeries A}
    (h : EqN n f g) (hr : r ≠ 0) : EqN (n+1) (X^r*f) (X^r*g) := by
  cases r with
  | zero => contradiction
  | succ r =>
    rw [pow_succ', mul_assoc, mul_assoc]
    exact ((EqN.refl _).mul h).mul_X

theorem moment_series {T : Steps} {r : ℕ} {w x y : R} (hr : r ≠ 0)
    (h : Represents T r w x y) (p : ℤ × ℤ) :
    moment w x y p = encode r hr (finalAt T p) := by
  suffices ht : ∀ n : ℕ, ∀ q, EqN n (moment w x y q) (encode r hr (finalAt T q)) by
    ext m
    exact eqN_iff.mp (ht (m+1) p) _ (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro q; simp [EqN]
  | succ n ih =>
    intro q
    by_cases hq : 0 ≤ q.1 ∧ 0 ≤ q.2
    · obtain ⟨i,j,rfl⟩ : ∃ i j : ℕ, q = ((i:ℤ),(j:ℤ)) :=
        ⟨q.1.toNat, q.2.toNat, Prod.ext (Int.toNat_of_nonneg hq.1).symm
          (Int.toNat_of_nonneg hq.2).symm⟩
      rw [mom_nonneg, h, finalAt_eq, map_add, map_mul, map_sum, encode_X, apply_ite (encode r hr),
        map_one, map_zero]
      exact (EqN.refl _).add ((EqN.sum T fun d _ => ih _).mul_Xpow hr)
    · rw [moment, if_neg hq, finalAt_out hq, map_zero]
      exact EqN.refl _

end Orthant
end

-- Sum the moments in a finite box at each order, then use geometric series.

noncomputable section
namespace Orthant
open PowerSeries

theorem EqN.track {n : ℕ} {a b : R} (h : EqN n a b) (k : ℤ) :
    EqN n (tr k a) (tr k b) := by
  rw [eqN_iff] at h ⊢
  intro m hm
  rw [coeff_tr, coeff_tr, h _ hm]

theorem inverse_approx {x : R} (h : constantCoeff x = 0) (n : ℕ) :
    EqN n (recip (1-x)) (∑ i ∈ Finset.range n, x^i) := by
  have h1 : constantCoeff (1-x) = 1 := by simp [h]
  have hs (k : ℕ) : (∑ i ∈ Finset.range k, x^i)*(1-x) = 1-x^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
  have he : (∑ i ∈ Finset.range n, x^i) = (1-x^n)*recip (1-x) := by
    rw [← hs, mul_assoc, mul_recip h1, mul_one]
  unfold EqN
  rw [he, sub_mul, one_mul, sub_sub_cancel]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (X_dvd_iff.mpr h) _) _

theorem total_approx {T : Steps} (hd : ∀ d ∈ T, d.1 ≤ 1 ∧ d.2 ≤ 1) {r : ℕ}
    (hr : r ≠ 0) (n : ℕ) :
    EqN (n+1) (∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1),
      encode r hr (finalAt T (i,j))) (encode r hr (walkSeries T (fun _ => True))) := by
  rw [eqN_iff]
  intro m hm
  simp only [map_sum, encode_coeff, finalAt_coeff]
  change _ = if r ∣ m then algebraMap ℚ K (coeff (m/r) (mk fun k =>
    (number T (fun _ => True) k : ℚ))) else 0
  rw [coeff_mk, total_box hd (show m/r ≤ n from (Nat.div_le_self m r).trans (by omega))]
  split <;> simp [*, Nat.cast_sum]

theorem all_series {T : Steps} {r : ℕ} {w x y : R} (hr : r ≠ 0)
    (hd : ∀ d ∈ T, d.1 ≤ 1 ∧ d.2 ≤ 1) (h : Represents T r w x y)
    (cx : constantCoeff x = 0) (cy : constantCoeff y = 0) :
    tr 0 (w*recip (1-x)*recip (1-y)) = encode r hr (walkSeries T (fun _ => True)) := by
  ext n
  have hh := (((EqN.refl w).mul (inverse_approx cx (n+1))).mul
    (inverse_approx cy (n+1))).track 0
  rw [Finset.mul_sum _ _ w, Finset.sum_mul] at hh
  simp only [Finset.mul_sum, map_sum, ← mom_nonneg, moment_series hr h] at hh
  exact eqN_iff.mp (hh.trans (total_approx hd hr n)) _ (Nat.lt_succ_self _)

def DF (f : PowerSeries ℚ) : Prop :=
  ∃ r : ℕ, ∃ c : Fin (r + 1) → Polynomial ℚ,
    (∃ j, c j ≠ 0) ∧
    (∑ j : Fin (r + 1), (c j : PowerSeries ℚ) *
      ((PowerSeries.derivative ℚ)^[j.val]) f) = 0

def CTfinite : Prop := ∀ {r : ℕ} (hr : r ≠ 0) {a : R} {f : PowerSeries ℚ},
  Fixed a → tr 0 a = encode r hr f → DF f

theorem conclude (ct : CTfinite) {T : Steps} (hd : ∀ d ∈ T, d.1 ≤ 1 ∧ d.2 ≤ 1)
    (h : Realized T) :
    DF (walkSeries T (· = (0,0))) ∧ DF (walkSeries T (fun _ => True)) := by
  obtain ⟨r,w,x,y,hr,fw,fx,fy,cx,cy,h⟩ := h
  constructor
  · apply ct hr fw
    have he := moment_series hr h (0,0)
    simpa only [moment, le_refl, and_self, if_true, Int.toNat_zero, pow_zero, mul_one, finalAt]
      using he
  · exact ct hr ((fw.mul ((fixed_one.sub fx).recip (by simp [cx]))).mul
      ((fixed_one.sub fy).recip (by simp [cy]))) (all_series hr hd h cx cy)

end Orthant
end

-- Discharge the nine model cases given the constant term theorem below.

noncomputable section
namespace Orthant

theorem turn_G1 : Realized G1 := by
  apply turn_realized
  rw [show G1.image Prod.swap = G1turn by decide]
  exact offset_realized frameG1

theorem answerK1 (ct : CTfinite) :
    DF (walkSeries K1 (· = (0,0))) ∧ DF (walkSeries K1 (fun _ => True)) :=
  conclude ct (by decide) (offset_realized frameK1)

theorem answerK2 (ct : CTfinite) :
    DF (walkSeries K2 (· = (0,0))) ∧ DF (walkSeries K2 (fun _ => True)) :=
  conclude ct (by decide) (plain_realized frameK2)

theorem answerK3 (ct : CTfinite) :
    DF (walkSeries K3 (· = (0,0))) ∧ DF (walkSeries K3 (fun _ => True)) :=
  conclude ct (by decide) (offset_realized frameK3)

theorem answerK4 (ct : CTfinite) :
    DF (walkSeries K4 (· = (0,0))) ∧ DF (walkSeries K4 (fun _ => True)) :=
  conclude ct (by decide) (plain_realized frameK4)

theorem answerK5 (ct : CTfinite) :
    DF (walkSeries K5 (· = (0,0))) ∧ DF (walkSeries K5 (fun _ => True)) :=
  conclude ct (by decide) (plain_realized frameK5)

theorem answerG1 (ct : CTfinite) :
    DF (walkSeries G1 (· = (0,0))) ∧ DF (walkSeries G1 (fun _ => True)) :=
  conclude ct (by decide) turn_G1

theorem answerG2 (ct : CTfinite) :
    DF (walkSeries G2 (· = (0,0))) ∧ DF (walkSeries G2 (fun _ => True)) :=
  conclude ct (by decide) (plain_realized frameG2)

theorem answerG3 (ct : CTfinite) :
    DF (walkSeries G3 (· = (0,0))) ∧ DF (walkSeries G3 (fun _ => True)) :=
  conclude ct (by decide) (plain_realized frameG3)

theorem answerG4 (ct : CTfinite) :
    DF (walkSeries G4 (· = (0,0))) ∧ DF (walkSeries G4 (fun _ => True)) :=
  conclude ct (by decide) (plain_realized frameG4)

end Orthant
end

-- The two derivations preserve a common finite algebraic extension.

noncomputable section
namespace Orthant
open IntermediateField

def base (s z : E) : Subfield E := Subfield.closure {s,z}

def Usual (s z : E) (D : Derivation ℤ E E) : Prop :=
  (D s = s ∧ D z = 0) ∨ (D s = 0 ∧ D z = 1)

theorem inS (s z : E) : s ∈ base s z := Subfield.subset_closure (by simp)
theorem inZ (s z : E) : z ∈ base s z := Subfield.subset_closure (by simp)

theorem fixed_alg {f : R} (hf : Fixed f) : IsAlgebraic (base (incl S) (incl Z)) (incl f) := by
  apply alg_of_killed
  intro D hD
  exact hf D (hD ⟨_, inS _ _⟩) (hD ⟨_, inZ _ _⟩)

section
variable {s z : E} {D : Derivation ℤ E E}

theorem Usual.base_mem (hd : Usual s z D) {x : E} (hx : x ∈ base s z) :
    D x ∈ base s z := by
  unfold base at hx
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl <;> rcases hd with ⟨h,k⟩|⟨h,k⟩ <;>
      first | rw [h]; exact inS _ _ | rw [h]; exact zero_mem _
            | rw [k]; exact zero_mem _ | rw [k]; exact one_mem _
  | one => rw [D.map_one_eq_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
  | inv x hx h =>
    rw [D.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx) _)) h
  | mul x y hx hy a b =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx b) (mul_mem hy a)

theorem stable_finite {F : Subfield E} (hD : ∀ {x}, x ∈ F → D x ∈ F)
    (U : IntermediateField F E) [FiniteDimensional F U] {a : E} (ha : a ∈ U) :
    D a ∈ U := by
  let d : F →+ F := {
    toFun x := ⟨D x, hD x.property⟩
    map_zero' := Subtype.ext (map_zero D)
    map_add' x y := Subtype.ext (map_add D x.val y.val) }
  have hd (x y : F) : d (x*y) = x • d y + y • d x :=
    Subtype.ext (D.leibniz x.val y.val)
  let : Differential F := ⟨Derivation.mk' d.toIntLinearMap hd⟩
  let : Differential E := ⟨D⟩
  let : DifferentialAlgebra F E := ⟨fun _ => rfl⟩
  have he := DifferentialAlgebra.deriv_algebraMap (B:=E) (⟨a,ha⟩ : U)
  exact he.symm ▸ (show (algebraMap U E (Differential.deriv (⟨a,ha⟩ : U))) ∈ U from
    (Differential.deriv (⟨a,ha⟩ : U)).property)

theorem Usual.stable (hd : Usual s z D) (U : IntermediateField (base s z) E)
    [FiniteDimensional (base s z) U] {a : E} (ha : a ∈ U) : D a ∈ U :=
  stable_finite hd.base_mem U ha

theorem basis_coeffs {F : Subfield E} (U : IntermediateField F E)
    [FiniteDimensional F U] :
    ∃ (d : ℕ) (b : Fin d → E), (∀ i, b i ∈ U) ∧
      ∀ x ∈ U, ∃ c : Fin d → E, (∀ i, c i ∈ F) ∧ x = ∑ i, c i * b i := by
  let b := Module.finBasis F U
  refine ⟨_,fun i => (b i).val,fun i => (b i).property,?_⟩
  intro x hx
  let u : U := ⟨x,hx⟩
  refine ⟨fun i => (b.repr u i).val,fun i => (b.repr u i).property,?_⟩
  have he := congrArg U.val (b.sum_repr u)
  rw [map_sum] at he
  refine he.symm.trans (Finset.sum_congr rfl ?_)
  intro i _
  rw [Algebra.smul_def, map_mul, U.val.commutes]
  rfl
end
end Orthant
end

-- Rational spans of monomials with bounded degrees in both variables.

noncomputable section
namespace Orthant

def box (s z : E) (n : ℕ) : Submodule ℚ E :=
  Submodule.span ℚ {x | ∃ i j : ℕ, i ≤ n ∧ j ≤ n ∧ x = s^i*z^j}

def space {d : ℕ} (s z : E) (b : Fin d → E) (n : ℕ) : Submodule ℚ E :=
  Submodule.span ℚ (Set.range fun u : Fin d × Fin (n+1) × Fin (n+1) =>
    s^u.2.1.val * z^u.2.2.val * b u.1)

variable {s z x y : E} {i j n m d : ℕ} {b : Fin d → E}

theorem mono_box (hi : i ≤ n) (hj : j ≤ n) : s^i*z^j ∈ box s z n :=
  Submodule.subset_span ⟨i,j,hi,hj,rfl⟩

theorem one_box : (1:E) ∈ box s z n := by
  simpa only [pow_zero, mul_one] using
    (mono_box (s:=s) (z:=z) (Nat.zero_le n) (Nat.zero_le n))

theorem s_box (hi : i ≤ n) : s^i ∈ box s z n := by
  simpa only [pow_zero, mul_one] using (mono_box (s:=s) (z:=z) hi (Nat.zero_le n))

theorem z_box (hi : i ≤ n) : z^i ∈ box s z n := by
  simpa only [pow_zero, one_mul] using (mono_box (s:=s) (z:=z) (Nat.zero_le n) hi)

theorem box_mul (hx : x ∈ box s z n) (hy : y ∈ box s z m) :
    x*y ∈ box s z (n+m) := by
  unfold box at hx hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,j,hi,hj,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k,l,hk,hl,rfl⟩ := hy
      rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
      exact mono_box (Nat.add_le_add hi hk) (Nat.add_le_add hj hl)
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ a b => rw [mul_add]; exact add_mem a b
    | smul r x _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
  | zero => rw [zero_mul]; exact zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

theorem Usual.box_deriv {D : Derivation ℤ E E} (hd : Usual s z D) (hx : x ∈ box s z n) :
    D x ∈ box s z n := by
  unfold box at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,j,hi,hj,rfl⟩ := hx
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, D.leibniz_pow, D.leibniz_pow,
      smul_eq_mul, smul_eq_mul]
    rcases hd with ⟨ds,dz⟩|⟨ds,dz⟩
    · simp only [ds,dz,mul_zero,smul_zero,zero_add]
      cases i with
      | zero => simp
      | succ i =>
        rw [Nat.succ_sub_one, ← pow_succ, mul_smul_comm, mul_comm (z^j)]
        exact nsmul_mem (mono_box hi hj) _
    · simp only [ds,dz,mul_zero,smul_zero,mul_one,add_zero]
      rw [mul_smul_comm]
      exact nsmul_mem (mono_box hi (le_trans (Nat.sub_le j 1) hj)) _
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_rat_smul]; exact Submodule.smul_mem _ _ ha

theorem box_basis (hx : x ∈ box s z n) (b : Fin d → E) (k : Fin d) :
    x*b k ∈ space s z b n := by
  unfold box at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,j,hi,hj,rfl⟩ := hx
    exact Submodule.subset_span ⟨(k,⟨i,Nat.lt_succ_of_le hi⟩,⟨j,Nat.lt_succ_of_le hj⟩),rfl⟩
  | zero => rw [zero_mul]; exact zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

theorem box_space (hx : x ∈ box s z n) (hy : y ∈ space s z b m) :
    x*y ∈ space s z b (n+m) := by
  unfold space at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨k,i,j⟩,rfl⟩ := hy
    rw [← mul_assoc]
    exact box_basis (box_mul hx (mono_box (Nat.le_of_lt_succ i.isLt)
      (Nat.le_of_lt_succ j.isLt))) b k
  | zero => rw [mul_zero]; exact zero_mem _
  | add u v _ _ a b => rw [mul_add]; exact add_mem a b
  | smul r x _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h

theorem space_dim (s z : E) (b : Fin d → E) (n : ℕ) :
    Module.finrank ℚ (space s z b n) ≤ d*((n+1)*(n+1)) := by
  apply le_trans (finrank_range_le_card (R:=ℚ)
    (fun u : Fin d × Fin (n+1) × Fin (n+1) => s^u.2.1.val * z^u.2.2.val * b u.1))
  simp

theorem space_fin (s z : E) (b : Fin d → E) (n : ℕ) : FiniteDimensional ℚ (space s z b n) := by
  unfold space
  exact Module.Finite.span_of_finite _ (Set.finite_range _)

end Orthant
end

-- Clear the denominators of a finite family simultaneously.

noncomputable section
namespace Orthant

def rationalIn (s z x : E) : Prop :=
  ∃ (n : ℕ) (a : E), a ≠ 0 ∧ a ∈ box s z n ∧ a*x ∈ box s z n

def covered {d : ℕ} (s z : E) (b : Fin d → E) (x : E) : Prop :=
  ∃ (n : ℕ) (a : E), a ≠ 0 ∧ a ∈ box s z n ∧ a*x ∈ space s z b n

variable {s z x y : E} {n m d : ℕ} {b : Fin d → E}

theorem rational_box (hx : x ∈ box s z n) : rationalIn s z x :=
  ⟨n,1,one_ne_zero,one_box, by rwa [one_mul]⟩

theorem rational_add (hx : rationalIn s z x) (hy : rationalIn s z y) :
    rationalIn s z (x+y) := by
  obtain ⟨i,a,ha,ma,xa⟩ := hx
  obtain ⟨j,c,hc,mc,yc⟩ := hy
  refine ⟨i+j,a*c,mul_ne_zero ha hc,box_mul ma mc,?_⟩
  rw [show a*c*(x+y) = a*x*c + a*(c*y) by ring]
  exact add_mem (box_mul xa mc) (box_mul ma yc)

theorem rational_base (hx : x ∈ base s z) : rationalIn s z x := by
  unfold base at hx
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h|h <;> subst x
    · apply rational_box (n:=1); simpa only [pow_one] using s_box (s:=s) (z:=z) (le_refl 1)
    · apply rational_box (n:=1); simpa only [pow_one] using z_box (s:=s) (z:=z) (le_refl 1)
  | one => exact rational_box (n:=0) one_box
  | add x y _ _ hx hy => exact rational_add hx hy
  | neg x _ h =>
    obtain ⟨i,a,ha,ma,xa⟩ := h
    exact ⟨i,a,ha,ma, by rw [mul_neg]; exact neg_mem xa⟩
  | inv x _ h =>
    by_cases hx : x = 0
    · rw [hx, inv_zero]; exact rational_box (n:=0) (zero_mem _)
    obtain ⟨i,a,ha,ma,xa⟩ := h
    exact ⟨i,a*x,mul_ne_zero ha hx,xa,by rwa [mul_assoc, mul_inv_cancel₀ hx, mul_one]⟩
  | mul x y _ _ ha hb =>
    obtain ⟨i,a,ha,ma,xa⟩ := ha
    obtain ⟨j,c,hc,mc,yc⟩ := hb
    exact ⟨i+j,a*c,mul_ne_zero ha hc,box_mul ma mc,by rw [mul_mul_mul_comm]; exact box_mul xa yc⟩

theorem covered.add (hx : covered s z b x) (hy : covered s z b y) :
    covered s z b (x+y) := by
  obtain ⟨i,a,ha,ma,xa⟩ := hx
  obtain ⟨j,c,hc,mc,yc⟩ := hy
  refine ⟨i+j,a*c,mul_ne_zero ha hc,box_mul ma mc,?_⟩
  rw [show a*c*(x+y) = c*(a*x) + a*(c*y) by ring]
  exact add_mem (by rw [Nat.add_comm]; exact box_space mc xa) (box_space ma yc)

theorem covered_sum {α : Type} {f : α → E} {t : Finset α}
    (h : ∀ i ∈ t, covered s z b (f i)) : covered s z b (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨0,1,one_ne_zero,one_box,by simp⟩
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem covered_basis (c : Fin d → E) (hc : ∀ i, c i ∈ base s z) :
    covered s z b (∑ i, c i*b i) := by
  apply covered_sum
  intro i _
  obtain ⟨n,a,ha,ma,xa⟩ := rational_base (hc i)
  exact ⟨n,a,ha,ma,by rw [← mul_assoc]; exact box_basis xa b i⟩

theorem common_den (t : Finset E) (h : ∀ x ∈ t, covered s z b x) :
    ∃ (n : ℕ) (a : E), a ≠ 0 ∧ a ∈ box s z n ∧ ∀ x ∈ t, a*x ∈ space s z b n := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0,1,one_ne_zero,one_box, by simp⟩
  | @insert x t hx ih =>
    obtain ⟨i,a,ha,ma,xa⟩ := h x (Finset.mem_insert_self _ _)
    obtain ⟨j,c,hc,mc,yc⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨i+j,a*c,mul_ne_zero ha hc,box_mul ma mc,?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · rw [mul_comm a, mul_assoc, Nat.add_comm]
      exact box_space mc xa
    · rw [mul_assoc]; exact box_space ma (yc _ hy)

end Orthant
end

-- Repeated differentiation increases the required degree only linearly.

noncomputable section
namespace Orthant

variable {s z x y c : E} {i j n m d : ℕ} {b : Fin d → E}
variable {D U V : Derivation ℤ E E}

structure Controls (s z : E) {d : ℕ} (b : Fin d → E) (m : ℕ) (c : E)
    (D : Derivation ℤ E E) : Prop where
  usual : Usual s z D
  den : c ∈ box s z m
  acts : ∀ k, c*D (b k) ∈ space s z b m

theorem controllers (hu : Usual s z U) (hv : Usual s z V)
    (hx : IsAlgebraic (base s z) x) :
    ∃ (d : ℕ) (b : Fin d → E) (m : ℕ) (c : E), c ≠ 0 ∧ c*x ∈ space s z b m ∧
      Controls s z b m c U ∧ Controls s z b m c V := by
  classical
  let A := IntermediateField.adjoin (base s z) ({x} : Set E)
  have : FiniteDimensional (base s z) A :=
    IntermediateField.adjoin.finiteDimensional hx.isIntegral
  obtain ⟨d,b,hb,hr⟩ := basis_coeffs A
  let t : Finset E := insert x
    ((Finset.univ.image fun k => U (b k)) ∪ (Finset.univ.image fun k => V (b k)))
  have ht : ∀ y ∈ t, covered s z b y := by
    intro y hy
    have mem : y ∈ A := by
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact IntermediateField.mem_adjoin_simple_self _ _
      rcases Finset.mem_union.mp hy with hy|hy
      · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hy
        exact hu.stable A (hb k)
      · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hy
        exact hv.stable A (hb k)
    obtain ⟨a,ha,e⟩ := hr y mem
    rw [e]
    exact covered_basis a ha
  obtain ⟨m,c,hc,hcm,hc'⟩ := common_den t ht
  refine ⟨d,b,m,c,hc,hc' x (Finset.mem_insert_self _ _),⟨hu,hcm,?_⟩,⟨hv,hcm,?_⟩⟩
  · intro k
    exact hc' _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)))
  · intro k
    exact hc' _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)))

theorem Controls.step (h : Controls s z b m c D) (hx : x ∈ space s z b n) :
    c*D x ∈ space s z b (n+m) := by
  unfold space at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨k,i,j⟩,rfl⟩ := hx
    have hm : s^i.val*z^j.val ∈ box s z n := mono_box (Nat.le_of_lt_succ i.isLt)
      (Nat.le_of_lt_succ j.isLt)
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_add, mul_left_comm c _ (D (b k))]
    apply add_mem (box_space hm (h.acts k))
    rw [mul_comm (b k), ← mul_assoc, Nat.add_comm]
    exact box_basis (box_mul h.den (h.usual.box_deriv hm)) b k
  | zero => rw [map_zero, mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add, mul_add]; exact add_mem hx hy
  | smul q x _ hx => rw [map_rat_smul, mul_smul_comm]; exact Submodule.smul_mem _ _ hx

def Bound (s z : E) {d : ℕ} (b : Fin d → E) (m : ℕ) (c : E) (n : ℕ) (x : E) : Prop :=
  c^(n+1)*x ∈ space s z b ((n+1)*m)

theorem Bound.advance (hx : Bound s z b m c n x) (hc : c ∈ box s z m) :
    Bound s z b m c (n+1) x := by
  unfold Bound at *
  rw [pow_succ' c (n+1), mul_assoc, Nat.succ_mul, Nat.add_comm]
  exact box_space hc hx

theorem Bound.raise (hx : Bound s z b m c n x) (hc : c ∈ box s z m) (hn : n ≤ i) :
    Bound s z b m c i x := by
  induction hn with
  | refl => exact hx
  | step h ih => exact ih.advance hc

theorem Bound.diff (hx : Bound s z b m c n x) (h : Controls s z b m c D) :
    Bound s z b m c (n+1) (D x) := by
  unfold Bound at *
  have he : c^(n+1+1)*D x = c*D (c^(n+1)*x) - (n+1) • (D c*(c^(n+1)*x)) := by
    rw [D.leibniz, D.leibniz_pow, Nat.succ_sub_one, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, pow_succ _ (n+1), pow_succ _ n]
    ring
  rw [he, Nat.succ_mul]
  apply sub_mem (h.step hx)
  rw [Nat.add_comm]
  exact nsmul_mem (box_space (h.usual.box_deriv h.den) hx) _

theorem Bound.minus (hx : Bound s z b m c n x) (hy : Bound s z b m c n y) (k : ℕ) :
    Bound s z b m c n (x-k • y) := by
  unfold Bound at *
  rw [mul_sub, mul_smul_comm]
  exact sub_mem hx (nsmul_mem hy _)

end Orthant
end

-- There are cubically many mixed derivatives with powers of t attached,
-- but they live in a space whose dimension grows only quadratically.

noncomputable section
namespace Orthant

def lowered {A : Type} [AddCommGroup A] (D : A → A) (r : ℕ) (x : A) : ℕ → A
  | 0 => x
  | i+1 => D (lowered D r x i) - (r*i) • lowered D r x i

abbrev Triple (n : ℕ) := Fin (n+1) × Fin (n+1) × Fin (n+1)

def cutoff (m r n : ℕ) := (2*n+1)*m+r*n

variable {s z x c : E} {d m : ℕ} {b : Fin d → E}
variable {U V : Derivation ℤ E E}

theorem mixed_bound (hu : Controls s z b m c U) (hv : Controls s z b m c V)
    (hx : c*x ∈ space s z b m) (r i j : ℕ) :
    Bound s z b m c (i+j) (V^[j] (lowered U r x i)) := by
  have h (k : ℕ) : Bound s z b m c k (lowered U r x k) := by
    induction k with
    | zero => simpa only [lowered, Bound, zero_add, pow_one, one_mul] using hx
    | succ k ih =>
      rw [lowered]
      exact (ih.diff hu).minus (ih.advance hu.den) _
  induction j with
  | zero => exact h i
  | succ j ih => rw [Function.iterate_succ_apply']; exact ih.diff hv

theorem triple_bound (hu : Controls s z b m c U) (hv : Controls s z b m c V)
    (hx : c*x ∈ space s z b m) (r n : ℕ) (p : Triple n) :
    c^(2*n+1)*(s^(r*p.2.2.val) * V^[p.1.val] (lowered U r x p.2.1.val)) ∈
      space s z b (cutoff m r n) := by
  have h := (mixed_bound hu hv hx r p.2.1.val p.1.val).raise hu.den
    (show p.2.1.val+p.1.val ≤ 2*n by omega)
  rw [mul_left_comm, cutoff, Nat.add_comm ((2*n+1)*m)]
  exact box_space (s_box (Nat.mul_le_mul_left r (Nat.le_of_lt_succ p.2.2.isLt))) h

theorem cubic_bound (d m r n : ℕ) (hn : n = d*((2*m+r+1)*(2*m+r+1))) :
    d*((cutoff m r n+1)*(cutoff m r n+1)) < Fintype.card (Triple n) := by
  have he : cutoff m r n+1 ≤ (n+1)*(2*m+r+1) := by
    unfold cutoff
    nlinarith
  calc
    _ ≤ d*(((n+1)*(2*m+r+1))*((n+1)*(2*m+r+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul he he)
    _ = d*((2*m+r+1)*(2*m+r+1))*((n+1)*(n+1)) := by ring
    _ = n*((n+1)*(n+1)) := by rw [← hn]
    _ < (n+1)*((n+1)*(n+1)) := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
    _ = _ := by simp [Triple]

theorem relation_space {ι : Type} [Fintype ι] (P : Submodule ℚ E) [FiniteDimensional ℚ P]
    (h : Module.finrank ℚ P < Fintype.card ι) (v : ι → E) (hc : c ≠ 0)
    (hv : ∀ i, c*v i ∈ P) :
    ∃ q : ι → ℚ, (∃ i, q i ≠ 0) ∧ ∑ i, q i • v i = 0 := by
  let w : ι → P := fun i => ⟨c*v i,hv i⟩
  have dep : ¬ LinearIndependent ℚ w := fun hw =>
    (not_le.mpr h) hw.fintype_card_le_finrank
  obtain ⟨q,hq,hne⟩ := Fintype.not_linearIndependent_iff.mp dep
  refine ⟨q,hne,?_⟩
  have hh := congrArg P.subtype hq
  rw [map_sum, map_zero] at hh
  simp only [map_smul, Submodule.subtype_apply, w, ← mul_smul_comm, ← Finset.mul_sum] at hh
  exact (mul_eq_zero.mp hh).resolve_left hc

theorem field_relation (hu : Usual s z U) (hv : Usual s z V)
    (hx : IsAlgebraic (base s z) x) (r : ℕ) :
    ∃ (n : ℕ) (q : Triple n → ℚ), (∃ i, q i ≠ 0) ∧
      ∑ p, q p • (s^(r*p.2.2.val)*V^[p.1.val] (lowered U r x p.2.1.val)) = 0 := by
  obtain ⟨d,b,m,c,hc,hcx,hU,hV⟩ := controllers hu hv hx
  let n := d*((2*m+r+1)*(2*m+r+1))
  have := space_fin s z b (cutoff m r n)
  have h := lt_of_le_of_lt (space_dim s z b (cutoff m r n)) (cubic_bound d m r n rfl)
  exact ⟨n,relation_space _ h _ (pow_ne_zero (2*n+1) hc) (triple_bound hU hV hcx r n)⟩

end Orthant
end

-- Subtract r times the previous order from the Euler operator at each step.
-- After encoding, this gives the ordinary derivatives weighted by (rt)^i.

noncomputable section
namespace Orthant
open PowerSeries

section
variable {A : Type} [CommRing A]

def theta : PowerSeries A →+ PowerSeries A where
  toFun x := X * derivative A x
  map_zero' := by simp
  map_add' a b := by rw [map_add, mul_add]

theorem theta_def (x : PowerSeries A) : theta x = X * derivative A x := rfl

theorem theta_prod (x y : PowerSeries A) : theta (x*y) = x*theta y + y*theta x := by
  simp only [theta_def, Derivation.leibniz, smul_eq_mul]
  ring

theorem theta_X : theta (X : PowerSeries A) = X := by simp [theta_def]

theorem coeff_theta (n : ℕ) (f : PowerSeries A) : coeff n (theta f) = n • coeff n f := by
  rw [theta_def]
  cases n with
  | zero => rw [coeff_zero_X_mul, zero_smul]
  | succ n => rw [coeff_succ_X_mul, coeff_derivative, nsmul_eq_mul, Nat.cast_succ, mul_comm]

theorem theta_eigen {x : PowerSeries A} (hx : theta x = x) (i : ℕ) :
    theta (x^i) = i • x^i := by
  induction i with
  | zero => rw [pow_zero, theta_def, derivative_one, mul_zero, zero_smul]
  | succ i ih =>
    rw [pow_succ, theta_prod, ih, hx, mul_smul_comm, add_smul, one_smul, mul_comm x, add_comm]

end

theorem coeff_nsmul_lp (a : L) (n : ℕ) (k : ℤ) : (n • a).coeff k = n • a.coeff k := by
  induction n with
  | zero => simp
  | succ n ih => rw [add_smul, add_smul, one_smul, one_smul, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]

theorem tr_theta (k : ℤ) (g : R) : tr k (theta g) = theta (tr k g) := by
  ext n
  rw [coeff_tr, coeff_theta, coeff_theta, coeff_tr, coeff_nsmul_lp]

theorem theta_encode {r : ℕ} (hr : r ≠ 0) (f : PowerSeries ℚ) :
    theta (encode r hr f) = encode r hr (r • theta f) := by
  ext n
  rw [coeff_theta, encode_coeff, encode_coeff]
  split
  · rename_i hn
    rw [map_nsmul, coeff_theta, map_nsmul, map_nsmul, ← mul_smul, Nat.mul_div_cancel' hn]
  · rw [smul_zero]

def weight (r i : ℕ) := (r • (X : PowerSeries ℚ))^i

theorem next_weight (r i : ℕ) (f : PowerSeries ℚ) :
    r • theta (weight r i*f) - (r*i) • (weight r i*f) = weight r (i+1)*derivative ℚ f := by
  have h : theta (weight r i) = i • weight r i :=
    theta_eigen (by rw [map_nsmul, theta_X]) i
  rw [theta_prod, h, mul_smul_comm i f, mul_comm f, smul_add, ← mul_smul, add_sub_cancel_right]
  rw [theta_def, weight, weight, pow_succ, mul_smul_comm, smul_mul_assoc, mul_assoc]

theorem tr_lowered {r : ℕ} (hr : r ≠ 0) {x : R} {f : PowerSeries ℚ}
    (h : tr (-1) x = encode r hr f) (i : ℕ) :
    tr (-1) (lowered theta r x i) =
      encode r hr (weight r i * ((derivative ℚ)^[i]) f) := by
  induction i with
  | zero => simpa only [lowered, weight, pow_zero, one_mul, Function.iterate_zero_apply] using h
  | succ i ih =>
    rw [lowered, map_sub, map_nsmul, tr_theta, ih, theta_encode, ← map_nsmul (encode r hr), ← map_sub,
      next_weight, Function.iterate_succ_apply']

end Orthant
end

-- Transport the nontrivial rational relation to formal Laurent coefficients.

noncomputable section
namespace Orthant
open PowerSeries

def mon (q : ℚ) (k : ℕ) : PowerSeries ℚ := C q * X^k

theorem incl_constant (r : ℕ) (hr : r ≠ 0) (q : ℚ) :
    incl (liftB (encode r hr (C q))) = (algebraMap ℚ E) q := by
  exact RingHom.map_rat_algebraMap ((incl.comp liftB).comp (encode r hr)) q

theorem incl_monomial (r : ℕ) (hr : r ≠ 0) (q : ℚ) (k : ℕ) (x : R) :
    incl (liftB (encode r hr (mon q k))*x) = q • ((incl S)^(r*k)*incl x) := by
  rw [mon, map_mul (encode r hr), map_pow, encode_X, map_mul liftB, map_pow, map_pow, liftB_X,
    map_mul incl, map_mul incl, incl_constant, map_pow, map_pow, pow_mul, Algebra.smul_def, mul_assoc]

theorem lowering_ext (U : Derivation ℤ E E) (hU : ∀ a, U (incl a) = incl (theta a))
    (x : R) (r i : ℕ) : incl (lowered theta r x i) = lowered U r (incl x) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [lowered, map_sub, map_nsmul, ← hU, ih]

theorem iterate_ext (V : Derivation ℤ E E) (hV : ∀ a, V (incl a) = incl (dz a)) (x : R)
    (j : ℕ) : incl (dz^[j] x) = V^[j] (incl x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← hV, ih]

theorem series_relation {x : R} (hx : Fixed x) {r : ℕ} (hr : r ≠ 0) :
    ∃ (n : ℕ) (q : Triple n → ℚ), (∃ i, q i ≠ 0) ∧
      ∑ p, liftB (encode r hr (mon (q p) p.2.2.val)) *
        dz^[p.1.val] (lowered theta r x p.2.1.val) = 0 := by
  obtain ⟨U,hU⟩ := extend_d incl incl_inj theta theta_prod
  obtain ⟨V,hV⟩ := extend_d incl incl_inj dz dz_prod
  have u : Usual (incl S) (incl Z) U := by
    left; rw [hU, hU, S, theta_X, Z, theta_def, derivative_C, mul_zero, map_zero]; exact ⟨rfl,rfl⟩
  have v : Usual (incl S) (incl Z) V := by
    right; rw [hV, hV, dz_S, dz_Z, map_zero, map_one]; exact ⟨rfl,rfl⟩
  obtain ⟨n,q,hq,h⟩ := field_relation u v (fixed_alg hx) r
  refine ⟨n,q,hq,incl_inj ?_⟩
  rw [map_sum, map_zero, ← h]
  apply Finset.sum_congr rfl
  intro p _
  rw [incl_monomial, iterate_ext V hV, lowering_ext U hU]

end Orthant
end

-- Remove the least z derivative in the relation. An element killed by
-- a power of this derivative has zero residue, as does any derivative.

noncomputable section
namespace Orthant
open PowerSeries

theorem dz_iter_mul (n : ℕ) (b : B) (f : R) :
    dz^[n] (liftB b*f) = liftB b * dz^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, dz_prod,
      dz_lift, mul_zero, add_zero]

theorem dz_iter_sum {ι : Type} (n : ℕ) (s : Finset ι) (f : ι → R) :
    dz^[n] (∑ i ∈ s, f i) = ∑ i ∈ s, dz^[n] (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]

theorem kill_neg (n : ℕ) (f : R) (h : dz^[n] f = 0) (k : ℤ) (hk : k < 0) :
    tr k f = 0 := by
  induction n generalizing f k with
  | zero => rw [Function.iterate_zero_apply] at h; rw [h, map_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    have e := ih (dz f) h (k-1) (by omega)
    rw [tr_dz, sub_add_cancel, Int.cast_sub, Int.cast_one, sub_add_cancel] at e
    have hn : (C (k : K) : B) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ C_injective, Int.cast_eq_zero]
      exact hk.ne
    exact (mul_eq_zero.mp e).resolve_left hn

theorem residue_diff (n : ℕ) (f : R) (hn : 0 < n) :
    tr (-1) (dz^[n] f) = 0 := by
  cases n with
  | zero => omega
  | succ n => rw [Function.iterate_succ_apply', tr_dz]; simp

theorem peel {ι : Type} [Fintype ι] (a : ι → B) (x : ι → R) (j : ι → ℕ) (k : ℕ)
    (h0 : ∀ i, j i < k → a i = 0)
    (h : ∑ i, liftB (a i) * dz^[j i] (x i) = 0) :
    (∑ i, if j i = k then a i * tr (-1) (x i) else 0) = 0 := by
  have h1 : dz^[k] (∑ i, liftB (a i) * dz^[j i-k] (x i)) = 0 := by
    rw [dz_iter_sum, ← h]
    apply Finset.sum_congr rfl
    intro i _
    rw [dz_iter_mul]
    rcases lt_or_ge (j i) k with hi|hi
    · rw [h0 _ hi, map_zero, zero_mul, zero_mul]
    · rw [← Function.iterate_add_apply, Nat.add_sub_of_le hi]
  have h2 := kill_neg _ _ h1 (-1) (by decide)
  rw [map_sum] at h2
  refine Eq.trans ?_ h2
  apply Finset.sum_congr rfl
  intro i _
  rw [tr_mul_lift]
  rcases lt_trichotomy (j i) k with hi|hi|hi
  · rw [h0 _ hi, if_neg hi.ne, zero_mul]
  · rw [if_pos hi, hi, Nat.sub_self, Function.iterate_zero_apply]
  · rw [if_neg hi.ne', residue_diff _ _ (Nat.sub_pos_of_lt hi), mul_zero]

theorem leading_row {n : ℕ} (q : Triple n → ℚ) (h : ∃ p, q p ≠ 0) :
    ∃ j : Fin (n+1), (∀ p : Triple n, p.1.val < j.val → q p = 0) ∧
      ∃ i k, q (j,i,k) ≠ 0 := by
  classical
  let S := Finset.univ.filter fun p => q p ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨p,hp⟩ := h
    exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
  obtain ⟨⟨j,i,k⟩,hp,hm⟩ := Finset.exists_min_image S (fun p => p.1.val) hS
  refine ⟨j,?_,i,k,(Finset.mem_filter.mp hp).2⟩
  intro p he
  by_contra hh
  exact he.not_ge (hm p (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))

theorem selected {n : ℕ} (j : Fin (n+1)) (b : Triple n → B)
    (h : ∑ p, (if p.1.val = j.val then b p else 0) = 0) :
    ∑ i, ∑ k, b (j,i,k) = 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at h
  · simpa only [if_true, Fintype.sum_prod_type] using h
  · intro a _ ha
    exact Finset.sum_eq_zero fun _ _ => if_neg (fun he => ha (Fin.ext he))

end Orthant
end

-- Distinct powers of t give independent polynomial coefficients.
-- Take the residue after multiplying the integrand by z inverse.

noncomputable section
namespace Orthant
open PowerSeries

def rowPoly {n : ℕ} (v : Fin (n+1) → ℚ) : Polynomial ℚ :=
  ∑ k, Polynomial.C (v k) * Polynomial.X^k.val

theorem row_coeff {n : ℕ} (v : Fin (n+1) → ℚ) (i : Fin (n+1)) :
    (rowPoly v).coeff i.val = v i := by
  rw [rowPoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
  · intro k _ h
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun e => h (Fin.ext e.symm))]

theorem row_cast {n : ℕ} (v : Fin (n+1) → ℚ) :
    (rowPoly v : PowerSeries ℚ) = ∑ k, mon (v k) k.val := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, rowPoly, map_sum]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_C, Polynomial.coe_X, mon]

def rowOp {n : ℕ} (v : Fin (n+1) → ℚ) (r i : ℕ) : Polynomial ℚ :=
  rowPoly v * (r • (Polynomial.X : Polynomial ℚ))^i

theorem row_nonzero {n r : ℕ} (hr : r ≠ 0) {v : Fin (n+1) → ℚ} {k : Fin (n+1)}
    (h : v k ≠ 0) (i : ℕ) : rowOp v r i ≠ 0 := by
  apply mul_ne_zero
  · intro e
    exact h (by rw [← row_coeff v k, e, Polynomial.coeff_zero])
  · apply pow_ne_zero
    rw [nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hr) Polynomial.X_ne_zero

theorem row_apply {n : ℕ} (v : Fin (n+1) → ℚ) (r i : ℕ) (f : PowerSeries ℚ) :
    (rowOp v r i : PowerSeries ℚ)*f = ∑ k, mon (v k) k.val * (weight r i*f) := by
  have hw : ((r • (Polynomial.X : Polynomial ℚ) : Polynomial ℚ) : PowerSeries ℚ) = r • X := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_nsmul,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  rw [rowOp, Polynomial.coe_mul, Polynomial.coe_pow, hw, row_cast, mul_assoc,
    Finset.sum_mul, weight]

theorem from_relation {r n : ℕ} (hr : r ≠ 0) {x : R} {f : PowerSeries ℚ}
    (he : tr (-1) x = encode r hr f) (q : Triple n → ℚ) (hne : ∃ p, q p ≠ 0)
    (hq : ∑ p, liftB (encode r hr (mon (q p) p.2.2.val)) *
      dz^[p.1.val] (lowered theta r x p.2.1.val) = 0) : DF f := by
  obtain ⟨j,hj,i,k,hk⟩ := leading_row q hne
  let a := fun p : Triple n => encode r hr (mon (q p) p.2.2.val)
  let g := fun p : Triple n => lowered theta r x p.2.1.val
  have ha : ∀ p : Triple n, p.1.val < j.val → a p = 0 := by
    intro p hp
    simp only [a, hj _ hp, mon, map_zero, zero_mul]
  have eq := peel a g (fun p => p.1.val) j.val ha hq
  have row := selected j (fun p => a p * tr (-1) (g p)) eq
  refine ⟨n,fun l => rowOp (fun t => q (j,l,t)) r l.val, ⟨i,?_⟩,?_⟩
  · exact row_nonzero (v:=fun t => q (j,i,t)) (k:=k) hr hk _
  · apply encode_inj hr
    simp only [row_apply, map_sum, map_mul, map_zero]
    simp only [a, g, tr_lowered hr he, map_mul] at row
    exact row

theorem constant_term_finite : CTfinite := by
  intro r hr a f ha he
  obtain ⟨n,q,hne,hq⟩ := series_relation (fixed_W.mul ha) hr
  have h : tr (-1) (W*a) = encode r hr f := by rw [tr_W, neg_add_cancel, he]
  exact from_relation hr h q hne hq

end Orthant
end

-- Apply the constant term theorem to all eighteen series.

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_00968.main := by
  have ct : Orthant.CTfinite := @Orthant.constant_term_finite
  intro i
  fin_cases i
  · exact Orthant.answerK1 ct
  · exact Orthant.answerK2 ct
  · exact Orthant.answerK3 ct
  · exact Orthant.answerK4 ct
  · exact Orthant.answerK5 ct
  · exact Orthant.answerG1 ct
  · exact Orthant.answerG2 ct
  · exact Orthant.answerG3 ct
  · exact Orthant.answerG4 ct
