import OMAStatements.S_oeis_a365028

-- Problem: A365028: a(n) = Sum_{k = 0..n} (-1)^(n+k) * binomial(n,k)*binomial(n+k-1,n)* binomial(3*n+k-1,n).
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a365028.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A365028

open Finset

def scGood (p e : ℕ) (x : ℚ) : Prop := padicNorm p x ≤ ((p : ℚ)⁻¹)^e

def scF (p i : ℕ) : ℚ := if p ∣ i then 0 else ((i : ℚ)⁻¹)^2

def scH (p L : ℕ) : ℚ := ∑ i ∈ range L, scF p (i+1)

def scQ (p : ℕ) (X : ℚ) (L : ℕ) : ℚ :=
  ∏ i ∈ range L, if p ∣ i+1 then 1 else (1 + X / ((i+1 : ℕ) : ℚ))

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
theorem scZero (e : ℕ) : scGood p e 0 := by
  unfold scGood
  rw [padicNorm.zero]
  positivity

theorem scAdd {e : ℕ} {a b : ℚ} (ha : scGood p e a) (hb : scGood p e b) :
    scGood p e (a+b) := padicNorm.nonarchimedean.trans (max_le ha hb)

theorem scSub {e : ℕ} {a b : ℚ} (ha : scGood p e a) (hb : scGood p e b) :
    scGood p e (a-b) := padicNorm.sub.trans (max_le ha hb)

theorem scMul {e f : ℕ} {a b : ℚ} (ha : scGood p e a) (hb : scGood p f b) :
    scGood p (e+f) (a*b) := by
  unfold scGood at *
  rw [padicNorm.mul, pow_add]
  exact mul_le_mul ha hb (padicNorm.nonneg _) (by positivity)

theorem scMulInt {e : ℕ} {a : ℚ} (ha : scGood p e a) (b : ℤ) :
    scGood p e ((b : ℚ)*a) := by
  have hb : scGood p 0 b := by simpa [scGood] using (padicNorm.of_int (p := p) b)
  simpa using scMul hb ha

theorem scOfInt {e : ℕ} {z : ℤ} : scGood p e z ↔ (p : ℤ)^e ∣ z := by
  simpa [scGood, zpow_neg, inv_pow] using (padicNorm.dvd_iff_norm_le (p := p) (n := e) (z := z)).symm

theorem scNat {e i : ℕ} (h : p^e ∣ i) : scGood p e i := by
  apply (scOfInt (z := (i : ℤ))).mpr
  exact_mod_cast h

theorem scWeak {e f : ℕ} {x : ℚ} (h : scGood p e x) (hf : f ≤ e) : scGood p f x := by
  apply le_trans h
  apply pow_le_pow_of_le_one (by positivity) _ hf
  rw [inv_le_one₀ (by exact_mod_cast hp.out.pos)]
  exact_mod_cast hp.out.one_le

theorem scSum {α : Type*} {s : Finset α} {u : α → ℚ} {e : ℕ}
    (h : ∀ i ∈ s, scGood p e (u i)) : scGood p e (∑ i ∈ s, u i) :=
  padicNorm.sum_le' h (by positivity)

theorem scF_zeroGood (i : ℕ) : scGood p 0 (scF p i) := by
  by_cases hi : p ∣ i
  · simpa [scF, hi] using (scZero 0 (p := p))
  · have h := (padicNorm.nat_eq_one_iff (p := p) i).mpr hi
    simp only [scGood, scF, if_neg hi, inv_eq_one_div, pow_two, padicNorm.div,
      padicNorm.mul, padicNorm.one, h, div_one, one_mul, pow_zero, le_refl]

theorem scF_congr {e a b : ℕ} (he : 0<e) (h : a ≡ b [MOD p^e]) :
    scGood p e (scF p a - scF p b) := by
  have hd := h.dvd_iff (dvd_pow_self p he.ne')
  by_cases ha : p ∣ a
  · simpa [scF, ha, hd.mp ha] using (scZero e (p := p))
  have hb := mt hd.mpr ha
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (fun hz : a=0 => ha (by simp [hz]))
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (fun hz : b=0 => hb (by simp [hz]))
  have hj : scGood p e (((b:ℤ)-(a:ℤ) : ℤ) : ℚ) := by
    apply scOfInt.mpr
    simpa using h.dvd
  push_cast at hj
  have hsum : scGood p 0 ((b:ℚ)+a) := by
    simpa [scGood] using (padicNorm.of_nat (p := p) (b+a))
  have hnum : scGood p e (((b:ℚ)-a)*(b+a)) := by simpa using scMul hj hsum
  have da := (padicNorm.nat_eq_one_iff (p := p) a).mpr ha
  have db := (padicNorm.nat_eq_one_iff (p := p) b).mpr hb
  rw [scF, scF, if_neg ha, if_neg hb]
  rw [show ((a : ℚ)⁻¹)^2 - ((b : ℚ)⁻¹)^2 =
    (((b:ℚ)-a)*(b+a)) / ((a:ℚ)*a*b*b) by field_simp; ring]
  simpa only [scGood, padicNorm.div, padicNorm.mul, da, db, mul_one, div_one] using hnum

theorem scF_double (h5 : 5≤p) (i : ℕ) : 4 * scF p (2*i) = scF p i := by
  have h2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  by_cases h : p ∣ i
  · simp [scF, h, dvd_mul_of_dvd_right h 2]
  · have hh : ¬p ∣ 2*i := fun hd => (hp.out.dvd_mul.mp hd).elim h2 h
    simp only [scF, if_neg h, if_neg hh, Nat.cast_mul, Nat.cast_ofNat, mul_inv_rev]
    ring_nf

/-- Multiplication by two permutes residue classes and scales inverse squares by one fourth. -/
theorem scH_block {e : ℕ} (h5 : 5 ≤ p) (he : 0<e) :
    scGood p e (∑ i ∈ range (p^e), scF p i) := by
  let q := p^e
  let : NeZero q := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let f := fun x : ZMod q => scF p x.val
  have h2 : IsUnit (2 : ZMod q) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow (a := 2) hp.out he).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  let u := h2.unit
  have hu : (u : ZMod q) = 2 := h2.unit_spec
  have hpair (x : ZMod q) : scGood p e (4*f (u.mulLeft x)-f x) := by
    have hc : (u.mulLeft x).val ≡ 2*x.val [MOD p^e] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
      rw [ZMod.natCast_zmod_val, Nat.cast_mul, ZMod.natCast_zmod_val]
      change (u : ZMod q)*x = _
      rw [hu, Nat.cast_ofNat]
    have h := scMulInt (scF_congr he hc) 4
    change scGood p e (4 * (scF p (u.mulLeft x).val - scF p (2*x.val))) at h
    simpa only [mul_sub, scF_double h5] using h
  have hall := scSum (s := univ) (fun i _ => hpair i)
  rw [sum_sub_distrib, ← mul_sum, Equiv.sum_comp] at hall
  rw [show (4:ℚ)*(∑ x, f x)-(∑ x, f x) = 3*(∑ x, f x) by ring] at hall
  have h3 : padicNorm p 3 = 1 :=
    (padicNorm.nat_eq_one_iff (p := p) 3).mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hh : scGood p e (∑ x, f x) := by simpa only [scGood, padicNorm.mul, h3, one_mul] using hall
  let v : Fin q ≃ ZMod q :=
    { toFun := fun i => (i.val : ZMod q)
      invFun := fun x => ⟨x.val, x.val_lt⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := ZMod.natCast_zmod_val }
  change scGood p e (∑ i ∈ range q, scF p i)
  rw [← Fin.sum_univ_eq_sum_range, ← v.sum_comp f] at *
  simpa [v, f, Nat.mod_eq_of_lt, Fin.isLt] using hh

theorem scH_good {e L : ℕ} (h5 : 5 ≤ p) (hd : p^e ∣ L) :
    scGood p e (scH p L) := by
  rcases eq_or_ne e 0 with rfl | he
  · exact scSum fun i _ => scF_zeroGood (i+1)
  have he' : 0 < e := Nat.pos_of_ne_zero he
  obtain ⟨m,rfl⟩ := hd
  have base := scH_block h5 he'
  have full (m : ℕ) : scGood p e (∑ i ∈ range (p^e*m), scF p i) := by
    induction m with
    | zero => simpa using scZero e (p := p)
    | succ m hm =>
      rw [Nat.mul_succ, sum_range_add]
      apply scAdd hm
      have hsum := scSum (s := range (p^e)) (fun i _ => scF_congr (p := p) he'
        (show p^e*m+i ≡ i [MOD p^e] by simp [Nat.ModEq]))
      rw [sum_sub_distrib] at hsum
      convert scAdd hsum base using 1
      all_goals ring
  have hpL : p ∣ p^e*m := dvd_mul_of_dvd_left (dvd_pow_self p he) m
  have shift := sum_range_succ' (scF p) (p^e*m)
  rw [sum_range_succ] at shift
  simp only [show scF p (p^e*m) = 0 by simp [scF, hpL],
    show scF p 0 = 0 by simp [scF], add_zero] at shift
  unfold scH
  rw [← shift]
  exact full m


def scU (p i : ℕ) : ℚ := if p ∣ i then 0 else (i : ℚ)⁻¹

theorem scU_zeroGood (i : ℕ) : scGood p 0 (scU p i) := by
  by_cases hi : p ∣ i
  · simpa [scU, hi] using scZero 0 (p := p)
  · have h := (padicNorm.nat_eq_one_iff (p := p) i).mpr hi
    simp only [scGood, scU, if_neg hi, inv_eq_one_div, padicNorm.div, padicNorm.one, h,
      div_one, pow_zero, le_refl]

omit hp in
theorem scU_sq (i : ℕ) : (scU p i)^2 = scF p i := by
  by_cases h : p ∣ i <;> simp [scU, scF, h]

omit hp in
theorem scQ_expand (X : ℚ) (L : ℕ) :
    scQ p X L = ∏ i ∈ range L, (1+X*scU p (i+1)) := by
  apply prod_congr rfl
  intro i hi
  by_cases h : p ∣ i+1 <;> simp [scU, h, div_eq_mul_inv]

theorem scProdFst {A : ℚ} {d m : ℕ} (hA : scGood p d A)
    (f : ℕ → ℚ) (hf : ∀ i < m, scGood p 0 (f i)) :
    scGood p d ((∏ i ∈ range m, (1+A*f i))-1) := by
  induction m with
  | zero => simpa using scZero d (p := p)
  | succ m ih =>
    have hprev := ih (fun i hi => hf i (by omega))
    let P := ∏ i ∈ range m, (1+A*f i)
    change scGood p d (P-1) at hprev
    have hone : scGood p 0 1 := by simp only [scGood, padicNorm.one, pow_zero, le_refl]
    have hP0 := scAdd (scWeak hprev (Nat.zero_le _)) hone
    rw [sub_add_cancel] at hP0
    have hAf : scGood p d (A*f m) := by simpa using scMul hA (hf m (by omega))
    have ht : scGood p d ((A*f m)*P) := by simpa using scMul hAf hP0
    rw [prod_range_succ]
    change scGood p d (P*(1+A*f m)-1)
    convert scAdd hprev ht using 1
    all_goals ring

theorem scProdSnd {A : ℚ} {d m : ℕ} (hA : scGood p d A)
    (f : ℕ → ℚ) (hf : ∀ i < m, scGood p 0 (f i)) :
    scGood p (d+d) (((∏ i ∈ range m, (1+A*f i))-1) - A*(∑ i ∈ range m, f i)) := by
  induction m with
  | zero => simpa using scZero (d+d) (p := p)
  | succ m ih =>
    have hprefix := fun i (hi : i < m) => hf i (by omega)
    have herr := ih hprefix
    have hprev := scProdFst hA f hprefix
    have hAf : scGood p d (A*f m) := by simpa using scMul hA (hf m (by omega))
    have htot := scAdd herr (scMul hprev hAf)
    rw [prod_range_succ, sum_range_succ]
    convert htot using 1
    all_goals ring

omit hp in
theorem scU_pair {L i : ℕ} (hL : p ∣ L) (hi : i ≤ L) :
    scU p i + scU p (L-i) = (L:ℚ)*scU p i*scU p (L-i) := by
  have hd : p ∣ L-i ↔ p ∣ i := by
    constructor
    · intro h
      have ht := Nat.dvd_sub hL h
      rwa [Nat.sub_sub_self hi] at ht
    · exact Nat.dvd_sub hL
  by_cases h : p ∣ i
  · simp [scU, h, hd.mpr h]
  have h' := mt hd.mp h
  have ha : (i:ℚ) ≠ 0 := by exact_mod_cast (fun hz : i=0 => h (by simp [hz]))
  have hb : ((L-i : ℕ):ℚ) ≠ 0 := by exact_mod_cast (fun hz : L-i=0 => h' (by simp [hz]))
  simp only [scU, if_neg h, if_neg h']
  field_simp
  push_cast [Nat.cast_sub hi]
  ring

/-- Reflect unit indices in the endpoint before expanding the product. -/
theorem scReflection {L : ℕ} (hL : p ∣ L) (X : ℚ) :
    (scQ p X L)^2 = ∏ i ∈ range L,
      (1+X*((L:ℚ)+X)*(scU p (i+1)*scU p (L-(i+1)))) := by
  cases L with
  | zero => simp [scQ]
  | succ l =>
    rw [scQ_expand, prod_range_succ, prod_range_succ]
    simp only [show scU p (l+1) = 0 by simp [scU, hL], mul_zero, add_zero,
      zero_mul, mul_one]
    let f := fun i : ℕ => 1+X*scU p (i+1)
    have hrev : (∏ i ∈ range l, f i) = ∏ i ∈ range l, f (l-1-i) :=
      (prod_range_reflect f l).symm
    change (∏ i ∈ range l, f i)^2 = _
    rw [pow_two]
    conv_lhs => rhs; rw [hrev]
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have hidx : l-1-i+1 = l+1-(i+1) := by omega
    dsimp only [f]
    rw [hidx]
    have hpair := scU_pair (p := p) hL (i := i+1) (by omega)
    linear_combination X*hpair

theorem scUnitStrip {y : ℚ} {e : ℕ} (h5 : 5≤p) (h1 : scGood p 1 (y-1))
    (hs : scGood p e (y^2-1)) : scGood p e (y-1) := by
  have hn2 : padicNorm p 2 = 1 :=
    (padicNorm.nat_eq_one_iff (p := p) 2).mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hlt : padicNorm p (y-1) < 1 := by
    apply lt_of_le_of_lt h1
    rw [pow_one, inv_lt_one₀ (by exact_mod_cast hp.out.pos)]
    exact_mod_cast hp.out.one_lt
  have hunit : padicNorm p (y+1)=1 := by
    rw [show y+1=(y-1)+2 by ring, padicNorm.add_eq_max_of_ne (by rw [hn2]; exact ne_of_lt hlt),
      hn2, max_eq_right hlt.le]
  rw [show y^2-1=(y-1)*(y+1) by ring, scGood, padicNorm.mul, hunit, mul_one] at hs
  exact hs

theorem scQ_good {r t L : ℕ} (h5 : 5 ≤ p) (ht : 0 < t) (htr : t ≤ r)
    (hd : p^t ∣ L) (X : ℚ) (hX : scGood p r X) :
    scGood p (r+2*t) (scQ p X L - 1) := by
  let A := X*((L:ℚ)+X)
  let f := fun i : ℕ => scU p (i+1)*scU p (L-(i+1))
  have hL := scNat hd
  have hLp : p ∣ L := (dvd_pow_self p ht.ne').trans hd
  have hA : scGood p (r+t) A := scMul hX (scAdd hL (scWeak hX htr))
  have hf (i : ℕ) : scGood p 0 (f i) := by
    exact scMul (scU_zeroGood (i+1)) (scU_zeroGood (L-(i+1)))
  have hpair (i : ℕ) (hi : i ∈ range L) : scGood p t (f i + scF p (i+1)) := by
    have hi' := mem_range.mp hi
    have hh := scU_pair (p := p) hLp (i := i+1) (by omega)
    have hm : scGood p t (((L:ℚ)*(f i))*scU p (i+1)) := by
      simpa using scMul (scMul hL (hf i)) (scU_zeroGood (i+1))
    rw [← scU_sq]
    have heq : f i + (scU p (i+1))^2 = ((L:ℚ)*(f i))*scU p (i+1) := by
      dsimp [f]
      linear_combination scU p (i+1)*hh
    rwa [heq]
  have hfs := scSum hpair
  rw [sum_add_distrib] at hfs
  have hsum : scGood p t (∑ i ∈ range L, f i) := by
    have hs := scSub hfs (scH_good h5 hd)
    simpa only [scH, add_sub_cancel_right] using hs
  have he1 := scProdSnd (m := L) hA f (fun i _ => hf i)
  have he2 := scMul hA hsum
  have hQ : scGood p (r+2*t) ((scQ p X L)^2-1) := by
    rw [scReflection hLp X]
    have hz := scAdd (scWeak he1 (show r+2*t ≤ (r+t)+(r+t) by omega))
      (scWeak he2 (show r+2*t ≤ (r+t)+t by omega))
    simpa only [sub_add_cancel] using hz
  apply scUnitStrip h5 _ hQ
  rw [scQ_expand]
  exact scWeak (scProdFst hX _ (fun i _ => scU_zeroGood (i+1))) (by omega)

end A365028

namespace A365028

open Finset

def U (n k : ℕ) : ℤ :=
  (-1 : ℤ)^(k-1) * (n-1).choose (k-1) * (n+(k-1)).choose (k-1)

def G (n k : ℕ) : ℤ := (3*n+k-1).choose n

def B (n k : ℕ) : ℤ := U n k * G n k

def K (n k : ℕ) : ℤ :=
  3 * (-1 : ℤ)^(k-1) * n.choose k * (n+k).choose k * (3*n+k-1).choose (n-1)

def T (n k : ℕ) : ℤ :=
  (-1 : ℤ)^(k-1) * n.choose k * (n+k-1).choose n * G n k

theorem chooseAdvance (a i : ℕ) :
    ((a+i+1).choose (i+1) : ℤ) * ((i:ℤ)+1) =
      ((a:ℤ)+i+1) * (a+i).choose i := by
  exact_mod_cast (Nat.add_one_mul_choose_eq (a+i) i).symm

theorem chooseLower (a i : ℕ) (h : i ≤ a) :
    (a.choose (i+1) : ℤ) * ((i:ℤ)+1) = (a.choose i : ℤ) * ((a:ℤ)-i) := by
  have e := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq a i)
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h] using e

theorem uStep {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (k:ℤ)^2 * U n (k+1) = ((k:ℤ)^2-(n:ℤ)^2) * U n k := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h1 := chooseLower a i (by omega)
  have h2 := chooseAdvance (a+1) i
  push_cast at h2
  simp only [U, Nat.add_sub_cancel, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one,
    ← Nat.add_assoc, pow_succ (-1:ℤ) i]
  linear_combination -(-1:ℤ)^i *
    (((a+1+i+1).choose (i+1):ℤ)*((i:ℤ)+1)*h1 +
      (a.choose i : ℤ)*((a:ℤ)-i)*h2)

theorem gStep {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (2*(n:ℤ)+k)*G n (k+1) = (3*(n:ℤ)+k)*G n k := by
  have h := Nat.choose_mul_succ_eq (3*n+k-1) n
  rw [show 3*n+k-1+1 = 3*n+k by omega, show 3*n+k-n = 2*n+k by omega] at h
  have e := congrArg (Nat.cast : ℕ → ℤ) h
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at e
  unfold G
  rw [show 3*n+(k+1)-1 = 3*n+k by omega]
  linear_combination -e

theorem tStep {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (k:ℤ) * T n k = n * B n k := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.add_one_mul_choose_eq a i)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  simp only [T, B, U, Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    show a+1+(i+1)-1 = a+1+i by omega, Nat.choose_symm_add (a := a+1) (b := i)]
  linear_combination -(-1:ℤ)^i * ((a+1+i).choose i : ℤ) * G (a+1) (i+1) * h

theorem kStep {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (k:ℤ)^2 * (2*(n:ℤ)+k) * K n k =
      3*(n:ℤ)^2*(n+k)*B n k := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let m := 3*(a+1)+(i+1)-1
  have h1 := congrArg (Nat.cast : ℕ → ℤ) (Nat.add_one_mul_choose_eq a i).symm
  have h2 := chooseAdvance (a+1) i
  push_cast at h2
  have h3 := chooseLower m a (by dsimp [m]; omega)
  have hm : (m:ℤ)-a = 2*((a:ℤ)+1)+(i+1) := by
    dsimp [m]
    ring
  rw [hm] at h3
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h1
  simp only [K, B, U, G, Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    ← Nat.add_assoc]
  dsimp [m] at h3
  linear_combination 3*(-1:ℤ)^i *
    ((((a+1+i+1).choose (i+1):ℤ))*((i:ℤ)+1)*(2*((a:ℤ)+1)+(i+1))*
       ((3*(a+1)+i).choose a : ℤ)*h1 +
     ((a:ℤ)+1)*(a.choose i : ℤ)*(2*((a:ℤ)+1)+(i+1))*((3*(a+1)+i).choose a : ℤ)*h2 -
     ((a:ℤ)+1)*(a.choose i : ℤ)*((a:ℤ)+1+i+1)*((a+1+i).choose i : ℤ)*h3)

theorem telescopeTerm {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    T n k = K n k + B n (k+1) - B n k := by
  have hn : 1 ≤ n := by omega
  have u := uStep hk hkn
  have g := gStep hn hk
  have b : (k:ℤ)^2*(2*(n:ℤ)+k)*B n (k+1) =
      ((k:ℤ)^2-(n:ℤ)^2)*(3*(n:ℤ)+k)*B n k := by
    unfold B
    linear_combination (2*(n:ℤ)+k)*G n (k+1)*u + ((k:ℤ)^2-(n:ℤ)^2)*U n k*g
  apply mul_left_cancel₀ (by positivity : (k:ℤ)^2*(2*(n:ℤ)+k) ≠ 0)
  linear_combination (k:ℤ)*(2*(n:ℤ)+k)*tStep hk hn - kStep hk hn - b

/-- The boundary term comes from the first value of the telescoping product. -/
theorem transform {n : ℕ} (hn : 1 ≤ n) :
    OMA.S_oeis_a365028.a n =
      (-1:ℤ)^(n+1) * ((∑ i ∈ range n, K n (i+1)) - (3*n).choose n) := by
  have hsum (m : ℕ) (hm : m ≤ n) :
      ∑ i ∈ range m, T n (i+1) =
        (∑ i ∈ range m, K n (i+1)) + B n (m+1) - B n 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ, ih (by omega), telescopeTerm (by omega) (by omega : m+1 ≤ n)]
      ring
  have e0 : B n 1 = (3*n).choose n := by simp [B, U, G]
  have en : B n (n+1) = 0 := by
    simp [B, U, Nat.choose_eq_zero_of_lt (by omega : n-1<n)]
  unfold OMA.S_oeis_a365028.a
  rw [sum_range_succ' , show (n+0-1).choose n = 0 from Nat.choose_eq_zero_of_lt (by omega)]
  simp only [mul_zero, zero_mul, Nat.cast_zero, add_zero]
  have htot := hsum n (le_refl n)
  rw [en, add_zero, e0] at htot
  rw [← htot, mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [T, G, Nat.add_sub_cancel, Nat.cast_mul, ← mul_assoc, ← pow_add]
  rw [show n+(i+1) = n+1+i by omega]


def fullProduct (x : ℚ) (l : ℕ) : ℚ := ∏ i ∈ range l, (1+x/(i:ℚ))

theorem positiveProduct (n l : ℕ) :
    fullProduct n (l+1) = ((n+l).choose l : ℚ) := by
  induction l with
  | zero => simp [fullProduct]
  | succ l ih =>
    rw [fullProduct, prod_range_succ]
    change fullProduct n (l+1) * _ = _
    rw [ih, ← Nat.add_assoc]
    have he : (((n+l+1).choose (l+1) : ℕ) : ℚ)*((l:ℚ)+1) =
        ((n:ℚ)+l+1)*((n+l).choose l : ℚ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq (n+l) l).symm
    push_cast
    field_simp
    linear_combination -he

theorem negativeProduct {n l : ℕ} (h : l < n) :
    fullProduct (-(n:ℚ)) (l+1) = (-1:ℚ)^l * (n-1).choose l := by
  induction l with
  | zero => simp [fullProduct]
  | succ l ih =>
    rw [fullProduct, prod_range_succ]
    change fullProduct (-(n:ℚ)) (l+1) * _ = _
    rw [ih (by omega),pow_succ]
    have he := congrArg (Int.cast : ℤ → ℚ) (chooseLower (n-1) l (by omega))
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at he ⊢
    field_simp
    linear_combination he

theorem signedProduct {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (-1:ℚ)^(k-1)*n.choose k = (n:ℚ)/k * fullProduct (-(n:ℚ)) k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [negativeProduct (by omega : l < n)]
  have h := Nat.add_one_mul_choose_eq (n-1) l
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
  have e := congrArg (Nat.cast : ℕ → ℚ) h
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at e
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  field_simp
  linear_combination -e

theorem thirdProduct {n k : ℕ} (hn : 0 < n) :
    ((3*n+k-1).choose (n-1):ℚ) = (n:ℚ)/(3*n+k)* fullProduct n (2*n+k+1) := by
  rw [positiveProduct, show n+(2*n+k)=3*n+k by omega,
      ← Nat.choose_symm_of_eq_add (a := n) (b := 2*n+k) (by omega : 3*n+k=n+(2*n+k))]
  have e := Nat.add_one_mul_choose_eq (3*n+k-1) (n-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 3*n+k), Nat.sub_add_cancel (by omega : 1 ≤ n)] at e
  have h := congrArg (Nat.cast : ℕ → ℚ) e
  push_cast at h
  field_simp
  linear_combination h

theorem kProduct {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (K n k : ℚ) =
      3*((n:ℚ)/k)*fullProduct (-(n:ℚ)) k * fullProduct n (k+1) *
      ((n:ℚ)/(3*n+k)) * fullProduct n (2*n+k+1) := by
  simp only [K,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat,Int.cast_neg,Int.cast_one]
  rw [← positiveProduct n k, thirdProduct (by omega : 0 < n)]
  linear_combination 3*fullProduct n (k+1)*((n:ℚ)/(3*n+k))*fullProduct n (2*n+k+1)*
    signedProduct hk hkn

theorem multipleProd {R : Type*} [CommMonoid R] (p m : ℕ) (hp : 0 < p) (f : ℕ → R) :
    (∏ i ∈ range (p*m), (if p ∣ i then f i else 1)) = ∏ j ∈ range m, f (p*j) := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  let p := q+1
  change (∏ i ∈ range (p*m), (if p ∣ i then f i else 1)) = ∏ j ∈ range m, f (p*j)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, prod_range_add, ih]
    conv_rhs => rw [prod_range_succ]
    congr 1
    rw [show p=q+1 by rfl, prod_range_succ']
    have e : (∏ i ∈ range q, (if p ∣ p*m+(i+1) then f (p*m+(i+1)) else 1)) = 1 := by
      apply prod_eq_one
      intro i hi
      have hi' := mem_range.mp hi
      have hnd : ¬ p ∣ i+1 := Nat.not_dvd_of_pos_of_lt (by omega) (by dsimp [p]; omega)
      simp only [Nat.dvd_add_right (dvd_mul_right p m), if_neg hnd]
    change (∏ i ∈ range q, (if p ∣ p*m+(i+1) then f (p*m+(i+1)) else 1)) * _ = f (p*m)
    rw [e,one_mul]
    simp [p]

theorem scaleProduct {p : ℕ} (hp : 0 < p) (x : ℚ) (j : ℕ) :
    fullProduct ((p:ℚ)*x) (p*j) = fullProduct x j * scQ p ((p:ℚ)*x) (p*j) := by
  let f (i : ℕ) := 1+(p:ℚ)*x/i
  have a := multipleProd p j hp f
  have split : fullProduct ((p:ℚ)*x) (p*j) =
      (∏ i ∈ range (p*j), (if p ∣ i then f i else 1)) *
      (∏ i ∈ range (p*j), (if p ∣ i then 1 else f i)) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases h : p ∣ i <;> simp [h,f]
  rw [split,a]
  congr 1
  · apply prod_congr rfl
    intro i _
    simp [f, mul_div_mul_left, (by positivity : (p:ℚ) ≠ 0)]
  · let g (i : ℕ) := if p ∣ i then (1:ℚ) else f i
    have e := prod_range_succ' g (p*j)
    rw [prod_range_succ] at e
    have hz : g 0 = 1 := by simp [g]
    have hm : g (p*j) = 1 := by simp [g]
    rw [hz,hm,mul_one,mul_one] at e
    simpa [g,f,scQ] using e

theorem scaleProductSucc {p : ℕ} (hp : 0 < p) (x : ℚ) (j : ℕ) :
    fullProduct ((p:ℚ)*x) (p*j+1) = fullProduct x (j+1) * scQ p ((p:ℚ)*x) (p*j) := by
  simp only [fullProduct,prod_range_succ]
  change fullProduct ((p:ℚ)*x) (p*j) * _ = fullProduct x j * _ * _
  rw [scaleProduct hp]
  simp only [Nat.cast_mul,mul_div_mul_left _ _ (by positivity : (p:ℚ) ≠ 0)]
  ring

/-- Removing the factors indexed by multiples of p leaves three unit products. -/
theorem scaleK {p m j : ℕ} (hp : 0 < p) (hj : 1 ≤ j) (hm : j ≤ m) :
    (K (p*m) (p*j) : ℚ) = (K m j : ℚ) *
      scQ p (-(↑(p*m):ℚ)) (p*j) * scQ p (↑(p*m):ℚ) (p*j) *
      scQ p (↑(p*m):ℚ) (2*(p*m)+p*j) := by
  rw [kProduct (Nat.mul_pos hp hj) (Nat.mul_le_mul_left p hm), kProduct hj hm,
    show 2*(p*m)+p*j = p*(2*m+j) by ring]
  push_cast
  rw [← mul_neg, scaleProduct hp, scaleProductSucc hp, scaleProductSucc hp]
  have ep : (p:ℚ) ≠ 0 := by positivity
  have e : 3*((p:ℚ)*m)+p*j = p*(3*(m:ℚ)+j) := by ring
  rw [e, mul_div_mul_left _ _ ep,mul_div_mul_left _ _ ep]
  ring

theorem scaleBoundary {p : ℕ} (hp : 0 < p) (m : ℕ) :
    ((3*(p*m)).choose (p*m):ℚ) = ((3*m).choose m:ℚ) * scQ p (↑(p*m):ℚ) (2*(p*m)) := by
  have e := scaleProductSucc hp (m:ℚ) (2*m)
  rw [← Nat.cast_mul, positiveProduct,positiveProduct] at e
  rw [show p*(2*m)=2*(p*m) by ring,show p*m+2*(p*m)=3*(p*m) by omega,
    show m+2*m=3*m by omega] at e
  rw [Nat.choose_symm_of_eq_add (a := p*m) (b := 2*(p*m)) (by omega : 3*(p*m)=p*m+2*(p*m)),
    Nat.choose_symm_of_eq_add (a := m) (b := 2*m) (by omega : 3*m=m+2*m)]
  exact e


section
variable {p : ℕ} [hp : Fact p.Prime]

theorem vb_int (z : ℤ) : scGood p 0 z := by simpa [scGood] using padicNorm.of_int (p := p) z

theorem vb_mul0 {a : ℕ} {x y : ℚ} (h : scGood p a x) (g : scGood p 0 y) :
    scGood p a (x*y) := by simpa using scMul h g

omit hp in
theorem vb_neg {a : ℕ} {x : ℚ} (h : scGood p a x) : scGood p a (-x) := by simpa [scGood] using h

omit hp in
theorem normIndex {k : ℕ} (hk : 0 < k) :
    padicNorm p (k:ℚ) = (p:ℚ)⁻¹^(padicValNat p k) := by
  rw [padicNorm.eq_zpow_of_nonzero (by positivity : (k:ℚ) ≠ 0)]
  simp [padicValRat.of_nat,zpow_neg,inv_pow]

theorem normShift {n k r : ℕ} (c : ℕ) (hn : scGood p r n) (hk : 0 < k)
    (h : padicValNat p k < r) :
    padicNorm p ((c:ℚ)*n+k) = (p:ℚ)⁻¹^(padicValNat p k) := by
  have vi := normIndex (p := p) hk
  have hb : scGood p r ((c:ℚ)*n) := by
    rw [mul_comm]
    exact vb_mul0 hn (vb_int (c:ℤ))
  have hp1 : 1 < (p:ℚ) := by exact_mod_cast hp.out.one_lt
  have lt : padicNorm p ((c:ℚ)*n) < padicNorm p k := by
    rw [vi]
    exact lt_of_le_of_lt hb (pow_lt_pow_right_of_lt_one₀ (by positivity) (by exact (inv_lt_one₀ (by positivity)).mpr hp1) h)
  rw [padicNorm.add_eq_max_of_ne lt.ne, max_eq_right lt.le, vi]

theorem ratioBound {n k r : ℕ} (c : ℕ) (hn : scGood p r n) (hk : 0 < k)
    (h : padicValNat p k < r) :
    scGood p (r-padicValNat p k) ((n:ℚ)/((c:ℚ)*n+k)) := by
  unfold scGood
  rw [padicNorm.div,normShift c hn hk h,div_le_iff₀ (by have := hp.out.pos; positivity),
    ← pow_add,Nat.sub_add_cancel h.le]
  exact hn

theorem bDifference {n k r : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hv : scGood p r n) :
    scGood p (r - min r (padicValNat p k)) ((B n (k+1) : ℚ)-B n k) := by
  by_cases h : padicValNat p k < r
  · rw [min_eq_right h.le]
    have q0 := ratioBound 0 hv hk h
    simp only [Nat.cast_zero,zero_mul,zero_add] at q0
    have q2 := ratioBound 2 hv hk h
    norm_num only [Nat.cast_ofNat] at q2
    have du : (U n (k+1):ℚ)-U n k = -(((n:ℚ)/k)*((n:ℚ)/k)*(U n k:ℚ)) := by
      have e := congrArg (Int.cast : ℤ → ℚ) (uStep hk hkn)
      push_cast at e
      field_simp
      linear_combination e
    have dg : (G n (k+1):ℚ)-G n k = (n:ℚ)/(2*n+k)*(G n k:ℚ) := by
      have e := congrArg (Int.cast : ℤ → ℚ) (gStep hn hk)
      push_cast at e
      field_simp
      linear_combination e
    have vdu := vb_neg (vb_mul0 (vb_mul0 q0 (scWeak q0 (Nat.zero_le _))) (vb_int (U n k)))
    have vdg := vb_mul0 q2 (vb_int (G n k))
    rw [← du] at vdu
    rw [← dg] at vdg
    convert scAdd (vb_mul0 vdu (vb_int (G n (k+1)))) (vb_mul0 vdg (vb_int (U n k))) using 1
    push_cast [B]
    ring
  · rw [min_eq_left (by omega),Nat.sub_self]
    exact scSub (vb_int _) (vb_int _)

omit hp in
theorem abel {n : ℕ} (l : ℕ) :
    (∑ i ∈ range l, scF p (i+1)*(B n (i+1):ℚ)) =
      scH p l * (B n (l+1):ℚ) +
      ∑ i ∈ range l, scH p (i+1)*((B n (i+1):ℚ)-B n (i+2)) := by
  induction l with
  | zero => simp [scH]
  | succ l ih =>
    have hh : scH p (l+1) = scH p l + scF p (l+1) := sum_range_succ _ _
    rw [sum_range_succ,ih]
    conv_rhs => rhs; rw [sum_range_succ]
    simp only [hh]
    ring

theorem unitApprox {n k r : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hr : 0 < r)
    (hv : scGood p r n) (hu : ¬p ∣ k) :
    scGood p (3*r) ((K n k : ℚ) - (3*(n:ℚ)^2)*(scF p k*(B n k:ℚ))) := by
  have v0 := padicValNat.eq_zero_of_not_dvd hu
  have vk := (padicNorm.nat_eq_one_iff (p := p) k).mpr hu
  have vs := normShift 2 hv hk (by omega : padicValNat p k < r)
  simp only [v0,pow_zero,Nat.cast_ofNat] at vs
  have e := congrArg (Int.cast : ℤ → ℚ) (kStep hk hn)
  push_cast at e
  have id : (K n k : ℚ) - (3*(n:ℚ)^2)*(scF p k*(B n k:ℚ)) =
      (n:ℚ)*(n:ℚ)*(n:ℚ)*(-3*(B n k:ℚ))/(k*k*(2*n+k)) := by
    simp only [scF,if_neg hu]
    field_simp
    linear_combination e
  rw [id]
  have e3 := scMul (scMul hv hv) hv
  have ef : scGood p 0 (-3*(B n k:ℚ)) := by exact_mod_cast vb_int (p := p) (-3*B n k)
  have en := vb_mul0 e3 ef
  unfold scGood at *
  have den : padicNorm p ((k:ℚ)*k*(2*n+k)) = 1 := by simp only [padicNorm.mul,vk,vs,one_mul]
  rw [padicNorm.div, den,div_one,show 3*r = r+r+r by omega]
  exact en

/-- Partial summation supplies the third power of the large scale in the unit-index sum. -/
theorem unitSum {n r : ℕ} (hn : 1 ≤ n) (hr : 0 < r) (hd : p^r ∣ n)
    (hh : ∀ k t : ℕ, p^t ∣ k → scGood p t (scH p k)) :
    (p:ℤ)^(3*r) ∣ ∑ i ∈ range n, (if p ∣ i+1 then 0 else K n (i+1)) := by
  have hv := scNat hd
  have hb : B n (n+1) = 0 := by simp [B,U,Nat.choose_eq_zero_of_lt (by omega : n-1<n)]
  have hAb : scGood p r (∑ i ∈ range n, scF p (i+1)*(B n (i+1):ℚ)) := by
    rw [abel,hb,Int.cast_zero,mul_zero,zero_add]
    apply scSum
    intro i hi
    let t := min r (padicValNat p (i+1))
    have ht : t ≤ r := min_le_left _ _
    have hdiv : p^t ∣ i+1 := (padicValNat_dvd_iff_le (by omega)).mpr (min_le_right _ _)
    have hdB := bDifference hn (by omega : 1 ≤ i+1) (mem_range.mp hi) hv
    have hx := scMul (hh (i+1) t hdiv) (vb_neg hdB)
    rw [show r = t+(r-t) by omega]
    simpa only [neg_sub] using hx
  have hmain := scMul (vb_mul0 (scMul hv hv) (vb_int (p := p) 3)) hAb
  have hdiff : scGood p (3*r) (∑ i ∈ range n,
      ((((if p ∣ i+1 then 0 else K n (i+1)):ℤ):ℚ) -
        (3*(n:ℚ)^2)*(scF p (i+1)*(B n (i+1):ℚ)))) := by
    apply scSum
    intro i hi
    by_cases h : p ∣ i+1
    · simpa [scF,h] using scZero (p := p) (3*r)
    · simpa only [if_neg h] using unitApprox hn (by omega : 1 ≤ i+1) hr hv h
  rw [sum_sub_distrib,← mul_sum] at hdiff
  apply scOfInt.mp
  push_cast
  have hmain' : scGood p (3*r) ((3*(n:ℚ)^2) *
      ∑ i ∈ range n, scF p (i+1)*(B n (i+1):ℚ)) := by
    convert hmain using 1
    all_goals ring
  have htotal := scAdd hdiff hmain'
  rw [sub_add_cancel] at htotal
  simpa only [apply_ite,Int.cast_zero] using htotal
end

end A365028
namespace A365028

open Finset

section
variable {p : ℕ} [hp : Fact p.Prime]

theorem alignPair {x y : ℚ} {d : ℕ} (hx : scGood p d (x-1)) (hy : scGood p d (y-1)) :
    scGood p d (x*y-1) := by
  have h1 : scGood p 0 1 := by simp only [scGood, padicNorm.one, pow_zero, le_refl]
  have hy0 := scAdd (scWeak hy (Nat.zero_le _)) h1
  rw [sub_add_cancel] at hy0
  have hterm : scGood p d ((x-1)*y) := by simpa using scMul hx hy0
  convert scAdd hterm hy using 1
  all_goals ring

theorem kGain {r m j : ℕ} (hd : p^r ∣ m) (hj : 1 ≤ j) (hjm : j ≤ m) :
    scGood p (2*(r-min r (padicValNat p j))) (K m j : ℚ) := by
  by_cases h : padicValNat p j < r
  · rw [min_eq_right h.le]
    have h0 := ratioBound 0 (scNat hd) hj h
    simp only [Nat.cast_zero,zero_mul,zero_add] at h0
    have h3 := ratioBound 3 (scNat hd) hj h
    norm_num only [Nat.cast_ofNat] at h3
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hneg : scGood p 0 (fullProduct (-(m:ℚ)) (l+1)) := by
      rw [negativeProduct (by omega : l < m)]
      have hZ := vb_int (p := p) ((-1:ℤ)^l*((m-1).choose l : ℤ))
      push_cast at hZ
      exact hZ
    have hpos (b : ℕ) : scGood p 0 (fullProduct (m:ℚ) (b+1)) := by
      rw [positiveProduct]
      exact scNat (by simp : p^0 ∣ (m+b).choose b)
    have hmain := scMul h0 h3
    have hcoef : scGood p 0 (3 * fullProduct (-(m:ℚ)) (l+1) *
        fullProduct m ((l+1)+1)*fullProduct m (2*m+(l+1)+1)) :=
      scMul (scMul (scMul (show scGood p 0 3 from vb_int (p := p) 3) hneg) (hpos _)) (hpos _)
    have hfull := scMul hmain hcoef
    rw [kProduct hj hjm]
    convert hfull using 1
    all_goals ring
  · rw [min_eq_left (by omega), Nat.sub_self, mul_zero]
    exact vb_int _

/-- The small-scale coefficient supplies the powers absent from short unit products. -/
theorem aligned {r m j : ℕ} (h5 : 5 ≤ p) (hd : p^r ∣ m) (hj : 1 ≤ j) (hjm : j ≤ m) :
    (p:ℤ)^(3*(r+1)) ∣ K (p*m) (p*j) - K m j := by
  let s := min r (padicValNat p j)
  have hs : s ≤ r := min_le_left _ _
  have hs' : s ≤ padicValNat p j := min_le_right _ _
  have hdj : p^s ∣ j := (padicValNat_dvd_iff_le (by omega : j ≠ 0)).mpr hs'
  have hdN : p^(r+1) ∣ p*m := by rw [pow_succ']; exact Nat.mul_dvd_mul_left _ hd
  have hdK : p^(s+1) ∣ p*j := by rw [pow_succ']; exact Nat.mul_dvd_mul_left _ hdj
  have hdN' : p^(s+1) ∣ p*m := (pow_dvd_pow p (Nat.succ_le_succ hs)).trans hdN
  have hdL : p^(s+1) ∣ 2*(p*m)+p*j := dvd_add (dvd_mul_of_dvd_right hdN' 2) hdK
  have hN := scNat hdN
  have hNneg : scGood p (r+1) (-((p*m:ℕ):ℚ)) := vb_neg hN
  have hq1 := scQ_good h5 (Nat.zero_lt_succ s) (Nat.succ_le_succ hs) hdK _ hNneg
  have hq2 := scQ_good h5 (Nat.zero_lt_succ s) (Nat.succ_le_succ hs) hdK _ hN
  have hq3 := scQ_good h5 (Nat.zero_lt_succ s) (Nat.succ_le_succ hs) hdL _ hN
  have hqs := alignPair (alignPair hq1 hq2) hq3
  have he := scMul (kGain hd hj hjm) hqs
  apply scOfInt.mp
  rw [Int.cast_sub,scaleK hp.out.pos hj hjm]
  change scGood p (3*(r+1)) ((K m j:ℚ)*scQ p (-((p*m:ℕ):ℚ)) (p*j)*
    scQ p ((p*m:ℕ):ℚ) (p*j)*scQ p ((p*m:ℕ):ℚ) (2*(p*m)+p*j)-(K m j:ℚ))
  change scGood p (2*(r-s)+((r+1)+2*(s+1))) _ at he
  rw [show 3*(r+1) = 2*(r-s)+((r+1)+2*(s+1)) by omega]
  convert he using 1
  all_goals ring

theorem boundary {r m : ℕ} (h5 : 5 ≤ p) (hd : p^r ∣ m) :
    (p:ℤ)^(3*(r+1)) ∣ ((3*(p*m)).choose (p*m):ℤ) - ((3*m).choose m:ℤ) := by
  have hdN : p^(r+1) ∣ p*m := by rw [pow_succ']; exact Nat.mul_dvd_mul_left _ hd
  have hq := scQ_good h5 (Nat.zero_lt_succ r) (le_refl (r+1)) (dvd_mul_of_dvd_right hdN 2)
    _ (scNat hdN)
  have he := scMulInt hq (((3*m).choose m):ℤ)
  apply scOfInt.mp
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,scaleBoundary hp.out.pos m]
  change scGood p (3*(r+1)) (((3*m).choose m:ℚ)*scQ p ((p*m:ℕ):ℚ) (2*(p*m))-((3*m).choose m:ℚ))
  simp only [Int.cast_natCast] at he
  rw [show 3*(r+1) = (r+1)+2*(r+1) by omega]
  convert he using 1
  all_goals ring

end

end A365028

namespace A365028

open Finset

theorem multipleSum {p : ℕ} (hp : 0 < p) (m : ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ range (p*m), (if p ∣ i+1 then f (i+1) else 0)) =
      ∑ j ∈ range m, f (p*(j+1)) := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    conv_rhs => rw [sum_range_succ]
    congr 1
    rw [sum_range_succ]
    have h0 : (∑ i ∈ range q,
        (if q+1 ∣ (q+1)*m+i+1 then f ((q+1)*m+i+1) else 0)) = 0 := by
      apply sum_eq_zero
      intro i hi
      have hi' := mem_range.mp hi
      have hnd : ¬q+1 ∣ i+1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      rw [Nat.add_assoc, if_neg (mt (Nat.dvd_add_right (dvd_mul_right (q+1) m)).mp hnd)]
    rw [h0,zero_add,show (q+1)*m+q+1 = (q+1)*(m+1) by ring]
    simp

theorem combine {p m r : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) (hm : 1 ≤ m)
    (ha : ∀ j : ℕ, 1 ≤ j → j ≤ m → (p:ℤ)^(3*(r+1)) ∣ K (p*m) (p*j) - K m j)
    (hb : (p:ℤ)^(3*(r+1)) ∣ ((3*(p*m)).choose (p*m):ℤ) - ((3*m).choose m:ℤ))
    (hu : (p:ℤ)^(3*(r+1)) ∣ ∑ i ∈ range (p*m), (if p ∣ i+1 then 0 else K (p*m) (i+1))) :
    (p:ℤ)^(3*(r+1)) ∣ OMA.S_oeis_a365028.a (p*m)-OMA.S_oeis_a365028.a m := by
  let d : ℤ := (p:ℤ)^(3*(r+1))
  have hd : d ∣ (∑ j ∈ range m, K (p*m) (p*(j+1))) - ∑ j ∈ range m, K m (j+1) := by
    rw [←sum_sub_distrib]
    exact Finset.dvd_sum fun j hj => ha _ (by omega) (mem_range.mp hj)
  have hsplit : (∑ i ∈ range (p*m), K (p*m) (i+1)) =
      (∑ i ∈ range (p*m), (if p ∣ i+1 then 0 else K (p*m) (i+1))) +
      ∑ j ∈ range m, K (p*m) (p*(j+1)) := by
    rw [← multipleSum hp.out.pos m (K (p*m)),←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    split_ifs <;> simp
  have he : d ∣ (∑ i ∈ range (p*m), K (p*m) (i+1))-∑ i ∈ range m, K m (i+1) := by
    rw [hsplit,add_sub_assoc]
    exact dvd_add hu hd
  have hs : (-1:ℤ)^(p*m+1) = (-1:ℤ)^(m+1) := by
    simp only [pow_succ,pow_mul,(hp.out.odd_of_ne_two (by omega)).neg_one_pow]
  rw [transform (Nat.mul_pos hp.out.pos hm), transform hm,hs,←mul_sub]
  apply dvd_mul_of_dvd_right _ _
  convert dvd_sub he hb using 1
  all_goals ring

end A365028


theorem OMA.solution : type_of% @OMA.S_oeis_a365028.main := by
  intro p hp h5 n r hn hr
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  let m := n*p^s
  have hm : 1 ≤ m := Nat.mul_pos hn (pow_pos hp.pos _)
  have hd : p^s ∣ m := dvd_mul_left _ _
  have he : n*p^(s+1) = p*m := by dsimp [m]; rw [pow_succ]; ring
  rw [he]
  change (p:ℤ)^(3*(s+1)) ∣ OMA.S_oeis_a365028.a (p*m)-OMA.S_oeis_a365028.a m
  apply A365028.combine h5 hm
  · exact fun j hj hjm => A365028.aligned h5 hd hj hjm
  · exact A365028.boundary h5 hd
  · apply A365028.unitSum (Nat.mul_pos hp.pos hm) (by omega)
    · simpa only [pow_succ'] using Nat.mul_dvd_mul_left p hd
    · intro k t hk
      exact A365028.scH_good h5 hk
