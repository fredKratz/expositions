import OMAStatements.S_oeis_a363170

section
namespace PowerfulDensity.Grid
def threshold (k i : ℕ) : ℕ :=
  if i < 2^k then i else (2^k + i % 2^k) * 2^(i / 2^k - 1)
def lowerIndex (k x : ℕ) : ℕ :=
  if x < 2^k then x else
    let e := x.log2 - k
    e * 2^k + x / 2^e
def upperIndex (k x : ℕ) : ℕ :=
  let i := lowerIndex k x
  if threshold k i < x then i + 1 else i
theorem octave (k e j : ℕ) (hj : j < 2^k) :
    threshold k ((e+1)*2^k+j) = (2^k+j)*2^e := by
  have hk : 0 < 2^k := pow_pos (by decide) _
  have hi : 2^k ≤ (e+1)*2^k+j := by nlinarith
  rw [threshold,if_neg (not_lt.mpr hi)]
  have hd : ((e+1)*2^k+j)/2^k = e+1 := by
    rw [Nat.add_comm]
    simp [Nat.add_mul_div_left,Nat.add_mul_div_right,hk,Nat.div_eq_of_lt hj]
  rw [hd]
  simp [Nat.add_mod,Nat.mod_eq_of_lt hj]
theorem index_bracket (k x : ℕ) :
    threshold k (lowerIndex k x) ≤ x ∧ x < threshold k (lowerIndex k x+1) := by
  by_cases hx : x < 2^k
  · rw [lowerIndex,if_pos hx,threshold,if_pos hx]
    refine ⟨le_rfl,?_⟩
    by_cases h : x+1 < 2^k
    · simp [threshold,h]
    · have he : x+1=2^k := by omega
      simpa [he,threshold] using hx
  · have hx' : 2^k ≤ x := Nat.le_of_not_gt hx
    have hpos : 0<x := (pow_pos (by decide) k : 0 < 2^k).trans_le hx'
    have hlog : k ≤ x.log2 := (Nat.le_log2 hpos.ne').mpr hx'
    let e := x.log2-k
    have he : e+k=x.log2 := Nat.sub_add_cancel hlog
    have hepos : 0 < 2^e := pow_pos (by decide) _
    have hlo : 2^k ≤ x/2^e := by
      rw [Nat.le_div_iff_mul_le hepos,← pow_add,Nat.add_comm,he]
      exact Nat.log2_self_le hpos.ne'
    have hhi : x/2^e < 2*2^k := by
      rw [Nat.div_lt_iff_lt_mul hepos]
      have h : x < 2^(x.log2+1) := Nat.lt_log2_self
      simpa [← he,pow_add,pow_succ,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using h
    let j := x/2^e - 2^k
    have hj : j < 2^k := by dsimp [j]; omega
    have hd : x/2^e = 2^k+j := by dsimp [j]; omega
    have hidx : lowerIndex k x = (e+1)*2^k+j := by
      simp only [lowerIndex,if_neg hx]
      change e*2^k + x/2^e = _
      rw [hd,Nat.add_mul]
      omega
    rw [hidx,octave k e j hj,← hd]
    refine ⟨Nat.div_mul_le_self _ _,?_⟩
    have hlt : x < (x/2^e+1)*2^e := (Nat.div_lt_iff_lt_mul hepos).mp (Nat.lt_succ_self _)
    by_cases hnext : j+1<2^k
    · rw [Nat.add_assoc,octave k e (j+1) hnext]
      simpa [hd,Nat.add_assoc] using hlt
    · have heq : j+1=2^k := by omega
      have hi : (e+1)*2^k+j+1 = (e+2)*2^k+0 := by rw [Nat.add_assoc,heq]; ring
      rw [hi,octave k (e+1) 0 (pow_pos (by decide) _)]
      simp [hd,Nat.add_assoc,heq,pow_succ,Nat.add_mul,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] at hlt ⊢
      omega
theorem enclosing_indices (k x : ℕ) :
    threshold k (lowerIndex k x) ≤ x ∧ x ≤ threshold k (upperIndex k x) := by
  have h := index_bracket k x
  refine ⟨h.1,?_⟩
  by_cases hl : threshold k (lowerIndex k x) < x
  · simpa [upperIndex,hl] using h.2.le
  · simpa [upperIndex,hl] using (Nat.le_of_not_gt hl)
end PowerfulDensity.Grid
end

section
namespace PowerfulDensity.BandSeed
abbrev q : Nat := 2^40
abbrev scale : Nat := 2^42
structure Boundary where
  edge : Nat
  absentLo : Nat
  absentHi : Nat
  totalHit : Nat
  mean : Nat
deriving Repr, DecidableEq
def ceilDiv (a b : Nat) := (a+b-1)/b
def markov (a : Boundary) (x : Nat) : Nat :=
  if x=0 then q else min q (ceilDiv (a.mean*scale) (800*x))
def findStart (h : Nat) (a : Boundary) : List Boundary → Boundary × List Boundary
  | [] => (a,[])
  | b::bs => if b.edge ≤ h then findStart h b bs else (a,b::bs)
def far (a : Boundary) (x : Nat) : Nat :=
  let m := markov a x
  if 2*scale ≤ a.edge*x then min m (ceilDiv (2*m*m) q) else m
def firstHit (x d : Nat) (a : Boundary) : List Boundary → Nat
  | [] => far a x
  | b::bs => if d ≤ a.edge then far a x else
      let residual := x-ceilDiv scale a.edge
      let contribution := ceilDiv ((b.totalHit-a.totalHit)*markov a residual) q
      min q (contribution + firstHit x d b bs)
def seed (a : Boundary) (bs : List Boundary) (x : Nat) : Nat × Nat := Id.run do
  if x=0 then return (q,q)
  let (b,tail) := findStart (scale/x) a bs
  let condition := min (markov b x) (firstHit x (ceilDiv (2*scale) x) b tail)
  let z := 800*x/scale
  let ch := if z ≤ 3 then q else if 60 ≤ z then 1 else ceilDiv q (2^(z-3))
  return (q-b.absentHi, min ch (q-b.absentLo+ceilDiv (b.absentLo*condition) q))
end PowerfulDensity.BandSeed
end

section
namespace PowerfulDensity.PackedSieve
def geometricMask (d m : ℕ) : ℕ := ((1 <<< (d*m))-1)/((1 <<< d)-1)
private theorem geometricMask_sum (d m : ℕ) (hd : 0 < d) :
    geometricMask d m = ∑ j ∈ Finset.range m, (2^d)^j := by
  rw [Nat.geomSum_eq (Nat.one_lt_two_pow hd.ne')]
  simp [geometricMask, Nat.shiftLeft_eq, pow_mul]
theorem geometricMask_bit (d m n : ℕ) (hd : 0 < d) :
    (geometricMask d m).testBit n = true ↔ ∃ j < m, n=j*d := by
  induction m generalizing n with
  | zero => simp [geometricMask_sum d 0 hd]
  | succ m ih =>
    have hs : geometricMask d (m+1) = 2^d * geometricMask d m + 1 := by
      rw [geometricMask_sum d (m+1) hd, geometricMask_sum d m hd, geom_sum_succ]
    rw [hs, Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow hd.ne')]
    by_cases hn : n < d
    · rw [if_pos hn, Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · intro h
        exact ⟨0,Nat.zero_lt_succ _,by simpa using h⟩
      · rintro ⟨j,_,hj⟩
        cases j with
        | zero => simpa using hj
        | succ j => rw [Nat.succ_mul] at hj; omega
    · rw [if_neg hn, ih]
      constructor
      · rintro ⟨j,hj,he⟩
        exact ⟨j+1,by omega,by rw [Nat.succ_mul]; omega⟩
      · rintro ⟨j,hj,he⟩
        cases j with
        | zero => simp only [Nat.zero_mul] at he; omega
        | succ j =>
          rw [Nat.succ_mul] at he
          exact ⟨j,by omega,by omega⟩
def strike (C d : ℕ) := geometricMask d (C/d-1) <<< (2*d)
theorem strike_bit (C d n : ℕ) (hd : 0 < d) :
    (strike C d).testBit n = true ↔ d ∣ n ∧ d < n ∧ n ≤ C := by
  simp only [strike, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    geometricMask_bit d _ _ hd]
  constructor
  · rintro ⟨hnd,j,hj,he⟩
    have hn : n = (j+2)*d := by rw [Nat.add_mul]; omega
    have hc : (j+2)*d ≤ C := (Nat.le_div_iff_mul_le hd).mp (by omega)
    exact ⟨⟨j+2,hn.trans (Nat.mul_comm _ _)⟩,by omega,hn.le.trans hc⟩
  · rintro ⟨⟨m,h⟩,hlt,hC⟩
    have he : n=m*d := h.trans (Nat.mul_comm _ _)
    have hm : 2 ≤ m := by
      by_contra hh
      have H : m=0 ∨ m=1 := by omega
      rcases H with H|H <;> simp [H] at he <;> omega
    have hmd : m ≤ C/d := (Nat.le_div_iff_mul_le hd).mpr (he.ge.trans hC)
    have hn : n=(m-2)*d+2*d := by rw [← Nat.add_mul, Nat.sub_add_cancel hm, ← he]
    exact ⟨by omega,m-2,by omega,by omega⟩
def smallPrimes (C : ℕ) : List ℕ := (List.range (Nat.sqrt C+1)).filter (fun d => decide d.Prime)
def strikes (C : ℕ) (ds : List ℕ) :=
  ds.foldr (fun d bits => strike C d ||| bits) 0
private theorem strikes_bit (C n : ℕ) (ds : List ℕ) :
    (strikes C ds).testBit n = true ↔ ∃ d ∈ ds, (strike C d).testBit n = true := by
  induction ds with
  | nil => simp [strikes]
  | cons d ds ih =>
    change ((strike C d ||| strikes C ds).testBit n = true) ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    simp only [List.mem_cons]
    constructor
    · rintro (h|⟨p,hp,h⟩)
      · exact ⟨d,Or.inl rfl,h⟩
      · exact ⟨p,Or.inr hp,h⟩
    · rintro ⟨p,(rfl|hp),h⟩
      · exact Or.inl h
      · exact Or.inr ⟨p,hp,h⟩
private theorem smallPrimes_mem (d C : ℕ) : d ∈ smallPrimes C ↔ d ≤ C.sqrt ∧ d.Prime := by
  simp [smallPrimes,Nat.lt_succ_iff]
theorem strikes_composites {C n : ℕ} (hn : 2 ≤ n) (hC : n ≤ C) :
    (strikes C (smallPrimes C)).testBit n = true ↔ ¬ n.Prime := by
  rw [strikes_bit]
  constructor
  · rintro ⟨d,hd,hm⟩
    obtain ⟨_,hprime⟩ := (smallPrimes_mem d C).mp hd
    obtain ⟨hdiv,hlt,_⟩ := (strike_bit C d n hprime.pos).mp hm
    exact Nat.not_prime_of_dvd_of_ne hdiv hprime.ne_one hlt.ne
  · intro h
    let d := n.minFac
    have hd : d.Prime := Nat.minFac_prime (by omega)
    have hs : d ≤ C.sqrt := Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega) h).trans hC)
    exact ⟨d,(smallPrimes_mem d C).mpr ⟨hs,hd⟩,(strike_bit C d n hd.pos).mpr
      ⟨Nat.minFac_dvd _,(Nat.not_prime_iff_minFac_lt hn).mp h,hC⟩⟩
def candidates (C : ℕ) := (((1:ℕ) <<< (C-1))-1) <<< 2
private theorem candidates_bit (C n : ℕ) :
    (candidates C).testBit n = true ↔ 2 ≤ n ∧ n ≤ C := by
  unfold candidates
  rw [Nat.testBit_shiftLeft]
  simp only [Nat.shiftLeft_eq,Nat.one_mul,
    Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq]
  omega
def primeWord (C : ℕ) : ℕ :=
  let band := candidates C
  band &&& (band ^^^ strikes C (smallPrimes C))
theorem primeWord_bit (C n : ℕ) : (primeWord C).testBit n = true ↔ n ≤ C ∧ n.Prime := by
  have logic (a b : Bool) : (a && (a ^^ b)) = true ↔ a = true ∧ b ≠ true := by
    cases a <;> cases b <;> decide
  simp only [primeWord,Nat.testBit_and,Nat.testBit_xor,logic,candidates_bit]
  constructor
  · rintro ⟨⟨h2,hC⟩,h⟩
    exact ⟨hC,not_not.mp (fun hn => h ((strikes_composites h2 hC).mpr hn))⟩
  · rintro ⟨hC,hp⟩
    exact ⟨⟨hp.two_le,hC⟩,fun h => (strikes_composites hp.two_le hC).mp h hp⟩
theorem primeWord_300000 {n : ℕ} (hn : n ≤ 300000) :
    (primeWord 300000).testBit n = true ↔ n.Prime := by simp [primeWord_bit,hn]
end PowerfulDensity.PackedSieve
end

section
namespace PowerfulDensity
namespace LogEnclosure
noncomputable def oddLogSum (z : ℝ) : ℝ :=
  2 * ∑ i ∈ Finset.range 16, z^(2*i+1)/(2*(i:ℝ)+1)
theorem oddLogSum_terms (z : ℝ) :
    oddLogSum z = ∑ i ∈ Finset.range 16, (2*z^(2*i+1))/(2*(i:ℝ)+1) := by
  simp only [oddLogSum, Finset.mul_sum, mul_div_assoc]
theorem log_transform_bounds {x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ 2) :
    0 ≤ (x-1)/(x+1) ∧ (x-1)/(x+1) ≤ 1/3 := by
  have hd : 0 < x+1 := by linarith
  exact ⟨div_nonneg (by linarith) hd.le, (div_le_iff₀ hd).mpr (by linarith)⟩
theorem log_remainder {x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ 2) :
    0 ≤ Real.log x - oddLogSum ((x-1)/(x+1)) ∧
      Real.log x - oddLogSum ((x-1)/(x+1)) < 1/(2:ℝ)^42 := by
  let z := (x-1)/(x+1)
  obtain ⟨hz0, hz3⟩ : 0 ≤ z ∧ z ≤ 1/3 := log_transform_bounds hx hx'
  have hz1 : z < 1 := by linarith
  have hratio : (1+z)/(1-z) = x := by
    apply (div_eq_iff (by linarith : 1-z ≠ 0)).mpr
    have hprod : z*(x+1) = x-1 := div_mul_cancel₀ _ (by linarith)
    nlinarith only [hprod]
  have hl := Real.sum_range_le_log_div hz0 hz1 16
  have hu := Real.log_div_le_sum_range_add hz0 hz1 16
  rw [hratio] at hl hu
  have hs := pow_le_pow_left₀ hz0 hz3 2
  have hd : (8/9 : ℝ) ≤ 1-z^2 := by linarith only [hs]
  have htail : z^33 / (1-z^2) ≤ (1/3:ℝ)^33 / (8/9) :=
    div_le_div₀ (by norm_num) (pow_le_pow_left₀ hz0 hz3 33) (by norm_num) hd
  have hnum : (1/3:ℝ)^33 / (8/9) < (1/(2:ℝ)^42)/2 := by norm_num
  change 0 ≤ Real.log x - 2 * (∑ i ∈ Finset.range 16, z^(2*i+1)/(2*(i:ℝ)+1)) ∧
    Real.log x - 2 * (∑ i ∈ Finset.range 16, z^(2*i+1)/(2*(i:ℝ)+1)) < 1/(2:ℝ)^42
  change 1/2 * Real.log x ≤
    (∑ i ∈ Finset.range 16, z^(2*i+1)/(2*(i:ℝ)+1)) + z^33/(1-z^2) at hu
  constructor
  · linarith only [hl]
  · linarith only [hu, htail.trans_lt hnum]
theorem log_of_term_enclosures {x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ 2) (lo hi : ℕ → ℕ)
    (h : ∀ i ∈ Finset.range 16,
      (lo i : ℝ)/(2:ℝ)^42 ≤ (2*((x-1)/(x+1))^(2*i+1))/(2*(i:ℝ)+1) ∧
      (2*((x-1)/(x+1))^(2*i+1))/(2*(i:ℝ)+1) ≤ (hi i : ℝ)/(2:ℝ)^42) :
    ((∑ i ∈ Finset.range 16, lo i : ℕ) : ℝ)/(2:ℝ)^42 ≤ Real.log x ∧
      Real.log x < (((∑ i ∈ Finset.range 16, hi i : ℕ) : ℝ)+1)/(2:ℝ)^42 := by
  obtain ⟨hl,hu⟩ := log_remainder hx hx'
  rw [oddLogSum_terms] at hl hu
  have hl' := Finset.sum_le_sum (s := Finset.range 16) (fun i hi => (h i hi).1)
  have hu' := Finset.sum_le_sum (s := Finset.range 16) (fun i hi => (h i hi).2)
  simp only [Nat.cast_sum, add_div, Finset.sum_div]
  exact ⟨hl'.trans (sub_nonneg.mp hl), (sub_lt_iff_lt_add.mp hu).trans_le
    (by linarith only [hu'])⟩
end LogEnclosure
end PowerfulDensity
end

section
namespace PowerfulDensity.FixedLog
def scale : ℕ := 2^42
noncomputable def value (n : ℕ) : ℝ := (n:ℝ)/scale
structure Interval where
  lo : ℕ
  hi : ℕ
deriving DecidableEq, Repr
def ceilDiv (a b : ℕ) : ℕ := (a+b-1)/b
def transform (x : Interval) : Interval :=
  ⟨scale*(x.lo-scale)/(x.lo+scale), ceilDiv (scale*(x.hi-scale)) (x.hi+scale)⟩
def multiply (a b : Interval) : Interval :=
  ⟨a.lo*b.lo/scale, ceilDiv (a.hi*b.hi) scale⟩
def term (a : Interval) (j : ℕ) : Interval :=
  ⟨2*a.lo/j, ceilDiv (2*a.hi) j⟩
def seriesState (z : Interval) : ℕ → Interval × Interval
  | 0 => (z, ⟨0,0⟩)
  | i+1 =>
    let state := seriesState z i
    let t := term state.1 (2*i+1)
    (multiply (multiply state.1 z) z, ⟨state.2.lo+t.lo, state.2.hi+t.hi⟩)
def logBounds (x : Interval) : Interval :=
  let acc := (seriesState (transform x) 16).2
  ⟨acc.lo, acc.hi+1⟩
def Encloses (a : Interval) (x : ℝ) : Prop := value a.lo ≤ x ∧ x ≤ value a.hi
private theorem scale_pos : 0 < scale := by norm_num [scale]
private theorem scale_pos_real : (0 : ℝ) < scale := by exact_mod_cast scale_pos
private theorem value_nonneg (n : ℕ) : 0 ≤ value n := div_nonneg (Nat.cast_nonneg _) scale_pos_real.le
private theorem floor_value (a b : ℕ) : value (a/b) ≤ value a / b := by
  unfold value
  rw [div_right_comm (a:ℝ) (scale:ℝ) (b:ℝ)]
  exact div_le_div_of_nonneg_right Nat.cast_div_le scale_pos_real.le
private theorem ceil_value (a b : ℕ) (hb : 0 < b) : value a / b ≤ value (ceilDiv a b) := by
  have h : a ≤ ceilDiv a b * b := by
    unfold ceilDiv
    have hr := Nat.mod_lt (a+b-1) hb
    have he := Nat.mod_add_div (a+b-1) b
    rw [Nat.mul_comm] at he
    omega
  have h' : (a:ℝ)/b ≤ (ceilDiv a b : ℝ) := (div_le_iff₀ (by exact_mod_cast hb)).mpr
    (by exact_mod_cast h)
  unfold value
  rw [div_right_comm (a:ℝ) (scale:ℝ) (b:ℝ)]
  exact div_le_div_of_nonneg_right h' scale_pos_real.le
private theorem scaled_product (a b : ℕ) : value (a*b) / scale = value a * value b := by
  simp only [value, Nat.cast_mul]
  ring
private theorem multiply_sound {a b : Interval} {x y : ℝ} (ha : Encloses a x)
    (hb : Encloses b y) : Encloses (multiply a b) (x*y) := by
  have hx := (value_nonneg _).trans ha.1
  have hy := (value_nonneg _).trans hb.1
  constructor
  · calc
      value (a.lo*b.lo/scale) ≤ value (a.lo*b.lo)/scale := floor_value _ _
      _ = value a.lo * value b.lo := scaled_product _ _
      _ ≤ x*y := mul_le_mul ha.1 hb.1 (value_nonneg _) hx
  · calc
      x*y ≤ value a.hi * value b.hi := mul_le_mul ha.2 hb.2 hy (value_nonneg _)
      _ = value (a.hi*b.hi)/scale := (scaled_product _ _).symm
      _ ≤ value (ceilDiv (a.hi*b.hi) scale) := ceil_value _ _ scale_pos
private theorem value_ge_one {n : ℕ} (h : scale ≤ n) : 1 ≤ value n := by
  apply (le_div_iff₀ scale_pos_real).mpr
  simpa only [one_mul] using (show (scale:ℝ) ≤ n by exact_mod_cast h)
private theorem transform_endpoint {n : ℕ} (hn : scale ≤ n) :
    value (scale*(n-scale)) / (n+scale : ℕ) = (value n-1)/(value n+1) := by
  have h₁ : 0 < (n : ℝ)+(scale : ℝ) := add_pos_of_nonneg_of_pos (by positivity) scale_pos_real
  have h₂ : 0 < value n+1 := by linarith only [value_ge_one hn]
  have hd : ((n+scale : ℕ) : ℝ) ≠ 0 := by simpa only [Nat.cast_add] using h₁.ne'
  apply (div_eq_div_iff hd h₂.ne').mpr
  simp only [value, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_add]
  field_simp [scale_pos_real.ne'] <;> ring
private theorem transform_monotone {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    (u-1)/(u+1) ≤ (v-1)/(v+1) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith only [huv]
theorem transform_sound {a : Interval} {x : ℝ} (hlo : scale ≤ a.lo) (hle : a.lo ≤ a.hi)
    (hx : Encloses a x) : Encloses (transform a) ((x-1)/(x+1)) := by
  have h0 := value_ge_one hlo
  have hs : 0 < a.hi + scale := by have h := scale_pos; omega
  constructor
  · exact (floor_value _ _).trans ((transform_endpoint hlo).le.trans
      (transform_monotone h0 hx.1))
  · exact (transform_monotone (h0.trans hx.1) hx.2).trans
      ((transform_endpoint (hlo.trans hle)).symm.le.trans (ceil_value _ _ hs))
private theorem term_sound {a : Interval} {x : ℝ} (ha : Encloses a x) (j : ℕ) (hj : 0 < j) :
    Encloses (term a j) (2*x/j) := by
  have h (n : ℕ) : value (2*n) = 2*value n := by simp only [value, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hj' : 0 ≤ (j:ℝ) := by positivity
  constructor
  · apply (floor_value (2*a.lo) j).trans
    rw [h]
    exact div_le_div_of_nonneg_right (by linarith only [ha.1]) hj'
  · apply le_trans _ (ceil_value (2*a.hi) j hj)
    rw [h]
    exact div_le_div_of_nonneg_right (by linarith only [ha.2]) hj'
private def ithTerm (z : Interval) (i : ℕ) : Interval := term (seriesState z i).1 (2*i+1)
private theorem prefix_power {z : Interval} {w : ℝ} (hz : Encloses z w) (i : ℕ) :
    Encloses (seriesState z i).1 (w^(2*i+1)) := by
  induction i with
  | zero => simpa [seriesState] using hz
  | succ i ih =>
    have hp : w^(2*(i+1)+1) = (w^(2*i+1)*w)*w := by
      rw [show 2*(i+1)+1=(2*i+1)+1+1 by omega, pow_succ, pow_succ w (2*i+1)]
    rw [hp]
    exact multiply_sound (multiply_sound ih hz) hz
private theorem prefix_sums (z : Interval) (n : ℕ) :
    (seriesState z n).2.lo = ∑ i ∈ Finset.range n, (ithTerm z i).lo ∧
    (seriesState z n).2.hi = ∑ i ∈ Finset.range n, (ithTerm z i).hi := by
  induction n with
  | zero => simp [seriesState]
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    change (seriesState z n).2.lo + (ithTerm z n).lo = _ ∧
      (seriesState z n).2.hi + (ithTerm z n).hi = _
    exact ⟨congrArg (· + (ithTerm z n).lo) ih.1, congrArg (· + (ithTerm z n).hi) ih.2⟩
theorem logBounds_sound {a : Interval} {x : ℝ}
    (hlo : scale ≤ a.lo) (hle : a.lo ≤ a.hi) (hhi : a.hi ≤ 2*scale) (hx : Encloses a x) :
    value (logBounds a).lo ≤ Real.log x ∧ Real.log x < value (logBounds a).hi := by
  let z := transform a
  have hz : Encloses z ((x-1)/(x+1)) := transform_sound hlo hle hx
  have h₁ : 1 ≤ x := (value_ge_one hlo).trans hx.1
  have h₂ : x ≤ 2 := hx.2.trans ((div_le_iff₀ scale_pos_real).mpr (by exact_mod_cast hhi))
  have ht (i : ℕ) : Encloses (ithTerm z i)
      ((2*((x-1)/(x+1))^(2*i+1))/(2*(i:ℝ)+1)) := by
    simpa only [ithTerm, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] using
      term_sound (prefix_power hz i) (2*i+1) (by omega)
  have H := LogEnclosure.log_of_term_enclosures h₁ h₂
    (fun i => (ithTerm z i).lo) (fun i => (ithTerm z i).hi) (fun i _ => by
      simpa only [Encloses, value, scale, Nat.cast_pow, Nat.cast_ofNat] using ht i)
  change value (seriesState z 16).2.lo ≤ Real.log x ∧ Real.log x < value ((seriesState z 16).2.hi+1)
  rw [(prefix_sums z 16).1, (prefix_sums z 16).2]
  simpa only [value, scale, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using H
end PowerfulDensity.FixedLog
end

section
namespace PowerfulDensity
def cubePrimeEquiv {p : ℕ} (hp : p.Prime) (P : ℕ → Prop)
    (hP : ∀ b, P (p*b) ↔ P b) :
    {b : ℕ // Squarefree b ∧ P b ∧ ¬p ∣ b} ≃
      {b : ℕ // Squarefree b ∧ P b ∧ p ∣ b} where
  toFun b := ⟨p*b.val, squarefree_mul_iff.mpr
    ⟨hp.prime.irreducible.isRelPrime_iff_not_dvd.mpr b.property.2.2, hp.prime.squarefree, b.property.1⟩,
    (hP _).mpr b.property.2.1, dvd_mul_right _ _⟩
  invFun b := by
    have he := Nat.mul_div_cancel' b.property.2.2
    have hs : Squarefree (p*(b.val/p)) := by simpa only [he] using b.property.1
    exact ⟨b.val/p, hs.of_mul_right, (hP _).mp (by simpa only [he] using b.property.2.1),
      hp.prime.irreducible.isRelPrime_iff_not_dvd.mp (IsRelPrime.of_squarefree_mul hs)⟩
  left_inv b := Subtype.ext (by simp [hp.pos])
  right_inv b := Subtype.ext (Nat.mul_div_cancel' b.property.2.2)
noncomputable def cubeWeight (b : ℕ) : ℝ := 1/Real.sqrt ((b:ℝ)^3)
theorem cubeWeight_mul (a b : ℕ) : cubeWeight (a*b) = cubeWeight a * cubeWeight b := by
  simp [cubeWeight, Nat.cast_mul, mul_pow, Real.sqrt_mul (by positivity : 0 ≤ (a:ℝ)^3),
    one_div, mul_comm]
theorem cube_prime_odds {p : ℕ} (hp : p.Prime) (P : ℕ → Prop)
    (hP : ∀ b, P (p*b) ↔ P b) :
    (∑' b : {b : ℕ // Squarefree b ∧ P b ∧ p ∣ b}, cubeWeight b.val) =
      cubeWeight p * ∑' b : {b : ℕ // Squarefree b ∧ P b ∧ ¬p ∣ b}, cubeWeight b.val := by
  rw [← (cubePrimeEquiv hp P hP).tsum_eq (fun b => cubeWeight b.val), ← tsum_mul_left]
  apply tsum_congr
  intro b
  exact cubeWeight_mul p b.val
theorem cube_pattern_invariant {p : ℕ} (hp : p.Prime) (s t : Finset ℕ)
    (hs : ∀ q ∈ s, q.Prime) (hps : p ∉ s) (b : ℕ) :
    (∀ q ∈ s, q ∣ p*b ↔ q ∈ t) ↔ (∀ q ∈ s, q ∣ b ↔ q ∈ t) := by
  have he (q : ℕ) (hq : q ∈ s) : q ∣ p*b ↔ q ∣ b := by
    rw [(hs q hq).dvd_mul]
    have hnot : ¬q ∣ p := by
      intro h
      have eq := (Nat.prime_dvd_prime_iff_eq (hs q hq) hp).mp h
      exact hps (eq ▸ hq)
    simp [hnot]
  constructor <;> intro h q hq
  · exact (he q hq).symm.trans (h q hq)
  · exact (he q hq).trans (h q hq)
end PowerfulDensity
end

section
namespace PowerfulDensity
theorem powerful_pair_unique {a b u v : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hv : 0 < v) (hs : Squarefree b) (ht : Squarefree v)
    (he : a^2*b^3 = u^2*v^3) : a=u ∧ b=v := by
  have both (p : ℕ) : a.factorization p = u.factorization p ∧ b.factorization p = v.factorization p := by
    have hh := congrArg (fun n : ℕ => n.factorization p) he
    simp only [Nat.factorization_mul (pow_ne_zero _ ha.ne') (pow_ne_zero _ hb.ne'),
      Nat.factorization_mul (pow_ne_zero _ hu.ne') (pow_ne_zero _ hv.ne'),
      Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hh
    have h₁ := hs.natFactorization_le_one p
    have h₂ := ht.natFactorization_le_one p
    omega
  exact ⟨Nat.eq_of_factorization_eq ha.ne' hu.ne' (fun p => (both p).1),
    Nat.eq_of_factorization_eq hb.ne' hv.ne' (fun p => (both p).2)⟩
end PowerfulDensity
end

section
namespace NonunitaryDensity
theorem squarefull_representation {n : ℕ} (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p^2 ∣ n) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Squarefree v ∧ n = u^2*v^3 := by
  obtain ⟨a,b,ha,hb,hab,hs⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hd : a ∣ b := by
    rw [← Nat.prod_primeFactors_of_squarefree hs, Nat.prod_primeFactors_dvd_iff hb.ne']
    intro p hp
    obtain ⟨pp,pa,-⟩ := Nat.mem_primeFactors.mp hp
    apply Nat.mem_primeFactors.mpr
    refine ⟨pp,?_,hb.ne'⟩
    obtain ⟨t,ht⟩ := pa
    have he : n = p * (b^2*t) := by rw [← hab,ht]; ring
    have hd₂ := h p pp (he ▸ dvd_mul_right p (b^2*t))
    rw [he, pow_two, Nat.mul_dvd_mul_iff_left pp.pos] at hd₂
    rcases pp.dvd_mul.mp hd₂ with H | H
    · exact pp.dvd_of_dvd_pow H
    · have hbad : p*p ∣ a := ht ▸ Nat.mul_dvd_mul_left p H
      exact (pp.ne_one (Nat.isUnit_iff.mp (hs p hbad))).elim
  obtain ⟨u,hu⟩ := hd
  refine ⟨u,a,?_,ha,hs,?_⟩
  · by_contra! hz
    have : u = 0 := by omega
    simp [hu,this] at hb
  · rw [← hab,hu]
    ring
theorem squarefull_reciprocal_summable :
    Summable (fun n : {n : ℕ // 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p^2 ∣ n} =>
      ((n.val : ℝ))⁻¹) := by
  classical
  let C := {n : ℕ // 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p^2 ∣ n}
  have rep (n : C) : ∃ z : ℕ × ℕ, n.val = z.1^2*z.2^3 := by
    obtain ⟨u,v,-,-,-,h⟩ := squarefull_representation n.property.1 n.property.2
    exact ⟨(u,v),h⟩
  choose f hf using rep
  have hinj : Function.Injective f := fun a b h => Subtype.ext ((hf a).trans (h ▸ (hf b).symm))
  have s₂ := Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)
  have s₃ := Real.summable_nat_pow_inv.mpr (by decide : 1 < 3)
  have H := (summable_mul_of_summable_norm s₂.norm s₃.norm).comp_injective hinj
  apply H.congr
  intro n
  change (((f n).1:ℝ)^2)⁻¹ * (((f n).2:ℝ)^3)⁻¹ = ((n.val:ℝ))⁻¹
  rw [hf n]
  push_cast
  ring
end NonunitaryDensity
end

section
namespace PowerfulDensity
open OMA.S_oeis_a363170
def pairValue (v : ℕ × ℕ) : ℕ := v.1^2*v.2^3
private theorem powerful_pair {a b : ℕ} (ha : 0<a) (hb : 0<b) (h : 1<a^2*b^3) :
    Powerful (a^2*b^3) := by
  refine ⟨h,?_⟩
  intro p hp
  have hdiv := Nat.dvd_of_mem_primeFactors hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  rw [← hprime.pow_dvd_iff_le_factorization (Nat.ne_of_gt (by omega : 0<a^2*b^3))]
  rcases hprime.dvd_mul.mp hdiv with hA | hB
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hprime.dvd_of_dvd_pow hA) 2) _
  · exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd (hprime.dvd_of_dvd_pow hB) 2).trans
      (pow_dvd_pow b (by decide : 2≤3))) _
def pairsThrough (x : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 x) ×ˢ (Finset.Icc 1 x)).filter (fun v =>
    Squarefree v.2 ∧ 1 < pairValue v ∧ pairValue v ≤ x)
private theorem mem_pairsThrough {x a b : ℕ} :
    (a,b) ∈ pairsThrough x ↔
      (1 ≤ a ∧ a ≤ x) ∧ (1 ≤ b ∧ b ≤ x) ∧ Squarefree b ∧
        1 < a^2*b^3 ∧ a^2*b^3 ≤ x := by
  unfold pairsThrough
  constructor
  · intro h
    obtain ⟨hi, hsq, hgt, hle⟩ := Finset.mem_filter.mp h
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hi
    exact ⟨Finset.mem_Icc.mp ha, Finset.mem_Icc.mp hb, hsq, hgt, hle⟩
  · rintro ⟨ha, hb, hsq, hgt, hle⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ha, Finset.mem_Icc.mpr hb⟩, hsq, hgt, hle⟩
open Classical in
theorem count_by_pairs (x : ℕ) (P : ℕ → Prop) :
    (((Finset.Icc 1 x).filter (fun n => Powerful n ∧ P n)).card) =
      ((pairsThrough x).filter (fun v => P (pairValue v))).card := by
  symm
  apply Finset.card_bij (fun v _ => pairValue v)
  · rintro ⟨a,b⟩ hv
    obtain ⟨hmem, hP⟩ := Finset.mem_filter.mp hv
    obtain ⟨ha, hb, _, hgt, hle⟩ := mem_pairsThrough.mp hmem
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hgt.le, hle⟩,
      powerful_pair ha.1 hb.1 hgt, hP⟩
  · rintro ⟨a,b⟩ hv ⟨u,v⟩ hw he
    simp only [pairsThrough,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc] at hv hw
    obtain ⟨rfl,rfl⟩ := powerful_pair_unique hv.1.1.1.1 hv.1.1.2.1 hw.1.1.1.1 hw.1.1.2.1
      hv.1.2.1 hw.1.2.1 he
    rfl
  · intro n hn
    obtain ⟨hI,⟨hn,hpr⟩,hP⟩ := Finset.mem_filter.mp hn
    obtain ⟨ha,hx⟩ := Finset.mem_Icc.mp hI
    have hn' : 0<n := by omega
    obtain ⟨a,b,hA,hB,hs,he⟩ := NonunitaryDensity.squarefull_representation hn' (fun p hp hd =>
      (hp.pow_dvd_iff_le_factorization hn'.ne').mpr (hpr p (Nat.mem_primeFactors.mpr ⟨hp,hd,hn'.ne'⟩)))
    subst n
    have hax : a ≤ x := (Nat.le_of_dvd hn' (dvd_mul_of_dvd_left (dvd_pow_self a (by decide : 2≠0)) _)).trans hx
    have hbx : b ≤ x := (Nat.le_of_dvd hn' (dvd_mul_of_dvd_right (dvd_pow_self b (by decide : 3≠0)) _)).trans hx
    refine ⟨(a,b),?_,rfl⟩
    exact Finset.mem_filter.mpr
      ⟨mem_pairsThrough.mpr ⟨⟨hA,hax⟩,⟨hB,hbx⟩,hs,hn,hx⟩,hP⟩
open Classical in
theorem count_by_squarefree_fibers (x : ℕ) (P : ℕ → Prop) :
    (((Finset.Icc 1 x).filter (fun n => Powerful n ∧ P n)).card) =
      ∑ b ∈ (Finset.Icc 1 x).filter Squarefree,
        ((Finset.Icc 1 (Nat.sqrt (x/b^3))).filter (fun a => 1 < a^2*b^3 ∧ P (a^2*b^3))).card := by
  rw [count_by_pairs]
  let S := (pairsThrough x).filter (fun v => P (pairValue v))
  let B := (Finset.Icc 1 x).filter Squarefree
  have hm (v) (hv : v ∈ S) : v.2 ∈ B := by
    obtain ⟨h,_⟩ := Finset.mem_filter.mp hv
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp h₁).2,h₂.1⟩
  change S.card = _
  rw [Finset.card_eq_sum_card_fiberwise (s := S) (t := B) (f := Prod.snd) hm]
  apply Finset.sum_congr rfl
  intro b hb
  obtain ⟨hbI,hsq⟩ := Finset.mem_filter.mp hb
  obtain ⟨hb₁,hbx⟩ := Finset.mem_Icc.mp hbI
  have hb₃ : 0 < b^3 := pow_pos hb₁ _
  have hlim (a : ℕ) : a ≤ Nat.sqrt (x/b^3) ↔ a^2*b^3 ≤ x := by
    rw [Nat.le_sqrt',Nat.le_div_iff_mul_le hb₃]
  apply Finset.card_bij (fun v _ => v.1)
  · rintro ⟨a,c⟩ h
    obtain ⟨h, he⟩ := Finset.mem_filter.mp h
    change c = b at he
    subst c
    obtain ⟨hmem, hP⟩ := Finset.mem_filter.mp h
    obtain ⟨ha, _, _, hgt, hle⟩ := mem_pairsThrough.mp hmem
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨ha.1,(hlim a).mpr hle⟩,hgt,hP⟩
  · rintro ⟨a,c⟩ ha ⟨u,d⟩ hu he
    have h₁ := (Finset.mem_filter.mp ha).2
    have h₂ := (Finset.mem_filter.mp hu).2
    exact Prod.ext he (h₁.trans h₂.symm)
  · intro a ha
    obtain ⟨haI,h₁,hP⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha₁,hax⟩ := Finset.mem_Icc.mp haI
    have hx := (hlim a).mp hax
    have hx' : a ≤ x := (Nat.le_of_dvd (by omega : 0 < a^2*b^3)
      (dvd_mul_of_dvd_left (dvd_pow_self a (by decide : 2≠0)) _)).trans hx
    refine ⟨(a,b),?_,rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_,rfl⟩
    exact Finset.mem_filter.mpr
      ⟨mem_pairsThrough.mpr ⟨⟨ha₁,hx'⟩,⟨hb₁,hbx⟩,hsq,h₁,hx⟩,hP⟩
end PowerfulDensity
end

section
namespace PowerfulDensity
open Filter Topology
theorem fiber_floor (x b : ℕ) (hb : 0<b) :
    Nat.sqrt (x/b^3) = ⌊Real.sqrt (x:ℝ) / Real.sqrt ((b:ℝ)^3)⌋₊ := by
  rw [← Real.sqrt_div (by positivity)]
  have H (a : ℕ) : a ≤ Nat.sqrt (x/b^3) ↔ a ≤ ⌊Real.sqrt ((x:ℝ)/(b:ℝ)^3)⌋₊ := by
    rw [Nat.le_sqrt',Nat.le_div_iff_mul_le (pow_pos hb _),Nat.le_floor_iff (by positivity),
      Real.le_sqrt (by positivity) (by positivity),le_div_iff₀ (by positivity)]
    exact_mod_cast Iff.rfl
  exact le_antisymm ((H _).mp le_rfl) ((H _).mpr le_rfl)
theorem fiber_limit (b : ℕ) (hb : 0<b) :
    Tendsto (fun x : ℕ => (Nat.sqrt (x/b^3):ℝ)/Real.sqrt x) atTop
      (𝓝 (1/Real.sqrt ((b:ℝ)^3))) := by
  let c := Real.sqrt ((b:ℝ)^3)
  have hc : 0 < c := by dsimp [c]; positivity
  have ht : Tendsto (fun x : ℕ => Real.sqrt x / c) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hc
  have H := (tendsto_nat_floor_div_atTop (R := ℝ)).comp ht
  convert H.div_const c using 1
  funext x
  simp only [Function.comp_apply,fiber_floor x b hb]
  change (⌊Real.sqrt x / c⌋₊:ℝ)/Real.sqrt x = _ / _ / c
  by_cases hx : x=0
  · simp [hx]
  · field_simp
theorem fiber_size_tendsto (b : ℕ) (hb : 0 < b) :
    Tendsto (fun x : ℕ => Nat.sqrt (x/b^3)) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (k^2*b^3)] with x hx
  exact Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le (pow_pos hb 3)).mpr hx)
theorem fixed_fiber_density (b : ℕ) (hb : 0 < b) (count : ℕ → ℕ) {d : ℝ}
    (h : Tendsto (fun n : ℕ => (count n:ℝ)/n) atTop (𝓝 d)) :
    Tendsto (fun x : ℕ => (count (Nat.sqrt (x/b^3)):ℝ)/Real.sqrt x) atTop
      (𝓝 (d/Real.sqrt ((b:ℝ)^3))) := by
  have hs := fiber_size_tendsto b hb
  have H := (h.comp hs).mul (fiber_limit b hb)
  rw [mul_one_div] at H
  apply H.congr'
  filter_upwards [hs.eventually (eventually_ge_atTop 1)] with x hx
  have hn : (Nat.sqrt (x/b^3):ℝ) ≠ 0 := by exact_mod_cast (by omega : Nat.sqrt (x/b^3) ≠ 0)
  dsimp
  field_simp
theorem fiber_weight_summable :
    Summable (fun b : ℕ => 1/Real.sqrt ((b:ℝ)^3)) := by
  have H := Real.summable_nat_rpow_inv.mpr (by norm_num : (1:ℝ) < 3/2)
  apply H.congr
  intro b
  rw [one_div,Real.sqrt_eq_rpow,← Real.rpow_natCast (b:ℝ) 3,← Real.rpow_mul (by positivity)]
  norm_num
theorem fiber_upper (x b : ℕ) (hb : 0<b) :
    (Nat.sqrt (x/b^3):ℝ)/Real.sqrt x ≤ 1/Real.sqrt ((b:ℝ)^3) := by
  by_cases hx : x=0
  · simp [hx]
  have hs : 0 < Real.sqrt (x:ℝ) := by positivity
  rw [fiber_floor x b hb,div_le_iff₀ hs]
  calc
    _ ≤ _ := Nat.floor_le (by positivity : 0 ≤ Real.sqrt (x:ℝ)/Real.sqrt ((b:ℝ)^3))
    _ = _ := by ring
theorem sum_fiber_limits (h : ℕ → ℕ → ℕ) (d : ℕ → ℝ)
    (hzero : ∀ x, h x 0 = 0)
    (hbound : ∀ x b, 0 < b → h x b ≤ Nat.sqrt (x/b^3))
    (hlim : ∀ b, Tendsto (fun x : ℕ => (h x b:ℝ)/Real.sqrt x) atTop (𝓝 (d b))) :
    Tendsto (fun x : ℕ => ∑' b : ℕ, (h x b:ℝ)/Real.sqrt x) atTop (𝓝 (∑' b, d b)) := by
  apply tendsto_tsum_of_dominated_convergence fiber_weight_summable hlim
  apply Eventually.of_forall
  intro x b
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  cases b with
  | zero => simp [hzero]
  | succ b =>
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hbound x (b+1) (by omega)) (by positivity)).trans
      (fiber_upper x (b+1) (by omega))
end PowerfulDensity
end

section
namespace PowerfulDensity
noncomputable def localAbundance (p e : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (e+1), ((p:ℝ)⁻¹)^j
theorem localAbundance_eq_sum (p e : ℕ) :
    localAbundance p e = ∑ j ∈ Finset.range (e+1), 1/(p:ℝ)^j := by
  simp only [localAbundance,one_div,inv_pow]
theorem one_le_localAbundance (p e : ℕ) : 1 ≤ localAbundance p e := by
  unfold localAbundance
  have h := Finset.single_le_sum (f := fun j : ℕ => ((p:ℝ)⁻¹)^j)
    (fun j (_ : j ∈ Finset.range (e+1)) => by positivity)
    (Finset.mem_range.mpr (show 0 < e+1 by omega))
  simpa only [pow_zero] using h
theorem log_localAbundance_bounds {p : ℕ} (hp : p.Prime) (e : ℕ) :
    0 ≤ Real.log (localAbundance p e) ∧ Real.log (localAbundance p e) ≤ 1/((p:ℝ)-1) := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : 0 < (p:ℝ) := by positivity
  have H := one_le_localAbundance p e
  refine ⟨Real.log_nonneg H, (Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one H)).trans ?_⟩
  unfold localAbundance
  rw [geom_sum_inv hp1.ne' hp0.ne']
  have hmul := mul_le_mul_of_nonneg_left
    (sub_le_self (p:ℝ) (show 0 ≤ ((p:ℝ)⁻¹)^(e+1)*(p:ℝ) by positivity))
    (inv_nonneg.mpr (sub_nonneg.mpr hp1.le))
  calc
    _ ≤ ((p:ℝ)-1)⁻¹*p-1 := sub_le_sub_right hmul 1
    _ = _ := by
      field_simp [ne_of_gt (sub_pos.mpr hp1)] <;> ring
private theorem normalized_prime_power {p : ℕ} (hp : p ≠ 0) (e : ℕ) :
    (∑ j ∈ Finset.range (e+1), (p:ℝ)^j)/(p:ℝ)^e = localAbundance p e := by
  have hpr : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  rw [div_eq_iff (pow_ne_zero _ hpr),localAbundance,Finset.sum_mul]
  calc
    _ = ∑ j ∈ Finset.range (e+1), (p:ℝ)^((e+1)-1-j) :=
      (Finset.sum_range_reflect (fun j => (p:ℝ)^j) (e+1)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hle := Finset.mem_range.mp hj
      have he : (p:ℝ)^e = (p:ℝ)^j * (p:ℝ)^(e-j) := by
        rw [← pow_add,show j+(e-j)=e by omega]
      simp only [Nat.add_sub_cancel,inv_pow]
      rw [he,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero j hpr),one_mul]
theorem sigma_ratio_eq_localAbundance {n : ℕ} (hn : 0 < n) :
    (ArithmeticFunction.sigma 1 n : ℝ)/n =
      ∏ p ∈ n.primeFactors, localAbundance p (n.factorization p) := by
  calc
    _ = (∏ p ∈ n.primeFactors, ∑ j ∈ Finset.range (n.factorization p+1), (p:ℝ)^j) /
        (∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p) := by
      congr 1
      · exact_mod_cast (show ArithmeticFunction.sigma 1 n =
            ∏ p ∈ n.primeFactors, ∑ j ∈ Finset.range (n.factorization p+1), p^j by
          rw [ArithmeticFunction.sigma_one_apply,Nat.sum_divisors hn.ne'])
      · exact_mod_cast Nat.prod_primeFactors_pow_factorization hn.ne'
    _ = _ := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      exact normalized_prime_power (Nat.prime_of_mem_primeFactors hp).ne_zero _
theorem squareCube_log_abundance {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Real.log ((ArithmeticFunction.sigma 1 (a^2*b^3) : ℝ)/(a^2*b^3:ℕ)) =
      ∑ p ∈ (a^2*b^3).primeFactors,
        Real.log (localAbundance p (2*a.factorization p+3*b.factorization p)) := by
  rw [sigma_ratio_eq_localAbundance (Nat.mul_pos (pow_pos ha _) (pow_pos hb _))]
  rw [Real.log_prod (fun p _ =>
    ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_localAbundance p _)))]
  simp only [Nat.factorization_mul (pow_ne_zero _ ha.ne') (pow_ne_zero _ hb.ne'),
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
end PowerfulDensity
end

section
namespace PowerfulDensity.PrimeStage
open FixedLog (Interval ceilDiv)
def Encloses (Q : ℕ) (a : Interval) (x : ℝ) : Prop :=
  (a.lo:ℝ)/Q ≤ x ∧ x ≤ (a.hi:ℝ)/Q
def unitBox (Q : ℕ) : Interval := ⟨Q,Q⟩
def timesRatio (a : Interval) (u v : ℕ) : Interval :=
  ⟨a.lo*u/v, ceilDiv (a.hi*u) v⟩
def product (Q : ℕ) (a b : Interval) : Interval :=
  ⟨a.lo*b.lo/Q, ceilDiv (a.hi*b.hi) Q⟩
def complement (Q : ℕ) (a : Interval) : Interval := ⟨Q-a.hi,Q-a.lo⟩
private theorem ceil_ge (a b : ℕ) (hb : 0 < b) : (a:ℝ)/b ≤ ceilDiv a b := by
  apply (div_le_iff₀ (by exact_mod_cast hb)).mpr
  exact_mod_cast (show a ≤ ceilDiv a b*b by
    unfold ceilDiv
    have h := Nat.mod_lt (a+b-1) hb
    have e := Nat.mod_add_div (a+b-1) b
    rw [Nat.mul_comm] at e
    omega)
theorem unit_sound {Q : ℕ} (hQ : 0 < Q) : Encloses Q (unitBox Q) 1 := by
  simp [Encloses, unitBox, Nat.cast_ne_zero.mpr hQ.ne']
theorem timesRatio_sound {Q : ℕ} {a : Interval} {x : ℝ} (h : Encloses Q a x)
    (u v : ℕ) (hv : 0 < v) : Encloses Q (timesRatio a u v) (x*((u:ℝ)/v)) := by
  have H (k : ℕ) : ((k*u:ℕ):ℝ)/v/Q = ((k:ℝ)/Q)*((u:ℝ)/v) := by push_cast; ring
  constructor
  · exact (div_le_div_of_nonneg_right Nat.cast_div_le (Nat.cast_nonneg Q)).trans
      ((H a.lo).le.trans (mul_le_mul_of_nonneg_right h.1 (by positivity)))
  · exact (mul_le_mul_of_nonneg_right h.2 (by positivity : 0 ≤ (u:ℝ)/v)).trans
      ((H a.hi).symm.le.trans (div_le_div_of_nonneg_right (ceil_ge _ _ hv) (Nat.cast_nonneg Q)))
theorem product_sound {Q : ℕ} (hQ : 0 < Q) {a b : Interval} {x y : ℝ}
    (ha : Encloses Q a x) (hb : Encloses Q b y) : Encloses Q (product Q a b) (x*y) := by
  have he (k l : ℕ) : ((k*l:ℕ):ℝ)/Q/Q = ((k:ℝ)/Q)*((l:ℝ)/Q) := by push_cast; ring
  have hx : 0 ≤ x := (by positivity : 0 ≤ (a.lo:ℝ)/Q).trans ha.1
  have hy : 0 ≤ y := (by positivity : 0 ≤ (b.lo:ℝ)/Q).trans hb.1
  constructor
  · exact (div_le_div_of_nonneg_right Nat.cast_div_le (Nat.cast_nonneg Q)).trans
      ((he a.lo b.lo).le.trans (mul_le_mul ha.1 hb.1 (by positivity) hx))
  · exact (mul_le_mul ha.2 hb.2 hy (by positivity)).trans ((he a.hi b.hi).symm.le.trans
      (div_le_div_of_nonneg_right (ceil_ge _ _ hQ) (Nat.cast_nonneg Q)))
theorem complement_sound {Q : ℕ} (hQ : 0 < Q) {a : Interval} {x : ℝ}
    (h : Encloses Q a x) (hx : x ≤ 1) : Encloses Q (complement Q a) (1-x) := by
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  have hL : a.lo ≤ Q := by
    exact_mod_cast (show (a.lo:ℝ) ≤ Q by simpa using (div_le_iff₀ hq).mp (h.1.trans hx))
  have H (k : ℕ) (hk : k ≤ Q) : ((Q-k:ℕ):ℝ)/Q = 1-(k:ℝ)/Q := by
    rw [Nat.cast_sub hk, sub_div, div_self hq.ne']
  constructor
  · change ((Q-a.hi:ℕ):ℝ)/Q ≤ 1-x
    by_cases hh : a.hi ≤ Q
    · rw [H _ hh]; linarith only [h.2]
    · simp only [Nat.sub_eq_zero_of_le (by omega : Q ≤ a.hi),Nat.cast_zero,zero_div]
      linarith only [hx]
  · change 1-x ≤ ((Q-a.lo:ℕ):ℝ)/Q
    rw [H _ hL]; linarith only [h.1]
def cubeRootIndex (Q p : ℕ) := Nat.sqrt (Q^2/p^3)
def cubeOne (Q p : ℕ) : Interval :=
  let h := cubeRootIndex Q p
  ⟨(timesRatio (unitBox Q) h (Q+h)).lo, (timesRatio (unitBox Q) (h+1) (Q+h+1)).hi⟩
theorem cubeRootIndex_bounds {Q p : ℕ} (hp : 0 < p) :
    (cubeRootIndex Q p : ℝ) ≤ (Q:ℝ)*cubeWeight p ∧
    (Q:ℝ)*cubeWeight p < (cubeRootIndex Q p : ℝ)+1 := by
  have he : cubeRootIndex Q p = ⌊(Q:ℝ)*cubeWeight p⌋₊ := by
    rw [cubeRootIndex, fiber_floor _ _ hp, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg Q)]
    simp [cubeWeight, div_eq_mul_inv]
  rw [he]
  exact ⟨Nat.floor_le (by unfold cubeWeight; positivity), Nat.lt_floor_add_one _⟩
theorem cubeOne_sound {Q p : ℕ} (hQ : 0 < Q) (hp : 0 < p) :
    Encloses Q (cubeOne Q p) (cubeWeight p/(1+cubeWeight p)) := by
  let h := cubeRootIndex Q p
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  have hc : 0 ≤ cubeWeight p := by unfold cubeWeight; positivity
  have H : (h:ℝ) ≤ (Q:ℝ)*cubeWeight p ∧ (Q:ℝ)*cubeWeight p < (h:ℝ)+1 :=
    cubeRootIndex_bounds (Q := Q) hp
  have hlo : (h:ℝ)/Q ≤ cubeWeight p := (div_le_iff₀ hq).mpr (by linarith only [H.1])
  have hhi : cubeWeight p ≤ ((h+1:ℕ):ℝ)/Q := (le_div_iff₀ hq).mpr (by
    push_cast
    linarith only [H.2])
  have mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
      u/(1+u) ≤ v/(1+v) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith only [huv]
  have eqn (k : ℕ) : (k:ℝ)/((Q+k:ℕ):ℝ) = ((k:ℝ)/Q)/(1+(k:ℝ)/Q) := by
    push_cast
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    field_simp [hq.ne'] <;> ring
  have enc (k : ℕ) := timesRatio_sound (unit_sound hQ) k (Q+k) (by omega)
  have lo := (enc h).1
  have hi := (enc (h+1)).2
  rw [one_mul, eqn] at lo hi
  rw [← Nat.add_assoc Q h 1] at hi
  exact ⟨lo.trans (mono (by positivity) hlo), (mono hc hhi).trans hi⟩
def geoTail (Q p : ℕ) : ℕ → Interval
  | 0 => unitBox Q
  | j+1 => timesRatio (geoTail Q p j) 1 p
def atom (Q p j : ℕ) := timesRatio (geoTail Q p j) (p-1) p
def joint (Q p j : ℕ) (bit : Bool) := product Q (atom Q p j)
  (if bit then cubeOne Q p else complement Q (cubeOne Q p))
theorem geoTail_sound {Q p : ℕ} (hQ : 0 < Q) (hp : 0 < p) (j : ℕ) :
    Encloses Q (geoTail Q p j) ((1/(p:ℝ))^j) := by
  induction j with
  | zero => simpa only [geoTail, pow_zero] using unit_sound hQ
  | succ j ih => simpa only [geoTail, pow_succ, Nat.cast_one] using timesRatio_sound ih 1 p hp
theorem joint_sound {Q p : ℕ} (hQ : 0 < Q) (hp : p.Prime) (j : ℕ) (bit : Bool) :
    Encloses Q (joint Q p j bit) (((1-1/(p:ℝ))/(p:ℝ)^j) *
      ((if bit then cubeWeight p else 1)/(1+cubeWeight p))) := by
  have hp' : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hA := timesRatio_sound (geoTail_sound hQ hp.pos j) (p-1) p hp.pos
  have he : (1/(p:ℝ))^j * (((p-1:ℕ):ℝ)/p) = (1-1/(p:ℝ))/(p:ℝ)^j := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one, div_pow, one_pow]
    field_simp [hp'] <;> ring
  rw [he] at hA
  have hB := cubeOne_sound hQ hp.pos
  have hc : 0 ≤ cubeWeight p := by unfold cubeWeight; positivity
  cases bit with
  | true => exact product_sound hQ hA hB
  | false =>
    have hprob : cubeWeight p/(1+cubeWeight p) ≤ 1 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hz := complement_sound hQ hB hprob
    have eqz : 1-cubeWeight p/(1+cubeWeight p) = 1/(1+cubeWeight p) := by
      field_simp [show (1+cubeWeight p) ≠ 0 by linarith]
      <;> ring
    rw [eqz] at hz
    exact product_sound hQ hA hz
def absent (Q p : ℕ) : Interval := product Q (complement Q (cubeOne Q p)) (atom Q p 0)
theorem grouped_probability {Q p : ℕ} (hQ : 0 < Q) (hp : p.Prime) :
    Encloses Q (complement Q (absent Q p)) (1-(1-1/(p:ℝ))/(1+cubeWeight p)) := by
  have he : joint Q p 0 false = absent Q p := by
    simp [joint, absent, product, Nat.mul_comm]
  have ha := joint_sound hQ hp 0 false
  rw [he] at ha
  change Encloses Q (absent Q p) (((1-1/(p:ℝ))/(p:ℝ)^0)*(1/(1+cubeWeight p))) at ha
  have eqn : ((1-1/(p:ℝ))/(p:ℝ)^0)*(1/(1+cubeWeight p)) =
      (1-1/(p:ℝ))/(1+cubeWeight p) := by ring
  rw [eqn] at ha
  apply complement_sound hQ ha
  have hc : 0 ≤ cubeWeight p := by unfold cubeWeight; positivity
  apply (div_le_iff₀ (by linarith)).mpr
  linarith only [hc, (by positivity : 0 ≤ 1/(p:ℝ))]
theorem grouped_log_bounds {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    Real.log (localAbundance p 2) ≤ Real.log (localAbundance p e) ∧
      Real.log (localAbundance p e) ≤ Real.log ((p:ℝ)/(p-1:ℝ)) := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hpos (j : ℕ) : 0 < localAbundance p j :=
    zero_lt_one.trans_le (one_le_localAbundance p j)
  constructor
  · apply Real.log_le_log (hpos 2)
    unfold localAbundance
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun i _ _ => by positivity)
  · apply Real.log_le_log (hpos e)
    unfold localAbundance
    rw [geom_sum_inv hp1.ne' (by positivity : (p:ℝ) ≠ 0)]
    calc
      _ ≤ ((p:ℝ)-1)⁻¹ * p := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity))
        (inv_nonneg.mpr (by linarith))
      _ = _ := by ring
end PowerfulDensity.PrimeStage
end

section
namespace PowerfulDensity
noncomputable def activePrimeMass (p : ℕ) : ℝ := 1 - (1 - 1/(p:ℝ))/(1 + cubeWeight p)
theorem cubeWeight_eq (p : ℕ) : cubeWeight p = 1/((p:ℝ)*Real.sqrt p) := by
  unfold cubeWeight
  rw [pow_succ,Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
theorem activePrimeMass_eq {p : ℕ} (hp : p.Prime) :
    activePrimeMass p = (Real.sqrt p+1)/((p:ℝ)*Real.sqrt p+1) := by
  have h : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hroot : 0 < Real.sqrt (p:ℝ) := Real.sqrt_pos.2 h
  unfold activePrimeMass
  rw [cubeWeight_eq]
  field_simp <;> ring
private theorem active_ratio_antitone {p x y : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (y+1)/(p*y+1) ≤ (x+1)/(p*x+1) := by
  have hpn := zero_le_one.trans hp
  have hy := hx.trans hxy
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hxy)]
theorem activePrimeMass_sqrt_bounds {p : ℕ} (hp : p.Prime) :
    ((p.sqrt:ℝ)+2)/((p:ℝ)*(p.sqrt+1:ℝ)+1) ≤ activePrimeMass p ∧
      activePrimeMass p ≤ ((p.sqrt:ℝ)+1)/((p:ℝ)*p.sqrt+1) := by
  have h0 : 0 ≤ Real.sqrt (p:ℝ) := Real.sqrt_nonneg _
  have hlo : (p.sqrt:ℝ) ≤ Real.sqrt (p:ℝ) := Real.nat_sqrt_le_real_sqrt
  have hhi : Real.sqrt (p:ℝ) ≤ p.sqrt+1 := Real.real_sqrt_le_nat_sqrt_succ
  rw [activePrimeMass_eq hp]
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  constructor
  · convert active_ratio_antitone hp1 h0 hhi using 1 <;> ring
  · exact active_ratio_antitone hp1 (by positivity) hlo
end PowerfulDensity
end

section
namespace PowerfulDensity
theorem tail_reciprocal_kernel (B N : ℕ) (hB : 0 < B) :
    (∑ p ∈ Finset.Ioc B N, (1 : ℝ) / ((p : ℝ) * (p - 1 : ℝ))) ≤ 1 / (B : ℝ) := by
  by_cases hBN : B ≤ N
  · have heq :
        (∑ p ∈ Finset.Ioc B N, (1 : ℝ) / ((p : ℝ) * (p - 1 : ℝ))) =
          1 / (B : ℝ) - 1 / (N : ℝ) := by
      induction N, hBN using Nat.le_induction with
      | base => simp
      | succ n hBn ih =>
        have hs : Finset.Ioc B (n+1) = insert (n+1) (Finset.Ioc B n) := by
          ext p
          simp only [Finset.mem_Ioc, Finset.mem_insert]
          omega
        have hmem : n+1 ∉ Finset.Ioc B n := by simp
        have hn : (0 : ℝ) < n := by exact_mod_cast hB.trans_le hBn
        rw [hs, Finset.sum_insert hmem, ih, Nat.cast_add_one]
        have hone : (n : ℝ)+1-1 = n := by ring
        rw [hone]
        have hstep : (1 : ℝ)/(((n : ℝ)+1)*n) = 1/(n : ℝ) - 1/((n : ℝ)+1) := by
          field_simp [hn.ne', (by positivity : (n : ℝ)+1 ≠ 0)] <;> ring
        rw [hstep]
        ring
    rw [heq]
    exact sub_le_self _ (by positivity)
  · rw [Finset.Ioc_eq_empty_of_le (by omega : N ≤ B), Finset.sum_empty]
    positivity
theorem empirical_tail_total (B N : ℕ) (hB : 0 < B) (s : ℕ → Finset ℕ)
    (hs : ∀ a ∈ Finset.Ioc 0 N, ∀ p ∈ s a, B < p ∧ p ∣ a) :
    (∑ a ∈ Finset.Ioc 0 N, ∑ p ∈ s a, (1 : ℝ) / (p - 1 : ℝ)) ≤ (N : ℝ)/B := by
  classical
  calc
    _ ≤ ∑ a ∈ Finset.Ioc 0 N, ∑ p ∈ Finset.Ioc B N,
        if p ∣ a then (1 : ℝ)/(p - 1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro a ha
      have ha' := Finset.mem_Ioc.mp ha
      have hsub : s a ⊆ Finset.Ioc B N := by
        intro p hp
        exact Finset.mem_Ioc.mpr ⟨(hs a ha p hp).1,
          (Nat.le_of_dvd ha'.1 (hs a ha p hp).2).trans ha'.2⟩
      calc
        _ = ∑ p ∈ s a, if p ∣ a then (1 : ℝ)/(p - 1 : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [if_pos (hs a ha p hp).2]
        _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro p hp _
          have hp1 : (1 : ℝ) < p := by
            exact_mod_cast (show 1 < p by have := (Finset.mem_Ioc.mp hp).1; omega)
          have hden : 0 ≤ (p : ℝ)-1 := sub_nonneg.mpr hp1.le
          split <;> positivity
    _ = ∑ p ∈ Finset.Ioc B N, ∑ a ∈ Finset.Ioc 0 N,
        if p ∣ a then (1 : ℝ)/(p - 1 : ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ p ∈ Finset.Ioc B N, (N : ℝ)*(1/((p : ℝ)*(p - 1 : ℝ))) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp1 : (1 : ℝ) < p := by
        exact_mod_cast (show 1 < p by have := (Finset.mem_Ioc.mp hp).1; omega)
      have hp0 : (0 : ℝ) < p := by linarith
      have hden : 0 ≤ (p : ℝ)-1 := sub_nonneg.mpr hp1.le
      have hc : ((N / p : ℕ) : ℝ) ≤ (N : ℝ)/p := by
        apply (le_div_iff₀ hp0).2
        exact_mod_cast Nat.div_mul_le_self N p
      calc
        _ = ((N / p : ℕ) : ℝ)*(1/(p - 1 : ℝ)) := by
          rw [← Finset.sum_filter]
          simp [Nat.Ioc_filter_dvd_card_eq_div]
        _ ≤ ((N : ℝ)/p)*(1/(p - 1 : ℝ)) := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left (tail_reciprocal_kernel B N hB) (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
theorem large_prime_dvd_square_base {a b B p : ℕ} (hb : 0 < b) (hbB : b ≤ B)
    (hp : p.Prime) (hpB : B < p) (hd : p ∣ a^2*b^3) : p ∣ a := by
  rcases hp.dvd_mul.mp hd with ha | hbc
  · exact hp.dvd_of_dvd_pow ha
  · have hp_le_b := Nat.le_of_dvd hb (hp.dvd_of_dvd_pow hbc)
    omega
noncomputable def largePrimeMass (B a b : ℕ) : ℝ :=
  ∑ p ∈ (a^2*b^3).primeFactors.filter (fun p => B < p), (1 : ℝ)/(p - 1 : ℝ)
theorem largePrimeMass_mean (B N b : ℕ) (hb : 0 < b) (hbB : b ≤ B) :
    (∑ a ∈ Finset.Ioc 0 N, largePrimeMass B a b) / (N : ℝ) ≤ 1/(B : ℝ) := by
  have hB : 0 < B := hb.trans_le hbB
  have htot := empirical_tail_total B N hB
    (fun a => (a^2*b^3).primeFactors.filter (fun p => B < p)) (by
      intro a ha p hp
      obtain ⟨hpf, hlt⟩ := Finset.mem_filter.mp hp
      exact ⟨hlt, large_prime_dvd_square_base hb hbB (Nat.prime_of_mem_primeFactors hpf)
        hlt (Nat.dvd_of_mem_primeFactors hpf)⟩)
  by_cases hN : N = 0
  · simp [hN] <;> positivity
  · have hn : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    apply (div_le_iff₀ hn).2
    change (∑ a ∈ Finset.Ioc 0 N, largePrimeMass B a b) ≤ _
    calc
      _ ≤ (N : ℝ) / B := htot
      _ = 1 / (B : ℝ) * (N : ℝ) := by ring
theorem largePrimeMass_nonneg (B a b : ℕ) : 0 ≤ largePrimeMass B a b := by
  apply Finset.sum_nonneg
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hden : 0 ≤ (p : ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hp'.one_le)
  positivity
theorem largePrimeMass_outliers (B N b : ℕ) (hb : 0 < b) (hbB : b ≤ B)
    (η : ℝ) (hη : 0 < η) :
    (((Finset.Ioc 0 N).filter (fun a => η ≤ largePrimeMass B a b)).card : ℝ) / N ≤
      1 / ((B : ℝ)*η) := by
  classical
  let I := Finset.Ioc 0 N
  let E := I.filter (fun a => η ≤ largePrimeMass B a b)
  have hsum : (E.card : ℝ)*η ≤ ∑ a ∈ I, largePrimeMass B a b := calc
    _ = ∑ _a ∈ E, η := by simp
    _ ≤ ∑ a ∈ E, largePrimeMass B a b :=
      Finset.sum_le_sum (fun a ha => (Finset.mem_filter.mp ha).2)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun a _ _ => largePrimeMass_nonneg B a b)
  have hmean := largePrimeMass_mean B N b hb hbB
  change (E.card : ℝ) / N ≤ _
  by_cases hN : N = 0
  · rw [hN]
    simp only [Nat.cast_zero, div_zero]
    positivity
  · have hn : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hB : (0 : ℝ) < B := by exact_mod_cast hb.trans_le hbB
    change (∑ a ∈ I, largePrimeMass B a b) / (N : ℝ) ≤ 1/(B : ℝ) at hmean
    have hbound := hsum.trans ((div_le_iff₀ hn).mp hmean)
    field_simp [ne_of_gt hn, ne_of_gt hB, ne_of_gt hη] at hbound ⊢
    linarith
end PowerfulDensity
end

section
namespace PowerfulDensity
theorem tail_active_le {B p : ℕ} (hB : 0 < B) (hBp : B < p) (hp : p.Prime) :
    activePrimeMass p ≤ (1 + 1/Real.sqrt B)/(p : ℝ) := by
  have hb' : (0 : ℝ) < B := by exact_mod_cast hB
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hr : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.2 hp'
  have hs : Real.sqrt (B : ℝ) ≤ Real.sqrt (p : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hBp.le)
  rw [activePrimeMass_eq hp]
  calc
    _ ≤ (Real.sqrt (p : ℝ)+1)/((p : ℝ)*Real.sqrt p) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hp' hr) (by linarith)
    _ = (1 + 1/Real.sqrt (p : ℝ))/(p : ℝ) := by
      field_simp [hp'.ne',hr.ne'] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (add_le_add_right (one_div_le_one_div_of_le (Real.sqrt_pos.2 hb') hs) _) hp'.le
theorem tail_scaled_log_bounds {B p : ℕ} (hBp : B < p) (hp : p.Prime) (e : ℕ) :
    0 ≤ (B : ℝ)*Real.log (localAbundance p e) ∧ (B : ℝ)*Real.log (localAbundance p e) ≤ 1 := by
  obtain ⟨hlo,hhi⟩ := log_localAbundance_bounds hp e
  have hden : 0 < (p : ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have hle : (B : ℝ) ≤ (p : ℝ)-1 := by
    have h : B+1 ≤ p := hBp
    have h' : (B : ℝ)+1 ≤ p := by exact_mod_cast h
    linarith
  refine ⟨mul_nonneg (by positivity) hlo, ?_⟩
  calc
    _ ≤ (B : ℝ)*(1/((p : ℝ)-1)) := mul_le_mul_of_nonneg_left hhi (by positivity)
    _ = (B : ℝ)/((p : ℝ)-1) := by ring
    _ ≤ 1 := (div_le_one hden).2 hle
theorem tail_local_mean_le {Ω : Type*} (D : Finset Ω) (m : Ω → ℝ) (e : Ω → ℕ)
    {p : ℕ} (hp : p.Prime) (hm : ∀ a ∈ D, 0 ≤ m a)
    (hactive : (∑ a ∈ D.filter (fun a => e a ≠ 0), m a) ≤ activePrimeMass p) :
    (∑ a ∈ D, m a * Real.log (localAbundance p (e a))) ≤ activePrimeMass p / ((p : ℝ)-1) := by
  classical
  let E := D.filter (fun a => e a ≠ 0)
  have hden : 0 < (p : ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  calc
    _ = ∑ a ∈ E, m a * Real.log (localAbundance p (e a)) := by
      dsimp [E]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a ha
      by_cases h : e a = 0
      · simp [h,localAbundance]
      · simp [h]
    _ ≤ ∑ a ∈ E, m a * (1/((p : ℝ)-1)) := Finset.sum_le_sum (fun a ha =>
      mul_le_mul_of_nonneg_left (log_localAbundance_bounds hp _).2 (hm a (Finset.mem_filter.mp ha).1))
    _ = (∑ a ∈ E, m a)*(1/((p : ℝ)-1)) := (Finset.sum_mul _ _ _).symm
    _ ≤ activePrimeMass p * (1/((p : ℝ)-1)) := mul_le_mul_of_nonneg_right hactive (by positivity)
    _ = _ := by ring
theorem tail_mean_le {B : ℕ} (hB : 0 < B) (s : Finset ℕ)
    (hs : ∀ p ∈ s, B < p ∧ p.Prime) (μ : ℕ → ℝ)
    (hμ : ∀ p ∈ s, μ p ≤ activePrimeMass p / ((p : ℝ)-1)) :
    (∑ p ∈ s, μ p) ≤ (1+1/Real.sqrt (B : ℝ))/(B : ℝ) := by
  classical
  let c := 1 + 1/Real.sqrt (B : ℝ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hsub : s ⊆ Finset.Ioc B (s.sup id) := fun p hp =>
    Finset.mem_Ioc.mpr ⟨(hs p hp).1,Finset.le_sup (f := id) hp⟩
  calc
    _ ≤ ∑ p ∈ s, c*(1/((p : ℝ)*((p : ℝ)-1))) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hBp,hprime⟩ := hs p hp
      have hd : 0 < (p : ℝ)-1 := sub_pos.mpr (by exact_mod_cast hprime.one_lt)
      calc
        μ p ≤ _ := hμ p hp
        _ ≤ (c/(p : ℝ))/((p : ℝ)-1) :=
          div_le_div_of_nonneg_right (tail_active_le hB hBp hprime) hd.le
        _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
    _ ≤ ∑ p ∈ Finset.Ioc B (s.sup id), c*(1/((p : ℝ)*((p : ℝ)-1))) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro p hmem _
      have hp1 : (1 : ℝ) < p := by
        exact_mod_cast (show 1 < p by have := (Finset.mem_Ioc.mp hmem).1; omega)
      have hd := sub_pos.mpr hp1
      positivity
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      simpa only [c,div_eq_mul_inv,one_mul] using
        mul_le_mul_of_nonneg_left (tail_reciprocal_kernel B (s.sup id) hB) hc
theorem tail_scaled_mean_le {B : ℕ} (hB : 200 ≤ B) (s : Finset ℕ)
    (hs : ∀ p ∈ s, B < p ∧ p.Prime) (μ : ℕ → ℝ)
    (hμ : ∀ p ∈ s, μ p ≤ activePrimeMass p / ((p : ℝ)-1)) :
    (B : ℝ)*(∑ p ∈ s, μ p) ≤ 15/14 := by
  have hb : 0 < B := by omega
  have hb' : 0 < (B : ℝ) := by exact_mod_cast hb
  have h := (le_div_iff₀ hb').mp (tail_mean_le hb s hs μ hμ)
  have hroot : (14 : ℝ) ≤ Real.sqrt (B : ℝ) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    exact_mod_cast (show 14^2 ≤ B by omega)
  have hr := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 14) hroot
  rw [mul_comm] at h
  linarith
end PowerfulDensity
end

section
namespace PowerfulDensity.Seed
open FixedLog (Interval ceilDiv)
open PrimeStage (Encloses product complement unitBox timesRatio)
def qbox (Q p : ℕ) : Interval :=
  let r := p.sqrt
  ⟨Q*(r+2)/(p*(r+1)+1), ceilDiv (Q*(r+1)) (p*r+1)⟩
theorem qbox_sound {Q p : ℕ} (hQ : 0 < Q) (hp : p.Prime) :
    Encloses Q (qbox Q p) (activePrimeMass p) := by
  have H := activePrimeMass_sqrt_bounds hp
  have lo := (PrimeStage.timesRatio_sound (PrimeStage.unit_sound hQ)
    (p.sqrt+2) (p*(p.sqrt+1)+1) (by omega)).1
  have hi := (PrimeStage.timesRatio_sound (PrimeStage.unit_sound hQ)
    (p.sqrt+1) (p*p.sqrt+1) (by omega)).2
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,one_mul] at lo hi
  exact ⟨lo.trans H.1,H.2.trans hi⟩
private theorem active_le_one {p : ℕ} (hp : p.Prime) : activePrimeMass p ≤ 1 := by
  rw [activePrimeMass_eq hp]
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hp1) (Real.sqrt_nonneg (p:ℝ))]
def activationArray (Q : ℕ) (ps : List ℕ) := ps.map (qbox Q)
structure PrefixCell where
  nohit : Interval
  anyHit : ℕ
def advance (Q : ℕ) (s : PrefixCell) (p : ℕ) : PrefixCell :=
  let q := qbox Q p
  ⟨product Q s.nohit (complement Q q), s.anyHit+q.hi⟩
def prefixes (Q : ℕ) (ps : List ℕ) : List PrefixCell :=
  ps.scanl (advance Q) ⟨unitBox Q,0⟩
def anyCost (Q : ℕ) (ps : List ℕ) := (ps.map (fun p => (qbox Q p).hi)).sum
theorem fold_any (Q : ℕ) (ps : List ℕ) (s : PrefixCell) :
    (ps.foldl (advance Q) s).anyHit = s.anyHit + anyCost Q ps := by
  induction ps generalizing s with
  | nil => simp [anyCost]
  | cons p ps ih => simp only [List.foldl_cons,ih,advance,anyCost,List.map_cons,List.sum_cons,Nat.add_assoc]
theorem fold_nohit {Q : ℕ} (hQ : 0 < Q) (ps : List ℕ) (hs : ∀ p ∈ ps, p.Prime)
    (s : PrefixCell) {v : ℝ} (hv : Encloses Q s.nohit v) :
    Encloses Q (ps.foldl (advance Q) s).nohit (v*(ps.map (fun p => 1-activePrimeMass p)).prod) := by
  induction ps generalizing s v with
  | nil => simpa using hv
  | cons p ps ih =>
    have hp := hs p List.mem_cons_self
    have hnew := PrimeStage.product_sound hQ hv
      (PrimeStage.complement_sound hQ (qbox_sound hQ hp) (active_le_one hp))
    have H := ih (fun q hq => hs q (List.mem_cons_of_mem _ hq)) (advance Q s p) hnew
    simpa only [List.foldl_cons,List.map_cons,List.prod_cons,mul_assoc] using H
theorem prefix_spec {Q : ℕ} (hQ : 0 < Q) (ps : List ℕ) (hs : ∀ p ∈ ps, p.Prime)
    (j : ℕ) (hj : j < (prefixes Q ps).length) :
    Encloses Q (prefixes Q ps)[j].nohit (((ps.take j).map (fun p => 1-activePrimeMass p)).prod) ∧
      (prefixes Q ps)[j].anyHit = anyCost Q (ps.take j) := by
  have hlen : j < (ps.scanl (advance Q) (PrefixCell.mk (unitBox Q) 0)).length := by
    simpa only [prefixes] using hj
  have hget : (prefixes Q ps)[j] = (ps.take j).foldl (advance Q) ⟨unitBox Q,0⟩ := by
    simpa only [prefixes] using (List.getElem_scanl (f := advance Q)
      (a := PrefixCell.mk (unitBox Q) 0) (l := ps) (i := j) hlen)
  have H := fold_nohit hQ (ps.take j) (fun p h => hs p (List.mem_of_mem_take h))
    (PrefixCell.mk (unitBox Q) 0) (PrimeStage.unit_sound hQ)
  constructor
  · apply (congrArg (fun s : PrefixCell => Encloses Q s.nohit
      (((ps.take j).map (fun p => 1-activePrimeMass p)).prod)) hget).mpr
    simpa only [one_mul] using H
  · exact (congrArg PrefixCell.anyHit hget).trans (by
      simpa only [Nat.zero_add] using fold_any Q (ps.take j) (PrefixCell.mk (unitBox Q) 0))
theorem any_block_bound {Q : ℕ} (hQ : 0 < Q) (before block : List ℕ)
    (hs : ∀ p ∈ block, p.Prime) :
    (block.map activePrimeMass).sum ≤ ((anyCost Q (before++block)-anyCost Q before : ℕ):ℝ)/Q := by
  have he : anyCost Q (before++block)-anyCost Q before = anyCost Q block := by simp [anyCost]
  rw [he]
  clear he
  induction block with
  | nil => simp [anyCost]
  | cons p ps ih =>
    have hp := (qbox_sound hQ (hs p List.mem_cons_self)).2
    have H := ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
    simpa only [anyCost,List.map_cons,List.sum_cons,Nat.cast_add,add_div] using add_le_add hp H
theorem prefix_difference_bound {Q : ℕ} (hQ : 0 < Q) (ps : List ℕ)
    (hs : ∀ p ∈ ps, p.Prime) (i j : ℕ) (hij : i ≤ j)
    (hi : i < (prefixes Q ps).length) (hj : j < (prefixes Q ps).length) :
    (((ps.drop i).take (j-i)).map activePrimeMass).sum ≤
      (((prefixes Q ps)[j].anyHit-(prefixes Q ps)[i].anyHit : ℕ):ℝ)/Q := by
  rw [(prefix_spec hQ ps hs j hj).2,(prefix_spec hQ ps hs i hi).2]
  have ht : ps.take j = ps.take i ++ (ps.drop i).take (j-i) := by
    rw [← List.take_add, show i+(j-i)=j by omega]
  rw [ht]
  exact any_block_bound hQ _ _ (fun p h => hs p (List.mem_of_mem_drop (List.mem_of_mem_take h)))
def terminal (Q B C : ℕ) := ceilDiv (Q*B*(C.sqrt+1)) (C.sqrt*C)
def meanIncrement (Q B p : ℕ) := ceilDiv ((qbox Q p).hi*B) (p-1)
def means (Q B C : ℕ) (ps : List ℕ) : List ℕ :=
  ps.scanr (fun p rest => rest + meanIncrement Q B p) (terminal Q B C)
theorem terminal_sound {Q B C : ℕ} (hQ : 0 < Q) (hB : 0 < B) (hC : 0 < C) :
    (1+1/Real.sqrt (C:ℝ))/(C:ℝ) ≤ (terminal Q B C : ℝ)/((Q*B:ℕ):ℝ) := by
  have hrn : 0 < C.sqrt := Nat.sqrt_pos.mpr hC
  have hr : 0 < (C.sqrt:ℝ) := by exact_mod_cast hrn
  have HC : 0 < (C:ℝ) := by exact_mod_cast hC
  have H := (PrimeStage.timesRatio_sound (PrimeStage.unit_sound (Nat.mul_pos hQ hB))
    (C.sqrt+1) (C.sqrt*C) (Nat.mul_pos hrn hC)).2
  simp only [one_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul] at H
  calc
    _ ≤ (1+1/(C.sqrt:ℝ))/(C:ℝ) := div_le_div_of_nonneg_right
      (add_le_add_right (one_div_le_one_div_of_le hr Real.nat_sqrt_le_real_sqrt) 1) HC.le
    _ = ((C.sqrt:ℝ)+1)/((C.sqrt:ℝ)*C) := by field_simp
    _ ≤ _ := by simpa only [terminal,PrimeStage.timesRatio,PrimeStage.unitBox,Nat.cast_mul] using H
theorem increment_sound {Q B p : ℕ} (hQ : 0 < Q) (hB : 0 < B) (hp : p.Prime) :
    activePrimeMass p / ((p:ℝ)-1) ≤ (meanIncrement Q B p : ℝ)/((Q*B:ℕ):ℝ) := by
  have hB' : 0 < (B:ℝ) := by exact_mod_cast hB
  have hd : 0 < p-1 := by have h := hp.one_lt; omega
  have H := (PrimeStage.timesRatio_sound (qbox_sound hQ hp) B (p-1) hd).2
  have he : activePrimeMass p/((p:ℝ)-1) =
      (activePrimeMass p*((B:ℝ)/((p-1:ℕ):ℝ)))/B := by
    rw [Nat.cast_sub hp.one_le,Nat.cast_one]
    field_simp [hB'.ne']
  rw [he,Nat.cast_mul,← div_div]
  exact div_le_div_of_nonneg_right H hB'.le
theorem mean_fold {Q B : ℕ} (hQ : 0 < Q) (hB : 0 < B) (ps : List ℕ)
    (s : ℕ) (μ : ℕ → ℝ) (h : ∀ p ∈ ps, p.Prime ∧ μ p ≤ activePrimeMass p/((p:ℝ)-1))
    (v : ℝ) (hv : v ≤ (s:ℝ)/((Q*B:ℕ):ℝ)) :
    (ps.map μ).sum+v ≤
      ((ps.foldr (fun p rest => rest+meanIncrement Q B p) s : ℕ):ℝ)/((Q*B:ℕ):ℝ) := by
  induction ps with
  | nil => simpa using hv
  | cons p ps ih =>
    obtain ⟨hp,hμ⟩ := h p List.mem_cons_self
    have H := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have inc := hμ.trans (increment_sound hQ hB hp)
    simp only [List.map_cons,List.sum_cons,List.foldr_cons,Nat.cast_add,add_div]
    linarith only [H,inc]
theorem mean_spec {Q B C : ℕ} (hQ : 0 < Q) (hB : 0 < B) (hC : 0 < C)
    (ps : List ℕ) (μ : ℕ → ℝ) (hp : ∀ p ∈ ps, p.Prime ∧ μ p ≤ activePrimeMass p/((p:ℝ)-1))
    (far : Finset ℕ) (hf : ∀ p ∈ far, C < p ∧ p.Prime)
    (hμ : ∀ p ∈ far, μ p ≤ activePrimeMass p/((p:ℝ)-1))
    (j : ℕ) (hj : j < (means Q B C ps).length) :
    ((ps.drop j).map μ).sum + (∑ p ∈ far, μ p) ≤
      ((means Q B C ps)[j]:ℝ)/((Q*B:ℕ):ℝ) := by
  have hget : (means Q B C ps)[j] =
      (ps.drop j).foldr (fun p rest => rest+meanIncrement Q B p) (terminal Q B C) :=
    List.getElem_scanr (f := fun p rest => rest+meanIncrement Q B p) (b := terminal Q B C)
      (l := ps) (i := j) hj
  rw [hget]
  exact mean_fold hQ hB _ _ _ (fun p h => hp p (List.mem_of_mem_drop h)) _
    ((tail_mean_le hC far hf μ hμ).trans (terminal_sound hQ hB hC))
end PowerfulDensity.Seed
end

section
namespace PowerfulDensity.BandSeed
def bandPrimes (word a b : Nat) : List Nat :=
  let first := a+1
  let slice := word >>> first
  ((List.range (b-a)).filter (fun j => slice.testBit j)).map (first+·)
theorem mem_bandPrimes {word a b p : Nat} :
    p ∈ bandPrimes word a b ↔ a < p ∧ p ≤ b ∧ word.testBit p = true := by
  simp only [bandPrimes, List.mem_map, List.mem_filter, List.mem_range, Nat.testBit_shiftRight]
  constructor
  · rintro ⟨j, ⟨hj, hb⟩, rfl⟩
    exact ⟨by omega, by omega, by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hb⟩
  · rintro ⟨ha, hb, hw⟩
    refine ⟨p-(a+1), ⟨by omega, ?_⟩, by omega⟩
    convert hw using 1 <;> congr 1 <;> omega
theorem mem_primeBand {C a b p : Nat} (hb : b ≤ C) :
    p ∈ bandPrimes (PackedSieve.primeWord C) a b ↔ a < p ∧ p ≤ b ∧ p.Prime := by
  rw [mem_bandPrimes, PackedSieve.primeWord_bit]
  exact ⟨fun ⟨ha,hp,_,h⟩ => ⟨ha,hp,h⟩, fun ⟨ha,hp,h⟩ => ⟨ha,hp,hp.trans hb,h⟩⟩
def bandTransition (word : Nat) (a b : Boundary) : Bool := Id.run do
  let ps := bandPrimes word a.edge b.edge
  let start : Seed.PrefixCell := ⟨⟨a.absentLo,a.absentHi⟩,a.totalHit⟩
  let result := ps.foldl (Seed.advance q) start
  let cost := (ps.map (Seed.meanIncrement q 800)).sum
  return a.edge < b.edge && result.nohit.lo == b.absentLo &&
    result.nohit.hi == b.absentHi && result.anyHit == b.totalHit && a.mean == b.mean+cost
end PowerfulDensity.BandSeed
end

section
namespace PowerfulDensity.BandSeed
def absenceBox (a : Boundary) : FixedLog.Interval := ⟨a.absentLo,a.absentHi⟩
def prefixCell (a : Boundary) : Seed.PrefixCell := ⟨absenceBox a,a.totalHit⟩
theorem bandTransition_out {w : Nat} {a b : Boundary} (h : bandTransition w a b = true) :
    a.edge < b.edge ∧
    ((bandPrimes w a.edge b.edge).foldl (Seed.advance q) (prefixCell a)).nohit = absenceBox b ∧
    ((bandPrimes w a.edge b.edge).foldl (Seed.advance q) (prefixCell a)).anyHit = b.totalHit ∧
    a.mean = b.mean+((bandPrimes w a.edge b.edge).map (Seed.meanIncrement q 800)).sum := by
  simp [bandTransition, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨he,hlo⟩,hhi⟩,hh⟩,hm⟩ := h
  refine ⟨he, ?_, hh, hm⟩
  exact congrArg₂ FixedLog.Interval.mk hlo hhi
theorem band_absence {C : Nat} {a b : Boundary} (hb : b.edge ≤ C)
    (h : bandTransition (PackedSieve.primeWord C) a b = true) {v : ℝ}
    (hv : PrimeStage.Encloses q (absenceBox a) v) :
    PrimeStage.Encloses q (absenceBox b) (v *
      ((bandPrimes (PackedSieve.primeWord C) a.edge b.edge).map (fun p => 1-activePrimeMass p)).prod) := by
  rw [← (bandTransition_out h).2.1]
  exact Seed.fold_nohit (by decide) _ (fun _ hp => ((mem_primeBand (a:=a.edge) (b:=b.edge) (C:=C) hb).mp hp).2.2) (prefixCell a) hv
theorem band_hit {C : Nat} {a b : Boundary} (hb : b.edge ≤ C)
    (h : bandTransition (PackedSieve.primeWord C) a b = true) :
    ((bandPrimes (PackedSieve.primeWord C) a.edge b.edge).map activePrimeMass).sum ≤
      ((b.totalHit-a.totalHit:Nat):ℝ)/q := by
  let ps := bandPrimes (PackedSieve.primeWord C) a.edge b.edge
  have HH := (bandTransition_out h).2.2.1
  rw [Seed.fold_any] at HH
  change a.totalHit+Seed.anyCost q ps=b.totalHit at HH
  have hk : b.totalHit-a.totalHit=Seed.anyCost q ps := by omega
  rw [hk]
  simpa [Seed.anyCost] using Seed.any_block_bound (Q:=q) (by decide) [] ps
    (fun _ hp => ((mem_primeBand (a:=a.edge) (b:=b.edge) (C:=C) hb).mp hp).2.2)
private theorem sum_cost (ps : List Nat) (hp : ∀ p ∈ ps, Nat.Prime p) :
    (ps.map (fun p => activePrimeMass p/((p:ℝ)-1))).sum ≤
      ((ps.map (Seed.meanIncrement q 800)).sum:ℝ)/((q*800:Nat):ℝ) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
    exact add_le_add (Seed.increment_sound (by decide) (by decide) (hp p List.mem_cons_self))
      (ih (fun a h => hp a (List.mem_cons_of_mem p h)))
theorem band_mean {C : Nat} {a b : Boundary} (hb : b.edge ≤ C)
    (h : bandTransition (PackedSieve.primeWord C) a b = true)
    {v : ℝ} (hv : v ≤ (b.mean:ℝ)/((q*800:Nat):ℝ)) :
    ((bandPrimes (PackedSieve.primeWord C) a.edge b.edge).map
      (fun p => activePrimeMass p/((p:ℝ)-1))).sum + v ≤ (a.mean:ℝ)/((q*800:Nat):ℝ) := by
  let ps := bandPrimes (PackedSieve.primeWord C) a.edge b.edge
  have hcost := sum_cost ps (fun _ hp => ((mem_primeBand (a:=a.edge) (C:=C) hb).mp hp).2.2)
  have hh := add_le_add hcost hv
  rw [← add_div, ← Nat.cast_add] at hh
  have he : (ps.map (Seed.meanIncrement q 800)).sum + b.mean = a.mean :=
    (Nat.add_comm _ _).trans (bandTransition_out h).2.2.2.symm
  rw [he] at hh
  exact hh
end PowerfulDensity.BandSeed
end

section
namespace PowerfulDensity
private theorem compact_exp_chord {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1+(Real.exp 1-1)*x := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hx1) hx (show 1-x+x=1 by ring)
  simp [smul_eq_mul] at h
  linarith
theorem local_exponential_moment_le {κ : Type*} (s : Finset κ) (m x : κ → ℝ)
    (hm : ∀ k ∈ s, 0 ≤ m k) (hsub : (∑ k ∈ s, m k) ≤ 1)
    (hx : ∀ k ∈ s, 0 ≤ x k ∧ x k ≤ 1) {μ : ℝ} (hmean : (∑ k ∈ s, m k*x k) ≤ μ) :
    (∑ k ∈ s, m k * Real.exp (x k)) ≤ 1+(Real.exp 1-1)*μ := by
  let c := Real.exp 1-1
  have hc : 0 ≤ c := by dsimp [c]; linarith [Real.exp_one_gt_two]
  calc
    _ ≤ ∑ k ∈ s, m k*(1+c*x k) := Finset.sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_left (compact_exp_chord (hx k hk).1 (hx k hk).2) (hm k hk)
    _ = (∑ k ∈ s, m k)+c*(∑ k ∈ s, m k*x k) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ ≤ _ := add_le_add hsub (mul_le_mul_of_nonneg_left hmean hc)
theorem compact_product_moment_le {ι κ : Type*} [Fintype ι]
    (A : ι → Finset κ) (m x : ι → κ → ℝ) (μ : ι → ℝ)
    (hm : ∀ i a, a ∈ A i → 0 ≤ m i a)
    (hsub : ∀ i, (∑ a ∈ A i, m i a) ≤ 1)
    (hx : ∀ i a, a ∈ A i → 0 ≤ x i a ∧ x i a ≤ 1)
    (hmean : ∀ i, (∑ a ∈ A i, m i a*x i a) ≤ μ i) :
    (∏ i, ∑ a ∈ A i, m i a*Real.exp (x i a)) ≤
      Real.exp ((Real.exp 1-1)*(∑ i, μ i)) := by
  calc
    _ ≤ ∏ i, Real.exp ((Real.exp 1-1)*μ i) := by
      apply Finset.prod_le_prod
      · intro i _
        exact Finset.sum_nonneg (fun a ha => mul_nonneg (hm i a ha) (Real.exp_pos _).le)
      · intro i _
        refine (local_exponential_moment_le (A i) (m i) (x i) (hm i) (hsub i) (hx i) (hmean i)).trans ?_
        simpa only [add_comm] using Real.add_one_le_exp ((Real.exp 1-1)*μ i)
    _ = _ := by rw [Finset.mul_sum, Real.exp_sum]
theorem compact_exponent_lt_two {M : ℝ} (hM : M ≤ 15/14) :
    (Real.exp 1-1)*M < 2 := by
  have hc : 0 ≤ Real.exp 1-1 := by linarith [Real.exp_one_gt_two]
  have h := mul_le_mul_of_nonneg_left hM hc
  linarith [Real.exp_one_lt_d9]
theorem compact_exponential_markov {Ω : Type*} (D : Finset Ω) (m x : Ω → ℝ) (u : ℝ)
    (hm : ∀ a ∈ D, 0 ≤ m a) (hmom : (∑ a ∈ D, m a*Real.exp (x a)) ≤ Real.exp 2) :
    (∑ a ∈ D.filter (fun a => u ≤ x a), m a) ≤ Real.exp (2-u) := by
  classical
  let E := D.filter (fun a => u ≤ x a)
  change (∑ a ∈ E, m a) ≤ _
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos u)]
  calc
    _ = ∑ a ∈ E, m a*Real.exp u := Finset.sum_mul _ _ _
    _ ≤ ∑ a ∈ E, m a*Real.exp (x a) := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨haD,haT⟩ := Finset.mem_filter.mp ha
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr haT) (hm a haD)
    _ ≤ ∑ a ∈ D, m a*Real.exp (x a) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun a ha _ => mul_nonneg (hm a ha) (Real.exp_pos _).le)
    _ ≤ _ := hmom
theorem compact_box_chernoff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (A : ι → Finset κ) (m x : ι → κ → ℝ) (μ : ι → ℝ) (u : ℝ)
    (hm : ∀ i a, a ∈ A i → 0 ≤ m i a)
    (hsub : ∀ i, (∑ a ∈ A i, m i a) ≤ 1)
    (hx : ∀ i a, a ∈ A i → 0 ≤ x i a ∧ x i a ≤ 1)
    (hmean : ∀ i, (∑ a ∈ A i, m i a*x i a) ≤ μ i)
    (hμ : (∑ i, μ i) ≤ 15/14) :
    (∑ e ∈ (Fintype.piFinset A).filter (fun e => u ≤ ∑ i, x i (e i)),
      ∏ i, m i (e i)) ≤ Real.exp (2-u) := by
  classical
  apply compact_exponential_markov (Fintype.piFinset A)
    (fun e => ∏ i, m i (e i)) (fun e => ∑ i, x i (e i)) u
  · intro e he
    exact Finset.prod_nonneg (fun i _ => hm i (e i) (Fintype.mem_piFinset.mp he i))
  · calc
      _ = ∑ e ∈ Fintype.piFinset A, ∏ i, (m i (e i)*Real.exp (x i (e i))) := by
        apply Finset.sum_congr rfl
        intro e _
        rw [Real.exp_sum, Finset.prod_mul_distrib]
      _ = ∏ i, ∑ a ∈ A i, m i a*Real.exp (x i a) :=
        (Finset.prod_univ_sum A (fun i a => m i a*Real.exp (x i a))).symm
      _ ≤ Real.exp ((Real.exp 1-1)*(∑ i, μ i)) :=
        compact_product_moment_le A m x μ hm hsub hx hmean
      _ ≤ _ := (Real.exp_lt_exp.mpr (compact_exponent_lt_two hμ)).le
theorem compact_chernoff_dyadic {u : ℝ} {z : ℕ} (hzu : (z : ℝ) ≤ u) (hz : 3 < z) :
    Real.exp (2-u) ≤ 1/(2 : ℝ)^(z-3) := by
  let k := z-3
  have hk : (z : ℝ) = (k : ℝ)+3 := by
    exact_mod_cast (by dsimp [k]; omega : z = k+3)
  have he : Real.exp (2-u) ≤ Real.exp (-(k : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ _ := he
    _ = 1/(Real.exp 1)^k := by rw [Real.exp_neg, ← Real.exp_nat_mul]; simp
    _ ≤ _ := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) Real.exp_one_gt_two.le k)
theorem compact_chernoff_floor {u : ℝ} (hu : 0 ≤ u) (hz : 3 < ⌊u⌋₊) :
    Real.exp (2-u) ≤ 1/(2 : ℝ)^(⌊u⌋₊-3) :=
  compact_chernoff_dyadic (Nat.floor_le hu) hz
theorem compact_chernoff_one_unit {u : ℝ} {z : ℕ} (hzu : (z : ℝ) ≤ u) (hz : 60 ≤ z) :
    Real.exp (2-u) ≤ 1/1000000000000 := by
  refine (compact_chernoff_dyadic hzu (by omega)).trans ?_
  apply one_div_le_one_div_of_le (by norm_num)
  calc
    (1000000000000 : ℝ) ≤ 2^57 := by norm_num
    _ ≤ (2 : ℝ)^(z-3) := pow_le_pow_right₀ (by norm_num) (by omega)
end PowerfulDensity
end

section
namespace PowerfulDensity
def orderedCross {ι : Type*} [DecidableEq ι] (s : Finset ι) (y : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s.erase i, y i * y j
theorem orderedCross_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (y : ι → ℝ)
    (hy : ∀ i ∈ s, 0 ≤ y i) : 0 ≤ orderedCross s y :=
  Finset.sum_nonneg (fun i hi => Finset.sum_nonneg (fun j hj =>
    mul_nonneg (hy i hi) (hy j (Finset.mem_erase.mp hj).2)))
theorem orderedCross_of_crossing {ι : Type*} [DecidableEq ι] (s : Finset ι) (y : ι → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (hy : ∀ i ∈ s, 0 ≤ y i ∧ y i ≤ t/2)
    (hcross : t ≤ ∑ i ∈ s, y i) : t^2/2 ≤ orderedCross s y := by
  calc
    t^2/2 = t*(t/2) := by ring
    _ ≤ (∑ i ∈ s, y i)*(t/2) := mul_le_mul_of_nonneg_right hcross (by positivity)
    _ = ∑ i ∈ s, y i*(t/2) := Finset.sum_mul _ _ _
    _ ≤ orderedCross s y := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (hy i hi).1
      have he := Finset.sum_erase_add s y hi
      linarith [(hy i hi).2]
theorem finite_factorial_markov {Ω ι : Type*} [DecidableEq ι]
    (D : Finset Ω) (s : Finset ι) (mass : Ω → ℝ) (y : Ω → ι → ℝ) {t : ℝ}
    (ht : 0 < t) (hm : ∀ a ∈ D, 0 ≤ mass a)
    (hy : ∀ a ∈ D, ∀ i ∈ s, 0 ≤ y a i ∧ y a i ≤ t/2) :
    (∑ a ∈ D.filter (fun a => t ≤ ∑ i ∈ s, y a i), mass a) ≤
      (2 * ∑ a ∈ D, mass a * orderedCross s (y a)) / t^2 := by
  classical
  let E := D.filter (fun a => t ≤ ∑ i ∈ s, y a i)
  have H : (∑ a ∈ E, mass a)*(t^2/2) ≤ ∑ a ∈ D, mass a * orderedCross s (y a) := calc
    _ = ∑ a ∈ E, mass a*(t^2/2) := Finset.sum_mul _ _ _
    _ ≤ ∑ a ∈ E, mass a * orderedCross s (y a) := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨haD,haT⟩ := Finset.mem_filter.mp ha
      exact mul_le_mul_of_nonneg_left (orderedCross_of_crossing s (y a) ht.le (hy a haD) haT)
        (hm a haD)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun a ha _ => mul_nonneg (hm a ha) (orderedCross_nonneg s (y a) (fun i hi => (hy a ha i hi).1)))
  change (∑ a ∈ E, mass a) ≤ _
  apply (le_div_iff₀ (sq_pos_of_pos ht)).2
  linarith
theorem orderedCross_mean_le_square {Ω ι : Type*} [DecidableEq ι]
    (D : Finset Ω) (s : Finset ι) (mass : Ω → ℝ) (y : Ω → ι → ℝ) (μ : ι → ℝ)
    (hμ : ∀ i ∈ s, 0 ≤ μ i)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, j ≠ i →
      (∑ a ∈ D, mass a * (y a i * y a j)) ≤ μ i * μ j) :
    (∑ a ∈ D, mass a * orderedCross s (y a)) ≤ (∑ i ∈ s, μ i)^2 := by
  classical
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s.erase i, ∑ a ∈ D, mass a * (y a i * y a j) := by
      simp only [orderedCross, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ ≤ ∑ i ∈ s, ∑ j ∈ s.erase i, μ i * μ j := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact hpair i hi j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, μ i * μ j := by
      apply Finset.sum_le_sum
      intro i hi
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun j hj _ => mul_nonneg (hμ i hi) (hμ j hj))
    _ = _ := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
theorem finite_independent_small_jump_bound {Ω ι : Type*} [DecidableEq ι]
    (D : Finset Ω) (s : Finset ι) (mass : Ω → ℝ) (y : Ω → ι → ℝ) (μ : ι → ℝ)
    {t : ℝ} (ht : 0 < t) (hm : ∀ a ∈ D, 0 ≤ mass a)
    (hy : ∀ a ∈ D, ∀ i ∈ s, 0 ≤ y a i ∧ y a i ≤ t/2)
    (hμ : ∀ i ∈ s, 0 ≤ μ i)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, j ≠ i →
      (∑ a ∈ D, mass a * (y a i * y a j)) ≤ μ i * μ j) :
    (∑ a ∈ D.filter (fun a => t ≤ ∑ i ∈ s, y a i), mass a) ≤
      2 * ((∑ i ∈ s, μ i)/t)^2 := by
  calc
    _ ≤ _ := finite_factorial_markov D s mass y ht hm hy
    _ ≤ 2*(∑ i ∈ s, μ i)^2/t^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg t)
      exact mul_le_mul_of_nonneg_left (orderedCross_mean_le_square D s mass y μ hμ hpair) (by norm_num)
    _ = _ := by rw [div_pow]; ring
theorem box_pair_moment_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (A : ι → Finset κ) (m y : ι → κ → ℝ) (μ : ι → ℝ)
    (hm : ∀ k x, 0 ≤ m k x) (hy : ∀ k x, 0 ≤ y k x)
    (hsub : ∀ k, (∑ x ∈ A k, m k x) ≤ 1)
    (hmean : ∀ k, (∑ x ∈ A k, m k x*y k x) ≤ μ k)
    (i j : ι) (hij : j ≠ i) :
    (∑ e ∈ Fintype.piFinset A, (∏ k, m k (e k))*(y i (e i)*y j (e j))) ≤ μ i*μ j := by
  classical
  let v := fun (k : ι) (x : κ) =>
    m k x * (if k = i then y k x else 1) * (if k = j then y k x else 1)
  let u := fun k : ι => (if k = i then μ k else 1) * (if k = j then μ k else 1)
  calc
    _ = ∑ e ∈ Fintype.piFinset A, ∏ k, v k (e k) := by
      apply Finset.sum_congr rfl
      intro e _
      simp only [v, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
      ring
    _ = ∏ k, ∑ x ∈ A k, v k x := (Finset.prod_univ_sum A v).symm
    _ ≤ ∏ k, u k := by
      apply Finset.prod_le_prod
      · intro k _
        apply Finset.sum_nonneg
        intro x _
        dsimp [v]
        have hki : 0 ≤ (if k = i then y k x else 1) := by
          split <;> first | exact hy k x | exact zero_le_one
        have hkj : 0 ≤ (if k = j then y k x else 1) := by
          split <;> first | exact hy k x | exact zero_le_one
        exact mul_nonneg (mul_nonneg (hm k x) hki) hkj
      · intro k _
        by_cases hi : k = i
        · subst k
          simpa [v,u,Ne.symm hij] using hmean i
        · by_cases hj : k = j
          · subst k
            simpa [v,u,hij] using hmean j
          · simpa [v,u,hi,hj] using hsub k
    _ = _ := by simp only [u, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
end PowerfulDensity
end

section
namespace PowerfulDensity
open OMA.S_oeis_a363170 Filter Topology
private def denomFiber (x b : ℕ) :=
  if b ∈ (Finset.Icc 1 x).filter Squarefree then
    ((Finset.Icc 1 (Nat.sqrt (x/b^3))).filter (fun a => 1<a^2*b^3)).card else 0
private theorem denom_upper (x b : ℕ) : denomFiber x b ≤ Nat.sqrt (x/b^3) := by
  unfold denomFiber
  split
  · exact (Finset.card_filter_le ..).trans (by simp)
  · omega
private theorem denom_close (x b : ℕ) (hb : b ∈ (Finset.Icc 1 x).filter Squarefree) :
    Nat.sqrt (x/b^3) ≤ denomFiber x b + 1 := by
  rw [denomFiber,if_pos hb]
  let I := Finset.Icc 1 (Nat.sqrt (x/b^3))
  have hp : 0 < b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
  have sub : I ⊆ insert 1 (I.filter (fun a => 1<a^2*b^3)) := by
    intro a ha
    by_cases h : a=1
    · simp [h]
    · have ha' : 1 < a := by have := (Finset.mem_Icc.mp ha).1; omega
      have : 1 < a^2*b^3 := by
        apply lt_of_lt_of_le (one_lt_pow₀ ha' (by decide : 2≠0))
        exact Nat.le_mul_of_pos_right _ (pow_pos hp _)
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ha,this⟩)
  have h := (Finset.card_le_card sub).trans (Finset.card_insert_le ..)
  simpa [I] using h
noncomputable def powerfulConstant : ℝ :=
  ∑' b : ℕ, if Squarefree b then 1/Real.sqrt ((b:ℝ)^3) else 0
theorem one_le_powerfulConstant : 1 ≤ powerfulConstant := by
  let w := fun b : ℕ => if Squarefree b then 1/Real.sqrt ((b:ℝ)^3) else 0
  have hn (b : ℕ) : 0 ≤ w b := by dsimp [w]; split <;> positivity
  have hs : Summable w := Summable.of_nonneg_of_le hn (by
    intro b
    dsimp [w]
    split <;> first | exact le_rfl | positivity) fiber_weight_summable
  simpa [w,powerfulConstant] using hs.le_tsum 1 (fun b _ => hn b)
theorem denominator_asymptotic :
    Tendsto (fun x : ℕ => (countPowerful x:ℝ)/Real.sqrt x) atTop (𝓝 powerfulConstant) := by
  classical
  have hlim (b : ℕ) : Tendsto (fun x : ℕ => (denomFiber x b:ℝ)/Real.sqrt x) atTop
        (𝓝 (if Squarefree b then 1/Real.sqrt ((b:ℝ)^3) else 0)) := by
    by_cases hb : Squarefree b
    · rw [if_pos hb]
      have hpos := Nat.pos_of_ne_zero hb.ne_zero
      have h₁ := fiber_limit b hpos
      have h₂ := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h₁.sub h₂) h₁
      · filter_upwards [eventually_ge_atTop b] with x hx
        have hx' : 0 < Real.sqrt (x:ℝ) := by have := hpos.trans_le hx; positivity
        have hc := denom_close x b (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos,hx⟩,hb⟩)
        have hh : ((Nat.sqrt (x/b^3)):ℝ) ≤ denomFiber x b + 1 := by exact_mod_cast hc
        rw [← one_div,← sub_div,div_le_div_iff_of_pos_right hx']
        linarith
      · exact Eventually.of_forall (fun x => div_le_div_of_nonneg_right (by exact_mod_cast denom_upper x b) (by positivity))
    · simpa [denomFiber,hb] using (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ)))
  have H := sum_fiber_limits denomFiber _ (by simp [denomFiber]) (fun x b _ => denom_upper x b) hlim
  apply H.congr'
  apply Eventually.of_forall
  intro x
  change (∑' b : ℕ, (denomFiber x b:ℝ)/Real.sqrt x) = _
  rw [tsum_eq_sum (f := fun b : ℕ => (denomFiber x b:ℝ)/Real.sqrt x) (s := (Finset.Icc 1 x).filter Squarefree) (fun b hb => by simp [denomFiber,hb])]
  have h := count_by_squarefree_fibers x (fun _ => True)
  simp only [and_true] at h
  have hc : countPowerful x = ((Finset.Icc 1 x).filter (fun n => Powerful n)).card := by
    unfold countPowerful
    apply congrArg Finset.card
    ext n
    simp
  change _ = (countPowerful x:ℝ)/Real.sqrt x
  rw [hc,h,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b hb
  simp [denomFiber,hb]
theorem abundant_ratio_of_sqrt_limit {d : ℝ}
    (h : Tendsto (fun x : ℕ => (countPowerfulAbundant x:ℝ)/Real.sqrt x) atTop (𝓝 d)) :
    Tendsto (fun x : ℕ => (countPowerfulAbundant x:ℝ)/(countPowerful x:ℝ)) atTop
      (𝓝 (d/powerfulConstant)) := by
  have hc : powerfulConstant ≠ 0 := (lt_of_lt_of_le zero_lt_one one_le_powerfulConstant).ne'
  apply (h.div denominator_asymptotic hc).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with x hx
  have hx' : (Real.sqrt (x:ℝ)) ≠ 0 := by positivity
  dsimp
  field_simp
end PowerfulDensity
end

section
namespace PowerfulDensity
open Filter Topology OMA.S_oeis_a363170
open Classical in
noncomputable def baseCount (P : ℕ → Prop) (b N : ℕ) :=
  ((Finset.Icc 1 N).filter (fun a => 1 < a^2*b^3 ∧ P (a^2*b^3))).card
open Classical in
noncomputable def powerfulCountWhere (P : ℕ → Prop) (x : ℕ) :=
  ((Finset.Icc 1 x).filter (fun n => Powerful n ∧ P n)).card
theorem relative_density_of_base_limits (P : ℕ → Prop) (d : ℕ → ℝ)
    (hd : ∀ b, Squarefree b → Tendsto (fun N : ℕ => (baseCount P b N:ℝ)/N)
      atTop (𝓝 (d b))) :
    Tendsto (fun x : ℕ => (powerfulCountWhere P x:ℝ)/(countPowerful x:ℝ)) atTop
      (𝓝 ((∑' b : ℕ, if Squarefree b then d b/Real.sqrt ((b:ℝ)^3) else 0)/powerfulConstant)) := by
  classical
  let F (x b : ℕ) := if b ∈ (Finset.Icc 1 x).filter Squarefree then
    baseCount P b (Nat.sqrt (x/b^3)) else 0
  have hbound (x b : ℕ) : F x b ≤ Nat.sqrt (x/b^3) := by
    dsimp [F]
    split
    · exact (Finset.card_filter_le ..).trans (by simp)
    · omega
  have hlim (b : ℕ) : Tendsto (fun x : ℕ => (F x b:ℝ)/Real.sqrt x) atTop
      (𝓝 (if Squarefree b then d b/Real.sqrt ((b:ℝ)^3) else 0)) := by
    by_cases hb : Squarefree b
    · rw [if_pos hb]
      have hp := Nat.pos_of_ne_zero hb.ne_zero
      apply (fixed_fiber_density b hp (baseCount P b) (hd b hb)).congr'
      filter_upwards [eventually_ge_atTop b] with x hx
      have hm : b ∈ (Finset.Icc 1 x).filter Squarefree := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp,hx⟩,hb⟩
      simp only [F,if_pos hm]
    · simpa [F,hb] using (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ)))
  have H := sum_fiber_limits F _ (by simp [F]) (fun x b _ => hbound x b) hlim
  have hcount : Tendsto (fun x : ℕ => (powerfulCountWhere P x:ℝ)/Real.sqrt x) atTop
      (𝓝 (∑' b : ℕ, if Squarefree b then d b/Real.sqrt ((b:ℝ)^3) else 0)) := by
    apply H.congr'
    apply Eventually.of_forall
    intro x
    change (∑' b : ℕ, (F x b:ℝ)/Real.sqrt x) = (powerfulCountWhere P x:ℝ)/Real.sqrt x
    rw [tsum_eq_sum (f := fun b : ℕ => (F x b:ℝ)/Real.sqrt x)
      (s := (Finset.Icc 1 x).filter Squarefree) (fun b hb => by simp only [F,if_neg hb,Nat.cast_zero,zero_div])]
    rw [powerfulCountWhere,count_by_squarefree_fibers,Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b hb
    simp only [F,if_pos hb,baseCount]
  have hc : powerfulConstant ≠ 0 := (lt_of_lt_of_le zero_lt_one one_le_powerfulConstant).ne'
  apply (hcount.div denominator_asymptotic hc).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with x hx
  have hx' : (Real.sqrt (x:ℝ)) ≠ 0 := by positivity
  dsimp
  field_simp
theorem registered_density_of_base_limits (d : ℕ → ℝ)
    (hd : ∀ b, Squarefree b → Tendsto (fun N : ℕ =>
      (baseCount (fun n => 2*n < (ArithmeticFunction.sigma 1) n) b N:ℝ)/N) atTop (𝓝 (d b))) :
    Tendsto (fun x : ℕ => (countPowerfulAbundant x:ℝ)/(countPowerful x:ℝ)) atTop
      (𝓝 ((∑' b : ℕ, if Squarefree b then d b/Real.sqrt ((b:ℝ)^3) else 0)/powerfulConstant)) := by
  apply (relative_density_of_base_limits _ d hd).congr'
  apply Eventually.of_forall
  intro x
  have h : powerfulCountWhere (fun n => 2*n < (ArithmeticFunction.sigma 1) n) x =
      countPowerfulAbundant x := by
    unfold powerfulCountWhere countPowerfulAbundant
    apply congrArg Finset.card
    ext n
    simp [PowerfulAbundant]
  simp [h]
end PowerfulDensity
end

section
namespace InfinitaryDensity
open Filter Topology
def valuationSet (N m : ℕ) (s : Finset ℕ) (e : ℕ → ℕ) : Finset ℕ := by
  classical exact (Finset.Ioc 0 N).filter (fun n => m ∣ n ∧ ∀ p ∈ s, n.factorization p = e p)
private theorem density_multiples {m : ℕ} (hm : m ≠ 0) :
    Tendsto (fun N : ℕ => ((N / m : ℕ) : ℝ) / N) atTop (𝓝 (1 / (m : ℝ))) := by
  have hpos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have htop : Tendsto (fun N : ℕ => (N : ℝ) / m) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hpos
  have hfloor := (tendsto_nat_floor_div_atTop (R := ℝ)).comp htop
  convert (hfloor.div_const (m : ℝ)) using 1
  ext N
  simp only [Function.comp_apply, Nat.floor_div_natCast, Nat.floor_natCast]
  by_cases hN : (N : ℝ) = 0 <;> field_simp
private theorem valuationSet_insert {N m p : ℕ} {s : Finset ℕ} (e : ℕ → ℕ)
    (hp : p.Prime) (hc : m.Coprime p) :
    valuationSet N m (insert p s) e =
    valuationSet N (m * p ^ e p) s e \ valuationSet N (m * p ^ (e p + 1)) s e := by
  classical
  ext k
  simp only [valuationSet, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc,
    Finset.forall_mem_insert]
  by_cases hk : 0 < k
  · have aux (a : ℕ) : m * p ^ a ∣ k ↔ m ∣ k ∧ a ≤ k.factorization p := by
      rw [← hp.pow_dvd_iff_le_factorization hk.ne']
      exact ⟨fun h => ⟨(dvd_mul_right m _).trans h, (dvd_mul_left _ m).trans h⟩,
        fun h => (hc.pow_right a).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    rw [aux, aux]
    by_cases ht : k ≤ N <;> by_cases hM : m ∣ k <;>
      by_cases hS : ∀ q ∈ s, k.factorization q = e q <;> simp [hk, ht, hM, hS]
    grind
  · simp [hk]
private theorem valuationSet_monotone_power {N m p : ℕ} {s : Finset ℕ} (e : ℕ → ℕ) :
    valuationSet N (m * p ^ (e p + 1)) s e ⊆ valuationSet N (m * p ^ e p) s e := by
  classical
  intro k h
  simp only [valuationSet,Finset.mem_filter] at h ⊢
  exact ⟨h.1, ((by simp [pow_succ, ← mul_assoc] : m * p ^ e p ∣ m * p ^ (e p + 1))).trans h.2.1,
    h.2.2⟩
theorem valuationSet_density {s : Finset ℕ} (e : ℕ → ℕ) (hs : ∀ p ∈ s, p.Prime)
    {m : ℕ} (hm : m ≠ 0) (hc : ∀ p ∈ s, m.Coprime p) :
    Tendsto (fun N : ℕ => ((valuationSet N m s e).card : ℝ) / N) atTop
      (𝓝 ((1 / (m : ℝ)) * ∏ p ∈ s, (1 - 1/(p : ℝ)) / (p : ℝ) ^ e p)) := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty => simpa [valuationSet, Nat.Ioc_filter_dvd_card_eq_div] using density_multiples hm
  | @insert p s hps ih =>
    have hp := hs p (Finset.mem_insert_self ..)
    have hc₀ := hc p (Finset.mem_insert_self ..)
    have hD (a : ℕ) := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
      (m := m*p^a) (mul_ne_zero hm (pow_ne_zero _ hp.ne_zero))
      (fun q hq => (hc q (Finset.mem_insert_of_mem hq)).mul_left
        (((Nat.coprime_primes hp (hs q (Finset.mem_insert_of_mem hq))).mpr
          (by intro h; subst q; exact hps hq)).pow_left a))
    convert (hD (e p)).sub (hD (e p + 1)) using 1
    · ext N
      rw [valuationSet_insert e hp hc₀, Finset.card_sdiff_of_subset (valuationSet_monotone_power e),
        Nat.cast_sub (Finset.card_le_card (valuationSet_monotone_power e)), sub_div]
    · congr 1
      rw [Finset.prod_insert hps]
      push_cast
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      rw [pow_succ]
      field_simp
theorem joint_valuation_density (s : Finset ℕ) (e : ℕ → ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Tendsto (fun N : ℕ => (((Finset.Ioc 0 N).filter (fun n =>
      ∀ p ∈ s, n.factorization p = e p)).card : ℝ) / N) atTop
      (𝓝 (∏ p ∈ s, (1 - 1/(p : ℝ)) / (p : ℝ)^e p)) := by
  classical
  simpa [valuationSet] using valuationSet_density e hs (m := 1) (by decide) (by simp)
theorem finite_valuation_patterns_density (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (T : Finset (s → ℕ)) :
    Tendsto (fun N : ℕ => (((Finset.Ioc 0 N).filter (fun n =>
      (fun p : s => n.factorization p.val) ∈ T)).card : ℝ) / N) atTop
      (𝓝 (∑ a ∈ T, ∏ p : s, (1 - 1/(p.val : ℝ)) / (p.val : ℝ) ^ a p)) := by
  classical
  let val (n : ℕ) := fun p : s => n.factorization p.val
  let freq (N : ℕ) (a : s → ℕ) := (((Finset.Ioc 0 N).filter (fun n => val n = a)).card : ℝ) / N
  have atom (a : s → ℕ) : Tendsto (fun N => freq N a) atTop
      (𝓝 (∏ p : s, (1 - 1/(p.val : ℝ)) / (p.val : ℝ)^a p)) := by
    let ae (p : ℕ) := if h : p ∈ s then a ⟨p,h⟩ else 0
    have hv (n : ℕ) : (∀ p ∈ s, n.factorization p = ae p) ↔ val n = a := by
      constructor
      · intro h; funext p; simpa [val,ae,p.prop] using h p p.prop
      · intro h p hp
        simpa [val,ae,hp] using congrFun h ⟨p,hp⟩
    have h := joint_valuation_density s ae hs
    simp_rw [hv] at h
    convert h using 2
    conv_rhs => rw [← Finset.prod_coe_sort]
    apply Finset.prod_congr rfl
    intro p hp
    simp [ae,p.prop]
  have h := tendsto_finsetSum T (fun a _ => atom a)
  refine h.congr' (Filter.Eventually.of_forall (fun N => ?_))
  let E := (Finset.Ioc 0 N).filter (fun n => val n ∈ T)
  have hmaps : (E : Set ℕ).MapsTo val T := fun n hn => (Finset.mem_filter.mp hn).2
  have hfib (a) (ha : a ∈ T) : E.filter (fun n => val n = a) =
      (Finset.Ioc 0 N).filter (fun n => val n = a) := by
    ext n
    simp only [E,Finset.mem_filter]
    constructor
    · tauto
    · rintro ⟨hn, hv⟩; exact ⟨⟨hn, hv ▸ ha⟩,hv⟩
  change (∑ a ∈ T, freq N a) = (E.card : ℝ) / N
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_congr rfl (fun a ha => by simp [freq,hfib a ha])
theorem valuation_tail_bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (K N : ℕ) :
    ((((Finset.Ioc 0 N).filter (fun n => ∃ p ∈ s, K ≤ n.factorization p)).card : ℝ) / N) ≤
      ∑ p ∈ s, 1 / (p : ℝ)^K := by
  classical
  let P (p : ℕ) := (Finset.Ioc 0 N).filter (fun n => p^K ∣ n)
  have he : (Finset.Ioc 0 N).filter (fun n => ∃ p ∈ s, K ≤ n.factorization p) = s.biUnion P := by
    ext n
    simp only [P, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ioc]
    constructor
    · rintro ⟨hn,p,hp,hv⟩
      exact ⟨p,hp,hn,((hs p hp).pow_dvd_iff_le_factorization hn.1.ne').mpr hv⟩
    · rintro ⟨p,hp,hn,hv⟩
      exact ⟨hn,p,hp,((hs p hp).pow_dvd_iff_le_factorization hn.1.ne').mp hv⟩
  rw [he]
  calc
    _ ≤ ((∑ p ∈ s, (P p).card : ℕ) : ℝ) / N := by gcongr; exact Finset.card_biUnion_le
    _ = ∑ p ∈ s, ((N / p^K : ℕ) : ℝ) / N := by
      simp [P, Nat.Ioc_filter_dvd_card_eq_div, Finset.sum_div]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      by_cases hN : N = 0
      · simp [hN]
      · have ha : ((N / p^K : ℕ) : ℝ) ≤ (N : ℝ) / (p^K : ℕ) := Nat.cast_div_le
        push_cast at ha
        have hN' : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
        calc
          _ ≤ ((N : ℝ)/p^K)/N := div_le_div_of_nonneg_right ha hN'.le
          _ = 1/(p : ℝ)^K := by field_simp
end InfinitaryDensity
end

section
namespace PowerfulDensity
open Filter Topology
noncomputable def squareBaseAtom (N b : ℕ) (s : Finset ℕ) (e : ℕ → ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc 0 N).filter (fun a => ∀ p ∈ s,
    (a^2 * b^3).factorization p = 2 * e p + 3 * b.factorization p)
theorem squareCube_factorization {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (p : ℕ) :
    (a^2 * b^3).factorization p = 2 * a.factorization p + 3 * b.factorization p := by
  simp only [Nat.factorization_mul (pow_ne_zero _ ha.ne') (pow_ne_zero _ hb.ne'),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
theorem squareBaseAtom_eq (N : ℕ) {b : ℕ} (hb : 0 < b) (s : Finset ℕ) (e : ℕ → ℕ) :
    squareBaseAtom N b s e = (Finset.Ioc 0 N).filter (fun a =>
      ∀ p ∈ s, a.factorization p = e p) := by
  classical
  ext a
  simp only [squareBaseAtom, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨ha, fun p hp => ?_⟩
    have H := h p hp
    rw [squareCube_factorization ha.1 hb] at H
    omega
  · rintro ⟨ha, h⟩
    exact ⟨ha, fun p hp => by rw [squareCube_factorization ha.1 hb, h p hp]⟩
theorem squareBaseAtom_density {b : ℕ} (hb : 0 < b) (s : Finset ℕ) (e : ℕ → ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    Tendsto (fun N => ((squareBaseAtom N b s e).card : ℝ) / N) atTop
      (𝓝 (∏ p ∈ s, (1 - 1 / (p : ℝ)) / (p : ℝ) ^ e p)) := by
  simpa only [squareBaseAtom_eq _ hb] using InfinitaryDensity.joint_valuation_density s e hs
theorem squareBaseAtom_singleton_card (N : ℕ) {b p : ℕ} (hb : 0 < b) (hp : p.Prime)
    (e : ℕ → ℕ) :
    (squareBaseAtom N b {p} e).card = N / p^(e p) - N / p^(e p + 1) := by
  classical
  let multiples (k : ℕ) := (Finset.Ioc 0 N).filter (fun a => p^k ∣ a)
  have sub : multiples (e p + 1) ⊆ multiples (e p) := by
    intro a ha
    obtain ⟨ha, hd⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨ha, (pow_dvd_pow p (Nat.le_succ (e p))).trans hd⟩
  have sets : squareBaseAtom N b {p} e = multiples (e p) \ multiples (e p + 1) := by
    rw [squareBaseAtom_eq N hb]
    ext a
    simp only [multiples, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_singleton, forall_eq,
      Finset.mem_Ioc]
    by_cases ha : 0 < a
    · rw [hp.pow_dvd_iff_le_factorization ha.ne', hp.pow_dvd_iff_le_factorization ha.ne']
      omega
    · simp [ha]
  rw [sets, Finset.card_sdiff_of_subset sub]
  simp only [multiples, Nat.Ioc_filter_dvd_card_eq_div]
theorem squareBaseAtom_modEq {a c b : ℕ} (ha : 0 < a) (hc : 0 < c) (hb : 0 < b)
    (s : Finset ℕ) (e : ℕ → ℕ) (hs : ∀ p ∈ s, p.Prime)
    (hmod : a ≡ c [MOD ∏ p ∈ s, p^(e p + 1)]) :
    (∀ p ∈ s, (a^2 * b^3).factorization p = 2 * e p + 3 * b.factorization p) ↔
      (∀ p ∈ s, (c^2 * b^3).factorization p = 2 * e p + 3 * b.factorization p) := by
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  have hp' := hs p hp
  have hi := Finset.dvd_prod_of_mem (fun q => q^(e q + 1)) hp
  have lo := (pow_dvd_pow p (Nat.le_succ (e p))).trans hi
  have H₁ := hmod.dvd_iff lo
  have H₂ := hmod.dvd_iff hi
  rw [hp'.pow_dvd_iff_le_factorization ha.ne', hp'.pow_dvd_iff_le_factorization hc.ne'] at H₁ H₂
  rw [squareCube_factorization ha hb, squareCube_factorization hc hb]
  omega
end PowerfulDensity
end

section
namespace PowerfulDensity
noncomputable def cubeConditionMass (P : ℕ → Prop) : ℝ :=
  ∑' b : {b : ℕ // Squarefree b ∧ P b}, cubeWeight b.val
private theorem cubeConditionMass_indicator (P : ℕ → Prop) :
    cubeConditionMass P = ∑' b : ℕ, {b : ℕ | Squarefree b ∧ P b}.indicator cubeWeight b :=
  tsum_subtype {b : ℕ | Squarefree b ∧ P b} cubeWeight
theorem cubeConditionMass_true : cubeConditionMass (fun _ => True) = powerfulConstant := by
  classical
  rw [cubeConditionMass_indicator]
  unfold powerfulConstant
  apply tsum_congr
  intro b
  by_cases hb : Squarefree b <;> simp [Set.indicator, hb, cubeWeight]
private theorem cubeConditionMass_split (p : ℕ) (P : ℕ → Prop) :
    cubeConditionMass P =
      cubeConditionMass (fun b => P b ∧ p ∣ b) + cubeConditionMass (fun b => P b ∧ ¬p ∣ b) := by
  classical
  let w (Q : ℕ → Prop) := {b : ℕ | Squarefree b ∧ Q b}.indicator cubeWeight
  have hw (Q : ℕ → Prop) : cubeConditionMass Q = ∑' b, w Q b := cubeConditionMass_indicator Q
  have hs : Summable cubeWeight := fiber_weight_summable
  have hsum (Q : ℕ → Prop) : Summable (w Q) := hs.indicator _
  rw [hw P, hw (fun b => P b ∧ p ∣ b), hw (fun b => P b ∧ ¬p ∣ b),
    ← (hsum (fun b => P b ∧ p ∣ b)).tsum_add (hsum (fun b => P b ∧ ¬p ∣ b))]
  apply tsum_congr
  intro b
  by_cases hb : Squarefree b <;> by_cases hP : P b <;> by_cases hp : p ∣ b <;>
    simp [w, Set.indicator, hb, hP, hp]
private theorem cubeConditionMass_prime {p : ℕ} (hp : p.Prime) (P : ℕ → Prop)
    (hP : ∀ b, P (p*b) ↔ P b) :
    cubeConditionMass (fun b => P b ∧ p ∣ b) =
      cubeConditionMass P * (cubeWeight p / (1 + cubeWeight p)) ∧
    cubeConditionMass (fun b => P b ∧ ¬p ∣ b) =
      cubeConditionMass P * (1 / (1 + cubeWeight p)) := by
  have odds := cube_prime_odds hp P hP
  change cubeConditionMass (fun b => P b ∧ p ∣ b) =
    cubeWeight p * cubeConditionMass (fun b => P b ∧ ¬p ∣ b) at odds
  have hpos : 0 ≤ cubeWeight p := by unfold cubeWeight; positivity
  have hden : 1 + cubeWeight p ≠ 0 := by linarith
  have hno : cubeConditionMass (fun b => P b ∧ ¬p ∣ b) =
      cubeConditionMass P / (1 + cubeWeight p) := by
    apply (eq_div_iff hden).mpr
    rw [cubeConditionMass_split p P, odds]
    ring
  rw [odds, hno]
  constructor <;> ring
theorem cube_pattern_weight (s t : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    cubeConditionMass (fun b => ∀ p ∈ s, p ∣ b ↔ p ∈ t) = powerfulConstant *
      ∏ p ∈ s, (if p ∈ t then cubeWeight p else 1) / (1 + cubeWeight p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cubeConditionMass_true
  | @insert p s hps ih =>
    let P : ℕ → Prop := fun b => ∀ q ∈ s, q ∣ b ↔ q ∈ t
    have hpr := hs p (Finset.mem_insert_self ..)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have step := cubeConditionMass_prime hpr P (cube_pattern_invariant hpr s t hs' hps)
    have base := ih hs'
    rw [Finset.prod_insert hps]
    by_cases hpt : p ∈ t
    · have he : (fun b : ℕ => ∀ q ∈ insert p s, q ∣ b ↔ q ∈ t) =
          (fun b => P b ∧ p ∣ b) := by
        funext b
        apply propext
        simp [P, Finset.forall_mem_insert, hpt, and_comm]
      rw [he, step.1, if_pos hpt]
      change cubeConditionMass (fun b => ∀ q ∈ s, q ∣ b ↔ q ∈ t) * _ = _
      rw [base]
      ring
    · have he : (fun b : ℕ => ∀ q ∈ insert p s, q ∣ b ↔ q ∈ t) =
          (fun b => P b ∧ ¬p ∣ b) := by
        funext b
        apply propext
        simp [P, Finset.forall_mem_insert, hpt, and_comm]
      rw [he, step.2, if_neg hpt]
      change cubeConditionMass (fun b => ∀ q ∈ s, q ∣ b ↔ q ∈ t) * _ = _
      rw [base]
      ring
theorem cube_pattern_probability (s t : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    cubeConditionMass (fun b => ∀ p ∈ s, p ∣ b ↔ p ∈ t) / powerfulConstant =
      ∏ p ∈ s, (if p ∈ t then cubeWeight p else 1) / (1 + cubeWeight p) := by
  rw [cube_pattern_weight s t hs]
  have hC : powerfulConstant ≠ 0 := (lt_of_lt_of_le zero_lt_one one_le_powerfulConstant).ne'
  exact mul_div_cancel_left₀ _ hC
end PowerfulDensity
end

section
namespace PowerfulDensity
open Filter Topology OMA.S_oeis_a363170
open Classical in
theorem baseCount_density_of_unrestricted (P : ℕ → Prop) {b : ℕ} (hb : 0 < b) {d : ℝ}
    (h : Tendsto (fun N : ℕ => (((Finset.Ioc 0 N).filter
      (fun a => P (a^2*b^3))).card : ℝ) / N) atTop (𝓝 d)) :
    Tendsto (fun N : ℕ => (baseCount P b N : ℝ) / N) atTop (𝓝 d) := by
  classical
  let U (N : ℕ) := (Finset.Ioc 0 N).filter (fun a => P (a^2*b^3))
  let A (N : ℕ) := (Finset.Icc 1 N).filter (fun a => 1 < a^2*b^3 ∧ P (a^2*b^3))
  have bounds (N : ℕ) : (A N).card ≤ (U N).card ∧ (U N).card ≤ (A N).card + 1 := by
    have hsub : A N ⊆ U N := by
      intro a ha
      obtain ⟨hi, _, hP⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr (Finset.mem_Icc.mp hi),hP⟩
    have hsup : U N ⊆ insert 1 (A N) := by
      intro a ha
      obtain ⟨hi,hP⟩ := Finset.mem_filter.mp ha
      obtain ⟨ha0,haN⟩ := Finset.mem_Ioc.mp hi
      by_cases h1 : a = 1
      · simpa only [h1] using Finset.mem_insert_self 1 (A N)
      · have ha1 : 1 < a := by omega
        have hprod : 1 < a^2*b^3 := lt_of_lt_of_le
          (one_lt_pow₀ ha1 (by decide : 2 ≠ 0)) (Nat.le_mul_of_pos_right _ (pow_pos hb 3))
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨ha0,haN⟩,hprod,hP⟩)
    exact ⟨Finset.card_le_card hsub,
      (Finset.card_le_card hsup).trans (Finset.card_insert_le 1 (A N))⟩
  change Tendsto (fun N : ℕ => ((U N).card : ℝ) / N) atTop (𝓝 d) at h
  change Tendsto (fun N : ℕ => ((A N).card : ℝ) / N) atTop (𝓝 d)
  have hz : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h.sub hz) h
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hc : ((U N).card : ℝ) ≤ (A N).card + 1 := by exact_mod_cast (bounds N).2
    change ((U N).card : ℝ) / N - (N : ℝ)⁻¹ ≤ ((A N).card : ℝ) / N
    rw [← one_div, ← sub_div, div_le_div_iff_of_pos_right hN']
    linarith
  · exact Eventually.of_forall (fun N =>
      div_le_div_of_nonneg_right (by exact_mod_cast (bounds N).1) (by positivity))
def jointExponentEvent (s t : Finset ℕ) (e : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ p ∈ s, n.factorization p = 2 * e p + 3 * (if p ∈ t then 1 else 0)
theorem jointExponentEvent_iff {a b : ℕ} (ha : 0 < a) (hb : Squarefree b)
    (s t : Finset ℕ) (e : ℕ → ℕ) (hs : ∀ p ∈ s, p.Prime) :
    jointExponentEvent s t e (a^2*b^3) ↔
      (∀ p ∈ s, p ∣ b ↔ p ∈ t) ∧ (∀ p ∈ s, a.factorization p = e p) := by
  have bit (p : ℕ) (hp : p ∈ s) : b.factorization p = if p ∣ b then 1 else 0 := by
    by_cases h : p ∣ b
    · simpa only [if_pos h] using Nat.factorization_eq_one_of_squarefree hb (hs p hp) h
    · simpa only [if_neg h] using Nat.factorization_eq_zero_of_not_dvd h
  have loc (p : ℕ) (hp : p ∈ s) :
      ((a^2*b^3).factorization p = 2 * e p + 3 * (if p ∈ t then 1 else 0)) ↔
        (p ∣ b ↔ p ∈ t) ∧ a.factorization p = e p := by
    rw [squareCube_factorization ha (Nat.pos_of_ne_zero hb.ne_zero), bit p hp]
    by_cases h : p ∣ b <;> by_cases k : p ∈ t <;> simp [h,k] <;> omega
  constructor
  · intro h
    exact ⟨fun p hp => ((loc p hp).mp (h p hp)).1, fun p hp => ((loc p hp).mp (h p hp)).2⟩
  · rintro ⟨hbit,hval⟩ p hp
    exact (loc p hp).mpr ⟨hbit p hp, hval p hp⟩
theorem powerful_joint_prime_law (s t : Finset ℕ) (e : ℕ → ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Tendsto (fun x : ℕ => (powerfulCountWhere (jointExponentEvent s t e) x : ℝ) /
      (countPowerful x : ℝ)) atTop
      (𝓝 ((∏ p ∈ s, (1 - 1/(p:ℝ))/(p:ℝ)^(e p)) *
        ∏ p ∈ s, (if p ∈ t then cubeWeight p else 1) / (1 + cubeWeight p))) := by
  classical
  let P := jointExponentEvent s t e
  let Q (b : ℕ) := ∀ p ∈ s, p ∣ b ↔ p ∈ t
  let g : ℝ := ∏ p ∈ s, (1 - 1/(p:ℝ))/(p:ℝ)^(e p)
  let d (b : ℕ) : ℝ := if Q b then g else 0
  have hd (b : ℕ) (hb : Squarefree b) :
      Tendsto (fun N : ℕ => (baseCount P b N : ℝ) / N) atTop (𝓝 (d b)) := by
    have hb0 := Nat.pos_of_ne_zero hb.ne_zero
    apply baseCount_density_of_unrestricted P hb0
    by_cases hQ : Q b
    · have hset (N : ℕ) : (Finset.Ioc 0 N).filter (fun a => P (a^2*b^3)) =
          squareBaseAtom N b s e := by
        rw [squareBaseAtom_eq N hb0]
        ext a
        simp only [Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨hi,hP⟩
          exact ⟨hi,((jointExponentEvent_iff hi.1 hb s t e hs).mp hP).2⟩
        · rintro ⟨hi,hv⟩
          exact ⟨hi,(jointExponentEvent_iff hi.1 hb s t e hs).mpr ⟨hQ,hv⟩⟩
      simpa only [hset,d,if_pos hQ,g] using squareBaseAtom_density hb0 s e hs
    · have hset (N : ℕ) : (Finset.Ioc 0 N).filter (fun a => P (a^2*b^3)) = ∅ := by
        apply Finset.filter_false_of_mem
        intro a ha hP
        exact hQ ((jointExponentEvent_iff (Finset.mem_Ioc.mp ha).1 hb s t e hs).mp hP).1
      simpa [hset,d,hQ] using
        (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ)))
  have H := relative_density_of_base_limits P d hd
  have bind : cubeConditionMass Q =
      ∑' b : ℕ, {b : ℕ | Squarefree b ∧ Q b}.indicator cubeWeight b :=
    tsum_subtype {b : ℕ | Squarefree b ∧ Q b} cubeWeight
  have hsum : (∑' b : ℕ, if Squarefree b then d b / Real.sqrt ((b:ℝ)^3) else 0) =
      g * cubeConditionMass Q := by
    rw [bind, ← tsum_mul_left]
    apply tsum_congr
    intro b
    by_cases hsq : Squarefree b <;> by_cases hQ : Q b <;>
      simp [d, hsq, hQ, Set.indicator, cubeWeight, div_eq_mul_inv]
  rw [hsum, mul_div_assoc, show cubeConditionMass Q / powerfulConstant = _ from
    cube_pattern_probability s t hs] at H
  exact H
end PowerfulDensity
end

section
namespace PowerfulDensity
open Filter Topology OMA.S_oeis_a363170
abbrev SquareCubeState := ℕ × Bool
def squareCubeStateExponent (v : SquareCubeState) : ℕ :=
  2*v.1 + 3*(if v.2 = true then 1 else 0)
noncomputable def squareCubeStateMass (p : ℕ) (v : SquareCubeState) : ℝ :=
  ((1-1/(p:ℝ))/(p:ℝ)^v.1) *
    ((if v.2 = true then cubeWeight p else 1)/(1+cubeWeight p))
def realizesPrimePattern {s : Finset ℕ} (z : s → SquareCubeState) (n : ℕ) : Prop :=
  ∀ p : s, n.factorization p.val = squareCubeStateExponent (z p)
private theorem squareCubeStateExponent_injective : Function.Injective squareCubeStateExponent := by
  rintro ⟨a,u⟩ ⟨b,v⟩ h
  cases u <;> cases v <;> simp [squareCubeStateExponent] at h ⊢ <;> omega
private theorem primePattern_atom_law (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (z : s → SquareCubeState) :
    Tendsto (fun x : ℕ => (powerfulCountWhere (realizesPrimePattern z) x : ℝ) /
      (countPowerful x : ℝ)) atTop (𝓝 (∏ p : s, squareCubeStateMass p.val (z p))) := by
  classical
  let E (p : ℕ) := if hp : p ∈ s then (z ⟨p,hp⟩).1 else 0
  let bit (p : ℕ) := if hp : p ∈ s then (z ⟨p,hp⟩).2 else false
  let t := s.filter (fun p => bit p = true)
  have hbit (p : s) : p.val ∈ t ↔ (z p).2 = true := by simp [t,bit,p.property]
  have hE (p : s) : E p.val = (z p).1 := by simp [E,p.property]
  have hcode (p : s) :
      2*E p.val + 3*(if p.val ∈ t then 1 else 0) = squareCubeStateExponent (z p) := by
    simp only [hE p,hbit p,squareCubeStateExponent]
  have hpred : jointExponentEvent s t E = realizesPrimePattern z := by
    funext n
    apply propext
    constructor
    · intro h p
      exact (h p.val p.property).trans (hcode p)
    · intro h p hp
      exact (h ⟨p,hp⟩).trans (hcode ⟨p,hp⟩).symm
  have hmass : ((∏ p ∈ s, (1-1/(p:ℝ))/(p:ℝ)^(E p)) *
        ∏ p ∈ s, (if p ∈ t then cubeWeight p else 1)/(1+cubeWeight p)) =
      ∏ p : s, squareCubeStateMass p.val (z p) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_coe_sort]
    apply Finset.prod_congr rfl
    intro p _
    simp only [hE p,hbit p,squareCubeStateMass]
  have H := powerful_joint_prime_law s t E hs
  rw [hpred,hmass] at H
  exact H
theorem powerful_finite_prime_event_law (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (T : Finset (s → SquareCubeState)) :
    Tendsto (fun x : ℕ => (powerfulCountWhere (fun n => ∃ z ∈ T, realizesPrimePattern z n) x : ℝ) /
      (countPowerful x : ℝ)) atTop
      (𝓝 (∑ z ∈ T, ∏ p : s, squareCubeStateMass p.val (z p))) := by
  classical
  have H := tendsto_finsetSum T (fun z _ => primePattern_atom_law s hs z)
  apply H.congr' (Eventually.of_forall ?_)
  intro x
  let I := Finset.Icc 1 x
  let sample (P : ℕ → Prop) := I.filter (fun n => Powerful n ∧ P n)
  have hsamp (P : ℕ → Prop) (n : ℕ) : n ∈ sample P ↔ n ∈ I ∧ Powerful n ∧ P n :=
    Finset.mem_filter
  have hc (P : ℕ → Prop) : powerfulCountWhere P x = (sample P).card := by
    unfold powerfulCountWhere sample I
    apply congrArg Finset.card
    ext n
    simp
  let F (z : s → SquareCubeState) := sample (realizesPrimePattern z)
  have dis : (T : Set (s → SquareCubeState)).PairwiseDisjoint F := by
    intro z hz y hy hne
    change Disjoint (F z) (F y)
    rw [Finset.disjoint_left]
    intro n hn hm
    have hz' := ((hsamp (realizesPrimePattern z) n).mp hn).2.2
    have hy' := ((hsamp (realizesPrimePattern y) n).mp hm).2.2
    apply hne
    funext p
    exact squareCubeStateExponent_injective ((hz' p).symm.trans (hy' p))
  have hset : sample (fun n => ∃ z ∈ T, realizesPrimePattern z n) =
      T.biUnion F := by
    ext n
    constructor
    · intro hn
      obtain ⟨hi,hpow,z,hz,hpattern⟩ := (hsamp _ n).mp hn
      exact Finset.mem_biUnion.mpr ⟨z,hz,(hsamp (realizesPrimePattern z) n).mpr ⟨hi,hpow,hpattern⟩⟩
    · intro hn
      obtain ⟨z,hz,hf⟩ := Finset.mem_biUnion.mp hn
      obtain ⟨hi,hpow,hpattern⟩ := (hsamp (realizesPrimePattern z) n).mp hf
      exact (hsamp _ n).mpr ⟨hi,hpow,z,hz,hpattern⟩
  change (∑ z ∈ T, (powerfulCountWhere (realizesPrimePattern z) x : ℝ)/(countPowerful x : ℝ)) =
    (powerfulCountWhere (fun n => ∃ z ∈ T, realizesPrimePattern z n) x : ℝ)/(countPowerful x : ℝ)
  simp_rw [hc]
  rw [hset,Finset.card_biUnion dis,Nat.cast_sum,Finset.sum_div]
end PowerfulDensity
end

section
namespace PowerfulDensity
open Filter Topology InfinitaryDensity
open Classical in
noncomputable def eventFrequency (s : Finset ℕ) (P : (s → ℕ) → Prop) (N : ℕ) : ℝ :=
  (((Finset.Ioc 0 N).filter (fun n => P (fun p : s => n.factorization p.val))).card:ℝ)/N
open Classical in
noncomputable def exponentBox (s : Finset ℕ) (P : (s → ℕ) → Prop) (K : ℕ) : Finset (s → ℕ) :=
  (Fintype.piFinset (fun _ : s => Finset.range K)).filter P
theorem exponentBox_bounds (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (P : (s → ℕ) → Prop)
    (K N : ℕ) :
    eventFrequency s (· ∈ exponentBox s P K) N ≤ eventFrequency s P N ∧
    eventFrequency s P N ≤ eventFrequency s (· ∈ exponentBox s P K) N +
      ∑ p ∈ s, 1/(p:ℝ)^K := by
  classical
  let I := Finset.Ioc 0 N
  let E := I.filter (fun n => P (fun p : s => n.factorization p.val))
  let A := I.filter (fun n => (fun p : s => n.factorization p.val) ∈ exponentBox s P K)
  let Z := I.filter (fun n => ∃ p ∈ s, K ≤ n.factorization p)
  have hl : A ⊆ E := by
    intro n hn
    obtain ⟨hi,h⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hi,(Finset.mem_filter.mp h).2⟩
  have hu : E ⊆ A ∪ Z := by
    intro n hn
    obtain ⟨hi,h⟩ := Finset.mem_filter.mp hn
    by_cases bad : ∃ p ∈ s, K ≤ n.factorization p
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,bad⟩)
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      refine ⟨hi,Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,h⟩⟩
      intro p
      exact Finset.mem_range.mpr (lt_of_not_ge (fun hh => bad ⟨p.val,p.property,hh⟩))
  have eqA : eventFrequency s (· ∈ exponentBox s P K) N = (A.card:ℝ)/N := by
    unfold eventFrequency
    congr 3
    ext n
    simp [A,I]
  have eqE : eventFrequency s P N = (E.card:ℝ)/N := by
    unfold eventFrequency
    congr 3
  rw [eqA,eqE]
  constructor
  · exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hl) (by positivity)
  · have hh : (E.card:ℝ) ≤ A.card + Z.card := by
      exact_mod_cast (Finset.card_le_card hu).trans (Finset.card_union_le A Z)
    have h₁ := div_le_div_of_nonneg_right hh (by positivity : (0:ℝ) ≤ N)
    rw [add_div] at h₁
    exact h₁.trans (add_le_add_right (valuation_tail_bound s hs K N) _)
set_option maxHeartbeats 800000 in
theorem finite_prime_event_density (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (P : (s → ℕ) → Prop) : ∃ d : ℝ, Tendsto (eventFrequency s P) atTop (𝓝 d) := by
  classical
  have ht : Tendsto (fun K : ℕ => ∑ p ∈ s, 1/(p:ℝ)^K) atTop (𝓝 0) := by
    have h := tendsto_finsetSum s (fun p hp =>
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (p:ℝ)⁻¹)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast (hs p hp).one_lt)))
    simpa [one_div] using h
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨K,hK⟩ := (ht.eventually (gt_mem_nhds (show (0:ℝ)<ε/4 by linarith))).exists
  have hx := finite_valuation_patterns_density s hs (exponentBox s P K)
  have he : (fun N : ℕ => (((Finset.Ioc 0 N).filter (fun n =>
      (fun p : s => n.factorization p.val) ∈ exponentBox s P K)).card : ℝ) / N) =
      eventFrequency s (· ∈ exponentBox s P K) := by
    funext N
    unfold eventFrequency
    congr 3
    ext n
    simp
  rw [he] at hx
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hx (ε/4) (by linarith)
  refine ⟨N,?_⟩
  intro i hi j hj
  have hi' := hN i hi
  have hj' := hN j hj
  rw [Real.dist_eq,abs_lt] at hi' hj' ⊢
  obtain ⟨li,ui⟩ := exponentBox_bounds s hs P K i
  obtain ⟨lj,uj⟩ := exponentBox_bounds s hs P K j
  constructor <;> linarith
end PowerfulDensity
end

section
namespace InfinitaryDensity
open Filter Topology
noncomputable def proportion (P : ℕ → Prop) (N : ℕ) : ℝ := by
  classical exact (((Finset.Ioc 0 N).filter P).card : ℝ) / N
private lemma lower_frequency {x y : ℕ → ℝ} (h : ∀ n, y n ≤ x n) (t : ℝ) (N : ℕ) :
    proportion (fun n => t < y n) N ≤ proportion (fun n => t < x n) N := by
  classical
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : ((Finset.Ioc 0 N).filter fun n => t < y n) ⊆
      ((Finset.Ioc 0 N).filter fun n => t < x n) := by
    intro n hn
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1,
      (Finset.mem_filter.mp hn).2.trans_le (h n)⟩
  exact_mod_cast Finset.card_le_card hsub
private lemma upper_frequency (x y : ℕ → ℝ) (t η : ℝ) (N : ℕ) :
    proportion (fun n => t < x n) N ≤ proportion (fun n => t-η < y n) N +
      proportion (fun n => η ≤ x n-y n) N := by
  classical
  let I := Finset.Ioc 0 N
  let a := I.filter (fun n => t < x n)
  let b := I.filter (fun n => t-η < y n)
  let c := I.filter (fun n => η ≤ x n-y n)
  have sub : a ⊆ b ∪ c := by
    intro n hn
    obtain ⟨hin, hxn⟩ := Finset.mem_filter.mp hn
    by_cases h : t-η < y n
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hin,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hin,by linarith⟩)
  change (a.card : ℝ) / N ≤ (b.card : ℝ) / N + (c.card : ℝ) / N
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Finset.card_le_card sub).trans (Finset.card_union_le b c)
theorem density_from_truncations (x : ℕ → ℝ) (y : ℕ → ℕ → ℝ) (D : ℕ → ℝ → ℝ) (t : ℝ)
    (hy : ∀ B n, y B n ≤ x n)
    (hD : ∀ B z, Tendsto (proportion (fun n => z < y B n)) atTop (𝓝 (D B z)))
    (htail : ∀ B, 0 < B → ∀ η : ℝ, 0 < η → ∀ N,
      proportion (fun n => η ≤ x n-y B n) N ≤ 1 / ((B : ℝ)*η))
    (hwindow : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ᶠ B : ℕ in atTop, D B (t-η) ≤ D B t + ε) :
    ∃ d : ℝ, Tendsto (proportion (fun n => t < x n)) atTop (𝓝 d) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let a := ε/5
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨η,hη,hw⟩ := hwindow a ha
  obtain ⟨B₀,hB₀⟩ := eventually_atTop.mp hw
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(a*η))
  let B := max B₀ m
  have hbig : 1/(a*η) < (B : ℝ) := hm.trans_le (by exact_mod_cast le_max_right B₀ m)
  have hB' : (0 : ℝ) < B := lt_trans (by positivity) hbig
  have hB : 0 < B := by exact_mod_cast hB'
  have herr : 1 / ((B : ℝ)*η) ≤ a := by
    apply (div_le_iff₀ (mul_pos hB' hη)).mpr
    have := (div_lt_iff₀ (mul_pos ha hη)).mp hbig
    nlinarith only [this]
  have hclose := hB₀ B (le_max_left _ _)
  obtain ⟨Nl,hNl⟩ := Metric.tendsto_atTop.mp (hD B t) a ha
  obtain ⟨Nu,hNu⟩ := Metric.tendsto_atTop.mp (hD B (t-η)) a ha
  have bracket (N) (hN : max Nl Nu ≤ N) :
      D B t - a < proportion (fun n => t < x n) N ∧
      proportion (fun n => t < x n) N < D B t + 3*a := by
    have hl := hNl N ((le_max_left _ _).trans hN)
    have hu := hNu N ((le_max_right _ _).trans hN)
    rw [Real.dist_eq, abs_lt] at hl hu
    have l := lower_frequency (hy B) t N
    have u := upper_frequency x (y B) t η N
    have hbad := (htail B hB η hη N).trans herr
    constructor <;> linarith
  refine ⟨max Nl Nu, ?_⟩
  intro i hi j hj
  have h₁ := bracket i hi
  have h₂ := bracket j hj
  rw [Real.dist_eq, abs_lt]
  dsimp [a] at h₁ h₂
  constructor <;> linarith
theorem finite_laws_approach_density (x : ℕ → ℝ) (y : ℕ → ℕ → ℝ) (D : ℕ → ℝ → ℝ) (t d : ℝ)
    (hd : Tendsto (proportion (fun n => t < x n)) atTop (𝓝 d))
    (hy : ∀ B n, y B n ≤ x n)
    (hD : ∀ B z, Tendsto (proportion (fun n => z < y B n)) atTop (𝓝 (D B z)))
    (htail : ∀ B, 0 < B → ∀ η : ℝ, 0 < η → ∀ N,
      proportion (fun n => η ≤ x n-y B n) N ≤ 1 / ((B : ℝ)*η))
    (hwindow : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ᶠ B : ℕ in atTop, D B (t-η) ≤ D B t + ε) :
    Tendsto (fun B => D B t) atTop (𝓝 d) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η,hη,hw⟩ := hwindow (ε/3) (by positivity)
  obtain ⟨k,hk⟩ := exists_nat_gt (1/((ε/3)*η))
  filter_upwards [hw, eventually_ge_atTop k] with B hw hB
  have hbig : 1/((ε/3)*η) < (B : ℝ) := hk.trans_le (by exact_mod_cast hB)
  have hpos : (0 : ℝ) < B := lt_trans (by positivity) hbig
  have hsmall : 1/((B : ℝ)*η) ≤ ε/3 := by
    apply (div_le_iff₀ (mul_pos hpos hη)).mpr
    have := (div_lt_iff₀ (show 0 < ε/3*η by positivity)).mp hbig
    nlinarith only [this]
  have lower : D B t ≤ d := le_of_tendsto_of_tendsto' (hD B t) hd (lower_frequency (hy B) t)
  have upper : d ≤ D B (t-η) + 1/((B : ℝ)*η) := by
    apply le_of_tendsto_of_tendsto' hd ((hD B (t-η)).add_const _)
    intro N
    apply (upper_frequency x (y B) t η N).trans
    exact add_le_add_right (htail B (by exact_mod_cast hpos) η hη N) _
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr lower)]
  linarith
end InfinitaryDensity
end

section
namespace PowerfulDensity
open Filter Topology InfinitaryDensity
def abundanceCutoffPrimes (b B : ℕ) : Finset ℕ :=
  (Finset.range (max B b + 1)).filter Nat.Prime
theorem mem_abundanceCutoffPrimes {b B p : ℕ} :
    p ∈ abundanceCutoffPrimes b B ↔ p.Prime ∧ p ≤ max B b := by
  simp [abundanceCutoffPrimes, Nat.lt_succ_iff, and_comm]
noncomputable def fiberAbundanceLog (b a : ℕ) : ℝ :=
  Real.log ((ArithmeticFunction.sigma 1 (a^2*b^3) : ℝ)/(a^2*b^3 : ℕ))
noncomputable def truncatedAbundanceLog (b B a : ℕ) : ℝ :=
  ∑ p ∈ abundanceCutoffPrimes b B, Real.log (localAbundance p ((a^2*b^3).factorization p))
noncomputable def finiteAbundanceScore (b B : ℕ) (e : abundanceCutoffPrimes b B → ℕ) : ℝ :=
  ∑ p : abundanceCutoffPrimes b B,
    Real.log (localAbundance p.val (2*e p + 3*b.factorization p.val))
theorem truncatedAbundanceLog_eq_score {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (B : ℕ) :
    truncatedAbundanceLog b B a =
      finiteAbundanceScore b B (fun p => a.factorization p.val) := by
  unfold truncatedAbundanceLog finiteAbundanceScore
  simp only [Nat.factorization_mul (pow_ne_zero _ ha.ne') (pow_ne_zero _ hb.ne'),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  have hu : (Finset.univ : Finset (abundanceCutoffPrimes b B)) =
      (abundanceCutoffPrimes b B).attach := by ext p; simp
  rw [hu]
  exact (Finset.sum_attach (abundanceCutoffPrimes b B) (fun p : ℕ =>
    Real.log (localAbundance p (2*a.factorization p + 3*b.factorization p)))).symm
theorem truncatedAbundance_density (b B : ℕ) (hb : 0 < b) (z : ℝ) :
    ∃ d : ℝ, Tendsto (proportion (fun a => z < truncatedAbundanceLog b B a)) atTop (𝓝 d) := by
  classical
  let s := abundanceCutoffPrimes b B
  let P : (s → ℕ) → Prop := fun e => z < finiteAbundanceScore b B e
  obtain ⟨d,hd⟩ := finite_prime_event_density s
    (fun _ hp => (mem_abundanceCutoffPrimes.mp hp).1) P
  refine ⟨d, hd.congr' (Filter.Eventually.of_forall ?_)⟩
  intro N
  have heq : (Finset.Ioc 0 N).filter (fun a => P (fun p : s => a.factorization p.val)) =
      (Finset.Ioc 0 N).filter (fun a => z < truncatedAbundanceLog b B a) := by
    apply Finset.filter_congr
    intro a ha
    rw [truncatedAbundanceLog_eq_score (Finset.mem_Ioc.mp ha).1 hb]
  unfold eventFrequency proportion
  rw [heq]
theorem abundance_truncation_difference {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (B : ℕ) :
    fiberAbundanceLog b a - truncatedAbundanceLog b B a =
      ∑ p ∈ (a^2*b^3).primeFactors.filter (fun p => max B b < p),
        Real.log (localAbundance p ((a^2*b^3).factorization p)) := by
  classical
  let n := a^2*b^3
  let w : ℕ → ℝ := fun p => Real.log (localAbundance p (n.factorization p))
  have hn : 0 < n := Nat.mul_pos (pow_pos ha _) (pow_pos hb _)
  have hfull : fiberAbundanceLog b a = ∑ p ∈ n.primeFactors, w p := by
    change Real.log ((ArithmeticFunction.sigma 1 n : ℝ)/n) = _
    rw [sigma_ratio_eq_localAbundance hn, Real.log_prod (fun p _ =>
      ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_localAbundance p _)))]
  have hsmall : (∑ p ∈ n.primeFactors.filter (fun p => p ≤ max B b), w p) =
      ∑ p ∈ abundanceCutoffPrimes b B, w p := by
    apply Finset.sum_subset
    · intro p hp
      obtain ⟨hmem,hle⟩ := Finset.mem_filter.mp hp
      exact mem_abundanceCutoffPrimes.mpr ⟨Nat.prime_of_mem_primeFactors hmem, hle⟩
    · intro p hp hout
      have hfac : n.factorization p = 0 := by
        by_contra hne
        have hmem : p ∈ n.primeFactors := by
          simpa only [← Nat.support_factorization, Finsupp.mem_support_iff] using hne
        exact hout (Finset.mem_filter.mpr ⟨hmem, (mem_abundanceCutoffPrimes.mp hp).2⟩)
      simp [w, hfac, localAbundance]
  have hsplit := Finset.sum_filter_add_sum_filter_not n.primeFactors (fun p => p ≤ max B b) w
  simp only [not_le] at hsplit
  change fiberAbundanceLog b a - (∑ p ∈ abundanceCutoffPrimes b B, w p) =
    ∑ p ∈ n.primeFactors.filter (fun p => max B b < p), w p
  rw [hfull, ← hsmall, ← hsplit]
  ring
theorem abundance_truncation_bounds (a b B : ℕ) (hb : 0 < b) :
    0 ≤ fiberAbundanceLog b a - truncatedAbundanceLog b B a ∧
    fiberAbundanceLog b a - truncatedAbundanceLog b B a ≤ largePrimeMass (max B b) a b := by
  rcases a with _ | a
  · simp [fiberAbundanceLog, truncatedAbundanceLog, localAbundance, largePrimeMass]
  rw [abundance_truncation_difference (Nat.succ_pos _) hb]
  constructor
  · exact Finset.sum_nonneg fun p hp => (log_localAbundance_bounds
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1) _).1
  · exact Finset.sum_le_sum fun p hp => (log_localAbundance_bounds
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1) _).2
theorem abundance_truncation_outliers (b B N : ℕ) (hb : 0 < b) (hB : 0 < B)
    (η : ℝ) (hη : 0 < η) :
    proportion (fun a => η ≤ fiberAbundanceLog b a - truncatedAbundanceLog b B a) N ≤
      1 / ((B : ℝ)*η) := by
  classical
  calc
    _ ≤ (((Finset.Ioc 0 N).filter (fun a => η ≤ largePrimeMass (max B b) a b)).card : ℝ)/N := by
      unfold proportion
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hsub : ((Finset.Ioc 0 N).filter (fun a =>
          η ≤ fiberAbundanceLog b a - truncatedAbundanceLog b B a)) ⊆
          (Finset.Ioc 0 N).filter (fun a => η ≤ largePrimeMass (max B b) a b) := by
        intro a ha
        obtain ⟨hmem, h⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨hmem, h.trans (abundance_truncation_bounds a b B hb).2⟩
      exact_mod_cast Finset.card_le_card hsub
    _ ≤ 1 / ((max B b : ℕ) * η : ℝ) :=
      largePrimeMass_outliers (max B b) N b hb (le_max_right _ _) η hη
    _ ≤ _ := by
      apply one_div_le_one_div_of_le (mul_pos (by exact_mod_cast hB) hη)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (le_max_left B b)) hη.le
noncomputable def finiteAbundanceDensity (b B : ℕ) (hb : 0 < b) (z : ℝ) : ℝ :=
  Classical.choose (truncatedAbundance_density b B hb z)
theorem finiteAbundanceDensity_spec (b B : ℕ) (hb : 0 < b) (z : ℝ) :
    Tendsto (proportion (fun a => z < truncatedAbundanceLog b B a)) atTop
      (𝓝 (finiteAbundanceDensity b B hb z)) :=
  Classical.choose_spec (truncatedAbundance_density b B hb z)
theorem abundance_density_of_windows (b : ℕ) (hb : 0 < b) (t : ℝ)
    (hwindow : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ B : ℕ in atTop,
      finiteAbundanceDensity b B hb (t-η) ≤ finiteAbundanceDensity b B hb t + ε) :
    ∃ d : ℝ, Tendsto (proportion (fun a => t < fiberAbundanceLog b a)) atTop (𝓝 d) := by
  apply density_from_truncations (fiberAbundanceLog b) (truncatedAbundanceLog b)
    (fun B z => finiteAbundanceDensity b B hb z) t
  · exact fun B a => sub_nonneg.mp (abundance_truncation_bounds a b B hb).1
  · exact fun B z => finiteAbundanceDensity_spec b B hb z
  · exact fun B hB η hη N => abundance_truncation_outliers b B N hb hB η hη
  · exact hwindow
end PowerfulDensity
end

section
namespace PowerfulDensity
open Filter Topology InfinitaryDensity OMA.S_oeis_a363170
theorem log_two_lt_fiberAbundanceLog_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Real.log 2 < fiberAbundanceLog b a ↔
      2*(a^2*b^3) < ArithmeticFunction.sigma 1 (a^2*b^3) := by
  let n := a^2*b^3
  have hn : 0 < n := Nat.mul_pos (pow_pos ha _) (pow_pos hb _)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < (ArithmeticFunction.sigma 1 n : ℝ) := by
    exact_mod_cast ArithmeticFunction.sigma_pos 1 n hn.ne'
  change Real.log 2 < Real.log ((ArithmeticFunction.sigma 1 n : ℝ) / n) ↔
    2*n < ArithmeticFunction.sigma 1 n
  rw [Real.log_lt_log_iff (by norm_num) (div_pos hs hn'), lt_div_iff₀ hn']
  exact_mod_cast Iff.rfl
def abundanceWindowAtTwo (b : ℕ) (hb : 0 < b) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ B : ℕ in atTop,
    finiteAbundanceDensity b B hb (Real.log 2 - η) ≤
      finiteAbundanceDensity b B hb (Real.log 2) + ε
theorem registered_base_density_of_windows (b : ℕ) (hb : 0 < b)
    (hwindow : abundanceWindowAtTwo b hb) :
    ∃ d : ℝ, Tendsto (fun N : ℕ =>
      (baseCount (fun n => 2*n < ArithmeticFunction.sigma 1 n) b N : ℝ)/N) atTop (𝓝 d) := by
  classical
  obtain ⟨d, hd⟩ := abundance_density_of_windows b hb (Real.log 2) hwindow
  refine ⟨d, baseCount_density_of_unrestricted _ hb ?_⟩
  apply hd.congr' (Eventually.of_forall ?_)
  intro N
  unfold proportion
  congr 3
  ext a
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro ha
  exact log_two_lt_fiberAbundanceLog_iff (Finset.mem_Ioc.mp ha).1 hb
theorem registered_density_of_windows
    (hwindow : ∀ b : ℕ, ∀ hb : Squarefree b, abundanceWindowAtTwo b (Nat.pos_of_ne_zero hb.ne_zero)) :
    ∃ d : ℝ, Tendsto (fun x : ℕ => (countPowerfulAbundant x : ℝ)/(countPowerful x : ℝ))
      atTop (𝓝 d) := by
  classical
  let d (b : ℕ) : ℝ := if hb : Squarefree b then Classical.choose
    (registered_base_density_of_windows b (Nat.pos_of_ne_zero hb.ne_zero) (hwindow b hb)) else 0
  refine ⟨_, registered_density_of_base_limits d ?_⟩
  intro b hb
  simp only [d, dif_pos hb]
  exact Classical.choose_spec
    (registered_base_density_of_windows b (Nat.pos_of_ne_zero hb.ne_zero) (hwindow b hb))
end PowerfulDensity
end

section
namespace PowerfulDensity
open Filter Topology InfinitaryDensity
noncomputable def boxMass (s : Finset ℕ) (P : (s → ℕ) → Prop) (K : ℕ) : ℝ :=
  ∑ e ∈ exponentBox s P K, ∏ p : s, (1-1/(p.val:ℝ))/(p.val:ℝ)^(e p)
set_option maxHeartbeats 800000 in
theorem boxFrequency_tendsto (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (P : (s → ℕ) → Prop)
    (K : ℕ) : Tendsto (eventFrequency s (· ∈ exponentBox s P K)) atTop (𝓝 (boxMass s P K)) := by
  classical
  have he : (fun N : ℕ => (((Finset.Ioc 0 N).filter (fun n =>
      (fun p : s => n.factorization p.val) ∈ exponentBox s P K)).card : ℝ) / N) =
      eventFrequency s (· ∈ exponentBox s P K) := by
    funext N
    unfold eventFrequency
    apply congrArg (fun U : Finset ℕ => (U.card:ℝ)/N)
    ext n
    simp only [Finset.mem_filter]
  rw [← he]
  exact finite_valuation_patterns_density s hs (exponentBox s P K)
theorem event_density_le_of_boxMass_le (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (P : (s → ℕ) → Prop)
    {d c : ℝ} (hd : Tendsto (eventFrequency s P) atTop (𝓝 d))
    (hbound : ∀ᶠ K : ℕ in atTop, boxMass s P K ≤ c) : d ≤ c := by
  have ht : Tendsto (fun K : ℕ => ∑ p ∈ s, 1/(p:ℝ)^K) atTop (𝓝 0) := by
    have h := tendsto_finsetSum s (fun p hp =>
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (p:ℝ)⁻¹)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast (hs p hp).one_lt)))
    simpa [one_div] using h
  have H : ∀ᶠ K : ℕ in atTop, d ≤ c + ∑ p ∈ s, 1/(p:ℝ)^K := by
    filter_upwards [hbound] with K hK
    have A := (boxFrequency_tendsto s hs P K).add_const (∑ p ∈ s, 1/(p:ℝ)^K)
    exact (le_of_tendsto_of_tendsto' hd A (fun N => (exponentBox_bounds s hs P K N).2)).trans
      (add_le_add_left hK _)
  simpa using (ge_of_tendsto (ht.const_add c) H)
theorem frequency_window {s : Finset ℕ} (f : (s → ℕ) → ℝ) {l u : ℝ} (hle : l ≤ u) (N : ℕ) :
    eventFrequency s (fun e => l < f e ∧ f e ≤ u) N =
      eventFrequency s (fun e => l < f e) N - eventFrequency s (fun e => u < f e) N := by
  classical
  let w (n : ℕ) := f (fun p : s => n.factorization p.val)
  let I := Finset.Ioc 0 N
  let E := I.filter (fun n => l < w n)
  let A := I.filter (fun n => u < w n)
  have hsub : A ⊆ E := by
    intro n hn
    obtain ⟨hi,hw⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hi,hle.trans_lt hw⟩
  have he : I.filter (fun n => l < w n ∧ w n ≤ u) = E \ A := by
    ext n
    simp [E,A,and_assoc]
    tauto
  have hfreq (P : (s → ℕ) → Prop) (Q : ℕ → Prop) [DecidablePred Q]
      (hQ : ∀ n, P (fun p : s => n.factorization p.val) ↔ Q n) :
      eventFrequency s P N = ((I.filter Q).card:ℝ)/N := by
    unfold eventFrequency
    congr 3
    ext n
    simp only [I,Finset.mem_filter,hQ]
  rw [hfreq _ (fun n => l < w n ∧ w n ≤ u) (fun _ => Iff.rfl),
    hfreq (fun e => l < f e) (fun n => l < w n) (fun _ => Iff.rfl),
    hfreq (fun e => u < f e) (fun n => u < w n) (fun _ => Iff.rfl)]
  change ((I.filter (fun n => l < w n ∧ w n ≤ u)).card:ℝ)/N = (E.card:ℝ)/N - (A.card:ℝ)/N
  rw [he,Finset.card_sdiff_of_subset hsub,Nat.cast_sub (Finset.card_le_card hsub),sub_div]
theorem finite_window_of_boxes (b B : ℕ) (hb : 0 < b) (t η c : ℝ) (hη : 0 ≤ η)
    (h : ∀ᶠ K : ℕ in atTop, boxMass (abundanceCutoffPrimes b B) (fun e =>
      t-η < finiteAbundanceScore b B e ∧ finiteAbundanceScore b B e ≤ t) K ≤ c) :
    finiteAbundanceDensity b B hb (t-η) ≤ finiteAbundanceDensity b B hb t + c := by
  classical
  let s := abundanceCutoffPrimes b B
  let f := finiteAbundanceScore b B
  have hlim (u : ℝ) : Tendsto (eventFrequency s (fun e => u < f e)) atTop
      (𝓝 (finiteAbundanceDensity b B hb u)) := by
    apply (finiteAbundanceDensity_spec b B hb u).congr'
    apply Eventually.of_forall
    intro N
    unfold eventFrequency proportion
    congr 3
    ext a
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro ha
    exact iff_of_eq (congrArg (fun y : ℝ => u < y)
      (truncatedAbundanceLog_eq_score (Finset.mem_Ioc.mp ha).1 hb B))
  have hwindow := (hlim (t-η)).sub (hlim t)
  have hw : Tendsto (eventFrequency s (fun e => t-η < f e ∧ f e ≤ t)) atTop (𝓝 (finiteAbundanceDensity b B hb (t-η) - finiteAbundanceDensity b B hb t)) := by
    apply hwindow.congr'
    exact Eventually.of_forall (fun N => (frequency_window f (by linarith : t-η ≤ t) N).symm)
  have hh := event_density_le_of_boxMass_le s (fun _ hp =>
    (mem_abundanceCutoffPrimes.mp hp).1) _ hw h
  linarith
end PowerfulDensity
end

section
namespace PowerfulDensity
theorem no_cyclotomic_factor {p : ℕ} (hp : p.Prime) (hr : p % 3 = 2) (q : ℕ) :
    ¬p ∣ q^2+q+1 := by
  letI : Fact p.Prime := ⟨hp⟩
  intro h
  let x : ZMod p := q
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hz
  change x^2+x+1=0 at hz
  have hc : x^3=1 := by linear_combination (x-1)*hz
  have hpe : p = 3*(p/3)+2 := by omega
  have he : x^p=x^2 := calc
    _ = x^(3*(p/3)+2) := congrArg (fun k : ℕ => x^k) hpe
    _ = _ := by rw [pow_add,pow_mul,hc,one_pow,one_mul]
  have hx : x*x=x := by simpa [pow_two] using he.symm.trans (ZMod.pow_card x)
  have hprod : x*(x-1)=0 := by linear_combination hx
  rcases mul_eq_zero.mp hprod with h0 | h1
  · simpa [h0] using hz
  · have hx1 := sub_eq_zero.mp h1
    have h3 : (3:ZMod p)=0 := by norm_num [hx1] at hz ⊢; exact hz
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
    have := Nat.le_of_dvd (by decide : 0<3) hd
    interval_cases p <;> norm_num at *
def selectedRatio (s : Finset ℕ) : ℚ :=
  ((∏ q ∈ s, (q^2+q+1) : ℕ) : ℚ) / ((∏ q ∈ s, q^2 : ℕ) : ℚ)
private theorem selected_subset {s t : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ p % 3 = 2) (ht : ∀ p ∈ t, p.Prime ∧ p % 3 = 2)
    (h : selectedRatio s = selectedRatio t) : s ⊆ t := by
  have den (u : Finset ℕ) (hu : ∀ p ∈ u, p.Prime ∧ p % 3 = 2) :
      (((∏ q ∈ u, q^2 : ℕ) : ℚ)) ≠ 0 := by
    exact_mod_cast (Finset.prod_pos (fun p hp => pow_pos (hu p hp).1.pos 2)).ne'
  have cross := (div_eq_div_iff (den s hs) (den t ht)).mp h
  have crossNat : (∏ q ∈ s, (q^2+q+1))*(∏ q ∈ t, q^2) =
      (∏ q ∈ t, (q^2+q+1))*(∏ q ∈ s, q^2) := by exact_mod_cast cross
  intro p hps
  obtain ⟨hp,hr⟩ := hs p hps
  have hdiv : p ∣ (∏ q ∈ s, (q^2+q+1))*(∏ q ∈ t, q^2) := by
    rw [crossNat]
    exact dvd_mul_of_dvd_right ((dvd_pow_self p (by decide : 2 ≠ 0)).trans
      (Finset.dvd_prod_of_mem (fun q : ℕ => q^2) hps)) _
  rcases hp.dvd_mul.mp hdiv with hn | hd
  · obtain ⟨q,_,hq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hn
    exact (no_cyclotomic_factor hp hr q hq).elim
  · obtain ⟨q,hqt,hq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    have he := (Nat.prime_dvd_prime_iff_eq hp (ht q hqt).1).mp (hp.dvd_of_dvd_pow hq)
    exact he ▸ hqt
theorem selectedRatio_injective {s t : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ p % 3 = 2) (ht : ∀ p ∈ t, p.Prime ∧ p % 3 = 2)
    (h : selectedRatio s = selectedRatio t) : s = t :=
  Finset.Subset.antisymm (selected_subset hs ht h) (selected_subset ht hs h.symm)
end PowerfulDensity
end

section
namespace PowerfulDensity
def collapseOnes {ι : Type*} (e : ι → ℕ) (i : ι) : ℕ := if e i = 1 then 0 else e i
noncomputable def selectedOn (F : Finset ℕ) (e : (↑F) → ℕ) : Finset ℕ := by
  classical
  exact F.filter (fun p => ∃ hp : p ∈ F, e ⟨p,hp⟩ = 1)
theorem mem_selectedOn {F : Finset ℕ} (e : (↑F) → ℕ) (p : ↑F) :
    (p : ℕ) ∈ selectedOn F e ↔ e p = 1 := by
  classical
  simp [selectedOn, p.property]
private theorem selectedOn_sub (F : Finset ℕ) (e : (↑F) → ℕ) : selectedOn F e ⊆ F := by
  classical
  exact Finset.filter_subset _ _
private theorem selectedOn_determines {F : Finset ℕ} {e f : (↑F) → ℕ}
    (h : collapseOnes e = collapseOnes f) (hs : selectedOn F e = selectedOn F f) : e = f := by
  funext p
  have hone : e p = 1 ↔ f p = 1 := by
    rw [← mem_selectedOn e p, ← mem_selectedOn f p, hs]
  by_cases he : e p = 1
  · exact he.trans (hone.mp he).symm
  · have hf := mt hone.mpr he
    simpa only [collapseOnes, if_neg he, if_neg hf] using congrFun h p
private theorem selected_log_windows (F : Finset ℕ)
    (hF : ∀ p ∈ F, p.Prime ∧ p % 3 = 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (s t : Finset ℕ), s ⊆ F → t ⊆ F → ∀ (u x : ℝ),
      u + Real.log (selectedRatio s : ℝ) ∈ Set.Ico x (x+δ) →
      u + Real.log (selectedRatio t : ℝ) ∈ Set.Ico x (x+δ) → s = t := by
  classical
  let val := fun s : Finset ℕ => Real.log (selectedRatio s : ℝ)
  let vals := F.powerset.image val
  let diffs := ((vals ×ˢ vals).image (fun z => |z.1-z.2|)).filter (0 < ·)
  let gaps := insert 1 diffs
  have hn : gaps.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hδ : 0 < gaps.min' hn := by
    rcases Finset.mem_insert.mp (gaps.min'_mem hn) with h | h
    · rw [h]; norm_num
    · exact (Finset.mem_filter.mp h).2
  refine ⟨gaps.min' hn,hδ,?_⟩
  intro s t hs ht u x hws hwt
  have hc : val s = val t := by
    by_contra he
    have H (a : Finset ℕ) (ha : a ⊆ F) : val a ∈ vals :=
      Finset.mem_image.mpr ⟨a,Finset.mem_powerset.mpr ha,rfl⟩
    have hm : |val s - val t| ∈ gaps := Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(val s,val t),
        Finset.mem_product.mpr ⟨H s hs,H t ht⟩,rfl⟩,abs_pos.mpr (sub_ne_zero.mpr he)⟩)
    have hgap : gaps.min' hn ≤ |val s - val t| := gaps.min'_le _ hm
    change u + val s ∈ Set.Ico x (x+gaps.min' hn) at hws
    change u + val t ∈ Set.Ico x (x+gaps.min' hn) at hwt
    obtain ⟨hs₁,hs₂⟩ := hws
    obtain ⟨ht₁,ht₂⟩ := hwt
    rcases le_total (val s) (val t) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hgap
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hgap
      linarith
  have pos (v : Finset ℕ) (hv : v ⊆ F) : 0 < (selectedRatio v : ℝ) := by
    have hn' : 0 < ∏ q ∈ v, (q^2+q+1 : ℕ) :=
      Finset.prod_pos (by intros; positivity)
    have hd' : 0 < ∏ q ∈ v, q^2 :=
      Finset.prod_pos (fun p hp => pow_pos (hF p (hv hp)).1.pos 2)
    have hr : (0 : ℚ) < selectedRatio v := by
      unfold selectedRatio
      exact div_pos (by exact_mod_cast hn') (by exact_mod_cast hd')
    exact_mod_cast hr
  have he := Real.log_injOn_pos (pos s hs) (pos t ht) hc
  apply selectedRatio_injective (fun p hp => hF p (hs hp)) (fun p hp => hF p (ht hp))
  exact_mod_cast he
theorem collapsed_event_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Finset ℕ) (m : ι → ℕ → ℝ) (E : Finset (ι → ℕ))
    (hE : E ⊆ Fintype.piFinset A) (h0 : ∀ i, 0 ∈ A i)
    (hm : ∀ i j, 0 ≤ m i j) (h10 : ∀ i, m i 1 ≤ m i 0)
    (hinj : ∀ e ∈ E, ∀ f ∈ E, collapseOnes e = collapseOnes f → e = f) :
    (∑ e ∈ E, ∏ i, m i (e i)) ≤ ∏ i, ∑ j ∈ (A i).erase 1, m i j := by
  classical
  let mass := fun e : ι → ℕ => ∏ i, m i (e i)
  have hsub : E.image collapseOnes ⊆ Fintype.piFinset (fun i => (A i).erase 1) := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases h : f i = 1
    · simp [collapseOnes,h,h0 i]
    · simpa [collapseOnes,h] using (Fintype.mem_piFinset.mp (hE hf) i)
  calc
    _ ≤ ∑ e ∈ E, mass (collapseOnes e) := by
      apply Finset.sum_le_sum
      intro e he
      apply Finset.prod_le_prod (fun i _ => hm i (e i))
      intro i _
      by_cases h : e i = 1
      · simpa [collapseOnes,h] using h10 i
      · simp [collapseOnes,h]
    _ = ∑ e ∈ E.image collapseOnes, mass e := by
      rw [Finset.sum_image (fun e he f hf h => hinj e he f hf h)]
    _ ≤ ∑ e ∈ Fintype.piFinset (fun i => (A i).erase 1), mass e :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun e _ _ => Finset.prod_nonneg (fun i _ => hm i (e i)))
    _ = _ := (Finset.prod_univ_sum (fun i => (A i).erase 1) m).symm
theorem selected_window_mass (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime ∧ p % 3 = 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀
      (A : (↑F) → Finset ℕ) (m : (↑F) → ℕ → ℝ) (base : ((↑F) → ℕ) → ℝ)
      (x : ℝ),
      (∀ i, 0 ∈ A i) → (∀ i, 1 ∈ A i) → (∀ i j, 0 ≤ m i j) →
      (∀ i, m i 1 ≤ m i 0) → (∀ i, (∑ j ∈ A i, m i j) ≤ 1) →
      (∑ e ∈ (Fintype.piFinset A).filter (fun e =>
        base (collapseOnes e) + Real.log (selectedRatio (selectedOn F e) : ℝ) ∈
          Set.Ico x (x+δ)), ∏ i, m i (e i)) ≤ ∏ i, (1-m i 1) := by
  classical
  obtain ⟨δ,hδ,hsep⟩ := selected_log_windows F hF
  refine ⟨δ,hδ,?_⟩
  intro A m base x h0 h1 hm h10 htotal
  refine (collapsed_event_bound A m _ (Finset.filter_subset _ _) h0 hm h10 (by
    intro e he f hf h
    apply selectedOn_determines h
    have he' := (Finset.mem_filter.mp he).2
    have hf' := (Finset.mem_filter.mp hf).2
    rw [h] at he'
    exact hsep _ _ (selectedOn_sub F e) (selectedOn_sub F f) _ _ he' hf')).trans ?_
  apply Finset.prod_le_prod
  · intro i _
    exact Finset.sum_nonneg (fun j _ => hm i j)
  · intro i _
    have he := Finset.sum_erase_add (A i) (m i) (h1 i)
    linarith [htotal i]
noncomputable def squareStepRatio (p : ℕ) : ℝ := ((p : ℝ)^2+p+1)/(p : ℝ)^2
theorem log_selectedRatio_eq_sum (s : Finset ℕ) (hp : ∀ p ∈ s, 0 < p) :
    Real.log (selectedRatio s : ℝ) = ∑ p ∈ s, Real.log (squareStepRatio p) := by
  have heq : (selectedRatio s : ℝ) = ∏ p ∈ s, squareStepRatio p := by
    unfold selectedRatio squareStepRatio
    push_cast <;> rw [Finset.prod_div_distrib]
  rw [heq]
  apply Real.log_prod
  intro p h
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp p h
  unfold squareStepRatio
  positivity
theorem sum_score_collapse (F : Finset ℕ) (hF : ∀ p ∈ F, 0 < p)
    (score : (↑F) → ℕ → ℝ)
    (hstep : ∀ i, score i 1 = score i 0 + Real.log (squareStepRatio i.val))
    (e : (↑F) → ℕ) :
    (∑ i, score i (e i)) = (∑ i, score i (collapseOnes e i)) +
      Real.log (selectedRatio (selectedOn F e) : ℝ) := by
  classical
  let s := selectedOn F e
  let w := fun p : ℕ => Real.log (squareStepRatio p)
  have hsub : s ⊆ F := selectedOn_sub F e
  have hfilter : F.filter (· ∈ s) = s := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun h => ⟨hsub h,h⟩⟩
  have hlog : (∑ i : ↑F, if e i = 1 then w i.val else 0) = Real.log (selectedRatio s : ℝ) := calc
    _ = ∑ i : ↑F, if i.val ∈ s then w i.val else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [show i.val ∈ s ↔ e i = 1 from mem_selectedOn e i]
    _ = ∑ p ∈ F, if p ∈ s then w p else 0 :=
      Finset.sum_coe_sort F (fun p => if p ∈ s then w p else 0)
    _ = ∑ p ∈ s, w p := by rw [← Finset.sum_filter, hfilter]
    _ = _ := (log_selectedRatio_eq_sum s (fun p h => hF p (hsub h))).symm
  change _ = _ + Real.log (selectedRatio s : ℝ)
  rw [← hlog, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : e i = 1
  · simpa [collapseOnes,h,w] using hstep i
  · simp [collapseOnes,h]
def ambientCollapse (F s : Finset ℕ) (e : s → ℕ) (i : s) : ℕ :=
  if i.val ∈ F ∧ e i = 1 then 0 else e i
noncomputable def ambientSelected (F s : Finset ℕ) (e : s → ℕ) : Finset ℕ := by
  classical
  exact s.filter (fun p => p ∈ F ∧ ∃ hp : p ∈ s, e ⟨p,hp⟩ = 1)
private theorem ambientSelected_mem (F s : Finset ℕ) (e : s → ℕ) (i : s) :
    i.val ∈ ambientSelected F s e ↔ i.val ∈ F ∧ e i = 1 := by
  classical
  simp [ambientSelected, i.property]
private theorem ambientSelected_sub (F s : Finset ℕ) (e : s → ℕ) :
    ambientSelected F s e ⊆ F := fun _ hp => (Finset.mem_filter.mp hp).2.1
private theorem ambientSelected_determines {F s : Finset ℕ} {e f : s → ℕ}
    (h : ambientCollapse F s e = ambientCollapse F s f)
    (hs : ambientSelected F s e = ambientSelected F s f) : e = f := by
  funext i
  have hequiv : (i.val ∈ F ∧ e i = 1) ↔ (i.val ∈ F ∧ f i = 1) := by
    rw [← ambientSelected_mem F s e i, ← ambientSelected_mem F s f i, hs]
  by_cases he : i.val ∈ F ∧ e i = 1
  · exact he.2.trans (hequiv.mp he).2.symm
  · have hf := mt hequiv.mpr he
    simpa only [ambientCollapse, if_neg he, if_neg hf] using congrFun h i
private theorem ambient_score_split (F s : Finset ℕ) (hF : ∀ p ∈ F, 0 < p)
    (g : s → ℕ → ℝ)
    (hstep : ∀ i : s, i.val ∈ F → g i 1 = g i 0 + Real.log (squareStepRatio i.val))
    (e : s → ℕ) :
    (∑ i, g i (e i)) = (∑ i, g i (ambientCollapse F s e i)) +
      Real.log (selectedRatio (ambientSelected F s e) : ℝ) := by
  classical
  let U := ambientSelected F s e
  let w := fun p : ℕ => Real.log (squareStepRatio p)
  have hus : U ⊆ s := Finset.filter_subset _ _
  have hfilter : s.filter (· ∈ U) = U := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨hus h,h⟩⟩
  have hlog : (∑ i : s, if i.val ∈ U then w i.val else 0) = Real.log (selectedRatio U : ℝ) := calc
    _ = ∑ p ∈ s, if p ∈ U then w p else 0 :=
      Finset.sum_coe_sort s (fun p => if p ∈ U then w p else 0)
    _ = ∑ p ∈ U, w p := by rw [← Finset.sum_filter,hfilter]
    _ = _ := (log_selectedRatio_eq_sum U (fun p hp => hF p (ambientSelected_sub F s e hp))).symm
  change _ = _ + Real.log (selectedRatio U : ℝ)
  rw [← hlog, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [show i.val ∈ U ↔ i.val ∈ F ∧ e i = 1 from ambientSelected_mem F s e i]
  by_cases he : i.val ∈ F ∧ e i = 1
  · simp only [ambientCollapse,if_pos he]
    simpa only [he.2,w] using hstep i he.1
  · simp [ambientCollapse,he]
theorem ambient_window_mass (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime ∧ p % 3 = 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (s : Finset ℕ) (hFs : F ⊆ s)
      (A : s → Finset ℕ) (m g : s → ℕ → ℝ) (x : ℝ),
      (∀ i : s, i.val ∈ F → 0 ∈ A i ∧ 1 ∈ A i) →
      (∀ i j, 0 ≤ m i j) → (∀ i : s, i.val ∈ F → m i 1 ≤ m i 0) →
      (∀ i, (∑ j ∈ A i, m i j) ≤ 1) →
      (∀ i : s, i.val ∈ F → g i 1 = g i 0 + Real.log (squareStepRatio i.val)) →
      (∑ e ∈ (Fintype.piFinset A).filter (fun e => (∑ i, g i (e i)) ∈ Set.Ico x (x+δ)),
        ∏ i, m i (e i)) ≤ ∏ p : F, (1 - m ⟨p.val,hFs p.property⟩ 1) := by
  classical
  obtain ⟨δ,hδ,hsep⟩ := selected_log_windows F hF
  refine ⟨δ,hδ,?_⟩
  intro s hFs A m g x h01 hm h10 htotal hstep
  let E := (Fintype.piFinset A).filter (fun e => (∑ i, g i (e i)) ∈ Set.Ico x (x+δ))
  let d := ambientCollapse F s
  let choices := fun i : s => if i.val ∈ F then (A i).erase 1 else A i
  let mass := fun e : s → ℕ => ∏ i, m i (e i)
  have inj : ∀ e ∈ E, ∀ f ∈ E, d e = d f → e = f := by
    intro e he f hf hd
    apply ambientSelected_determines hd
    have he' := (Finset.mem_filter.mp he).2
    have hf' := (Finset.mem_filter.mp hf).2
    rw [ambient_score_split F s (fun p hp => (hF p hp).1.pos) g hstep e] at he'
    rw [ambient_score_split F s (fun p hp => (hF p hp).1.pos) g hstep f] at hf'
    change ambientCollapse F s e = ambientCollapse F s f at hd
    rw [hd] at he'
    exact hsep _ _ (ambientSelected_sub F s e) (ambientSelected_sub F s f) _ _ he' hf'
  have hsub : E.image d ⊆ Fintype.piFinset choices := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    apply Fintype.mem_piFinset.mpr
    intro i
    have hfi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf).1 i
    by_cases hi : i.val ∈ F
    · by_cases h : f i = 1
      · simp [choices,d,ambientCollapse,hi,h,(h01 i hi).1]
      · simpa [choices,d,ambientCollapse,hi,h] using hfi
    · simpa [choices,d,ambientCollapse,hi] using hfi
  let q := fun p : ℕ => if h : p ∈ F then 1-m ⟨p,hFs h⟩ 1 else 1
  change (∑ e ∈ E, mass e) ≤ _
  calc
    _ ≤ ∑ e ∈ E, mass (d e) := by
      apply Finset.sum_le_sum
      intro e he
      apply Finset.prod_le_prod (fun i _ => hm i (e i))
      intro i _
      by_cases h : i.val ∈ F ∧ e i = 1
      · simpa [d,ambientCollapse,h.1,h.2] using h10 i h.1
      · simp [d,ambientCollapse,h]
    _ = ∑ e ∈ E.image d, mass e := by
      rw [Finset.sum_image (fun e he f hf h => inj e he f hf h)]
    _ ≤ ∑ e ∈ Fintype.piFinset choices, mass e :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun e _ _ => Finset.prod_nonneg (fun i _ => hm i (e i)))
    _ = ∏ i, ∑ j ∈ choices i, m i j := (Finset.prod_univ_sum choices m).symm
    _ ≤ ∏ i : s, q i.val := by
      apply Finset.prod_le_prod
      · intro i _
        exact Finset.sum_nonneg (fun j _ => hm i j)
      · intro i _
        by_cases hi : i.val ∈ F
        · simp only [choices,if_pos hi,q,dif_pos hi]
          have he := Finset.sum_erase_add (A i) (m i) (h01 i hi).2
          linarith [htotal i]
        · simpa [choices,q,hi] using htotal i
    _ = ∏ p ∈ s, q p := Finset.prod_coe_sort s q
    _ = ∏ p ∈ F, q p := (Finset.prod_subset hFs (fun p _ hp => by simp [q,hp])).symm
    _ = ∏ p : F, (1-m ⟨p.val,hFs p.property⟩ 1) := by
      rw [← Finset.prod_coe_sort F q]
      apply Finset.prod_congr rfl
      intro i _
      simp [q,i.property]
end PowerfulDensity
end

section
namespace PowerfulDensity
def classModulus (s : Finset ℕ) := 3 * ∏ p ∈ s, p
theorem classModulus_pos (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) : 0 < classModulus s :=
  Nat.mul_pos (by decide) (Finset.prod_pos (fun p hp => (hs p hp).pos))
theorem classModulus_totient (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ p % 3 = 2) :
    ((classModulus s).totient:ℝ)/(classModulus s:ℝ) =
      2/3 * ∏ p ∈ s, (1 - 1/(p:ℝ)) := by
  induction s using Finset.induction_on with
  | empty => norm_num [classModulus,Nat.totient_prime (by decide : Nat.Prime 3)]
  | @insert p s hp ih =>
    have h := hs p (Finset.mem_insert_self ..)
    have hs' := fun q (hq : q ∈ s) => hs q (Finset.mem_insert_of_mem hq)
    have he : classModulus (insert p s) = p * classModulus s := by
      simp only [classModulus,Finset.prod_insert hp]
      ring
    have hnd : ¬p ∣ classModulus s := by
      intro hd
      rcases h.1.dvd_mul.mp hd with hh | hh
      · have eq := (Nat.prime_dvd_prime_iff_eq h.1 (by decide : Nat.Prime 3)).mp hh
        have := h.2
        omega
      · obtain ⟨q,hq,hdq⟩ := (h.1.prime.dvd_finsetProd_iff _).mp hh
        have eq := (Nat.prime_dvd_prime_iff_eq h.1 (hs' q hq).1).mp hdq
        exact hp (eq ▸ hq)
    rw [he,Nat.totient_mul (h.1.coprime_iff_not_dvd.mpr hnd),Nat.totient_prime h.1,
      Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h.1.one_lt.le,Finset.prod_insert hp]
    rw [show (2/3:ℝ) * ((1-1/(p:ℝ)) * ∏ q ∈ s, (1-1/(q:ℝ))) =
      (1-1/(p:ℝ)) * (2/3 * ∏ q ∈ s, (1-1/(q:ℝ))) by ring, ← ih hs']
    have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast h.1.ne_zero
    have hm : (classModulus s:ℝ) ≠ 0 := by exact_mod_cast (classModulus_pos s (fun q hq => (hs' q hq).1)).ne'
    push_cast
    field_simp
    <;> ring
theorem class_sieve_product_lower (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Real.exp (-(2 * ∑ p ∈ s, 1/(p:ℝ))) ≤ ∏ p ∈ s, (1 - 1/(p:ℝ)) := by
  rw [Finset.mul_sum,← Finset.sum_neg_distrib,Real.exp_sum]
  apply Finset.prod_le_prod (fun p _ => (Real.exp_pos _).le)
  intro p hp
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (hs p hp).two_le
  have hpos : (0:ℝ) < p := by linarith
  have hx := Real.add_one_le_exp (2 * (1/(p:ℝ)))
  rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
  have haux : (1:ℝ) ≤ (1-1/(p:ℝ))*(2*(1/(p:ℝ))+1) := by
    field_simp
    nlinarith
  exact haux.trans (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr
    ((div_le_iff₀ hpos).mpr (by linarith))))
end PowerfulDensity
end

section
namespace PowerfulDensity
private theorem two_mod_three_in_list (l : List ℕ) (h : l.prod % 3 = 2) :
    ∃ p ∈ l, p % 3 = 2 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.prod_cons, Nat.mul_mod] at h
    by_cases ha : a % 3 = 2
    · exact ⟨a,by simp,ha⟩
    · have hl : l.prod % 3 = 2 := by
        by_contra hn
        have hA : a % 3 = 0 ∨ a % 3 = 1 := by omega
        have hL : l.prod % 3 = 0 ∨ l.prod % 3 = 1 := by omega
        rcases hA with hA | hA <;> rcases hL with hL | hL <;> simp [hA,hL] at h
      obtain ⟨p,hp,hr⟩ := ih hl
      exact ⟨p,List.mem_cons_of_mem _ hp,hr⟩
theorem exists_class_two_prime_dvd {n : ℕ} (hn : n % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 3 = 2 := by
  have hn0 : n ≠ 0 := by intro h; simp [h] at hn
  obtain ⟨p,hp,hr⟩ := two_mod_three_in_list n.primeFactorsList
    (by simpa only [Nat.prod_primeFactorsList hn0] using hn)
  exact ⟨p,Nat.prime_of_mem_primeFactorsList hp,Nat.dvd_of_mem_primeFactorsList hp,hr⟩
theorem totient_eq_twice_class_two (M : ℕ) (hM : 3 ∣ M) :
    M.totient = 2 * ((Finset.Icc 1 M).filter (fun n => n.Coprime M ∧ n % 3 = 2)).card := by
  classical
  let R := (Finset.range M).filter (fun n => M.Coprime n)
  let D := R.filter (fun n => n % 3 = 2)
  let A := R.filter (fun n => ¬n % 3 = 2)
  have hM0 : M % 3 = 0 := Nat.mod_eq_zero_of_dvd hM
  have reflect {n : ℕ} (hn : n ∈ R) :
      M - n ∈ R ∧ (n % 3 ≠ 2 ↔ (M - n) % 3 = 2) := by
    obtain ⟨hr,hc⟩ := Finset.mem_filter.mp hn
    have hnM := Finset.mem_range.mp hr
    have hn0 : n % 3 ≠ 0 := by
      intro he
      have hbad := Nat.eq_one_of_dvd_coprimes hc hM (Nat.dvd_of_mod_eq_zero he)
      omega
    have hnPos : 0 < n := by omega
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      (Nat.coprime_self_sub_right hnM.le).mpr hc⟩,?_⟩
    omega
  have eqAD : A.card = D.card := by
    apply Finset.card_bij (fun n _ => M - n)
    · intro n h
      obtain ⟨hR,hn⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨(reflect hR).1, (reflect hR).2.mp hn⟩
    · intro n hn k hk he
      have hnM := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
      have hkM := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
      omega
    · intro n hn
      obtain ⟨hR,h2⟩ := Finset.mem_filter.mp hn
      have hnM := Finset.mem_range.mp (Finset.mem_filter.mp hR).1
      have hi : M - (M - n) = n := by omega
      have href := reflect hR
      refine ⟨M-n,Finset.mem_filter.mpr ⟨href.1,?_⟩,hi⟩
      intro he
      exact (href.2.mpr he) h2
  have hcard := Finset.card_filter_add_card_filter_not (s := R) (fun n => n % 3 = 2)
  change D.card + A.card = R.card at hcard
  have eD : D = (Finset.Icc 1 M).filter (fun n => n.Coprime M ∧ n % 3 = 2) := by
    ext n
    simp only [D,R,Finset.mem_filter,Finset.mem_range,Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hn,hc⟩,hr⟩
      exact ⟨⟨by omega,hn.le⟩,hc.symm,hr⟩
    · rintro ⟨⟨_,hn⟩,hc,hr⟩
      exact ⟨⟨by omega,hc.symm⟩,hr⟩
  rw [← eD, Nat.totient_eq_card_coprime]
  change R.card = 2 * D.card
  omega
end PowerfulDensity
end

section
namespace PowerfulDensity
open Filter Topology
noncomputable def classTwoReciprocal (p : ℕ) : ℝ :=
  if p.Prime ∧ p % 3 = 2 then 1/(p:ℝ) else 0
private lemma classTwo_nonneg (p : ℕ) : 0 ≤ classTwoReciprocal p := by
  unfold classTwoReciprocal
  split <;> positivity
private theorem class_cover (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ p % 3 = 2) :
    ∃ t : Finset ℕ, (∀ p ∈ t, p.Prime ∧ p % 3 = 2 ∧ p ∉ s) ∧
      (classModulus s).totient / (2*(classModulus s:ℝ)) ≤ ∑ p ∈ t, 1/(p:ℝ) := by
  classical
  let M := classModulus s
  let R := (Finset.Icc 1 M).filter (fun n => n.Coprime M ∧ n%3=2)
  let T := (Finset.Icc 1 M).filter (fun p => p.Prime ∧ p%3=2 ∧ p ∉ s)
  let V (p : ℕ) := (Finset.Ioc 0 M).filter (fun n => p ∣ n)
  have hsub : R ⊆ T.biUnion V := by
    intro n hn
    obtain ⟨hI,hc,hr⟩ := Finset.mem_filter.mp hn
    obtain ⟨hp,hM⟩ := Finset.mem_Icc.mp hI
    obtain ⟨p,pp,pd,pr⟩ := exists_class_two_prime_dvd hr
    have hout : p ∉ s := by
      intro hin
      have hm : p ∣ M := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : ℕ => q) hin) _
      exact pp.ne_one (Nat.eq_one_of_dvd_coprimes hc pd hm)
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨pp.pos,(Nat.le_of_dvd hp pd).trans hM⟩,pp,pr,hout⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp,hM⟩,pd⟩⟩
  refine ⟨T,fun p hp => (Finset.mem_filter.mp hp).2,?_⟩
  have hc : R.card ≤ ∑ p ∈ T, M/p := by
    simpa [V,Nat.Ioc_filter_dvd_card_eq_div] using
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hM : (0:ℝ)<M := by exact_mod_cast classModulus_pos s (fun p hp => (hs p hp).1)
  have hphi := totient_eq_twice_class_two M (dvd_mul_right 3 _)
  change M.totient = 2*R.card at hphi
  change (M.totient:ℝ)/(2*(M:ℝ)) ≤ _
  rw [hphi,Nat.cast_mul,Nat.cast_ofNat,div_le_iff₀ (by positivity)]
  have H : (R.card:ℝ) ≤ ∑ p ∈ T, (M:ℝ)/(p:ℝ) := calc
    _ ≤ ((∑ p ∈ T, M/p : ℕ):ℝ) := by exact_mod_cast hc
    _ ≤ _ := by rw [Nat.cast_sum]; exact Finset.sum_le_sum (fun p _ => Nat.cast_div_le)
  simp only [div_eq_mul_inv,one_mul] at H ⊢
  rw [← Finset.mul_sum] at H
  nlinarith
theorem classTwo_not_summable : ¬ Summable classTwoReciprocal := by
  classical
  intro h
  let L := ∑' p : ℕ, classTwoReciprocal p
  let δ := Real.exp (-(2*L))/3
  have hd : 0 < δ := by dsimp [δ]; positivity
  have ht := h.hasSum.tendsto_sum_nat
  obtain ⟨K,hK⟩ := (ht.eventually (lt_mem_nhds (show L-δ < L by linarith))).exists
  let S := (Finset.range K).filter (fun p => p.Prime ∧ p%3=2)
  have hs : ∀ p ∈ S, p.Prime ∧ p%3=2 := fun p hp => (Finset.mem_filter.mp hp).2
  have hS : ∑ p ∈ S, 1/(p:ℝ) ≤ L := calc
    _ = ∑ p ∈ S, classTwoReciprocal p := Finset.sum_congr rfl (fun p hp => by simp [classTwoReciprocal,hs p hp])
    _ ≤ _ := h.sum_le_tsum S (fun p _ => classTwo_nonneg p)
  obtain ⟨T,hT,hcover⟩ := class_cover S hs
  have dis : Disjoint (Finset.range K) T := by
    rw [Finset.disjoint_left]
    intro p hp hpt
    obtain ⟨pp,pr,hout⟩ := hT p hpt
    exact hout (Finset.mem_filter.mpr ⟨hp,pp,pr⟩)
  have hub := h.sum_le_tsum (Finset.range K ∪ T) (fun p _ => classTwo_nonneg p)
  rw [Finset.sum_union dis] at hub
  have he : ∑ p ∈ T, classTwoReciprocal p = ∑ p ∈ T, 1/(p:ℝ) := by
    apply Finset.sum_congr rfl
    intro p hp
    simp [classTwoReciprocal,(hT p hp).1,(hT p hp).2.1]
  rw [he] at hub
  have hprod := class_sieve_product_lower S (fun p hp => (hs p hp).1)
  have hex : Real.exp (-(2*L)) ≤ Real.exp (-(2*∑ p ∈ S, 1/(p:ℝ))) :=
    Real.exp_le_exp.mpr (by linarith)
  have hphi := classModulus_totient S hs
  have half : ((classModulus S).totient:ℝ)/(2*(classModulus S:ℝ)) =
      (((classModulus S).totient:ℝ)/(classModulus S:ℝ))/2 := by ring
  rw [half,hphi] at hcover
  change (∑ p ∈ Finset.range K, classTwoReciprocal p) + _ ≤ L at hub
  change L-δ < ∑ p ∈ Finset.range K, classTwoReciprocal p at hK
  dsimp [δ] at hK
  linarith
end PowerfulDensity
end

section
namespace PowerfulDensity
theorem classTwo_large_blocks (b : ℕ) (L : ℝ) : ∃ F : Finset ℕ,
    (∀ p ∈ F, p.Prime ∧ p % 3 = 2 ∧ b < p) ∧
      L < ∑ p ∈ F, 1 / (p : ℝ) := by
  classical
  let E := Finset.range (b+1)
  have hn (p : ℕ) : 0 ≤ classTwoReciprocal p := by
    unfold classTwoReciprocal
    split <;> positivity
  have hu : ∃ t : Finset ℕ,
      L + (∑ p ∈ E, classTwoReciprocal p) < ∑ p ∈ t, classTwoReciprocal p := by
    by_contra! h
    exact classTwo_not_summable (summable_of_sum_le hn h)
  obtain ⟨t,ht⟩ := hu
  let u := t.filter (fun p => b < p)
  let F := u.filter (fun p => p.Prime ∧ p % 3 = 2)
  have hsub : t ⊆ u ∪ E := by
    intro p hp
    by_cases h : b < p
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
  have hdis : Disjoint u E := by
    rw [Finset.disjoint_left]
    intro p hpu hpE
    have h1 := (Finset.mem_filter.mp hpu).2
    have h2 := Finset.mem_range.mp hpE
    omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hn p)
  rw [Finset.sum_union hdis] at hle
  have he : (∑ p ∈ F, 1 / (p:ℝ)) = ∑ p ∈ u, classTwoReciprocal p := by
    unfold F
    rw [Finset.sum_filter] <;> rfl
  refine ⟨F,?_,?_⟩
  · intro p hp
    obtain ⟨hu,hp,hr⟩ := Finset.mem_filter.mp hp
    exact ⟨hp,hr,(Finset.mem_filter.mp hu).2⟩
  · rw [he]
    linarith
theorem classTwo_small_block {b : ℕ} (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ℕ, (∀ p ∈ F, p.Prime ∧ p % 3 = 2 ∧ ¬p ∣ b) ∧
      (∏ p ∈ F, (1 - (1 - 1/(p:ℝ))/(p:ℝ))) < ε := by
  classical
  obtain ⟨F,hF,hlarge⟩ := classTwo_large_blocks b (-2 * Real.log ε)
  let m (p : ℕ) : ℝ := (1 - 1/(p:ℝ))/(p:ℝ)
  have localBounds (p : ℕ) (hp : p ∈ F) : (1/(p:ℝ))/2 ≤ m p ∧ m p ≤ 1 := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hF p hp).1.two_le
    have hpPos : (0 : ℝ) < p := by linarith
    have hi : 1/(p:ℝ) ≤ 1/2 := (one_div_le_one_div_of_le (by norm_num) hp2)
    constructor
    · change (1/(p:ℝ))/2 ≤ (1 - 1/(p:ℝ))/(p:ℝ)
      calc
        (1/(p:ℝ))/2 = (1/2)/(p:ℝ) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hpPos.le
    · apply (div_le_iff₀ hpPos).mpr
      have hnn : 0 ≤ 1/(p:ℝ) := by positivity
      linarith
  have hmass := Finset.sum_le_sum (fun p hp => (localBounds p hp).1)
  rw [← Finset.sum_div] at hmass
  refine ⟨F,fun p hp => ⟨(hF p hp).1,(hF p hp).2.1,
    fun hd => (Nat.not_le_of_lt (hF p hp).2.2) (Nat.le_of_dvd hb hd)⟩,?_⟩
  change (∏ p ∈ F, (1-m p)) < ε
  calc
    _ ≤ ∏ p ∈ F, Real.exp (-(m p)) := by
      apply Finset.prod_le_prod (fun p hp => sub_nonneg.mpr (localBounds p hp).2)
      intro p hp
      linarith [Real.add_one_le_exp (-(m p))]
    _ = Real.exp (-(∑ p ∈ F, m p)) := by rw [← Real.exp_sum, Finset.sum_neg_distrib]
    _ < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr (by linarith)
    _ = ε := Real.exp_log hε
end PowerfulDensity
end

section
namespace PowerfulDensity
open Filter Topology OMA.S_oeis_a363170
private noncomputable def squareExponentMass (p k : ℕ) : ℝ :=
  (1 - 1/(p:ℝ))/(p:ℝ)^k
private theorem squareExponentMass_nonneg {p : ℕ} (hp : p.Prime) (k : ℕ) :
    0 ≤ squareExponentMass p k := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hpos : (0:ℝ) < p := by exact_mod_cast hp.pos
  exact div_nonneg (sub_nonneg.mpr ((div_le_iff₀ hpos).mpr (by linarith))) (by positivity)
private theorem squareExponentMass_sum {p : ℕ} (hp : p.Prime) (K : ℕ) :
    (∑ j ∈ Finset.range K, squareExponentMass p j) ≤ 1 := by
  have hn : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hdiff (k : ℕ) : squareExponentMass p k = 1/(p:ℝ)^k - 1/(p:ℝ)^(k+1) := by
    unfold squareExponentMass
    rw [pow_succ]
    field_simp [hn] <;> ring
  have hsum (k : ℕ) : (∑ j ∈ Finset.range k, squareExponentMass p j) = 1-1/(p:ℝ)^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, hdiff k]; ring
  rw [hsum]
  exact sub_le_self _ (by positivity)
private theorem log_squareExponent_step {p b : ℕ} (hp : p.Prime) (hd : ¬p ∣ b) :
    Real.log (localAbundance p (2*1+3*b.factorization p)) =
      Real.log (localAbundance p (2*0+3*b.factorization p)) + Real.log (squareStepRatio p) := by
  have hp' : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hzero : localAbundance p 0 = 1 := by simp [localAbundance]
  have htwo : localAbundance p 2 = squareStepRatio p := by
    simp [localAbundance, squareStepRatio, Finset.sum_range_succ]
    <;> field_simp [hp'] <;> ring
  simp [Nat.factorization_eq_zero_of_not_dvd hd, hzero, htwo]
theorem finite_abundance_windows (b : ℕ) (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ B : ℕ in atTop, ∀ t : ℝ,
      finiteAbundanceDensity b B hb (t-η) ≤ finiteAbundanceDensity b B hb t + ε := by
  classical
  obtain ⟨F,hF,hsmall⟩ := classTwo_small_block hb hε
  obtain ⟨δ,hδ,hwin⟩ := ambient_window_mass F (fun p hp => ⟨(hF p hp).1,(hF p hp).2.1⟩)
  refine ⟨δ/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (F.sup id)] with B hB
  intro t
  let s := abundanceCutoffPrimes b B
  have hFs : F ⊆ s := by
    intro p hp
    exact mem_abundanceCutoffPrimes.mpr ⟨(hF p hp).1,
      (Finset.le_sup (f := id) hp).trans (hB.trans (le_max_left B b))⟩
  let m (i : s) (j : ℕ) := squareExponentMass i.val j
  let g (i : s) (j : ℕ) := Real.log (localAbundance i.val (2*j+3*b.factorization i.val))
  have hprime (i : s) : i.val.Prime := (mem_abundanceCutoffPrimes.mp i.property).1
  have hm (i : s) (j : ℕ) : 0 ≤ m i j := squareExponentMass_nonneg (hprime i) j
  apply finite_window_of_boxes b B hb t (δ/2) ε (by positivity)
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with K hK
  let A (_ : s) := Finset.range K
  let E := (Fintype.piFinset A).filter (fun e => t-δ/2 < (∑ i, g i (e i)) ∧ (∑ i, g i (e i)) ≤ t)
  let W := (Fintype.piFinset A).filter (fun e => (∑ i, g i (e i)) ∈ Set.Ico (t-δ/2) (t-δ/2+δ))
  have hEW : E ⊆ W := by
    intro e he
    obtain ⟨ha,hl,hu⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨ha,hl.le,by linarith⟩
  have h10 (i : s) (_ : i.val ∈ F) : m i 1 ≤ m i 0 := by
    have hn := hm i 0
    have h1 : (1:ℝ) ≤ i.val := by exact_mod_cast (hprime i).one_lt.le
    have hp' : (0:ℝ) < i.val := by linarith
    simp only [m,squareExponentMass,pow_zero,div_one,pow_one] at hn ⊢
    apply (div_le_iff₀ hp').mpr
    exact le_mul_of_one_le_right hn h1
  have H := hwin s hFs A m g (t-δ/2)
    (fun i _ => ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩)
    hm h10 (fun i => squareExponentMass_sum (hprime i) K)
    (fun i hi => log_squareExponent_step (hprime i) (hF _ hi).2.2)
  have hbox : exponentBox s (fun e =>
      t-δ/2 < finiteAbundanceScore b B e ∧ finiteAbundanceScore b B e ≤ t) K = E := by
    ext e
    simp only [exponentBox,E,Finset.mem_filter]
    rfl
  unfold boxMass
  rw [hbox]
  change (∑ e ∈ E, ∏ i, m i (e i)) ≤ ε
  calc
    _ ≤ ∑ e ∈ W, ∏ i, m i (e i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hEW (fun e _ _ => Finset.prod_nonneg (fun i _ => hm i (e i)))
    _ ≤ ∏ p : F, (1 - m ⟨p.val,hFs p.property⟩ 1) := H
    _ = ∏ p ∈ F, (1-(1-1/(p:ℝ))/(p:ℝ)) := by
      simpa only [m,squareExponentMass,pow_one] using
        (Finset.prod_coe_sort F (fun p : ℕ => 1-(1-1/(p:ℝ))/(p:ℝ)))
    _ ≤ ε := hsmall.le
theorem abundant_powerful_density_exists :
    ∃ d : ℝ, Tendsto (fun x : ℕ => (countPowerfulAbundant x : ℝ)/(countPowerful x : ℝ))
      atTop (𝓝 d) := by
  apply registered_density_of_windows
  intro b hb ε hε
  obtain ⟨η,hη,hB⟩ := finite_abundance_windows b (Nat.pos_of_ne_zero hb.ne_zero) hε
  exact ⟨η,hη,hB.mono (fun B H => H (Real.log 2))⟩
end PowerfulDensity
end

section
namespace PowerfulDensity
open Filter Topology InfinitaryDensity OMA.S_oeis_a363170
noncomputable def commonCutoffLog (B n : ℕ) : ℝ :=
  ∑ p ∈ abundanceCutoffPrimes 0 B, Real.log (localAbundance p (n.factorization p))
private noncomputable def commonCutoffScore (b B : ℕ) (e : abundanceCutoffPrimes 0 B → ℕ) : ℝ :=
  ∑ p : abundanceCutoffPrimes 0 B, Real.log (localAbundance p.val (2*e p+3*b.factorization p.val))
private theorem commonCutoff_eq_score {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (B : ℕ) :
    commonCutoffLog B (a^2*b^3) = commonCutoffScore b B (fun p => a.factorization p.val) := by
  let f (p : ℕ) := Real.log (localAbundance p (2*a.factorization p+3*b.factorization p))
  unfold commonCutoffLog commonCutoffScore
  simp_rw [squareCube_factorization ha hb]
  exact (Finset.sum_coe_sort (abundanceCutoffPrimes 0 B) f).symm
private theorem common_fiber_has_density (b B : ℕ) (hb : 0 < b) (t : ℝ) :
    ∃ d : ℝ, Tendsto (proportion (fun a => t < commonCutoffLog B (a^2*b^3))) atTop (𝓝 d) := by
  classical
  obtain ⟨d,hd⟩ := finite_prime_event_density (abundanceCutoffPrimes 0 B)
    (fun p hp => (mem_abundanceCutoffPrimes.mp hp).1)
    (fun e => t < commonCutoffScore b B e)
  refine ⟨d,hd.congr' (Eventually.of_forall ?_)⟩
  intro N
  unfold eventFrequency proportion
  congr 3
  ext a
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro ha
  exact iff_of_eq (congrArg (fun z : ℝ => t < z)
    (commonCutoff_eq_score (Finset.mem_Ioc.mp ha).1 hb B).symm)
noncomputable def commonFiberProbability (b B : ℕ) (hb : 0 < b) (t : ℝ) : ℝ :=
  Classical.choose (common_fiber_has_density b B hb t)
theorem commonFiberProbability_spec (b B : ℕ) (hb : 0 < b) (t : ℝ) :
    Tendsto (proportion (fun a => t < commonCutoffLog B (a^2*b^3))) atTop
      (𝓝 (commonFiberProbability b B hb t)) :=
  Classical.choose_spec (common_fiber_has_density b B hb t)
theorem commonFiberProbability_bounds (b B : ℕ) (hb : 0 < b) (t : ℝ) :
    0 ≤ commonFiberProbability b B hb t ∧ commonFiberProbability b B hb t ≤ 1 := by
  classical
  have H := commonFiberProbability_spec b B hb t
  constructor
  · apply ge_of_tendsto H
    exact Eventually.of_forall (fun N => by unfold proportion; positivity)
  · apply le_of_tendsto H
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    have hp : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    unfold proportion
    rw [div_le_iff₀ hp,one_mul]
    exact_mod_cast (Finset.card_filter_le ..).trans (show (Finset.Ioc 0 N).card ≤ N by simp)
theorem commonFiberProbability_eq {b B : ℕ} (hb : 0 < b) (hB : b ≤ B) (t : ℝ) :
    commonFiberProbability b B hb t = finiteAbundanceDensity b B hb t := by
  have he : abundanceCutoffPrimes 0 B = abundanceCutoffPrimes b B := by
    simp [abundanceCutoffPrimes,max_eq_left hB]
  have H := commonFiberProbability_spec b B hb t
  apply tendsto_nhds_unique H
  simpa only [commonCutoffLog,he,truncatedAbundanceLog] using finiteAbundanceDensity_spec b B hb t
theorem common_fiber_limit (b : ℕ) (hb : 0 < b) (t : ℝ) :
    ∃ d : ℝ, Tendsto (proportion (fun a => t < fiberAbundanceLog b a)) atTop (𝓝 d) ∧
      Tendsto (fun B => commonFiberProbability b B hb t) atTop (𝓝 d) := by
  have hw : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ B : ℕ in atTop,
      finiteAbundanceDensity b B hb (t-η) ≤ finiteAbundanceDensity b B hb t + ε := by
    intro ε hε
    obtain ⟨η,hη,hB⟩ := finite_abundance_windows b hb hε
    exact ⟨η,hη,hB.mono (fun _ H => H t)⟩
  obtain ⟨d,hd⟩ := abundance_density_of_windows b hb t hw
  have hfinite := finite_laws_approach_density (fiberAbundanceLog b) (truncatedAbundanceLog b)
    (fun B z => finiteAbundanceDensity b B hb z) t d hd
    (fun B a => sub_nonneg.mp (abundance_truncation_bounds a b B hb).1)
    (fun B z => finiteAbundanceDensity_spec b B hb z)
    (fun B hB η hη N => abundance_truncation_outliers b B N hb hB η hη) hw
  refine ⟨d,hd,hfinite.congr' ?_⟩
  filter_upwards [eventually_ge_atTop b] with B hB
  exact (commonFiberProbability_eq hb hB t).symm
noncomputable def powerfulCutoffProbability (B : ℕ) (t : ℝ) : ℝ :=
  (∑' b : ℕ, if hb : Squarefree b then
    commonFiberProbability b B (Nat.pos_of_ne_zero hb.ne_zero) t / Real.sqrt ((b:ℝ)^3)
    else 0) / powerfulConstant
theorem powerfulCutoffProbability_spec (B : ℕ) (t : ℝ) :
    Tendsto (fun x : ℕ => (powerfulCountWhere (fun n => t < commonCutoffLog B n) x : ℝ) /
      (countPowerful x : ℝ)) atTop (𝓝 (powerfulCutoffProbability B t)) := by
  classical
  let d (b : ℕ) : ℝ := if hb : Squarefree b then
    commonFiberProbability b B (Nat.pos_of_ne_zero hb.ne_zero) t else 0
  have hd (b : ℕ) (hb : Squarefree b) : Tendsto (fun N : ℕ =>
      (baseCount (fun n => t < commonCutoffLog B n) b N : ℝ) / N) atTop (𝓝 (d b)) := by
    rw [show d b = commonFiberProbability b B (Nat.pos_of_ne_zero hb.ne_zero) t by simp [d,hb]]
    exact baseCount_density_of_unrestricted _ (Nat.pos_of_ne_zero hb.ne_zero)
      (commonFiberProbability_spec b B (Nat.pos_of_ne_zero hb.ne_zero) t)
  have H := relative_density_of_base_limits (fun n => t < commonCutoffLog B n) d hd
  have he : (∑' b : ℕ, if Squarefree b then d b / Real.sqrt ((b:ℝ)^3) else 0) /
      powerfulConstant = powerfulCutoffProbability B t := by
    unfold powerfulCutoffProbability
    congr 1
    apply tsum_congr
    intro b
    by_cases hb : Squarefree b <;> simp [d,hb]
  rw [he] at H
  exact H
theorem registered_common_cutoff_limit :
    ∃ d : ℝ, Tendsto (fun x : ℕ => (countPowerfulAbundant x : ℝ)/(countPowerful x : ℝ))
      atTop (𝓝 d) ∧ Tendsto (fun B => powerfulCutoffProbability B (Real.log 2)) atTop (𝓝 d) := by
  classical
  let t := Real.log 2
  let d (b : ℕ) : ℝ := if hb : Squarefree b then Classical.choose
    (common_fiber_limit b (Nat.pos_of_ne_zero hb.ne_zero) t) else 0
  have hf (b : ℕ) (hb : Squarefree b) :
      Tendsto (proportion (fun a => t < fiberAbundanceLog b a)) atTop (𝓝 (d b)) ∧
      Tendsto (fun B => commonFiberProbability b B (Nat.pos_of_ne_zero hb.ne_zero) t)
        atTop (𝓝 (d b)) := by
    simpa only [d,dif_pos hb] using
      Classical.choose_spec (common_fiber_limit b (Nat.pos_of_ne_zero hb.ne_zero) t)
  have hbase (b : ℕ) (hb : Squarefree b) : Tendsto (fun N : ℕ =>
      (baseCount (fun n => 2*n < ArithmeticFunction.sigma 1 n) b N : ℝ)/N) atTop (𝓝 (d b)) := by
    apply baseCount_density_of_unrestricted _ (Nat.pos_of_ne_zero hb.ne_zero)
    apply (hf b hb).1.congr' (Eventually.of_forall ?_)
    intro N
    unfold proportion
    congr 3
    ext a
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro ha
    exact log_two_lt_fiberAbundanceLog_iff (Finset.mem_Ioc.mp ha).1 (Nat.pos_of_ne_zero hb.ne_zero)
  refine ⟨_,registered_density_of_base_limits d hbase,?_⟩
  let V (B b : ℕ) : ℝ := if hb : Squarefree b then
    commonFiberProbability b B (Nat.pos_of_ne_zero hb.ne_zero) t / Real.sqrt ((b:ℝ)^3)
    else 0
  let v (b : ℕ) : ℝ := if Squarefree b then d b / Real.sqrt ((b:ℝ)^3) else 0
  have hv (b : ℕ) : Tendsto (fun B => V B b) atTop (𝓝 (v b)) := by
    by_cases hb : Squarefree b
    · simpa only [V,v,dif_pos hb,if_pos hb] using (hf b hb).2.div_const (Real.sqrt ((b:ℝ)^3))
    · simp [V,v,hb]
  have hsum : Tendsto (fun B => ∑' b : ℕ, V B b) atTop (𝓝 (∑' b : ℕ, v b)) := by
    apply tendsto_tsum_of_dominated_convergence fiber_weight_summable hv
    apply Eventually.of_forall
    intro B b
    by_cases hb : Squarefree b
    · obtain ⟨h0,h1⟩ := commonFiberProbability_bounds b B (Nat.pos_of_ne_zero hb.ne_zero) t
      simp only [V,dif_pos hb,Real.norm_eq_abs,abs_of_nonneg (div_nonneg h0 (Real.sqrt_nonneg _))]
      exact div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)
    · simp [V,hb] <;> positivity
  exact hsum.div_const powerfulConstant
end PowerfulDensity
end

section
namespace PowerfulDensity
open Filter Topology OMA.S_oeis_a363170
noncomputable def primePatternWeight {s : Finset ℕ} (z : s → SquareCubeState) : ℝ :=
  ∏ p : s, squareCubeStateMass p.val (z p)
private def localAlphabet (K : ℕ) : Finset SquareCubeState :=
  (Finset.range K) ×ˢ (Finset.univ : Finset Bool)
private noncomputable def cubeStateBox (s : Finset ℕ) (K : ℕ) : Finset (s → SquareCubeState) :=
  Fintype.piFinset (fun _ : s => localAlphabet K)
private theorem patternWeight_nonneg (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (z : s → SquareCubeState) : 0 ≤ primePatternWeight z := by
  apply Finset.prod_nonneg
  intro p _
  have hp : (1:ℝ) ≤ p.val := by exact_mod_cast (hs _ p.property).one_lt.le
  have hp0 : (0:ℝ) < p.val := by linarith
  have ha : 0 ≤ 1-1/(p.val:ℝ) := sub_nonneg.mpr ((div_le_iff₀ hp0).mpr (by linarith))
  have hw : 0 ≤ cubeWeight p.val := by unfold cubeWeight; positivity
  unfold squareCubeStateMass
  split <;> positivity
private theorem localAlphabet_mass {p : ℕ} (hp : p.Prime) (K : ℕ) :
    (∑ v ∈ localAlphabet K, squareCubeStateMass p v) = 1-1/(p:ℝ)^K := by
  classical
  have h0 : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hw : 0 ≤ cubeWeight p := by unfold cubeWeight; positivity
  have hd : 1+cubeWeight p ≠ 0 := by linarith
  have step (k : ℕ) :
      (∑ v : Bool, squareCubeStateMass p (k,v)) = 1/(p:ℝ)^k-1/(p:ℝ)^(k+1) := by
    rw [Fintype.sum_bool]
    change ((1-1/(p:ℝ))/(p:ℝ)^k)*(cubeWeight p/(1+cubeWeight p)) +
      ((1-1/(p:ℝ))/(p:ℝ)^k)*(1/(1+cubeWeight p)) = _
    rw [pow_succ]
    field_simp [h0,hd] <;> ring
  unfold localAlphabet
  rw [Finset.sum_product]
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih, step]; ring
private theorem boxWeight (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (K : ℕ) :
    (∑ z ∈ cubeStateBox s K, primePatternWeight z) =
      ∏ p : s, (1-1/(p.val:ℝ)^K) := by
  unfold cubeStateBox primePatternWeight
  rw [← Finset.prod_univ_sum]
  exact Finset.prod_congr rfl (fun p _ => localAlphabet_mass (hs p.val p.property) K)
private theorem tendsto_boxWeight (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Tendsto (fun K => ∑ z ∈ cubeStateBox s K, primePatternWeight z) atTop (𝓝 1) := by
  have h (p : s) : Tendsto (fun K : ℕ => 1-1/(p.val:ℝ)^K) atTop (𝓝 1) := by
    have h1 : 1 < (p.val:ℝ) := by exact_mod_cast (hs p.val p.property).one_lt
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0:ℝ) ≤ (p.val:ℝ)⁻¹)
      (inv_lt_one_of_one_lt₀ h1)
    simpa only [one_div, inv_pow, sub_zero] using ht.const_sub (1:ℝ)
  simpa only [boxWeight s hs, Finset.prod_const_one] using
    (tendsto_finsetProd Finset.univ (fun p _ => h p))
private theorem cubeStateBox_cofinal (s : Finset ℕ) : Tendsto (cubeStateBox s) atTop atTop := by
  apply tendsto_atTop.2
  intro T
  let m (z : s → SquareCubeState) := Finset.univ.sup (fun p : s => (z p).1)
  filter_upwards [eventually_ge_atTop (T.sup m + 1)] with K hK
  intro z hz
  apply Fintype.mem_piFinset.mpr
  intro p
  have hp : (z p).1 ≤ m z := Finset.le_sup (f := fun i : s => (z i).1) (Finset.mem_univ p)
  have hm : m z ≤ T.sup m := Finset.le_sup (f := m) hz
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_univ _⟩
private theorem count_pred_mono {P Q : ℕ → Prop} (hPQ : ∀ n, P n → Q n) (x : ℕ) :
    powerfulCountWhere P x ≤ powerfulCountWhere Q x := by
  classical
  unfold powerfulCountWhere
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hi,hpow,hP⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hi,hpow,hPQ n hP⟩
private theorem count_pred_partition (P : ℕ → Prop) (x : ℕ) :
    powerfulCountWhere P x + powerfulCountWhere (fun n => ¬ P n) x = countPowerful x := by
  classical
  let R := (Finset.Icc 1 x).filter Powerful
  have hc (Q : ℕ → Prop) : powerfulCountWhere Q x = (R.filter Q).card := by
    unfold powerfulCountWhere R
    apply congrArg Finset.card
    ext n
    simp [and_assoc]
  have hR : countPowerful x = R.card := by
    unfold countPowerful R
    apply congrArg Finset.card
    ext n
    simp
  rw [hc,hc,hR]
  exact @Finset.card_filter_add_card_filter_not ℕ R P
    (fun n => Classical.propDecidable (P n)) (fun n => Classical.propDecidable (¬P n))
private theorem ratio_at_most_one (P : ℕ → Prop) (x : ℕ) :
    (powerfulCountWhere P x : ℝ)/(countPowerful x:ℝ) ≤ 1 := by
  have h := count_pred_partition P x
  have hc : powerfulCountWhere P x ≤ countPowerful x := by omega
  by_cases h0 : countPowerful x = 0
  · simp [h0]
  · have hz : 0 < (countPowerful x:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    rw [div_le_iff₀ hz,one_mul]
    exact_mod_cast hc
theorem hasSum_primePatternWeight (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    HasSum (fun z : s → SquareCubeState => primePatternWeight z) 1 := by
  have hS : Summable (fun z : s → SquareCubeState => primePatternWeight z) := by
    apply summable_of_sum_le (patternWeight_nonneg s hs) (c := 1)
    intro T
    apply le_of_tendsto (powerful_finite_prime_event_law s hs T)
    exact Eventually.of_forall (fun x => ratio_at_most_one _ x)
  have hsum : Tendsto (fun T : Finset (s → SquareCubeState) => ∑ z ∈ T, primePatternWeight z)
      atTop (𝓝 (∑' z : s → SquareCubeState, primePatternWeight z)) := hS.hasSum
  have h := hsum.comp (cubeStateBox_cofinal s)
  rw [← tendsto_nhds_unique h (tendsto_boxWeight s hs)]
  exact hS.hasSum
private theorem model_event_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (P : ℕ → Prop) (Q : (s → SquareCubeState) → Prop) {d : ℝ}
    (hd : Tendsto (fun x : ℕ => (powerfulCountWhere P x:ℝ)/(countPowerful x:ℝ)) atTop (𝓝 d))
    (hmatch : ∀ z n, realizesPrimePattern z n → Q z → P n) :
    (∑' z, {z : s → SquareCubeState | Q z}.indicator primePatternWeight z) ≤ d := by
  classical
  have hS := (hasSum_primePatternWeight s hs).summable.indicator {z | Q z}
  apply hS.tsum_le_of_sum_le
  intro T
  let U := T.filter Q
  have he : (∑ z ∈ T, {z : s → SquareCubeState | Q z}.indicator primePatternWeight z) =
      ∑ z ∈ U, primePatternWeight z := by
    unfold U
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : Q z <;> simp [Set.indicator,hz]
  rw [he]
  apply le_of_tendsto_of_tendsto' (powerful_finite_prime_event_law s hs U) hd
  intro x
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast count_pred_mono (P := fun n => ∃ z ∈ U, realizesPrimePattern z n) (Q := P)
    (fun n h => by
      obtain ⟨z,hz,hn⟩ := h
      exact hmatch z n hn (Finset.mem_filter.mp hz).2) x
theorem unbounded_prime_event_probability {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (P : ℕ → Prop) (Q : (s → SquareCubeState) → Prop) {d : ℝ}
    (hd : Tendsto (fun x : ℕ => (powerfulCountWhere P x:ℝ)/(countPowerful x:ℝ)) atTop (𝓝 d))
    (hmatch : ∀ z n, realizesPrimePattern z n → (P n ↔ Q z)) :
    d = ∑' z, {z : s → SquareCubeState | Q z}.indicator primePatternWeight z := by
  classical
  have hpos : ∀ᶠ x : ℕ in atTop, countPowerful x ≠ 0 := by
    have hz := denominator_asymptotic.eventually (lt_mem_nhds
      (show 0 < powerfulConstant from zero_lt_one.trans_le one_le_powerfulConstant))
    filter_upwards [hz] with x hx
    intro h
    change 0 < (countPowerful x:ℝ)/Real.sqrt (x:ℝ) at hx
    simp [h] at hx
  have hcomp : Tendsto (fun x : ℕ => (powerfulCountWhere (fun n => ¬P n) x:ℝ)/(countPowerful x:ℝ))
      atTop (𝓝 (1-d)) := by
    apply (hd.const_sub (1:ℝ)).congr'
    filter_upwards [hpos] with x hx
    have hc : (powerfulCountWhere P x : ℝ) + powerfulCountWhere (fun n => ¬P n) x =
        (countPowerful x:ℝ) := by exact_mod_cast count_pred_partition P x
    change 1 - (powerfulCountWhere P x:ℝ)/(countPowerful x:ℝ) =
      (powerfulCountWhere (fun n => ¬P n) x:ℝ)/(countPowerful x:ℝ)
    field_simp [Nat.cast_ne_zero.mpr hx] <;> linarith
  have hl := model_event_le hs P Q hd (fun z n h => (hmatch z n h).mpr)
  have hu := model_event_le hs (fun n => ¬P n) (fun z => ¬Q z) hcomp
    (fun z n h => mt (hmatch z n h).mp)
  have hall := hasSum_primePatternWeight s hs
  have hsplit : (∑' z, {z : s → SquareCubeState | Q z}.indicator primePatternWeight z) +
      (∑' z, {z : s → SquareCubeState | ¬ Q z}.indicator primePatternWeight z) = 1 := by
    rw [← (hall.summable.indicator {z | Q z}).tsum_add
      (hall.summable.indicator {z | ¬Q z}), ← hall.tsum_eq]
    apply tsum_congr
    intro z
    by_cases hz : Q z <;> simp [Set.indicator, hz]
  linarith
noncomputable def modelCutoffLog (B : ℕ) (z : abundanceCutoffPrimes 0 B → SquareCubeState) : ℝ :=
  ∑ p : abundanceCutoffPrimes 0 B, Real.log (localAbundance p.val (squareCubeStateExponent (z p)))
theorem powerfulCutoffProbability_eq_model (B : ℕ) (t : ℝ) :
    powerfulCutoffProbability B t =
      ∑' z : abundanceCutoffPrimes 0 B → SquareCubeState,
        if t < modelCutoffLog B z then primePatternWeight z else 0 := by
  classical
  let s := abundanceCutoffPrimes 0 B
  have hmatch (z : s → SquareCubeState) (n : ℕ) (h : realizesPrimePattern z n) :
      commonCutoffLog B n = modelCutoffLog B z := by
    unfold commonCutoffLog modelCutoffLog
    calc
      _ = ∑ p : s, Real.log (localAbundance p.val (n.factorization p.val)) :=
        (Finset.sum_coe_sort s (fun p : ℕ => Real.log (localAbundance p (n.factorization p)))).symm
      _ = _ := Finset.sum_congr rfl (fun p _ => by rw [h p])
  have H := unbounded_prime_event_probability (s := s)
    (fun p hp => (mem_abundanceCutoffPrimes.mp hp).1)
    (fun n => t < commonCutoffLog B n) (fun z => t < modelCutoffLog B z)
    (powerfulCutoffProbability_spec B t)
    (fun z n h => iff_of_eq (congrArg (fun y : ℝ => t < y) (hmatch z n h)))
  refine H.trans (tsum_congr ?_)
  intro z
  by_cases hz : t < modelCutoffLog B z <;> simp [Set.indicator,hz]
end PowerfulDensity
end

section
namespace PowerfulDensity
namespace Histogram
open Filter Topology
noncomputable def stage {ι : Type*} (s : Finset ι) (mass weight : ι → ℕ → ℝ)
    (survival : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ g ∈ s, ∑' k : ℕ, mass g k * survival (max 0 (x - weight g k))
private theorem weighted_sum_bounds (m f : ℕ → ℝ) (hm : Summable m)
    (hm0 : ∀ k, 0 ≤ m k) (hf : ∀ k, 0 ≤ f k ∧ f k ≤ 1)
    (l u : ℝ) (h : ∀ k, l ≤ f k ∧ f k ≤ u) :
    (∑' k, m k)*l ≤ ∑' k, m k*f k ∧ (∑' k, m k*f k) ≤ (∑' k, m k)*u := by
  have hmf : Summable (fun k => m k * f k) := Summable.of_nonneg_of_le
    (fun k => mul_nonneg (hm0 k) (hf k).1)
    (fun k => by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf k).2 (hm0 k)) hm
  constructor
  · apply le_of_tendsto_of_tendsto' (hm.hasSum.tendsto_sum_nat.mul_const l)
      hmf.hasSum.tendsto_sum_nat
    intro n
    change (∑ k ∈ Finset.range n, m k)*l ≤ ∑ k ∈ Finset.range n, m k*f k
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (h k).1 (hm0 k))
  · apply le_of_tendsto_of_tendsto' hmf.hasSum.tendsto_sum_nat
      (hm.hasSum.tendsto_sum_nat.mul_const u)
    intro n
    change (∑ k ∈ Finset.range n, m k*f k) ≤ (∑ k ∈ Finset.range n, m k)*u
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (h k).2 (hm0 k))
theorem stage_le_one {ι : Type*} (s : Finset ι) (mass weight : ι → ℕ → ℝ)
    (F : ℝ → ℝ) (x : ℝ) (hm : ∀ g ∈ s, Summable (mass g))
    (hm0 : ∀ g ∈ s, ∀ k, 0 ≤ mass g k) (hF : ∀ y, 0 ≤ F y ∧ F y ≤ 1)
    (hnorm : (∑ g ∈ s, ∑' k, mass g k) = 1) : stage s mass weight F x ≤ 1 := by
  unfold stage
  rw [← hnorm]
  apply Finset.sum_le_sum
  intro g hg
  let f := fun k => F (max 0 (x - weight g k))
  have h : ∀ k, 0 ≤ f k ∧ f k ≤ 1 := fun k => hF _
  simpa only [mul_one] using (weighted_sum_bounds _ f (hm g hg) (hm0 g hg) h 0 1 h).2
theorem stage_nonneg {ι : Type*} (s : Finset ι) (mass weight : ι → ℕ → ℝ)
    (F : ℝ → ℝ) (x : ℝ) (hm0 : ∀ g ∈ s, ∀ k, 0 ≤ mass g k) (hF : ∀ y, 0 ≤ F y) :
    0 ≤ stage s mass weight F x := by
  exact Finset.sum_nonneg fun g hg => tsum_nonneg fun k => mul_nonneg (hm0 g hg k) (hF _)
theorem stage_antitone {ι : Type*} (s : Finset ι) (mass weight : ι → ℕ → ℝ)
    (F : ℝ → ℝ) (hm : ∀ g ∈ s, Summable (mass g)) (hm0 : ∀ g ∈ s, ∀ k, 0 ≤ mass g k)
    (hF : ∀ y, 0 ≤ F y ∧ F y ≤ 1) (hanti : Antitone F) : Antitone (stage s mass weight F) := by
  intro x y hxy
  apply Finset.sum_le_sum
  intro g hg
  have H (z : ℝ) : Summable (fun k => mass g k * F (max 0 (z-weight g k))) := by
    apply Summable.of_nonneg_of_le (fun k => mul_nonneg (hm0 g hg k) (hF _).1) _ (hm g hg)
    intro k
    calc
      mass g k * F (max 0 (z-weight g k)) ≤ mass g k * 1 :=
        mul_le_mul_of_nonneg_left (hF _).2 (hm0 g hg k)
      _ = mass g k := mul_one _
  apply le_of_tendsto_of_tendsto' (H y).hasSum.tendsto_sum_nat (H x).hasSum.tendsto_sum_nat
  intro n
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (hanti (max_le_max_left 0 (sub_le_sub_right hxy (weight g k)))) (hm0 g hg k)
theorem stage_of_nonpos {ι : Type*} (s : Finset ι) (mass weight : ι → ℕ → ℝ)
    (F : ℝ → ℝ) (hF : F 0 = 1) (hw : ∀ g ∈ s, ∀ k, 0 ≤ weight g k)
    (hnorm : (∑ g ∈ s, ∑' k, mass g k) = 1) {x : ℝ} (hx : x ≤ 0) :
    stage s mass weight F x = 1 := by
  unfold stage
  rw [← hnorm]
  apply Finset.sum_congr rfl
  intro g hg
  apply tsum_congr
  intro k
  rw [max_eq_left (sub_nonpos.mpr (hx.trans (hw g hg k))), hF, mul_one]
theorem outward_update {ι α : Type*} (s : Finset ι) (mass weight : ι → ℕ → ℝ)
    (F : ℝ → ℝ) (grid L U : α → ℝ) (upperIdx lowerIdx : ι → α)
    (pLo pHi wLo wHi : ι → ℝ) (xLo x xHi : ℝ)
    (hxLo : xLo ≤ x) (hxHi : x ≤ xHi) (hanti : Antitone F)
    (hF : ∀ y, 0 ≤ F y ∧ F y ≤ 1)
    (hm : ∀ g ∈ s, Summable (mass g)) (hm0 : ∀ g ∈ s, ∀ k, 0 ≤ mass g k)
    (hp : ∀ g ∈ s, 0 ≤ pLo g ∧ pLo g ≤ ∑' k, mass g k)
    (hp' : ∀ g ∈ s, (∑' k, mass g k) ≤ pHi g)
    (hw : ∀ g ∈ s, ∀ k, wLo g ≤ weight g k ∧ weight g k ≤ wHi g)
    (hgrid : ∀ g ∈ s, max 0 (xHi-wLo g) ≤ grid (upperIdx g) ∧
      grid (lowerIdx g) ≤ max 0 (xLo-wHi g))
    (hrow : ∀ g ∈ s, 0 ≤ L (upperIdx g) ∧ L (upperIdx g) ≤ F (grid (upperIdx g)) ∧
      F (grid (lowerIdx g)) ≤ U (lowerIdx g)) :
    (∑ g ∈ s, pLo g * L (upperIdx g)) ≤ stage s mass weight F x ∧
      stage s mass weight F x ≤ ∑ g ∈ s, pHi g * U (lowerIdx g) := by
  have branch (g : ι) (hg : g ∈ s) :
      pLo g * L (upperIdx g) ≤ ∑' k, mass g k * F (max 0 (x-weight g k)) ∧
        (∑' k, mass g k * F (max 0 (x-weight g k))) ≤ pHi g * U (lowerIdx g) := by
    let f := fun k => F (max 0 (x - weight g k))
    have bounds (k : ℕ) : L (upperIdx g) ≤ f k ∧ f k ≤ U (lowerIdx g) := by
      obtain ⟨hwl,hwu⟩ := hw g hg k
      constructor
      · apply (hrow g hg).2.1.trans
        apply hanti
        exact (max_le_max_left 0 (sub_le_sub hxHi hwl)).trans (hgrid g hg).1
      · apply le_trans _ (hrow g hg).2.2
        apply hanti
        exact (hgrid g hg).2.trans (max_le_max_left 0 (sub_le_sub hxLo hwu))
    have b := weighted_sum_bounds _ f (hm g hg) (hm0 g hg) (fun k => hF _) _ _ bounds
    exact ⟨(mul_le_mul_of_nonneg_right (hp g hg).2 (hrow g hg).1).trans b.1,
      b.2.trans (mul_le_mul_of_nonneg_right (hp' g hg)
        ((hF _).1.trans (hrow g hg).2.2))⟩
  exact ⟨Finset.sum_le_sum (fun g hg => (branch g hg).1),
    Finset.sum_le_sum (fun g hg => (branch g hg).2)⟩
theorem round_update (Q A B : ℕ) (hQ : 0 < Q) (v : ℝ)
    (hlo : (A : ℝ)/((Q : ℝ)*Q) ≤ v) (hhi : v ≤ (B : ℝ)/((Q : ℝ)*Q))
    (hv : v ≤ 1) :
    ((A/Q : ℕ) : ℝ)/Q ≤ v ∧ v ≤ ((min Q ((B+Q-1)/Q) : ℕ) : ℝ)/Q := by
  have hq : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hceil : B ≤ (B+Q-1)/Q*Q := by
    have hr := Nat.mod_lt (B+Q-1) hQ
    have he := Nat.mod_add_div (B+Q-1) Q
    rw [Nat.mul_comm] at he
    omega
  have hc : (B : ℝ)/Q ≤ (((B+Q-1)/Q : ℕ) : ℝ) := (div_le_iff₀ hq).mpr (by exact_mod_cast hceil)
  rw [← div_div] at hlo hhi
  constructor
  · exact (div_le_div_of_nonneg_right Nat.cast_div_le hq.le).trans hlo
  · apply (le_div_iff₀ hq).mpr
    rw [Nat.cast_min]
    apply le_min
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right hv hq.le
    · exact ((le_div_iff₀ hq).mp hhi).trans hc
theorem integer_outward_update {ι : Type*} (s : Finset ι) (mass weight : ι → ℕ → ℝ)
    (F : ℝ → ℝ) (Q : ℕ) (hQ : 0 < Q) (grid : ℕ → ℝ) (L U : ℕ → ℕ)
    (up down pLo pHi : ι → ℕ) (wLo wHi : ι → ℝ) (xLo x xHi : ℝ)
    (hxLo : xLo ≤ x) (hxHi : x ≤ xHi) (hanti : Antitone F)
    (hF : ∀ y, 0 ≤ F y ∧ F y ≤ 1)
    (hm : ∀ g ∈ s, Summable (mass g)) (hm0 : ∀ g ∈ s, ∀ k, 0 ≤ mass g k)
    (hnorm : (∑ g ∈ s, ∑' k, mass g k) = 1)
    (hp : ∀ g ∈ s, (pLo g : ℝ)/Q ≤ (∑' k, mass g k) ∧ (∑' k, mass g k) ≤ (pHi g : ℝ)/Q)
    (hw : ∀ g ∈ s, ∀ k, wLo g ≤ weight g k ∧ weight g k ≤ wHi g)
    (hgrid : ∀ g ∈ s, max 0 (xHi-wLo g) ≤ grid (up g) ∧ grid (down g) ≤ max 0 (xLo-wHi g))
    (hrow : ∀ g ∈ s, (L (up g) : ℝ)/Q ≤ F (grid (up g)) ∧ F (grid (down g)) ≤ (U (down g) : ℝ)/Q) :
    (((∑ g ∈ s, pLo g * L (up g))/Q : ℕ) : ℝ)/Q ≤ stage s mass weight F x ∧
    stage s mass weight F x ≤
      ((min Q (((∑ g ∈ s, pHi g * U (down g))+Q-1)/Q) : ℕ) : ℝ)/Q := by
  have H := outward_update s mass weight F grid (fun i => (L i : ℝ)/Q)
    (fun i => (U i : ℝ)/Q) up down (fun g => (pLo g : ℝ)/Q) (fun g => (pHi g : ℝ)/Q)
    wLo wHi xLo x xHi hxLo hxHi hanti hF hm hm0
    (fun g hg => ⟨by positivity, (hp g hg).1⟩) (fun g hg => (hp g hg).2)
    hw hgrid (fun g hg => ⟨by positivity, hrow g hg⟩)
  have hsum (a r : ι → ℕ) :
      (∑ g ∈ s, (a g : ℝ)/Q * ((r g : ℝ)/Q)) =
      ((∑ g ∈ s, a g * r g : ℕ) : ℝ)/((Q : ℝ)*Q) := by
    simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_div, div_mul_div_comm]
  apply round_update Q _ _ hQ _
  · exact (hsum pLo (fun g => L (up g))).symm.le.trans H.1
  · exact H.2.trans (hsum pHi (fun g => U (down g))).le
  · exact stage_le_one s mass weight F x hm hm0 hF hnorm
end Histogram
end PowerfulDensity
end

section
namespace PowerfulDensity
open scoped Classical
open OMA.S_oeis_a363170
noncomputable def primeLocalLog (p : ℕ) (v : SquareCubeState) : ℝ :=
  Real.log (localAbundance p (squareCubeStateExponent v))
noncomputable def primeLogScore {s : Finset ℕ} (z : s → SquareCubeState) : ℝ :=
  ∑ p : s, primeLocalLog p.val (z p)
private def reaches (closed : Bool) (x y : ℝ) : Prop :=
  if closed then x ≤ y else x < y
private noncomputable def survivalTerm (closed : Bool) {s : Finset ℕ}
    (x : ℝ) (z : s → SquareCubeState) : ℝ :=
  if reaches closed x (primeLogScore z) then primePatternWeight z else 0
noncomputable def primeSurvival (closed : Bool) (s : Finset ℕ) (x : ℝ) : ℝ :=
  ∑' z : s → SquareCubeState, survivalTerm closed x z
theorem powerfulCutoffProbability_eq_primeSurvival (B : ℕ) (x : ℝ) :
    powerfulCutoffProbability B x = primeSurvival false (abundanceCutoffPrimes 0 B) x := by
  rw [powerfulCutoffProbability_eq_model]
  apply tsum_congr
  intro z
  change (if x < modelCutoffLog B z then primePatternWeight z else 0) = _
  have H : primeLogScore z = modelCutoffLog B z := rfl
  by_cases hz : x < modelCutoffLog B z
  · simp only [survivalTerm,reaches,Bool.false_eq_true,if_false,H,if_pos hz]
  · simp only [survivalTerm,reaches,Bool.false_eq_true,if_false,H,if_neg hz]
private theorem survivalTerm_summable (closed : Bool) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p) (x : ℝ) :
    Summable (fun z : s → SquareCubeState => survivalTerm closed x z) := by
  apply ((hasSum_primePatternWeight s hs).summable.indicator
    {z : s → SquareCubeState | reaches closed x (primeLogScore z)}).congr
  intro z
  by_cases h : reaches closed x (primeLogScore z) <;> simp [Set.indicator, survivalTerm,h]
private def splitPatterns {s r : Finset ℕ} (hd : Disjoint s r) :
    (↥(s ∪ r) → SquareCubeState) ≃ (s → SquareCubeState) × (r → SquareCubeState) where
  toFun z := (fun i => z ⟨i.val,Finset.mem_union_left _ i.property⟩,
    fun i => z ⟨i.val,Finset.mem_union_right _ i.property⟩)
  invFun u i := if h : i.val ∈ s then u.1 ⟨i.val,h⟩ else
    u.2 ⟨i.val,(Finset.mem_union.mp i.property).resolve_left h⟩
  left_inv z := by
    funext i
    dsimp only
    split <;> rfl
  right_inv u := by
    apply Prod.ext
    · funext i
      simp [i.property]
    · funext i
      have h : i.val ∉ s := fun hi => Finset.disjoint_left.mp hd hi i.property
      simp [h]
private theorem prod_splitPatterns {M : Type*} [CommMonoid M] {s r : Finset ℕ}
    (hd : Disjoint s r) (f : ℕ → SquareCubeState → M)
    (z : ↥(s ∪ r) → SquareCubeState) :
    (∏ i : ↥(s ∪ r), f i.val (z i)) =
      (∏ i : s, f i.val ((splitPatterns hd z).1 i)) *
      (∏ i : r, f i.val ((splitPatterns hd z).2 i)) := by
  let v (p : ℕ) := if h : p ∈ s ∪ r then z ⟨p,h⟩ else (0,false)
  have vu (i : ↥(s ∪ r)) : v i.val = z i := by simp only [v,dif_pos i.property]
  have vs (i : s) : v i.val = (splitPatterns hd z).1 i :=
    vu ⟨i.val,Finset.mem_union_left _ i.property⟩
  have vr (i : r) : v i.val = (splitPatterns hd z).2 i :=
    vu ⟨i.val,Finset.mem_union_right _ i.property⟩
  calc
    _ = ∏ p ∈ s ∪ r, f p (v p) := by
      rw [← Finset.prod_coe_sort (s∪r) (fun p => f p (v p))]
      exact Finset.prod_congr rfl (fun i _ => congrArg (f i.val) (vu i).symm)
    _ = (∏ p ∈ s, f p (v p)) * (∏ p ∈ r, f p (v p)) := Finset.prod_union hd
    _ = _ := by
      rw [← Finset.prod_coe_sort s (fun p => f p (v p)),
        ← Finset.prod_coe_sort r (fun p => f p (v p))]
      exact congrArg₂ (· * ·)
        (Finset.prod_congr rfl (fun i _ => congrArg (f i.val) (vs i)))
        (Finset.prod_congr rfl (fun i _ => congrArg (f i.val) (vr i)))
private theorem sum_splitPatterns {M : Type*} [AddCommMonoid M] {s r : Finset ℕ}
    (hd : Disjoint s r) (f : ℕ → SquareCubeState → M)
    (z : ↥(s ∪ r) → SquareCubeState) :
    (∑ i : ↥(s ∪ r), f i.val (z i)) =
      (∑ i : s, f i.val ((splitPatterns hd z).1 i)) +
      (∑ i : r, f i.val ((splitPatterns hd z).2 i)) := by
  let v (p : ℕ) := if h : p ∈ s ∪ r then z ⟨p,h⟩ else (0,false)
  have vu (i : ↥(s ∪ r)) : v i.val = z i := by simp only [v,dif_pos i.property]
  have vs (i : s) : v i.val = (splitPatterns hd z).1 i :=
    vu ⟨i.val,Finset.mem_union_left _ i.property⟩
  have vr (i : r) : v i.val = (splitPatterns hd z).2 i :=
    vu ⟨i.val,Finset.mem_union_right _ i.property⟩
  calc
    _ = ∑ p ∈ s ∪ r, f p (v p) := by
      rw [← Finset.sum_coe_sort (s∪r) (fun p => f p (v p))]
      exact Finset.sum_congr rfl (fun i _ => congrArg (f i.val) (vu i).symm)
    _ = (∑ p ∈ s, f p (v p)) + (∑ p ∈ r, f p (v p)) := Finset.sum_union hd
    _ = _ := by
      rw [← Finset.sum_coe_sort s (fun p => f p (v p)),
        ← Finset.sum_coe_sort r (fun p => f p (v p))]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl (fun i _ => congrArg (f i.val) (vs i)))
        (Finset.sum_congr rfl (fun i _ => congrArg (f i.val) (vr i)))
theorem primeSurvival_union (closed : Bool) {s r : Finset ℕ} (hd : Disjoint s r)
    (hp : ∀ p ∈ s ∪ r, Nat.Prime p) (x : ℝ) :
    primeSurvival closed (s ∪ r) x =
      ∑' u : s → SquareCubeState,
        primePatternWeight u * primeSurvival closed r (x-primeLogScore u) := by
  let E := splitPatterns hd
  let f (uv : (s → SquareCubeState) × (r → SquareCubeState)) :=
    primePatternWeight uv.1 * survivalTerm closed (x-primeLogScore uv.1) uv.2
  have he (z : ↥(s∪r) → SquareCubeState) : f (E z) = survivalTerm closed x z := by
    have hm := prod_splitPatterns hd squareCubeStateMass z
    change primePatternWeight z = primePatternWeight (E z).1 * primePatternWeight (E z).2 at hm
    have hg := sum_splitPatterns hd primeLocalLog z
    change primeLogScore z = primeLogScore (E z).1 + primeLogScore (E z).2 at hg
    have hiff : reaches closed (x-primeLogScore (E z).1) (primeLogScore (E z).2) ↔
        reaches closed x (primeLogScore z) := by
      rw [hg]
      cases closed <;> simp only [reaches, Bool.false_eq_true,if_false,if_true] <;>
        constructor <;> intro h <;> linarith
    by_cases hx : reaches closed x (primeLogScore z) <;>
      simp [f,survivalTerm,hiff,hx,hm]
  have hc : Summable (f ∘ E) := (survivalTerm_summable closed (s∪r) hp x).congr
    (fun z => (he z).symm)
  have hf : Summable f := E.summable_iff.mp hc
  calc
    _ = ∑' z, f (E z) := tsum_congr (fun z => (he z).symm)
    _ = ∑' uv, f uv := E.tsum_eq f
    _ = ∑' u, ∑' v, f (u,v) := hf.tsum_prod
    _ = _ := by
      apply tsum_congr
      intro u
      simp only [f,primeSurvival,tsum_mul_left]
theorem primeSurvival_cut (closed : Bool) (s : Finset ℕ) (hp : ∀ p ∈ s, Nat.Prime p)
    (C : ℕ) (x : ℝ) :
    primeSurvival closed s x =
      ∑' u : ↥(s.filter (· ≤ C)) → SquareCubeState, primePatternWeight u *
        primeSurvival closed (s.filter (C < ·)) (x-primeLogScore u) := by
  let a := s.filter (· ≤ C)
  let b := s.filter (C < ·)
  have hu : a ∪ b = s := by
    ext p
    by_cases h : p ≤ C <;> simp [a,b,h, Nat.lt_of_not_ge, Nat.not_lt_of_ge]
  have hd : Disjoint a b := Finset.disjoint_left.mpr (by
    intro p ha hb
    exact (not_lt_of_ge (Finset.mem_filter.mp ha).2) (Finset.mem_filter.mp hb).2)
  have H := primeSurvival_union closed hd (fun p h => hp p (hu ▸ h)) x
  rw [hu] at H
  exact H
private def singlePattern (p : ℕ) :
    SquareCubeState ≃ (↥({p} : Finset ℕ) → SquareCubeState) where
  toFun v _ := v
  invFun z := z ⟨p,Finset.mem_singleton_self _⟩
  left_inv _ := rfl
  right_inv z := by
    funext i
    apply congrArg z
    exact Subtype.ext (Finset.mem_singleton.mp i.property).symm
private theorem mass_singlePattern (p : ℕ) (v : SquareCubeState) :
    primePatternWeight (singlePattern p v) = squareCubeStateMass p v := by
  change (∏ i : ↥({p} : Finset ℕ), squareCubeStateMass i.val v) = _
  rw [Finset.prod_coe_sort _ (fun q => squareCubeStateMass q v)]
  simp
private theorem score_singlePattern (p : ℕ) (v : SquareCubeState) :
    primeLogScore (singlePattern p v) = primeLocalLog p v := by
  change (∑ i : ↥({p} : Finset ℕ), primeLocalLog i.val v) = _
  rw [Finset.sum_coe_sort _ (fun q => primeLocalLog q v)]
  simp
theorem primeSurvival_insert (closed : Bool) {p : ℕ} {s : Finset ℕ}
    (hp : Nat.Prime p) (hs : ∀ q ∈ s, Nat.Prime q) (hps : p ∉ s) (x : ℝ) :
    primeSurvival closed (insert p s) x =
      ∑' v : SquareCubeState, squareCubeStateMass p v *
        primeSurvival closed s (x-primeLocalLog p v) := by
  have hd : Disjoint ({p} : Finset ℕ) s := Finset.disjoint_singleton_left.mpr hps
  have hpr (q : ℕ) (hq : q ∈ ({p} : Finset ℕ) ∪ s) : q.Prime := by
    rcases Finset.mem_union.mp hq with h|h
    · exact Finset.mem_singleton.mp h ▸ hp
    · exact hs q h
  let f (z : ↥({p} : Finset ℕ) → SquareCubeState) :=
    primePatternWeight z * primeSurvival closed s (x-primeLogScore z)
  have H : primeSurvival closed (insert p s) x = ∑' z, f z := by
    simpa only [Finset.singleton_union,f] using primeSurvival_union closed hd hpr x
  rw [H, ← (singlePattern p).tsum_eq f]
  apply tsum_congr
  intro v
  simp only [f,mass_singlePattern,score_singlePattern]
private theorem prime_mass_nonneg {p : ℕ} (hp : p.Prime) (v : SquareCubeState) :
    0 ≤ squareCubeStateMass p v := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp0 : (0:ℝ) < p := by linarith
  have ha : 0 ≤ 1-1/(p:ℝ) := sub_nonneg.mpr ((div_le_iff₀ hp0).mpr (by linarith))
  have hw : 0 ≤ cubeWeight p := by unfold cubeWeight; positivity
  unfold squareCubeStateMass
  split <;> positivity
private theorem prime_pattern_nonneg {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (z : s → SquareCubeState) : 0 ≤ primePatternWeight z :=
  Finset.prod_nonneg (fun i _ => prime_mass_nonneg (hs i.val i.property) (z i))
theorem primeSurvival_mem_unit (closed : Bool) (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (x : ℝ) : 0 ≤ primeSurvival closed s x ∧ primeSurvival closed s x ≤ 1 := by
  have h := hasSum_primePatternWeight s hs
  constructor
  · exact tsum_nonneg (fun z => by
      unfold survivalTerm
      split <;> first | exact prime_pattern_nonneg hs z | exact le_rfl)
  · rw [← h.tsum_eq]
    apply (survivalTerm_summable closed s hs x).tsum_le_tsum _ h.summable
    intro z
    unfold survivalTerm
    split <;> first | exact le_rfl | exact prime_pattern_nonneg hs z
theorem primeSurvival_closed_of_nonpos (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    {x : ℝ} (hx : x ≤ 0) : primeSurvival true s x = 1 := by
  rw [← (hasSum_primePatternWeight s hs).tsum_eq]
  apply tsum_congr
  intro z
  have h : 0 ≤ primeLogScore z := Finset.sum_nonneg (fun i _ =>
    Real.log_nonneg (one_le_localAbundance i.val (squareCubeStateExponent (z i))))
  simp [survivalTerm,reaches,hx.trans h]
theorem primeSurvival_closed_clamp (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (x : ℝ) :
    primeSurvival true s (max 0 x) = primeSurvival true s x := by
  rcases le_total 0 x with h|h
  · rw [max_eq_right h]
  · rw [max_eq_left h, primeSurvival_closed_of_nonpos s hs le_rfl,
      primeSurvival_closed_of_nonpos s hs h]
theorem primeSurvival_sandwich (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (x : ℝ) {η : ℝ} (hη : 0 < η) :
    primeSurvival true s (x+η) ≤ primeSurvival false s x ∧
      primeSurvival false s x ≤ primeSurvival true s x := by
  constructor
  · apply (survivalTerm_summable true s hs (x+η)).tsum_le_tsum _
      (survivalTerm_summable false s hs x)
    intro z
    by_cases h : x+η ≤ primeLogScore z
    · have h' : x < primeLogScore z := by linarith
      simp [survivalTerm,reaches,h,h']
    · by_cases h' : x < primeLogScore z <;> simp [survivalTerm,reaches,h,h',prime_pattern_nonneg hs]
  · apply (survivalTerm_summable false s hs x).tsum_le_tsum _ (survivalTerm_summable true s hs x)
    intro z
    by_cases h : x < primeLogScore z
    · simp [survivalTerm,reaches,h,h.le]
    · by_cases h' : x ≤ primeLogScore z <;> simp [survivalTerm,reaches,h,h',prime_pattern_nonneg hs]
theorem primeSurvival_insert_stage {p : ℕ} {s : Finset ℕ} (hp : Nat.Prime p)
    (hs : ∀ q ∈ s, Nat.Prime q) (hps : p ∉ s) (x : ℝ) :
    primeSurvival true (insert p s) x = Histogram.stage Finset.univ
      (fun b k => squareCubeStateMass p (k,b)) (fun b k => primeLocalLog p (k,b))
      (primeSurvival true s) x := by
  let m (v : SquareCubeState) := squareCubeStateMass p v
  let f (v : SquareCubeState) := m v * primeSurvival true s (x-primeLocalLog p v)
  have hm : Summable m := by
    have h := (singlePattern p).summable_iff.mpr
      (hasSum_primePatternWeight {p} (fun q hq => Finset.mem_singleton.mp hq ▸ hp)).summable
    exact h.congr (fun v => mass_singlePattern p v)
  have hle (v : SquareCubeState) : f v ≤ m v := calc
    _ ≤ m v * 1 := mul_le_mul_of_nonneg_left
      (primeSurvival_mem_unit true s hs (x-primeLocalLog p v)).2 (prime_mass_nonneg hp v)
    _ = _ := mul_one _
  have hf : Summable f := Summable.of_nonneg_of_le
    (fun v => mul_nonneg (prime_mass_nonneg hp v) (primeSurvival_mem_unit true s hs _).1) hle hm
  let E := Equiv.prodComm Bool ℕ
  have hg : Summable (f ∘ E) := E.summable_iff.mpr hf
  calc
    _ = ∑' v, f v := primeSurvival_insert true hp hs hps x
    _ = ∑' bk, (f ∘ E) bk := (E.tsum_eq f).symm
    _ = ∑' b, ∑' k, (f ∘ E) (b,k) := hg.tsum_prod
    _ = _ := by
      rw [tsum_fintype]
      unfold Histogram.stage
      apply Finset.sum_congr rfl
      intro b _
      apply tsum_congr
      intro k
      change m (k,b) * primeSurvival true s (x-primeLocalLog p (k,b)) = _
      rw [primeSurvival_closed_clamp s hs]
end PowerfulDensity
end

section
namespace PowerfulDensity
noncomputable def noHitWeight (H : Finset ℕ) : ℝ :=
  ∏ p ∈ H, (1-activePrimeMass p)
theorem absent_state_weight (p : ℕ) :
    squareCubeStateMass p (0,false) = 1-activePrimeMass p := by
  simp [squareCubeStateMass,activePrimeMass,div_eq_mul_inv]
theorem zero_pattern_weight (H : Finset ℕ) :
    primePatternWeight (fun _ : H => (0,false)) = noHitWeight H := by
  change (∏ i : H, squareCubeStateMass i.val (0,false)) = ∏ p ∈ H, (1-activePrimeMass p)
  rw [Finset.prod_coe_sort H (fun p => squareCubeStateMass p (0,false))]
  exact Finset.prod_congr rfl (fun p _ => absent_state_weight p)
private theorem zero_pattern_log (H : Finset ℕ) : primeLogScore (fun _ : H => (0,false)) = 0 := by
  simp [primeLogScore,primeLocalLog,squareCubeStateExponent,localAbundance]
theorem primeSurvival_guaranteed_prefix {H R : Finset ℕ} (hd : Disjoint H R)
    (hp : ∀ p ∈ H ∪ R, p.Prime) (t : ℝ)
    (hhit : ∀ p ∈ H, ∀ v : SquareCubeState, v ≠ (0,false) → t ≤ primeLocalLog p v) :
    primeSurvival true (H ∪ R) t =
      1-noHitWeight H + noHitWeight H*primeSurvival true R t := by
  classical
  let z : H → SquareCubeState := fun _ => (0,false)
  let c := primePatternWeight z*(primeSurvival true R t-1)
  have hs : ∀ p ∈ H, p.Prime := fun p h => hp p (Finset.mem_union_left _ h)
  have hr : ∀ p ∈ R, p.Prime := fun p h => hp p (Finset.mem_union_right _ h)
  have hval (u : H → SquareCubeState) (hu : u ≠ z) : t ≤ primeLogScore u := by
    have hex : ∃ i : H, u i ≠ (0,false) := by
      by_contra hn
      apply hu
      funext i
      by_contra hi
      exact hn ⟨i,hi⟩
    obtain ⟨i,hi⟩ := hex
    apply (hhit i.val i.property (u i) hi).trans
    apply Finset.single_le_sum (f := fun j : H => primeLocalLog j.val (u j)) _ (Finset.mem_univ i)
    intro j _
    exact Real.log_nonneg (one_le_localAbundance _ _)
  have hcorr : HasSum (fun u : H → SquareCubeState => if u = z then c else 0) c :=
    hasSum_ite_eq z c
  calc
    _ = ∑' u : H → SquareCubeState,
      primePatternWeight u * primeSurvival true R (t-primeLogScore u) :=
      primeSurvival_union true hd hp t
    _ = ∑' u : H → SquareCubeState, (primePatternWeight u + if u = z then c else 0) := by
      apply tsum_congr
      intro u
      by_cases hz : u = z
      · subst u
        rw [show primeLogScore z = 0 from zero_pattern_log H,sub_zero,if_pos rfl]
        dsimp [c]
        ring
      · rw [primeSurvival_closed_of_nonpos R hr (sub_nonpos.mpr (hval u hz)),if_neg hz]
        ring
    _ = 1+c := ((hasSum_primePatternWeight H hs).add hcorr).tsum_eq
    _ = _ := by
      dsimp only [c]
      rw [show primePatternWeight z = noHitWeight H from zero_pattern_weight H]
      ring
private theorem le_log_one_add_self_sq {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    u ≤ Real.log (1+u+u^2) := by
  have h := Real.sum_range_le_log_div (show 0 ≤ u/2 by positivity) (show u/2 < 1 by linarith) 1
  simp only [Finset.sum_range_one] at h
  norm_num at h
  have hd : 0 < 1-u/2 := by linarith
  have hq : (1+u/2)/(1-u/2) ≤ 1+u+u^2 := by
    apply (div_le_iff₀ hd).2
    nlinarith only [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu1)]
  have hlog := Real.log_le_log (div_pos (by linarith) hd) hq
  linarith
theorem active_log_ge_reciprocal {p : ℕ} (hp : p.Prime) (v : SquareCubeState)
    (hv : v ≠ (0,false)) : 1/(p : ℝ) ≤ primeLocalLog p v := by
  let u := (p : ℝ)⁻¹
  have hpr : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 := by
    have hpos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    simpa only [u,one_div] using ((div_le_one hpos).2 hpr : (1 : ℝ)/p ≤ 1)
  have hv2 : 2 ≤ squareCubeStateExponent v := by
    rcases v with ⟨k,b⟩
    cases b <;> simp [squareCubeStateExponent] at hv ⊢ <;> omega
  have hsum : 1+u+u^2 ≤ localAbundance p (squareCubeStateExponent v) := calc
    _ = ∑ j ∈ Finset.range 3, u^j := by norm_num [Finset.sum_range_succ]
    _ ≤ _ := by
      unfold localAbundance
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      intro j _ _
      positivity
  simpa only [u,one_div,primeLocalLog] using
    (le_log_one_add_self_sq hu hu1).trans (Real.log_le_log (by positivity) hsum)
theorem primeSurvival_prefix_of_reciprocal {H R : Finset ℕ} (hd : Disjoint H R)
    (hp : ∀ p ∈ H ∪ R, p.Prime) (t : ℝ) (hh : ∀ p ∈ H, t ≤ 1/(p : ℝ)) :
    primeSurvival true (H ∪ R) t = 1-noHitWeight H + noHitWeight H*primeSurvival true R t :=
  primeSurvival_guaranteed_prefix hd hp t (fun p h v hv =>
    (hh p h).trans (active_log_ge_reciprocal (hp p (Finset.mem_union_left _ h)) v hv))
end PowerfulDensity
end

section
namespace PowerfulDensity.Prefix
open FixedLog (Interval value)
open scoped Classical
structure Outcome where
  probability : Interval
  weight : Interval
deriving DecidableEq, Repr
structure Stage where
  prime : ℕ
  outcomes : List Outcome
deriving DecidableEq, Repr
structure Partition (Q : ℕ) (st : Stage) where
  label : SquareCubeState → Fin st.outcomes.length
  probability : ∀ i, PrimeStage.Encloses Q (st.outcomes.get i).probability
    (∑' v : {v : SquareCubeState // label v = i}, squareCubeStateMass st.prime v.val)
  weight : ∀ v, FixedLog.Encloses (st.outcomes.get (label v)).weight (primeLocalLog st.prime v)
def allPrimes (base : Finset ℕ) : List Stage → Finset ℕ
  | [] => base
  | st::ss => insert st.prime (allPrimes base ss)
inductive Valid (Q : ℕ) (base : Finset ℕ) : List Stage → Prop where
  | nil : Valid Q base []
  | cons {st ss} (hp : st.prime.Prime) (fresh : st.prime ∉ allPrimes base ss)
      (cover : Partition Q st) (tail : Valid Q base ss) : Valid Q base (st::ss)
def lower (Q k : ℕ) (row : ℕ → ℕ) : List Stage → ℕ → ℕ
  | [], y => row (Grid.upperIndex k y)
  | st::ss, y => if y = 0 then Q else
    (∑ i : Fin st.outcomes.length, (st.outcomes.get i).probability.lo *
      lower Q k row ss (y-(st.outcomes.get i).weight.lo)) / Q
def upper (Q k : ℕ) (row : ℕ → ℕ) : List Stage → ℕ → ℕ
  | [], y => row (Grid.lowerIndex k y)
  | st::ss, y => if y = 0 then Q else
    min Q (FixedLog.ceilDiv (∑ i : Fin st.outcomes.length, (st.outcomes.get i).probability.hi *
      upper Q k row ss (y-(st.outcomes.get i).weight.hi)) Q)
private theorem value_mono : Monotone value := by
  intro a b hab
  exact div_le_div_of_nonneg_right (by exact_mod_cast hab) (Nat.cast_nonneg _)
theorem value_sub (a b : ℕ) : value (a-b) = max 0 (value a-value b) := by
  by_cases h : b ≤ a
  · rw [max_eq_right (sub_nonneg.mpr (value_mono h))]
    simp [value,Nat.cast_sub h,sub_div]
  · have H := value_mono (Nat.le_of_not_ge h)
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h),max_eq_left (sub_nonpos.mpr H)]
    simp [value]
private theorem mass_nn {p : ℕ} (hp : p.Prime) (v : SquareCubeState) : 0 ≤ squareCubeStateMass p v := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp0 : (0:ℝ) < p := by linarith
  have ha : 0 ≤ 1-1/(p:ℝ) := sub_nonneg.mpr ((div_le_iff₀ hp0).mpr (by linarith))
  have hw : 0 ≤ cubeWeight p := by unfold cubeWeight; positivity
  unfold squareCubeStateMass
  split <;> positivity
theorem hasSum_stateMass {p : ℕ} (hp : p.Prime) : HasSum (squareCubeStateMass p) 1 := by
  let E : SquareCubeState ≃ (↥({p} : Finset ℕ) → SquareCubeState) :=
    { toFun := fun v _ => v
      invFun := fun z => z ⟨p,Finset.mem_singleton_self _⟩
      left_inv := fun _ => rfl
      right_inv := fun z => by
        funext i
        apply congrArg z
        exact Subtype.ext (Finset.mem_singleton.mp i.property).symm }
  have h := E.hasSum_iff.mpr
    (hasSum_primePatternWeight {p} (fun q hq => Finset.mem_singleton.mp hq ▸ hp))
  apply h.congr_fun
  intro v
  change _ = (∏ i : ↥({p} : Finset ℕ), squareCubeStateMass i.val v)
  rw [Finset.prod_coe_sort _ (fun q => squareCubeStateMass q v)]
  simp
private theorem closed_eq (s : Finset ℕ) (y : ℝ) :
    primeSurvival true s y = ∑' z, {z : s → SquareCubeState | y ≤ primeLogScore z}.indicator
      primePatternWeight z := by
  apply tsum_congr
  intro z
  rw [Set.indicator_apply]
  split_ifs with h
  · exact if_pos h
  · exact if_neg h
theorem closed_antitone {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) : Antitone (primeSurvival true s) := by
  intro x y hxy
  rw [closed_eq,closed_eq]
  have hsumm := (hasSum_primePatternWeight s hs).summable
  apply (hsumm.indicator _).tsum_le_tsum _ (hsumm.indicator _)
  intro z
  have h0 : 0 ≤ primePatternWeight z := Finset.prod_nonneg (fun i _ => mass_nn (hs i.val i.property) (z i))
  by_cases hy : y ≤ primeLogScore z
  · simp [Set.indicator,hy,hxy.trans hy]
  · by_cases hx : x ≤ primeLogScore z <;> simp [Set.indicator,hy,hx,h0]
private theorem all_prime {Q base stages} (h : Valid Q base stages) (hb : ∀ p ∈ base, Nat.Prime p) :
    ∀ p ∈ allPrimes base stages, Nat.Prime p := by
  induction h with
  | nil => exact hb
  | cons hp _ _ _ ih =>
    intro p h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact hp
    · exact ih p h
private theorem sum_scaled (Q : ℕ) {ι : Type} [Fintype ι] (a b : ι → ℕ) :
    (∑ i, (a i : ℝ)/Q*((b i : ℝ)/Q)) = ((∑ i, a i*b i : ℕ):ℝ)/((Q:ℝ)*Q) := by
  simp only [Nat.cast_sum,Nat.cast_mul,Finset.sum_div,div_mul_div_comm]
theorem conditioned_bounds {Q : ℕ} (hQ : 0 < Q) (k T : ℕ) (base : Finset ℕ)
    (hb : ∀ p ∈ base, Nat.Prime p) (L U : ℕ → ℕ)
    (hrow : ∀ a ≤ T, (L (Grid.upperIndex k a) : ℝ)/Q ≤
        primeSurvival true base (value (Grid.threshold k (Grid.upperIndex k a))) ∧
      primeSurvival true base (value (Grid.threshold k (Grid.lowerIndex k a))) ≤
        (U (Grid.lowerIndex k a) : ℝ)/Q)
    (stages : List Stage) (hv : Valid Q base stages) (l u : ℕ) (x : ℝ)
    (hl : l ≤ T) (hu : u ≤ T) (hx : value l ≤ x) (hy : x ≤ value u) :
    (lower Q k L stages u : ℝ)/Q ≤ primeSurvival true (allPrimes base stages) x ∧
      primeSurvival true (allPrimes base stages) x ≤ (upper Q k U stages l : ℝ)/Q := by
  induction hv generalizing l u x with
  | nil =>
    have hanti := closed_antitone hb
    exact ⟨((hrow u hu).1).trans (hanti (hy.trans (value_mono (Grid.enclosing_indices k u).2))),
      (hanti ((value_mono (Grid.enclosing_indices k l).1).trans hx)).trans (hrow l hl).2⟩
  | @cons st ss hp fresh cover tail ih =>
    let R := allPrimes base ss
    have hR := all_prime tail hb
    let m := squareCubeStateMass st.prime
    let F := primeSurvival true R
    let w := primeLocalLog st.prime
    let f (v : SquareCubeState) := m v * F (max 0 (x-w v))
    have hm := (hasSum_stateMass hp).summable
    have hf : Summable f := by
      apply Summable.of_nonneg_of_le (fun v => mul_nonneg (mass_nn hp v) (primeSurvival_mem_unit true R hR _).1) _ hm
      intro v
      calc
        _ ≤ m v * 1 := mul_le_mul_of_nonneg_left (primeSurvival_mem_unit true R hR _).2 (mass_nn hp v)
        _ = _ := mul_one _
    have Hlaw : (∑' v, f v) = primeSurvival true (insert st.prime R) x := by
      rw [primeSurvival_insert true hp hR fresh]
      exact tsum_congr (fun v => congrArg (fun b => m v * b) (primeSurvival_closed_clamp R hR _))
    let low (i : Fin st.outcomes.length) := lower Q k L ss (u-(st.outcomes.get i).weight.lo)
    let high (i : Fin st.outcomes.length) := upper Q k U ss (l-(st.outcomes.get i).weight.hi)
    let a (i : Fin st.outcomes.length) := (st.outcomes.get i).probability.lo
    let b (i : Fin st.outcomes.length) := (st.outcomes.get i).probability.hi
    have hbranch (i : Fin st.outcomes.length) (v : {v // cover.label v = i}) :
        (low i : ℝ)/Q ≤ F (max 0 (x-w v.val)) ∧ F (max 0 (x-w v.val)) ≤ (high i : ℝ)/Q := by
      have hw := cover.weight v.val
      rw [v.property] at hw
      apply ih (l-(st.outcomes.get i).weight.hi) (u-(st.outcomes.get i).weight.lo) _
        ((Nat.sub_le _ _).trans hl) ((Nat.sub_le _ _).trans hu)
      · rw [value_sub]
        exact max_le_max_left 0 (sub_le_sub hx hw.2)
      · rw [value_sub]
        exact max_le_max_left 0 (sub_le_sub hy hw.1)
    let V (i : Fin st.outcomes.length) := ∑' v : {v // cover.label v = i}, f v.val
    have hg (i : Fin st.outcomes.length) : (a i : ℝ)/Q*((low i : ℝ)/Q) ≤ V i ∧
        V i ≤ (b i : ℝ)/Q*((high i : ℝ)/Q) := by
      have hms := hm.subtype {v | cover.label v = i}
      have hfs := hf.subtype {v | cover.label v = i}
      obtain ⟨h1,h2⟩ := cover.probability i
      constructor
      · calc
          _ ≤ (∑' v : {v // cover.label v = i}, m v.val) * ((low i : ℝ)/Q) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = ∑' v : {v // cover.label v = i}, m v.val * ((low i : ℝ)/Q) := (tsum_mul_right).symm
          _ ≤ _ := (hms.mul_right _).tsum_le_tsum
            (fun v => mul_le_mul_of_nonneg_left (hbranch i v).1 (mass_nn hp v.val)) hfs
      · calc
          _ ≤ ∑' v : {v // cover.label v = i}, m v.val * ((high i : ℝ)/Q) := hfs.tsum_le_tsum
            (fun v => mul_le_mul_of_nonneg_left (hbranch i v).2 (mass_nn hp v.val)) (hms.mul_right _)
          _ = (∑' v : {v // cover.label v = i}, m v.val) * ((high i : ℝ)/Q) := tsum_mul_right
          _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
    have he : (∑ i, V i) = primeSurvival true (insert st.prime R) x := by
      rw [← Hlaw]
      have hs := (hf.hasSum.tsum_fiberwise cover.label).tsum_eq
      rw [tsum_fintype] at hs
      refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) hs
      let E : {v // cover.label v = i} ≃ ↥(cover.label ⁻¹' {i}) :=
        Equiv.subtypeEquivRight (fun v => by simp)
      exact E.tsum_eq (fun v => f v.val)
    have Hlo := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hg i).1)
    have Hhi := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hg i).2)
    rw [sum_scaled,he] at Hlo
    rw [sum_scaled,he] at Hhi
    have hfull := all_prime (Valid.cons hp fresh cover tail) hb
    have H := Histogram.round_update Q _ _ hQ _ Hlo Hhi (primeSurvival_mem_unit true _ hfull x).2
    constructor
    · by_cases h : u=0
      · have hx0 : x ≤ 0 := by simpa [h,value] using hy
        simp [lower,h,primeSurvival_closed_of_nonpos _ hfull hx0,Nat.cast_ne_zero.mpr hQ.ne']
      · simpa only [lower,if_neg h,allPrimes,R,low,a] using H.1
    · by_cases h : l=0
      · simpa [upper,h,Nat.cast_ne_zero.mpr hQ.ne'] using (primeSurvival_mem_unit true _ hfull x).2
      · simpa only [upper,if_neg h,FixedLog.ceilDiv,allPrimes,R,high,b] using H.2
end PowerfulDensity.Prefix
end

section
namespace PowerfulDensity
open scoped Classical
noncomputable def primeMeanCap (p : ℕ) : ℝ := activePrimeMass p/((p:ℝ)-1)
private theorem state_nonneg {p : ℕ} (hp : p.Prime) (v : SquareCubeState) :
    0 ≤ squareCubeStateMass p v := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have ha : 0 ≤ 1-1/(p:ℝ) := sub_nonneg.mpr ((div_le_iff₀ hp0).mpr (by linarith))
  have hw : 0 ≤ cubeWeight p := by unfold cubeWeight; positivity
  unfold squareCubeStateMass
  split <;> positivity
private theorem state_log_nonneg (p : ℕ) (v : SquareCubeState) : 0 ≤ primeLocalLog p v :=
  Real.log_nonneg (one_le_localAbundance _ _)
private theorem box_state_mass_le {p : ℕ} (hp : p.Prime) (A : Finset SquareCubeState) :
    (∑ v ∈ A, squareCubeStateMass p v) ≤ 1 := by
  rw [← (Prefix.hasSum_stateMass hp).tsum_eq]
  exact (Prefix.hasSum_stateMass hp).summable.sum_le_tsum _ (fun v _ => state_nonneg hp v)
theorem box_state_mean_le {p : ℕ} (hp : p.Prime) (A : Finset SquareCubeState) :
    (∑ v ∈ A, squareCubeStateMass p v*primeLocalLog p v) ≤ primeMeanCap p := by
  apply tail_local_mean_le A _ squareCubeStateExponent hp (fun v _ => state_nonneg hp v)
  let H := A.filter (fun v => squareCubeStateExponent v ≠ 0)
  have hz : (0,false) ∉ H := by simp [H,squareCubeStateExponent]
  have h := box_state_mass_le hp (insert (0,false) H)
  rw [Finset.sum_insert hz, absent_state_weight] at h
  change (∑ v ∈ H, squareCubeStateMass p v) ≤ _
  linarith
private theorem pattern_nonneg {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (z : s → SquareCubeState) :
    0 ≤ primePatternWeight z := Finset.prod_nonneg (fun p _ => state_nonneg (hs _ p.property) _)
theorem primeSurvival_le_of_boxes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (t U : ℝ)
    (hbox : ∀ A : s → Finset SquareCubeState,
      (∑ z ∈ (Fintype.piFinset A).filter (fun z => t ≤ primeLogScore z), primePatternWeight z) ≤ U) :
    primeSurvival true s t ≤ U := by
  classical
  let f := {z : s → SquareCubeState | t ≤ primeLogScore z}.indicator primePatternWeight
  have hf : Summable f := (hasSum_primePatternWeight s hs).summable.indicator _
  change (∑' z, if t ≤ primeLogScore z then primePatternWeight z else 0) ≤ _
  have he : (fun z : s → SquareCubeState => if t ≤ primeLogScore z then primePatternWeight z else 0) = f := by
    funext z
    by_cases h : t ≤ primeLogScore z <;> simp [f,h]
  rw [he]
  apply hf.tsum_le_of_sum_le
  intro T
  let A := fun i : s => T.image (fun z => z i)
  have hsub : T ⊆ Fintype.piFinset A := by
    intro z hz
    exact Fintype.mem_piFinset.mpr (fun i => Finset.mem_image.mpr ⟨z,hz,rfl⟩)
  have hfilter : T.filter (fun z => t ≤ primeLogScore z) ⊆
      (Fintype.piFinset A).filter (fun z => t ≤ primeLogScore z) := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨hsub (Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2⟩
  calc
    _ = ∑ z ∈ T.filter (fun z => t ≤ primeLogScore z), primePatternWeight z := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl (fun z _ => congrFun he.symm z)
    _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg hfilter
      (fun z _ _ => pattern_nonneg hs z)).trans (hbox A)
private theorem marginal_mean {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (A : s → Finset SquareCubeState) (i : s) :
    (∑ z ∈ Fintype.piFinset A, primePatternWeight z*primeLocalLog i.val (z i)) ≤ primeMeanCap i.val := by
  let v := fun (k : s) (a : SquareCubeState) =>
    squareCubeStateMass k.val a * (if k=i then primeLocalLog k.val a else 1)
  calc
    _ = ∑ z ∈ Fintype.piFinset A, ∏ k, v k (z k) := by
      apply Finset.sum_congr rfl
      intro z _
      simp only [v,primePatternWeight,Finset.prod_mul_distrib,Fintype.prod_ite_eq']
    _ = ∏ k, ∑ a ∈ A k, v k a := (Finset.prod_univ_sum A v).symm
    _ ≤ ∏ k, if k=i then primeMeanCap k.val else 1 := by
      apply Finset.prod_le_prod
      · intro k _
        apply Finset.sum_nonneg
        intro a _
        apply mul_nonneg (state_nonneg (hs _ k.property) _)
        split <;> first | exact state_log_nonneg _ _ | exact zero_le_one
      · intro k _
        by_cases h : k=i
        · subst k
          simpa [v] using box_state_mean_le (hs _ i.property) (A i)
        · simpa [v,h] using box_state_mass_le (hs _ k.property) (A k)
    _ = _ := Fintype.prod_ite_eq' _ _
theorem primeSurvival_markov {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {t : ℝ} (ht : 0 < t) :
    primeSurvival true s t ≤ (∑ p ∈ s, primeMeanCap p)/t := by
  apply primeSurvival_le_of_boxes hs
  intro A
  let D := Fintype.piFinset A
  let E := D.filter (fun z => t ≤ primeLogScore z)
  apply (le_div_iff₀ ht).2
  calc
    _ = ∑ z ∈ E, primePatternWeight z*t := Finset.sum_mul _ _ _
    _ ≤ ∑ z ∈ E, primePatternWeight z*primeLogScore z := by
      apply Finset.sum_le_sum
      intro z hz
      exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hz).2 (pattern_nonneg hs z)
    _ ≤ ∑ z ∈ D, primePatternWeight z*primeLogScore z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun z _ _ =>
        mul_nonneg (pattern_nonneg hs z) (Finset.sum_nonneg (fun i _ => state_log_nonneg _ _)))
    _ = ∑ i : s, ∑ z ∈ D, primePatternWeight z*primeLocalLog i.val (z i) := by
      simp only [primeLogScore,Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ i : s, primeMeanCap i.val := Finset.sum_le_sum (fun i _ => marginal_mean hs A i)
    _ = _ := Finset.sum_coe_sort s primeMeanCap
theorem primeSurvival_factorial {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {t : ℝ} (ht : 0 < t)
    (hsmall : ∀ p ∈ s, ∀ v : SquareCubeState, primeLocalLog p v ≤ t/2) :
    primeSurvival true s t ≤ 2*((∑ p ∈ s, primeMeanCap p)/t)^2 := by
  apply primeSurvival_le_of_boxes hs
  intro A
  rw [← Finset.sum_coe_sort s primeMeanCap]
  apply finite_independent_small_jump_bound (Fintype.piFinset A) (Finset.univ : Finset s)
    primePatternWeight (fun z i => primeLocalLog i.val (z i)) (fun i => primeMeanCap i.val) ht
  · exact fun z _ => pattern_nonneg hs z
  · exact fun z _ i _ => ⟨state_log_nonneg _ _,hsmall i.val i.property (z i)⟩
  · intro i _
    exact (by simpa using box_state_mean_le (hs i.val i.property) ∅)
  · intro i _ j _ hij
    exact box_pair_moment_le A (fun k => squareCubeStateMass k.val) (fun k => primeLocalLog k.val)
      (fun k => primeMeanCap k.val) (fun k => state_nonneg (hs _ k.property))
      (fun k => state_log_nonneg k.val) (fun k => box_state_mass_le (hs _ k.property) _)
      (fun k => box_state_mean_le (hs _ k.property) _) i j hij
theorem primeSurvival_far {s : Finset ℕ} {D : ℕ} (hs : ∀ p ∈ s, D < p ∧ p.Prime)
    {t : ℝ} (ht : 0 < t) (hDt : 2 ≤ (D:ℝ)*t) :
    primeSurvival true s t ≤ 2*((∑ p ∈ s, primeMeanCap p)/t)^2 := by
  apply primeSurvival_factorial (fun p hp => (hs p hp).2) ht
  intro p hp v
  have hD : (0 : ℝ) < D := by by_contra! h; nlinarith only [mul_nonpos_of_nonpos_of_nonneg h ht.le,hDt]
  have H := (tail_scaled_log_bounds (hs p hp).1 (hs p hp).2 (squareCubeStateExponent v)).2
  change (D:ℝ)*primeLocalLog p v ≤ 1 at H
  apply le_of_mul_le_mul_left (a := (D:ℝ)) _ hD
  linarith only [H,hDt]
theorem omitted_log_le_inv {D p : ℕ} (hD : 0 < D) (hpD : D < p) (hp : p.Prime)
    (v : SquareCubeState) : primeLocalLog p v ≤ 1/(D:ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hD : (0:ℝ)<D)).2
  rw [mul_comm]
  exact (tail_scaled_log_bounds hpD hp (squareCubeStateExponent v)).2
theorem primeSurvival_far_capped {s : Finset ℕ} {D : ℕ} (hs : ∀ p ∈ s, D < p ∧ p.Prime)
    {t : ℝ} (ht : 0 < t) (hDt : 2 ≤ (D:ℝ)*t) {m : ℝ}
    (hm : min 1 ((∑ p ∈ s, primeMeanCap p)/t) ≤ m) :
    primeSurvival true s t ≤ min m (2*m^2) := by
  let x := (∑ p ∈ s, primeMeanCap p)/t
  have hpr := fun p hp => (hs p hp).2
  obtain ⟨hn,hu⟩ := primeSurvival_mem_unit true s hpr t
  have hx : primeSurvival true s t ≤ x := primeSurvival_markov hpr ht
  have h0 : 0 ≤ x := hn.trans hx
  have hR : primeSurvival true s t ≤ min 1 x := le_min hu hx
  refine le_min (hR.trans hm) ?_
  by_cases h : x ≤ 1
  · have hxm : x ≤ m := (min_eq_right h).ge.trans hm
    have h2 : x^2 ≤ m^2 := pow_le_pow_left₀ h0 hxm 2
    exact (primeSurvival_far hs ht hDt).trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
  · have h1 : 1 ≤ m := (min_eq_left (le_of_not_ge h)).ge.trans hm
    have h2 := pow_le_pow_left₀ zero_le_one h1 2
    linarith
theorem primeSurvival_chernoff {s : Finset ℕ} {B : ℕ} (hB : 200 ≤ B)
    (hs : ∀ p ∈ s, B < p ∧ p.Prime) (t : ℝ) :
    primeSurvival true s t ≤ Real.exp (2-(B:ℝ)*t) := by
  have hBr : (0:ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  apply primeSurvival_le_of_boxes (fun p hp => (hs p hp).2)
  intro A
  let m := fun (i : s) => squareCubeStateMass i.val
  let x := fun (i : s) (v : SquareCubeState) => (B:ℝ)*primeLocalLog i.val v
  let μ := fun (i : s) => (B:ℝ)*primeMeanCap i.val
  have hμ : (∑ i, μ i) ≤ 15/14 := by
    simpa only [μ,← Finset.mul_sum,Finset.sum_coe_sort] using
      (tail_scaled_mean_le hB s hs primeMeanCap (fun _ _ => le_rfl))
  have hm (i : s) : (∑ v ∈ A i, m i v*x i v) ≤ μ i := by
    calc
      _ = (B:ℝ)*(∑ v ∈ A i, m i v*primeLocalLog i.val v) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        dsimp [x]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (box_state_mean_le (hs _ i.property).2 _) hBr.le
  have H := compact_box_chernoff A m x μ ((B:ℝ)*t)
    (fun i v _ => state_nonneg (hs _ i.property).2 v)
    (fun i => box_state_mass_le (hs _ i.property).2 _)
    (fun i v _ => tail_scaled_log_bounds (hs _ i.property).1 (hs _ i.property).2 (squareCubeStateExponent v))
    hm hμ
  have he (z : s → SquareCubeState) :
      ((B:ℝ)*t ≤ ∑ i, x i (z i)) ↔ t ≤ primeLogScore z := by
    simp only [x,← Finset.mul_sum,primeLogScore,mul_le_mul_iff_right₀ hBr]
  simpa only [he,m,primePatternWeight] using H
end PowerfulDensity
end

section
namespace PowerfulDensity
open scoped Classical
private theorem firstHit_mass_nonneg {p : ℕ} (hp : p.Prime) (v : SquareCubeState) :
    0 ≤ squareCubeStateMass p v := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have ha : 0 ≤ 1-1/(p:ℝ) := sub_nonneg.mpr ((div_le_iff₀ hp0).mpr (by linarith))
  have hw : 0 ≤ cubeWeight p := by unfold cubeWeight; positivity
  unfold squareCubeStateMass
  split <;> positivity
private theorem firstHit_pattern_nonneg {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (z : s → SquareCubeState) : 0 ≤ primePatternWeight z :=
  Finset.prod_nonneg (fun i _ => firstHit_mass_nonneg (hs i.val i.property) (z i))
theorem closed_survival_antitone (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Antitone (primeSurvival true s) := by
  intro x t hxt
  let f := fun (u : ℝ) (z : s → SquareCubeState) =>
    if u ≤ primeLogScore z then primePatternWeight z else 0
  have summ (u : ℝ) : Summable (f u) :=
    Summable.of_nonneg_of_le (fun z => by dsimp [f]; split <;> simp [firstHit_pattern_nonneg hs])
      (fun z => by dsimp [f]; split <;> simp [firstHit_pattern_nonneg hs])
      (hasSum_primePatternWeight s hs).summable
  change (∑' z, f t z) ≤ ∑' z, f x z
  apply (summ t).tsum_le_tsum _ (summ x)
  intro z
  by_cases ht : t ≤ primeLogScore z
  · simp [f,ht,hxt.trans ht]
  · by_cases hx : x ≤ primeLogScore z <;> simp [f,ht,hx,firstHit_pattern_nonneg hs]
private theorem summable_conditioned_survival {s R : Finset ℕ}
    (hs : ∀ p ∈ s, Nat.Prime p) (hr : ∀ p ∈ R, Nat.Prime p)
    (t : ℝ) : Summable (fun z : s → SquareCubeState =>
      primePatternWeight z * primeSurvival true R (t-primeLogScore z)) := by
  apply Summable.of_nonneg_of_le _ _ (hasSum_primePatternWeight s hs).summable
  · intro z
    exact mul_nonneg (firstHit_pattern_nonneg hs z) (primeSurvival_mem_unit true R hr _).1
  · intro z
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (primeSurvival_mem_unit true R hr (t-primeLogScore z)).2 (firstHit_pattern_nonneg hs z)
theorem closed_survival_subset {s S : Finset ℕ} (hsub : s ⊆ S) (hS : ∀ p ∈ S, p.Prime)
    (t : ℝ) : primeSurvival true s t ≤ primeSurvival true S t := by
  classical
  let d := S \ s
  have hds : Disjoint d s := Finset.sdiff_disjoint
  have hd : ∀ p ∈ d, p.Prime := fun p hp => hS p (Finset.mem_sdiff.mp hp).1
  have hs : ∀ p ∈ s, p.Prime := fun p hp => hS p (hsub hp)
  have hu : d ∪ s = S := Finset.sdiff_union_of_subset hsub
  let v := primeSurvival true s t
  have hbase := (hasSum_primePatternWeight d hd).mul_right v
  calc
    _ = ∑' z : d → SquareCubeState, primePatternWeight z * v := by
      simpa [v] using hbase.tsum_eq.symm
    _ ≤ ∑' z : d → SquareCubeState, primePatternWeight z * primeSurvival true s (t-primeLogScore z) := by
      apply hbase.summable.tsum_le_tsum _ (summable_conditioned_survival hd hs t)
      intro z
      have hz : 0 ≤ primeLogScore z := Finset.sum_nonneg (fun i _ =>
        Real.log_nonneg (one_le_localAbundance _ _))
      exact mul_le_mul_of_nonneg_left (closed_survival_antitone s hs (sub_le_self t hz))
        (firstHit_pattern_nonneg hd z)
    _ = primeSurvival true (d ∪ s) t := (primeSurvival_union true hds (by simpa [hu] using hS) t).symm
    _ = _ := by rw [hu]
private theorem firstHit_single_hasSum {p : ℕ} (hp : p.Prime) :
    HasSum (fun v => squareCubeStateMass p v) 1 := by
  let F := ({p} : Finset ℕ)
  let E : SquareCubeState ≃ (F → SquareCubeState) :=
    { toFun := fun v _ => v
      invFun := fun z => z ⟨p,Finset.mem_singleton_self _⟩
      left_inv := fun _ => rfl
      right_inv := by
        intro z
        funext i
        apply congrArg z
        exact Subtype.ext (Finset.mem_singleton.mp i.property).symm }
  have h := E.hasSum_iff.mpr (hasSum_primePatternWeight F (fun q hq => Finset.mem_singleton.mp hq ▸ hp))
  apply h.congr_fun
  intro v
  symm
  change (∏ i : F, squareCubeStateMass i.val v) = _
  rw [Finset.prod_coe_sort _ (fun q => squareCubeStateMass q v)]
  simp [F]
theorem firstHit_insert {p : ℕ} {s : Finset ℕ} (hp : p.Prime)
    (hs : ∀ q ∈ s, q.Prime) (hps : p ∉ s) (t L C : ℝ)
    (hjump : ∀ v : SquareCubeState, v ≠ (0,false) → primeLocalLog p v ≤ L)
    (hrest : primeSurvival true s (t-L) ≤ C) :
    primeSurvival true (insert p s) t ≤ primeSurvival true s t + activePrimeMass p*C := by
  classical
  let m := squareCubeStateMass p
  let z : SquareCubeState := (0,false)
  let V := primeSurvival true s t
  let k := m z*(V-C)
  have hmass : HasSum m 1 := firstHit_single_hasSum hp
  have hcorr : HasSum (fun v : SquareCubeState => if v=z then k else 0) k := hasSum_ite_eq z k
  have U := (hmass.mul_right C).add hcorr
  have hsum : Summable (fun v => m v*primeSurvival true s (t-primeLocalLog p v)) := by
    apply Summable.of_nonneg_of_le _ _ hmass.summable
    · intro v
      exact mul_nonneg (firstHit_mass_nonneg hp v) (primeSurvival_mem_unit true s hs _).1
    · intro v
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (primeSurvival_mem_unit true s hs (t-primeLocalLog p v)).2 (firstHit_mass_nonneg hp v)
  rw [primeSurvival_insert true hp hs hps t]
  calc
    _ ≤ ∑' v : SquareCubeState, (m v*C + if v=z then k else 0) := by
      apply hsum.tsum_le_tsum _ U.summable
      intro v
      by_cases hz : v=z
      · subst v
        have h0 : primeLocalLog p z = 0 := by
          simp [primeLocalLog,z,squareCubeStateExponent,localAbundance]
        rw [h0,sub_zero,if_pos rfl]
        change m z*V ≤ m z*C+m z*(V-C)
        exact le_of_eq (by ring)
      · rw [if_neg hz,add_zero]
        exact mul_le_mul_of_nonneg_left
          ((closed_survival_antitone s hs (by linarith [hjump v hz])).trans hrest)
          (firstHit_mass_nonneg hp v)
    _ = 1*C+k := U.tsum_eq
    _ ≤ _ := by
      have hmz : m z = 1-activePrimeMass p := absent_state_weight p
      have hv : 0 ≤ V := (primeSurvival_mem_unit true s hs t).1
      have hq : 0 ≤ activePrimeMass p := by rw [activePrimeMass_eq hp]; positivity
      change 1*C+m z*(V-C) ≤ V+activePrimeMass p*C
      rw [hmz]
      nlinarith only [mul_nonneg hq hv]
theorem firstHit_block {B R : Finset ℕ} (hd : Disjoint B R)
    (hp : ∀ p ∈ B ∪ R, p.Prime) (t L C : ℝ)
    (hjump : ∀ p ∈ B, ∀ v : SquareCubeState, v ≠ (0,false) → primeLocalLog p v ≤ L)
    (hrest : primeSurvival true (B ∪ R) (t-L) ≤ C) :
    primeSurvival true (B ∪ R) t ≤ primeSurvival true R t + (∑ p ∈ B, activePrimeMass p)*C := by
  classical
  have aux (T : Finset ℕ) (hT : T ⊆ B) :
      primeSurvival true (T ∪ R) t ≤ primeSurvival true R t + (∑ p ∈ T, activePrimeMass p)*C := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T hpT ih =>
      have hb : p ∈ B := hT (Finset.mem_insert_self _ _)
      have ht : T ⊆ B := fun q hq => hT (Finset.mem_insert_of_mem hq)
      have hsub : T ∪ R ⊆ B ∪ R := Finset.union_subset_union_left ht
      have hr : p ∉ R := fun h => Finset.disjoint_left.mp hd hb h
      have H := firstHit_insert (hp p (Finset.mem_union_left _ hb))
        (fun q hq => hp q (hsub hq)) (by simpa [hpT,hr] : p ∉ T ∪ R) t L C
        (hjump p hb) ((closed_survival_subset hsub hp (t-L)).trans hrest)
      rw [Finset.insert_union, Finset.sum_insert hpT]
      linarith only [H,ih ht]
  exact aux B (by intro p hp; exact hp)
theorem firstHit_blocks (n : ℕ) (S B : ℕ → Finset ℕ) (t : ℝ) (L C : ℕ → ℝ)
    (q : ℕ → ℝ) (far : ℝ)
    (hchain : ∀ i < n, S i = B i ∪ S (i+1))
    (hdisj : ∀ i < n, Disjoint (B i) (S (i+1)))
    (hp : ∀ i < n, ∀ p ∈ S i, p.Prime)
    (hjump : ∀ i < n, ∀ p ∈ B i, ∀ v : SquareCubeState, v ≠ (0,false) → primeLocalLog p v ≤ L i)
    (hrest : ∀ i < n, primeSurvival true (S i) (t-L i) ≤ C i)
    (hq : ∀ i < n, ∀ p ∈ B i, activePrimeMass p ≤ q p)
    (hfar : primeSurvival true (S n) t ≤ far) :
    primeSurvival true (S 0) t ≤ far + ∑ i ∈ Finset.range n, (∑ p ∈ B i, q p)*C i := by
  have hstep (i : ℕ) (hi : i < n) :
      primeSurvival true (S i) t ≤ primeSurvival true (S (i+1)) t + (∑ p ∈ B i, q p)*C i := by
    have hpr : ∀ p ∈ B i ∪ S (i+1), Nat.Prime p := by rw [← hchain i hi]; exact hp i hi
    have hr : primeSurvival true (B i ∪ S (i+1)) (t-L i) ≤ C i := by
      rw [← hchain i hi]; exact hrest i hi
    have hC := (primeSurvival_mem_unit true (S i) (hp i hi) (t-L i)).1.trans (hrest i hi)
    rw [hchain i hi]
    apply (firstHit_block (hdisj i hi) hpr t (L i) (C i) (hjump i hi) hr).trans
    linarith only [mul_le_mul_of_nonneg_right (Finset.sum_le_sum (hq i hi)) hC]
  have hcum (k : ℕ) (hk : k ≤ n) :
      primeSurvival true (S 0) t ≤ primeSurvival true (S k) t +
        ∑ i ∈ Finset.range k, (∑ p ∈ B i, q p)*C i := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hprev := ih (by omega)
      have hnext := hstep k (by omega)
      rw [Finset.sum_range_succ]
      linarith only [hprev,hnext]
  exact (hcum n le_rfl).trans (by linarith only [hfar])
end PowerfulDensity
end

section
namespace PowerfulDensity.SeedRow
open FixedLog (Interval ceilDiv)
open Filter Topology
abbrev Q : ℕ := 1099511627776
theorem scale_eq_pow : Q = 2^40 := by decide
noncomputable def prob (a : ℕ) : ℝ := (a:ℝ)/Q
private theorem qpos : 0 < Q := by decide
theorem prob_one : prob Q = 1 := by norm_num [prob,Q]
theorem prob_add (a b : ℕ) : prob (a+b) = prob a + prob b := by
  simp only [prob,Nat.cast_add,add_div]
theorem prob_min (a b : ℕ) : prob (min a b) = min (prob a) (prob b) := by
  have mono : Monotone prob := fun _ _ h =>
    div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg Q)
  rcases le_total a b with h|h
  · rw [min_eq_left h,min_eq_left (mono h)]
  · rw [min_eq_right h,min_eq_right (mono h)]
theorem mul_round (a b : ℕ) : prob a * prob b ≤ prob (ceilDiv (a*b) Q) :=
  (PrimeStage.product_sound qpos (a := ⟨a,a⟩) (b := ⟨b,b⟩)
    (x := prob a) (y := prob b) ⟨le_rfl,le_rfl⟩ ⟨le_rfl,le_rfl⟩).2
def rest (far : ℕ) (contrib : ℕ → ℕ) : ℕ → ℕ
  | 0 => far
  | n+1 => min Q (rest far contrib n + contrib n)
private theorem rest_eq (far : ℕ) (c : ℕ → ℕ) (hf : far ≤ Q) (n : ℕ) :
    rest far c n = min Q (far + ∑ i ∈ Finset.range n, c i) := by
  induction n with
  | zero => simp [rest,hf]
  | succ n ih =>
    rw [rest,ih,Finset.sum_range_succ]
    omega
theorem rest_sound (n : ℕ) (S A : ℕ → Finset ℕ) (t : ℝ) (L : ℕ → ℝ)
    (a b : ℕ → ℕ) (far : ℕ) (hf : far ≤ Q)
    (hp : ∀ i ≤ n, ∀ p ∈ S i, p.Prime)
    (hchain : ∀ i < n, S i = A i ∪ S (i+1))
    (hd : ∀ i < n, Disjoint (A i) (S (i+1)))
    (hj : ∀ i < n, ∀ p ∈ A i, ∀ v : SquareCubeState, v ≠ (0,false) → primeLocalLog p v ≤ L i)
    (hr : ∀ i < n, primeSurvival true (S i) (t-L i) ≤ prob (b i))
    (ha : ∀ i < n, (∑ p ∈ A i, activePrimeMass p) ≤ prob (a i))
    (hfar : primeSurvival true (S n) t ≤ prob far) :
    primeSurvival true (S 0) t ≤ prob (rest far (fun i => ceilDiv (a i*b i) Q) n) := by
  let c := fun i => ceilDiv (a i*b i) Q
  have H := firstHit_blocks n S A t L (fun i => prob (b i)) activePrimeMass (prob far)
    hchain hd (fun i hi => hp i hi.le) hj hr (fun _ _ _ _ => le_rfl) hfar
  have terms := Finset.sum_le_sum (s := Finset.range n) (fun i hi =>
    (mul_le_mul_of_nonneg_right (ha i (Finset.mem_range.mp hi))
      (show 0 ≤ prob (b i) by unfold prob; positivity)).trans (mul_round (a i) (b i)))
  have add : prob far + (∑ i ∈ Finset.range n, prob (c i)) = prob (far+∑ i ∈ Finset.range n, c i) := by
    simp only [prob, Nat.cast_add,Nat.cast_sum,add_div,Finset.sum_div]
  rw [rest_eq _ _ hf,prob_min,prob_one]
  exact le_min (primeSurvival_mem_unit true _ (hp 0 (Nat.zero_le _)) _).2
    ((H.trans (add_le_add_right terms _)).trans add.le)
def chernoff (z : ℕ) : ℕ := if z ≤ 3 then Q else if 60 ≤ z then 1 else ceilDiv Q (2^(z-3))
theorem chernoff_sound {u v : ℝ} {z : ℕ} (hzu : (z:ℝ) ≤ u) (hv : v ≤ 1)
    (h : v ≤ Real.exp (2-u)) : v ≤ prob (chernoff z) := by
  by_cases hz : z ≤ 3
  · simpa only [chernoff,if_pos hz,prob_one] using hv
  by_cases h60 : 60 ≤ z
  · have H : (Q:ℝ) ≤ (2:ℝ)^(z-3) := by
      calc
        (Q:ℝ) = (2:ℝ)^40 := by norm_num [Q]
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    have hcap : 1/(2:ℝ)^(z-3) ≤ prob 1 := by
      simpa only [prob,Nat.cast_one] using
        one_div_le_one_div_of_le (by norm_num [Q] : (0:ℝ) < Q) H
    simpa only [chernoff,if_neg hz,if_pos h60] using
      (h.trans (compact_chernoff_dyadic hzu (by omega))).trans hcap
  have H := (PrimeStage.timesRatio_sound (PrimeStage.unit_sound qpos) 1 (2^(z-3))
    (pow_pos (by decide) _)).2
  have hd : 1/(2:ℝ)^(z-3) ≤ prob (ceilDiv Q (2^(z-3))) := by
    simpa only [PrimeStage.timesRatio,PrimeStage.unitBox,Nat.mul_one,prob,Nat.cast_one,
      Nat.cast_pow,Nat.cast_ofNat,one_mul] using H
  simpa only [chernoff,if_neg hz,if_neg h60] using
    (h.trans (compact_chernoff_dyadic hzu (by omega))).trans hd
def farBound (small : Bool) (m : ℕ) : ℕ :=
  if small then min m (ceilDiv (2*m*m) Q) else m
theorem farBound_sound {v : ℝ} (small : Bool) (m : ℕ) (hm : v ≤ prob m)
    (h2 : small = true → v ≤ 2*(prob m)^2) : v ≤ prob (farBound small m) := by
  cases small with
  | false => exact hm
  | true =>
    rw [farBound,if_pos rfl,prob_min]
    refine le_min hm ((h2 rfl).trans ?_)
    have he : 2*(prob m)^2 = prob (2*m)*prob m := by
      simp only [prob,Nat.cast_mul,Nat.cast_ofNat]; ring
    rw [he]
    exact mul_round _ _
theorem far_quadratic_of_boxes {Ω ι : Type*} [DecidableEq ι] (D : ℕ → Finset Ω)
    (s : Finset ι) (mass : Ω → ℝ) (y : Ω → ι → ℝ) (μ : ι → ℝ)
    {t v : ℝ} (ht : 0 < t) (m : ℕ)
    (hlim : Filter.Tendsto (fun N => ∑ a ∈ (D N).filter (fun a => t ≤ ∑ i ∈ s, y a i), mass a)
      Filter.atTop (nhds v))
    (hm : ∀ N, ∀ a ∈ D N, 0 ≤ mass a)
    (hy : ∀ N, ∀ a ∈ D N, ∀ i ∈ s, 0 ≤ y a i ∧ y a i ≤ t/2)
    (hμ : ∀ i ∈ s, 0 ≤ μ i)
    (hpair : ∀ N, ∀ i ∈ s, ∀ j ∈ s, j ≠ i →
      (∑ a ∈ D N, mass a*(y a i*y a j)) ≤ μ i*μ j)
    (hmean : (∑ i ∈ s, μ i)/t ≤ prob m) : v ≤ 2*(prob m)^2 := by
  apply le_of_tendsto_of_tendsto' hlim tendsto_const_nhds
  intro N
  apply (finite_independent_small_jump_bound (D N) s mass y μ ht (hm N) (hy N) hμ (hpair N)).trans
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg hμ) ht.le) hmean 2) (by norm_num)
def markov (B mean x : ℕ) : ℕ :=
  if x = 0 ∨ Q*B*x ≤ mean*FixedLog.scale then Q else ceilDiv (mean*FixedLog.scale) (B*x)
theorem markov_sound (B mean x : ℕ) (hB : 0 < B) {v : ℝ} (hv : v ≤ 1)
    (h : 0 < x → v ≤ ((mean:ℝ)/((Q:ℝ)*B))/FixedLog.value x) :
    v ≤ prob (markov B mean x) := by
  unfold markov
  split
  · rwa [prob_one]
  · rename_i htest
    have hx : 0 < x := by by_contra! hbad; exact htest (Or.inl (by omega))
    have H := (PrimeStage.timesRatio_sound (a := (⟨mean,mean⟩ : Interval)) (x := prob mean)
      (Q := Q) ⟨le_rfl,le_rfl⟩ FixedLog.scale (B*x) (Nat.mul_pos hB hx)).2
    apply (h hx).trans
    apply le_trans _ H
    simp only [prob,FixedLog.value,Nat.cast_mul]
    apply le_of_eq
    have hs : (FixedLog.scale:ℝ) ≠ 0 := by norm_num [FixedLog.scale]
    field_simp [hs, Nat.cast_ne_zero.mpr hB.ne', Nat.cast_ne_zero.mpr hx.ne']
def row (nohit : Interval) (conditional ch : ℕ) : Interval :=
  ⟨Q-nohit.hi, min ch (Q-nohit.lo + ceilDiv (nohit.lo*conditional) Q)⟩
theorem zero_row (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    PrimeStage.Encloses Q (PrimeStage.unitBox Q) (primeSurvival true P 0) := by
  rw [primeSurvival_closed_of_nonpos P hp (by rfl : (0:ℝ) ≤ 0)]
  exact PrimeStage.unit_sound qpos
theorem row_arithmetic (nohit : Interval) (c ch : ℕ) {w r v : ℝ}
    (hw : PrimeStage.Encloses Q nohit w) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hr : r ≤ prob c) (hv0 : 0 ≤ v) (hv : v = 1-w+w*r) (hc : v ≤ prob ch) :
    PrimeStage.Encloses Q (row nohit c ch) v := by
  have q : (0:ℝ) < Q := by exact_mod_cast qpos
  have l0 : 0 ≤ prob nohit.lo := by unfold prob; positivity
  have wl : prob nohit.lo ≤ w := hw.1
  have wh : w ≤ prob nohit.hi := hw.2
  have w0 := l0.trans wl
  have subeq (a : ℕ) (ha : a ≤ Q) : prob (Q-a) = 1-prob a := by
    simp only [prob,Nat.cast_sub ha,sub_div,div_self q.ne']
  have suble (a : ℕ) : 1-prob a ≤ prob (Q-a) := by
    by_cases ha : a ≤ Q
    · rw [subeq a ha]
    · have hq : prob Q ≤ prob a := div_le_div_of_nonneg_right (by exact_mod_cast (by omega : Q ≤ a)) q.le
      rw [prob_one] at hq
      have hz : 0 ≤ prob (Q-a) := by unfold prob; positivity
      linarith
  constructor
  · change prob (Q-nohit.hi) ≤ v
    by_cases ha : nohit.hi ≤ Q
    · rw [subeq _ ha]; nlinarith only [hv,wh,mul_nonneg w0 hr0]
    · simpa only [Nat.sub_eq_zero_of_le (by omega : Q ≤ nohit.hi),prob,Nat.cast_zero,zero_div] using hv0
  · change v ≤ prob (min ch (Q-nohit.lo + ceilDiv (nohit.lo*c) Q))
    rw [prob_min,prob_add]
    refine le_min hc ?_
    have h := mul_nonneg (sub_nonneg.mpr wl) (sub_nonneg.mpr hr1)
    have h' := mul_le_mul_of_nonneg_left hr l0
    nlinarith only [hv,h,h',suble nohit.lo,mul_round nohit.lo c]
theorem seed_row_finite (B T x : ℕ) (ps : List ℕ) (hs : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (j : ℕ) (hj : j < (Seed.prefixes Q ps).length) (R : Finset ℕ)
    (hcover : (Finset.Ioc B T).filter Nat.Prime = (ps.take j).toFinset ∪ R)
    (hdis : Disjoint (ps.take j).toFinset R)
    (hhit : ∀ p ∈ (ps.take j).toFinset, FixedLog.value x ≤ 1/(p:ℝ))
    (markov blockRest : ℕ)
    (hm : primeSurvival true R (FixedLog.value x) ≤ prob markov)
    (hr : primeSurvival true R (FixedLog.value x) ≤ prob blockRest)
    (hch : primeSurvival true ((Finset.Ioc B T).filter Nat.Prime) (FixedLog.value x) ≤
      Real.exp (2 - (B:ℝ)*FixedLog.value x)) :
    PrimeStage.Encloses Q
      (row (Seed.prefixes Q ps)[j].nohit (min markov blockRest) (chernoff (B*x/FixedLog.scale)))
      (primeSurvival true ((Finset.Ioc B T).filter Nat.Prime) (FixedLog.value x)) := by
  let H := (ps.take j).toFinset
  have hp : ∀ p ∈ H ∪ R, p.Prime := by
    change ∀ p ∈ (ps.take j).toFinset ∪ R, p.Prime
    rw [← hcover]
    exact fun _ h => (Finset.mem_filter.mp h).2
  have hR : ∀ p ∈ R, p.Prime := fun p h => hp p (Finset.mem_union_right _ h)
  have hw := (Seed.prefix_spec qpos ps hs j hj).1
  have hw' : PrimeStage.Encloses Q (Seed.prefixes Q ps)[j].nohit (noHitWeight H) := by
    simpa only [noHitWeight,H,List.prod_toFinset _ (List.Nodup.sublist (List.take_sublist j ps) hnd)] using hw
  have hz : ((B*x/FixedLog.scale:ℕ):ℝ) ≤ (B:ℝ)*FixedLog.value x := by
    calc
      _ ≤ ((B*x:ℕ):ℝ)/FixedLog.scale := Nat.cast_div_le
      _ = _ := by simp only [FixedLog.value,Nat.cast_mul,mul_div_assoc]
  have hV := primeSurvival_mem_unit true (H∪R) hp (FixedLog.value x)
  have hrv := primeSurvival_mem_unit true R hR (FixedLog.value x)
  rw [hcover] at hch ⊢
  apply row_arithmetic _ _ _ hw' hrv.1 hrv.2
  · rw [prob_min]; exact le_min hm hr
  · exact hV.1
  · exact primeSurvival_prefix_of_reciprocal hdis hp _ hhit
  · exact chernoff_sound hz hV.2 hch
end PowerfulDensity.SeedRow
end

section
namespace PowerfulDensity.BandSeed
open FixedLog (value)
open SeedRow (prob)
def tailSet (a T : ℕ) : Finset ℕ := (Finset.Ioc a T).filter Nat.Prime
@[simp] theorem mem_tailSet {a T p : ℕ} : p ∈ tailSet a T ↔ a < p ∧ p ≤ T ∧ p.Prime := by
  simp [tailSet,and_assoc]
structure BoundSpec (T : ℕ) (a : Boundary) : Prop where
  lower : 800 ≤ a.edge
  upper : a.edge ≤ T
  mean : (∑ p ∈ tailSet a.edge T, primeMeanCap p) ≤ (a.mean:ℝ) / ((q:ℝ)*800)
  absent : PrimeStage.Encloses q ⟨a.absentLo,a.absentHi⟩ (noHitWeight (tailSet 800 a.edge))
inductive BoundChain (T : ℕ) : Boundary → List Boundary → Prop
  | nil {a} : BoundSpec T a → BoundChain T a []
  | cons {a b bs} : BoundSpec T a → a.edge ≤ b.edge →
      (∑ p ∈ tailSet a.edge b.edge, activePrimeMass p) ≤ prob (b.totalHit-a.totalHit) →
      BoundChain T b bs → BoundChain T a (b::bs)
theorem BoundChain.head {T a bs} (h : BoundChain T a bs) : BoundSpec T a := by
  cases h <;> assumption
theorem split_set {a b T : ℕ} (hab : a ≤ b) (hbT : b ≤ T) :
    tailSet a T = tailSet a b ∪ tailSet b T := by
  ext p
  simp only [mem_tailSet,Finset.mem_union]
  constructor
  · rintro ⟨h₁,h₂,hp⟩
    by_cases h : p ≤ b
    · exact Or.inl ⟨h₁,h,hp⟩
    · exact Or.inr ⟨by omega,h₂,hp⟩
  · rintro (⟨h₁,h₂,hp⟩ | ⟨h₁,h₂,hp⟩)
    · exact ⟨h₁,h₂.trans hbT,hp⟩
    · exact ⟨hab.trans_lt h₁,h₂,hp⟩
theorem split_disj (a b T : ℕ) : Disjoint (tailSet a b) (tailSet b T) := by
  apply Finset.disjoint_left.mpr
  intro p h₁ h₂
  exact (not_lt_of_ge (mem_tailSet.mp h₁).2.1) (mem_tailSet.mp h₂).1
end PowerfulDensity.BandSeed
end

section
namespace PowerfulDensity.BandSeed
def chainOK (w : ℕ) (a : Boundary) : List Boundary → Bool
  | [] => a.edge == 110000 && a.mean == 2139801079
  | b::bs => decide (b.edge ≤ 110000) && bandTransition w a b && chainOK w b bs
end PowerfulDensity.BandSeed
end

section
namespace PowerfulDensity
private def wheel30Residues : Finset ℕ := (Finset.range 30).filter (fun r => r.Coprime 30)
private theorem wheel30_card : wheel30Residues.card = 8 := by decide
private theorem wheel30_residue {p : ℕ} (hp : p.Coprime 30) : p%30 ∈ wheel30Residues := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
  change (p%30).gcd 30 = 1
  rw [← Nat.gcd_rec, Nat.gcd_comm]
  exact hp
private theorem wheel30_local {p : ℕ} (hp : 60 ≤ p) :
    1 / ((p:ℝ)*((p:ℝ)-1)) ≤ (1/900 : ℝ) *
      (1 / (((p/30:ℕ):ℝ)*(((p/30:ℕ):ℝ)-1))) := by
  let j := p/30
  have hj : 2 ≤ j := by dsimp [j]; omega
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have h1 : (30 : ℝ)*j ≤ p := by
    exact_mod_cast (by simpa [j,Nat.mul_comm] using Nat.div_mul_le_self p 30 : 30*j ≤ p)
  have h2 : 30*((j:ℝ)-1) ≤ (p:ℝ)-1 := by linarith
  have hden : (0:ℝ) < (30*j)*(30*((j:ℝ)-1)) := by
    have : 0 < (j:ℝ)-1 := by linarith
    positivity
  calc
    _ ≤ 1/((30*j)*(30*((j:ℝ)-1))) :=
      one_div_le_one_div_of_le hden (mul_le_mul h1 h2 (by linarith) (by positivity))
    _ = _ := by
      change 1/((30*j)*(30*((j:ℝ)-1))) = (1/900 : ℝ)*(1/((j:ℝ)*(j-1)))
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
theorem wheel30_reciprocal_kernel {C : ℕ} (hC : 60 ≤ C) (s : Finset ℕ)
    (hs : ∀ p ∈ s, C < p ∧ p.Coprime 30) :
    (∑ p ∈ s, 1/((p:ℝ)*((p:ℝ)-1))) ≤ 8/(900 * ((C/30-1:ℕ):ℝ)) := by
  classical
  let k := fun j : ℕ => (1 : ℝ)/((j:ℝ)*((j:ℝ)-1))
  let code := fun p : ℕ => (p/30,p%30)
  let b := C/30-1
  let I := Finset.Ioc b (s.sup (fun p => p/30))
  have hb : 0 < b := by dsimp [b]; omega
  have inj : Function.Injective code := by
    intro x y h
    have hq : x/30=y/30 := congrArg Prod.fst h
    have hr : x%30=y%30 := congrArg Prod.snd h
    omega
  have hsub : s.image code ⊆ I ×ˢ wheel30Residues := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hlt,hcop⟩ := hs p hp
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_Ioc.mpr ⟨?_,Finset.le_sup (f := fun p => p/30) hp⟩,wheel30_residue hcop⟩
    change C/30-1 < p/30
    omega
  calc
    _ ≤ ∑ p ∈ s, (1/900 : ℝ)*k (code p).1 :=
      Finset.sum_le_sum (fun p hp => wheel30_local (hC.trans (hs p hp).1.le))
    _ = ∑ z ∈ s.image code, (1/900 : ℝ)*k z.1 := by
      rw [Finset.sum_image (fun x _ y _ h => inj h)]
    _ ≤ ∑ z ∈ I ×ˢ wheel30Residues, (1/900 : ℝ)*k z.1 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro z hz _
      have hj := (Finset.mem_Ioc.mp (Finset.mem_product.mp hz).1).1
      have hj1 : (1 : ℝ) < z.1 := by exact_mod_cast (show 1 < z.1 by omega)
      have hden : 0 ≤ (z.1:ℝ)-1 := by linarith
      dsimp [k]
      positivity
    _ = (8/900 : ℝ)*(∑ j ∈ I, k j) := by
      rw [Finset.sum_product,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp [wheel30_card]
      ring
    _ ≤ (8/900 : ℝ) * (1/(b:ℝ)) := mul_le_mul_of_nonneg_left
      (tail_reciprocal_kernel b _ hb) (by norm_num)
    _ = _ := by
      change (8/900 : ℝ)*(1/(b:ℝ)) = 8/(900*(b:ℝ))
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
theorem wheel30_tail_mean_le {C : ℕ} (hC : 60 ≤ C) (s : Finset ℕ)
    (hs : ∀ p ∈ s, C < p ∧ p.Prime) (μ : ℕ → ℝ)
    (hμ : ∀ p ∈ s, μ p ≤ activePrimeMass p/((p:ℝ)-1)) :
    (∑ p ∈ s, μ p) ≤ (1+1/Real.sqrt (C:ℝ))*(8/(900*((C/30-1:ℕ):ℝ))) := by
  let c := 1+1/Real.sqrt (C:ℝ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hpos : 0 < C := by omega
  have hcop (p) (hp : p ∈ s) : p.Coprime 30 := by
    apply (hs p hp).2.coprime_iff_not_dvd.mpr
    intro hd
    have hle : p ≤ 30 := Nat.le_of_dvd (by decide) hd
    have hlt := (hs p hp).1
    omega
  calc
    _ ≤ ∑ p ∈ s, c*(1/((p:ℝ)*((p:ℝ)-1))) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpC,hprime⟩ := hs p hp
      have hd : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hprime.one_lt)
      calc
        _ ≤ _ := hμ p hp
        _ ≤ (c/(p:ℝ))/((p:ℝ)-1) := div_le_div_of_nonneg_right (tail_active_le hpos hpC hprime) hd.le
        _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (wheel30_reciprocal_kernel hC s (fun p hp => ⟨(hs p hp).1,hcop p hp⟩)) hc
end PowerfulDensity
end

section
namespace PowerfulDensity.BandSeed
private theorem band_nodup (w a b : ℕ) : (bandPrimes w a b).Nodup := by
  apply List.Nodup.map
  · intro x y h
    exact Nat.add_left_cancel h
  · exact List.Nodup.filter _ List.nodup_range
private theorem band_finset (a b : ℕ) (hb : b ≤ 110000) :
    (bandPrimes (PackedSieve.primeWord 110000) a b).toFinset = tailSet a b := by
  ext p
  simp only [List.mem_toFinset,mem_tailSet,mem_primeBand hb]
private theorem terminal_mean (T : ℕ) :
    (∑ p ∈ tailSet 110000 T, primeMeanCap p) ≤ (2139801079:ℝ)/((q:ℝ)*800) := by
  have h := wheel30_tail_mean_le (C:=110000) (by decide) (tailSet 110000 T)
    (fun _ hp => ⟨(mem_tailSet.mp hp).1,(mem_tailSet.mp hp).2.2⟩) primeMeanCap
    (fun _ _ => le_rfl)
  have hs : (331:ℝ) ≤ Real.sqrt 110000 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hrec := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<331) hs
  apply h.trans
  have hfac : (0:ℝ) ≤ 8/(900*((110000/30-1:ℕ):ℝ)) := by positivity
  apply (mul_le_mul_of_nonneg_right (add_le_add (le_refl (1:ℝ)) hrec) hfac).trans
  norm_num [q]
theorem chainOK_sound {a : Boundary} {bs : List Boundary} {T : ℕ}
    (hT : 110000 ≤ T) (ha : 800 ≤ a.edge) (hc : a.edge ≤ 110000)
    (hv : PrimeStage.Encloses q (absenceBox a) (noHitWeight (tailSet 800 a.edge)))
    (h : chainOK (PackedSieve.primeWord 110000) a bs = true) : BoundChain T a bs := by
  induction bs generalizing a with
  | nil =>
    simp only [chainOK,Bool.and_eq_true,beq_iff_eq] at h
    exact BoundChain.nil ⟨ha,hc.trans hT,by rw [h.1,h.2]; exact terminal_mean T,hv⟩
  | cons b bs ih =>
    simp only [chainOK,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hb,hs⟩,hr⟩ := h
    have hab := (bandTransition_out hs).1.le
    let ps := bandPrimes (PackedSieve.primeWord 110000) a.edge b.edge
    have hn : ps.Nodup := band_nodup _ _ _
    have he : ps.toFinset = tailSet a.edge b.edge := band_finset _ _ hb
    have hvb := band_absence hb hs hv
    have hprod : (ps.map (fun p => 1-activePrimeMass p)).prod = noHitWeight (tailSet a.edge b.edge) := by
      rw [noHitWeight,← he,List.prod_toFinset _ hn]
    change PrimeStage.Encloses q (absenceBox b) (noHitWeight (tailSet 800 a.edge) *
      (ps.map (fun p => 1-activePrimeMass p)).prod) at hvb
    rw [hprod] at hvb
    have hno : noHitWeight (tailSet 800 b.edge) =
        noHitWeight (tailSet 800 a.edge) * noHitWeight (tailSet a.edge b.edge) := by
      rw [split_set ha hab, noHitWeight, Finset.prod_union (split_disj _ _ _)]
      rfl
    have next := ih (ha.trans hab) hb (hno ▸ hvb) hr
    have HH := band_hit hb hs
    have hm := band_mean hb hs (v:=∑ p ∈ tailSet b.edge T, primeMeanCap p)
      (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using next.head.mean)
    have hsum (f : ℕ → ℝ) : (ps.map f).sum = ∑ p ∈ tailSet a.edge b.edge, f p := by
      rw [← he,List.sum_toFinset _ hn]
    change (ps.map primeMeanCap).sum + _ ≤ _ at hm
    rw [hsum,← Finset.sum_union (split_disj _ _ _),← split_set hab (hb.trans hT)] at hm
    change (ps.map activePrimeMass).sum ≤ _ at HH
    rw [hsum] at HH
    exact BoundChain.cons ⟨ha,hc.trans hT,by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hm,hv⟩ hab HH next
end PowerfulDensity.BandSeed
end

section
open PowerfulDensity PowerfulDensity.BandSeed
def sieveFactors : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331]
def word : Nat := PackedSieve.candidates 110000 &&& (PackedSieve.candidates 110000 ^^^ PackedSieve.strikes 110000 sieveFactors)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem sieveOK : PackedSieve.primeWord 110000 = word := by
  have hf : PackedSieve.smallPrimes 110000 = sieveFactors := by decide +kernel
  unfold PackedSieve.primeWord
  rw [hf]
  rfl
def v0 : Boundary := ⟨800,1099511627776,1099511627776,0,148890042672⟩
def v1 : Boundary := ⟨825,1093939926543,1093946530657,5582320275,143409854363⟩
def v2 : Boundary := ⟨850,1089858020209,1089869441279,9690130158,139453383251⟩
def v3 : Boundary := ⟨876,1084611508985,1084628687060,14992695172,134503322456⟩
def v4 : Boundary := ⟨903,1079532078371,1079554803388,20150973455,129819144490⟩
def v5 : Boundary := ⟨931,1074671481570,1074699148001,25109908738,125485103987⟩
def v6 : Boundary := ⟨960,1069976174890,1070008593090,29921634169,121404873500⟩
def v7 : Boundary := ⟨990,1065449775800,1065486465623,34580376276,117576129678⟩
def v8 : Boundary := ⟨1020,1059993201358,1060035015775,40222965147,113082671343⟩
def v9 : Boundary := ⟨1051,1053684746256,1053732146916,46782896193,108017678910⟩
def v10 : Boundary := ⟨1083,1050624974267,1050675041685,49978839381,105613158544⟩
def v11 : Boundary := ⟨1116,1044715564320,1044770498294,56177763856,101086598882⟩
def v12 : Boundary := ⟨1150,1041842782877,1041900046479,59204000239,98928772341⟩
def v13 : Boundary := ⟨1185,1037241325743,1037302173385,64068762376,95581211219⟩
def v14 : Boundary := ⟨1222,1032807822436,1032872020120,68776484636,92445298023⟩
def v15 : Boundary := ⟨1260,1027668861626,1027736732554,74258721443,88899084142⟩
def v16 : Boundary := ⟨1299,1022747587251,1022818886740,79534571397,85614310137⟩
def v17 : Boundary := ⟨1339,1017953351960,1018027809897,84698741675,82465075061⟩
def v18 : Boundary := ⟨1380,1015659608216,1015735542652,87178123010,81012982681⟩
def v19 : Boundary := ⟨1423,1012688634474,1012766400650,90397911813,79175289349⟩
def v20 : Boundary := ⟨1467,1006935638364,1007016834618,96659721377,75699096846⟩
def v21 : Boundary := ⟨1512,1001397355585,1001481735491,102721786839,72440093079⟩
def v22 : Boundary := ⟨1559,997409983205,997496513663,107107112631,70164656626⟩
def v23 : Boundary := ⟨1607,992905385287,992994295088,112082469957,67653701645⟩
def v24 : Boundary := ⟨1657,988532372342,988623485691,116934169796,65264970637⟩
def v25 : Boundary := ⟨1708,984922834641,985015708241,120955060047,63350322259⟩
def v26 : Boundary := ⟨1761,980281903067,980376963245,126146642857,60955746236⟩
def v27 : Boundary := ⟨1816,976925019934,977021566660,129917200470,59270758761⟩
def v28 : Boundary := ⟨1872,973686260877,973784197022,133567411229,57691130146⟩
def v29 : Boundary := ⟨1930,970004462015,970103925682,137731746761,55928502927⟩
def v30 : Boundary := ⟨1990,966461704200,966562573885,141753804898,54283600088⟩
def v31 : Boundary := ⟨2052,962051507166,962154058306,146781345655,52284124410⟩
def v32 : Boundary := ⟨2116,957344432434,957448700594,152172859249,50213916791⟩
def v33 : Boundary := ⟨2182,953705179521,953810695450,156359514902,48652839000⟩
def v34 : Boundary := ⟨2250,950642268020,950748788632,159895567108,47379776574⟩
def v35 : Boundary := ⟨2320,946399832345,946507699952,164812244541,45656519438⟩
def v36 : Boundary := ⟨2392,941907774305,942016996217,170042336597,43883238651⟩
def v37 : Boundary := ⟨2466,938346444197,938456688050,174206565542,42508822042⟩
def v38 : Boundary := ⟨2543,935295425574,935406499984,177786706050,41365495018⟩
def v39 : Boundary := ⟨2622,931979572410,932091509562,181690901852,40156615291⟩
def v40 : Boundary := ⟨2703,927719925553,927832922713,186726818174,38647851445⟩
def v41 : Boundary := ⟨2787,923925303253,924039186271,191232497618,37329788613⟩
def v42 : Boundary := ⟨2874,919931525012,920046304251,195994711065,35979779673⟩
def v43 : Boundary := ⟨2963,916408361196,916523883192,200212981034,34823880363⟩
def v44 : Boundary := ⟨3055,913314294001,913430436305,203930911545,33835903863⟩
def v45 : Boundary := ⟨3150,910614624246,910731279539,207185240451,32994641501⟩
def v46 : Boundary := ⟨3248,907427723959,907544950147,211039363154,32028989241⟩
def v47 : Boundary := ⟨3349,903239602956,903357530204,216124986335,30795569977⟩
def v48 : Boundary := ⟨3453,900536216615,900654571808,219420253330,30018637822⟩
def v49 : Boundary := ⟨3560,896109975327,896228987791,224837021907,28783389267⟩
def v50 : Boundary := ⟨3671,892841142248,892960606635,228854592619,27894579319⟩
def v51 : Boundary := ⟨3785,889435283122,889555190880,233056269821,26991675411⟩
def v52 : Boundary := ⟨3903,886380578870,886500854774,236838465722,26203583306⟩
def v53 : Boundary := ⟨4024,882523499817,882644209825,241632808229,25234962082⟩
def v54 : Boundary := ⟨4149,879459644963,879580672960,245456146748,24486806452⟩
def v55 : Boundary := ⟨4278,875869267635,875990636235,249953528527,23634053998⟩
def v56 : Boundary := ⟨4411,873213421043,873335022177,253292187569,23019382551⟩
def v57 : Boundary := ⟨4548,870053285811,870175140715,257278055655,22307421945⟩
def v58 : Boundary := ⟨4690,866810798106,866932888274,261382885259,21596577143⟩
def v59 : Boundary := ⟨4836,863678965566,863801261502,265362248241,20928383530⟩
def v60 : Boundary := ⟨4987,860661689036,860784159368,269209739194,20303600290⟩
def v61 : Boundary := ⟨5142,857558729463,857681363392,273180593566,19674976123⟩
def v62 : Boundary := ⟨5302,854730856649,854853620428,276811965054,19118192763⟩
def v63 : Boundary := ⟨5467,851680670129,851803554347,280742322460,18534488523⟩
def v64 : Boundary := ⟨5637,848876204141,848999182288,284368503135,18009936646⟩
def v65 : Boundary := ⟨5813,845270842842,845393917662,289047897553,17354629897⟩
def v66 : Boundary := ⟨5994,842366411947,842489550499,292832103994,16840289190⟩
def v67 : Boundary := ⟨6181,839428132270,839551317168,296673723262,16335356943⟩
def v68 : Boundary := ⟨6374,835784112332,835907334502,301456789773,15726433502⟩
def v69 : Boundary := ⟨6573,833308361813,833431595915,304718329792,15323998738⟩
def v70 : Boundary := ⟨6778,830657823835,830781057815,308220899427,14904024610⟩
def v71 : Boundary := ⟨6989,827364989348,827488206955,312587845653,14396158533⟩
def v72 : Boundary := ⟨7207,824770963794,824894156774,316040297638,14006519303⟩
def v73 : Boundary := ⟨7432,822373906345,822497065396,319240273284,13655787304⟩
def v74 : Boundary := ⟨7664,819071339906,819194436327,323664388621,13186425813⟩
def v75 : Boundary := ⟨7903,816200192073,816323222312,327525103249,12789208397⟩
def v76 : Boundary := ⟨8149,813633420995,813756380000,330988056954,12443994589⟩
def v77 : Boundary := ⟨8403,810853463819,810976334575,334750982245,12080002252⟩
def v78 : Boundary := ⟨8665,808265417016,808388195908,338265759973,11750618530⟩
def v79 : Boundary := ⟨8935,805203549594,805326206941,342438594183,11370696453⟩
def v80 : Boundary := ⟨9214,802429432748,802551970166,346233001210,11036241587⟩
def v81 : Boundary := ⟨9501,799405904499,799528298447,350383526581,10681733107⟩
def v82 : Boundary := ⟨9797,796818478377,796940741229,353947886141,10386510650⟩
def v83 : Boundary := ⟨10103,794152961709,794275079874,357631950374,10090186460⟩
def v84 : Boundary := ⟨10418,791575451345,791697422239,361206163306,9811244169⟩
def v85 : Boundary := ⟨10743,788861203610,788983009612,364982597462,9525740115⟩
def v86 : Boundary := ⟨11078,786530008778,786651665949,368236467515,9287257171⟩
def v87 : Boundary := ⟨11424,783992379241,784113867039,371789464120,9034468509⟩
def v88 : Boundary := ⟨11781,781743452514,781864783599,374947870654,8816519901⟩
def v89 : Boundary := ⟨12149,778911495420,779032621234,378938043811,8549522272⟩
def v90 : Boundary := ⟨12528,776243138203,776364063092,382711009813,8305084659⟩
def v91 : Boundary := ⟨12919,773600325471,773721044223,386460667052,8069238891⟩
def v92 : Boundary := ⟨13322,771104820440,771225338211,390013103744,7852484692⟩
def v93 : Boundary := ⟨13738,768581635042,768701942972,393616656664,7639553885⟩
def v94 : Boundary := ⟨14167,766250160897,766370269770,396956947330,7447866525⟩
def v95 : Boundary := ⟨14609,763946334997,764066241125,400267628754,7263916004⟩
def v96 : Boundary := ⟨15065,761403244481,761522921527,403933758872,7065944748⟩
def v97 : Boundary := ⟨15535,758747174406,758866606082,407775861016,6864896522⟩
def v98 : Boundary := ⟨16020,756228841942,756348035379,411431166176,6679399595⟩
def v99 : Boundary := ⟨16520,753936081119,754055053037,414769663768,6515169619⟩
def v100 : Boundary := ⟨17036,751586641902,751705381765,418201243030,6351643597⟩
def v101 : Boundary := ⟨17568,749270982882,749389489611,421593999070,6194796955⟩
def v102 : Boundary := ⟨18117,746904347027,747022611069,425072297666,6038754227⟩
def v103 : Boundary := ⟨18683,744491236716,744609249030,428630270333,5883767149⟩
def v104 : Boundary := ⟨19266,742479107776,742596906385,431605853256,5758345904⟩
def v105 : Boundary := ⟨19868,740036446198,740153981295,435228976194,5610153407⟩
def v106 : Boundary := ⟨20488,737639442578,737756714900,438796023432,5468707277⟩
def v107 : Boundary := ⟨21128,735466149049,735583179498,442040197408,5344022826⟩
def v108 : Boundary := ⟨21788,733054538399,733171296665,445651360818,5209381911⟩
def v109 : Boundary := ⟨22468,730788900256,730905399472,449054785886,5086257558⟩
def v110 : Boundary := ⟨23170,728439544353,728555771321,452595135389,4962138763⟩
def v111 : Boundary := ⟨23894,726170374619,726286335222,456025508223,4845598808⟩
def v112 : Boundary := ⟨24640,724032578439,724148285320,459267102246,4738592087⟩
def v113 : Boundary := ⟨25410,721940059180,722055514670,462449326472,4636890826⟩
def v114 : Boundary := ⟨26204,719719852016,719835037957,465835836516,4531908533⟩
def v115 : Boundary := ⟨27022,717465390088,717580299392,469285304499,4428225923⟩
def v116 : Boundary := ⟨27866,715392407346,715507059740,472466678726,4335558937⟩
def v117 : Boundary := ⟨28736,713160228451,713274601432,475902694950,4238510057⟩
def v118 : Boundary := ⟨29634,711049699424,711163805887,479161361838,4149183930⟩
def v119 : Boundary := ⟨30560,709057919746,709171772417,482245564339,4067254126⟩
def v120 : Boundary := ⟨31515,706970538546,707084122959,485487115482,3983706471⟩
def v121 : Boundary := ⟨32499,704842815385,704956124086,488801181516,3900919010⟩
def v122 : Boundary := ⟨33514,702698253663,702811282332,492151615045,3819682921⟩
def v123 : Boundary := ⟨34561,700521288724,700634030940,495563147863,3739460316⟩
def v124 : Boundary := ⟨35641,698497615530,698610089494,498743979556,3666953378⟩
def v125 : Boundary := ⟨36754,696503827052,696616034811,501886864667,3597535234⟩
def v126 : Boundary := ⟨37902,694405210246,694517135994,505204729632,3526383078⟩
def v127 : Boundary := ⟨39086,692504520216,692616188841,508218342870,3463764052⟩
def v128 : Boundary := ⟨40307,690437451160,690548838431,511505160899,3397477419⟩
def v129 : Boundary := ⟨41566,688491951591,688603072386,514607675807,3336871279⟩
def v130 : Boundary := ⟨42864,686250591739,686361403769,518192891106,3268930248⟩
def v131 : Boundary := ⟨44203,684385663498,684496217123,521184914462,3213988333⟩
def v132 : Boundary := ⟨45584,682503940825,682614232349,524212158268,3160028195⟩
def v133 : Boundary := ⟨47008,680625100530,680735128994,527243104726,3107635927⟩
def v134 : Boundary := ⟨48477,678707956138,678817714836,530344481058,3055642469⟩
def v135 : Boundary := ⟨49991,676688445858,676797918990,533620945321,3002378356⟩
def v136 : Boundary := ⟨51553,674750240673,674859438456,536774709462,2952684798⟩
def v137 : Boundary := ⟨53164,672837259977,672946184742,539896325929,2904982972⟩
def v138 : Boundary := ⟨54825,670950234754,671058889034,542984296558,2859228538⟩
def v139 : Boundary := ⟨56538,669017806250,669126182351,546155580913,2813683181⟩
def v140 : Boundary := ⟨58304,667066338277,667174432322,549367421124,2768921016⟩
def v141 : Boundary := ⟨60126,665179462719,665287282981,552481899410,2726828900⟩
def v142 : Boundary := ⟨62004,663388372796,663495932182,555446458775,2687991331⟩
def v143 : Boundary := ⟨63941,661519948097,661627234333,558547563276,2648612526⟩
def v144 : Boundary := ⟨65939,659734139683,659841163904,561519744132,2612024368⟩
def v145 : Boundary := ⟨67999,657868934686,657975684317,564632670219,2574859741⟩
def v146 : Boundary := ⟨70123,656198224029,656304726906,567428498927,2542480838⟩
def v147 : Boundary := ⟨72314,654268316316,654374533261,570666952361,2506103247⟩
def v148 : Boundary := ⟨74573,652500964835,652606919125,573641021816,2473716548⟩
def v149 : Boundary := ⟨76903,650747606027,650853298969,576599516018,2442455896⟩
def v150 : Boundary := ⟨79306,648976465146,649081893337,579596119084,2411744499⟩
def v151 : Boundary := ⟨81784,647135459536,647240611757,582719608122,2380717039⟩
def v152 : Boundary := ⟨84339,645409352235,645514245021,585656240680,2352420607⟩
def v153 : Boundary := ⟨86974,643687394179,643792027498,588593650634,2324976988⟩
def v154 : Boundary := ⟨89691,641935413626,642039782270,591590350908,2297840826⟩
def v155 : Boundary := ⟨92493,640191570538,640295675109,594581265644,2271574172⟩
def v156 : Boundary := ⟨95383,638422953381,638526789510,597623004661,2245664647⟩
def v157 : Boundary := ⟨98363,636771219299,636874804167,600471343111,2222126147⟩
def v158 : Boundary := ⟨101436,635046600130,635149922067,603453264407,2198237764⟩
def v159 : Boundary := ⟨104605,633366212343,633469277561,606366508142,2175603601⟩
def v160 : Boundary := ⟨107873,631705305695,631808116647,609253583581,2153853089⟩
def v161 : Boundary := ⟨110000,630606953218,630709595751,611166970627,2139801079⟩
private def edgesOK (w : Nat) (a : Boundary) : List Boundary → Bool
  | [] => true
  | b::bs => (decide (b.edge ≤ 110000) && bandTransition w a b) && edgesOK w b bs
private def endEdge (a : Boundary) : List Boundary → Boundary
  | [] => a
  | b::bs => endEdge b bs
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem append_edges (w : Nat) (a : Boundary) (xs ys : List Boundary) :
    chainOK w a (xs ++ ys) = (edgesOK w a xs && chainOK w (endEdge a xs) ys) := by
  induction xs generalizing a with
  | nil => simp [edgesOK,endEdge]
  | cons b bs ih =>
    rw [List.cons_append,chainOK,edgesOK,ih]
    simp only [endEdge,Bool.and_assoc]
def tail161 : List Boundary := []
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem valid161 : chainOK word v161 tail161 = true := by decide +kernel
def slice156 : List Boundary := [v157,v158,v159,v160,v161]
def tail156 := slice156 ++ tail161
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem valid156 : chainOK word v156 tail156 = true := by
  have h : edgesOK word v156 slice156 = true := by decide +kernel
  rw [tail156,append_edges,h,Bool.true_and]
  exact valid161
def slice144 : List Boundary := [v145,v146,v147,v148,v149,v150,v151,v152,v153,v154,v155,v156]
def tail144 := slice144 ++ tail156
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem valid144 : chainOK word v144 tail144 = true := by
  have h : edgesOK word v144 slice144 = true := by decide +kernel
  rw [tail144,append_edges,h,Bool.true_and]
  exact valid156
def slice132 : List Boundary := [v133,v134,v135,v136,v137,v138,v139,v140,v141,v142,v143,v144]
def tail132 := slice132 ++ tail144
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem valid132 : chainOK word v132 tail132 = true := by
  have h : edgesOK word v132 slice132 = true := by decide +kernel
  rw [tail132,append_edges,h,Bool.true_and]
  exact valid144
def slice120 : List Boundary := [v121,v122,v123,v124,v125,v126,v127,v128,v129,v130,v131,v132]
def tail120 := slice120 ++ tail132
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem valid120 : chainOK word v120 tail120 = true := by
  have h : edgesOK word v120 slice120 = true := by decide +kernel
  rw [tail120,append_edges,h,Bool.true_and]
  exact valid132
def slice108 : List Boundary := [v109,v110,v111,v112,v113,v114,v115,v116,v117,v118,v119,v120]
def tail108 := slice108 ++ tail120
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem valid108 : chainOK word v108 tail108 = true := by
  have h : edgesOK word v108 slice108 = true := by decide +kernel
  rw [tail108,append_edges,h,Bool.true_and]
  exact valid120
def slice96 : List Boundary := [v97,v98,v99,v100,v101,v102,v103,v104,v105,v106,v107,v108]
def tail96 := slice96 ++ tail108
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem valid96 : chainOK word v96 tail96 = true := by
  have h : edgesOK word v96 slice96 = true := by decide +kernel
  rw [tail96,append_edges,h,Bool.true_and]
  exact valid108
def slice84 : List Boundary := [v85,v86,v87,v88,v89,v90,v91,v92,v93,v94,v95,v96]
def tail84 := slice84 ++ tail96
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem valid84 : chainOK word v84 tail84 = true := by
  have h : edgesOK word v84 slice84 = true := by decide +kernel
  rw [tail84,append_edges,h,Bool.true_and]
  exact valid96
def slice72 : List Boundary := [v73,v74,v75,v76,v77,v78,v79,v80,v81,v82,v83,v84]
def tail72 := slice72 ++ tail84
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem valid72 : chainOK word v72 tail72 = true := by
  have h : edgesOK word v72 slice72 = true := by decide +kernel
  rw [tail72,append_edges,h,Bool.true_and]
  exact valid84
def slice60 : List Boundary := [v61,v62,v63,v64,v65,v66,v67,v68,v69,v70,v71,v72]
def tail60 := slice60 ++ tail72
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem valid60 : chainOK word v60 tail60 = true := by
  have h : edgesOK word v60 slice60 = true := by decide +kernel
  rw [tail60,append_edges,h,Bool.true_and]
  exact valid72
def slice48 : List Boundary := [v49,v50,v51,v52,v53,v54,v55,v56,v57,v58,v59,v60]
def tail48 := slice48 ++ tail60
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem valid48 : chainOK word v48 tail48 = true := by
  have h : edgesOK word v48 slice48 = true := by decide +kernel
  rw [tail48,append_edges,h,Bool.true_and]
  exact valid60
def slice36 : List Boundary := [v37,v38,v39,v40,v41,v42,v43,v44,v45,v46,v47,v48]
def tail36 := slice36 ++ tail48
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem valid36 : chainOK word v36 tail36 = true := by
  have h : edgesOK word v36 slice36 = true := by decide +kernel
  rw [tail36,append_edges,h,Bool.true_and]
  exact valid48
def slice24 : List Boundary := [v25,v26,v27,v28,v29,v30,v31,v32,v33,v34,v35,v36]
def tail24 := slice24 ++ tail36
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem valid24 : chainOK word v24 tail24 = true := by
  have h : edgesOK word v24 slice24 = true := by decide +kernel
  rw [tail24,append_edges,h,Bool.true_and]
  exact valid36
def slice12 : List Boundary := [v13,v14,v15,v16,v17,v18,v19,v20,v21,v22,v23,v24]
def tail12 := slice12 ++ tail24
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem valid12 : chainOK word v12 tail12 = true := by
  have h : edgesOK word v12 slice12 = true := by decide +kernel
  rw [tail12,append_edges,h,Bool.true_and]
  exact valid24
def slice0 : List Boundary := [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12]
def tail0 := slice0 ++ tail12
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem valid0 : chainOK word v0 tail0 = true := by
  have h : edgesOK word v0 slice0 = true := by decide +kernel
  rw [tail0,append_edges,h,Bool.true_and]
  exact valid12
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem fullChain : chainOK (PackedSieve.primeWord 110000) v0 tail0 = true := sieveOK.symm ▸ valid0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem actualBounds (T : Nat) (hT : 110000 ≤ T) : BoundChain T v0 tail0 := by
  apply chainOK_sound hT (by decide) (by decide) _ fullChain
  norm_num [v0, absenceBox, PrimeStage.Encloses, tailSet, noHitWeight, q]
end

section
namespace PowerfulDensity.PackedGather
def radix : ℕ := 2^96
def span (n : ℕ) := radix^n
def mask (bits : ℕ) := (1 <<< bits)-1
def ones (n : ℕ) := mask (96*n) / mask 96
def getLane (x i : ℕ) := (x >>> (96*i)) % 2^96
def slice (x off n : ℕ) := (x >>> (96*off)) &&& mask (96*n)
def join (lo hi n : ℕ) := lo + (hi <<< (96*n))
def foldBlocks (words : List ℕ) := words.foldr (fun x a => join x a 256) 0
def pickLanes (x off stride : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | 0, _+1 => getLane x off
  | fuel+1, n+1 =>
    if stride = 0 then getLane x off * ones (n+1)
    else if stride = 1 then slice x off (n+1)
    else if n = 0 then getLane x off
    else
      let k := (n+1)/2
      join (pickLanes x off stride fuel k)
        (pickLanes x (off+k*stride) stride fuel (n+1-k)) k
termination_by structural fuel _ => fuel
abbrev Run := ℕ × ℕ × ℕ
def gatherWithFuel (x fuel : ℕ) (segs : List Run) :=
  segs.foldr (fun p z => join (pickLanes x p.1 p.2.1 fuel p.2.2) z p.2.2) 0
def gather (x : ℕ) := gatherWithFuel x 14
def runIndex : List Run → ℕ → Option ℕ
  | [], _ => none
  | (off,stride,n)::segs, j =>
    if j < n then some (off + stride*j) else runIndex segs (j-n)
theorem span_eq (n : ℕ) : span n = 2^(96*n) := by simp [span,radix,pow_mul]
theorem span_pos (n : ℕ) : 0 < span n := by rw [span_eq]; exact Nat.two_pow_pos _
theorem span_add (a b : ℕ) : span (a+b) = span a * span b := pow_add _ _ _
theorem span_dvd {j n : ℕ} (h : j ≤ n) : span j ∣ span n := Nat.pow_dvd_pow _ h
theorem getLane_eq (x j : ℕ) : getLane x j = (x / span j) % radix := by
  simp [getLane,span_eq,radix,Nat.shiftRight_eq_div_pow]
theorem getLane_lt (x j : ℕ) : getLane x j < radix := by
  rw [getLane_eq]
  exact Nat.mod_lt _ (by decide)
theorem getLane_zero {x : ℕ} (hx : x < radix) : getLane x 0 = x := by
  simpa [getLane_eq,span] using Nat.mod_eq_of_lt hx
private theorem lane_lowmod (x j : ℕ) : getLane x j = x % span (j+1) / span j := by
  rw [getLane_eq,span_add]
  change _ = x % (span j*radix) / span j
  exact (Nat.mod_mul_right_div_self x (span j) radix).symm
theorem getLane_mod_span (x : ℕ) {j n : ℕ} (hj : j < n) :
    getLane (x % span n) j = getLane x j := by
  rw [lane_lowmod,lane_lowmod x j,Nat.mod_mod_of_dvd _ (span_dvd hj)]
theorem getLane_div_span (x off j : ℕ) : getLane (x / span off) j = getLane x (off+j) := by
  simp only [getLane_eq,Nat.div_div_eq_div_mul,span_add]
theorem join_eq (lo hi n : ℕ) : join lo hi n = lo + hi*span n := by
  simp [join,span_eq,Nat.shiftLeft_eq]
theorem getLane_join_left (lo hi : ℕ) {n j : ℕ} (hj : j < n) :
    getLane (join lo hi n) j = getLane lo j := by
  rw [lane_lowmod,lane_lowmod lo j,join_eq]
  obtain ⟨k,hk⟩ := span_dvd (show j+1 ≤ n from hj)
  rw [hk, Nat.mul_left_comm hi, Nat.add_mul_mod_self_left]
theorem getLane_join_right {lo : ℕ} (hi n j : ℕ) (hlo : lo < span n) :
    getLane (join lo hi n) (n+j) = getLane hi j := by
  rw [← getLane_div_span,join_eq,Nat.add_mul_div_right _ _ (span_pos n),
    Nat.div_eq_of_lt hlo,Nat.zero_add]
theorem join_lt {lo hi n m : ℕ} (hl : lo < span n) (hh : hi < span m) :
    join lo hi n < span (n+m) := by
  rw [join_eq,span_add]
  calc
    _ < span n + hi * span n := by omega
    _ = (hi+1)*span n := by ring
    _ ≤ span m*span n := Nat.mul_le_mul_right _ hh
    _ = span n*span m := Nat.mul_comm _ _
theorem slice_eq (x off n : ℕ) : slice x off n = (x / span off) % span n := by
  simp [slice,mask,span_eq,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,
    Nat.and_two_pow_sub_one_eq_mod]
theorem getLane_slice (x off : ℕ) {n j : ℕ} (hj : j < n) :
    getLane (slice x off n) j = getLane x (off+j) := by
  rw [slice_eq,getLane_mod_span _ hj,getLane_div_span]
theorem ones_eq_sum (n : ℕ) : ones n = ∑ k ∈ Finset.range n, radix^k := by
  rw [Nat.geomSum_eq (by decide : 2 ≤ radix)]
  simp [ones,mask,Nat.shiftLeft_eq,radix,pow_mul]
private theorem ones_succ (n : ℕ) : ones (n+1) = ones n + span n := by
  rw [ones_eq_sum,ones_eq_sum n,Finset.sum_range_succ]
  rfl
theorem repeat_spec {v : ℕ} (hv : v < radix) (n : ℕ) :
    v*ones n < span n ∧ ∀ j < n, getLane (v*ones n) j = v := by
  induction n with
  | zero => simp [ones_eq_sum,span]
  | succ n ih =>
    have he : v*ones (n+1) = join (v*ones n) v n := by rw [ones_succ,Nat.mul_add,join_eq]
    have h1 : v < span 1 := by simpa [span] using hv
    rw [he]
    refine ⟨join_lt ih.1 h1,?_⟩
    intro j hj
    by_cases h : j < n
    · exact (getLane_join_left _ _ h).trans (ih.2 j h)
    · have hjn : j = n+0 := by omega
      rw [hjn,getLane_join_right _ _ _ ih.1,getLane_zero hv]
theorem pickLanes_spec (x off stride fuel n : ℕ) (hn : n ≤ 2^fuel) :
    pickLanes x off stride fuel n < span n ∧
      ∀ j < n, getLane (pickLanes x off stride fuel n) j = getLane x (off+stride*j) := by
  induction fuel generalizing off n with
  | zero =>
    cases n with
    | zero => simp [pickLanes,span]
    | succ n =>
      have hn0 : n = 0 := by simpa using hn
      subst n
      simp only [pickLanes]
      refine ⟨by simpa [span] using getLane_lt x off,?_⟩
      intro j hj
      have hzero : j = 0 := by omega
      subst j
      simpa using getLane_zero (getLane_lt x off)
  | succ fuel ih =>
    cases n with
    | zero => simp [pickLanes,span]
    | succ n =>
      by_cases h0 : stride = 0
      · simpa only [pickLanes,h0,if_true,zero_mul,add_zero] using
          repeat_spec (getLane_lt x off) (n+1)
      by_cases h1 : stride = 1
      · simp only [pickLanes,h1,if_true,if_false,one_mul,reduceCtorEq]
        exact ⟨by rw [slice_eq]; exact Nat.mod_lt _ (span_pos _),fun j hj => getLane_slice x off hj⟩
      by_cases h2 : n = 0
      · subst n
        simp only [pickLanes,if_neg h0,if_neg h1,if_true]
        refine ⟨by simpa [span] using getLane_lt x off,?_⟩
        intro j hj
        have hz : j = 0 := by omega
        subst j
        simpa using getLane_zero (getLane_lt x off)
      let k := (n+1)/2
      have hlen : n+1 ≤ 2^fuel*2 := by simpa only [pow_succ] using hn
      have hk : k ≤ 2^fuel := by dsimp [k]; omega
      have hr : n+1-k ≤ 2^fuel := by dsimp [k]; omega
      have he : k+(n+1-k) = n+1 := by dsimp [k]; omega
      obtain ⟨hL,hjL⟩ := ih off k hk
      obtain ⟨hR,hjR⟩ := ih (off+k*stride) (n+1-k) hr
      simp only [pickLanes,if_neg h0,if_neg h1,if_neg h2]
      refine ⟨by simpa only [he] using join_lt hL hR,?_⟩
      intro j hj
      by_cases hjk : j < k
      · exact (getLane_join_left _ _ hjk).trans (hjL j hjk)
      · let i := j-k
        have hji : j = k+i := by dsimp [i]; omega
        have hir : i < n+1-k := by dsimp [i]; omega
        calc
          _ = getLane (pickLanes x (off+k*stride) stride fuel (n+1-k)) i := by
            rw [hji]; exact getLane_join_right _ _ _ hL
          _ = getLane x ((off+k*stride)+stride*i) := hjR i hir
          _ = _ := by rw [hji]; congr 1; ring
theorem getLane_gatherWithFuel (x fuel : ℕ) (segs : List Run)
    (hsegs : ∀ s ∈ segs, s.2.2 ≤ 2^fuel) (j : ℕ) :
    getLane (gatherWithFuel x fuel segs) j =
      match runIndex segs j with
      | some i => getLane x i
      | none => 0 := by
  induction segs generalizing j with
  | nil => simp [gatherWithFuel,runIndex,getLane_eq]
  | cons p ps ih =>
    rcases p with ⟨off,stride,n⟩
    have hlen := hsegs (off,stride,n) (List.mem_cons_self ..)
    have ht := ih (fun r hr => hsegs r (List.mem_cons_of_mem _ hr))
    have hw := pickLanes_spec x off stride fuel n hlen
    change getLane (join (pickLanes x off stride fuel n) (gatherWithFuel x fuel ps) n) j = _
    by_cases hj : j < n
    · rw [getLane_join_left _ _ hj, hw.2 j hj]
      simp [runIndex,hj]
    · let i := j-n
      have he : j = n+i := by dsimp [i]; omega
      have hleft : getLane (join (pickLanes x off stride fuel n) (gatherWithFuel x fuel ps) n) j =
          getLane (gatherWithFuel x fuel ps) i := by
        rw [he]; exact getLane_join_right _ n i hw.1
      rw [hleft,ht i]
      simp [runIndex,hj,i]
theorem getLane_gather (x : ℕ) (segs : List Run)
    (hsegs : ∀ s ∈ segs, s.2.2 ≤ 2^14) (j : ℕ) :
    getLane (gather x segs) j =
      match runIndex segs j with
      | some i => getLane x i
      | none => 0 := getLane_gatherWithFuel x 14 segs hsegs j
def runLength : List Run → ℕ
  | [] => 0
  | s :: ss => s.2.2 + runLength ss
theorem gatherWithFuel_lt (x fuel : ℕ) (segs : List Run) (hsegs : ∀ s ∈ segs, s.2.2 ≤ 2^fuel) :
    gatherWithFuel x fuel segs < span (runLength segs) := by
  induction segs with
  | nil => simp [gatherWithFuel,runLength,span]
  | cons p ps ih =>
    have hl := (pickLanes_spec x p.1 p.2.1 fuel p.2.2 (hsegs p (List.mem_cons_self ..))).1
    exact join_lt hl (ih (fun r hr => hsegs r (List.mem_cons_of_mem _ hr)))
theorem gather_lt (x : ℕ) (segs : List Run) (hsegs : ∀ s ∈ segs, s.2.2 ≤ 2^14) :
    gather x segs < span (runLength segs) := gatherWithFuel_lt x 14 segs hsegs
theorem getLane_foldBlocks_head (word : ℕ) (rest : List ℕ) {j : ℕ} (hj : j < 256) :
    getLane (foldBlocks (word::rest)) j = getLane word j :=
  getLane_join_left word (foldBlocks rest) hj
theorem getLane_foldBlocks_tail (word : ℕ) (rest : List ℕ) (j : ℕ) (h : word < span 256) :
    getLane (foldBlocks (word::rest)) (256+j) = getLane (foldBlocks rest) j := by
  change getLane (join word (foldBlocks rest) 256) (256+j) = getLane (foldBlocks rest) j
  exact @getLane_join_right word (foldBlocks rest) 256 j h
end PowerfulDensity.PackedGather
end

section
namespace PowerfulDensity.BandSeed
open PackedGather
def seedGroupOK (a : Boundary) (bs : List Boundary) (lo hi g : ℕ) : Bool :=
  let i := 8*g
  let x := seed a bs (Grid.threshold 8 i)
  let y := seed a bs (Grid.threshold 8 (min 8803 (i+8)))
  (List.range 8).all fun t => decide (8804 ≤ i+t ∨
    (getLane lo (i+t) = (if t=0 then x.1 else y.1) ∧ getLane hi (i+t) = x.2))
def seedBatchOK (a : Boundary) (bs : List Boundary) (lo hi b : ℕ) : Bool :=
  (List.range 32).all fun j => seedGroupOK a bs lo hi (b*32+j)
def seedInputOK (a : Boundary) (bs : List Boundary) (lo hi : ℕ) : Bool :=
  (List.range 35).all fun b => seedBatchOK a bs lo hi b
theorem seedInputOK_sound {a : Boundary} {bs : List Boundary} {lo hi : ℕ}
    (h : seedInputOK a bs lo hi = true) (i : ℕ) (hi' : i < 8804) :
    getLane lo i = (seed a bs (Grid.threshold 8 (min 8803 (((i+7)/8)*8)))).1 ∧
    getLane hi i = (seed a bs (Grid.threshold 8 ((i/8)*8))).2 := by
  have hb : i/8/32 < 35 := by omega
  have h₁ := List.all_eq_true.mp h (i/8/32) (List.mem_range.mpr hb)
  have h₂ := List.all_eq_true.mp h₁ (i/8%32) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have h₃ := List.all_eq_true.mp h₂ (i%8) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hg : i/8/32*32+i/8%32 = i/8 := by omega
  have hk : 8*(i/8)+i%8=i := Nat.div_add_mod _ _
  simp only [hg,hk,not_le.mpr hi',false_or,decide_eq_true_eq] at h₃
  by_cases ht : i%8=0
  · have he : min 8803 (((i+7)/8)*8) = 8*(i/8) := by omega
    simpa only [ht,if_true,he,Nat.mul_comm 8] using h₃
  · have he : min 8803 (((i+7)/8)*8) = min 8803 (8*(i/8)+8) := by omega
    simpa only [ht,if_false,he,Nat.mul_comm 8] using h₃
end PowerfulDensity.BandSeed
end

section
namespace PowerfulDensity.PackedMix
def pack (r : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + r * pack r n (fun i => f (i+1))
def lane (width x i : ℕ) : ℕ := (x >>> (width*i)) % 2^width
def repeated (width n value : ℕ) : ℕ := pack (2^width) n (fun _ => value)
theorem pack_digit {r : ℕ} (hr : 0 < r) (n : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i < n, f i < r) (i : ℕ) (hi : i < n) :
    (pack r n f / r^i) % r = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp [pack, Nat.mod_eq_of_lt (hf 0 (by omega))]
    | succ i =>
      rw [pack, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hr,
        Nat.div_eq_of_lt (hf 0 (by omega)), Nat.zero_add]
      exact ih (fun j => f (j+1)) (fun j hj => hf (j+1) (by omega)) i (by omega)
theorem lane_pack (width n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2^width)
    (i : ℕ) (hi : i < n) : lane width (pack (2^width) n f) i = f i := by
  rw [lane, Nat.shiftRight_eq_div_pow, pow_mul]
  exact pack_digit (by positivity) n f hf i hi
theorem pack_lt_pow {r : ℕ} (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < r) :
    pack r n f < r^n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have ht := ih (fun i => f (i+1)) (fun i hi => hf (i+1) (by omega))
    have hm := Nat.mul_le_mul_left r (Nat.succ_le_of_lt ht)
    rw [pack,pow_succ']
    rw [Nat.mul_succ] at hm
    have hzero := hf 0 (by omega)
    omega
theorem eq_pack_of_digits {r : ℕ} (hr : 0 < r) (n x : ℕ) (f : ℕ → ℕ)
    (hx : x < r^n) (hd : ∀ i < n, x/r^i % r = f i) : x = pack r n f := by
  induction n generalizing x f with
  | zero => simp only [pow_zero] at hx; simp [pack,show x=0 by omega]
  | succ n ih =>
    have hlow : x % r = f 0 := by simpa using hd 0 (by omega)
    have ht : x/r < r^n := (Nat.div_lt_iff_lt_mul hr).2 (by simpa [pow_succ] using hx)
    have htail : x/r = pack r n (fun i => f (i+1)) := by
      apply ih _ _ ht
      intro i hi
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact hd (i+1) (by omega)
    rw [pack,← hlow,← htail]
    exact (Nat.mod_add_div x r).symm
theorem mix_pack (r n a c bias : ℕ) (f g : ℕ → ℕ) :
    a*pack r n f + c*pack r n g + pack r n (fun _ => bias) =
      pack r n (fun i => a*f i+c*g i+bias) := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack]
    rw [← ih (fun i => f (i+1)) (fun i => g (i+1))]
    ring
theorem pack_zero (r n : ℕ) : pack r n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pack,ih]
theorem pack_constant (r n value : ℕ) :
    pack r n (fun _ => value) = value*(∑ i ∈ Finset.range n, r^i) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,ih,geom_sum_succ]
    ring
theorem repeated_closed (width n value : ℕ) (hw : 0 < width) :
    repeated width n value = value*((2^(width*n)-1)/(2^width-1)) := by
  let r : ℕ := 2^width
  have hr : 1 < r := one_lt_pow₀ (by decide) (by omega)
  have hd : 0 < r-1 := by omega
  change pack r n (fun _ => value) = _
  rw [pack_constant,pow_mul]
  change value*(∑ i ∈ Finset.range n, r^i) = value*((r^n-1)/(r-1))
  rw [← geom_sum_mul_of_one_le hr.le n, Nat.mul_div_cancel _ hd]
theorem lane_mix (width n a c : ℕ) (f g : ℕ → ℕ)
    (h : ∀ i < n, a*f i + c*g i < 2^width) (i : ℕ) (hi : i < n) :
    lane width (a*pack (2^width) n f + c*pack (2^width) n g) i = a*f i+c*g i := by
  have hm := mix_pack (2^width) n a c 0 f g
  simp only [pack_zero,Nat.add_zero] at hm
  rw [hm]
  exact lane_pack width n _ h i hi
theorem lane_and (width x y i : ℕ) :
    lane width (x &&& y) i = (lane width x i &&& lane width y i) := by
  unfold lane
  rw [Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]
theorem lane_shift_mask (width drop keep n x i : ℕ) (hfit : drop+keep ≤ width) (hi : i < n) :
    lane width ((x >>> drop) &&& repeated width n (2^keep-1)) i =
      (lane width x i / 2^drop) % 2^keep := by
  have hkw : 2^keep ≤ (2:ℕ)^width := Nat.pow_le_pow_right (by decide) (by omega)
  have hsmall : (2:ℕ)^keep-1 < 2^width := by
    have hpos : 0 < (2:ℕ)^keep := by positivity
    omega
  have hdiv : (2:ℕ)^keep ∣ 2^width := pow_dvd_pow _ (by omega)
  have hdiv' : (2:ℕ)^drop * 2^keep ∣ 2^width := by
    rw [← pow_add]
    exact pow_dvd_pow _ hfit
  rw [lane_and, repeated, lane_pack width n _ (fun _ _ => hsmall) i hi,
    Nat.and_two_pow_sub_one_eq_mod]
  unfold lane
  rw [← Nat.shiftRight_add, Nat.add_comm drop (width*i), Nat.shiftRight_add,
    Nat.mod_mod_of_dvd _ hdiv,Nat.shiftRight_eq_div_pow (x >>> (width*i)) drop,
    ← Nat.mod_mul_right_div_self (x >>> (width*i)) (2^drop) (2^keep),
    ← Nat.mod_mul_right_div_self ((x >>> (width*i)) % 2^width) (2^drop) (2^keep),
    Nat.mod_mod_of_dvd _ hdiv']
def roundedMix (width drop keep n a c bias old neighbor : ℕ) : ℕ :=
  ((a*old + c*neighbor + repeated width n bias) >>> drop) &&&
    repeated width n (2^keep-1)
theorem roundedMix_lane (width drop keep n a c bias : ℕ) (f g : ℕ → ℕ)
    (hfit : drop+keep ≤ width) (hcarry : ∀ i < n, a*f i+c*g i+bias < 2^width)
    (i : ℕ) (hi : i < n) :
    lane width (roundedMix width drop keep n a c bias
      (pack (2^width) n f) (pack (2^width) n g)) i =
      ((a*f i+c*g i+bias)/2^drop) % 2^keep := by
  unfold roundedMix
  rw [lane_shift_mask width drop keep n _ i hfit hi, repeated, mix_pack,
    lane_pack width n _ hcarry i hi]
theorem roundedMix_full_lane (drop keep n a c bias : ℕ) (f g : ℕ → ℕ)
    (hcarry : ∀ i < n, a*f i+c*g i+bias < 2^(drop+keep)) (i : ℕ) (hi : i < n) :
    lane (drop+keep) (roundedMix (drop+keep) drop keep n a c bias
      (pack (2^(drop+keep)) n f) (pack (2^(drop+keep)) n g)) i =
      (a*f i+c*g i+bias)/2^drop := by
  rw [roundedMix_lane _ _ _ _ _ _ _ f g le_rfl hcarry i hi, Nat.mod_eq_of_lt]
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (2:ℕ)^drop)).2
  simpa only [pow_add,Nat.mul_comm] using hcarry i hi
theorem roundedMix_eq_pack (width drop keep n a c bias : ℕ) (f g : ℕ → ℕ)
    (hfit : drop+keep ≤ width) (hcarry : ∀ i < n, a*f i+c*g i+bias < 2^width) :
    roundedMix width drop keep n a c bias (pack (2^width) n f) (pack (2^width) n g) =
      pack (2^width) n (fun i => ((a*f i+c*g i+bias)/2^drop) % 2^keep) := by
  apply eq_pack_of_digits (by positivity)
  · apply Nat.lt_of_le_of_lt Nat.and_le_right
    apply pack_lt_pow
    intro i _
    have hp : 0 < (2:ℕ)^keep := by positivity
    have hle : (2:ℕ)^keep ≤ 2^width := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · intro i hi
    simpa only [lane,Nat.shiftRight_eq_div_pow,pow_mul] using
      roundedMix_lane width drop keep n a c bias f g hfit hcarry i hi
theorem mix96_floor (n a c : ℕ) (f g : ℕ → ℕ)
    (hc : ∀ i < n, a*f i+c*g i < 2^96) (i : ℕ) (hi : i < n) :
    lane 96 (roundedMix 96 40 56 n a c 0 (pack (2^96) n f) (pack (2^96) n g)) i =
      (a*f i+c*g i)/2^40 := by
  simpa only [Nat.add_zero] using roundedMix_full_lane 40 56 n a c 0 f g
    (by simpa only [Nat.add_zero] using hc) i hi
theorem mix96_ceil (n a c : ℕ) (f g : ℕ → ℕ)
    (hc : ∀ i < n, a*f i+c*g i+(2^40-1) < 2^96) (i : ℕ) (hi : i < n) :
    lane 96 (roundedMix 96 40 56 n a c (2^40-1) (pack (2^96) n f) (pack (2^96) n g)) i =
      (a*f i+c*g i+(2^40-1))/2^40 :=
  roundedMix_full_lane 40 56 n a c (2^40-1) f g hc i hi
private theorem padded_div_is_ceil (x q : ℕ) (hq : 0 < q) :
    (x+(q-1))/q = x ⌈/⌉ q := by
  rw [Nat.ceilDiv_eq_add_pred_div, Nat.add_sub_assoc (by omega : 1 ≤ q)]
theorem mix96_ceilDiv (n a c : ℕ) (f g : ℕ → ℕ)
    (hc : ∀ i < n, a*f i+c*g i+(2^40-1) < 2^96) (i : ℕ) (hi : i < n) :
    lane 96 (roundedMix 96 40 56 n a c (2^40-1) (pack (2^96) n f) (pack (2^96) n g)) i =
      (a*f i+c*g i) ⌈/⌉ 2^40 :=
  (mix96_ceil n a c f g hc i hi).trans (padded_div_is_ceil _ _ (by positivity))
end PowerfulDensity.PackedMix
end

section
namespace PowerfulDensity.Grid
def LinearThresholds (k i n d : ℕ) : Prop :=
  ∀ t ≤ n, threshold k (i+t) = threshold k i + t*d
def PredecessorRun (k i n w stride : ℕ) : Prop :=
  ∀ t ≤ n,
    lowerIndex k (threshold k (i+t)-w) = lowerIndex k (threshold k i-w) + t*stride ∧
    upperIndex k (threshold k (i+t)-w) = upperIndex k (threshold k i-w) + t*stride
theorem linearThresholds_first (k i n : ℕ) (hend : i+n < 2^k) : LinearThresholds k i n 1 := by
  intro t ht
  simp [threshold, (by omega : i+t < 2^k), (by omega : i < 2^k)]
theorem linearThresholds_octave (k e j n : ℕ) (hend : j+n < 2^k) :
    LinearThresholds k ((e+1)*2^k+j) n (2^e) := by
  intro t ht
  rw [Nat.add_assoc, octave k e (j+t) (by omega), octave k e j (by omega)]
  ring
private theorem first_indices (k x : ℕ) (hx : x < 2^k) :
    lowerIndex k x = x ∧ upperIndex k x = x := by
  simp [upperIndex, lowerIndex, threshold, hx]
theorem octave_indices (k e x : ℕ) (hlo : 2^k*2^e ≤ x) (hhi : x < (2*2^k)*2^e) :
    lowerIndex k x = e*2^k+x/2^e ∧
    upperIndex k x = e*2^k+x/2^e + (if x%2^e=0 then 0 else 1) := by
  have hK : 0 < 2^k := pow_pos (by decide) _
  have hH : 0 < 2^e := pow_pos (by decide) _
  have hKx : 2^k ≤ x := (Nat.le_mul_of_pos_right _ hH).trans hlo
  have hx : 0 < x := hK.trans_le hKx
  have lo : k+e ≤ x.log2 := (Nat.le_log2 hx.ne').mpr (by simpa only [pow_add] using hlo)
  have hi : ¬ k+e+1 ≤ x.log2 := by
    intro hb
    have h := (Nat.le_log2 hx.ne').mp hb
    rw [pow_succ, pow_add] at h
    have heq : 2^k*2^e*2 = (2*2^k)*2^e := by ring
    omega
  have hlog : x.log2-k=e := by omega
  have ilow : lowerIndex k x = e*2^k+x/2^e := by
    simp only [lowerIndex, if_neg (not_lt.mpr hKx), hlog]
  have hqlo := (Nat.le_div_iff_mul_le hH).mpr hlo
  have hqhi := (Nat.div_lt_iff_lt_mul hH).mpr hhi
  let j := x/2^e-2^k
  have hj : j < 2^k := by dsimp [j]; omega
  have hq : x/2^e = 2^k+j := by dsimp [j]; omega
  have ht : threshold k (lowerIndex k x) = x/2^e*2^e := by
    have he : e*2^k+x/2^e = (e+1)*2^k+j := by rw [hq]; ring
    rw [ilow, he, octave k e j hj, ← hq]
  have hrem : x/2^e*2^e < x ↔ x%2^e ≠ 0 := by
    have H := Nat.mod_add_div x (2^e)
    rw [Nat.mul_comm (2^e) _] at H
    omega
  refine ⟨ilow,?_⟩
  change (if threshold k (lowerIndex k x) < x then lowerIndex k x + 1 else lowerIndex k x) = _
  rw [ht]
  by_cases hm : x%2^e=0
  · have hnot : ¬ x/2^e*2^e < x := fun h => (hrem.mp h) hm
    simp only [if_neg hnot, if_pos hm, Nat.add_zero, ilow]
  · simp only [if_pos (hrem.mpr hm), if_neg hm, ilow]
private theorem residual_linear (k i n d w : ℕ) (h : LinearThresholds k i n d)
    (hw : w ≤ threshold k i) (t : ℕ) (ht : t ≤ n) :
    threshold k (i+t)-w = threshold k i-w+t*d := by
  rw [h t ht]
  omega
theorem clamped_indices (k i n d w : ℕ) (h : LinearThresholds k i n d)
    (hend : threshold k (i+n) ≤ w) (t : ℕ) (ht : t ≤ n) :
    lowerIndex k (threshold k (i+t)-w) = 0 ∧ upperIndex k (threshold k (i+t)-w) = 0 := by
  rw [h n le_rfl] at hend
  have htd := Nat.mul_le_mul_right d ht
  rw [h t ht, Nat.sub_eq_zero_of_le (by omega : threshold k i+t*d ≤ w)]
  exact first_indices k 0 (pow_pos (by decide) _)
theorem predecessorRun_first (k i n d w : ℕ) (h : LinearThresholds k i n d)
    (hw : w ≤ threshold k i) (hend : threshold k (i+n)-w < 2^k) :
    PredecessorRun k i n w d := by
  rw [residual_linear k i n d w h hw n le_rfl] at hend
  intro t ht
  have htd := Nat.mul_le_mul_right d ht
  rw [residual_linear k i n d w h hw t ht]
  have a := first_indices k (threshold k i-w) (by omega)
  have b := first_indices k (threshold k i-w+t*d) (by omega)
  rw [a.1,a.2,b.1,b.2]
  exact ⟨rfl,rfl⟩
theorem predecessorRun_octave (k i n d w e : ℕ) (h : LinearThresholds k i n d)
    (hd : 2^e ∣ d) (hlo : 2^k*2^e ≤ threshold k i-w)
    (hhi : threshold k (i+n)-w < (2*2^k)*2^e) :
    PredecessorRun k i n w (d/2^e) := by
  have hH : 0 < 2^e := pow_pos (by decide) _
  have hpos : 0 < 2^k*2^e := Nat.mul_pos (pow_pos (by decide) _) hH
  have hw : w ≤ threshold k i := by omega
  let x := threshold k i-w
  change 2^k*2^e ≤ x at hlo
  rw [residual_linear k i n d w h hw n le_rfl] at hhi
  change x+n*d < (2*2^k)*2^e at hhi
  intro t ht
  rw [residual_linear k i n d w h hw t ht]
  have htd := Nat.mul_le_mul_right d ht
  have a := octave_indices k e x hlo (by omega)
  have b := octave_indices k e (x+t*d) (by omega) (by omega)
  have hf : t*d = (t*(d/2^e))*2^e := by rw [Nat.mul_assoc, Nat.div_mul_cancel hd]
  have hdiv : (x+t*d)/2^e = x/2^e+t*(d/2^e) := by
    rw [hf, Nat.add_mul_div_right _ _ hH]
  have hmod : (x+t*d)%2^e = x%2^e := by rw [hf, Nat.add_mul_mod_self_right]
  change lowerIndex k (x+t*d) = lowerIndex k x+t*(d/2^e) ∧
    upperIndex k (x+t*d) = upperIndex k x+t*(d/2^e)
  rw [a.1,a.2,b.1,b.2,hdiv,hmod]
  constructor <;> omega
theorem octave_to_octave_run (k et es j n w : ℕ) (hj : j+n < 2^k) (he : es ≤ et)
    (hlo : 2^k*2^es ≤ threshold k ((et+1)*2^k+j)-w)
    (hhi : threshold k ((et+1)*2^k+j+n)-w < (2*2^k)*2^es) :
    PredecessorRun k ((et+1)*2^k+j) n w (2^et/2^es) :=
  predecessorRun_octave _ _ _ _ _ _ (linearThresholds_octave k et j n hj)
    (pow_dvd_pow 2 he) hlo hhi
end PowerfulDensity.Grid
end

section
namespace PowerfulDensity.Grid
inductive SourceBand where
  | clamped
  | first
  | octave (e : ℕ)
deriving DecidableEq, Repr
structure LookupRun where
  start : ℕ
  span : ℕ
  targetOctave : Option ℕ
  source : SourceBand
  firstLower : ℕ
  firstUpper : ℕ
  stride : ℕ
deriving DecidableEq, Repr
private def targetStep : Option ℕ → ℕ
  | none => 1
  | some e => 2^e
private def targetOK (k i n : ℕ) : Option ℕ → Bool
  | none => decide (i+n < 2^k)
  | some e => decide ((e+1)*2^k ≤ i ∧ (i-(e+1)*2^k)+n < 2^k)
private def sourceOK (k i n w d stride : ℕ) : SourceBand → Bool
  | .clamped => decide (threshold k (i+n) ≤ w ∧ stride = 0)
  | .first => decide (w ≤ threshold k i ∧ threshold k (i+n)-w < 2^k ∧ stride = d)
  | .octave e => decide (2^e ∣ d ∧ 2^k*2^e ≤ threshold k i-w ∧
      threshold k (i+n)-w < (2*2^k)*2^e ∧ stride = d/2^e)
def checkLookupRun (k w : ℕ) (r : LookupRun) : Bool :=
  targetOK k r.start r.span r.targetOctave &&
    (sourceOK k r.start r.span w (targetStep r.targetOctave) r.stride r.source &&
      decide (r.firstLower = lowerIndex k (threshold k r.start-w) ∧
        r.firstUpper = upperIndex k (threshold k r.start-w)))
private theorem targetOK_sound (k i n : ℕ) (o : Option ℕ) (h : targetOK k i n o = true) :
    LinearThresholds k i n (targetStep o) := by
  cases o with
  | none => exact linearThresholds_first k i n (of_decide_eq_true h)
  | some e =>
    have H : (e+1)*2^k ≤ i ∧ (i-(e+1)*2^k)+n < 2^k := of_decide_eq_true h
    have he : (e+1)*2^k+(i-(e+1)*2^k) = i := by omega
    simpa only [he,targetStep] using linearThresholds_octave k e (i-(e+1)*2^k) n H.2
private theorem sourceOK_sound (k i n w d stride : ℕ) (b : SourceBand)
    (H : LinearThresholds k i n d) (h : sourceOK k i n w d stride b = true) :
    PredecessorRun k i n w stride := by
  cases b with
  | clamped =>
    have hs : threshold k (i+n) ≤ w ∧ stride=0 := of_decide_eq_true h
    intro t ht
    have hstart := clamped_indices k i n d w H hs.1 0 (Nat.zero_le _)
    simp only [Nat.add_zero] at hstart
    have hpoint := clamped_indices k i n d w H hs.1 t ht
    simp only [hs.2, Nat.mul_zero, Nat.add_zero, hstart.1, hstart.2]
    exact hpoint
  | first =>
    have hs : w ≤ threshold k i ∧ threshold k (i+n)-w < 2^k ∧ stride=d :=
      of_decide_eq_true h
    rw [hs.2.2]
    exact predecessorRun_first k i n d w H hs.1 hs.2.1
  | octave e =>
    have hs : 2^e ∣ d ∧ 2^k*2^e ≤ threshold k i-w ∧
        threshold k (i+n)-w < (2*2^k)*2^e ∧ stride=d/2^e := of_decide_eq_true h
    rw [hs.2.2.2]
    exact predecessorRun_octave k i n d w e H hs.1 hs.2.1 hs.2.2.1
theorem checkLookupRun_sound (k w : ℕ) (r : LookupRun) (h : checkLookupRun k w r = true)
    (t : ℕ) (ht : t ≤ r.span) :
    lowerIndex k (threshold k (r.start+t)-w) = r.firstLower+t*r.stride ∧
    upperIndex k (threshold k (r.start+t)-w) = r.firstUpper+t*r.stride := by
  simp only [checkLookupRun, Bool.and_eq_true] at h
  have hfirst : r.firstLower = lowerIndex k (threshold k r.start-w) ∧
      r.firstUpper = upperIndex k (threshold k r.start-w) := of_decide_eq_true h.2.2
  rw [hfirst.1,hfirst.2]
  exact sourceOK_sound _ _ _ _ _ _ _ (targetOK_sound _ _ _ _ h.1) h.2.1 t ht
def checkLookupCover (k w stop : ℕ) : ℕ → List LookupRun → Bool
  | first, [] => decide (first=stop)
  | first, r::rs => decide (r.start=first) &&
    (checkLookupRun k w r && checkLookupCover k w stop (r.start+r.span+1) rs)
theorem checkLookupCover_sound (k w stop first : ℕ) (rs : List LookupRun)
    (h : checkLookupCover k w stop first rs = true) {i : ℕ} (hi : first ≤ i) (hlt : i < stop) :
    ∃ r ∈ rs, ∃ t ≤ r.span, i = r.start+t ∧
      lowerIndex k (threshold k i-w) = r.firstLower+t*r.stride ∧
      upperIndex k (threshold k i-w) = r.firstUpper+t*r.stride := by
  induction rs generalizing first with
  | nil =>
    have : first=stop := of_decide_eq_true h
    omega
  | cons r rs ih =>
    simp only [checkLookupCover,Bool.and_eq_true] at h
    have hr : r.start=first := of_decide_eq_true h.1
    by_cases hhere : i ≤ r.start+r.span
    · have ht : i-r.start ≤ r.span := by omega
      have he : i=r.start+(i-r.start) := by omega
      have hp := checkLookupRun_sound k w r h.2.1 (i-r.start) ht
      rw [← he] at hp
      exact ⟨r,List.mem_cons_self, i-r.start,ht,he,hp⟩
    · obtain ⟨c,hc,t,ht,he,hp⟩ := ih (r.start+r.span+1) h.2.2 (by omega)
      exact ⟨c,List.mem_cons_of_mem _ hc,t,ht,he,hp⟩
end PowerfulDensity.Grid
end

section
namespace PowerfulDensity.Grid
open PackedGather
def sourceIndex (upper : Bool) (k x : ℕ) : ℕ :=
  if upper then upperIndex k x else lowerIndex k x
def packedLookupRun (upper : Bool) (r : LookupRun) : Run :=
  (if upper then r.firstUpper else r.firstLower, r.stride, r.span+1)
theorem checked_runIndex (k w stop first : ℕ) (rs : List LookupRun) (upper : Bool) (j : ℕ)
    (h : checkLookupCover k w stop first rs = true) (hj : first+j < stop) :
    runIndex (rs.map (packedLookupRun upper)) j =
      some (sourceIndex upper k (threshold k (first+j)-w)) := by
  induction rs generalizing first j with
  | nil =>
    have : first=stop := of_decide_eq_true h
    omega
  | cons r rs ih =>
    simp only [checkLookupCover, Bool.and_eq_true] at h
    have hr : r.start=first := of_decide_eq_true h.1
    change (if j < r.span+1 then
        some ((if upper then r.firstUpper else r.firstLower)+r.stride*j)
      else runIndex (rs.map (packedLookupRun upper)) (j-(r.span+1))) = _
    by_cases hhere : j < r.span+1
    · rw [if_pos hhere, ← hr]
      have H := checkLookupRun_sound k w r h.2.1 j (by omega)
      cases upper <;> simp [sourceIndex, H.1, H.2, Nat.mul_comm]
    · rw [if_neg hhere]
      have he : (r.start+r.span+1)+(j-(r.span+1)) = first+j := by omega
      simpa only [he] using ih (r.start+r.span+1) (j-(r.span+1)) h.2.2 (by omega)
theorem getLane_checked_gather (k w stop first : ℕ) (rs : List LookupRun) (upper : Bool)
    (x j : ℕ) (h : checkLookupCover k w stop first rs = true) (hj : first+j < stop)
    (hlen : ∀ r ∈ rs, r.span+1 ≤ 2^14) :
    getLane (gather x (rs.map (packedLookupRun upper))) j =
      getLane x (sourceIndex upper k (threshold k (first+j)-w)) := by
  have hs : ∀ s ∈ rs.map (packedLookupRun upper), s.2.2 ≤ 2^14 := by
    intro s hs
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    exact hlen r hr
  rw [getLane_gather x _ hs, checked_runIndex k w stop first rs upper j h hj]
end PowerfulDensity.Grid
end

section
namespace PowerfulDensity.Grid
def makeLookupRun (k w stop i : ℕ) : LookupRun := Id.run do
  let K := 2^k
  let target := if i < K then none else some (i/K-1)
  let step := 2^(target.getD 0)
  let x := threshold k i
  let y := x-w
  let room := min (stop-1-i) (K-1-i%K)
  let first := lowerIndex k y
  let last := upperIndex k y
  if x ≤ w then
    return ⟨i, min room ((w-x)/step), target, .clamped, first, last, 0⟩
  if y < K then
    return ⟨i, min room ((K-1-y)/step), target, .first, first, last, step⟩
  let e := y.log2-k
  let width := 2^e
  return ⟨i, min room ((2*K*width-1-y)/step), target, .octave e,
    first, last, step/width⟩
def makeLookupCover (k w stop : ℕ) : ℕ → ℕ → List LookupRun
  | 0, _ => []
  | fuel+1, i => if stop ≤ i then [] else
      let r := makeLookupRun k w stop i
      r :: makeLookupCover k w stop fuel (i+r.span+1)
def generatedLookupOK (k w stop fuel : ℕ) : Bool :=
  checkLookupCover k w stop 0 (makeLookupCover k w stop fuel 0)
theorem generatedLookup_sound (k w stop fuel i : ℕ) (hi : i < stop)
    (h : generatedLookupOK k w stop fuel = true) :
    ∃ r ∈ makeLookupCover k w stop fuel 0, ∃ t ≤ r.span, i = r.start+t ∧
      lowerIndex k (threshold k i-w) = r.firstLower+t*r.stride ∧
      upperIndex k (threshold k i-w) = r.firstUpper+t*r.stride :=
  checkLookupCover_sound k w stop 0 _ h (Nat.zero_le i) hi
end PowerfulDensity.Grid
end

section
namespace PowerfulDensity.PackedRow
open FixedLog (Interval value)
open Prefix (Outcome Stage)
open PackedGather (getLane)
theorem grid_strictMono (k : ℕ) : StrictMono (Grid.threshold k) := by
  apply strictMono_nat_of_lt_succ
  intro i
  let K := 2^k
  have hK : 0 < K := pow_pos (by decide) _
  by_cases h : i < K
  · have ht : Grid.threshold k i = i := if_pos h
    rw [ht]
    by_cases h' : i+1 < K
    · rw [show Grid.threshold k (i+1) = i+1 from if_pos h']; omega
    · have he : i+1 = (0+1)*2^k+0 := by simp only [zero_add,one_mul,add_zero]; change i+1=K; omega
      rw [he,Grid.octave k 0 0 hK]
      simpa [K] using h
  · let e := i/K-1
    let j := i%K
    have hj : j < 2^k := Nat.mod_lt _ hK
    have hd : 0 < i/K := Nat.div_pos (by omega) hK
    have he : i=(e+1)*2^k+j := by
      have he' : e+1=i/K := by dsimp [e]; omega
      rw [he']
      simpa only [j,K,Nat.mul_comm] using (Nat.div_add_mod i K).symm
    rw [he,Grid.octave k e j hj]
    by_cases hj' : j+1 < 2^k
    · rw [Nat.add_assoc,Grid.octave k e (j+1) hj']
      exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by decide) _)
    · have hjK : j+1=2^k := by omega
      have hnext : (e+1)*2^k+j+1 = ((e+1)+1)*2^k+0 := by
        rw [Nat.add_assoc,hjK,add_zero]; ring
      rw [hnext,Grid.octave k (e+1) 0 hK,add_zero,pow_succ]
      have hh : 2^k+j < 2^k*2 := by omega
      simpa only [Nat.mul_assoc,Nat.mul_comm (2:ℕ) (2^e)] using
        Nat.mul_lt_mul_of_pos_right hh (pow_pos (by decide) e : 0<2^e)
theorem grid_predecessors {k i a : ℕ} (ha : a ≤ Grid.threshold k i) :
    Grid.lowerIndex k a ≤ i ∧ Grid.upperIndex k a ≤ i := by
  have lo := (grid_strictMono k).le_iff_le.mp ((Grid.enclosing_indices k a).1.trans ha)
  refine ⟨lo,?_⟩
  by_cases h : Grid.threshold k (Grid.lowerIndex k a) < a
  · have hlt := (grid_strictMono k).lt_iff_lt.mp (h.trans_le ha)
    rw [Grid.upperIndex,if_pos h]; omega
  · simpa only [Grid.upperIndex,if_neg h] using lo
theorem grid_source_exact (up : Bool) (k i : ℕ) :
    Grid.sourceIndex up k (Grid.threshold k i) = i := by
  let y := Grid.threshold k i
  have h := Grid.index_bracket k y
  have h1 := (grid_strictMono k).le_iff_le.mp h.1
  have h2 := (grid_strictMono k).lt_iff_lt.mp h.2
  have he : Grid.lowerIndex k y = i := by omega
  change Grid.sourceIndex up k y = i
  cases up <;> simp [Grid.sourceIndex,Grid.upperIndex,he,y]
def endpoint (lo : Bool) (a : Interval) : ℕ := if lo then a.lo else a.hi
def neighbors (lo : Bool) (k n fuel w : ℕ) :=
  (Grid.makeLookupCover k w n fuel 0).map (Grid.packedLookupRun lo)
def fetch (lo : Bool) (k n fuel w old : ℕ) :=
  if w=0 then old else PackedGather.gather old (neighbors lo k n fuel w)
def weightedWord (lo : Bool) (k n fuel old : ℕ) (st : Stage) :=
  ∑ i : Fin st.outcomes.length, endpoint lo (st.outcomes.get i).probability *
    fetch lo k n fuel (endpoint lo (st.outcomes.get i).weight) old
def weightedLane (lo : Bool) (k old : ℕ) (st : Stage) (j : ℕ) :=
  ∑ i : Fin st.outcomes.length, endpoint lo (st.outcomes.get i).probability *
    getLane old (Grid.sourceIndex lo k (Grid.threshold k j-endpoint lo (st.outcomes.get i).weight))
def RunsOK (lo : Bool) (k n fuel : ℕ) (st : Stage) : Prop :=
  ∀ i : Fin st.outcomes.length, let w := endpoint lo (st.outcomes.get i).weight
    w ≠ 0 → Grid.generatedLookupOK k w n fuel = true
private theorem cover_length (k w n first : ℕ) (ls : List Grid.LookupRun) (lo : Bool)
    (h : Grid.checkLookupCover k w n first ls = true) :
    first+PackedGather.runLength (ls.map (Grid.packedLookupRun lo)) = n := by
  induction ls generalizing first with
  | nil => simpa [Grid.checkLookupCover,PackedGather.runLength] using h
  | cons r rs ih =>
    simp only [Grid.checkLookupCover,Bool.and_eq_true] at h
    have h1 : r.start=first := of_decide_eq_true h.1
    have h2 := ih (r.start+r.span+1) h.2.2
    change first+(r.span+1+PackedGather.runLength (rs.map (Grid.packedLookupRun lo)))=n
    omega
private theorem mem_run_length {r : PackedGather.Run} {ls} (h : r ∈ ls) :
    r.2.2 ≤ PackedGather.runLength ls := by
  induction ls with
  | nil => simp at h
  | cons a as ih =>
    rcases List.mem_cons.mp h with e|h'
    · subst r; exact Nat.le_add_right _ _
    · exact (ih h').trans (Nat.le_add_left _ _)
private theorem fetch_spec (lo : Bool) (k n fuel w old : ℕ) (hn : n ≤ 2^14)
    (hw : w ≠ 0 → Grid.generatedLookupOK k w n fuel = true) (hold : old < PackedGather.span n) :
    fetch lo k n fuel w old < PackedGather.span n ∧
      ∀ j < n, getLane (fetch lo k n fuel w old) j =
        getLane old (Grid.sourceIndex lo k (Grid.threshold k j-w)) := by
  by_cases h : w=0
  · subst w
    simp [fetch,grid_source_exact,hold]
  · rw [fetch,if_neg h]
    let rs := Grid.makeLookupCover k w n fuel 0
    have hc : Grid.checkLookupCover k w n 0 rs = true := hw h
    have hlen : PackedGather.runLength (rs.map (Grid.packedLookupRun lo)) = n := by
      simpa only [zero_add] using cover_length k w n 0 rs lo hc
    have hrun (r) (hr : r ∈ rs) : r.span+1 ≤ 2^14 := by
      have ha := mem_run_length (List.mem_map_of_mem (f := Grid.packedLookupRun lo) hr)
      rw [hlen] at ha
      exact ha.trans hn
    constructor
    · have hg := PackedGather.gather_lt old (rs.map (Grid.packedLookupRun lo)) (by
        intro s hs; obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs; exact hrun r hr)
      simpa only [hlen,neighbors,rs] using hg
    · intro j hj
      simpa only [zero_add,neighbors,rs] using Grid.getLane_checked_gather k w n 0 rs lo old j hc (by omega) hrun
private theorem pack_weighted {ι : Type} [Fintype ι] (r n : ℕ) (a : ι → ℕ) (f : ι → ℕ → ℕ) :
    (∑ g, a g * PackedMix.pack r n (f g)) =
      PackedMix.pack r n (fun i => ∑ g, a g*f g i) := by
  induction n generalizing f with
  | zero => simp [PackedMix.pack]
  | succ n ih =>
    simp only [PackedMix.pack,Nat.mul_add,Finset.sum_add_distrib]
    congr 1
    rw [← ih (fun g i => f g (i+1)),Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
theorem weightedWord_eq_pack (lo : Bool) (k n fuel old : ℕ) (st : Stage)
    (hn : n ≤ 2^14) (hold : old < PackedGather.span n) (hrun : RunsOK lo k n fuel st) :
    weightedWord lo k n fuel old st =
      PackedMix.pack PackedGather.radix n (weightedLane lo k old st) := by
  let f (i : Fin st.outcomes.length) (j : ℕ) :=
    getLane old (Grid.sourceIndex lo k (Grid.threshold k j-endpoint lo (st.outcomes.get i).weight))
  have he (i : Fin st.outcomes.length) :
      fetch lo k n fuel (endpoint lo (st.outcomes.get i).weight) old = PackedMix.pack PackedGather.radix n (f i) := by
    have H := fetch_spec lo k n fuel (endpoint lo (st.outcomes.get i).weight) old hn (hrun i) hold
    apply PackedMix.eq_pack_of_digits (by decide) _ _ _ H.1
    simpa only [f,PackedGather.getLane_eq,PackedGather.span] using H.2
  unfold weightedWord
  simp_rw [he]
  exact pack_weighted _ _ _ _
theorem getLane_weightedWord (lo : Bool) (k n fuel old : ℕ) (st : Stage) (hn : n ≤ 2^14)
    (hold : old < PackedGather.span n) (hrun : RunsOK lo k n fuel st)
    (hc : ∀ i<n, weightedLane lo k old st i < PackedGather.radix) (j : ℕ) (hj : j<n) :
    getLane (weightedWord lo k n fuel old st) j = weightedLane lo k old st j := by
  rw [weightedWord_eq_pack lo k n fuel old st hn hold hrun]
  exact PackedMix.lane_pack 96 n _ hc j hj
structure Row where
  lo : ℕ
  hi : ℕ
deriving DecidableEq, Repr
def Sound (Q k n : ℕ) (base : Finset ℕ) (row : Row) : Prop :=
  ∀ j<n, (getLane row.lo j : ℝ)/Q ≤ primeSurvival true base (value (Grid.threshold k j)) ∧
    primeSurvival true base (value (Grid.threshold k j)) ≤ (getLane row.hi j : ℝ)/Q
def Rounding (Q k n fuel : ℕ) (st : Stage) (old next : Row) : Prop :=
  ∀ j<n, (if Grid.threshold k j = 0 then getLane next.lo j ≤ Q else
      getLane next.lo j ≤ getLane (weightedWord true k n fuel old.lo st) j / Q) ∧
    (if Grid.threshold k j = 0 then Q ≤ getLane next.hi j else
      min Q (FixedLog.ceilDiv (getLane (weightedWord false k n fuel old.hi st) j) Q) ≤ getLane next.hi j)
structure Step (Q k n fuel : ℕ) (st : Stage) (old next : Row) : Prop where
  oldLo : old.lo < PackedGather.span n
  oldHi : old.hi < PackedGather.span n
  runsLo : RunsOK true k n fuel st
  runsHi : RunsOK false k n fuel st
  carryLo : ∀ j<n, weightedLane true k old.lo st j < PackedGather.radix
  carryHi : ∀ j<n, weightedLane false k old.hi st j < PackedGather.radix
  rounding : Rounding Q k n fuel st old next
theorem step_sound {Q k n fuel : ℕ} (hQ : 0<Q) (hn : n≤2^14) (st : Stage) (base : Finset ℕ)
    (hb : ∀ p ∈ base, Nat.Prime p) (hp : st.prime.Prime) (hf : st.prime ∉ base)
    (cov : Prefix.Partition Q st) {old next : Row} (ha : Sound Q k n base old)
    (H : Step Q k n fuel st old next) : Sound Q k n (insert st.prime base) next := by
  intro j hj
  let t := Grid.threshold k j
  have hh (a : ℕ) (h : a ≤ t) := grid_predecessors h
  have old_bounds (a : ℕ) (h : a ≤ t) :
      (getLane old.lo (Grid.upperIndex k a) : ℝ)/Q ≤ primeSurvival true base (value (Grid.threshold k (Grid.upperIndex k a))) ∧
        primeSurvival true base (value (Grid.threshold k (Grid.lowerIndex k a))) ≤ (getLane old.hi (Grid.lowerIndex k a) : ℝ)/Q :=
    ⟨(ha _ ((hh a h).2.trans_lt hj)).1,(ha _ ((hh a h).1.trans_lt hj)).2⟩
  have vv : Prefix.Valid Q base [st] := Prefix.Valid.cons hp hf cov Prefix.Valid.nil
  have H1 := Prefix.conditioned_bounds hQ k t base hb (fun i => getLane old.lo i)
    (fun i => getLane old.hi i) old_bounds [st] vv t t (value t) le_rfl le_rfl le_rfl le_rfl
  have A := H.rounding j hj
  by_cases hz : t=0
  · have h0 : Grid.threshold k j = 0 := hz
    simp only [if_pos h0] at A
    have hb' : ∀ p ∈ insert st.prime base, Nat.Prime p := by
      intro p hp'; rcases Finset.mem_insert.mp hp' with rfl|h; exact hp; exact hb p h
    rw [h0,show value 0 = 0 by simp [value],primeSurvival_closed_of_nonpos _ hb' le_rfl]
    have hqr : (0:ℝ)<Q := by exact_mod_cast hQ
    exact ⟨(div_le_one hqr).mpr (by exact_mod_cast A.1),
      (one_le_div hqr).mpr (by exact_mod_cast A.2)⟩
  · have h0 : Grid.threshold k j ≠ 0 := hz
    simp only [if_neg h0] at A
    rw [getLane_weightedWord true k n fuel _ st hn H.oldLo H.runsLo H.carryLo j hj,
      getLane_weightedWord false k n fuel _ st hn H.oldHi H.runsHi H.carryHi j hj] at A
    have E1 : Prefix.lower Q k (fun i => getLane old.lo i) [st] t = weightedLane true k old.lo st j / Q := by
      simp only [Prefix.lower,if_neg hz,weightedLane,endpoint,if_true,Grid.sourceIndex,t]
    have E2 : Prefix.upper Q k (fun i => getLane old.hi i) [st] t =
        min Q (FixedLog.ceilDiv (weightedLane false k old.hi st j) Q) := by
      simp only [Prefix.upper,if_neg hz,weightedLane,endpoint,Bool.false_eq_true,if_false,Grid.sourceIndex,t]
    rw [E1,E2] at H1
    exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast A.1) (Nat.cast_nonneg Q)).trans H1.1,
      H1.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast A.2) (Nat.cast_nonneg Q))⟩
inductive Replay (Q k n fuel : ℕ) (seed : Row) : List Stage → Row → Prop where
  | nil : Replay Q k n fuel seed [] seed
  | cons {st ss old next} (tail : Replay Q k n fuel seed ss old)
      (transition : Step Q k n fuel st old next) : Replay Q k n fuel seed (st::ss) next
theorem valid_primes {Q base stages} (v : Prefix.Valid Q base stages)
    (hb : ∀ p ∈ base, Nat.Prime p) : ∀ p ∈ Prefix.allPrimes base stages, Nat.Prime p := by
  induction v with
  | nil => exact hb
  | cons hp _ _ _ ih =>
    intro p hh
    rcases Finset.mem_insert.mp hh with rfl|h
    · exact hp
    · exact ih p h
theorem replay_sound {Q k n fuel : ℕ} (hQ : 0<Q) (hn : n≤2^14) (base : Finset ℕ)
    (hb : ∀ p ∈ base, Nat.Prime p) (stages : List Stage) (valid : Prefix.Valid Q base stages)
    {seed result : Row} (hs : Sound Q k n base seed) (h : Replay Q k n fuel seed stages result) :
    Sound Q k n (Prefix.allPrimes base stages) result := by
  induction h with
  | nil => exact hs
  | @cons st ss old next _ ht ih =>
    cases valid with
    | cons hp fresh cover tail =>
      have hpr := valid_primes tail hb
      exact step_sound hQ hn st _ hpr hp fresh cover (ih tail) ht
end PowerfulDensity.PackedRow
end

section
namespace PowerfulDensity.PackedRow
open PackedGather (getLane radix span ones)
open Prefix (Stage)
open FixedLog (value)
def probScale : ℕ := 2^40
def lowMask (n : ℕ) := ones n*(probScale-1)
def fullMask (n : ℕ) := ones n*(2*probScale-1)
def rawRound (n total : ℕ) := (total >>> 40) &&& fullMask n
def resetZero (x : ℕ) := probScale ||| ((x >>> 96) <<< 96)
def clipUpper (n u : ℕ) :=
  let ex := u &&& (ones n*probScale)
  ex ||| ((u &&& lowMask n) &&& (lowMask n ^^^ ((ex >>> 40)*(probScale-1))))
def lowerReceiver (n total : ℕ) := resetZero (rawRound n total)
def upperReceiver (reset : Bool) (n total : ℕ) :=
  let v := clipUpper n (rawRound n (total+lowMask n))
  if reset then resetZero v else v
private theorem rep_eq (n a : ℕ) : ones n*a = PackedMix.repeated 96 n a := by
  rw [PackedGather.ones_eq_sum,PackedMix.repeated,PackedMix.pack_constant,Nat.mul_comm]
  rfl
private theorem rep_lane (n a : ℕ) (ha : a < radix) {j : ℕ} (hj : j < n) :
    getLane (ones n*a) j = a := by
  rw [Nat.mul_comm]; exact (PackedGather.repeat_spec ha n).2 j hj
private theorem rep_bound (n a : ℕ) (ha : a < radix) : ones n*a < span n := by
  rw [Nat.mul_comm]; exact (PackedGather.repeat_spec ha n).1
private theorem lane_or (a b j : ℕ) : getLane (a ||| b) j = getLane a j ||| getLane b j := by
  simp only [getLane,Nat.shiftRight_or_distrib,Nat.or_mod_two_pow]
private theorem lane_xor (a b j : ℕ) : getLane (a ^^^ b) j = getLane a j ^^^ getLane b j := by
  simp only [getLane,Nat.shiftRight_xor_distrib,Nat.xor_mod_two_pow]
private theorem lane_and (a b j : ℕ) : getLane (a &&& b) j = getLane a j &&& getLane b j :=
  PackedMix.lane_and 96 a b j
private theorem scale_pack (a n : ℕ) (f : ℕ → ℕ) :
    a*PackedMix.pack radix n f = PackedMix.pack radix n (fun i => a*f i) := by
  simpa only [PackedMix.pack_zero,Nat.zero_mul,Nat.add_zero] using
    PackedMix.mix_pack radix n a 0 0 f (fun _ => 0)
private theorem q_radix : probScale < radix := by decide
private theorem fit (j : ℕ) (h : j < 2^81) : j < radix := h.trans (by decide : 2^81 < radix)
private theorem quotient_fit {x : ℕ} (h : x < 2^81) : x / probScale < 2^41 :=
  (Nat.div_lt_iff_lt_mul (by decide : 0<probScale)).mpr (by exact h)
private theorem full_eq (n : ℕ) : fullMask n = PackedMix.repeated 96 n (2^41-1) :=
  rep_eq n _
theorem rawRound_lane (n : ℕ) (f : ℕ → ℕ) (hf : ∀ j<n, f j < 2^81)
    (i : ℕ) (hi : i<n) :
    getLane (rawRound n (PackedMix.pack radix n f)) i = f i / probScale := by
  rw [rawRound,full_eq]
  change PackedMix.lane 96 _ i = _
  rw [PackedMix.lane_shift_mask 96 40 41 n _ i (by decide) hi,radix,
    PackedMix.lane_pack 96 n _ (fun j hj => fit _ (hf j hj)) i hi]
  exact Nat.mod_eq_of_lt (quotient_fit (hf i hi))
private theorem rawRound_bound (n total : ℕ) : rawRound n total < span n :=
  (Nat.and_le_right).trans_lt (rep_bound n (2*probScale-1) (by decide))
theorem resetZero_lane (x j : ℕ) : getLane (resetZero x) j = if j=0 then probScale else getLane x j := by
  have he : resetZero x = PackedGather.join probScale (x >>> 96) 1 := by
    unfold resetZero PackedGather.join
    rw [Nat.or_comm,Nat.shiftLeft_eq,Nat.mul_comm (x >>> 96),
      ← Nat.two_pow_add_eq_or_of_lt (show probScale < 2^96 from q_radix)]
    simp [Nat.mul_comm,Nat.add_comm]
  rw [he]
  cases j with
  | zero =>
    rw [PackedGather.getLane_join_left _ _ (by decide : 0<1)]
    simp [PackedGather.getLane_zero q_radix]
  | succ j =>
    rw [show j+1=1+j by omega,
      PackedGather.getLane_join_right _ 1 j (by simpa only [span,pow_one] using q_radix)]
    have h := PackedGather.getLane_div_span x 1 j
    simp only [span,pow_one] at h
    simpa only [Nat.shiftRight_eq_div_pow,radix,Nat.add_eq_zero_iff,one_ne_zero,false_and,if_false]
      using h
theorem clipUpper_lane (n u : ℕ) (hu : ∀ j<n, getLane u j < 2^41) (i : ℕ) (hi : i<n) :
    getLane (clipUpper n u) i = min probScale (getLane u i) := by
  let flag (j : ℕ) := ((getLane u j).testBit 40).toNat
  let ex := u &&& (ones n*probScale)
  have hbit (j : ℕ) : flag j ≤ 1 := by dsimp [flag]; cases (getLane u j).testBit 40 <;> decide
  have he (j : ℕ) (hj : j<n) : getLane ex j = probScale*flag j := by
    rw [show getLane ex j = getLane u j &&& getLane (ones n*probScale) j from lane_and _ _ _,
      rep_lane _ _ q_radix hj,probScale,Nat.and_two_pow]
    exact Nat.mul_comm _ _
  have heq : ex = PackedMix.pack radix n (fun j => probScale*flag j) := by
    apply PackedMix.eq_pack_of_digits (by decide)
    · exact Nat.and_le_right.trans_lt (rep_bound _ _ q_radix)
    · intro j hj
      simpa only [PackedGather.getLane_eq,span] using he j hj
  have hshift : ex >>> 40 = PackedMix.pack radix n flag := by
    rw [heq,← scale_pack,Nat.shiftRight_eq_div_pow]
    exact Nat.mul_div_cancel_left _ (by decide : 0<probScale)
  have hvar : getLane ((ex >>> 40)*(probScale-1)) i = (probScale-1)*flag i := by
    rw [hshift,Nat.mul_comm,scale_pack]
    apply PackedMix.lane_pack 96 n _ _ i hi
    intro j _
    exact (Nat.mul_le_mul_left _ (hbit j)).trans_lt (by decide : (probScale-1)*1 < radix)
  have hlow : getLane (lowMask n) i = probScale-1 := rep_lane n _ (by decide) hi
  change getLane (ex ||| ((u &&& lowMask n) &&& (lowMask n ^^^ ((ex >>> 40)*(probScale-1))))) i = _
  rw [lane_or,he i hi,lane_and,lane_and,lane_xor,hvar,hlow]
  by_cases h : getLane u i < probScale
  · have hb : flag i=0 := by simp [flag,Nat.testBit_eq_false_of_lt h]
    rw [hb,min_eq_right h.le]
    change getLane u i < 2^40 at h
    simp only [Nat.mul_zero,Nat.zero_or,Nat.xor_zero,probScale,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt h]
  · have hg : probScale ≤ getLane u i := Nat.le_of_not_gt h
    have hb : flag i=1 := by
      simp [flag,Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hg (hu i hi)]
    simp [hb,min_eq_left hg]
private theorem addBias (n : ℕ) (f : ℕ → ℕ) : PackedMix.pack radix n f + lowMask n =
    PackedMix.pack radix n (fun i => f i + (probScale-1)) := by
  rw [lowMask,rep_eq]
  change PackedMix.pack radix n f + PackedMix.pack radix n (fun _ => probScale-1) = _
  simpa only [Nat.one_mul,Nat.zero_mul,Nat.add_zero] using
    PackedMix.mix_pack radix n 1 0 (probScale-1) f (fun _ => 0)
theorem lowerReceiver_lane (n : ℕ) (f : ℕ → ℕ) (h : ∀ j<n, f j<2^81) (i : ℕ) (hi : i<n) :
    getLane (lowerReceiver n (PackedMix.pack radix n f)) i =
      if i=0 then probScale else f i/probScale := by
  rw [lowerReceiver,resetZero_lane,rawRound_lane n f h i hi]
private theorem padded_ceil (x q : ℕ) (hq : 0<q) :
    (x+(q-1))/q = FixedLog.ceilDiv x q := by
  rw [FixedLog.ceilDiv,Nat.add_sub_assoc (by omega : 1 ≤ q)]
theorem upperReceiver_lane (reset : Bool) (n : ℕ) (f : ℕ → ℕ)
    (h : ∀ j<n, f j+(probScale-1)<2^81) (i : ℕ) (hi : i<n) :
    getLane (upperReceiver reset n (PackedMix.pack radix n f)) i =
      if reset = true ∧ i=0 then probScale else min probScale (FixedLog.ceilDiv (f i) probScale) := by
  let g (j : ℕ) := f j+(probScale-1)
  have hg j (hj : j<n) := rawRound_lane n g h j hj
  have hc := clipUpper_lane n (rawRound n (PackedMix.pack radix n g))
    (fun j hj => (hg j hj).trans_lt (quotient_fit (h j hj))) i hi
  rw [hg i hi] at hc
  have he : g i/probScale = FixedLog.ceilDiv (f i) probScale := padded_ceil _ _ (by decide)
  have harg : PackedMix.pack radix n f + lowMask n = PackedMix.pack radix n g := addBias n f
  have hh := hc.trans (congrArg (min probScale) he)
  cases reset with
  | false =>
    simp only [upperReceiver,Bool.false_eq_true,false_and,if_false,harg]
    exact hh
  | true =>
    simp only [upperReceiver,if_true,true_and,harg,resetZero_lane]
    by_cases h0 : i=0
    · simp only [if_pos h0]
    · simp only [if_neg h0]
      exact hh
def update (resetUpper : Bool) (k n fuel : ℕ) (st : Stage) (old : Row) : Row :=
  ⟨lowerReceiver n (weightedWord true k n fuel old.lo st),
   upperReceiver resetUpper n (weightedWord false k n fuel old.hi st)⟩
def massNumerator (lo : Bool) (st : Stage) :=
  ∑ i : Fin st.outcomes.length, endpoint lo (st.outcomes.get i).probability
private theorem grid_zero (k : ℕ) : Grid.threshold k 0 = 0 :=
  if_pos (pow_pos (by decide) _)
private theorem lane_upper (lo : Bool) (k n old : ℕ) (st : Stage)
    (h : ∀ i<n, getLane old i ≤ probScale) (hm : massNumerator lo st < 2*probScale)
    {j : ℕ} (hj : j<n) :
    weightedLane lo k old st j + (probScale-1) < 2^81 := by
  have hi (g : Fin st.outcomes.length) :
      Grid.sourceIndex lo k (Grid.threshold k j-endpoint lo (st.outcomes.get g).weight) < n := by
    have H := grid_predecessors (Nat.sub_le (Grid.threshold k j) (endpoint lo (st.outcomes.get g).weight))
    cases lo
    · exact H.1.trans_lt hj
    · exact H.2.trans_lt hj
  have hsum : weightedLane lo k old st j ≤ massNumerator lo st * probScale := by
    rw [massNumerator,Finset.sum_mul]
    exact Finset.sum_le_sum (fun g _ => Nat.mul_le_mul_left _ (h _ (hi g)))
  have H := Nat.mul_le_mul_right probScale (show massNumerator lo st ≤ 2*probScale-1 by omega)
  norm_num [probScale] at H hsum ⊢
  omega
private theorem at_zero_upper (k : ℕ) {old : ℕ} (st : Stage)
    (h0 : probScale ≤ getLane old 0) (hm : probScale ≤ massNumerator false st) :
    probScale ≤ FixedLog.ceilDiv (weightedLane false k old st 0) probScale := by
  have h0' : Grid.sourceIndex false k 0 = 0 := by
    simpa only [grid_zero] using grid_source_exact false k 0
  have he : weightedLane false k old st 0 = massNumerator false st * getLane old 0 := by
    simp only [weightedLane,grid_zero,Nat.zero_sub,h0',massNumerator,Finset.sum_mul]
  have H : probScale*probScale ≤ massNumerator false st * getLane old 0 := Nat.mul_le_mul hm h0
  rw [he,FixedLog.ceilDiv]
  apply (Nat.le_div_iff_mul_le (by decide : 0<probScale)).mpr
  have hq : 0<probScale := by decide
  omega
theorem update_step (resetUpper : Bool) (k n fuel : ℕ) (hn : n ≤ 2^14) (st : Stage) (old : Row)
    (hl : old.lo < span n) (hu : old.hi < span n)
    (rl : RunsOK true k n fuel st) (ru : RunsOK false k n fuel st)
    (hL : ∀ i<n, getLane old.lo i ≤ probScale) (hU : ∀ i<n, getLane old.hi i ≤ probScale)
    (hzero : 0<n → probScale ≤ getLane old.hi 0)
    (ml : massNumerator true st < 2*probScale) (mu : massNumerator false st < 2*probScale)
    (mh : probScale ≤ massNumerator false st) :
    Step probScale k n fuel st old (update resetUpper k n fuel st old) := by
  let f := weightedLane true k old.lo st
  let g := weightedLane false k old.hi st
  have hasL (i) (hi : i<n) : f i < 2^81 := by
    have H := lane_upper true k n old.lo st hL ml hi
    exact (Nat.le_add_right _ _).trans_lt H
  have hasU (i) (hi : i<n) : g i+(probScale-1) < 2^81 := lane_upper false k n old.hi st hU mu hi
  have hcL (i) (hi : i<n) : f i < radix := fit _ (hasL i hi)
  have hcU (i) (hi : i<n) : g i < radix := fit _ ((Nat.le_add_right _ _).trans_lt (hasU i hi))
  refine ⟨hl,hu,rl,ru,hcL,hcU,?_⟩
  intro i hi
  have el := weightedWord_eq_pack true k n fuel old.lo st hn hl rl
  have eu := weightedWord_eq_pack false k n fuel old.hi st hn hu ru
  change (if Grid.threshold k i = 0 then getLane (lowerReceiver n _) i ≤ _ else _) ∧ _
  simp only [update,el,eu]
  rw [lowerReceiver_lane n f hasL i hi, upperReceiver_lane resetUpper n g hasU i hi]
  have dl : getLane (PackedMix.pack radix n f) i = f i := PackedMix.lane_pack 96 n f hcL i hi
  have du : getLane (PackedMix.pack radix n g) i = g i := PackedMix.lane_pack 96 n g hcU i hi
  rw [dl,du]
  by_cases hz : i=0
  · subst i
    have z : probScale ≤ FixedLog.ceilDiv (g 0) probScale := at_zero_upper k st (hzero hi) mh
    cases resetUpper <;> simp [grid_zero,z]
  · have ht : Grid.threshold k i ≠ 0 := fun h => hz ((grid_strictMono k).injective (h.trans (grid_zero k).symm))
    simp [ht,hz]
private theorem resetZero_bound {n x : ℕ} (hn : 0<n) (hx : x < span n) :
    resetZero x < span n := by
  have he : resetZero x = PackedGather.join probScale (x >>> 96) 1 := by
    unfold resetZero PackedGather.join
    rw [Nat.or_comm,Nat.shiftLeft_eq,Nat.mul_comm (x >>> 96),
      ← Nat.two_pow_add_eq_or_of_lt (show probScale < 2^96 from q_radix)]
    simp [Nat.mul_comm,Nat.add_comm]
  have hlen : n-1+1 = n := Nat.sub_add_cancel hn
  have hv : x >>> 96 < span (n-1) := by
    rw [Nat.shiftRight_eq_div_pow]
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    have hpow := PackedGather.span_add (n-1) 1
    rw [hlen] at hpow
    exact hx.trans_eq hpow
  rw [he]
  have hh := PackedGather.join_lt (show probScale < span 1 by simpa [span] using q_radix) hv
  simpa only [Nat.add_comm 1,hlen] using hh
private theorem clip_bound (n u : ℕ) : clipUpper n u < span n := by
  unfold clipUpper
  rw [PackedGather.span_eq]
  apply Nat.or_lt_two_pow
  · rw [← PackedGather.span_eq]; exact Nat.and_le_right.trans_lt (rep_bound _ _ q_radix)
  · rw [← PackedGather.span_eq]
    exact Nat.and_le_left.trans (Nat.and_le_right (n := u) (m := lowMask n)) |>.trans_lt
      (rep_bound n (probScale-1) (by decide))
structure Regular (n : ℕ) (r : Row) : Prop where
  lo : r.lo < span n
  hi : r.hi < span n
  hiLe : ∀ j<n, getLane r.hi j ≤ probScale
structure StageChecks (k n fuel : ℕ) (st : Stage) : Prop where
  runsLo : RunsOK true k n fuel st
  runsHi : RunsOK false k n fuel st
  loMass : massNumerator true st < 2*probScale
  hiMass : massNumerator false st < 2*probScale
  normalization : probScale ≤ massNumerator false st
def checkStage (k n fuel : ℕ) (st : Stage) : Bool :=
  let check (lo : Bool) := st.outcomes.all fun o =>
    let w := endpoint lo o.weight
    decide (w = 0) || Grid.generatedLookupOK k w n fuel
  check true && check false &&
    decide (massNumerator true st < 2*probScale ∧ massNumerator false st < 2*probScale ∧
      probScale ≤ massNumerator false st)
theorem checkStage_sound (k n fuel : ℕ) (st : Stage) (h : checkStage k n fuel st = true) :
    StageChecks k n fuel st := by
  simp only [checkStage,Bool.and_eq_true,decide_eq_true_eq] at h
  have H (lo : Bool) (hr : st.outcomes.all (fun o => decide (endpoint lo o.weight = 0) ||
      Grid.generatedLookupOK k (endpoint lo o.weight) n fuel) = true) : RunsOK lo k n fuel st := by
    intro i
    dsimp only
    intro hi
    have hc := List.all_eq_true.mp hr (st.outcomes.get i) (List.get_mem _ _)
    simpa only [decide_eq_false hi,Bool.false_or] using hc
  exact ⟨H true h.1.1,H false h.1.2,h.2.1,h.2.2.1,h.2.2.2⟩
def applyStages (resetUpper : Stage → Bool) (k n fuel : ℕ) (seed : Row) (stages : List Stage) :=
  stages.foldr (fun st old => update (resetUpper st) k n fuel st old) seed
theorem applyStages_sound (resetUpper : Stage → Bool) (k n fuel : ℕ) (hn0 : 0<n) (hn : n≤2^14)
    (base : Finset ℕ) (hb : ∀ p ∈ base, Nat.Prime p) (stages : List Stage)
    (valid : Prefix.Valid probScale base stages) (checks : ∀ st ∈ stages, StageChecks k n fuel st)
    (seed : Row) (seedR : Regular n seed) (seedS : Sound probScale k n base seed) :
    let result := applyStages resetUpper k n fuel seed stages
    Sound probScale k n (Prefix.allPrimes base stages) result ∧ Regular n result := by
  induction valid with
  | nil => exact ⟨seedS,seedR⟩
  | @cons st ss hp fresh cover tail ih =>
    let old := applyStages resetUpper k n fuel seed ss
    let R := Prefix.allPrimes base ss
    have hr : ∀ p ∈ R, Nat.Prime p := valid_primes tail hb
    have htail := ih (fun g hg => checks g (List.mem_cons_of_mem _ hg))
    have hs : Sound probScale k n R old := htail.1
    have hreg : Regular n old := htail.2
    have ser := checks st (List.mem_cons_self ..)
    have hq : (0:ℝ) < probScale := by exact_mod_cast (by decide : 0<probScale)
    have hLo (j : ℕ) (hj : j<n) : getLane old.lo j ≤ probScale := by
      exact_mod_cast (div_le_one hq).mp ((hs j hj).1.trans (primeSurvival_mem_unit true R hr _).2)
    have hZero (_ : 0<n) : probScale ≤ getLane old.hi 0 := by
      have h := (hs 0 hn0).2
      rw [grid_zero,show value 0 = 0 by simp [value],primeSurvival_closed_of_nonpos R hr le_rfl] at h
      exact_mod_cast (one_le_div hq).mp h
    let reset := resetUpper st
    have hstep := update_step reset k n fuel hn st old hreg.lo hreg.hi ser.runsLo ser.runsHi
      hLo hreg.hiLe hZero ser.loMass ser.hiMass ser.normalization
    have hout := step_sound (by decide : 0<probScale) hn st R hr hp fresh cover hs hstep
    refine ⟨hout,?_⟩
    change Regular n (update reset k n fuel st old)
    constructor
    · exact resetZero_bound hn0 (rawRound_bound _ _)
    · change upperReceiver reset n _ < span n
      cases reset <;> simp only [upperReceiver,Bool.false_eq_true,if_false,if_true]
      · exact clip_bound _ _
      · exact resetZero_bound hn0 (clip_bound _ _)
    · intro j hj
      change getLane (upperReceiver reset n (weightedWord false k n fuel old.hi st)) j ≤ _
      rw [weightedWord_eq_pack false k n fuel _ st hn hreg.hi ser.runsHi,
        upperReceiver_lane _ _ _ (fun i hi => lane_upper false k n old.hi st hreg.hiLe ser.hiMass hi) j hj]
      split
      · exact le_rfl
      · exact min_le_left _ _
end PowerfulDensity.PackedRow
end

section
namespace PowerfulDensity.Prefix
open FixedLog (Interval scale value ceilDiv)
def ratioBox (p : ℕ) : ℕ → Interval
  | 0 => ⟨scale,scale⟩
  | e+1 => ⟨scale+(ratioBox p e).lo/p,scale+ceilDiv (ratioBox p e).hi p⟩
def exactWeight (p e : ℕ) : Interval := FixedLog.logBounds (ratioBox p e)
def logTwoBox := FixedLog.logBounds ⟨2*scale,2*scale⟩
private theorem hs : 0 < scale := by norm_num [scale]
private theorem hsR : (0:ℝ) < scale := by exact_mod_cast hs
private theorem local_succ (p e : ℕ) : localAbundance p (e+1) = 1+localAbundance p e/p := by
  unfold localAbundance
  rw [Finset.sum_range_succ']
  simp only [pow_succ,← Finset.sum_mul,pow_zero,div_eq_mul_inv]
  ring
private theorem ratio_shape {p : ℕ} (hp : p.Prime) (e : ℕ) :
    scale ≤ (ratioBox p e).lo ∧ (ratioBox p e).hi ≤ 2*scale := by
  induction e with
  | zero => simp [ratioBox]; omega
  | succ e ih =>
    have hm : (ratioBox p e).hi ≤ scale*p :=
      ih.2.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left scale hp.two_le)
    have hc : ceilDiv (ratioBox p e).hi p ≤ scale := by
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hp.pos).mpr
      rw [Nat.succ_mul]
      have hp0 := hp.pos
      omega
    simp only [ratioBox]
    exact ⟨Nat.le_add_right _ _, by omega⟩
theorem ratioBox_sound {p : ℕ} (hp : p.Prime) (e : ℕ) :
    FixedLog.Encloses (ratioBox p e) (localAbundance p e) := by
  induction e with
  | zero => simp [ratioBox,FixedLog.Encloses,value,localAbundance,hsR.ne']
  | succ e ih =>
    have h := PrimeStage.timesRatio_sound (Q := scale) ih 1 p hp.pos
    change (( (ratioBox p e).lo * 1/p : ℕ):ℝ)/scale ≤ _ ∧
      _ ≤ ((ceilDiv ((ratioBox p e).hi*1) p : ℕ):ℝ)/scale at h
    simp only [Nat.mul_one,Nat.cast_one,one_div,← div_eq_mul_inv] at h
    rw [local_succ]
    change (((scale+(ratioBox p e).lo/p : ℕ):ℝ)/scale) ≤ _ ∧
      _ ≤ ((scale+ceilDiv (ratioBox p e).hi p : ℕ):ℝ)/scale
    simp only [Nat.cast_add,add_div,div_self hsR.ne']
    exact ⟨add_le_add_right h.1 1,add_le_add_right h.2 1⟩
private theorem ordered {a : Interval} {x : ℝ} (hx : FixedLog.Encloses a x) : a.lo ≤ a.hi := by
  have h : (a.lo:ℝ)/scale ≤ (a.hi:ℝ)/scale := hx.1.trans hx.2
  exact_mod_cast (div_le_div_iff_of_pos_right hsR).mp h
theorem exactWeight_sound {p : ℕ} (hp : p.Prime) (e : ℕ) :
    FixedLog.Encloses (exactWeight p e) (Real.log (localAbundance p e)) := by
  have hx := ratioBox_sound hp e
  obtain ⟨hl,hu⟩ := ratio_shape hp e
  have hw := FixedLog.logBounds_sound hl (ordered hx) hu hx
  exact ⟨hw.1,hw.2.le⟩
theorem logTwoBox_sound : FixedLog.Encloses logTwoBox (Real.log 2) := by
  let a : Interval := ⟨2*scale,2*scale⟩
  have hx : FixedLog.Encloses a 2 := by
    simp [FixedLog.Encloses,a,value,Nat.cast_mul,hsR.ne']
  have h := FixedLog.logBounds_sound (a := a) (by dsimp [a]; omega) le_rfl le_rfl hx
  exact ⟨h.1,h.2.le⟩
private theorem log_le_two {p : ℕ} (hp : p.Prime) (e : ℕ) :
    Real.log (localAbundance p e) ≤ Real.log 2 := by
  have h := (ratioBox_sound hp e).2
  have hu := (ratio_shape hp e).2
  have hh : ((ratioBox p e).hi:ℝ) ≤ 2*scale := by exact_mod_cast hu
  exact Real.log_le_log (zero_lt_one.trans_le (one_le_localAbundance p e))
    (h.trans ((div_le_iff₀ hsR).mpr hh))
def wordCode (v : SquareCubeState) := 2*v.1 + (if v.2 then 1 else 0)
def readWord (i : ℕ) : SquareCubeState := (i/2,decide (i%2=1))
def indexCode (J : ℕ) (v : SquareCubeState) := if v.1<J then wordCode v else 2*J
private theorem read_code (v : SquareCubeState) : readWord (wordCode v) = v := by
  rcases v with ⟨k,b⟩
  cases b <;> simp [readWord,wordCode,Nat.add_mod]
  omega
private theorem code_read (i : ℕ) : wordCode (readWord i) = i := by
  simp only [wordCode,readWord,decide_eq_true_eq]
  split <;> omega
private theorem code_lt {J : ℕ} {v : SquareCubeState} (hv : v.1 < J) : wordCode v < 2*J := by
  unfold wordCode
  split <;> omega
private theorem indexCode_lt (J : ℕ) (v : SquareCubeState) : indexCode J v < 2*J+1 := by
  unfold indexCode
  split
  · exact (code_lt (by assumption)).trans (Nat.lt_succ_self _)
  · omega
private theorem exact_fiber {J i : ℕ} (hi : i < 2*J) (v : SquareCubeState) :
    indexCode J v = i ↔ v = readWord i := by
  constructor
  · intro h
    have hv : v.1 < J := by by_contra H; simp [indexCode,H] at h; omega
    rw [indexCode,if_pos hv] at h
    rw [← h,read_code]
  · rintro rfl
    have h : (readWord i).1 < J := by change i/2<J; omega
    simp [indexCode,h,code_read]
private theorem last_fiber (J : ℕ) (v : SquareCubeState) : indexCode J v = 2*J ↔ J ≤ v.1 := by
  by_cases hv : v.1 < J
  · simp [indexCode,hv,(code_lt hv).ne,not_le.mpr hv]
  · simp [indexCode,hv,Nat.le_of_not_gt hv]
def exactOutcome (Q p J i : ℕ) : Outcome :=
  if i = 2*J then ⟨⟨0,(PrimeStage.geoTail Q p J).hi⟩,⟨0,logTwoBox.hi⟩⟩
  else
    let v := readWord i
    ⟨PrimeStage.joint Q p v.1 v.2, if i = 0 then ⟨0,0⟩ else exactWeight p (squareCubeStateExponent v)⟩
def exactStage (Q p J : ℕ) : Stage :=
  ⟨p,List.ofFn (fun i : Fin (2*J+1) => exactOutcome Q p J i.val)⟩
private def indexLabel (Q p J : ℕ) (v : SquareCubeState) : Fin (exactStage Q p J).outcomes.length :=
  ⟨indexCode J v, by simpa [exactStage] using indexCode_lt J v⟩
private theorem get_outcome (Q p J : ℕ) (i : Fin (exactStage Q p J).outcomes.length) :
    (exactStage Q p J).outcomes.get i = exactOutcome Q p J i.val := by
  exact List.get_ofFn _ i
theorem fiber_restrict {P R : SquareCubeState → Prop} (h : ∀ v, P v ↔ R v)
    (f : SquareCubeState → ℝ) :
    (∑' v : Subtype P, f v.val) = ∑' v : Subtype R, f v.val :=
  (Equiv.subtypeEquivRight h).tsum_eq (fun v => f v.val)
private def shiftTail (J : ℕ) : SquareCubeState ≃ {v : SquareCubeState // J ≤ v.1} where
  toFun v := ⟨(v.1+J,v.2),by simp⟩
  invFun v := (v.val.1-J,v.val.2)
  left_inv v := by simp
  right_inv v := by apply Subtype.ext; exact Prod.ext (Nat.sub_add_cancel v.property) rfl
theorem squareExponent_tail_mass {p : ℕ} (hp : p.Prime) (J : ℕ) :
    (∑' v : {v : SquareCubeState // J ≤ v.1}, squareCubeStateMass p v.val) = (1/(p:ℝ))^J := by
  rw [← (shiftTail J).tsum_eq (fun v => squareCubeStateMass p v.val)]
  have step (v : SquareCubeState) :
      squareCubeStateMass p (shiftTail J v).val = (1/(p:ℝ))^J * squareCubeStateMass p v := by
    rcases v with ⟨k,bit⟩
    cases bit <;> simp [shiftTail,squareCubeStateMass,pow_add,div_eq_mul_inv] <;> ring
  simp_rw [step]
  rw [tsum_mul_left,(hasSum_stateMass hp).tsum_eq,mul_one]
def exactPartition {Q p : ℕ} (hQ : 0 < Q) (hp : p.Prime) (J : ℕ) :
    Partition Q (exactStage Q p J) where
  label := indexLabel Q p J
  probability := by
    intro i
    rw [get_outcome]
    change PrimeStage.Encloses Q _ (∑' v : {v // indexLabel Q p J v = i}, squareCubeStateMass p v.val)
    by_cases h : i.val = 2*J
    · have he (v) : indexLabel Q p J v = i ↔ J ≤ v.1 := by
        rw [Fin.ext_iff]
        change indexCode J v = i.val ↔ _
        rw [h,last_fiber]
      rw [fiber_restrict he,squareExponent_tail_mass hp]
      have H := PrimeStage.geoTail_sound hQ hp.pos J
      simp only [exactOutcome,h,if_true]
      exact ⟨by simp,H.2⟩
    · have hi : i.val < 2*J := by have hh := i.isLt; simp [exactStage] at hh; omega
      have he (v) : indexLabel Q p J v = i ↔ v ∈ ({readWord i.val} : Set SquareCubeState) := by
        rw [Fin.ext_iff]
        exact exact_fiber hi v
      rw [fiber_restrict he,tsum_singleton]
      simp only [exactOutcome,if_neg h]
      exact PrimeStage.joint_sound hQ hp _ _
  weight := by
    intro v
    rw [get_outcome]
    change FixedLog.Encloses (exactOutcome Q p J (indexCode J v)).weight (primeLocalLog p v)
    by_cases h : indexCode J v = 2*J
    · simp only [exactOutcome,if_pos h]
      exact ⟨by simpa [value,primeLocalLog] using Real.log_nonneg (one_le_localAbundance p (squareCubeStateExponent v)),
        (log_le_two hp _).trans logTwoBox_sound.2⟩
    · have hj : v.1 < J := Nat.lt_of_not_ge (fun H => h ((last_fiber J v).mpr H))
      have hv : readWord (indexCode J v) = v := by rw [indexCode,if_pos hj,read_code]
      simp only [exactOutcome,if_neg h,hv]
      by_cases h0 : indexCode J v = 0
      · have hz : v = (0,false) := by rw [← hv,h0]; rfl
        subst v
        simp [h0,FixedLog.Encloses,value,primeLocalLog,localAbundance,squareCubeStateExponent]
      · rw [if_neg h0]
        exact exactWeight_sound hp _
def exact235 (Q j₂ j₃ j₅ : ℕ) : List Stage :=
  [exactStage Q 2 j₂,exactStage Q 3 j₃,exactStage Q 5 j₅]
theorem exact235_valid {Q : ℕ} (hQ : 0 < Q) (base : Finset ℕ)
    (hb : ∀ p ∈ base, 5 < p) (j₂ j₃ j₅ : ℕ) : Valid Q base (exact235 Q j₂ j₃ j₅) := by
  have hf (p : ℕ) (h : p ≤ 5) : p ∉ base := fun hp => (not_lt_of_ge h) (hb p hp)
  refine Valid.cons (by decide : Nat.Prime 2) ?_ (exactPartition hQ (by decide) j₂) ?_
  · simp [allPrimes,exactStage,hf 2 (by decide)]
  refine Valid.cons (by decide : Nat.Prime 3) ?_ (exactPartition hQ (by decide) j₃) ?_
  · simp [allPrimes,exactStage,hf 3 (by decide)]
  refine Valid.cons (by decide : Nat.Prime 5) ?_ (exactPartition hQ (by decide) j₅) Valid.nil
  exact hf 5 le_rfl
theorem conditioned_strict_at_two {Q : ℕ} (hQ : 0 < Q) (k T : ℕ) (base : Finset ℕ)
    (hb : ∀ p ∈ base, Nat.Prime p) (L U : ℕ → ℕ)
    (hrow : ∀ a ≤ T, (L (Grid.upperIndex k a) : ℝ)/Q ≤
        primeSurvival true base (value (Grid.threshold k (Grid.upperIndex k a))) ∧
      primeSurvival true base (value (Grid.threshold k (Grid.lowerIndex k a))) ≤
        (U (Grid.lowerIndex k a) : ℝ)/Q)
    (stages : List Stage) (hv : Valid Q base stages) (hu : logTwoBox.hi ≤ T) :
    (lower Q k L stages logTwoBox.hi : ℝ)/Q ≤ primeSurvival false (allPrimes base stages) (Real.log 2) ∧
      primeSurvival false (allPrimes base stages) (Real.log 2) ≤ (upper Q k U stages logTwoBox.lo : ℝ)/Q := by
  let a : Interval := ⟨2*scale,2*scale⟩
  have hx : FixedLog.Encloses a 2 := by simp [FixedLog.Encloses,a,value,Nat.cast_mul,hsR.ne']
  have hg : Real.log 2 < value logTwoBox.hi :=
    (FixedLog.logBounds_sound (a := a) (by dsimp [a]; omega) le_rfl le_rfl hx).2
  have hpr : ∀ p ∈ allPrimes base stages, Nat.Prime p := by
    induction hv with
    | nil => exact hb
    | cons hp _ _ _ ih =>
      intro p h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact hp
      · exact ih p h
  have hgap := primeSurvival_sandwich (allPrimes base stages) hpr (Real.log 2)
    (sub_pos.mpr hg)
  rw [show Real.log 2 + (value logTwoBox.hi-Real.log 2) = value logTwoBox.hi by ring] at hgap
  have hhi := conditioned_bounds hQ k T base hb L U hrow stages hv _ _ _ hu hu le_rfl le_rfl
  have hlow := conditioned_bounds hQ k T base hb L U hrow stages hv _ _ _
    ((ordered logTwoBox_sound).trans hu) hu logTwoBox_sound.1 hg.le
  exact ⟨hhi.1.trans hgap.1,hgap.2.trans hlow.2⟩
end PowerfulDensity.Prefix
end

section
namespace PowerfulDensity.Prefix
open FixedLog (Interval scale value ceilDiv)
def supremumRatioBox (p : ℕ) : Interval :=
  ⟨scale+scale/(p-1), scale+ceilDiv scale (p-1)⟩
def groupedWeight (p : ℕ) : Interval :=
  ⟨(exactWeight p 2).lo,(FixedLog.logBounds (supremumRatioBox p)).hi⟩
def groupedStage (Q p : ℕ) : Stage :=
  ⟨p,[⟨PrimeStage.absent Q p,⟨0,0⟩⟩,
      ⟨PrimeStage.complement Q (PrimeStage.absent Q p),groupedWeight p⟩]⟩
theorem supremumRatioBox_sound {p : ℕ} (hp : p.Prime) :
    FixedLog.Encloses (supremumRatioBox p) ((p:ℝ)/((p:ℝ)-1)) := by
  have hS : 0 < scale := by norm_num [scale]
  have hSr : (0:ℝ) < scale := by exact_mod_cast hS
  have hd : 0 < p-1 := by have := hp.two_le; omega
  have hd' : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have H := PrimeStage.timesRatio_sound (PrimeStage.unit_sound hS) 1 (p-1) hd
  simp only [PrimeStage.Encloses,PrimeStage.timesRatio,PrimeStage.unitBox,
    Nat.mul_one,Nat.cast_one,one_mul,Nat.cast_sub hp.one_le] at H
  change (((scale+scale/(p-1) : ℕ):ℝ)/scale ≤ _) ∧
    (_ ≤ ((scale+ceilDiv scale (p-1):ℕ):ℝ)/scale)
  simp only [Nat.cast_add,add_div,div_self hSr.ne']
  have he : (p:ℝ)/((p:ℝ)-1) = 1+1/((p:ℝ)-1) := by
    field_simp [hd'.ne']
    ring
  rw [he]
  exact ⟨by linarith only [H.1], by linarith only [H.2]⟩
theorem groupedWeight_sound {p : ℕ} (hp : p.Prime) {v : SquareCubeState}
    (hv : v ≠ (0,false)) : FixedLog.Encloses (groupedWeight p) (primeLocalLog p v) := by
  have he : 2 ≤ squareCubeStateExponent v := by
    rcases v with ⟨k,b⟩
    cases b <;> simp [squareCubeStateExponent] at hv ⊢
    omega
  obtain ⟨hl,hu⟩ := PrimeStage.grouped_log_bounds hp he
  have hx := supremumRatioBox_sound hp
  have hS : 0 < scale := by norm_num [scale]
  have hSr : (0:ℝ) < scale := by exact_mod_cast hS
  have hlo : scale ≤ (supremumRatioBox p).lo := Nat.le_add_right _ _
  have hord : (supremumRatioBox p).lo ≤ (supremumRatioBox p).hi := by
    exact_mod_cast (div_le_div_iff_of_pos_right hSr).mp (hx.1.trans hx.2)
  have hd : 0 < p-1 := by have := hp.two_le; omega
  have hceil : ceilDiv scale (p-1) ≤ scale := by
    unfold ceilDiv
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hd).2
    rw [Nat.succ_mul]
    have hmul : scale ≤ scale*(p-1) := Nat.le_mul_of_pos_right _ hd
    omega
  have hhi : (supremumRatioBox p).hi ≤ 2*scale := by
    change scale+ceilDiv scale (p-1) ≤ _
    omega
  exact ⟨(exactWeight_sound hp 2).1.trans hl,
    hu.trans (FixedLog.logBounds_sound hlo hord hhi hx).2.le⟩
private def groupedLabel (v : SquareCubeState) : Fin 2 := if v=(0,false) then 0 else 1
private theorem absent_mass_sound {p Q : ℕ} (hq : 0 < Q) (hp : p.Prime) :
    PrimeStage.Encloses Q (PrimeStage.absent Q p) (squareCubeStateMass p (0,false)) := by
  have H := PrimeStage.joint_sound hq hp 0 false
  have he : PrimeStage.joint Q p 0 false = PrimeStage.absent Q p := by
    simp [PrimeStage.joint, PrimeStage.absent,PrimeStage.product,Nat.mul_comm]
  rw [he] at H
  exact H
def groupedPartition {p Q : ℕ} (hq : 0 < Q) (hp : p.Prime) : Partition Q (groupedStage Q p) where
  label := groupedLabel
  probability := by
    intro i
    change Fin 2 at i
    fin_cases i
    · change PrimeStage.Encloses Q (PrimeStage.absent Q p)
        (∑' v : {v : SquareCubeState // groupedLabel v = 0}, squareCubeStateMass p v.val)
      have he (v : SquareCubeState) : groupedLabel v = 0 ↔ v ∈ ({(0,false)} : Set SquareCubeState) := by
        by_cases h : v=(0,false) <;> simp [groupedLabel,h]
      rw [fiber_restrict he,tsum_singleton]
      exact absent_mass_sound hq hp
    · change PrimeStage.Encloses Q (PrimeStage.complement Q (PrimeStage.absent Q p))
        (∑' v : {v : SquareCubeState // groupedLabel v = 1}, squareCubeStateMass p v.val)
      have he (v : SquareCubeState) : groupedLabel v = 1 ↔
          v ∈ ({(0,false)} : Set SquareCubeState)ᶜ := by
        by_cases h : v=(0,false) <;> simp [groupedLabel,h]
      rw [fiber_restrict he]
      have H := (hasSum_stateMass hp).summable.tsum_subtype_add_tsum_subtype_compl
        ({(0,false)} : Set SquareCubeState)
      rw [tsum_singleton,(hasSum_stateMass hp).tsum_eq] at H
      have he' : squareCubeStateMass p (0,false) = (1-1/(p:ℝ))/(1+cubeWeight p) := by
        simp [squareCubeStateMass,div_eq_mul_inv]
      rw [he'] at H
      have ht : (∑' v : (({(0,false)} : Set SquareCubeState)ᶜ : Set SquareCubeState),
          squareCubeStateMass p v.val) = 1-(1-1/(p:ℝ))/(1+cubeWeight p) := by linarith only [H]
      rw [ht]
      exact PrimeStage.grouped_probability hq hp
  weight := by
    intro v
    by_cases hv : v = (0,false)
    · subst v
      change FixedLog.Encloses ⟨0,0⟩ (primeLocalLog p (0,false))
      simp [FixedLog.Encloses,value,primeLocalLog,squareCubeStateExponent,localAbundance]
    · have hl : groupedLabel v = 1 := if_neg hv
      change FixedLog.Encloses ((groupedStage Q p).outcomes.get (groupedLabel v)).weight (primeLocalLog p v)
      rw [hl]
      exact groupedWeight_sound hp hv
end PowerfulDensity.Prefix
end

section
namespace BandNumeric
open PowerfulDensity PowerfulDensity.Prefix PowerfulDensity.PackedRow
private def repeatValue (v n : Nat) : Nat :=
  v * (((1 <<< (96*n))-1)/((1 <<< 96)-1))
private def readGroup (width lenWidth : Nat) : Nat → Nat → Nat → Nat × Nat × Nat
  | 0, _, prev => (prev,0,0)
  | k+1, bits, prev =>
    let z := bits % (2^width)
    let v := if z%2=0 then prev+z/2 else prev-(z/2+1)
    let len := 1 + ((bits >>> width) % (2^lenWidth))
    let (last,rest,m) := readGroup width lenWidth k (bits >>> (width+lenWidth)) v
    (last,(repeatValue v len) ||| (rest <<< (96*len)),len+m)
private def readBlock : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, code, prev =>
    if code=1 then 0 else
    let n := 1 + code%8
    let width := (code >>> 3)%64
    let lenWidth := (code >>> 9)%16
    let data := code >>> 13
    let (last,group,len) := readGroup width lenWidth n data prev
    group ||| ((readBlock fuel (data >>> (n*(width+lenWidth))) last) <<< (96*len))
def readWords (xs : List Nat) : Nat :=
  xs.foldr (fun x rest => readBlock 16 x 0 ||| (rest <<< 12288)) 0
def initialL : Nat := readWords [0xfe496c9c57334040000000000f51,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x1ffb49b1d4664f40,0x2700687123eb8e019fd3da62780696f0d5e8e0189dd2efa38066cf9cb38e0190b26666780a47d6711e1b49b1d4664d47,0x5b53aa2ce7f7987ad17f1cc64b15204e01cc31abb3e01a56e9adfe01a2187aefe01a65604fee01b6fee8afe019b99103ee019a9bd0ca1a86c050258947,0x5b7963eaadf8166782ff8006bbd5f924b586ffc31d1c2df9c56ecad20ae01c827bd46e01c1f7636ee01cccb0debe01d1555e32e01c1ee7472e01ab17603ae01bd8843e2197cfc65f8c947,0x1e7fd7b019fc0e31c1fd213e01e28b9516e01db6b706be01f46a9e03e01c5389b42e01ece50e27e01cfe82273e0216749822180c6b07a1c947,0x1e870ed8e8bc6063d7b7e1d13630aefee01adb77cbd2559bc22ce494521be0219925212e01ee4c818ee021442710ee01f740bc62e01daf012f6e01f1bc02c6e01fb5abe6216f755cd128947,0x2d1158448bf8c0d2367fc504dadcd215e02344ecd36e023f63eddbe01dfc7a5d3e0246705086e023b8d876be02063612a6e023f09a5421552e57599c947,0x168af57b2efcba1de7ede183928bef519ebc79f9f0ef73dbcec4a23a521ae025305ce6ee02599fd29ae022bea09c7e022552bf92e025e5fe8b6e027950a0d2e0258795b3a13f98937b34947,0x1ea5b42070fcd21ee555213e02da08f99be02956df99ae02d0e6469be0268ebf587e027b8b0eaae02668fbc8be02872a994a12133cabad0947,0x2d6b98a1417a727525abeb71fc78feb47480eaf5e43c3e57d932c349fc9c862ed521dc04efe0039f80c444eaabf01353c2109e023b82d8c7c0626d0f66780ab233fbef0131fdcf8f10a215c3280747,0x16b699dce0feafdce7a5213e04f24ba34fc0bc57f6f5f818281b131702eaa3544fe059eaa99afc0b8f0e8c7b815117dde78e3db03b4d093f,0x16e21fd2f9ff6ff45b1df47cf850bf70c481cd7a0e1dd1dbdef5c397d21ae07ccb7a937c0a11bdf3bb820f921b217030b3e278ee0657d42a55c0b60d7869b81cbbf76a90c9f938bd7c93f,0x1683624dfd7e30ec1f1f76c6bc6cbd225e05b407ec0fc0fcc9e0a7f82175566ed70350d7f71be05ae71690fc0c596bd55b81fba9c1c109fe364969c93f,0x59114271d97587cc178fead66d49f7a4f5747b5ddb135187f862d33a7522ae104854234b835c2942a6e1147da1a3b831ffd27a2e0c0f65725f836d71efaee0d314bd7487bd186470c937,0x7aef5c4af5f5b1bdca75223e15ff02e9ef82ac5e799ae1120df9c5f84203b18c2e13216450df8494817cd7e11d9207ea84be3418e5c937,0xc6a5da524f5e21c3cc0dc987c4e17e40abc4b9b5485fc485adaf6bc45e50c07bc43628c1abc513ba17de24c3f52e8472f,0x1fee00,0x1fee00,0x1fee00,0x1fee00,0x1fee00,0x1fee00,0x1fee00,0x1fee00,0x1fee00,0x1fee00,0x1fee00,0x1fee00,0x1fee00,0x1fee00,0x1fee00,0x1fee00,0x1fee00,0x1c6e00]
def initialU : Nat := readWords [0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x21c058b1ca7290e02e5177f1f870183638e15c380cab417bde1c06a2d928810e037adc05a187005580c734e3c0000000000f57,0x7e22fa5c83f2b3e232dfa3245efafd8acd5faff012c6f47fa00bc4d1fe098615aff909247bce2fc081212f5c7c08600a03e7c08b2808de3c0909d0e3c3c09665e5d87c09c896763bc0a30f2107ffa811eb3c5874f,0x7d8b1ca72bee5177f1ff83638e15fcab417bdfea2d9287ff7adc05a1fd3b382f5ff5d7cb664e2fc081641a35fc08862982afc08ff64b49fc0983040f63c0a124088c3c0aae82818bc0b596aa9a7f2b3a55f24074f,0x7e22fa5c87e567c465fe8c917be7ec566afd7f012c6f47f4017899ff8261856ffc84923dce1fc0409097ae3c04300501f3c04594046efc0484e871e3c04b32f2ec3c04e44b3b1bc051879083feae62c0a82874f,0x7d42ef78afd77a764cfe85fb774fddfe6394fe2c5cee27e64e44c67eafd53f17fd4f26f84e1fc035d950177c044314c157c047fb25a4fc04c18207b3c050920445fc05574140c7c05acb554cfe6ff6f6031c74f,0x7beb1f7377b40794d87c1c548aefb840fa1b7b876545afc67b24527bccd99d67ca7929ee4e1fc02044aea27c02775d33ffc0223985153c023352f6d7c02aede1623c025f5faf7bc0276168debe32fa96c38474f,0x7b85da2fdfbe67d345fbac2aa127bca2a5e47c308a71e7c1385cab7c3f7db387c635091e4e1fc3fa74ee31bc033585ef3bc03aa98382fc03727bcea7c039639b603c03bb016a53c03da4a310fe1140f31bd874f,0x7cdff6649fa393ba55f42aed8dbeb2499dffd32b54d4fa6237d63f6d38edd7ec83223a4e0fc02fb1405f7805c42dc02f00c2d23617e019b0ce167c031d7f431780701bc853f00ce819f35faa88cdae20747,0x7b18e323b7b383c9577b90db6dc7b58ed187fb66925a37b8c75757fbabaf65c7c071e9e8ce1fc03f1563327808012b53bf01056c445be021caf63c7c04635d8c1f8091d6740bf012d1cefb1f93c7efb734747,0x7ce7951d5f9c4e6a7ff47629cfbe73bae95fd64975bbf9f88a157f5c38b8dbeaec3ad9ce0fc02bce91f27805e11d64df00acb1462de016fc08fffc0302dc96cf805c67e354f00c37e6317f753f49b920747,0x7ece92122fd7f27faffc3befef3f544965c7f7199bc9fec1040e9fee18593bff8229cace0fc03d7edb14f807e6a6e2cf011220ec93e021d17e93bc0457eb3477808ee6f46ff0125264fd7f5fb8e9c040747,0x7cd723a78fad67a3b7f49ff124beba82ba6fd6419f1afaf40b6f7f674e14bbe91106c34e0fc0300fb0787805db4c2ccf00c0704f17e0188084863c031ff564cf80690e8aa3f00d114807ff40d06dd284747,0x7b7d3f3117b80d6adefc0b154867c05c095a7bc12e83f7bd6c72b3fc62c15cdfc61301cc4e1fc0460d7596f808bf7dbc3f011ed9eb81e02539b2ba3c04d24918ff809dfb806ef0145e86709f2a00fe4c7c747,0x7e3cb0065fac0b7bbbf93644ebbeee057f97e54b23e6fc4760aa5f9a22546bf47d94b74e0fc030c57bc8f80722f062cf00e0bd340be01b85b0487c037c829c97806f41fd6ff00ef2e2f8ff081520ede0747,0x7c99dac5b7c8a29a31fc304bd797cd730a7ffcbef5c36fcc3414aefcadc9075fca01f07fce1fc0a7ae625ff028dee8153c09ff94e2ff029f078d43c0a6a6f0e0f02c3bcf5cfc0b2ed1f29fee5473ee2473f,0x7eacd8347fcb8f1ceff924b1793fad189717f13a4121ff57a6f09fedbd5ab7fb63a819ce0fc077804b5ff01cf882aabc07f519dfaf01f49a7cdbc07a0fa9e1f01eb3f23bbc07d902686fc766d3627473f,0x7cf369af5fd19263957cd49cb19fd19f2ec27cd1dec6ffd6a0ffedfd538e77afd9c5d63dce1fc0bd1f9daef0314a1b8d7c0c2a72d8df0302029107c0cf343ea5f03480ebd9bc0d8fcec74faa34d9ba1873f,0x7bbe75c38fc634f11b7c1fbb3ce7c6afc64afbbef2d227c7e9f972fbd380f9dfc0113449ce1fc12770358fe093086e66f0511e6a7bf8271d77b67c1327a0c69e0a09b08f0f04944b37fffd11046a2c737,0x7e430a1fffe76eab5a7e8e6a4c87ea259e00fee5513657f1673e37ff1bc7f71fe98b7bdace1fc1c97b5437e0e810d2a7f072c75d3e7837fafe3ebc1df9363c7e0e747cc6df07d73c8a3fd9cfcb369c737,0x7a6b22266f5195f239eb55804c7d78ee8b2fb33f6d2cf6e4e35f9ef4789b0fe16987174e0fc1219afc6bc14625bdabc16c72fa2bc1941e2b97c1d0d179dfc213d2175fc272d66c07e280611f6872f,0x7a81d59f7eab4637d7adc56525ec4016e77b48b0271ee1bcbdd7c035c031f0cfb708cdffc24de865bf09fcbc947c2be69500f0c099cad7c35293795f0ee16f14fc431f1e4cffd867ec1c71f,0x7c213318fc559e397c8d8f5ffcc953a1fd0940207d4db3067d9714aa7de5d8e2cddfc18ea01ffe0d2b3615f06f7c8c5f83b0de7cfc1f5102b9e10a06b86f08d69aa17ed62a3fb8717,0x7a81d59f7aad18df7adc56527b1005b97b48b0277b86f2f6fbcb836d7c1733074ddfc2357a647c263f1cffc297a523fc2d1567dfc311eabafc35a70f33c3ac2bda3fd877c3d870f,0x7c213319f15678dfc8d8f5ff3254e87d094021f536cc17d9714a9f797638cdbfc18ea01ff834acd84f06f7c8c5e0ec379f3c1f5102bf84281ae0f08d69aa1fb58a8ff0707,0x7a81d59deab4637fadc5651ec4016e7b48b027ee1bcbd7bcb836df05ccc1cdbfc2357a63f098fc73fc297a523f0b4559f7c311eabaf0d69c3cfc3ac2bd9ff61df0f86ff,0x7c21331fc559e37c8d8f5fcc9539fd09401fd4db307d9714a7de5d8e4d9fc18ea01fe0d2b360f06f7c8c783b0de7bc1f5102be10a06b7f08d69a9fed62a3fc6f7,0x4effffffefffffffeeec1e6b4e41733055b7c2357a63c263f1cfc297a523c2d1567fc311eabbc35a70efc3ac2bdbfd877c406ef,0x2f01fffff703ffffef07fffff70fffffef1ffffff73fffffe78000000ade,0x5c7ff9ff77fefffd0b7e01ffee03ffee07ffee0ffffe1fffee3fffee7fffff000008a7,0xfe027818e0e3879e3e39f8f00c46,0x7fce10,0x7fce10,0x7fce10,0x7fce10,0x7fce10,0x7fce10,0x71ce10]
def r0 : Row := ⟨initialL, initialU⟩
open PowerfulDensity.BandSeed
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch0 : seedBatchOK v0 tail0 r0.lo r0.hi 0 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch1 : seedBatchOK v0 tail0 r0.lo r0.hi 1 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch2 : seedBatchOK v0 tail0 r0.lo r0.hi 2 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch3 : seedBatchOK v0 tail0 r0.lo r0.hi 3 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch4 : seedBatchOK v0 tail0 r0.lo r0.hi 4 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch5 : seedBatchOK v0 tail0 r0.lo r0.hi 5 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch6 : seedBatchOK v0 tail0 r0.lo r0.hi 6 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch7 : seedBatchOK v0 tail0 r0.lo r0.hi 7 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch8 : seedBatchOK v0 tail0 r0.lo r0.hi 8 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch9 : seedBatchOK v0 tail0 r0.lo r0.hi 9 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch10 : seedBatchOK v0 tail0 r0.lo r0.hi 10 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch11 : seedBatchOK v0 tail0 r0.lo r0.hi 11 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch12 : seedBatchOK v0 tail0 r0.lo r0.hi 12 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch13 : seedBatchOK v0 tail0 r0.lo r0.hi 13 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch14 : seedBatchOK v0 tail0 r0.lo r0.hi 14 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch15 : seedBatchOK v0 tail0 r0.lo r0.hi 15 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch16 : seedBatchOK v0 tail0 r0.lo r0.hi 16 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch17 : seedBatchOK v0 tail0 r0.lo r0.hi 17 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch18 : seedBatchOK v0 tail0 r0.lo r0.hi 18 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch19 : seedBatchOK v0 tail0 r0.lo r0.hi 19 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch20 : seedBatchOK v0 tail0 r0.lo r0.hi 20 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch21 : seedBatchOK v0 tail0 r0.lo r0.hi 21 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch22 : seedBatchOK v0 tail0 r0.lo r0.hi 22 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch23 : seedBatchOK v0 tail0 r0.lo r0.hi 23 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch24 : seedBatchOK v0 tail0 r0.lo r0.hi 24 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch25 : seedBatchOK v0 tail0 r0.lo r0.hi 25 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch26 : seedBatchOK v0 tail0 r0.lo r0.hi 26 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch27 : seedBatchOK v0 tail0 r0.lo r0.hi 27 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch28 : seedBatchOK v0 tail0 r0.lo r0.hi 28 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch29 : seedBatchOK v0 tail0 r0.lo r0.hi 29 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch30 : seedBatchOK v0 tail0 r0.lo r0.hi 30 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch31 : seedBatchOK v0 tail0 r0.lo r0.hi 31 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch32 : seedBatchOK v0 tail0 r0.lo r0.hi 32 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch33 : seedBatchOK v0 tail0 r0.lo r0.hi 33 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem batch34 : seedBatchOK v0 tail0 r0.lo r0.hi 34 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem inputOK : seedInputOK v0 tail0 r0.lo r0.hi = true := by
  change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] : List Nat).all (seedBatchOK v0 tail0 r0.lo r0.hi) = true
  simp only [List.all_cons,List.all_nil,Bool.and_self,batch0,batch1,batch2,batch3,batch4,batch5,batch6,batch7,batch8,batch9,batch10,batch11,batch12,batch13,batch14,batch15,batch16,batch17,batch18,batch19,batch20,batch21,batch22,batch23,batch24,batch25,batch26,batch27,batch28,batch29,batch30,batch31,batch32,batch33,batch34]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem wordLo : r0.lo < PackedGather.span 8804 := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem wordHi : r0.hi < PackedGather.span 8804 := by decide +kernel
end BandNumeric
end

section
namespace BandNumeric
open PowerfulDensity PowerfulDensity.Prefix PowerfulDensity.PackedRow
def l68 : Nat := readWords [0xfe406848ea86c040000000000f51,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x1fffcbdb8abc8f40,0x27005b9dac9c8e016cc2fcce7805c7c67888e01597ecff23805a2f6bb98e015f7d371e780904a23a5e1fcbdb8abc8d47,0x5aeb13608ff0c4a7677ebaed2475204e0193ae00e3e0171ad8b37e016ec04f67e0172788a12e018115ad7be01690d2b92e01682f05aa1f20dab19cc947,0x5b0c2b185df1331d42ff11fd49b5f2203961ff4cd68ec5f2ad35cb520ae0190230b4ee018ab542aee0194348cffe0198302022e018aad6c7ae0176a465dee0186d189421e37b9f57b8947,0x7b8124669ff8eb2ce0d203e01a7493ba2e01a1091ad7e01b6f66dc3e018d902792e01b05d562be0196efbeb3e01d4d248461cf46bb2500947,0x7bb3c6f205fd6cccf27fb541e3c5f7e4d221df6b5ca835fa0c758fd20be01d78e0b16e01b198a506e01d2e52a32e01b973604ee01a09ce3a2e01b49c244ee01bd0c6fee1c015d741ac947,0x5bbf1b352ffd6d16cc7fc8b060d5205e01ef01fc22e01f8bab29be01a4dc3c9be01fee97eb6e01f55cf10fe01c692731ee01f86b806a1a908ef2afc947,0x1679e4dd49fc258205cddd65f450ef2828928ff8b86749dbc5184ea3d21ae0209f35ec2e020fbdd7d6e01e7a519fbe01e1dd0506e0213e8965ee022b8a5a2ee020ebb89f619619c35ae4947,0x1e915ab46dfc3a905fed213e028061fe63e024433d35ee02785e7ff3e021d290e5fe022d7ebad6e021b170923e0237b0dbce17b708060e4947,0x2d3ef1d2b3792a050a4bde401a09fe5f6af7eef3340139d7be86710bfc0b8ca3d521dc0454aa11bf80ac2a916bf010f425813e01f553923bc05656b96bf80961efd61f010c69fe3f16733695f50747,0x16a02d3788fddda30895213e022b64ccbfe0294db2117e02a6153f62e028ef261afe0276fec417e0288eaca0ae024f6487eb145a05b2360947,0x16c65ae285fe862378d5ee0ad64abf437b1ee978d200418bd34c649cd21ae036bc13d23e02354b9a22e039d90796ee02ab8c2bc2e02c834f6aae027ec8430ae032693a49212eec3f1bf4947,0x2dccff5143ff604de76bdf1b3767d215e02805d987fe0376faa5bbe03ab2ef6fee02e899dbbbe027dea2d4fe02b54b9e0ee037aa37ea210a0180a2dc947,0x58efb3a8ad74d9edfd4fe593b0abb790b372d1dda0bbce4bf75b2eee7522ae072437b6adc0bca1d660b81e512867d702bdbef39ae054a1fa5dfc0c06c29acb81725178410ea5d9a703c93f,0x7a9316e0bbf4feb90a0d223e09a5bf0d9fc09614c9a0b81e0cc63edf039e851c56e0863fb96bfc1012101b4f81f5006d310c05230c0c093f,0x45660ceb876b445d1044bf73ad10be244c034d689a89ba507e8970de450f7f56ffac6330ac4d357d88970e6e10e5393262228ae4f4867d8083fc4fd6d6589ae3845111fa0ae249ecb17427fd9b8ab84f0f10075b86241a3bbc1ffa0ae463c3c364f48a0d851dcc6baaba1f294f1c46e2c41e2df26b5c6e09c220ff0f99d2061d556e8c37e1f30e361487f0ce20d7619ddbe36f66712b851fe3ed07fdf6453850b8a3e4a112e8a7ee15de6e81c54661b6a9394209f01eec17791de83fc001c904278002b7352b000321095a0163c66134001176dea8001c78d7908ab94c9c70917c3583562fc0d52b8b13f04480c72bbc109498fe4f03f7825e8fc0f53ebc07f03b1c161d7c11d0741f689e00d33c2073f,0x10c77d6e50f9e37ab0c6cdfc30f61a19710457cbb0f82f1ff0ee0b32b8d77507f083845babb5c89fae85848b2a67860bdcb183ae561586f0aef2854dee8c875740d8841df134b47afd256ed0f8047aca7c66ee5276fd3811d7a08fe379ac9d5c1ce1c846d131c612a4e15db359e1d655f3a1d29b5ca1cbb294a180b89ef165d993e1070b93d4f90f100b330dff02530f87bc110f3dd0c9108bf2650e071c8f8885eaa708387acf38988a821f9882da3c6866638bcc4ec3dac87f37ea28847b7e8878478f3841c444da7a61bf7e49c2e8156861a36fecc38a51fd44045bac427eb0e9c3871dd5420f052b43c619ae6ec21bf43f7e20d2ccde21150b4e1adafd7a1bc6312a1f16799e107835fc02b0f6819670e5d67750eda569b8390221b104bc4f10f2bc75d10e7ac1b083fec63d5b1b304d1ffbce2d8480f0a098dfd552b18478b77f9cc7abc7b3080983fc72b2e778da9a3d91d8e7573f7dc929c5e89488f9e8d1e514afce63ebb263641fe244260dc685f5088b85f09d18c2ab823aefc11c5f476508b2479a1f14746fe0ff195fe86638e9ad6480a15528f7243c31a7b4933df63c3afb98b03c8c813a4b07f8a9b27bbed9db6ae2f5dc1dc6388d1c8aab4a8fec6779e630424f3c593e6fa83ff8ba48c887130577e50fb9ce24430f6457dc3b78bc2658717e2201a2ad6108c1fe005a90b8180dcac467a0056c735a80dceb46f20051ce3dd80104b7e920368b7d4df011c10db4137,0x185922f7c6ee2f4de7c249741e7d67a9503e0c7d366fe9edc8bf5883491077b1ce48eab07bce1ac310632b905cb6ae4fccb6dae7449b1d7d5273560fea83dc6291cc3f5fbb275c5e4cafb46672bc1c622d5d9c748d05d4765112d4899722dc20e34c88ae3afbb8dba345f33263d8a1d36395be98245cafdf63237418fad2311221071adfd9491c0f86f720efad0d221d4d47d1c98ed7229270091d79522922d51bcd083e41b2cd08ccec44c8eb96a3d909858408d50d6cee58114b68dc211aa8d1ac93d841c78f4c7a471d438e487bb92fc7c913d2f2b95989c78b964bc80fa59ef192e39c420e312d0b4235239146350fca4e42881182450611823600d7bf8906507631cb11d61071d285d8f1ee7fdff21e7951323e9123b25d85221c88b8fe119b4adb1bdd5971d0838e2c48eb8ec77c7e908a92af8f24dab891fa0547936d5a0ce30f02c9dcf11dea841c72b5aae4786aea048ab0b60c78fd998ef839a72c7c35819ee36daac4665a6f7420e417d289e3fe919bb6b6a5f96330d5d6643aa0b7e3d72f4064840a15f6bcc50a6107236086211e2a082fb408ef95b0f662fd1e8be9011475df7bab87217716031ca30838d1c4e4e8ca5e9d18f0736358eb629358e6e6271d3a6d5b58f12c57c8e04b11a841c8158326e9f3a101c7752b25e92f48fec6885782474772a3c831a6a94664e8cbc20e054ac12a1802bdb1ec20534918b7802e2ec76600ce9e8cf81372b8cc600c56c74ecaf18c6bbc137,0x18cda63bad27905b4f1c9e3d083d7c93c57cd8459d8e9e33e4e2b7b06fe33a6bfceeec77214e726872280e55c479e0679034b59a965846cb837d8a4ab0633c0614eab6345618cd85e23d2bdd514dbcf40734d6c857dc1cef7580df187d97e589de02e234a4ae405963308c226757c2a2bc157e60e7871145160ebc175c3524780a03718122b5169d97db49574876f3c7e1073c19183dca5019ca4c6a51c8c71a9b7d58e7c2d0eac9f01f10c25fc5d839dbe31a5ebed14c59c6ba8dd3f1af5c6ae0ce2b1319dded5a2e24691c41cedd739fb22991d735a92e76f3d49ac1094d2ed67dbb157f9e729b51220e784a300382e72f980c14bbd793abd7a980057897051ac3c94bbbe091f073ae265dcde6f0bbdbb59ffd7f6d1ec2ca103bbc986cd77608cea9cc50839e46b9ad6734d906da5384f0a4e8766fd83f67b806f6be5a1b79dd5e441ceebc781f6082f7fcffd293467817f3f257a75bda65be56c9ff9d288f20e7ae65277ca837a9d74e73bc56b743a2fc88dbbd206ff58506dff0dbb3073e14eb67ead55eef4e239ce0be98aed98916dd72926fa67c60fe68db8839dd51a6d302524dd7aa9c31b11ec3d58d0e11f1146f3f5ff8d11cff4224c1de050d63004073c251f80ef22abb021716916048ab8ba407624dc9812360ba1e33180b8411f,0x1a24355a5761b9ff86dad5043aee9e9b5436bb1b3dbbcb123063df9467dfda56e1de89e7c57ae8980beac8f7eb8a6bf2e43e831dce6eaee8fedf7ab6bbbfe62161988738ec6c58cab89c76bfd419ed3f2f7a3c662a9dc8adb9d266ee436e8b7fc88aacc66ecc316120d757fe4b5e6d3af809760e7e20ad9cc12b58814e3a407f0e19df0106bd29011f140b83c72c3579a5809e44724ee73469d97a7b3737ad6835fbabfcdb7f14feee5955d87f11f61d443a7075ffeb3d45fd3ddec1aee0ebaddd61f93cd1ea01738ade300a4f55d8817dd69a1438f080d20df5a7dc7b452f21e47a3f8cfc034785f622f29a7d7eebb23bc861f8b06fbea6d7d969bdb379c2ce6b626b2c622fb9af6d18376cb5ee925fb1837e60dc11de7fd1db2308074b5757f5c21a1e47c52da41ecd36a7a4041bf7fd7d4f87a0dbe4d3aedcc83ac7ae5abcfa9d597e9f2d75ab4ca260df80ef0b18021b75644441571bf7b5837ab3f7f12add82b6a4d69515bf073bf2c3bbc392e30be4f955c0631f8bbb1061c545f75bf9d922c8df822839e0d6c38e19099261ade14e3a1ee1603c73064032d862eb3c9e0c59ecc1ce05005daa810734cf204d7a19b8104dd95a0563545c81295127e05a27ce2ca83f3a50117,0x1960fda76bf95e7da4c6bb6151ae4e1b2487c5f5b053e5f96e4fdcdf9f3eff15f221af26edf07ddfe150829dfcdaefb9017bf79c3692e3fe1b1bd958f63bcd5db415f306d19f297cbac9ebf65746953a6e89ddf9e6eacea0afb3252da2707360eb95e53c5493e9de5f5a043c16fb057b6cffadac5dbec1eeec886bc8b7ef27e5c3abff110ab82ddfb3fd885db633a7790f5fe4e2e390c3a671d999ad90416f36517d6587b32c1dd649eb4e3bdd9301b6cec9d62bb20b7bc72b6fb0e9c097defba87c6128f24017d5788f2c85905bb8be0f6ea5a6e0362dc28d8bb18cf7a3682ec2f3607d5a82fdf0288c098e97dcf1708f6ae14611c7502f8d5cdb1f963417f23e76e5bfb8c9299d9fe287354f7679114d4ba259cb2d20bfa6476365e4debe97bdb23f3b9818f6752870a2f4dbff8505fe623b5bfcf67a5c6af286c7ec50b1d63293c1637f7521282fde14155d11c3de3bf2dd370a60c5ec5eb80460b05f61a749418e08be0e5044570c82388614115f12a09abe73049e668825aa36fa8f0aa40ef,0x1aff6ff0fe6dd7fc87bbfe102fc26c5dc96cd1d13d55d9cde1819d8c6d056d6b995e32fd385cc6040df26f9add19eacf6e1bfde64f48206f722de2b7eee1a38f7e5dba126de103bb02564d2d24db92bd017f9b0d8637081fe672d133acc36f07100e823d877d2d40fef52b06df131f265f329b47a35a1b6f420876069b2c95aa26e3977784bed460c9b14f7047c88ae67634261a8afd8be6e6f389c3cbf9823dadf96fdf5d99f7b10e06cf87e1634599393c12f36d0d0f5f5347d81077208e0dc394fde9b6a0976ee5ae63ede38bbf1ff8480f13d1e419ccb8f104fcf375a541b5a4aed232def9fc68b3a063f6861827dc975de24ce133261446648cf67fa0e974c6d7ed414e0bbce1065f2b834e21c1c87da0fd28b0817f18447cce83b6ac0cf,0xfaaf904c5edc4c4c82e4b36d201f53375977013bbcbeced809dab7be31acc05f1ccf7bef7a02f8618e99ebbef01bb16ed5fc38b1ea80fe9d9b7972f1f3f407f0f272b4753737baa0476bbadf7058fcc6774f027acec3b22d8b86f5c0b10815e4198e89ae6d3c072bd7c0ae0e341e18403085a11a425a84efb13407f,0x3dc8420081ce1b,0x1fee00,0x1fee00,0x1fee00,0x1fee00,0x1fee00,0x1fee00,0x1fee00,0x1fee00,0x1fee00,0x1c6e00]
def u68 : Nat := readWords [0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x21c04dcd657950e028a14e978870153d0bfda4380b1cf7641a1c05d23871550e030d75033d87004b00b713e3c0000000000f57,0x7d620da81fec79e226bf6fab4d7bfbe10f6287e24f64d63f2e13aedffa59355f2fda73e90d4e2fc071459548fc0758bd4e1fc07a1135aefc07edaab3ebc083eda7d9fc089502c17bc08f08d8977fb2de4777dc74f,0x7cdcd657a3e8a14e96ff53d0bfdffb1cf763ffdd2387157f0d750341f9a43d4e6fd7a6efe9ce2fc0718048603c077a2e47f7c07e4862f8bc0857fb9177c08d5a0f44bc095eb27777c09f49d9ef7f455b81a36074f,0x7d620da857d8f3c44afdbead35efdf087b137e24f64d77e5c275da7e964d57f7ed39f486ce1fc038a2caa3bc03ac5ea71bc03d089ad73c03f6d559dfc041f6d3edfc044a8160b7c047846c4cfed7d8bbcf0074f,0x7c9d86425fccbc4cf07db8e63ebfd273659c7d6a492d57d9bdf621fddd9c508fedeba877ce1fc02f3c66ce7c03bd172407c03f24317bfc042bfdc8c3c046ad07a0fc04af593bb7c04fa4ecf77ea11758e4a874f,0x7b6fef1577ada3dd4e7b9b192f3fb1587572fb18742637bdd35896fb5560f847c153dbaf4e1fc01c4e39bc3c0229d44263c01e058ec0fc01ee25130bc025a8436dfc0214c8f40fc0228b5b98fe6b98425ec874f,0x7e2e332a7fdaf7a0e9f9c5abf73f53061eeff59a767dfe4d7d509fdcf879dbfd95d9664e0fc37d627e323c02d0a2bb77c03375480f7c03061c1e77c0325765d73c0345b9c503c03612b0653e4e02e0b5c874f,0x7c46b4b5cf8f7d2939f1b0e4723e5d8439a7c8f4a3e5f91bc644ff405eff97e70bbfd6ce0fc029d5e39a78050ee55d0f00aae56321e01689233dfc02bb8f653f8062574b1ff00b5256fb1ff3e80a882c747,0x7d6f0865bfb4c104d1f90606d03eefb0e36fdf7524f0fc7394a0bf9c24b2d3f887e15b4e0fc0375627af78070585274f00e5519a83e01da493a7bc03d968f88f807fed9464f0108227cc5fdff27fd8ac747,0x7c4d63dfef891c6da9f1f2e36f7e26a4366fcbb0c115f8bf12ddbf31754407e5a6d0cace0fc0266d5c28780528474eef00977c228fe0142971967c02a43217b780510ed105f00ab7c6b35fc529c7226c747,0x7df892ce0fbd6d81f7f8c44eaabeeb9f0bb7e87951abfcf12d83bfb16ae467f7b59291ce0fc035f18c2ef806ee425ecf00f076d119e01daa4e9d7c03cf5e7dbf807d5a5e84f01012637a5fb2481b60a4747,0x7c3ef75bff981c1ae5f2178952fe64bad12fcba9e0def99bb1583f3b2e2eb7e405f83ace0fc02a28babe7805232cf8ef00a8ce625be0157e37eb7c02bdb824f7805c27bee9f00b7676705f972b51a14c747,0x7e1f1a415fc4acec95fc5fc1233f874b0967e9649672fd7859a13fec6ffbc7fd77ffe1ce0fc03d732214f807ac782f6f00fb9fd5f5e020a766447c043ab564c7808a94d1eef011de27349f8328ff6554747,0x7d789b0e7f96eab443f61da660fe91ea2e4fd8daa7bffac55a905f67c474bfee0b5f7bce0fc02ac832c5f8064294baff00c523d03be018247095bc030ee7b4c78061983f30f00d1cec95df65678f04c4747,0x7c093527d7bfb7158bfbac9cc9efc3f02c327c29c19e87c2d861ed7c1ab0d3f7c0eb466ece1fc0498b65477808f6804ecf0118a808c5e024c9f993bc04917d99c7809b34bd14f0139e80207f4ed07fd0c8747,0x7ddafd399fb28f95d9f60e3b7a3f39863be7e35295befd7550aa7fb11b128ff41890a74e0fc03469b28078065a6e401f00df5de343e01b7206ba3c0358923f17806bbacf00f00dc495931f2caab48d88747,0x7c57c48507c78deb0dfc3cbfd917c7992405fc3a582187cbfd8b2ffcac1ab7efcebf8addce1fc052f2f52bf80acf22453f01557f4701e02a372d837c05ae10fcbf80b839366df017cae6d9ff130e9326ac747,0x7e918307fff657115dfcf0a7a03fe0183e27e925e6dcffc5484adfad9b930bf8330c1b4e0fc0819414e0f0203e7ed87c08e505fdef0224fc269fc0866b7caaf0233878a9bc0808a8d7ffeb75dc530873f,0x107b7664286db6ceec795174e213ab9c5105f74f58837568a7429a1e0f79639481708789614c8041924822e1174087b136f67278b07fec0429adecee0cb2e195be0ffe88843c453397763e235c7d06a5fadc846d6b0bc58e25a063692f82108d7a0a6e7953e1a421e340127c30e4591a389dc3922c68ade33a31c81f1f13cc17a4832c66bef2561805e10f1d2486e187f2afc2c31012a463f5fd3970c692d3d8f8469f042609bbc393b7e0910878aade2bfc4e9d110e37f292d701bafc9e8338638040a7d0a4607500e83cde19cd7843c0c852da3404d1aef74014c4bf74027aa01b40855d8b7c05d0be1bce3c4d572fdc95582fce1fc0c8a67718f032e446313c0c95ddae8f0311b11bffc0d25732bef032b830993c0dc179504fcc88fbd0dc73f,0x119ab63e23decd554eecb94391bb92394bd75cfab1f6e56ecb1e5ffe8ab16a307fcab403911793ad3e2491d93c50c228088aeb51719ffd0b22713818698fff0483fc4f4a5bc8e76d9d9164371ee3534be0c696ae77a05b646123be2e73a10ed9441fed6a0239de17906c9bb9569322839ce251b5eaf53eb5562cc1422f3bdeaec9e0ff0c9ba7950ed9ff2f0e8c629d1e92948112a7fe9f1b9b130738db80b990bdf7850839d36240928f64f9a6a2faea5bfb8cf6b7d173a94070e30e89870cd7fd8c59f83fd0ce947ed0861be0d472c3de46fcb367c4290663c5715bc3c91fd27e6cf81359c20e17826e8e1baab9461beba9a63a979812264eb24232ef80ae6127af4b7c6aae9a107115bcb8115da5c351f9b7dc9543e146f1e01c8932182b2631c7a0d41b8fe7b97083a4c0856eacce0e43882b8c1b89dd044e8d710e74a193cf779785f68fd0ec497e841c9226104cd2dff335213a08bc75fbd66518d06e74eabf60a4ec115ce6ac7d940420e1569a29e19775d66328ace4e20dbc3ba27c8e6fa4a2d815e7e6bad2f7e33e77a107196b328b122d320d2122b2f5201ea6af59d7aa613e493de537357a9dea1dde47083951cd2e6c20093da613a439271239684492dde91143b537b0e1834107591444651843c8755d3ce3485df5704daed8782ad8e33c2f39bd460ee1a14b0f5b24f4ce37b3e4c21e00fd749a5c00d775e17804fa59f13001b52025e004ed0d7240173504c3803156e66d8f15cf8cc413f,0x1507f3f2532c08fd4f38a3bd6320f1f523de1cd536635b58825357a0c37d507b97d90e2f2c30b1ce6501e12ccbfec909b69af413652b77ad56a760e90e89e083fe32148f9cdfe73a2469aa60f4650d74a47017531c74b3d27cd79ccbd5558f285c20f1f0c0cfe66f1eaa238a463663db9ef6e6bea717e666d01633faff8e28c12262a1071c55e35b2071edaf3c6374b34ab6ef197ed11d87339c181d2d31446dcefb2085083994cd7353714283678a4af3dd19be21cf7dc3eddc1373e663d5d3ae578061e83fc6ff2092cccfe2e74adf6a255d380bead20a9f664da99a91d0a123d56b8ad10fc20e319f34723597d70a36ab8e8263c8f4ee5bf4601323aaa3c631fed1eaa63716261071b67a5371db5662520e000cb38895ea5557ead478e94667d92f1e4f3588c1b290838d36bc168e80701c8f0699a39095a0d99eb76ae7b9f42185ba8f9051e4d8d16a841c73886164cd48c684c4e291ae29207f04d1ba8884edcc6cf5dcf03bf5a2d4a1b420e6829b11679d49666e569349a34b0b59e3e586902696713e2751873f3c73edb6e1072e7c3e0f905546115fc74ef16fc3dd6f2d776fe5777ec6cb16f08eeb722ad6c70838cc21f4c8bfd04b697e184ff94fac361bf625a9f8bbd1cef8f633fb6cd3d83a5841c9b1ae4f66d0e9acf1c55d1f99a101381c36bc1a222bfb161f170589c9c00b46ce421e0145586e380f1af720a015309d0580451e401a03c64caae8028dc772200c04f8d5db66f33858137,0x13dd34b9a3966d04e6a82868a6cd87425d4a2a3bd96a4fb88eff7987ab5077a14bb97d28a87727c2a7cb48c590ea3498f1d32b29f2788d47bc2b197f83bd141bd6e9502063410592aac193005053dbc688e63cd48a7b13e84263141de98d0965411d743a5b8ad8d636b0da9da015941ffa67a39f782f88094b60ef44fb62ca6f6afad29e9d42becb29343cd257a718c0253c82133d76d331077a27209a530b2c76b1d9b095cf20e9a3ccf4dd24d15dab70487bfb0b5f183bc876878d2884d574ab84bd734f26a347981bf52abf4decbe1a80182621c2c1ee404f722957a778a64fb79d9a00b44e448a5a3950066b2618162fc34fd54e0f7268a2804b18c22d30b155b4dc6d4ed259a6524b184475304aee963f5c0dd07b93f513225d2c0cd993ca2567a01ded9463ac526300cac97d8c4cf2fc484f83dcb03fb4b30a09814d0b480339c0c25cb5b9bc933b0bc04d18ff879f01d08c1ee623d97a9a0c3b7a6c291349e498d626cd1d7d9b2edfaa6fcec11d1bf0f420f738fadd74e0bc7013b1e14fcef92f213b0d7c0cf4e45993af5f2beba578b307b9f6c2c727eb63069e39f656890ac3b9ffed7ba7d1d92da02e2137744926183dd15a6b7f3fed708505bb60d4976293d16fd6c546d7a0250d02465c730b3241ee024dd5e46023c48bf20242749aa0270f392602766382a0248af47602596e9bb9975a44e0127,0x117108a91750f9f187a40318513cf1869e6317e860718fe5bfa61eb790738d1d7238d3d73f8da51418dd70218d9ef728dae0dd8e6fd2ad9ae0b8839c7771eac78e4b1c7b21e94882fc14947d3cc85b08bc8b57aa7251ae741ce449065249859065637fe65c3503e547be4a4d99bb2611fab7b19c2a60e72e703fd306189933fd6933692df32e8880136399f93619dffee89a190738ddd9cc469003c23d6cf1123fbe628ca0ce74783407e3e27f9189afab783bc847fd6a3b8b13727c7f8d90dedb348ab60e64f74c49259ddf2c81d24241de4fd9ab33035fc2938be734a49a38a524637d2eeb86d96dc3c266fa03820ef2ca136c9a28e324c1ebf9a5f420792dc0bec9b37e6f4c84fc3b50e009707798c07294d63ccd6737f32d34afd979a90c3e4de54f1e76280f9bac46af83bcdd3591e6aa381f3eab40f9f22371cf2f447a7fb7f5b3b3ce0fe85194a41de9139c83407621ba2d3743d262f1c6894ddaf4cf48faa2cbc1a7a3760a60ef50a1e7da926ad1d2eaff02a808fa156ff7f6aafaf13d588311ffbff2cb0779896dc725e6d80995ff17ba61e2733988cbcb26974e1a9a2e20b724631d983dcc7e4e4b37c1279ce0215f13940bb74efb48cd3be7fa24e0a8967a4ae01c41ee03b9e645c07f1bc4580f508c2501f799a1e03ff8990c0872e78380fb1a4ddad2d1c1c411f,0x10e6c44c50d8fd0e19e84402a450eb568427f859111480fdb373f06b8402c590b2adf20f8bd5423df7184144fd05a65a212f2e3e080f25837c239a3f8620ea108a8182140889c242586833f8690a5438b124f9141be13e48cc360f2d84c63d30afde22146cd441cf96885c786190a4a320df0b209c61dd2e442b1471860e0fb0b66a8a1062bfc33714bcc7850306f8640e611080bb218238b4362f86866521509621f61cd301e877940837c374ec08942e130d950be1e6a54c399517854cb5b1057fa35753f141be1f7064c5159fe87b0027115c2ce20ce1b430b137892571db6648220df11f37562dc8c9445d36c89c91b512ab08e1c10444534c5ee0f849706f898089319b83ee279f6cc58d8fe8a92d5d1022e522f2c4d7341c0f837c5bbf0b8d87de11660c8a313348c5eff7589dbee7194e9efb7ca8041be337b98c763d7a8d248811b538f234da26460c4f28d1cb19ec614e20df1c901b243a4cf475afb48ee6c451dc2c06368ecdc768e6ffe5afbd06f87fad98891ef138832d8c889c58e880a59987ed47188b8880c33c04f839c47b22cc4fcf94c47a27b44f70ce44ae472c48e2f7c4f05e1e400dcdc1ce013cdf4d00adf9618054175fc02b4268a01546b4b00a6e6138057a43be61c6ba2810f,0x105c49dc0d584f0433b8413d9fb053e02c17d8e3034544642613106b832146a0741e1824927e0ac9aa82d8d2e0cf74d81c866334dc28835c1b3ea303f54b413ef1505df7a418cf730711b440f94ffa52e8d41ae0edaeb822a76e0ae4a5833524e0d8e5f83dd41a088da1d87ba0e0d70821784130d8105faa4c194981076d86c1f228f04b34d6f7cb5d06b842204e0a974a82f68fa0f526c841985211464a829b84398618b835c2485a705e4b9c1a66d107e4e842219070992bec198793db695b41ae145605838f13a0dab9784a92e214100c84d60520e4b90f6a4cf60d7057123608f1a0c0f62e9827e01305a036209f9174102601c00f61d06f82f5765050f2aa08b4e4415c168834640d05a64f208751562d0c05837c1ac85f82e1bf504fbebe0bb9dac1db87883379a70553dab2f954dc1be0fd39641b88f682d93eb06b094a10de9fc1d7405830f1d5a55aef20df09032120fc79a41a4a0e83da23309a6e2e10ee3441c4ffada5214d06f852e831091af560f478ec23bf61859181109d25461088c4f17a97a837c2fffb6855432708fcd4a15101d434366485ca55309e4d57b3691ec1be00e37e4e00cab10e00ae196e00cbca3a00f7b40200df7dd200c0e1ab18dbbb3c107,0x1080fc1048fb905c80b06e2ff0739b9082bdb04741decf7410638443368269f2830eef83a47e83d26e8452e3825b86fc61ed831c120cde051d6f033d4581edc0410310e092967027fa6c15728c19e09909d02b69181b7aa4105b7e08959304dbdf815360e25a6120cf05130f8170d6c0e961a08ae7b048e6e829478c0b449b213a9906782b20a40c420a07c097049cff826becc15f24e05fe71985462833c16f03a0686db042036827467c149e760baf05033163d04d5f419e0c3779037aee8232e5414ed5e0afcdd063a9281b40a6a5f6820cf06840081dbc3c12c70a0b2ab105dd2b835350c0e8f8f661789067837aefc0fe3a20a098d05f6cc8321dcc1c6fee07c6ffbd55ba833c1dc29208838b055e0e8330c941ad1360f3949042aa3e435a2c19e0fef3904903382e09fc1b55e60e5ead082895823bbf75195b60cf088c4882732d418b5020eadf507b7cf846250c1330bfc2b369067849789c1518220d4e0d07e2e1842664c25b5ee0a5649ef5f6f833c278c360b60a50728dc843f87c23cc9a1454f10591f9ff4ccbc19e00aa91e801894ae007bf548024ac42009ab9f802bf63a0060838f4b87f240f7,0x100f6dc40a7ec3028ddcc100c59026033c0ef0af03931578a9ce106be8c8ef7dd0bb65ca79d8a6a14941a4a4c9e931cd829d19efdbb4ecbb23647804d8a9d1ff5dab4550ee0c14e00c4f5c03afc7806233101614320199f04045c328097e15e142f120df7ead79db51529ff61fbb38c7b408d9517833150b053bd4a9c3edef599f4f49bd6b98b45760385aa08827c04227d01a887404261d01cb46c0429e1012ced405f729d00524c1ae08ef4a0e62c608f8560f9522090a760a30da0cfb0bd31bea0c704de1307d7b104e3870881e104f05b05907507185dfc498d063815462411247205588f04a6fa815a2840c2d7207c47b888a6d833c0bad7608b8b7029aea823983c0958d206bd5303fd7bca3b3cc19e068405043f2681992dc107f5a05c9fb040a2781f8b9e87fa2a0cf039ec4824227c0e70b20800b302d4b08215c7410568b621a9906781e180c148f3a092c0104f22181fa984159fca09a6a7c1760b833c10ab3e0b61db0514fe82be16c11914e0bfe4d055b6fe9fb37419e004a21480194c5a005a71480186c62004e475801ab526005f86ac04e62300f7,0x15842ed9cceac99d32b6a6b5c09a92303f80dd582fd482fef84f6a8416c83950849c6f2fd3829e334ea8bd2426548ccd3d4eb5b90d443c10e68c6d2b6d2ab2f36ca4b24b31946bac6087041b283491412d160be0505d0681afe416607c797b057ac075dabe66b99308993454c22df6b51db823c06d8d05f57417e0b09e6dc209830721bc24c1be5efd416f1847d4b3a906fca1ba6483a9496da09a7d5a09732f1d9eef67a9e571d6339e413b8a7a56ca704b82044f067ea609404c176c482dcf103492e0b00af8ecbd82fd59d9ba81d319ab227f4be40a7a376a03a9876413e02e9460b76d60b55ee131b520f930e0d5492117c43cadd060c7831e7a18693e1918b34b284c3469f361bf941d2905392485ac7c4ab806c2abaa8b9fbe63abb9a4a3ed0829c0dae6e0bcc8503f9b5829d9bc145aba05259504d7c3f18081c19e024eb6c06a350804979302157a2011335c040b1680b8e83a0f0b800df,0x80c0e050281403f11231baddcba809c2e271087c3e1d0aebc09e07846178421080a02f060570420bc1582905a0f41df3d02fb3c4c0b7bdb4b39e811c2f44443ec33c3a42e42cf9fc0ce15b10f87c435a1cd0bf85df9fe06f062c1d708b41c9061c08b02578bb03b81eb062a09a413682ed06b20c9f92a81fd7162d5ee5a65c55745644e140ce15f221ee1ece1aa61d12181e1753d076087063483b7422060d6705e280dcc078bc4c304781c060bab823ce08ba82a960c5f830bbc9af825d7e8c857833ae37de64b229610a85bc0fe0696a07e7e08fa6070a20b48e0bc4608fc38e28c0a7,0x7f009e031c0e383cf0f8e3f1e10c4e,0x1ff14e40,0x1ff14e40,0x1ff14e40,0x1ff14e40,0x1ff14e40,0x1ff14e40,0x1c714e40]
def r68 : Row := ⟨l68,u68⟩
def l131 : Nat := readWords [0xfe214302047fc040000000000f51,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x3fef5e7efdc00f48,0x270017a8106ac7002f17e0089e005f864dff1c00b26c637238017497e0e47002d6133009e009507c2abc2f5e7efdc00d4f,0xb6073e131fc97b5fcbf68f1e8b51f4e00683c56ddf002fba5d0ff8017acd0edfc00bf524962e00636f2833f002e9d3f47b801740487cc2f062f6974094f,0x16c973464ef9687772ff2bd0408be78baaa9fda261ff6fa2bb9c951fae006752265f70032f5a4e8b801a17c5317c00d2ccb306e0065e943d1700305e7089b80193a8b6c42e8dca9fc7494f,0x1ee7a79157fd64f59751f3e006d4c5fc370035d7996df801c5628c17c00cd5007e2e006fa47d61f003489cfbbf801e4398b042de6d3d44a894f,0x1ef4baad46ffb8b9317fd4721a2bf375e3877e207d55efdfa5a8451fbe0079c312eb70037faf40eb801e23c395dc00e3fa3606e006b934181700385e8f1bb801cbabbec42d694e8942c94f,0xb7bd3c84fffdc6faabff44203c51f5e007fd15ffd7004129ff5ef801b2b018bfc0107d963fee0081757a51f003ab03b80b80208fe2eac2caad843e9494f,0x59f79876cfe24312ff5de5d3931de63c720d7e4070038de3aebb93520ae0086c66023700442295d3b801f7aab017c00f8d8fd02e0089589e6570047b96043b8022009e42c2c0e64d898c94f,0x7a58852017e2f10ea1d203e00a55b10a3f004ae87d3ab8028d255ce7c011778615fe008ff3f4d97004599aa72f8024a57b6242b3218c612c94f,0x5a92d8f04de5dc65ba5f0ac6bdd7e735ff725e7ab0b93df1323cd4fe16c953e520dc011e45c387c0163a5520bc01182be843c0102e61dbfc0164b3ae93c01361b51a3c01153ba03a2a8ade3c77474f,0x5a95c1db17f077ca85d203e008f690e2ff005552330af802bc5c9c35c01523b9287e00a2ee84a3f0053c79acab80262d2bd8e297572a1db094f,0x5b337d00d7f5e8182fdef8e197bfe9c37d825e470c14a5eb048222d20ae00e221ce1df0048fbc9ceb803bbf96795c016100bf6ee00b7e6d5e97005278a216b8034113c47428b9da13f8894f,0x5bb8498a6fff8688c8df11d9407d205e00a559ede1f007283e12af803ca0a7225c0180885a1be00a4b7ebcbf0059825dcbb80397e6aa0c2788d00dd1c94f,0x163de4f2beba815def7fe6cfbff92f2ae90f3376b9b3d33fbcc8733a521ae00ec091bcf700616a3651b803ea04f285c016a66abe2e00aed3a633f00635f50afb802fcf8707c26835fd99ec94f,0x1eaa2f9f04fa945e31ad213e013edc8399f004d818f9db803e130c79fc01de7b0a22e011551c953f0084c9dc39f8040aecb6542527f772d1894f,0x1164dd5643d4d59510cd951776533bb13a0a96c4fcec6307a89c04692200360aee9d970e27df72a89c04f6e1d9826488d1ff87b20240583dc52765dd13ff491446be9dd12e967475dead531624f3044238b3312a4f21c1efae5efae87c6182e29884bee991866e202f6838926df97987b0bfe6b4af5a0f7101d0a1c3c985070e6dfea735295b30d4e694c356e9bbc3d4804c2a57f1d07be286ab2217d69d0846fc39f7ccbf3481d42ae779532c88290ed5a0c1f46783dc001d8082100059c191c000ced6b700b7bb6724001209c370003ad0a2422c4dfd6784b21f173d61fc01b85909a7c023607a957c022401cb03c020c6fe9ebc01fa9afc47c01e86a11ebc024cc94482240c67585d074f,0x10ce0b57220432974335588987f1807910ce58b2200ad3543d7758cc90e97e707f8480539f96050ab612c5872c31f5be383cd4c130e561d4615ea307c3ca7fa383fe018ab1f9da9b1ba2a053e5c7d1706f96efe75f73efc481fdc8db641be1d74490e4b722b185a4c2bb0f2e4f9e1e1efffc3b59a31863572138fc177920ff0bf535ce1f1d78cc39d2ec388052dfb0fbe030e222e3dec39f465bc6811b5b07f87ed82c111e1e3c221c9b59434e05ecc72ff38f106cbe5e223573743e1d9de83fc468c278c5b6b2450c021fa315f2f6743a8190c884c4a670a4eb3c21d264fb41ff0dbff5a4350ce0b8737d7b310f37076222b4c743779be4872bf341100dfa320ff87b0bd221fd35e943b58e8687aba20d87e2b60a21a9ab7c3ead87388baee1707fc17845270e0a7e1f063eaaa4429692687397fdf0c89e143053560ec3f9e53183fc3b3bd18870e474b0f4387770435475c30d236dbef519cb0aaee6bafded06fc1fe25735ae8d79a62a2f9b7218cc977123cdf7838c4d192a2e08c75fc9a56120f71a3555847590be72136cf5c7fa17931b5a05ffde47d45f637d17467533f107b8af45cefead89be8c3b09e6336700b8b05077be857bf68c760dde2e1688a83dfa976bd70e9d0bffb25974312ba07b45abf395184a9c1c62ac07f161f2e2c1ee0005d8a76d001c7d8b708001668466c007216b702000547e4f100021a91a1800e159114e290dbf9ab414f,0x11d102a5e40e6a0cc8123bbf92de1239f1bcf8223fb80ccfa2dfc388e20febb07f90a32f4d2291c4b22da4b82f8ed7db28bf554fd1c430ee6337b104c9fc597683fc65cedddef83801d185975d234e836c465672288f0c2aa71e8d0f26470e346c1fe368480ef7bd5b8d8d85ecd51fc7dc963b3e5bec902c0ae8cf767cddd9e45620ff1bc1e3ba39f717648812cfa919e1e9bd8ae14be476a725479c4e7991fd0ad907fe7652b351a74fc1a3cd50b5c891f68c8dc0d693d1adaafe38d727346c4812e83fc7cee24b8eb23473230c4e4640547cef463fd6f8f9619cb214dcbcf999ed67c1fe32caa9d46dc50a18db385e5225bd53e474aa0946f8e210e57c031f19b6f0be0ff1e1d9c663fd7e3bc8c13049928b8e992716a2af9e44b2dc6a338f3e20924f707f8ea37e6f1e8796e24456cedc7d21d7c929138ed282181df9940c6c6fff6d0283fc767a7dd8f8bf7ed23cfcf263e7ba0671133e9e90094755beee406634dbaa3c1fe43a3fc7484054e4ddd6c4231a5d61f245e32b6c7eef9a392a81635bbe01cae0ff248a14923e4f7caee7ccd81db6368e71f8cd63e2a43ee96c4a769e8b5e20c507f8d8a943f1a2097da3e16748c798f3368ee7c3efacccdc2a3e4636a473d4ccf83fc85981d7d6a8f83f1ecf94b3544d85546bf49988f09583521da481e34d586d41fe00577440490005a97fc5801581672a40017d99c6a000d5686dd00282c99bd80032fa3f4615e1834eb014f,0x1970d4d7b0a6d8f930a340d490c844cad0b9b82690cfd225509c72fb30d9b7f3108388806acc8804806c878c6f1fcab11fe78500973f85c5d1da85a96ba2863ed803841c3406fb0439508f7437ead844373b096c4788870443a9490e52d0cc543225f95c20e212e832e1bef894f1d348432152c03f61974f70a19b5abb61742624e136b2a3a1070da648130dd905cf0ea6114713de69a78e66733d0a7fb9050ae5e7b90caa223b083878c6dbd883c78b386cade94c74ee1e986bd35ce86ce780f835c30bcc490284d841e39d179e7fa9ea5cd8f6169fff53e38eaa8e2e2f47e8b5c6269d12d1c1ce143b820a14cfc44a1a22a4aa19d1ee021ca6da3e1c2295ab07cd761e1130b34e10784d22bf961138b886ea87bfc57e791c32bb9aa2811b6bb79bac688f7073a22c8bddb647e0ec517183628d37cb0b1179d5d65d86ef21091803441083bc3dff9e544653e15c38372d161011b3bc338bcfbc3f8a9fa441c6cc244d347a3c20fff6fe034802469e8f54abc1fb673e1a2b9c86b460998978e67c1711da63f6e0fff41fd79e2664db24556d7df896426e9127d50ce2358f95c5baf5058c0bd43107faafbf2256263a86bb43a6b5f23e83afc5450d6d97f46dff3c17809d65883bc7e8a7528e3e4fe5f291210e2a4d79945f1edc08ded7daf1a95a2ce46eae35c1fe001fa4d80600eaae5daa00169a20fa0017ae5672001a8bc26e001822a4b2001ba05adff39b44c760147,0x117ae48e91c675d8b1d334163e3e0429b0e03e9d1114afd2511cabda9117021e108388d087db8a80a0658a1a65a489fa43158ca661828cc8d4169058762df3cfd482841c4f01e0dc578fa0347570ad178727f4343a25be1c3afb72cc428476f439aa482c20f0365f6d90eb704b889674e0e848971f8d391936b8e8c7332c2e7b641560ef15f27e05153321e31784a02f1a1fc46f1c27942d1df35fc7e14e257d15e933330838d7270a091b458fee71ae38c8a3c1d998a336f868a8a36128be4370b8bd69734841c89294eaf3cd26ea4515377a46a14795f293b8af43cfffdd42b9527e442390d7420ec2a04db7f67cccb9aa5955c762fe2e21a3cb7dcdf74c44d0e562d831320ef113049d9116134db13e3ce5f11cb0b0314fc03c91a4f4f1b1d388e7bc13d841b083ba0d4ffe1779347023117b943da76beac15d695f4dcb2270d47980c31a83bd48652f159263e3d3159d6962f82fd58f4b08574e809eda5c07158d0e5e941ef75e8763a2f68c4aa3541065a37f093de48c21cef76ccd47a3b7003923aa608c6107b46e9fcd1a5b9d49157533371d11dcb9197a2e35b45e2ee3111d47e9188612cb08388a106528e5774838da86e7191113357d7330cf38fe0f291d39b395288e9ce37841e0874133116d0998d7e00ecf25ccbeb05a3534617d45c2851e9ec5cdadc1de003efd652e0148fbebf2002b5043f2002bc63892002d59be260036584596003fbaf507d9a65af49c147,0x1418ffead4db52e541052cfd2320cc7403ce6d5b5decb565d9c2fe747d91907bcbece8cbc1798c2a60be9c6b7072b910882b52856c1ff6770a0fd5c817074d4d4d843d77d29b333c5aed6a6260dc018dff60f9394afe35e119d2888bbd0e5d941de1381919f0a4b7da6859f9f7f42e1f9d7a1bdb06bb13609df8ca8b3b75423d0af6a10f08d5cabb849aff9ec279522f6179b535b0f99cd70c8640f4141425996a0f791bc5087aca25d8d79aee1ebff68e962d8c9bae4393462e62a769c868fb7427c9583bd715b22aeed82995d4880cbc6b413d91fc3e73a326255b9c888cd8eed141deba704cd9bdc3dbad89caaeab1cef32591b1399f21f9ba50234e8e8dbd60ef0b597893869be9ef42b5432b2204fd401129eb019c4699616c23ce25921581f1d3087853293ad438fd5966223392ed82bf357582a9327e420cb9fba0ef9070d087abe9e843db495d5f19b38a56032accc3431015e8b2f6f58483276d264d8cecf04541de2ccb282a2ddb78663cf670ce3f82b9d7f895b4361b353d6a1dddf3821ea5a99e10779d4320b8501475e858e9b3314fc797ecfacc755ea0e73f80b35c772970778d1b23718d2c15b99192f31afb0e4f3489b1ea9d86baeb23892789688901ae57841c4b159c8c5ac5b0cc604b29ec73ed2aec7a5db047af8fe534414c7c6c3ebd93b420e001dae54be001ef6553e00256e067a00220b01ce0023fb05ee002a176c2600242542d3af2191ebbc147,0x1a98c752dfcb4606d65df235b3db83d98c502f3d29217581d25be2321510778866dfe044efc9bb627b5d4d11cd4a516f96dd3a641e91c70a10b3f2d50a70fbcd843debc8e6f588b64daa92b4ed586f03693846b38cd2c117acd33bc88f77ec1dfa2f5563bf3066bde368567260cecb6d859c7d87ecfde5cbd177359e7a60ef664251e54657ce5823c7dcd97c59d5807d894e392b5778ac965fe267490d07b89d5e19ac69ab6d1a43be5f4bda9bb7c88707defd43a77d8b61a59d8670e50c129843e055479f7741b345f926f8f85ea63165e40667b1255906b825a45fc2440c41efc1a98c0f10d99c1287e12056c47c02a6a2a4f8df317d4586e921c8fd6f1521ec6e10f57cd9145f8a16756999d0d5d6015597582881e1ca88798cb156662292add07b8a801217464d712ea4b09c123c1e2bbc9876933f9c3e35baea2381fefb1897ff45843c7f2ca3ef6c1811bd0a86e8a884964ccfc2d9947c6162314730c6a93cc8767cdc9421e200485a311c46fa58b49d4506f901adaa11d7745307fa7294852a4f84429c2990610f8592563cf6cf63e32abc23504857d891a8a1c20b11c69ba5f5b111b5a7077ce5a2277026297f3a3e7afba84ddbe57cd216ad49f27bb43287cf5e5ac83bd809ef7d6a1df855866c9496e428ffde398ead766a23a61c4ba2f838eb4341ee0044c77e9e0051fcf276005dbfcd8e02cfdc058600350941ba00317760ea00417fc8078c90d8b89c147,0x1ce48cf3e3f42b2699f2657a3db48fb432b3bc54d2016cb0d6cbe8dcf09077b0fd5512f438ac7c1e33426e60f0ddc2c8336f13e3ab6ce48532383e2dab83dc3305b6b7182601f465f49a81b070406c5c1041d1f905200352c1632e4e704917663422facdb03391bd1b7e3262796ab20a937e255ad7ff8c50dc0bc50791816ce0ef4b89185d613985f751823f5d569c476c049cc6392d20b7b77f66e09bb4b507b848697b0a10d43ab5853571a261984567086c96325632632625c6a24893e0c2118ed845d68980e15d52be15e5d4fd55cbf6f85687aa1384cd29663f1fa9593988b5c1ee14ee1992869cb2d122adb99ccc3ec9ea0a091613dc81b69637e0a742aef820e03b1611793c21c5bd93fdae8716ceb334010785133b2caf1ae965c00cdac41e0bd077f179cfb57db2a4759646f3abc4074c7c80eaee28265b853d2afaaa837083bd67ed16b751e068d59d286b5d421e9dc5f992f671a290dcf25c3d927933041ee0e776be7844ae7f1613f1f7e9858d0a6be24720711c36100f1e08cf54768218c8e0a1178c20a51d2299f57022310f03f1b4da6590b6d07512defc1e1cf824f1fd077bc1428bee064868aeaf0df6db671dcbee828bb08f63dfbe93625758e127183dc3851ce0183167449416778e1704bcc155c124cdbd703c3c661412f2e5c7055ff284422e00269884f200274433da00242bdce2002552654a0026569d3600324f64760028a1fca356dbb365d8147,0x1643ff16530218877e03d1361aba6df762c6c95c995ea95ebef60ddf9fcb307bb4f098ea8c71300a7c1f30ba3b5670becb939ed6b314ecf1d6702cd7c0aa83ddc99740da87f0cee635967b845ab97ecc3fbdfc7a7e6561f78637a39e96941ee0d3fafee4197cac8d83c957e1b09142d5961458242dc38dbc7f4c0022b45d03302e7ba11f6944e2856eb638d7280920d895a4414244ce45911b1259cf598c538004af07bb87bc47ad4a29d8b36f5af2cd5279dcaf653b2cf49224b57755f2d30171083dde3904996eedb385ba2d99779a8078e3bcfb9d9e66062e72eb12b81a0ae3c1ef2369fc2b89f75d767f25fdd30463174142433c73541232cfdc83dc96fdca0f70d4a6671440e1286d0f5e2bdd4420af22b133283c1c636df9312ad47b7b7039c550b08bc3f154dae859259c412e9eef3a7a5aba8c97571395942c41999a71e9c52783dda6fe4a14c399725a075839b34469960f56ed98a3adb4e74618419b7cf7ec1ef261f0f1dd2e905720646cdca53d84f68941abf43b5d8b68238e7da3314ce0f70d4cb75d43be27ced0e87ea5444e1853931174bae1469de5ddb2c029476ec2d6bfa508b98e5d81b9423ed45985d2e599a54fa1e9a334db5a2972b79a929255fcb6b5bbb841ec787e0250773356e42205239d08479a8c41391e1dd07cef3fac24d9433708c3cfe7422e0047f63fb2005406198a004ca79be60047f6bfba0050106b4600541edd1600488407d325fca231c0147,0x1910d670d64d70594e36db9d24e56eb5f5219570f7773f4554624580e98cf07bca799e96a167dd0a7a6479a99268cfa37d0a0edbd3d6dd391ff470e33c2d83dda2cd4fb3e51c22d020ba754ff6170584a816f825e81cdbe8e6796873b42c1eefe58418ab5b4676a33eb4cb3fb70a6d866e81d08f84a6d6d84e1b98652420f7ae9aee368bac42184770c3df5a5941891576ad723148fa05a8b3ec82fded07bc7f8a4af015ea8abf3988f704a8ff5c362dee74f59e3bd9db9d8b330575d83dd7dc3e6ba52fdf2f4ec6dc1a9f61270d4d26c80bee463b983bac7e6d1ea972c1fe0f00b1d9c1e38ef4184818a89d09c9de08a1b0ce79245f0058c4cd0bc8cf7030f3c7a611f6a435f157ecc5417baf422e1e10adf852f57ddfd4b9bf900a7285e05021507bbc3df59f3e622d6a5a54a72c83e9e2c9d4f21f4c1d1d9b552ca67593a5c383df44d596f827077b591e38c153d37565b1090dd8bbbc06675956f39403b9641ef603364fcf66399b7a935c5b8d4c0d7402e38ed7c0cea786129e4e1341a160f757a1213eb00532ed835841db5beef378ad6c1d700f634be1458f6fcb669d7f07f85aaefc771149b4613241b75dec10d8649181eda12a90481032260902d2f64185ecf11847e35cef55994d016f6e25cfbcf8fdbe6ae4b195a1383e2ece9ec19dec723641ee00ec8127cc02108ecf9804e45713d00a305641e01e331791422bf838e2801b7c2bdfe30157662013f,0x165731aef38835bada231825db91f9398e430852c645d145adc7ec0aed8a70d07f98523a419489d9d6b13624fab02971c3a8496b84a8af2483d0e9899dc0a103c3841c25c1469842defb6d644bdcb1806426248e04085e7f414052c0dfb409d6ee6740e440148424e9f6c856c843e7627d5c107a13ef64697addc9cb796e4aa3662e5c80ecf0a0f769da359f37cf1b5fdc700f7842b16982ff3b8648ba38d57289656404d62707ba7e529078951d44aa2fe61bd0015e5196d6c479972b8e0a7b1c729cabf0f9b83fd0c2130db2e231a373f37d02d8812fc50ae6855a3b75c7794c971dacef52ef41fe790218ed544b0d39b44d5418be304cebfd5c3e532da6d5a4f44b77520bc1160ff7eeb9ed2d8d5c75e11395eecdbf387966265406e08c2a54e23e504c2d35e6907fb5c3415792dac802e8880b1d986e718c15269d9a6fd6ad71ee5a865a34349f83fdbe5baf3ceba43eb8257eac757c96d9ddf1b552c2cc5c43ae48c86768af917c1fe19b431c5c2710427186dd13d4f0eb78235e21b7ef67c5062bd688d8d79c07ec0bebfca11fe34e7ebf3885231c271424fb681119b6162a9f84179e7ef90de1f889ac6b07bc6ea07b5a9773cf32339773645cab23f39d0165ac58a34b8d041977a9ff63e83fc46a360348dce0b6f1d48cafc2609843a0f41286d01782c7cc987037d51eaa077ad016423e00ab66be64013da28df803994786d0039eeca1e00c3a3945401b9ea07d802f79f2d59eaf91018c13f,0x14d73d35a93845f560c33c6d9f8f8f5e627d6b362826dd5f1ef372ec51f077e3bc110661676659872746e842152af0bc7e365ed2c23989b3f826c3a60883dc752b20b91a9eca18754a6c23c7b6a448248025c08b215d1a694e3a4009a0fc1fecacbf75c614b0178e13e1631b7639aa3c79e2648a8b8a796d0f2efbe82387a0ff325f8cf4dc9df37c582829cc28864f2f10a19cc183d5941aa4fb5108244107bfacc55667365f69a0e10b5369a79059c34b6967ac813aa5278dcbfae832783ded4ff27341cdeadf61037d1345b05acb7d2cb73829f5ed0aada659470cbf41ee5e6ef9e99ca7eba76ad6a89b51a6ea7f502c5a1ce673758078cda07cb20e0f725e60e16675b99f6a5e1a6cafdf5a875bc9bbbe3fe3ebc540185c3915194f507fc3ed552e6d60276ca41b2de6ba0a249cd8882e75af65da08524ba93cb05383dc9064ae295b5afaf554b28067cee5e2f514867a93dfaaf3376baa8f13d97ba41ff0c86dd6483caf8c911a7d1f2805da0a9394af252fc1951b5366cdb4038c44e0ff557e9b26223431f8c7caa6d80bd93bfb98a996560ffb99f8d64fef36347507ba3e6e6ab5ac798de9116a13e85aa9afa0738fd53030adbb26ea64ddffd366f83fcf7d70d9a817cd69433fdae691024d7600f262baffb01035385998749614cd41fe01ec537d1015415a74807d343094051e646ea043ebda090168165558111d3075f0ee90d04812f,0x145638e760238d50e9388ac255bdbbeb7435177815099e17a718e6906fc0a68abb17c0eb025d65e9f509abe67a474b867b6afcdbc67ce74c837ccd41d761fd00ece1a4c1554a5aecf1dcefd8a937750150c24b3d84141ce86fae6a8b59176e41f2c3262a43a9d547c6899cc82eb04a56d07c81a0e769bbc2d428514d62639aba8c87995085bfd9bfe1f95695d8383d04e3073bd1a14caf10d31c93a421d4290c2ba42ed6b5bbe7bc552209c612134839d9292f329b7bb4152d0a40ace4685d15bf08ec5551355e8de7ac1b808641de4852ff0fb5ef60a886734af1818fba621db39f4421f2ca8b6ea7c5149e1cbe0ff1ef508b643913114b95609fe357f63d117a26821e5b8dbc4c7f5ee8719593907fc9331b9e5da4f1c3b185fea195bcbd5d741dba3424c80666fd1415a8839d7b1a9c2eaf102369905c3b41c9525a0fd75ae940dbb817ed6fca8b87641de5b6ac766bb74c9c8d44bab11d65df8631af349c8019fd08d29d81d1f6335720ff235e853e465230149b5b61598a20829ab8d600648942534b4121e197a2b08907f9353a5fbc76e602586a7b69f86938f3a872719aa875a3b0f888899038a4cbb3a841cb004ec2cc589c8d1a47f96e4580199c7697e578ff1140321b4378249e564141fe0292e6bd602d11fabe0355c27ee0928be876029b284b202f45cb3603632969b14ea136e8127,0x14f428674e335d86cd9d39db5e583e986646d13e9ac637905f9e793159956692ddb6132d8cae44766cef6ed34d60a0d982fe1a066cc98c74eea46df907f831cebc0203bd99b6dd4b4417f15b4bed96a1b9c80fc7bb03a547ceaeea5cfba53b63dbe0bf5015ed824e1753eacd5520d37240af64b72974bd375a9f6d063b69200b8c27db82ce4c7b75cc5e1feba6490c00ec7cf2205831c49f5458c4f30317e8b8a4903d3e2be970873207b1010c5e208ff641bf00f9c70cc6cf6bc0af09341b69b28704acfb655cf736d7820c7a08007b53de3b273c7d58d93d3b2d5c6864be437f7ef72e1063903560f9630cba2ff8d647d25098e3e8a51d258e23f5483c7bd9f8837c918d4f945abb92edd54f0b1844605124a8fc6e5f21d7a1e4a616441bea3fd28fefc74a7f7ddaa6b8db2902790b176b3fe175b2a6808c20d75b919eff66f356733d3f76e21145cfaad239c7d4a2c575454b5306b9516d992ea94ae77ae4562b59ceb059c8d2f04ae651d2ebcca7881837cc6ba739cf3da53d4fbdeaac6c26d6b1dfc0623897372d86766ba241be04c5f5fe0babf6e603a416fe0438a47e075f3e1207bb36fe041ce1d33f551ae4107,0x15dd6496fbe0778f8b3e4b92d033ae75cb2bdfb7ab7f632b319c6981bd9e7512d6ef7f35ecb85c61918d1c0ee96455c9a9cb6666bc3dc01affd84d607f3d2940214b454bfb82dd553765d367c30439d1d4f1527d9b4762a5e0d3ebacd05d478823d889bbdaf5ecab54cdc81bdb9f8471f2b9411e829ba5286be62d1dbea3b0c64aed74bc59660975a656737259f54a772d66de6d458e2707b5ee304fbfa055d82b21b5e4d1fc50a9ba257258e6bd74827d68b9d75a2dabafdad395b102ded01e2a0a647f1c14f15cd725b83632c770823a043ba32e7a9a43d9af60a748837f2ba033a59c4fcb7346f7cd303af61628ef544105bab42e79ac82a7f936b0cafb0d797a700fb23f96ceebf82dcf1567a39fa59ef1de89f41dce1fda69499aca54af408d417e0ffef5421f10884ee28b05a226610ecac436045f8594971cd61b540df,0xea68e2861820a83e4c444c5443e5daefe01f7799bdbd013be31ad6fbc80bcfa14ab69ab62cc07e7ac67e92a796eb0e0473ba9566bd5ab85af0b027bb64f279ae1eef8ddb813de184e1b93ead9eefbc8c0ae0ddc1cd83df083e131427085a591e807f,0x1fee00,0x1fee00,0x1c6e00]
def u131 : Nat := readWords [0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x21c0282de570f0e014fb860a88700af7d785643805bd3837021c03019759bd0e019390ed7d870026bbc7e263c0000000000f57,0x7d8f5479d7dbdff1d7fdeeff15d7e227ce287e58a48057e91a5c84fecdb4d88ff0d0a8cbce1fc03a7f281cbc03cb441c7fc03f09f5893c04182d1fe3c04421a731fc046e98eab7c049ddf49c7fd82ac3062c74f,0x7d05bcae1fd3ee182a7d7bebc2b7dbd3836f7e032eb36fe4e43b60fe9efa4bdfef5e64fbce1fc03a9d78857c03dc893c9bc0413746aa7c044f14ab63c048ff7c45fc04d6c0f71fc05242d0697f9f9cd3bddc74f,0x7d8f547a0fb7bfe3abf7bbfc577f113e7127e58a4806fd234b907fb36d362ff8685465ce0fc01d3f940dfc01e5a20e43c01f84fac4fc020c168fefc02210d3987c02374c7557c024eefa4eff670ee4759474f,0x7cc458129f9e8372abf7a41e1bbea94720f7d97d53d8fb96190abf83bc980ff8c419b14e0fc01864da0dfc01ee449e5fc0209ba354bc02278a55abc0247fbe21bc026b607b97c029216834ff4ac7ecd16474f,0x7b8cd8375f5e477ccdeee5b57e7d97bc095fb327d7c0f7fb6b919edc5aafc7e1bcaa1ace0fc00e9e26e6fc011e0342bfc00f810906bc00ff30aa5bc013727fe3bc0113251b33c011d6f494bf2f2766ccd074f,0x7e622f109fc452ba9fea79c42dfb77e0bb7f977a035fd8b9445ffb2911efffcdec0ccdffc1cd5e61517c01742800bbc01a930c53bc018fc59507c019ff68ee7c01b09ff19fc01becbfb0ff1fe04c142c74f,0x7c6aac4a7f2868185fc916c407f38b49d77cb5a4549f2d0c5b1fd2b96919f42a15184dffc00acd7123fc00a72e17efc00b082cb8bc00ba357c23c00b4a2d9b7c00cb24e183c00bb190f23ef157f14d0c74f,0x7d9cbc62ff7562af4fe761ffd7f8431af0fe2980a07f9b89ec97ea6bcf5ffd31ae3c4dffc00e49e5d63c00e812839fc00ecda67e3c00f4ef39f3c00fe7250e3c0108432ad3c0110d0207bee7093bc1a474f,0x7c7193addf1b3b5747ca276c5df1c5dd4c7ce2d6323f2114778fcedf9e83f371c078cdffc009ec2493bc00aa7505cbc009c7646a7c00a698344bc00ae9a6537c00a77130a3c00b11eca03ed9343b6d1874f,0x7e2acba63f874d92a7e6527c31f8217a5c7ebe80ccbfabc115ffefea17b7fcc512664dffc00dedd11a7c00e511b5cbc00f85d5cdbc00f51e9347c00fbda950bc0102f16dd7c0109991a43ecf73fd85b074f,0x7c62add77f3a3700ffcabed4ddf3c6e3f17ce26491bf3d903affd1624abbf29a7b26cdffc00ae2d51f7c00a9cc5da3c00ae5a3703c00b197f8ffc00b53193f7c00be5dba9fc00bd6e03b7ec1739321c474f,0x7e52972b9f964653a7f539a299fd27c5277ecdb0c65fbd34b77fff277845ffbe81c2cdffc00fddff323c00fda06b67c0103e44027c010dd06a0bc0117920437c011e44db8bc012747072feb71e44119c74f,0x7da69f901f37c02247db5eaa49f53c3f41fdbc60217f63fe562fdce59da1f7c753974dffc00b0c0273bc00cee781bfc00cb9df57fc00c77c0293c00ca282e9fc00c99a3bd3c00d8b37b4bea7c068b48c74f,0x7c2b27798f839dfc71ef2e11277e315ccf6fc4cc5b4df8a153cabf0f4d8c9be186a7a84e0fc012fd7eaafc01283c6c23c0121e0a347c012ffb4207c012dfa8c8bc01409c5b0fc01443846cbe9c15e06ba474f,0x7e0c3d3c9f70daecc7db1ef7f7faa52dd17e695fcf9fbcd067d7efd57b71fae75f4ecdffc00d88a2b8fc00d1fbc59bc00e6b4a09bc00e2c6f593c00dd2db80bc00de89d93bc00e3862e2fe8a735f224474f,0x7c7c4b9b7f93cf8675f1818ebd7e4f9ad4dfc5de7bcef9cf96643f34d9ca73e8aaf27b4e0fc0156b29267c016541951bc0160b79d03c015cd2063bc017775c9d3c017c8d6fafc01893057abe7d399a987874f,0x7b64611f2f7f3784b7eef208f1be0058616fb64d26caf824f6f4bedddc8123dd05ded7ce0fc010babef23c010a6d9bdfc0125fac1d3c011b82d58fc0115ac3007c012305b23fc0109876da7e68c6b92f0074f,0x107f84d5d0e2a33a91f5377530a28877706297d8d0724ffaf0ac0031dd1c9044308389b031db833eff758481b5478a096fa98b64c76885618fb983476c2ce2274e4a841c4779a56c805c02d41b7798fc249541e45bcdf50470bbfc2c2488002757e3d70c20e35b690d61d7b37b228bca192360f2c46336ad60a28e536ce0d1c5f7b9febc8961071e19a573106b130b0ca755f120ba6f310cd19081200ddbdf09d26afbd07dc7130838b07b57b8a2649288e72498880e4c54c8353796d815aa84781e36419ea52a41a841c0cee7c6e809f46efb0055cdba20147bcfa4089bf48780c034fd939c2ff683efd008364e0fc019e7c45dbc01a4829903c019ff71a73c0195c0c90bc01b280c007c01a3165603c01c6a58ebfe58ce3a776474f,0x11a834bf47feb5f33da905b49285c434e5543d56f9f839b8a74faf60dba3107bcd2857c630b3f6d89715bea29b4b5788f7bc4635b4fd88a170b4b576ca0e83dc51e54571de1051c5bfad051b7a21146ce192b42d7181c93ab42bd7615d241eeddad5b4be29565a728a19491d2f4aa54652fba925bfdb3a5023be214296e0f70d05b35e1eadd3a43c1b01e8fc9dcf31344e99239068874eae6ecacabfb26907f8f15eb5f15276c0636d6685ce7374d39cd37835214773464705e5ce0f8e4d283fd15bf188a2222eb9547b061a39bbc17444c04538b3e46a925b2446773927c3c1fe18482bac3926dc28735a02b1e4234ea2790e6746937d82991636cbc4752f760ff11edcc462d2454ec82955d9ab8152711efe2c2a45391bbc75a647cdf893c1d07fa5f5a4975c8dd20221c1109c517fd1f8de21d31455c75ca612f45769ca772e83fc96f35279b39b3cf4aaeae423cee198d220a5cc9e4ebaed3cf4bb9f617d6ad41fe161dbcbc349b1f58d0cfaaf10f8119e2917882c993ad4aa0a4c01bc5614eae0ff1a40feaa258c284488e59be909667c15ccb54c680aa42ece4175d9f8e7835307f95ce66eb8422d64a85125b6589695888937c997b87a8cf22863fe8e7cb050e9b841c8bc822446c7f4954140f0f3c1620a37430c6f40c1ebd983c3f71376e864cbb8420e0020b90d6b0006f450f8800a48710b4000e1be68a000a2cf855000bfc1b5a80065ebca2e391236cffc14f,0x121905e0e48fc1a2d134c1a2abbbf5c1b203757e8273e0de83bcedaa1bfdb2507f9d67ca6f318920af5b588cf469594bd8e2820891c0dd0766e36c08d533ef0a83fe448c39a9ce84f4f1b48c87a342fb47c73c61fa8f112d1137ac9416b06401fc1ff287a680cd4a79358ea0338f1fe08eda6f761fbcd39504ed28c376f485624a20ff1d4437de4305a5e4f97d895a695adf582fbc5de6a9c5e64bab5867eae405e507f9a21a3ea71c6d9b9f26da9af0740ffd21a5e03c69d06e99c762c3359965983dc739f9c49a774c172ceb75def16e754d2a25ead9c3909e344b40ab367c8686c1fe334093346eb53968e1dd8d133881fea5ef9ce465a7fb338ce8d53955d68fe20ff1c4e25de3d5e8e6487d20f89d327323584dc65b2687474e5f1765dadba706307f8da5e0531df4d2e63e13edac8908f709fb9c62977b728bef1f07a07414857583fc77542069a80ed8b32d6a49f1da66cecd89e9009eb391a77b26f11ed84bb5c41fe6b95ce6cfbaa9babb3cb2211b35f1a64064cc2cd9bb3d79e3c560beb19f73e0ff30033b1f2a2685858bb39c4b9b7f6072ef5db56f6d7b4245ec6043baf58cff07f8d2d6eb118c3b47662a9878cad59c73c1777aa9183fb1e23f92b32e7e3976e83fca0337bece147c4e4751097bcd75a533c38887a1c5ada04a45f1cb1ae112f9cfc20e0015008ea1001f34086a800578b5e040023b1cd46003e60c38d00054684c380031a845161e616e338414f,0x15aac3dbadb7cd45703abcac4e4af562ad1a4b471bd7db53a52b71d02390779147f26d4b8527bac654eb669fb98598c5b4d6919593fea319a76dcaacbd2b83fc709bb9a8effdc5b1eb2f60a4a7099452cdeb39a91da1a3c3e5b65a65a948941fe9e3e99f66df8484b004c1fd17f3de823257d05c5a2b38a8d02abc32db7613a0ff1c65b22240944a0516e4ec2a2bf4183c618b2b2327347447084a08988079e107f906fb4b747350116b9f6dd36b1ba0289f446bb33a56b55b846dd384a12124283fd1ba395a971a97350ddf2bae287d2d1bc2fa2aa025615a2d6b9da39decc1de27dd90745f4d32d8e4601cd1dcd0d3e7c0ef92d091ec2fd9319bf72ab9286a0ff4ad77bea76130a567bf5f6b429cff4e3d613ab0ab07d657ed4385494c9077a9555ddd84f6f16c9148d574bc456b1e1a00dc3b51baec4ce7fe9fdbd883bcf05dd4c9a222533b89fa152690cbc5474741bf9164f37d44cacf76cb6a98e41ff62f25d8d1252e7bb532ae197df5ff823322a8ec72d21f79e89a6195cc938220ffa39b4e0a2897962453313ac8ac9ad59152f42c62d37980456cf45a9a3d5ecd07f981099be60de253980566c26cbfde09b0f45a26f4242d9e7a752360d427183dcc347418c8530215481d377e383761c47165d018f01d7cf20841746ca85c64c1fe0078c8c6d6005f6bc48a001964364e001b569886001bcd555e001b7cd976001ca54d57f9a11e667c147,0x11a828b913e2032a3c6e5be57117c05bd1178c0e1135139f91235a7251863147f0838a7626028a5f1e2e8b2727198b7f0d728cfdc7178ea78eb1a28dad3bdfa68ca6841c5c372334674688a4f75a8f06ddfc8f044142610c3e91fd1c3fff94fc5af8397420f0ffa0998e34c71c57ed8ce63078131a527319c4f8dccfdbc27f535add60ef15a24521176af9f3173d75c31b6b651f1d49d84f403b87afb84e46591f61f5d50838f491124a7116521cd1b3fbe8ab72f9d8a6082ce8b74fbfe8c5dfa90936c23ee841d4c8275ee4b085c8c615fea44ef5b0856873d734444df30f43567f22c6024f32c20ee7b449b9054b64bd46536e3dd4872f654ac19631858c4e00597369e3e20ef1160af4b1457e9f313757f3b165d0f1d15f68f271bcb5bd73f8911079c38b5fd083c1047b765979f7710dd2f99fca43dc4a0b2e6a13d6632350033f8d6b7083bc988e26a978d98672be2a94a6859c0e4c0c2ce89dc45f81411bcadf7461c4a41ff03ea37ae345876b237956b8242759dbe87def9632a7b505662c0b9f728b7b38a1072d81bba719464a9b19d13fa9341a4dc199e3eab7162cbc7914abcab123183ceb0839855f3753987665ec48fb197b952c21c279f4218aa50e03e66f6b8cf678c9083fd354259b4c8f8fb54fb98d754a736e5739ec935e669545a3d727dafcc365c1ee00a661640600d2ce9f4a002d3d656a003041bf5e003459a0f2003e17ad7e0088c3b9f7de666b2a28147,0x12103cf6a51592d0485297b195c3d2cf2c52927e656f9064e5b204bd4fb9bcd07ff7b8a58587bdb8cd86bb122d87ce67c486aeac0b87a0238c87a7571b88d542f1841e0e6d08b12732ad7ba0a79c173eb461ba365729616318c11ef4db4896441de2851939e2c59c1362cb861b23695a3a63d7eb846a2481f5bdadb27e62b52d1fe10710ea0097168ec1691604addd1df813734b0fda6fe51981170a4ff4db122f2add083ac3f9f7e15af90eaed1aeb7451b7db23e3216057c122c56565d988db3d83bd88221ef1d0321565ec321c4bd9c7dce847eb0a042817851a27d5e180041defb0296197938c8c078babeac164e3199234d9aecc4ecdc46fbf21ba76a0ef158dcdf51b006c2319de31b52195b86954f55d49d1b0a84f131d3ea119a8f45b0838c8db8d28f9153e7ae5aa050dd0a3bf58724da63887c6529880056cb89c9b363841e30642ab1b78dfd881e2fec56d19966d37ddf2d06ea1a75deedde1c19fc1de2efa24ce35daa97e46a82ae7562b2976b9626e921e1b100a22639f9e24f98b26107887e2a0c4e9c2c64496e46ff0bf2599e23b9c76018c6ae40fe38dea7990778ca2e0628edab74ba6522a04df6f7e4d887791cb890668228901ff248b7ef97d841c527a2fc45c23f3e468593f5477eba8b5b23deb56490034f43e673c445265f27420e00235ee97200234a2c820024402e820026bea99e0027bb239e0029ea4c86002ce231e7b225acb300147,0x1bf58f79e9cb5d075f8eaaf9d4089fdf25d66ef669827f4e5637f98035107788d47ef04535ef9a62b52bea321b975f2f16746a042b93d2ba174cf1990c449963843e842586ba23e29bb171ec7d9981aef629a7cf69a3c279dc6ff6e009af141df8a1275dd28b226f0a7d07ef6ffbdfbbc749dd2e3458f5e5c4276afc83e0ef73d5e695e97281b75aae84ddb1d4d784c00da6683802789368a3e7bcc82707b8ac0cc1546470f5d689fa16b7ad7dbe1386973059c415f437e1ad199650f203776843cfb88597a0eefe993e8235e68dbfbcb51541daca90483155e008fe304b46b641ffa926e59d0f6076cb87edc3d9c434f837228bc7d3318dc3249a5bdfc936501391b210f69353525a0c66856a170ce5dea172d7e74d4ae072f3558c7f7a5e656a9ff07b8a581e62c676f59ba98c1c0179226b9a987e8578fc42d8485e2798a48d1c6ab3b8843f08b9d56e165fd2990b90494d85b76c78c2dd015221a52f0cb0e06ba208817379fc21e21e266bf13840fd38e4e7854ec8e01da2122316410a8e30ee85a307c4c3011b21a10faba47e6d54ff9d6c143b0b73964a3a14137ddbd409368c34f8791ebc21077dac8dec709d569b68861b1c836f4edcadde5f04a8d939fac887e961ad483bda2541ad6da860a5e9d563570edb195f59fc3380d36b464660b9398e19ef41ee004fe3e5d2005794cfae006f7745fe02a5949ad6003a96a886003cd2e26e003dbbdeeb8ef535cb98147,0x1fa3ac20f3ad205708d02538f0a347cb7b5cfe850f6b76b8de67b81802d077b6c850d6f6ba4efb800443b0c33b03c649cedb192418ad3fedd8797060a783dc778acfc307d28a75cc3a1bd2861eec95425f6deb61442d5f90b01e6908553c185421f53316e19f98c63d45b9386c5976875add0dbae36adade0bc7b691abb9e0ef5b860e65c2ebcaf655b31d6006165b6e684615fa999f17469d0ee060d4fb07b884ea7c5c50138da228bfbe6d19626ef98f07fb5163c8916c35bc916bb0dfc2b90843d901c9438031aaad9ca800d5ad597460f7d46f7dc1208e3d4b4279403743c1ee159f6d8c87b372fd31eff8d568231312b608c37170820bc0cce09ef313a82a3c9e46117a16646fccaa2cde9e1b46f58d7525a8a67d9d95f980e456945f52b828b077df6d234e49befbf3e68d49a9eb94ac8695af711cebb346c5a0bc2ef3a183bd7883d9d5c1f4d4d5e12e5b6ee555159c9879f6ccabefe030d41783852dac1ee208f2b0510ce82768a6b8b244687542628c414a5fdc2887a884c6d6b242bbd43f210fbbde711d58e3e7ecaaa3cb8492095a136e49d4d008eeea72017d9671c5077afa7efeac9a829ab496c4facd94a66bdb08e9ef8674b1c7bbefb7688a60683dc8228b7efec7774770a60cc5084f2f99ec22179cce157647530a132dbd8556e072c21e002c2e74ae0027bd7eb2002cbacea2002e456b1e002ce8f52200313f387a0035733967587e5a1d18147,0x1595493762d3bb697573d9361111c3f9431bde6217cf5f8b8e41e6484948707bbfb9515ef774139d52d16532923404b7386f7eebe2439c31dc2f2c18220383de60d52258cd087be3dd2f5b9074ee0f24173e38e8461ce4c7fb23a2a1a6741ee19faa05086185fb0e1cd08829892e7de7629387a1c8fed9c867dcbcd5f7840750ef211772a36575539c17b738930056b4cabd5950a7cddfd502d880b9e05720db3307bb762b06b11b3122b15683db230a288c8346bb30bdd16dcd11c412df341c383de518b209a93a08f60c7b16d96bcac661f657c999284f15f5f32879dc00f941eeef4f445b97dedc784e6083da2f85e6faa98c7d2c05f0727239c6db2558560f70db2d5c64426562830d16d9e1c47a86aad12074164c6573fb91d8f718d742026a05508bbcae2adf35b7b5fbc41dd772c24f9fc12fe92f52c02d5cc8011135beaf5383de05a28e380ae05ce45e7069ba5a9ece42eb8979f134fd64f3e081b0c2d3341ef776caffeafdae474cfb116d7a6a15f7d63755de19421f6cf96ded71d804e0f70ceb5543438630f3f0f95d2e3c45820baf135f469cc68fe1769c6fd44cbc2eb6041308b89fbdad6457c2f88a30c6d02b195366ad8ecb6eec486f06dba57c54c939010703b843e1bcc201f0a15a194c2b64710f08fa8674c1d70d60d08672d7142713646b07f3a074422e004448777e005d09b5d2004a35b3aa004ed90b0a005903a4b60056a3a3ba0060bacf5b278c7d9034147,0x1484fc84d8cd3c5d4afb537d80e2bbf9269e235ea6c7cb5de2e1267f7e4e107ba39deeeaaa79405a45bf166a1e2c65b9d775b3373f218c6a60c7ec04384d83dd7e1f90b4f736b852d8b8375943de1616ee6f184fbddf5a5e1af5656dfb141eee398e34a72f4adb0246d98a8cdd8b367b966db270ad2ef100265d8dc763e0f7acfa755e4866f199ddea0c67ff5a457bbea77672c34a1f3447c7eac826f307be03cfc0358e35afc411e2daf984bcbc7aa9a4b581780bbec8a00f91c78a083de5f4818196e1082640f6ab39df199ffe55b25fe288cac788fb515cdf443041ee1ca2d0d888193d9361e5e03818b7c94fb23ce1a8ead2ab67bcf4868c380834544f4e1176f23971de1e56a97ffe5e5e5420f617de14b262e11da592ab7dc5724fe5b07bca30012f1281f09b294e81709e3d06e03ad5fee319ef6d38b668bc116c9783ded90fedd808aac8e36e360b8ffc50a7123ba3d94dd8407181da9996215f841ef5df87e6d640d0faf0b2f96c3ee851f2697c01e2653fff9c3b4aacd3025b60f75b21f0b2daeceb1d796081fbdd7de1b90d7686b0f8be3963bae07bdd94867f07f86b21e09916ec40063074cca9cc0e2ff4b3821951ba7035d262360b16a3784107d5e9b847ebf1c945a9c52f167e6b2c9d095ca2ed4a0ae78ff4d1cf407b519ce6c8bb41ee00ece22d64022aa5105804205777100a517e2de029713686c1f862ac1f801f10835be3c8e95c8413f,0x17591c5db2c9d290f004b0e6b4692961af38247706df1f468a21b09d805cc7f07fa5cd89e5ab4f41e9aa6cd115a4246941a8f901d8c28c858eba038b5cc211a527841c23e068b2439c73d17e4660b537c089ab24ec04d360d5c09f641b640abfa68d408df82ac424f4020f56a10abb3e8bc45e7a5cebc8aa95111bc9b97ee323909beae4e5d3a0f7d57ca8f6fc7f5f79da269bf6c6d55786b0632e4656b7f9776f82d9498f8f07bfaf5216b6650162d4e70ec302b8636c77272a7f4667f1bec7cb6f13ad8cd83dcd69fff1c8f5b6af649826a292767a9560963d9aaabc9d59cea162288e11e441fe87643d6d57f43bda644689d99cde3be870e911d7935b4ea5c9bbd15f2ac57a0ff7c00d05b13072c66bd8e22fb2683ebd6a66cb12ac22eb7d5a91c82cb2e02c707fb5537cfda32fb726b610011dd6a2623dbe0b20b7687327324029e95e08bbbb83fde7ec19fde426133ae198ecf99b51bcee2cbfc0e4903531a073146f5f40b2f41fe132ae550429fc7c2287f93aecd0e2a8ef921ecc255b456e0c7498f839e1b3d80dbc2e211f58ffc832e3789ec5f1c14e6b9d648c784b2c11af81c4f669702136ee971ba507fca6b21b57de434e70b946f3f093246cd2456253a75a4273bd3fe8c7221b4ce83fc49f79712915aebebdbf370fcba0b33993bc0f1b74d882d5cb07702d16569a0a7be458423e00856cddfc019901c2a802f0915250042b0380600c80f3d0c01d8d599e803cf688219f6574d02413f,0x12c70f10cca24259304f3a34cc9f3af3861ed2d2214763dd299634d51400707b9a55409a716d895bcc0199f423ad699a72c6b662df57999f540267c414d883dd2f8ed83fc8249e4e647c1d425bd38d6a37697e340a0dcfe1e151c2bf556c1ee3558f1e46c47f218dea104b1e85469649d825f4a945863de810ac91979e1c60ff3b908956fbaa43134b5a50cd89c055392a265d0e752b548ea48cfa92b88907b8d96c51b22d9ea82af45b1ac6a2334f8f8296fd22bdf736609dd1169762e8283fd33cf33fca46f35cd004d9537fe52b4e75ce3b493239165d3f3df3781471c1ee73de86c9dc8bd167599251a0758b0e878c2dfd4c5f41a809499fa4c7a31a0f733ba061b3f9b265d590511ab22350e7212d50129ef64de4992110ba2ae73c307fa07731bb330caef9d899a0e817133da0ccd95a84a4dbfa47dae7294d47bf83dca85055eaa516de5345eb74f3453c64da82e4fab71a484b4cbda7b2bb26c9d41ff399312ea6ffcf16a33fd71ca7cb83b246a25def12be070ce484bac326fd20f746b43a928e840e84bdf16a8a6b9d8e1812de75b015346ecb14709ca3da6ae507fa7840c1758409052dc3aef9dd0080c998130b2353b8763f83f4246d030671c83fd4c73bd09d1d52bf4cac635b07e90e9d4dd3df3b20e9ad1693692a2f4903afc1fe032a6dbf500fd1844b8093cdc9e406e14f78e03cde80d501d6d154580e48644e71c77a09ec12f,0x1a28e5fa954aa0e34ae85c323e9fa6114e28d7a1254fd5c6ca7e4db06fcc9678d850119757b5855e68ea6a878c038292fdef2e1b36e08bff837f4524faae77427c458bd305fa8cea42904c15135f61c133310d8e841be913ad770d8babef6f09169f3fc9a95771eee6ecb12d7c30d6d47e56a0e74f3455d70ae05d7ccbab1758dd218f1e4cd5a0175793470cf75441b7073b1a3e77cfa1c5ccd2878cbb5fa32c07987ac896c9dc3c7fe9d412cca839d8b32cf2b859c676ac4b4db15b79957eb8f32abf79678998c7fc88908fc1dfbec685ac3e7afe48b325249179bae2e325cb5d44e1ab8d8c0c86c31af75df20ff1f94591a6af13df6d98f0b687ca1d991120f3aa21cdb5dc41dac3988ccb28307fdd8a643c85c69de9c1491bc34545d747f17d02dd79d739772de60445839dd148206f2a3bf16ede0a9b83a535de4c5402fdd5eff90c31bace25e99c1df5a9e76547122e408f9344911a6979fa4332240c79675a5903cd335232534a20ff2430d182500c618cd2d352dd73d566f20f6e97e51d3aefcb432a3a9e02776f07fca0af1828677247c87f1170f8760570b87a516ea87bbd77a897f93418a6376a2841e614667f8e9eb5372162c1024271e2ac81b301f92a81bf923549b5e550d691c1fe02c3a5b66037f72f760906da9f2028f9b71e031a1480e030bd524a06ee23c331ceb3a5cc127,0x13a5a2ebc5d0d1d0c3c456f18dbdfa7f40651d9b9ae9f3b05fc1d9d37e31f2d032863d524b8a07d998a4eeb78c5dd92582fd70757e0664d8e6373a3300da5382be24efa6723753aaac17f7b40771eaf6e172d58984db5409ef0f6e7f27883b552be0bf53b401601a457ba1b3827f835f00116f8e856c5a2d689f8d063c6f8c6c1ee54c8a726ce6c03d93a8ac49226d1b313e412e3831c6e95a1c7bb6f50e3aa3a2058d3c3e13a2896fa8b0f0dd0a27514141bf1e3f975f48273547c75084333dc00f3064c75f1dcb6160260c7332184cf2a2d73a4b734d3e76136df2a50d4a5d407bf6ea99eed06bf6a893dde4252ffe4037a1bf9c6ff71df8320328dfc39917bf833ca39963c2e23812a83536f8f474c7d38ab92248d9270186e623d8dc1bfd1526da42b3fea032eead470eff7e73aa27ea56a1e451aebc06e0d7fe3179799df6b4c02ded3639e14f47c2555ddaf50639dd680e8b06b98a7fef822c842e28a984b88a1c98a23d131bf8d666dd00cd340d3837cec295fa15b4bb8f72b4768b298d4b79a7b0b30153e3281711410fc1be07d0b31e04244832047e54620a927ef60426ad2204f6c9020ac20b7f5010ec10107,0x16eea0ddde68ed513c08d5ff211037c7be4d3361a47d567acf275c7b81be053971622b81364ffa71ed0391640eec65d912b8fb680b1595dd3c1af95e607faeef685e7c0b015c527baafb0af89f03fa009d29e2a63f52b1b30775402c435db78823d957adb417a77c6d87805bc98f8f10ca12411eb32fd56baab15c7722cc2bc93df7182b977609768962a4fd5680dbcdf386772c798e350eb01cb04fbfea7a719f19936c606ce901b357b576df1f8d827da1c25ae10dc64d5eabce2dcae65f76152062781414ec0399585f7af046d84126e1cd37eab4c34f66b5d4e0afae5774f0a3548e11d229b157e45f2aff950a99dc78b705bd61bf2b9327ae2976da1efe0e946df62bbb95af0205182dde58fcb68f0d4ee626e430c561686d25ead7cfecf52b89c17e10496d41f9360831c3f1095a82a1dc6ac4240fea846f957dbf14a80df,0x1a4d1c5141506eaaa883db6dbb403eaaf2f3360275b5af8c6b301797326cea546a6b80fd5b166df3c1973407efef6f716ef5f734e04750b95ab017dc6e972b027abac3b26e0b7b04caf12815d5ba9b54ad0d9fbad7b30c40be11e42b285570c6231b434186b3d34407f,0x3fe10e48,0x3fe10e48,0x38e10e48]
def r131 : Row := ⟨l131,u131⟩
def l136 : Nat := readWords [0xfe12ca2591454040000000000f51,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x3ff69aed375d4f48,0x27000d5d158047001a9a63f69e0035f64a671c0064cab1523800d27a904470019a294db9e005430037fc369aed375d4d4f,0x16d9f1fd3ff8e8a6b1fcbe60add1e4e003ae20acbf001af62e36f800d5fc4b67c006c13f132e00382baca5f001a551e1fb800d227538436690a2513c94f,0x5b8e65d077e5a6335ff9530c1f7e9f8f51ffd9dccb17ec8b09a51eae003a5dbf7f7001cc9835fb800ebd6abefc007714c71ae003991e2217001b52de11b800e407234436250769edc94f,0x1e82dcb75ff09addbb51f3e003dbe2cd17001e6a62bbf801001e3fa7c0073fb4702e003f112e89f001dadd402f801118a263435c6b5ea25094f,0x1e8a3f8172f1eb6a20fe29db1f5bc139510b77faf6842f0ef425fd1fbe0044c89bc17001f9f9651b801106a6f15c0080c8f116e003cc4fc877001fd7dac9b80103ab49bc357fcdbf16c94f,0xb45f346eff8f5bfd6bf1a98c63d1f5e004834607d70024cfb27cf800f58e5f4fc00950c8a4ae004921b1a7f00212738d8b801264f5eb43514361773494f,0x168e3dba2ff35acc96de24e38ddbd6660ed3fa2d0bf92f4283b0d51fae004c2277d3700267d5adbb8011c85bfcfc008c9316aae004d964fa7700288461beb801335420ec34bbd4f4dd494f,0x1ea99e1743f3bd1520d1f3e005d68e979f002a50d750b80170f6adb7c009ddf9407e005151c06770027513d1cf8014b39eb04343f62b0d5c94f,0xb5d0bcc8d7ab1a0da6fb7eeb65fec4cf968bd9a26e0b7de5419dff2e1a1f251fdc00a1b74a2bc00c8e7b3d3c009e44fe57c009240a777c00c9806e23c00af2e1257c009c9c073233e0eaec72c74f,0x16baea002bfb613046d1f3e0051034939f003032b4e6f8018ba2ca8dc00bf1182bfe005c0a5d1df002f53cc97b801590e2d26334433cae8894f,0x16e77722affe73b42ddf5ba59f6fde5e95f57a4aeacaef84cfd81d1fae007fbe1423f00293a8364b8021c082e45c00c769814ee0067e2f0297002e9692b3b801d69b6ebc32da3a9dadc94f,0x5a19f2fd6fe3e2bdd45dbbed7945205e005d68453bf0040b09ae4f80223fa6ac5c00d9392c07e005d0cc06df003290604bb80207a7749c322de96396094f,0x5917b6c50dd6a4f41c7ebd9743f5ea36ba945de64bf827e25621f2520ae00855646f77003707a6aeb802360afd5dc00ccb89ddae0062c290a5f003822b9acb801b0222d5c319a397fb8c94f,0x7b011b901fd750b1655203e00b42020b3f002bc88aa6b802310e374fc010e4b7562e009ca88bf1f004b0334e9f80248a197cc30d5f9211f094f,0x464cbfb622a134f12fbf25fd2bf82c58b38a22d156390768b044dac485658ff3e55a5168635b8b04579c42df22a27dc627f52c2aa83bc5d2a95e2d2f95113fb5d18aaeeb67cdcc48a32099b912b44f08a883f641dfe63c2dd1190d5b8bbb1a9fba2c75e245ceb114adfa3f3603517a04cbba0ef12347cd888ebc2c4135f77cfe03fb0f08940878bc4df74ffaf617eb821077ef50aeac35dd84a140cc3dd71ce608210f01f549b4ea0b98cc106d90bf83bc002154db2000cad0530003a6bfc8067ca671c0014612ba00084e61908c838ebbc2a714c04560fc00f8c0e1dbc013fc065efc013592037fc0128417643c011e2eb957c0113e805a3c014c9b4bc23035c9b0a3074f,0x10e8ca2dc48e67990e7fd73447cbacb12fccf5c48672d5115c774e94522e307b8515e75b52fc5f2854d539e1c38f44844ba2a6206505d86309aa62243c9f83dd2219d3c4d5e6b692a1ef126b22db5c8e3c7701fd8771fbf0d34c6c1be21470c2d2f65ea21981300889362be2207ebe8861bad21c0f0ced1353ae20f70d829194464ed9b10551a14487d87f11c9201c4d3c1f7105e8e8e7d3faf307b88f4f34228683d6898b1eb61ddeb9ad06d802e251d13689a98d3e2316dbb83dc4fb47139d868d7c3644a239d03986c4219b8312c010dc2e94de9107779dc1ef30c3ba6877df786209ecd889935bde269abc887d5a62620690ef8911bc3a0f7994db88c47e9de110c340ec45542b999862df44c1090311b413bc4ee845507bc9f7d3be1fba25bca1242ba259da568829929a1c5512bc9c7546623f02e483dc42ec2610ff17b9c44faf9992fdfcf437288998e4257dc30479d18f717bc41ee1527eaf879cb6e21ae4b708739300a226322e86f2eebe1a013f5c66370c20f70ece1e144269b7b12c3418c48195110f7375662f696458b16d02c3a5e5e107b863030db1547b2186e8bb0a1d098cc86399b0b13ddabe870a118e1a0904983de11934c70841535e16984a30a94287c33435e90db8e80437bd7270c7f24a41ee00034d769100101823b48000ca86f3c004072f00e0002fbb0250001303d1d8007f4cae86f5f61e34d014f,0x1106af74624a9a3d448f38458aa88493888ef4aa23feb6860dda52787fb3f9b07f896605db138740f219c8b94e02898e386c15a690ff719ae1d14e1dc5a4166283fc7305f11fbfa2f1c6e0a5cf1de3280c7290bed220063bc8a111172823afd41ee3d981e9fdf32a9a3d1d31791f3f75642ef04e945c5bda3a991d9fd31509e0f71f5c43ec82fa8ab266f217c9f3c6c9f4ce57a4a15f2d72264d244a29660907bf4d0fbd23bc84bd912e9f9e4d75fe68f89dbc3d9ca884900dfd423d2b21783dc8d2591321351c7c9e63cd7245715cfb30eced2338111c9681ed9e7653f9c1ee39627768f8095b63deb4289368c916508ba3a8fc1232fcaa15478e86b7ae0f722065a449042cc127906b44a79e7cb2c298a7fa8159d51dff27ef7616ea907b9089ef6244fc2cc934d6d8646affd094fa362a5aae1b9f3980e77b1d31a783dc85db85d23212c04a1d7535234bf6f7772025b243c52e75edb7511ddc11441ee4c6bad692a50b0fa8141be8ee4bdb64ef585c91ed359a54502cdea21998e0f7294848048ccc1efd21651673a01e5b23a53efc5f80d05c828fbd466bf00f07b8f4c8e6e3b099aa9189680a44ab4e190d7118f8675ffc9196e556416eeeb83dc96ef70dc3d15a7c8b3db1dc03ce13479f7f3d21fa034c98fcd031dd8998c1ee0031672c27000332d342800c2603a94000d7912b6000788dfab0016b1cb268001ccc1d0eeb2171e56c14f,0x1aaa8bfae179029d42e1c6e487121da90d1d397a1d59809c2c3071887afd5c507f899aecff121dd9d2221d1716a3190c385a6d1310d0b4b6619963f1438730bd83fc3ac7d7d881823f10fcb3e621f332c5c50d192e898e3545a8019eb21c5433241fe257d233c3f1facbd08e773f0bf5c7561cc2e5543a180058691d2850af838d60ff0f6bdace1f4a5d4c42335f18b395363a0e2660e17b933b4314030587277d0f07f88874433129c521e1eb2545e8483930879d266b0f614c5a0f2f633e6bb40a183fe83c87fda563c9825e3f77b9ce0682c3b6ced4771b7fa43f79f60ac1be16dbd4bc2f06ab28761c7910e95f6c2205ef2dc3f93061ca82e69309b5f7220ff960fcdb5317e4e68912bec5505da4aed875d6a03739cea0e164d7106fa69c258bde57d4b7ab18db7ac0a7b7031dcb15809ec38ad1ac86c3be839c460bd3089ee9ba10fe0cdbb2a4eb3943a3caf988f9434b1294230e2b9cff341ff20e9722c486349188a90e258e04ad9e18a2dd8c3691c52882338a510bfbf6a0ff89e80a0a15b057ac30421fd854e1c590a71dc4613f7c91433caff386ce0fcb07fb0904e8b20c7f9b4e49b7b5beb4ab5f8aedb3a1934bf416aec8a7a10839c477bb36880bcf4b8906ce2617e5982435bbdaa87de27590f0484ca280fbc841fe0008f017a100212499b0800198931a4000d60a0be00077f784300036895128001f3660b6d7c4dadee414f,0x10d60991b100b9c3f107ec9cf80ba483707ead1f509c4d0d70a0cfbaf09d9cc5908384fab81b85eecfa185b50fb785a2e88487255e568738d3f9893bcfc4c16c1fea841c59434958c5da8bd212bcd07fe31e22c41b1fa488546d8d12c9b56a20933edc1ff2511c07477637eff80763296e57344e08b74d1ca2b41c48fb66ef0a20e718cbcc222fe732346a488498ec1ef3b1fcf277e43ad4437fa3418f8c60a64507f8f3148a92801552bd1f43f6c5c81bee8b86695917d0e6e235bd785c6affcc383fc9af72b5f50d042316f87b463becc08f924648e889d60830c4f59da2568d1141fedbe3b831fe2f2f049a44b013fbaaff739b71c44e2b34aac5f3af094a0e7136b771e2745775459e2faf8a0d276117b553763b7329e4840e435ed29705507fc196606cb9f5e6c8ed324d3bdd7ec6ceadadd7c341d20909ed5e45cf839d7305bc2c971579563f282b7e877c5c31f83b0829a91771fce4cfaed3cc1dfa671667c6b205928f0aa9b51f99b9ce5233dd674ee6d2b90c9c7ab212176060ffcbda5f023b8ef81460f8f77906beca51cc8c9cb978f97844d57f648dda7f5d07f89bfc41120680d6a3db922749a42bc7e284ae5d23e130fb79d5d3d4508ff3983fe4c02b4669d5ec67f6f1e6cb5ef7709b41bee0d7c276f14057d36dec41ce0011caa2bb002e76014180030ef923c0018ba6b3e000ccf2f450007acc4ac8004800b5eec91b20f4b814f,0x14a12a19af20c87d25d72c2a4757b9489385bbdd6a635cc4900f630921d077d5c7e7ee83551c15835d69a3840cea64830f21ea848392b88478febd841ff90a841da89b2aeb771dc5e0c615643568d6540ee963e6a8d6c63b93e27da0bc1ce1609c19217432da61969f8461a0e25da1f78aa3a2bc90ddb50e147ba143b691610709fb61eb0a6813510b2e1d970d55e35311a03735a393349905b0c50508bda38f083b26d8edb556a88b6385e9b7d6bafb444ec6cedbb85ac35f97c19dcfa839da14ccee1bb1e3da59130e2217c7dc62a30ec5f63e59e031a6bd0176c1ced2a3a4b602eefecdcc19381e45db4bacf935bdb767078781371c24160e70cd29d2d0eef10390c3d00eb1240c62115096ccf9a95daab0a1cfcfd0c2651fd08385df4aa7880c638e89a90581c9dbf5b183019ea184a1ad35843aa49284ca4228841ded418867c88e95b2bd4d65ff162e282266f09f1545ed4558ec84e95c1ce194dd27e19e7a71622701cde23e097131d0a82aa0f5eadee10df36f61150083a10789a48f77f3eb3b89ef2a1ad78a65aba575ba130c83b15eda1c4d952b073876753398770e5ee89ed7772c583b95e857a0a4283cd47cc852bde7b85167bfb841c2a6a54a4334705d436657f2c417cb294451ff34e150532ec24e32e042371386420e000862283100045f66968002a49d07c00133b2076000a29a9e10005f1c3d680028d6600eb1164a1ca814f,0x15fc7462b61d404d9a53892c42841f7ae4b5ec16dac3de39ee031064b4507784bf08a4c2c9eaa8a166eb357104957b3c49873bf41144cc8a096f7e2705e5f96d843e2b9edff0a892af02db5a70507fc6e92020f80aa53e2af78e68fd52bc1cfd9574abb00333fa9c4d8bc756f679cf7e0fe931dffcc09fdbd0226920e7738861aae16851e4c90efee659ec5912b433d061998e733515b36f41410778b1cb69f8eec5a4393225f45fb7e071b87f180938841d7a687715f1788163a59841d243da85435e4b8d1d5c9294ba6322d56790c96411f24d894147b8e6f734c1effc07cb2e2613120a239bd536288837a22fcd89be35d864f651d9a1dbbdc85ef61076333414c744479ddd3bb2b0981c9784c3608cc5ad2267bd230334c2a130778bdcfe7e8e3dbf7f9531d0fced86c53f885f77e788c91eb98a077ab98de49f68841c8faea2cf36b5c6b42f92e12c2975d5bc3384861432056234381caecc42ef19b420e242c777e2825afb63303c493ade4efba14285486120721ee1757cf3a1797246610796e8e9bb3788a39eed519bdf77eb9ae67c1953b5cfbc93f779a47563073d885c4eeccc4ded8c2328e95d709f2a93eee0c7c18fd332eef524995839db28be52efc87756e46962be493f5e225ed270b9218d989b676ca512c941de00136d419b000b942cf680069eb154c0196a67356000efae9430006fc64828004a0050369d8fa0482814f,0x17487d02b876d01d7831e1aed2d8b765cb55da726003593ef4871428e99077b75940ae27d844329c290781f5f22cb735cfe6f66e7f61c696ddb1e24583bc39a52e8a3690eb47ab87723e83f6944dc125e0af20b94a2d9064523c58294a1c4c21ef242ed15253ff3b8026f5d81e678ed7e004b484aa18b3ff39be040a9320ef555722ab1e264fe112cb3f092c2ab7a0a0b1d061da1e2dfb43726ba32f077851cfba342606e9ba178a1f870e6a21c887aae867471db07ef3f35c65f06da138b843d9766916d2dfbb7893949bb464b81d974552b2c14493a271bebd360929c1de17a59ad90ef0d6248c1af0d4e65ede9ea0a44034103df08da82f3e2f34129258ea10fa6f01b78b2473fb6c5621ad90fbf96594eba95822faa99f236ec981b073c01a4d6cd79f37ac31ce5f6107e55a88cacdda12f816dbe1c69606791a83bd96a568708a3a6361ad8b8b4ae8afe00e7206e8f87a582d107fd2be40241de1058245709b3190685a22fb8c322bfc0a292d1b3998400043827d053a412f3b19210f9e51129b9a7c21d986aa992d7d0fbbf0c57b5cd545d7d36c1da3a12d073c3e0925dfb0a27ed2f96ad7bf0ed8c7128cce56b5d071acb155c2d2bcb83bc3fa14ca72834fabd0658887782ad168cc14acf95e0881c11d055a243083094692c21e000ae6c37b00058ba0ba80028ddd5740015154c96000ad4260d00071ae6368002de835f67f38b40b4814f,0x171433c5aaf37916397d22f30542a58583528c09f6e85ac2d72f0ef0d61077bbcfc8bd3d5823eb3ac5e5ed18251c6f241e5e52310b6589889741423983be04fcf6f7cbc573acad1fdcac46d0f2938a4fc324e679980f78dc6dd3741de0ef7f17583997360a111cac5d8520eecba16fc2e598807a5f172144aa1781cd1011a11776eef80b3ca00f60575e2ade34ac34adee99b8a5792ec55561eb04008d077bfd0b585e078efee87224f73fca89d4b150edd46271ef1a00c7773292683be225512efaa7b217ce4c98c4b954b68608faf65eb313b112e15c93a197c1df493da6b7ff211fe5aad85eee585376af5abba0e6fbfd503ed0744ddf420ef0f040bf68929a331c4573606a254ec56715b070ba8e0ac05ecc18ee1d7b3e27351087ccc30ffe0d0420333a404189a4240c2262d2e6eb673733c23bda1e82fc83bddde653eac3d14b75a11ace544b99e53ca6273858743b17ca47d7d5ea1c1dea626584b4a37eeaa2e9d71a9fcdf26cbb10d2c1a8df22cb71792b2f433e60f70f06a9d988750e7ec41ab1b6a2c1db59513b8ca788ef38bf24c6e420878f4b7a2d0879c21327f2d8260ba6e1b2dbcedffe289d99f0ef4e29384aba03a7fea9ac4f283ff23e3fe3a10d58baf099be7eb84ad5e6a4161c2fe611a4da190a686f7784f388cfc21e001453626d000bddc694800569ad7140028a70d2e00169d3c77000be145e280051edb93e639d2c7fa414f,0x1a3e17b6b26519356177a72a5752d36bb1994eea53fd53950cf2d970147077d4246bc56cb6baab32f5295683ddfa818513df0b962779ac21398a347c83bdd92a1268cd140f48e29f3ad2b9955b71b1ef269554b7e215c0bb0151541df1f5c1d361f8052ae1bd4bdd5d66faf47dedfb609156bcaee58e07eee760efc5450c8dc0869a656a367f1b61a219ae0bffb447d836d4ac57f9250e5b077d1503e46458e1371db9f49933f5b9cc221c26f5c32b39616583ad6fe0e83bdaf51eef54072fbd64026db5a08a93d786561b8e1c9516535096376950c641ee10f33bde8444a7216145d1a85858791ea21e8fc9aa8d6aa785f5c30132381ba73aee117780e7d1b60f95ee2ef52833236bbb967911bc7eceea68af3a730f54731077c40fcc36cf6c13eaa2103d711e5dad36a5f36ee7276af0fae4fc30521683bfb17589326bdea17183925af5a7ed5e93ec9f3bbe2a5b1d39d4d39d1e641df8deb003b369513eaedd9c601a9f6f69bdccbc649ad3ee2d2d4f6e9158a0ef63010c8d8dbcaeb6d67ec95e5c73d19cdc5d2644a20dd965cb576a98170507b8667464d627105c77d2818a86a0984148a822db47120a2d5b4c828b90a420dc4511e845e7f40bbf5a665c5f808a63f540906f07609436c4b1fbcaf99d0fdd904041de00216685e10012a95603800b0dcc814005c1748e200443d3e6f013a1186df8003e1afeb63dc6a1711014f,0x1729e44eec2284b5761e82ff3ba6c2da0ba6235c004d01796460c5a76ad0907b9b7a6b5b2e68afb6de65c1bdb34ee2bad8425bd5bee25f36da8fc0e48250b983fc2aa7df07867cc5aa3156d6571b46baf893c09749a4880bafd87102c779942080f0692c23eb41e2aba34a8bca368705d2c7dc7aab5e263aa8ae01ae26fb1e8b4a49a0ef3bcbd68dd15f1cb8f5c00edfc81cf34a0020754a50561313c6e15458def107bad12df9f3649e72ae09a99e90a9ccb99cdb4235595db1a2c5dafa612149683dd2eef1eb72fa1a460c022537a4dcf5d2d8b9ad50b46b6ea0667dd74e92ffc1ee88b730eb00edf067b3be76cf05b93ad8bc6deab55e46ea701219ae59112e0f78f652d1de9f662d957adccebeb5f8d7368c19dfb63ba33fe717765bffd8907bbcbdc9574bd57fec1adc2f6e6b94b9c9cd0e7b7954f5fd108ce9aecd7aea83ddf84c223b1e4c17e4d0ce15c234b85e1d4c04596f0201713a0f3fcbc090f41ee0e852a95c16112b2f83e093b23085046212130c330142d68f9be87a7ea1758557ddcce11f8067f065d1c5f0b6dd7489618f120b66dc720dfc76cfb8754cffdff035cb07ba80f406d5fbb4972a4836acd48a7cc5c14f69e9615bd87ee04674ee11e07e383fc4fcead831f318efb7c08ec61705603ada414ee736f0648634440fc51b7f0439ae98422e001834ccbd000b36ec57800821bb2740020b9f21a001ba114c5000f9a36758006b472b6e172e9e3f0814f,0x13d53c4d295da6d0d3dcef3eac49ec756028527a9d097925e4a2997c19f4aa307f8ae6590da27d784c18a56cf0662a961570914cfa5224f2aabb1c8ffd5246adf58284845e3d3e21018185230af068f31e160405991fc0bbb35e48318281b3022294ac60718a879c23f0fa21bba2025d0ef47b1c1a7f5e80a966da8aa183be5ec316b77fcbb8a7e0f75c74a8edc018f3ba4a17b857933b3953b7e8d55b9f72b705070fda3056e707be3b49ebeb0e5605b373f4cf4bcca16b3248f8ecd8d1debd3c29ebbf342aa83ded3b62417923b3a74eba4597cb0ec9da5e180b6fbac6e621bedbdbe94d6741ee7987c6e4d5a7ad7a13e3c8f40b21ebecb1f927598ab170c93a11e37e236c760ff0923bd51616fecf82c4604237f8d166717d436da28b7209012ed40b4d28cd809c88a4708fccbe8b74f7256574f94f733ccc8b3a09713a509ec22692f7229537d16283bca322dbd310e326d8175d2f4692e8ffbf860392ce82394fa7526f9bd3f8cc1ef2f61fdf929cce0e4d4b57f969be77ea6bcc89aae5ec22f07ab45a4476ce20f7304bcacd348d4194f5c84dcd9573d38e20986d51d8c715a21a74daab861907ba88febaacd20662a8fafa0b6cbd071a4a9eb866ce4115d34c9acf2121ab283dd1802c2d5a982db52fea32351ea786e438792b6c6ac8bd79741a5ba1149dc1ee0022c3b73a003007547a00235d2d26002e43e56a004cbcdf1e0032da803a004d578c4bd92e8f773c147,0x19167b79741bd0724990021d9dafd99366c74c5a7922fb34a9d0c1eae9cf24707fb19951fef16648ddc153c5abcd9c14bfca2bcec7772daf1e8cc7b307fb3383dde9b485abd07a823ff0f63c2aa50464d505a89d9bc3dfa363fb156f3f780b0c1feafd568edc1d7886a362dcd1ac659b6b3cf052cddb4f9bfb0c8893d5eb91fd60ff67bfab9704e05f173627959ba51c73f68bf4582d779265e5c35e26e69cf52f07fb9c36a91846f8f9efd8f8b06340967fc119364d9cdfccdb82d5553fd7e3d6b83fc602a079d19792278c870e93c518003fef48edb86052d17b11ad1be6431be0108e93422e9f2cdc76f1c026c1e81197c79702bde895e087928d6c191fa86881406d10b02c596efa11f4b0df1738e2ddb54d8cbbdfd12a5ae14a1551963bd7bbdc8c7a10792e7472307f963cf83f61fa40570590fd6c9dbe5ba9a9cb18555c5ec0e6b386185276b3dd83fd2b0a5ed5bbe04b5f8805f9d7023ab6f8a2f37b75cd8e547f38695f90901c1ee886fbb76840dce4979190b74851f772da9a617d898e2d5cb4bb14b4d89cda60ff419d56fae1a6871cf6a5d75ab2669f5b3683bde683800751d1ea5db9584a3f07fa4b3a61ec9e80dee8b8f19d294d1adac93c1cca598259df0a040620d990585d1841e0ec243fc61b914f72a5fe5acfd815ad4755ac6bc8187cb5e7057673090f52c1fe00825c93c2008b114092009666408a00e3fe2446009a5d6ba200a0bef8e6009474a75b992af0d3fc147,0x116a04bdf442dd42b1b487b7980f5b1a913eca20112f20f1d1268b0cf13e3b273083b5a0bd332a1d522e65455a4ee90e68e94659e952b5e0aa24e3e8ed499ecebf83fca007ea99565bd112e47f242dab3e8acb9f01ef9f412c47abd8398e602018341fecdaf2054ba2077f9c6b8015a2e76f1257d74db49f3682c983ea3f3336877a60ff69b26b966875fe34f56b1c6d1cbb9d72e919afe65d19b54f5e1465c25490c707f93196b53c41ac744afc4bd05b278bdae8de65e1ba45de5a88b7f72188c149bb5841ce204369b840771161a79047a74d9b6d0b87320d1004db52d5c8c3e874448c41fee12c429cb9a865d9b86386950fae7ea633ffccd056daedcbfebc7535341fce0ff5576cbdafc2c963cf4bda89bc9c01775834f2c27751c14d39b52d1e008d76507fa9443fefaee24e1f05f4fd3cdc365619f0134937abf4d86b3531f1d5f7b59f83fce4065985a5c2ee46a35eb15d24511c457108b904e4617494e072451d01f369c420f712df0b53145527aa2963316dea561ecb82ce1e1fc6414bbb184b57b958c3a0ff9d8121f7a4f84645af5b08fc1b8fa938921b996cff24bdeaa3a858bd1f340707fa03911fdb4e8583faebb04fabc66d347d92b719ba68cb476ab1f860ead2f7c5d841cba14ad0276dcd5e93acafeb1a3ea2fb9d125e1882afccadf54e437679c2bcc2a0c21e099ceb548e0197405a92025abf953612ba1295660030fca13a004753a4760059408fcf48ac7cb5a8147,0x13312b9d4c02b120cc426a2ada29b959cf19877a64915220abd823849662b69d9a1087a8a5b02564fd491ad652220e8e59e94d8d2b38f6871f9e6d4e77585ff7a92383fd9881a54f60da3684f6d0b22d796b06fd6ec7b33d269f5286dde21795b55f747420eb14be2a996af243dbb8e745f45ea3144e5576f87553da735b8c66e4494640943c210f46d51a656706d92f97564c59316ca95b46176abf5bb088f199cb3363b2ae9bc10839ccf46a1a5b27ee1ceb33aeeab9c04a0c608bc18bdedd1afb425e4a9c7ffb151841e8b9a0bc594684d6dc3f91f5d9751030edb39e2966a3d0f3ec9ff2c7e3311b35420e7b040bbb5fdb7063ae0466a1596101c1edd7a18196d56d5e2c10a97faddf2b2fea10f2cc72095a834bf0efce26fbe35d5cfac2c5b86efa492358cc18647041b527995add9ef08f985012cdcf14ea690580d94f23481105b17d8155205a1838fec803832f2888b83dfd3166849eb7871f3f28eeabce2d8dae11eb1aeb1bab03a781e13c58bb58e7c325d41de72ff9c0500a85ada24492f347e1ab1ea0cdbe9553bf565bac8981deff4ff1a0ffce96743b611313e5a429c4cd168b87c51d0675b51bf7da3f1de828211accce550839074c60a8fd2bf4d8fb80f719331eeabb2a42422d974bb208feb05648c3bcbd7841c7e217e0492e7fbf49fe2f094b95d6fed40425dae2c95a71c8a94921c94ffa14c20e016bbb348c014360cdc807a9c525b003a9927de00911ab2fc012ea96c38023383231ee81fd1f1013f,0x135c86c04b018ddec5660122a22cc81ba51bf0769791ecc8f1da72a127389443233087bef6634686b408bd572117783819cdaf3c0cef043b37586e76f9f5d8e183bd519d5fd62b6cc05e55ab59936cc4ed505e5ed80276705c9c6ea17e906b341ee91caf5fcdebc7d49f9f0a4753db9fa69fc709fdb0feab8b2b10ee7b78a15a60ff4fc3011ea6d7f6b44467c0f4629877cf71bb4c616ad78fab1690a06ca20c6501f5087a650e2fe8fa767bc730d1daf19306cb761e2ea61466e5a6fbb2dea7fbfb083de50f6e9f364f0fd752dd41de0f0bdf136b243059937bd342792d3ce3c9c1deeaaf7b7c21bf002b06d611ac950abaf4e33cdbdf1eeb3aaf657bc0ca31ce0f71a5566b7200f289f25f4d80d20ec098322560d4525f7851d32e9272780c5edaf083a3caefb144e51d08e23ef7fe1186a2353919ded7069b99204a20080ff11183f8a7843c837d75a4b725a38cb90e32a4cc50e01d14ab0986c9a74db48cfec1f48a8bc2c420e3bb16e1a64ec0d4b2e6d0d936d0479ca2306b6fe22e56be23b71ce3239e5cba61075f266655efa164384b4c815c4ed0b98b3b13ae74d38559951de074a5f64907bb17e2183b633c05394040ba58d484653942f3e739e2777ebfbafebbd8cabf51f841d681d65581cebe0f22468cd7db9e60e6026f257e56d9e65b8b4aba78fd52c1ee01552bcae804efc369e01b1bc88e80ad74db620337d2b1c805bee617e01c685678cfea43130c137,0x12eba8b2a6a055cf639569f49007888d7d64f5847cbbfe5d971656d06f9a3f53b36a7cc29feb8ae0ee360ad281619b5b56b71a9ea514a204837de2b2989d470614bd9d3ab7c96255798cecacba43943439305f12741bf51d486645d32fbb0564fb3d90371e7ba4665ea63f6edf93a86a2460df5873c83620e0c5599a285570c1e766fbf3b722e4eb5d8d0d784f8ec5073924dcb923c7ae89914be4764bca4eb94918a965f0e2c4aff73a771eb872e83dcd02284da93c48de0e99ba71b7fc724722d4db16db618c68c23571beac3d41eefa2c0aaff1c5ff224775b28eeb1f17137374128c1b525d47384515820e72e6f2414fd5f199731fa40582e96174c110537200d1352e9672fcb7539b507ba1ac427adafb731a510cbb2da23139c90d12da6195d3698ae514a6818f3683dce5ef341513ee09e5f1b9a781713d1de8dbc57c33212b60bc660d3d36e4bc1eed076f3cad85d9067d0aaa1deb4e8c6b36b027abc1b4aec0238cfdb39dab20f74479ef95e5c051ba9bb97052f972d796c68f16370dc696e3fa74e70be53707bb8275d62e65e89dd679a0a73fc7e8be298dc732724e83fa8056d7c7627d983dcfee2052b77af9db4acfa7529ecc01058cb8d86ab268611941c8bb6cb31a41c1fe071d53b2e0a1e738c207c93c3be075b891760a540497e0925f1d420b7a5373b5eccd0cec127,0x1af7dbcf5a013d061dcebb651e9a9edbb043a0f569af5a763eafa9bb81f6f3bcbba720d1825fd853b432580436adadcb9f818feca27df4bc12eb61b65c72cf13b6490f168edc384b89f18448209f8f3a78b25785dcf0093ded5bd78bfa6a0e7d5504fb96a6bae71cababc9c5cd70cbd4611ce107e06a6829d7430abc3b76bf8fbbcb25e805b0ccef94a8fca73a415eaa434b76b176e33bd605c30a77cfc850fa4625a720e20b72db98a5c1b94c5f94a187cd607376a2bc7d5bbbfc00bc305fb0e3ed4230deb870ddd06a8a742398ce8a77c01dd94aca82fe80131c7a20f74eae73b9c7de9a49c809db978e1b81161c17ed1050ecf49fac40ce2ba00a2d6056ecd49070786a71368120c78cbcc9ae37d99816cd97a83da6011391202b913ee1a4536b063abd95d59730a6ec6a696891e4bba0f9600632b069a518d9ecb833ce6221bad0ad85449485eb2aca76195503911d797276bc4683aa1041be14ec6c982f79fc217e058f85ae90ca07a920882343f52083b7f7ecc0974c0f7,0xd4412090180c060502b07c4891a44a9d530c07e3d2a984f6995eb760a04f28664cf0abb6cb37627dab02fa08d462971582b4be0bf2b7adc81bcc029da347beb21e47dd805e42ba11c0fe165cc36eb8b1c515c322b9ec5c408fab3e2cf009f]
def u136 : Nat := readWords [0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x7fc0000000000f50,0x21c016b28686d0e00bda62b28870063227f47c38033df723b21c01b2be68050e00e3f9b36d870015e1721a63c0000000000f57,0x7e4815a1bfcf99dfebfad0aceb7f772c0afff2b8742afed7dda0dfebf2683bffbabf8ace0fc0210b7fc2bc0224ab9b73c0239c5e64fc02501df967c0267cd40dbc0280efc0dfc029ba468dffe97f8ec32874f,0x7daca1a19fbda62b2bf8c89fd1bf3df723afecaf9a00fe3f9b36ffdebf9267fee995b24e0fc0211c9fa1bc022e6d1c5fc024d732c2bc026f21fb8bc0293c9a0dbc02bbc6554bc02e782baa3fc98cf0be2474f,0x7e4815a1df9f33bfcfeb42b3b1fbb960567f2b8742bfdafbb417fafc9a11ffdd5fc5cdffc01085bfe0fc011255cdbbc011ce2f327c01280efcb7c0133e6a06bc014077e06bc014dd23473fa99a52b92874f,0x7ab160028f598b6b6fed5adac6fd80daf8cfb28d8797f68b8e21fedb088757e011372ece0fc00dc7bb057c0117368e33c0126b99613c013790fdc3c0149e4d063c015de32aabc0173c15d53f99a103b6a474f,0x7c02d10efed508c2bfc352fb19ee654834fb9cbbdb1f209548f7be3d42b9f30edeedcdffc00841f32cfc00a191b8d3c008c21de53c0090284eabc00afc5d8a3c009b6e13abc00a13e2183f8a05baf95474f,0x7b9b2770beff84b2afbc25f8e9ef8452c57c49dfcd7f0b0aebd7c592d75bf1f763c64dffc104a0d07dfc00d23b5d5fc00f030e91bc00e1d4fc53c00eafa7de7c00f464047bc00fc6580e3f816456c03874f,0x7cfd7079fe9dc3553f4a4e05dfb0a5e61fd5223ba3ea840565f75d953dfb64125dcdefc0061a344abc005e70bcc7c0063b61ecbc00693098e3c00660ab037c0072c1ac03c0069b12787f671b0601d474f,0x7b2b9d827ed2ed2117ba66b393edb4aac37b7b22763ee87aaa0fbc1e16a3f07de60ecdffc008125ac33c008319216fc0085cc8277c008a5d30e3c008fbcc747c0095484b33c009a1cd77ff6148692cb074f,0x7d053d473e7ffe3a3f4f1e38cfa0a3a7cfd8533697e8d35259f6472525fafbf1694defc0059aeeac3c00604aa67fc005862bfbbc005e1c108fc0062a238e3c005e96a3efc00640e3ddff597817659c74f,0x7b7bdd74dedd0c45b7b9cd528deda1abc2fbcf4e305ef1a3aa2fbf388023f0408b9c4dffc007de5678fc008166d4dfc008c4d4087c008a77f043c008e45d577c0092470b73c0096097423f53f5f5797c74f,0x7cf468637ec600aeff51ca77efb2c09b77d84b3097ecd91adff6fcab33fa8256084defc0062649af7c005feb6033c00627df76bc006452b2cfc00665b50bbc006b89ca83c006b026037f4c0d1d570474f,0x7b925868bee5816757c2388255f0784cdb7bd7e283befb7f706fc7d465a9f1eeae824dffc008f6a188bc008f46351bc0092d0371bc00986b28bfc009dee0f6bc00a1b6c71fc00a6cd89e3f4636c6183474f,0x7e6266c0bec06f29ff9ceb81cfbfef2af7e7afa253f2467f3bfa3d24c2fd6ebe834defc0063d8c81bc0074e17623c00730611bbc0070b06e7bc007232ec03c0071e2bc23c007a6a38d7f3d888784ac74f,0x7cb5acef3f29673a77c499fb8df3d1d6c97cdba84adf380372b7cca13b49f2f05c574dffc00aba44e5fc00a7582997c00a3c09f8fc00abb84543c00aa96a3dbc00b51d1d53c00b7270a13f36f16e3ec074f,0x7ed5351dff4177e9bf9bcba60ff0d4c8eff3e6e903fed1b17bff966dc7ff32b11acdefc007a52e293c00769ec113c0082537a8fc00801b5fe7c007cf1bbe3c007db664abc0080876553f2cfb2d424074f,0x7d115961bf4dfe8677cf1d2257f4e32e8a7cef03a69f62b3488fd73c3849f6f92ac34dffc00c1973193c00c9d09713c00c74030fbc00c50ca6a7c00d419269bc00d6f99597c00de1cfd6ff25828c93cc74f,0x7bd5194edf1f75da27c38aaf45f216cc9d7bd599515f267345efbeaa3c3ff0652675cdffc0097355257c0096817fbfc00a611d683c00a027f193c009cdb9d4fc00a4662c33c0095ff782ff19f55a83cc74f,0x1090124762001cc2c8d91b6785bd0b6f06f641721024d25c3094f11f682151b07f8af2228d0755baee145ddba45ab7aec8cdf63c50c28bffa0ed1887f772787483fc50c0c2d9220ac5707c2152214aa745467b89d78febc46d0a517b9be37e809c1fe3caf7334429dc268b81940f1e89c77e3a176e2c5c6854183b402dfeaf467ba0ff2201df8625194dd4392f435927cfefb0e7b86ae486e07f42c63339f5c6f6fd07f8c763d2116ef1c0241495d7c0813ba983c1ffdb030f4f5a08888c97c0fded283fc0e9c33a50167e76840183c3e700b923d8409ba09cf01b250084f46c3addfb026bcfcdffc00ea24cc27c00ed8c0f6fc00eafaccb3c00e535f73bc00f573a043c00ecbe49b7c0100d4b7cbf10efc0f47c74f,0x11df45149210c40516a7f3652c55995880446b3eaf34f427d587e88f671077d72c48c46e0cb8a2aac927178f4bc8a21bb6c795b56e2d9956bc2004c183bc5c86a824383cad19fad2d8f85985c7b03afa970860f29b592af9ab37ec1defa73ac78c75eada05a0f24a119fae5f59a295cfa272d8c72f5f767a7ee0ef0eb66e04455293710fa13c48eb41e315c539ec80daf9542592cfea39cc2307b910b36ae2fccbc38f7d29ea829d4bfa0915b7a4b32a00940f7f3f2a0479083dd39cc9734d20dfe57dc93a5209d1dd44dacdcf1967c724aa5ba87d1e6e6dc1ee1b6f0e8881240562094c8a9117d96e2cb3acf8edc078e715f620eefabb420f7144192e46600ca324e2293d8937f6f230410249c6ac5d213af1175f7f22507baae3092ed122c408988ada62e0a0498faf74269cbaa769b732d7b79b963983dcaa8b6533d84cd0d51817ab226b66ad47b062f447bb20513792f1c7afee5c1ee18fca7d876de6de3afa9cb8995f95e2e6d03795a3d4aa9385f96ef801e020f70ed4b46a1535edc44d55578895ecdc1346b706248aee58480d9694c44c93f707f98a305bf09588ebe16eb8ecc5510b769604244d114ea95a1c3e5736a60faa783fc9ded1288f52948105aa673e0c7ff77c371bd098457634b11eb597b6d189d1c1fe00127c37230003edb45f8005cf1272c0007f85ede0005bf8da50006c52e2a80039934f46ff027aea4c14f,0x125ebb1d4a4eac314dc20d858b49f5dc91ed5dd26c59f1b5d31305310ac7907ba138ee626fee635e21bb52a3b8303d8ffe8e063f641739f2149aebfa407383de8fe7c954151ce247b4dc171d7aed4482cd487220bb57cfb9a81363a4ba741ef4ef65ac9e0842564218dc69201eaca7dedfab9de17c17750d160a8dcf09a0f72110bdbc977192b4678056d5cbec4593fc5854f0e613b34bc76bfc61ff3b07b8ec2fe164045d279199033687d527dae61526f00cfe628e9001eeaee4ada83dc82a1c553bcd8574cb0090988629acd50d95b93fc5c2d5367c307cb3dfbb41ee39e7aef8fa2814a3fcbc2c9d1c42a26b4dd86d51696323a57425b07d7a7e0f71ffabae48aabb61265cd78d07e554b63c41aa69984e03ab79401d9d4fe4707b8f6b659243b08ab9188b1564d69508a3d804230e82976c45606b3d6b921983dc86d16893be3486ce5c0015a15d4774f4bccf5455f8d1e2c8d1cb7a2f99ec1ee3cc66d5c8e2abbaa17691f50f5f13b624604c6c7aff3849114887184cf2f520ff363eafd6a1b414d6fc42fde09af917350e58c62dc48811ac4d55614e615107b8ee3519e37f540c9bde045e61ed1acc9f6eefa36caf6491f4ce936888cf383dcb4fef4b9fd0ba372110a97e79a73e043fdf1188cd4a05d1add50c32af0369c1fe000bdd3a9f0011a0751880031743b14001429f6e200233cca3d0002fae9318001c0d307eefeea0260c14f,0x166714ad674e03b6801be56f39b7b6f7c1af7680ebd7b7ed7dd0e8801073938631daaaa55e3b804ddff7b757178df5e9ba39472a58e02b202607baf283dc7f39b0d21e495548abc5af2a0d1d5d53ec9695ce7cf47754d76f396dbd7c1eeb2c90e6d7d6897ed901a5e8d87e80638e0b588cbbf0ce3acc06e99d343da0f72015559c91ec81b4ec623bd3a0f31ddfcf6e1471ff7a31fc7e60cdd755e907b9291e27ea0e66b3b4869c7f85a0c9ca3536e0a83d2994edb652e25b05bb083dd4074e45556f8556d749c5a13291d40985ad802774d97880a72f809ac1ce2d0a4aa8d758202408140c90d5ab0a8c296d9a57115f793160cb98226cb60f7548e78158fb8bd659c70965c650358654836141ed764f997fdbe8a0f07397596ff4dbba1ae719737b41f1b0c9c2d96ecff2ba82857c937842ea0183bd0f913193b0d1c8f425aa1b3b57c4048391da5274ded7d36e315b72e90e0c1ef9105388a6bdd55af069c77c727d5e639c5e29903733828a01a81b46a3efa0f7b8d7f1545bb8eb7177f6d1461813d717ef3954662c5071884fcd4ed2a84707b9b30460cdae21ba6c8e7bb3d6ecd89e92765cfb66c4e89bd00fc75050283bcdca0577a36cacfd45e641b1fc1b92c801e02d21e90ffc92f260f7267cadc1ee00221d9b83000d79d3318001caff7e4000f7185b20007da4c750003e1c86f800205d326edb2bd97a6414f,0x11df377fa8c61440f82dc5d989e083d113bd562a2ba646fc524b0628dc6bacf07f8bd1c8b3176f871e32670e7c67e896f8ead7a73211d0d5e9c2789cf608817c83fc682f72b8e95cbe945dd86cb9ea170b449baf0d88d6263912138f8e336391c41ff3347cdb41548ef3a10b57592bfbb3ef7fdb61337fb68e5ccfe0eeaa20e71871297634ea4d2c6906e798f7d458f2117192a9123f21740eaf8191ba66e507f9145001558473d8f5c75f66c60da1bf8bb9567919e365ba37e3bf3caf8c5e883fd77abbb4d2e76d4d1b80eaca873666a6db4131189b9f9850f15a7fe364fe8e41ff05c7cdf4621a2714e9ebf44286e7164e39f5360e0f3742f1bd0b2e4a0e713a224c62df7d91c57f07818ca2193518d0646a3ecded651f21603d83ff87b07fa4ba813553c67e29a243815a440a0a6c498c57c508e2a4902778c91cdd83bcac5b8d9353886d4c653e113af2a884d9c83d943430fed263d61dd25bff0c1ef25a72c047647ce48fb31d89258b07829981f52ea273add9be491afa79dcd8e0ff3369eb72391c53dc74aca229d6ed653adddae46321b34045d6ac2393d3374307f8dbf5023207f8a6e6f09b4be1a88cfca58d7ac54e521adf12c9d07c8b3b83583fd5d67032acff5775ed36a8afd21de5a3dbb36d54f06576959b2e34efa941de002efe8cdb001dc5774b800331cb664001b42a8c6000ec94e050008c4e0388009a84672ecbca15ebe414f,0x1254ce474b7d0c05259c9c8cc4b890d32136844e53489740e0b1ef001ca9507bc3a17cf3845f7aa383cd5dd98468e75183c65cc6844ec47e8452d5eb84fd6441841e52c22166c263be2eb328e4f974a661af88e9ff6a367901cff390f75c1ce16c6ae6e190dc2da1943374e1ed5bd5a22bd18da5bac5dd30c3f4b8a18793a96107098e07210cbe2c0f0c702c2910edf8ff2a6713f1816b3c0105d351350a45b6e1083b1fdff9cb5ebd0b160ba1c1b57fab8c3c3fc915018b7c136cd62d85b839dbb08af6840421dcc9c4fe6d4edee0a8debe5917b6e1fbf4af083a84c1cf1b97a275680d77235c76f82713c73e1ecb75e11d335f728ebc4e5eba0e7185a0a363d035ee474e723092f8df055ffc8723d9d1499c5661a338e7ed12107f8e2ee093232d481ed17bddef48ef91b88123f09132cc36a2428e3d458779d183fe7921ee680894566725806738103ebddae7ea8340aef45e187529ae6c1ce351330b479b076993f505dbc14ab34ad172beec4406f2689b697d914e31b3e0ff9a35cfb9bb77a9a3fcf599013909addbc71a147ca9c1d54a3e0c898b0738e46c7192190a696ad2e444f5e9678f8990edf914649d9628b54cf467e7e2a83fc5d2ee6b8d0338bd1d792faa43be4e15ea9bbf0d29df7c511a0390e2e8c04641fe0009fd91e10004fbdb2f80028f4ca4c0015e3130a000b38d9770005eb647280032b5ac4eb2ca7400e814f,0x16c17b74bbc373a5e7d34eee9727037e0e82fbeee37863c2fed71d8efb307784fcf587c2f18b19618792fa7130d0f9fc00fd4f24189df2f60d299c1f06ee21a5843ed7c2787b110af721e9a2f29ca80fd317a8f312a0aec907b5f64081cc1cede9cb9776efbd7bfa3acbdacc29cafab101f7721877c299bf0dee482060ef82df1b8c51f59ce13c3f970c64a9595fb554d7069d5e6c187af672a07b0778c261f578e2f53b5a6f8c350e2016bd087723184893b726487933231888b6c79841d1c2ec2b4a6abfe51a7d78f501305d5393f17f5caf0cbda8d0fe39345cf6c1efe056aa8e22bede6a23d4f33626061eb62e06272a382c982aaa909edb4e771d2e10776dd41bbadbf9fddf71a8f0e6127d8edef78c95275767af0dc75a8534d0778bafdb2e8e9b8f96ab25765bd28fa92e88ef1c4e8970b1098b2f1b1e900d7ec7841f6d8c61a4328ea37c34422d9c33ab0f8c33c2707c3b7b5e9c3f6346ec4920904420e2648607e2c19253640a77fd392b47562147dc7b617d9e51a19795e421b2783c2107c1ec29dc0c5cd5c733e51d1e90cdb62fb41cf7ef71b83770be30bc7f073b348d19db76662acba924d711a09bb45acba5b47a22eead0acb83d676f83bdd8a121ef7c89778a5aa17bfcb265636bcb1f2318961a47e464d65cedac1de001690a93b000c5e64358007def4724017ec4474a00108c633700089701bb80045bf486e9ee98d3acc14f,0x18d5aef0c158853db6d2cb2e16b22b72f286abaedb165ee9a40ef89c25f077bde4bbe62d821befd14b579782027cf697bce7b44c8b7b98211e5edb3f83bc870f31065422aeef9af23a8437528ae42ae46c142dc8385431beb4cc3026384420f7f38caf68a053f7d3b1c390d98a787e34d389a7917a903b0b73850a60e76767618bfae7bc5ca0d0572171e197cbd19ec78b7d060e18e4f24a61230778962b4628b4f0f898b8275238e56faba90fb777bd0db4ceae23b7e8187e6722e841dc40c42f21ab16d748e22ab350013e53f5b671c27df9a1ed71dd39cf74c1de186df36d1166b436d1101ef8413d04c5609e6a6e5049f7a2882ce53d4c17dc126a10fb659927ad3b7a9bd45b7bc2cd2efbe8abadc9f2eeba43861dbf57e3b073ebd025dd2b8e90d9ef639dffd024d1cf95feef9e1fdc4c0f3ee1e716839da9636b2d02909962e0f4cbea53255d226ffaf5d3cab917a18fca4bcb041de24c91c1625f9fd1a2f1735b63b0232469e75f4a7f178c03e1596462218b55c261076a20a80b054a04593b740adb811a55b1204bafe92d1da5ab2ab0b6d203077b5d78af5c7aa6a2eda92f574220a5c5b2802e314b72f442ea03cbab8e683bc4986f28b16320b0b05dcd4c382cbb78e413423f620c1fbae705b0fbd5830426d4c21e000c7aa69700059cc1e680032892c24001a2380c2000caf54110006f476308003c635df680253349f414f,0x164ed049ceb2111e12cb26b2adf5a5a76e3a6cd096fbe76aebbb4a10897077c7fedbce2f25df780edef3a7da8eebe63683e150155f2f501eb6d5032483beafdc9933e2f939a213c5fd19a9be78c771fb42086e9a638de0dbdef0dc1de0eacf413837175672104704e5852fcc4aa17491e1688ff73a230d4f65a8824697bfa1178184d16aff6298e0a21bfecd3a8b364e896ac3c3b98666d1956d10b469077be9325466a742bedef80bfa468b16d193c7be5d445b75c4b1b37e1693183be9e9688f7e62da39423e32d526d3a665ee8335a1370f8dc6baad91d0b7c1df0e5f82781e8c31edd8469f2f2315b1b3309fbafc646d35cc3ff37d0ee20ef0f7a09a78960770d43b2739ba287acd2f145e56008e53e857fd483584612297fbb087c48e9226bbd73631050d79a98d609c9a6134efd71ad759b8a8fc48a1f083be48d387722c415da45be68e945933e8e1102b6772c13a6ff3e3e3da4a7c1dfa82804df1c1f6ede0cffa7183a1bfaee4f8bd4a04cfe71660171362aca0ef0e98a3b587f699684466ee1d22743e54915e303008ed3df9078346ae561a631c0f0878b479db68c64e90c8dc6ea068e4e7cd190b70f11930e8e5498ca7a74d161d74f841e61dd8dd616c97a010c41977385127124c2143269612fcd1d70b09781b847dee18421e001349608b000d23ab5580053d7aff4002c8a934e001924651f000c3c54f28006d4921c6647f0dcd8c14f,0x151b2b18b80aca0552dbdbad96c3aba56b328c542a77da84ada36940501077a83d7b2d8134286a4509e75b731d8c1598886bf4baaf3f46ca96c9c36f83bdafb97eeb38721f552bf53b26d120e5c5e2a72c7dd29772931db94c3d641df0123ed9588acbdc8f3579d70ce1b7966b03571f998fc4122547232a8060ef61b742254a214af592e50056983b9f45e7576d620f499896c1fe582ae51907becbaf93f0b4fed3339f5f58cf41c1d0f812a709834c71bbbb0fe2f752383bd570e029553b5d9545ed905593907de33689c17ff84195ff39e5f74580d4c1ee205a6357124cb66b8893c75c467d2428244c8bf4bbacd046ddcc271e341d8f9ade10f7d90bb7c40e594e426e5a350c12398e38475ced04f1696d548ed130abf077d3d140266c479d6e496ed59633a88ecb88bde0128fdf798e517fdb0fde83bf37b29d7227435fa01e421d156792f784a1b35060991dfbbe77d4cf18ec1df8b65febc2e601ec3fc58e665ff16f4cd50c5de55d9ef46f6e06b9a8d060ef66f644f5eeaf97b6a972dfe2ef74f9a3a47a866596b77a178ba3f4dd181307b87909e09633cbf320ca5e8ec760803b32b825f10cee0799dc1e8321c6cea0950a935845f1a60ee37f9d465b45271ff5d4877f32b00234548f4beb22a82f49c001c1de00217439970013951ef7800952eb3fc005d42f66a005da4abdd011cedaebf800463191963e375e491414f,0x184d498c6a745141d90158add9b625bc5f6aaee51fca6db7a1611f1b9648907baab5b9d561dcdd5ebfba651546ab51dae4a86cf965fdffb062d5c965528e3283fc288895f68828e69d5a47e4522a04dc4ee140573bc5d816829521030934ed605032e66c23f69aed074aa96c9a77a346d55b8a22bf4b735a696b79d25a528da288e720eff132d10ebf7724ec862607ef1878b982c181d23db96eac80866e48edc3077c5758026ca6965faff62e9a9226d28a85c50731aad622a376fe029bbb27783dcf27bf81a4dc539dc69b93552bcb6b58e5aadb606b7d16c5215d14d52ce1c1ee98f74acb09339aaacf01a5d6e265ae98967f7b5458b92aac5b53b5c295520f78c196e4e6d74abbc627b11dc79a2f37836823d84f600561e390aea781d3107bbc3f82fb70bcc67b36c7b7709dcc3ae7cdc91f0bd3c17d27a865b0f761e483de2741b99d4fd380712cb887e771d44f42b226be33bd6ced51b39dc66c66b41ee15a7d51e85edf5f122408c3718800a6a1222cb8af88c44f7596461c9ab9fa0c97672117648d37ae01fef158c976b1e0ac1a4795ec4ede30a203dbb447287e7901e307bd4140d7b1c7723ecb9405f7b70a3a9dcf33ea77a26bf7fdc2e187c51c9fa83dc53918369273743c9f602480990653e9a9c111178290668022940cbc256d05ec22f1c22e0012d7d289000e70c83d8006a4822f40025ac2256001c40e67b0010b1aed580089c0a82617955e413414f,0x14f2c9056bf72775dc3a56c9c2c11bd192bdbd4304ed4f768d6d647b5702ab907f83e1ab4ed094b5db7614be3a4cc304b85e186582d3c312d44abda897afeb3e0261868a847f35e22a4a2b57576b0bd01fa684aa42d9c30dd1a422d8ad09b09a0a9578baa407dc21e38dbddac8e8879a9e288c6d3520e9c64056157c9d13407c124c39d23613d360ff684d7cef222ac2f526a816d49fd3015b8677fdaae188f7fadd63f071a02d07b9604e8713184d74ab062ceacb61f3f19bafc5953e7f40aa81b82c4e1f6a7fa83fdf7afe0fca67d5f622bbeb5808672960fb43b97f80e5bf50e93afb7ee90cc1ef80e0417ee09f8f3af315fed1f60aab5166a51fad82333952f6d2f1d276ee0f708b5c97d61c35b6b2c397848818f10196bf3a3a613df13ddfbfd405680c4981397750f08fa4ae0626b5cfd5a857c863491f477a50ecc0d2bb937ea4e917954130c283bcbe296455f9f4ff4ecabde3ae2cbbcddf3dd017c82ae255acefd969b8e90c1ef624721d581f80bae1c26bea13f63b4a5f10dfafb650cbf2f3558f78ce20ef4fe1b7e54207b2535a64d6d5e05aa991f285ee45745b932127d35440e88b07baca5279ec76a5b5be344ae70621e419b3308a2bd2cfaeed93f4329252eaa83dd779b19341c9984d5a80f55951563dd7928f0f711bfe75db7b3238a2787141ee00393a03c60023be52e60029bf5342003e2f7d8a0044c52e5200427dd22e00408c07cfd9a9180f0c147,0x1956a0c3f104e683ccec1b289c2cc87160e6ccae72108fb4c170f44ae49a5a707fc2996ea2c54eb83dd838dd6d2473e5c4b2aa72eb78fd2f0d978ab470009683de1c21c9ac79805d1ce119126ab369c3d62d81979eb2aeb769df2efb2beb8fa41feb968532dcf82967b45f72d7e364922e835ad3dde519117b0aef72f623d25d60ff6c4aa59b26b085c6f3e6c7cb9c372c1709f99dee19aef368019df3e7b015dd07fb76d88378c27074723ebe4ee308ac8fc5e54093b056b5538f6e04bff1c902383fc6debdda32a7247804884608fd26a5b343c8382b25329356b3fd0da41a17d2cfe44fc22f0289b462205dd35d8a02875663e0313e1f9a0884ea232024b3838202aaacdea02fec856e1274df21e5787f27c9e4968c04ac02197d216b842a4049cc648ba3f93941b1bb307f9be81041b18b821a4cae4acc8af17749cb796c75565fffabc0520c4979c8ca83fcaaa2157971f0791425ecffb333e9e6ce11f64aa95fa26f2ec7de5e6a452ee41ff20c1d8c53853ff39a5ae77973ebf94a94d31a2d9a40fe9c43112cb4fd2a7460ff516b4546c8eec3fd26a9a0dd38f2b1d5ad8dfea71419b4d2e430f3c39c10f307fc23343e1a1b24e978d7c128b958dc1fb947fd5a89ffc1e4b99ead2b3998f3fda841ef695c63acb9922b6a8679ded93913f55b5128ebe7824e967598b17346dff441fe008fda3eee008d006cd200cfa2369200acc3514e00a3588e9a00ac8a6dca00b945976f99e66395a8147,0x1813b1a9e6a6d9c5ffebdf0192297f2125e8f22256d98db4a51359b94862c5f07fb046cec12d0d883a7c901396bd66bed936e5789275ce11a4faa7be4a51f16f83fcbb8f0049639144939286b2eccaac08ccc2ec489f057edda09dee1270fa68f41fec0089994bdf2616a48a0289906daa1254384afcd052ab498e6872539e4d47e0ff64f473d26a045ba513745d2d1a2dd6f38e12e227b6f5ce51c12a85be37002107f998358a4c7cc1c5bc2fba5cf8cff76d58ee95852a3dd60a78bc1e48b8dc1395a841dbc48680a5a63781ebb603c26092d4f52439d92c78a3ebd3402eaef0176a52c1feb784b42afc7480b093a76dc863bd66dc402c7db95ec93e1c27febbe5cada0f7536d9b97068f72bd1cb11bdbcb7994d53d0d60a7cc7fcddc1d2737cebc3aaf07fdb27f1ad76d02b86a5f006a5090150aa75ee8997e02d876c11887fd6ca390683fd64808cf64449541d580dfd5dd39dfc4cabb3d26d22636e84d171317cd85a2afc20f693b524540cc59cab9f135d6fe3e43edecd57f618de707bfad86e175969f4a0fff20f755efa9f1b1dc3d6fa5ceb6f0df8be34812be25fc2ee9e736bbde4829507fa3a91e60b686bbadc0bfa85ad465a9f9abab88cea933f9ecadb41223b1738a08841cda83ddaa7a23dc63591b1c39a4cb804552c44d222db570e576cdc090ec30eea3ac21e08b7361c5a016f7b92e60222a2340211f2de17fe0031454c420045ab498a0083a1c9c3491d9c2514147,0x191c55bafbb336b9b287baf913198103b38998e7154e5b885a462a69926db9c7d083ac91ab7b6b7eabaed1305607286cffec35a0aa36e8a13f7052b531e05ae27c83fdb7cf74ef294c63bd1963db9de64f5e7511cd8a654c998286ffbdf8ce3933dc2420ed7e69abfbe49971b8c4d6a5846b974eee57af1f014df146ee8dc897eac67441bb610f485873ff64e8da679560355b345463514f1c73e75e9d5caf92d06a3fae1c6a030839da18332ac1b8da7c9e1eb43ac4e13f2e4fcfd33a1c8a02eb459ccb7c882d90e841e72f2ca35c4711015a9d526e5d2c03bcebdbd66169d47606ea44b3be63a5dff3420e8beff13f5f2ca0e3aeff899cd99d7f00ee5979af77394b17fc40fa17de50e298ae10f30529134e8a5374e74d047c5a7d30cc7397b21dcefca421d858a4bc5145a296460c60308f961bcd926ec436d08b8102b9e3781463d7c781b51f36d832866ee685f3112f3809dec8a4849f974874f82b51d9c5e5dfee4f682a74c995ab6c63d79d5c2116e978e52c1de3fa6e28a468be73644a68f424d0a38be5c47256e687fc3c691c107ff27f7338a107c99334d7351522898d3374831aea95cd1de61ce3197f019d1cc7e9511e1233ed083924d8579907d00f592af93e794f9f007b33bc32ed2e0ebb48d3074698f51794a841c85f007eca667e014b25ad08d3e57590cb65a8dee14352cac8c95ecb4c6ce293420e012d829bdc01a148b9f80697150570046cfef920093c0dc1c014952d058028d53ae3eece8dd68813f,0x139bbeb27a0f50d2a5593c3c5234882517244f16c1b3a30ddf49178d8d352a82d3f087db5d6676d0e128358555d5a654f37d519dccf2ef99ab429f94f9945a8c83bd82faef170aa30de67d8fe35e34c04d92043018314b20dd67f831917a5afc1ee3fec78ae3d246dc254edc22a53fa37f667774ed678d970327bcf69531ad13eb61075e4470ca8aaad4b446965202e2f33a52f24d1d2d3eb6e51adc227bdda613cc2c53087a394f5a2caef891cc82308ae8ae67294be48de7c5bdeeb2daf1767d5050583decd75922e75930b98b645febde6b16543b84fa206597a53d133e99a91e41df0ec5780ade2ffd2c0e1d7bc18cfb4ed37908ce1c7a1d7202b33bb2a91a860f721084a6926b666fd1faa2fbd1f58eae726835c473106404b38f380818e751fd30839c6919bbc42d8d8b6325798931b6ccb7392dcea2e66270f0ca2142458b10cd284b843c9b79d34ccbee41f4d632794ca9e726c5aa577916201d73ac8903f4249055a06c20e2754fd0f1b4fa97dc777df68427ab82961083c9370ab17bb887c31491439801cca10f7505583e06e50337b969405d97d7e3a0a3a236b76b01bbf46a9df31a862d07bcefc7293926099129192c2979402fc14977b748ea31254c1e953c41a8d3e347a841dda78e01b84dfd161c2940397af58ae1915abf878357067f45075a5134a941ee0166d5f3d8062447346018a23f4b80b706a89a0318eaa948065b172ea01df7036dd04a7f96dc137,0x152ab8b68038e04e7718fc21b0ad287c80e574821cc191b09a45b5b06f9c683b34fab416f1a631dad3d07c3e5ffdc7fd1ba8b46e8dd59a44837cebf342a4fb2bf5ccd686af47ec63b8b41cb5f06585da7a346726041bf2dc7f9de07513d68a2bf98d2e032b1771fa68c62d4760cbae96b8a0df601e005554a19760ea07163f203d6bf9f676486fef7c4885f95bb8d90738ea0c5be4610de593107fde52c67689807a242a8e9b9fcd2ed77e6e6347783de067f1a9aa4a5f8c63e55e91e18bdb45cbb58919b0b744706c0211d6313dc1ef0f6235f186ef9b27a1a0714d7a374f985f34517c4f853729b750f6660e73938f81d6ed7ddb7aaf7f0cfa564e771a685de46b3a5f2df2f3f4eba8bcd07bb420dc56b2bd9a3a491441f71a851496d0baee60067359b11305a70b7dbf83dd205b167869f9d4e08d8bfb74bf7f2772b192587638bbcf8f0913482937dc1eef52a1889f3d819eded72c4cd427d66c5c2c32aaef59b2f3e0ae3c5c633ba0f7688ba62e67086175f304dc5647f335c2dee7c53ab50cf7ee741a6532f3c107b9b5152a74f69502a902d35b560d57ecac5c1f7157718bbb26107e3d2a5234b83fd7d542a4a7b6572f4f84c5c6c32f7f454c1d26fb6279b1d8d742c72c75e9b141fe091bcc57208afc5af20772321aa080ef51d20abf3ef620a29180a60ded9577766f328d14127,0x157a9af01d753ed53177a0bfc0652772d0b0479592f324029936d8b1a9c04763f33037e4b52e827cd3a09c2b53cf8294a85921bb36f572bb345d0c13efba85d6e8c78e16467af9c1e2dbdda359cd1fe09f6d4d97b2116d2556bcff725f5756c570d6f82de9053ceb8cd13a1d5f4bc948edc97edcc42d08b0e2d7b829d865eee59797a313c112be56a7b2dfb5af2b1f18c8415f61276d9d95f10172f5faabaedd4a8e10ab7f1caddc8a0b766acce209e1bda0a6a6a29ae38afdecdbc7a50e1f1c905bae33c97332caa616ce2e403dd6de161d48727eafe788ad82fdb2291c77d079046bb1c75a6738ddde1effc62e8fae6f8417ec84a4ead8f32dbc0f6d797c2f8a03b18bcbf100643521b160c793589780016d90d9c97d01d7921487987599b5569fbae4cb0639a7d4a2752a749bf5d8e7a0c4e9f2f30a89d576a5c88e305ce18835ec37f918611ededec1f7f1b15e52354cf5685f6e0d31bfa4a6c2c1ae0d3e4ba85c2bb9614ef709821ee43a08c5138820b82f20a6139af05434300f7,0x102cc4220160d8999abdd809c791328d7c1873407e5d42a6d76db7dd172604f1e92bf36b4d34115657d99a1033a6c5652cbb788cb76a1f7e5e5281bd143ab0f816350b7d43df95b1df8ddc0fe13e4e1320a1893215cd61a15e22e7a28b63220f80a7]
def r136 : Row := ⟨l136,u136⟩
def cutoff (p : Nat) := match p with | 7 => 15 | 11 => 12 | 13 => 11 | _ => 10
def stage (p : Nat) := if p ≤ 19 then exactStage probScale p (cutoff p) else groupedStage probScale p
def reset (st : Stage) := decide (st.prime ≤ 19)
def stages68 := ([359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797] : List Nat).map stage
def stages131 := ([23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353] : List Nat).map stage
def stages136 := ([7, 11, 13, 17, 19] : List Nat).map stage
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem step68lo : (applyStages reset 8 8804 128 r0 stages68).lo=r68.lo := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem step68hi : (applyStages reset 8 8804 128 r0 stages68).hi=r68.hi := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem step131lo : (applyStages reset 8 8804 128 r68 stages131).lo=r131.lo := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem step131hi : (applyStages reset 8 8804 128 r68 stages131).hi=r131.hi := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem step136lo : (applyStages reset 8 8804 128 r131 stages136).lo=r136.lo := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem step136hi : (applyStages reset 8 8804 128 r131 stages136).hi=r136.hi := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem finallo : lower probScale 8 (PackedGather.getLane r136.lo) (exact235 probScale 27 26 18) logTwoBox.hi=557458159572 := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem finalhi : upper probScale 8 (PackedGather.getLane r136.hi) (exact235 probScale 27 26 18) logTwoBox.lo=558430413482 := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem sameRow {x y : Row} (l : x.lo=y.lo) (h : x.hi=y.hi) : x=y := by
  cases x
  cases y
  congr
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem stagesOK : applyStages reset 8 8804 128 r0 (stages136 ++ (stages131 ++ stages68)) = r136 := by
  have h68 := sameRow step68lo step68hi
  have h131 := sameRow step131lo step131hi
  have h136 := sameRow step136lo step136hi
  simp only [applyStages,List.foldr_append] at h68 h131 h136 ⊢
  rw [h68,h131,h136]
end BandNumeric
end

section
namespace PowerfulDensity.BandSeed
open FixedLog (value)
open SeedRow (prob)
private theorem prob_q : prob q = 1 := SeedRow.prob_one
private theorem tail_primes {a T p : ℕ} (h : p ∈ tailSet a T) : p.Prime := (mem_tailSet.mp h).2.2
private theorem markov_cap {T a} (ha : BoundSpec T a) {x : ℕ} (hx : 0 < x) :
    min 1 ((∑ p ∈ tailSet a.edge T, primeMeanCap p)/value x) ≤ prob (markov a x) := by
  have hS : (0:ℝ) < scale := by norm_num [scale]
  have hX : (0:ℝ) < x := by exact_mod_cast hx
  have hv : 0 < value x := div_pos hX hS
  rw [markov,if_neg hx.ne', SeedRow.prob_min, prob_q]
  apply min_le_min_left
  apply (div_le_div_of_nonneg_right ha.mean hv.le).trans
  have H := (PrimeStage.timesRatio_sound (Q := q)
    (a := (⟨a.mean,a.mean⟩ : FixedLog.Interval)) (x := prob a.mean)
    ⟨le_rfl,le_rfl⟩ scale (800*x) (by omega)).2
  refine le_trans ?_ H
  apply le_of_eq
  change ((a.mean:ℝ)/((q:ℝ)*800))/((x:ℝ)/scale) =
    ((a.mean:ℝ)/q)*((scale:ℝ)/((800*x:ℕ):ℝ))
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring
theorem markov_upper {T a} (ha : BoundSpec T a) (x : ℕ) :
    primeSurvival true (tailSet a.edge T) (value x) ≤ prob (markov a x) := by
  have hp := fun p (h : p ∈ tailSet a.edge T) => tail_primes h
  have h1 := (primeSurvival_mem_unit true _ hp (value x)).2
  by_cases hx : x=0
  · rw [markov,if_pos hx,prob_q]
    exact h1
  · have hv : 0 < value x := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hx) (by norm_num [FixedLog.scale])
    exact (le_min h1 (primeSurvival_markov hp hv)).trans (markov_cap ha (Nat.pos_of_ne_zero hx))
private theorem round_far (P : Prop) [Decidable P] (m : ℕ) {v : ℝ}
    (hm : v ≤ prob m) (h2 : P → v ≤ 2*(prob m)^2) :
    v ≤ prob (if P then min m (ceilDiv (2*m*m) q) else m) := by
  have eqQ : q = SeedRow.Q := by decide
  have eqD (u j : ℕ) : ceilDiv u j = FixedLog.ceilDiv u j := rfl
  by_cases h : P
  · simp only [if_pos h,eqD,eqQ,SeedRow.prob_min]
    have he : 2*(prob m)^2 = prob (2*m)*prob m := by
      simp only [prob, Nat.cast_mul, Nat.cast_ofNat]
      ring
    exact le_min hm (((h2 h).trans_eq he).trans (SeedRow.mul_round (2*m) m))
  · simpa only [if_neg h] using hm
theorem far_upper {T a} (ha : BoundSpec T a) (x : ℕ) :
    primeSurvival true (tailSet a.edge T) (value x) ≤ prob (far a x) := by
  apply round_far (2*scale ≤ a.edge*x) (markov a x) (markov_upper ha x)
  intro htest
  have hs : (0:ℝ) < scale := by norm_num [scale]
  have hp : 0 < x := Nat.pos_of_ne_zero (by
    intro h0
    rw [h0, Nat.mul_zero] at htest
    exact (not_le_of_gt (Nat.mul_pos (by decide) (by decide : 0<scale))) htest)
  have hv : 0 < value x := div_pos (by exact_mod_cast hp) hs
  have hDt : 2 ≤ (a.edge:ℝ)*value x := by
    change 2 ≤ (a.edge:ℝ)*((x:ℝ)/scale)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hs).2
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using (Nat.cast_le.mpr htest : ((2*scale:ℕ):ℝ) ≤ ((a.edge*x:ℕ):ℝ))
  have H := primeSurvival_far_capped (s := tailSet a.edge T) (D := a.edge)
    (fun p h => ⟨(mem_tailSet.mp h).1,tail_primes h⟩) hv hDt (markov_cap ha hp)
  exact H.trans (min_le_right _ _)
private theorem shift_threshold (x a : ℕ) (ha : 0 < a) :
    value (x-ceilDiv scale a) ≤ value x - 1/(a:ℝ) ∨ value (x-ceilDiv scale a)=0 := by
  by_cases h : ceilDiv scale a ≤ x
  · left
    have hS : 0 < scale := by decide
    have H := (PrimeStage.timesRatio_sound (PrimeStage.unit_sound hS) 1 a ha).2
    have hceil : (1:ℝ)/a ≤ value (ceilDiv scale a) := by
      simpa only [PrimeStage.unitBox,PrimeStage.timesRatio,Nat.mul_one,Nat.cast_one,one_mul,
        value,scale,FixedLog.scale,ceilDiv,FixedLog.ceilDiv] using H
    change ((x-ceilDiv scale a:ℕ):ℝ)/FixedLog.scale ≤ _
    rw [Nat.cast_sub h,sub_div]
    change value x-value (ceilDiv scale a) ≤ _
    linarith
  · right
    simp [Nat.sub_eq_zero_of_le (le_of_not_ge h),value]
theorem firstHit_upper {T a bs} (chain : BoundChain T a bs) (x d : ℕ) :
    primeSurvival true (tailSet a.edge T) (value x) ≤ prob (firstHit x d a bs) := by
  induction chain with
  | nil ha => exact far_upper ha x
  | @cons a b bs ha hab hhit chain ih =>
    rw [firstHit]
    split
    · exact far_upper ha x
    · let P := tailSet a.edge T
      let A := tailSet a.edge b.edge
      let R := tailSet b.edge T
      let l := (1:ℝ)/(a.edge:ℝ)
      let r := x-ceilDiv scale a.edge
      have hap : 0 < a.edge := by have := ha.lower; omega
      have hu : P = A ∪ R := split_set hab chain.head.upper
      have hpr : ∀ p ∈ P, p.Prime := fun _ h => tail_primes h
      have hr : primeSurvival true P (value x-l) ≤ prob (markov a r) := by
        rcases shift_threshold x a.edge hap with h | h
        · exact (closed_survival_antitone P hpr h).trans (markov_upper ha r)
        · have hr0 : r = 0 := by
            change (r:ℝ)/FixedLog.scale = 0 at h
            have hs : (FixedLog.scale:ℝ) ≠ 0 := by norm_num [FixedLog.scale]
            exact_mod_cast (div_eq_zero_iff.mp h).resolve_right hs
          rw [hr0,markov,if_pos rfl,prob_q]
          exact (primeSurvival_mem_unit true P hpr _).2
      have H := firstHit_block (split_disj a.edge b.edge T) (by rw [← hu]; exact hpr)
        (value x) l (prob (markov a r))
        (fun p h v _ => omitted_log_le_inv hap (mem_tailSet.mp h).1 (tail_primes h) v)
        (by rw [← hu]; exact hr)
      rw [← hu] at H
      rw [SeedRow.prob_min,prob_q,SeedRow.prob_add]
      apply le_min (primeSurvival_mem_unit true P hpr _).2
      have hh := (mul_le_mul_of_nonneg_right hhit
        (by unfold prob; positivity : 0 ≤ prob (markov a r))).trans
        (SeedRow.mul_round (b.totalHit-a.totalHit) (markov a r))
      exact H.trans ((add_le_add ih hh).trans_eq (add_comm _ _))
theorem findStart_sound {T a bs} (chain : BoundChain T a bs) (h : ℕ) :
    BoundChain T (findStart h a bs).1 (findStart h a bs).2 ∧
      (findStart h a bs).1.edge ≤ max a.edge h := by
  induction chain with
  | nil ha => exact ⟨BoundChain.nil ha,le_max_left _ _⟩
  | @cons a b bs ha hab hh chain ih =>
    rw [findStart]
    split
    · rename_i hb
      exact ⟨ih.1,ih.2.trans (max_le (hb.trans (le_max_right _ _)) (le_max_right _ _))⟩
    · exact ⟨BoundChain.cons ha hab hh chain,le_max_left _ _⟩
theorem conditional_bounds {T a bs} (chain : BoundChain T a bs) (x d : ℕ) :
    primeSurvival true (tailSet a.edge T) (value x) ≤ prob (min (markov a x) (firstHit x d a bs)) := by
  rw [SeedRow.prob_min]
  exact le_min (markov_upper chain.head x) (firstHit_upper chain x d)
theorem prefix_survival {T a} (ha : BoundSpec T a) {x : ℕ} (hx : 0 < x)
    (hstart : a.edge ≤ max 800 (scale/x)) :
    primeSurvival true (tailSet 800 T) (value x) =
      1-noHitWeight (tailSet 800 a.edge)+noHitWeight (tailSet 800 a.edge)*
        primeSurvival true (tailSet a.edge T) (value x) := by
  have hu := split_set ha.lower ha.upper
  rw [hu]
  apply primeSurvival_prefix_of_reciprocal (split_disj 800 a.edge T) (by rw [← hu]; exact fun p h => tail_primes h)
  intro p hp
  have hh := mem_tailSet.mp hp
  have hle : p ≤ scale/x := by omega
  have hmul := (Nat.le_div_iff_mul_le hx).mp hle
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hh.2.2.pos
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  change (x:ℝ)/scale ≤ 1/p
  apply (div_le_div_iff₀ hs hp').2
  simpa only [one_mul,mul_one,mul_comm] using (show (p:ℝ)*x ≤ scale by exact_mod_cast hmul)
end PowerfulDensity.BandSeed
end

section
namespace PowerfulDensity.BandSeed
private theorem positive_seed_eq {a b : Boundary} {bs tail : List Boundary} {x : ℕ}
    (hx : x ≠ 0) (hf : findStart (scale/x) a bs = (b,tail)) :
    seed a bs x =
      let c := min (markov b x) (firstHit x (ceilDiv (2*scale) x) b tail)
      let r := SeedRow.row ⟨b.absentLo,b.absentHi⟩ c (SeedRow.chernoff (800*x/scale))
      (r.lo,r.hi) := by
  have hq : SeedRow.Q = q := SeedRow.scale_eq_pow
  simp only [seed,hx,↓reduceIte,hf,SeedRow.row,SeedRow.chernoff,hq]
  rfl
theorem seed_upper_capped (a : Boundary) (bs : List Boundary) (x : ℕ) : (seed a bs x).2 ≤ q := by
  have divcap (u v : ℕ) (hv : 0 < v) : FixedLog.ceilDiv u v ≤ u := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul hv).mpr
    have h := Nat.le_mul_of_pos_right u hv
    rw [Nat.succ_mul]
    omega
  have cap (z : ℕ) : SeedRow.chernoff z ≤ SeedRow.Q := by
    unfold SeedRow.chernoff
    split
    · exact le_rfl
    · split
      · decide
      · exact divcap _ _ (pow_pos (by decide) _)
  by_cases hx : x=0
  · simp [hx,seed]
  rcases hf : findStart (scale/x) a bs with ⟨b,tail⟩
  rw [positive_seed_eq hx hf]
  exact (min_le_left _ _).trans (cap _)
theorem seed_interval {T : ℕ} {a : Boundary} {bs : List Boundary} (chain : BoundChain T a bs)
    (hstart : a.edge = 800) (x : ℕ) :
    PrimeStage.Encloses q ⟨(seed a bs x).1,(seed a bs x).2⟩
      (primeSurvival true (tailSet 800 T) (FixedLog.value x)) := by
  have hP : ∀ p ∈ tailSet 800 T, p.Prime := fun _ hp => (mem_tailSet.mp hp).2.2
  by_cases hx : x=0
  · subst x
    have he : seed a bs 0 = (q,q) := by simp [seed]
    rw [he]
    simpa only [FixedLog.value,Nat.cast_zero,zero_div,PrimeStage.unitBox,q,SeedRow.scale_eq_pow] using SeedRow.zero_row (tailSet 800 T) hP
  have hx' : 0 < x := Nat.pos_of_ne_zero hx
  rcases hfind : findStart (scale/x) a bs with ⟨b,tail⟩
  have hf := findStart_sound chain (scale/x)
  rw [hfind] at hf
  have hb : BoundSpec T b := hf.1.head
  have hedge : b.edge ≤ max 800 (scale/x) := by simpa only [hstart] using hf.2
  let c := min (markov b x) (firstHit x (ceilDiv (2*scale) x) b tail)
  let z := 800*x/scale
  have hret : seed a bs x = ((SeedRow.row ⟨b.absentLo,b.absentHi⟩ c (SeedRow.chernoff z)).lo,
      (SeedRow.row ⟨b.absentLo,b.absentHi⟩ c (SeedRow.chernoff z)).hi) :=
    positive_seed_eq hx hfind
  rw [hret]
  have hR := primeSurvival_mem_unit true (tailSet b.edge T)
    (fun _ h => (mem_tailSet.mp h).2.2) (FixedLog.value x)
  have hV := primeSurvival_mem_unit true (tailSet 800 T) hP (FixedLog.value x)
  have hz : (z:ℝ) ≤ (800:ℝ)*FixedLog.value x := by
    calc
      _ ≤ ((800*x:ℕ):ℝ)/scale := Nat.cast_div_le
      _ = _ := by
        change ((800*x:ℕ):ℝ)/FixedLog.scale = (800:ℝ)*FixedLog.value x
        simp only [FixedLog.value,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]
  have hch := primeSurvival_chernoff (B := 800) (by decide)
    (s := tailSet 800 T) (fun _ h => ⟨(mem_tailSet.mp h).1,(mem_tailSet.mp h).2.2⟩) (FixedLog.value x)
  exact SeedRow.row_arithmetic _ c _ hb.absent hR.1 hR.2
    (conditional_bounds hf.1 x _) hV.1 (prefix_survival hb hx' hedge)
    (SeedRow.chernoff_sound hz hV.2 hch)
theorem seed_between_anchors {T : ℕ} {a : Boundary} {bs : List Boundary} (chain : BoundChain T a bs)
    (hstart : a.edge = 800) {l x u : ℕ} (hl : l ≤ x) (hu : x ≤ u) :
    PrimeStage.Encloses q ⟨(seed a bs u).1,(seed a bs l).2⟩
      (primeSurvival true (tailSet 800 T) (FixedLog.value x)) := by
  have ant := closed_survival_antitone (tailSet 800 T) (fun _ h => (mem_tailSet.mp h).2.2)
  have mono : Monotone FixedLog.value := fun _ _ h =>
    div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg FixedLog.scale)
  exact ⟨(seed_interval chain hstart u).1.trans (ant (mono hu)),
    (ant (mono hl)).trans (seed_interval chain hstart l).2⟩
end PowerfulDensity.BandSeed
end

section
namespace PowerfulDensity.BandSeed
open PackedGather (getLane span)
theorem packed_initial_sound {T : ℕ} {a : Boundary} {bs : List Boundary}
    (chain : BoundChain T a bs) (hstart : a.edge = 800) (r : PackedRow.Row)
    (hlo : ∀ i < 8804, getLane r.lo i =
      (seed a bs (Grid.threshold 8 (min 8803 (((i+7)/8)*8)))).1)
    (hhi : ∀ i < 8804, getLane r.hi i = (seed a bs (Grid.threshold 8 ((i/8)*8))).2)
    (hwordLo : r.lo < span 8804) (hwordHi : r.hi < span 8804) :
    PackedRow.Sound q 8 8804 (tailSet 800 T) r ∧ PackedRow.Regular 8804 r := by
  constructor
  · intro i hi
    have hu : i ≤ min 8803 (((i+7)/8)*8) := by omega
    have hl : (i/8)*8 ≤ i := Nat.div_mul_le_self _ _
    have hm := (PackedRow.grid_strictMono 8).monotone
    have H := seed_between_anchors chain hstart (hm hl) (hm hu)
    rw [hlo i hi,hhi i hi]
    exact H
  · refine ⟨hwordLo,hwordHi,?_⟩
    intro i hi
    rw [hhi i hi]
    exact seed_upper_capped _ _ _
end PowerfulDensity.BandSeed
end

section
namespace PowerfulDensity.ConcreteStages
open Prefix (Stage)
open PackedRow (probScale)
def cutoff (p : ℕ) : ℕ :=
  match p with
  | 7 => 15
  | 11 => 12
  | 13 => 11
  | _ => 10
def stage (p : ℕ) : Stage :=
  if p ≤ 19 then Prefix.exactStage probScale p (cutoff p)
  else Prefix.groupedStage probScale p
theorem stage_prime (p : ℕ) : (stage p).prime = p := by
  unfold stage
  split <;> rfl
def partition {p : ℕ} (hp : p.Prime) : Prefix.Partition probScale (stage p) := by
  unfold stage
  split
  · exact Prefix.exactPartition (by decide) hp _
  · exact Prefix.groupedPartition (by decide) hp
private def block0 : List ℕ := [7]
private def block1 : List ℕ := [11]
private def block2 : List ℕ := [13]
private def block3 : List ℕ := [17, 19]
private def block4 : List ℕ := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61]
private def block5 : List ℕ := [67, 71, 73, 79, 83, 89, 97, 101, 103, 107]
private def block6 : List ℕ := [109, 113, 127, 131, 137, 139, 149, 151, 157, 163]
private def block7 : List ℕ := [167, 173, 179, 181, 191, 193, 197, 199, 211, 223]
private def block8 : List ℕ := [227, 229, 233, 239, 241, 251, 257, 263, 269, 271]
private def block9 : List ℕ := [277, 281, 283, 293, 307, 311, 313, 317, 331, 337]
private def block10 : List ℕ := [347, 349, 353, 359, 367, 373, 379, 383, 389, 397]
private def block11 : List ℕ := [401, 409, 419, 421, 431, 433, 439, 443, 449, 457]
private def block12 : List ℕ := [461, 463, 467, 479, 487, 491, 499, 503, 509, 521]
private def block13 : List ℕ := [523, 541, 547, 557, 563, 569, 571, 577, 587, 593]
private def block14 : List ℕ := [599, 601, 607, 613, 617, 619, 631, 641, 643, 647]
private def block15 : List ℕ := [653, 659, 661, 673, 677, 683, 691, 701, 709, 719]
private def block16 : List ℕ := [727, 733, 739, 743, 751, 757, 761, 769, 773, 787]
private def block17 : List ℕ := [797]
def primes : List ℕ := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17
def stages : List Stage := primes.map stage
def resetUpper (st : Stage) : Bool := decide (st.prime ≤ 19)
private def primeBits : ℕ := 0x200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem primeBits_eq : PackedSieve.primeWord 800 = primeBits := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem filtered : primes = (List.range 801).filter (fun p => decide (5<p) && primeBits.testBit p) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem sorted : primes.Pairwise (· < ·) := by
  rw [filtered]
  exact List.pairwise_lt_range.filter _
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem mem_primes {p : ℕ} : p ∈ primes ↔ 5<p ∧ p≤800 ∧ p.Prime := by
  rw [filtered]
  simp only [List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    ← primeBits_eq,PackedSieve.primeWord_bit]
  by_cases hp : p.Prime <;> simp [hp] <;> omega
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem prime_set : primes.toFinset = (Finset.range 801).filter (fun p => 5<p ∧ Nat.Prime p) := by
  ext p
  simp only [List.mem_toFinset,mem_primes,Finset.mem_filter,Finset.mem_range]
  by_cases hp : p.Prime <;> simp [hp] <;> omega
private def validation (p : ℕ) := PackedRow.checkStage 8 8804 128 (stage p)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block0_passes : block0.all validation = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block1_passes : block1.all validation = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block2_passes : block2.all validation = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block3_passes : block3.all validation = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block4_passes : block4.all validation = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block5_passes : block5.all validation = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block6_passes : block6.all validation = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block7_passes : block7.all validation = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block8_passes : block8.all validation = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block9_passes : block9.all validation = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block10_passes : block10.all validation = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block11_passes : block11.all validation = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block12_passes : block12.all validation = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block13_passes : block13.all validation = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block14_passes : block14.all validation = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block15_passes : block15.all validation = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block16_passes : block16.all validation = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block17_passes : block17.all validation = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem all_pass : primes.all validation = true := by
  simp only [primes,List.all_append,block0_passes,block1_passes,block2_passes,block3_passes,block4_passes,block5_passes,block6_passes,block7_passes,block8_passes,block9_passes,block10_passes,block11_passes,block12_passes,block13_passes,block14_passes,block15_passes,block16_passes,block17_passes,Bool.and_true]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem checks : ∀ st ∈ stages, PackedRow.StageChecks 8 8804 128 st := by
  intro st h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact PackedRow.checkStage_sound _ _ _ _ (List.all_eq_true.mp all_pass p hp)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem mem_union {base : Finset ℕ} (ls : List ℕ) {q : ℕ} :
    q ∈ Prefix.allPrimes base (ls.map stage) ↔ q ∈ ls ∨ q ∈ base := by
  induction ls with
  | nil => simp [Prefix.allPrimes]
  | cons p ls ih =>
    simp only [List.map_cons,Prefix.allPrimes,Finset.mem_insert,stage_prime,List.mem_cons,ih]
    tauto
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem valid (base : Finset ℕ) (hb : ∀ p ∈ base, 800<p) : Prefix.Valid probScale base stages := by
  have gen (ls : List ℕ) (hsub : ∀ p ∈ ls, p ∈ primes) (hs : ls.Pairwise (· < ·)) :
      Prefix.Valid probScale base (ls.map stage) := by
    induction ls with
    | nil => exact Prefix.Valid.nil
    | cons p ps ih =>
      have hp := mem_primes.mp (hsub p (List.mem_cons_self ..))
      obtain ⟨hlt,hs'⟩ := List.pairwise_cons.mp hs
      have fresh : (stage p).prime ∉ Prefix.allPrimes base (ps.map stage) := by
        rw [stage_prime]
        intro h
        rcases (mem_union ps).mp h with h|h
        · exact (Nat.lt_irrefl p) (hlt p h)
        · exact (not_lt_of_ge hp.2.1) (hb p h)
      exact Prefix.Valid.cons ((stage_prime p).symm ▸ hp.2.2) fresh (partition hp.2.2)
        (ih (fun q h => hsub q (List.mem_cons_of_mem _ h)) hs')
  exact gen primes (fun _ h => h) sorted
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem allPrimes_at_cutoff (B : ℕ) (hB : 800≤B) :
    Prefix.allPrimes ((abundanceCutoffPrimes 0 B).filter (800 < ·)) stages =
      (abundanceCutoffPrimes 0 B).filter (5 < ·) := by
  ext p
  rw [show stages = primes.map stage by rfl,mem_union,mem_primes]
  simp only [Finset.mem_filter,mem_abundanceCutoffPrimes,Nat.max_zero]
  by_cases hp : p.Prime <;> simp [hp] <;> omega
def tailPrimes (B : ℕ) := (abundanceCutoffPrimes 0 B).filter (800 < ·)
def remainingPrimes (B : ℕ) := (abundanceCutoffPrimes 0 B).filter (5 < ·)
def evaluate (seed : PackedRow.Row) := PackedRow.applyStages resetUpper 8 8804 128 seed stages
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem histogram_sound (B : ℕ) (hB : 800≤B) (seed : PackedRow.Row)
    (hr : PackedRow.Regular 8804 seed) (hs : PackedRow.Sound probScale 8 8804 (tailPrimes B) seed) :
    PackedRow.Sound probScale 8 8804 (remainingPrimes B) (evaluate seed) ∧
      PackedRow.Regular 8804 (evaluate seed) := by
  have hp (p : ℕ) (h : p ∈ tailPrimes B) : p.Prime :=
    (mem_abundanceCutoffPrimes.mp (Finset.mem_filter.mp h).1).1
  have ht (p : ℕ) (h : p ∈ tailPrimes B) : 800<p := (Finset.mem_filter.mp h).2
  have H := PackedRow.applyStages_sound resetUpper 8 8804 128 (by decide) (by decide)
    (tailPrimes B) hp stages (valid _ ht) checks seed hr hs
  change PackedRow.Sound probScale 8 8804 (Prefix.allPrimes (tailPrimes B) stages) (evaluate seed) ∧ _ at H
  rw [show Prefix.allPrimes (tailPrimes B) stages = remainingPrimes B from allPrimes_at_cutoff B hB] at H
  exact H
end PowerfulDensity.ConcreteStages
end

section
namespace PowerfulDensity
open Filter Topology OMA.S_oeis_a363170
theorem registered_enclosure_of_cutoffs {L U Q C : ℕ}
    (hlo : (507 / 1000 : ℝ) ≤ (L : ℝ) / Q)
    (hhi : (U : ℝ) / Q < 508 / 1000)
    (hcut : ∀ T ≥ C, (L : ℝ) / Q ≤ primeSurvival false (abundanceCutoffPrimes 0 T) (Real.log 2) ∧
      primeSurvival false (abundanceCutoffPrimes 0 T) (Real.log 2) ≤ (U : ℝ) / Q) :
    ∃ d : ℝ, Tendsto (fun x : ℕ => (countPowerfulAbundant x : ℝ) / (countPowerful x : ℝ))
      atTop (𝓝 d) ∧ (507 / 1000 : ℝ) ≤ d ∧ d < 508 / 1000 := by
  obtain ⟨d, hd, hm⟩ := registered_common_cutoff_limit
  have hev := (eventually_ge_atTop C).mono (fun T hT => hcut T hT)
  simp only [← powerfulCutoffProbability_eq_primeSurvival] at hev
  exact ⟨d, hd, hlo.trans (ge_of_tendsto hm (hev.mono fun _ h => h.1)),
    (le_of_tendsto hm (hev.mono fun _ h => h.2)).trans_lt hhi⟩
end PowerfulDensity
end

section
namespace PowerfulDensity.ConcreteStages
open Prefix (exact235 logTwoBox)
open PackedRow (probScale)
open Filter Topology OMA.S_oeis_a363170
theorem tailPrimes_eq_Ioc (B : ℕ) : tailPrimes B = (Finset.Ioc 800 B).filter Nat.Prime := by
  ext p
  simp only [tailPrimes,Finset.mem_filter,mem_abundanceCutoffPrimes,Finset.mem_Ioc,Nat.max_zero]
  tauto
theorem allPrimes_prefix (B : ℕ) (hB : 800≤B) :
    Prefix.allPrimes (remainingPrimes B) (exact235 probScale 27 26 18) = abundanceCutoffPrimes 0 B := by
  ext p
  simp only [exact235,Prefix.allPrimes,Prefix.exactStage,remainingPrimes,Finset.mem_insert,
    Finset.mem_filter,mem_abundanceCutoffPrimes,Nat.max_zero]
  have small (hp : p.Prime) (h : p≤5) : p=2 ∨ p=3 ∨ p=5 := by
    have h6 : ∀ q : Fin 6, q.val.Prime → q.val=2 ∨ q.val=3 ∨ q.val=5 := by decide +kernel
    exact h6 ⟨p,by omega⟩ hp
  constructor
  · rintro (rfl|rfl|rfl|h)
    · exact ⟨by decide,by omega⟩
    · exact ⟨by decide,by omega⟩
    · exact ⟨by decide,by omega⟩
    · exact h.1
  · intro h
    by_cases hp : 5<p
    · exact Or.inr (Or.inr (Or.inr ⟨h,hp⟩))
    · rcases small h.1 (by omega) with e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
theorem registered_of_replay (seed : PackedRow.Row)
    (hr : PackedRow.Regular 8804 seed)
    (hs : ∀ B ≥ 110000, PackedRow.Sound probScale 8 8804 (tailPrimes B) seed)
    (lower_eq : Prefix.lower probScale 8 (PackedGather.getLane (evaluate seed).lo)
      (exact235 probScale 27 26 18) logTwoBox.hi = 557458159572)
    (upper_eq : Prefix.upper probScale 8 (PackedGather.getLane (evaluate seed).hi)
      (exact235 probScale 27 26 18) logTwoBox.lo = 558430413482) :
    ∃ d : ℝ, Tendsto (fun x : ℕ => (countPowerfulAbundant x : ℝ)/(countPowerful x : ℝ))
      atTop (𝓝 d) ∧ (507/1000 : ℝ) ≤ d ∧ d < 508/1000 := by
  apply registered_enclosure_of_cutoffs (Q := probScale) (L := 557458159572) (U := 558430413482)
    (C := 110000) (by norm_num [probScale]) (by norm_num [probScale])
  intro B hB
  have hbig : 800≤B := by omega
  have hrow := (histogram_sound B hbig seed hr (hs B hB)).1
  have hprime (p : ℕ) (h : p ∈ remainingPrimes B) : p.Prime :=
    (mem_abundanceCutoffPrimes.mp (Finset.mem_filter.mp h).1).1
  have hlarge (p : ℕ) (h : p ∈ remainingPrimes B) : 5<p := (Finset.mem_filter.mp h).2
  have top : logTwoBox.hi ≤ Grid.threshold 8 8803 := by decide +kernel
  have H := Prefix.conditioned_strict_at_two (Q := probScale) (by decide) 8 (Grid.threshold 8 8803)
    (remainingPrimes B) hprime (PackedGather.getLane (evaluate seed).lo)
    (PackedGather.getLane (evaluate seed).hi) (fun a ha =>
      ⟨(hrow _ ((PackedRow.grid_predecessors ha).2.trans_lt (by decide : 8803<8804))).1,
       (hrow _ ((PackedRow.grid_predecessors ha).1.trans_lt (by decide : 8803<8804))).2⟩)
    (exact235 probScale 27 26 18) (Prefix.exact235_valid (by decide) _ hlarge 27 26 18) top
  rw [allPrimes_prefix B hbig,lower_eq,upper_eq] at H
  exact H
end PowerfulDensity.ConcreteStages
end

section
open PowerfulDensity
theorem OMA.solution : type_of% @OMA.S_oeis_a363170.main := by
  have ib := BandSeed.seedInputOK_sound BandNumeric.inputOK
  have hseed (T : ℕ) (hT : 110000 ≤ T) :=
    BandSeed.packed_initial_sound (actualBounds T hT) (by decide) BandNumeric.r0
      (fun i hi => (ib i hi).1) (fun i hi => (ib i hi).2)
      BandNumeric.wordLo BandNumeric.wordHi
  have hr := (hseed 110000 le_rfl).2
  have hv : ConcreteStages.evaluate BandNumeric.r0 = BandNumeric.r136 := by
    exact BandNumeric.stagesOK
  apply ConcreteStages.registered_of_replay BandNumeric.r0 hr
  · intro T hT
    rw [ConcreteStages.tailPrimes_eq_Ioc]
    exact (hseed T hT).1
  · rw [hv]
    exact BandNumeric.finallo
  · rw [hv]
    exact BandNumeric.finalhi
end
