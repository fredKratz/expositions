import OMAStatements.S_oeis_a343268
import Mathlib

/-!
# Four positive binary squares

At each scale, write a number using its quotient and remainder modulo a
power of two. Six block-length patterns cover the coarse quotient and
remainder. Two adjacent lengths absorb the residual digits because their
weights in the two equations have determinant one. Lean checks the coarse
coverage and the small cases by exact bitset arithmetic.

This proves Conjecture 14 in Madhusudan, Nowotka, Rajasekaran and Shallit,
Lagrange’s Theorem for Binary Squares (MFCS 2018).
-/

namespace OMA.A343268FourSquares

open OMA.S_oeis_a343268

private def Represents (n : ℕ) : Prop :=
  ∃ a b c d : ℕ, IsBinSquare a ∧ IsBinSquare b ∧ IsBinSquare c ∧ IsBinSquare d ∧ a+b+c+d=n

private def weighted (B c e x y z w : ℕ) : ℕ :=
  (B+1)*x + (2*B+1)*y + (c*B+1)*z + (e*B+1)*w

-- Two adjacent block lengths carry the corrections when a coarse witness is lifted.
private def Coarse (L c e n : ℕ) : Prop :=
  let J := 3+c+e
  ∃ x y z w : ℕ, L+J ≤ x ∧ x+2 ≤ 2*L ∧ 2*L+1 ≤ y ∧ y+J ≤ 4*L ∧
    c*L ≤ z ∧ z < c*(2*L) ∧ e*L ≤ w ∧ w < e*(2*L) ∧ weighted (2*L) c e x y z w = n

private def Sized (L c e n : ℕ) : Prop :=
  ∃ x y z w : ℕ, L ≤ x ∧ x < 2*L ∧ 2*L ≤ y ∧ y < 4*L ∧
    c*L ≤ z ∧ z < c*(2*L) ∧ e*L ≤ w ∧ w < e*(2*L) ∧ weighted (2*L) c e x y z w = n

private theorem coarse_carry {B Q R c e x y z w : ℕ} (hR : R < B)
    (h : weighted B c e x y z w = B*Q+R) :
    ∃ j : ℕ, Q = x+2*y+c*z+e*w+j ∧ x+y+z+w = B*j+R := by
  let S := x+2*y+c*z+e*w
  let T := x+y+z+w
  have hST : B*S + T = B*Q+R := by
    rw [← h]
    dsimp [S, T, weighted]
    ring
  let j := T/B
  have hmod := congrArg (fun n => n % B) hST
  change (B*S+T)%B = (B*Q+R)%B at hmod
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hR] at hmod
  have hT : T = B*j+R := by
    simpa only [hmod, Nat.add_comm R] using (Nat.mod_add_div T B).symm
  refine ⟨j, ?_, hT⟩
  rw [hT, ← Nat.add_assoc, ← Nat.mul_add, Nat.add_right_cancel_iff] at hST
  exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < B) hST).symm

private theorem refine_witness {L c e Q R qδ rδ t : ℕ}
    (hR : R < 2*L) (hqδ : qδ < t+1) (hrδ : rδ < t+1)
    (hcoarse : Coarse L c e ((2*L)*Q+R)) :
    Sized ((t+1)*L) c e ((2*L)*(t+1)*((t+1)*Q+qδ)+(t+1)*R+rδ) := by
  let d := t+1
  let J := 3+c+e
  obtain ⟨x,y,z,w,hxlo,hxhi,hylo,hyhi,hzlo,hzhi,hwlo,hwhi,heq⟩ := hcoarse
  change L+J ≤ x at hxlo
  change y+J ≤ 4*L at hyhi
  obtain ⟨j,hQ,hRsum⟩ := coarse_carry hR heq
  have hCap : x+y+z+w < (2*L)*J := by
    have h : (2*L)*J = 2*L+4*L+c*(2*L)+e*(2*L) := by
      dsimp [J]
      ring
    rw [h]
    have hJ : 0 < J := by dsimp [J]; omega
    omega
  have hj : j < J := by
    by_contra h
    have hm := Nat.mul_le_mul_left (2*L) (Nat.le_of_not_gt h)
    omega
  let E := t*j+qδ
  let F := rδ
  have hE : E ≤ t*J := by
    calc
      E ≤ t*j+t := Nat.add_le_add_left (by omega) _
      _ = t*(j+1) := by ring
      _ ≤ t*J := Nat.mul_le_mul_left _ (by omega)
  have hEd : E < d*J := by
    calc
      E ≤ t*J := hE
      _ < d*J := Nat.mul_lt_mul_of_pos_right (by dsimp [d]; omega) (by dsimp [J]; omega)
  have hF : F < d := hrδ
  have hxMin := Nat.mul_le_mul_left d hxlo
  have hxMax := Nat.mul_le_mul_left d hxhi
  have hyMin := Nat.mul_le_mul_left d hylo
  have hyMax := Nat.mul_le_mul_left d hyhi
  simp only [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_one] at hxMin hxMax hyMin hyMax
  rw [Nat.mul_comm d 2] at hxMax
  let x' := d*x+2*F-E
  let y' := d*y+E-F
  have hx' : x'+E = d*x+2*F := Nat.sub_add_cancel (by omega)
  have hy' : y'+F = d*y+E := Nat.sub_add_cancel (by omega)
  have xLo : d*L ≤ x' := by omega
  have xHi : x' < 2*(d*L) := by
    rw [← Nat.mul_assoc]
    omega
  have yLo : 2*(d*L) ≤ y' := by
    rw [← Nat.mul_assoc, Nat.mul_comm 2 d]
    omega
  have yHi : y' < 4*(d*L) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 4 d]
    omega
  have zLo : c*(d*L) ≤ d*z := by
    calc
      _ = d*(c*L) := by ring
      _ ≤ d*z := Nat.mul_le_mul_left _ hzlo
  have zHi : d*z < c*(2*(d*L)) := by
    calc
      _ < d*(c*(2*L)) := Nat.mul_lt_mul_of_pos_left hzhi (by dsimp [d]; omega)
      _ = _ := by ring
  have wLo : e*(d*L) ≤ d*w := by
    calc
      _ = d*(e*L) := by ring
      _ ≤ d*w := Nat.mul_le_mul_left _ hwlo
  have wHi : d*w < e*(2*(d*L)) := by
    calc
      _ < d*(e*(2*L)) := Nat.mul_lt_mul_of_pos_left hwhi (by dsimp [d]; omega)
      _ = _ := by ring
  have weighted' : x'+2*y'+c*(d*z)+e*(d*w) = d*(x+2*y+c*z+e*w)+E := by
    nlinarith only [hx', hy']
  have sum' : x'+y'+d*z+d*w = d*(x+y+z+w)+F := by nlinarith only [hx',hy']
  have q' : d*Q+qδ = (x'+2*y'+c*(d*z)+e*(d*w))+j := by
    rw [weighted', hQ]
    dsimp [E, d]
    ring
  have r' : d*R+rδ+(2*L)*d*j = x'+y'+d*z+d*w := by
    rw [sum', hRsum]
    dsimp only [F]
    ring
  refine ⟨x',y',d*z,d*w,xLo,xHi,yLo,yHi,zLo,zHi,wLo,wHi,?_⟩
  change weighted (2*(d*L)) c e x' y' (d*z) (d*w) = (2*L)*d*(d*Q+qδ)+d*R+rδ
  calc
    _ = (2*L)*d*(x'+2*y'+c*(d*z)+e*(d*w))+(x'+y'+d*z+d*w) := by unfold weighted; ring
    _ = (2*L)*d*((x'+2*y'+c*(d*z)+e*(d*w))+j)+d*R+rδ := by rw [← r']; ring
    _ = _ := by rw [q']

private theorem pow_half_square (k x : ℕ) (hlo : 2^k ≤ x) (hhi : x < 2^(k+1)) :
    IsBinSquare ((2^(k+1)+1)*x) := by
  refine ⟨k+1, x, by omega, ?_, hhi, Nat.mul_comm ..⟩
  simpa using hlo

private theorem sized_represents {k u v n : ℕ} (h : Sized (2^k) (2^u) (2^v) n) :
    Represents n := by
  obtain ⟨x,y,z,w,hx,hx',hy,hy',hz,hz',hw,hw',hsum⟩ := h
  refine ⟨(2*(2^k)+1)*x,(2*(2*(2^k))+1)*y,(2^u*(2*(2^k))+1)*z,
    (2^v*(2*(2^k))+1)*w,?_,?_,?_,?_,hsum⟩
  · rw [show 2*(2^k : ℕ) = 2^(k+1) by rw [pow_succ']]
    apply pow_half_square k x hx
    simpa only [pow_succ'] using hx'
  · have ylo : 2^(k+1) ≤ y := by simpa only [pow_succ'] using hy
    have yhi : y < 2^(k+1+1) := by
      simpa only [pow_succ', ← Nat.mul_assoc] using hy'
    have hc : 2*(2*(2^k : ℕ)) = 2^(k+1+1) := by simp only [pow_succ']
    exact hc ▸ pow_half_square (k+1) y ylo yhi
  · have zlo : 2^(u+k) ≤ z := by rwa [pow_add]
    have zhi : z < 2^(u+k+1) := by rwa [Nat.add_assoc, pow_add, pow_succ']
    have hc : 2^u*(2*(2^k : ℕ)) = 2^(u+k+1) := by rw [Nat.add_assoc, pow_add, pow_succ']
    exact hc ▸ pow_half_square (u+k) z zlo zhi
  · have wlo : 2^(v+k) ≤ w := by rwa [pow_add]
    have whi : w < 2^(v+k+1) := by rwa [Nat.add_assoc, pow_add, pow_succ']
    have hc : 2^v*(2*(2^k : ℕ)) = 2^(v+k+1) := by rw [Nat.add_assoc, pow_add, pow_succ']
    exact hc ▸ pow_half_square (v+k) w wlo whi

private def CoarseCertificate : Prop :=
  ∀ Q v a : ℕ, 8192 ≤ Q → Q < 32768 → v < 128 → a < 4 →
    ∃ s f g : ℕ, let p := 2^s
      p ∣ 4 ∧ Coarse (64*p) (2^f) (2^g) ((128*p)*(Q/p)+128*(a%p)+v)

private theorem large_of_certificate (certificate : CoarseCertificate) {n : ℕ}
    (hn : 1048576 ≤ n) : Represents n := by
  let k := Nat.log 4 (n/1048576)
  let d := 2^k
  let D := 128*d
  have hd : 0 < d := Nat.pow_pos (by decide)
  have hD : 0 < D := Nat.mul_pos (by decide) hd
  have hd4 : 4^k = d*d := by
    dsimp only [d]
    rw [show (4:ℕ) = 2*2 by decide, mul_pow]
  have hd4' : 4^(k+1) = 4*(d*d) := by rw [pow_succ',hd4]
  have hLo : 1048576*(d*d) ≤ n := by
    have hnPos : n/1048576 ≠ 0 := Nat.ne_of_gt (Nat.div_pos hn (by decide))
    have h := Nat.pow_log_le_self 4 hnPos
    change 4^k ≤ n/1048576 at h
    rw [hd4] at h
    have hb := (Nat.le_div_iff_mul_le (by decide : 0 < (1048576:ℕ))).mp h
    rwa [Nat.mul_comm] at hb
  have hHi : n < 4194304*(d*d) := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < (4:ℕ)) (n/1048576)
    change n/1048576 < 4^(k+1) at h
    rw [hd4'] at h
    have hb := (Nat.div_lt_iff_lt_mul (by decide : 0 < (1048576:ℕ))).mp h
    convert hb using 1
    ring
  let q := n/D
  let r := n%D
  let Q := q/d
  let v := r/d
  have hQlo : 8192 ≤ Q := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    apply (Nat.le_div_iff_mul_le hD).mpr
    have eq : 8192*d*D = 1048576*(d*d) := by dsimp only [D]; ring
    rwa [eq]
  have hQhi : Q < 32768 := by
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    apply (Nat.div_lt_iff_lt_mul hD).mpr
    have eq : 32768*d*D = 4194304*(d*d) := by dsimp only [D]; ring
    rwa [eq]
  have hr : r < D := Nat.mod_lt n hD
  have hv : v < 128 := (Nat.div_lt_iff_lt_mul hd).mpr hr
  obtain ⟨s,f,g,hpDvd,hCert⟩ := certificate Q v (q%4) hQlo hQhi hv (Nat.mod_lt q (by decide))
  let p := 2^s
  let qs := q/p
  let rs := D*(q%p)+r
  have hp : 0 < p := Nat.pow_pos (by decide)
  have hr₀ : rs/d = 128*(q%p)+v := by
    change (D*(q%p)+r)/d = _
    have eq : D*(q%p) = d*(128*(q%p)) := by dsimp only [D]; ring
    rw [eq, Nat.mul_add_div hd]
  have hq₀ : qs/d = Q/p := by
    change q/p/d = q/d/p
    calc
      q/p/d = q/(p*d) := Nat.div_div_eq_div_mul q p d
      _ = q/(d*p) := by rw [Nat.mul_comm p d]
      _ = q/d/p := (Nat.div_div_eq_div_mul q d p).symm
  have hrcBound : rs/d < 128*p := by
    rw [hr₀]
    have hmod := Nat.mod_lt q hp
    omega
  change Coarse (64*p) (2^f) (2^g) ((128*p)*(Q/p)+128*((q%4)%p)+v) at hCert
  rw [Nat.mod_mod_of_dvd q hpDvd, Nat.add_assoc, ← hr₀, ← hq₀] at hCert
  have hCert' : Coarse (64*p) (2^f) (2^g) ((2*(64*p))*(qs/d)+(rs/d)) := by
    convert hCert using 2
    ring
  have hrcBound' : rs/d < 2*(64*p) := by omega
  let t := d-1
  have htd : t+1 = d := Nat.sub_add_cancel (by omega)
  have hqδ : qs%d < t+1 := by rw [htd]; exact Nat.mod_lt qs hd
  have hrδ : rs%d < t+1 := by rw [htd]; exact Nat.mod_lt rs hd
  have hLift := refine_witness hrcBound' hqδ hrδ hCert'
  rw [htd] at hLift
  have hqs : d*(qs/d)+qs%d = qs := by simpa only [Nat.add_comm] using Nat.mod_add_div qs d
  have hrs : d*(rs/d)+rs%d = rs := by simpa only [Nat.add_comm] using Nat.mod_add_div rs d
  have hns : (2*(64*p))*d*qs+rs = n := by
    calc
      _ = D*(p*(q/p)+q%p)+r := by dsimp only [D,qs,rs]; ring
      _ = D*q+r := by rw [show p*(q/p)+q%p=q by simpa only [Nat.add_comm] using Nat.mod_add_div q p]
      _ = n := by simpa only [Nat.add_comm] using Nat.mod_add_div n D
  have aux : (2*(64*p))*d*qs+d*(rs/d)+rs%d = n := by
    rw [Nat.add_assoc, hrs, hns]
  rw [hqs, aux] at hLift
  have scale : d*(64*p) = 2^(k+6+s) := by
    dsimp only [d,p]
    rw [pow_add, pow_add, Nat.mul_assoc]
    rfl
  rw [scale] at hLift
  exact sized_represents hLift


private def lowBits (width : ℕ) : ℕ := (1 <<< width)-1

-- Insert shifts by all multiples of stride less than the specified power of two.
private def spread (bits stride : ℕ) : ℕ → ℕ
  | 0 => bits
  | k+1 =>
    let lower := spread bits stride k
    lower ||| (lower <<< (stride * 2^k))

private def spreadCount (bits stride : ℕ) : ℕ → ℕ → ℕ
  | 0, count => if count = 0 then 0 else bits
  | k+1, count =>
    let half := 2^k
    if count < half then spreadCount bits stride k count
    else spread bits stride k ||| (spreadCount bits stride k (count-half) <<< (stride*half))

private def extendRange (bits stride lo hi : ℕ) : ℕ :=
  let count := hi+1-lo
  spreadCount (bits <<< (stride*lo)) stride (Nat.log2 count+1) count

private def clip (bits : ℕ) : ℕ := bits &&& lowBits 4194304

private def coarseBits (s f g : ℕ) : ℕ :=
  let B := 128*2^s
  let c := 2^f
  let e := 2^g
  let reserve := 3+c+e
  let first := clip (extendRange 1 (B+1) (B/2+reserve) (B-2))
  let second := clip (extendRange first (2*B+1) (B+1) (2*B-reserve))
  let third := clip (extendRange second (c*B+1) (c*(B/2)) (c*B-1))
  clip (extendRange third (e*B+1) (e*(B/2)) (e*B-1))

private def groupBits (s a bits : ℕ) : ℕ :=
  let p := 2^s
  let mask := spread (lowBits 128) (128*p) (15-s)
  let picked := (bits >>> (128*(a%p))) &&& mask
  spread picked 128 s

private def coarseCover (a : ℕ) : ℕ :=
  groupBits 0 a (coarseBits 0 0 4 ||| coarseBits 0 3 3) |||
  groupBits 1 a (coarseBits 1 1 2 ||| coarseBits 1 2 2) |||
  groupBits 2 a (coarseBits 2 1 1 ||| coarseBits 2 0 1)

private def coarseBand : ℕ := lowBits 3145728 <<< 1048576

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem coarseCheck (a : ℕ) (ha : a < 4) :
    coarseBand &&& coarseCover a = coarseBand := by
  interval_cases a <;> decide

private def prefixLayer (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => let stride := 2^(k+1)+1
    (prefixLayer bits k ||| spread (bits <<< (stride*2^k)) stride k) &&& lowBits 1048576

private def prefixSums : ℕ → ℕ
  | 0 => 1
  | k+1 => prefixLayer (prefixSums k) 10

private def prefixFour : ℕ := prefixSums 4

private def prefixBand : ℕ := lowBits (1048576-1773) <<< 1773

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixCheck : prefixBand &&& prefixFour = prefixBand := by decide

private theorem shift_bit {bits offset n : ℕ} :
    (bits <<< offset).testBit n = true ↔ offset ≤ n ∧ bits.testBit (n-offset) = true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff]

private theorem low_bit {width n : ℕ} : (lowBits width).testBit n = true ↔ n < width := by
  rw [lowBits, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true_iff]

private theorem spread_sound {bits stride k n : ℕ}
    (h : (spread bits stride k).testBit n = true) :
    ∃ j < 2^k, ∃ i : ℕ, i+stride*j=n ∧ bits.testBit i = true := by
  induction k generalizing n with
  | zero => exact ⟨0, by decide, n, by simp, h⟩
  | succ k ih =>
    simp only [spread, Nat.testBit_lor, Bool.or_eq_true] at h
    rw [pow_succ]
    rcases h with left | right
    · obtain ⟨j,hj,i,hi,hbit⟩ := ih left
      exact ⟨j,by omega,i,hi,hbit⟩
    · obtain ⟨hn,hbit⟩ := shift_bit.mp right
      obtain ⟨j,hj,i,hi,original⟩ := ih hbit
      refine ⟨j+2^k,by omega,i,?_,original⟩
      rw [Nat.mul_add]
      omega

private theorem spread_count_sound {bits stride k count n : ℕ}
    (h : (spreadCount bits stride k count).testBit n = true) :
    ∃ j < count, ∃ i : ℕ, i+stride*j=n ∧ bits.testBit i = true := by
  induction k generalizing count n with
  | zero =>
    by_cases hc : count = 0
    · simp [spreadCount,hc] at h
    · exact ⟨0, by omega, n, by simp, by simpa [spreadCount,hc] using h⟩
  | succ k ih =>
    by_cases hc : count < 2^k
    · apply ih (count:=count)
      simpa only [spreadCount,if_pos hc] using h
    · simp only [spreadCount,if_neg hc,Nat.testBit_lor,Bool.or_eq_true] at h
      rcases h with left | right
      · obtain ⟨j,hj,i,hi,hbit⟩ := spread_sound left
        exact ⟨j,by omega,i,hi,hbit⟩
      · obtain ⟨hn,hbit⟩ := shift_bit.mp right
        obtain ⟨j,hj,i,hi,original⟩ := ih hbit
        refine ⟨j+2^k,by omega,i,?_,original⟩
        rw [Nat.mul_add]
        omega

private theorem extend_range_sound {bits stride lo hi n : ℕ}
    (h : (extendRange bits stride lo hi).testBit n = true) :
    ∃ x : ℕ, lo ≤ x ∧ x ≤ hi ∧ ∃ i : ℕ, i+stride*x=n ∧ bits.testBit i = true := by
  obtain ⟨j,hj,k,hk,hbit⟩ := spread_count_sound h
  obtain ⟨hlo,hbase⟩ := shift_bit.mp hbit
  refine ⟨lo+j,by omega,by omega,k-stride*lo,?_,hbase⟩
  rw [Nat.mul_add]
  omega

private theorem clip_sound {n bits : ℕ} (h : (clip bits).testBit n = true) :
    bits.testBit n = true := by
  rw [clip,Nat.testBit_land,Bool.and_eq_true] at h
  exact h.1

private theorem one_bit {n : ℕ} (h : (1 : ℕ).testBit n = true) : n=0 := by
  change (lowBits 1).testBit n = true at h
  exact Nat.lt_one_iff.mp (low_bit.mp h)

private theorem coarse_bits_sound {s f g n : ℕ} (h : (coarseBits s f g).testBit n = true) :
    Coarse (64*2^s) (2^f) (2^g) n := by
  unfold coarseBits at h
  obtain ⟨w,hwlo,hwhi,n₃,eq₄,bit₃⟩ := extend_range_sound (clip_sound h)
  obtain ⟨z,hzlo,hzhi,n₂,eq₃,bit₂⟩ := extend_range_sound (clip_sound bit₃)
  obtain ⟨y,hylo,hyhi,n₁,eq₂,bit₁⟩ := extend_range_sound (clip_sound bit₂)
  obtain ⟨x,hxlo,hxhi,n₀,eq₁,bit₀⟩ := extend_range_sound (clip_sound bit₁)
  let B := 128*2^s
  let L := 64*2^s
  let c := 2^f
  let e := 2^g
  have hB : B = 2*L := by dsimp [B,L]; omega
  have hL : B/2 = L := by omega
  have hBpos : 0 < B := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hcB : 0 < c*B := Nat.mul_pos (Nat.pow_pos (by decide)) hBpos
  have heB : 0 < e*B := Nat.mul_pos (Nat.pow_pos (by decide)) hBpos
  have hzero := one_bit bit₀
  change B/2+(3+c+e) ≤ x at hxlo
  change x ≤ B-2 at hxhi
  change B+1 ≤ y at hylo
  change y ≤ 2*B-(3+c+e) at hyhi
  change c*(B/2) ≤ z at hzlo
  change z ≤ c*B-1 at hzhi
  change e*(B/2) ≤ w at hwlo
  change w ≤ e*B-1 at hwhi
  refine ⟨x,y,z,w,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change L+(3+c+e) ≤ x
    rwa [← hL]
  · change x+2 ≤ 2*L
    omega
  · change 2*L+1 ≤ y
    omega
  · change y+(3+c+e) ≤ 4*L
    omega
  · change c*L ≤ z
    rwa [← hL]
  · change z < c*(2*L)
    rw [← hB]
    omega
  · change e*L ≤ w
    rwa [← hL]
  · change w < e*(2*L)
    rw [← hB]
    omega
  · change weighted (2*L) c e x y z w = n
    rw [← hB]
    change n₀+(B+1)*x=n₁ at eq₁
    change n₁+(2*B+1)*y=n₂ at eq₂
    change n₂+(c*B+1)*z=n₃ at eq₃
    change n₃+(e*B+1)*w=n at eq₄
    rw [← eq₄, ← eq₃, ← eq₂, ← eq₁, hzero]
    simp [weighted, Nat.mul_comm]

private theorem group_bits_sound {s a bits Q v : ℕ} (hv : v < 128)
    (h : (groupBits s a bits).testBit (128*Q+v) = true) :
    bits.testBit ((128*2^s)*(Q/2^s)+128*(a%2^s)+v) = true := by
  let p := 2^s
  have hp : 0 < p := Nat.pow_pos (by decide)
  obtain ⟨j,hj,b,hb,hbit⟩ := spread_sound h
  change j < p at hj
  rw [Nat.testBit_land,Bool.and_eq_true,Nat.testBit_shiftRight] at hbit
  obtain ⟨g,_,u,hu,huBit⟩ := spread_sound hbit.2
  have huSize := low_bit.mp huBit
  change u + (128*p)*g = b at hu
  have hEq : 128*(p*g+j)+u = 128*Q+v := by nlinarith only [hb,hu]
  have hRes := congrArg (fun x : ℕ => x%128) hEq
  change (128*(p*g+j)+u)%128 = (128*Q+v)%128 at hRes
  rw [Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt huSize,Nat.mod_eq_of_lt hv] at hRes
  rw [hRes, Nat.add_right_cancel_iff] at hEq
  have hQ := Nat.eq_of_mul_eq_mul_left (by decide : 0 < (128:ℕ)) hEq
  have hgQ : g = Q/p := by
    rw [← hQ,Nat.mul_add_div hp,Nat.div_eq_of_lt hj,Nat.add_zero]
  have result := hbit.1
  change bits.testBit (128*(a%p)+b) = true at result
  rw [← hu, hRes, hgQ] at result
  change bits.testBit ((128*p)*(Q/p)+128*(a%p)+v) = true
  convert result using 2
  ring

private theorem coarse_certificate : CoarseCertificate := by
  intro Q v a hQ₀ hQ₁ hv ha
  let n := 128*Q+v
  have hn₀ : 1048576 ≤ n := by dsimp only [n]; omega
  have hn₁ : n-1048576 < 3145728 := by dsimp only [n]; omega
  have targetBit : coarseBand.testBit n = true := shift_bit.mpr ⟨hn₀,low_bit.mpr hn₁⟩
  have hCover := congrArg (fun x : ℕ => x.testBit n) (coarseCheck a ha)
  change (coarseBand &&& coarseCover a).testBit n = coarseBand.testBit n at hCover
  rw [Nat.testBit_land,targetBit,Bool.true_and] at hCover
  change (coarseCover a).testBit (128*Q+v) = true at hCover
  simp only [coarseCover,Nat.testBit_lor,Bool.or_eq_true] at hCover
  rcases hCover with (h₀ | h₁) | h₂
  · have h := group_bits_sound hv h₀
    rw [Nat.testBit_lor,Bool.or_eq_true] at h
    rcases h with left | right
    · exact ⟨0,0,4,by decide,coarse_bits_sound left⟩
    · exact ⟨0,3,3,by decide,coarse_bits_sound right⟩
  · have h := group_bits_sound hv h₁
    rw [Nat.testBit_lor,Bool.or_eq_true] at h
    rcases h with left | right
    · exact ⟨1,1,2,by decide,coarse_bits_sound left⟩
    · exact ⟨1,2,2,by decide,coarse_bits_sound right⟩
  · have h := group_bits_sound hv h₂
    rw [Nat.testBit_lor,Bool.or_eq_true] at h
    rcases h with left | right
    · exact ⟨2,1,1,by decide,coarse_bits_sound left⟩
    · exact ⟨2,0,1,by decide,coarse_bits_sound right⟩

private theorem prefix_layer_sound {bits k n : ℕ} (h : (prefixLayer bits k).testBit n = true) :
    ∃ a b : ℕ, IsBinSquare a ∧ bits.testBit b = true ∧ b+a=n := by
  induction k generalizing n with
  | zero => simp [prefixLayer] at h
  | succ k ih =>
    simp only [prefixLayer,Nat.testBit_land,Bool.and_eq_true,Nat.testBit_lor,Bool.or_eq_true] at h
    rcases h.1 with old | new
    · exact ih old
    · obtain ⟨j,hj,i,hi,shifted⟩ := spread_sound new
      obtain ⟨hshift,original⟩ := shift_bit.mp shifted
      let stride := 2^(k+1)+1
      let x := 2^k+j
      have hx : x < 2^(k+1) := by dsimp only [x]; rw [pow_succ]; omega
      have hxLo : 2^k ≤ x := Nat.le_add_right _ _
      refine ⟨stride*x,i-stride*2^k,pow_half_square k x hxLo hx,original,?_⟩
      change i+stride*j=n at hi
      change stride*2^k ≤ i at hshift
      dsimp only [x]
      rw [Nat.mul_add]
      omega

private def SumOf : ℕ → ℕ → Prop
  | 0, n => n=0
  | k+1, n => ∃ a b : ℕ, IsBinSquare a ∧ SumOf k b ∧ b+a=n

private theorem prefix_sum_sound {k n : ℕ} (h : (prefixSums k).testBit n = true) :
    SumOf k n := by
  induction k generalizing n with
  | zero => exact one_bit h
  | succ k ih =>
    obtain ⟨a,b,ha,hb,hsum⟩ := prefix_layer_sound h
    exact ⟨a,b,ha,ih hb,hsum⟩

private theorem prefix_represents {n : ℕ} (hn₀ : 1773 ≤ n) (hn₁ : n < 1048576) :
    Represents n := by
  have targetBit : prefixBand.testBit n = true :=
    shift_bit.mpr ⟨hn₀,low_bit.mpr (by omega)⟩
  have h := congrArg (fun x : ℕ => x.testBit n) prefixCheck
  change (prefixBand &&& prefixFour).testBit n = prefixBand.testBit n at h
  rw [Nat.testBit_land,targetBit,Bool.true_and] at h
  have hs : SumOf 4 n := prefix_sum_sound h
  obtain ⟨a,n₁,ha,hs₁,h₁⟩ := hs
  obtain ⟨b,n₂,hb,hs₂,h₂⟩ := hs₁
  obtain ⟨c,n₃,hc,hs₃,h₃⟩ := hs₂
  obtain ⟨d,n₄,hd,h₀,h₄⟩ := hs₃
  change n₄=0 at h₀
  exact ⟨a,b,c,d,ha,hb,hc,hd,by omega⟩

private theorem all_large_represents (n : ℕ) (hn : 1773 ≤ n) : Represents n := by
  by_cases h : n < 1048576
  · exact prefix_represents hn h
  · exact large_of_certificate coarse_certificate (by omega)

private theorem spread_complete {bits stride k j i : ℕ}
    (hj : j < 2^k) (h : bits.testBit i = true) :
    (spread bits stride k).testBit (i+stride*j) = true := by
  induction k generalizing j with
  | zero =>
    have hj₀ : j=0 := by omega
    simpa [spread,hj₀] using h
  | succ k ih =>
    simp only [spread,Nat.testBit_lor,Bool.or_eq_true]
    by_cases hhalf : j < 2^k
    · exact Or.inl (ih hhalf)
    · right
      rw [pow_succ] at hj
      have hj' : j-2^k < 2^k := by omega
      have heq : i+stride*(j-2^k)+stride*2^k = i+stride*j := by
        rw [Nat.mul_sub]
        have hm := Nat.mul_le_mul_left stride (Nat.le_of_not_gt hhalf)
        omega
      rw [← heq]
      apply shift_bit.mpr
      refine ⟨by omega,?_⟩
      rw [Nat.add_sub_cancel]
      exact ih hj'

private theorem prefix_layer_complete {bits i k x cap : ℕ}
    (hcap : k < cap) (hlo : 2^k ≤ x) (hhi : x < 2^(k+1))
    (h : bits.testBit i = true) (hBound : i+(2^(k+1)+1)*x < 1048576) :
    (prefixLayer bits cap).testBit (i+(2^(k+1)+1)*x) = true := by
  induction cap with
  | zero => omega
  | succ cap ih =>
    simp only [prefixLayer,Nat.testBit_land,Bool.and_eq_true,Nat.testBit_lor,Bool.or_eq_true]
    refine ⟨?_,low_bit.mpr hBound⟩
    by_cases eq : k=cap
    · subst k
      right
      let stride := 2^(cap+1)+1
      let boundary := stride*2^cap
      have shifted : (bits <<< boundary).testBit (i+boundary) = true := by
        apply shift_bit.mpr
        rw [Nat.add_sub_cancel]
        exact ⟨by omega,h⟩
      have hj : x-2^cap < 2^cap := by rw [pow_succ] at hhi; omega
      have both := spread_complete (stride:=stride) hj shifted
      have sum : (i+boundary)+stride*(x-2^cap)=i+stride*x := by
        dsimp only [boundary]
        rw [Nat.mul_sub]
        have hm := Nat.mul_le_mul_left stride hlo
        omega
      rwa [sum] at both
    · exact Or.inl (ih (by omega))

private theorem small_bin_square_complete {bits a b : ℕ}
    (ha : IsBinSquare a) (hb : bits.testBit b = true) (hBound : b+a ≤ 1772) :
    (prefixLayer bits 10).testBit (b+a) = true := by
  obtain ⟨k,x,hk,hxlo,hxhi,rfl⟩ := ha
  have ksmall : k ≤ 5 := by
    by_contra h
    have low : (32:ℕ) ≤ 2^(k-1) := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 5 ≤ k-1 by omega)
    have high : (64:ℕ) ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 6 ≤ k by omega)
    have minValue := Nat.mul_le_mul (low.trans hxlo) (Nat.add_le_add_right high 1)
    norm_num at minValue
    omega
  obtain ⟨k',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  change b+x*(2^(k'+1)+1) ≤ 1772 at hBound
  change (prefixLayer bits 10).testBit (b+x*(2^(k'+1)+1)) = true
  rw [Nat.mul_comm x]
  have hsum : b+(2^(k'+1)+1)*x < 1048576 := by
    rw [Nat.mul_comm]
    omega
  exact prefix_layer_complete (by omega) (by simpa using hxlo) hxhi hb hsum

private theorem prefix_sum_complete {k n : ℕ} (h : SumOf k n) (hBound : n ≤ 1772) :
    (prefixSums k).testBit n = true := by
  induction k generalizing n with
  | zero =>
    change n=0 at h
    rw [h]
    decide
  | succ k ih =>
    obtain ⟨a,b,ha,hb,rfl⟩ := h
    exact small_bin_square_complete ha (ih hb (by omega)) hBound

private theorem obstruction : ¬ Represents 1772 := by
  rintro ⟨a,b,c,d,ha,hb,hc,hd,hsum⟩
  have h : SumOf 4 1772 :=
    ⟨d,a+b+c,hd,⟨c,a+b,hc,⟨b,a,hb,⟨a,0,ha,rfl,Nat.zero_add _⟩,rfl⟩,rfl⟩,hsum⟩
  have hbit := prefix_sum_complete h (Nat.le_refl _)
  have hMissing : (prefixSums 4).testBit 1772 = false := by decide
  rw [hMissing] at hbit
  contradiction

end OMA.A343268FourSquares

theorem OMA.solution : type_of% @OMA.S_oeis_a343268.main := by
  refine ⟨OMA.A343268FourSquares.obstruction, ?_⟩
  intro n hn
  by_contra h
  exact hn (OMA.A343268FourSquares.all_large_represents n (by omega))
