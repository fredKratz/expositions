import OMAStatements.S_oeis_a152829
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib
import Mathlib.Algebra.Field.ZMod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.Ring.Parity

/- An odd prime has many four-square representations, obtained by descent in quaternion ideals indexed by conic points. The Hopf map turns these into three-square representations. Its regular fibers have at most four points. Scaling and a finite witness certificate finish the classification. -/

namespace A152829

open Finset

private def rotate {K : Type*} [Field K] (a b : K) (v : K × K) : K × K :=
  (a*v.1-b*v.2, b*v.1+a*v.2)

private lemma rotate_inj {K : Type*} [Field K] {a b : K} (hab : a^2+b^2 = -1) :
    Function.Injective (rotate a b) := by
  let inv (v : K×K) := (-a*v.1-b*v.2, b*v.1-a*v.2)
  apply Function.LeftInverse.injective (g:=inv)
  intro v
  obtain ⟨x,y⟩ := v
  apply Prod.ext
  · dsimp [inv,rotate]
    linear_combination -(x)*hab
  · dsimp [inv,rotate]
    linear_combination -(y)*hab

theorem conic_card (p : ℕ) [Fact p.Prime] (hp : 2<p) :
    p - 2 ≤ (univ.filter (fun v : ZMod p × ZMod p => v.1^2 + v.2^2 = -1)).card := by
  classical
  have htwo : (2 : ZMod p) ≠ 0 := by
    have h : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hp
    simpa only [← ZMod.natCast_eq_zero_iff, Nat.cast_ofNat] using h
  obtain ⟨a,b,hab⟩ := ZMod.sq_add_sq p (-1)
  let d (t : ZMod p) := 1+t^2
  let s := univ.filter (fun t => d t ≠ 0)
  let bad := univ.filter (fun t => d t = 0)
  have hb : bad.card ≤ 2 := by
    by_cases he : bad.Nonempty
    · obtain ⟨u,hu⟩ := he
      have hsub : bad ⊆ {u,-u} := by
        intro t ht
        have h1 := (mem_filter.mp hu).2
        have h2 := (mem_filter.mp ht).2
        change 1+u^2=0 at h1
        change 1+t^2=0 at h2
        have hsq : t^2=u^2 := add_left_cancel (h2.trans h1.symm)
        simpa using sq_eq_sq_iff_eq_or_eq_neg.mp hsq
      exact (card_le_card hsub).trans card_le_two
    · simp [not_nonempty_iff_eq_empty.mp he]
  have hsum : bad.card+s.card = p := by
    simpa [bad,s] using (Finset.card_filter_add_card_filter_not (s:=univ) (fun t : ZMod p => d t=0))
  let u (t : ZMod p) : ZMod p × ZMod p := (2/d t-1,2*t/d t)
  have unit (t : ZMod p) (ht : d t ≠ 0) : (u t).1^2 + (u t).2^2 = 1 := by
    dsimp [u]
    field_simp [ht]
    dsimp [d]
    ring
  have inj : (s : Set (ZMod p)).InjOn u := by
    intro t ht w hw he
    have ht' := (mem_filter.mp ht).2
    have hw' := (mem_filter.mp hw).2
    have recover (i : ZMod p) (hi : d i ≠ 0) : (u i).2 / ((u i).1+1) = i := by
      dsimp [u]
      rw [sub_add_cancel]
      field_simp
    rw [← recover t ht',he,recover w hw']
  let f (t : ZMod p) := rotate a b (u t)
  have maps : Set.MapsTo f s (univ.filter (fun v : ZMod p × ZMod p => v.1^2+v.2^2 = -1)) := by
    intro t ht
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    calc
      _ = (a^2+b^2)*((u t).1^2+(u t).2^2) := by dsimp [f,rotate]; ring
      _ = -1 := by rw [hab,unit t (mem_filter.mp ht).2,mul_one]
  have hc := Finset.card_le_card_of_injOn f maps (fun _ hx _ hy he => inj hx hy (rotate_inj hab he))
  omega

end A152829

namespace SphereDescent

structure Quad (R : Type*) where
  x : R
  y : R
  z : R
  w : R
deriving DecidableEq

namespace Quad

variable {R : Type*} [CommRing R]

def norm (q : Quad R) : R := q.x^2 + q.y^2 + q.z^2 + q.w^2
def mul (u q : Quad R) : Quad R :=
  ⟨u.x*q.x-u.y*q.y-u.z*q.z-u.w*q.w, u.x*q.y+u.y*q.x+u.z*q.w-u.w*q.z,
   u.x*q.z-u.y*q.w+u.z*q.x+u.w*q.y, u.x*q.w+u.y*q.z-u.z*q.y+u.w*q.x⟩

def conj (q : Quad R) : Quad R := ⟨q.x,-q.y,-q.z,-q.w⟩
def scale (k : R) (q : Quad R) : Quad R := ⟨k*q.x,k*q.y,k*q.z,k*q.w⟩
def zeroQ : Quad R := ⟨0,0,0,0⟩
def good (a b : R) (q : Quad R) := q.x = a*q.z-b*q.w ∧ q.y = b*q.z+a*q.w

theorem norm_mul (u q : Quad R) : (mul u q).norm = u.norm*q.norm :=
  euler_four_squares .. 

theorem norm_scale (k : R) (q : Quad R) : (scale k q).norm = k^2*q.norm := by
  simp only [norm,scale]; ring

theorem norm_conj (q : Quad R) : q.conj.norm = q.norm := by simp [norm,conj]

theorem conj_mul (q : Quad R) (h : q.norm = 0) : mul q.conj q = zeroQ := by
  obtain ⟨x,y,z,w⟩ := q
  unfold norm at h
  dsimp at h
  unfold mul conj zeroQ
  congr 1 <;> dsimp
  · linear_combination h
  all_goals ring

theorem good_mul (a b : R) (h : a^2+b^2 = -1) (u q : Quad R) (hq : good a b q) :
    good a b (mul u q) := by
  obtain ⟨hx,hy⟩ := hq
  dsimp [good,mul]
  rw [hx,hy]
  constructor
  · linear_combination (-u.z*q.z-u.w*q.w) * h
  · linear_combination (u.z*q.w-u.w*q.z) * h

def cast (n : ℕ) (q : Quad ℤ) : Quad (ZMod n) := ⟨q.x,q.y,q.z,q.w⟩

theorem cast_mul (n : ℕ) (u q : Quad ℤ) : cast n (mul u q) = mul (cast n u) (cast n q) := by
  simp [cast,mul]

theorem cast_norm (n : ℕ) (q : Quad ℤ) : (q.norm : ZMod n) = (cast n q).norm := by
  simp [cast,norm]

theorem cast_conj (n : ℕ) (q : Quad ℤ) : cast n q.conj = (cast n q).conj := by
  simp [cast,conj]

theorem cast_scale (n : ℕ) (k : ℤ) (q : Quad ℤ) :
    cast n (scale k q) = scale (k : ZMod n) (cast n q) := by simp [cast,scale]

theorem exists_scale_of_cast_eq_zero (n : ℕ) (q : Quad ℤ) (h : cast n q = zeroQ) :
    ∃ v, q = scale (n:ℤ) v := by
  rcases q with ⟨x,y,z,w⟩
  have ⟨hx,hy,hz,hw⟩ : (x : ZMod n) = 0 ∧ (y : ZMod n) = 0 ∧ (z : ZMod n) = 0 ∧ (w : ZMod n) = 0 :=
    ⟨congrArg Quad.x h, congrArg Quad.y h, congrArg Quad.z h, congrArg Quad.w h⟩
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx hy hz hw
  obtain ⟨x',rfl⟩ := hx
  obtain ⟨y',rfl⟩ := hy
  obtain ⟨z',rfl⟩ := hz
  obtain ⟨w',rfl⟩ := hw
  exact ⟨⟨x',y',z',w'⟩,rfl⟩

def nNorm (q : Quad ℤ) : ℕ := q.x.natAbs^2+q.y.natAbs^2+q.z.natAbs^2+q.w.natAbs^2

theorem nNorm_cast (q : Quad ℤ) : (q.nNorm : ℤ) = q.norm := by
  simp [nNorm,norm,sq_abs]

def balanced (n : ℕ) (q : Quad (ZMod n)) : Quad ℤ :=
  ⟨q.x.valMinAbs,q.y.valMinAbs,q.z.valMinAbs,q.w.valMinAbs⟩

theorem cast_balanced (n : ℕ) (q : Quad (ZMod n)) : cast n (balanced n q) = q := by
  cases q; simp [cast,balanced]

theorem balanced_small {n : ℕ} [NeZero n] (hodd : ¬ 2 ∣ n) (q : Quad (ZMod n))
    (k : ℕ) (h : (balanced n q).norm = (k:ℤ)*n) : k < n := by
  have hs (t : ZMod n) : 2 * t.valMinAbs.natAbs < n :=
    (mul_le_mul' le_rfl t.natAbs_valMinAbs_le).trans_lt (Nat.mul_div_lt_iff_not_dvd.2 hodd)
  have hn : (balanced n q).nNorm = k*n := by exact_mod_cast ((nNorm_cast _).trans h)
  exact Int.lt_of_sum_four_squares_eq_mul hn (hs _) (hs _) (hs _) (hs _)

def unit2 : Fin 3 → Quad ℤ := ![⟨1,1,0,0⟩,⟨1,0,1,0⟩,⟨1,0,0,1⟩]

theorem exists_even_unit (q : Quad ℤ) (h : (q.cast 2).norm = 0) :
    ∃ u : Quad ℤ, u.norm = 2 ∧ cast 2 (mul u q) = zeroQ := by
  have aux : ∀ x y z w : ZMod 2, norm ⟨x,y,z,w⟩ = 0 →
      ∃ i : Fin 3, mul (cast 2 (unit2 i)) (⟨x,y,z,w⟩ : Quad (ZMod 2)) = zeroQ := by decide
  obtain ⟨i,hi⟩ := aux _ _ _ _ h
  refine ⟨unit2 i,?_,?_⟩
  · fin_cases i <;> decide
  · rw [cast_mul]
    change mul (cast 2 (unit2 i)) ⟨(q.x:ZMod 2),(q.y:ZMod 2),(q.z:ZMod 2),(q.w:ZMod 2)⟩ = zeroQ
    exact hi

end Quad

open Quad

private def rep {p : ℕ} (a b : ZMod p) (m : ℕ) :=
  ∃ q : Quad ℤ, q.norm = (m:ℤ)*p ∧ good a b (q.cast p)

private theorem step {p : ℕ} (hp : p.Prime) (a b : ZMod p) (hab : a^2+b^2 = -1)
    (k r : ℕ) (hk : 0 < k) (hkp : k < p) (u q : Quad ℤ) (hq : good a b (q.cast p))
    (hdiv : cast k (mul u q) = zeroQ)
    (hn : u.norm*q.norm = (k:ℤ)^2*((r:ℤ)*p)) : rep a b r := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨v,hv⟩ := exists_scale_of_cast_eq_zero _ _ hdiv
  have eqn := norm_mul u q
  rw [hv,norm_scale,hn] at eqn
  refine ⟨v, mul_left_cancel₀ (pow_ne_zero _ (by exact_mod_cast hk.ne')) eqn, ?_⟩
  have hg := good_mul a b hab (u.cast p) (q.cast p) hq
  rw [← cast_mul,hv,cast_scale] at hg
  have hnz : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hk hkp
  rcases hg with ⟨hx,hy⟩
  dsimp [scale] at hx hy
  push_cast at hx hy
  constructor
  · apply mul_left_cancel₀ hnz
    linear_combination hx
  · apply mul_left_cancel₀ hnz
    linear_combination hy


private theorem dvd_nNorm {n : ℕ} (q : Quad ℤ) (h : (q.cast n).norm = 0) : n ∣ q.nNorm := by
  rw [← ZMod.natCast_eq_zero_iff]
  calc
    (q.nNorm : ZMod n) = (q.norm : ZMod n) := by rw [← nNorm_cast]; norm_cast
    _ = 0 := (cast_norm _ _).trans h

private theorem zero_norm (q : Quad ℤ) (h : q.norm = 0) : q = zeroQ := by
  obtain ⟨x,y,z,w⟩ := q
  change x^2+y^2+z^2+w^2 = 0 at h
  have hh : x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
    constructor
    · nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z,sq_nonneg w]
    constructor
    · nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z,sq_nonneg w]
    constructor <;> nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z,sq_nonneg w]
  obtain ⟨rfl,rfl,rfl,rfl⟩ := hh
  rfl

private theorem initial {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a b : ZMod p)
    (hab : a^2+b^2 = -1) : ∃ m, 0 < m ∧ m < p ∧ rep a b m := by
  let _ : Fact p.Prime := ⟨hp⟩
  let q : Quad ℤ := ⟨a.valMinAbs,b.valMinAbs,1,0⟩
  have hq : q.cast p = ⟨a,b,1,0⟩ := by simp [q,Quad.cast]
  have hn : (q.cast p).norm = 0 := by rw [hq]; simp [Quad.norm,hab]
  obtain ⟨m,hm⟩ := dvd_nNorm q hn
  have hn' : q.norm = (m:ℤ)*p := by
    rw [← nNorm_cast,hm]; push_cast; ring
  have hpos : 0 < q.nNorm := by simp [q,nNorm]
  have hmpos : 0 < m := by
    by_contra! hm0
    have h0 : m = 0 := by omega
    rw [h0,Nat.mul_zero] at hm
    omega
  have hodd : ¬ 2 ∣ p := (hp.odd_of_ne_two hp2).not_two_dvd_nat
  have hs (t : ZMod p) : 2 * t.valMinAbs.natAbs < p :=
    (mul_le_mul' le_rfl t.natAbs_valMinAbs_le).trans_lt (Nat.mul_div_lt_iff_not_dvd.2 hodd)
  have hm' : q.nNorm = m*p := hm.trans (Nat.mul_comm _ _)
  have hmp : m < p := Int.lt_of_sum_four_squares_eq_mul hm' (hs _) (hs _)
    (by change 2*1 < p; have := hp.two_le; omega) (by simpa [q] using hp.pos)
  exact ⟨m,hmpos,hmp,q,hn', by rw [hq]; simp [good]⟩

private theorem descend {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a b : ZMod p)
    (hab : a^2+b^2 = -1) (m : ℕ) (hm : 0 < m) (hmp : m < p) (hrp : rep a b m) : rep a b 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · simpa [hm1] using hrp
    obtain ⟨q,hn,hg⟩ := hrp
    have hmz : (m:ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    have hnorm : (q.cast m).norm = 0 := by
      rw [← cast_norm, hn]
      push_cast
      simp
    by_cases heven : 2 ∣ m
    · obtain ⟨k,hk⟩ := heven
      have hkpos : 0 < k := by omega
      have hklt : k < m := by omega
      have hmod : (q.cast 2).norm = 0 := by
        rw [← cast_norm,hn,hk]; push_cast; rw [show (2 : ZMod 2) = 0 by decide]; simp
      obtain ⟨u,hu,hd⟩ := exists_even_unit q hmod
      apply ih k hklt hkpos (hklt.trans hmp)
      apply step hp a b hab 2 k (by decide) (lt_of_le_of_ne hp.two_le (Ne.symm hp2)) u q hg hd
      rw [hu,hn,hk]
      push_cast
      ring
    · let _ : NeZero m := ⟨hm.ne'⟩
      let s := balanced m (q.cast m)
      have hs : s.cast m = q.cast m := cast_balanced _ _
      have hs0 : (s.cast m).norm = 0 := hs ▸ hnorm
      obtain ⟨r,hr⟩ := dvd_nNorm s hs0
      have hrn : s.norm = (r:ℤ)*m := by
        rw [← nNorm_cast,hr]; push_cast; ring
      have hrpos : 0 < r := by
        by_contra! hr0
        have hrz : r = 0 := by omega
        have hsz : s = zeroQ := zero_norm _ (by simpa [hrz] using hrn)
        have hq0 : q.cast m = zeroQ := by rw [← hs,hsz]; simp [Quad.cast,zeroQ]
        obtain ⟨v,hv⟩ := exists_scale_of_cast_eq_zero _ _ hq0
        rw [hv,norm_scale] at hn
        have hd : (m:ℤ) ∣ p := ⟨v.norm, mul_left_cancel₀ hmz (by linear_combination -hn)⟩
        have hdn : m ∣ p := by exact_mod_cast hd
        exact (hp.eq_one_or_self_of_dvd m hdn).elim hm1 hmp.ne
      have hrlt : r < m := balanced_small heven _ _ hrn
      apply ih r hrlt hrpos (hrlt.trans hmp)
      apply step hp a b hab m r hm hmp s.conj q hg
      · rw [cast_mul,cast_conj,hs]
        exact conj_mul _ hnorm
      · rw [norm_conj,hrn,hn]; ring

theorem lift_prime_norm {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a b : ZMod p)
    (hab : a^2 + b^2 = -1) :
    ∃ X Y Z W : ℤ, X^2+Y^2+Z^2+W^2 = (p:ℤ) ∧
      (X:ZMod p) = a*(Z:ZMod p)-b*(W:ZMod p) ∧
      (Y:ZMod p) = b*(Z:ZMod p)+a*(W:ZMod p) := by
  obtain ⟨m,hm,hmp,hr⟩ := initial hp hp2 a b hab
  obtain ⟨q,hn,hg⟩ := descend hp hp2 a b hab m hm hmp hr
  exact ⟨q.x,q.y,q.z,q.w,by simpa [Quad.norm] using hn,hg⟩

end SphereDescent

namespace SphereConic

abbrev Four (p : ℕ) := {q : ℤ × ℤ × ℤ × ℤ //
    q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2 + q.2.2.2 ^ 2 = (p : ℤ)}

abbrev Points (p : ℕ) := {v : ZMod p × ZMod p // v.1 ^ 2 + v.2 ^ 2 = -1}

private theorem four_finite (p : ℕ) : Finite (Four p) := by
  let B := ↥(Finset.Icc (-(p : ℤ)) p)
  have bound (x : ℤ) (h : x^2 ≤ p) : x ∈ Finset.Icc (-(p : ℤ)) p := by
    rw [Finset.mem_Icc]
    constructor <;> nlinarith [Int.le_self_sq x, Int.le_self_sq (-x)]
  let embed : Four p → B × B × B × B := fun ⟨⟨x,y,z,w⟩,h⟩ =>
    (⟨x, bound x (by nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg w])⟩,
     ⟨y, bound y (by nlinarith [sq_nonneg x, sq_nonneg z, sq_nonneg w])⟩,
     ⟨z, bound z (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg w])⟩,
     ⟨w, bound w (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z])⟩)
  apply Finite.of_injective embed
  rintro ⟨⟨x,y,z,w⟩,hx⟩ ⟨⟨x',y',z',w'⟩,hy⟩ h
  simpa [embed, B, Prod.ext_iff, Subtype.ext_iff] using h

private theorem denom_ne {p : ℕ} (hp : p.Prime) {a b : ZMod p} (hab : a^2+b^2=-1)
    {x y z w : ℤ} (hn : x^2+y^2+z^2+w^2=(p:ℤ))
    (hx : (x:ZMod p)=a*z-b*w) (hy : (y:ZMod p)=b*z+a*w) :
    (z:ZMod p)^2 + (w:ZMod p)^2 ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro hzero
  have hd : (p:ℤ) ∣ z^2+w^2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact hzero)
  have hh : z^2+w^2 = 0 ∨ z^2+w^2 = p := by
    by_cases he : z^2+w^2 = 0
    · exact Or.inl he
    · have hpos : 0 < z^2+w^2 := lt_of_le_of_ne (add_nonneg (sq_nonneg z) (sq_nonneg w)) (Ne.symm he)
      exact Or.inr (le_antisymm (by nlinarith [sq_nonneg x, sq_nonneg y]) (Int.le_of_dvd hpos hd))
  have hzw : (z:ZMod p)=0 ∧ (w:ZMod p)=0 := by
    rcases hh with he|he
    · have hz : z = 0 := by nlinarith [sq_nonneg w, sq_nonneg z, Int.le_self_sq z, Int.le_self_sq (-z)]
      have hw : w = 0 := by nlinarith [sq_nonneg z, sq_nonneg w, Int.le_self_sq w, Int.le_self_sq (-w)]
      simp [hz, hw]
    · have he' : x^2+y^2=0 := by linarith
      have hxx : x=0 := by nlinarith [sq_nonneg y, Int.le_self_sq x, Int.le_self_sq (-x)]
      have hyy : y=0 := by nlinarith [sq_nonneg x, Int.le_self_sq y, Int.le_self_sq (-y)]
      simp only [hxx, hyy, Int.cast_zero] at hx hy
      constructor
      · linear_combination (z : ZMod p)*hab + a*hx + b*hy
      · linear_combination (w : ZMod p)*hab - b*hx + a*hy
  rw [hzw.1, hzw.2] at hx hy
  simp only [mul_zero, sub_zero, add_zero] at hx hy
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx
  obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzw.1
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzw.2
  rw [hu, hv, hs, ht] at hn
  have hp0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hone : (p:ℤ) * (u^2+v^2+s^2+t^2)=1 := by
    apply mul_left_cancel₀ hp0
    linear_combination hn
  have hd1 : (p:ℤ) ∣ 1 := ⟨_, hone.symm⟩
  have hle : (p:ℤ) ≤ 1 := Int.le_of_dvd (by decide) hd1
  have hp1 : (1:ℤ) < p := by exact_mod_cast hp.one_lt
  omega

theorem transfer {p N : ℕ} (hp : p.Prime)
    (hcount : N ≤ Nat.card (Points p))
    (lift : ∀ a b : ZMod p, a^2+b^2=-1 →
      ∃ x y z w : ℤ, x^2+y^2+z^2+w^2=(p:ℤ) ∧
      (x:ZMod p)=a*z-b*w ∧ (y:ZMod p)=b*z+a*w) :
    N ≤ Nat.card (Four p) := by
  classical
  let _ := four_finite p
  let _ : Fact p.Prime := ⟨hp⟩
  have H (v : Points p) : ∃ q : Four p,
      (q.1.1:ZMod p)=v.1.1*q.1.2.2.1-v.1.2*q.1.2.2.2 ∧
      (q.1.2.1:ZMod p)=v.1.2*q.1.2.2.1+v.1.1*q.1.2.2.2 := by
    obtain ⟨x,y,z,w, hn,hx,hy⟩ := lift _ _ v.2
    exact ⟨⟨(x,y,z,w),hn⟩,hx,hy⟩
  choose f hf using H
  apply hcount.trans (Nat.card_le_card_of_injective f ?_)
  intro u v he
  obtain ⟨hx,hy⟩ := hf u
  rw [he] at hx hy
  obtain ⟨hx',hy'⟩ := hf v
  have hne := denom_ne hp v.2 (f v).2 hx' hy'
  let z : ZMod p := (f v).1.2.2.1
  let w : ZMod p := (f v).1.2.2.2
  change z^2+w^2 ≠ 0 at hne
  have h₁ : u.1.1*z-u.1.2*w=v.1.1*z-v.1.2*w := hx.symm.trans hx'
  have h₂ : u.1.2*z+u.1.1*w=v.1.2*z+v.1.1*w := hy.symm.trans hy'
  apply Subtype.ext
  apply Prod.ext
  · apply mul_right_cancel₀ hne
    linear_combination z*h₁ + w*h₂
  · apply mul_right_cancel₀ hne
    linear_combination -w*h₁ + z*h₂

theorem filter_to_card {p N : ℕ} [Fact p.Prime]
    (h : N ≤ (Finset.univ.filter (fun v : ZMod p × ZMod p => v.1^2+v.2^2 = -1)).card) :
    N ≤ Nat.card (Points p) := by
  classical
  simpa only [Points, Nat.card_eq_fintype_card, Fintype.card_subtype] using h

end SphereConic

namespace SphereDegenerate

def twoZero (x y z w : ℤ) : Prop :=
  (x=0 ∧ y=0) ∨ (x=0 ∧ z=0) ∨ (x=0 ∧ w=0) ∨
  (y=0 ∧ z=0) ∨ (y=0 ∧ w=0) ∨ (z=0 ∧ w=0)

private theorem prime_factor {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a*b=(p:ℤ)) : a=1 ∨ b=1 := by
  have hn : a.natAbs*b.natAbs=p := by simpa [Int.natAbs_mul] using congrArg Int.natAbs h
  by_contra! hc
  apply Nat.not_prime_of_mul_eq hn _ _ hp
  · intro h1
    apply hc.1
    simpa [Int.natAbs_of_nonneg ha] using congrArg (fun n : ℕ => (n:ℤ)) h1
  · intro h1
    apply hc.2
    simpa [Int.natAbs_of_nonneg hb] using congrArg (fun n : ℕ => (n:ℤ)) h1

private theorem sq_pair {a b : ℤ} (h : a^2+b^2=1) : a=0 ∨ b=0 := by
  by_contra! hn
  have ha : 0 < a^2 := sq_pos_of_ne_zero hn.1
  have hb : 0 < b^2 := sq_pos_of_ne_zero hn.2
  omega

private theorem det_zero {p : ℕ} (hp : p.Prime) {x y z w : ℤ}
    (hn : x^2+y^2+z^2+w^2=(p:ℤ)) (hd : y*z-x*w=0) : twoZero x y z w := by
  by_cases hy : y=0
  · subst y
    simp at hd
    rcases hd with hx|hw
    · exact Or.inl ⟨hx,rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,hw⟩))))
  let g := GCDMonoid.gcd x y
  let a := x/g
  let b := y/g
  have hg : g ≠ 0 := gcd_ne_zero_of_right hy
  have hx : g*a=x := Int.mul_ediv_cancel' (GCDMonoid.gcd_dvd_left x y)
  have hY : g*b=y := Int.mul_ediv_cancel' (GCDMonoid.gcd_dvd_right x y)
  have hc : IsCoprime a b := isCoprime_div_gcd_div_gcd hy
  obtain ⟨u,v,hB⟩ := hc
  let c := u*z+v*w
  have hcross : b*z=a*w := by
    apply mul_left_cancel₀ hg
    linear_combination hd + z*hY - w*hx
  have hz : a*c=z := by dsimp [c]; linear_combination z*hB - v*hcross
  have hw : b*c=w := by dsimp [c]; linear_combination w*hB + u*hcross
  have hfac : (a^2+b^2)*(g^2+c^2)=(p:ℤ) := by
    rw [← hn, ← hx, ← hY, ← hz, ← hw]
    ring
  rcases prime_factor hp (by positivity) (by positivity) hfac with hab|hgc
  · rcases sq_pair hab with ha|hb
    · exact Or.inr (Or.inl ⟨by rw [← hx,ha,mul_zero],by rw [← hz,ha,zero_mul]⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [← hY,hb,mul_zero],by rw [← hw,hb,zero_mul]⟩))))
  · rcases sq_pair hgc with h|h
    · exact (hg h).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [← hz,h,mul_zero],by rw [← hw,h,mul_zero]⟩))))

theorem two_zero {p : ℕ} (hp : p.Prime) {x y z w : ℤ}
    (hn : x^2+y^2+z^2+w^2=(p:ℤ)) (hd : x*z+y*w=0 ∨ y*z-x*w=0) :
    (x=0 ∧ y=0) ∨ (x=0 ∧ z=0) ∨ (x=0 ∧ w=0) ∨
    (y=0 ∧ z=0) ∨ (y=0 ∧ w=0) ∨ (z=0 ∧ w=0) := by
  rcases hd with h|h
  · have h' := det_zero hp (x:=x) (y:=y) (z:= -w) (w:=z) (by nlinarith) (by linarith)
    simp only [twoZero, neg_eq_zero] at h'
    tauto
  · exact det_zero hp hn h

end SphereDegenerate

namespace SphereFiber

abbrev Quad := ℤ × ℤ × ℤ × ℤ

def norm : Quad → ℤ
  | (x,y,z,w) => x^2+y^2+z^2+w^2

def hopf : Quad → ℤ × ℤ × ℤ
  | (x,y,z,w) => (x^2+y^2-z^2-w^2, 2*(x*z+y*w), 2*(y*z-x*w))

private theorem coprime_parts {p : ℕ} (hp : p.Prime) {U V : ℤ}
    (hu : 0 < U) (hv : 0 < V) (hs : U + V = p) : IsCoprime U V := by
  lift U to ℕ using hu.le
  lift V to ℕ using hv.le
  have hs' : U + V = p := by exact_mod_cast hs
  have hu' : 0 < U := by exact_mod_cast hu
  have hv' : 0 < V := by exact_mod_cast hv
  apply Nat.Coprime.isCoprime
  apply Nat.coprime_self_add_right.mp
  rw [hs', Nat.coprime_comm, hp.coprime_iff_not_dvd]
  exact Nat.not_dvd_of_pos_of_lt hu' (by omega)

set_option maxHeartbeats 600000 in
private theorem four_rotations {p : ℕ} (hp : p.Prime)
    (x y z w X Y Z W : ℤ)
    (hs : x^2+y^2+z^2+w^2 = p) (hS : X^2+Y^2+Z^2+W^2 = p)
    (hh : x^2+y^2-z^2-w^2 = X^2+Y^2-Z^2-W^2)
    (hk : x*z+y*w = X*Z+Y*W) (hl : y*z-x*w = Y*Z-X*W)
    (hn : x*z+y*w ≠ 0) :
    (X,Y,Z,W) ∈ ({(x,y,z,w),(-x,-y,-z,-w),(-y,x,-w,z),(y,-x,w,-z)} : Finset Quad) := by
  let U := x^2+y^2
  let V := z^2+w^2
  have hu : 0 < U := by
    dsimp [U]
    by_contra! h
    have hx : x = 0 := by by_contra he; nlinarith only [h,sq_nonneg y,sq_pos_of_ne_zero he]
    have hy : y = 0 := by by_contra he; nlinarith only [h,sq_nonneg x,sq_pos_of_ne_zero he]
    simp [hx,hy] at hn
  have hv : 0 < V := by
    dsimp [V]
    by_contra! h
    have hz : z = 0 := by by_contra he; nlinarith only [h,sq_nonneg w,sq_pos_of_ne_zero he]
    have hw : w = 0 := by by_contra he; nlinarith only [h,sq_nonneg z,sq_pos_of_ne_zero he]
    simp [hz,hw] at hn
  have hc := coprime_parts hp hu hv (show U+V = p by dsimp [U,V]; linarith)
  have hnorm : X^2+Y^2 = U := by dsimp [U]; linarith
  let c := X*x+Y*y
  let d := Y*x-X*y
  have hZ : U*Z = c*z-d*w := by
    rw [← hnorm]
    dsimp [c,d]
    linear_combination -X*hk - Y*hl
  have hW : U*W = d*z+c*w := by
    rw [← hnorm]
    dsimp [c,d]
    linear_combination -Y*hk + X*hl
  have hr : V*c = U*(Z*z+W*w) := by
    dsimp [V]
    linear_combination -z*hZ - w*hW
  have hi : V*d = U*(W*z-Z*w) := by
    dsimp [V]
    linear_combination w*hZ - z*hW
  obtain ⟨a,ha⟩ := hc.dvd_of_dvd_mul_left (show U ∣ V*c from ⟨_,hr⟩)
  obtain ⟨b,hb⟩ := hc.dvd_of_dvd_mul_left (show U ∣ V*d from ⟨_,hi⟩)
  have hxy : c^2+d^2 = U^2 := by
    calc
      _ = (X^2+Y^2)*U := by dsimp [U,c,d]; ring
      _ = _ := by rw [hnorm]; ring
  have hab : a^2+b^2 = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hu.ne' : U^2 ≠ 0)
    rw [ha,hb] at hxy
    linear_combination hxy
  have hX : X = a*x-b*y := by
    apply mul_left_cancel₀ hu.ne'
    calc U*X = c*x-d*y := by dsimp [U,c,d]; ring
         _ = _ := by rw [ha,hb]; ring
  have hY : Y = b*x+a*y := by
    apply mul_left_cancel₀ hu.ne'
    calc U*Y = d*x+c*y := by dsimp [U,c,d]; ring
         _ = _ := by rw [ha,hb]; ring
  have hZ' : Z = a*z-b*w := by
    apply mul_left_cancel₀ hu.ne'
    rw [hZ,ha,hb]
    ring
  have hW' : W = b*z+a*w := by
    apply mul_left_cancel₀ hu.ne'
    rw [hW,ha,hb]
    ring
  have ha₁ : -1 ≤ a := by nlinarith only [hab, sq_nonneg (a+1),sq_nonneg b]
  have ha₂ : a ≤ 1 := by nlinarith only [hab, sq_nonneg (a-1),sq_nonneg b]
  have hb₁ : -1 ≤ b := by nlinarith only [hab, sq_nonneg (b+1),sq_nonneg a]
  have hb₂ : b ≤ 1 := by nlinarith only [hab, sq_nonneg (b-1),sq_nonneg a]
  rw [hX,hY,hZ',hW']
  interval_cases a <;> interval_cases b <;> (try norm_num at hab) <;> norm_num

theorem small {p : ℕ} (hp : p.Prime) (s : Finset Quad) (t : ℤ × ℤ × ℤ)
    (hn : ∀ q ∈ s, norm q = (p : ℤ)) (he : ∀ q ∈ s, hopf q = t)
    (ht : t.2.1 ≠ 0) : s.card ≤ 4 := by
  classical
  obtain hs | ⟨⟨x,y,z,w⟩,hx⟩ := s.eq_empty_or_nonempty
  · simp [hs]
  apply (Finset.card_le_card (t := {(x,y,z,w),(-x,-y,-z,-w),(-y,x,-w,z),(y,-x,w,-z)}) ?_).trans Finset.card_le_four
  rintro ⟨X,Y,Z,W⟩ hX
  have h := (he _ hx).trans (he _ hX).symm
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun i : ℤ × ℤ × ℤ => i.2.1) h
  have h3 := congrArg (fun i : ℤ × ℤ × ℤ => i.2.2) h
  have ht' := congrArg (fun i : ℤ × ℤ × ℤ => i.2.1) (he _ hx)
  dsimp [hopf] at h1 h2 h3 ht'
  exact four_rotations hp x y z w X Y Z W (hn _ hx) (hn _ hX) h1
    (by linarith) (by linarith) (by intro e; apply ht; linarith)

end SphereFiber

namespace SphereProjection

open Finset
noncomputable section
abbrev Quad := ℤ × ℤ × ℤ × ℤ
abbrev Triple := ℤ × ℤ × ℤ
def norm (q : Quad) := q.1^2 + q.2.1^2 + q.2.2.1^2 + q.2.2.2^2
def hopf (q : Quad) : Triple :=
  (q.1^2 + q.2.1^2 - q.2.2.1^2 - q.2.2.2^2,
   2 * (q.1*q.2.2.1 + q.2.1*q.2.2.2), 2 * (q.2.1*q.2.2.1 - q.1*q.2.2.2))

def reps (n : ℕ) :=
  ((Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter
    (fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n))

private def box (p : ℕ) : Finset ℤ := Icc (-(p.sqrt : ℤ)) (p.sqrt : ℤ)
private lemma box_card (p : ℕ) : (box p).card = 2*p.sqrt+1 := by
  rw [box, Int.card_Icc]
  omega

private lemma mem_box {x : ℤ} {p : ℕ} (h : x^2 ≤ p) : x ∈ box p := by
  have h' : x.natAbs ^ 2 ≤ p := by
    exact_mod_cast (show (x.natAbs : ℤ)^2 ≤ p by simpa [Int.natCast_natAbs, sq_abs] using h)
  have h'' := Nat.le_sqrt'.mpr h'
  have ha : |x| ≤ (p.sqrt : ℤ) := by exact_mod_cast (by simpa only [← Int.natCast_natAbs] using (show (x.natAbs : ℤ) ≤ p.sqrt by exact_mod_cast h'') : |x| ≤ (p.sqrt : ℤ))
  exact mem_Icc.mpr (abs_le.mp ha)

private def signed (n : ℕ) : Finset ℤ := {(n : ℤ), -(n : ℤ)}
private lemma signed_mem (x : ℤ) : x ∈ signed x.natAbs := by
  rcases le_total 0 x with h | h <;> simp [signed, abs_of_nonneg, abs_of_nonpos, h]

private def perm (x y z : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  {(x,y,z),(x,z,y),(y,x,z),(y,z,x),(z,x,y),(z,y,x)}

private def signs (t : ℕ × ℕ × ℕ) := signed t.1 ×ˢ signed t.2.1 ×ˢ signed t.2.2

private def cover (t : ℕ × ℕ × ℕ) := (perm t.1 t.2.1 t.2.2).biUnion signs

private lemma cover_card (t : ℕ × ℕ × ℕ) : (cover t).card ≤ 48 := by
  have hs (x : ℕ) : (signed x).card ≤ 2 := card_le_two
  have h (u : ℕ × ℕ × ℕ) : (signs u).card ≤ 8 := by
    simp only [signs, card_product]
    exact Nat.mul_le_mul (hs _) (Nat.mul_le_mul (hs _) (hs _))
  calc
    _ ≤ ∑ u ∈ perm t.1 t.2.1 t.2.2, (signs u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ perm t.1 t.2.1 t.2.2, 8 := sum_le_sum fun _ _ => h _
    _ ≤ _ := by simpa using Nat.mul_le_mul_right 8 (show (perm t.1 t.2.1 t.2.2).card ≤ 6 from card_le_six)

private lemma sorted_mem {x y z n : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x^2+y^2+z^2 = n) (hxy : x ≤ y) (hyz : y ≤ z) : (x,y,z) ∈ reps n := by
  simp only [reps, mem_filter, mem_product, mem_Icc]
  exact ⟨⟨⟨hx,by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) x]⟩,
    ⟨hy,by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) y]⟩,
    ⟨hz,by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) z]⟩⟩,hxy,hyz,h⟩

private lemma sort_mem {x y z n : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x^2+y^2+z^2 = n) : ∃ t ∈ reps n, (x,y,z) ∈ perm t.1 t.2.1 t.2.2 := by
  by_cases hxy : x ≤ y <;> by_cases hxz : x ≤ z <;> by_cases hyz : y ≤ z
  all_goals first
    | exact ⟨(x,y,z),sorted_mem hx hy hz (by omega) (by omega) (by omega),by simp [perm]⟩
    | exact ⟨(x,z,y),sorted_mem hx hz hy (by omega) (by omega) (by omega),by simp [perm]⟩
    | exact ⟨(y,x,z),sorted_mem hy hx hz (by omega) (by omega) (by omega),by simp [perm]⟩
    | exact ⟨(y,z,x),sorted_mem hy hz hx (by omega) (by omega) (by omega),by simp [perm]⟩
    | exact ⟨(z,x,y),sorted_mem hz hx hy (by omega) (by omega) (by omega),by simp [perm]⟩
    | exact ⟨(z,y,x),sorted_mem hz hy hx (by omega) (by omega) (by omega),by simp [perm]⟩

private lemma good_cover (p : ℕ) (q : Quad) (hn : norm q = p) (ho : Odd p)
    (hb : (hopf q).2.1 ≠ 0) (hc : (hopf q).2.2 ≠ 0) :
    hopf q ∈ (reps (p^2)).biUnion cover := by
  let t := hopf q
  have ha : t.1 ≠ 0 := by
    obtain ⟨k,hk⟩ := ho
    unfold norm at hn
    change q.1^2 + q.2.1^2 - q.2.2.1^2 - q.2.2.2^2 ≠ 0
    omega
  have ht : t.1^2+t.2.1^2+t.2.2^2 = (p : ℤ)^2 := by
    rw [← hn]
    unfold t hopf norm
    dsimp
    ring
  have ht' : t.1.natAbs^2 + t.2.1.natAbs^2 + t.2.2.natAbs^2 = p^2 := by
    exact_mod_cast (show (t.1.natAbs : ℤ)^2 + (t.2.1.natAbs : ℤ)^2 + (t.2.2.natAbs : ℤ)^2 = (p:ℤ)^2 by simpa [Int.natCast_natAbs, sq_abs] using ht)
  obtain ⟨u,hu,hus⟩ := sort_mem (Int.natAbs_pos.mpr ha) (Int.natAbs_pos.mpr hb) (Int.natAbs_pos.mpr hc) ht'
  exact mem_biUnion.mpr ⟨u,hu,mem_biUnion.mpr ⟨_,hus,mem_product.mpr
    ⟨signed_mem _, mem_product.mpr ⟨signed_mem _, signed_mem _⟩⟩⟩⟩

private def circle (p : ℕ) := ((box p) ×ˢ (box p)).filter fun z => z.1^2+z.2^2 = (p:ℤ)
private lemma circle_mem {p : ℕ} {x y : ℤ} (h : x^2+y^2 = (p:ℤ)) : (x,y) ∈ circle p :=
  mem_filter.mpr ⟨mem_product.mpr ⟨mem_box (by nlinarith [sq_nonneg y]),mem_box (by nlinarith [sq_nonneg x])⟩,h⟩

private lemma circle_card (p : ℕ) : (circle p).card ≤ (2*p.sqrt+1)*2 := by
  calc
    _ ≤ ((box p) ×ˢ (univ : Finset Bool)).card := by
      apply card_le_card_of_injOn (fun z : ℤ × ℤ => (z.1,decide (0 ≤ z.2)))
      · intro z hz
        exact mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hz).1).1,mem_univ _⟩
      · rintro ⟨x,y⟩ h ⟨X,Y⟩ H he
        have h1 := congrArg Prod.fst he
        have h2 := congrArg Prod.snd he
        change x = X at h1
        subst X
        have h3 : (0 ≤ y) ↔ 0 ≤ Y := by simpa using h2
        have h4 := (mem_filter.mp h).2
        have h5 := (mem_filter.mp H).2
        change x^2 + y^2 = _ at h4
        change x^2 + Y^2 = _ at h5
        have hy := sq_eq_sq_iff_eq_or_eq_neg.mp (by omega : y^2 = Y^2)
        have : y = Y := by omega
        simp [this]
    _ = _ := by simp [box_card]

private def placement (j : Fin 6) (z : ℤ × ℤ) : Quad :=
  ![(0,0,z.1,z.2),(0,z.1,0,z.2),(0,z.1,z.2,0),
    (z.1,0,0,z.2),(z.1,0,z.2,0),(z.1,z.2,0,0)] j

private def boundary (p : ℕ) := (univ ×ˢ circle p).image (fun z => placement z.1 z.2)
private lemma boundary_card (p : ℕ) : (boundary p).card ≤ 12*(2*p.sqrt+1) := by
  calc
    _ ≤ ((univ : Finset (Fin 6)) ×ˢ circle p).card := card_image_le
    _ ≤ _ := by
      simp only [card_product, card_univ, Fintype.card_fin]
      linarith [circle_card p]

def twoZero (q : Quad) :=
    (q.1=0 ∧ q.2.1=0) ∨ (q.1=0 ∧ q.2.2.1=0) ∨ (q.1=0 ∧ q.2.2.2=0) ∨
    (q.2.1=0 ∧ q.2.2.1=0) ∨ (q.2.1=0 ∧ q.2.2.2=0) ∨ (q.2.2.1=0 ∧ q.2.2.2=0)

private lemma boundary_mem (p : ℕ) (q : Quad) (hn : norm q = p) (hz : twoZero q) : q ∈ boundary p := by
  rcases q with ⟨x,y,z,w⟩
  change x^2+y^2+z^2+w^2 = _ at hn
  change (x=0 ∧ y=0) ∨ (x=0 ∧ z=0) ∨ (x=0 ∧ w=0) ∨
    (y=0 ∧ z=0) ∨ (y=0 ∧ w=0) ∨ (z=0 ∧ w=0) at hz
  rcases hz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals apply mem_image.mpr
  · exact ⟨(0,z,w),mem_product.mpr ⟨mem_univ _,circle_mem (by simpa using hn)⟩,rfl⟩
  · exact ⟨(1,y,w),mem_product.mpr ⟨mem_univ _,circle_mem (by simpa using hn)⟩,rfl⟩
  · exact ⟨(2,y,z),mem_product.mpr ⟨mem_univ _,circle_mem (by simpa using hn)⟩,rfl⟩
  · exact ⟨(3,x,w),mem_product.mpr ⟨mem_univ _,circle_mem (by simpa using hn)⟩,rfl⟩
  · exact ⟨(4,x,z),mem_product.mpr ⟨mem_univ _,circle_mem (by simpa using hn)⟩,rfl⟩
  · exact ⟨(5,x,y),mem_product.mpr ⟨mem_univ _,circle_mem (by simpa using hn)⟩,rfl⟩

private def sphere (p : ℕ) :=
  ((box p) ×ˢ (box p) ×ˢ (box p) ×ˢ (box p)).filter (fun q => norm q = p)

private lemma sphere_mem (p : ℕ) (q : Quad) : q ∈ sphere p ↔ norm q = p := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  unfold norm at h
  have a := sq_nonneg q.1
  have b := sq_nonneg q.2.1
  have c := sq_nonneg q.2.2.1
  have d := sq_nonneg q.2.2.2
  exact mem_product.mpr ⟨mem_box (by linarith),mem_product.mpr ⟨mem_box (by linarith),
    mem_product.mpr ⟨mem_box (by linarith),mem_box (by linarith)⟩⟩⟩

theorem upper (p : ℕ) (ho : Odd p) (hr : (reps (p^2)).card ≤ 1)
    (hd : ∀ q : Quad, norm q = p → ((hopf q).2.1 = 0 ∨ (hopf q).2.2 = 0) → twoZero q)
    (hf : ∀ (s : Finset Quad) (t : Triple), (∀ q ∈ s, norm q = p) →
        (∀ q ∈ s, hopf q = t) → t.2.1 ≠ 0 → s.card ≤ 4) :
    Nat.card {q : ℤ × ℤ × ℤ × ℤ // q.1^2+q.2.1^2+q.2.2.1^2+q.2.2.2^2 = (p:ℤ)} ≤
      192 + 12*(2*p.sqrt+1) := by
  classical
  let s := sphere p
  let g := s.filter fun q => (hopf q).2.1 ≠ 0 ∧ (hopf q).2.2 ≠ 0
  let targets := (reps (p^2)).biUnion cover
  have ht : targets.card ≤ 48 := calc
    _ ≤ ∑ t ∈ reps (p^2), (cover t).card := card_biUnion_le
    _ ≤ ∑ _t ∈ reps (p^2), 48 := sum_le_sum fun i _ => cover_card i
    _ ≤ _ := by simpa using Nat.mul_le_mul_right 48 hr
  have hg : g.card ≤ targets.card*4 := by
    by_contra! h
    have hm (q : Quad) (hq : q ∈ g) : hopf q ∈ targets := by
      obtain ⟨h1,h2,h3⟩ := mem_filter.mp hq
      exact good_cover p q ((sphere_mem p q).mp h1) ho h2 h3
    obtain ⟨t,_,hk⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hm h
    let f := g.filter fun q => hopf q = t
    change 4 < f.card at hk
    have hfn q (hq : q ∈ f) : norm q = p := (sphere_mem p q).mp (mem_filter.mp (mem_filter.mp hq).1).1
    have hfe q (hq : q ∈ f) : hopf q = t := (mem_filter.mp hq).2
    obtain ⟨q,hq⟩ := (Finset.card_pos.mp (show 0 < f.card by omega))
    have hnon := (mem_filter.mp (mem_filter.mp hq).1).2.1
    rw [hfe q hq] at hnon
    exact hk.not_ge (hf f t hfn hfe hnon)
  have hall : s ⊆ g ∪ boundary p := by
    intro q hq
    have hn := (sphere_mem p q).mp hq
    by_cases h0 : (hopf q).2.1 = 0 ∨ (hopf q).2.2 = 0
    · exact mem_union_right _ (boundary_mem p q hn (hd q hn h0))
    · exact mem_union_left _ (mem_filter.mpr ⟨hq,not_or.mp h0⟩)
  have eqv : {q : Quad // norm q = p} ≃ ↥s :=
    Equiv.subtypeEquivRight fun q => (sphere_mem p q).symm
  change Nat.card {q : Quad // norm q = p} ≤ _
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe]
  have ha := (card_le_card hall).trans (card_union_le _ _)
  have hb := boundary_card p
  omega

end
end SphereProjection

namespace SphereArithmetic

theorem large (p : ℕ) (h : 4096 ≤ p) :
    192 + 12*(2*p.sqrt+1) < p-4 := by
  have hs : 64 ≤ p.sqrt := (Nat.le_sqrt).2 (by omega)
  have hn := Nat.sqrt_le p
  have hh : 0 ≤ (p.sqrt : ℤ) - 64 := by omega
  have hx : 0 ≤ ((p.sqrt : ℤ) -64) * ((p.sqrt : ℤ) +40) :=
    mul_nonneg hh (by positivity)
  have hc : (p.sqrt : ℤ) * p.sqrt ≤ p := by exact_mod_cast hn
  have hv : 192 + 12 * (2*(p.sqrt : ℤ)+1)+4 < p := by nlinarith
  omega

end SphereArithmetic

namespace OMA.S_oeis_a152829

abbrev SphereTriple := ℕ × ℕ × ℕ

def ValidTriple (k : ℕ) (t : SphereTriple) : Prop :=
  0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1^2 + t.2.1^2 + t.2.2^2 = k^2

instance (k : ℕ) (t : SphereTriple) : Decidable (ValidTriple k t) := by
  unfold ValidTriple
  infer_instance

private def sphereTriples (k : ℕ) : Finset SphereTriple :=
  ((Finset.Icc 1 k ×ˢ Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter
    (fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = k^2))

private theorem valid_bound {k a b c : ℕ} (h : a^2+b^2+c^2=k^2) : c ≤ k := by
  by_contra! h'
  nlinarith [Nat.mul_self_lt_mul_self h']

private theorem mem_sphere {k : ℕ} {t : SphereTriple} : t ∈ sphereTriples k ↔ ValidTriple k t := by
  rcases t with ⟨a,b,c⟩
  simp only [sphereTriples, ValidTriple, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h,_⟩,_⟩,h₁,h₂,h₃⟩
    exact ⟨h,h₁,h₂,h₃⟩
  · rintro ⟨ha,h₁,h₂,h₃⟩
    have := valid_bound h₃
    exact ⟨⟨⟨ha,by omega⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩,h₁,h₂,h₃⟩

theorem sphere_r_card (k : ℕ) : r (k^2) = (sphereTriples k).card := by
  unfold r
  congr 1
  ext ⟨a,b,c⟩
  rw [mem_sphere]
  simp only [ValidTriple, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h,_⟩,_⟩,h₁,h₂,h₃⟩
    exact ⟨h,h₁,h₂,h₃⟩
  · rintro ⟨ha,h₁,h₂,h₃⟩
    have := valid_bound h₃
    have : k ≤ k^2 := Nat.le_self_pow (by decide) _
    exact ⟨⟨⟨ha,by omega⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩,h₁,h₂,h₃⟩

private def scaleTriple (d : ℕ) (t : SphereTriple) : SphereTriple := (d*t.1,d*t.2.1,d*t.2.2)

private theorem valid_scale {d k : ℕ} (hd : 0 < d) {t : SphereTriple} (h : ValidTriple k t) :
    ValidTriple (d*k) (scaleTriple d t) := by
  obtain ⟨ha,hb,hc,h⟩ := h
  refine ⟨Nat.mul_pos hd ha,Nat.mul_le_mul_left _ hb,Nat.mul_le_mul_left _ hc,?_⟩
  change (d*t.1)^2+(d*t.2.1)^2+(d*t.2.2)^2=(d*k)^2
  simp only [mul_pow, ← Nat.mul_add, h]

private theorem scale_injective {d : ℕ} (hd : 0 < d) : Function.Injective (scaleTriple d) := by
  rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
  simpa [scaleTriple, hd.ne'] using h

theorem sphere_r_mul {d k : ℕ} (hd : 0 < d) : r (k^2) ≤ r ((d*k)^2) := by
  rw [sphere_r_card, sphere_r_card]
  exact Finset.card_le_card_of_injOn (scaleTriple d)
    (fun _ h => mem_sphere.mpr (valid_scale hd (mem_sphere.mp h))) (scale_injective hd).injOn

private theorem sq_mod (n : ℕ) : n^2 % 4 = n%2 := by
  rw [Nat.pow_mod]
  have h4 := Nat.mod_lt n (by decide : 0 < 4)
  interval_cases h : n%4 <;> norm_num <;> omega

private theorem all_even {k a b c : ℕ} (h : a^2 + b^2 + c^2 = (2*k)^2) :
    a%2=0 ∧ b%2=0 ∧ c%2=0 := by
  have hm := congrArg (· %4) h
  have hx : (2*k)^2%4=0 := by rw [mul_pow]; exact Nat.mul_mod_right _ _
  rw [hx, Nat.add_mod, Nat.add_mod (a^2), sq_mod, sq_mod, sq_mod] at hm
  omega

theorem sphere_r_double (k : ℕ) : r ((2*k)^2) = r (k^2) := by
  rw [sphere_r_card, sphere_r_card]
  symm
  apply Finset.card_bij (fun t _ => scaleTriple 2 t)
  · exact fun _ h => mem_sphere.mpr (valid_scale (by decide) (mem_sphere.mp h))
  · exact fun _ _ _ _ h => scale_injective (by decide) h
  · rintro ⟨a,b,c⟩ h
    obtain ⟨ha,hb,hc,he⟩ := mem_sphere.mp h
    obtain ⟨ea,eb,ec⟩ := all_even he
    change a%2=0 at ea
    change b%2=0 at eb
    change c%2=0 at ec
    change 0<a at ha
    change a≤b at hb
    change b≤c at hc
    change a^2+b^2+c^2=(2*k)^2 at he
    have h₁ : 2*(a/2)=a := by omega
    have h₂ : 2*(b/2)=b := by omega
    have h₃ : 2*(c/2)=c := by omega
    refine ⟨(a/2,b/2,c/2),mem_sphere.mpr ⟨by change 0<a/2; omega,by change a/2≤b/2; omega,
      by change b/2≤c/2; omega,?_⟩,?_⟩
    · change (a/2)^2+(b/2)^2+(c/2)^2=k^2
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
      calc
        _ = (2*(a/2))^2+(2*(b/2))^2+(2*(c/2))^2 := by ring
        _ = (2*k)^2 := by rwa [h₁,h₂,h₃]
        _ = _ := by ring
    · simp only [scaleTriple, h₁,h₂,h₃]

theorem two_witness {k : ℕ} (u v : SphereTriple) (hu : ValidTriple k u)
    (hv : ValidTriple k v) (hne : u ≠ v) : 2 ≤ r (k^2) := by
  rw [sphere_r_card]
  exact Finset.one_lt_card.mpr ⟨u,mem_sphere.mpr hu,v,mem_sphere.mpr hv,hne⟩

private def exception (p : ℕ) := p=3 ∨ p=5 ∨ p=7 ∨ p=13

private theorem two_exception {p q : ℕ} (hp : exception p) (hq : exception q) : 2 ≤ r ((p*q)^2) := by
  rcases hp with rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl <;> first
    | exact two_witness (1,4,8) (3,6,6) (by decide) (by decide) (by decide)
    | exact two_witness (2,5,14) (2,10,11) (by decide) (by decide) (by decide)
    | exact two_witness (4,5,20) (4,8,19) (by decide) (by decide) (by decide)
    | exact two_witness (2,19,34) (2,26,29) (by decide) (by decide) (by decide)
    | exact two_witness (9,12,20) (12,15,16) (by decide) (by decide) (by decide)
    | exact two_witness (1,18,30) (6,10,33) (by decide) (by decide) (by decide)
    | exact two_witness (7,24,60) (15,20,60) (by decide) (by decide) (by decide)
    | exact two_witness (4,9,48) (4,33,36) (by decide) (by decide) (by decide)
    | exact two_witness (6,18,89) (6,26,87) (by decide) (by decide) (by decide)
    | exact two_witness (9,16,168) (9,88,144) (by decide) (by decide) (by decide)

private theorem base_counts :
    r (0^2)=0 ∧ r (1^2)=0 ∧ r (3^2)=1 ∧ r (5^2)=0 ∧ r (7^2)=1 ∧ r (13^2)=1 := by
  simp only [sphere_r_card]
  decide +kernel

theorem sphere_r_dvd {a b : ℕ} (hb : b ≠ 0) (hd : a ∣ b) : r (a^2) ≤ r (b^2) := by
  obtain ⟨d,rfl⟩ := hd
  have hd : 0 < d := by
    by_contra! h
    have : d = 0 := by omega
    simp [this] at hb
  simpa only [Nat.mul_comm d a] using (sphere_r_mul (k:=a) hd)

def PrimeSphereBound : Prop := ∀ p : ℕ, p.Prime → Odd p → p ≠ 3 → p ≠ 5 → p ≠ 7 →
    p ≠ 13 → 2 ≤ r (p^2)

theorem sphere_odd_classification (H : PrimeSphereBound) {k : ℕ} (ho : Odd k) :
    r (k^2)=1 ↔ k=3 ∨ k=7 ∨ k=13 := by
  obtain ⟨_,h1,h3,h5,h7,h13⟩ := base_counts
  refine ⟨fun hk => ?_,fun h => h.elim (fun he => he ▸ h3)
    (fun h' => h'.elim (fun he => he ▸ h7) (fun he => he ▸ h13))⟩
  have hn : k ≠ 0 := by rintro rfl; simp at ho
  have hal (p : ℕ) (hp : p.Prime) (hpk : p ∣ k) : exception p := by
    by_contra hx
    simp only [exception, not_or] at hx
    have hp2 := H p hp (ho.of_dvd_nat hpk) hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
    have := sphere_r_dvd hn hpk
    omega
  have hk1 : k ≠ 1 := by rintro rfl; omega
  obtain ⟨p,hp,hpk⟩ := Nat.exists_prime_and_dvd hk1
  have he := hal p hp hpk
  obtain ⟨d,hd⟩ := hpk
  by_cases h1d : d = 1
  · have hkp : k = p := by simpa only [h1d,mul_one] using hd
    rw [hkp] at hk ⊢
    rcases he with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact False.elim (by omega)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd h1d
    have hqk : q ∣ k := hd ▸ dvd_mul_of_dvd_right hqd p
    have hpair := two_exception he (hal q hq hqk)
    have hh : p*q ∣ k := hd ▸ mul_dvd_mul_left p hqd
    have := sphere_r_dvd hn hh
    omega

private theorem two_power_cancel (d e : ℕ) : r ((d*2^e)^2) = r (d^2) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [show d * 2^(e+1) = 2*(d*2^e) by rw [pow_succ]; ring, sphere_r_double, ih]

private theorem family_eq (k : ℕ) :
    (∃ d e : ℕ, (d=3 ∨ d=7 ∨ d=13) ∧ k=d*2^e) ↔
      (k=3 ∨ k=6 ∨ k=7) ∨ ∃ c j : ℕ, (c=12 ∨ c=13 ∨ c=14) ∧ k=c*2^j := by
  constructor
  · rintro ⟨d,e,hd,rfl⟩
    rcases hd with rfl|rfl|rfl
    · rcases e with _ | _ | e
      · exact Or.inl (Or.inl (by decide))
      · exact Or.inl (Or.inr (Or.inl (by decide)))
      · exact Or.inr ⟨12,e,Or.inl rfl,by rw [pow_succ,pow_succ]; ring⟩
    · rcases e with _ | e
      · exact Or.inl (Or.inr (Or.inr (by decide)))
      · exact Or.inr ⟨14,e,Or.inr (Or.inr rfl),by rw [pow_succ]; ring⟩
    · exact Or.inr ⟨13,e,Or.inr (Or.inl rfl),rfl⟩
  · rintro (h|⟨c,j,hc,rfl⟩)
    · rcases h with rfl|rfl|rfl
      · exact ⟨3,0,Or.inl rfl,by decide⟩
      · exact ⟨3,1,Or.inl rfl,by decide⟩
      · exact ⟨7,0,Or.inr (Or.inl rfl),by decide⟩
    · rcases hc with rfl|rfl|rfl
      · exact ⟨3,j+2,Or.inl rfl,by rw [pow_add]; ring⟩
      · exact ⟨13,j,Or.inr (Or.inr rfl),rfl⟩
      · exact ⟨7,j+1,Or.inr (Or.inl rfl),by rw [pow_add]; ring⟩

theorem sphere_classification (H : PrimeSphereBound) :
    {k : ℕ | r (k ^ 2) = 1 ∧ Odd k} = {3, 7, 13} ∧
    {k : ℕ | r (k ^ 2) = 1} =
      {3, 6, 7} ∪ {k : ℕ | ∃ c j : ℕ, (c = 12 ∨ c = 13 ∨ c = 14) ∧ k = c * 2 ^ j} := by
  constructor
  · ext k
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · exact fun ⟨hk,ho⟩ => (sphere_odd_classification H ho).mp hk
    · intro h
      have ho : Odd k := by rcases h with rfl|rfl|rfl <;> decide
      exact ⟨(sphere_odd_classification H ho).mpr h, ho⟩
  · ext k
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    rw [← family_eq]
    constructor
    · intro hk
      have hn : k ≠ 0 := by rintro rfl; have := base_counts.1; omega
      obtain ⟨e,d,ho,he⟩ := Nat.exists_eq_two_pow_mul_odd hn
      rw [mul_comm] at he
      rw [he, two_power_cancel] at hk
      exact ⟨d,e,(sphere_odd_classification H ho).mp hk,he⟩
    · rintro ⟨d,e,hd,rfl⟩
      rw [two_power_cancel]
      have ho : Odd d := by rcases hd with rfl|rfl|rfl <;> decide
      exact (sphere_odd_classification H ho).mpr hd

end OMA.S_oeis_a152829

namespace OMA.S_oeis_a152829

private abbrev CertTriple := ℕ × ℕ × ℕ

private def certTriple (code : ℕ) : CertTriple :=
  (code % 8192, code / 8192 % 8192, code / 67108864 % 8192)

private def certValid (k : ℕ) (t : CertTriple) : Prop :=
  0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1^2 + t.2.1^2 + t.2.2^2 = k^2

private instance (k : ℕ) (t : CertTriple) : Decidable (certValid k t) := by
  unfold certValid
  infer_instance

private def certPair (k code : ℕ) : Bool :=
  let x := certTriple code
  let y := certTriple (code / 549755813888)
  decide (certValid k x ∧ certValid k y ∧ x ≠ y)

private def certBlock (k : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, w => certPair k w && certBlock (k+2) n (w / 302231454903657293676544)

private def certAll (k : ℕ) : List ℕ → Bool
  | [] => true
  | w::ws => certBlock k 32 w && certAll (k+64) ws

private def certWords : List ℕ := [
  206457949845840549930940018886882467305420289106372759867676970956798880897287673480645332260558149216679241560985904047733039713438887849384817136297059853307591502059395638370011490984100392015183238959860037384297884824882711886520048726783303868005948428931612055870448201249657367959459114205562146225221196162445644801323036686058923700407664823397057009670573639198086276729392955937890106304517302975641025596591411301099432351352939095470313973531280078523593567975231688040116499969079353585398350405999159003905248214142503066483992393169935084588899975147176181571558189554877532476151338687421909592456385831569962328069843339156472408974615831399228358139144056394749820053598292724508484427260644667950588668410920878757251696207896578,
  389971227094938170772810495215751902080274332137886903825397069907757889868146468341145581013426157067563706587975803585870607134680221806520743357853638584592839108209223084304556880204754062449497921257345811103299370077651127275886679307748257076679393989143517289703014062589263533085085652345323810196256914661643068138749221690433281203763998771365932407806576976703423127252216603430964167520086713021693694774027761657499790699623107644776756246903588299849749393608482761190494016371885357514701796320051402233873674878232217811081349162292599159111887552879387471356609214889671231686439546842954463730130796597834499466584243493413629052789177894549583953524980354960591670880146513378572251784295288139813758974725779959444605280249274374,
  573480655138403298139488475222571138249374468929535107174399462965187399349953859194408683849995587194487712734086049956556631454692678310044998106404456421419780016021091513979525603899391451792143490248893192332405142255435361806965378682658296289123758887654201834593197351748800635220549422210130383936675226052327516053637138290312604715475160224352778184938959525050567033195615231611190334973906878462657584144845339066800853290326735414222957335469257663886055843762623307780306444485321928424239942668353750560132583028183487235480446900635073320901549678615615046780579052618837211458403941914706639964587311153150890349631217495244590273249838323295553896234406934427533467659018645000566149877192270794173850108921695883791105641891012614,
  756994632079911310559509844072657769232244292205479517430949900918862348379881460131511198894477827791375091511126029724399040958034180549572387681903842610295758295782927274707981204269923090286110962411155607252593966558161430432239189192711282573407680051541901111739266512053455869915223236555099416924532948985044097702725006443915995595692988692427268366418207227761435148648023226429311028587467083157715241347043838237920671931628955386796428981260919946099760919495294691454508183273953002743451819478734225150854002478563042492999896344334525670077137315742510089285771522814849148785732078234201261301536489361829749819837307888357610401409371810337852323279599477245668935887952057163302214809253253523144295151804433162497782635731099660,
  946233839904625748871527807157662981030517384437651847625683917580987460970003378536342295692241438058379418458312862209563484298213819831675732358505674589394051746669565216634477646773159629015160871313926647855967779480510101490706426965839150781538245857193331682664749349735247455545165179234654118782096676297998957532179599435180903748060217474422315432859806273528350090040329901793149505027993925093450052236426347690428789485611474073467176675322929740619604735341815274835545212656203547531295614181814759514221297370021062351792875486914483438814103515247593063589002863659331958973480813681746870965274398776412562148138858799014869430270053840195653834915883305343213558166381928739170452931596132465744982173600637617720264637724925962,
  1135476196473460849192339379748728176298203471582613157220595230120265256369655597393758421724567220961585352900589984890078192143590580112256291128970595014212417466246484580068398106867854420843300069115915204744358388327056926920067247515184911695371516724176740304624257929780691397019124210811333715277433318620947244035749036320827666049406134345608638404140890154310216601784117941474550801719388926814377030168119328165385475015637341854256151101355580720938158102452924822056401995390928158671726625969463070672540415349610436982304535437687938878770744041601898693146020538975889727023171785627916625784840984958410467173276815808981404950349995746542092557245723343063617368059733422376342538028814405354958997434015046555986228353243103262,
  1284602043367953965925315831766737795036674192110277333934180027428440335955373504931680350703482670604504397509451908054913943897873431678107087346191907464242081680970694813885070428059443784999346871911584203806038753636061210820999449313921663301454513373808216797259063498903513871573283969424858650479199877150808402044573129350670498200479979964308564822722355948928498891169461947782023500360888594812001476929680766233865212176218868876197964512343658444639509506625191047790985500139795781665698870033162180913886188086168059656056714383248847093816535901557989815342346126510288905660979377469444882715494875333850110889855638817064695899068378557016939450691251824166781424390252155576567604228975083308150943079355011093204189145773326347,
  1496770520856926786858857233553309060658806012601532436053637533908505494698173534713659780416386060672141583154393286487130834904929042329477816116345041351096149166348467790606239222577256126842492651424256207956829811602580869176799857237144420566320463301945877519316901492758830413841281678420380755966181389262424494383547614398131461890002720701952103399025985753924673348544729273123258893393858581051623292242990334896943289306769906685506433394163480849661300355002105550897335250665876596270805040430343331390658003364494696559501255530463561313378816402632763375780318138089519347670568699363330685930000791042119872916870123859388237381432763220219749387223367114070643314121243745824427568732218344661049125425360632578518829879815028741,
  1665954098524234566487690829460643564499547565092696422019048555260452361335119135838830807089680412732753387534413662045840770873772271352268473445504952782340519522738097603474996848555216452261219872623446149833029200680737833566408366015571357514789913812828882955223027613125298045232833449716016930536341952559942691430746622334805020625838534980749216701051929700626172150398815544812552998995464739587415015285651829501571909874721782555861055878603970021024594790737153555883208140846318078493890162932662642718251428098586813397513248279472026299039707497046978567483538590386227674322810222439496883246662074850830977004562929277234816009137756543774601657798523940179201390461818442057998988411283780124040575450031428750576150241444323346,
  1869515305468581856809499982472559733731741581097254216302981489429348787075588417662577169759762696742966648363256134214726361561824338994195323474216913621020793970848651041625012637525839170872975580866730889067512471975022590187249182687072733225453009884981471549607483490163696338142165340112806611870296993516646341134456959626014700082357298029021463475241200573109601648883455493813183917757279241103550939567813483167897798183169974885055755654799472365344763510181560937412459659478699905476846081333257540252204726026625240587031252218482643931273483184683281573170495033997840349435518834308886750376422831163567141324118887416538692420990437789862404919130146327108939981083664888015766816796612533557887762393844645841878533047629135877,
  2047303002372828995458741261567227970067043102783024090452358536372638773965477192869852989966665242249376961512298998587256335844497938796869331226651871372418843794474174934247700674952450550902891428597782978498597967402481347857809564221291787085168837259173697424639424849320439581533706393252355253852840467176615620495352307925792180835330202774519768115499962786330300129449330674202656256463928509665803058982294183840648064569091709478103579728473899447009288196276295026831506866192475569892486852594255809475204501473922913074828964538351352321807959507839259966121083459441314450333404034354623751899572249831002901247918558924099517990303983872975523623882189396798258148523713280453504737286495195589982150333904346415577712645556977682,
  2225081250481091334344512370761586534726661360642410751583977699753684531032784501044867133736724359169959129399547667862649411463604432049100933820963603841221013210346561429955712844189442718601967223556160445138448615618057344074723409120893320549201217105491859774179554967161591557987856253886340156885041152806327350253092501192537404940858704206295499515907333277693050195733412659053446964852444931703405301426253072339911231357989966325240177573369695399782195668731227606845316141956206630997750212107585866872357931167852885699212103028061180174599081763184359140601433185139725797052692729950899583318163058352641150466635786146550748456600376762162005849823746616224149894991817834916713108512177405689004659799841896731944990147273703445,
  2408595227166259997046517689085154368196438968340225774010057612052546371144589827971093766773166571842157688452430548655321473852838076731150472072288925127274947796948639224301517017168963850119064487577655651924863576813612603159810789665297911590293468882525564560950065130854435691098692808485652209706947593065383580168070103038615788438496668821897303317903637668293000741849063676845547620740578159994709411359495633660008892587157226084856849610023037460947737740214790050101773113311557006371847109410555770972617214566961235430115498361759532797142988720375002517032562129329654031167654498235163383820543092016820157967345118529640476134170185818405068451471258190055790741576427418567562213583623685431627629062356544158315515858859114507,
  2592107453979460485409956407659590035946850390887977942420001197568705863738330049696838102306471741278897439987762211364190364709248024592348546576682948289790119933458824607971364577731595590591488336262355694959252996235663254652357566928488977689724918647553508432157916009396864549418381856935126802990887900325138779191204739850140251697489021629019526577417703512966010520825905788758813310949796646769623244829333739179429009368561902357268495738504443530161448438045839071511971593486058548289905826130691082735231271508900584482479654571599566146561360259940394715515053124685110590348547146724780841001034903870550927240746315034783622162460047793340979454190055491068659105698210546620705290112234410049518277734695194887148402308471365650,
  2787067691029173290501798866887107420867168703007354816134402549584587591098372472377832577718726094295501849924364898698505522024595660870957437750289982596612112972093497562977323192670398867671227711385705409093568898519123111793001451542712316771505469656843030431357417388165125213343193406722623496761999070875024613219186804307768160830658504521905435791784936291604873684331958472709995531242392620239936690146788131079814419041421989096244274833865170549102344684989603820295338962742395739545185649843133166596756490905792545814215029185719782506055907456719043097596171127713460576049965981031122453316818972589729732688578742991577418616223514084518724793736474046046393527681272180240824060646748594873945690064833405599291429795754688566,
  2959125959066543820621195938432626800759130648894437730374701157734502185490271849641822126796980173497667668610524141154155327915771164832295418711428864836885992852673713922303622817799282857862911646447914189843125399679109205671954722094269048318323556686009284605558664337284224258794211380020572588021764696390072163891205886396831959255599285306779749660460488343605679207586228099981795109559049001785817614331666921118997966670973263507813984597483725192608562616970414776524145082225840849490076430110769564468506426993728574225198380169064254649122555511582053166896896649248763549618193486001963393326933870770458366044387975648259977881437520309364664293957853370279771935480818020451091655436846201033621297491957881399164650629737308170,
  3142641334794771775414547637829933586561237458825956634152838209204967200592667238465805170681088042901940878730994540438754122926703034351035293391770967006344621883891031037243493526670508928788124586187406341805658815499839664689562737423594190877739410602591914067762134297708539655472497231242341089267041355913900677216932016132406748022264761515492710329978631327326447337125301626842044146763254667141879146560384988720258902600147242746910703911494673740573751367463652773398584817569848007201692789660320622960631749290605469067178294081351170639471830448380603215042785455934567758727327030269884129964569821057811201347844680172095260036083317664210773027225133449911013255362286832570148607841771269688033257095820835047920273611285020686,
  3337598072442340999033505608328770580185852256376435848530486557514472056807102840215422614696800862734823808313937900401609443614651028518725628518708863983983086266392859387507839321569401771557798223675721084453328615037676415301245194566083922213933898497089772282206127492471670502792267510422328919816344079212234574428025993842159879501654608267834416321157462071119483451020543245149859195535159363979893465568013455544618063949436654562469807569565203958573741167460162948417055591524423419447789551272033352623125915897464552053387467894746674753404383277522948514942058248226071070988438507242694951296541493983655253817225729239772668950183360521259527095858798144427678183811130984179089732127410819297745828232560843023054231236262576149,
  3495342388463948799052299426496093463546948284341042595174080419296805454839093934131476080464488761535476952794047333645768525994011268545248241363768665845819365630090676777044146981013553952844202487759870754919058209106913508335919041987497792122467322495262189314930562451297853133030325736021896609538176768025473500460306434366677964613697501287801621524796611853833458225472978866831896065956278891213996729062971885395881130374697438215506882217824676156325778850470059575027084889278817614552814639826566189548133119359173521335381169954335849232916583003106240407978838366275927151333692161296631158627412607828574624362314029308609669194285413340593185242199570957658030574288500417538784389141233350150654904697089585261753076611589431318,
  3693172416925801095177951074065303435683336953156797207909474254074288604394858326448593128068303464769653369855046910431155484645312394766819152940212535770934371786446763106725488687481171681216660282364563033045744611809329186786160848695500517585463746927867251350273863241573274602299819662803624042937168194887471988572251860925572778514895642176855777828078845320971169728505034201634255321772900441617331409832485875241330988721172176162930919681606472445900162068090964701590163460777845150185750384559951027140019015995149735594397512240724530053321776101783976798160165633436228615747336696007633175428012475412116714756896795873556978317723623215825056816970828860503972334667619349166973300700532160028988736450902589263785319702928638018,
  3865229282502028437039489708678804375103506815272160555185712909646940635506672578555617690828510179022251032699491493424040922384361555663809298562876273260948016915326611415125500295251655577429649939485410915815040779490603117808040592201224795993345718921203070271696642315060403314023010934422747525389472473663056010033782718719401128582065655212500101839210714252378666899567720440336318427670134771905694515431928100430842432443587551701918470662771314251728905154035601894899393731486967259373252057019490331897539236025554617793541002616734918170565882052089963832112742710308576933332055491527387382199338911706713777601410076952491306300468656319415464500330460953772931599253986822048176336817231034068425804810091960246520109910088032340,
  4060191971765175195097086606750063509433837905618969301767216679125260578208862460434644357835827431470518102468375393055135411012452963592208637471139739794825532060335948978520543593340604122877773453433219254092730119760938603492476826383871282788013166531071904485348991442088512694704421055034555572209682288094786740376436339654588421778207784533145024771758164670719258329440811182979549652286809532291628686987436341157148899794799706093187710328459580589727647680032943479308220790107760364155472467033343863338006159284938273796061396661566492505764153554005758306298946757518248543607257802290363127809504441976290772882255831510037547287452561665623821994798826645587874724602733392344537618424132052953016048282023875596081211537416183832,
  4243704198492932683284761273298476389063104943650963568040808880853346960446593855473412804211958408919609368324275169694789672437160946000545179130277985180186974604879234670189733321951666094056673287507503103154869483608310015839286528234928398626965288017752227758178559287594581695080621093367144657905890128657007503678447059901126268044800849424323692759914117317989247234768726865166266314652654436384584840903235796804079549403494780595545137945803710085994871434297694545162443579854429861819184072412056150517406781065951261398704869671258156794990593490495736746718625484126946972309175189622324466561179359611103844206523733465581379848509406389530590237565589215632007477193850450776322320872150402654602691137731277697536138946269323270,
  4412896875152710333490080626292544706527785569087974096977926666665679193958594500364853645429892347309900099614842161195037228441092983461674356066164271343599753190260221219663400117995423015484403928927086596294330847737765930822398470504409290664461128676249100877182582669078709623780155580913940743418994131880489930091937715644217820635856507331304068320699942217976024433337316740285065010137816225350440570344251884052204918912964992721882842206558591288366980329534467252890280576959074083047179655573619736853193408554925401467102589947294423723278103730415815025505832930119569079072749209894020711374197952630810789449106146602664542029957222262825682368766411612406100491578890219715909960909894198254935235957436295414762796322221105186,
  4610716754271638625464622887025317795540972505886375992549230968989779408923184139876034842967335556947842007657775125831232277572396864085308732303738626037059602616129045890641470395384693858600679066829692098524820219382539186995829581480567486197816010194334579047219354564415696929580445522474380374590233094004835984035486477166745148186163525742295570779235587514360377398101354891470256690032096749300612567280511517748548911084702192760863353164543741412844733424088720465923912954937717378689910335596746405659916897431272842491046171787567135122133000503850514059134155101434039417292526580556958383492372554568165796009589819712507456209264648841110602399077249697939325898846805185405974450655114358126324155760120881694374235877730418697,
  4794237729162931041500800435508038101859679773946030229295401215684097475333276087422936057619826722888054708238047880514098563015336709622065151235528258377168932714396649671257665061115435765974115929769030499111970801800305908646420859899526423573296393848118443110229684201860640269350282421615777551926008659227802047272940436345770669570696000243133303977369670882056735452008353581218358565784120686465708286300248594679331218892598287779338620933547772912734916384338372915398902174669439051774712634735568385622215035149431736525934634804640662459141244565206780680614586646154505436590007438620651420502692419710587322577649913198158355981510400424877785796972403477586199861458645517632277164806156975502245632191033869581225730693952585755,
  4954837835740880074548514819352075533871779659714623338367412847003439036237495970521674970333646120293411144182331324589685995774387272128855881286074700092295082374358423670699868409482684805038094113024514129161432564583034624452933517376292979762458656733220882821521974318398217372563399690149001344107346547596174677567847126691108887073540599158762128250898411561077809295391975585054404240678014965980429355343939343522121340183661543594289545764571813724649447704691890688825345977181426762900587340601990593747955502711288505085477779567632872086139604204466862781219508463646829936842109242787516840929148654792355989785384258726223742065466910860110405217321678347502791456930820938202472574450229866316633014572667585585231854998850551829,
  5152659466013603556827144706381961548960950486105766836546076551316854387313734859898352809641766392276461976866105493664290837700281385475765177334326921505331645075915186445210106798507608828436284314593961707321216146126079832945274343747219097634072036554718832913575147401931596380985519552660359507783896531828484827357921318094774056380427424648126617857645490890470447543471998862678047740753746880380971333842388939769131219421053795915766025483885804667707428616072209618424585480699536732770202297153139475863676399271294603967907722272272329121617346752397191911949395533550539221367137129368315024724985361835998332557382463641532119857299289973444213034022362088349284963381170324496040516544442198834881028576709856941245510271902375938,
  5356212270154281205860899712174039370048034533556280240748506657354872000060492559729850500425406729298448863364430535461460563195473239174577852672822373809405275128485247013396516641361770350051878906823127788807933753509795361979626854502609435987699389884958248368466500205081626636316230507557763506725335620812838706973867184969376174923702195673647367923939118371924531565593213569716413236371752168367260187875382178866614929195947685377966151525636213191821045240480242830873793242191108699324142724397765932579300426993094129996899037007743093298005382087814502137818144080057114749402870885483552741621202721302684179048290439454449157439331218368742126970553913178284298323133426976292868858247994963950522585752759063003003452798859042858,
  5539720997650781103372937531938614175524859861294243353501228986563413952043142792130353884399803260152011030421291613902113982254786884515171466829033802181923254218044493871257100881413463216662571669938738904694492840068436726943531683221313139041823242278792062033970833319564565056114845749420172231736940861483938159751046941506217556325272977505947323968427751502178085703740061075362417209326077440408626768396835880964778936635617131895553985286008671325001231974758653278958232825318496562765262029708901452867854643923972052595626440438037874858887888060631535821831398312465648656520665498195349060541935685736602670017639372702912830711264897901976493348251750686450555075730482014765845002557663931834162540840849394903416288716837142555,
  5711779617286161946715251420458565856143187229991308923107919591504283859712393929784252066377047967528450858190991551192632636484164214578511517360992324719394370511147690465298673734181499986957007760719613493205782710585520223420625835007678320820829591448777525602576013091447799624785667394437333595898905408023238679708919015372975203098159583776954608740387880564428288577182716369471893998673772795400843097922491914983655588968485480103476696685657596233735296592825946566339305553466469600048730004130223235882456504018440105458060138813281306448730897708514372653127393389923542211203065049595294280071669178318236726493226146591216881556130329872219057021717281468390809054358772182236035385058596206726617356291505410540500554357605384197,
  5906742301593053196697689400785700230750836765534837202213843988954346499575808891758392759725593135611652590376045769412387477893525668662229882490551028913378698484240517460985620025099756171518148272836402095675754961907488853075755140570180332424443744927712568108683841069124024178493517932770632904776835821743163422430106170829827193143676809268623702702582383896624132065239435002710287894614810105681670317893149572968511802269398467058184642521069237919171622832909544700991873829649279407287045712253593000936504676991342255608135864580003331137201742370317373307786243964889846524485533852467658064503913825943038165072015590350150519727578980422497571148903442410726642370494488577103175747531046130711033095780918159592960271592006336522,
  6064496069059675159964172003652119549838299041111976354141152242510058133119190769996634530865987743152511915390443218843698708830000480638587451679440959010543846774912261935028958661322733061330721518267923086772147293923292642766353794140742844901162438490999735478505322594608474087350145488449650444705818218405148927764873937769701746103175863751295395836526494396754862456801442889612728593470126573894366223800795772337158156428564223112632648310815463632005331039353020280856199892041864544903853809488549639441330333493984725005332573847555046590100942012377293888001030995547846195468039649651560994287279323971624104410806234710400289808543195493036227666137149686263806678874761362682578360770936110866538395758407274751649089101046267982,
  6262308948947049303401260231548656212599368959342531240634499448826332894643096446158981232064045781455826237309244786727931137047967927782375461863001100472791596434857731593740412689118389207422588434697611767246690355291849665606927901628278084183051616966704383423860363685258168346647886782298589706930565465606691936402616132292701540079891412738139103478223794619621186156846995855016155621766624023932441618389722084313739206826470897961889721268877372338456405663551544078782136661263325599172401960461234572865204715127188495627348797157737395025095087652273248380767954358584290523052088768192736913614390422718120834315534953297238553767056172294501091847679862349268416889481072947182625518468288531058707277485593003357091559341679878182,
  6457271633168487152445483080421976073496107681424924570808056658077315662827779843544254551761984684772462612374810049511093177635301152802788020631170546638279421672552762807416397397395713400169755795670841640810689168042586472572025337902655968632344019844057429300550992210299159532953212940928480214146074186583050358333190025482580956278992637092102000799564228883194421719434222438077952746870492589775087898931890033910122772395194195772763531976536032277563213542819325618280115116873410668830410309306111977993861619132958036675816325912276925100887776318265427698316274140571643880428328889939942704371254480730210842214258900199836561530243187520024759219427583650142792603342981398573259148533954678937833467384934264185202238115153461253,
  6640783509665467912869606392173159739210478044735328305434621016300039978493877486554031144490867060943154246035690567583794282560836983409351622112354709597441455795328640929162002114874988546057383450315440232252514884817007313291410125932097291506677706930210061886852290578964278082315300866806169189168428633923402391641396321925505150834227128023215981870883597690575689890972851857512311209709431996005884512345305709146415810903715553692779720908432518273773961117973975495130663826686105896219654597903237559875053391887116958636917988114798028791523703620881868340489478269193309933989230905928869788395232366497698309033802090579115657559066062914743974117503981373496759565382371096768137186552175923337458584870266966533676789770380034053,
  6801397269773869655064249425445957703708170944741007507948952021428078693857751875104322308243808250402008477641298854738630465923938744701417664164324248979154387175100988284074876573188759348504797216241665982926876381634969061100177381849315023360082398372201401157670641876046828029152130862827412378941153665931314728177271898348405368608896240080135607941319809254783745385077764502686980749968509385733331653731316660875579965389641432479147891436794538171613020890539748393956791487269220395457528565713821537792791517285528947251170910060840805564411157753761206101519531052060252071808115034172610412480067429276846635076438640128812606832903468045417359604375765100443582543580211559304358014387572045652408499300705778710753554109729038370,
  7002076436629499550918272760357616979854586567974254337415730097870209073113527313731201720819090084369163746486256890118152505868594434523552861366003064775684330888625014143032183291455178985426230996248864199148789884639257799418758803600228437684104280027577398124947754635067262875964375011013203616181014420528481570379971340778052100224206841691954286023447930716829788639122073198609057519676194148344806484233103917797751734243268008526553445318456403251708924200444863167498080724335033511360971923638229182774495596358433604333011943612034988405052706635150830670936443686143069689291887123320383086632340373456531432967368397608158821400171089853711067068818517332308130230421467887686903311848637087939895412659762512441574033224620351490,
  7191310741821794560133578139194322120014301828060724170992673928476771304214427065580645827708960650327003148468624683654936512307199691606199087125460804993831456361529601957719740393234365513651828609384366063114561641926834334657636409772625707717012549326131348803186295806028149862673631255308479850530168113871970331967231175928772641713937081556486943023351642896767089371653794848975682732421661176370832276322853538456161162563476945206514535033236146913313448545799159520437754064037068882571136336204093005660277095497161376155418646843070085474749325537985431529314404224987666378239546441833343354749024336495797136572769769720286599282919073474785574391594692265265921805807200305651929257471979364168476017470569436318806040816137748507,
  7363383010031341378065477900562075401216497003731580085503766911802071575323220758824894470288791912418701844983873932812791986464876262297238690296396342573310927490164930447071121000724027030709347473912530235894269963182623440377169421215002372030025634237035902172776757907051861467511308000853029301373217528239800905463299266175575285638829884472667802803820004557769320569354523884315593565533977336074585586534176724412399491722153839907667013289990176431682248541252257037937204483968716163502202456478859352324198544045432088231326379741115478504691998905832040303496666522277872710609142681927198834736886949374666310283251031947023289748026499981291541673260128606527322160125127053862981957535750410320001841988582010316817211777905901579,
  7538297769257502967294205208849084970193498944411819622578684821251581117650332627514733637810311800317271178464397956629125351232180246977450110108144800886853463055097315976216975888187525336474049033955267263883447581842801202512059643818081635274222622055763058816339441794283392831590428962713145651078015106081585678876999837282731383820469900198016423994921937668770054627166647680499821706075539448628816551292905112087227223870092409393757468444849637638902829199319363174626663049945015956684660904573556842583705816075604529806284231573629674315667209599555882035963321449053095702147931473929574094975348070803678431997262525086104828123752527949532235337167199959716546029139617216698102933495570385272548786481157841739714070367941861406,
  7716092463855101438374635094164160456317393832977545472561007931430761804888952911801232873912302758239562509916632035909629801600738753696918594756459517547326724928143660898448665533049744720164914279415470717028455285272465737256735393459540768316512159621905675308288882353732953407945250053542762199542716066227509290210413371015336526050575153819989542068810356094923301732666933926233695866556693376813699881640326696916695449355224501837562834654519465919268542596650135751869232999400835390661814617498119327034989218380545030531620200507262379815088182421958348327413890468400423789939797807438277947358838315288873082527133677052247981378793360323486012031577479653039364353747306216819125333505755130053497686785437832401791744389002707034,
  7913916540444989952055202809987869546781122844989528756915648195324322883840415616643187350134658362831569501796747135434304647422303333404538100224048033458726642876855622219508730087609724149297129314554501616953959654238576552959987910979223697099155359762308265259370251748387502210362424250898538482637328887926520151484415868990753096056356287794786171932457797849169963568476469117837332080938975881334628116373063651938426649045111563838721739750218894700630365633319795556136742117447937646356601334639970978950285438031317061419333930700377544621401214051783949510110585132417731656675151011374482454199870732965019625658633517085552919423417458259877533284134105309885215119457424146278650663406287634015160529829156703506772417275138744392,
  8103148747072732439494401686054560001534291117906151628118905043623439319792897637104469223231938746151553944085466540011850267245234381749872339595340771972892587272247001291472276454647713604535438814866957476775193322372135388386670696592112267171970959166836154007146718249093702483020869170900723058907735896497089455794804638962235870451381504908207543954000381125863001356087587426670702803558741813447530030775943323246883029789248465162496088512580151143182132250709157156564274933404004353867601672206212906880229922768972282439372810798942243005779368217821922878444083985778397145634066383369457692922938689302964994833207229207887373693648005604569810914347419205450550485042861839493272642193397012015327354675652393027526677088056360981,
  8292372204255107814565383675457003008973197445824868723813068949272509516738121680285210609881787112749528088453243931378226438508670511951525477064452154462935698078815219796700828658447557517822557301985184575168725547209866622495562863826222108879108593296009916568540513683433878574123872402540846733702736359350458520183585585031479783231622980447258064476590432427899535696170164960805240565126227798395703508429753009994474120327698436508716266334847650970607029365361557574123934038345340213101283357287085857674462158417247074995566658337866795486795076598698106098626100481599537021598979370665830278842997391414705423940959575963025684482470302002981503045115329957269925014601212362483112859150952080203822633522293772256867477990538829830,
  8455860652597258127354036433949126153791234031637697415087871573115732815637341578772976302969639875776571284007469812670366451818508145726426292510423956270689449952021819669924680544113996346547270290613475219881188546417447011393234064903251627521309810469221358589809575942964213694296194928361725703033636091289951206146516982709943412037756900349487570850846118937721867634062925656847395854718303702648271369767162878270377264409561302937248559885263431365016619373447043496351242947767505128306217188466171878742680670511892785875130075988290450199669728487911160152917810554302995001762252699144603123650911982564600956443370957088099918685062721323252969050722207376319122497898920382890195368070229416257985264384280738723087832835094298629,
  8647950051217033871181194566195499110027971818777138068830456633807522066913701761495468941999699536580091926076648051065193533700240220622318652955931709146591427545541022341472998323186468953920192099297814820976645230335848765492003465855919460489209287414383334958531626090420552167474670581665696344924574402825736361356175676313696212107318402990824562784852729361954096049625963196351483933364741976097736028185797214020178863544747838775112800819253315958281217829679718403026100326458538712729696486445743705015854546449125968542790784902614185533812501056333629862513656697118633110102119290652368515233602686428530820771058300591884119795509383656776289697775359517480394694514955425538656159531495660255720097681106508512734781620284375061,
  8831465777261460717372866388407047035871934078816961009167679946667668209279397442498750555321485655962755301253730389298281499537901151291006717047953167741208615351280730954965020858357065003655456351260056875808776293674558150781652014093585225770577305630903608097391843706941494134476982058832699702802153509861531574410053674862397831304997263255883017545006027699668362642605503642883208352508521762613401053024396717306218524135143764764346046877699878106467247581594719816356383580392955572534802577135204825898601475915182203862403627098917547066216186281593475150553433400565825880319375920266142927844270755180306602123125592633706860251649237889149331910969625370642330754285514644389360897626121618834748205446296052581796353145237454971,
  9006388585300513588431900486760559407585616381734056478710279635976631999591981875458587450962700503106153481543469451007283742685548215474303500927415692128378184323866600129948126085361310804224536615899977188952912104801398837050329196365896980475022242410391190806600500863347279000803346458130161076450400692270011414966313037214123727697375423615318928232754140353016405637902774815404586608733646781256678922963230811557496773503286826243138909114010976722625300312618473704802409686426101905556712767168097636161732147545309148833797485510828542161092469611890256856339030024631396823382313232346820153690758577992172396279329253309543705895313715841320367795578578155089487604916586326505477062386800499713211194751583195103222533484997722165,
  9209920390122950641013184335255072349776615031365304101781875931377711794012656105268216196919024663771448713832943151454567022194386744354426330929427686625592773783439229476329964743787047539404740169229581380483214581158464241875718136271815728600014038810518341905009463497921726924440892140757019621127012700158644280164189751466149991976906282893349105906088880102764666840667923638627347013871691800957264757326716356902764011159885447612251239068130322861718178901965873028672505222834299359490685726624491404373696123920690471744195236211135063934146564628265050928973778560255420178770071595402513709555243673162549124013936586866288202681865917176081779595680861104829937509967863584785569079444916809681077089684687724038033519692487417882,
  9367688857966942140985960969269935553207822783096803043801882252863452964927891429785321475821570109193516022237625650015086256279804332387646966964576590799240526738301237622571803378532934436399840315616343977023482809681665830208966474091676376832870861854051368483542336667110976586456696016022388489206101349734797470450594109104805766719205609491548749573904423301236388812552682076359326510135108345259577312318787894362996198597823754683749802556427939640294636445129201554881805850391100135683289996239853887100160936972043555638222966126964439925521809355679421691799401295309658824503834827610154241603903153735254982604965243638359806397431304195889951942704989983848638052804028463398934503281453290988368996612768227701873107124444610581,
  9528289316057432459080018897919192604281212543783893058292355540555393036207022297397521129716811890199332511168450210436696076890266467192255446132129674025981732417995243441429104889198154273936064814258265190697969105723916720282222773841225470686018668395151192251334243543974868414248175089665371834159738589728983952161027451448868935320229044855156707606013456755092512662740314603113325076086961495947223510242542680090377920774515822210362653210937097378253601964277024647820382658335291926997957641059917916622079090637696695273804525307761206760506195328291372063434416480601591490045195036389603852075716167598246355832657372759865409023588607235583685224685747230529856780841838566104317180226016744260443867349626778589516508247616602162,
  9749021310968009413008560213945761877070397802158391888700109536926942125596035258735672087813829048147553864745614879513465195956388120732014062676750518731633874922989652579419351481082397054071130587787368948526598169311206719129791251624894302488725491534833011681535024388139950083516321423007516946433665767896880591657018494687339130507288813692532359979427053774487470590343135465304124466252356066299677212125854377612385848042371394275149905020017783593586261734961657227996585003438597951357037420287852244012219331568816457308587863494419512557422941504347780457246808437397983046650486201571392773241221958346670894960698559261484197528647592614396766118282795355289619088480100488854030045768668941718652627538604834011440656371202408470,
  9921073982149546853592153781620250022127522459694541806816614558275262506552582084517474115832020970610747142521026928666313428132598640991973882864699651714371427604415081138515431730984176072213645909055055037139822061677451127211380549565308659861836880551172008807725938802156712260790065690711016569191944773457854555595998953081438167836077409702785713308789788626972468941795661999096617726647467298444973704705489723888734130937719804313241471589382039428964223604453432789231982558418794189895922016896078552024190891033969196172903172602818352210427533424464856905709623238274099869092869127361036643905757499884920520444773159415293583160390228655400801292687070180641056654495860905360163371533126856011429305582990645889609196884428701723,
  10127469975717469537638355371244913827689644596835533863801952952258498057241452723580929833917305909085365843153338360037248622335360497310613193639550048838407307078064754362075656055461972917854031408029548941095409514683662123760872323447373330806794653863568492396250508754987293523711693663975585202150001858389751929761995525315874021168284077889053419998739629098516179489190499351682057118021568279074902050132087567695716025293685706001036160667836430183346200159211357793157588899122097964652615810896700007206001019713022063141768517101115286866126346653359114710147726813569134434422125489893474684332894879477407394192792989668042911797079674341528735583127146670630447788364532279539226239186142285762097189685907112369063569308704178185,
  10290958426110501418811745359878818134602069533022136852355488963478934090320941682591079826137871934445602988851707629146672872827339118416271184225302895807158300168163274905076237162585144678139806676478931111069279866750853017303319273588471562626881356173138503711198666897466068064682455294365452630999809703269622850941976620953938525606912202942377114183669912520599929056647955692479381917606401206996167381186777719072940963456133682156969586858097338433064661932012479666575788661882588026436973416177879126896714490174497511090303352201016940435763569223508930759290679896023790632778684438521708654803793187166143404379301517936530725383365187199555485974627039925256638745145584319718799303384484227624184127548975118221245000450300272678,
  10468753120366327918480633224794185867569264485085315300419514829584927148246755359311710777377168023679902422672154701868550898801247085794307647591372360269136981965148655520863789735547847402017974111253362744851143683441921276440462479390922512000170813091037297718722833739785025689310453223942857585453868833214017899473872292073472502009964126938582999136531342338192739085041299324706999174009726133868585113525076310404078066875025369917076950088594539629982032327690897176500180180509549972249043191946539203406841702006125873172382943616630344618817499067418545910561100448163172362453856213976430334337688164000731637924325976945706214151689213471800498781822386554132619760637452760482217166869401480764349051018310091983383371066807631909,
  10666568448792629484581874805882624722454961598138568224533601305350484096388138864980780781880654529839979316205589301777812215603003151496423688500521192872288300705314876697092041621200149160546645275088958558442012052164426568978462487445535568007652976523937762505886894896094207670023937041567029783650763954608410921824699047334802694312365071619917754405580838550140040807759843211115998566709744478700330946449267836027225468175702370899354546979669677694115691445822267032192936728432804632854829752272067041074793358941657186457056919945192078191142406638555289254400334430142236191805924951600048065087182948793365195135679815355576763020172107113382683300992274306452836403966790610018716346438210126378039776861990405834998925434141974538,
  10855802753472224879513879767466157524500254833079563633732177150237558801281470546418718616553133919559392714292374417741179909279716448223981363615845422154602894262070268317142106727972182145758026282794813539522808779189426710983664434680468470062360569510728769292648595931269345391513825262647978175416084580946804834166452275389495120846886466525806968680947118231324020162482008696387347015001659577763036240662469226463824728258230937773127962804419098612929737178894436380848732288828815820205992092662689364520308486694430756594018132794705942801944843262465350064315369648661904583392987788171189472554134852962487890226443053188435312725873727243167032007546357056095710552202536367441768534897518799896708388693250424883317723911726710811,
  11019276854744078768086521172095422591994872597117232777400091604040892865780633500583167022166941688538253461248997013282539705911029726004496040711784767614599916515751687507263575421334109907087363520647418675758923495346986826988105545758882387488708589049487202297107187377231297149407335187426075456336836250149379863765148129655949285307696370567986063819957088292321509195228440084253028530180822804192659028869015736423880094252193526463671221754134198533828928596728096753556866786060890133775365259941738408228274046851779498665827217515247139916867690915547231660629521279441245737582533395532699811340999101619400065884136978084331401640363129811127977160490646470679434718682092956092560697927576176697281537237601116637752669992343945222,
  11217095680948956133755490275505619615395026782058104870411430406267418542639774394266479703824766464777951157144442852028061290005261253726837770913323108667141402260199218252963499391514162247357156399361166131250774095976749179146639195342523142226994898337004060254664352097379376197595166921512141063811942249583408503765960700675650646082965430841818810218960524672190662595484448604464004280792737912446768204479057519903836810283276345247458035443090897128171786310531514891215858045687068221352921884141621091650039958160916469248097059423970101271422472231836242827453387694200658237532646054578111008235254393738914860886262536074882700658583068008678315453905060397916119710827413684262324121530889524990396154550039306935116876708548616214,
  11400609307403368877862084415222482288575975580998206960574012537098450359874232290569038974379061317198106453271673799527902842788731195148407840763464273530368655238570481387655268107245002412550011309356102752867917086532182558056056718462916179982641317550644921997005637039115125732572002107840978685635022783938770031944350552832432884651807297739740363581411299295224018806232447276751572273160231338628974231059263963828486097642087102708698309101591474472246975108330927702363273357011923213352236892757581371768460408541054384066210603135978014243152953477140762635649907531450812182850346590210350961341563896184301916202940373938864057755730215703892705324309642142772000239456741698631044122150986432746069197332253830227477904368660561941,
  11575536664938695664472682593815074245747404063529819546384660988267689082038212448825843276980010362665205666748741519793650604852457675983765557418320450642936857110404604258902130542257366309998944709465924270758391297681740725860737906341620715154202587139533568387085005849854077128271176331701128810325656093347286306102529017942381846068057591106173885480181673569035758700447294176667059540747506883558833226323835057798962202486234391581752903297313344070396655630791583426199200537767549979233506635154389148794966660147477988330598415522511928663945025332332629412037684864613148692210853041403335459330088686641434442466165244049706379215570487636024089607793370959387566614139393371366580239351125625085512465885463609392817201901444620306,
  11759036644100707034557222220054182669668508196024676992289615391307494788417636504533717441715452352613108533989944112911833816028697133535455091207454700122099020899161414963223245848531463772145972156226673384486504647568986659421400852371000145093232966410988294687089394400173373549956095329497367813886567058998489062977571550576949972953767414212239981381747131409813222039539927524251474875457819752630461295331543707972003673841891279013373791728467000551689825515706878823665632129123082454654862420053992553247446481412571320031629539996246457289202726885426923391475444862635833778385736380345057819304758735263675029455996260223605789992659248209985655239744063787156529691443696898658189837691388342895381259840830018268809826770983993381]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem certVerified : certAll 15 certWords = true := by decide

private def certExists (k : ℕ) : Prop :=
  ∃ x y : CertTriple, certValid k x ∧ certValid k y ∧ x ≠ y

private theorem certBlockSound {k n w j : ℕ} (h : certBlock k n w = true) (hj : j < n) :
    certExists (k+2*j) := by
  induction n generalizing k w j with
  | zero => omega
  | succ n ih =>
    obtain ⟨hw, hs⟩ := Bool.and_eq_true_iff.mp h
    cases j with
    | zero =>
      have hp := of_decide_eq_true hw
      exact ⟨certTriple w, certTriple (w / 549755813888), by simpa using hp⟩
    | succ j =>
      rw [show k+2*(j+1) = (k+2)+2*j by omega]
      exact ih hs (by omega)

private theorem certAllSound {k j : ℕ} {ws : List ℕ} (h : certAll k ws = true)
    (hj : j < ws.length*32) : certExists (k+2*j) := by
  induction ws generalizing k j with
  | nil => simp at hj
  | cons w ws ih =>
    obtain ⟨hw, hs⟩ := Bool.and_eq_true_iff.mp h
    by_cases hsmall : j < 32
    · exact certBlockSound hw hsmall
    · simp only [List.length_cons] at hj
      rw [show k+2*j = (k+64)+2*(j-32) by omega]
      exact ih hs (by omega)

theorem sphereFiniteWitnesses (p : ℕ) (hp : p.Prime) (hodd : Odd p) (hle : p ≤ 4096)
    (h3 : p ≠ 3) (h5 : p ≠ 5) (h7 : p ≠ 7) (h13 : p ≠ 13) :
    ∃ x y : ℕ × ℕ × ℕ,
      (0 < x.1 ∧ x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2 ∧ x.1^2+x.2.1^2+x.2.2^2=p^2) ∧
      (0 < y.1 ∧ y.1 ≤ y.2.1 ∧ y.2.1 ≤ y.2.2 ∧ y.1^2+y.2.1^2+y.2.2^2=p^2) ∧ x ≠ y := by
  change certExists p
  have hge := hp.two_le
  by_cases h11 : p = 11
  · subst p
    exact ⟨(2,6,9),(6,6,7),by decide⟩
  have h9 : p ≠ 9 := by rintro rfl; exact (by decide : ¬ Nat.Prime 9) hp
  obtain ⟨v,hv⟩ := hodd
  have len : certWords.length = 64 := rfl
  have hform : p = 15+2*(v-7) := by omega
  rw [hform]
  exact certAllSound certVerified (by rw [len]; omega)

end OMA.S_oeis_a152829

namespace OMA.S_oeis_a152829

theorem all_prime_sphere_bounds : PrimeSphereBound := by
  intro p hp ho h3 h5 h7 h13
  by_cases hsmall : p ≤ 4096
  · obtain ⟨x,y,hx,hy,hne⟩ := sphereFiniteWitnesses p hp ho hsmall h3 h5 h7 h13
    exact two_witness x y hx hy hne
  by_contra! h
  have hp2 : 2 < p := by omega
  letI : Fact p.Prime := ⟨hp⟩
  have lower := SphereConic.transfer hp (SphereConic.filter_to_card (A152829.conic_card p hp2))
    (SphereDescent.lift_prime_norm hp (by omega))
  have upper := SphereProjection.upper p ho (show (SphereProjection.reps (p^2)).card ≤ 1 from (by change r (p^2) ≤ 1; omega))
    (by
      rintro ⟨x,y,z,w⟩ hn hc
      apply SphereDegenerate.two_zero hp hn
      simpa [SphereProjection.hopf] using hc)
    (by
      intro s t hn he ht
      apply SphereFiber.small hp s t _ _ ht
      · rintro ⟨x,y,z,w⟩ hq; exact hn _ hq
      · rintro ⟨x,y,z,w⟩ hq; exact he _ hq)
  have large := SphereArithmetic.large p (by omega)
  change p - 2 ≤ Nat.card {q : ℤ × ℤ × ℤ × ℤ // q.1^2+q.2.1^2+q.2.2.1^2+q.2.2.2^2 = (p:ℤ)} at lower
  omega

end OMA.S_oeis_a152829

theorem OMA.solution : type_of% @OMA.S_oeis_a152829.main := by
  exact OMA.S_oeis_a152829.sphere_classification OMA.S_oeis_a152829.all_prime_sphere_bounds
