import OMAStatements.S_oeis_a395522
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Periodic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Credit: @maaaakks
-- A395522. Eventual stabilization of least periods of the iterated Fibonacci function.

namespace FibPeriod

def q62 (k : ℕ) : Equiv.Perm (ZMod k × ZMod k) where
  toFun u := (u.2, u.1 + u.2)
  invFun u := (u.2 - u.1, u.1)
  left_inv u := by ext <;> simp
  right_inv u := by ext <;> simp

@[simp] theorem q155 (k n : ℕ) :
    q62 k ((Nat.fib n : ZMod k), (Nat.fib (n + 1) : ZMod k)) =
      ((Nat.fib (n + 1) : ZMod k), (Nat.fib (n + 2) : ZMod k)) := by
  simp [q62, Nat.fib_add_two]

theorem q166 (k n t : ℕ) :
    (q62 k ^ t) ((Nat.fib n : ZMod k), (Nat.fib (n + 1) : ZMod k)) =
      ((Nat.fib (n + t) : ZMod k), (Nat.fib (n + t + 1) : ZMod k)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, q155]
    rfl

def q181 (k t : ℕ) : Prop := q62 k ^ t = 1

theorem q73 {k t : ℕ} (h : q181 k t) (n : ℕ) :
    Nat.fib (n + t) ≡ Nat.fib n [MOD k] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have hpair := q166 k n t
  rw [show q62 k ^ t = 1 from h, Equiv.Perm.one_apply] at hpair
  exact (congrArg Prod.fst hpair).symm

theorem q177 (k : ℕ) (hk : 0 < k) : ∃ t, 0 < t ∧ q181 k t := by
  let : NeZero k := ⟨Nat.ne_of_gt hk⟩
  exact ⟨orderOf (q62 k), orderOf_pos _, pow_orderOf_eq_one _⟩

theorem modEq_fib_of_time {k t a b : ℕ} (h : q181 k t) (hab : a ≡ b [MOD t]) :
    Nat.fib a ≡ Nat.fib b [MOD k] := by
  have hperiod : Function.Periodic (fun n => Nat.fib n % k) t := q73 h
  change Nat.fib a % k = Nat.fib b % k
  rw [← hperiod.map_mod_nat a, ← hperiod.map_mod_nat b]
  change a % t = b % t at hab
  rw [hab]

theorem q58 {α : Type*} (f : ℕ → α) (t : ℕ) :
    Function.Periodic f t ↔ ∀ a b : ℕ, a ≡ b [MOD t] → f a = f b := by
  refine ⟨fun h a b hab => ?_, fun h a => ?_⟩
  · change a % t = b % t at hab
    rw [← h.map_mod_nat a, ← h.map_mod_nat b, hab]
  · exact h (a + t) a (Nat.add_mod_right _ _)

theorem q115 {α : Type*} {f : ℕ → α} {a b : ℕ}
    (ha : Function.Periodic f a) (hb : Function.Periodic f b) :
    Function.Periodic f (a.gcd b) := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases hb0 : b = 0
    · simpa [hb0] using ha
    · rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm (a % b) b]
      apply ih (a % b) (Nat.mod_lt _ (Nat.pos_of_ne_zero hb0)) hb
      intro x
      rw [← hb.map_mod_nat (x + a % b), ← hb.map_mod_nat x]
      rw [Nat.add_mod_mod]
      calc
        f ((x + a) % b) = f (x + a) := hb.map_mod_nat _
        _ = f x := ha x
        _ = f (x % b) := (hb.map_mod_nat _).symm

theorem q43 {α : Type*} {f : ℕ → α} {M : ℕ}
    (hM : 0 < M) (hper : Function.Periodic f M) :
    ∃ t, 0 < t ∧ Function.Periodic f t ∧
      ∀ s, 0 < s → Function.Periodic f s → t ∣ s := by
  classical
  have h : ∃ t, 0 < t ∧ Function.Periodic f t := ⟨M, hM, hper⟩
  refine ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, ?_⟩
  intro s _ hs
  have ht := (Nat.find_spec h).1
  have hg := q115 (Nat.find_spec h).2 hs
  have hle := Nat.find_min' h ⟨Nat.gcd_pos_of_pos_left _ ht, hg⟩
  have heq := le_antisymm (Nat.gcd_le_left _ ht) hle
  rw [← heq]
  exact Nat.gcd_dvd_right _ _

theorem q147 (k : ℕ) (hk : 0 < k) :
    ∃ z : ℕ, 0 < z ∧ ∀ n : ℕ, k ∣ Nat.fib n ↔ z ∣ n := by
  obtain ⟨t, ht, htime⟩ := q177 k hk
  have hnonempty : ∃ n : ℕ, 0 < n ∧ k ∣ Nat.fib n := by
    refine ⟨t, ht, ?_⟩
    simpa [Nat.ModEq, Nat.dvd_iff_mod_eq_zero] using q73 htime 0
  let z := Nat.find hnonempty
  have hz := Nat.find_spec hnonempty
  refine ⟨z, hz.1, fun n => ⟨?_, fun h => hz.2.trans (Nat.fib_dvd _ _ h)⟩⟩
  intro hn
  have hg : k ∣ Nat.fib (z.gcd n) := by
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd hz.2 hn
  have hmin : z ≤ z.gcd n :=
    Nat.find_min' hnonempty ⟨Nat.gcd_pos_of_pos_left _ hz.1, hg⟩
  have heq : z.gcd n = z := le_antisymm (Nat.gcd_le_left _ hz.1) hmin
  rw [← heq]
  exact Nat.gcd_dvd_right _ _

noncomputable def rank (k : ℕ) : ℕ :=
  if hk : 0 < k then Classical.choose (q147 k hk) else 0

theorem q154 {k : ℕ} (hk : 0 < k) :
    0 < rank k ∧ ∀ n : ℕ, k ∣ Nat.fib n ↔ rank k ∣ n := by
  rw [rank, dif_pos hk]
  exact Classical.choose_spec (q147 k hk)

theorem q146 {k : ℕ} (hk : 0 < k) : 0 < rank k := (q154 hk).1

theorem q14 {k n : ℕ} (hk : 0 < k) : rank k ∣ n ↔ k ∣ Nat.fib n :=
  ((q154 hk).2 n).symm

theorem q51 {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (h : k ∣ l) :
    rank k ∣ rank l :=
  (q14 hk).mpr (h.trans ((q14 hl).mp (dvd_refl _)))

theorem rank_dvd_of_time {k t : ℕ} (hk : 0 < k) (ht : q181 k t) :
    rank k ∣ t := by
  apply (q14 hk).mpr
  simpa [Nat.ModEq, Nat.dvd_iff_mod_eq_zero] using q73 ht 0

theorem q190 {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    rank (k.lcm l) = (rank k).lcm (rank l) := by
  have hkl := Nat.lcm_pos hk hl
  apply Nat.dvd_antisymm
  · apply (q14 hkl).mpr
    exact Nat.lcm_dvd ((q14 hk).mp (Nat.dvd_lcm_left _ _))
      ((q14 hl).mp (Nat.dvd_lcm_right _ _))
  · exact Nat.lcm_dvd (q51 hk hkl (Nat.dvd_lcm_left _ _))
      (q51 hl hkl (Nat.dvd_lcm_right _ _))

theorem q87 {k : ℕ} (hk : 0 < k) (m : ℕ) :
    0 < rank^[m] k := by
  induction m with
  | zero => exact hk
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact q146 ih

theorem q63 {k : ℕ} (hk : 0 < k) (m n : ℕ) :
    k ∣ Nat.fib^[m] n ↔ rank^[m] k ∣ n := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply',
      q14 (q87 hk m)]

theorem q23 {k r : ℕ} (hk : 0 < k) (hr : 0 < r) (hdiv : k ∣ Nat.fib r)
    (hbelow : ∀ n < r, 0 < n → ¬ k ∣ Nat.fib n) : rank k = r := by
  have hkr : rank k ∣ r := (q14 hk).mpr hdiv
  have hle := Nat.le_of_dvd hr hkr
  by_contra hne
  have hlt := lt_of_le_of_ne hle hne
  exact hbelow _ hlt (q146 hk) ((q14 hk).mp (dvd_refl _))

theorem q182 : rank 1 = 1 := q23 (by decide) (by decide) (by decide) (by decide)

theorem q173 : rank 2 = 3 := q23 (by decide) (by decide) (by decide) (by decide)

theorem q76 : rank 3 = 4 := q23 (by decide) (by decide) (by decide) (by decide)

theorem q153 : rank 4 = 6 := q23 (by decide) (by decide) (by decide) (by decide)

theorem q167 : rank 8 = 6 := q23 (by decide) (by decide) (by decide) (by decide)

theorem rank_five : rank 5 = 5 := q23 (by decide) (by decide) (by decide) (by decide)

end FibPeriod

namespace FibPeriod

abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

def Q (R : Type*) [Semiring R] : Mat R :=
  !![0, 1; 1, 1]

theorem Q_sq (R : Type*) [Semiring R] : Q R ^ 2 = Q R + 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

theorem q186 (R : Type*) [Ring R] : (2 * Q R - 1) ^ 2 = 5 := by
  calc
    (2 * Q R - 1) ^ 2 = 4 * Q R ^ 2 - 4 * Q R + 1 := by noncomm_ring
    _ = 5 := by
      rw [Q_sq]
      noncomm_ring
      norm_num [nsmul_eq_mul]

theorem q105 (R : Type*) [Ring R] (n : ℕ) :
    Q R ^ (n + 1) * (Q R - 1) = Q R ^ n := by
  have hx : Q R * (Q R - 1) = 1 := by
    rw [mul_sub, mul_one, ← pow_two, Q_sq]
    abel
  rw [pow_succ, mul_assoc, hx, mul_one]

theorem q156 {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hfive : p ≠ 5) :
    Q (ZMod p) ^ (p ^ 2 - 1) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let s : ZMod p →+* Mat (ZMod p) := algebraMap (ZMod p) (Mat (ZMod p))
  have hs2 : s (2 : ZMod p) = 2 := map_natCast s 2
  have hs5 : s (5 : ZMod p) = 5 := map_natCast s 5
  have hpodd := hp.odd_of_ne_two hodd
  obtain ⟨a, ha⟩ := hpodd
  have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
  have hexp : p ^ 2 = 2 * ((p - 1) * (a + 1)) + 1 := by
    have hsub : p - 1 = 2 * a := by omega
    rw [hsub, ha]
    ring
  have h5 : (5 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp hz
    exact hfive ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hdiv)
  have hscalar : (5 : Mat (ZMod p)) ^ ((p - 1) * (a + 1)) = 1 := by
    calc
      (5 : Mat (ZMod p)) ^ ((p - 1) * (a + 1)) =
          s ((5 : ZMod p) ^ ((p - 1) * (a + 1))) := by rw [map_pow, hs5]
      _ = 1 := by rw [pow_mul, ZMod.pow_card_sub_one_eq_one h5, one_pow, map_one]
  let D : Mat (ZMod p) := 2 * Q (ZMod p) - 1
  have hD : D ^ (p ^ 2) = D := by
    calc
      D ^ (p ^ 2) = D ^ (2 * ((p - 1) * (a + 1))) * D := by rw [hexp, pow_succ]
      _ = D := by rw [pow_mul, show D ^ 2 = 5 from q186 _, hscalar, one_mul]
  have h2 : (2 : Mat (ZMod p)) ^ (p ^ 2) = 2 := by
    calc
      (2 : Mat (ZMod p)) ^ (p ^ 2) = s ((2 : ZMod p) ^ (p ^ 2)) := by rw [map_pow, hs2]
      _ = 2 := by rw [ZMod.pow_card_pow, hs2]
  have h2Q : Commute (2 : Mat (ZMod p)) (Q (ZMod p)) := Nat.cast_commute 2 _
  have hfrob : 2 * Q (ZMod p) ^ (p ^ 2) - 1 = 2 * Q (ZMod p) - 1 := by
    unfold D at hD
    rw [sub_pow_char_pow_of_commute p 2 (Commute.one_right _), one_pow,
      h2Q.mul_pow, h2] at hD
    exact hD
  have hQ : Q (ZMod p) ^ (p ^ 2) = Q (ZMod p) := by
    have hmul : 2 * Q (ZMod p) ^ (p ^ 2) = 2 * Q (ZMod p) := by
      simpa only [sub_add_cancel] using congrArg (fun x : Mat (ZMod p) => x + 1) hfrob
    have hunit : IsUnit (2 : Mat (ZMod p)) := by
      have hdiv : ¬ p ∣ 2 := fun h => hodd
        ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      have hne : (2 : ZMod p) ≠ 0 := by
        exact fun h => hdiv ((ZMod.natCast_eq_zero_iff 2 p).mp h)
      rw [← hs2]
      exact (isUnit_iff_ne_zero.mpr hne).map s
    exact hunit.mul_left_cancel hmul
  have hn : p ^ 2 - 1 + 1 = p ^ 2 := by omega
  calc
    Q (ZMod p) ^ (p ^ 2 - 1) = Q (ZMod p) ^ (p ^ 2 - 1 + 1) * (Q (ZMod p) - 1) :=
      (q105 (ZMod p) (p ^ 2 - 1)).symm
    _ = Q (ZMod p) * (Q (ZMod p) - 1) := by rw [hn, hQ]
    _ = 1 := by simpa only [zero_add, pow_one, pow_zero] using q105 (ZMod p) 0

end FibPeriod

namespace FibPeriod

theorem q114 {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    f.mapMatrix (Q R) = Q S := by
  ext i j
  change ((Q R).map f) i j = Q S i j
  fin_cases i <;> fin_cases j <;> simp [Q]

abbrev q9 (k t : ℕ) : Prop := Q (ZMod k) ^ t = 1

theorem matrix_time_dvd {k l t : ℕ} (h : k ∣ l) (ht : q9 l t) :
    q9 k t := by
  have hh := congrArg (ZMod.castHom h (ZMod k)).mapMatrix ht
  simpa only [map_pow, q114, map_one] using hh

theorem matrix_time_mul {k t : ℕ} (h : q9 k t) (x : ℕ) :
    q9 k (t * x) := by
  change _ ^ (t * x) = _
  rw [pow_mul, h, one_pow]

theorem q91 {R : Type*} [Ring R] {x : R} (h : x ^ 2 = 0) (n : ℕ) :
    (1 + x) ^ n = 1 + n • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx : x * x = 0 := by simpa [pow_two] using h
    have hnx : (n • x) * x = 0 := by rw [nsmul_eq_mul, mul_assoc, hx, mul_zero]
    simp only [pow_succ, ih, add_mul, mul_add, one_mul, mul_one, hnx, add_zero,
      succ_nsmul]
    abel

theorem q142 {p e t : ℕ} (he : 0 < e)
    (ht : q9 (p ^ e) t) : q9 (p ^ (e + 1)) (t * p) := by
  classical
  let E : Mat ℤ := Q ℤ ^ t - 1
  have hzero : (Int.castRingHom (ZMod (p ^ e))).mapMatrix E = 0 := by
    simp only [E, map_sub, map_pow, q114, map_one, ht, sub_self]
  have hdiv : ∀ i j, (p : ℤ) ^ e ∣ E i j := by
    intro i j
    have hz : (E i j : ZMod (p ^ e)) = 0 :=
      congrArg (fun M : Mat (ZMod (p ^ e)) => M i j) hzero
    have hd := (CharP.intCast_eq_zero_iff (ZMod (p ^ e)) (p ^ e) _).mp hz
    simpa only [Nat.cast_pow] using hd
  let R := ZMod (p ^ (e + 1))
  let W : Mat ℤ := fun i j => Classical.choose (hdiv i j)
  let X : Mat R := Q R ^ t - 1
  have hX : X = (p : R) ^ e • (Int.castRingHom R).mapMatrix W := by
    have hmap : (Int.castRingHom R).mapMatrix E = X := by
      simp only [E, X, map_sub, map_pow, q114, map_one]
    rw [← hmap]
    ext i j
    change (E i j : R) = (p : R) ^ e * (W i j : R)
    rw [show E i j = (p : ℤ) ^ e * W i j from Classical.choose_spec (hdiv i j)]
    change (Int.castRingHom R) ((p : ℤ) ^ e * W i j) =
      (p : R) ^ e * (Int.castRingHom R) (W i j)
    rw [map_mul, map_pow, map_natCast]
  have hpzero : (p : R) ^ (e + 1) = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self _
  have hX2 : X ^ 2 = 0 := by
    have hscalar : ((p : R) ^ e) ^ 2 = 0 := by
      rw [← pow_mul]
      have hle : e + 1 ≤ e * 2 := by omega
      rw [← Nat.add_sub_of_le hle, pow_add, hpzero, zero_mul]
    rw [hX, smul_pow, hscalar, zero_smul]
  have hpx : p • X = 0 := by
    rw [hX, ← Nat.cast_smul_eq_nsmul R, smul_smul, ← pow_succ', hpzero, zero_smul]
  change Q R ^ (t * p) = 1
  rw [pow_mul, show Q R ^ t = 1 + X by dsimp [X]; abel, q91 hX2,
    hpx, add_zero]

theorem q15 {p t : ℕ} (h : q9 p t) (e : ℕ) :
    q9 (p ^ (e + 1)) (t * p ^ e) := by
  induction e with
  | zero => simpa [pow_one] using h
  | succ e ih =>
    simpa only [pow_succ, mul_assoc] using q142 (by omega) ih

theorem q151 : q9 2 3 := by decide
theorem q134 : q9 3 8 := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem q85 : q9 5 20 := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem q106 : q9 24 24 := by decide

end FibPeriod

namespace FibPeriod

theorem q120 (R : Type*) [Ring R] (n : ℕ) :
    Q R ^ n =
      !![(Nat.fib (n + 1) : R) - (Nat.fib n : R), (Nat.fib n : R);
         (Nat.fib n : R), (Nat.fib (n + 1) : R)] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two]

theorem q101 (n : ℕ) :
    ∃ c : ℤ, (Nat.fib (5 * n) : ℤ) = 5 * (Nat.fib n : ℤ) * c ∧ ¬ (5 : ℤ) ∣ c := by
  set u : ℤ := (Nat.fib (n + 1) : ℤ)
  set v : ℤ := (Nat.fib n : ℤ)
  let delta := (u - v) * u - v ^ 2
  have hmat : Q ℤ ^ n = !![u - v, v; v, u] := q120 ℤ n
  have hdet : (Q ℤ).det = -1 := by norm_num [Q, Matrix.det_fin_two_of]
  have hdelta : delta = (-1) ^ n := by
    have hh := congrArg Matrix.det hmat
    rw [Matrix.det_pow, hdet, Matrix.det_fin_two_of] at hh
    simp [delta, pow_two, ← hh]
  have hdelta2 : delta ^ 2 = 1 := by
    rw [hdelta, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  let c : ℤ := 5 * v ^ 4 + 5 * delta * v ^ 2 + 1
  refine ⟨c, ?_, ?_⟩
  · have hfive := congrArg (fun M : Mat ℤ => M 0 1) (q120 ℤ (5 * n))
    rw [Nat.mul_comm, pow_mul, hmat] at hfive
    have hpoly : ((!![u-v, v; v, u] : Mat ℤ) ^ 5) 0 1 =
        5 * v * c + v * (delta ^ 2 - 1) * 5 := by
      simp [c, delta, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [hpoly, hdelta2] at hfive
    simpa [v, Nat.mul_comm n 5] using hfive.symm
  · intro h
    have heq : c = 5 * (v ^ 4 + delta * v ^ 2) + 1 := by dsimp [c]; ring
    have hone : (5 : ℤ) ∣ (1 : ℤ) := by
      have hh := dvd_sub h (dvd_mul_right (5 : ℤ) (v ^ 4 + delta * v ^ 2))
      rwa [heq, add_sub_cancel_left] at hh
    norm_num at hone

theorem q60 (e : ℕ) :
    5 ^ e ∣ Nat.fib (5 ^ e) ∧ ¬ 5 ^ (e + 1) ∣ Nat.fib (5 ^ e) := by
  induction e with
  | zero => decide
  | succ e ih =>
    obtain ⟨c, heq, hc⟩ := q101 (5 ^ e)
    have heq' : (Nat.fib (5 ^ (e + 1)) : ℤ) = 5 * ((Nat.fib (5 ^ e) : ℤ) * c) := by
      simpa [pow_succ', mul_assoc] using heq
    have hcast : (5 : ℤ) ^ e ∣ (Nat.fib (5 ^ e) : ℤ) := by exact_mod_cast ih.1
    constructor
    · have hh : (5 : ℤ) ^ (e + 1) ∣ (Nat.fib (5 ^ (e + 1)) : ℤ) := by
        rw [heq', pow_succ']
        exact mul_dvd_mul_left _ (hcast.trans (dvd_mul_right _ _))
      exact_mod_cast hh
    · intro hdvd
      have hc' : IsCoprime (5 : ℤ) c := by
        apply Int.isCoprime_iff_gcd_eq_one.mpr
        change Nat.Coprime 5 c.natAbs
        apply (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr
        intro h
        exact hc (Int.dvd_natAbs.mp (by exact_mod_cast h))
      have hcast' : (5 : ℤ) ^ (e + 1 + 1) ∣ (Nat.fib (5 ^ (e + 1)) : ℤ) := by
        exact_mod_cast hdvd
      rw [heq', pow_succ'] at hcast'
      have hh : (5 : ℤ) ^ (e + 1) ∣ (Nat.fib (5 ^ e) : ℤ) * c :=
        (mul_dvd_mul_iff_left (by norm_num : (5 : ℤ) ≠ 0)).mp hcast'
      apply ih.2
      exact_mod_cast (hc'.pow_left (m := e + 1)).dvd_of_dvd_mul_right hh

theorem q20 (e : ℕ) : rank (5 ^ e) = 5 ^ e := by
  cases e with
  | zero => simpa using q182
  | succ e =>
    have hpos : 0 < (5 : ℕ) ^ (e + 1) := by positivity
    have hdvd := (q14 hpos).mpr (q60 (e + 1)).1
    obtain ⟨j, hj, hval⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hdvd
    suffices j = e + 1 by simpa [this] using hval
    by_contra hne
    have hje : j ≤ e := by omega
    have hr : rank (5 ^ (e + 1)) ∣ 5 ^ e := hval ▸ pow_dvd_pow 5 hje
    exact (q60 e).2 ((q14 hpos).mp hr)

end FibPeriod

namespace FibPeriod

theorem q144 {k t : ℕ} (ht : q9 k t) :
    Function.Periodic (fun n => Nat.fib n % k) t := by
  intro n
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  have hm : Q (ZMod k) ^ (n + t) = Q (ZMod k) ^ n := by
    rw [pow_add, ht, mul_one]
  rw [q120, q120] at hm
  exact congrArg (fun M : Mat (ZMod k) => M 0 1) hm

theorem q30 {k t x y : ℕ} (ht : q9 k t)
    (h : x ≡ y [MOD t]) : Nat.fib x ≡ Nat.fib y [MOD k] :=
  (q58 (fun n => Nat.fib n % k) t).mp (q144 ht) x y h

def q5 (e : ℕ) : ℕ := 24 * 5 ^ e

theorem q140 {e f : ℕ} (h : e ≤ f) : q5 e ∣ q5 f :=
  Nat.mul_dvd_mul_left 24 (pow_dvd_pow 5 h)

theorem q133 (e : ℕ) {x y : ℕ} (h : x ≡ y [MOD q5 e]) :
    Nat.fib x ≡ Nat.fib y [MOD q5 e] := by
  have h24 : Nat.fib x ≡ Nat.fib y [MOD 24] :=
    q30 q106 (h.of_dvd (dvd_mul_right _ _))
  have h5 : Nat.fib x ≡ Nat.fib y [MOD (5 ^ e)] := by
    cases e with
    | zero =>
      change Nat.fib x % 1 = Nat.fib y % 1
      rw [Nat.mod_one, Nat.mod_one]
    | succ e =>
      have hm := q15 q85 e
      have heq : 20 * 5 ^ e = 4 * 5 ^ (e + 1) := by rw [pow_succ]; ring
      rw [heq] at hm
      have hd : 4 * 5 ^ (e + 1) ∣ q5 (e + 1) :=
        mul_dvd_mul_right (by decide : 4 ∣ 24) _
      exact q30 hm (h.of_dvd hd)
  exact (Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 24 5).pow_right _)).mp
    ⟨h24, h5⟩

def q22 (k M d : ℕ) : Prop :=
  ∀ x y, x ≡ y [MOD M] → Nat.fib^[d] x ≡ Nat.fib^[d] y [MOD k]

theorem q157 {k M d : ℕ} (h : k ∣ M) (hc : q22 M M d) : q22 k M d :=
  fun x y hxy => (hc x y hxy).of_dvd h

theorem q132 (k : ℕ) : q22 k k 0 := fun _ _ h => h

theorem q175 {k t M d : ℕ} (ht : q9 k t) (h : q22 t M d) :
    q22 k M (d + 1) := by
  intro x y hxy
  simp only [Function.iterate_succ_apply']
  exact q30 ht (h x y hxy)

theorem q71 {k d e f : ℕ} (h : e ≤ f) (hc : q22 k (q5 e) d) :
    q22 k (q5 f) d :=
  fun x y hxy => hc x y (hxy.of_dvd (q140 h))

theorem q36 {k d c e : ℕ} (hd : d ≤ c) (hc : q22 k (q5 e) d) :
    q22 k (q5 e) c := by
  have loop (z : ℕ) : q22 k (q5 e) (d + z) := by
    induction z with
    | zero => simpa
    | succ z ih =>
      intro x y hxy
      rw [Nat.add_succ]
      simp only [Function.iterate_succ_apply]
      exact ih _ _ (q133 e hxy)
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hd
  exact loop z

def Good (k : ℕ) : Prop := ∃ d e, q22 k (q5 e) d

theorem q57 {k e : ℕ} (hk : k ∣ q5 e) : Good k :=
  ⟨0, e, q157 hk (q132 _)⟩

theorem q31 {k l : ℕ} (hcop : k.Coprime l) (hk : Good k) (hl : Good l) :
    Good (k * l) := by
  obtain ⟨d, e, hk⟩ := hk
  obtain ⟨f, g, hl⟩ := hl
  refine ⟨max d f, max e g, ?_⟩
  have hkc := q36 (le_max_left d f) (q71 (le_max_left e g) hk)
  have hlc := q36 (le_max_right d f) (q71 (le_max_right e g) hl)
  intro x y hxy
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hkc x y hxy, hlc x y hxy⟩

theorem q122 {k t : ℕ} (ht : q9 k t) (h : Good t) : Good k := by
  obtain ⟨d, e, hc⟩ := h
  exact ⟨d + 1, e, q175 ht hc⟩

theorem q121 : Good 1 := q57 (e := 0) (one_dvd _)

theorem q139 (e : ℕ) : Good (2 ^ e) := by
  induction e with
  | zero => simpa using q121
  | succ e ih =>
    have h3 : Good 3 := q57 (e := 0) (by decide)
    exact q122 (q15 q151 e)
      (q31 ((by decide : Nat.Coprime 3 2).pow_right _) h3 ih)

theorem q159 (e : ℕ) : Good (3 ^ e) := by
  induction e with
  | zero => simpa using q121
  | succ e ih =>
    have h8 : Good 8 := by simpa using q139 3
    exact q122 (q15 q134 e)
      (q31 ((by decide : Nat.Coprime 8 3).pow_right _) h8 ih)

theorem q172 (e : ℕ) : Good (5 ^ e) := by
  cases e with
  | zero => simpa using q121
  | succ e =>
    have h := q15 q85 e
    have heq : 20 * 5 ^ e = 4 * 5 ^ (e + 1) := by rw [pow_succ]; ring
    rw [heq] at h
    exact q122 h (q57 (mul_dvd_mul_right (by decide : 4 ∣ 24) _))

theorem q95 {k : ℕ} (hn : k ≠ 0)
    (factors : ∀ p, p.Prime → p ∣ k → ∀ e, Good (p ^ e)) : Good k := by
  refine Nat.recOnPrimeCoprime
    (motive := fun k => k ≠ 0 → (∀ p, p.Prime → p ∣ k → ∀ e, Good (p ^ e)) → Good k)
    ?_ ?_ ?_ k hn factors
  · simp
  · intro p e hp _ factors
    by_cases he : e = 0
    · simpa [he] using q121
    · exact factors p hp (dvd_pow_self _ he) e
  · intro a b ha hb hco iha ihb _ factors
    exact q31 hco
      (iha (by omega) (fun p hp hd e => factors p hp (hd.trans (dvd_mul_right _ _)) e))
      (ihb (by omega) (fun p hp hd e => factors p hp (hd.trans (dvd_mul_left _ _)) e))

theorem q34 {p q : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hq : q.Prime) (hd : q ∣ p ^ 2 - 1) : q < p := by
  have hp' : 1 < p := hp.one_lt
  have heq : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp.pos)
    rw [hm, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    have hsq : (m + 1) ^ 2 = m * (m + 1 + 1) + 1 := by ring
    omega
  rw [heq] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) h) (by omega)
  · have hle := Nat.le_of_dvd (by omega : 0 < p + 1) h
    by_contra! hnot
    rcases (show q = p ∨ q = p + 1 by omega) with he | he
    · subst q
      have hone : p ∣ 1 := by simpa using Nat.dvd_sub h (dvd_refl p)
      exact hp.not_dvd_one hone
    · have ht : 2 ∣ q := by rw [he]; exact (even_iff_two_dvd.mp (hp.odd_of_ne_two hodd).add_one)
      have htwo := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp ht
      omega

theorem q141 (p : ℕ) (hp : p.Prime) (e : ℕ) : Good (p ^ e) := by
  induction p using Nat.strong_induction_on generalizing e with
  | h p ih =>
    by_cases h2 : p = 2
    · simpa [h2] using q139 e
    by_cases h3 : p = 3
    · simpa [h3] using q159 e
    by_cases h5 : p = 5
    · simpa [h5] using q172 e
    have hsqp : 1 < p ^ 2 := hp.one_lt.trans_le (Nat.le_self_pow (by decide) _)
    have hpred : Good (p ^ 2 - 1) := q95 (by omega)
      (fun q hq hd e => ih q (q34 hp h2 hq hd) hq e)
    have hcop : (p ^ 2 - 1).Coprime p := by
      apply Nat.Coprime.symm
      apply hp.coprime_iff_not_dvd.mpr
      intro h
      exact (Nat.lt_irrefl _) (q34 hp h2 hp h)
    induction e with
    | zero => simpa using q121
    | succ e he =>
      exact q122 (q15 (q156 hp h2 h5) e)
        (q31 (hcop.pow_right _) hpred he)

theorem q171 {k : ℕ} (hk : 0 < k) : Good k :=
  q95 (Nat.ne_of_gt hk) (fun p hp _ e => q141 p hp e)

end FibPeriod

namespace FibPeriod

theorem q81 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b) :
    rank (a * b) = (rank a).lcm (rank b) := by
  rw [← h.lcm_eq_mul, q190 ha hb]

theorem q183 : rank 6 = 12 := by
  rw [show (6 : ℕ) = 2 * 3 by decide, q81 (by decide) (by decide) (by decide),
    q173, q76]
  decide

theorem q118 : rank 12 = 12 := by
  conv_lhs => rw [show (12 : ℕ) = 4 * 3 by decide, q81 (by decide) (by decide) (by decide),
    q153, q76]
  decide

theorem q98 : rank 24 = 12 := by
  rw [show (24 : ℕ) = 8 * 3 by decide, q81 (by decide) (by decide) (by decide),
    q167, q76]
  decide

theorem q127 {a : ℕ} (ha : 0 < a) (h : a ∣ 24) : rank a ∣ 24 := by
  have hd := q51 ha (by decide : 0 < (24 : ℕ)) h
  rw [q98] at hd
  exact hd.trans (by decide)

theorem q128 {a : ℕ} (ha : 0 < a) (hd : a ∣ 24) (e : ℕ) :
    rank (a * 5 ^ e) = rank a * 5 ^ e := by
  have hco := (by decide : Nat.Coprime 24 5).coprime_dvd_left hd
  have hrco := (by decide : Nat.Coprime 24 5).coprime_dvd_left (q127 ha hd)
  rw [q81 ha (by positivity) (hco.pow_right _), q20, (hrco.pow_right e).lcm_eq_mul]

theorem q97 {a : ℕ} (ha : 0 < a) (hd : a ∣ 24) (e d : ℕ) :
    rank^[d] (a * 5 ^ e) = rank^[d] a * 5 ^ e := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih =>
    simp only [Function.iterate_succ_apply]
    rw [q128 ha hd e]
    exact ih (q146 ha) (q127 ha hd)

theorem q109 {a : ℕ} (ha : 0 < a) (hd : a ∣ 24) :
    rank^[4] a = 1 ∨ rank^[4] a = 12 := by
  have hle := Nat.le_of_dvd (by decide : 0 < (24 : ℕ)) hd
  have hall : ∀ n ≤ 24, n ∣ 24 → n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 ∨
      n = 8 ∨ n = 12 ∨ n = 24 := by decide
  rcases hall a hle hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Function.iterate_succ_apply', q182, q173, q76, q153,
      q183, q167, q118, q98]

@[simp] theorem q84 (d : ℕ) : Nat.fib^[d] 0 = 0 :=
  Function.iterate_fixed Nat.fib_zero d

theorem q67 {k M d : ℕ} (hk : 0 < k) (h : q22 k M d) :
    rank^[d] k ∣ M := by
  have hc := h M 0 (by simp [Nat.ModEq])
  rw [q84, Nat.modEq_zero_iff_dvd] at hc
  exact (q63 hk d M).mp hc

theorem q179 {k : ℕ} (hk : 1 < k) : 1 < rank k := by
  have hp : 0 < k := by omega
  have hr := q146 hp
  by_contra! h
  have heq : rank k = 1 := by omega
  have hd : k ∣ Nat.fib 1 := (q14 hp).mp (by simp [heq])
  have : k = 1 := Nat.dvd_one.mp (by simpa using hd)
  omega

theorem q117 {k : ℕ} (hk : 1 < k) (n : ℕ) : 1 < rank^[n] k := by
  induction n with
  | zero => exact hk
  | succ n ih => simpa only [Function.iterate_succ_apply'] using q179 ih

theorem q103 {k : ℕ} (hk : 1 < k) :
    ∃ d e b, b ≤ e ∧ q22 k (q5 e) d ∧
      ((rank^[d] k = 5 ^ b ∧ 0 < b) ∨ rank^[d] k = 12 * 5 ^ b) ∧
      rank (rank^[d] k) = rank^[d] k := by
  have hp : 0 < k := by omega
  obtain ⟨d, e, hcomp⟩ := q171 hp
  have hdvd := q67 hp hcomp
  obtain ⟨a, c, ha, hc, hac⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd
  obtain ⟨b, hb, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hc
  have hapos : 0 < a := Nat.pos_of_dvd_of_pos ha (by decide)
  have heq : rank^[d + 4] k = rank^[4] a * 5 ^ b := by
    rw [Nat.add_comm d 4, Function.iterate_add_apply, hac, q97 hapos ha]
  refine ⟨d + 4, e, b, hb, q36 (by omega) hcomp, ?_, ?_⟩
  · rcases q109 hapos ha with h | h
    · have hval : rank^[d + 4] k = 5 ^ b := by rw [heq, h, one_mul]
      refine Or.inl ⟨hval, ?_⟩
      by_contra! hz
      have hb0 : b = 0 := by omega
      have ht := q117 hk (d + 4)
      simp [hval, hb0] at ht
    · exact Or.inr (by rw [heq, h])
  · rcases q109 hapos ha with h | h
    · rw [heq, h, one_mul, q20]
    · rw [heq, h, q128 (by decide) (by decide), q118]

end FibPeriod

namespace FibPeriod

def q4 (e x : ℕ) : Fin 24 × ZMod (5 ^ e) :=
  (⟨x % 24, Nat.mod_lt x (by decide)⟩, (x : ZMod (5 ^ e)))

def q2 {j e : ℕ} (h : j ≤ e) : ZMod (5 ^ e) →+* ZMod (5 ^ j) :=
  ZMod.castHom (pow_dvd_pow 5 h) _

theorem q10 (e : ℕ) : Function.Surjective (q4 e) := by
  let : NeZero (5 ^ e) := ⟨by positivity⟩
  rintro ⟨r, z⟩
  obtain ⟨n, h₁, h₂⟩ := Nat.chineseRemainder ((by decide : Nat.Coprime 24 5).pow_right e) r.val z.val
  refine ⟨n, Prod.ext (Fin.ext ?_) ?_⟩
  · simpa [q4, Nat.ModEq, Nat.mod_eq_of_lt r.isLt] using h₁
  · have hz := (ZMod.natCast_eq_natCast_iff n z.val (5 ^ e)).mpr h₂
    simpa [q4, ZMod.natCast_zmod_val] using hz

theorem q130 (e x y : ℕ) :
    (q4 e x).1 = (q4 e y).1 ↔ x ≡ y [MOD 24] := by
  exact ⟨congrArg Fin.val, fun h => Fin.ext h⟩

theorem q8 {j e : ℕ} (h : j ≤ e) (x y : ℕ) :
    q2 h (q4 e x).2 = q2 h (q4 e y).2 ↔ x ≡ y [MOD (5 ^ j)] := by
  simpa only [q4, map_natCast] using ZMod.natCast_eq_natCast_iff x y (5 ^ j)

theorem q59 {j e : ℕ} (h : j ≤ e) (x y : ℕ) :
    (x ≡ y [MOD (24 * 5 ^ j)]) ↔
      (q4 e x).1 = (q4 e y).1 ∧
        q2 h (q4 e x).2 = q2 h (q4 e y).2 := by
  rw [q130, q8]
  exact (Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 24 5).pow_right j)).symm

theorem q104 (e x y : ℕ) :
    ((q4 e x).1.val ≡ (q4 e y).1.val [MOD 12]) ↔ x ≡ y [MOD 12] := by
  have hx : (q4 e x).1.val ≡ x [MOD 12] := by
    simpa [q4] using (Nat.mod_modEq x 24).of_dvd (by decide : 12 ∣ 24)
  have hy : (q4 e y).1.val ≡ y [MOD 12] := by
    simpa [q4] using (Nat.mod_modEq y 24).of_dvd (by decide : 12 ∣ 24)
  exact ⟨fun hh => hx.symm.trans (hh.trans hy), fun hh => hx.trans (hh.trans hy.symm)⟩

theorem q145 {j e : ℕ} (h : j ≤ e) (x y : ℕ) :
    (x ≡ y [MOD (12 * 5 ^ j)]) ↔
      ((q4 e x).1.val ≡ (q4 e y).1.val [MOD 12]) ∧
        q2 h (q4 e x).2 = q2 h (q4 e y).2 := by
  rw [q104, q8]
  exact (Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 12 5).pow_right j)).symm

theorem q165 (e x y : ℕ) :
    q4 e x = q4 e y ↔ x ≡ y [MOD (24 * 5 ^ e)] := by
  rw [q59 (le_refl e)]
  refine ⟨fun h => ⟨congrArg Prod.fst h, congrArg (fun q => q2 (le_refl e) q.2) h⟩, ?_⟩
  rintro ⟨h₁, h₂⟩
  apply Prod.ext h₁
  exact (ZMod.natCast_eq_natCast_iff x y (5 ^ e)).mpr
    ((q8 (le_refl e) x y).mp h₂)

theorem q61 {j e : ℕ} (h : j ≤ e) :
    Function.Surjective (q2 h) := by
  let : NeZero (5 ^ j) := ⟨by positivity⟩
  intro z
  refine ⟨(z.val : ZMod (5 ^ e)), ?_⟩
  rw [map_natCast, ZMod.natCast_zmod_val]

set_option maxRecDepth 10000 in
theorem q158 (r s : Fin 24) :
    (r.val ≡ s.val [MOD 12]) ↔ s = r ∨ s = r + 12 := by
  have h : ∀ r s : Fin 24, (r.val ≡ s.val [MOD 12]) ↔ s = r ∨ s = r + 12 := by decide
  exact h r s

theorem q123 {t e b : ℕ} (hdiv : t ∣ 24 * 5 ^ e)
    (hbase : 12 * 5 ^ b ∣ t) :
    ∃ j, b ≤ j ∧ j ≤ e ∧ (t = 12 * 5 ^ j ∨ t = 24 * 5 ^ j) := by
  obtain ⟨a, u, ha, hu, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hu
  have hd12 : 12 ∣ a * 5 ^ j := (dvd_mul_right 12 (5 ^ b)).trans hbase
  have ha12 : 12 ∣ a := ((by decide : Nat.Coprime 12 5).pow_right j).dvd_of_dvd_mul_right hd12
  have hpow : 5 ^ b ∣ a * 5 ^ j := (dvd_mul_left (5 ^ b) 12).trans hbase
  have hco : (5 ^ b).Coprime a :=
    ((by decide : Nat.Coprime 24 5).coprime_dvd_left ha).symm.pow_left b
  have hb : b ≤ j :=
    (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (5 : ℕ))).mp
      (hco.dvd_of_dvd_mul_left hpow)
  have hall : ∀ u ≤ 24, 12 ∣ u → u ∣ 24 → u = 12 ∨ u = 24 := by decide
  have habound := Nat.le_of_dvd (by decide : 0 < (24 : ℕ)) ha
  refine ⟨j, hb, hj, ?_⟩
  rcases hall a habound ha12 ha with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

end FibPeriod

namespace FibPeriod

abbrev q75 (k m t : ℕ) : Prop :=
  Function.Periodic (fun x => Nat.fib^[m] x % k) t

def q32 (k : ℕ) : Prop :=
  ∃ N t : ℕ, 0 < N ∧ 0 < t ∧
    ∀ m : ℕ, N ≤ m → q75 k m t ∧
      ∀ s : ℕ, 0 < s → q75 k m s → t ≤ s

theorem q178 {k d e m : ℕ} (hcomp : q22 k (q5 e) d) (hm : d ≤ m) :
    q75 k m (q5 e) :=
  (q58 (fun x => Nat.fib^[m] x % k) _).mpr (q36 hm hcomp)

theorem q39 {k m t : ℕ} (hk : 0 < k) (ht : q75 k m t) :
    rank^[m] k ∣ t := by
  have h : Nat.fib^[m] t % k = 0 := by
    simpa only [zero_add, q84, Nat.zero_mod] using ht 0
  exact (q63 hk m t).mp ((Nat.dvd_iff_mod_eq_zero).mpr h)

theorem q168 {k d m : ℕ} (hfix : rank (rank^[d] k) = rank^[d] k) (hm : d ≤ m) :
    rank^[m] k = rank^[d] k := by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact Function.iterate_fixed hfix z

theorem q47 {k N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (hper : ∀ m, N ≤ m → q75 k m M)
    (hstable : ∀ m, N ≤ m → ∀ t, 0 < t → t ∣ M → (q75 k N t ↔ q75 k m t)) :
    q32 k := by
  obtain ⟨t, ht, htN, htmin⟩ := q43 hM (hper N le_rfl)
  have htM : t ∣ M := htmin M hM (hper N le_rfl)
  refine ⟨N, t, hN, ht, fun m hm => ⟨(hstable m hm t ht htM).mp htN, ?_⟩⟩
  intro s hs hsm
  obtain ⟨u, hu, hum, hmin⟩ := q43 hM (hper m hm)
  have huM : u ∣ M := hmin M hM (hper m hm)
  have huN := (hstable m hm u hu huM).mpr hum
  exact Nat.le_of_dvd hs ((htmin u hu huN).trans (hmin s hs hsm))

theorem q64 {k N t : ℕ} (hN : 0 < N) (ht : 0 < t)
    (hper : ∀ m, N ≤ m → q75 k m t)
    (hmin : ∀ m, N ≤ m → ∀ s, 0 < s → q75 k m s → t ∣ s) : q32 k :=
  ⟨N, t, hN, ht, fun m hm => ⟨hper m hm, fun s hs hsm => Nat.le_of_dvd hs (hmin m hm s hs hsm)⟩⟩

theorem q164 : q32 1 := by
  refine ⟨1, 1, by decide, by decide, ?_⟩
  intro m _
  exact ⟨fun x => by simp only [Nat.mod_one], fun s hs _ => hs⟩

theorem q78 {k : ℕ} (hk : 0 < k)
    (pure : ∀ d e b, b ≤ e → q22 k (q5 e) d →
      rank^[d] k = 5 ^ b → 0 < b → rank (rank^[d] k) = rank^[d] k → q32 k)
    (mixed : ∀ d e b, b ≤ e → q22 k (q5 e) d →
      rank^[d] k = 12 * 5 ^ b → rank (rank^[d] k) = rank^[d] k → q32 k) :
    q32 k := by
  by_cases hk1 : k = 1
  · simpa [hk1] using q164
  · obtain ⟨d, e, b, hbe, hcomp, hcase, hfix⟩ := q103 (by omega : 1 < k)
    rcases hcase with ⟨hpure, hb⟩ | hmixed
    · exact pure d e b hbe hcomp hpure hb hfix
    · exact mixed d e b hbe hcomp hmixed hfix

end FibPeriod

namespace A395522Fibers

def q25 (r : Fin 24) : Fin 24 :=
  ⟨Nat.fib r.val % 24, Nat.mod_lt _ (by decide)⟩

def q1 (r : Fin 24) : ℕ → Fin 24
  | 0 => r
  | d + 1 => q25 (q1 r d)

def q12 (r : Fin 24) : Prop :=
  r = 0 ∨ r = 1 ∨ r = 5 ∨ r = 13 ∨ r = 17

instance (r : Fin 24) : Decidable (q12 r) := by
  unfold q12
  infer_instance

def q11 (r : Fin 24) : Fin 4 :=
  ⟨r.val % 4, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem q40 : ∀ r : Fin 24, q12 (q1 r 6) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem q79 : ∀ r : Fin 24, q1 r 6 = 0 ↔ r = 0 ∨ r = 12 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem q19 (r : Fin 24) (h : q12 r) :
    q12 (q25 r) ∧ q25 (q25 r) = r ∧
      (q25 r = 0 ↔ r = 0) ∧ q11 r = (if r = 0 then 0 else 1) := by
  have hall : ∀ r : Fin 24, q12 r →
      q12 (q25 r) ∧ q25 (q25 r) = r ∧
        (q25 r = 0 ↔ r = 0) ∧ q11 r = (if r = 0 then 0 else 1) := by decide
  exact hall r h

theorem q7 (r : Fin 24) (d : ℕ) :
    q12 (q1 r (6 + d)) := by
  induction d with
  | zero => exact q40 r
  | succ d ih => exact (q19 _ ih).1

theorem q92 (r : Fin 24) (d : ℕ) :
    q1 r (6 + d) = 0 ↔ r = 0 ∨ r = 12 := by
  induction d with
  | zero => exact q79 r
  | succ d ih =>
      change q25 (q1 r (6+d)) = 0 ↔ _
      exact (q19 _ (q7 r d)).2.2.1.trans ih

def q21 (r : Fin 4) : ℕ :=
  if r = 0 then 2 else if r = 1 then 1 else if r = 2 then 3 else 4

def q37 (r : Fin 24) : ℕ → ℕ
  | 0 => 1
  | d + 1 => q21 (q11 (q1 r d)) * q37 r d % 5

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem q111 : ∀ s : Fin 24, s ≠ 0 → ∃ r : Fin 24,
    q1 r 6 ≠ 0 ∧ q1 (r + s) 6 ≠ 0 ∧ q37 r 6 ≠ q37 (r + s) 6 := by
  decide

theorem q116 (r : Fin 24) (d : ℕ) : q37 r d < 5 := by
  cases d with
  | zero => change 1 < 5; decide
  | succ d => exact Nat.mod_lt _ (by decide)

theorem q108 (r : Fin 24) (hn : q1 r 6 ≠ 0) (d : ℕ) :
    q37 r (6 + d) = q37 r 6 := by
  induction d with
  | zero => rfl
  | succ d ih =>
      have hp : q1 r (6 + d) ≠ 0 := fun h ↦ hn ((q79 r).2 ((q92 r d).1 h))
      have hc : q11 (q1 r (6+d)) = 1 := by
        simpa [hp] using (q19 _ (q7 r d)).2.2.2
      change q21 (q11 (q1 r (6+d))) * q37 r (6+d) % 5 = q37 r 6
      rw [hc, ih]
      simpa [q21] using Nat.mod_eq_of_lt (q116 r 6)

def q16 (r s : Fin 24) : ℕ → Option Bool
  | 0 => some false
  | d + 1 => do
    let leading ← q16 r s d
    let a := q11 (q1 r d)
    let b := q11 (q1 s d)
    if b = a then some leading else
      if b = a + 2 then some (!leading) else none

def q124 (r s : Fin 24) (d : ℕ) : Fin 24 × Fin 24 × Option Bool :=
  (q1 r d, q1 s d, q16 r s d)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem q150 (r : Fin 24) : ∃ flip : Bool,
    q16 r (r+12) 6 = some flip ∧
      (q1 r 6 = 0 ↔ q1 (r+12) 6 = 0) ∧
      (q1 r 6 = 0 → flip = false) := by
  have hall : ∀ r : Fin 24, ∃ flip : Bool,
      q16 r (r+12) 6 = some flip ∧
        (q1 r 6 = 0 ↔ q1 (r+12) 6 = 0) ∧
        (q1 r 6 = 0 → flip = false) := by decide
  exact hall r

theorem q44 :
    q124 1 (1+12) 6 = (1, 13, some false) ∧
    q124 3 (3+12) 6 = (1, 17, some true) ∧
    q124 5 (5+12) 6 = (5, 17, some false) ∧
    q124 6 (6+12) 6 = (1, 1, some true) := by
  decide

end A395522Fibers

namespace A395522Fibers

section

variable {Y α : Type*} [AddGroup Y]

def twist (flag : Bool) (y : Y) : Y := if flag then -y else y

def q3 (phi : Fin 4 → Y → Y) (r : Fin 24) (y : Y) : ℕ → Y
  | 0 => y
  | d + 1 => phi (q11 (q1 r d)) (q3 phi r y d)

omit [AddGroup Y] in
theorem q27 (phi : Fin 4 → Y → Y)
    (hphi : ∀ c, Function.Surjective (phi c)) (r : Fin 24) (d : ℕ) :
    Function.Surjective (fun y => q3 phi r y d) := by
  induction d with
  | zero => exact Function.surjective_id
  | succ d ih => exact (hphi _).comp ih

theorem q72 (phi : Fin 4 → Y → Y)
    (hodd : ∀ c y, phi c (-y) = -phi c y)
    (hhalf : ∀ c y, phi (c + 2) y = -phi c y)
    (r s : Fin 24) (y : Y) (d : ℕ) (flag : Bool)
    (h : q16 r s d = some flag) :
    q3 phi s y d = twist flag (q3 phi r y d) := by
  induction d generalizing flag with
  | zero =>
      change some false = some flag at h
      cases h
      rfl
  | succ d ih =>
      cases hp : q16 r s d with
      | none => simp [q16, hp] at h
      | some previous =>
          by_cases hs : q11 (q1 s d) = q11 (q1 r d)
          · simp [q16, hp, hs] at h
            subst flag
            simp only [q3, hs, ih previous hp]
            cases previous <;> simp [twist, hodd]
          · by_cases hs' : q11 (q1 s d) = q11 (q1 r d) + 2
            · have hne : q11 (q1 r d) + 2 ≠ q11 (q1 r d) :=
                fun e ↦ hs (hs'.trans e)
              simp [q16, hp, hs', hne] at h
              have he : flag = !previous := by rw [h]; cases flag <;> rfl
              subst flag
              simp only [q3, hs', ih previous hp, hhalf]
              cases previous <;> simp [twist, hodd]
            · simp [q16, hp, hs, hs'] at h

def q48 (H : Fin 24 → Y → α) : Prop :=
  ∀ a b y flag, q12 a → a ≠ 0 → q12 b → b ≠ 0 → H a y = H b (twist flag y)

theorem q102 (phi : Fin 4 → Y → Y)
    (hodd : ∀ c y, phi c (-y) = -phi c y)
    (hhalf : ∀ c y, phi (c + 2) y = -phi c y)
    (hsurj : ∀ c, Function.Surjective (phi c)) (H : Fin 24 → Y → α) :
    (∀ r y, H (q1 r 6) (q3 phi r y 6) =
      H (q1 (r+12) 6) (q3 phi (r+12) y 6)) ↔ q48 H := by
  constructor
  · intro hyp
    have edge (r a b : Fin 24) (flag : Bool)
        (he : q124 r (r+12) 6 = (a, b, some flag)) (y : Y) :
        H a y = H b (twist flag y) := by
      have ha := congrArg Prod.fst he
      have hb := congrArg (fun z => z.2.1) he
      have hflag := congrArg (fun z => z.2.2) he
      change q1 r 6 = a at ha
      change q1 (r+12) 6 = b at hb
      change q16 r (r+12) 6 = some flag at hflag
      obtain ⟨x, hx⟩ := q27 phi hsurj r 6 y
      change q3 phi r x 6 = y at hx
      have h := hyp r x
      rw [ha, hb, q72 phi hodd hhalf _ _ _ _ _ hflag, hx] at h
      exact h
    have edge113 (y : Y) : H 1 y = H 13 y := by
      simpa [twist] using edge 1 1 13 false q44.1 y
    have edge117 (y : Y) : H 1 y = H 17 (-y) := by
      simpa [twist] using edge 3 1 17 true q44.2.1 y
    have edge517 (y : Y) : H 5 y = H 17 y := by
      simpa [twist] using edge 5 5 17 false q44.2.2.1 y
    have edge11 (y : Y) : H 1 y = H 1 (-y) := by
      simpa [twist] using edge 6 1 1 true q44.2.2.2 y
    have allToOne (a : Fin 24) (ha : q12 a) (ha0 : a ≠ 0) (y : Y) : H a y = H 1 y := by
      have eq17 : H 17 y = H 1 y := by
        calc
          H 17 y = H 1 (-y) := by simpa using (edge117 (-y)).symm
          _ = H 1 y := (edge11 y).symm
      unfold q12 at ha
      rcases ha with h | h | h | h | h <;> subst a
      · exact (ha0 rfl).elim
      · rfl
      · exact (edge517 y).trans eq17
      · exact (edge113 y).symm
      · exact eq17
    intro a b y flag ha ha0 hb hb0
    rw [allToOne a ha ha0, allToOne b hb hb0]
    cases flag
    · rfl
    · exact edge11 y
  · intro hyp r y
    obtain ⟨flag, hflag, hzero, hzeroFlag⟩ := q150 r
    rw [q72 phi hodd hhalf _ _ _ _ _ hflag]
    by_cases hz : q1 r 6 = 0
    · rw [hz, hzero.1 hz, hzeroFlag hz]
      rfl
    · exact hyp _ _ _ _ (q40 r) hz (q40 (r+12))
        (fun h ↦ hz (hzero.2 h))

theorem q137 (r : Fin 24) (d e : ℕ) :
    q1 r (d+e) = q1 (q1 r d) e := by
  induction e with
  | zero => rfl
  | succ e ih => exact congrArg q25 ih

omit [AddGroup Y] in
theorem q169 (phi : Fin 4 → Y → Y) (r : Fin 24) (y : Y) (d e : ℕ) :
    q3 phi r y (d+e) = q3 phi (q1 r d) (q3 phi r y d) e := by
  induction e with
  | zero => rfl
  | succ e ih =>
      change phi (q11 (q1 r (d+e))) (q3 phi r y (d+e)) =
        phi (q11 (q1 (q1 r d) e)) (q3 phi (q1 r d) (q3 phi r y d) e)
      rw [q137 r d e, ih]

end

end A395522Fibers

namespace A395522Fibers

theorem q24 (r : Fin 24) (d : ℕ) (hr : q12 r) :
    q12 (q1 r d) := by
  induction d with
  | zero => exact hr
  | succ d ih => exact (q19 _ ih).1

theorem q17 (r : Fin 24) (d : ℕ) (hr : q12 r) :
    q1 r d = 0 ↔ r = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => exact (q19 _ (q24 r d hr)).2.2.1.trans ih

theorem q110 (r : Fin 24) (d : ℕ) :
    q1 (q25 r) d = q25 (q1 r d) := by
  induction d with
  | zero => rfl
  | succ d ih => exact congrArg q25 ih

theorem q45 (r : Fin 24) (d : ℕ) (hr : q12 r) :
    q1 (q1 r d) d = r := by
  induction d with
  | zero => rfl
  | succ d ih =>
      change q25 (q1 (q25 (q1 r d)) d) = r
      rw [q110, ih]
      exact (q19 _ hr).2.1

theorem q28 {Y : Type*} (phi : Fin 4 → Y → Y) (r : Fin 24) (d : ℕ)
    (hr : q12 r) (hr0 : r ≠ 0) (y : Y) :
    q3 phi r y d = (phi 1)^[d] y := by
  induction d with
  | zero => rfl
  | succ d ih =>
      have hn : q1 r d ≠ 0 := fun e ↦ hr0 ((q17 r d hr).mp e)
      have hc : q11 (q1 r d) = 1 := by
        simpa [hn] using (q19 _ (q24 r d hr)).2.2.2
      change phi (q11 (q1 r d)) (q3 phi r y d) = (phi 1)^[d+1] y
      rw [hc, ih, Function.iterate_succ_apply']

theorem q131 {Y : Type*} [AddGroup Y] (f : Y → Y) (hf : ∀ z, f (-z) = -f z)
    (d : ℕ) (flag : Bool) (y : Y) : f^[d] (twist flag y) = twist flag (f^[d] y) := by
  cases flag with
  | false => rfl
  | true =>
      change f^[d] (-y) = -(f^[d] y)
      induction d with
      | zero => rfl
      | succ d ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hf]

theorem q88 {Y α : Type*} [AddGroup Y] (phi : Fin 4 → Y → Y)
    (hodd : ∀ c y, phi c (-y) = -phi c y)
    (hhalf : ∀ c y, phi (c+2) y = -phi c y)
    (hsurj : ∀ c, Function.Surjective (phi c)) (H : Fin 24 → Y → α) (d : ℕ) :
    (∀ r y, H (q1 r (6+d)) (q3 phi r y (6+d)) =
      H (q1 (r+12) (6+d)) (q3 phi (r+12) y (6+d))) ↔ q48 H := by
  let shifted (r : Fin 24) (y : Y) := H (q1 r d) (q3 phi r y d)
  have hshift : (∀ r y, H (q1 r (6+d)) (q3 phi r y (6+d)) =
      H (q1 (r+12) (6+d)) (q3 phi (r+12) y (6+d))) ↔ q48 shifted := by
    simpa only [shifted, q137 _ 6 d, q169 _ _ _ 6 d] using
      q102 phi hodd hhalf hsurj shifted
  refine hshift.trans ⟨?_, ?_⟩
  · intro h a b y flag ha ha0 hb hb0
    have hca := q24 a d ha
    have hcb := q24 b d hb
    have hca0 : q1 a d ≠ 0 := fun e ↦ ha0 ((q17 a d ha).mp e)
    have hcb0 : q1 b d ≠ 0 := fun e ↦ hb0 ((q17 b d hb).mp e)
    obtain ⟨z, hz⟩ := q27 phi hsurj a d y
    change q3 phi a z d = y at hz
    rw [q28 phi a d ha ha0] at hz
    have he := h (q1 a d) (q1 b d) z flag hca hca0 hcb hcb0
    dsimp only [shifted] at he
    rw [q45 a d ha, q45 b d hb,
      q28 phi _ d hca hca0, q28 phi _ d hcb hcb0,
      q131 (phi 1) (hodd 1), hz] at he
    exact he
  · intro h a b y flag ha ha0 hb hb0
    dsimp only [shifted]
    rw [q28 phi a d ha ha0, q28 phi b d hb hb0,
      q131 (phi 1) (hodd 1)]
    exact h _ _ _ _ (q24 a d ha) (fun e ↦ ha0 ((q17 a d ha).mp e))
      (q24 b d hb) (fun e ↦ hb0 ((q17 b d hb).mp e))

end A395522Fibers

namespace A395522Fibers

def fibZ (n : ℕ) : ℤ := Nat.fib n

theorem q46 (n : ℕ) : fibZ (n+2) = fibZ n + fibZ (n+1) := by
  simp [fibZ, Nat.fib_add_two]

def lucas (n : ℕ) : ℕ := 2 * Nat.fib (n+1) - Nat.fib n

theorem q99 (n : ℕ) : (lucas n : ℤ) = 2 * fibZ (n+1) - fibZ n := by
  have h : Nat.fib n ≤ 2 * Nat.fib (n+1) := by
    have hf : Nat.fib n ≤ Nat.fib (n+1) := Nat.fib_le_fib_succ
    omega
  simp [lucas, fibZ, Int.ofNat_sub h]

theorem q160 (n : ℕ) :
    (lucas (n+2) : ℤ) = (lucas n : ℤ) + (lucas (n+1) : ℤ) := by
  rw [q99, q99, q99, show n+2+1=n+1+2 by omega,
    q46 (n+1), q46 n]
  ring

theorem q184 (n : ℕ) : fibZ (2*n) = fibZ n * (lucas n : ℤ) := by
  unfold fibZ lucas
  rw [Nat.fib_two_mul, Nat.cast_mul]

theorem q148 (n : ℕ) : fibZ (2*n+1) = fibZ (n+1)^2 + fibZ n^2 := by
  simp [fibZ, Nat.fib_two_mul_add_one]

theorem q138 (n : ℕ) :
    fibZ (n+1)^2 - fibZ n * fibZ (n+1) - fibZ n^2 = (-1 : ℤ)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [show n.succ+1=n+2 by omega, q46, pow_succ]
      calc
        _ = -(fibZ (n+1)^2 - fibZ n * fibZ (n+1) - fibZ n^2) := by ring
        _ = _ := by rw [ih]; ring

theorem q100 (r d : ℕ) (hd : Even d) :
    fibZ (r+2*d) - fibZ r = fibZ d * (lucas (r+d) : ℤ) := by
  let P (n : ℕ) := fibZ (n+2*d) - fibZ n = fibZ d * (lucas (n+d) : ℤ)
  have h0 : P 0 := by simpa [P, fibZ] using q184 d
  have h1 : P 1 := by
    have hp : (-1 : ℤ)^d = 1 := by
      rcases hd with ⟨i, hi⟩
      rw [hi, ← two_mul, pow_mul]
      simp [show (-1 : ℤ)^2 = 1 by decide]
    have hc := q138 d
    rw [hp] at hc
    change fibZ (1+2*d) - fibZ 1 = fibZ d * (lucas (1+d) : ℤ)
    rw [show 1+2*d=2*d+1 by omega, q148, show fibZ 1=1 by rfl,
      show 1+d=d+1 by omega, q99, show d+1+1=d+2 by omega, q46]
    apply sub_eq_zero.mp
    calc
      _ = (fibZ (d+1)^2 - fibZ d * fibZ (d+1) - fibZ d^2) - 1 := by ring
      _ = 0 := by rw [hc]; decide
  have hs (n : ℕ) (ha : P n) (hb : P (n+1)) : P (n+2) := by
    change fibZ (n+2*d) - fibZ n = _ at ha
    change fibZ (n+1+2*d) - fibZ (n+1) = _ at hb
    change fibZ (n+2+2*d) - fibZ (n+2) = _
    rw [show n+2+2*d=n+2*d+2 by omega, q46 (n+2*d),
      show n+2*d+1=n+1+2*d by omega, q46 n]
    calc
      _ = (fibZ (n+2*d) - fibZ n) + (fibZ (n+1+2*d) - fibZ (n+1)) := by ring
      _ = _ := by
        rw [ha, hb, show n+2+d=n+d+2 by omega, q160,
          show n+d+1=n+1+d by omega]
        ring
  have hall : ∀ n, P n ∧ P (n+1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih => exact ⟨ih.2, hs n ih.1 ih.2⟩
  exact (hall r).1

theorem q90 (z : ℕ → ℕ)
    (hz : ∀ q, 0 < q → ∀ n, q ∣ Nat.fib n ↔ z q ∣ n)
    (q : ℕ) (hq : 0 < q) (hqo : Odd q) (hzo : Odd (z q)) (s : ℕ) :
    q.Coprime (lucas s) := by
  by_contra hc
  obtain ⟨p, hp, hpq, hpl⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hzp : z p ∣ z q := (hz p hp.pos _).mp (hpq.trans ((hz q hq _).mpr dvd_rfl))
  have hzpo : Odd (z p) := Nat.not_even_iff_odd.mp fun he ↦ hzo.not_two_dvd_nat (he.two_dvd.trans hzp)
  have hF : p ∣ Nat.fib (2*s) := by
    rw [Nat.fib_two_mul]
    exact dvd_mul_of_dvd_right hpl _
  have hs : z p ∣ s := (Nat.coprime_two_right.mpr hzpo).dvd_of_dvd_mul_right (by
    simpa [Nat.mul_comm] using (hz p hp.pos _).mp hF)
  have hfs : p ∣ Nat.fib s := (hz p hp.pos _).mpr hs
  have hsum : lucas s + Nat.fib s = 2 * Nat.fib (s+1) := by
    have hle : Nat.fib s ≤ Nat.fib (s+1) := Nat.fib_le_fib_succ
    unfold lucas
    omega
  have h2 : p ∣ 2 * Nat.fib (s+1) := hsum ▸ dvd_add hpl hfs
  have hpn2 : ¬p ∣ 2 := by
    intro hpd
    rcases (Nat.dvd_prime Nat.prime_two).mp hpd with h | h
    · exact hp.ne_one h
    · exact hqo.not_two_dvd_nat (h ▸ hpq)
  have hn : p ∣ Nat.fib (s+1) := (hp.dvd_mul.mp h2).resolve_left hpn2
  have hg : Nat.gcd (Nat.fib s) (Nat.fib (s+1)) = 1 := Nat.fib_coprime_fib_succ s
  exact hp.ne_one (Nat.dvd_one.mp (hg ▸ Nat.dvd_gcd hfs hn))

theorem q49 (z : ℕ → ℕ)
    (hz : ∀ q, 0 < q → ∀ n, q ∣ Nat.fib n ↔ z q ∣ n)
    (q : ℕ) (hq : 0 < q) (hqo : Odd q) (hzo : Odd (z q))
    {x y : ℕ} (hxy : x ≡ y [MOD 4]) :
    Nat.fib x ≡ Nat.fib y [MOD q] ↔ x ≡ y [MOD z q] := by
  have core (r d : ℕ) (hd : Even d) :
      Nat.fib r ≡ Nat.fib (r+2*d) [MOD q] ↔ r ≡ r+2*d [MOD z q] := by
    have hf := q100 r d hd
    have hfc : ((Nat.fib d * lucas (r+d) : ℕ) : ℤ) = fibZ d * (lucas (r+d) : ℤ) := by
      simp [fibZ]
    rw [Nat.modEq_iff_dvd (n := q)]
    change ((q : ℤ) ∣ fibZ (r+2*d) - fibZ r) ↔ _
    rw [hf, ← hfc, Int.natCast_dvd_natCast, (q90 z hz q hq hqo hzo _).dvd_mul_right,
      hz q hq d, Nat.modEq_iff_dvd' (by omega : r ≤ r+2*d), Nat.add_sub_cancel_left]
    simpa [Nat.mul_comm] using ((Nat.coprime_two_right.mpr hzo).dvd_mul_right (m := d)).symm
  rcases le_total x y with hle | hle
  · obtain ⟨s, hs⟩ := hxy.dvd'
    have hy : y = x + 2*(2*s) := by omega
    rw [hy]
    exact core x (2*s) (even_two_mul _)
  · obtain ⟨s, hs⟩ := hxy.symm.dvd'
    have hx : x = y + 2*(2*s) := by omega
    rw [hx]
    exact ⟨fun h ↦ ((core y (2*s) (even_two_mul _)).mp h.symm).symm,
      fun h ↦ ((core y (2*s) (even_two_mul _)).mpr h.symm).symm⟩

end A395522Fibers

namespace A395522Fibers

def fibC (L n : ℕ) : ZMod L := Nat.fib n

@[simp] theorem fibC_zero (L : ℕ) : fibC L 0 = 0 := by simp [fibC]

@[simp] theorem q187 (L : ℕ) : fibC L 1 = 1 := by simp [fibC]

theorem q55 (L n : ℕ) : fibC L (n+2) = fibC L n + fibC L (n+1) := by
  simp [fibC, Nat.fib_add_two]

theorem q26 (L : ℕ) (hodd : Odd L) (hdiv : L ∣ Nat.fib L) (n : ℕ) :
    fibC L (n+2*L) = -fibC L n := by
  have hz : fibC L L = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  have h0 : fibC L (0+2*L) = -fibC L 0 := by
    have hf : L ∣ Nat.fib (2*L) := hdiv.trans (Nat.fib_dvd _ _ (dvd_mul_left _ _))
    simpa [fibC] using (ZMod.natCast_eq_zero_iff _ _).mpr hf
  have hc : fibC L (L+1)^2 - fibC L L * fibC L (L+1) - fibC L L^2 = (-1 : ZMod L)^L := by
    have h := congrArg (fun z : ℤ => (z : ZMod L)) (q138 L)
    simpa [fibC, fibZ] using h
  rw [hz, zero_mul, zero_pow (by decide), sub_zero, sub_zero, hodd.neg_one_pow] at hc
  have h1 : fibC L (1+2*L) = -fibC L 1 := by
    have ht : fibC L (2*L+1) = fibC L (L+1)^2 + fibC L L^2 := by
      simp [fibC, Nat.fib_two_mul_add_one]
    rw [Nat.add_comm 1, ht, hz, zero_pow (by decide), add_zero, hc, q187]
  have hpair : ∀ j, (fibC L (j+2*L) = -fibC L j) ∧
      (fibC L (j+1+2*L) = -fibC L (j+1)) := by
    intro j
    induction j with
    | zero => exact ⟨h0, h1⟩
    | succ j ih =>
        refine ⟨ih.2, ?_⟩
        rw [show j+1+1+2*L=j+2*L+2 by omega, show j+1+1=j+2 by omega,
          q55, q55, show j+2*L+1=j+1+2*L by omega, ih.1, ih.2, neg_add]
  exact (hpair n).1

theorem q56 (L : ℕ) (hodd : Odd L) (hdiv : L ∣ Nat.fib L) (n : ℕ) :
    fibC L (n+4*L) = fibC L n := by
  rw [show n+4*L=n+2*L+2*L by omega,
    q26 L hodd hdiv, q26 L hodd hdiv, neg_neg]

theorem q112 (L P : ℕ) (hP : 2 ≤ P)
    (hz : fibC L P = 0) (ho : fibC L (P+1) = 1) (n : ℕ) (hn : n ≤ P) :
    fibC L (P-n) = (-1 : ZMod L)^(n+1) * fibC L n := by
  have f1 : fibC L (P-1) = 1 := by
    have hs : fibC L (P+1) = fibC L (P-1) + fibC L P := by
      have h := q55 L (P-1)
      rw [show P-1+2=P+1 by omega, show P-1+1=P by omega] at h
      exact h
    rw [hz, add_zero, ho] at hs
    exact hs.symm
  have claim : ∀ t, t ≤ P → fibC L (P-t) = (-1 : ZMod L)^(t+1) * fibC L t := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
        intro ht
        rcases t with _ | t
        · simp [hz]
        rcases t with _ | j
        · change fibC L (P-1) = (-1 : ZMod L)^2 * fibC L 1
          simp [f1]
        · have h0 := ih j (by omega) (by omega)
          have h1 := ih (j+1) (by omega) (by omega)
          have hrec : fibC L (P-j) = fibC L (P-(j+2)) + fibC L (P-(j+1)) := by
            have h := q55 L (P-(j+2))
            rw [show P-(j+2)+2=P-j by omega, show P-(j+2)+1=P-(j+1) by omega] at h
            exact h
          change fibC L (P-(j+2)) = (-1 : ZMod L)^(j+2+1) * fibC L (j+2)
          calc
            fibC L (P-(j+2)) = fibC L (P-j) - fibC L (P-(j+1)) := by rw [hrec]; simp
            _ = _ := by
              rw [h0, h1, q55]
              simp only [pow_succ]
              ring
  exact claim n hn

theorem q174 (L : ℕ) (hL : 0 < L) (hodd : Odd L) (hdiv : L ∣ Nat.fib L)
    (n : ℕ) (hn : n ≤ 4*L) :
    fibC L (4*L-n) = (-1 : ZMod L)^(n+1) * fibC L n := by
  refine q112 L (4*L) (by omega) ?_ ?_ n hn
  · simpa using q56 L hodd hdiv 0
  · simpa [Nat.add_comm 1] using q56 L hodd hdiv 1

end A395522Fibers

namespace A395522Fibers

def q6 (L : ℕ) (a : Fin 4) (y : ZMod L) : ℕ :=
  y.val + L * ((a.val + 4 - y.val % 4) % 4)

theorem q35 (L : ℕ) (hL : L % 4 = 1) (a : Fin 4) (y : ZMod L) :
    q6 L a y % 4 = a.val := by
  have ha := a.isLt
  unfold q6
  rw [Nat.add_mod, Nat.mul_mod, hL, one_mul, Nat.mod_mod]
  omega

theorem q82 (L : ℕ) [NeZero L] (a : Fin 4) (y : ZMod L) :
    (q6 L a y : ZMod L) = y := by
  simp [q6]

theorem q192 (L : ℕ) [NeZero L] (a : Fin 4) (y : ZMod L) :
    q6 L a y < 4*L := by
  have hy := ZMod.val_lt y
  have ho : (a.val+4-y.val%4)%4 ≤ 3 := by omega
  have hm := Nat.mul_le_mul_left L ho
  unfold q6
  omega

def phi (L : ℕ) (a : Fin 4) (y : ZMod L) : ZMod L :=
  fibC L (q6 L a y)

section Phi

variable (z : ℕ → ℕ) (zspec : ∀ q, 0 < q → ∀ n, q ∣ Nat.fib n ↔ z q ∣ n)
variable (L : ℕ) [NeZero L] (hL4 : L % 4 = 1) (hRank : z L = L)

private theorem q50 (q : ℕ) (h : q % 4 = 1) : Odd q :=
  ⟨q / 2, by omega⟩

include zspec hL4 hRank

theorem q125 (a : Fin 4) (y : ZMod L) (n : ℕ) (hn4 : n % 4 = a.val)
    (hnL : (n : ZMod L) = y) : phi L a y = fibC L n := by
  have hxy : q6 L a y ≡ n [MOD 4] := (q35 L hL4 a y).trans hn4.symm
  have ho := q50 L hL4
  have hzo : Odd (z L) := by simpa only [hRank] using ho
  have h := q49 z zspec L (NeZero.pos L) ho hzo hxy
  rw [hRank] at h
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
  exact h.mpr ((ZMod.natCast_eq_natCast_iff _ _ _).mp ((q82 L a y).trans hnL.symm))

theorem q126 (a : Fin 4) : Function.Injective (phi L a) := by
  intro y y' h
  have hxy : q6 L a y ≡ q6 L a y' [MOD 4] :=
    (q35 L hL4 a y).trans (q35 L hL4 a y').symm
  have ho := q50 L hL4
  have hzo : Odd (z L) := by simpa only [hRank] using ho
  have hh := q49 z zspec L (NeZero.pos L) ho hzo hxy
  rw [hRank] at hh
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (hh.mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp h))
  exact (q82 L a y).symm.trans (hcast.trans (q82 L a y'))

theorem q161 (a : Fin 4) : Function.Surjective (phi L a) :=
  Finite.injective_iff_surjective.mp (q126 z zspec L hL4 hRank a)

theorem q189 (a : Fin 4) (y : ZMod L) : phi L (a+2) y = -phi L a y := by
  let x := q6 L a y
  have hx := q35 L hL4 a y
  have hx4 : (x+2*L) % 4 = (a+2).val := by
    change (q6 L a y+2*L) % 4 = (a.val+2) % 4
    omega
  have hxL : ((x+2*L : ℕ) : ZMod L) = y := by
    change ((q6 L a y + 2*L : ℕ) : ZMod L) = y
    simp [q82]
  have hdiv : L ∣ Nat.fib L := (zspec L (NeZero.pos L) L).mpr (by rw [hRank])
  rw [q125 z zspec L hL4 hRank _ _ _ hx4 hxL,
    q26 L (q50 L hL4) hdiv]
  rfl

theorem q191 (a : Fin 4) (y : ZMod L) : phi L a (-y) = -phi L a y := by
  let x := q6 L a y
  have hxle : x ≤ 4*L := (q192 L a y).le
  have hx4 : x % 4 = a.val := q35 L hL4 a y
  have ha := a.isLt
  have hdiv : L ∣ Nat.fib L := (zspec L (NeZero.pos L) L).mpr (by rw [hRank])
  have hodd := q50 L hL4
  have hf := q174 L (NeZero.pos L) hodd hdiv x hxle
  have hback : ((4*L-x : ℕ) : ZMod L) = -y := by
    rw [Nat.cast_sub hxle]
    change (↑(4*L : ℕ) : ZMod L) - ↑(q6 L a y) = -y
    simp [q82]
  by_cases hae : a.val % 2 = 0
  · have hback4 : (4*L-x) % 4 = a.val := by omega
    have hxodd : Odd (x+1) := ⟨x/2, by omega⟩
    rw [q125 z zspec L hL4 hRank _ _ _ hback4 hback, hf, hxodd.neg_one_pow, neg_one_mul]
    rfl
  · have hback4 : (4*L-x+2*L) % 4 = a.val := by omega
    have hback2 : ((4*L-x+2*L : ℕ) : ZMod L) = -y := by
      simp [hback]
    have hxeven : Even (x+1) := ⟨(x+1)/2, by omega⟩
    rw [q125 z zspec L hL4 hRank _ _ _ hback4 hback2,
      q26 L hodd hdiv, hf, hxeven.neg_one_pow, one_mul]
    rfl

end Phi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem q93 : ∀ n : Fin 20,
    fibC 5 n.val = (q21 ⟨n.val % 4, Nat.mod_lt _ (by decide)⟩ : ZMod 5) * n.val := by
  decide

theorem q149 (n : ℕ) :
    fibC 5 n = (q21 ⟨n % 4, Nat.mod_lt _ (by decide)⟩ : ZMod 5) * n := by
  have hp : Function.Periodic (fibC 5) 20 := q56 5 (by decide) (by decide)
  let i : Fin 20 := ⟨n%20, Nat.mod_lt _ (by decide)⟩
  have hfour : (⟨i.val%4, Nat.mod_lt _ (by decide)⟩ : Fin 4) =
      ⟨n%4, Nat.mod_lt _ (by decide)⟩ := by
    apply Fin.ext
    change n % 20 % 4 = n % 4
    omega
  have hfive : (i.val : ZMod 5) = (n : ZMod 5) := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    change n % 20 % 5 = n % 5
    omega
  have hf := q93 i
  rw [hfour, hfive] at hf
  exact (hp.map_mod_nat n).symm.trans hf

end A395522Fibers

namespace A395522Fibers

theorem q113 {Y : Type*} (phi : Fin 4 → Y → Y)
    (hphi : ∀ c, Function.Injective (phi c)) (r : Fin 24) (d : ℕ) :
    Function.Injective (fun y => q3 phi r y d) := by
  induction d with
  | zero => exact Function.injective_id
  | succ d ih => exact (hphi _).comp ih

theorem q29 {Y W : Type*} (phi : Fin 4 → Y → Y) (psi : Fin 4 → W → W)
    (rho : Y → W) (h : ∀ c y, rho (phi c y) = psi c (rho y))
    (r : Fin 24) (d : ℕ) (y : Y) :
    rho (q3 phi r y d) = q3 psi r (rho y) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
      simp only [q3, h, ih]

def q13 {Y α : Type*} (phi : Fin 4 → Y → Y) (d : ℕ)
    (H : Fin 24 → Y → α) (r : Fin 24) (y : Y) : α :=
  H (q1 r d) (q3 phi r y d)

def q42 {Y W α : Type*} (rho : Y → W) (H : Fin 24 → Y → α) : Prop :=
  ∀ r, q12 r → ∀ x y, rho x = rho y → H r x = H r y

theorem q53 {Y W α : Type*} (phi : Fin 4 → Y → Y)
    (psi : Fin 4 → W → W) (rho : Y → W)
    (hproject : ∀ c y, rho (phi c y) = psi c (rho y))
    (hphi : ∀ c, Function.Surjective (phi c)) (hpsi : ∀ c, Function.Injective (psi c))
    (H : Fin 24 → Y → α) (d : ℕ) :
    (∀ r x y, rho x = rho y →
      q13 phi (6+d) H r x = q13 phi (6+d) H r y) ↔ q42 rho H := by
  constructor
  · intro h r hr x y hxy
    let base := q1 r (6+d)
    obtain ⟨a, ha⟩ := q27 phi hphi base (6+d) x
    obtain ⟨b, hb⟩ := q27 phi hphi base (6+d) y
    change q3 phi base a (6+d) = x at ha
    change q3 phi base b (6+d) = y at hb
    have hp : rho (q3 phi base a (6+d)) = rho (q3 phi base b (6+d)) := by
      rw [ha, hb, hxy]
    rw [q29 phi psi rho hproject, q29 phi psi rho hproject] at hp
    have hab := q113 psi hpsi base (6+d) hp
    have hh := h base a b hab
    unfold q13 at hh
    rw [show q1 base (6+d) = r from q45 r (6+d) hr, ha, hb] at hh
    exact hh
  · intro h r x y hxy
    apply h _ (q7 r d)
    rw [q29 phi psi rho hproject, q29 phi psi rho hproject, hxy]

def q41 {Y W α : Type*} [AddGroup W] (rho : Y → W)
    (H : Fin 24 → Y → α) : Prop :=
  ∀ r s x y flag, q12 r → r ≠ 0 → q12 s → s ≠ 0 →
    rho y = twist flag (rho x) → H r x = H s y

theorem q70 {Y W α : Type*} [AddGroup W]
    (phi : Fin 4 → Y → Y) (psi : Fin 4 → W → W) (rho : Y → W)
    (hproject : ∀ c y, rho (phi c y) = psi c (rho y))
    (hpsi : ∀ c, Function.Surjective (psi c)) (hrho : Function.Surjective rho)
    (hodd : ∀ c y, psi c (-y) = -psi c y)
    (hhalf : ∀ c y, psi (c+2) y = -psi c y)
    (H : Fin 24 → Y → α) (d : ℕ) (hfull : q42 rho H) :
    (∀ r x y, rho x = rho y → q13 phi (6+d) H r x =
      q13 phi (6+d) H (r+12) y) ↔ q41 rho H := by
  classical
  let lift (r : Fin 24) (w : W) := H r (Classical.choose (hrho w))
  have hlift (r : Fin 24) (y : Y) (hr : q12 r) : lift r (rho y) = H r y :=
    hfull r hr _ _ (Classical.choose_spec (hrho (rho y)))
  have hobs (r : Fin 24) (y : Y) :
      q13 psi (6+d) lift r (rho y) = q13 phi (6+d) H r y := by
    unfold q13
    rw [← q29 phi psi rho hproject]
    exact hlift _ _ (q7 r d)
  have hshift : (∀ r x y, rho x = rho y → q13 phi (6+d) H r x =
      q13 phi (6+d) H (r+12) y) ↔
      (∀ r w, q13 psi (6+d) lift r w = q13 psi (6+d) lift (r+12) w) := by
    constructor
    · intro h r w
      obtain ⟨x, rfl⟩ := hrho w
      rw [hobs, hobs]
      exact h r x x rfl
    · intro h r x y hxy
      rw [← hobs, ← hobs, ← hxy]
      exact h r (rho x)
  have hclasses : q48 lift ↔ q41 rho H := by
    constructor
    · intro h r s x y flag hr hr0 hs hs0 hxy
      rw [← hlift r x hr, ← hlift s y hs, hxy]
      exact h r s (rho x) flag hr hr0 hs hs0
    · intro h r s w flag hr hr0 hs hs0
      obtain ⟨x, hx⟩ := hrho w
      obtain ⟨y, hy⟩ := hrho (twist flag w)
      rw [← hx, show twist flag (rho x) = rho y from (congrArg (twist flag) hx).trans hy.symm,
        hlift r x hr, hlift s y hs]
      exact h r s x y flag hr hr0 hs hs0 (hy.trans (congrArg (twist flag) hx).symm)
  exact hshift.trans ((q88 psi hodd hhalf hpsi lift d).trans hclasses)

end A395522Fibers

namespace A395522Fibers

theorem q162 (z : ℕ → ℕ)
    (hzmono : ∀ ⦃a b⦄, a ∣ b → z a ∣ z b)
    (hz2 : z^[4] 2 = 12) (hz12 : z 12 = 12)
    {k B h : ℕ} (hB : Odd B) (hBfix : z B = B) (hBhit : z^[h] k = B) :
    ∀ j, Odd (z^[j] k) := by
  have hmono : ∀ j, ∀ ⦃a b⦄, a ∣ b → z^[j] a ∣ z^[j] b := by
    intro j
    induction j with
    | zero => exact fun _ _ hab ↦ hab
    | succ j ih =>
        intro a b hab
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hzmono (ih hab)
  have fixed_iterate (a : ℕ) (ha : z a = a) (j : ℕ) : z^[j] a = a := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, ha]
  intro j
  apply Nat.not_even_iff_odd.mp
  intro he
  have hd : 12 ∣ z^[4] (z^[j] k) := hz2 ▸ hmono 4 he.two_dvd
  have he' : 12 ∣ z^[h] (z^[4] (z^[j] k)) := by
    have hh := hmono h hd
    rwa [fixed_iterate 12 hz12 h] at hh
  have het : z^[h] (z^[4] (z^[j] k)) = B := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      show h+4+j=4+j+h by omega, Function.iterate_add_apply, hBhit, fixed_iterate B hBfix]
  exact hB.not_two_dvd_nat ((by decide : 2 ∣ 12).trans (het ▸ he'))

theorem q89 (z : ℕ → ℕ)
    (hz : ∀ q, 0 < q → ∀ n, q ∣ Nat.fib n ↔ z q ∣ n)
    (m q x y : ℕ) (hq : ∀ j, 0 < z^[j] q ∧ Odd (z^[j] q))
    (hxy : ∀ j, Nat.fib^[j] x ≡ Nat.fib^[j] y [MOD 4]) :
    Nat.fib^[m] x ≡ Nat.fib^[m] y [MOD q] ↔ x ≡ y [MOD z^[m] q] := by
  induction m generalizing q with
  | zero => rfl
  | succ m ih =>
      have hq0 : 0 < q ∧ Odd q := hq 0
      have hq1 : 0 < z q ∧ Odd (z q) := hq 1
      have hq' : ∀ j, 0 < z^[j] (z q) ∧ Odd (z^[j] (z q)) := by
        intro j
        simpa only [Function.iterate_succ_apply] using hq (j+1)
      rw [Function.iterate_succ_apply' Nat.fib, Function.iterate_succ_apply' Nat.fib,
        Function.iterate_succ_apply z]
      exact (q49 z hz q hq0.1 hq0.2 hq1.2 (hxy m)).trans (ih (z q) hq')

theorem q176 {Y : Type*} (phi : Fin 4 → Y → Y) (rho : Y → ZMod 5)
    (hphi : ∀ a y, rho (phi a y) = (q21 a : ZMod 5) * rho y)
    (r : Fin 24) (d : ℕ) (y : Y) :
    rho (q3 phi r y d) = (q37 r d : ZMod 5) * rho y := by
  have hcast (n : ℕ) : ((n%5 : ℕ) : ZMod 5) = n :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq _ _)
  induction d with
  | zero => simp [q3, q37]
  | succ d ih =>
      change rho (phi (q11 (q1 r d)) (q3 phi r y d)) =
        ((q21 (q11 (q1 r d)) * q37 r d % 5 : ℕ) : ZMod 5) * rho y
      rw [hphi, ih, hcast, Nat.cast_mul, mul_assoc]

theorem q119 {Y α : Type*} (phi : Fin 4 → Y → Y) (rho : Y → ZMod 5)
    (hphi : ∀ a y, rho (phi a y) = (q21 a : ZMod 5) * rho y)
    (H : Fin 24 → Y → α)
    (hsep : ∀ r s x y, q12 r → r ≠ 0 → q12 s → s ≠ 0 → H r x = H s y → rho x = rho y)
    (d : ℕ) (s : Fin 24) (hs : s ≠ 0) : ∃ r : Fin 24, ∀ x y, rho x = 1 → rho y = 1 →
      H (q1 r (6+d)) (q3 phi r x (6+d)) ≠
      H (q1 (r+s) (6+d)) (q3 phi (r+s) y (6+d)) := by
  obtain ⟨r, hr, hrs, hmul⟩ := q111 s hs
  refine ⟨r, ?_⟩
  intro x y hx hy he
  have nonzero (a : Fin 24) (ha : q1 a 6 ≠ 0) : q1 a (6+d) ≠ 0 :=
    fun he ↦ ha ((q79 a).mpr ((q92 a d).mp he))
  have hm := hsep _ _ _ _ (q7 r d) (nonzero r hr)
    (q7 (r+s) d) (nonzero (r+s) hrs) he
  rw [q176 phi rho hphi, q176 phi rho hphi, hx, hy, mul_one, mul_one,
    q108 r hr, q108 (r+s) hrs] at hm
  apply hmul
  have hn := (ZMod.natCast_eq_natCast_iff _ _ _).mp hm
  change q37 r 6 % 5 = q37 (r+s) 6 % 5 at hn
  rwa [Nat.mod_eq_of_lt (q116 r 6), Nat.mod_eq_of_lt (q116 (r+s) 6)] at hn

end A395522Fibers

open FibPeriod

namespace A395522Fibers

theorem q38 (q : ℕ) (hq : 0 < q) (n : ℕ) :
    q ∣ Nat.fib n ↔ rank q ∣ n := ((q154 hq).2 n)

theorem q18 (e : ℕ) : (5^e : ℕ) % 4 = 1 := by
  induction e with
  | zero => decide
  | succ e ih => rw [pow_succ, Nat.mul_mod, ih]

theorem q107 (e : ℕ) (a : Fin 4) : Function.Injective (phi (5^e) a) := by
  let : NeZero (5^e) := ⟨by positivity⟩
  exact q126 rank q38 _ (q18 e) (q20 e) a

theorem q66 (e : ℕ) (a : Fin 4) : Function.Surjective (phi (5^e) a) := by
  let : NeZero (5^e) := ⟨by positivity⟩
  exact q161 rank q38 _ (q18 e) (q20 e) a

theorem q185 (e : ℕ) (a : Fin 4) (y : ZMod (5^e)) :
    phi (5^e) (a+2) y = -phi (5^e) a y := by
  let : NeZero (5^e) := ⟨by positivity⟩
  exact q189 rank q38 _ (q18 e) (q20 e) a y

theorem q188 (e : ℕ) (a : Fin 4) (y : ZMod (5^e)) :
    phi (5^e) a (-y) = -phi (5^e) a y := by
  let : NeZero (5^e) := ⟨by positivity⟩
  exact q191 rank q38 _ (q18 e) (q20 e) a y

theorem q52 {j e : ℕ} (h : j ≤ e) (a : Fin 4) (y : ZMod (5^e)) :
    q2 h (phi (5^e) a y) = phi (5^j) a (q2 h y) := by
  let : NeZero (5^e) := ⟨by positivity⟩
  let : NeZero (5^j) := ⟨by positivity⟩
  let r := q6 (5^e) a y
  have hr : (r : ZMod (5^j)) = q2 h y := by
    rw [← map_natCast (q2 h), show (r : ZMod (5^e)) = y from q82 _ _ _]
  rw [q125 rank q38 _ (q18 j) (q20 j)
    _ _ r (q35 _ (q18 e) a y) hr]
  change q2 h (Nat.fib r : ZMod (5^e)) = (Nat.fib r : ZMod (5^j))
  exact map_natCast _ _

theorem q77 {e : ℕ} (h : 1 ≤ e) (a : Fin 4) (y : ZMod (5^e)) :
    q2 h (phi (5^e) a y) = (q21 a : ZMod 5) * q2 h y := by
  rw [q52 h]
  let r := q6 5 a (q2 h y)
  change fibC 5 r = (q21 a : ZMod 5) * q2 h y
  rw [q149]
  have hc : (⟨r%4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = a :=
    Fin.ext (q35 5 (by decide) a (q2 h y))
  rw [hc, show (r : ZMod 5) = q2 h y from q82 _ _ _]

theorem q54 (e n : ℕ) : (q11 (q4 e n).1).val = n%4 := by
  change n%24%4 = n%4
  omega

theorem q180 (e n : ℕ) : q4 e (Nat.fib n) =
    (q25 (q4 e n).1, phi (5^e) (q11 (q4 e n).1) (q4 e n).2) := by
  let : NeZero (5^e) := ⟨by positivity⟩
  apply Prod.ext
  · apply Fin.ext
    change Nat.fib n % 24 = Nat.fib (n%24) %24
    exact q30 q106 (Nat.mod_modEq n 24).symm
  · change fibC (5^e) n = phi (5^e) (q11 (q4 e n).1) (n : ZMod (5^e))
    exact (q125 rank q38 _ (q18 e) (q20 e) _ _ _
      (q54 e n).symm rfl).symm

theorem q68 (e d n : ℕ) : q4 e (Nat.fib^[d] n) =
    (q1 (q4 e n).1 d, q3 (phi (5^e)) (q4 e n).1 (q4 e n).2 d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
      rw [Function.iterate_succ_apply', q180, ih]
      rfl

noncomputable def q69 (e : ℕ) (r : Fin 24) (y : ZMod (5^e)) : ℕ :=
  Classical.choose (q10 e (r, y))

theorem q74 (e : ℕ) (r : Fin 24) (y : ZMod (5^e)) :
    q4 e (q69 e r y) = (r, y) :=
  Classical.choose_spec (q10 e (r,y))

noncomputable def q33 (k e h : ℕ) (r : Fin 24) (y : ZMod (5^e)) : ℕ :=
  Nat.fib^[h] (q69 e r y) % k

theorem q83 {k e h : ℕ} (hc : q22 k (q5 e) h) (x : ℕ) :
    q33 k e h (q4 e x).1 (q4 e x).2 = Nat.fib^[h] x % k := by
  apply hc
  apply (q165 e _ _).mp
  exact q74 e (q4 e x).1 (q4 e x).2

theorem q80 {k e h : ℕ} (hc : q22 k (q5 e) h) (d x : ℕ) :
    q13 (phi (5^e)) d (q33 k e h) (q4 e x).1 (q4 e x).2 =
    Nat.fib^[h+d] x % k := by
  unfold q13
  rw [Function.iterate_add_apply, ← q83 hc (Nat.fib^[d] x), q68]

end A395522Fibers

open FibPeriod

namespace A395522Fibers

theorem q86 {k e h : ℕ} (hc : q22 k (q5 e) h) (d t : ℕ)
    (R : (Fin 24 × ZMod (5^e)) → (Fin 24 × ZMod (5^e)) → Prop)
    (hR : ∀ x y, x ≡ y [MOD t] ↔ R (q4 e x) (q4 e y)) :
    Function.Periodic (fun x => Nat.fib^[h+d] x % k) t ↔ ∀ a b, R a b →
      q13 (phi (5^e)) d (q33 k e h) a.1 a.2 =
        q13 (phi (5^e)) d (q33 k e h) b.1 b.2 := by
  rw [q58]
  constructor
  · intro hl a b hab
    obtain ⟨x, hx⟩ := q10 e a
    obtain ⟨y, hy⟩ := q10 e b
    have hxy : x ≡ y [MOD t] := (hR x y).mpr (by rw [hx, hy]; exact hab)
    have he := hl x y hxy
    rw [← q80 hc d x, ← q80 hc d y, hx, hy] at he
    exact he
  · intro hh x y hxy
    rw [← q80 hc d x, ← q80 hc d y]
    exact hh _ _ ((hR x y).mp hxy)

theorem q94 {k e h j : ℕ} (hc : q22 k (q5 e) h) (hj : j ≤ e) (d : ℕ) :
    Function.Periodic (fun x => Nat.fib^[h+(6+d)] x % k) (24*5^j) ↔
      q42 (q2 hj) (q33 k e h) := by
  let H := q33 k e h
  let R (a b : Fin 24 × ZMod (5^e)) := a.1 = b.1 ∧ q2 hj a.2 = q2 hj b.2
  refine (q86 hc (6+d) _ R (q59 hj)).trans ?_
  have hf := q53 (phi (5^e)) (phi (5^j)) (q2 hj)
    (q52 hj) (q66 e) (q107 j) H d
  refine ⟨?_, ?_⟩
  · intro h
    apply hf.mp
    intro r x y hxy
    exact h (r,x) (r,y) ⟨rfl,hxy⟩
  · intro h a b hab
    rcases a with ⟨r,x⟩
    rcases b with ⟨s,y⟩
    change r=s ∧ q2 hj x=q2 hj y at hab
    obtain ⟨rfl,hxy⟩ := hab
    exact hf.mpr h _ _ _ hxy

theorem q96 {k e h j : ℕ} (hc : q22 k (q5 e) h) (hj : j ≤ e) (d : ℕ) :
    Function.Periodic (fun x => Nat.fib^[h+(6+d)] x % k) (12*5^j) ↔
      q42 (q2 hj) (q33 k e h) ∧
      q41 (q2 hj) (q33 k e h) := by
  let H := q33 k e h
  let R (a b : Fin 24 × ZMod (5^e)) :=
    (b.1 = a.1 ∨ b.1 = a.1+12) ∧ q2 hj a.2 = q2 hj b.2
  have hR : ∀ x y, x ≡ y [MOD (12*5^j)] ↔ R (q4 e x) (q4 e y) := by
    intro x y
    rw [q145 hj, q158]
  refine (q86 hc (6+d) _ R hR).trans ?_
  have hf := q53 (phi (5^e)) (phi (5^j)) (q2 hj)
    (q52 hj) (q66 e) (q107 j) H d
  have hh := q70 (phi (5^e)) (phi (5^j)) (q2 hj)
    (q52 hj) (q66 j) (q61 hj) (q188 j) (q185 j) H d
  constructor
  · intro h
    have hfull : q42 (q2 hj) H := hf.mp (fun r x y he => h (r,x) (r,y) ⟨Or.inl rfl,he⟩)
    exact ⟨hfull, (hh hfull).mp (fun r x y he => h (r,x) (r+12,y) ⟨Or.inr rfl,he⟩)⟩
  · rintro ⟨hc1,hc2⟩ ⟨r,x⟩ ⟨s,y⟩ hab
    change (s=r ∨ s=r+12) ∧ q2 hj x=q2 hj y at hab
    obtain ⟨hs,hxy⟩ := hab
    rcases hs with rfl | rfl
    · exact hf.mpr hc1 _ _ _ hxy
    · exact (hh hc1).mpr hc2 _ _ _ hxy

theorem q65 {k e h b t : ℕ} (hc : q22 k (q5 e) h)
    (hdvd : t ∣ q5 e) (hb : 12*5^b ∣ t) (d : ℕ) :
    Function.Periodic (fun x => Nat.fib^[h+(6+d)] x % k) t ↔
      Function.Periodic (fun x => Nat.fib^[h+6] x % k) t := by
  obtain ⟨j, _, hj, ht | ht⟩ := q123 hdvd hb
  · rw [ht, q96 hc hj d]
    simpa only [Nat.add_zero] using (q96 hc hj 0).symm
  · rw [ht, q94 hc hj d]
    simpa only [Nat.add_zero] using (q94 hc hj 0).symm

end A395522Fibers

namespace FibPeriod

open A395522Fibers

theorem q135 : ∀ ⦃a b : ℕ⦄, a ∣ b → rank a ∣ rank b := by
  intro a b hab
  by_cases hb : b = 0
  · subst b
    simp [rank]
  · have hbpos := Nat.pos_of_ne_zero hb
    have hapos := Nat.pos_of_dvd_of_pos hab hbpos
    exact q51 hapos hbpos hab

theorem q129 {e b : ℕ} (hbe : b ≤ e)
    (phi : Fin 4 → ZMod (5 ^ e) → ZMod (5 ^ e)) (psi : Fin 4 → ZMod (5 ^ b) → ZMod (5 ^ b))
    (hmap : ∀ a y, q2 hbe (phi a y) = psi a (q2 hbe y))
    (r : Fin 24) (x y : ZMod (5 ^ e)) (hxy : q2 hbe x = q2 hbe y) (n : ℕ) :
    q2 hbe (q3 phi r x n) = q2 hbe (q3 phi r y n) := by
  induction n with
  | zero => exact hxy
  | succ n ih =>
    change q2 hbe (phi _ (q3 phi r x n)) =
      q2 hbe (phi _ (q3 phi r y n))
    rw [hmap, hmap, ih]

theorem q170 (e x t : ℕ) :
    (q4 e (x + t)).1 = (q4 e x).1 + (q4 e t).1 := by
  apply Fin.ext
  exact Nat.add_mod x t 24

theorem q152 {k d e b : ℕ} (hk : 0 < k) (hbe : b ≤ e)
    (hB : rank^[d] k = 5 ^ b) (hb : 0 < b) (hfix : rank (rank^[d] k) = rank^[d] k)
    (phi : Fin 4 → ZMod (5 ^ e) → ZMod (5 ^ e))
    (psi : Fin 4 → ZMod (5 ^ b) → ZMod (5 ^ b))
    (hmap : ∀ a y, q2 hbe (phi a y) = psi a (q2 hbe y))
    (hmap1 : ∀ a y, q2 (show 1 ≤ e by omega) (phi a y) =
      (q21 a : ZMod 5) * q2 (show 1 ≤ e by omega) y)
    (hpath : ∀ (j x : ℕ), q4 e (Nat.fib^[j] x) =
      (q1 (q4 e x).1 j, q3 phi (q4 e x).1 (q4 e x).2 j))
    (H : Fin 24 → ZMod (5 ^ e) → ℕ)
    (hH : ∀ x, H (q4 e x).1 (q4 e x).2 = Nat.fib^[d] x % k) :
    q32 k := by
  have htwo : rank^[4] 2 = 12 := by
    simp [Function.iterate_succ_apply', q173, q76, q153, q183]
  have hodd : ∀ j, Odd (rank^[j] k) :=
    q162 rank q135 htwo q118 ((by decide : Odd (5 : ℕ)).pow)
      (hB ▸ hfix) hB
  have hrank : ∀ q, 0 < q → ∀ n, q ∣ Nat.fib n ↔ rank q ∣ n :=
    fun _ hq _ => (q14 hq).symm
  have H_core (r s : Fin 24) (y z : ZMod (5 ^ e)) (hr : q12 r) (hs : q12 s)
      (hzero : r = 0 ↔ s = 0) :
      H r y = H s z ↔ q2 hbe y = q2 hbe z := by
    obtain ⟨u, hu⟩ := q10 e (r, y)
    obtain ⟨v, hv⟩ := q10 e (s, z)
    have hcu (j : ℕ) : (q4 e (Nat.fib^[j] u)).1 = q1 r j := by
      rw [hpath, hu]
    have hcv (j : ℕ) : (q4 e (Nat.fib^[j] v)).1 = q1 s j := by
      rw [hpath, hv]
    have hm4 (j : ℕ) : Nat.fib^[j] u ≡ Nat.fib^[j] v [MOD 4] := by
      have hz : q1 r j = 0 ↔ q1 s j = 0 :=
        (q17 r j hr).trans (hzero.trans (q17 s j hs).symm)
      change Nat.fib^[j] u % 4 = Nat.fib^[j] v % 4
      rw [← q54 e, ← q54 e, hcu, hcv]
      rw [(q19 _ (q24 r j hr)).2.2.2,
        (q19 _ (q24 s j hs)).2.2.2]
      by_cases h0 : q1 r j = 0
      · simp [h0, hz.mp h0]
      · have h1 : q1 s j ≠ 0 := fun h => h0 (hz.mpr h)
        simp [h0, h1]
    have hcomp := q89 rank hrank d k u v
      (fun j => ⟨q87 hk j, hodd j⟩) hm4
    rw [hB] at hcomp
    have hHu : H r y = Nat.fib^[d] u % k := by simpa [hu] using hH u
    have hHv : H s z = Nat.fib^[d] v % k := by simpa [hv] using hH v
    rw [hHu, hHv]
    exact hcomp.trans (by simpa [hu, hv] using (q8 hbe u v).symm)
  have hobs (j x : ℕ) :
      H (q1 (q4 e x).1 (6 + j)) (q3 phi (q4 e x).1 (q4 e x).2 (6 + j)) =
        Nat.fib^[d + (6 + j)] x % k := by
    rw [Function.iterate_add_apply]
    have hh := hH (Nat.fib^[6 + j] x)
    rw [hpath (6 + j) x] at hh
    exact hh
  let t := 24 * 5 ^ b
  have hp (j : ℕ) : q75 k (d + (6 + j)) t := by
    intro x
    obtain ⟨hr, hz⟩ := (q59 hbe (x + t) x).mp (Nat.add_mod_right x t)
    change Nat.fib^[d + (6 + j)] (x + t) % k = Nat.fib^[d + (6 + j)] x % k
    rw [← hobs j (x + t), ← hobs j x, hr]
    have hcore := q7 (q4 e x).1 j
    exact (H_core _ _ _ _ hcore hcore Iff.rfl).mpr
      (q129 hbe phi psi hmap _ _ _ hz (6 + j))
  have hdvd (j s : ℕ) (hs : q75 k (d + (6 + j)) s) : t ∣ s := by
    have hsB := q39 hk hs
    rw [q168 hfix (by omega), hB] at hsB
    have hs5 : 5 ∣ s := (show 5 ∣ 5 ^ b from dvd_pow_self _ (by omega)).trans hsB
    have hs24 : 24 ∣ s := by
      by_contra hs24
      let shift := (q4 e s).1
      have hshift : shift ≠ 0 := by
        intro h
        apply hs24
        exact Nat.dvd_iff_mod_eq_zero.mpr (congrArg Fin.val h)
      have hrho : ∀ a y, q2 (show 1 ≤ e by omega) (phi a y) =
          (q21 a : ZMod 5) * q2 (show 1 ≤ e by omega) y := hmap1
      have hsep (r q : Fin 24) (y z : ZMod (5 ^ e))
          (hr : q12 r) (hr0 : r ≠ 0) (hq : q12 q) (hq0 : q ≠ 0)
          (hh : H r y = H q z) :
          q2 (show 1 ≤ e by omega) y = q2 (show 1 ≤ e by omega) z := by
        have he := (H_core _ _ _ _ hr hq (by simp [hr0, hq0])).mp hh
        obtain ⟨a, ha⟩ := q10 e (r, y)
        obtain ⟨c, hc⟩ := q10 e (q, z)
        have he' := (q8 hbe a c).mp (by simpa [ha, hc] using he)
        have hfive : a ≡ c [MOD 5] := he'.of_dvd (dvd_pow_self _ (by omega))
        simpa [ha, hc] using
          (q8 (show 1 ≤ e by omega) a c).mpr hfive
      obtain ⟨r, hr⟩ := q119 phi (q2 (show 1 ≤ e by omega))
        hrho H hsep j shift hshift
      obtain ⟨z, hz⟩ := q61 (show 1 ≤ e by omega) (1 : ZMod 5)
      obtain ⟨x, hx⟩ := q10 e (r, z)
      have hx1 : q2 (show 1 ≤ e by omega) (q4 e x).2 = 1 := by simpa [hx] using hz
      have hx2 : q2 (show 1 ≤ e by omega) (q4 e (x + s)).2 = 1 := by
        have hmod : x + s ≡ x [MOD 5] := by
          simpa using (Nat.ModEq.refl x).add (Nat.modEq_zero_iff_dvd.mpr hs5)
        exact ((q8 (show 1 ≤ e by omega) (x + s) x).mpr hmod).trans hx1
      have hstep : (q4 e (x + s)).1 = r + shift := by rw [q170, hx]
      have hbad := hs x
      change Nat.fib^[d + (6 + j)] (x + s) % k = Nat.fib^[d + (6 + j)] x % k at hbad
      rw [← hobs j (x + s), ← hobs j x, hstep, hx] at hbad
      exact hr _ _ (by simpa [hx] using hx1) hx2 hbad.symm
    exact ((by decide : Nat.Coprime 24 5).pow_right b).mul_dvd_of_dvd_of_dvd hs24 hsB
  apply q64 (N := d + 6) (t := t) (by omega) (by dsimp [t]; positivity)
  · intro m hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    simpa only [Nat.add_assoc] using hp j
  · intro m hm s _ hs
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact hdvd j s (by simpa only [Nat.add_assoc] using hs)

end FibPeriod

namespace FibPeriod

open A395522Fibers

theorem q143 {k d e b : ℕ} (hk : 0 < k)
    (hcomp : q22 k (q5 e) d) (hB : rank^[d] k = 12 * 5 ^ b)
    (hfix : rank (rank^[d] k) = rank^[d] k) : q32 k := by
  apply q47 (N := d + 6) (M := q5 e)
    (by omega) (by unfold q5; positivity)
  · exact fun _ hm => q178 hcomp (by omega)
  · intro m hm t _ htM
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hdiv {v : ℕ} (hv : d ≤ v) (hper : q75 k v t) : 12 * 5 ^ b ∣ t := by
      have hd := q39 hk hper
      rwa [q168 hfix hv, hB] at hd
    constructor
    · intro hp
      have hb := hdiv (by omega) hp
      simpa only [Nat.add_assoc] using (q65 hcomp htM hb j).mpr hp
    · intro hp
      have hb := hdiv (by omega) hp
      exact (q65 hcomp htM hb j).mp (by simpa only [Nat.add_assoc] using hp)

theorem q163 (m x : ℕ) : OMA.S_oeis_a395522.iterFib m x = Nat.fib^[m] x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [OMA.S_oeis_a395522.iterFib, Function.iterate_succ_apply', ih]

theorem q136 (m k t : ℕ) :
    OMA.S_oeis_a395522.isPeriod m k t ↔ q75 k m t := by
  change (∀ x : ℕ, OMA.S_oeis_a395522.iterFib m (x+t) % k = OMA.S_oeis_a395522.iterFib m x % k) ↔
    (∀ x : ℕ, Nat.fib^[m] (x+t) % k = Nat.fib^[m] x % k)
  simp only [q163]

end FibPeriod

open FibPeriod A395522Fibers in
theorem OMA.solution : type_of% @OMA.S_oeis_a395522.main := by
  intro k hk
  have h : q32 k := by
    apply q78 hk
    · intro d e b hbe hcomp hB hb hfix
      exact q152 hk hbe hB hb hfix (phi (5 ^ e)) (phi (5 ^ b))
        (q52 hbe) (q77 (by omega)) (q68 e)
        (q33 k e d) (q83 hcomp)
    · exact fun _ _ _ _ hcomp hB hfix => q143 hk hcomp hB hfix
  simpa only [q32, q136] using h
