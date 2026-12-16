/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @luciusacarr (upstream commit 23f752db7daa295bf8bfc2fc68e7c180320c28b4).
Proof from @NONO6202 (PR #208777, commit 1fecd8f0882ff2512a49c4669c517fd50397997a).
Source: https://github.com/NONO6202/open-math-agents/blob/1fecd8f0882ff2512a49c4669c517fd50397997a/proofs/oeis-a077371.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_oeis_a077371

-- Credit: @NONO6202. Independent elementary proof of the bound reported
-- by @NOELOO6 using logarithmic forms in note 591330 on A077373.
open OMA.S_oeis_a077371 Nat

/-!
# A modular sieve for Fibonacci numbers with Fibonacci interiors

For m ≥ 6 write F_i = 10 F_j + a 10^m + b where b = F_i mod 10.
Work at three precision levels. The triples below give the modulus,
a period for both Fibonacci indices, and a period for m starting at 6.
* 832040 = 8·5·11·31·61, 60, 60
* 2213344 = 32·7·41·241, 240, 60
* 102464 = 64·1601, 480, 600

Only the first level uses all residues. The second and third tests lift
only surviving residues, without requiring the moduli to divide each other.
-/
namespace InnerDigits

def miss (M a b i j k : ℕ) : Bool :=
  fib i % M != (10*fib j+a*10^(6+k)+b) % M

def lifts (a b i j k : ℕ) : Bool :=
  (List.range 2).all fun r => (List.range 2).all fun s =>
    (List.range 10).all fun t =>
      miss 102464 a b (i+240*r) (j+240*s) (k+60*t)

def middle (a b i j k : ℕ) : Bool :=
  (List.range 4).all fun r => (List.range 4).all fun s =>
    miss 2213344 a b (i+60*r) (j+60*s) k ||
      lifts a b (i+60*r) (j+60*s) k

def early (a b i j : ℕ) : Bool :=
  (fib i % 8 != (10*fib j + b) % 8) ||
  ((fib i % 11 != (10*fib j+a+b) % 11) &&
   (fib i % 11 != (10*fib j+a*10+b) % 11))

def test (a : ℕ) : Bool :=
  (List.range 60).all fun i => (List.range 60).all fun j =>
    let b := fib i % 10
    early a b i j || (List.range 60).all fun k =>
      miss 832040 a b i j k || middle a b i j k

set_option maxHeartbeats 6000000 in
lemma sieve : (List.range 9).all (fun d => test (d+1)) = true := by
  decide +kernel

lemma period (f : ℕ → ℕ) {M t : ℕ} (h : ∀ r, f (r+t) ≡ f r [MOD M]) (i : ℕ) :
    f (i%t) ≡ f i [MOD M] := by
  have aux (r q : ℕ) : f r ≡ f (r+t*q) [MOD M] := by
    induction q with
    | zero => simp; exact Nat.ModEq.refl _
    | succ q ih =>
      rw [Nat.mul_succ,← add_assoc]
      exact ih.trans (h _).symm
  simpa only [Nat.mod_add_div] using aux (i%t) (i/t)

lemma fibPeriod (M t : ℕ) (z : fib t ≡ 0 [MOD M]) (o : fib (t+1) ≡ 1 [MOD M])
    (i : ℕ) : fib (i%t) ≡ fib i [MOD M] := by
  apply period fib _ i
  intro r
  induction r using Nat.twoStepInduction with
  | zero => simpa using z
  | one => simpa [add_comm] using o
  | more n ih ih' =>
    rw [show n+2+t=n+t+2 by omega,fib_add_two,fib_add_two (n:=n)]
    rw [show n+1+t=n+t+1 by omega] at ih'
    exact ih.add ih'

lemma matchMod (M t s : ℕ) (z : fib t ≡ 0 [MOD M]) (o : fib (t+1) ≡ 1 [MOD M])
    (p : 10^(6+s) ≡ 10^6 [MOD M]) {i j a b u : ℕ}
    (eq : fib i = 10*fib j + a*10^(6+u) + b) :
    miss M a b (i%t) (j%t) (u%s) = false := by
  have f := fibPeriod M t z o
  have g : 10^(6+u%s) ≡ 10^(6+u) [MOD M] := by
    apply period (fun n => 10^(6+n)) _ u
    intro r
    rw [show 6+(r+s)=6+s+r by omega,pow_add,pow_add 10 6 r]
    exact p.mul_right (10^r)
  have h : fib (i%t) ≡ 10*fib (j%t)+a*10^(6+u%s)+b [MOD M] := by
    apply (f i).trans
    rw [eq]
    exact (((f j).symm.mul_left 10).add (g.symm.mul_left a)).add_right b
  unfold Nat.ModEq at h
  simp [miss,h]

lemma passes {a b i j k : ℕ} (hk : k < 60) (h : miss 832040 a b i j k = false) :
    early a b i j = false := by
  have he : fib i ≡ 10*fib j+a*10^(6+k)+b [MOD 832040] := by
    simpa [miss,Nat.ModEq] using h
  have tab : (List.range 60).all (fun r =>
      10^(6+r)%8 == 0 && (10^(6+r)%11 == 1 || 10^(6+r)%11 == 10)) = true := by
    decide +kernel
  have hh := List.all_eq_true.mp tab k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hh
  have e8 := he.of_dvd (by decide : 8 ∣ 832040)
  have e11 := he.of_dvd (by decide : 11 ∣ 832040)
  have aux (M c : ℕ) (e : fib i ≡ 10*fib j+a*10^(6+k)+b [MOD M])
      (pow : 10^(6+k) ≡ c [MOD M]) : fib i % M = (10*fib j+a*c+b)%M :=
    e.trans (((pow.mul_left a).add_left (10*fib j)).add_right b)
  have x := aux 8 0 e8 hh.1
  simp only [mul_zero,add_zero] at x
  rcases hh.2 with h1|h10
  · have y := aux 11 1 e11 h1
    rw [mul_one] at y
    simp [early,x,y]
  · simp [early,x,aux 11 10 e11 h10]

set_option maxHeartbeats 2000000 in
lemma impossible {i j a b u : ℕ} (ha : 0 < a) (ax : a < 10) (last : fib i % 10 = b)
    (eq : fib i = 10*fib j + a*10^(6+u) + b) : False := by
  have h0 := matchMod 832040 60 60 (by decide +kernel) (by decide +kernel) (by decide +kernel) eq
  have h1 := matchMod 2213344 240 60 (by decide +kernel) (by decide +kernel) (by decide +kernel) eq
  have h2 := matchMod 102464 480 600 (by decide +kernel) (by decide +kernel) (by decide +kernel) eq
  have digit : fib (i%60) % 10 = b := Eq.trans
    ((fibPeriod 832040 60 (by decide +kernel) (by decide +kernel) i).of_dvd
      (by decide : 10 ∣ 832040)) last
  have w : test a = true := by
    have u' := List.all_eq_true.mp sieve (a-1) (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel ha] using u'
  have v := List.all_eq_true.mp (List.all_eq_true.mp w (i%60)
    (List.mem_range.mpr (by omega))) (j%60) (List.mem_range.mpr (by omega))
  simp only [digit,passes (by omega : u%60 < 60) h0,Bool.false_or] at v
  have z := List.all_eq_true.mp v (u%60) (List.mem_range.mpr (by omega))
  simp only [h0,Bool.false_or] at z
  have y := List.all_eq_true.mp (List.all_eq_true.mp z (i%240/60)
    (List.mem_range.mpr (by omega))) (j%240/60) (List.mem_range.mpr (by omega))
  rw [show i%60+60*(i%240/60)=i%240 by omega,show j%60+60*(j%240/60)=j%240 by omega,
    h1,Bool.false_or] at y
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp y (i%480/240)
    (List.mem_range.mpr (by omega))) (j%480/240) (List.mem_range.mpr (by omega)))
    (u%600/60) (List.mem_range.mpr (by omega))
  rw [show i%240+240*(i%480/240)=i%480 by omega,show j%240+240*(j%480/240)=j%480 by omega,
    show u%60+60*(u%600/60)=u%600 by omega,h2] at t
  contradiction

set_option maxHeartbeats 1600000 in
lemma small : (List.range 31).all (fun i =>
    fib i ≤ 987 || (List.range 31).all (fun j => fib j != internal (fib i))) = true := by
  decide +kernel

theorem bound {i j : ℕ} (inn : fib j = internal (fib i)) : fib i ≤ 987 := by
  by_contra! large
  let m := (digits 10 (fib i)).length - 1
  have hi := Nat.lt_base_pow_length_digits (m:=fib i) (b:=10) (by decide)
  have lo := Nat.base_pow_length_digits_le 10 (fib i) (by decide) (by omega)
  have len : (digits 10 (fib i)).length = m+1 := by
    have p : (digits 10 (fib i)).length ≠ 0 := by
      intro z; rw [z,pow_zero] at hi; omega
    unfold m; omega
  rw [len,pow_succ] at hi lo
  let a := fib i / 10^m
  let b := fib i % 10
  have ha : 0 < a := (Nat.le_div_iff_mul_le (by positivity : 0 < 10^m)).mpr (by omega)
  have ax : a < 10 := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10^m)).mpr (by omega)
  by_cases short : m < 6
  · have h : fib i < 1000000 := hi.trans_le
      (by have := Nat.pow_le_pow_right (by decide : 0 < 10) (show m ≤ 5 by omega); omega)
    have cut (k : ℕ) (hk : fib k < 1000000) : k < 31 := by
      by_contra! bad
      have := fib_mono bad
      have z : fib 31 = 1346269 := by decide +kernel
      omega
    have hj : fib j < 1000000 := by
      rw [inn,internal]
      exact lt_of_le_of_lt ((Nat.div_le_self ..).trans (Nat.mod_le ..)) h
    have z := List.all_eq_true.mp small i (List.mem_range.mpr (cut i h))
    simp only [decide_eq_false large.not_ge,Bool.false_or] at z
    have t := List.all_eq_true.mp z j (List.mem_range.mpr (cut j hj))
    simp [inn] at t
  apply impossible (u:=m-6) (j:=j) ha ax (show fib i % 10 = b from rfl)
  rw [show 6+(m-6)=m by omega,inn,internal]
  change fib i = 10*(fib i % 10^m / 10) + (fib i / 10^m)*10^m + fib i % 10
  have e := Nat.mod_add_div (fib i % 10^m) 10
  rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega : m ≠ 0))] at e
  have e' := Nat.mod_add_div (fib i) (10^m)
  rw [mul_comm (10^m)] at e'
  omega
end InnerDigits

theorem OMA.solution : type_of% @OMA.S_oeis_a077371.main := by
  apply (Set.finite_Iic 987).subset
  rintro n ⟨⟨i,rfl⟩,⟨j,hj⟩⟩
  exact InnerDigits.bound hj
