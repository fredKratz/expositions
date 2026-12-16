/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @luciusacarr (upstream commit dad371e693d3b60fefe218f8e2f4ee3172b8b9b1).
Proof from @NONO6202 (PR #208777, commit 1fecd8f0882ff2512a49c4669c517fd50397997a).
Source: https://github.com/NONO6202/open-math-agents/blob/1fecd8f0882ff2512a49c4669c517fd50397997a/proofs/oeis-a077373.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_oeis_a077373
-- Credit: @NONO6202. The elementary sieve below is independent of the
-- logarithmic-forms approach reported by @NOELOO6 in note 591330.
open OMA.S_oeis_a077373 Nat

/-!
The two decimal blocks would satisfy F_i = 10 F_j + a 10^m + b.
Modulo 832040 = 8 * 5 * 11 * 31 * 61 the Fibonacci pair repeats
after 60 steps. For m ≥ 5 the powers of ten also repeat after 60.
Only the external pair 89 survives, with very specific index residues.
Working modulo 224 = 32 * 7 then excludes these residues. All finite
tests are evaluated by the kernel.
-/
namespace OuterDigits

def test (a b i j k : ℕ) : Bool :=
  (fib i % 832040 != (10*fib j+a*10^(5+k)+b) % 832040) ||
  (a == 8 && (i == 11 || i == 49) && j % 30 == 0 && k == 56)

def check (a b : ℕ) : Bool :=
  (List.range 60).all fun i =>
    fib i % 10 != b || (List.range 60).all fun j =>
      (List.range 60).all fun k => test a b i j k

set_option maxHeartbeats 1600000 in
theorem first : check 1 3 && check 2 1 && check 3 4 && check 5 5 && check 8 9 := by
  decide +kernel

set_option maxHeartbeats 1600000 in
theorem second :
    (List.range 240).all (fun i => !(i%60 == 11 || i%60 == 49) ||
      (List.range 240).all (fun j => j%30 != 0 ||
        fib i % 224 != (10*fib j+8*10^61+9)%224)) = true := by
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

lemma powPeriod (M : ℕ) (z : 10^65 ≡ 10^5 [MOD M]) (u : ℕ) :
    10^(5+u%60) ≡ 10^(5+u) [MOD M] := by
  apply period (fun n => 10^(5+n)) _ u
  intro r
  rw [show 5+(r+60)=65+r by omega,pow_add,pow_add 10 5 r]
  exact z.mul_right (10^r)

lemma tab (a b i j k : ℕ) (ok : check a b = true) (hi : i < 60) (hj : j < 60)
    (hk : k < 60) (last : fib i % 10 = b)
    (eq : fib i ≡ 10*fib j + a*10^(5+k) + b [MOD 832040]) :
    a=8 ∧ (i=11 ∨ i=49) ∧ j%30=0 ∧ k=56 := by
  obtain h := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  simp only [last,bne_self_eq_false,Bool.false_or] at h
  have w := List.all_eq_true.mp (List.all_eq_true.mp h j (List.mem_range.mpr hj))
    k (List.mem_range.mpr hk)
  unfold Nat.ModEq at eq
  simp [test,eq] at w
  exact ⟨w.1.1.1,w.1.1.2,w.1.2,w.2⟩

lemma finalTest (i j : ℕ) (hi : i < 240) (hj : j < 240)
    (ii : i%60=11 ∨ i%60=49) (jj : j%30=0)
    (eq : fib i ≡ 10*fib j + 8*10^61 + 9 [MOD 224]) : False := by
  have w := List.all_eq_true.mp second i (List.mem_range.mpr hi)
  have good : (i%60 == 11 || i%60 == 49) = true := by simpa using ii
  simp only [good,Bool.not_true,Bool.false_or] at w
  have z := List.all_eq_true.mp w j (List.mem_range.mpr hj)
  unfold Nat.ModEq at eq
  simp [jj,eq] at z

set_option maxHeartbeats 1600000 in
lemma small : (List.range 26).all (fun i =>
    fib i ≤ 89 || (List.range 12).all (fun r =>
      fib r != external (fib i) || (List.range 26).all (fun j =>
        fib j != internal (fib i)))) = true := by
  decide +kernel

lemma outside {r a b : ℕ} (hr : r < 12) (ha : 0 < a) (hb : b < 10)
    (e : fib r = 10*a+b) : check a b = true ∧ (a=8 → b=9) := by
  have hh := first
  simp only [Bool.and_eq_true] at hh
  have cases : (a=1 ∧ b=3) ∨ (a=2 ∧ b=1) ∨ (a=3 ∧ b=4) ∨ (a=5 ∧ b=5) ∨ (a=8 ∧ b=9) := by
    interval_cases r <;> norm_num [fib_add_two] at e <;> omega
  rcases cases with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨hh.1.1.1.1,by decide⟩
  · exact ⟨hh.1.1.1.2,by decide⟩
  · exact ⟨hh.1.1.2,by decide⟩
  · exact ⟨hh.1.2,by decide⟩
  · exact ⟨hh.2,by decide⟩

set_option maxHeartbeats 1600000 in
lemma impossible {i j a b u : ℕ} (ok : check a b = true) (last : fib i % 10 = b)
    (only : a=8 → b=9) (eq : fib i = 10*fib j + a*10^(5+u) + b) : False := by
  have f := fibPeriod 832040 60 (by decide +kernel) (by decide +kernel)
  have g := powPeriod 832040 (by decide +kernel) u
  have h : fib (i%60) ≡ 10 * fib (j%60) + a * 10^(5+u%60) + b [MOD 832040] := by
    apply (f i).trans
    rw [eq]
    exact (((f j).symm.mul_left 10).add (g.symm.mul_left a)).add_right b
  have digit : fib (i%60) % 10 = b :=
    Eq.trans (show fib (i%60) % 10 = fib i % 10 from
      (f i).of_dvd (by decide : 10 ∣ 832040)) last
  obtain ⟨a8,ii,jj,kk⟩ := tab _ _ _ _ _ ok (mod_lt _ (by decide)) (mod_lt _ (by decide))
    (mod_lt _ (by decide)) digit h
  have b9 := only a8
  rw [a8,b9] at eq
  have f' := fibPeriod 224 240 (by decide +kernel) (by decide +kernel)
  have g' := powPeriod 224 (by decide +kernel) u
  rw [kk] at g'
  refine finalTest (i%240) (j%240) (mod_lt _ (by decide)) (mod_lt _ (by decide)) ?_ ?_ ?_
  · rwa [mod_mod_of_dvd _ (by decide : 60 ∣ 240)]
  · rw [mod_mod_of_dvd _ (by decide : 30 ∣ 240)]
    rwa [mod_mod_of_dvd _ (by decide : 30 ∣ 60)] at jj
  · apply (f' i).trans
    rw [eq]
    exact (((f' j).symm.mul_left 10).add (g'.symm.mul_left 8)).add_right 9

theorem bound {i r j : ℕ} (ex : fib r = external (fib i))
    (inn : fib j = internal (fib i)) : fib i ≤ 89 := by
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
  have hb : b < 10 := Nat.mod_lt _ (by decide)
  have digitEq := ex
  rw [external,if_neg (by omega)] at digitEq
  change fib r = 10*a+b at digitEq
  have hr : r < 12 := by
    by_contra! bad
    have h := fib_mono bad
    have z : fib 12 = 144 := by decide +kernel
    omega
  by_cases short : m < 5
  · have h : fib i < 100000 := hi.trans_le
      (by have := Nat.pow_le_pow_right (by decide : 0 < 10) (show m ≤ 4 by omega); omega)
    have cut (k : ℕ) (hk : fib k < 100000) : k < 26 := by
      by_contra! bad
      have := fib_mono bad
      have z : fib 26 = 121393 := by decide +kernel
      omega
    have hj : fib j < 100000 := by
      rw [inn,internal]
      exact lt_of_le_of_lt ((Nat.div_le_self ..).trans (Nat.mod_le ..)) h
    have z := List.all_eq_true.mp small i (List.mem_range.mpr (cut i h))
    simp only [decide_eq_false large.not_ge,Bool.false_or] at z
    have w := List.all_eq_true.mp z r (List.mem_range.mpr hr)
    simp only [ex,bne_self_eq_false,Bool.false_or] at w
    have t := List.all_eq_true.mp w j (List.mem_range.mpr (cut j hj))
    simp [inn] at t
  obtain ⟨ok,only⟩ := outside hr ha hb digitEq
  apply impossible (u:=m-5) (j:=j) ok (show fib i % 10 = b from rfl) only
  rw [show 5+(m-5)=m by omega,inn,internal]
  change fib i = 10*(fib i % 10^m / 10) + (fib i / 10^m)*10^m + fib i % 10
  have e := Nat.mod_add_div (fib i % 10^m) 10
  rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega : m ≠ 0))] at e
  have e' := Nat.mod_add_div (fib i) (10^m)
  rw [mul_comm (10^m)] at e'
  omega
end OuterDigits

theorem OMA.solution : type_of% @OMA.S_oeis_a077373.main := by
  apply (Set.finite_Iic 89).subset
  rintro n ⟨⟨i,rfl⟩,⟨r,hr⟩,⟨j,hj⟩⟩
  exact OuterDigits.bound hr hj
