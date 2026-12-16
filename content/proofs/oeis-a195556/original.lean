import OMAStatements.S_oeis_a195556

namespace OMA.S_oeis_a195556

private abbrev Pair := ℕ × ℕ

private def step (q : ℕ) (p : Pair) : Pair := (q * p.1 + p.2, p.1)

-- The three complete quotients have repeating partial quotients 1, 2, 1.
private def orbit : ℕ → Pair × Pair × Pair
  | 0 => ((1, 0), (1, 0), (1, 0))
  | n + 1 => (step 1 (orbit n).2.1, step 2 (orbit n).2.2, step 1 (orbit n).1)

private abbrev pair (n : ℕ) := (orbit n).1
private noncomputable abbrev x := (1 + Real.sqrt 10) / 3
private noncomputable abbrev y := (2 + Real.sqrt 10) / 2
private noncomputable abbrev z := (2 + Real.sqrt 10) / 3

private lemma convergents (n : ℕ) :
    conv x n = pair n ∧ conv y n = (orbit n).2.1 ∧ conv z n = (orbit n).2.2 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)
  have lo : 3 < Real.sqrt 10 := by nlinarith [Real.sqrt_nonneg (10 : ℝ)]
  have hi : Real.sqrt 10 < 4 := by nlinarith [Real.sqrt_nonneg (10 : ℝ)]
  have floor (t : ℝ) (k : ℕ) (hl : (k : ℝ) ≤ t) (hr : t < k + 1) : ⌊t⌋₊ = k :=
    (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hl)).2 ⟨hl, hr⟩
  have fx : ⌊x⌋₊ = 1 := by apply floor <;> norm_num [x] <;> linarith
  have fy : ⌊y⌋₊ = 2 := by apply floor <;> norm_num [y] <;> linarith
  have fz : ⌊z⌋₊ = 1 := by apply floor <;> norm_num [z] <;> linarith
  have ex : (x - 1)⁻¹ = y := by apply inv_eq_of_mul_eq_one_right; dsimp [x,y]; nlinarith only [hs]
  have ey : (y - 2)⁻¹ = z := by apply inv_eq_of_mul_eq_one_right; dsimp [y,z]; nlinarith only [hs]
  have ez : (z - 1)⁻¹ = x := by apply inv_eq_of_mul_eq_one_right; dsimp [z,x]; nlinarith only [hs]
  induction n with
  | zero => simp [conv, pair, orbit]
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih
    simp only [conv, fx, fy, fz, Nat.cast_one, Nat.cast_ofNat, ex, ey, ez, a, b, c, pair, orbit, step, and_self]

private def good (p : Pair) := Nat.Coprime p.1 p.2 ∧ p.2 ≤ p.1

private lemma good_step (q : ℕ) (hq : 1 ≤ q) (p : Pair) (h : good p) : good (step q p) :=
  ⟨by simpa [step, add_comm, Nat.coprime_add_mul_right_left] using h.1.symm,
   by dsimp [step]; nlinarith⟩

private lemma invariant (n : ℕ) :
    good (pair n) ∧ good (orbit n).2.1 ∧ good (orbit n).2.2 := by
  induction n with
  | zero => simp [good, pair, orbit]
  | succ n ih =>
    exact ⟨good_step 1 (by decide) _ ih.2.1, good_step 2 (by decide) _ ih.2.2,
      good_step 1 (by decide) _ ih.1⟩

private def reduced (p : Pair) :=
  if (p.1 + p.2) % 2 = 1 then 2 * (p.1 * p.2) else p.1 * p.2

private lemma reduce {u v : ℕ} (h : Nat.Coprime u v) (le : v ≤ u) :
    2 * (u * v) / Nat.gcd (2 * (u * v)) (u^2 - v^2) = reduced (u,v) := by
  have hs := Nat.pow_le_pow_left le 2
  have hc := (h.pow_left 2).pow_right 2
  have shrink := Nat.coprime_pow_left_iff (by decide : 0 < 2)
  have hu := (shrink u _).1 ((Nat.coprime_self_sub_right hs).2 hc)
  have hv := (shrink v _).1 ((Nat.coprime_sub_self_right hs).2 hc.symm)
  rw [Nat.Coprime.gcd_mul_right_cancel 2 (hu.mul_left hv), Nat.gcd_rec, reduced]
  have parity (n : ℕ) : n^2 % 2 = n % 2 := by
    rw [Nat.pow_mod]; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  have pu := parity u
  have pv := parity v
  dsimp only
  split
  · rw [show (u^2 - v^2) % 2 = 1 by omega]; simp
  · rw [show (u^2 - v^2) % 2 = 0 by omega]; simp

private lemma term (n : ℕ) : a n = (reduced (pair n) : ℤ) := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [a, Nat.succ_ne_zero, if_false, (convergents (n+1)).1]
    exact_mod_cast reduce (invariant (n+1)).1.1 (invariant (n+1)).1.2

private def jump (p : Pair) : Pair := (4*p.1 + 3*p.2, 3*p.1 + 2*p.2)

private lemma three (n : ℕ) : pair (n+3) = jump (pair n) := by
  apply Prod.ext <;> simp [pair, orbit, step, jump] <;> ring

private lemma nine (p : Pair) :
    reduced (jump (jump (jump p))) + reduced p = 37 * reduced (jump (jump p)) + 37 * reduced (jump p) := by
  have parity (p : Pair) : ((jump p).1 + (jump p).2) % 2 = (p.1 + p.2) % 2 := by
    dsimp [jump]; omega
  simp only [reduced, parity]
  split <;> dsimp [jump] <;> ring

private lemma recurrence (n : ℕ) (hn : 10 ≤ n) : a n = 37*a (n-3) + 37*a (n-6) - a (n-9) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+9 := ⟨n-9, by omega⟩
  simp only [term]
  change (reduced (pair (k+6+3)) : ℤ) = 37*reduced (pair (k+3+3)) + 37*reduced (pair (k+3)) - reduced (pair k)
  simp only [three]
  have h := nine (pair k)
  omega

open PowerSeries in
private lemma series :
    (X^9-37*X^6-37*X^3+1 : PowerSeries ℤ)*mk a = X*(X^6+12*X^5+24*X^4-2*X^3+24*X^2+12*X+1) := by
  let F := mk a
  change _ * F = _
  rw [show (X^9-37*X^6-37*X^3+1)*F = F-C 37*(X^3*F)-C 37*(X^6*F)+X^9*F by
        simp only [map_ofNat]; ring,
      show (X*(X^6+12*X^5+24*X^4-2*X^3+24*X^2+12*X+1) : PowerSeries ℤ) =
        X+C 12*X^2+C 24*X^3-C 2*X^4+C 24*X^5+C 12*X^6+X^7 by simp only [map_ofNat]; ring]
  ext n
  simp only [map_add, map_sub, F, coeff_mk, coeff_X_pow_mul', coeff_X_pow, coeff_X, coeff_C_mul]
  by_cases hn : n ≤ 9
  · simp only [term]
    interval_cases n <;> decide +kernel
  · have h := recurrence n (by omega)
    split_ifs <;> omega

end OMA.S_oeis_a195556

open OMA.S_oeis_a195556 in
theorem OMA.solution : type_of% @OMA.S_oeis_a195556.main := ⟨recurrence, series⟩
