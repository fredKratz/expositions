import OMAStatements.S_oeis_a026201
import Mathlib

/-!
Proof of Barker's conjectures for A026201 (position of n in A026200).

Plan.
* `inv`: an invariant of every stage of the A026166 process. A position q that is 0 mod 3 is
  written exactly by the step for 2q - 2; a position q = 3j + 1 is written exactly by the step
  for 2j + 1; a position that is 2 mod 3 never holds a value that is 1 mod 3.
* Hence the terms of A026166 that are 1 mod 3 sit exactly at the positions p >= 1 with
  p = 0 (mod 3) or p = 1 (mod 9) (`P_iff`), and `Nat.nth` of that set is computed through
  `Nat.count` on one period of length 9 (`nth_Q`).
* `A200_vals`: A026200(4q+1) = 2q+1, A026200(4q+2) = 6q+2, A026200(4q+3) = 6q+4,
  A026200(4q+4) = 6q+6; `a_vals` inverts this.
* Controls `a1` ... `a12`: the entry's first listed terms 1, 2, 5, 3, 9, 4, 13, 6, 17, 7, 21, 8.
* The recurrence follows by cases, the generating function by comparing coefficients.
-/

open OMA.S_oeis_a026201

namespace Pa026201

/-! ### The process, one step at a time -/

theorem place_apply (n : ℕ) (f : ℕ → ℕ) (q : ℕ) :
    place n f q = if f (n - (n - 1) / 2) = 0 then (if q = n - (n - 1) / 2 then n else f q)
      else (if q = n + (n - 1) / 2 then n else f q) := by
  unfold place
  by_cases h : f (n - (n - 1) / 2) = 0
  · rw [if_pos h, if_pos h, Function.update_apply]
  · rw [if_neg h, if_neg h, Function.update_apply]

theorem stage_succ (k : ℕ) : stage (k + 1) = place (k + 2) (stage k) := rfl

theorem stage_ne_zero_succ (k q : ℕ) (h : stage k q ≠ 0) : stage (k + 1) q ≠ 0 := by
  rw [stage_succ, place_apply]
  split_ifs <;> omega

/-- Position p >= 2 is defined once the number 2p - 2 has been placed. -/
theorem fill (k : ℕ) : ∀ p, 2 ≤ p → 2 * p ≤ k + 3 → stage k p ≠ 0 := by
  induction k with
  | zero => intro p hp h; omega
  | succ k ih =>
    intro p hp h
    by_cases h2 : 2 * p ≤ k + 3
    · exact stage_ne_zero_succ k p (ih p hp h2)
    · have hL : k + 2 - (k + 2 - 1) / 2 = p := by omega
      rw [stage_succ, place_apply, hL]
      split_ifs <;> omega

/-- The step for an even number 2t + 2. -/
theorem stage_even (t q : ℕ) : stage (2 * t + 1) q =
    if stage (2 * t) (t + 2) = 0 then (if q = t + 2 then 2 * t + 2 else stage (2 * t) q)
    else (if q = 3 * t + 2 then 2 * t + 2 else stage (2 * t) q) := by
  have h : stage (2 * t + 1) q = place (2 * t + 2) (stage (2 * t)) q := rfl
  have hL : 2 * t + 2 - (2 * t + 2 - 1) / 2 = t + 2 := by omega
  have hR : 2 * t + 2 + (2 * t + 2 - 1) / 2 = 3 * t + 2 := by omega
  rw [h, place_apply, hL, hR]

/-- The step for an odd number 2t + 3: its left position t + 2 is always taken. -/
theorem stage_odd (t q : ℕ) : stage (2 * t + 2) q =
    if q = 3 * t + 4 then 2 * t + 3 else stage (2 * t + 1) q := by
  have h : stage (2 * t + 2) q = place (2 * t + 3) (stage (2 * t + 1)) q := rfl
  have hL : 2 * t + 3 - (2 * t + 3 - 1) / 2 = t + 2 := by omega
  have hR : 2 * t + 3 + (2 * t + 3 - 1) / 2 = 3 * t + 4 := by omega
  rw [h, place_apply, hL, hR, if_neg (fill (2 * t + 1) (t + 2) (by omega) (by omega))]

/-! ### The invariant -/

/-- The invariant of stage k, position by position. -/
def Inv (k : ℕ) : Prop := ∀ q : ℕ,
  (q % 3 = 0 → 1 ≤ q → stage k q = if 2 * q ≤ k + 3 then 2 * q - 2 else 0) ∧
  (q % 3 = 1 → stage k q = if 2 * (q / 3) ≤ k then 2 * (q / 3) + 1 else 0) ∧
  (q % 3 = 2 → stage k q % 3 ≠ 1)

theorem zero_imp {k : ℕ} (ih : Inv k) (q : ℕ) (h1 : q % 3 = 1) (hz : stage k q = 0) :
    k < 2 * (q / 3) := by
  have h := (ih q).2.1 h1
  rw [hz] at h
  split_ifs at h
  omega

theorem nz_imp {k : ℕ} (ih : Inv k) (q : ℕ) (h0 : q % 3 = 0) (h1 : 1 ≤ q)
    (hz : stage k q ≠ 0) : 2 * q ≤ k + 3 := by
  have h := (ih q).1 h0 h1
  by_contra hc
  rw [if_neg hc] at h
  exact hz h

theorem inv_zero : Inv 0 := by
  intro q
  have h : stage 0 q = if q = 1 then 1 else 0 := rfl
  rw [h]
  refine ⟨fun h0 h1 => ?_, fun h1 => ?_, fun h2 => ?_⟩
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega

theorem inv_even (t : ℕ) (ih : Inv (2 * t)) : Inv (2 * t + 1) := by
  intro q
  have e := stage_even t q
  have zL := zero_imp ih (t + 2)
  have nL := nz_imp ih (t + 2)
  obtain ⟨hA, hB, hC⟩ := ih q
  by_cases hz : stage (2 * t) (t + 2) = 0
  · rw [if_pos hz] at e
    by_cases hq : q = t + 2
    · rw [if_pos hq] at e
      refine ⟨fun h0 h1 => ?_, fun h1 => ?_, fun h2 => ?_⟩
      · rw [e]; split_ifs <;> omega
      · exfalso
        have := zL (by omega) hz
        omega
      · rw [e]; omega
    · rw [if_neg hq] at e
      rw [e]
      refine ⟨fun h0 h1 => ?_, fun h1 => ?_, fun h2 => hC h2⟩
      · rw [hA h0 h1]; split_ifs <;> omega
      · rw [hB h1]; split_ifs <;> omega
  · rw [if_neg hz] at e
    by_cases hq : q = 3 * t + 2
    · rw [if_pos hq] at e
      refine ⟨fun h0 h1 => by omega, fun h1 => by omega, fun h2 => ?_⟩
      rw [e]
      intro hc
      have := nL (by omega) (by omega) hz
      omega
    · rw [if_neg hq] at e
      rw [e]
      refine ⟨fun h0 h1 => ?_, fun h1 => ?_, fun h2 => hC h2⟩
      · have hne : q ≠ t + 2 := by
          intro hc
          have := nL (by omega) (by omega) hz
          omega
        rw [hA h0 h1]; split_ifs <;> omega
      · rw [hB h1]; split_ifs <;> omega

theorem inv_odd (t : ℕ) (ih : Inv (2 * t + 1)) : Inv (2 * t + 2) := by
  intro q
  obtain ⟨hA, hB, hC⟩ := ih q
  rw [stage_odd]
  by_cases hq : q = 3 * t + 4
  · rw [if_pos hq]
    refine ⟨fun h0 h1 => by omega, fun h1 => ?_, fun h2 => by omega⟩
    split_ifs <;> omega
  · rw [if_neg hq]
    refine ⟨fun h0 h1 => ?_, fun h1 => ?_, hC⟩
    · rw [hA h0 h1]; split_ifs <;> omega
    · rw [hB h1]; split_ifs <;> omega

theorem inv (k : ℕ) : Inv k := by
  induction k with
  | zero => exact inv_zero
  | succ k ih =>
    rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
    · exact inv_even t ih
    · exact inv_odd t ih

/-! ### A026166 at the positions that matter -/

theorem A166_mod0 (p : ℕ) (h : p % 3 = 0) (h1 : 1 ≤ p) : A026166 p = 2 * p - 2 := by
  have h2 := (inv (2 * p) p).1 h h1
  unfold A026166
  rw [h2, if_pos (by omega)]

theorem A166_mod1 (p : ℕ) (h : p % 3 = 1) : A026166 p = 2 * (p / 3) + 1 := by
  have h2 := (inv (2 * p) p).2.1 h
  unfold A026166
  rw [h2, if_pos (by omega)]

theorem A166_mod2 (p : ℕ) (h : p % 3 = 2) : A026166 p % 3 ≠ 1 :=
  (inv (2 * p) p).2.2 h

/-- The positions p >= 1 with p = 0 (mod 3) or p = 1 (mod 9). -/
abbrev Q (p : ℕ) : Prop := 1 ≤ p ∧ (p % 3 = 0 ∨ p % 9 = 1)

instance : DecidablePred Q := fun p =>
  inferInstanceAs (Decidable (1 ≤ p ∧ (p % 3 = 0 ∨ p % 9 = 1)))

theorem P_iff (p : ℕ) : (1 ≤ p ∧ A026166 p % 3 = 1) ↔ Q p := by
  have h3 : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h3 with h | h | h
  · constructor
    · rintro ⟨h1, -⟩
      exact ⟨h1, Or.inl h⟩
    · rintro ⟨h1, -⟩
      refine ⟨h1, ?_⟩
      rw [A166_mod0 p h h1]
      omega
  · rw [A166_mod1 p h]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩
  · have h4 := A166_mod2 p h
    constructor
    · rintro ⟨h1, h2⟩
      exact absurd h2 h4
    · rintro ⟨h1, h2⟩
      omega

theorem hP : (fun p => 1 ≤ p ∧ A026166 p % 3 = 1) = Q := by
  funext p
  exact propext (P_iff p)

theorem nthP (m : ℕ) : Nat.nth (fun p => 1 ≤ p ∧ A026166 p % 3 = 1) m = Nat.nth Q m :=
  congrArg (fun P => Nat.nth P m) hP

/-! ### Counting the positions, one period of 9 at a time -/

theorem cnt_pos {n c : ℕ} (h : Nat.count Q n = c) (hq : Q n) : Nat.count Q (n + 1) = c + 1 := by
  rw [Nat.count_succ, h, if_pos hq]

theorem cnt_neg {n c : ℕ} (h : Nat.count Q n = c) (hq : ¬ Q n) : Nat.count Q (n + 1) = c := by
  rw [Nat.count_succ, h, if_neg hq, Nat.add_zero]

theorem count_period (q : ℕ) (h0 : Nat.count Q (9 * q + 1) = 4 * q) :
    Nat.count Q (9 * q + 3) = 4 * q + 1 ∧ Nat.count Q (9 * q + 6) = 4 * q + 2 ∧
    Nat.count Q (9 * q + 9) = 4 * q + 3 ∧ Nat.count Q (9 * q + 10) = 4 * q + 4 := by
  have h1 := cnt_pos h0 (show Q (9 * q + 1) from ⟨by omega, by omega⟩)
  have h2 := cnt_neg h1 (show ¬ Q (9 * q + 1 + 1) from fun h => by obtain ⟨h1, h2⟩ := h; omega)
  have h3 := cnt_pos h2 (show Q (9 * q + 1 + 1 + 1) from ⟨by omega, by omega⟩)
  have h4 := cnt_neg h3 (show ¬ Q (9 * q + 1 + 1 + 1 + 1) from
    fun h => by obtain ⟨h1, h2⟩ := h; omega)
  have h5 := cnt_neg h4 (show ¬ Q (9 * q + 1 + 1 + 1 + 1 + 1) from
    fun h => by obtain ⟨h1, h2⟩ := h; omega)
  have h6 := cnt_pos h5 (show Q (9 * q + 1 + 1 + 1 + 1 + 1 + 1) from ⟨by omega, by omega⟩)
  have h7 := cnt_neg h6 (show ¬ Q (9 * q + 1 + 1 + 1 + 1 + 1 + 1 + 1) from
    fun h => by obtain ⟨h1, h2⟩ := h; omega)
  have h8 := cnt_neg h7 (show ¬ Q (9 * q + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) from
    fun h => by obtain ⟨h1, h2⟩ := h; omega)
  have h9 := cnt_pos h8 (show Q (9 * q + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) from
    ⟨by omega, by omega⟩)
  exact ⟨h2, h5, h8, h9⟩

theorem count_Q (q : ℕ) : Nat.count Q (9 * q + 1) = 4 * q := by
  induction q with
  | zero => exact cnt_neg (Nat.count_zero Q) (fun h => by obtain ⟨h1, h2⟩ := h; omega)
  | succ q ih =>
    have h := (count_period q ih).2.2.2
    have e : 9 * (q + 1) + 1 = 9 * q + 10 := by ring
    rw [e, h]
    ring

theorem nth_Q (q : ℕ) : Nat.nth Q (4 * q) = 9 * q + 1 ∧ Nat.nth Q (4 * q + 1) = 9 * q + 3 ∧
    Nat.nth Q (4 * q + 2) = 9 * q + 6 ∧ Nat.nth Q (4 * q + 3) = 9 * q + 9 := by
  have h0 := count_Q q
  obtain ⟨h1, h2, h3, -⟩ := count_period q h0
  have n0 := Nat.nth_count (p := Q) (n := 9 * q + 1) ⟨by omega, by omega⟩
  have n1 := Nat.nth_count (p := Q) (n := 9 * q + 3) ⟨by omega, by omega⟩
  have n2 := Nat.nth_count (p := Q) (n := 9 * q + 6) ⟨by omega, by omega⟩
  have n3 := Nat.nth_count (p := Q) (n := 9 * q + 9) ⟨by omega, by omega⟩
  rw [h0] at n0
  rw [h1] at n1
  rw [h2] at n2
  rw [h3] at n3
  exact ⟨n0, n1, n2, n3⟩

/-! ### A026200 and its inverse -/

theorem A200_vals (q : ℕ) : A026200 (4 * q + 1) = 2 * q + 1 ∧ A026200 (4 * q + 2) = 6 * q + 2 ∧
    A026200 (4 * q + 3) = 6 * q + 4 ∧ A026200 (4 * q + 4) = 6 * q + 6 := by
  obtain ⟨n0, n1, n2, n3⟩ := nth_Q q
  have e0 : 4 * q + 1 - 1 = 4 * q := by omega
  have e1 : 4 * q + 2 - 1 = 4 * q + 1 := by omega
  have e2 : 4 * q + 3 - 1 = 4 * q + 2 := by omega
  have e3 : 4 * q + 4 - 1 = 4 * q + 3 := by omega
  unfold A026200
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [nthP, e0, n0, A166_mod1 (9 * q + 1) (by omega)]; omega
  · rw [nthP, e1, n1, A166_mod0 (9 * q + 3) (by omega) (by omega)]; omega
  · rw [nthP, e2, n2, A166_mod0 (9 * q + 6) (by omega) (by omega)]; omega
  · rw [nthP, e3, n3, A166_mod0 (9 * q + 9) (by omega) (by omega)]; omega

/-- Every index k >= 1 is recovered from the value A026200(k). -/
theorem key (k : ℕ) (hk : 1 ≤ k) : ∃ v, A026200 k = v ∧ 1 ≤ v ∧
    ((v % 2 = 1 ∧ k = 2 * v - 1) ∨
      (v % 2 = 0 ∧ k = 4 * ((v / 2 - 1) / 3) + 2 + (v / 2 - 1) % 3)) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ k = 4 * q + r + 1 :=
    ⟨(k - 1) / 4, (k - 1) % 4, by omega, by omega⟩
  obtain ⟨v0, v1, v2, v3⟩ := A200_vals q
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr' with rfl | rfl | rfl | rfl
  · exact ⟨_, v0, by omega, by omega⟩
  · exact ⟨_, v1, by omega, by omega⟩
  · exact ⟨_, v2, by omega, by omega⟩
  · exact ⟨_, v3, by omega, by omega⟩

theorem a_eq (n k0 : ℕ) (h0 : 1 ≤ k0) (hv : A026200 k0 = n) : a n = k0 := by
  unfold a
  apply le_antisymm
  · exact Nat.sInf_le (show k0 ∈ {k : ℕ | 1 ≤ k ∧ A026200 k = n} from ⟨h0, hv⟩)
  · refine le_csInf (show Set.Nonempty {k : ℕ | 1 ≤ k ∧ A026200 k = n} from ⟨k0, h0, hv⟩) ?_
    rintro k ⟨hk, hkv⟩
    obtain ⟨v, e, hv1, hc⟩ := key k hk
    obtain ⟨v', e', hv1', hc'⟩ := key k0 h0
    rw [hkv] at e
    rw [hv] at e'
    omega

theorem a_vals (q : ℕ) : a (2 * q + 1) = 4 * q + 1 ∧ a (6 * q + 2) = 4 * q + 2 ∧
    a (6 * q + 4) = 4 * q + 3 ∧ a (6 * q + 6) = 4 * q + 4 := by
  obtain ⟨v0, v1, v2, v3⟩ := A200_vals q
  exact ⟨a_eq (2 * q + 1) (4 * q + 1) (by omega) v0, a_eq (6 * q + 2) (4 * q + 2) (by omega) v1,
    a_eq (6 * q + 4) (4 * q + 3) (by omega) v2, a_eq (6 * q + 6) (4 * q + 4) (by omega) v3⟩

/-! ### Controls: the entry's first listed terms 1, 2, 5, 3, 9, 4, 13, 6, 17, 7, 21, 8 -/

theorem a1 : a 1 = 1 := (a_vals 0).1
theorem a2 : a 2 = 2 := (a_vals 0).2.1
theorem a3 : a 3 = 5 := (a_vals 1).1
theorem a4 : a 4 = 3 := (a_vals 0).2.2.1
theorem a5 : a 5 = 9 := (a_vals 2).1
theorem a6 : a 6 = 4 := (a_vals 0).2.2.2
theorem a7 : a 7 = 13 := (a_vals 3).1
theorem a8 : a 8 = 6 := (a_vals 1).2.1
theorem a9 : a 9 = 17 := (a_vals 4).1
theorem a10 : a 10 = 7 := (a_vals 1).2.2.1
theorem a11 : a 11 = 21 := (a_vals 5).1
theorem a12 : a 12 = 8 := (a_vals 1).2.2.2

/-! ### The closed form, the recurrence and the generating function -/

theorem a_closed (n : ℕ) (hn : 1 ≤ n) :
    (n % 2 = 1 → a n = 2 * n - 1) ∧
    (n % 2 = 0 → a n = 4 * ((n / 2 - 1) / 3) + 2 + (n / 2 - 1) % 3) := by
  constructor
  · intro h
    obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 1 := ⟨n / 2, by omega⟩
    rw [(a_vals q).1]
    omega
  · intro h
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ n = 6 * q + 2 * r + 2 :=
      ⟨(n - 2) / 6, ((n - 2) % 6) / 2, by omega, by omega⟩
    obtain ⟨-, v1, v2, v3⟩ := a_vals q
    have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr' with rfl | rfl | rfl
    · have e : 6 * q + 2 * 0 + 2 = 6 * q + 2 := by omega
      rw [e, v1]
      omega
    · have e : 6 * q + 2 * 1 + 2 = 6 * q + 4 := by omega
      rw [e, v2]
      omega
    · have e : 6 * q + 2 * 2 + 2 = 6 * q + 6 := by omega
      rw [e, v3]
      omega

theorem recur (n : ℕ) (hn : 8 < n) : (a n : ℤ) = a (n - 2) + a (n - 6) - a (n - 8) := by
  obtain ⟨h1, h2⟩ := a_closed n (by omega)
  obtain ⟨h3, h4⟩ := a_closed (n - 2) (by omega)
  obtain ⟨h5, h6⟩ := a_closed (n - 6) (by omega)
  obtain ⟨h7, h8⟩ := a_closed (n - 8) (by omega)
  have hnat : a n + a (n - 8) = a (n - 2) + a (n - 6) := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have e1 := h2 h
      have e2 := h4 (by omega)
      have e3 := h6 (by omega)
      have e4 := h8 (by omega)
      omega
    · have e1 := h1 h
      have e2 := h3 (by omega)
      have e3 := h5 (by omega)
      have e4 := h7 (by omega)
      omega
  omega

open PowerSeries in
theorem gf :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
        ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) ^ 2 *
          (1 - PowerSeries.X + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      PowerSeries.X * (1 + 2 * PowerSeries.X + 4 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 +
        4 * PowerSeries.X ^ 4 + PowerSeries.X ^ 5 + 3 * PowerSeries.X ^ 6) := by
  have hden : ((1 - X) ^ 2 * (1 + X) ^ 2 * (1 - X + X ^ 2) * (1 + X + X ^ 2) : PowerSeries ℤ) =
      1 - X ^ 2 - X ^ 6 + X ^ 8 := by ring
  have hnum : (X * (1 + 2 * X + 4 * X ^ 2 + X ^ 3 + 4 * X ^ 4 + X ^ 5 + 3 * X ^ 6) :
      PowerSeries ℤ) = X ^ 1 + (X ^ 2 + X ^ 2) + (X ^ 3 + X ^ 3 + X ^ 3 + X ^ 3) + X ^ 4 +
        (X ^ 5 + X ^ 5 + X ^ 5 + X ^ 5) + X ^ 6 + (X ^ 7 + X ^ 7 + X ^ 7) := by ring
  rw [hden, hnum]
  ext n
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_mul_X_pow', coeff_mk,
    coeff_X_pow]
  by_cases hn : 8 < n
  · have hr := recur n hn
    have c0 : ¬ n = 0 := by omega
    have c1 : 2 ≤ n := by omega
    have c2 : ¬ n - 2 = 0 := by omega
    have c3 : 6 ≤ n := by omega
    have c4 : ¬ n - 6 = 0 := by omega
    have c5 : 8 ≤ n := by omega
    have c6 : ¬ n - 8 = 0 := by omega
    have d1 : ¬ n = 1 := by omega
    have d2 : ¬ n = 2 := by omega
    have d3 : ¬ n = 3 := by omega
    have d4 : ¬ n = 4 := by omega
    have d5 : ¬ n = 5 := by omega
    have d6 : ¬ n = 6 := by omega
    have d7 : ¬ n = 7 := by omega
    simp only [c0, c1, c2, c3, c4, c5, c6, d1, d2, d3, d4, d5, d6, d7, ↓reduceIte]
    omega
  · have hn' : n ≤ 8 := by omega
    interval_cases n <;> norm_num [a1, a2, a3, a4, a5, a6, a7, a8]

end Pa026201

theorem OMA.solution : type_of% @OMA.S_oeis_a026201.main :=
  ⟨Pa026201.gf, Pa026201.recur⟩
