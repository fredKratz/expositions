import OMAStatements.S_oeis_a355149
import Mathlib

namespace OMA.A355149Proof

open OMA.S_oeis_a355149

/-- If the removed cofactor divides a power of the previous increment, every
admissible divisor divides the factor that remains. -/
private theorem divisor_certificate {c w v e : ℕ} (hc : 0 < c) (hw : 0 < w)
    (hcop : w.Coprime v) (hdiv : c ∣ v ^ e) :
    greatestCoprimeDivisor (c * w) v = w := by
  unfold greatestCoprimeDivisor
  apply le_antisymm
  · apply Finset.sup_le
    intro d hd
    obtain ⟨hm, hdv⟩ := Finset.mem_filter.mp hd
    have hdc := (hdv.pow_right e).coprime_dvd_right hdiv
    exact Nat.le_of_dvd hw (hdc.dvd_of_dvd_mul_left (Nat.mem_divisors.mp hm).1)
  · apply Finset.le_sup (f := id)
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_left _ _, by positivity⟩, hcop⟩

private theorem state_succ {n : ℕ} (hn : 1 ≤ n) : state (n + 1) = step (state n) := by
  cases n with
  | zero => omega
  | succ k => rfl

/-- The first states, to the beginning of the 42-step cycle. Each adjacent
pair below is checked against the defining divisor condition. -/
private def startingStates : List (ℕ × ℕ) := [
    (0, 0), (1, 1), (2, 1), (4, 2), (5, 1), (10, 5), (12, 2),
    (15, 3), (20, 5), (24, 4), (27, 3), (28, 1), (56, 28), (57, 1),
    (114, 57), (116, 2), (145, 29), (150, 5), (156, 6), (169, 13), (170, 1),
    (340, 170), (341, 1), (682, 341), (684, 2), (855, 171), (860, 5), (1032, 172),
    (1035, 3), (1150, 115), (1152, 2), (1161, 9), (1204, 43), (1232, 28), (1243, 11),
    (1356, 113), (1368, 12), (1387, 19), (1460, 73), (1480, 20), (1517, 37), (1558, 41),
    (1596, 38), (1617, 21), (1628, 11), (1776, 148), (1779, 3), (2372, 593), (2376, 4),
    (2673, 297), (2674, 1), (5348, 2674), (5349, 1), (10698, 5349), (10700, 2), (13375, 2675),
    (13376, 1), (26752, 13376), (26753, 1), (53506, 26753), (53508, 2), (66885, 13377), (66890, 5),
    (80268, 13378), (80271, 3), (81262, 991), (81344, 82), (81375, 31), (84000, 2625), (84032, 32),
    (85345, 1313), (85350, 5), (88764, 3414), (88777, 13), (95606, 6829), (95620, 14), (99035, 3415),
    (99064, 29), (102480, 3416), (102495, 15), (109328, 6833), (109344, 16), (112761, 3417), (112772, 11),
    (113704, 932), (113765, 61), (115630, 1865), (115692, 62), (116625, 933), (116750, 125), (117684, 934),
    (117747, 63), (117836, 89), (119160, 1324), (119205, 45), (120088, 883), (120224, 136), (120237, 13),
    (129486, 9249), (129500, 14), (134125, 4625), (134154, 29), (138780, 4626), (138785, 5), (166542, 27757),
    (166548, 6), (180427, 13879), (180440, 13), (194320, 13880), (194327, 7), (222088, 27761), (222096, 8),
    (235977, 13881), (235994, 17), (249876, 13882), (249885, 9), (252970, 3085), (253052, 82), (254595, 1543),
    (254760, 165), (256304, 1544), (256387, 83), (259476, 3089), (259560, 84), (260075, 515), (260176, 101),
    (262752, 2576), (262803, 51), (267956, 5153), (268008, 52), (270585, 2577), (270620, 35), (278352, 7732),
    (278361, 9), (309290, 30929), (309300, 10), (312393, 3093), (312494, 101), (315588, 3094), (315591, 3)]

private def initial (n : ℕ) : ℕ × ℕ := startingStates[n]?.getD (0, 0)

private theorem initial_certificates : ∀ j : Fin 138,
    let p := initial (j.val + 1)
    let q := initial (j.val + 2)
    let c := p.1 / q.2
    0 < c ∧ 0 < q.2 ∧ q.2.Coprime p.2 ∧ c ∣ p.2 ^ 7 ∧ p.1 = c * q.2 ∧
    q.1 = p.1 + q.2 := by
  set_option maxRecDepth 8192 in decide

private theorem initial_states (n : ℕ) (hp : 1 ≤ n) (hn : n ≤ 139) : state n = initial n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      decide
    · have hp' : 1 ≤ n := by omega
      rw [state_succ hp', ih hp' (by omega)]
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := initial_certificates ⟨n - 1, by omega⟩
      have a0 : n - 1 + 1 = n := by omega
      have a1 : n - 1 + 2 = n + 1 := by omega
      simp only [a0, a1] at h0 h1 h2 h3 h4 h5
      have hd := divisor_certificate h0 h1 h2 h3
      rw [← h4] at hd
      change ((initial n).1 + greatestCoprimeDivisor (initial n).1 (initial n).2,
        greatestCoprimeDivisor (initial n).1 (initial n).2) = initial (n + 1)
      rw [hd, ← h5]

private theorem initialValues :
    a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 4 ∧ a 4 = 5 ∧ a 5 = 10 ∧
    a 6 = 12 ∧ a 7 = 15 ∧ a 8 = 20 ∧ a 9 = 24 ∧ a 10 = 27 := by
  have h (n : ℕ) (hn : 1 ≤ n) (hm : n ≤ 139) : a n = (initial n).1 :=
    congrArg Prod.fst (initial_states n hn hm)
  repeat' constructor <;> rw [h _ (by decide) (by decide)] <;> decide

/-- One row describes two successive increments. At the odd index the sum
is k times the affine quantity w + d*x, and the increment is p. -/
private structure Phase where
  k : ℕ
  p : ℕ
  w : ℕ
  d : ℕ
deriving Inhabited

private def phases : List Phase := [
    ⟨3, 3, 105197, 383344860⟩, ⟨8, 4, 52599, 191672430⟩,
    ⟨1, 1, 473392, 1725051870⟩, ⟨1, 1, 946785, 3450103740⟩,
    ⟨4, 2, 473393, 1725051870⟩, ⟨5, 5, 473394, 1725051870⟩,
    ⟨1, 1, 2840365, 10350311220⟩, ⟨4, 2, 1420183, 5175155610⟩,
    ⟨5, 5, 1420184, 5175155610⟩, ⟨3, 3, 2840369, 10350311220⟩,
    ⟨8, 4, 1420185, 5175155610⟩, ⟨1, 1, 12781666, 46576400490⟩,
    ⟨1, 1, 25563333, 93152800980⟩, ⟨4, 2, 12781667, 46576400490⟩,
    ⟨5, 5, 12781668, 46576400490⟩, ⟨1, 1, 76690009, 279458402940⟩,
    ⟨4, 2, 38345005, 139729201470⟩, ⟨1, 1, 191725026, 698646007350⟩,
    ⟨1, 1, 383450053, 1397292014700⟩, ⟨4, 2, 191725027, 698646007350⟩,
    ⟨5, 5, 191725028, 698646007350⟩]

private def phase (i : ℕ) : Phase := phases[i]?.getD default
private def rad (p : ℕ) : ℕ := if p = 4 then 2 else p
private def intercept (i : ℕ) : ℕ := if i = 20 then 1 else 0
private def factor (i : ℕ) : ℕ := if i = 20 then 3645 else 1

private theorem phase_certificates : ∀ i : Fin 21,
    let u := phase i
    let v := phase ((i.val + 1) % 21)
    0 < u.k ∧ 0 < u.w ∧ 0 < v.p ∧ u.k ∣ u.p ^ 4 ∧
    u.w.Coprime (rad u.p) ∧ rad u.p ∣ u.d ∧ u.p ∣ (rad u.p) ^ 2 ∧
    u.w.Coprime (rad v.p) ∧ rad v.p ∣ u.d ∧ v.p ∣ (rad v.p) ^ 2 ∧
    u.k + 1 = ((u.k + 1) / v.p) * v.p ∧
    (u.k + 1) / v.p ∣ (u.w.gcd u.d) ^ 2 ∧
    (u.k + 1) * u.w + v.p = v.k * (v.w + v.d * intercept i) ∧
    (u.k + 1) * u.d = v.k * v.d * factor i := by
  set_option maxRecDepth 8192 in decide

private theorem affine_coprime {w d p r : ℕ} (hw : w.Coprime r)
    (hd : r ∣ d) (hp : p ∣ r ^ 2) (x : ℕ) : (w + d * x).Coprime p := by
  obtain ⟨l, rfl⟩ := hd
  have hh : (w + r * l * x).Coprime r := by
    rw [mul_assoc, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec,
      Nat.add_mul_mod_self_left, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hw
  exact (hh.pow_right 2).coprime_dvd_right hp

private def oddState (i x : ℕ) : ℕ × ℕ :=
  let u := phase i
  (u.k * (u.w + u.d * x), u.p)

private def evenState (i x : ℕ) : ℕ × ℕ :=
  let u := phase i
  ((u.k + 1) * (u.w + u.d * x), u.w + u.d * x)

private theorem phase_steps (i : Fin 21) (x : ℕ) :
    step (oddState i x) = evenState i x ∧
    step (evenState i x) = oddState ((i.val + 1) % 21) (intercept i + factor i * x) := by
  let u := phase i
  let v := phase ((i.val + 1) % 21)
  let z := u.w + u.d * x
  obtain ⟨hk, hw, hv, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
    phase_certificates i
  change 0 < u.k at hk
  change 0 < u.w at hw
  change 0 < v.p at hv
  have hz : 0 < z := by dsimp [z]; omega
  have hc1 : z.Coprime u.p := affine_coprime h5 h6 h7 x
  have hc2 : z.Coprime v.p := affine_coprime h8 h9 h10 x
  have first : greatestCoprimeDivisor (u.k * z) u.p = z :=
    divisor_certificate hk hz hc1 h4
  let b := (u.k + 1) / v.p
  change u.k + 1 = b * v.p at h11
  change b ∣ (u.w.gcd u.d) ^ 2 at h12
  have hb : 0 < b := by
    apply Nat.pos_of_ne_zero
    intro hb0
    rw [hb0] at h11
    simp at h11
  have gz : u.w.gcd u.d ∣ z :=
    Nat.dvd_add (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
  have zb : b * z ∣ z ^ 3 := by
    rw [show 3 = 2 + 1 by decide, pow_succ]
    exact Nat.mul_dvd_mul_right (h12.trans (pow_dvd_pow_of_dvd gz 2)) z
  have second : greatestCoprimeDivisor ((u.k + 1) * z) z = v.p := by
    have h := divisor_certificate (Nat.mul_pos hb hz) hv hc2.symm zb
    convert h using 2
    rw [h11]
    ring
  constructor
  · change (u.k * z + greatestCoprimeDivisor (u.k * z) u.p,
        greatestCoprimeDivisor (u.k * z) u.p) = ((u.k + 1) * z, z)
    rw [first]
    congr 1
    ring
  · change ((u.k + 1) * z + greatestCoprimeDivisor ((u.k + 1) * z) z,
        greatestCoprimeDivisor ((u.k + 1) * z) z) =
        (v.k * (v.w + v.d * (intercept i + factor i * x)), v.p)
    rw [second]
    congr 1
    calc
      (u.k + 1) * z + v.p = ((u.k + 1) * u.w + v.p) + ((u.k + 1) * u.d) * x := by
        dsimp [z]
        ring
      _ = _ := by rw [h13, h14]; ring


private def scale : ℕ → ℕ
  | 0 => 0
  | q + 1 => 3645 * scale q + 1

/-- The phase advances every two indices. Upon leaving phase 20 its affine
parameter passes from x to 3645*x + 1. -/
private theorem odd_index (j : ℕ) :
    state (139 + 2 * j) = oddState (j % 21) (scale (j / 21)) := by
  induction j with
  | zero =>
    change state 139 = oddState 0 0
    rw [initial_states 139 (by decide) (by decide)]
    decide
  | succ j ih =>
    have h21 : j % 21 < 21 := Nat.mod_lt _ (by decide)
    obtain ⟨h1, h2⟩ := phase_steps ⟨j % 21, h21⟩ (scale (j / 21))
    rw [show 139 + 2 * (j + 1) = (139 + 2 * j) + 1 + 1 by omega,
      state_succ (by omega), state_succ (by omega), ih, h1, h2]
    have hm : (j % 21 + 1) % 21 = (j + 1) % 21 := by omega
    change oddState ((j % 21 + 1) % 21)
      (intercept (j % 21) + factor (j % 21) * scale (j / 21)) = _
    rw [hm]
    by_cases hh : j % 21 = 20
    · have hq : (j + 1) / 21 = j / 21 + 1 := by omega
      simp only [hq, scale, intercept, factor, hh, if_true]
      rw [Nat.add_comm 1]
    · have hq : (j + 1) / 21 = j / 21 := by omega
      simp [intercept, factor, hh, hq]

private theorem sum_formula (q r : ℕ) (hr : r < 42) :
    a (139 + 42 * q + r) = ((phase (r / 2)).k + r % 2) *
      ((phase (r / 2)).w + (phase (r / 2)).d * scale q) := by
  let j := 21 * q + r / 2
  have hm : j % 21 = r / 2 := by dsimp [j]; omega
  have hq : j / 21 = q := by dsimp [j]; omega
  have hh := odd_index j
  rw [hm, hq] at hh
  unfold a
  by_cases h : r % 2 = 0
  · have hn : 139 + 42 * q + r = 139 + 2 * j := by dsimp [j]; omega
    rw [hn, hh, h]
    simp [oddState]
  · have h1 : r % 2 = 1 := by omega
    have hn : 139 + 42 * q + r = (139 + 2 * j) + 1 := by dsimp [j]; omega
    have hp := (phase_steps ⟨r / 2, by omega⟩ (scale q)).1
    rw [hn, state_succ (by omega), hh, hp, h1]
    rfl

private def errorTerm (n : ℕ) : ℤ := (a (n + 42) : ℤ) - 3645 * (a n : ℤ)

private theorem cycle_error (q r : ℕ) (hr : r < 42) :
    errorTerm (139 + 42 * q + r + 42) = errorTerm (139 + 42 * q + r) := by
  unfold errorTerm
  rw [show 139 + 42 * q + r + 42 + 42 = 139 + 42 * (q + 2) + r by omega,
    show 139 + 42 * q + r + 42 = 139 + 42 * (q + 1) + r by omega,
    sum_formula q r hr, sum_formula (q + 1) r hr, sum_formula (q + 2) r hr]
  simp only [scale]
  push_cast
  ring

private theorem error_step (n : ℕ) (hn : 138 ≤ n) : errorTerm (n + 42) = errorTerm n := by
  rcases eq_or_lt_of_le hn with he | hl
  · subst n
    have h0 : a 138 = 315588 := by
      rw [a, initial_states 138 (by decide) (by decide)]
      decide
    have h1 : a 180 = 1150350168 := by
      have hh := sum_formula 0 41 (by decide)
      exact hh.trans (by decide)
    have h2 : a 222 = 4193026394268 := by
      have hh := sum_formula 1 41 (by decide)
      exact hh.trans (by decide)
    change ((a 222 : ℤ) - 3645 * (a 180 : ℤ)) = (a 180 : ℤ) - 3645 * (a 138 : ℤ)
    norm_num [h0, h1, h2]
  · let m := n - 139
    have hm : n = 139 + 42 * (m / 42) + m % 42 := by dsimp [m]; omega
    rw [hm]
    exact cycle_error _ _ (Nat.mod_lt _ (by decide))

private theorem error_reduce (m : ℕ) :
    errorTerm (138 + m) = errorTerm (138 + m % 42) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hh : m < 42
    · rw [Nat.mod_eq_of_lt hh]
    · let k := m - 42
      have hm : m = k + 42 := by dsimp [k]; omega
      have hk : k < m := by dsimp [k]; omega
      have hf := error_step (138 + k) (by omega)
      have hi := ih k hk
      rw [hm, ← Nat.add_assoc, hf]
      simpa using hi

end OMA.A355149Proof

open OMA.S_oeis_a355149 OMA.A355149Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a355149.main := by
  let b : ℕ → ℤ := fun n => errorTerm (138 + (n + 30) % 42)
  refine ⟨b, ?_, ?_⟩
  · intro n
    change errorTerm (138 + ((n + 42) + 30) % 42) = errorTerm (138 + (n + 30) % 42)
    rw [show (n + 42 + 30) % 42 = (n + 30) % 42 by omega]
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = 138 + m := ⟨n - 138, by omega⟩
    have he := error_reduce m
    change (a (138 + m + 42) : ℤ) = 3645 * (a (138 + m) : ℤ) +
      errorTerm (138 + (138 + m + 30) % 42)
    rw [show (138 + m + 30) % 42 = m % 42 by omega, ← he]
    unfold errorTerm
    ring
