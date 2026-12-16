import OMAStatements.S_oeis_a351743
import Mathlib

/- David James Sycamore's sequence and Rémy Sigrist's period laws, OEIS A351743.
The first Lean proof, PR #44761, supplies the affine phase argument used below.
Here both the initial condition and the affine coefficients are computed from
the recurrence: the slope is the difference between the first two cycles. -/
namespace OMA.A351743Proof

open OMA.S_oeis_a351743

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

/-- In the finite seed calculation, seven copies of the preceding increment
carry every prime power to be removed from the sum. -/
private def nextSample (p : ℕ × ℕ) : ℕ × ℕ :=
  let w := p.1 / p.1.gcd (p.2 ^ 7)
  (p.1 + w, w)

private def sample : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | j + 1 => nextSample (sample j)

private theorem sample_correct (j : ℕ) (hj : j ≤ 138) : state (j+1) = sample j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have cert : ∀ i : Fin 138, 0 < (nextSample (sample i)).2 ∧
        (nextSample (sample i)).2.Coprime (sample i).2 := by
      set_option maxRecDepth 8192 in decide
    let s := (sample j).1
    let v := (sample j).2
    let c := s.gcd (v^7)
    let w := s / c
    obtain ⟨hw, hv⟩ : 0 < w ∧ w.Coprime v := cert ⟨j, by omega⟩
    have hc : 0 < c := Nat.gcd_pos_of_pos_left _ (lt_of_lt_of_le hw (Nat.div_le_self ..))
    have hcw : c * w = s := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
    have h := divisor_certificate hc hw hv (Nat.gcd_dvd_right s (v^7))
    rw [hcw] at h
    rw [state_succ (by omega), ih (by omega)]
    change (s + greatestCoprimeDivisor s v, greatestCoprimeDivisor s v) = (s + w, w)
    rw [h]

/-- One row describes two successive increments. At the odd index the sum
is k times the affine quantity w + d*x, and the increment is p. -/
private structure Phase where
  k : ℕ
  p : ℕ
  w : ℕ
  d : ℕ
deriving Inhabited

private def phase (i : ℕ) : Phase :=
  let p := sample (138 + 2*i)
  let w := (nextSample p).2
  ⟨p.1 / w, p.2, w, (sample (181 + 2*i)).2 - w⟩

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
    rw [sample_correct 138 (by decide)]
    set_option maxRecDepth 8192 in decide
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

private theorem odd_value (j : ℕ) : a (139 + 2 * j) = (phase (j % 21)).p := by
  rw [a, odd_index]
  rfl

private theorem even_value (j : ℕ) : a (140 + 2 * j) = (phase (j % 21)).w +
    (phase (j % 21)).d * scale (j / 21) := by
  have hs := (phase_steps ⟨j % 21, Nat.mod_lt _ (by decide)⟩ (scale (j / 21))).1
  rw [a, show 140 + 2 * j = (139 + 2 * j) + 1 by omega,
    state_succ (by omega), odd_index, hs]
  rfl

end OMA.A351743Proof

open OMA.S_oeis_a351743 OMA.A351743Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a351743.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N
    refine ⟨139 + 2 * (21 * N + 2), by omega, ?_⟩
    rw [odd_value, show (21 * N + 2) % 21 = 2 by omega]
    set_option maxRecDepth 8192 in decide
  · intro N
    refine ⟨139 + 2 * (21 * N + 4), by omega, ?_⟩
    rw [odd_value, show (21 * N + 4) % 21 = 4 by omega]
    set_option maxRecDepth 8192 in decide
  · intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = 70 + j := ⟨n - 70, by omega⟩
    rw [show 2 * (70 + j + 21) - 1 = 139 + 2 * (j + 21) by omega,
      show 2 * (70 + j) - 1 = 139 + 2 * j by omega, odd_value, odd_value]
    simp
  · let b : ℕ → ℤ := fun n => ((phase ((n + 14) % 21)).d : ℤ) -
        3644 * ((phase ((n + 14) % 21)).w : ℤ)
    refine ⟨b, ?_, ?_⟩
    · intro n
      change ((phase ((n + 21 + 14) % 21)).d : ℤ) -
          3644 * ((phase ((n + 21 + 14) % 21)).w : ℤ) =
          ((phase ((n + 14) % 21)).d : ℤ) - 3644 * ((phase ((n + 14) % 21)).w : ℤ)
      rw [show (n + 21 + 14) % 21 = (n + 14) % 21 by omega]
    · intro n hn
      obtain ⟨j, rfl⟩ : ∃ j, n = 70 + j := ⟨n - 70, by omega⟩
      dsimp only [b]
      rw [show 2 * (70 + j + 21) = 140 + 2 * (j + 21) by omega,
        show 2 * (70 + j) = 140 + 2 * j by omega, even_value, even_value,
        show (70 + j + 14) % 21 = j % 21 by omega,
        show (j + 21) % 21 = j % 21 by omega,
        show (j + 21) / 21 = j / 21 + 1 by omega]
      simp only [scale]
      push_cast
      ring
