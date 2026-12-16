import OMAStatements.S_oeis_a227016

open Finset

namespace OMA.P_oeis_a227016

open OMA.S_oeis_a227016

theorem six_tetra (k : ℕ) : 6 * tetra k = k * (k + 1) * (k + 2) := by
  unfold tetra
  have h : 6 ∣ k * (k + 1) * (k + 2) := by
    apply Nat.dvd_of_mod_eq_zero
    have := Nat.mod_lt k (show 6 > 0 by norm_num)
    interval_cases h : k % 6 <;> simp [Nat.mul_mod, Nat.add_mod, h]
  exact Nat.mul_div_cancel' h

theorem tetra_real (k : ℕ) : (tetra k : ℝ) = k * (k + 1) * (k + 2) / 6 := by
  have h := six_tetra k
  have h' : (6 : ℝ) * tetra k = k * (k + 1) * (k + 2) := by exact_mod_cast h
  linarith

theorem tetra_succ (p : ℕ) : tetra (p + 1) = tetra p + (p + 1) * (p + 1 + 1) / 2 := by
  have h3 : 2 ∣ (p + 1) * (p + 1 + 1) := (Nat.even_mul_succ_self (p + 1)).two_dvd
  obtain ⟨c, hc⟩ := h3
  rw [hc, Nat.mul_div_cancel_left _ (by norm_num)]
  have hcr : (c : ℝ) = ((p : ℝ) + 1) * (p + 1 + 1) / 2 := by
    have : ((((p + 1) * (p + 1 + 1) : ℕ)) : ℝ) = ((2 * c : ℕ) : ℝ) := by rw [hc]
    push_cast at this; linarith
  have : (tetra (p + 1) : ℝ) = ((tetra p + c : ℕ) : ℝ) := by
    push_cast; rw [tetra_real, tetra_real, hcr]; push_cast; ring
  exact_mod_cast this

theorem ps1 (c : ℝ) (N : ℕ) :
    ∑ i ∈ range N, ((i : ℝ) - c) = (N : ℝ) * (N - 1) / 2 - N * c := by
  induction N with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

theorem ps2 (c : ℝ) (N : ℕ) :
    ∑ i ∈ range N, ((i : ℝ) - c) ^ 2 =
      ((N : ℝ) - 1) * N * (2 * N - 1) / 6 - 2 * c * ((N : ℝ) * (N - 1) / 2) + N * c ^ 2 := by
  induction N with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

theorem ps3 (c : ℝ) (N : ℕ) :
    ∑ i ∈ range N, ((i : ℝ) - c) ^ 3 =
      ((N : ℝ) * (N - 1) / 2) ^ 2 - 3 * c * (((N : ℝ) - 1) * N * (2 * N - 1) / 6)
        + 3 * c ^ 2 * ((N : ℝ) * (N - 1) / 2) - N * c ^ 3 := by
  induction N with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

theorem ps4 (c : ℝ) (N : ℕ) :
    ∑ i ∈ range N, ((i : ℝ) - c) ^ 4 =
      (N : ℝ) * (N - 1) * (2 * N - 1) * (3 * N ^ 2 - 3 * N - 1) / 30
        - 4 * c * ((N : ℝ) * (N - 1) / 2) ^ 2
        + 6 * c ^ 2 * (((N : ℝ) - 1) * N * (2 * N - 1) / 6)
        - 4 * c ^ 3 * ((N : ℝ) * (N - 1) / 2) + N * c ^ 4 := by
  induction N with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Two-sided bound for a block of consecutive reciprocals around its midpoint `m`. -/
theorem block_bounds (a : ℝ) (ha : 0 < a) (N : ℕ) :
    let m := a + ((N : ℝ) - 1) / 2
    let P := (N : ℝ) / m + ((N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12) / m ^ 3
    P ≤ ∑ i ∈ range N, 1 / (a + i) ∧
      ∑ i ∈ range N, 1 / (a + i) ≤
        P + ((N : ℝ) * ((N : ℝ) ^ 2 - 1) * (3 * (N : ℝ) ^ 2 - 7) / 240) / (m ^ 4 * a) := by
  intro m P
  set c : ℝ := ((N : ℝ) - 1) / 2 with hc
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp [P]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hm : 0 < m := by simp only [m]; linarith
  have key : ∀ i ∈ range N, 1 / (a + i) =
      (1 / m - (1 / m ^ 2) * ((i : ℝ) - c) + (1 / m ^ 3) * ((i : ℝ) - c) ^ 2
        - (1 / m ^ 4) * ((i : ℝ) - c) ^ 3) + ((i : ℝ) - c) ^ 4 / (m ^ 4 * (a + i)) := by
    intro i _
    have hai : 0 < a + i := by positivity
    have : a + (i : ℝ) = m + ((i : ℝ) - c) := by simp only [m, c]; ring
    rw [this]
    have h2 : 0 < m + ((i : ℝ) - c) := by rw [← this]; exact hai
    field_simp
    ring
  rw [sum_congr rfl key, sum_add_distrib]
  have hpoly : ∑ i ∈ range N, (1 / m - (1 / m ^ 2) * ((i : ℝ) - c) + (1 / m ^ 3) * ((i : ℝ) - c) ^ 2
        - (1 / m ^ 4) * ((i : ℝ) - c) ^ 3) = P := by
    rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      ps1, ps2, ps3]
    simp only [sum_const, card_range, nsmul_eq_mul, P, c]
    field_simp
    ring
  rw [hpoly]
  constructor
  · have : 0 ≤ ∑ i ∈ range N, ((i : ℝ) - c) ^ 4 / (m ^ 4 * (a + i)) := by
      apply sum_nonneg; intro i _; positivity
    linarith
  · have hle : ∑ i ∈ range N, ((i : ℝ) - c) ^ 4 / (m ^ 4 * (a + i)) ≤
        ∑ i ∈ range N, ((i : ℝ) - c) ^ 4 / (m ^ 4 * a) := by
      apply sum_le_sum; intro i _
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have : (0 : ℝ) ≤ i := by positivity
      nlinarith [pow_pos hm 4]
    have h4 : ∑ i ∈ range N, ((i : ℝ) - c) ^ 4 / (m ^ 4 * a) =
        ((N : ℝ) * ((N : ℝ) ^ 2 - 1) * (3 * (N : ℝ) ^ 2 - 7) / 240) / (m ^ 4 * a) := by
      rw [← sum_div, ps4]; simp only [c]; congr 1; ring
    linarith

/-- The closed form of the floor, valid from `n = 2` on. -/
def K (n : ℕ) : ℕ := (8 * (tetra (n - 1) + tetra n + 1) - 2 * n - 1) / 16

theorem raw_eq (n : ℕ) (hn : 1 ≤ n) :
    raw n = ((n * (n + 1) / 2 : ℕ) : ℝ) /
      ∑ i ∈ range (n * (n + 1) / 2), 1 / (((tetra (n - 1) + 1 : ℕ) : ℝ) + i) := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  have hts := tetra_succ p
  simp only [raw, Nat.add_sub_cancel]
  have hpos : 1 ≤ (p + 1) * (p + 1 + 1) / 2 :=
    (Nat.le_div_iff_mul_le (by norm_num)).mpr (by nlinarith)
  have hcount : tetra (p + 1) - (tetra p + 1) + 1 = (p + 1) * (p + 1 + 1) / 2 := by
    rw [hts]; omega
  rw [hcount, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  have : tetra (p + 1) + 1 - (tetra p + 1) = (p + 1) * (p + 1 + 1) / 2 := by rw [hts]; omega
  rw [this]
  congr 1
  refine sum_congr rfl (fun i _ => ?_)
  push_cast; ring

theorem poly1 (y : ℝ) (hy : 0 ≤ y) :
    0 < 2 * ((((y + 4) * (y + 4 + 1) / 2)) ^ 2 - 1) *
        (((y + 4) + 2) * (2 * (y + 4) ^ 2 - (y + 4) + 3) / 12 - (y + 4) / 8)
      - 3 * (((y + 4) + 2) * (2 * (y + 4) ^ 2 - (y + 4) + 3) / 12) ^ 2 * (y + 4) := by
  ring_nf; positivity

theorem poly2 (y : ℝ) (hy : 0 ≤ y) :
    let n := y + 4
    let N := n * (n + 1) / 2
    let m := (n + 2) * (2 * n ^ 2 - n + 3) / 12
    let a := (n - 1) * n * (n + 1) / 6 + 1
    0 < N * m ^ 4 * a - (m - (n + 1) / 8) * (N * m ^ 3 * a + (N * (N ^ 2 - 1) / 12) * m * a
      + N * (N ^ 2 - 1) * (3 * N ^ 2 - 7) / 240) := by
  intro n N m a
  simp only [n, N, m, a]
  ring_nf; positivity

theorem up_gen (N m s n : ℝ) (hN : 0 < N) (hm : 0 < m)
    (hlo : N / m + (N * (N ^ 2 - 1) / 12) / m ^ 3 ≤ s)
    (hPpos : 0 < N / m + (N * (N ^ 2 - 1) / 12) / m ^ 3)
    (hpoly : 0 < 2 * (N ^ 2 - 1) * (m - n / 8) - 3 * m ^ 2 * n) :
    N / s < m - n / 8 := by
  set P := N / m + (N * (N ^ 2 - 1) / 12) / m ^ 3 with hP
  have hk : (m - n / 8) * P - N > 0 := by
    have e : (m - n / 8) * P - N = N * (2 * (N ^ 2 - 1) * (m - n / 8) - 3 * m ^ 2 * n) / (24 * m ^ 3) := by
      rw [hP]; field_simp; try ring
    rw [e]; positivity
  have h1 : N / s ≤ N / P := div_le_div_of_nonneg_left hN.le hPpos hlo
  have h2 : N / P < m - n / 8 := by rw [div_lt_iff₀ hPpos]; linarith
  linarith

theorem down_gen (N m s n a : ℝ) (hN : 0 < N) (hm : 0 < m) (ha : 0 < a) (hs : 0 < s)
    (hhi : s ≤ N / m + (N * (N ^ 2 - 1) / 12) / m ^ 3
      + (N * (N ^ 2 - 1) * (3 * N ^ 2 - 7) / 240) / (m ^ 4 * a))
    (hpoly : 0 < N * m ^ 4 * a - (m - (n + 1) / 8) * (N * m ^ 3 * a + (N * (N ^ 2 - 1) / 12) * m * a
      + N * (N ^ 2 - 1) * (3 * N ^ 2 - 7) / 240)) :
    m - (n + 1) / 8 < N / s := by
  set U := N / m + (N * (N ^ 2 - 1) / 12) / m ^ 3
      + (N * (N ^ 2 - 1) * (3 * N ^ 2 - 7) / 240) / (m ^ 4 * a) with hU
  have hUpos : 0 < U := lt_of_lt_of_le hs hhi
  have hk : N - (m - (n + 1) / 8) * U > 0 := by
    have e : N - (m - (n + 1) / 8) * U =
        (N * m ^ 4 * a - (m - (n + 1) / 8) * (N * m ^ 3 * a + (N * (N ^ 2 - 1) / 12) * m * a
          + N * (N ^ 2 - 1) * (3 * N ^ 2 - 7) / 240)) / (m ^ 4 * a) := by
      rw [hU]; field_simp; try ring
    rw [e]; positivity
  have h1 : N / U ≤ N / s := div_le_div_of_nonneg_left hN.le hs hhi
  have h2 : m - (n + 1) / 8 < N / U := by rw [lt_div_iff₀ hUpos]; linarith
  linarith

set_option maxHeartbeats 1000000 in
theorem floor_large (n : ℕ) (hn : 4 ≤ n) : Nat.floor (raw n) = K n := by
  rw [raw_eq n (by omega)]
  have hN2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
    have : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
    exact Nat.mul_div_cancel' this
  set N := n * (n + 1) / 2 with hNdef
  have hNr : (N : ℝ) = (n : ℝ) * (n + 1) / 2 := by
    have : (2 : ℝ) * N = n * (n + 1) := by exact_mod_cast hN2
    linarith
  set a : ℝ := ((tetra (n - 1) + 1 : ℕ) : ℝ) with ha_def
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have har : a = ((n : ℝ) - 1) * n * (n + 1) / 6 + 1 := by
    rw [ha_def]; push_cast; rw [tetra_real, hn1]; ring
  set y : ℝ := (n : ℝ) - 4 with hy
  have hy0 : 0 ≤ y := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnr : (n : ℝ) = y + 4 := by rw [hy]; ring
  have ha : 0 < a := by rw [har, hnr]; ring_nf; positivity
  obtain ⟨hlo, hhi⟩ := block_bounds a ha N
  set s := ∑ i ∈ range N, 1 / (a + i) with hs
  set m := a + ((N : ℝ) - 1) / 2 with hm_def
  have hmr : m = ((n : ℝ) + 2) * (2 * n ^ 2 - n + 3) / 12 := by
    rw [hm_def, har, hNr]; ring
  have hm : 0 < m := by rw [hmr, hnr]; ring_nf; positivity
  set P := (N : ℝ) / m + ((N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12) / m ^ 3 with hP
  have hNpos : (0 : ℝ) < N := by rw [hNr, hnr]; positivity
  have hPpos : 0 < P := by
    have : 0 ≤ ((N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12) / m ^ 3 := by
      apply div_nonneg _ (by positivity)
      have : (1 : ℝ) ≤ N := by rw [hNr, hnr]; nlinarith
      have : (0 : ℝ) ≤ (N : ℝ) ^ 2 - 1 := by nlinarith
      positivity
    have : 0 < (N : ℝ) / m := div_pos hNpos hm
    linarith
  have hspos : 0 < s := lt_of_lt_of_le hPpos hlo
  -- the real quantity `Q / 16`
  have hQnat : 2 * n + 1 ≤ 8 * (tetra (n - 1) + tetra n + 1) := by
    have : n ≤ tetra n := by
      have h6 := six_tetra n
      nlinarith
    omega
  set Q := 8 * (tetra (n - 1) + tetra n + 1) - 2 * n - 1 with hQ
  have hQr : (Q : ℝ) = 16 * m - 2 * n - 1 := by
    rw [hQ, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    have hhi : (tetra n : ℝ) = a - 1 + N := by
      rw [har, hNr, tetra_real]; ring
    rw [hhi, hm_def]
    have : (tetra (n - 1) : ℝ) = a - 1 := by rw [ha_def]; push_cast; ring
    rw [this]; ring
  have hup : (N : ℝ) / s < m - n / 8 := by
    refine up_gen N m s n hNpos hm hlo hPpos ?_
    have := poly1 y hy0
    rw [hNr, hmr, hnr]; linarith
  have hdown : m - (n + 1) / 8 < (N : ℝ) / s := by
    refine down_gen N m s n a hNpos hm ha hspos hhi ?_
    have := poly2 y hy0
    simp only at this
    rw [hNr, hmr, har, hnr]; linarith
  -- conclude via the residue of Q modulo 16
  have hQodd : Q % 2 = 1 := by omega
  have hdecomp : Q = 16 * (Q / 16) + Q % 16 := (Nat.div_add_mod Q 16).symm
  have hr1 : 1 ≤ Q % 16 := by omega
  have hr2 : Q % 16 ≤ 15 := by omega
  have hKdef : K n = Q / 16 := rfl
  rw [hKdef, Nat.floor_eq_iff (div_pos hNpos hspos).le]
  have hQr' : (Q : ℝ) = 16 * ((Q / 16 : ℕ) : ℝ) + ((Q % 16 : ℕ) : ℝ) := by
    exact_mod_cast hdecomp
  have hr1' : (1 : ℝ) ≤ ((Q % 16 : ℕ) : ℝ) := by exact_mod_cast hr1
  have hr2' : ((Q % 16 : ℕ) : ℝ) ≤ 15 := by exact_mod_cast hr2
  constructor <;> linarith

theorem floor_two : Nat.floor (raw 2) = K 2 := by
  rw [raw_eq 2 (by norm_num)]
  have h1 : tetra 1 = 1 := by decide
  have h2 : tetra 2 = 4 := by decide
  simp only [show 2 * (2 + 1) / 2 = 3 by norm_num, show 2 - 1 = 1 by norm_num, h1, K, h2,
    sum_range_succ, sum_range_zero]
  norm_num

theorem floor_three : Nat.floor (raw 3) = K 3 := by
  rw [raw_eq 3 (by norm_num)]
  have h1 : tetra 2 = 4 := by decide
  have h2 : tetra 3 = 10 := by decide
  simp only [show 3 * (3 + 1) / 2 = 6 by norm_num, show 3 - 1 = 2 by norm_num, h1, K, h2,
    sum_range_succ, sum_range_zero]
  norm_num

theorem term_eq (n : ℕ) (hn : 2 ≤ n) : term n = K n := by
  unfold term
  rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with h | h | h
  · subst h; exact floor_two
  · subst h; exact floor_three
  · exact floor_large n h

theorem K_shift (p : ℕ) :
    K (p + 9) = K (p + 1) + (4 * (p + 1) ^ 2 + 36 * (p + 1) + 101) := by
  have e : 8 * (tetra (p + 8) + tetra (p + 9) + 1) =
      8 * (tetra p + tetra (p + 1) + 1) + 16 * (4 * (p + 1) ^ 2 + 36 * (p + 1) + 101) + 16 := by
    have q : ((8 * (tetra (p + 8) + tetra (p + 9) + 1) : ℕ) : ℝ) =
        ((8 * (tetra p + tetra (p + 1) + 1) + 16 * (4 * (p + 1) ^ 2 + 36 * (p + 1) + 101) + 16 : ℕ)
          : ℝ) := by
      push_cast
      rw [tetra_real, tetra_real, tetra_real, tetra_real]
      push_cast; ring
    exact_mod_cast q
  have hb : 2 * (p + 1) + 1 ≤ 8 * (tetra p + tetra (p + 1) + 1) := by
    have h6 := six_tetra (p + 1)
    have : p + 1 ≤ tetra (p + 1) := by nlinarith
    omega
  unfold K
  simp only [show p + 9 - 1 = p + 8 by omega, show p + 1 - 1 = p by omega]
  rw [e]
  have : 8 * (tetra p + tetra (p + 1) + 1) + 16 * (4 * (p + 1) ^ 2 + 36 * (p + 1) + 101) + 16
      - 2 * (p + 9) - 1 =
      (8 * (tetra p + tetra (p + 1) + 1) - 2 * (p + 1) - 1)
        + (4 * (p + 1) ^ 2 + 36 * (p + 1) + 101) * 16 := by
    omega
  rw [this, Nat.add_mul_div_right _ _ (by norm_num)]

end OMA.P_oeis_a227016

open OMA.P_oeis_a227016 in
theorem OMA.solution : type_of% @OMA.S_oeis_a227016.main := by
  intro n hn
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 13 := ⟨n - 13, by omega⟩
  simp only [show p + 13 - 1 = p + 12 by omega, show p + 13 - 2 = p + 11 by omega,
    show p + 13 - 3 = p + 10 by omega, show p + 13 - 8 = p + 5 by omega,
    show p + 13 - 9 = p + 4 by omega, show p + 13 - 10 = p + 3 by omega,
    show p + 13 - 11 = p + 2 by omega]
  rw [term_eq _ (by omega), term_eq _ (by omega), term_eq _ (by omega), term_eq _ (by omega),
    term_eq _ (by omega), term_eq _ (by omega), term_eq _ (by omega), term_eq _ (by omega)]
  have h1 : K (p + 13) = K (p + 5) + (4 * (p + 5) ^ 2 + 36 * (p + 5) + 101) := K_shift (p + 4)
  have h2 : K (p + 12) = K (p + 4) + (4 * (p + 4) ^ 2 + 36 * (p + 4) + 101) := K_shift (p + 3)
  have h3 : K (p + 11) = K (p + 3) + (4 * (p + 3) ^ 2 + 36 * (p + 3) + 101) := K_shift (p + 2)
  have h4 : K (p + 10) = K (p + 2) + (4 * (p + 2) ^ 2 + 36 * (p + 2) + 101) := K_shift (p + 1)
  rw [h1, h2, h3, h4]
  push_cast
  ring
