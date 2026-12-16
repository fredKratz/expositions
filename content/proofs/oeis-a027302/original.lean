import OMAStatements.S_oeis_a027302

/-! Proof of the Mathar recurrence for A027302 (known-result formalization).
The summand T(m,k) T(m,k+1) (m = n+1) is symmetric under k -> m-k, so twice the half sum is the full
row sum plus a middle term. Vandermonde gives the full sum 2 C(2m,m+1) - C(2m,m) - C(2m,m+2); the middle
term is the square of a Catalan number when m is even and zero when m is odd. Both parts are
hypergeometric multiples of central binomials, and the recurrence reduces to rational identities. -/

namespace OMA.S_oeis_a027302

open Finset

/-- Binomial coefficient `C(m, j)` with an integer lower index (zero for `j < 0`). -/
def bz (m : ℕ) (j : ℤ) : ℤ := if 0 ≤ j then ((m.choose j.toNat : ℕ) : ℤ) else 0

lemma bz_nat (m k : ℕ) : bz m (k : ℤ) = (m.choose k : ℤ) := by simp [bz]

lemma bz_neg (m : ℕ) (j : ℤ) (h : j < 0) : bz m j = 0 := by
  unfold bz; rw [if_neg (by omega)]

lemma bz_big (m : ℕ) (j : ℤ) (h : (m : ℤ) < j) : bz m j = 0 := by
  unfold bz; rw [if_pos (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma bz_symm (m : ℕ) (j : ℤ) : bz m ((m : ℤ) - j) = bz m j := by
  by_cases h1 : 0 ≤ j
  · by_cases h2 : j ≤ m
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, by omega⟩
      rw [show (m : ℤ) - k = ((m - k : ℕ) : ℤ) by omega, bz_nat, bz_nat, Nat.choose_symm (by omega)]
    · rw [bz_neg m ((m : ℤ) - j) (by omega), bz_big m j (by omega)]
  · rw [bz_neg m j (by omega), bz_big m ((m : ℤ) - j) (by omega)]

lemma T_eq (m k : ℕ) : T m k = bz m k - bz m ((k : ℤ) - 1) := by
  cases k with
  | zero => simp [T, bz]
  | succ k =>
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring, bz_nat, bz_nat]
    rfl

/-- The summand as a function of an integer index. -/
def Q (m : ℕ) (j : ℤ) : ℤ := (bz m j - bz m (j - 1)) * (bz m (j + 1) - bz m j)

lemma TT (m k : ℕ) : T m k * T m (k + 1) = Q m k := by
  rw [T_eq, T_eq]; unfold Q; push_cast; ring_nf

lemma Q_symm (m : ℕ) (j : ℤ) : Q m ((m : ℤ) - j) = Q m j := by
  unfold Q
  rw [bz_symm, show (m : ℤ) - j - 1 = m - (j + 1) by ring, bz_symm,
    show (m : ℤ) - j + 1 = m - (j - 1) by ring, bz_symm]
  ring

/-- Vandermonde: `∑_k C(m,k) C(m,k+d) = C(2m, m+d)`. -/
lemma V (m d : ℕ) (hd : d ≤ m) :
    ∑ k ∈ range (m + 1), m.choose k * m.choose (k + d) = (2 * m).choose (m + d) := by
  have h1 : (2 * m).choose (m + d) = (2 * m).choose (m - d) := Nat.choose_symm_of_eq_add (by omega)
  rw [h1, two_mul, Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  rw [← sum_subset (s₁ := range (m - d + 1)) (s₂ := range (m + 1))
    (f := fun k => m.choose k * m.choose (k + d))]
  · refine sum_congr rfl (fun k hk => ?_)
    simp only [mem_range] at hk
    rw [Nat.choose_symm_of_eq_add (n := m) (a := m - d - k) (b := k + d) (by omega)]
  · intro k; simp only [mem_range]; intro h; omega
  · intro k hk hk'
    simp only [mem_range] at hk hk'
    rw [Nat.choose_eq_zero_of_lt (n := m) (k := k + d) (by omega)]; simp

lemma VZ (m d : ℕ) (hd : d ≤ m) :
    ∑ k ∈ range (m + 1), bz m k * bz m ((k : ℤ) + d) = ((2 * m).choose (m + d) : ℤ) := by
  rw [← V m d hd]; push_cast
  refine sum_congr rfl (fun k _ => ?_)
  rw [show (k : ℤ) + d = ((k + d : ℕ) : ℤ) by push_cast; ring, bz_nat, bz_nat]

lemma shiftZ (m : ℕ) (e : ℕ) (he : e ≥ 1) :
    ∑ k ∈ range (m + 1), bz m ((k : ℤ) - 1) * bz m ((k : ℤ) - 1 + e)
      = ∑ k ∈ range (m + 1), bz m k * bz m ((k : ℤ) + e) := by
  rw [sum_range_succ', sum_range_succ]
  rw [bz_neg m ((((0 : ℕ) : ℤ)) - 1) (by simp), bz_big m ((m : ℤ) + e) (by omega)]
  simp only [zero_mul, mul_zero, add_zero]
  refine sum_congr rfl (fun k _ => ?_)
  push_cast; ring_nf

lemma full (m : ℕ) (hm : 2 ≤ m) :
    ∑ k ∈ range (m + 1), Q m k
      = 2 * ((2 * m).choose (m + 1) : ℤ) - (2 * m).choose (m + 0) - (2 * m).choose (m + 2) := by
  have e : ∀ k : ℕ, Q m k = bz m k * bz m ((k : ℤ) + (1 : ℕ)) - bz m k * bz m ((k : ℤ) + (0 : ℕ))
      - bz m ((k : ℤ) - 1) * bz m ((k : ℤ) - 1 + (2 : ℕ)) + bz m ((k : ℤ) - 1) * bz m ((k : ℤ) - 1 + (1 : ℕ)) := by
    intro k; unfold Q; push_cast; ring_nf
  rw [sum_congr rfl (fun k _ => e k)]
  simp only [sum_add_distrib, sum_sub_distrib]
  rw [shiftZ m 2 (by norm_num), shiftZ m 1 (by norm_num), VZ m 1 (by omega), VZ m 0 (by omega),
    VZ m 2 (by omega)]
  ring

/-- Half sums. -/
lemma half_even (u : ℕ) :
    2 * ∑ k ∈ range (u + 1), Q (2 * u + 2) k
      = ∑ k ∈ range (2 * u + 2 + 1), Q (2 * u + 2) k
        + (bz (2 * u + 2) ((u : ℤ) + 1) - bz (2 * u + 2) u) ^ 2 := by
  rw [show 2 * u + 2 + 1 = (u + 1) + (1 + (u + 1)) by ring, Finset.sum_range_add _ (u + 1) (1 + (u + 1)),
    Finset.sum_range_add _ 1 (u + 1), sum_range_one]
  have hr : ∑ x ∈ range (u + 1), Q (2 * u + 2) ((u + 1 + (1 + x) : ℕ) : ℤ)
      = ∑ x ∈ range (u + 1), Q (2 * u + 2) (x : ℤ) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl (fun x hx => ?_)
    simp only [mem_range] at hx
    rw [← Q_symm]
    congr 1
    push_cast [show u + 1 - 1 - x = u - x by omega, Nat.cast_sub (show x ≤ u by omega)]
    ring
  rw [hr]
  have hm : Q (2 * u + 2) ((u + 1 + 0 : ℕ) : ℤ) = -(bz (2 * u + 2) ((u : ℤ) + 1) - bz (2 * u + 2) u) ^ 2 := by
    unfold Q
    have hs : bz (2 * u + 2) (((u + 1 + 0 : ℕ) : ℤ) + 1) = bz (2 * u + 2) u := by
      rw [← bz_symm]; congr 1; push_cast; ring
    rw [hs]; push_cast; ring_nf
  rw [hm]; ring

lemma half_odd (u : ℕ) :
    2 * ∑ k ∈ range (u + 1), Q (2 * u + 3) k = ∑ k ∈ range (2 * u + 3 + 1), Q (2 * u + 3) k := by
  rw [show 2 * u + 3 + 1 = (u + 1) + (2 + (u + 1)) by ring, Finset.sum_range_add _ (u + 1) (2 + (u + 1)),
    Finset.sum_range_add _ 2 (u + 1), Finset.sum_range_succ _ 1, sum_range_one]
  have hr : ∑ x ∈ range (u + 1), Q (2 * u + 3) ((u + 1 + (2 + x) : ℕ) : ℤ)
      = ∑ x ∈ range (u + 1), Q (2 * u + 3) (x : ℤ) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl (fun x hx => ?_)
    simp only [mem_range] at hx
    rw [← Q_symm]
    congr 1
    push_cast [show u + 1 - 1 - x = u - x by omega, Nat.cast_sub (show x ≤ u by omega)]
    ring
  rw [hr]
  have h0 : Q (2 * u + 3) ((u + 1 + 0 : ℕ) : ℤ) = 0 := by
    unfold Q
    have hs : bz (2 * u + 3) (((u + 1 + 0 : ℕ) : ℤ) + 1) = bz (2 * u + 3) ((u + 1 + 0 : ℕ) : ℤ) := by
      rw [← bz_symm]; congr 1; push_cast; ring
    rw [hs]; ring
  have h1 : Q (2 * u + 3) ((u + 1 + 1 : ℕ) : ℤ) = 0 := by
    rw [← Q_symm, show ((2 * u + 3 : ℕ) : ℤ) - ((u + 1 + 1 : ℕ) : ℤ) = ((u + 1 + 0 : ℕ) : ℤ) by push_cast; ring]
    exact h0
  rw [h0, h1]; ring

/-- Central binomial in `ℚ`. -/
def cb (r : ℕ) : ℚ := ((2 * r).choose r : ℚ)

lemma chS (N r : ℕ) : ((r : ℚ) + 1) * (N.choose (r + 1) : ℚ) = ((N : ℚ) - r) * (N.choose r : ℚ) := by
  rcases Nat.lt_or_ge N r with h | h
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp
  · have e := Nat.choose_succ_right_eq N r
    have e' : ((N.choose (r + 1) * (r + 1) : ℕ) : ℚ) = ((N.choose r * (N - r) : ℕ) : ℚ) := by rw [e]
    push_cast [Nat.cast_sub h] at e'
    linear_combination e'

lemma cbS (r : ℕ) : cb (r + 1) = 2 * (2 * (r : ℚ) + 1) / ((r : ℚ) + 1) * cb r := by
  unfold cb
  have e := Nat.succ_mul_centralBinom_succ r
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at e
  have e' : (((r + 1) * (2 * (r + 1)).choose (r + 1) : ℕ) : ℚ) = ((2 * (2 * r + 1) * (2 * r).choose r : ℕ) : ℚ) := by
    rw [e]
  push_cast at e'
  have d : ((r : ℚ) + 1) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff d]
  linear_combination e'

/-- `F M = 2 C(2M,M+1) - C(2M,M) - C(2M,M+2)` in terms of `cb M`. -/
def F (M : ℕ) : ℚ := cb M * (2 * M / (M + 1) - 1 - M * (M - 1) / ((M + 1) * (M + 2)))

lemma fullQ (M : ℕ) :
    2 * ((2 * M).choose (M + 1) : ℚ) - (2 * M).choose (M + 0) - (2 * M).choose (M + 2) = F M := by
  have h1 := chS (2 * M) M
  have h2 := chS (2 * M) (M + 1)
  push_cast at h1 h2
  unfold F cb
  have d1 : ((M : ℚ) + 1) ≠ 0 := by positivity
  have d2 : ((M : ℚ) + 2) ≠ 0 := by positivity
  rw [add_zero]
  have e1 : ((2 * M).choose (M + 1) : ℚ) = (M : ℚ) / ((M : ℚ) + 1) * (2 * M).choose M := by
    rw [div_mul_eq_mul_div, eq_div_iff d1]; linear_combination h1
  rw [show M + 1 + 1 = M + 2 by ring] at h2
  have e2 : ((2 * M).choose (M + 2) : ℚ) = ((M : ℚ) - 1) / ((M : ℚ) + 2) * (2 * M).choose (M + 1) := by
    rw [div_mul_eq_mul_div, eq_div_iff d2]; linear_combination h2
  rw [e2, e1]; field_simp

lemma a_odd (u : ℕ) : (a (2 * u + 1) : ℚ)
    = (F (2 * u + 2) + (cb (u + 1) / ((u : ℚ) + 2)) ^ 2) / 2 := by
  have h : 2 * a (2 * u + 1) = ∑ k ∈ range (2 * u + 2 + 1), Q (2 * u + 2) k
        + (bz (2 * u + 2) ((u : ℤ) + 1) - bz (2 * u + 2) u) ^ 2 := by
    rw [← half_even]; unfold a
    rw [show (2 * u + 1 - 1) / 2 = u by omega, show 2 * u + 1 + 1 = 2 * u + 2 by ring]
    rw [sum_congr rfl (fun k _ => TT (2 * u + 2) k)]
  rw [full _ (by omega)] at h
  have hq := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at hq
  rw [show ((u : ℤ) + 1) = ((u + 1 : ℕ) : ℤ) by push_cast; ring, bz_nat, bz_nat] at hq
  push_cast at hq
  rw [show 2 * (2 * u + 2) = 2 * (2 * u + 2) by rfl] at hq
  have hf := fullQ (2 * u + 2)
  push_cast at hf
  have hc := chS (2 * u + 2) u
  push_cast at hc
  have hcb : cb (u + 1) = ((2 * u + 2).choose (u + 1) : ℚ) := by
    unfold cb; congr 2
  have d : ((u : ℚ) + 2) ≠ 0 := by positivity
  have e3 : ((2 * u + 2).choose u : ℚ) = ((u : ℚ) + 1) / ((u : ℚ) + 2) * cb (u + 1) := by
    rw [hcb]; field_simp; linear_combination -hc
  rw [e3, ← hcb] at hq
  have hF : F (2 * u + 2) = 2 * ((2 * (2 * u + 2)).choose (2 * u + 2 + 1) : ℚ)
      - ((2 * (2 * u + 2)).choose (2 * u + 2) : ℚ) - ((2 * (2 * u + 2)).choose (2 * u + 2 + 2) : ℚ) := by
    rw [← fullQ]
  rw [hF]
  field_simp
  field_simp at hq
  linear_combination hq

lemma a_even (u : ℕ) : (a (2 * u + 2) : ℚ) = F (2 * u + 3) / 2 := by
  have h : 2 * a (2 * u + 2) = ∑ k ∈ range (2 * u + 3 + 1), Q (2 * u + 3) k := by
    rw [← half_odd]; unfold a
    rw [show (2 * u + 2 - 1) / 2 = u by omega, show 2 * u + 2 + 1 = 2 * u + 3 by ring]
    rw [sum_congr rfl (fun k _ => TT (2 * u + 3) k)]
  rw [full _ (by omega)] at h
  have hq := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at hq
  rw [← fullQ]
  push_cast
  linear_combination hq / 2

end OMA.S_oeis_a027302

namespace OMA.S_oeis_a027302
open Finset

theorem solution_main :
    ∀ n : ℕ, 5 ≤ n →
      -((n : ℤ) + 2) * (13 * n - 2) * (3 + n) ^ 2 * a n
        + 10 * (8 * (n : ℤ) ^ 2 + 3 * n - 8) * (n + 2) ^ 2 * a (n - 1)
        + 8 * (12 * (n : ℤ) ^ 4 + 47 * n ^ 3 + 52 * n ^ 2 + 67 * n + 20) * a (n - 2)
        - 160 * (8 * (n : ℤ) ^ 2 + 3 * n - 8) * (n - 1) ^ 2 * a (n - 3)
        + 128 * (7 * (n : ℤ) + 4) * (2 * n - 5) * (-2 + n) ^ 2 * a (n - 4) = 0 := by
  intro n hn
  rcases Nat.even_or_odd' n with ⟨s, hs | hs⟩
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 3 := ⟨s - 3, by omega⟩
    subst hs
    rw [show 2 * (t + 3) - 1 = 2 * (t + 2) + 1 by omega, show 2 * (t + 3) - 2 = 2 * (t + 1) + 2 by omega,
      show 2 * (t + 3) - 3 = 2 * (t + 1) + 1 by omega, show 2 * (t + 3) - 4 = 2 * t + 2 by omega]
    rw [← Int.cast_inj (α := ℚ)]
    push_cast
    rw [show 2 * (t + 3) = 2 * (t + 2) + 2 by ring, a_even (t + 2), a_odd (t + 2), a_even (t + 1),
      a_odd (t + 1), a_even t]
    unfold F
    push_cast
    have h1 : cb (2 * (t + 1) + 2) = 2 * (2 * ((2 * t + 3 : ℕ) : ℚ) + 1) / (((2 * t + 3 : ℕ) : ℚ) + 1) * cb (2 * t + 3) := by
      rw [show 2 * (t + 1) + 2 = (2 * t + 3) + 1 by ring]; exact cbS _
    have h2 : cb (2 * (t + 1) + 3) = 2 * (2 * ((2 * (t + 1) + 2 : ℕ) : ℚ) + 1) / (((2 * (t + 1) + 2 : ℕ) : ℚ) + 1) * cb (2 * (t + 1) + 2) := by
      rw [show 2 * (t + 1) + 3 = (2 * (t + 1) + 2) + 1 by ring]; exact cbS _
    have h3 : cb (2 * (t + 2) + 2) = 2 * (2 * ((2 * (t + 1) + 3 : ℕ) : ℚ) + 1) / (((2 * (t + 1) + 3 : ℕ) : ℚ) + 1) * cb (2 * (t + 1) + 3) := by
      rw [show 2 * (t + 2) + 2 = (2 * (t + 1) + 3) + 1 by ring]; exact cbS _
    have h4 : cb (2 * (t + 2) + 3) = 2 * (2 * ((2 * (t + 2) + 2 : ℕ) : ℚ) + 1) / (((2 * (t + 2) + 2 : ℕ) : ℚ) + 1) * cb (2 * (t + 2) + 2) := by
      rw [show 2 * (t + 2) + 3 = (2 * (t + 2) + 2) + 1 by ring]; exact cbS _
    have h5 := cbS (t + 2)
    rw [h4, h3, h2, h1, h5, show t + 1 + 1 = t + 2 by ring]
    push_cast
    field_simp
    ring
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
    subst hs
    rw [show 2 * (t + 2) + 1 - 1 = 2 * (t + 1) + 2 by omega, show 2 * (t + 2) + 1 - 2 = 2 * (t + 1) + 1 by omega,
      show 2 * (t + 2) + 1 - 3 = 2 * t + 2 by omega, show 2 * (t + 2) + 1 - 4 = 2 * t + 1 by omega]
    rw [← Int.cast_inj (α := ℚ)]
    push_cast
    rw [a_odd (t + 2), a_even (t + 1), a_odd (t + 1), a_even t, a_odd t]
    unfold F
    push_cast
    have h0 : cb (2 * t + 3) = 2 * (2 * ((2 * t + 2 : ℕ) : ℚ) + 1) / (((2 * t + 2 : ℕ) : ℚ) + 1) * cb (2 * t + 2) := by
      rw [show 2 * t + 3 = (2 * t + 2) + 1 by ring]; exact cbS _
    have h1 : cb (2 * (t + 1) + 2) = 2 * (2 * ((2 * t + 3 : ℕ) : ℚ) + 1) / (((2 * t + 3 : ℕ) : ℚ) + 1) * cb (2 * t + 3) := by
      rw [show 2 * (t + 1) + 2 = (2 * t + 3) + 1 by ring]; exact cbS _
    have h2 : cb (2 * (t + 1) + 3) = 2 * (2 * ((2 * (t + 1) + 2 : ℕ) : ℚ) + 1) / (((2 * (t + 1) + 2 : ℕ) : ℚ) + 1) * cb (2 * (t + 1) + 2) := by
      rw [show 2 * (t + 1) + 3 = (2 * (t + 1) + 2) + 1 by ring]; exact cbS _
    have h3 : cb (2 * (t + 2) + 2) = 2 * (2 * ((2 * (t + 1) + 3 : ℕ) : ℚ) + 1) / (((2 * (t + 1) + 3 : ℕ) : ℚ) + 1) * cb (2 * (t + 1) + 3) := by
      rw [show 2 * (t + 2) + 2 = (2 * (t + 1) + 3) + 1 by ring]; exact cbS _
    have h5 := cbS (t + 2)
    have h6 := cbS (t + 1)
    rw [h3, h2, h1, h0, h5, show t + 2 = t + 1 + 1 by ring, h6]
    push_cast
    field_simp
    ring

end OMA.S_oeis_a027302

theorem OMA.solution : type_of% @OMA.S_oeis_a027302.main := OMA.S_oeis_a027302.solution_main
