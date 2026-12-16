import OMAStatements.S_oeis_a045740

namespace OMA.S_oeis_a045740


/-! ### The formula, reindexed by the number of edges -/

/-- The term of the formula with k = n - j components (j edges): (n - j) C(n, j+1) C(n+2j, j) / (n + 2j). -/
def U (n j : ℕ) : ℚ := ((n : ℚ) - j) * (n.choose (j + 1) : ℚ) * ((n + 2 * j).choose j : ℚ) / ((n : ℚ) + 2 * j)

lemma U_eq_zero {n j : ℕ} (h : n ≤ j) : U n j = 0 := by
  rw [U, Nat.choose_eq_zero_of_lt (by omega : n < j + 1)]
  simp

/-- The term of the entry's formula at k = i + 1 components and n = i + 1 + j points. -/
lemma term_eq (i j : ℕ) :
    ((i + 1 : ℕ) : ℚ) * ((i + 1 + j).choose (i + 1 - 1) : ℚ) * ((3 * (i + 1 + j) - 2 * (i + 1) - 1).choose j : ℚ) /
      (2 * ((i + 1 + j : ℕ) : ℚ) - ((i + 1 : ℕ) : ℚ)) = U (i + 1 + j) j := by
  have hs : (i + 1 + j).choose (i + 1 - 1) = (i + 1 + j).choose (j + 1) := by
    rw [show i + 1 - 1 = i by omega]
    exact Nat.choose_symm_of_eq_add (by ring)
  have hc : ((i + 3 * j).choose j : ℚ) * ((i + 3 * j + 1 : ℕ) : ℚ) =
      ((i + 3 * j + 1).choose j : ℚ) * ((i + 2 * j + 1 : ℕ) : ℚ) := by
    have e := Nat.choose_mul_succ_eq (i + 3 * j) j
    rw [show i + 3 * j + 1 - j = i + 2 * j + 1 by omega] at e
    exact_mod_cast e
  rw [U, hs, show 3 * (i + 1 + j) - 2 * (i + 1) - 1 = i + 3 * j by omega,
    show i + 1 + j + 2 * j = i + 3 * j + 1 by ring,
    show (2 * ((i + 1 + j : ℕ) : ℚ) - ((i + 1 : ℕ) : ℚ)) = ((i + 2 * j + 1 : ℕ) : ℚ) by push_cast; ring,
    show (((i + 1 + j : ℕ) : ℚ) - (j : ℚ)) = ((i + 1 : ℕ) : ℚ) by push_cast; ring,
    show (((i + 1 + j : ℕ) : ℚ) + 2 * (j : ℚ)) = ((i + 3 * j + 1 : ℕ) : ℚ) by push_cast; ring,
    div_eq_div_iff (by positivity) (by positivity)]
  linear_combination ((i + 1 : ℕ) : ℚ) * ((i + 1 + j).choose (j + 1) : ℚ) * hc

/-- The entry's formula as a sum over the number of edges. -/
theorem a_eq_sum (n : ℕ) : a n = ∑ j ∈ Finset.range n, U n j := by
  rw [a]
  refine Finset.sum_nbij' (fun k => n - k) (fun j => n - j) (fun k hk => ?_) (fun j hj => ?_) (fun k hk => ?_)
    (fun j hj => ?_) (fun k hk => ?_)
  · rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · grind
  · grind
  · rw [Finset.mem_Icc] at hk
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, n = i + 1 + j := ⟨n - (i + 1), by omega⟩
    rw [show i + 1 + j - (i + 1) = j by omega]
    exact term_eq i j

lemma a_ext (n L : ℕ) (hL : n ≤ L) : a n = ∑ j ∈ Finset.range L, U n j := by
  rw [a_eq_sum]
  refine Finset.sum_subset (Finset.range_subset_range.2 hL) (fun j _ hj => ?_)
  rw [Finset.mem_range, not_lt] at hj
  exact U_eq_zero (by omega)

/-! ### Shift relations -/

/-- C(m, k) (m + 1) = C(m + 1, k) (m + 1 - k), for every k. -/
lemma cm (m k : ℕ) : (m.choose k : ℚ) * ((m : ℚ) + 1) = ((m + 1).choose k : ℚ) * ((m : ℚ) + 1 - k) := by
  rcases Nat.lt_or_ge (m + 1) k with h | h
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < k), Nat.choose_eq_zero_of_lt h]
    simp
  · have e : (m.choose k : ℚ) * ((m + 1 : ℕ) : ℚ) = ((m + 1).choose k : ℚ) * ((m + 1 - k : ℕ) : ℚ) := by
      exact_mod_cast Nat.choose_mul_succ_eq m k
    rw [Nat.cast_sub h] at e
    push_cast at e
    linear_combination e

/-- C(m, k + 1) (k + 1) = C(m, k) (m - k), for every k. -/
lemma cs (m k : ℕ) : (m.choose (k + 1) : ℚ) * ((k : ℚ) + 1) = (m.choose k : ℚ) * ((m : ℚ) - k) := by
  rcases Nat.lt_or_ge m k with h | h
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < k + 1), Nat.choose_eq_zero_of_lt h]
    simp
  · have e : (m.choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) = (m.choose k : ℚ) * ((m - k : ℕ) : ℚ) := by
      exact_mod_cast Nat.choose_succ_right_eq m k
    rw [Nat.cast_sub h] at e
    push_cast at e
    linear_combination e

lemma cX2 (n j : ℕ) : ((n + 2).choose (j + 1) : ℚ) = ((n + 3).choose (j + 1) : ℚ) * ((n : ℚ) + 2 - j) / ((n : ℚ) + 3) := by
  rw [eq_div_iff (by positivity)]
  have e := cm (n + 2) (j + 1)
  rw [show n + 2 + 1 = n + 3 from rfl] at e
  push_cast at e
  linear_combination e

lemma cX1 (n j : ℕ) : ((n + 1).choose (j + 1) : ℚ) = ((n + 2).choose (j + 1) : ℚ) * ((n : ℚ) + 1 - j) / ((n : ℚ) + 2) := by
  rw [eq_div_iff (by positivity)]
  have e := cm (n + 1) (j + 1)
  rw [show n + 1 + 1 = n + 2 from rfl] at e
  push_cast at e
  linear_combination e

lemma cX0 (n j : ℕ) : (n.choose (j + 1) : ℚ) = ((n + 1).choose (j + 1) : ℚ) * ((n : ℚ) - j) / ((n : ℚ) + 1) := by
  rw [eq_div_iff (by positivity)]
  have e := cm n (j + 1)
  push_cast at e
  linear_combination e

lemma cX3 (n j : ℕ) : ((n + 3).choose (j + 2) : ℚ) = ((n + 3).choose (j + 1) : ℚ) * ((n : ℚ) + 2 - j) / ((j : ℚ) + 2) := by
  rw [eq_div_iff (by positivity)]
  have e := cs (n + 3) (j + 1)
  push_cast at e
  linear_combination e

lemma cY1 (n j : ℕ) : ((n + 2 * j + 1).choose j : ℚ) = ((n + 2 * j).choose j : ℚ) * ((n : ℚ) + 2 * j + 1) / ((n : ℚ) + j + 1) := by
  rw [eq_div_iff (by positivity)]
  have e := cm (n + 2 * j) j
  push_cast at e
  linear_combination -e

lemma cY2 (n j : ℕ) :
    ((n + 2 * j + 2).choose j : ℚ) = ((n + 2 * j + 1).choose j : ℚ) * ((n : ℚ) + 2 * j + 2) / ((n : ℚ) + j + 2) := by
  rw [eq_div_iff (by positivity)]
  have e := cm (n + 2 * j + 1) j
  rw [show n + 2 * j + 1 + 1 = n + 2 * j + 2 from rfl] at e
  push_cast at e
  linear_combination -e

lemma cY3 (n j : ℕ) :
    ((n + 2 * j + 3).choose j : ℚ) = ((n + 2 * j + 2).choose j : ℚ) * ((n : ℚ) + 2 * j + 3) / ((n : ℚ) + j + 3) := by
  rw [eq_div_iff (by positivity)]
  have e := cm (n + 2 * j + 2) j
  rw [show n + 2 * j + 2 + 1 = n + 2 * j + 3 from rfl] at e
  push_cast at e
  linear_combination -e

lemma cY4 (n j : ℕ) :
    ((n + 2 * j + 2).choose (j + 1) : ℚ) = ((n + 2 * j + 1).choose j : ℚ) * ((n : ℚ) + 2 * j + 2) / ((j : ℚ) + 1) := by
  rw [eq_div_iff (by positivity)]
  have e : (((n + 2 * j + 1 + 1 : ℕ) : ℚ)) * ((n + 2 * j + 1).choose j : ℚ) =
      ((n + 2 * j + 1 + 1).choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (n + 2 * j + 1) j
  rw [show n + 2 * j + 1 + 1 = n + 2 * j + 2 from rfl] at e
  push_cast at e
  linear_combination -e

/-- The certificate's base: C(n+3, j+1) C(n+2j, j) / ((n+2j)(n+j+1)(n+j+2)(n+j+3)). -/
def W (n j : ℕ) : ℚ :=
  ((n + 3).choose (j + 1) : ℚ) * ((n + 2 * j).choose j : ℚ) /
    (((n : ℚ) + 2 * j) * ((n : ℚ) + j + 1) * ((n : ℚ) + j + 2) * ((n : ℚ) + j + 3))

/-! ### Everything as a multiple of C(n+3, j+1) C(n+2j, j) -/

lemma qU0 (n j : ℕ) (hn : 1 ≤ n) : U n j = ((n + 3).choose (j + 1) : ℚ) * ((n + 2 * j).choose j : ℚ) *
    (((n : ℚ) - j) ^ 2 * ((n : ℚ) + 1 - j) * ((n : ℚ) + 2 - j) /
      (((n : ℚ) + 1) * ((n : ℚ) + 2) * ((n : ℚ) + 3) * ((n : ℚ) + 2 * j))) := by
  rw [U, cX0, cX1, cX2]
  field_simp

lemma qU1 (n j : ℕ) : U (n + 1) j = ((n + 3).choose (j + 1) : ℚ) * ((n + 2 * j).choose j : ℚ) *
    (((n : ℚ) + 1 - j) ^ 2 * ((n : ℚ) + 2 - j) / (((n : ℚ) + 2) * ((n : ℚ) + 3) * ((n : ℚ) + j + 1))) := by
  rw [U, show n + 1 + 2 * j = n + 2 * j + 1 by ring, cX1, cX2, cY1]
  push_cast
  field_simp
  ring

lemma qU2 (n j : ℕ) : U (n + 2) j = ((n + 3).choose (j + 1) : ℚ) * ((n + 2 * j).choose j : ℚ) *
    (((n : ℚ) + 2 - j) ^ 2 * ((n : ℚ) + 2 * j + 1) / (((n : ℚ) + 3) * ((n : ℚ) + j + 1) * ((n : ℚ) + j + 2))) := by
  rw [U, show n + 2 + 2 * j = n + 2 * j + 2 by ring, cX2, cY2, cY1]
  push_cast
  field_simp
  ring

lemma qU3 (n j : ℕ) : U (n + 3) j = ((n + 3).choose (j + 1) : ℚ) * ((n + 2 * j).choose j : ℚ) *
    (((n : ℚ) + 3 - j) * ((n : ℚ) + 2 * j + 1) * ((n : ℚ) + 2 * j + 2) /
      (((n : ℚ) + j + 1) * ((n : ℚ) + j + 2) * ((n : ℚ) + j + 3))) := by
  rw [U, show n + 3 + 2 * j = n + 2 * j + 3 by ring, cY3, cY2, cY1]
  push_cast
  field_simp
  ring

lemma qW0 (n j : ℕ) : W n j = ((n + 3).choose (j + 1) : ℚ) * ((n + 2 * j).choose j : ℚ) *
    (1 / (((n : ℚ) + 2 * j) * ((n : ℚ) + j + 1) * ((n : ℚ) + j + 2) * ((n : ℚ) + j + 3))) := by
  rw [W, mul_one_div]

lemma qW1 (n j : ℕ) : W n (j + 1) = ((n + 3).choose (j + 1) : ℚ) * ((n + 2 * j).choose j : ℚ) *
    (((n : ℚ) + 2 - j) * ((n : ℚ) + 2 * j + 1) / (((j : ℚ) + 1) * ((j : ℚ) + 2) * ((n : ℚ) + j + 1) *
      ((n : ℚ) + j + 2) * ((n : ℚ) + j + 3) * ((n : ℚ) + j + 4))) := by
  rw [W, show j + 1 + 1 = j + 2 from rfl, show n + 2 * (j + 1) = n + 2 * j + 2 by ring, cX3, cY4, cY1]
  push_cast
  field_simp
  ring

/-! ### The minimal operator of the sequence and its certificate -/

/-- The minimal operator of the sequence: e(n) = m0 a(n) + m1 a(n+1) + m2 a(n+2) + m3 a(n+3). -/
def m0 (n : ℕ) : ℚ :=
  -56100 - 144400 * (n : ℚ) - 110515 * (n : ℚ) ^ 2 - 3100 * (n : ℚ) ^ 3 + 28175 * (n : ℚ) ^ 4
  + 9800 * (n : ℚ) ^ 5 + 740 * (n : ℚ) ^ 6
def m1 (n : ℕ) : ℚ :=
  -4320 - 4500 * (n : ℚ) - 27974 * (n : ℚ) ^ 2 - 72162 * (n : ℚ) ^ 3 - 57188 * (n : ℚ) ^ 4
  - 16272 * (n : ℚ) ^ 5 - 1184 * (n : ℚ) ^ 6
def m2 (n : ℕ) : ℚ :=
  -2880 - 84792 * (n : ℚ) - 305980 * (n : ℚ) ^ 2 - 422012 * (n : ℚ) ^ 3 - 260664 * (n : ℚ) ^ 4
  - 67456 * (n : ℚ) ^ 5 - 4736 * (n : ℚ) ^ 6
def m3 (n : ℕ) : ℚ :=
  1080 + 26752 * (n : ℚ) + 75478 * (n : ℚ) ^ 2 + 82330 * (n : ℚ) ^ 3 + 40660 * (n : ℚ) ^ 4
  + 8728 * (n : ℚ) ^ 5 + 592 * (n : ℚ) ^ 6

/-- The certificate: G(n, j) = cp(n, j) W(n, j), cp a polynomial in j. -/
def cp (n j : ℕ) : ℚ :=
  ((-1515276 * (n : ℚ) - 7357380 * (n : ℚ) ^ 2 - 14729203 * (n : ℚ) ^ 3 - 15912410 * (n : ℚ) ^ 4
      - 10148696 * (n : ℚ) ^ 5 - 3898730 * (n : ℚ) ^ 6 - 872957 * (n : ℚ) ^ 7 - 102200 * (n : ℚ) ^ 8
      - 4588 * (n : ℚ) ^ 9) * (j : ℚ) + (-1152 - 1907934 * (n : ℚ) - 9345147 * (n : ℚ) ^ 2
      - 18576390 * (n : ℚ) ^ 3 - 19655148 * (n : ℚ) ^ 4 - 12129569 * (n : ℚ) ^ 5 - 4465771 * (n : ℚ) ^ 6
      - 952665 * (n : ℚ) ^ 7 - 106196 * (n : ℚ) ^ 8 - 4588 * (n : ℚ) ^ 9) * (j : ℚ) ^ 2 + (-79548
      - 403640 * (n : ℚ) - 1326973 * (n : ℚ) ^ 2 - 2518484 * (n : ℚ) ^ 3 - 2641783 * (n : ℚ) ^ 4
      - 1535747 * (n : ℚ) ^ 5 - 483973 * (n : ℚ) ^ 6 - 74676 * (n : ℚ) ^ 7
      - 3996 * (n : ℚ) ^ 8) * (j : ℚ) ^ 3 + (-103626 - 36237 * (n : ℚ) + 810579 * (n : ℚ) ^ 2
      + 1636979 * (n : ℚ) ^ 3 + 1315519 * (n : ℚ) ^ 4 + 503262 * (n : ℚ) ^ 5 + 87212 * (n : ℚ) ^ 6
      + 5032 * (n : ℚ) ^ 7) * (j : ℚ) ^ 4 + (-8142 - 7565 * (n : ℚ) + 140688 * (n : ℚ) ^ 2
      + 291831 * (n : ℚ) ^ 3 + 208832 * (n : ℚ) ^ 4 + 57692 * (n : ℚ) ^ 5
      + 4144 * (n : ℚ) ^ 6) * (j : ℚ) ^ 5 + (22698 + 23715 * (n : ℚ) - 9888 * (n : ℚ) ^ 2
      - 17961 * (n : ℚ) ^ 3 - 5880 * (n : ℚ) ^ 4 - 444 * (n : ℚ) ^ 5) * (j : ℚ) ^ 6 + (5610 + 6025 * (n : ℚ)
      - 791 * (n : ℚ) ^ 2 - 1516 * (n : ℚ) ^ 3 - 148 * (n : ℚ) ^ 4) * (j : ℚ) ^ 7) /
    ((n : ℚ) + 3)

def G (n j : ℕ) : ℚ := cp n j * W n j

/-- The certificate identity, term by term, for every j. -/
lemma cert (n j : ℕ) (hn : 1 ≤ n) :
    m0 n * U n j + m1 n * U (n + 1) j + m2 n * U (n + 2) j + m3 n * U (n + 3) j = G n (j + 1) - G n j := by
  simp only [G]
  rw [qU0 n j hn, qU1 n j, qU2 n j, qU3 n j, qW1 n j, qW0 n j]
  simp only [cp, m0, m1, m2, m3]
  push_cast
  field_simp
  ring

/-- M at n: e(n) = m0 a(n) + m1 a(n+1) + m2 a(n+2) + m3 a(n+3). -/
def e (n : ℕ) : ℚ := m0 n * a n + m1 n * a (n + 1) + m2 n * a (n + 2) + m3 n * a (n + 3)

/-- The telescoper annihilates the formula, for every n ≥ 1. -/
theorem e_eq_zero (n : ℕ) (hn : 1 ≤ n) : e n = 0 := by
  have g0 : G n 0 = 0 := by simp [G, cp]
  have g1 : G n (n + 3) = 0 := by
    rw [G, W, Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [e, a_ext n (n + 3) (by omega), a_ext (n + 1) (n + 3) (by omega), a_ext (n + 2) (n + 3) (by omega),
    a_ext (n + 3) (n + 3) le_rfl, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl (fun j _ => cert n j hn), Finset.sum_range_sub (G n), g0, g1, sub_zero]

/-! ### The recurrence -/

/-- Controls: the entry's data a(1..21). -/
theorem controls :
    a 1 = 1 ∧ a 2 = 3 ∧ a 3 = 12 ∧ a 4 = 62 ∧ a 5 = 370 ∧ a 6 = 2397 ∧ a 7 = 16345 ∧ a 8 = 115376 ∧
    a 9 = 834786 ∧ a 10 = 6152285 ∧ a 11 = 45990120 ∧ a 12 = 347673108 ∧ a 13 = 2652283517 ∧ a 14 =
    20385035972 ∧ a 15 = 157656007680 ∧ a 16 = 1225743120520 ∧ a 17 = 9572972899946 ∧ a 18 =
    75056029550721 ∧ a 19 = 590469939950716 ∧ a 20 = 4659115833115680 ∧ a 21 = 36859770507695688 :=
    by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

end OMA.S_oeis_a045740

open OMA.S_oeis_a045740 in
theorem OMA.solution : type_of% @OMA.S_oeis_a045740.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have h1 := e_eq_zero (m + 1) (by omega)
  have h2 := e_eq_zero (m + 2) (by omega)
  simp only [e, m0, m1, m2, m3, Nat.add_assoc, Nat.reduceAdd] at h1 h2
  push_cast at h1 h2
  rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega,
    show m + 5 - 4 = m + 1 by omega]
  push_cast
  have hD : (148 * (m : ℚ) ^ 4 + 2700 * (m : ℚ) ^ 3 + 15251 * (m : ℚ) ^ 2 + 34629 * (m : ℚ) + 27540) ≠ 0 := by
    positivity
  refine (mul_eq_zero.1 ?_).resolve_left hD
  linear_combination (706746552699 - 219831799497 * ((m : ℚ) + 5) - 71209892826 * ((m : ℚ) + 5) ^ 2) * h1 +
    (109031255382 - 24034951267 * ((m : ℚ) + 5) - 7912210314 * ((m : ℚ) + 5) ^ 2) * h2
