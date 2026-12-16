import OMAStatements.S_oeis_a369425

noncomputable section

namespace KurkovProof

open PowerSeries Finset OMA.S_oeis_a369425

abbrev S := PowerSeries ℤ
abbrev x : S := X
abbrev F : S := (1 + x) * invOneSub

private def H (l k : ℕ) : ℤ := A142978 (l + 1) k
private def D (k : ℕ) : S := PowerSeries.mk (fun l => H l k)

private theorem pascalSum (l : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ range (l + 2), ((l+1).choose i : ℤ) * f i =
      (∑ i ∈ range (l + 1), (l.choose i : ℤ) * f i) +
      ∑ i ∈ range (l + 1), (l.choose i : ℤ) * f (i+1) := by
  rw [sum_range_succ' (n := l+1)]
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib,
    Nat.choose_zero_right, Nat.cast_one, one_mul]
  have h := sum_range_succ' (fun i => (l.choose i : ℤ) * f i) (l+1)
  rw [sum_range_succ (n := l+1)] at h
  simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self l), Nat.cast_zero,
    zero_mul, add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul] at h
  linarith

private theorem stepH (l k : ℕ) :
    H (l+1) (k+1) - H (l+1) k = H l k + H l (k+1) := by
  unfold H A142978
  simp only [Nat.add_sub_cancel, ← sum_sub_distrib, ← mul_sub]
  simp_rw [show ∀ i : ℕ, k+1+i = (k+i)+1 by omega, Nat.choose_succ_succ (k + _) (l+1),
    Nat.cast_add, add_sub_cancel_right]
  rw [pascalSum]
  simp [Nat.add_assoc]

private theorem hzero (l : ℕ) : H l 0 = 0 := by
  unfold H A142978
  apply sum_eq_zero
  intro i hi
  simp [Nat.choose_eq_zero_of_lt (show i < l+1 from mem_range.mp hi)]

private theorem d0 : D 0 = 0 := by ext l; simp [D, hzero]

private theorem xcoeff (p : S) (n : ℕ) : coeff (n+1) (x*p) = coeff n p := by
  simp

private theorem geom : (1-x)*invOneSub = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero => simp [invOneSub, coeff_zero_eq_constantCoeff]
  | succ n => simp [invOneSub, coeff_one]

private theorem row (k : ℕ) : (1-x)*D (k+1) = (1+x)*D k + 1 := by
  ext n
  simp only [sub_mul, add_mul, one_mul, map_sub, map_add]
  cases n with
  | zero => simp [D, H, A142978, coeff_zero_eq_constantCoeff]
  | succ n =>
    simp only [xcoeff, D, coeff_mk, coeff_one, Nat.succ_ne_zero, if_false, add_zero]
    linarith [stepH n k]

private theorem increment (m : ℕ) : (1+x)*(D (m+1)-D m) = F^(m+1) := by
  induction m with
  | zero =>
    have h := row 0
    rw [d0] at *
    simp only [mul_zero, zero_add] at h
    have h' : D 1 = invOneSub := by linear_combination invOneSub * h - D 1 * geom
    simp [h']
  | succ m ih =>
    have h : (1-x)*(D (m+2)-D (m+1)) = (1+x)*(D (m+1)-D m) := by
      linear_combination row (m+1) - row m
    rw [ih] at h
    rw [pow_succ F (m+1)]
    change _ = F ^ (m+1) * ((1+x)*invOneSub)
    rw [← h]
    linear_combination -((1+x)*(D (m+2)-D (m+1))) * geom

private def tri (m : ℕ) := m*(m+1)/2

private theorem nextTri (m : ℕ) : tri (m+1) = tri m + m+1 := by
  unfold tri
  rw [show (m+1)*(m+1+1) = m*(m+1)+2*(m+1) by ring]
  omega

private theorem twiceTri (m : ℕ) : 2 * tri m = m*(m+1) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [nextTri]; nlinarith

private theorem smallTri (m : ℕ) : m ≤ tri m := by
  induction m with
  | zero => decide
  | succ m ih => rw [nextTri]; omega

private theorem stair (m k : ℕ) : m ≤ A003056 k ↔ tri m ≤ k := by
  have h1 : 1 ≤ Nat.sqrt (1+8*k) := Nat.le_sqrt.mpr (by omega)
  have e : m ≤ A003056 k ↔ 2*m+1 ≤ Nat.sqrt (1+8*k) := by unfold A003056; omega
  rw [e, Nat.le_sqrt]
  constructor <;> intro h <;> nlinarith [twiceTri m]

private theorem splitStair (n : ℕ) :
    A003056 (n+1) = A003056 n ∨
    (A003056 (n+1) = A003056 n + 1 ∧ tri (A003056 n + 1) = n+1) := by
  have a := (stair (A003056 n) n).mp le_rfl
  have b : n < tri (A003056 n + 1) := lt_of_not_ge (fun h => by have := (stair _ _).mpr h; omega)
  have c := (stair (A003056 n) (n+1)).mpr (by omega)
  by_cases he : A003056 (n+1) = A003056 n
  · exact Or.inl he
  right
  have d : A003056 n + 1 ≤ A003056 (n+1) := by omega
  have e := (stair _ _).mp d
  have f : ¬ A003056 n + 2 ≤ A003056 (n+1) := by
    intro hf
    have h := (stair _ _).mp hf
    rw [nextTri] at h
    omega
  omega

private def B (n : ℕ) : S := ∑ k ∈ Icc 1 n, x^k * D (A003056 k)
private def E (m : ℕ) : S := ∑ j ∈ Icc 1 m, x^(tri j) * F^j

private theorem cut (n : ℕ) :
    (1-x^2)*B n + x^(n+1)*((1+x)*D (A003056 n)) = E (A003056 n) := by
  induction n with
  | zero => simp [B, E, show A003056 0 = 0 by decide, d0]
  | succ n ih =>
    have hb : B (n+1) = B n + x^(n+1)*D (A003056 (n+1)) :=
      sum_Icc_succ_top (by omega) _
    rw [hb]
    rcases splitStair n with h | ⟨h, ht⟩
    · rw [h, ← ih, pow_succ x (n+1)]; ring
    · have he : E (A003056 n + 1) = E (A003056 n) +
          x^(tri (A003056 n + 1))* F^(A003056 n + 1) := sum_Icc_succ_top (by omega) _
      rw [h, he, ht, ← ih, pow_succ x (n+1), ← increment]
      ring

private theorem lowB {k n : ℕ} (h : k ≤ n) : coeff k (B n) = b k := by
  unfold B b
  rw [map_sum]
  symm
  apply sum_subset_zero_on_sdiff (Icc_subset_Icc le_rfl h)
  · intro i hi
    have hi' := mem_sdiff.mp hi
    have : ¬ i ≤ k := fun hh => hi'.2 (mem_Icc.mpr ⟨(mem_Icc.mp hi'.1).1, hh⟩)
    simp [coeff_X_pow_mul', this]
  · intro i hi
    simp [coeff_X_pow_mul', (mem_Icc.mp hi).2, D, H]

private theorem lowE (n : ℕ) : coeff n (E (A003056 n)) = a n := by
  unfold E a
  rw [map_sum]
  have hs := (smallTri (A003056 n)).trans ((stair _ _).mp le_rfl)
  apply sum_subset_zero_on_sdiff (Icc_subset_Icc le_rfl hs)
  · intro i hi
    have hi' := mem_sdiff.mp hi
    have hx : ¬ i ≤ A003056 n := fun hh => hi'.2 (mem_Icc.mpr ⟨(mem_Icc.mp hi'.1).1, hh⟩)
    have ht : ¬ tri i ≤ n := fun hh => hx ((stair i n).mpr hh)
    change coeff n (x^(tri i) * F^i) = 0
    rw [coeff_X_pow_mul', if_neg ht]
  · intro i hi
    rfl

theorem answer (n : ℕ) : a n = b n - b (n-2) := by
  have h := congrArg (coeff (R := ℤ) n) (cut n)
  rw [map_add, sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_X_pow_mul',
    if_neg (by omega : ¬ n+1 ≤ n), add_zero, lowB le_rfl, lowE] at h
  rw [← h]
  by_cases h2 : 2 ≤ n
  · rw [if_pos h2, lowB (by omega)]
  · rw [if_neg h2, show n-2=0 by omega]
    simp [b]

end KurkovProof

theorem OMA.solution : type_of% @OMA.S_oeis_a369425.main := by
  intro n _
  exact KurkovProof.answer n
