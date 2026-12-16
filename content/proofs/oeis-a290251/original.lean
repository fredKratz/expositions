import OMAStatements.S_oeis_a290251

open OMA.S_oeis_a290251

namespace A290251Proof

/-- Number of 1's in the binary expansion. -/
def o (n : ℕ) : ℕ := (Nat.digits 2 n).count 1

/-- Number of 0's in the binary expansion. -/
def z (n : ℕ) : ℕ := (Nat.digits 2 n).count 0

lemma ones_zero : o 0 = 0 := by decide

lemma ones_step (i : ℕ) : o i = i % 2 + o (i / 2) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [o]
  · unfold o
    rw [Nat.digits_def' (by norm_num) hi, List.count_cons]
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h] <;> omega

lemma zeros_step {n : ℕ} (hn : 0 < n) :
    z n = (if n % 2 = 0 then 1 else 0) + z (n / 2) := by
  unfold z
  rw [Nat.digits_def' (by norm_num) hn, List.count_cons]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega

lemma zeros_one : z 1 = 0 := by decide

/-- In 2^m + i with i < 2^m, the 0's of the top m digits are the non-1's of i. -/
lemma key_z (m : ℕ) : ∀ i, i < 2 ^ m → z (2 ^ m + i) + o i = m := by
  induction m with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by simpa using hi
    simp [zeros_one, ones_zero]
  | succ m ih =>
    intro i hi
    have hP : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    rw [h2] at hi ⊢
    set P := 2 ^ m with hPdef
    have hn : 0 < 2 * P + i := by omega
    rw [zeros_step hn, ones_step i]
    have e1 : (2 * P + i) % 2 = i % 2 := by omega
    have e2 : (2 * P + i) / 2 = P + i / 2 := by omega
    rw [e1, e2]
    have := ih (i / 2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h] <;> omega

/-- Complement of i within m bits. -/
lemma key_c (m : ℕ) : ∀ i, i < 2 ^ m → o (2 ^ m - 1 - i) + o i = m := by
  induction m with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by simpa using hi
    simp [ones_zero]
  | succ m ih =>
    intro i hi
    have hP : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    rw [h2] at hi ⊢
    set P := 2 ^ m with hPdef
    rw [ones_step (2 * P - 1 - i), ones_step i]
    have e1 : (2 * P - 1 - i) / 2 = P - 1 - i / 2 := by omega
    rw [e1]
    have := ih (i / 2) (by omega)
    have e2 : (2 * P - 1 - i) % 2 + i % 2 = 1 := by omega
    omega

lemma a_pos {n : ℕ} (hn : 0 < n) : a n = 1 + z n := by
  unfold a z; rw [if_neg (by omega)]

lemma a_block (m i : ℕ) (hi : i < 2 ^ m) : a (2 ^ m + i) + o i = 1 + m := by
  rw [a_pos (by have := Nat.one_le_two_pow (n := m); omega)]
  have := key_z m i hi
  omega

lemma rowLen_eq (n : ℕ) : rowLen n = 2 ^ (n - 1) := by
  unfold rowLen; split_ifs with h <;> simp [h]

lemma T_pos (n k : ℕ) (hn : 0 < n) (hk : 1 ≤ k) : T n k = a (2 ^ (n - 1) + (k - 1)) := by
  unfold T rowStart
  rw [if_neg (by omega), Nat.add_sub_assoc hk]

lemma T_step (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ rowLen n) : T (n + 1) k = T n k + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : k = 1 := by rw [rowLen_eq] at hkn; simp at hkn; omega
    subst this
    unfold T rowStart
    simp [a_pos, zeros_one]
    simp [a]
  · rw [rowLen_eq] at hkn
    rw [T_pos (n + 1) k (by omega) hk, T_pos n k hn hk]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hkn ⊢
    have hi : k - 1 < 2 ^ m := by omega
    have h1 := a_block m (k - 1) hi
    have h2 := a_block (m + 1) (k - 1) (by rw [pow_succ]; omega)
    omega

lemma firstRow_mem (k : ℕ) : k ≤ rowLen (firstRow k) := by
  apply Nat.sInf_mem (s := {n : ℕ | k ≤ rowLen n})
  refine ⟨k + 1, ?_⟩
  show k ≤ rowLen (k + 1)
  rw [rowLen_eq, Nat.add_sub_cancel]
  exact (Nat.lt_two_pow_self).le

lemma col_consec (k : ℕ) (hk : 1 ≤ k) (m : ℕ) :
    T (firstRow k + m) k = T (firstRow k) k + m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hmem : k ≤ rowLen (firstRow k + m) := by
      have := firstRow_mem k
      rw [rowLen_eq] at this ⊢
      exact this.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [← Nat.add_assoc, T_step _ _ hk hmem, ih]
    ring

lemma firstRow_pow (j : ℕ) (hj : 1 ≤ j) : firstRow (2 ^ j) = j + 1 := by
  apply le_antisymm
  · apply Nat.sInf_le
    show 2 ^ j ≤ rowLen (j + 1)
    rw [rowLen_eq, Nat.add_sub_cancel]
  · apply le_csInf ⟨j + 1, by show 2 ^ j ≤ rowLen (j + 1); rw [rowLen_eq, Nat.add_sub_cancel]⟩
    intro n hn
    have hn' : 2 ^ j ≤ 2 ^ (n - 1) := by rw [← rowLen_eq]; exact hn
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 hn'
    omega

end A290251Proof

open A290251Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a290251.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro k hk ⟨j, rfl⟩ m
    have hj : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with rfl | h
      · simp at hk
      · exact h
    rw [col_consec _ Nat.one_le_two_pow, firstRow_pow j hj,
      T_pos (j + 1) (2 ^ j) (by omega) Nat.one_le_two_pow, Nat.add_sub_cancel]
    have hlt : 2 ^ j - 1 < 2 ^ j := by have := Nat.one_le_two_pow (n := j); omega
    have h1 := a_block j (2 ^ j - 1) hlt
    have h2 := key_c j 0 (Nat.two_pow_pos j)
    rw [Nat.sub_zero, ones_zero] at h2
    omega
  · intro k hk m
    exact col_consec k hk m
  · intro n hn k hk hkn
    rw [T_pos n k hn hk]
    unfold b
    have hi : k - 1 < 2 ^ (n - 1) := by omega
    have h1 := a_block (n - 1) (k - 1) hi
    have h2 := key_c (n - 1) (k - 1) hi
    have e : 2 ^ (n - 1) - k + 1 - 1 = 2 ^ (n - 1) - 1 - (k - 1) := by omega
    rw [e]
    unfold o at h1 h2
    omega
-- oma: re-armed for check-proof (#171500) 1796161196
