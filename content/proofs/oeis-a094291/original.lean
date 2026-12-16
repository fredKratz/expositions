import OMAStatements.S_oeis_a094291

-- Credit: @vavo. Keeps @Squee451's balancing step and applies it directly to
-- an attained maximum, using symmetry to handle the order of its coordinates.

open OMA.S_oeis_a094291

namespace OMA.A094291Proof

def W (n j k : ℕ) : ℕ := (n - k).choose j * (n - j).choose k

lemma value_eq_W (n j k : ℕ) (h : j + k ≤ n) :
    value n (n - k) j = W n j k := by
  have hk : k ≤ n := by omega
  simp only [value, W, Nat.sub_sub_self hk]

lemma W_symm (n j k : ℕ) : W n j k = W n k j := mul_comm _ _

lemma W_le_a (n j k : ℕ) (h : j + k ≤ n) : W n j k ≤ a n := by
  rw [← value_eq_W n j k h]
  unfold a
  apply Finset.le_sup (f := fun p : ℕ × ℕ => value n p.1 p.2) (b := (n - k, j))
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

-- The binomial recurrences give the balancing ratio without division.
lemma choose_step (n k : ℕ) :
    (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
  linarith [Nat.add_one_mul_choose_eq n k]

lemma balance_identity (n j k : ℕ) (hk : 1 ≤ k) (h : j + k ≤ n) :
    (j + 1) * (n - j) * W n (j + 1) (k - 1) =
      k * (n - k + 1) * W n j k := by
  have h₁ := choose_step (n - k) j
  have h₂ := choose_step (n - (j + 1)) (k - 1)
  have hn₁ : n - (k - 1) = n - k + 1 := by omega
  have hn₂ : n - (j + 1) + 1 = n - j := by omega
  have hk₁ : k - 1 + 1 = k := by omega
  simp only [hn₂, hk₁] at h₂
  unfold W
  rw [hn₁]
  linarith [congrArg₂ (· * ·) h₁ h₂.symm]

lemma balance_step (n j k : ℕ) (hgap : j + 2 ≤ k) (h : j + k ≤ n) :
    W n j k ≤ W n (j + 1) (k - 1) := by
  have hid := balance_identity n j k (by omega) h
  have hfactor : (j + 1) * (n - j) ≤ k * (n - k + 1) := by
    have hjsub : n - j = k + (n - j - k) := by omega
    have hksub : n - k = j + (n - j - k) := by omega
    rw [hjsub, hksub]
    nlinarith [Nat.mul_le_mul_right (n - j - k) (show j + 1 ≤ k by omega)]
  have hpos : 0 < (j + 1) * (n - j) := Nat.mul_pos (by omega) (by omega)
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  rw [hid]
  exact Nat.mul_le_mul_right _ hfactor

-- Each move decreases the larger coordinate, so strong induction terminates.
lemma balanced_above (n j k : ℕ) (horder : j ≤ k) (h : j + k ≤ n) :
    ∃ r s : ℕ, (s = r ∨ s = r + 1) ∧ r + s ≤ n ∧ W n j k ≤ W n r s := by
  induction k using Nat.strong_induction_on generalizing j with
  | h k ih =>
    by_cases hclose : k ≤ j + 1
    · exact ⟨j, k, by omega, h, le_rfl⟩
    · have hgap : j + 2 ≤ k := by omega
      obtain ⟨r, s, hrs, hdom, hval⟩ :=
        ih (k - 1) (by omega) (j + 1) (by omega) (by omega)
      exact ⟨r, s, hrs, hdom, (balance_step n j k hgap h).trans hval⟩

lemma exists_max (n : ℕ) : ∃ j k : ℕ, j + k ≤ n ∧ W n j k = a n := by
  let S := (((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
    fun p => p.2 ≤ p.1)
  have hS : S.Nonempty := by
    refine ⟨(0, 0), ?_⟩
    simp [S]
  obtain ⟨⟨i, j⟩, hp, hmax⟩ :=
    Finset.exists_mem_eq_sup S hS (fun p => value n p.1 p.2)
  have hmem : (i < n + 1 ∧ j < n + 1) ∧ j ≤ i := by
    simpa only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] using hp
  have hdom : j + (n - i) ≤ n := by omega
  refine ⟨j, n - i, hdom, ?_⟩
  rw [← value_eq_W n j (n - i) hdom, Nat.sub_sub_self (by omega : i ≤ n)]
  exact hmax.symm

end OMA.A094291Proof

open OMA.A094291Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a094291.main := by
  intro n _
  obtain ⟨j, k, hdom, hmax⟩ := exists_max n
  have balanced : ∃ r s, (s = r ∨ s = r + 1) ∧ r + s ≤ n ∧ W n j k ≤ W n r s := by
    by_cases h : j ≤ k
    · exact balanced_above n j k h hdom
    · simpa only [W_symm n k j] using balanced_above n k j (by omega) (by omega)
  obtain ⟨r, s, hr, hs, hv⟩ := balanced
  refine ⟨r, s, hr, hs, (value_eq_W n r s hs).trans (le_antisymm (W_le_a n r s hs) ?_)⟩
  rwa [hmax] at hv
