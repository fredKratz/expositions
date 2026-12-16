import OMAStatements.S_oeis_a109969

namespace RepdigitBounds

open OMA.S_oeis_a109969

lemma separated {d i j : ℕ} (hd : 0 < d) (hij : i < j) :
    9 * repdigit d (i + 1) < repdigit d (j + 1) := by
  have mono : Monotone (repdigit d) := monotone_nat_of_le_succ (fun k => by
    change repdigit d k ≤ 10 * repdigit d k + d
    omega)
  have h := mono (show (i + 1) + 1 ≤ j + 1 by omega)
  change 10 * repdigit d (i + 1) + d ≤ repdigit d (j + 1) at h
  omega

lemma noPartitions (slots : ℕ) (digits : Finset ℕ) (cap total : ℕ)
    (tooLarge : slots * cap < total) : countParts slots digits cap total = 0 := by
  induction slots generalizing digits cap total with
  | zero =>
    have ht : total ≠ 0 := by omega
    simp [countParts, ht]
  | succ slots ih =>
    have ht : total ≠ 0 := by omega
    simp only [countParts, if_neg ht]
    apply Finset.sum_eq_zero
    intro d hd
    apply Finset.sum_eq_zero
    intro j hj
    have hv := (Finset.mem_filter.mp hj).2
    have hcap : repdigit d (j + 1) ≤ cap := le_trans hv (min_le_left _ _)
    have hmul := Nat.mul_le_mul_left (slots + 1) hcap
    rw [Nat.succ_mul] at hmul
    apply ih
    omega

lemma digitContribution {slots d cap total : ℕ} {digits : Finset ℕ}
    (hd : 0 < d) (hk : slots + 1 ≤ 9)
    (hchild : ∀ v, countParts slots (digits.erase d) v (total - v) ≤ 9 ^ slots) :
    (∑ j ∈ lengths d cap total,
      countParts slots (digits.erase d) (repdigit d (j + 1)) (total - repdigit d (j + 1))) ≤
      9 ^ slots := by
  let usable := (lengths d cap total).filter fun j => total ≤ 9 * repdigit d (j + 1)
  have unique : usable.card ≤ 1 := Finset.card_le_one.mpr (by
    intro i hi j hj
    have hi' := Finset.mem_filter.mp hi
    have hj' := Finset.mem_filter.mp hj
    have hic := le_trans (Finset.mem_filter.mp hi'.1).2 (min_le_right _ _)
    have hjc := le_trans (Finset.mem_filter.mp hj'.1).2 (min_le_right _ _)
    rcases lt_trichotomy i j with h | h | h
    · have hs := separated hd h
      omega
    · exact h
    · have hs := separated hd h
      omega)
  let f := fun j => countParts slots (digits.erase d)
    (repdigit d (j + 1)) (total - repdigit d (j + 1))
  change ∑ j ∈ lengths d cap total, f j ≤ _
  have restrictSum : ∑ j ∈ usable, f j = ∑ j ∈ lengths d cap total, f j := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hnot
    have hlarge : ¬ total ≤ 9 * repdigit d (j + 1) := fun h => hnot (Finset.mem_filter.mpr ⟨hj, h⟩)
    have hmul := Nat.mul_le_mul_right (repdigit d (j + 1)) hk
    rw [Nat.succ_mul] at hmul
    exact noPartitions slots _ _ _ (by omega)
  rw [← restrictSum]
  calc
    ∑ j ∈ usable, f j ≤ ∑ j ∈ usable, 9 ^ slots :=
      Finset.sum_le_sum fun j _ => hchild (repdigit d (j + 1))
    _ = usable.card * 9 ^ slots := by simp
    _ ≤ 9 ^ slots := by simpa using Nat.mul_le_mul_right (9 ^ slots) unique

lemma boundedCount (slots : ℕ) (digits : Finset ℕ) (cap total : ℕ)
    (hk : slots ≤ 9) (hsub : digits ⊆ decimalDigits) : countParts slots digits cap total ≤ 9 ^ slots := by
  induction slots generalizing digits cap total with
  | zero =>
    by_cases h : total = 0 <;> simp [countParts, h]
  | succ slots ih =>
    by_cases ht : total = 0
    · have hp : 0 < (9 : ℕ) ^ (slots + 1) := pow_pos (by decide) _
      simp only [countParts, if_pos ht]
      exact hp
    · simp only [countParts, if_neg ht]
      calc
        _ ≤ ∑ d ∈ digits, 9 ^ slots := by
          apply Finset.sum_le_sum
          intro d hd
          have hdPos : 0 < d := (Finset.mem_Icc.mp (hsub hd)).1
          exact digitContribution hdPos hk fun v =>
            ih _ _ _ (by omega) ((Finset.erase_subset d digits).trans hsub)
        _ = digits.card * 9 ^ slots := by simp
        _ ≤ 9 ^ (slots + 1) := by
          have hcard : digits.card ≤ 9 :=
            le_trans (Finset.card_le_card hsub) (by decide : decimalDigits.card ≤ 9)
          calc
            digits.card * 9 ^ slots ≤ 9 * 9 ^ slots := Nat.mul_le_mul_right _ hcard
            _ = 9 ^ (slots + 1) := by rw [pow_succ, Nat.mul_comm 9]

lemma initialTerms : [a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8] =
    [0, 1, 0, 1, 1, 1, 1, 2] := by decide

end RepdigitBounds

open OMA.S_oeis_a109969 RepdigitBounds in
theorem OMA.solution : type_of% @OMA.S_oeis_a109969.main := by
  refine ⟨9 ^ 9, fun n _ => ?_⟩
  have hn : partitions n ≤ 9 ^ 9 := boundedCount 9 decimalDigits n n (by decide) (fun _ hx => hx)
  have hs : partitions (n + 1) ≤ 9 ^ 9 :=
    boundedCount 9 decimalDigits (n + 1) (n + 1) (by decide) (fun _ hx => hx)
  change |(partitions (n + 1) : ℤ) - (partitions n : ℤ)| ≤ ((9 ^ 9 : ℕ) : ℤ)
  rw [abs_le]
  constructor <;> omega
