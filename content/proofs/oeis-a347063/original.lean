import OMAStatements.S_oeis_a347063

/- Ivan N. Ianakiev's doubling conjecture, OEIS A347063.
Statement #34776 and original disproof #42138. We retain the counterexample,
its positive witness and the prime factorization of its divisor sets.
For the doubled number we search the divisors in descending order, pruning
as soon as their remaining sum cannot reach the required total. -/

open Finset OMA.S_oeis_a347063
open scoped Pointwise

private def fits : List ℕ → ℕ → ℕ → Bool
  | [], k, t => decide (k = 0 ∧ t = 0)
  | x :: xs, k, t =>
    decide (t ≤ (x :: xs).toFinset.sum id) &&
      (fits xs k t || (decide (0 < k ∧ x ≤ t) && fits xs (k - 1) (t - x)))

private theorem fits_subset (xs : List ℕ) (s : Finset ℕ) (hs : s ⊆ xs.toFinset) :
    fits xs s.card (s.sum id) = true := by
  induction xs generalizing s with
  | nil =>
    have he : s = ∅ := by simpa using hs
    simp [he, fits]
  | cons x xs ih =>
    simp only [fits, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨sum_le_sum_of_subset hs, ?_⟩
    simp only [List.toFinset_cons] at hs
    by_cases hx : x ∈ s
    · right
      have hsub : s.erase x ⊆ xs.toFinset := by
        intro d hd
        exact (mem_insert.mp (hs (mem_of_mem_erase hd))).resolve_left (ne_of_mem_erase hd)
      have hc := card_erase_add_one hx
      have ht := sum_erase_add s id hx
      change (s.erase x).sum id + x = s.sum id at ht
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [show s.card - 1 = (s.erase x).card by omega,
          show s.sum id - x = (s.erase x).sum id by omega]
      exact ih _ hsub
    · left
      apply ih
      intro d hd
      exact (mem_insert.mp (hs hd)).resolve_left (fun e => hx (e ▸ hd))

private theorem factor_divisors (k : ℕ) :
    (2 ^ k * 23 ^ 2 * 13183).divisors =
      ((Finset.range (k + 1)).map ⟨(2 ^ ·), Nat.pow_right_injective (by decide)⟩ *
        ({529, 23, 1} : Finset ℕ)) * ({1, 13183} : Finset ℕ) := by
  have hp : Nat.Prime 23 := by norm_num
  have hq : Nat.Prime 13183 := by norm_num
  rw [Nat.divisors_mul, Nat.divisors_mul, Nat.divisors_prime_pow Nat.prime_two,
    hp.divisors_sq, hq.divisors]
  rfl

private def witness : Finset ℕ :=
  {2, 4, 23, 46, 92, 184, 2116, 4232, 8464, 13183, 26366, 52732, 105464, 1212836, 111580912}

private theorem is_double_zumkeller : IsDoubleZumkeller 111580912 := by
  refine ⟨by decide, witness, ?_⟩
  rw [show (111580912 : ℕ) = 2 ^ 4 * 23 ^ 2 * 13183 by decide, factor_divisors, mem_powerset]
  decide

private def divisorsDesc : List ℕ :=
  [223161824, 111580912, 55790456, 27895228, 13947614, 9702688, 6973807,
   4851344, 2425672, 1212836, 606418, 421856, 303209, 210928, 105464, 52732,
   26366, 16928, 13183, 8464, 4232, 2116, 1058, 736, 529, 368, 184, 92,
   46, 32, 23, 16, 8, 4, 2, 1]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a347063.main) := by
  intro h
  obtain ⟨_, s, hs, hc, ht⟩ := h _ is_double_zumkeller
  have hd : (2 * 111580912 : ℕ).divisors = divisorsDesc.toFinset := by
    rw [show (2 * 111580912 : ℕ) = 2 ^ 5 * 23 ^ 2 * 13183 by decide, factor_divisors]
    decide
  rw [hd] at hs hc ht
  have hsub := mem_powerset.mp hs
  have hcard := card_sdiff_add_card_eq_card hsub
  have hsum := sum_sdiff (f := id) hsub
  rw [show divisorsDesc.toFinset.card = 36 by decide] at hcard
  rw [show divisorsDesc.toFinset.sum id = 459317376 by decide] at hsum
  change (divisorsDesc.toFinset \ s).sum id + s.sum id = 459317376 at hsum
  rw [← ht] at hsum
  have found := fits_subset divisorsDesc s hsub
  rw [show s.card = 18 by omega, show s.sum id = 229658688 by omega] at found
  exact (by decide +kernel : fits divisorsDesc 18 229658688 ≠ true) found
