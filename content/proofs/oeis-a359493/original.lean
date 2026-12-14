import OMAStatements.S_oeis_a359493

-- Michel Lagneau's conjecture. The abundant cube 36³ and its first disproof
-- are from PR #57732. Here the first quotient row is a palindrome.
-- Two quotient steps replace a triple a,b,c by ac/b², preserving reflection.
namespace OMA.S_oeis_a359493

private def step (r : List ℚ) := List.zipWith (· / ·) r r.tail

private lemma size_step (r : List ℚ) : (step r).length = r.length - 1 := by
  simp [step]

private lemma positive_step {r : List ℚ} (h : ∀ i (hi : i < r.length), 0 < r[i]) :
    ∀ i (hi : i < (step r).length), 0 < (step r)[i] := by
  intro i hi
  simp only [step, List.getElem_zipWith, List.getElem_tail]
  exact div_pos (h _ _) (h _ _)

private lemma reflect_triple (a b c : ℚ) : a/b/(b/c) = c/b/(b/a) := by
  simp [div_eq_mul_inv, mul_comm, mul_left_comm]

private lemma finish (k : ℕ) (r : List ℚ) (hl : r.length = 2*k+2)
    (hp : ∀ i (hi : i < r.length), 0 < r[i])
    (hs : ∀ i j (hi : i < r.length) (hj : j < r.length),
      i+j+1 = r.length → r[i] = r[j]) : ratioRow (2*k+1) r = [1] := by
  induction k generalizing r with
  | zero =>
    obtain ⟨a,b,rfl⟩ : ∃ a b, r = [a,b] := by
      cases r with
      | nil => simp at hl
      | cons a r =>
        cases r with
        | nil => simp at hl
        | cons b r =>
          simp at hl
          simp [hl]
    have hab := hs 0 1 (by simp) (by simp) (by simp)
    have ha := hp 0 (by simp)
    change a = b at hab
    change 0 < a at ha
    simp [ratioRow, ← hab, ha.ne']
  | succ k ih =>
    change ratioRow (2*k+1) (step (step r)) = _
    apply ih _ (by simp only [size_step]; omega) (positive_step (positive_step hp))
    intro i j hi hj hij
    simp only [size_step] at hi hj hij
    simp only [step, List.getElem_zipWith, List.getElem_tail]
    rw [hs i (j+1+1) (by omega) (by omega) (by omega),
        hs (i+1) (j+1) (by omega) (by omega) (by omega),
        hs (i+1+1) j (by omega) (by omega) (by omega)]
    exact reflect_triple _ _ _

open scoped Pointwise

private def ds : Finset ℕ :=
  ((Finset.range 7).image (2 ^ ·)) * ((Finset.range 7).image (3 ^ ·))

private def listed : List ℕ :=
  ((List.range 7).flatMap fun i => (List.range 7).map fun j => 2^i * 3^j).insertionSort (· ≤ ·)

private lemma divisors_cube : (46656 : ℕ).divisors = ds := by
  change (2^6 * 3^6 : ℕ).divisors = _
  rw [Nat.divisors_mul, Nat.divisors_prime_pow Nat.prime_two, Nat.divisors_prime_pow Nat.prime_three]
  simp [ds, Finset.map_eq_image]

end OMA.S_oeis_a359493

open OMA.S_oeis_a359493 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a359493.main) := by
  intro h
  have abund : Nat.Abundant 46656 := by
    rw [Nat.abundant_iff_sum_divisors, divisors_cube]
    decide
  apply h 46656 ⟨⟨36, by decide, by decide⟩, abund⟩
  refine ⟨by decide, ?_⟩
  let row := listed.map (fun d : ℕ => (d : ℚ))
  have hr : divisorRow 46656 = row := by
    have he : ds = listed.toFinset := by decide
    have hn : listed.Nodup := by decide
    have ho : listed.Pairwise (· ≤ ·) := by decide
    simp [divisorRow, divisors_cube, he, (List.toFinset_sort (r := (· ≤ ·)) hn).2 ho, row]
  unfold bottom
  rw [hr]
  have hl : row.length = 49 := by decide +kernel
  change (ratioRow (row.length-1) row).head? = some 1
  rw [hl]
  change (ratioRow (2*23+1) (step row)).head? = some 1
  have pal : (step row).reverse = step row := by decide +kernel
  rw [finish 23 _ (by rw [size_step, hl])]
  · rfl
  · apply positive_step
    have pos : ∀ d ∈ listed, 0 < d := by decide
    intro i hi
    simp only [row, List.getElem_map, Nat.cast_pos]
    exact pos _ (List.getElem_mem _)
  · intro i j hi hj hij
    have he := List.getElem_reverse (l := step row) (i := i) (by simpa using hi)
    simpa only [pal, show (step row).length-1-i = j by omega] using he
