import OMAStatements.S_oeis_a326664
import Mathlib

/-!
# A326664: 9n - c(n) is 1 or 2

Let `ε` be defined by `ε(n) = 1 - ε(n/4)` when `n ≥ 1` and `4 ∣ n`, and `ε(n) = 0` otherwise.
Put `C(m) = 9m - 2 + ε(m)`. In the block `9m-8, ..., 9m` the only value of `C` is `C(m)`, so the
`j`-th positive integer that is not a value of `C` is an explicit number `E(j)`: for
`j = 8q + r` with `1 ≤ r ≤ 8` it is `9q + r` when `r ≤ 6`, the one of `9q + 7, 9q + 8` that is
not `C(q+1)` when `r = 7`, and `9q + 9` when `r = 8`.

By induction on the round `n`, the placed numbers are the numbers `1, ..., E(6n)` together with
`C(1), ..., C(n)`; `a(i) = E(2i-1)` and `b(i) = E(2i)` for `i ≤ 3n`; and `c(n) = C(n)`. The step
uses that the least new number after `E(j)` is `E(j+1)` (the numbers strictly between are values
`C(m)` with `m ≤ n`), and the identity `E(2n+1) + E(6n+6) = C(n+1)`, checked by cases on
`n mod 4`. Then `9n - c(n) = 2 - ε(n)`.
-/

namespace OMA.S_oeis_a326664

/-- The correction `ε(n) ∈ {0, 1}`. -/
def eps (n : ℕ) : ℕ :=
  if h : n ≠ 0 ∧ n % 4 = 0 then 1 - eps (n / 4) else 0
termination_by n
decreasing_by omega

lemma eps_le (n : ℕ) : eps n ≤ 1 := by
  rw [eps]; split_ifs <;> omega

lemma eps_of_mod (n : ℕ) (h : n % 4 ≠ 0) : eps n = 0 := by
  rw [eps]; rw [dif_neg (by omega)]

lemma eps_four (m : ℕ) (h : 1 ≤ m) : eps (4 * m) = 1 - eps m := by
  rw [eps, dif_pos (by omega)]
  congr 2; omega

/-- The value `C(m)`. -/
def cv (m : ℕ) : ℕ := 9 * m - 2 + eps m

/-- The `r`-th number of block `m` that is not a value of `cv`. -/
def blk (m r : ℕ) : ℕ :=
  if r ≤ 6 then 9 * (m - 1) + r else if r = 7 then 9 * m - 1 - eps m else 9 * m

/-- The `j`-th positive integer that is not a value of `cv` (and `E 0 = 0`). -/
def E (j : ℕ) : ℕ := if j = 0 then 0 else blk ((j - 1) / 8 + 1) ((j - 1) % 8 + 1)

lemma E_spec (q r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ 8) : E (8 * q + r) = blk (q + 1) r := by
  unfold E; rw [if_neg (by omega)]; congr 1 <;> omega

lemma E_cases (j : ℕ) (hj : 1 ≤ j) :
    ∃ q r, j = 8 * q + r ∧ 1 ≤ r ∧ r ≤ 8 ∧ E j = blk (q + 1) r :=
  ⟨(j - 1) / 8, (j - 1) % 8 + 1, by omega, by omega, by omega,
    by have h := E_spec ((j - 1) / 8) ((j - 1) % 8 + 1) (by omega) (by omega)
       rwa [show 8 * ((j - 1) / 8) + ((j - 1) % 8 + 1) = j by omega] at h⟩

lemma E_zero : E 0 = 0 := by simp [E]

/-- Bounds on `E` in terms of its position. -/
lemma E_bounds (j : ℕ) (hj : 1 ≤ j) : 1 ≤ E j ∧ 8 * E j ≤ 9 * j + 7 ∧ 9 * j ≤ 8 * E j + 8 := by
  obtain ⟨q, r, rfl, h1, h2, hE⟩ := E_cases j hj
  have := eps_le (q + 1)
  rw [hE]; unfold blk
  split_ifs <;> omega

lemma E_succ (j : ℕ) : E j < E (j + 1) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [E_zero]; exact (E_bounds 1 le_rfl).1
  obtain ⟨q, r, rfl, h1, h2, hE⟩ := E_cases j hj
  have e1 := eps_le (q + 1)
  have e2 := eps_le (q + 2)
  rcases (show r < 8 ∨ r = 8 by omega) with hr | rfl
  · have hE' : E (8 * q + r + 1) = blk (q + 1) (r + 1) := E_spec q (r + 1) (by omega) (by omega)
    rw [hE, hE']; unfold blk; split_ifs <;> omega
  · have hE' : E (8 * q + 8 + 1) = blk (q + 2) 1 := E_spec (q + 1) 1 (by omega) (by omega)
    rw [hE, hE']; unfold blk; split_ifs <;> omega

lemma E_mono {i j : ℕ} (h : i ≤ j) : E i ≤ E j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (E_succ j).le

lemma E_strict {i j : ℕ} (h : i < j) : E i < E j :=
  (E_succ i).trans_le (E_mono h)

/-- The numbers strictly between `E j` and `E (j+1)` are values of `cv`. -/
lemma gap (j k : ℕ) (h1 : E j < k) (h2 : k < E (j + 1)) : ∃ m, 1 ≤ m ∧ k = cv m := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have : E (0 + 1) = 1 := by simp [E, blk]
    rw [E_zero] at h1; omega
  obtain ⟨q, r, rfl, hr1, hr2, hE⟩ := E_cases j hj
  have e1 := eps_le (q + 1)
  rcases (show r < 8 ∨ r = 8 by omega) with hr | rfl
  · have hE' : E (8 * q + r + 1) = blk (q + 1) (r + 1) := E_spec q (r + 1) (by omega) (by omega)
    rw [hE] at h1; rw [hE'] at h2
    refine ⟨q + 1, by omega, ?_⟩
    unfold blk at h1 h2; unfold cv
    split_ifs at h1 h2 <;> omega
  · have hE' : E (8 * q + 8 + 1) = blk (q + 2) 1 := E_spec (q + 1) 1 (by omega) (by omega)
    rw [hE] at h1; rw [hE'] at h2
    unfold blk at h1 h2; simp at h1 h2; omega

/-- No `E j` is a value of `cv`. -/
lemma E_ne_cv (j m : ℕ) (hj : 1 ≤ j) (hm : 1 ≤ m) : E j ≠ cv m := by
  obtain ⟨q, r, rfl, hr1, hr2, hE⟩ := E_cases j hj
  have e1 := eps_le (q + 1)
  have e2 := eps_le m
  rw [hE]; unfold blk cv
  intro h
  split_ifs at h with h6 h7
  · omega
  · have : m = q + 1 := by omega
    subst this; omega
  · omega

/-- The key identity `E(2n+1) + E(6n+6) = C(n+1)`, by cases on `n mod 4`. -/
lemma key (n : ℕ) : E (2 * n + 1) + E (6 * n + 6) = cv (n + 1) := by
  have e1 := eps_le (n / 4 + 1)
  rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with h | h | h | h
  · rw [show 2 * n + 1 = 8 * (n / 4) + 1 by omega, E_spec _ 1 (by omega) (by omega),
      show 6 * n + 6 = 8 * (3 * (n / 4)) + 6 by omega, E_spec _ 6 (by omega) (by omega)]
    have hz := eps_of_mod (n + 1) (by omega)
    unfold blk cv; simp only [hz]; norm_num; omega
  · rw [show 2 * n + 1 = 8 * (n / 4) + 3 by omega, E_spec _ 3 (by omega) (by omega),
      show 6 * n + 6 = 8 * (3 * (n / 4) + 1) + 4 by omega, E_spec _ 4 (by omega) (by omega)]
    have hz := eps_of_mod (n + 1) (by omega)
    unfold blk cv; simp only [hz]; norm_num; omega
  · rw [show 2 * n + 1 = 8 * (n / 4) + 5 by omega, E_spec _ 5 (by omega) (by omega),
      show 6 * n + 6 = 8 * (3 * (n / 4) + 2) + 2 by omega, E_spec _ 2 (by omega) (by omega)]
    have hz := eps_of_mod (n + 1) (by omega)
    unfold blk cv; simp only [hz]; norm_num; omega
  · rw [show 2 * n + 1 = 8 * (n / 4) + 7 by omega, E_spec _ 7 (by omega) (by omega),
      show 6 * n + 6 = 8 * (3 * (n / 4) + 2) + 8 by omega, E_spec _ 8 (by omega) (by omega)]
    have hz : eps (n + 1) = 1 - eps (n / 4 + 1) := by
      rw [show n + 1 = 4 * (n / 4 + 1) by omega, eps_four _ (by omega)]
    unfold blk cv; simp only [hz]; norm_num; omega

/-- The placed set: `1, ..., E j` and `C(1), ..., C(n)`. -/
def Placed (U : Finset ℕ) (j n : ℕ) : Prop :=
  ∀ x, x ∈ U ↔ (1 ≤ x ∧ x ≤ E j) ∨ ∃ m, 1 ≤ m ∧ m ≤ n ∧ x = cv m

lemma cv_ge (m : ℕ) : 9 * m - 2 ≤ cv m := by unfold cv; omega

lemma leastNew_spec (U : Finset ℕ) (j n : ℕ) (hU : Placed U j n)
    (hb : E (j + 1) + 2 < 9 * (n + 1)) :
    leastNew U = E (j + 1) ∧ Placed (insert (E (j + 1)) U) (j + 1) n := by
  have hpos : 1 ≤ E (j + 1) := (E_bounds (j + 1) (by omega)).1
  have hlt := E_succ j
  have hnot : E (j + 1) ∉ U := by
    rw [hU]
    rintro (⟨_, h⟩ | ⟨m, hm1, hmn, h⟩)
    · omega
    · exact E_ne_cv (j + 1) m (by omega) hm1 h
  -- every number between `E j` and `E (j+1)` is placed
  have hbetween : ∀ k, E j < k → k < E (j + 1) → ∃ m, 1 ≤ m ∧ m ≤ n ∧ k = cv m := by
    intro k h1 h2
    obtain ⟨m, hm1, rfl⟩ := gap j k h1 h2
    refine ⟨m, hm1, ?_, rfl⟩
    by_contra hmn
    have := cv_ge m
    omega
  refine ⟨?_, ?_⟩
  · unfold leastNew
    apply le_antisymm
    · exact Nat.sInf_le ⟨by omega, hnot⟩
    · apply le_csInf ⟨E (j + 1), show 0 < E (j + 1) ∧ E (j + 1) ∉ U from ⟨by omega, hnot⟩⟩
      rintro k ⟨hk0, hkU⟩
      by_contra hk
      push Not at hk
      apply hkU
      rw [hU]
      by_cases hkj : k ≤ E j
      · exact Or.inl ⟨hk0, hkj⟩
      · exact Or.inr (hbetween k (by omega) hk)
  · intro x
    rw [Finset.mem_insert, hU]
    constructor
    · rintro (rfl | ⟨h1, h2⟩ | h)
      · exact Or.inl ⟨hpos, le_rfl⟩
      · exact Or.inl ⟨h1, by omega⟩
      · exact Or.inr h
    · rintro (⟨h1, h2⟩ | h)
      · by_cases hx : x = E (j + 1)
        · exact Or.inl hx
        · by_cases hxj : x ≤ E j
          · exact Or.inr (Or.inl ⟨h1, hxj⟩)
          · exact Or.inr (Or.inr (hbetween x (by omega) (by omega)))
      · exact Or.inr (Or.inr h)

lemma pair_spec (U : Finset ℕ) (j n : ℕ) (hU : Placed U j n)
    (hb : E (j + 2) + 2 < 9 * (n + 1)) :
    (pair U).1 = E (j + 1) ∧ (pair U).2.1 = E (j + 2) ∧ Placed (pair U).2.2 (j + 2) n := by
  have hb1 : E (j + 1) + 2 < 9 * (n + 1) := by
    have := E_strict (show j + 1 < j + 2 by omega); omega
  obtain ⟨h1, hU1⟩ := leastNew_spec U j n hU hb1
  obtain ⟨h2, hU2⟩ := leastNew_spec _ (j + 1) n hU1 hb
  have e : pair U = (E (j + 1), E (j + 1 + 1), insert (E (j + 1 + 1)) (insert (E (j + 1)) U)) := by
    simp only [pair, h1, h2]
  rw [e]
  exact ⟨rfl, rfl, hU2⟩

/-- `E (6n + 6) + 2 < 9 (n + 1)`. -/
lemma E_six (n : ℕ) : E (6 * n + 6) + 2 < 9 * (n + 1) := by
  have := E_bounds (6 * n + 6) (by omega)
  rcases n with _ | n
  · decide
  · omega

def Inv (n : ℕ) : Prop :=
  Placed (state n).2.2.2 (6 * n) n ∧
  (∀ i, 1 ≤ i → i ≤ 3 * n → (state n).1 i = E (2 * i - 1) ∧ (state n).2.1 i = E (2 * i)) ∧
  (1 ≤ n → (state n).2.2.1 = cv n)

lemma inv_all (n : ℕ) : Inv n := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro x
      simp only [state, Finset.notMem_empty, false_iff, Nat.mul_zero, E_zero]
      rintro (⟨h1, h2⟩ | ⟨m, h1, h2, _⟩) <;> omega
    · intro i h1 h2; omega
    · intro h; omega
  | succ n ih =>
    obtain ⟨hU, hab, -⟩ := ih
    have hb6 := E_six n
    have hb4 : E (6 * n + 4) + 2 < 9 * (n + 1) :=
      lt_of_le_of_lt (by have := E_mono (show 6 * n + 4 ≤ 6 * n + 6 by omega); omega) hb6
    have hb2 : E (6 * n + 2) + 2 < 9 * (n + 1) :=
      lt_of_le_of_lt (by have := E_mono (show 6 * n + 2 ≤ 6 * n + 6 by omega); omega) hb6
    obtain ⟨a1, b1, hU1⟩ := pair_spec _ (6 * n) n hU hb2
    obtain ⟨a2, b2, hU2⟩ := pair_spec _ (6 * n + 2) n hU1 hb4
    obtain ⟨a3, b3, hU3⟩ := pair_spec _ (6 * n + 2 + 2) n hU2 (by simpa using hb6)
    set U := (state n).2.2.2
    set p1 := pair U
    set p2 := pair p1.2.2
    set p3 := pair p2.2.2
    have hα : ∀ i, 1 ≤ i → i ≤ 3 * (n + 1) →
        (Function.update (Function.update (Function.update (state n).1
          (3 * n + 1) p1.1) (3 * n + 2) p2.1) (3 * n + 3) p3.1) i = E (2 * i - 1) := by
      intro i h1 h2
      simp only [Function.update_apply]
      split_ifs with h3 h4 h5
      · rw [a3, h3]; congr 1; omega
      · rw [a2, h4]; congr 1; omega
      · rw [a1, h5]; congr 1; omega
      · exact (hab i h1 (by omega)).1
    have hβ : ∀ i, 1 ≤ i → i ≤ 3 * (n + 1) →
        (Function.update (Function.update (Function.update (state n).2.1
          (3 * n + 1) p1.2.1) (3 * n + 2) p2.2.1) (3 * n + 3) p3.2.1) i = E (2 * i) := by
      intro i h1 h2
      simp only [Function.update_apply]
      split_ifs with h3 h4 h5
      · rw [b3, h3]; congr 1; omega
      · rw [b2, h4]; congr 1; omega
      · rw [b1, h5]; congr 1; omega
      · exact (hab i h1 (by omega)).2
    have hc : (Function.update (Function.update (Function.update (state n).1
          (3 * n + 1) p1.1) (3 * n + 2) p2.1) (3 * n + 3) p3.1) (n + 1) +
        (Function.update (Function.update (Function.update (state n).2.1
          (3 * n + 1) p1.2.1) (3 * n + 2) p2.2.1) (3 * n + 3) p3.2.1) (3 * n + 3) =
        cv (n + 1) := by
      rw [hα (n + 1) (by omega) (by omega), hβ (3 * n + 3) (by omega) (by omega), ← key n]
      congr 2; omega
    refine ⟨?_, ?_, ?_⟩
    · show Placed (insert _ p3.2.2) (6 * (n + 1)) (n + 1)
      rw [hc]
      intro x
      rw [Finset.mem_insert, hU3, show 6 * n + 2 + 2 + 2 = 6 * (n + 1) by omega]
      constructor
      · rintro (rfl | h | ⟨m, h1, h2, rfl⟩)
        · exact Or.inr ⟨n + 1, by omega, le_rfl, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨m, h1, by omega, rfl⟩
      · rintro (h | ⟨m, h1, h2, rfl⟩)
        · exact Or.inr (Or.inl h)
        · rcases (show m ≤ n ∨ m = n + 1 by omega) with hm | rfl
          · exact Or.inr (Or.inr ⟨m, h1, hm, rfl⟩)
          · exact Or.inl rfl
    · intro i h1 h2
      exact ⟨hα i h1 h2, hβ i h1 h2⟩
    · intro _
      exact hc

end OMA.S_oeis_a326664

theorem OMA.solution : type_of% @OMA.S_oeis_a326664.main := by
  intro n hn
  have h := (OMA.S_oeis_a326664.inv_all n).2.2 hn
  have e := OMA.S_oeis_a326664.eps_le n
  simp only [OMA.S_oeis_a326664.c, h, OMA.S_oeis_a326664.cv]
  omega
