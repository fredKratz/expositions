import OMAStatements.S_oeis_a226806

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @Zamirk, assisted by OpenAI Codex (GPT-6).
-- Based on @rleshner's proof, https://github.com/lefttosolve2/open-math-agents/pull/40957

/-!
# A logarithmic bound for Sun's divisibility antichains

Retain @rleshner's idea of adding odd terms to a scaled representation.
One power of two u and six choices of coefficients suffice for all n ≥ 224.
Each recursive target m is at least five, so no repairs are needed.
The odd terms are all 1 modulo 16 and have ratio less than 16.
Furthermore, if c terms are added then 2^c m ≤ n, giving at most
floor(log₂ n) terms in all.
-/

namespace SunAntichain

private abbrev Good (n : ℕ) (s : Finset ℕ) : Prop :=
  (∑ x ∈ s, x) = n ∧ (∀ x ∈ s, ∀ y ∈ s, x ∣ y → x = y) ∧ 2^s.card ≤ n

def Represented (n : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ x ∈ s, ∃ a b : ℕ, x = 2^a + 4^b) ∧ Good n s

/-- Unique scale up to the endpoints. -/
private lemma scale (n : ℕ) (hn : 224 ≤ n) :
    ∃ k : ℕ, 4 ≤ k ∧ 14 * 2^k ≤ n ∧ n < 28 * 2^k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 448
    · exact ⟨4, by decide, hn, h⟩
    obtain ⟨k, hk, hl, hu⟩ := ih (n/2) (by omega) (by omega)
    exact ⟨k+1, by omega, by rw [pow_succ]; omega, by rw [pow_succ]; omega⟩

/-- Write n as 4m and between zero and three terms 2^j u + 1, all greater than m. -/
private lemma choose {n u : ℕ} (hu : 16 ≤ u) (h4 : 4 ∣ u)
    (lo : 14*u ≤ n) (hi : n < 28*u) :
    ∃ (m : ℕ) (c : Finset ℕ), 5 ≤ m ∧ 2^c.card * m ≤ n ∧
      (∀ j ∈ c, j ≤ 4 ∧ m ≤ 2^j*u) ∧ (∑ j ∈ c, (2^j*u+1)) + 4*m = n := by
  obtain ⟨t, ht⟩ := h4
  rcases (by omega : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3) with e|e|e|e
  · refine ⟨n/4, ∅, ?_⟩
    simp; omega
  · refine ⟨(n-8*u)/4, {3}, ?_⟩
    norm_num; omega
  · refine ⟨(n-12*u)/4, {2,3}, ?_⟩
    norm_num [Finset.sum_insert, Finset.card_insert_of_notMem]; omega
  · by_cases h : n < 15*u+4
    · refine ⟨(n-11*u)/4, {0,1,3}, ?_⟩
      norm_num [Finset.sum_insert, Finset.card_insert_of_notMem]; omega
    by_cases h' : n < 22*u+4
    · refine ⟨(n-14*u)/4, {1,2,3}, ?_⟩
      norm_num [Finset.sum_insert, Finset.card_insert_of_notMem]; omega
    by_cases h'' : n < 23*u+4
    · refine ⟨(n-19*u)/4, {0,1,4}, ?_⟩
      norm_num [Finset.sum_insert, Finset.card_insert_of_notMem]; omega
    · refine ⟨(n-22*u)/4, {1,2,4}, ?_⟩
      norm_num [Finset.sum_insert, Finset.card_insert_of_notMem]; omega

private lemma incomparable {x y : ℕ} (hx : x%16=1) (hy : y%16=1)
    (lt : y < 16*x) (div : x ∣ y) : x = y := by
  obtain ⟨q, rfl⟩ := div
  have hq : q < 16 := by
    by_contra! h
    have := Nat.mul_le_mul_left x h
    omega
  rw [Nat.mul_mod, hx, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hq] at hy
  rw [hy, mul_one]

/-- Multiplication by four preserves the summand shape. The new odd terms exceed
every unscaled summand, so none can divide a scaled summand. -/
private lemma grow (n : ℕ) (hn : 224 ≤ n)
    (ih : ∀ m < n, 5 ≤ m → Represented m) : Represented n := by
  obtain ⟨k, hk, lo, hi⟩ := scale n hn
  let u := 2^k
  have hu : 16 ≤ u := Nat.pow_le_pow_right (n:=2) (i:=4) (by decide) hk
  have hd : 16 ∣ u := Nat.pow_dvd_pow 2 hk
  obtain ⟨m, c, hm, size, small, total⟩ := choose hu (dvd_trans (by decide : 4 ∣ 16) hd) lo hi
  obtain ⟨s, hs, sum, anti, bound⟩ := ih m (by omega) hm
  let f (i : ℕ) := 2^i * u + 1
  let g (j : ℕ) := 4*j
  have fi : Function.Injective f := by
    intro i j h
    exact Nat.pow_right_injective (by decide : 2 ≤ 2)
      (Nat.mul_right_cancel (by omega : 0 < u) (Nat.add_right_cancel h))
  have gi : Function.Injective g := fun _ _ h => Nat.mul_left_cancel (by decide : 0 < 4) h
  have info {x} (hx : x ∈ c.image f) :
      x%16=1 ∧ m < x ∧ u < x ∧ x ≤ 16*u+1 := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨le, lt⟩ := small i hi
    have := dvd_mul_of_dvd_right hd (2^i)
    have low := Nat.mul_le_mul_right u (Nat.one_le_pow i 2 (by decide))
    have high := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (n:=2) (by decide) le)
    dsimp [f]
    omega
  have apart (x) (hx : x ∈ c.image f) (y) (hy : y ∈ s.image g) : ¬ x ∣ y ∧ ¬ y ∣ x := by
    obtain ⟨mod, lim, _⟩ := info hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have odd : Odd x := Nat.odd_iff.mpr (by omega)
    have cop : x.Coprime 4 := (Nat.coprime_two_right.mpr odd).pow_right 2
    have hjm : j ≤ m := sum ▸ Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hj
    have hp : 0 < j := by obtain ⟨a,b,rfl⟩ := hs j hj; positivity
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := Nat.le_of_dvd hp (cop.dvd_of_dvd_mul_left h)
      omega
    · have := dvd_trans (dvd_mul_right 4 j) h
      omega
  have dis := Finset.disjoint_left.mpr fun x hx hy => (apart x hx x hy).1 (dvd_refl x)
  refine ⟨c.image f ∪ s.image g, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact ⟨i+k, 0, by simp [f,u,pow_add]⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨a,b,rfl⟩ := hs j hj
      exact ⟨a+2,b+1,by dsimp [g]; rw [pow_add,pow_succ]; ring⟩
  · rw [Finset.sum_union dis, Finset.sum_image fi.injOn, Finset.sum_image gi.injOn]
    dsimp [g]
    rw [← Finset.mul_sum, sum]
    exact total
  · intro x hx y hy d
    rcases Finset.mem_union.mp hx with ax|bx <;> rcases Finset.mem_union.mp hy with ay|by'
    · obtain ⟨px, _, lx, _⟩ := info ax
      obtain ⟨py, _, _, uy⟩ := info ay
      exact incomparable px py (by omega) d
    · exact ((apart x ax y by').1 d).elim
    · exact ((apart y ay x bx).2 d).elim
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp bx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp by'
      exact congrArg g (anti i hi j hj (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) d))
  · rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ fi,
      Finset.card_image_of_injective _ gi, pow_add]
    exact (Nat.mul_le_mul_left _ bound).trans size

/- The first 224 rows of @rleshner's certificate. Encode an exponent pair
(a,b) as 4a+b, since every b in these rows is at most three. -/
private def codes : Array (List ℕ) := #[
  [], [], [0], [4], [], [8], [5], [0,8],
  [9], [12], [0,4,8], [0,12], [13], [8,9], [8,12], [5,12],
  [0,8,12], [16], [6], [0,16], [17], [12,13], [8,16], [4,17],
  [14], [9,16], [5,17], [0,4,8,16], [9,17], [8,14], [13,6], [4,9,17],
  [18], [20], [8,13,16], [0,20], [21], [8,18], [8,20], [5,20],
  [0,8,20], [8,21], [12,20], [8,5,18], [9,21], [13,20], [8,9,20], [8,12,20],
  [22], [16,18], [16,20], [6,20], [17,18], [8,22], [8,16,18], [4,17,18],
  [17,21], [12,22], [8,16,21], [5,17,20], [14,21], [8,14,18], [8,12,22], [13,6,20],
  [9,17,21], [24], [7], [0,24], [25], [20,21], [0,4,24], [4,25],
  [15], [8,25], [5,25], [12,7], [9,25], [8,15], [13,7], [4,9,25],
  [26], [20,22], [16,24], [4,26], [6,7], [17,24], [5,26], [12,13,7],
  [17,25], [12,26], [14,7], [4,17,25], [13,26], [9,17,24], [8,16,15], [8,14,7],
  [23], [16,26], [6,26], [12,14,7], [18,25], [8,23], [21,7], [4,18,25],
  [14,26], [12,23], [8,20,25], [8,21,7], [6,14,7], [8,18,15], [8,12,23], [8,5,18,25],
  [18,26], [16,23], [6,23], [4,18,26], [17,23], [17,18,24], [8,16,23], [8,6,23],
  [22,15], [8,22,25], [12,16,23], [12,22,7], [13,18,26], [8,22,15], [14,21,7], [8,12,16,23],
  [27], [28], [16,20,26], [0,28], [29], [8,27], [8,28], [5,28],
  [0,8,28], [8,29], [12,28], [8,5,27], [9,29], [12,29], [8,9,28], [8,12,28],
  [30], [16,27], [16,28], [6,28], [17,27], [8,30], [6,29], [4,17,27],
  [17,29], [14,28], [8,16,29], [8,6,29], [14,29], [8,14,27], [8,14,28], [13,6,28],
  [9,17,29], [16,30], [20,28], [16,6,27], [17,30], [21,28], [8,16,30], [8,20,28],
  [21,29], [8,18,29], [8,21,28], [12,20,28], [17,14,27], [8,21,29], [13,20,28], [8,9,20,28],
  [18,30], [20,30], [16,18,28], [16,20,28], [22,29], [8,18,30], [8,20,30], [4,18,25,26],
  [17,18,29], [8,22,29], [12,22,28], [8,16,21,28], [17,21,29], [12,22,29], [8,12,22,27], [8,12,22,28],
  [31], [24,27], [24,28], [7,28], [25,27], [8,31], [6,22,29], [4,25,27],
  [25,29], [12,31], [8,25,28], [5,25,28], [15,29], [8,25,29], [8,12,31], [13,7,28],
  [26,27], [16,31], [6,31], [4,26,27], [17,31], [6,7,28], [8,16,31], [8,6,31],
  [17,25,27], [8,25,30], [12,16,31], [14,7,28], [13,26,27], [12,17,31], [8,16,15,27], [8,12,16,31]]

private def base (n : ℕ) : Finset ℕ :=
  (((codes[n]?).getD []).map (fun t => 2^(t/4) + 4^(t%4))).toFinset

set_option maxRecDepth 3000 in
set_option maxHeartbeats 900000 in
private theorem checked : ∀ i : Fin 224, 1 < i.val → i.val ≠ 4 → Good i.val (base i.val) := by
  decide +kernel

/-- Each n also admits a choice with the number of terms bounded by log₂ n. -/
theorem logarithmic (n : ℕ) (hn : 1 < n) (hne : n ≠ 4) : Represented n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 224
    · refine ⟨base n, ?_, checked ⟨n,h⟩ hn hne⟩
      intro x hx
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      exact ⟨t/4,t%4,rfl⟩
    exact grow n (by omega) fun m hlt hm => ih m hlt (by omega) (by omega)

end SunAntichain

theorem OMA.solution : type_of% @OMA.S_oeis_a226806.main := by
  intro n hn hne
  obtain ⟨s, hs, ht, ha, _⟩ := SunAntichain.logarithmic n hn hne
  exact ⟨s, hs, ht, ha⟩

