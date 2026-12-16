import OMAStatements.S_oeis_a214970

namespace OMA.S_oeis_a214970

open Real

/-! ### Powers of phi -/

lemma phi_pos : 0 < goldenRatio := goldenRatio_pos

lemma phi_ne : goldenRatio ≠ 0 := goldenRatio_ne_zero

lemma zpow_two_step (i : ℤ) : goldenRatio ^ (i + 2) = goldenRatio ^ (i + 1) + goldenRatio ^ i := by
  rw [zpow_add₀ phi_ne, zpow_add₀ phi_ne]
  have h := goldenRatio_sq
  simp only [zpow_ofNat]
  rw [h]
  ring_nf

lemma zpow_lt_succ (i : ℤ) : goldenRatio ^ i < goldenRatio ^ (i + 1) :=
  zpow_lt_zpow_right₀ one_lt_goldenRatio (by omega)

lemma zpow_neg_even (j : ℕ) : goldenRatio ^ (-(2 * j : ℤ)) = goldenConj ^ (2 * j) := by
  rw [zpow_neg, ← inv_zpow, inv_goldenRatio]
  rw [show (2 * j : ℤ) = ((2 * j : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  rw [neg_pow, pow_mul, pow_mul]
  simp

/-! ### The greedy algorithm on sums with gaps of at least 2 -/

/-- A set of exponents with gaps of at least 2. -/
def Adm (S : Finset ℤ) : Prop := ∀ i ∈ S, ∀ j ∈ S, i < j → i + 2 ≤ j

lemma tail_lt (S : Finset ℤ) (hS : Adm S) (q : ℤ) (hq : ∀ i ∈ S, i ≤ q) :
    ∑ i ∈ S, goldenRatio ^ i < goldenRatio ^ (q + 1) := by
  induction S using Finset.induction_on_max generalizing q with
  | empty => simpa using zpow_pos phi_pos (q + 1)
  | insert a s ha ih =>
    have hadm : Adm s := fun i hi j hj hij =>
      hS i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hs2 : ∀ i ∈ s, i ≤ a - 2 := fun i hi => by
      have := hS i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self a s) (ha i hi)
      omega
    have haq : a ≤ q := hq a (Finset.mem_insert_self a s)
    have hnot : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [Finset.sum_insert hnot]
    have h1 := ih hadm (a - 2) hs2
    have h2 : goldenRatio ^ (a + 1) = goldenRatio ^ a + goldenRatio ^ (a - 2 + 1) := by
      have := zpow_two_step (a - 1)
      rw [show a - 1 + 2 = a + 1 by ring, show a - 1 + 1 = a by ring] at this
      rw [this, show a - 2 + 1 = a - 1 by ring]
    have h3 : goldenRatio ^ (a + 1) ≤ goldenRatio ^ (q + 1) :=
      zpow_le_zpow_right₀ one_lt_goldenRatio.le (by omega)
    linarith

lemma sum_nonneg' (S : Finset ℤ) : 0 ≤ ∑ i ∈ S, goldenRatio ^ i :=
  Finset.sum_nonneg (fun i _ => (zpow_pos phi_pos i).le)

theorem top_eq (S : Finset ℤ) (hS : Adm S) (hne : S.Nonempty) :
    top goldenRatio (∑ i ∈ S, goldenRatio ^ i) = S.max' hne := by
  unfold top
  apply IsGreatest.csSup_eq
  constructor
  · show goldenRatio ^ (S.max' hne) ≤ ∑ i ∈ S, goldenRatio ^ i
    exact Finset.single_le_sum (f := fun i => goldenRatio ^ i)
      (fun i _ => (zpow_pos phi_pos i).le) (S.max'_mem hne)
  · intro i hi
    have hi' : goldenRatio ^ i ≤ ∑ i ∈ S, goldenRatio ^ i := hi
    have ht := tail_lt S hS (S.max' hne) (fun j hj => S.le_max' j hj)
    have : goldenRatio ^ i < goldenRatio ^ (S.max' hne + 1) := lt_of_le_of_lt hi' ht
    have := (zpow_lt_zpow_iff_right₀ one_lt_goldenRatio).mp this
    omega

/-- One greedy step at the exponent p, for the part of the sum at or below p. -/
lemma step (S : Finset ℤ) (hS : Adm S) (p : ℤ) :
    ⌊(∑ i ∈ S.filter (· ≤ p), goldenRatio ^ i) / goldenRatio ^ p⌋₊ = (if p ∈ S then 1 else 0) ∧
      (∑ i ∈ S.filter (· ≤ p), goldenRatio ^ i) -
        (if p ∈ S then 1 else 0 : ℕ) * goldenRatio ^ p = ∑ i ∈ S.filter (· ≤ p - 1), goldenRatio ^ i := by
  have hpos : 0 < goldenRatio ^ p := zpow_pos phi_pos p
  by_cases hp : p ∈ S
  · simp only [hp, if_true, Nat.cast_one, one_mul]
    have hsplit : S.filter (· ≤ p) = insert p (S.filter (· ≤ p - 1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hi, hle⟩
        rcases eq_or_lt_of_le hle with h | h
        · exact Or.inl h
        · exact Or.inr ⟨hi, by omega⟩
      · rintro (h | ⟨hi, hle⟩)
        · rw [h]
          exact ⟨hp, le_rfl⟩
        · exact ⟨hi, by omega⟩
    have hnot : p ∉ S.filter (· ≤ p - 1) := by
      simp
    have hlow : ∀ i ∈ S.filter (· ≤ p - 1), i ≤ p - 2 := by
      intro i hi
      simp only [Finset.mem_filter] at hi
      have := hS i hi.1 p hp (by omega)
      omega
    have hadm : Adm (S.filter (· ≤ p - 1)) := fun i hi j hj hij =>
      hS i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij
    have ht := tail_lt _ hadm (p - 2) hlow
    rw [show p - 2 + 1 = p - 1 by ring] at ht
    have hlt := zpow_lt_succ (p - 1)
    rw [show p - 1 + 1 = p by ring] at hlt
    have h0 := sum_nonneg' (S.filter (· ≤ p - 1))
    rw [hsplit, Finset.sum_insert hnot]
    refine ⟨?_, by ring⟩
    rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ hpos, div_lt_iff₀ hpos]
    push_cast
    constructor <;> linarith
  · simp only [hp, if_false, Nat.cast_zero, zero_mul, sub_zero]
    have hsame : S.filter (· ≤ p) = S.filter (· ≤ p - 1) := by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hi, hle⟩
        refine ⟨hi, ?_⟩
        rcases eq_or_lt_of_le hle with h | h
        · exact absurd (h ▸ hi) hp
        · omega
      · rintro ⟨hi, hle⟩
        exact ⟨hi, by omega⟩
    have hadm : Adm (S.filter (· ≤ p - 1)) := fun i hi j hj hij =>
      hS i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij
    have ht := tail_lt _ hadm (p - 1) (fun i hi => (Finset.mem_filter.mp hi).2)
    rw [show p - 1 + 1 = p by ring] at ht
    have h0 := sum_nonneg' (S.filter (· ≤ p - 1))
    rw [hsame]
    refine ⟨?_, rfl⟩
    rw [Nat.floor_eq_zero, div_lt_one hpos]
    exact ht

theorem rem_eq (S : Finset ℤ) (hS : Adm S) (hne : S.Nonempty) (k : ℕ) :
    rem goldenRatio (∑ i ∈ S, goldenRatio ^ i) k =
      ∑ i ∈ S.filter (· ≤ S.max' hne - k), goldenRatio ^ i := by
  have htop := top_eq S hS hne
  induction k with
  | zero =>
    simp only [rem, Nat.cast_zero, sub_zero]
    congr 1
    ext i
    simp only [Finset.mem_filter, iff_self_and]
    exact fun hi => S.le_max' i hi
  | succ k ih =>
    rw [rem, ih, htop]
    obtain ⟨h1, h2⟩ := step S hS (S.max' hne - k)
    rw [h1, h2]
    congr 2
    push_cast
    ring_nf

theorem digit_eq (S : Finset ℤ) (hS : Adm S) (hne : S.Nonempty) (k : ℕ) :
    digit goldenRatio (∑ i ∈ S, goldenRatio ^ i) k = if S.max' hne - k ∈ S then 1 else 0 := by
  unfold digit
  rw [rem_eq S hS hne k, top_eq S hS hne]
  exact (step S hS (S.max' hne - k)).1

theorem chg_eq (S : Finset ℤ) (hS : Adm S) (hne : S.Nonempty) (c : ℝ) :
    chg goldenRatio c (∑ i ∈ S, goldenRatio ^ i) = ∑ i ∈ S, c ^ i := by
  unfold chg
  set N := S.max' hne with hN
  have htop := top_eq S hS hne
  have hle : ∀ i ∈ S, i ≤ N := fun i hi => S.le_max' i hi
  rw [tsum_eq_sum (s := S.image (fun i => (N - i).toNat))]
  · rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro i hi
      have hNi : ((N - i).toNat : ℤ) = N - i := Int.toNat_of_nonneg (by linarith [hle i hi])
      rw [digit_eq S hS hne, htop, ← hN, hNi, show N - (N - i) = i by ring, if_pos hi]
      simp
    · intro i hi j hj hij
      have h1 : ((N - i).toNat : ℤ) = N - i := Int.toNat_of_nonneg (by linarith [hle i hi])
      have h2 : ((N - j).toNat : ℤ) = N - j := Int.toNat_of_nonneg (by linarith [hle j hj])
      have hij' : (N - i).toNat = (N - j).toNat := hij
      have : ((N - i).toNat : ℤ) = ((N - j).toNat : ℤ) := by rw [hij']
      omega
  · intro k hk
    rw [digit_eq S hS hne, htop, ← hN]
    have : ¬ (N - k ∈ S) := by
      intro h
      apply hk
      refine Finset.mem_image.mpr ⟨N - k, h, ?_⟩
      rw [show N - (N - (k : ℤ)) = k by ring]
      simp
    simp [this]

/-! ### Lucas and Fibonacci numbers -/

lemma lucas_binet (n : ℕ) : (lucas n : ℝ) = goldenRatio ^ n + goldenConj ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp [lucas]
      norm_num
    · simp [lucas, goldenRatio_add_goldenConj]
    · rw [lucas]
      push_cast
      rw [ih n (by omega), ih (n + 1) (by omega)]
      have h1 := goldenRatio_sq
      have h2 := goldenConj_sq
      calc goldenRatio ^ n + goldenConj ^ n + (goldenRatio ^ (n + 1) + goldenConj ^ (n + 1))
          = goldenRatio ^ n * (goldenRatio + 1) + goldenConj ^ n * (goldenConj + 1) := by ring
        _ = goldenRatio ^ n * goldenRatio ^ 2 + goldenConj ^ n * goldenConj ^ 2 := by rw [h1, h2]
        _ = goldenRatio ^ (n + 2) + goldenConj ^ (n + 2) := by ring

lemma lucas_fib : ∀ n : ℕ, lucas (n + 1) = Nat.fib n + Nat.fib (n + 2)
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    have h1 : lucas (n + 1) = Nat.fib n + Nat.fib (n + 2) := lucas_fib n
    have h2 : lucas (n + 2) = Nat.fib (n + 1) + Nat.fib (n + 3) := lucas_fib (n + 1)
    have e : lucas (n + 3) = lucas (n + 1) + lucas (n + 2) := rfl
    have f2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    have f3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
    have f4 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
    show lucas (n + 3) = Nat.fib (n + 2) + Nat.fib (n + 4)
    omega

lemma lucas_pos (n : ℕ) : 1 ≤ lucas n := by
  rcases n with _ | n
  · simp [lucas]
  · rw [lucas_fib]
    have : 1 ≤ Nat.fib (n + 2) := Nat.fib_pos.mpr (by omega)
    omega

lemma fib_step (t : ℕ) : Nat.fib (t + 4) = Nat.fib t + lucas (t + 2) := by
  rw [lucas_fib (t + 1)]
  have e2 : Nat.fib (t + 2) = Nat.fib t + Nat.fib (t + 1) := Nat.fib_add_two
  have e3 : Nat.fib (t + 3) = Nat.fib (t + 1) + Nat.fib (t + 2) := Nat.fib_add_two
  have e4 : Nat.fib (t + 4) = Nat.fib (t + 2) + Nat.fib (t + 3) := Nat.fib_add_two
  rw [show t + 1 + 2 = t + 3 by ring]
  omega

lemma fib_two_mul_lucas (m : ℕ) (hm : 1 ≤ m) : Nat.fib (2 * m) = Nat.fib m * lucas m := by
  rw [Nat.fib_two_mul]
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rw [lucas_fib]
  have e : Nat.fib (j + 2) = Nat.fib j + Nat.fib (j + 1) := Nat.fib_add_two
  congr 1
  rw [show j + 1 + 1 = j + 2 by ring]
  omega

/-! ### The two families -/

/-- S1(k) = {2j : -(k - 1) <= j <= k - 1}. -/
noncomputable def S1 (k : ℕ) : Finset ℤ :=
  (Finset.Icc (-(k : ℤ) + 1) ((k : ℤ) - 1)).image (fun j => 2 * j)

lemma S1_adm (k : ℕ) : Adm (S1 k) := by
  intro i hi j hj hij
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
  omega

lemma S1_ne (k : ℕ) (hk : 1 ≤ k) : (S1 k).Nonempty :=
  ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩⟩

lemma Icc_succ (k : ℕ) (hk : 1 ≤ k) :
    Finset.Icc (-((k + 1 : ℕ) : ℤ) + 1) (((k + 1 : ℕ) : ℤ) - 1) =
      insert (k : ℤ) (insert (-(k : ℤ)) (Finset.Icc (-(k : ℤ) + 1) ((k : ℤ) - 1))) := by
  ext j
  simp only [Finset.mem_Icc, Finset.mem_insert]
  push_cast
  omega

lemma sum_S1 (k : ℕ) (c : ℝ) :
    ∑ i ∈ S1 k, c ^ i = ∑ j ∈ Finset.Icc (-(k : ℤ) + 1) ((k : ℤ) - 1), c ^ (2 * j) := by
  unfold S1
  rw [Finset.sum_image]
  intro a _ b _ h
  have h' : 2 * a = 2 * b := h
  omega

lemma sum_S1_phi (k : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc (-(k : ℤ) + 1) ((k : ℤ) - 1), goldenRatio ^ (2 * j) = lucas (2 * k - 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp [lucas]
  | succ k hk ih =>
    rw [Icc_succ k hk, Finset.sum_insert (by simp; try omega),
      Finset.sum_insert (by simp; try omega), ih]
    rw [show 2 * (k + 1) - 1 = (2 * k - 1) + 2 by omega, lucas]
    rw [show 2 * k - 1 + 1 = 2 * k by omega]
    push_cast
    rw [lucas_binet (2 * k)]
    have e1 : goldenRatio ^ (2 * (k : ℤ)) = goldenRatio ^ (2 * k) := by
      rw [show 2 * (k : ℤ) = ((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    have e2 : goldenRatio ^ (2 * -(k : ℤ)) = goldenConj ^ (2 * k) := by
      rw [show 2 * -(k : ℤ) = -(2 * k : ℤ) by ring]
      exact zpow_neg_even k
    rw [e1, e2]
    ring_nf

lemma sum_S1_phi2 (k : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc (-(k : ℤ) + 1) ((k : ℤ) - 1), (goldenRatio ^ 2) ^ (2 * j) = Nat.fib (4 * k - 2) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp [Nat.fib_two]
  | succ k hk ih =>
    rw [Icc_succ k hk, Finset.sum_insert (by simp; try omega),
      Finset.sum_insert (by simp; try omega), ih]
    rw [show 4 * (k + 1) - 2 = (4 * k - 2) + 4 by omega, fib_step]
    rw [show 4 * k - 2 + 2 = 4 * k by omega]
    push_cast
    rw [lucas_binet (4 * k)]
    have e1 : (goldenRatio ^ 2) ^ (2 * (k : ℤ)) = goldenRatio ^ (4 * k) := by
      rw [← zpow_natCast, ← zpow_mul]
      rw [show ((2 : ℕ) : ℤ) * (2 * (k : ℤ)) = ((4 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    have e2 : (goldenRatio ^ 2) ^ (2 * -(k : ℤ)) = goldenConj ^ (4 * k) := by
      rw [← zpow_natCast, ← zpow_mul]
      rw [show ((2 : ℕ) : ℤ) * (2 * -(k : ℤ)) = -(2 * ((2 * k : ℕ) : ℤ)) by push_cast; ring]
      rw [zpow_neg_even (2 * k)]
      ring_nf
    rw [e1, e2]
    ring_nf

/-- S2(k) = {2k, 0, -2k}. -/
def S2 (k : ℕ) : Finset ℤ := {2 * (k : ℤ), 0, -(2 * (k : ℤ))}

lemma S2_adm (k : ℕ) (hk : 1 ≤ k) : Adm (S2 k) := by
  intro i hi j hj hij
  simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> omega

lemma S2_ne (k : ℕ) : (S2 k).Nonempty := ⟨0, by simp [S2]⟩

lemma sum_S2 (k : ℕ) (hk : 1 ≤ k) (c : ℝ) :
    ∑ i ∈ S2 k, c ^ i = c ^ (2 * (k : ℤ)) + 1 + c ^ (-(2 * (k : ℤ))) := by
  unfold S2
  rw [Finset.sum_insert (by simp; try omega), Finset.sum_insert (by simp; try omega),
    Finset.sum_singleton]
  simp
  ring_nf

/-! ### The conjecture -/

theorem conjecture : ∀ k : ℕ, 1 ≤ k → IsTerm (lucas (2 * k - 1)) ∧ IsTerm (lucas (2 * k) + 1) := by
  intro k hk
  constructor
  · refine ⟨lucas_pos _, Nat.fib (2 * k - 1), ?_⟩
    have hx : ((lucas (2 * k - 1) : ℕ) : ℝ) = ∑ i ∈ S1 k, goldenRatio ^ i := by
      rw [sum_S1 k goldenRatio, sum_S1_phi k hk]
    rw [hx, chg_eq (S1 k) (S1_adm k) (S1_ne k hk), sum_S1 k, sum_S1_phi2 k hk,
      ← hx]
    rw [show 4 * k - 2 = 2 * (2 * k - 1) by omega, fib_two_mul_lucas _ (by omega)]
    push_cast
    ring
  · refine ⟨by omega, (lucas (2 * k) : ℤ) - 1, ?_⟩
    have hx : ((lucas (2 * k) + 1 : ℕ) : ℝ) = ∑ i ∈ S2 k, goldenRatio ^ i := by
      rw [sum_S2 k hk]
      push_cast
      rw [lucas_binet]
      have e1 : goldenRatio ^ (2 * (k : ℤ)) = goldenRatio ^ (2 * k) := by
        rw [show 2 * (k : ℤ) = ((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      rw [e1, zpow_neg_even k]
      ring
    rw [hx, chg_eq (S2 k) (S2_adm k hk) (S2_ne k), sum_S2 k hk, ← hx]
    have e1 : (goldenRatio ^ 2) ^ (2 * (k : ℤ)) = goldenRatio ^ (4 * k) := by
      rw [← zpow_natCast, ← zpow_mul]
      rw [show ((2 : ℕ) : ℤ) * (2 * (k : ℤ)) = ((4 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    have e2 : (goldenRatio ^ 2) ^ (-(2 * (k : ℤ))) = goldenConj ^ (4 * k) := by
      rw [← zpow_natCast, ← zpow_mul]
      rw [show ((2 : ℕ) : ℤ) * -(2 * (k : ℤ)) = -(2 * ((2 * k : ℕ) : ℤ)) by push_cast; ring]
      rw [zpow_neg_even (2 * k)]
      ring_nf
    rw [e1, e2]
    push_cast
    rw [lucas_binet]
    have hpsi : goldenRatio * goldenConj = -1 := goldenRatio_mul_goldenConj
    have hpow : (goldenRatio * goldenConj) ^ (2 * k) = 1 := by
      rw [hpsi, pow_mul]
      simp
    have e3 : goldenRatio ^ (4 * k) = (goldenRatio ^ (2 * k)) ^ 2 := by ring
    have e4 : goldenConj ^ (4 * k) = (goldenConj ^ (2 * k)) ^ 2 := by ring
    rw [mul_pow] at hpow
    rw [e3, e4]
    linear_combination (-2 : ℝ) * hpow

end OMA.S_oeis_a214970

theorem OMA.solution : type_of% @OMA.S_oeis_a214970.main :=
  OMA.S_oeis_a214970.conjecture
