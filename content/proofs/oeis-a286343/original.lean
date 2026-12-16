import OMAStatements.S_oeis_a286343

namespace OMA.S_oeis_a286343

open Real

/-! ### Fibonacci-like sequences -/

lemma fib2_add_two (a b k : ℕ) : fib2 a b (k + 2) = fib2 a b k + fib2 a b (k + 1) := by
  rw [fib2]

lemma fib2_closed (a b : ℕ) : ∀ k, fib2 a b (k + 1) = a * Nat.fib k + b * Nat.fib (k + 1)
  | 0 => by simp [fib2]
  | 1 => by simp [fib2, Nat.fib_two]
  | k + 2 => by
    have e1 : fib2 a b (k + 2 + 1) = fib2 a b (k + 1) + fib2 a b (k + 2) := fib2_add_two a b (k + 1)
    have e2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    have e3 : Nat.fib (k + 2 + 1) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
    have e4 : fib2 a b (k + 2) = a * Nat.fib (k + 1) + b * Nat.fib (k + 2) := fib2_closed a b (k + 1)
    rw [e1, fib2_closed a b k, e4, e3, e2]
    ring

lemma fib2_shift {a b : ℕ} (h : a ≤ b) (k : ℕ) : fib2 (b - a) a (k + 1) = fib2 a b k := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show a + c - a = c by omega]
  cases k with
  | zero => simp [fib2]
  | succ j =>
    rw [fib2_closed, fib2_closed,
      show Nat.fib (j + 1 + 1) = Nat.fib j + Nat.fib (j + 1) from Nat.fib_add_two]
    ring

lemma fib_ge (m : ℕ) : m ≤ Nat.fib (m + 1) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | m
    · simp
    · simp
    · have h1 := ih m (by omega)
      have h2 : 1 ≤ Nat.fib (m + 1) := Nat.fib_pos.mpr (by omega)
      rw [show m + 2 + 1 = (m + 1) + 2 by ring, Nat.fib_add_two]
      have h3 := ih (m + 1) (by omega)
      omega

lemma fib2_le_succ (a b k : ℕ) : fib2 a b (k + 1) ≤ fib2 a b (k + 2) := by
  rw [fib2_add_two]
  omega

lemma fib2_pos {a b : ℕ} (hab : b < a) (k : ℕ) (hk : k ≠ 1) : 1 ≤ fib2 a b k := by
  rcases k with _ | _ | j
  · simp [fib2]
    omega
  · omega
  · rw [show j + 1 + 1 = j + 1 + 1 from rfl, fib2_closed]
    have : 1 ≤ Nat.fib (j + 1) := Nat.fib_pos.mpr (by omega)
    nlinarith

lemma fib2_lt_succ {a b : ℕ} (hab : b < a) (k : ℕ) (hk : 3 ≤ k) : fib2 a b k < fib2 a b (k + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have h1 : fib2 a b (j + 2 + 1) = fib2 a b (j + 1) + fib2 a b (j + 2) := fib2_add_two a b (j + 1)
  have := fib2_pos hab (j + 1) (by omega)
  omega

lemma fib2_lt_of_lt {a b : ℕ} (hab : b < a) {k K : ℕ} (hk : 2 ≤ k) (hkK : k < K) (hK : 4 ≤ K) :
    fib2 a b k < fib2 a b K := by
  have step : ∀ i, 3 ≤ i → ∀ j, i < j → fib2 a b i < fib2 a b j := by
    intro i hi j hij
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_or_ge i j with h | h
      · exact lt_trans (ih h) (fib2_lt_succ hab j (by omega))
      · have : i = j := by omega
        rw [this]
        exact fib2_lt_succ hab j (by omega)
  rcases Nat.lt_or_ge k 3 with h | h
  · have hk2 : k = 2 := by omega
    rw [hk2]
    have h23 : fib2 a b 2 ≤ fib2 a b 3 := fib2_le_succ a b 1
    exact lt_of_le_of_lt h23 (step 3 le_rfl K (by omega))
  · exact step k h K hkK

/-- A pair holding a positive n can only do so at indices at most n + 2. -/
lemma index_le {a b k n : ℕ} (hn : 1 ≤ n) (h : fib2 a b k = n) : k ≤ n + 2 := by
  rcases k with _ | j
  · omega
  · rw [fib2_closed] at h
    have hab : 1 ≤ a ∨ 1 ≤ b := by
      rcases Nat.eq_zero_or_pos a with ha | ha
      · rcases Nat.eq_zero_or_pos b with hb | hb
        · rw [ha, hb] at h
          simp at h
          omega
        · exact Or.inr hb
      · exact Or.inl ha
    have hF : Nat.fib j ≤ Nat.fib (j + 1) := Nat.fib_mono (by omega)
    have hge := fib_ge j
    rcases j with _ | i
    · omega
    · have := fib_ge i
      rcases hab with hab | hab <;> nlinarith

/-! ### Values -/

/-- The value x + y phi of a pair of consecutive terms. -/
noncomputable def val (x y : ℕ) : ℝ := x + y * goldenRatio

lemma val_step (a b k : ℕ) :
    val (fib2 a b (k + 1)) (fib2 a b (k + 2)) = goldenRatio * val (fib2 a b k) (fib2 a b (k + 1)) := by
  unfold val
  rw [fib2_add_two]
  push_cast
  linear_combination (-(fib2 a b (k + 1) : ℝ)) * goldenRatio_sq

lemma val_pow (a b k : ℕ) : val (fib2 a b k) (fib2 a b (k + 1)) = goldenRatio ^ k * val a b := by
  induction k with
  | zero => simp [val, fib2]
  | succ k ih =>
    rw [val_step, ih]
    ring

lemma val_inj {a b c d : ℕ} (h : val a b = val c d) : a = c ∧ b = d := by
  unfold val at h
  by_cases hbd : b = d
  · rw [hbd] at h
    have : (a : ℝ) = c := by linarith
    exact ⟨by exact_mod_cast this, hbd⟩
  · exfalso
    have hne : ((b : ℤ) : ℝ) - ((d : ℤ) : ℝ) ≠ 0 := by
      intro h'
      apply hbd
      have : (b : ℝ) = d := by push_cast at h'; linarith
      exact_mod_cast this
    have key : goldenRatio = (((c : ℤ) - a : ℤ) : ℝ) / (((b : ℤ) - d : ℤ) : ℝ) := by
      rw [eq_div_iff (by push_cast at hne ⊢; exact hne)]
      push_cast
      linear_combination h
    have hz : ((b : ℤ) - d) ≠ 0 := by
      intro h0
      apply hbd
      omega
    exact (irrational_iff_ne_rational goldenRatio).mp goldenRatio_irrational _ _ hz key

lemma abs_psi_pow_le (m : ℕ) : |goldenConj ^ m| ≤ 1 := by
  rw [abs_pow]
  apply pow_le_one₀ (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith [neg_one_lt_goldenConj, goldenConj_neg]

lemma rowLt_of_val {a b c d : ℕ} (h : val a b < val c d) : rowLt a b c d := by
  have hδpos : 0 < val c d - val a b := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (((b + d : ℕ) : ℝ) / (val c d - val a b))
  rw [div_lt_iff₀ hδpos] at hM
  refine ⟨M + 1, fun m hm => ?_⟩
  have hF : (M : ℝ) ≤ Nat.fib m := by
    have h1 : M ≤ Nat.fib (M + 1) := fib_ge M
    have h2 : Nat.fib (M + 1) ≤ Nat.fib m := Nat.fib_mono hm
    exact_mod_cast le_trans h1 h2
  have hrel : ∀ x y : ℕ, ((x * Nat.fib m + y * Nat.fib (m + 1) : ℕ) : ℝ) =
      val x y * Nat.fib m + y * goldenConj ^ m := by
    intro x y
    have := fib_succ_sub_goldenRatio_mul_fib m
    unfold val
    push_cast
    linear_combination (y : ℝ) * this
  have hψ := abs_psi_pow_le m
  have hb : (b : ℝ) * goldenConj ^ m ≤ b := by
    have := (abs_le.mp hψ).2
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    nlinarith
  have hd : -(d : ℝ) ≤ d * goldenConj ^ m := by
    have := (abs_le.mp hψ).1
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  have key : ((a * Nat.fib m + b * Nat.fib (m + 1) : ℕ) : ℝ) <
      ((c * Nat.fib m + d * Nat.fib (m + 1) : ℕ) : ℝ) := by
    rw [hrel, hrel]
    push_cast at hM
    have hmul : (val c d - val a b) * M ≤ (val c d - val a b) * Nat.fib m :=
      mul_le_mul_of_nonneg_left hF hδpos.le
    nlinarith
  exact_mod_cast key

lemma rowLt_asymm {a b c d : ℕ} (h1 : rowLt a b c d) (h2 : rowLt c d a b) : False := by
  obtain ⟨N1, h1⟩ := h1
  obtain ⟨N2, h2⟩ := h2
  have := h1 (max N1 N2) (le_max_left _ _)
  have := h2 (max N1 N2) (le_max_right _ _)
  omega

/-! ### The conjecture -/

/-- For n >= 2 some pair holds n at an index of at least 4. -/
lemma four_le {n : ℕ} (hn : 2 ≤ n) : ∃ k, 4 ≤ k ∧ ∃ a b : ℕ, fib2 a b k = n := by
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' n
  · refine ⟨4, le_rfl, m, 0, ?_⟩
    rw [fib2_closed]
    simp [Nat.fib_add_two]
    omega
  · rcases Nat.lt_or_ge m 3 with h | h
    · rcases (show m = 1 ∨ m = 2 by omega) with h1 | h1
      · refine ⟨5, by norm_num, 1, 0, ?_⟩
        rw [fib2_closed]
        simp [Nat.fib_add_two]
        omega
      · refine ⟨6, by norm_num, 1, 0, ?_⟩
        rw [fib2_closed]
        simp [Nat.fib_add_two]
        omega
    · refine ⟨4, le_rfl, m - 1, 1, ?_⟩
      rw [fib2_closed]
      simp [Nat.fib_add_two]
      omega

theorem conjecture : ∀ n : ℕ, 2 ≤ n → bIdx n = A199088 n := by
  intro n hn
  set S := {k : ℕ | ∃ a b : ℕ, fib2 a b k = n} with hS
  have hbdd : BddAbove S := ⟨n + 2, fun k ⟨a, b, h⟩ => index_le (by omega) h⟩
  have hne : S.Nonempty := ⟨2, n, 0, by simp [fib2]⟩
  set K := sSup S with hKdef
  have hKS : K ∈ S := Nat.sSup_mem hne hbdd
  have hKmax : ∀ k ∈ S, k ≤ K := fun k hk => le_csSup hbdd hk
  have hK4 : 4 ≤ K := by
    obtain ⟨k, hk4, hk⟩ := four_le hn
    exact le_trans hk4 (hKmax k hk)
  -- every pair holding n at index K is a row (a > b)
  have hrow : ∀ a b, fib2 a b K = n → b < a := by
    intro a b h
    by_contra hc
    rw [not_lt] at hc
    have : K + 1 ∈ S := ⟨b - a, a, by rw [fib2_shift hc]; exact h⟩
    have := hKmax _ this
    omega
  -- the least predecessor at index K
  set X := {x : ℕ | ∃ a b : ℕ, fib2 a b K = n ∧ fib2 a b (K - 1) = x} with hX
  have hXne : X.Nonempty := by
    obtain ⟨a, b, h⟩ := hKS
    exact ⟨_, a, b, h, rfl⟩
  obtain ⟨a0, b0, h0K, h0x⟩ := Nat.sInf_mem hXne
  have hab0 := hrow a0 b0 h0K
  set x0 := sInf X with hx0
  have hx0min : ∀ c d, fib2 c d K = n → x0 ≤ fib2 c d (K - 1) :=
    fun c d h => Nat.sInf_le ⟨c, d, h, rfl⟩
  -- the value of the row (a0, b0)
  have hKm1 : K - 1 + 1 = K := by omega
  have hval0 : goldenRatio ^ (K - 1) * val a0 b0 = x0 + n * goldenRatio := by
    rw [← val_pow, hKm1, h0K, h0x]
    rfl
  have hx0n : x0 ≤ n := by
    rw [← h0x, ← h0K]
    have := fib2_le_succ a0 b0 (K - 2)
    rw [show K - 2 + 1 = K - 1 by omega, show K - 2 + 2 = K by omega] at this
    exact this
  have hx0lt : x0 < n := by
    rcases Nat.lt_or_ge x0 n with h | h
    · exact h
    · exfalso
      have heq : fib2 a0 b0 (K - 1) = fib2 a0 b0 K := by omega
      have hstep := fib2_lt_succ hab0 (K - 1) (by omega)
      rw [hKm1] at hstep
      omega
  have hφ1 : 1 < goldenRatio := one_lt_goldenRatio
  have hφpos : 0 < goldenRatio := goldenRatio_pos
  have hpowK : goldenRatio ^ 3 ≤ goldenRatio ^ (K - 1) :=
    pow_le_pow_right₀ hφ1.le (by omega)
  have hφ3 : goldenRatio ^ 3 = 2 * goldenRatio + 1 := by
    have := goldenRatio_sq
    calc goldenRatio ^ 3 = goldenRatio * goldenRatio ^ 2 := by ring
      _ = 2 * goldenRatio + 1 := by rw [this]; nlinarith
  have hpowpos : 0 < goldenRatio ^ (K - 1) := pow_pos hφpos _
  -- (a0, b0) is below every other row containing n
  have hsmall : IsSmallestRow n a0 b0 := by
    refine ⟨hab0, ⟨K, h0K⟩, fun c d hcd ⟨j, hj⟩ hne' => rowLt_of_val ?_⟩
    have hjK : j ≤ K := hKmax j ⟨c, d, hj⟩
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hx0R : (x0 : ℝ) < n := by exact_mod_cast hx0lt
    -- an upper bound for the value of (a0, b0)
    have hv0 : val a0 b0 < n := by
      have : goldenRatio ^ (K - 1) * val a0 b0 < goldenRatio ^ (K - 1) * n := by
        rw [hval0]
        have : (n : ℝ) * goldenRatio ^ 3 ≤ n * goldenRatio ^ (K - 1) :=
          mul_le_mul_of_nonneg_left hpowK (by positivity)
        nlinarith
      exact lt_of_mul_lt_mul_left this hpowpos.le
    rcases j with _ | _ | j
    · -- n is the first seed c
      have hc : c = n := by simpa [fib2] using hj
      have : (n : ℝ) ≤ val c d := by
        unfold val
        rw [hc]
        have : (0 : ℝ) ≤ d * goldenRatio := by positivity
        linarith
      linarith
    · -- n is the second seed d < c
      have hd : d = n := by simpa [fib2] using hj
      have : (n : ℝ) ≤ val c d := by
        unfold val
        have : (n : ℝ) ≤ d * goldenRatio := by
          rw [hd]
          nlinarith
        have : (0 : ℝ) ≤ c := Nat.cast_nonneg c
        linarith
      linarith
    · -- n at index j + 2 >= 2, with predecessor y <= n
      have hy : fib2 c d (j + 1) ≤ n := by
        rw [← hj]
        exact fib2_le_succ c d j
      have hvalc : goldenRatio ^ (j + 1) * val c d = fib2 c d (j + 1) + n * goldenRatio := by
        rw [← val_pow, hj]
        rfl
      rcases Nat.lt_or_ge (j + 2) K with hlt | hge
      · -- a smaller index: phi^(j+1) <= phi^(K-2)
        have hpow : goldenRatio ^ (j + 1) * goldenRatio ≤ goldenRatio ^ (K - 1) := by
          rw [← pow_succ]
          exact pow_le_pow_right₀ hφ1.le (by omega)
        have hpj : 0 < goldenRatio ^ (j + 1) := pow_pos hφpos _
        -- val c d * phi^(K-1) >= val c d * phi^(j+1) * phi >= n phi * phi = n phi^2 > x0 + n phi
        have h1 : (n : ℝ) * goldenRatio ≤ goldenRatio ^ (j + 1) * val c d := by
          rw [hvalc]
          have : (0 : ℝ) ≤ fib2 c d (j + 1) := Nat.cast_nonneg _
          linarith
        have hvc0 : 0 < val c d := by
          have : 0 < (n : ℝ) * goldenRatio := by positivity
          by_contra hneg
          rw [not_lt] at hneg
          nlinarith
        have h2 : goldenRatio ^ (j + 1) * goldenRatio * val c d ≤
            goldenRatio ^ (K - 1) * val c d := mul_le_mul_of_nonneg_right hpow hvc0.le
        have h3 : goldenRatio ^ (K - 1) * val a0 b0 < goldenRatio ^ (K - 1) * val c d := by
          rw [hval0]
          have hsq := goldenRatio_sq
          nlinarith
        exact lt_of_mul_lt_mul_left h3 hpowpos.le
      · -- the same index K: compare the predecessors
        have hjK' : j + 2 = K := by omega
        have hjm : j + 1 = K - 1 := by omega
        have hyx : x0 ≤ fib2 c d (j + 1) := by
          rw [hjm]
          exact hx0min c d (by rw [← hjK']; exact hj)
        have hvalc' : goldenRatio ^ (K - 1) * val c d = fib2 c d (j + 1) + n * goldenRatio := by
          rw [← hjm]
          exact hvalc
        rcases Nat.lt_or_ge x0 (fib2 c d (j + 1)) with hlt | hge'
        · have : goldenRatio ^ (K - 1) * val a0 b0 < goldenRatio ^ (K - 1) * val c d := by
            rw [hval0, hvalc']
            have : (x0 : ℝ) < fib2 c d (j + 1) := by exact_mod_cast hlt
            linarith
          exact lt_of_mul_lt_mul_left this hpowpos.le
        · exfalso
          have hyeq : fib2 c d (j + 1) = x0 := by omega
          have : goldenRatio ^ (K - 1) * val a0 b0 = goldenRatio ^ (K - 1) * val c d := by
            rw [hval0, hvalc', hyeq]
          have hv := mul_left_cancel₀ hpowpos.ne' this
          obtain ⟨h1, h2⟩ := val_inj hv
          exact hne' (by rw [h1, h2])
  -- uniqueness of the smallest row
  have huniq : ∀ a b, IsSmallestRow n a b → a = a0 ∧ b = b0 := by
    intro a b hab
    by_contra hc
    have hne' : (a, b) ≠ (a0, b0) := by
      intro h
      apply hc
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    have r1 := hab.2.2 a0 b0 hab0 ⟨K, h0K⟩ (fun h => hne' h.symm)
    have r2 := hsmall.2.2 a b hab.1 hab.2.1 hne'
    exact rowLt_asymm r1 r2
  -- A199088 n = K
  have hA : A199088 n = K := by
    unfold A199088
    apply le_antisymm
    · exact Nat.sInf_le (show 2 ≤ K ∧ ∃ a b : ℕ, IsSmallestRow n a b ∧ fib2 a b K = n from
        ⟨by omega, a0, b0, hsmall, h0K⟩)
    · refine le_csInf (Set.nonempty_of_mem (x := K)
        (show 2 ≤ K ∧ ∃ a b : ℕ, IsSmallestRow n a b ∧ fib2 a b K = n from
          ⟨by omega, a0, b0, hsmall, h0K⟩)) ?_
      rintro k ⟨hk2, a, b, hab, hk⟩
      obtain ⟨rfl, rfl⟩ := huniq a b hab
      by_contra hlt
      rw [not_le] at hlt
      have := fib2_lt_of_lt hab0 hk2 hlt hK4
      omega
  rw [hA]
  rfl

end OMA.S_oeis_a286343

theorem OMA.solution : type_of% @OMA.S_oeis_a286343.main :=
  OMA.S_oeis_a286343.conjecture
