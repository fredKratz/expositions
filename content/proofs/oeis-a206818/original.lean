import OMAStatements.S_oeis_a206818
open OMA.S_oeis_a206818

namespace A206818Proof

lemma prime_step (n : ℕ) : Nat.primeCounting (n + 1) ≤ Nat.primeCounting n + 1 := by
  change Nat.count Nat.Prime (n + 1 + 1) ≤ Nat.count Nat.Prime (n + 1) + 1
  rw [Nat.count_succ]
  split <;> omega

lemma f1_growth {i j : ℕ} (h : i ≤ j) :
    f1 i + ((j : ℝ) - i) ≤ f1 j := by
  have hc : (Nat.primeCounting i : ℝ) ≤ Nat.primeCounting j := by
    exact_mod_cast Nat.monotone_primeCounting h
  unfold f1
  linarith

lemma f1_strict : StrictMono f1 := by
  intro i j h
  have hg := f1_growth h.le
  have hc : (i : ℝ) < j := by exact_mod_cast h
  linarith

lemma f1_upper (n : ℕ) : f1 (n + 1) ≤ f1 n + 2 := by
  have h : (Nat.primeCounting (n + 1) : ℝ) ≤ (Nat.primeCounting n : ℝ) + 1 := by
    exact_mod_cast prime_step n
  unfold f1
  push_cast
  linarith

lemma f1_sep (n : ℕ) : f1 n + 2 ≤ f1 (n + 2) := by
  have h := f1_growth (show n ≤ n + 2 by omega)
  push_cast at h
  linarith

lemma log_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  rw [← Real.log_exp 1]
  exact (Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans_le hx)).le

lemma log_ratio_mono {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    x / Real.log x ≤ y / Real.log y := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := hx0.trans_le hxy
  have hlogx := log_three_le hx
  have hlogy := log_three_le (hx.trans hxy)
  have h := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  rw [Real.log_div hy0.ne' hx0.ne'] at h
  have hdiv : y / x - 1 = (y - x) / x := by rw [sub_div, div_self hx0.ne']
  rw [hdiv, le_div_iff₀ hx0] at h
  apply (div_le_div_iff₀ (by linarith : 0 < Real.log x) (by linarith : 0 < Real.log y)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hlogx)]

lemma log_four : Real.log 4 = 2 * Real.log 2 := by
  calc
    Real.log 4 = Real.log (2 * 2) := by norm_num
    _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num)]; ring

lemma f2_first : f2 1 < f2 2 := by
  have htwo : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have htwo0 : 0 < Real.log 2 := by linarith
  have hthree : 1 ≤ Real.log 3 := log_three_le le_rfl
  have hthree0 : 0 < Real.log 3 := by linarith
  have h34 : Real.log 3 < 2 * Real.log 2 := by
    rw [← log_four]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hlower : (3 : ℝ) / (2 * Real.log 2) < 3 / Real.log 3 := by
    apply (div_lt_div_iff₀ (by positivity) hthree0).2
    linarith
  have hhalf : (1 : ℝ) / (2 * Real.log 2) < 1 := by
    apply (div_lt_iff₀ (by positivity : 0 < 2 * Real.log 2)).2
    linarith
  have hbalance : (3 : ℝ) / (2 * Real.log 2) + 1 / (2 * Real.log 2) = 2 / Real.log 2 := by
    field_simp
    ring
  norm_num [f2]
  linarith

lemma f2_step (n : ℕ) (hn : 1 ≤ n) : f2 n < f2 (n + 1) := by
  by_cases h : n = 1
  · subst n
    exact f2_first
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hmono := log_ratio_mono (x := (n : ℝ) + 1) (y := (n : ℝ) + 1 + 1)
      (by linarith) (by linarith)
    unfold f2
    push_cast
    linarith

lemma f2_order {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : f2 i < f2 j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i from hi)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hij.le
  have hm : StrictMono (fun k : ℕ => f2 (1 + k)) := by
    apply strictMono_nat_of_lt_succ
    intro k
    simpa [Nat.add_assoc] using f2_step (1 + k) (by omega)
  simpa [Nat.add_assoc] using hm (show k < k + l by omega)

lemma f2_upper (n : ℕ) (hn : 1 ≤ n) : f2 (n + 1) ≤ f2 n + 2 := by
  let x : ℝ := (n : ℝ) + 1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 1 < x := by dsimp [x]; linarith
  have hp := Real.log_pos hx
  have hq : 1 ≤ Real.log (x + 1) := log_three_le (by dsimp [x]; linarith)
  have hpq : Real.log x ≤ Real.log (x + 1) :=
    (Real.log_lt_log (by linarith) (by linarith)).le
  have hb : x / Real.log (x + 1) ≤ x / Real.log x :=
    div_le_div_of_nonneg_left (by linarith) hp hpq
  have hc : 1 / Real.log (x + 1) ≤ 1 := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log (x + 1))).2
    linarith
  have hd : (x + 1) / Real.log (x + 1) ≤ x / Real.log x + 1 := by
    rw [add_div]
    linarith
  unfold f2
  push_cast
  change (n : ℝ) + 1 + (x + 1) / Real.log (x + 1) ≤ (n : ℝ) + x / Real.log x + 2
  linarith

lemma f2_sep (n : ℕ) (hn : 1 ≤ n) : f2 n + 2 ≤ f2 (n + 2) := by
  by_cases h : n = 1
  · subst n
    have hp : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    norm_num [f2, log_four]
    field_simp
    ring_nf
    exact le_rfl
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hmono := log_ratio_mono (x := (n : ℝ) + 1) (y := (n : ℝ) + 2 + 1)
      (by linarith) (by linarith)
    unfold f2
    push_cast
    linarith

lemma cut_finite (v : ℝ) : {x ∈ U | x ≤ v}.Finite := by
  obtain ⟨m, hm⟩ := exists_nat_gt v
  have hfin : (Set.Iio m).Finite := Set.finite_Iio m
  apply ((hfin.image f1).union (hfin.image f2)).subset
  intro x hx
  rcases hx.1 with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · have hjx : (j : ℝ) ≤ f1 j := by
      unfold f1
      linarith [Nat.cast_nonneg (α := ℝ) (Nat.primeCounting j)]
    have hjm : j < m := by exact_mod_cast ((hjx.trans hx.2).trans_lt hm)
    exact Or.inl ⟨j, hjm, rfl⟩
  · have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hl : 0 < Real.log ((j : ℝ) + 1) := Real.log_pos (by linarith)
    have hjx : (j : ℝ) ≤ f2 j := by
      unfold f2
      linarith [div_nonneg (show 0 ≤ (j : ℝ) + 1 by linarith) hl.le]
    have hjm : j < m := by exact_mod_cast ((hjx.trans hx.2).trans_lt hm)
    exact Or.inr ⟨j, hjm, rfl⟩

lemma mono_positive {f : ℕ → ℝ}
    (hf : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j → f i < f j)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : f i ≤ f j := by
  rcases eq_or_lt_of_le hij with rfl | hij
  · exact le_rfl
  · exact (hf hi hij).le

lemma pair_cover (b : ℕ → ℝ)
    (hb : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j → b i < b j)
    (hsep : ∀ i, 1 ≤ i → b i + 2 ≤ b (i + 2))
    {v w : ℝ} (hw : w ≤ v + 2) :
    ∃ x y : ℝ, ∀ j, 1 ≤ j → v < b j → b j ≤ w → b j = x ∨ b j = y := by
  classical
  by_cases h : ∃ j, 1 ≤ j ∧ v < b j ∧ b j ≤ w
  · let k := Nat.find h
    have hk : 1 ≤ k ∧ v < b k ∧ b k ≤ w := Nat.find_spec h
    refine ⟨b k, b (k + 1), ?_⟩
    intro j hj hv hwj
    have hkj : k ≤ j := Nat.find_min' h ⟨hj, hv, hwj⟩
    have hjk : j < k + 2 := by
      by_contra! hge
      have hmono : b (k + 2) ≤ b j := mono_positive hb (by omega) hge
      linarith [hsep k hk.1, hk.2.1]
    rcases (show j = k ∨ j = k + 1 by omega) with rfl | rfl <;> simp
  · exact ⟨0, 0, fun j hj hv hwj => (h ⟨j, hj, hv, hwj⟩).elim⟩

lemma rank_jump (a b : ℕ → ℝ)
    (ha : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j → a i < a j)
    (hb : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j → b i < b j)
    (hsep : ∀ i, 1 ≤ i → b i + 2 ≤ b (i + 2))
    (hU : ∀ x ∈ U, (∃ i, 1 ≤ i ∧ a i = x) ∨ (∃ i, 1 ≤ i ∧ b i = x))
    (haU : ∀ i, 1 ≤ i → a i ∈ U) (n : ℕ) (hn : 1 ≤ n)
    (hgap : a (n + 1) ≤ a n + 2) :
    (pos (a (n + 1)) : ℤ) - (pos (a n) : ℤ) = 1 ∨
    (pos (a (n + 1)) : ℤ) - (pos (a n) : ℤ) = 2 ∨
    (pos (a (n + 1)) : ℤ) - (pos (a n) : ℤ) = 3 := by
  let lo : Set ℝ := {x ∈ U | x ≤ a n}
  let hi : Set ℝ := {x ∈ U | x ≤ a (n + 1)}
  let s := hi \ lo
  have hstep : a n < a (n + 1) := ha hn (by omega)
  have hsub : lo ⊆ hi := by
    intro x hx
    exact ⟨hx.1, hx.2.trans hstep.le⟩
  have hfinite : hi.Finite := cut_finite _
  have hsfin : s.Finite := hfinite.subset Set.sdiff_subset
  have hcard : s.ncard + lo.ncard = hi.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset hsub hfinite
  have hpositive : 0 < s.ncard := (Set.ncard_pos hsfin).2
    ⟨a (n + 1), ⟨haU _ (by omega), le_rfl⟩, fun h => (not_le_of_gt hstep) h.2⟩
  obtain ⟨x, y, hxy⟩ := pair_cover b hb hsep hgap
  have hs : s ⊆ ({a (n + 1), x, y} : Set ℝ) := by
    intro z hz
    have hzlo : a n < z := lt_of_not_ge (fun h => hz.2 ⟨hz.1.1, h⟩)
    have hzhi : z ≤ a (n + 1) := hz.1.2
    rcases hU z hz.1.1 with ⟨i, hi', rfl⟩ | ⟨i, hi', rfl⟩
    · have hni : n < i := by
        by_contra! h
        exact (not_le_of_gt hzlo) (mono_positive ha hi' h)
      have hin : i ≤ n + 1 := by
        by_contra! h
        exact (not_le_of_gt (ha (by omega) h)) hzhi
      have he : i = n + 1 := by omega
      simp [he]
    · rcases hxy i hi' hzlo hzhi with h | h <;> simp [h]
  have hupper : s.ncard ≤ 3 := by
    have hA := Set.ncard_le_ncard hs (by simp)
    have hB := Set.ncard_insert_le (a (n + 1)) ({x, y} : Set ℝ)
    have hC := Set.ncard_insert_le x ({y} : Set ℝ)
    have hD : ({y} : Set ℝ).ncard = 1 := Set.ncard_singleton y
    omega
  change (hi.ncard : ℤ) - (lo.ncard : ℤ) = 1 ∨
    (hi.ncard : ℤ) - (lo.ncard : ℤ) = 2 ∨
    (hi.ncard : ℤ) - (lo.ncard : ℤ) = 3
  omega

end A206818Proof

open A206818Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a206818.main := by
  constructor
  · intro n hn
    unfold d1 p1
    exact rank_jump f1 f2 (fun {i j} _ h => f1_strict h) (fun {i j} hi h => f2_order hi h) f2_sep
      (fun _ hx => hx) (fun i hi => Or.inl ⟨i, hi, rfl⟩) n hn (f1_upper n)
  · intro n hn
    unfold d2 p2
    exact rank_jump f2 f1 (fun {i j} hi h => f2_order hi h) (fun {i j} _ h => f1_strict h)
      (fun i _ => f1_sep i)
      (fun _ hx => Or.comm.mp hx) (fun i hi => Or.inr ⟨i, hi, rfl⟩) n hn (f2_upper n hn)
