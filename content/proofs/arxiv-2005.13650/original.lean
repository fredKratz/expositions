import OMAStatements.S_arxiv_2005_13650

/-!
Short verified proof of optimal nested pool sizes (arXiv:2005.13650).
Key structural simplifications:
- Unified rational-slope interval certifier covering all binary-start and [4,4] bounds
  with 18 intervals of degree ≤ 24, exploiting the scaling-invariant total-survival
  lower bound (1 - p)^s.prod ≥ 1/4 instead of truncating long suffixes.
- General algebraic factorization 1 - x^(a*(a+1)) = (1 - x)*(∑_{i<a} x^i)*(∑_{j≤a} x^(j*a))
  eliminating manual degree-20 expansions for adjacent swaps (a ≥ 3).
- Direct replicate representation for the four optimal families without auxiliary inductives.
-/

namespace OMA.S_arxiv_2005_13650

open Filter
open scoped Topology

private theorem cost_scale (p : ℝ) (m sz : ℕ) (s : List ℕ) :
    costFrom p (m * sz) s = costFrom (1 - (1 - p) ^ m) sz s / (m : ℝ) := by
  induction s generalizing sz with
  | nil => simp [costFrom, div_mul_eq_div_div_swap]
  | cons r rest ih =>
    rw [costFrom, costFrom, mul_assoc, ih]
    simp [← pow_mul, ← Nat.mul_assoc, add_div, div_mul_eq_div_div_swap]

private theorem cost_append (p : ℝ) (sz : ℕ) (a b : List ℕ) :
    costFrom p sz (a ++ b) =
      costFrom p sz a + (costFrom p (sz * a.prod) b - 1 / ((sz * a.prod : ℕ) : ℝ)) := by
  induction a generalizing sz with
  | nil => simp [costFrom]
  | cons r rest ih => simp [costFrom, ih, Nat.mul_assoc]; ring

private theorem cost_append_single (p : ℝ) (sz : ℕ) (s : List ℕ) (r : ℕ) :
    costFrom p sz (s ++ [r]) = costFrom p sz s +
      (1 / (r : ℝ) - ((1 - p) ^ (sz * s.prod)) ^ r) / ((sz * s.prod : ℕ) : ℝ) := by
  rw [cost_append]; simp [costFrom, div_mul_eq_div_div_swap, pow_mul]; ring

private def costC {R : Type*} [Field R] (p : R) (sz : ℕ) : List ℕ → R
  | [] => 1 / (sz : R)
  | r :: rest => (1 - (1 - p) ^ (sz * r)) / (sz : R) + costC p (sz * r) rest

private def slopeC {R : Type*} [Field R] (p : R) (sz : ℕ) : List ℕ → R
  | [] => 0
  | r :: rest => (r : R) * (1 - p) ^ (sz * r - 1) + slopeC p (sz * r) rest

private theorem costC_real (p : ℝ) (sz : ℕ) (s : List ℕ) : costC p sz s = costFrom p sz s := by
  induction s generalizing sz with
  | nil => rfl
  | cons r rest ih => rw [costC, costFrom, ih]

private theorem costC_cast (p : ℚ) (sz : ℕ) (s : List ℕ) :
    ((costC p sz s : ℚ) : ℝ) = costC (p : ℝ) sz s := by
  induction s generalizing sz with
  | nil => simp [costC]
  | cons r rest ih => simp [costC, ← ih]

private theorem slopeC_cast (p : ℚ) (sz : ℕ) (s : List ℕ) :
    ((slopeC p sz s : ℚ) : ℝ) = slopeC (p : ℝ) sz s := by
  induction s generalizing sz with
  | nil => simp [slopeC]
  | cons r rest ih => simp [slopeC, ← ih]

private theorem hasDeriv_costC (p : ℝ) (sz : ℕ) (s : List ℕ) (hsz : 0 < sz)
    (hs : ∀ r ∈ s, 0 < r) : HasDerivAt (fun x : ℝ => costC x sz s) (slopeC p sz s) p := by
  induction s generalizing sz with
  | nil => simpa [costC, slopeC] using hasDerivAt_const p (1 / (sz : ℝ))
  | cons r rest ih =>
    have hr := hs r (by simp)
    have h1 : HasDerivAt (fun x : ℝ => (1 - (1 - x) ^ (sz * r)) / (sz : ℝ))
        ((r : ℝ) * (1 - p) ^ (sz * r - 1)) p := by
      have hc := (HasDerivAt.const_sub 1 (((HasDerivAt.const_sub 1 (hasDerivAt_id p)).pow (sz * r)))).div_const (sz : ℝ)
      exact hc.congr_deriv (by
        have hsz' : (sz : ℝ) ≠ 0 := by positivity
        simp only [id_eq, mul_neg, mul_one, neg_neg, Nat.cast_mul]; field_simp)
    exact h1.add (ih (sz * r) (Nat.mul_pos hsz hr) fun x hx => hs x (List.mem_cons_of_mem _ hx))

private theorem slopeC_anti (l u : ℝ) (hlu : l ≤ u) (hu : u ≤ 1) (sz : ℕ) (s : List ℕ) :
    slopeC u sz s ≤ slopeC l sz s := by
  induction s generalizing sz with
  | nil => simp [slopeC]
  | cons r rest ih =>
    exact add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) (Nat.cast_nonneg r))
      (ih (sz * r))

private def cellPass (z l u : ℚ) (b t : List ℕ) : Bool :=
  decide (0 ≤ costC l 1 b - costC l 1 t - z * l ^ 2 +
    min 0 (slopeC u 1 b - slopeC l 1 t - 2 * z * u) * (u - l))

private theorem cost_gap_cell (z l u : ℚ) (hz : 0 ≤ z) (b t : List ℕ)
    (hb : ∀ r ∈ b, 0 < r) (ht : ∀ r ∈ t, 0 < r) (hpass : cellPass z l u b t = true)
    (p : ℝ) (hl : (l : ℝ) ≤ p) (hu : p ≤ (u : ℝ)) (hu₁ : (u : ℝ) ≤ 1) :
    (z : ℝ) * p ^ 2 ≤ costFrom p 1 b - costFrom p 1 t := by
  let m : ℝ := min 0 (slopeC (u : ℝ) 1 b - slopeC (l : ℝ) 1 t - 2 * (z : ℝ) * (u : ℝ))
  let f : ℝ → ℝ := fun x => costC x 1 b - costC x 1 t - (z : ℝ) * x ^ 2
  have hf (x : ℝ) : HasDerivAt f (slopeC x 1 b - slopeC x 1 t - 2 * (z : ℝ) * x) x := by
    have hp2 : HasDerivAt (fun y : ℝ => (z : ℝ) * y ^ 2) (2 * (z : ℝ) * x) x :=
      ((hasDerivAt_pow 2 x).const_mul (z : ℝ)).congr_deriv (by ring)
    exact ((hasDeriv_costC x 1 b Nat.one_pos hb).sub (hasDeriv_costC x 1 t Nat.one_pos ht)).sub hp2
  have hderiv (x : ℝ) (hx : x ∈ interior (Set.Icc (l : ℝ) (u : ℝ))) : m ≤ deriv f x := by
    have hr := interior_subset hx
    rw [(hf x).deriv]
    refine (min_le_right _ _).trans ?_
    have := slopeC_anti x u hr.2 hu₁ 1 b
    have := slopeC_anti l x hr.1 (hr.2.trans hu₁) 1 t
    have hz' : 0 ≤ (z : ℝ) := by exact_mod_cast hz
    nlinarith [hr.2]
  have hdiff : Differentiable ℝ f := fun x => (hf x).differentiableAt
  have hstep := (convex_Icc (l : ℝ) (u : ℝ)).mul_sub_le_image_sub_of_le_deriv
    hdiff.continuous.continuousOn hdiff.differentiableOn hderiv l ⟨le_rfl, hl.trans hu⟩ p ⟨hl, hu⟩ hl
  have hmul : m * ((u : ℝ) - l) ≤ m * (p - l) :=
    mul_le_mul_of_nonpos_left (by linarith) (min_le_left _ _)
  have hbase : 0 ≤ f l + m * ((u : ℝ) - l) := by
    dsimp [f, m]
    rw [← costC_cast, ← costC_cast, ← slopeC_cast, ← slopeC_cast]
    exact_mod_cast of_decide_eq_true hpass
  rw [← costC_real, ← costC_real]; dsimp [f] at hstep hbase; linarith only [hstep, hbase, hmul]

private def pt (i : ℕ) : ℚ := (i : ℚ) / 1000

private def chk (z : ℚ) (B T : List (List ℕ)) : ℕ → List ℕ → Bool
  | _, [] => true
  | s, e :: r => decide (e ≤ 1000) &&
      B.all (fun b => T.any (cellPass z (pt s) (pt e) b)) && chk z B T e r

private theorem chk_cover (z : ℚ) (hz : 0 ≤ z) (B T : List (List ℕ))
    (hB : ∀ b ∈ B, ∀ r ∈ b, 0 < r) (hT : ∀ t ∈ T, ∀ r ∈ t, 0 < r)
    (s : ℕ) (es : List ℕ) (hne : es ≠ []) (hc : chk z B T s es = true)
    (p : ℝ) (hp : (pt s : ℝ) ≤ p) (hp' : p ≤ (pt (es.foldl (fun _ n => n) s) : ℝ))
    (b : List ℕ) (hb : b ∈ B) :
    ∃ t ∈ T, (z : ℝ) * p ^ 2 ≤ costFrom p 1 b - costFrom p 1 t := by
  induction es generalizing s with
  | nil => exact absurd rfl hne
  | cons e r ih =>
    simp only [chk, Bool.and_eq_true] at hc
    by_cases h : p ≤ (pt e : ℝ)
    · obtain ⟨t, ht, hpass⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc.1.2 b hb)
      have he : (pt e : ℝ) ≤ 1 := by
        have : (e : ℝ) ≤ 1000 := by exact_mod_cast of_decide_eq_true hc.1.1
        simp [pt]; linarith
      exact ⟨t, ht, cost_gap_cell z _ _ hz b t (hB b hb) (hT t ht) hpass p hp h he⟩
    · cases r with
      | nil => exact absurd hp' h
      | cons e' r' => exact ih e (List.cons_ne_nil _ _) hc.2 (le_of_lt (lt_of_not_ge h)) hp'

private theorem certs_ok :
    chk (2 / 7) [[2], [2, 4]] [[3, 3]] 0 [21, 30] = true ∧
    chk (2 / 7) [[2], [2, 3], [2, 4], [2, 3, 3], [2, 3, 4]] [[3, 3], [3, 4], [3, 3, 3]]
      30 [33, 35, 37, 38, 51, 73, 89, 90] = true ∧
    chk (1 / 100) [[2], [2, 3], [2, 4]] [[3], [4], [3, 3]] 90 [105, 167, 252, 310] = true ∧
    chk (1 / 100) [[4, 4]] [[3, 3, 3]] 0 [13, 24, 34, 40] = true := by
  decide +kernel

private noncomputable def crit : ℝ := (3 : ℝ) ^ (-(1 / 3 : ℝ))

private theorem crit_cube : crit ^ (3 : ℕ) = 1 / 3 := by
  rw [crit, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]; norm_num [Real.rpow_neg_one]

private theorem crit_bounds : (69 : ℝ) / 100 < crit ∧ crit < 7 / 10 := by
  have hc : 0 ≤ crit := by unfold crit; positivity
  refine ⟨(pow_lt_pow_iff_left₀ (by norm_num) hc (by decide : 3 ≠ 0)).mp (by rw [crit_cube]; norm_num),
    (pow_lt_pow_iff_left₀ hc (by norm_num) (by decide : 3 ≠ 0)).mp (by rw [crit_cube]; norm_num)⟩

private theorem threshold_lt : threshold < 31 / 100 := by
  have := crit_bounds.1; unfold threshold crit at *; linarith

private theorem pow_le_inv_of_cube (q : ℝ) (hq : 0 ≤ q) (hq₃ : q ^ 3 ≤ 1 / 3)
    (n : ℕ) (hn : 2 ≤ n) : q ^ n ≤ 1 / (n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 4
    · interval_cases n
      · exact (pow_le_pow_iff_left₀ (pow_nonneg hq 2) (by norm_num) (by decide : 3 ≠ 0)).mp
          (by rw [← pow_mul, show 2 * 3 = 3 * 2 by decide, pow_mul]
              exact (pow_le_pow_left₀ (pow_nonneg hq 3) hq₃ 2).trans (by norm_num))
      · simpa using hq₃
      · exact (pow_le_pow_iff_left₀ (pow_nonneg hq 4) (by norm_num) (by decide : 3 ≠ 0)).mp
          (by rw [← pow_mul, show 4 * 3 = 3 * 4 by decide, pow_mul]
              exact (pow_le_pow_left₀ (pow_nonneg hq 3) hq₃ 4).trans (by norm_num))
    · have hm : 2 ≤ n - 3 := by omega
      have h1 : q ^ n = q ^ (n - 3) * q ^ 3 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have h2 := mul_le_mul (ih (n - 3) (by omega) hm) hq₃ (pow_nonneg hq 3) (by positivity)
      have h3 : (1 / ((n - 3 : ℕ) : ℝ)) * (1 / 3) ≤ 1 / (n : ℝ) := by
        rw [one_div_mul_one_div]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : ((n - 3 : ℕ) : ℝ) + 3 = n := by exact_mod_cast Nat.sub_add_cancel (by omega)
        have : (5 : ℝ) ≤ n := by exact_mod_cast (show 5 ≤ n by omega)
        linarith
      linarith [h1, h2, h3]

private theorem no_pool_optimal : ∀ p : ℝ, threshold ≤ p → p ≤ 1 → Optimal p [] := by
  intro p hl hu
  have hq₀ : 0 ≤ 1 - p := by linarith
  have hq : 1 - p ≤ crit := by unfold threshold crit at *; linarith
  have hcube : (1 - p) ^ 3 ≤ 1 / 3 := by rw [← crit_cube]; exact pow_le_pow_left₀ hq₀ hq 3
  have hq₁ : 1 - p ≤ 1 := by linarith [crit_bounds.2]
  refine ⟨by simp, fun s hs => ?_⟩
  suffices ∀ sz : ℕ, 1 ≤ sz → 1 / (sz : ℝ) ≤ costFrom p sz s from this 1 le_rfl
  induction s with
  | nil => intro sz _; rfl
  | cons r rest ih =>
    intro sz hsz
    have hr := hs r (by simp)
    have hpow : (1 - p) ^ (sz * r) ≤ 1 / (r : ℝ) :=
      (pow_le_pow_of_le_one hq₀ hq₁ (Nat.le_mul_of_pos_left r hsz)).trans
        (pow_le_inv_of_cube _ hq₀ hcube r hr)
    have hdiv := div_le_div_of_nonneg_right (show 1 ≤ (1 - (1 - p) ^ (sz * r)) + 1 / (r : ℝ) by linarith)
      (Nat.cast_nonneg (α := ℝ) sz)
    rw [add_div, ← div_mul_eq_div_div_swap, ← Nat.cast_mul] at hdiv
    exact hdiv.trans (add_le_add_right (ih (fun j hj => hs j (List.mem_cons_of_mem _ hj)) (sz * r) (by nlinarith)) _)

private theorem len_le_prod (s : List ℕ) (hs : ∀ r ∈ s, 2 ≤ r) : s.length + 1 ≤ s.prod := by
  induction s with
  | nil => decide
  | cons r rest ih =>
    have := hs r (by simp); have := ih fun t ht => hs t (List.mem_cons_of_mem _ ht)
    simp only [List.length_cons, List.prod_cons]; nlinarith

private theorem exists_optimal_strategy (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ s : List ℕ, Optimal p s := by
  have hlim : Tendsto (fun m : ℕ => (m : ℝ) * Real.exp (-p * m)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.rpow_one, neg_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 p hp).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds zero_lt_one))
  let cap := max n₀ 1
  have hpow (m : ℕ) (hm : cap ≤ m) : (m : ℝ) * (1 - p) ^ m ≤ 1 := by
    have hb := pow_le_pow_left₀ (sub_nonneg.mpr hp') (show 1 - p ≤ Real.exp (-p) by linarith [Real.add_one_le_exp (-p)]) m
    rw [← Real.exp_nat_mul, mul_comm (m : ℝ)] at hb
    exact (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m)).trans (hn₀ m ((le_max_left _ _).trans hm)).le
  have hover : ∀ (s : List ℕ) (sz : ℕ), 1 ≤ sz → (∀ r ∈ s, 2 ≤ r) →
      (∀ r, s.head? = some r → cap ≤ sz * r) → 1 / (sz : ℝ) ≤ costFrom p sz s := by
    intro s; induction s with
    | nil => intro sz _ _ _; rfl
    | cons r rest ih =>
      intro sz hsz hs hf
      have hr := hs r (by simp); have hcap := hf r rfl
      have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
      have hpr : (0 : ℝ) < ((sz * r : ℕ) : ℝ) := by exact_mod_cast (show 0 < sz * r by nlinarith)
      have hbd : (1 - p) ^ (sz * r) ≤ 1 / (r : ℝ) :=
        ((le_div_iff₀ hpr).2 (by simpa [mul_comm] using hpow (sz * r) hcap)).trans
          (one_div_le_one_div_of_le hr' (by exact_mod_cast Nat.le_mul_of_pos_left r hsz))
      have hdiv := div_le_div_of_nonneg_right (show 1 ≤ (1 - (1 - p) ^ (sz * r)) + 1 / (r : ℝ) by linarith)
        (Nat.cast_nonneg (α := ℝ) sz)
      rw [add_div, ← div_mul_eq_div_div_swap, ← Nat.cast_mul] at hdiv
      refine hdiv.trans (add_le_add_right (ih (sz * r) (by nlinarith) (fun x hx => hs x (List.mem_cons_of_mem _ hx)) ?_) _)
      intro t ht; cases rest with
      | nil => simp at ht
      | cons x xs =>
        obtain rfl : x = t := Option.some.inj ht
        have := hs x (by simp)
        exact hcap.trans (Nat.le_mul_of_pos_right _ (by omega))
  have htrunc : ∀ (s : List ℕ) (sz : ℕ), 1 ≤ sz → sz ≤ cap → (∀ r ∈ s, 2 ≤ r) →
      ∃ t, (∀ r ∈ t, 2 ≤ r) ∧ sz * t.prod ≤ cap ∧ costFrom p sz t ≤ costFrom p sz s := by
    intro s; induction s with
    | nil => intro sz _ hc _; exact ⟨[], by simp, by simpa, le_rfl⟩
    | cons r rest ih =>
      intro sz hsz hc hs
      by_cases hle : sz * r ≤ cap
      · have hr := hs r (by simp)
        obtain ⟨t, ht, htcap, hcost⟩ := ih (sz * r) (by nlinarith) hle (fun x hx => hs x (List.mem_cons_of_mem _ hx))
        exact ⟨r :: t, fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hr) (ht x),
          by simpa [Nat.mul_assoc] using htcap, by simpa [costFrom] using add_le_add_left hcost ((1 - (1 - p) ^ (sz * r)) / (sz : ℝ))⟩
      · exact ⟨[], by simp, by simpa, hover (r :: rest) sz hsz hs fun t ht => by
          obtain rfl := Option.some.inj ht; omega⟩
  let S := {s : List ℕ | (∀ r ∈ s, 2 ≤ r) ∧ s.prod ≤ cap}
  have hfin : S.Finite := by
    refine ((List.finite_length_le (Fin (cap + 1)) cap).image (List.map Fin.val)).subset fun s hs => ?_
    have hfac : ∀ xs : List ℕ, (∀ r ∈ xs, 2 ≤ r) → ∀ a ∈ xs, a ≤ xs.prod := by
      intro xs; induction xs with
      | nil => simp
      | cons b rest ih =>
        intro hx a ha; rw [List.prod_cons]
        have hb := hx b (by simp); have hrest := fun r hr => hx r (List.mem_cons_of_mem _ hr)
        rcases List.mem_cons.mp ha with rfl | h
        · have := len_le_prod rest hrest; nlinarith
        · have := ih hrest a h; nlinarith
    refine ⟨s.attach.map fun r => ⟨r.val, Nat.lt_succ_of_le ((hfac s hs.1 r.val r.2).trans hs.2)⟩,
      by simpa using (Nat.le_succ _).trans ((len_le_prod s hs.1).trans hs.2), by simp [List.map_map]⟩
  obtain ⟨s, hs, hm⟩ := Set.exists_min_image S (costFrom p 1) hfin ⟨[], by simp [S, cap]⟩
  refine ⟨s, hs.1, fun t ht => ?_⟩
  obtain ⟨u, hu, hu', huv⟩ := htrunc t 1 le_rfl (le_max_right _ _) ht
  exact (hm u ⟨hu, by simpa using hu'⟩).trans huv

private theorem fourth_pow_lt (r : ℕ) (hr : 5 ≤ r) : (r : ℝ) ^ 4 < (4 : ℝ) ^ r := by
  exact_mod_cast (show r ^ 4 < 4 ^ r by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
    induction k with
    | zero => decide
    | succ k ih =>
      have hk := ih (by omega)
      set n := 5 + k
      have hn : 5 ≤ n := by omega
      have h2 : 5 * n ≤ n ^ 2 := by nlinarith
      have h3 : 5 * n ^ 2 ≤ n ^ 3 := by nlinarith
      have h4 : (n + 1) ^ 4 < 4 * n ^ 4 := by nlinarith
      rw [← Nat.add_assoc]; change (n + 1) ^ 4 < 4 ^ (n + 1); rw [pow_succ 4 n]; linarith)

private theorem large_last_gap (x : ℝ) (hx : 0 ≤ x) (r : ℕ) (hr : 5 ≤ r)
    (hl : 1 / (r : ℝ) ≤ x ^ r) (hu : (x ^ r) ^ 3 ≤ 1 / 3) :
    1 / (4 : ℝ) - x ^ 4 < 1 / (r : ℝ) - x ^ r := by
  let a : ℝ := 4 / (r : ℝ); let c : ℝ := 7 / 10; let z := x ^ r
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have ha : 0 < a := by positivity
  have hac : a ≤ 4 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hr)
  have ha₁ : a < 1 := by linarith
  have hc : 0 < c := by norm_num [c]
  have hz : z ≤ c := (pow_le_pow_iff_left₀ (pow_nonneg hx _) hc.le (by decide : 3 ≠ 0)).mp (hu.trans (by norm_num [c]))
  have hl₀ : 0 < 1 / (r : ℝ) := by positivity
  have hlow : 1 / (4 : ℝ) < (1 / (r : ℝ)) ^ a := by
    refine lt_of_pow_lt_pow_left₀ r (Real.rpow_nonneg hl₀.le a) ?_
    rw [← Real.rpow_mul_natCast hl₀.le, show a * (r : ℝ) = 4 by dsimp [a]; field_simp,
      Real.rpow_ofNat, one_div_pow, one_div_pow]
    exact one_div_lt_one_div_of_lt (by positivity) (fourth_pow_lt r hr)
  have hup : c + 1 / 20 < c ^ (4 / 5 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 5 (Real.rpow_nonneg hc.le _) ?_
    rw [← Real.rpow_mul_natCast hc.le]; norm_num [c, Real.rpow_ofNat]
  have hsec := (convexOn_rpow_left hc).secant_mono (Set.mem_univ (1 : ℝ)) (Set.mem_univ a)
    (Set.mem_univ (4 / 5 : ℝ)) ha₁.ne (by norm_num) hac
  simp only [Real.rpow_one] at hsec
  rw [← neg_sub 1 a, ← neg_sub 1 (4 / 5 : ℝ), div_neg, div_neg, neg_le_neg_iff] at hsec
  have hsmall : (1 : ℝ) / 4 < (c ^ (4 / 5 : ℝ) - c) / (1 - 4 / 5) :=
    (lt_div_iff₀ (by norm_num)).mpr (by linarith)
  have hcgap := (lt_div_iff₀ (sub_pos.mpr ha₁)).mp (hsmall.trans_le hsec)
  rw [show (1 : ℝ) / 4 * (1 - a) = 1 / 4 - 1 / (r : ℝ) by dsimp [a]; ring] at hcgap
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ a - t) :=
    (Real.concaveOn_rpow ha.le ha₁.le).sub (convexOn_id (convex_Ici 0))
  have hfin := (lt_min (by linarith) hcgap).trans_le (hconc.min_le_of_mem_Icc hl₀.le hc.le ⟨hl, hz⟩)
  have hx' : z ^ a = x ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast_mul hx, show (r : ℝ) * a = 4 by dsimp [a]; field_simp, Real.rpow_ofNat]
  change 1 / (4 : ℝ) - 1 / (r : ℝ) < z ^ a - z at hfin
  rw [hx'] at hfin; linarith

private theorem valid_app {s t : List ℕ} (hs : ∀ r ∈ s, 2 ≤ r) (ht : ∀ r ∈ t, 2 ≤ r) :
    ∀ r ∈ s ++ t, 2 ≤ r := fun r hr => (List.mem_append.mp hr).elim (hs r) (ht r)

private theorem optimal_last_multiplier (p : ℝ) (hp : p ≤ 1) (s : List ℕ) (r : ℕ)
    (h : Optimal p (s ++ [r])) : r = 3 ∨ r = 4 := by
  have hs : ∀ v ∈ s, 2 ≤ v := fun v hv => h.1 v (List.mem_append_left _ hv)
  have hr := h.1 r (List.mem_append_right _ (by simp))
  have hm : (0 : ℝ) < s.prod := by exact_mod_cast (show 0 < s.prod by have := len_le_prod s hs; omega)
  let x := (1 - p) ^ s.prod
  have hx : 0 ≤ x := pow_nonneg (sub_nonneg.mpr hp) _
  by_contra he
  by_cases hr2 : r = 2
  · subst r
    have hle := h.2 (s ++ [3]) (valid_app hs (by decide))
    rw [cost_append_single, cost_append_single] at hle
    have hlt := div_lt_div_of_pos_right (show 1 / (3 : ℝ) - x ^ 3 < 1 / 2 - x ^ 2 by
      nlinarith [mul_nonneg (sq_nonneg (x - 2 / 3)) (show 0 ≤ x + 1 / 3 by linarith)]) hm
    simp only [Nat.one_mul, Nat.cast_ofNat] at hle; linarith only [hle, hlt]
  · have hr₅ : 5 ≤ r := by omega
    have hdel := h.2 s hs; rw [cost_append_single, Nat.one_mul] at hdel
    have hl : 1 / (r : ℝ) ≤ x ^ r := sub_nonpos.mp (by
      simpa using (div_le_iff₀ hm).mp (show (1 / (r : ℝ) - x ^ r) / s.prod ≤ 0 by dsimp [x]; linarith only [hdel]))
    have happ := h.2 ((s ++ [r]) ++ [3]) (valid_app h.1 (by decide))
    rw [cost_append_single p 1 (s ++ [r]) 3, Nat.one_mul] at happ
    have hm' : (0 : ℝ) < (s ++ [r]).prod := by
      exact_mod_cast (show 0 < (s ++ [r]).prod by have := len_le_prod _ h.1; omega)
    have hu : (x ^ r) ^ 3 ≤ 1 / 3 := by
      have hnum := (le_div_iff₀ hm').mp (show 0 ≤ (1 / (3 : ℝ) - ((1 - p) ^ (s ++ [r]).prod) ^ (3 : ℕ)) / (s ++ [r]).prod by linarith only [happ])
      rw [zero_mul] at hnum
      simpa [pow_mul, x] using sub_nonneg.mp hnum
    have hnew := h.2 (s ++ [4]) (valid_app hs (by decide))
    rw [cost_append_single, cost_append_single, Nat.one_mul] at hnew
    have hlt := div_lt_div_of_pos_right (large_last_gap x hx r hr₅ hl hu) hm
    dsimp [x] at hlt; linarith only [hnew, hlt]

private theorem optimal_total_survival (p : ℝ) (s : List ℕ) (he : s ≠ []) (hp : p ≤ 1)
    (h : Optimal p s) : 1 / 4 ≤ (1 - p) ^ s.prod := by
  obtain ⟨t, r, rfl⟩ : ∃ t r, s = t ++ [r] := ⟨s.dropLast, s.getLast he, (List.dropLast_concat_getLast he).symm⟩
  have ht : ∀ v ∈ t, 2 ≤ v := fun v hv => h.1 v (List.mem_append_left _ hv)
  have hm : (0 : ℝ) < t.prod := by exact_mod_cast (show 0 < t.prod by have := len_le_prod t ht; omega)
  have hraw := h.2 t ht; rw [cost_append_single, Nat.one_mul] at hraw
  have hpow : 1 / (r : ℝ) ≤ ((1 - p) ^ t.prod) ^ r := sub_nonpos.mp (by
    simpa using (div_le_iff₀ hm).1 (show (1 / (r : ℝ) - ((1 - p) ^ t.prod) ^ r) / t.prod ≤ 0 by linarith))
  have hb : (1 : ℝ) / 4 ≤ 1 / (r : ℝ) := by rcases optimal_last_multiplier p hp t r h with rfl | rfl <;> norm_num
  simpa [pow_mul] using hb.trans hpow

private theorem adj_root_gap (a : ℕ) (ha : a = 2 ∨ a = 3 ∨ a = 4)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) (hz : 1 / 4 ≤ x ^ (a * (a + 1))) :
    1 - x ^ (a * (a + 1)) < ((a * (a + 1) : ℕ) : ℝ) * (x ^ a - x ^ (a + 1)) := by
  rcases ha with rfl | ha3
  · have hl : (79 : ℝ) / 100 ≤ x :=
      (pow_le_pow_iff_left₀ (by positivity) hx (by decide : 6 ≠ 0)).mp ((by norm_num : (79 / 100 : ℝ) ^ (6 : ℕ) ≤ 1 / 4).trans hz)
    have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 79 / 100) hl 2
    have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 79 / 100) hl 3
    have h4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 79 / 100) hl 4
    norm_num at h2 h3 h4
    have hp := mul_pos (pow_pos (sub_pos.mpr hx') 2) (show 0 < -1 - 2 * x + 3 * x ^ 2 + 2 * x ^ 3 + x ^ 4 by linarith)
    change 1 - x ^ 6 < 6 * (x ^ 2 - x ^ 3)
    linarith only [show (1 - x) ^ 2 * (-1 - 2 * x + 3 * x ^ 2 + 2 * x ^ 3 + x ^ 4) = 6 * (x ^ 2 - x ^ 3) - (1 - x ^ 6) by ring, hp]
  · have ha3' : 3 ≤ a := by rcases ha3 with rfl | rfl <;> decide
    let u := x ^ a
    have hu₀ : 0 ≤ u := pow_nonneg hx a
    have hu₁ : u < 1 := by simpa using pow_lt_pow_left₀ hx' hx (by omega : a ≠ 0)
    have hge : (1 : ℝ) / 2 ≤ u := by
      have : u ^ (a + 1) ≥ 1 / 4 := by simpa [u, pow_mul] using hz
      have h5 : (1 / 2 : ℝ) ^ (a + 1) ≤ (1 / 2 : ℝ) ^ 4 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      exact (pow_le_pow_iff_left₀ (by norm_num) hu₀ (by omega : a + 1 ≠ 0)).mp
        (h5.trans (by linarith [show (1 / 2 : ℝ) ^ 4 ≤ 1 / 4 by norm_num]))
    have h1 : (∑ i ∈ Finset.range a, x ^ i) < (a : ℝ) := by
      have hlt : ∑ i ∈ Finset.range a, x ^ i < ∑ _i ∈ Finset.range a, (1 : ℝ) :=
        Finset.sum_lt_sum (fun i _ => pow_le_one₀ hx hx'.le) ⟨1, Finset.mem_range.mpr (by omega), by simpa⟩
      simpa using hlt
    have h2 : (∑ j ∈ Finset.range (a + 1), u ^ j) ≤ ((a + 1 : ℕ) : ℝ) * u := by
      have hsplit : ∑ j ∈ Finset.range (a + 1), u ^ j =
          (1 + u + u ^ 2 + u ^ 3) + ∑ j ∈ Finset.Ico 4 (a + 1), u ^ j := by
        rw [← Finset.sum_range_add_sum_Ico _ (show 4 ≤ a + 1 by omega)]
        simp [Finset.sum_range_succ]
      have hhead : 1 + u + u ^ 2 + u ^ 3 ≤ 4 * u := by
        have := mul_nonneg (sub_nonneg.mpr hu₁.le) (show 0 ≤ 2 * u + u ^ 2 - 1 by nlinarith)
        nlinarith
      have htail : ∑ j ∈ Finset.Ico 4 (a + 1), u ^ j ≤ ((a + 1 - 4 : ℕ) : ℝ) * u := by
        have := Finset.sum_le_sum fun j (hj : j ∈ Finset.Ico 4 (a + 1)) =>
          (pow_le_pow_of_le_one hu₀ hu₁.le (show 1 ≤ j by simp only [Finset.mem_Ico] at hj; omega)).trans_eq (pow_one u)
        simpa [Nat.card_Ico] using this
      have hcast : (4 : ℝ) + ((a + 1 - 4 : ℕ) : ℝ) = ((a + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 4 + (a + 1 - 4) = a + 1 by omega)
      nlinarith
    have hfac : 1 - x ^ (a * (a + 1)) = (1 - x) * (∑ i ∈ Finset.range a, x ^ i) * (∑ j ∈ Finset.range (a + 1), u ^ j) := by
      calc 1 - x ^ (a * (a + 1)) = -(u ^ (a + 1) - 1) := by dsimp [u]; rw [← pow_mul]; ring
        _ = -((∑ j ∈ Finset.range (a + 1), u ^ j) * (u - 1)) := by rw [geom_sum_mul]
        _ = -((∑ j ∈ Finset.range (a + 1), u ^ j) * ((∑ i ∈ Finset.range a, x ^ i) * (x - 1))) := by
              rw [show u - 1 = x ^ a - 1 from rfl, ← geom_sum_mul]
        _ = _ := by ring
    have hsum_pos : 0 < ∑ j ∈ Finset.range (a + 1), u ^ j := by
      have : 0 < u ^ 0 := by simp
      exact this.trans_le (Finset.single_le_sum (fun j _ => pow_nonneg hu₀ j) (Finset.mem_range.mpr (by omega)))
    have hprod : (∑ i ∈ Finset.range a, x ^ i) * (∑ j ∈ Finset.range (a + 1), u ^ j) <
        ((a * (a + 1) : ℕ) : ℝ) * u := by
      calc _ < (a : ℝ) * (∑ j ∈ Finset.range (a + 1), u ^ j) := mul_lt_mul_of_pos_right h1 hsum_pos
        _ ≤ (a : ℝ) * (((a + 1 : ℕ) : ℝ) * u) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg a)
        _ = ((a * (a + 1) : ℕ) : ℝ) * u := by push_cast; ring
    have hmul := mul_lt_mul_of_pos_left hprod (sub_pos.mpr hx')
    have hrhs : (1 - x) * (((a * (a + 1) : ℕ) : ℝ) * u) = ((a * (a + 1) : ℕ) : ℝ) * (x ^ a - x ^ (a + 1)) := by
      dsimp [u]; ring
    rw [hfac]; linarith only [hmul, hrhs]

private theorem exp_swap_gap (z : ℝ) (hz : 1 / 4 ≤ z) (hz' : z < 1)
    (a b : ℕ) (ha : a = 2 ∨ a = 3 ∨ a = 4) (hab : a < b) :
    (1 - z) * (1 / (a : ℝ) - 1 / (b : ℝ)) < z ^ (1 / (b : ℝ)) - z ^ (1 / (a : ℝ)) := by
  have ha₀ : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by rcases ha with rfl | rfl | rfl <;> decide)
  have hz₀ : 0 < z := by linarith
  let n := a * (a + 1); let x := z ^ (1 / (n : ℝ))
  have hn : (n : ℝ) = (a : ℝ) * ((a : ℝ) + 1) := by simp [n]
  have hn₀ : (0 : ℝ) < n := by rw [hn]; positivity
  have hpow (k : ℕ) : x ^ k = z ^ ((k : ℝ) / n) := by
    dsimp [x]; rw [← Real.rpow_mul_natCast hz₀.le, one_div_mul_eq_div]
  have hxn : x ^ n = z := by rw [hpow, div_self hn₀.ne', Real.rpow_one]
  have hroot := adj_root_gap a ha x (Real.rpow_nonneg hz₀.le _)
    (by simpa only [Real.one_rpow] using Real.rpow_lt_rpow hz₀.le hz' (show 0 < 1 / (n : ℝ) by positivity))
    (by change 1 / 4 ≤ x ^ n; rwa [hxn])
  change 1 - x ^ n < (n : ℝ) * (x ^ a - x ^ (a + 1)) at hroot
  rw [hxn, hpow a, hpow (a + 1),
    show (a : ℝ) / n = 1 / ((a : ℝ) + 1) by rw [hn]; field_simp,
    show ((a + 1 : ℕ) : ℝ) / n = 1 / (a : ℝ) by rw [hn, Nat.cast_add, Nat.cast_one]; field_simp] at hroot
  let u := 1 / (a : ℝ); let v := 1 / ((a : ℝ) + 1); let w := 1 / (b : ℝ)
  have hwu : w ≤ v := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show a + 1 ≤ b by omega))
  have hvu : v < u := one_div_lt_one_div_of_lt ha₀ (by linarith)
  have hsec := (convexOn_rpow_left hz₀).secant_mono (Set.mem_univ u) (Set.mem_univ w) (Set.mem_univ v)
    (hwu.trans_lt hvu).ne hvu.ne hwu
  change (z ^ w - z ^ u) / (w - u) ≤ (z ^ v - z ^ u) / (v - u) at hsec
  rw [← neg_sub u w, ← neg_sub u v, div_neg, div_neg, neg_le_neg_iff] at hsec
  have hadj : 1 - z < (z ^ v - z ^ u) / (u - v) := by
    rw [lt_div_iff₀ (sub_pos.mpr hvu), show u - v = 1 / (n : ℝ) by dsimp [u, v]; rw [hn]; field_simp; ring,
      mul_one_div, div_lt_iff₀ hn₀]
    linarith [hroot]
  exact (lt_div_iff₀ (sub_pos.mpr (hwu.trans_lt hvu))).mp (hadj.trans_le hsec)

private theorem optimal_sorted (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (s : List ℕ) (h : Optimal p s) :
    s.Pairwise (· ≤ ·) ∧ ∀ r ∈ s, r ≤ 4 := by
  have hadj : ∀ pre tail b a, a ≤ 4 → Optimal p (pre ++ b :: a :: tail) → b ≤ a := by
    intro pre tail b a ha hopt
    by_contra! hab
    have hcases : a = 2 ∨ a = 3 ∨ a = 4 := by have := hopt.1 a (by simp); omega
    have hpre : 0 < pre.prod := by have := len_le_prod pre fun v hv => hopt.1 v (List.mem_append_left _ hv); omega
    have htail : 1 ≤ tail.prod := by have := len_le_prod tail fun v hv => hopt.1 v (by simp [hv]); omega
    have hpow := optimal_total_survival p _ (by simp) hp' hopt
    have hbd : 1 / 4 ≤ (1 - p) ^ (pre.prod * a * b) :=
      hpow.trans (pow_le_pow_of_le_one (sub_nonneg.mpr hp') (by linarith) (by
        simp only [List.prod_append, List.prod_cons]
        rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_right_comm pre.prod b a]
        simpa using Nat.mul_le_mul_left (pre.prod * a * b) htail))
    let x := (1 - p) ^ pre.prod; let z := x ^ (a * b)
    have hx : 0 ≤ x := pow_nonneg (sub_nonneg.mpr hp') _
    have hzEq : (1 - p) ^ (pre.prod * a * b) = z := by dsimp [z, x]; rw [Nat.mul_assoc, pow_mul]
    have ha₀ : 0 < a := by rcases hcases with rfl | rfl | rfl <;> decide
    have hz' : z < 1 := by
      rw [← hzEq]; simpa using pow_lt_pow_left₀ (by linarith : 1 - p < 1) (sub_nonneg.mpr hp')
        (Nat.mul_pos (Nat.mul_pos hpre ha₀) (by omega)).ne'
    have hgap := exp_swap_gap z (hzEq ▸ hbd) hz' a b hcases hab
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha₀
    have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    rw [show z ^ (1 / (b : ℝ)) = x ^ a by dsimp [z]; rw [← Real.rpow_natCast_mul hx, Nat.cast_mul, show (a : ℝ) * b * (1 / b) = a by field_simp, Real.rpow_natCast],
        show z ^ (1 / (a : ℝ)) = x ^ b by dsimp [z]; rw [← Real.rpow_natCast_mul hx, Nat.cast_mul, show (a : ℝ) * b * (1 / a) = b by field_simp, Real.rpow_natCast]] at hgap
    have hswap : costFrom p pre.prod (a :: b :: tail) < costFrom p pre.prod (b :: a :: tail) := by
      have hsz₀ : (0 : ℝ) < pre.prod := by exact_mod_cast hpre
      have hid : (pre.prod : ℝ) * (costFrom p pre.prod (b :: a :: tail) - costFrom p pre.prod (a :: b :: tail)) =
          x ^ a - x ^ b - (1 - z) * (1 / (a : ℝ) - 1 / (b : ℝ)) := by
        simp only [costFrom, Nat.mul_right_comm pre.prod b a, hzEq, Nat.cast_mul, pow_mul]
        change (pre.prod : ℝ) * ((1 - x ^ b) / pre.prod + ((1 - z) / ((pre.prod : ℝ) * b) + costFrom p (pre.prod * a * b) tail) -
          ((1 - x ^ a) / pre.prod + ((1 - z) / ((pre.prod : ℝ) * a) + costFrom p (pre.prod * a * b) tail))) = _
        field_simp; ring
      have := (mul_pos_iff_of_pos_left hsz₀).mp (by rw [hid]; linarith only [hgap])
      linarith
    have hc := hopt.2 (pre ++ a :: b :: tail) fun v hv => hopt.1 v (by simp only [List.mem_append, List.mem_cons] at hv ⊢; tauto)
    rw [cost_append, cost_append] at hc; simp only [Nat.one_mul] at hc; linarith only [hc, hswap]
  have haux : ∀ l : List ℕ, (∀ pre tail a b, l = pre ++ a :: b :: tail → b ≤ 4 → a ≤ b) →
      (∀ pre r, l = pre ++ [r] → r ≤ 4) → l.Pairwise (· ≤ ·) ∧ ∀ r ∈ l, r ≤ 4 := by
    intro l; induction l with
    | nil => simp
    | cons a rest ih =>
      intro hr hl
      obtain ⟨hp1, hb1⟩ := ih (fun pre tail b c e hb => hr (a :: pre) tail b c (by simp [e]) hb)
        (fun pre r e => hl (a :: pre) r (by simp [e]))
      cases rest with
      | nil => simpa using hl [] a rfl
      | cons b tail =>
        have hab := hr [] tail a b rfl (hb1 b (by simp))
        refine ⟨List.pairwise_cons.mpr ⟨fun r hr => (List.mem_cons.mp hr).elim (fun e => e ▸ hab)
          (fun hr => hab.trans ((List.pairwise_cons.mp hp1).1 r hr)), hp1⟩,
          fun r hr => (List.mem_cons.mp hr).elim (fun e => e ▸ hab.trans (hb1 b (by simp))) (hb1 r)⟩
  exact haux s (fun pre tail a b e hb => hadj pre tail a b hb (e ▸ h))
    (fun pre r e => by rcases optimal_last_multiplier p hp' pre r (e ▸ h) with rfl | rfl <;> decide)

private theorem optimal_no_adj_twos (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (pre tail : List ℕ) :
    ¬ Optimal p (pre ++ 2 :: 2 :: tail) := by
  intro h
  have hpre : 0 < pre.prod := by have := len_le_prod pre fun r hr => h.1 r (List.mem_append_left _ hr); omega
  let x := (1 - p) ^ pre.prod
  have hx : 0 ≤ x := pow_nonneg (sub_nonneg.mpr hp') _
  have hx' : x < 1 := by simpa [x] using pow_lt_pow_left₀ (by linarith : 1 - p < 1) (sub_nonneg.mpr hp') hpre.ne'
  have hsq : 0 < (1 - x ^ 2) ^ 2 := pow_pos (sub_pos.mpr (by simpa using pow_lt_pow_left₀ hx' hx (by decide : 2 ≠ 0))) 2
  have hc := h.2 (pre ++ 4 :: tail) fun r hr => by
    simp only [List.mem_append, List.mem_cons] at hr
    rcases hr with hr | rfl | hr
    · exact h.1 r (List.mem_append_left _ hr)
    · decide
    · exact h.1 r (by simp [hr])
  rw [cost_append, cost_append] at hc; simp only [Nat.one_mul] at hc
  have hm : (0 : ℝ) < pre.prod := by exact_mod_cast hpre
  have hid : (pre.prod : ℝ) * (costFrom p pre.prod (2 :: 2 :: tail) - costFrom p pre.prod (4 :: tail)) = (1 - x ^ 2) ^ 2 / 2 := by
    simp only [costFrom, show pre.prod * 2 * 2 = pre.prod * 4 by omega, Nat.cast_mul, Nat.cast_ofNat, pow_mul]
    change (pre.prod : ℝ) * ((1 - x ^ 2) / pre.prod + ((1 - x ^ 4) / ((pre.prod : ℝ) * 2) + costFrom p (pre.prod * 4) tail) -
      ((1 - x ^ 4) / pre.prod + costFrom p (pre.prod * 4) tail)) = _
    field_simp; ring
  have := mul_nonpos_of_nonneg_of_nonpos hm.le (sub_nonpos.mpr (show costFrom p pre.prod (2 :: 2 :: tail) ≤ costFrom p pre.prod (4 :: tail) by linarith only [hc]))
  rw [hid] at this; linarith

private theorem optimal_no_final_fours (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (pre : List ℕ) :
    ¬ Optimal p (pre ++ [4, 4]) := by
  intro h
  have hpre : ∀ v ∈ pre, 2 ≤ v := fun v hv => h.1 v (List.mem_append_left _ hv)
  let m := pre.prod; let x := (1 - p) ^ m; let u := x ^ 4
  have hm : 0 < m := by have := len_le_prod pre hpre; dsimp [m]; omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hx : 0 ≤ x := pow_nonneg (sub_nonneg.mpr hp') _
  have hx' : x < 1 := by simpa [x] using pow_lt_pow_left₀ (by linarith : 1 - p < 1) (sub_nonneg.mpr hp') hm.ne'
  have hu₀ : 0 ≤ u := pow_nonneg hx _
  have h4 : 1 / 4 ≤ u ^ 4 := by
    simpa only [List.prod_append, List.prod_cons, List.prod_nil, Nat.mul_one, pow_mul, m, u, x] using
      optimal_total_survival p _ (by simp) hp' h
  have hu₁ : 7 / 10 ≤ u := (pow_le_pow_iff_left₀ (by norm_num) hu₀ (by decide : 4 ≠ 0)).mp ((by norm_num : (7 / 10 : ℝ) ^ (4 : ℕ) ≤ 1 / 4).trans h4)
  have hb := h.2 ((pre ++ [4]) ++ [3]) (valid_app (valid_app hpre (by decide)) (by decide))
  rw [show pre ++ [4, 4] = (pre ++ [4]) ++ [4] by simp,
    cost_append_single p 1 (pre ++ [4]) 4, cost_append_single p 1 (pre ++ [4]) 3] at hb
  simp only [Nat.one_mul, Nat.cast_ofNat] at hb
  have hn : (0 : ℝ) < (pre ++ [4]).prod := by
    rw [List.prod_append, List.prod_singleton, Nat.cast_mul]; change 0 < (m : ℝ) * 4; positivity
  have hsurv : (1 - p) ^ (pre ++ [4]).prod = u := by simp [m, u, x, pow_mul]
  rw [hsurv] at hb
  have hcost : 1 / (4 : ℝ) - u ^ 4 ≤ 1 / 3 - u ^ 3 :=
    (div_le_div_iff_of_pos_right hn).mp (by linarith only [hb])
  have hu₂ : 17 / 20 < u := by
    by_contra! hl
    have hs (l r : ℝ) (hl₀ : 0 ≤ l) (hr₁ : r ≤ 1) (hl' : l ≤ u) (hr' : u ≤ r) (hg : 1 / 12 < l ^ 3 * (1 - r)) :
        1 / 12 < u ^ 3 * (1 - u) :=
      hg.trans_le (mul_le_mul (pow_le_pow_left₀ hl₀ hl' 3) (by linarith) (by linarith) (pow_nonneg (hl₀.trans hl') _))
    have hbad : (1 : ℝ) / 12 < u ^ 3 * (1 - u) := by
      by_cases h1 : u ≤ 3 / 4
      · exact hs (7 / 10) (3 / 4) (by norm_num) (by norm_num) hu₁ h1 (by norm_num)
      by_cases h2 : u ≤ 4 / 5
      · exact hs (3 / 4) (4 / 5) (by norm_num) (by norm_num) (by linarith) h2 (by norm_num)
      by_cases h3 : u ≤ 83 / 100
      · exact hs (4 / 5) (83 / 100) (by norm_num) (by norm_num) (by linarith) h3 (by norm_num)
      exact hs (83 / 100) (17 / 20) (by norm_num) (by norm_num) (by linarith) hl (by norm_num)
    nlinarith only [hcost, hbad]
  have hx₀ : 24 / 25 < x :=
    (pow_lt_pow_iff_left₀ (by norm_num) hx (by decide : 4 ≠ 0)).mp ((by norm_num : (24 / 25 : ℝ) ^ (4 : ℕ) ≤ 17 / 20).trans_lt hu₂)
  obtain ⟨t, ht, hgap⟩ := chk_cover (1 / 100) (by norm_num) [[4, 4]] [[3, 3, 3]]
    (by decide) (by decide) 0 [13, 24, 34, 40] (by decide) certs_ok.2.2.2 (1 - x)
    (by simp [pt]; linarith) (by simp [pt]; linarith) [4, 4] (by simp)
  simp only [List.mem_singleton] at ht; subst ht
  have hlt : costFrom (1 - x) 1 [3, 3, 3] < costFrom (1 - x) 1 [4, 4] := by
    have : 0 < (1 - x) ^ 2 := pow_pos (by linarith) 2
    norm_num at hgap; linarith
  have hc := h.2 (pre ++ [3, 3, 3]) (valid_app hpre (by decide))
  rw [cost_append, cost_append] at hc; simp only [Nat.one_mul] at hc
  have hle : costFrom p m [4, 4] ≤ costFrom p m [3, 3, 3] := by dsimp [m]; linarith only [hc]
  have hloc (s : List ℕ) : costFrom p m s = costFrom (1 - x) 1 s / (m : ℝ) := by
    simpa [x] using cost_scale p m 1 s
  rw [hloc, hloc] at hle
  exact not_lt_of_ge ((div_le_div_iff_of_pos_right hm').mp hle) hlt

private def isPref (s : List ℕ) : Prop := ∃ k, s = allThree (k + 1) ∨ s = outerFour (k + 1)

private theorem pref_bounds {s : List ℕ} (hs : isPref s) : ∀ r ∈ s, 2 ≤ r := by
  obtain ⟨k, rfl | rfl⟩ := hs <;> intro r hr
  · simp [allThree] at hr; omega
  · simp [outerFour] at hr; rcases hr with ⟨_, rfl⟩ | rfl <;> decide

private theorem optimal_shape (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (s : List ℕ) (h : Optimal p s) :
    s = [] ∨ isPref s ∨ ∃ k u, (u = [] ∨ u = [4]) ∧ s = 2 :: (List.replicate k 3 ++ u) := by
  have htail : ∀ l : List ℕ, l.Pairwise (· ≤ ·) → (∀ r ∈ l, 3 ≤ r ∧ r ≤ 4) →
      (∀ pre, l ≠ pre ++ [4, 4]) → ∃ k u, (u = [] ∨ u = [4]) ∧ l = List.replicate k 3 ++ u := by
    intro l; induction l with
    | nil => intro _ _ _; exact ⟨0, [], Or.inl rfl, rfl⟩
    | cons r rest ih =>
      intro hs hb hf
      rcases (show r = 3 ∨ r = 4 by have := hb r (by simp); omega) with rfl | rfl
      · obtain ⟨k, u, hu, rfl⟩ := ih (List.pairwise_cons.mp hs).2
          (fun x hx => hb x (List.mem_cons_of_mem _ hx)) (fun pre e => hf (3 :: pre) (by simp [e]))
        exact ⟨k + 1, u, hu, by simp [List.replicate_succ]⟩
      · cases rest with
        | nil => exact ⟨0, [4], Or.inr rfl, rfl⟩
        | cons a tail =>
          have h4 : ∀ x ∈ (4 :: a :: tail), x = 4 := fun x hx =>
            (List.mem_cons.mp hx).elim id fun hx => by
              have := (List.pairwise_cons.mp hs).1 x hx; have := (hb x (List.mem_cons_of_mem _ hx)).2; omega
          exact absurd (by rw [List.eq_replicate_of_mem h4, List.length_cons, List.length_cons, Nat.add_assoc, List.replicate_add]; rfl)
            (hf (List.replicate tail.length 4))
  obtain ⟨hs, hcap⟩ := optimal_sorted p hp hp' s h
  have hf : ∀ pre, s ≠ pre ++ [4, 4] := fun pre e => optimal_no_final_fours p hp hp' pre (e ▸ h)
  cases s with
  | nil => exact Or.inl rfl
  | cons r rest =>
    by_cases hr2 : r = 2
    · subst r
      have hrest : ∀ x ∈ rest, 3 ≤ x ∧ x ≤ 4 := fun x hx => ⟨by
        cases rest with
        | nil => simp at hx
        | cons a tail =>
          have ha3 : 3 ≤ a := by
            by_contra! hd
            have : a = 2 := by have := h.1 a (by simp); omega
            subst a; exact optimal_no_adj_twos p hp hp' [] tail h
          exact (List.mem_cons.mp hx).elim (fun e => e ▸ ha3)
            fun hx => ha3.trans ((List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 x hx),
        hcap x (List.mem_cons_of_mem _ hx)⟩
      obtain ⟨k, u, hu, rfl⟩ := htail rest (List.pairwise_cons.mp hs).2 hrest (fun pre e => hf (2 :: pre) (by simp [e]))
      exact Or.inr (Or.inr ⟨k, u, hu, rfl⟩)
    · have hr3 : 3 ≤ r := by have := h.1 r (by simp); omega
      obtain ⟨k, u, rfl | rfl, he⟩ := htail (r :: rest) hs
        (fun x hx => ⟨(List.mem_cons.mp hx).elim (fun e => e ▸ hr3)
          fun hx => hr3.trans ((List.pairwise_cons.mp hs).1 x hx), hcap x hx⟩) hf
      · cases k with
        | zero => simp at he
        | succ k => exact Or.inr (Or.inl ⟨k, Or.inl (by simpa [allThree] using he)⟩)
      · exact Or.inr (Or.inl ⟨k, Or.inr (by simpa [outerFour] using he)⟩)

private theorem cost_insert_three_gap (p : ℝ) (b t : List ℕ) :
    costFrom p 1 (2 :: 3 :: b) - costFrom p 1 (3 :: 3 :: t) =
      (costFrom (1 - (1 - p) ^ 3) 1 (2 :: b) - costFrom (1 - (1 - p) ^ 3) 1 (3 :: t)) / 3 +
      ((1 - p) ^ 3 - (1 - p) ^ 2 + (1 - (1 - p) ^ 6) / 6) := by
  have h2 := cost_scale p 3 2 b; have h3 := cost_scale p 3 3 t
  norm_num at h2 h3; simp only [costFrom, Nat.one_mul, Nat.reduceMul, Nat.cast_ofNat, h2, h3, sub_sub_cancel]; ring

private theorem exists_optimal_pref (p : ℝ) (hp : 0 < p) (hp' : p ≤ threshold) :
    ∃ s, isPref s ∧ Optimal p s := by
  rcases lt_or_eq_of_le hp' with hlt | rfl
  · have hp31 : p < 31 / 100 := hlt.trans threshold_lt
    obtain ⟨s, hs⟩ := exists_optimal_strategy p hp (by linarith)
    rcases optimal_shape p hp (by linarith) s hs with rfl | hpref | ⟨k, u, hu, rfl⟩
    · have hq : crit < 1 - p := by unfold threshold crit at *; linarith
      have hcube : 1 / 3 < (1 - p) ^ 3 := by rw [← crit_cube]; exact pow_lt_pow_left₀ hq (by unfold crit; positivity) (by decide : 3 ≠ 0)
      have hle := hs.2 [3] (by decide); norm_num [costFrom] at hle; linarith
    · exact ⟨s, hpref, hs⟩
    · exfalso
      have hsurv := optimal_total_survival p _ (by simp) (by linarith) hs
      by_cases hhi : 9 / 100 ≤ p
      · have hprod : (2 :: (List.replicate k 3 ++ u)).prod < 18 := by
          by_contra! hge
          have h1 : (1 - p) ^ (2 :: (List.replicate k 3 ++ u)).prod ≤ (91 / 100 : ℝ) ^ 18 :=
            (pow_le_pow_of_le_one (by linarith) (by linarith) hge).trans
              (pow_le_pow_left₀ (by linarith) (by linarith) 18)
          have h2 : (91 / 100 : ℝ) ^ 18 < 1 / 4 := by norm_num
          linarith
        have hmem : 2 :: (List.replicate k 3 ++ u) ∈ ([[2], [2, 3], [2, 4]] : List (List ℕ)) := by
          rcases hu with rfl | rfl
          · simp at hprod; have : k ≤ 1 := by by_contra! hk; have : 3 ^ 2 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk; omega
            interval_cases k <;> simp
          · simp at hprod; have : k = 0 := by by_contra! hk; have : 3 ^ 1 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) (by omega); omega
            subst k; simp
        obtain ⟨t, ht, hgap⟩ := chk_cover (1 / 100) (by norm_num) [[2], [2, 3], [2, 4]] [[3], [4], [3, 3]]
          (by decide) (by decide) 90 [105, 167, 252, 310] (by decide) certs_ok.2.2.1 p
          (by simp [pt]; linarith) (by simp [pt]; linarith) _ hmem
        have htpref : isPref t := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl
          · exact ⟨0, Or.inl rfl⟩
          · exact ⟨0, Or.inr rfl⟩
          · exact ⟨1, Or.inl rfl⟩
        have hle := hs.2 t (pref_bounds htpref)
        norm_num at hgap; nlinarith [pow_pos hp 2]
      · have hband (q : ℝ) (hq3 : 3 / 100 ≤ q) (hq9 : q ≤ 9 / 100) (b : List ℕ)
            (hmem : b ∈ ([[2], [2, 3], [2, 4], [2, 3, 3], [2, 3, 4]] : List (List ℕ))) :
            ∃ t, isPref (3 :: t) ∧ (2 / 7 : ℝ) * q ^ 2 ≤ costFrom q 1 b - costFrom q 1 (3 :: t) := by
          obtain ⟨t, ht, hgap⟩ := chk_cover (2 / 7) (by norm_num)
            [[2], [2, 3], [2, 4], [2, 3, 3], [2, 3, 4]] [[3, 3], [3, 4], [3, 3, 3]]
            (by decide) (by decide) 30 [33, 35, 37, 38, 51, 73, 89, 90] (by decide) certs_ok.2.1 q
            (by simp [pt]; linarith) (by simp [pt]; linarith) b hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl
          · exact ⟨[3], ⟨1, Or.inl rfl⟩, by norm_num at hgap; linarith⟩
          · exact ⟨[4], ⟨1, Or.inr rfl⟩, by norm_num at hgap; linarith⟩
          · exact ⟨[3, 3], ⟨2, Or.inl rfl⟩, by norm_num at hgap; linarith⟩
        have hsmall : ∀ k : ℕ, ∀ q : ℝ, 0 ≤ q → q ≤ 9 / 100 →
            1 / 4 ≤ (1 - q) ^ (2 :: (List.replicate k 3 ++ u)).prod →
            ∃ t, isPref (3 :: t) ∧ (2 / 7 : ℝ) * q ^ 2 ≤
              costFrom q 1 (2 :: (List.replicate k 3 ++ u)) - costFrom q 1 (3 :: t) := by
          intro k; induction k with
          | zero =>
            intro q hq hq9 _
            simp only [List.replicate_zero, List.nil_append]
            by_cases h3 : q ≤ 3 / 100
            · obtain ⟨t, ht, hgap⟩ := chk_cover (2 / 7) (by norm_num) [[2], [2, 4]] [[3, 3]]
                (by decide) (by decide) 0 [21, 30] (by decide) certs_ok.1 q
                (by simp [pt]; linarith) (by simp [pt]; linarith) (2 :: u) (by rcases hu with rfl | rfl <;> simp)
              simp only [List.mem_singleton] at ht; subst ht
              exact ⟨[3], ⟨1, Or.inl rfl⟩, by norm_num at hgap; linarith⟩
            · exact hband q (le_of_lt (lt_of_not_ge h3)) hq9 (2 :: u) (by rcases hu with rfl | rfl <;> simp)
          | succ k ih =>
            intro q hq hq9 hsq
            by_cases h3 : 3 / 100 ≤ q
            · have hprod : (2 :: (List.replicate (k + 1) 3 ++ u)).prod < 54 := by
                by_contra! hge
                have h1 : (1 - q) ^ (2 :: (List.replicate (k + 1) 3 ++ u)).prod ≤ (97 / 100 : ℝ) ^ 54 :=
                  (pow_le_pow_of_le_one (by linarith) (by linarith) hge).trans
                    (pow_le_pow_left₀ (by linarith) (by linarith) 54)
                have h2 : (97 / 100 : ℝ) ^ 54 < 1 / 4 := by
                  simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using
                    (Rat.cast_lt (K := ℝ)).2 (show (97 / 100 : ℚ) ^ 54 < 1 / 4 by decide +kernel)
                linarith
              have hmem : 2 :: (List.replicate (k + 1) 3 ++ u) ∈
                  ([[2], [2, 3], [2, 4], [2, 3, 3], [2, 3, 4]] : List (List ℕ)) := by
                rcases hu with rfl | rfl
                · simp at hprod; have : k ≤ 1 := by by_contra! hk; have : 3 ^ 3 ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
                  interval_cases k <;> simp
                · simp at hprod; have : k = 0 := by by_contra! hk; have : 3 ^ 2 ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
                  subst k; simp
              exact hband q h3 hq9 _ hmem
            · let q' := 1 - (1 - q) ^ 3
              have hq'0 : 0 ≤ q' := sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
              have hq'9 : q' ≤ 9 / 100 := by
                have := mul_nonneg (sq_nonneg q) (show 0 ≤ 3 - q by linarith)
                dsimp [q']; nlinarith
              have hsq' : 1 / 4 ≤ (1 - q') ^ (2 :: (List.replicate k 3 ++ u)).prod := by
                dsimp [q']; rw [sub_sub_cancel, ← pow_mul]
                simpa [List.replicate_succ, Nat.mul_left_comm] using hsq
              obtain ⟨t, ht, hgap⟩ := ih q' hq'0 hq'9 hsq'
              refine ⟨3 :: t, ?_, ?_⟩
              · obtain ⟨j, hj | hj⟩ := ht
                · exact ⟨j + 1, Or.inl (by simp [allThree, List.replicate_succ] at hj ⊢; exact hj)⟩
                · cases j with
                  | zero => simp [outerFour] at hj
                  | succ j => exact ⟨j + 2, Or.inr (by simp [outerFour, List.replicate_succ] at hj ⊢; exact hj)⟩
              · simp only [List.replicate_succ, List.cons_append]
                rw [cost_insert_three_gap]
                have hpen : -q ^ 2 / 2 ≤ (1 - q) ^ 3 - (1 - q) ^ 2 + (1 - (1 - q) ^ 6) / 6 := by
                  have h1 : (1 - q) ^ 2 ≤ 1 - q := by nlinarith [mul_nonneg (show 0 ≤ 1 - q by linarith) hq]
                  have h2 : (1 - q) ^ 3 ≤ 1 - q := by nlinarith [mul_nonneg (sq_nonneg (1 - q)) hq]
                  have h3 : (1 - q) ^ 4 ≤ 1 - q := by nlinarith [mul_nonneg (pow_nonneg (show 0 ≤ 1 - q by linarith) 3) hq]
                  have := mul_nonneg (sq_nonneg q) (show 0 ≤ 4 + 2 * (1 - q) - 3 * (1 - q) ^ 2 - 2 * (1 - q) ^ 3 - (1 - q) ^ 4 by linarith)
                  nlinarith only [this]
                have hsc : 29 * q / 10 ≤ q' := by
                  dsimp [q']; nlinarith [mul_nonneg hq (show 0 ≤ 1 / 30 - q by linarith), pow_nonneg hq 3]
                have hsq2 : (29 * q / 10) ^ 2 ≤ q' ^ 2 := pow_le_pow_left₀ (by positivity) hsc 2
                nlinarith only [hgap, hpen, hsq2]
        obtain ⟨t, ht, hgap⟩ := hsmall k p hp.le (le_of_lt (lt_of_not_ge hhi)) hsurv
        have hle := hs.2 (3 :: t) (pref_bounds ht)
        nlinarith [pow_pos hp 2]
  · have hnil := no_pool_optimal threshold le_rfl (by linarith [threshold_lt])
    have hcost : costFrom threshold 1 [3] = costFrom threshold 1 [] := by
      norm_num [costFrom, threshold, show ((3 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (3 : ℕ) = 1 / 3 from crit_cube]
    exact ⟨[3], ⟨0, Or.inl rfl⟩, by decide, fun t ht => hcost ▸ hnil.2 t ht⟩

private noncomputable def lamG (x : ℝ) : ℝ := 1 / 12 + x ^ 4 - x ^ 3
private noncomputable def rhoG (x : ℝ) : ℝ := 7 / 36 + x ^ 4 - x ^ 3 - x ^ 9 / 3
private noncomputable def surv (p : ℝ) (k : ℕ) : ℝ := (1 - p) ^ (3 ^ k : ℕ)
private noncomputable abbrev c3 (p : ℝ) (k : ℕ) := costFrom p 1 (allThree k)
private noncomputable abbrev c4 (p : ℝ) (k : ℕ) := costFrom p 1 (outerFour (k + 1))
private noncomputable def cut (x : ℝ) (k : ℕ) : ℝ := 1 - x ^ (1 / ((3 ^ k : ℕ) : ℝ))

private theorem lamG_mono : StrictMonoOn lamG (Set.Icc (3 / 4) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold lamG; fun_prop : Continuous lamG).continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  have hd : HasDerivAt lamG (4 * x ^ 3 - 3 * x ^ 2) x :=
    (((hasDerivAt_pow 4 x).const_add _).sub (hasDerivAt_pow 3 x)).congr_deriv (by ring)
  rw [hd.deriv, show 4 * x ^ 3 - 3 * x ^ 2 = x ^ 2 * (4 * x - 3) by ring]
  exact mul_pos (pow_pos (by linarith [hx.1]) 2) (by linarith [hx.1])

private theorem rhoG_anti : StrictAntiOn rhoG (Set.Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by unfold rhoG; fun_prop : Continuous rhoG).continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  have hd : HasDerivAt rhoG (4 * x ^ 3 - 3 * x ^ 2 - 3 * x ^ 8) x :=
    ((((hasDerivAt_pow 4 x).const_add _).sub (hasDerivAt_pow 3 x)).sub ((hasDerivAt_pow 9 x).div_const 3)).congr_deriv (by ring)
  rw [hd.deriv, show 4 * x ^ 3 - 3 * x ^ 2 - 3 * x ^ 8 = x ^ 2 * (4 * x - 3 - 3 * x ^ 6) by ring]
  have hc : 4 * x - 3 - 3 * x ^ 6 < 0 := by
    by_cases h1 : x ≤ 3 / 4
    · linarith only [h1, pow_pos hx.1 6]
    by_cases h2 : x ≤ 7 / 8
    · have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) (by linarith : 3 / 4 ≤ x) 6; norm_num at this; linarith
    · have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 8) (by linarith : 7 / 8 ≤ x) 6; norm_num at this; linarith [hx.2]
  exact mul_neg_of_pos_of_neg (pow_pos hx.1 _) hc

private theorem surv_succ (p : ℝ) (k : ℕ) : surv p (k + 1) = surv p k ^ 3 := by
  rw [surv, surv, pow_succ (3 : ℕ) k, pow_mul]

private theorem surv_anti (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : Antitone (surv p) :=
  fun _ _ h => pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.pow_le_pow_right (by decide) h)

private theorem c3_step (p : ℝ) (k : ℕ) : c3 p (k + 1) = c3 p k + (1 / 3 - surv p k ^ 3) / (3 : ℝ) ^ k := by
  change costFrom p 1 (allThree (k + 1)) = _
  rw [show allThree (k + 1) = allThree k ++ [3] by simp [allThree, List.replicate_add], cost_append_single,
    Nat.one_mul, show (allThree k).prod = 3 ^ k by simp [allThree]]
  simp [surv]

private theorem c4_step (p : ℝ) (k : ℕ) : c4 p k = c3 p k + (1 / 4 - surv p k ^ 4) / (3 : ℝ) ^ k := by
  change costFrom p 1 (outerFour (k + 1)) = _
  rw [show outerFour (k + 1) = allThree k ++ [4] by simp [outerFour, allThree], cost_append_single,
    Nat.one_mul, show (allThree k).prod = 3 ^ k by simp [allThree]]
  simp [surv]

private theorem c3_c4_gap (p : ℝ) (k : ℕ) : c3 p (k + 1) - c4 p k = lamG (surv p k) / (3 : ℝ) ^ k := by
  rw [c3_step, c4_step]; dsimp [lamG]; ring

private theorem c32_c4_gap (p : ℝ) (k : ℕ) : c3 p (k + 2) - c4 p k = rhoG (surv p k) / (3 : ℝ) ^ k := by
  rw [show k + 2 = (k + 1) + 1 by omega, c3_step p (k + 1), c3_step p k, c4_step, surv_succ, pow_succ (3 : ℝ) k]
  dsimp [rhoG]; field_simp; ring

private theorem surv_cut (x : ℝ) (hx : 0 ≤ x) (k : ℕ) : surv (cut x k) k = x := by
  rw [surv, cut, sub_sub_cancel, ← Real.rpow_mul_natCast hx, one_div_mul_cancel (by positivity), Real.rpow_one]

private theorem surv_le_iff (p q : ℝ) (hp : p ≤ 1) (hq : q ≤ 1) (k : ℕ) :
    surv p k ≤ surv q k ↔ q ≤ p := by
  rw [surv, surv, pow_le_pow_iff_left₀ (by linarith) (by linarith) (by positivity : (3 ^ k : ℕ) ≠ 0)]
  constructor <;> intro h <;> linarith

private theorem cut_range (x : ℝ) (hx : 0 < x) (hx' : x < 1) (k : ℕ) : 0 < cut x k ∧ cut x k < 1 := by
  have ha : 0 < 1 / ((3 ^ k : ℕ) : ℝ) := by positivity
  have h1 := Real.rpow_lt_rpow hx.le hx' ha; rw [Real.one_rpow] at h1
  have h2 := Real.rpow_pos_of_pos hx (1 / ((3 ^ k : ℕ) : ℝ))
  exact ⟨by unfold cut; linarith, by unfold cut; linarith⟩

theorem prove_main : type_of% @main := by
  refine ⟨no_pool_optimal, ?_⟩
  obtain ⟨L, hL, hlam⟩ := intermediate_value_Icc (by norm_num : (87 / 100 : ℝ) ≤ 88 / 100)
    (by unfold lamG; fun_prop : Continuous lamG).continuousOn
    (show (0 : ℝ) ∈ Set.Icc (lamG (87 / 100)) (lamG (88 / 100)) by norm_num [lamG])
  obtain ⟨R, hR, hrho⟩ := intermediate_value_Icc' (by norm_num : (89 / 100 : ℝ) ≤ 9 / 10)
    (by unfold rhoG; fun_prop : Continuous rhoG).continuousOn
    (show (0 : ℝ) ∈ Set.Icc (rhoG (9 / 10)) (rhoG (89 / 100)) by norm_num [rhoG])
  have hLp : 0 < L := by linarith [hL.1]
  have hL1 : L < 1 := by linarith [hL.2]
  have hRp : 0 < R := by linarith [hR.1]
  have hR1 : R < 1 := by linarith [hR.2]
  have hR3 : crit ≤ R ^ 3 ∧ R ^ 3 < L := by
    have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 89 / 100) hR.1 3
    have h2 := pow_le_pow_left₀ hRp.le hR.2 3
    norm_num at h1 h2; exact ⟨by linarith [crit_bounds.2], by linarith [hL.1]⟩
  have hcrit4 : crit ^ 4 ≤ 1 / 4 := by
    rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ, crit_cube]; linarith [crit_bounds.2]
  have hlam_lo (x : ℝ) (hx : crit ≤ x) (hx' : x ≤ L) : lamG x ≤ 0 := by
    by_cases hi : 3 / 4 ≤ x
    · exact (lamG_mono.monotoneOn ⟨hi, hx'.trans (hL.2.trans (by norm_num))⟩ ⟨hi.trans hx', hL.2.trans (by norm_num)⟩ hx').trans hlam.le
    · have hx₀ := crit_bounds.1.le.trans hx
      have ht : 1 / 12 ≤ x ^ 3 * (1 - x) := by
        by_cases hb : x ≤ 74 / 100
        · exact (by norm_num : (1 : ℝ) / 12 ≤ (69 / 100) ^ 3 * (1 - 74 / 100)).trans
            (mul_le_mul (pow_le_pow_left₀ (by norm_num) hx₀ 3) (by linarith) (by norm_num) (pow_nonneg (by linarith) _))
        · exact (by norm_num : (1 : ℝ) / 12 ≤ (74 / 100) ^ 3 * (1 - 3 / 4)).trans
            (mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith) 3) (by linarith) (by norm_num) (pow_nonneg (by linarith) _))
      unfold lamG; nlinarith only [ht]
  have hbef (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (k : ℕ) (hk : crit ≤ surv p k) (i : ℕ) (hi : i ≤ k + 1) :
      c3 p (k + 1) ≤ c3 p i := by
    have hm : AntitoneOn (c3 p) (Set.Iic (k + 1)) := antitoneOn_of_add_one_le Set.ordConnected_Iic fun j _ _ hj => by
      have hj' : j ≤ k := by have : j + 1 ≤ k + 1 := hj; omega
      have hc : 1 / 3 ≤ surv p j ^ 3 := by
        rw [← crit_cube]; exact pow_le_pow_left₀ (by linarith [crit_bounds.1]) (hk.trans (surv_anti p hp hp' hj')) 3
      rw [c3_step]; linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) (by positivity : 0 ≤ (3 : ℝ) ^ j)]
    exact hm (Set.mem_Iic.mpr hi) (Set.mem_Iic.mpr le_rfl) hi
  have haft (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (k : ℕ) (hk : surv p k ≤ crit) (i : ℕ) (hi : k ≤ i) :
      c3 p k ≤ c3 p i := by
    have hm : MonotoneOn (c3 p) (Set.Ici k) := monotoneOn_of_le_add_one Set.ordConnected_Ici fun j _ hj _ => by
      have hc : surv p j ^ 3 ≤ 1 / 3 := by
        rw [← crit_cube]; exact pow_le_pow_left₀ (pow_nonneg (by linarith) _) ((surv_anti p hp hp' hj).trans hk) 3
      rw [c3_step]; linarith [div_nonneg (sub_nonneg.mpr hc) (by positivity : 0 ≤ (3 : ℝ) ^ j)]
    exact hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hi) hi
  have hc4min (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (i : ℕ) (hi : surv p i ≤ L) :
      min (c3 p i) (c3 p (i + 1)) ≤ c4 p i := by
    by_cases hc : crit ≤ surv p i
    · have hsign := div_nonpos_of_nonpos_of_nonneg (hlam_lo _ hc hi) (by positivity : 0 ≤ (3 : ℝ) ^ i)
      rw [← c3_c4_gap] at hsign; exact (min_le_right _ _).trans (sub_nonpos.mp hsign)
    · have hsign := div_nonneg (sub_nonneg.mpr ((pow_le_pow_left₀ (pow_nonneg (by linarith) _) (lt_of_not_ge hc).le 4).trans hcrit4))
        (by positivity : 0 ≤ (3 : ℝ) ^ i)
      rw [c4_step]; exact (min_le_left _ _).trans (le_add_of_nonneg_right hsign)
  have hc4ear (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (i k : ℕ) (hik : i < k) (hk : R ^ 3 ≤ surv p k) :
      c3 p (i + 2) ≤ c4 p i := by
    have hpow : R ^ 3 ≤ surv p i ^ 3 := by rw [← surv_succ]; exact hk.trans (surv_anti p hp hp' (by omega))
    have he : R ≤ surv p i := (pow_le_pow_iff_left₀ hRp.le (pow_nonneg (by linarith) _) (by decide : 3 ≠ 0)).mp hpow
    have hg : rhoG (surv p i) ≤ 0 := by
      have h1 := rhoG_anti.antitoneOn ⟨hRp.le, hR1.le⟩ ⟨pow_nonneg (by linarith) _, pow_le_one₀ (by linarith) (by linarith)⟩ he
      rwa [hrho] at h1
    have hsign := div_nonpos_of_nonpos_of_nonneg hg (by positivity : 0 ≤ (3 : ℝ) ^ i)
    rw [← c32_c4_gap] at hsign; exact sub_nonpos.mp hsign
  have hopt (p : ℝ) (hp : 0 < p) (hp' : p ≤ threshold) (s : List ℕ) (hs : isPref s)
      (ha : ∀ i, costFrom p 1 s ≤ c3 p i) (hb : ∀ i, costFrom p 1 s ≤ c4 p i) : Optimal p s := by
    obtain ⟨u, ⟨k, rfl | rfl⟩, huopt⟩ := exists_optimal_pref p hp hp'
    · exact ⟨pref_bounds hs, fun t ht => (ha (k + 1)).trans (huopt.2 t ht)⟩
    · exact ⟨pref_bounds hs, fun t ht => (hb k).trans (huopt.2 t ht)⟩
  let rho : ℕ → ℝ := fun | 0 => threshold | k + 1 => cut R k
  let lam : ℕ → ℝ := fun k => cut L (k - 1)
  have hanc (k : ℕ) : surv (rho k) k = if k = 0 then crit else R ^ 3 := by
    cases k with
    | zero => simp [rho, surv, threshold, crit]
    | succ k => simp [rho, surv_succ, surv_cut R hRp.le]
  have hρc (k : ℕ) : rho k ≤ threshold := by
    cases k with
    | zero => rfl
    | succ k =>
      have h2 : threshold ≤ 1 := by linarith [threshold_lt]
      refine (surv_le_iff threshold (cut R k) h2 (cut_range R hRp hR1 k).2.le k).1 ?_
      rw [surv_cut R hRp.le]
      exact (surv_anti threshold (by unfold threshold; change 0 ≤ 1 - crit; linarith [crit_bounds.2]) h2 (Nat.zero_le k)).trans
        (by rw [show surv threshold 0 = crit by simp [surv, threshold, crit]]; linarith [crit_bounds.2, hR.1])
  have ht : Tendsto rho atTop (𝓝 0) := by
    refine (tendsto_add_atTop_iff_nat (f := rho) 1).1 ?_
    have hd : Tendsto (fun k : ℕ => (1 : ℝ) / ((3 ^ k : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa [one_div_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
    simpa [Function.comp_def, rho, cut, Real.rpow_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub ((Real.continuous_const_rpow hRp.ne').continuousAt.tendsto.comp hd)
  refine ⟨rho, lam, rfl, ht, fun k => ?_⟩
  have hlp := (cut_range L hLp hL1 k).1; have hlam1 := (cut_range L hLp hL1 k).2
  have hρp := (cut_range R hRp hR1 k).1
  have hρ1 (j : ℕ) : rho j ≤ 1 := (hρc j).trans threshold_lt.le |>.trans (by norm_num)
  have hsmall : rho (k + 1) < lam (k + 1) :=
    sub_lt_sub_left (Real.rpow_lt_rpow hLp.le (by linarith [hL.2, hR.1]) (by positivity)) _
  have hsurvL : surv (lam (k + 1)) k = L := surv_cut L hLp.le k
  have hsurvR : surv (rho (k + 1)) k = R := surv_cut R hRp.le k
  have hbig : lam (k + 1) < rho k := by
    by_contra! hn
    have h := (surv_le_iff (lam (k + 1)) (rho k) hlam1.le (hρ1 k) k).2 hn
    rw [hsurvL, hanc] at h; split at h
    · linarith [crit_bounds.2, hL.1]
    · exact not_le_of_gt hR3.2 h
  refine ⟨hρp, hsmall, hbig,
    sub_eq_zero.mp (by rw [c3_c4_gap, hsurvL, hlam, zero_div]),
    sub_eq_zero.mp (by rw [c32_c4_gap, hsurvR, hrho, zero_div]), ?_, ?_⟩
  · intro p hp0 hp1
    have hp : 0 < p := hlp.trans_le hp0; have hp' : p ≤ 1 := hp1.trans (hρ1 k)
    have hlo := (surv_le_iff (rho k) p (hρ1 k) hp' k).2 hp1
    have hhi := (surv_le_iff p (lam (k + 1)) hp' hlam1.le k).2 hp0
    rw [hsurvL] at hhi; rw [hanc] at hlo
    have hcrit : crit ≤ surv p k := by split at hlo; exact hlo; exact hR3.1.trans hlo
    have hprev : k = 0 ∨ R ^ 3 ≤ surv p k := by split at hlo; exact Or.inl ‹_›; exact Or.inr hlo
    have hafter : surv p (k + 1) ≤ crit := by
      rw [surv_succ]
      have h1 : surv p k ^ 3 ≤ (88 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ (pow_nonneg (by linarith) _) (hhi.trans hL.2) 3
      linarith [crit_bounds.1, show (88 / 100 : ℝ) ^ 3 < 69 / 100 by norm_num]
    have h3 (i : ℕ) : c3 p (k + 1) ≤ c3 p i :=
      if hi : i ≤ k + 1 then hbef p hp.le hp' k hcrit i hi else haft p hp.le hp' (k + 1) hafter i (by omega)
    refine hopt p hp (hp1.trans (hρc k)) _ ⟨k, Or.inl rfl⟩ h3 fun i => ?_
    by_cases hi : i < k
    · exact (h3 (i + 2)).trans (hc4ear p hp.le hp' i k hi (hprev.resolve_left (by omega)))
    · exact (le_min (h3 i) (h3 (i + 1))).trans (hc4min p hp.le hp' i ((surv_anti p hp.le hp' (by omega)).trans hhi))
  · intro p hp0 hp1
    have hp : 0 < p := hρp.trans_le hp0; have hp' : p ≤ 1 := hp1.trans hlam1.le
    have hlo := (surv_le_iff (lam (k + 1)) p hlam1.le hp' k).2 hp1
    have hhi := (surv_le_iff p (rho (k + 1)) hp' (hρ1 (k + 1)) k).2 hp0
    rw [hsurvL] at hlo; rw [hsurvR] at hhi
    have hs : surv p k ∈ Set.Icc 0 1 := ⟨pow_nonneg (by linarith) _, pow_le_one₀ (by linarith) (by linarith)⟩
    have hfirst : c4 p k ≤ c3 p (k + 1) := by
      have hg := lamG_mono.monotoneOn ⟨by linarith [hL.1], hlo.trans hs.2⟩ ⟨by linarith [hL.1], hs.2⟩ hlo
      rw [hlam] at hg; have := div_nonneg hg (by positivity : 0 ≤ (3 : ℝ) ^ k); rw [← c3_c4_gap] at this; exact sub_nonneg.mp this
    have hsecond : c4 p k ≤ c3 p (k + 2) := by
      have hg := rhoG_anti.antitoneOn hs ⟨hRp.le, hR1.le⟩ hhi
      rw [hrho] at hg; have := div_nonneg hg (by positivity : 0 ≤ (3 : ℝ) ^ k); rw [← c32_c4_gap] at this; exact sub_nonneg.mp this
    have hafter : surv p (k + 2) ≤ crit := by
      rw [show k + 2 = (k + 1) + 1 by omega, surv_succ, surv_succ, ← pow_mul]
      exact (pow_le_pow_left₀ hs.1 (hhi.trans hR.2) (3 * 3)).trans
        ((by norm_num : (9 / 10 : ℝ) ^ (3 * 3) ≤ 69 / 100).trans crit_bounds.1.le)
    have h3 (i : ℕ) : c4 p k ≤ c3 p i :=
      if hi : i ≤ k + 1 then hfirst.trans (hbef p hp.le hp' k (by linarith [crit_bounds.2, hL.1]) i hi)
      else hsecond.trans (haft p hp.le hp' (k + 2) hafter i (by omega))
    refine hopt p hp (hp1.trans (hbig.le.trans (hρc k))) _ ⟨k, Or.inr rfl⟩ h3 fun i => ?_
    rcases lt_trichotomy i k with hi | rfl | hi
    · exact (h3 (i + 2)).trans (hc4ear p hp.le hp' i k hi (hR3.2.le.trans hlo))
    · exact le_rfl
    · have hi' : surv p i ≤ L := by
        have h1 := surv_anti p hp.le hp' (show k + 1 ≤ i by omega); rw [surv_succ] at h1
        exact h1.trans ((pow_le_pow_left₀ hs.1 hhi 3).trans hR3.2.le)
      exact (le_min (h3 i) (h3 (i + 1))).trans (hc4min p hp.le hp' i hi')

end OMA.S_arxiv_2005_13650

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_13650.main :=
  OMA.S_arxiv_2005_13650.prove_main
