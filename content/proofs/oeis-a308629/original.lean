import OMAStatements.S_oeis_a308629

/-!
If the proposed gap limit held, the ring radius at the nth node would
be asymptotic to n / 3. The limiting perimeter phases would therefore
advance by 8 / 3 on a square of perimeter 8. Greedy minimality places each
limit point on the bisector of its predecessors. Three successive limit
points would form an equilateral triangle with equal boundary arc lengths,
which is impossible on a square.
-/

namespace OMA.A308629

open OMA.S_oeis_a308629
open Filter
open scoped Topology

private def q42 (t : ℝ) : ℝ := min 2 (max 0 t)

private def q20 (t : ℝ) : ℝ × ℝ :=
  (1 - q42 (t - 2) + q42 (t - 6), -1 + q42 t - q42 (t - 4))

private theorem q27 {t : ℝ} (h : t ≤ 0) : q42 t = 0 := by
  simp [q42, max_eq_left h]

private theorem q28 {t : ℝ} (h0 : 0 ≤ t) (h2 : t ≤ 2) : q42 t = t := by
  simp [q42, max_eq_right h0, min_eq_right h2]

private theorem q34 {t : ℝ} (h : 2 ≤ t) : q42 t = 2 := by
  simp [q42, max_eq_right (by linarith : 0 ≤ t), min_eq_left h]

private theorem q15 {t : ℝ} (h0 : 0 ≤ t) (h2 : t ≤ 2) :
    q20 t = (1, t - 1) := by
  unfold q20
  rw [q27 (by linarith : t - 2 ≤ 0), q27 (by linarith : t - 6 ≤ 0),
    q28 h0 h2, q27 (by linarith : t - 4 ≤ 0)]
  congr 1 <;> ring

private theorem q25 {t : ℝ} (h2 : 2 ≤ t) (h4 : t ≤ 4) :
    q20 t = (3 - t, 1) := by
  unfold q20
  rw [q28 (by linarith : 0 ≤ t - 2) (by linarith : t - 2 ≤ 2),
    q27 (by linarith : t - 6 ≤ 0), q34 h2,
    q27 (by linarith : t - 4 ≤ 0)]
  congr 1 <;> ring

private theorem q21 {t : ℝ} (h4 : 4 ≤ t) (h6 : t ≤ 6) :
    q20 t = (-1, 5 - t) := by
  unfold q20
  rw [q34 (by linarith : 2 ≤ t - 2), q27 (by linarith : t - 6 ≤ 0),
    q34 (by linarith : 2 ≤ t),
    q28 (by linarith : 0 ≤ t - 4) (by linarith : t - 4 ≤ 2)]
  congr 1 <;> ring

private theorem q11 {t : ℝ} (h6 : 6 ≤ t) (h8 : t ≤ 8) :
    q20 t = (t - 7, -1) := by
  unfold q20
  rw [q34 (by linarith : 2 ≤ t - 2),
    q28 (by linarith : 0 ≤ t - 6) (by linarith : t - 6 ≤ 2),
    q34 (by linarith : 2 ≤ t), q34 (by linarith : 2 ≤ t - 4)]
  congr 1 <;> ring

private def sq (a b : ℝ × ℝ) : ℝ := (a.1 - b.1)^2 + (a.2 - b.2)^2

theorem q1 {t : ℝ} (ht0 : 0 ≤ t) (ht8 : t ≤ 8 / 3) :
    ¬ (sq (q20 t) (q20 (t + 8 / 3)) =
          sq (q20 (t + 8 / 3)) (q20 (t + 16 / 3)) ∧
        sq (q20 (t + 8 / 3)) (q20 (t + 16 / 3)) =
          sq (q20 (t + 16 / 3)) (q20 t)) := by
  rintro ⟨h, h'⟩
  by_cases h2 : t ≤ 2 / 3
  · rw [q15 ht0 (by linarith), q25 (by linarith : 2 ≤ t + 8/3) (by linarith),
        q21 (by linarith : 4 ≤ t + 16/3) (by linarith)] at h h'
    simp only [sq] at h h'
    have he : t = 1 / 3 := by nlinarith [h]
    rw [he] at h'
    norm_num at h'
  by_cases h4 : t ≤ 4 / 3
  · rw [q15 ht0 (by linarith), q25 (by linarith : 2 ≤ t + 8/3) (by linarith),
        q11 (by linarith : 6 ≤ t + 16/3) (by linarith)] at h h'
    simp only [sq] at h h'
    have he : t = 1 := by nlinarith [h']
    rw [he] at h
    norm_num at h
  by_cases h6 : t ≤ 2
  · rw [q15 ht0 h6, q21 (by linarith : 4 ≤ t + 8/3) (by linarith),
        q11 (by linarith : 6 ≤ t + 16/3) (by linarith)] at h h'
    simp only [sq] at h h'
    have he : t = 5 / 3 := by nlinarith [h, h']
    rw [he] at h
    norm_num at h
  · rw [q25 (by linarith : 2 ≤ t) (by linarith),
        q21 (by linarith : 4 ≤ t + 8/3) (by linarith),
        q11 (by linarith : 6 ≤ t + 16/3) (by linarith)] at h h'
    simp only [sq] at h h'
    have he : t = 7 / 3 := by nlinarith [h]
    rw [he] at h'
    norm_num at h'

private def radius (n : ℕ) : ℕ := (Nat.sqrt n + 1) / 2

private def q39 (r : ℕ) : ℕ := (2 * r - 1) ^ 2

private theorem q22 {n : ℕ} (hn : 0 < n) :
    0 < radius n ∧ q39 (radius n) ≤ n ∧ n < q39 (radius n + 1) := by
  let root := Nat.sqrt n
  have hl : root ^ 2 ≤ n := by simpa [root, pow_two] using Nat.sqrt_le n
  have hu : n < (root + 1) ^ 2 := Nat.lt_succ_sqrt' n
  have hr : 0 < root := by
    by_contra! h
    rw [show root = 0 by omega] at hu
    norm_num at hu
    omega
  have hpos : 0 < radius n := by unfold radius; change 0 < (root + 1) / 2; omega
  have hlo : 2 * radius n - 1 ≤ root := by unfold radius; change 2 * ((root + 1) / 2) - 1 ≤ root; omega
  have hhi : root + 1 ≤ 2 * (radius n + 1) - 1 := by unfold radius; change root + 1 ≤ 2 * ((root + 1) / 2 + 1) - 1; omega
  exact ⟨hpos, (Nat.pow_le_pow_left hlo _).trans hl, hu.trans_le (Nat.pow_le_pow_left hhi _)⟩

private theorem q23 : Monotone radius :=
  fun _ _ h => Nat.div_le_div_right (Nat.add_le_add_right (Nat.sqrt_le_sqrt h) 1)

private theorem q24 (r : ℕ) (hr : 0 < r) :
    q39 (r + 1) = q39 r + 8 * r := by
  have hlo : 2 * r - 1 + 1 = 2 * r := by omega
  have hhi : 2 * (r + 1) - 1 = (2 * r - 1) + 2 := by omega
  unfold q39
  rw [hhi]
  nlinarith

private noncomputable def q40 (n : ℕ) : ℝ := ((n - q39 (radius n) + 1 : ℕ) : ℝ) / radius n

private theorem q16 {n : ℕ} (hn : 0 < n) : q40 n ∈ Set.Icc 0 8 := by
  obtain ⟨hr, hs, hu⟩ := q22 hn
  have hnum : n - q39 (radius n) + 1 ≤ 8 * radius n := by
    rw [q24 _ hr] at hu
    omega
  have hr' : 0 < (radius n : ℝ) := by exact_mod_cast hr
  refine ⟨by unfold q40; positivity, ?_⟩
  unfold q40
  exact (div_le_iff₀ hr').mpr (by exact_mod_cast hnum)

private theorem q36 (a b : ℝ × ℝ) : sq a b = sq b a := by
  unfold sq
  ring

private theorem q5 : q20 0 = q20 8 := by
  rw [q15 (by norm_num) (by norm_num), q11 (by norm_num) (by norm_num)]
  norm_num

private theorem continuous_squarePoint : Continuous q20 := by
  unfold q20 q42
  fun_prop

private theorem continuous_sq : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => sq p.1 p.2) := by
  unfold sq
  fun_prop

private def q29 (a b : ℝ) : Prop := b - a = 8 / 3 ∨ b - a = -(16 / 3)

private theorem q4 {a b c d : ℝ} (ha : a ∈ Set.Icc 0 8)
    (hd : d ∈ Set.Icc 0 8) (hab : q29 a b) (hbc : q29 b c) (hcd : q29 c d) :
    q20 d = q20 a := by
  rcases ha with ⟨ha0, ha8⟩
  rcases hd with ⟨hd0, hd8⟩
  rcases hab with hab | hab <;> rcases hbc with hbc | hbc <;> rcases hcd with hcd | hcd
  all_goals first
    | rw [show d = a by linarith]
    | rw [show d = 8 by linarith, show a = 0 by linarith, q5]
    | rw [show d = 0 by linarith, show a = 8 by linarith, q5]

theorem q0 {a b c d : ℝ}
    (ha : a ∈ Set.Icc 0 8) (hb : b ∈ Set.Icc 0 8)
    (hc : c ∈ Set.Icc 0 8) (hd : d ∈ Set.Icc 0 8)
    (hab : q29 a b) (hbc : q29 b c) (hcd : q29 c d)
    (h₁ : sq (q20 a) (q20 c) = sq (q20 b) (q20 c))
    (h₂ : sq (q20 b) (q20 d) = sq (q20 c) (q20 d)) : False := by
  rw [q4 ha hd hab hbc hcd, q36 (q20 b) (q20 a)] at h₂
  rw [q36 (q20 a) (q20 c)] at h₁
  rcases ha with ⟨ha0, ha8⟩
  rcases hb with ⟨hb0, hb8⟩
  rcases hc with ⟨hc0, hc8⟩
  rcases hab with hab | hab <;> rcases hbc with hbc | hbc
  · have ht : a ≤ 8 / 3 := by linarith
    rw [show b = a + 8 / 3 by linarith, show c = a + 16 / 3 by linarith] at h₁ h₂
    exact q1 ha0 ht ⟨h₂.trans h₁, h₁.symm⟩
  · have ht : c ≤ 8 / 3 := by linarith
    rw [show a = c + 8 / 3 by linarith, show b = c + 16 / 3 by linarith] at h₁ h₂
    exact q1 hc0 ht ⟨h₂.symm, h₂.trans h₁⟩
  · have ht : b ≤ 8 / 3 := by linarith
    rw [show c = b + 8 / 3 by linarith, show a = b + 16 / 3 by linarith] at h₁ h₂
    exact q1 hb0 ht ⟨h₁.symm, h₂.symm⟩
  · linarith

private def q30 (r k : ℕ) : ℤ × ℤ :=
  if k < 2 * r then ((r : ℤ), 1 - (r : ℤ) + k)
  else if k < 4 * r then (3 * (r : ℤ) - 1 - k, (r : ℤ))
  else if k < 6 * r then (-(r : ℤ), 5 * (r : ℤ) - 1 - k)
  else (1 - 7 * (r : ℤ) + k, -(r : ℤ))

private theorem q37 {n : ℕ} (hn : 0 < n) :
    spiralCell n = q30 (radius n) (n - q39 (radius n)) := by
  simp [spiralCell, radius, q39, q30, hn.ne']

private noncomputable def q38 (n : ℕ) : ℝ × ℝ :=
  (((spiralCell n).1 : ℝ) / radius n, ((spiralCell n).2 : ℝ) / radius n)

private theorem q31 {n : ℕ} (hn : 0 < n) : q38 n = q20 (q40 n) := by
  let r := radius n
  let k := n - q39 r
  have hr : 0 < r := (q22 hn).1
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hphase : q40 n = ((k : ℝ) + 1) / r := by
    simp [q40, r, k]
  have hcell : spiralCell n = q30 r k := q37 hn
  have hbounds := q16 hn
  unfold q38
  rw [hcell]
  unfold q30
  change (((_ : ℤ) : ℝ) / r, ((_ : ℤ) : ℝ) / r) = q20 (q40 n)
  by_cases h2 : k < 2 * r
  · have ht : q40 n ≤ 2 := by
      rw [hphase, div_le_iff₀ hr']
      exact_mod_cast (show k + 1 ≤ 2 * r by omega)
    rw [if_pos h2, q15 hbounds.1 ht, hphase]
    ext <;> simp only [Int.cast_natCast, Int.cast_add, Int.cast_sub, Int.cast_one] <;>
      field_simp <;> ring
  rw [if_neg h2]
  by_cases h4 : k < 4 * r
  · have hlo : 2 ≤ q40 n := by
      rw [hphase, le_div_iff₀ hr']
      exact_mod_cast (show 2 * r ≤ k + 1 by omega)
    have hhi : q40 n ≤ 4 := by
      rw [hphase, div_le_iff₀ hr']
      exact_mod_cast (show k + 1 ≤ 4 * r by omega)
    rw [if_pos h4, q25 hlo hhi, hphase]
    ext <;> simp only [Int.cast_natCast, Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_mul,
      Int.cast_ofNat] <;> field_simp <;> ring
  rw [if_neg h4]
  by_cases h6 : k < 6 * r
  · have hlo : 4 ≤ q40 n := by
      rw [hphase, le_div_iff₀ hr']
      exact_mod_cast (show 4 * r ≤ k + 1 by omega)
    have hhi : q40 n ≤ 6 := by
      rw [hphase, div_le_iff₀ hr']
      exact_mod_cast (show k + 1 ≤ 6 * r by omega)
    rw [if_pos h6, q21 hlo hhi, hphase]
    ext <;> simp only [Int.cast_natCast, Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_mul,
      Int.cast_ofNat, Int.cast_neg] <;> field_simp <;> ring
  · have hlo : 6 ≤ q40 n := by
      rw [hphase, le_div_iff₀ hr']
      exact_mod_cast (show 6 * r ≤ k + 1 by omega)
    rw [if_neg h6, q11 hlo hbounds.2, hphase]
    ext <;> simp only [Int.cast_natCast, Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_mul,
      Int.cast_ofNat, Int.cast_neg] <;> field_simp <;> ring

private theorem q26 : Monotone q39 := by
  intro r R h
  exact Nat.pow_le_pow_left (by omega) _

private theorem q32 {n : ℕ} (hn : 0 < n) :
    (radius n : ℝ) * q40 n = (n : ℝ) - q39 (radius n) + 1 := by
  obtain ⟨hr, hlow, _⟩ := q22 hn
  have hne : (radius n : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  unfold q40
  push_cast [Nat.cast_sub hlow]
  field_simp

private theorem q8 {n : ℕ} (hn : 0 < n) :
    radius (n + 1) = radius n ∨ radius (n + 1) = radius n + 1 := by
  obtain ⟨hr, _, hhi⟩ := q22 hn
  have hlo := (q22 (Nat.succ_pos n)).2.1
  have hmono : radius n ≤ radius (n+1) := q23 (Nat.le_succ n)
  change q39 (radius (n+1)) ≤ n+1 at hlo
  by_contra! h
  have hx : radius n + 2 ≤ radius (n + 1) := by omega
  have hy := (q26 hx).trans hlo
  rw [q24 (radius n + 1) (Nat.succ_pos _)] at hy
  omega

private theorem q12 {n : ℕ} (hn : 0 < n) :
    |(spiralCell (n + 1)).1 - (spiralCell n).1| ≤ 1 ∧
    |(spiralCell (n + 1)).2 - (spiralCell n).2| ≤ 1 := by
  obtain ⟨hr, hlo, hhi⟩ := q22 hn
  rw [q37 hn, q37 (Nat.succ_pos n)]
  rcases q8 hn with h | h
  · rw [h, show n + 1 - q39 (radius n) = (n - q39 (radius n)) + 1 by omega]
    unfold q30
    split_ifs <;> constructor <;> apply abs_le.mpr <;> constructor <;> omega
  · have hh := (q22 (Nat.succ_pos n)).2.1
    rw [h] at hh
    have hs : n + 1 = q39 (radius n + 1) := by omega
    have hoff : n - q39 (radius n) = 8 * radius n - 1 := by
      have hstart := q24 _ hr
      omega
    have hs' : n.succ = q39 (radius n + 1) := hs
    rw [h, hs', Nat.sub_self, hoff]
    unfold q30
    split_ifs <;> constructor <;> apply abs_le.mpr <;> constructor <;> omega

-- Summing a sequence whose normalized first differences converge gives a
-- quadratic asymptotic. Using triangular numbers makes the weights exact.
private theorem q6 (u : ℕ → ℝ) (L : ℝ)
    (h : Tendsto (fun n : ℕ => (u (n + 1) - u n) / ((n : ℝ) + 1)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => u n / (n : ℝ)^2) atTop (𝓝 (L / 2)) := by
  let H : ℕ → ℝ := fun n => (n : ℝ) * ((n : ℝ) + 1) / 2
  let D := fun n => u n - L * H n
  have hH : Tendsto H atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [H]
    nlinarith
  have hz : Tendsto (fun n : ℕ => D n / H n) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h (ε / 2) (by linarith)
    have he : ∀ n ≥ N, |D n| ≤ |D N| + (ε / 2) * H n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact le_add_of_nonneg_right (by dsimp [H]; positivity)
      | succ n hn ih =>
        have hdiff : D (n + 1) - D n =
            ((u (n + 1) - u n) / ((n : ℝ) + 1) - L) * ((n : ℝ) + 1) := by
          dsimp [D, H]
          push_cast
          field_simp
          <;> ring
        have hh := hN n hn
        rw [Real.dist_eq] at hh
        have hdiff₁ : |D (n + 1) - D n| ≤ (ε / 2) * ((n : ℝ) + 1) := by
          rw [hdiff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
          gcongr
        calc
          |D (n + 1)| = |D n + (D (n + 1) - D n)| := by congr 1; ring
          _ ≤ |D n| + |D (n + 1) - D n| := abs_add_le _ _
          _ ≤ |D N| + (ε / 2) * H n + (ε / 2) * ((n : ℝ) + 1) :=
            add_le_add ih hdiff₁
          _ = |D N| + (ε / 2) * H (n + 1) := by dsimp [H]; push_cast; ring
    have hzero : Tendsto (fun n : ℕ => |D N| / H n) atTop (𝓝 0) :=
      hH.const_div_atTop _
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hzero (ε / 2) (by linarith)
    refine ⟨max 1 (max N M), fun n hn => ?_⟩
    have hp : 0 < H n := by
      have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      dsimp [H]
      positivity
    have hm := hM n (by omega)
    have he' := he n (by omega)
    rw [Real.dist_eq, sub_zero] at hm ⊢
    rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp]
    have hConst : |D N| < (ε / 2) * H n := by
      rw [abs_div, abs_abs, abs_of_pos hp, div_lt_iff₀ hp] at hm
      exact hm
    linarith
  have ht := (hz.add_const L).mul
    ((tendsto_const_nhds.add tendsto_inv_atTop_nhds_zero_nat).div_const 2 :
      Tendsto (fun n : ℕ => (1 + (n : ℝ)⁻¹) / 2) atTop (𝓝 ((1 + 0) / 2)))
  convert ht.congr' ?_ using 1
  · ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hHpos : 0 < H n := by dsimp [H]; positivity
    field_simp [ne_of_gt hp, ne_of_gt hHpos, D, H]
    <;> ring

private theorem q13 {s : ℕ → ℕ} (hs : ∀ n, 0 < s (n + 1))
    (h : Tendsto (fun n : ℕ => (s n : ℝ) / (n : ℝ)^2) atTop (𝓝 (4 / 9))) :
    Tendsto (fun n : ℕ => (radius (s n) : ℝ) / n) atTop (𝓝 (1 / 3)) := by
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (s n : ℝ) / n) atTop (𝓝 (2 / 3)) := by
    have he : Real.sqrt (4 / 9) = 2 / 3 := by
      rw [show (4/9 : ℝ) = (2/3)^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← he]
    apply (Real.continuous_sqrt.continuousAt.tendsto.comp h).congr'
    filter_upwards with n
    simp [Real.sqrt_div (Nat.cast_nonneg _) _, Real.sqrt_sq (Nat.cast_nonneg n)]
  have hl := (hsqrt.sub tendsto_inv_atTop_nhds_zero_nat).div_const 2
  have hu := (hsqrt.add tendsto_inv_atTop_nhds_zero_nat).div_const 2
  norm_num at hl hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hsn : 0 < s n := by obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); exact hs k
    obtain ⟨_, _, hhi⟩ := q22 hsn
    have hhi' : (s n : ℝ) ≤ (2 * (radius (s n) : ℝ) + 1)^2 := by
      unfold q39 at hhi
      rw [show 2 * (radius (s n) + 1) - 1 = 2 * radius (s n) + 1 by omega] at hhi
      exact_mod_cast hhi.le
    have he := Real.sqrt_le_sqrt hhi'
    rw [Real.sqrt_sq (by positivity)] at he
    have hb : (Real.sqrt (s n : ℝ) - 1) / 2 ≤ (radius (s n) : ℝ) := by linarith
    convert div_le_div_of_nonneg_right hb hp.le using 1
    field_simp
    <;> ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hsn : 0 < s n := by obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); exact hs k
    obtain ⟨hr, hlo, _⟩ := q22 hsn
    have hr' : (1 : ℝ) ≤ radius (s n) := by exact_mod_cast (show 1 ≤ radius (s n) by omega)
    have hlo' : (2 * (radius (s n) : ℝ) - 1)^2 ≤ (s n : ℝ) := by
      have hcast : (((2 * radius (s n) - 1 : ℕ) : ℝ)^2) ≤ (s n : ℝ) := by
        exact_mod_cast hlo
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * radius (s n))] at hcast
      exact hcast
    have he := Real.sqrt_le_sqrt hlo'
    rw [Real.sqrt_sq (by linarith)] at he
    have hb : (radius (s n) : ℝ) ≤ (Real.sqrt (s n : ℝ) + 1) / 2 := by linarith
    convert div_le_div_of_nonneg_right hb hp.le using 1
    field_simp
    <;> ring

private theorem q17 (j : ℕ) :
    Tendsto (fun n : ℕ => ((n + j : ℕ) : ℝ) / n) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => 1 + (j : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_nhds_zero_nat.const_mul (j : ℝ))
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  push_cast
  field_simp

private theorem q14 (u : ℕ → ℝ) {L : ℝ}
    (h : Tendsto (fun n : ℕ => u n / (n : ℝ)) atTop (𝓝 L)) (j : ℕ) :
    Tendsto (fun n : ℕ => u (n + j) / (n : ℝ)) atTop (𝓝 L) := by
  have ht : Tendsto (fun n : ℕ => u (n + j) / ((n + j : ℕ) : ℝ) *
          (((n + j : ℕ) : ℝ) / n)) atTop (𝓝 L) := by
    simpa only [Function.comp_def, mul_one] using (h.comp (tendsto_add_atTop_nat j)).mul (q17 j)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hj : ((n + j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n + j ≠ 0 by omega)
  field_simp

private theorem q10 {s : ℕ → ℕ} (hs : StrictMono s) (hpos : ∀ n, 0 < s (n + 1))
    (hgap : Tendsto (fun n : ℕ => ((s (n+1) : ℝ) - s n) / radius (s n)) atTop (𝓝 (8/3))) :
    ∀ᶠ n in atTop,
      ((s (n+1) : ℝ) - s n) / radius (s n) + q40 (s n) -
        ((radius (s (n+1)) : ℝ) / radius (s n)) * q40 (s (n+1)) ∈ ({0, 8} : Set ℝ) := by
  have hlt : ∀ᶠ n in atTop, ((s (n+1) : ℝ) - s n) / radius (s n) < 8 :=
    hgap.eventually_lt_const (by norm_num)
  filter_upwards [hlt, eventually_ge_atTop 1] with n hlt hn
  let r := radius (s n)
  let R := radius (s (n+1))
  have hsn : 0 < s n := by obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); exact hpos k
  obtain ⟨hr, _, hhi⟩ := q22 hsn
  have hlow := (q22 (hpos n)).2.1
  have hp : 0 < (r : ℝ) := by exact_mod_cast hr
  have hm : r ≤ R := q23 (hs.monotone (Nat.le_succ n))
  have hR : R ≤ r + 1 := by
    by_contra! hlarge
    have hx : r + 2 ≤ R := by omega
    have hy : q39 ((r + 1) + 1) ≤ s (n + 1) := (q26 hx).trans hlow
    rw [q24 (r+1) (Nat.succ_pos r)] at hy
    change s n < q39 (r + 1) at hhi
    have hgap' : 8 * r + s n ≤ s (n + 1) := by omega
    rw [div_lt_iff₀ hp] at hlt
    have hc : (8 : ℝ) * r + s n ≤ (s (n+1) : ℝ) := by exact_mod_cast hgap'
    linarith
  have hd := q32 hsn
  have hD := q32 (hpos n)
  change (r : ℝ) * q40 (s n) = (s n : ℝ) - q39 r + 1 at hd
  change (R : ℝ) * q40 (s (n+1)) = (s (n+1) : ℝ) - q39 R + 1 at hD
  suffices hEq : ((s (n+1) : ℝ) - s n) / r + q40 (s n) -
      ((R : ℝ) / r) * q40 (s (n+1)) = ((q39 R : ℝ) - q39 r) / r by
    change _ ∈ ({0, 8} : Set ℝ)
    rw [hEq]
    have hcases : R = r ∨ R = r + 1 := by omega
    rcases hcases with he | he
    · simp [he]
    · rw [he, q24 _ hr]
      push_cast
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      right
      field_simp [ne_of_gt hp]
      <;> ring
  field_simp [ne_of_gt hp]
  linear_combination hd - hD

private theorem q7 {s q : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    (hg : Tendsto (fun n : ℕ => ((s (n+1) : ℝ) - s n) / radius (s n)) atTop (𝓝 (8/3)))
    (hr : Tendsto (fun n : ℕ => (radius (s (n+1)) : ℝ) / radius (s n)) atTop (𝓝 1))
    (he : ∀ᶠ n in atTop,
      ((s (n+1) : ℝ) - s n) / radius (s n) + q40 (s n) -
        ((radius (s (n+1)) : ℝ) / radius (s n)) * q40 (s (n+1)) ∈ ({0, 8} : Set ℝ))
    {a b : ℝ} (ha : Tendsto (fun n => q40 (s (q n))) atTop (𝓝 a))
    (hb : Tendsto (fun n => q40 (s (q n+1))) atTop (𝓝 b)) : q29 a b := by
  have hc := ((hg.comp hq).add ha).sub ((hr.comp hq).mul hb)
  have hclosed : IsClosed ({0, 8} : Set ℝ) := ((Set.finite_singleton (8 : ℝ)).insert 0).isClosed
  have hmem := hclosed.mem_of_tendsto hc (hq.eventually he)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, one_mul] at hmem
  rcases hmem with hmem | hmem
  · left; linarith
  · right; linarith

private noncomputable def q33 (m n : ℕ) : ℝ × ℝ :=
  (((spiralCell m).1 : ℝ) / n, ((spiralCell m).2 : ℝ) / n)

private noncomputable def q41 (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (1/3), p.2 * (1/3))

private theorem q9 {m q : ℕ → ℕ} {a : ℝ}
    (hpos : ∀ᶠ n in atTop, 0 < m n)
    (ha : Tendsto (fun n => q40 (m n)) atTop (𝓝 a))
    (hr : Tendsto (fun n => (radius (m n) : ℝ) / q n) atTop (𝓝 (1/3))) :
    Tendsto (fun n => q33 (m n) (q n)) atTop (𝓝 (q41 (q20 a))) := by
  have hs : Tendsto (fun n => q38 (m n)) atTop (𝓝 (q20 a)) := by
    apply (continuous_squarePoint.continuousAt.tendsto.comp ha).congr'
    filter_upwards [hpos] with n hn
    exact (q31 hn).symm
  have hfst : Tendsto (fun n => (q38 (m n)).1) atTop (𝓝 (q20 a).1) :=
    continuous_fst.continuousAt.tendsto.comp hs
  have hsnd : Tendsto (fun n => (q38 (m n)).2) atTop (𝓝 (q20 a).2) :=
    continuous_snd.continuousAt.tendsto.comp hs
  apply ((hfst.mul hr).prodMk_nhds (hsnd.mul hr)).congr'
  filter_upwards [hpos] with n hn
  have hr' := (q22 hn).1
  have hp : (radius (m n) : ℝ) ≠ 0 := by exact_mod_cast hr'.ne'
  unfold q38 q33
  ext <;> dsimp
  all_goals field_simp

private theorem q3 {m q : ℕ → ℕ} {v : ℝ × ℝ}
    (hq : Tendsto q atTop atTop) (hm : ∀ᶠ n in atTop, 1 < m n)
    (hv : Tendsto (fun n => q33 (m n) (q n)) atTop (𝓝 v)) :
    Tendsto (fun n => q33 (m n - 1) (q n)) atTop (𝓝 v) := by
  apply hv.congr_dist
  have hupper : Tendsto (fun n => (q n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.comp hq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)) hupper
    (Eventually.of_forall fun n => dist_nonneg) ?_
  filter_upwards [hm, hq.eventually_ge_atTop 1] with n hn hq'
  have hp : 0 < (q n : ℝ) := by exact_mod_cast (show 0 < q n by omega)
  have hstep := q12 (show 0 < m n - 1 by omega)
  rw [show m n - 1 + 1 = m n by omega] at hstep
  rw [Prod.dist_eq, max_le_iff]
  constructor <;> simp only [q33, Real.dist_eq, ← sub_div, ← one_div,
    abs_div, abs_of_pos hp, div_le_div_iff_of_pos_right hp, ← Int.cast_sub, ← Int.cast_abs]
  · exact_mod_cast hstep.1
  · exact_mod_cast hstep.2

private theorem q18 (u v n : ℕ) :
    sq (q33 u n) (q33 v n) =
      (squaredDistance (spiralCell u) (spiralCell v) : ℝ) / (n : ℝ)^2 := by
  unfold sq q33 squaredDistance
  simp only [Int.cast_add, Int.cast_sub, Int.cast_pow]
  by_cases hn : (n : ℝ) = 0
  · simp [hn]
  · field_simp
    <;> ring

private theorem q35 (u v : ℝ × ℝ) : sq (q41 u) (q41 v) = sq u v / 9 := by
  unfold sq q41
  ring

private theorem q2 {s q d : ℕ → ℕ}
    (hs : IsNodeSequence s)
    (hd : ∀ᶠ n in atTop, 0 < d n)
    (hlarge : ∀ᶠ n in atTop, 1 < s (q n + 2) - s (q n + 1))
    {a b c : ℝ × ℝ}
    (ha : Tendsto (fun n => q33 (s (q n)) (d n)) atTop (𝓝 a))
    (hb : Tendsto (fun n => q33 (s (q n+1)) (d n)) atTop (𝓝 b))
    (hc : Tendsto (fun n => q33 (s (q n+2)) (d n)) atTop (𝓝 c))
    (hdenom : Tendsto d atTop atTop) :
    sq a c = sq b c := by
  have hm : ∀ᶠ n in atTop, 1 < s (q n + 2) := hlarge.mono (fun _ h => by omega)
  have hc' := q3 hdenom hm hc
  have hA := continuous_sq.continuousAt.tendsto.comp (ha.prodMk_nhds hc)
  have hB := continuous_sq.continuousAt.tendsto.comp (hb.prodMk_nhds hc)
  have hA' := continuous_sq.continuousAt.tendsto.comp (ha.prodMk_nhds hc')
  have hB' := continuous_sq.continuousAt.tendsto.comp (hb.prodMk_nhds hc')
  refine le_antisymm (le_of_tendsto_of_tendsto hA hB ?_) (le_of_tendsto_of_tendsto hB' hA' ?_)
  · filter_upwards [hd] with n hn
    change
      sq (q33 (s (q n)) (d n)) (q33 (s (q n+2)) (d n)) ≤
        sq (q33 (s (q n+1)) (d n)) (q33 (s (q n+2)) (d n))
    have hx := (hs.2.2 (q n)).1.2
    have hcast : (squaredDistance (spiralCell (s (q n+2))) (spiralCell (s (q n))) : ℝ) ≤
        (squaredDistance (spiralCell (s (q n+2))) (spiralCell (s (q n+1))) : ℝ) := by
      exact_mod_cast hx.le
    rw [q36 (q33 (s (q n)) (d n)), q36 (q33 (s (q n+1)) (d n)),
      q18, q18]
    exact div_le_div_of_nonneg_right hcast (by positivity)
  · filter_upwards [hd, hlarge] with n hn hlarge
    let p := s (q n+2) - 1
    have hl := hs.2.2 (q n)
    have hnot : ¬ (p ∈ {t | s (q n+1) < t ∧
      squaredDistance (spiralCell t) (spiralCell (s (q n))) <
        squaredDistance (spiralCell t) (spiralCell (s (q n+1)))}) := by
      intro h
      have := hl.2 h
      change s (q n+2) ≤ p at this
      dsimp [p] at this
      omega
    have hcast : (squaredDistance (spiralCell p) (spiralCell (s (q n+1))) : ℝ) ≤
        (squaredDistance (spiralCell p) (spiralCell (s (q n))) : ℝ) := by
      have hp : s (q n+1) < p := by dsimp [p]; omega
      have hb := not_lt.mp (fun h => hnot ⟨hp, h⟩)
      exact_mod_cast hb
    change sq (q33 (s (q n+1)) (d n)) (q33 p (d n)) ≤
      sq (q33 (s (q n)) (d n)) (q33 p (d n))
    rw [q36 (q33 (s (q n+1)) (d n)), q36 (q33 (s (q n)) (d n)),
      q18, q18]
    exact div_le_div_of_nonneg_right hcast (by positivity)

private theorem q19 (u v : ℕ → ℝ) {a b : ℝ}
    (hu : Tendsto (fun n : ℕ => u n / n) atTop (𝓝 a))
    (hv : Tendsto (fun n : ℕ => v n / n) atTop (𝓝 b)) (hb : b ≠ 0) :
    Tendsto (fun n : ℕ => u n / v n) atTop (𝓝 (a / b)) := by
  apply (hu.div hv hb).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  change (u n / (n : ℝ)) / (v n / (n : ℝ)) = u n / v n
  by_cases hz : v n = 0
  · simp [hz]
  · field_simp

private theorem impossible_limit (s : ℕ → ℕ) (hs : IsNodeSequence s)
    (hgap : Tendsto (fun n : ℕ => ((s (n + 1) - s n : ℕ) : ℝ) / (n + 1 : ℝ))
      atTop (𝓝 (8/9))) : False := by
  have hsmono : StrictMono s := by
    apply strictMono_nat_of_lt_succ
    intro n
    cases n with
    | zero => simpa [hs.1, hs.2.1]
    | succ n => exact (hs.2.2 n).1.1
  have hpos (n : ℕ) : 0 < s (n+1) := by
    have hh := hsmono (Nat.succ_pos n)
    simpa only [hs.1] using hh
  have hsub (n : ℕ) : ((s (n+1) - s n : ℕ) : ℝ) = (s (n+1) : ℝ) - s n :=
    Nat.cast_sub (hsmono.monotone (Nat.le_succ n))
  simp only [hsub] at hgap
  have hquad := q6 (fun n => (s n : ℝ)) (8/9) hgap
  norm_num at hquad
  have hR := q13 hpos hquad
  have hR₁ := q14 (fun n => (radius (s n) : ℝ)) hR 1
  have hRr := q19 (fun n => (radius (s (n+1)) : ℝ)) (fun n => (radius (s n) : ℝ))
    hR₁ hR (by norm_num)
  norm_num at hRr
  have hgapN : Tendsto (fun n : ℕ => ((s (n+1) : ℝ) - s n) / n) atTop (𝓝 (8/9)) := by
    have ht := hgap.mul (q17 1)
    simp only [mul_one] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    push_cast
    field_simp
  have hG := q19 (fun n => (s (n+1) : ℝ) - s n) (fun n => (radius (s n) : ℝ))
    hgapN hR (by norm_num)
  norm_num at hG
  have hPhase := q10 hsmono hpos hG
  have hlarge : ∀ᶠ n in atTop, 1 < s (n+1) - s n := by
    filter_upwards [hgapN.eventually_const_lt (show (1/2 : ℝ) < 8/9 by norm_num),
      eventually_ge_atTop 3] with n hh hn
    have hp : (3 : ℝ) ≤ n := by exact_mod_cast hn
    rw [lt_div_iff₀ (by linarith : (0 : ℝ) < n), ← hsub] at hh
    have hcast : (1 : ℝ) < (s (n+1) - s n : ℕ) := by linarith
    exact_mod_cast hcast
  let phases (n : ℕ) (j : Fin 4) := q40 (s (n + (j.val + 1)))
  have hph n : phases n ∈ Set.Icc (fun _ : Fin 4 => (0 : ℝ)) (fun _ => 8) := by
    constructor
    · intro j
      exact (q16 (hpos (n + j.val))).1
    · intro j
      exact (q16 (hpos (n + j.val))).2
  obtain ⟨x, hx, ψ, hψ, hxlim⟩ := isCompact_Icc.tendsto_subseq hph
  let q := fun n => ψ n + 1
  have hq : Tendsto q atTop atTop := (tendsto_add_atTop_nat 1).comp hψ.tendsto_atTop
  have hcl (j : Fin 4) : x j ∈ Set.Icc (0 : ℝ) 8 := ⟨hx.1 j, hx.2 j⟩
  have hqpos : ∀ᶠ n in atTop, 0 < q n := Eventually.of_forall (fun _ => by dsimp [q]; omega)
  have hφ (j : Fin 4) :
      Tendsto (fun n => q40 (s (q n + j.val))) atTop (𝓝 (x j)) := by
    have hχ := (continuous_apply j).continuousAt.tendsto.comp hxlim
    simpa [Function.comp_def, phases, q, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hχ
  have hxy0 : q29 (x 0) (x 1) :=
    q7 hq hG hRr hPhase (hφ 0) (hφ 1)
  have hq₁ : Tendsto (fun n => q n + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp hq
  have hq₂ : Tendsto (fun n => q n + 2) atTop atTop := (tendsto_add_atTop_nat 2).comp hq
  have hxy1 : q29 (x 1) (x 2) :=
    q7 hq₁ hG hRr hPhase (hφ 1) (hφ 2)
  have hxy2 : q29 (x 2) (x 3) :=
    q7 hq₂ hG hRr hPhase (hφ 2) (hφ 3)
  have hnormal (j : Fin 4) :
      Tendsto (fun n => q33 (s (q n + j.val)) (q n)) atTop
        (𝓝 (q41 (q20 (x j)))) := by
    refine q9 ?_ (hφ j) ?_
    · filter_upwards [hqpos] with n hn
      exact (hpos 0).trans_le (hsmono.monotone (by omega))
    · exact (q14 (fun n => (radius (s n) : ℝ)) hR j.val).comp hq
  have hl₁ : ∀ᶠ n in atTop, 1 < s (q n + 2) - s (q n + 1) := hq₁.eventually hlarge
  have hl₂ : ∀ᶠ n in atTop, 1 < s ((q n + 1) + 2) - s ((q n + 1) + 1) :=
    hq₂.eventually hlarge
  have he₁ := q2 hs hqpos hl₁ (hnormal 0) (hnormal 1) (hnormal 2) hq
  have he₂ := q2 hs hqpos hl₂ (hnormal 1) (hnormal 2) (hnormal 3) hq
  simp only [q35] at he₁ he₂
  exact q0 (hcl 0) (hcl 1) (hcl 2) (hcl 3)
    hxy0 hxy1 hxy2 (by linarith) (by linarith)

end OMA.A308629

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a308629.main) := by
  rintro ⟨s, hs, hg⟩
  exact OMA.A308629.impossible_limit s hs hg
