import OMAStatements.S_arxiv_2211_07974

open Set MeasureTheory ENNReal
open scoped ENNReal NNReal

namespace OMA.MorreyWells

open OMA.S_arxiv_2211_07974

abbrev Line := Fin 1 → ℝ

def box (a b : ℝ) : Set Line := Icc (fun _ => a) (fun _ => b)

lemma mem_box {a b : ℝ} {x : Line} : x ∈ box a b ↔ a ≤ x 0 ∧ x 0 ≤ b := by
  constructor
  · intro hx
    exact ⟨hx.1 0, hx.2 0⟩
  · rintro ⟨ha, hb⟩
    exact ⟨fun i => by have : i = 0 := Subsingleton.elim _ _; simpa only [this] using ha,
      fun i => by have : i = 0 := Subsingleton.elim _ _; simpa only [this] using hb⟩

lemma box_meas (a b : ℝ) : MeasurableSet (box a b) := measurableSet_Icc

lemma box_vol (a b : ℝ) : volume (box a b) = ENNReal.ofReal (b - a) := by
  simp [box, Real.volume_Icc_pi]

lemma box_cube {a b : ℝ} (h : a < b) : box a b ∈ cubes 0 := by
  refine ⟨fun _ => a, b-a, sub_pos.mpr h, ?_⟩
  have he : a + (b-a) = b := by ring
  simp only [box, he]

lemma cube_box {s : Set Line} (hs : s ∈ cubes 0) :
    ∃ a b : ℝ, a < b ∧ s = box a b := by
  obtain ⟨u, l, hl, rfl⟩ := hs
  have he : (fun _ : Fin 1 => u 0) = u := by
    funext i
    congr 1
    exact Subsingleton.elim (α := Fin 1) _ _
  refine ⟨u 0, u 0 + l, by linarith, ?_⟩
  simp only [box]
  rw [he]
  congr 1
  funext i
  exact congrArg (fun k : Fin 1 => u k + l) (Subsingleton.elim (α := Fin 1) i 0)

def center (j : ℕ) : ℝ := 4 * (j : ℝ)^2

lemma center_gap {i j : ℕ} (h : i < j) : 4 ≤ center j - center i := by
  have h₁ : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  have h₂ : (0 : ℝ) ≤ i := by positivity
  have h₃ : (i : ℝ) + 1 ≤ (j : ℝ) + i := by linarith
  have hh := mul_le_mul h₁ (show (1 : ℝ) ≤ (j : ℝ) + i by linarith) (by norm_num)
    (show (0 : ℝ) ≤ j by positivity)
  have hh' := mul_nonneg (show (0 : ℝ) ≤ (j : ℝ) - i - 1 by linarith)
    (show (0 : ℝ) ≤ (j : ℝ) + i by positivity)
  unfold center
  nlinarith

lemma center_sep {i j : ℕ} (h : i ≠ j) : 4 ≤ |center i - center j| := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [abs_sub_comm]
    exact (center_gap h).trans (le_abs_self _)
  · exact (center_gap h).trans (le_abs_self _)

-- The centers have quadratic spacing. Each well agrees with a power of
-- the distance to its center until that distance reaches one.
noncomputable def weight (x : Line) : ℝ≥0∞ :=
  ⨅ j : ℕ, ENNReal.ofReal (min 1 |x 0 - center j|) ^ (9 / 8 : ℝ)

lemma weight_meas : Measurable weight := by
  apply Measurable.iInf
  intro j
  apply (ENNReal.continuous_rpow_const (y := 9/8)).measurable.comp
  apply Measurable.ennreal_ofReal
  exact measurable_const.min ((measurable_pi_apply 0).sub_const _).abs

lemma weight_le (x : Line) (j : ℕ) :
    weight x ≤ ENNReal.ofReal (min 1 |x 0 - center j|) ^ (9 / 8 : ℝ) :=
  iInf_le _ j

lemma weight_le_one (x : Line) : weight x ≤ 1 := by
  refine (weight_le x 0).trans ?_
  simpa using ENNReal.rpow_le_rpow
    (ENNReal.ofReal_le_ofReal (min_le_left (1 : ℝ) |x 0 - center 0|))
    (by norm_num : (0 : ℝ) ≤ 9/8)

lemma weight_one {x : Line} (h : ∀ j, 1 ≤ |x 0 - center j|) : weight x = 1 := by
  apply le_antisymm (weight_le_one x)
  apply le_iInf
  intro j
  simp [min_eq_left (h j)]

lemma weight_near {x : Line} {j : ℕ} (h : |x 0 - center j| ≤ 3) :
    weight x = ENNReal.ofReal (min 1 |x 0 - center j|) ^ (9 / 8 : ℝ) := by
  apply le_antisymm (weight_le x j)
  apply le_iInf
  intro i
  by_cases hi : i = j
  · simp [hi]
  · have hs := center_sep hi
    have ht := abs_sub_le (center i) (x 0) (center j)
    rw [abs_sub_comm (center i) (x 0)] at ht
    have h₁ : 1 ≤ |x 0 - center i| := by linarith
    simp only [min_eq_left h₁, ENNReal.ofReal_one, one_rpow]
    simpa using ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal (min_le_left (1 : ℝ) |x 0 - center j|))
      (by norm_num : (0 : ℝ) ≤ 9/8)

lemma weight_loc : locIntegrable volume (cubes 0) weight := by
  refine ⟨weight_meas, ?_⟩
  intro s hs
  obtain ⟨a, b, _, rfl⟩ := cube_box hs
  calc
    _ ≤ ∫⁻ _ in box a b, (1 : ℝ≥0∞) := lintegral_mono weight_le_one
    _ < ∞ := by rw [setLIntegral_const, one_mul, box_vol]; exact ENNReal.ofReal_lt_top

lemma box_inter_vol_le (a b c d : ℝ) :
    volume (box a b ∩ box c d) ≤ min (volume (box a b)) (volume (box c d)) :=
  le_min (measure_mono inter_subset_left) (measure_mono inter_subset_right)

lemma min_vol_power (x y : ℝ≥0∞) : min x y ≤ x ^ (3/4 : ℝ) * y ^ (1/4 : ℝ) := by
  calc
    min x y = (min x y) ^ (3/4 : ℝ) * (min x y) ^ (1/4 : ℝ) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    _ ≤ _ := mul_le_mul' (ENNReal.rpow_le_rpow (min_le_left ..) (by norm_num))
      (ENNReal.rpow_le_rpow (min_le_right ..) (by norm_num))

lemma square_eq_rpow (z : ℝ≥0∞) : z ^ (2 : ℝ) = z ^ (2 : ℕ) := by
  simpa only [Nat.cast_ofNat] using ENNReal.rpow_natCast z 2

lemma mul_le_mul_left' {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) :
    c*a ≤ c*b := mul_le_mul' le_rfl h

lemma mul_le_mul_right' {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) :
    a*c ≤ b*c := mul_le_mul' h le_rfl

lemma int_const_upper {s : Set Line} (hs : MeasurableSet s) {g : Line → ℝ≥0∞}
    {B : ℝ≥0∞} (h : ∀ x ∈ s, g x ≤ B) :
    (∫⁻ x in s, g x) ≤ B * volume s := by
  rw [← setLIntegral_const]
  exact lintegral_mono_ae ((ae_restrict_mem hs).mono h)

lemma localL1 {f : Line → ℝ≥0∞} (hf : Measurable f)
    (he : energyBound volume (cubes 0) 2 (1/4) weight f 1)
    {a b : ℝ} (hab : a < b) {s : Set Line} (hs : MeasurableSet s) (hsub : s ⊆ box a b)
    {B : ℝ≥0∞} (hB : B ≠ 0) (hBt : B ≠ ∞) (h : ∀ x ∈ s, B ≤ weight x) :
    (∫⁻ x in s, f x) ≤ (ENNReal.ofReal (b-a)) ^ (5/8 : ℝ) / B ^ (1/2 : ℝ) := by
  have hfm : Measurable (fun x => f x ^ (2 : ℝ)) :=
    (ENNReal.continuous_rpow_const (y := 2)).measurable.comp hf
  have hb : (∫⁻ x in s, f x ^ (2 : ℝ)) * B ≤ (ENNReal.ofReal (b-a)) ^ (1/4 : ℝ) := by
    rw [← lintegral_mul_const B hfm]
    calc
      _ ≤ ∫⁻ x in s, f x ^ (2 : ℝ) * weight x :=
        lintegral_mono_ae ((ae_restrict_mem hs).mono (fun x hx => mul_le_mul_left' (h x hx) _))
      _ ≤ ∫⁻ x in box a b, f x ^ (2 : ℝ) * weight x := lintegral_mono_set hsub
      _ ≤ _ := by
        have hbox : (∫⁻ x in box a b, f x ^ (2 : ℝ) * weight x) ≤
            1 * volume (box a b) ^ (1/4 : ℝ) := he (box a b) (box_cube hab)
        rwa [one_mul, box_vol] at hbox
  have hc := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict s)
    Real.HolderConjugate.two_two hf.aemeasurable (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
  simp only [Pi.mul_apply, mul_one, one_rpow, setLIntegral_const, one_mul] at hc
  change (∫⁻ x in s, f x) ≤ _ at hc
  refine hc.trans ?_
  have hd := (ENNReal.le_div_iff_mul_le (Or.inl hB) (Or.inl hBt)).mpr hb
  have hv : volume s ≤ ENNReal.ofReal (b-a) := by simpa only [box_vol] using measure_mono (μ := volume) hsub
  refine (mul_le_mul' (ENNReal.rpow_le_rpow hd (by norm_num))
    (ENNReal.rpow_le_rpow hv (by norm_num))).trans_eq ?_
  rw [ENNReal.div_rpow_of_nonneg _ _ (by norm_num), ENNReal.div_eq_inv_mul,
    ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
  congr 2
  norm_num

lemma volume_biUnion_le {α : Type*} (F : Finset α) (s : α → Set Line)
    (f : Line → ℝ≥0∞) :
    (∫⁻ x in ⋃ j ∈ F, s j, f x) ≤ ∑ j ∈ F, ∫⁻ x in s j, f x := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert j F hj ih =>
    rw [Finset.sum_insert hj, Finset.set_biUnion_insert]
    exact (lintegral_union_le _ _ _).trans (add_le_add_right ih _)

noncomputable def hits (a b : ℝ) : Finset ℕ :=
  (Finset.range (⌈max 0 (b+1) + 1⌉₊)).filter (fun j => a-1 ≤ center j ∧ center j ≤ b+1)

lemma mem_hits {a b : ℝ} {j : ℕ} : j ∈ hits a b ↔ a-1 ≤ center j ∧ center j ≤ b+1 := by
  classical
  simp only [hits, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro hj
  apply Nat.lt_ceil.mpr
  have hb : (j : ℝ) ≤ center j := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · norm_num [center]
    · have h' : (1 : ℝ) ≤ j := by exact_mod_cast h
      unfold center
      nlinarith
  linarith [hb.trans (hj.2.trans (le_max_right 0 (b+1)))]

lemma hits_card_small {a b : ℝ} (h : b-a ≤ 1) : (hits a b).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi j hj
  by_contra hn
  have hi' := mem_hits.mp hi
  have hj' := mem_hits.mp hj
  have hsep := center_sep hn
  rw [le_abs] at hsep
  rcases hsep with hsep | hsep <;> linarith [hi'.1, hi'.2, hj'.1, hj'.2]

lemma hits_card_large {a b : ℝ} (h : 1 ≤ b-a) :
    ((hits a b).card : ℝ) ≤ 2 * Real.sqrt (b-a) := by
  classical
  by_cases hne : (hits a b).Nonempty
  · let i := (hits a b).min' hne
    let d := Real.sqrt (b-a)
    have hd : 0 ≤ d := Real.sqrt_nonneg _
    have hd1 : 1 ≤ d := by simpa [d] using Real.sqrt_le_sqrt h
    have hds : d^2 = b-a := Real.sq_sqrt (by linarith)
    have hsub : hits a b ⊆ Finset.Ico i (i + (⌊d⌋₊+1)) := by
      intro j hj
      have hij : i ≤ j := Finset.min'_le _ _ hj
      have hi' := mem_hits.mp (Finset.min'_mem _ hne)
      have hj' := mem_hits.mp hj
      have hc : (i : ℝ) ≤ j := by exact_mod_cast hij
      have hc₀ : (0 : ℝ) ≤ i := by positivity
      have hdif : (j : ℝ) - i ≤ d := by
        by_contra! hlt
        have hsq := mul_pos (sub_pos.mpr hlt) (show 0 < (j : ℝ)-i+d by linarith)
        have hprod := mul_nonneg hc₀ (sub_nonneg.mpr hc)
        unfold center at hi' hj'
        nlinarith [hi'.1, hj'.2]
      have hfloor : j - i ≤ ⌊d⌋₊ := Nat.le_floor (by rwa [Nat.cast_sub hij])
      exact Finset.mem_Ico.mpr ⟨hij, by omega⟩
    have hk := Finset.card_le_card hsub
    rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hk
    have hk' : ((hits a b).card : ℝ) ≤ (⌊d⌋₊ : ℕ) + 1 := by exact_mod_cast hk
    linarith [Nat.floor_le hd]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne, Real.sqrt_nonneg]

lemma cover_hits {a b : ℝ} {x : Line} (hx : x ∈ box a b)
    {j : ℕ} (hj : |x 0 - center j| ≤ 1) : j ∈ hits a b := by
  have hx' := mem_box.mp hx
  obtain ⟨h₁, h₂⟩ := abs_le.mp hj
  exact mem_hits.mpr ⟨by linarith [hx'.1], by linarith [hx'.2]⟩

def around (j : ℕ) (r : ℝ) : Set Line := box (center j-r) (center j+r)

lemma mem_around {j : ℕ} {r : ℝ} {x : Line} : x ∈ around j r ↔ |x 0-center j| ≤ r := by
  rw [around, mem_box, abs_le]
  constructor <;> rintro ⟨ha,hb⟩ <;> exact ⟨by linarith, by linarith⟩

noncomputable def wellK : ℝ≥0∞ :=
  ((2 : ℝ≥0∞) ^ (5/8 : ℝ) / ((1/6 : ℝ≥0∞) ^ (9/16 : ℝ))) *
    (1 - (1/2 : ℝ≥0∞) ^ (1/16 : ℝ))⁻¹

lemma wellK_finite : wellK < ∞ := by
  unfold wellK
  have hhalf : (1/2 : ℝ≥0∞) < 1 := by norm_num
  have hq := ENNReal.rpow_lt_rpow hhalf (by norm_num : (0 : ℝ) < 1/16)
  rw [one_rpow] at hq
  apply ENNReal.mul_lt_top
  · rw [ENNReal.div_eq_inv_mul]
    apply ENNReal.mul_lt_top
    · exact ENNReal.inv_lt_top.mpr (ENNReal.rpow_pos (by norm_num) (by norm_num))
    · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by norm_num)
  · exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hq)

lemma shell_bound {f : Line → ℝ≥0∞} (hf : Measurable f)
    (he : energyBound volume (cubes 0) 2 (1/4) weight f 1)
    (j : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 3) :
    (∫⁻ x in around j t \ around j (t/2), f x) ≤
      ((2 : ℝ≥0∞) ^ (5/8 : ℝ) / ((1/6 : ℝ≥0∞) ^ (9/16 : ℝ))) *
        (ENNReal.ofReal t) ^ (1/16 : ℝ) := by
  let B := ENNReal.ofReal (t/6) ^ (9/8 : ℝ)
  have hB : B ≠ 0 := (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by linarith)) ofReal_ne_top).ne'
  have hBt : B ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ofReal_ne_top
  have hlocal := localL1 hf he (a := center j-t) (b := center j+t) (by linarith)
    ((box_meas _ _).diff (box_meas _ _)) sdiff_subset hB hBt
    (by
      intro x hx
      have hs := mem_around.mp hx.1
      have ht₂ : t/2 < |x 0-center j| := lt_of_not_ge (fun hh => hx.2 (mem_around.mpr hh))
      rw [weight_near (hs.trans ht')]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_min (by linarith) (by linarith)))
        (by norm_num))
  refine hlocal.trans_eq ?_
  have hlen : center j+t-(center j-t) = 2*t := by ring
  dsimp only [B]
  rw [hlen, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    show t/6 = (1/6)*t by ring, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/6),
    ← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 5/8),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ (9/8)*(1/2))]
  have hconst : ENNReal.ofReal (1/6) = (1/6 : ℝ≥0∞) := by norm_num [ENNReal.ofReal_div_of_pos]
  rw [hconst]
  norm_num only [ENNReal.ofReal_ofNat, show (9/8 : ℝ)*(1/2) = 9/16 by norm_num]
  rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv
    (Or.inl (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne')
    (Or.inl (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by norm_num))),
    ENNReal.div_eq_inv_mul]
  have hr := ENNReal.rpow_sub (x := ENNReal.ofReal t) (5/8) (9/16)
    (ENNReal.ofReal_pos.mpr ht).ne' ofReal_ne_top
  rw [show (5/8 : ℝ) - 9/16 = 1/16 by norm_num, ENNReal.div_eq_inv_mul] at hr
  rw [hr, ENNReal.div_eq_inv_mul]
  ac_rfl

-- On each shell the energy bound controls the unweighted integral.
-- Its upper bound decays as the sixteenth root of the shell radius.
lemma well_integral {f : Line → ℝ≥0∞} (hf : Measurable f)
    (he : energyBound volume (cubes 0) 2 (1/4) weight f 1)
    (j : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 3) :
    (∫⁻ x in around j r, f x) ≤ wellK * ENNReal.ofReal r ^ (1/16 : ℝ) := by
  let t (i : ℕ) : ℝ := r * (1/2)^i
  let S (i : ℕ) := around j (t i) \ around j (t (i+1))
  have ht (i : ℕ) : 0 < t i := by dsimp [t]; positivity
  have htt (i : ℕ) : t i ≤ r := by
    simpa [t] using mul_le_mul_of_nonneg_left
      (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) (n := i)) hr.le
  have tc (i : ℕ) : t (i+1) = t i / 2 := by dsimp [t]; rw [pow_succ]; ring
  have hcover : around j r ⊆ box (center j) (center j) ∪ ⋃ i, S i := by
    intro x hx
    by_cases h0 : x 0 = center j
    · exact Or.inl (mem_box.mpr ⟨h0.ge, h0.le⟩)
    · have hd : 0 < |x 0-center j| := abs_pos.mpr (sub_ne_zero.mpr h0)
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
        (div_pos hd hr) (by norm_num : (1/2 : ℝ) < 1)
      have hex : ∃ n, t n < |x 0-center j| := ⟨n, by
        dsimp [t]
        have := (lt_div_iff₀ hr).mp hn
        nlinarith only [this]⟩
      have hn' := Nat.find_spec hex
      cases hfind : Nat.find hex with
      | zero =>
        rw [hfind] at hn'
        have hh := mem_around.mp hx
        simp [t] at hn'
        linarith
      | succ k =>
        right
        apply mem_iUnion.mpr
        refine ⟨k, mem_around.mpr ?_, fun h => ?_⟩
        · exact le_of_not_gt (Nat.find_min hex (by omega))
        · rw [hfind] at hn'
          exact hn'.not_ge (mem_around.mp h)
  have hnull : volume (box (center j) (center j)) = 0 := by simp [box_vol]
  calc
    _ ≤ (∫⁻ x in box (center j) (center j), f x) + (∫⁻ x in ⋃ i, S i, f x) :=
      (lintegral_mono_set hcover).trans (lintegral_union_le _ _ _)
    _ ≤ ∑' i, ∫⁻ x in S i, f x := by
      rw [Measure.restrict_eq_zero.mpr hnull, lintegral_zero_measure, zero_add]
      exact lintegral_iUnion_le _ _
    _ ≤ ∑' i : ℕ, (((2 : ℝ≥0∞) ^ (5/8 : ℝ) / ((1/6 : ℝ≥0∞) ^ (9/16 : ℝ))) *
          ENNReal.ofReal r ^ (1/16 : ℝ)) * ((1/2 : ℝ≥0∞) ^ (1/16 : ℝ)) ^ i := by
      apply ENNReal.tsum_le_tsum
      intro i
      have hh := shell_bound hf he j (ht i) ((htt i).trans hr')
      dsimp only [S]
      rw [tc]
      refine hh.trans_eq ?_
      dsimp [t]
      rw [ENNReal.ofReal_mul hr.le, ENNReal.ofReal_pow (by norm_num),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul, mul_comm (i : ℝ) (1/16 : ℝ), ENNReal.rpow_mul,
        ENNReal.rpow_natCast, mul_assoc]
      congr 3
      norm_num [ENNReal.ofReal_div_of_pos]
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, wellK]; ac_rfl

noncomputable def testK : ℝ≥0∞ := 1 + 3 * wellK

noncomputable def testD : ℝ≥0∞ := (4 : ℝ≥0∞) ^ (9/8 : ℝ)

lemma testK_finite : testK < ∞ :=
  ENNReal.add_lt_top.mpr ⟨by norm_num, ENNReal.mul_lt_top (by norm_num) wellK_finite⟩

lemma testD_ge_one : 1 ≤ testD := by
  unfold testD
  simpa using ENNReal.rpow_le_rpow (by norm_num : (1 : ℝ≥0∞) ≤ 4)
    (by norm_num : (0 : ℝ) ≤ 9/8)

lemma testK_ge_one : 1 ≤ testK := le_self_add

lemma large_int {f : Line → ℝ≥0∞} (hf : Measurable f)
    (he : energyBound volume (cubes 0) 2 (1/4) weight f 1)
    {a b : ℝ} (hl : 1 ≤ b-a) :
    (∫⁻ x in box a b, f x) ≤ testK * ENNReal.ofReal (b-a) ^ (5/8 : ℝ) := by
  let U := ⋃ j ∈ hits a b, around j 1
  let T := box a b \ U
  have hTm : MeasurableSet T :=
    (box_meas _ _).diff ((hits a b).measurableSet_biUnion (fun _ _ => box_meas _ _))
  have hT : ∀ x ∈ T, (1 : ℝ≥0∞) ≤ weight x := by
    intro x hx
    apply (weight_one (fun j => ?_)).ge
    by_contra! h
    exact hx.2 (mem_iUnion₂.mpr ⟨j, cover_hits hx.1 h.le, mem_around.mpr h.le⟩)
  have ht := localL1 hf he (a := a) (b := b) (by linarith) hTm sdiff_subset
    (by norm_num) (by norm_num) hT
  simp only [one_rpow, div_one] at ht
  have hsum : (∫⁻ x in U, f x) ≤ ((hits a b).card : ℝ≥0∞) * wellK := by
    refine (volume_biUnion_le _ _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro j _
    simpa using well_integral hf he j (r := 1) (by norm_num) (by norm_num)
  have hh : ((hits a b).card : ℝ≥0∞) ≤ 2 * ENNReal.ofReal (b-a) ^ (5/8 : ℝ) := by
    have hc := ENNReal.ofReal_le_ofReal (hits_card_large hl)
    rw [ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_ofNat, Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (by linarith : 0 ≤ b-a) (by norm_num)] at hc
    have hL : 1 ≤ ENNReal.ofReal (b-a) := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hl
    exact hc.trans (mul_le_mul_left' (ENNReal.rpow_le_rpow_of_exponent_le hL
      (by norm_num : (1/2 : ℝ) ≤ 5/8)) _)
  have hsub : box a b ⊆ T ∪ U := by
    intro x hx
    by_cases h : x ∈ U
    · exact Or.inr h
    · exact Or.inl ⟨hx,h⟩
  calc
    _ ≤ (∫⁻ x in T, f x) + (∫⁻ x in U, f x) :=
      (lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)
    _ ≤ ENNReal.ofReal (b-a) ^ (5/8 : ℝ) +
        (2 * ENNReal.ofReal (b-a) ^ (5/8 : ℝ)) * wellK :=
      add_le_add ht (hsum.trans (mul_le_mul_right' hh _))
    _ ≤ _ := by
      unfold testK
      rw [add_mul, one_mul]
      refine add_le_add_right ?_ _
      calc
        (2 * ENNReal.ofReal (b-a) ^ (5/8 : ℝ)) * wellK =
            2 * wellK * ENNReal.ofReal (b-a) ^ (5/8 : ℝ) := by ac_rfl
        _ ≤ _ := mul_le_mul_right' (mul_le_mul_right' (by norm_num) _) _

lemma average_local {f : Line → ℝ≥0∞} (hf : Measurable f)
    (he : energyBound volume (cubes 0) 2 (1/4) weight f 1)
    {a b : ℝ} (hab : a < b) :
    ∃ B : ℝ≥0∞, B ≠ 0 ∧ B ≠ ∞ ∧ (∀ x ∈ box a b, weight x ≤ testD * B) ∧
      (∫⁻ x in box a b, f x) ≤ testK * ENNReal.ofReal (b-a) ^ (5/8 : ℝ) / B ^ (1/2 : ℝ) := by
  by_cases hl : 1 ≤ b-a
  · refine ⟨1, by norm_num, by norm_num, ?_, ?_⟩
    · intro x _
      simpa using (weight_le_one x).trans testD_ge_one
    · simpa using large_int hf he hl
  have hl' : b-a ≤ 1 := (lt_of_not_ge hl).le
  by_cases hne : (hits a b).Nonempty
  · obtain ⟨j,hj⟩ := hne
    obtain ⟨hja,hjb⟩ := mem_hits.mp hj
    have hdist (x : Line) (hx : x ∈ box a b) : |x 0-center j| ≤ 3 := by
      obtain ⟨ha,hb⟩ := mem_box.mp hx
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    by_cases hnear : |a-center j| ≤ 2*(b-a)
    · let L := ENNReal.ofReal (b-a)
      have hL : 0 < L := ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
      let B := L ^ (9/8 : ℝ)
      have hsub : box a b ⊆ around j (3*(b-a)) := by
        intro x hx
        have hx' := mem_box.mp hx
        have hh := abs_sub_le (x 0) a (center j)
        rw [abs_of_nonneg (sub_nonneg.mpr hx'.1)] at hh
        exact mem_around.mpr (by linarith [hx'.2])
      refine ⟨B, (ENNReal.rpow_pos hL ofReal_ne_top).ne',
        ENNReal.rpow_ne_top_of_nonneg (by norm_num) ofReal_ne_top, ?_, ?_⟩
      · intro x hx
        refine (weight_le x j).trans ?_
        have hh : min 1 |x 0-center j| ≤ 4*(b-a) :=
          (min_le_right ..).trans ((mem_around.mp (hsub hx)).trans (by linarith))
        have hm := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hh)
          (by norm_num : (0 : ℝ) ≤ 9/8)
        simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat,
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 9/8), B, testD, L] using hm
      · have hb := (lintegral_mono_set (f := f) hsub).trans
          (well_integral hf he j (by linarith) (by linarith))
        have hid : L ^ (5/8 : ℝ) / B ^ (1/2 : ℝ) = L ^ (1/16 : ℝ) := by
          dsimp only [B]
          rw [← ENNReal.rpow_mul, show (9/8 : ℝ)*(1/2) = 9/16 by norm_num,
            ← ENNReal.rpow_sub _ _ hL.ne' ofReal_ne_top]
          norm_num
        change _ ≤ testK * L ^ (5/8 : ℝ) / B ^ (1/2 : ℝ)
        rw [mul_div_assoc, hid]
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat,
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1/16), ← mul_assoc] at hb
        refine hb.trans (mul_le_mul_right' ?_ _)
        unfold testK
        refine le_trans (mul_le_mul_left' (b := 3) ?_ _) ?_
        · simpa using ENNReal.rpow_le_rpow_of_exponent_le
            (by norm_num : (1 : ℝ≥0∞) ≤ 3) (by norm_num : (1/16 : ℝ) ≤ 1)
        · rw [mul_comm wellK]
          exact le_add_self
    · let d := |a-center j|
      let m := min 1 (d/2)
      let B := ENNReal.ofReal m ^ (9/8 : ℝ)
      have hd : 2*(b-a) < d := lt_of_not_ge hnear
      have hm : 0 < m := lt_min (by norm_num) (by linarith)
      have hB := ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hm) ofReal_ne_top
        (p := (9/8 : ℝ))
      have hBt : B ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ofReal_ne_top
      have hcmp (x : Line) (hx : x ∈ box a b) : d/2 ≤ |x 0-center j| ∧ |x 0-center j| ≤ 2*d := by
        have hx' := mem_box.mp hx
        have ht := abs_sub_le (x 0) a (center j)
        have ht' := abs_sub_le a (x 0) (center j)
        rw [abs_sub_comm a (x 0), abs_of_nonneg (sub_nonneg.mpr hx'.1)] at ht'
        rw [abs_of_nonneg (sub_nonneg.mpr hx'.1)] at ht
        exact ⟨by dsimp [d] at *; linarith [hx'.2], by dsimp [d] at *; linarith [hx'.2]⟩
      refine ⟨B, hB.ne', hBt, ?_, ?_⟩
      · intro x hx
        have hu : min 1 |x 0-center j| ≤ 4*m := by
          dsimp [m]
          by_cases h : d/2 ≤ 1
          · rw [min_eq_right h]
            linarith [min_le_right (1 : ℝ) |x 0-center j|, (hcmp x hx).2]
          · rw [min_eq_left (le_of_not_ge h)]
            linarith [min_le_left (1 : ℝ) |x 0-center j|]
        have hh := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hu)
          (by norm_num : (0 : ℝ) ≤ 9/8)
        exact (weight_le x j).trans (by
          simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat,
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 9/8), B, testD] using hh)
      · refine (localL1 hf he hab (box_meas a b) (Subset.rfl) hB.ne' hBt ?_).trans ?_
        · intro x hx
          rw [weight_near (hdist x hx)]
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (min_le_min le_rfl (hcmp x hx).1))
            (by norm_num)
        · gcongr
          simpa only [one_mul] using mul_le_mul_right' testK_ge_one (ENNReal.ofReal (b-a) ^ (5/8 : ℝ))
  · have hw (x : Line) (hx : x ∈ box a b) : weight x = 1 := by
      apply weight_one
      intro j
      by_contra! hj
      exact hne ⟨j, cover_hits hx hj.le⟩
    refine ⟨1, by norm_num, by norm_num, ?_, ?_⟩
    · intro x _
      simpa using (weight_le_one x).trans testD_ge_one
    · have hloc := localL1 hf he hab (box_meas a b) Subset.rfl (B := 1)
        (by norm_num) (by norm_num) (fun x hx => (hw x hx).ge)
      simpa only [one_rpow, div_one, one_mul] using hloc.trans
        (by simpa only [one_rpow, div_one, one_mul] using
          mul_le_mul_right' testK_ge_one (ENNReal.ofReal (b-a) ^ (5/8 : ℝ)))

lemma test_square (K B L : ℝ≥0∞) (hb : B ≠ 0) (hbt : B ≠ ∞)
    (hl : L ≠ 0) (hlt : L ≠ ∞) :
    ((K * L ^ (5/8 : ℝ) / B ^ (1/2 : ℝ)) / L) ^ (2 : ℝ) * B *
      L ^ (3/4 : ℝ) = K ^ (2 : ℝ) := by
  rw [ENNReal.div_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.div_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, show (1/2 : ℝ)*2 = 1 by norm_num, ENNReal.rpow_one,
    show (5/8 : ℝ)*2 = 5/4 by norm_num]
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  have hi : B⁻¹ * B = 1 := by rw [mul_comm, ENNReal.mul_inv_cancel hb hbt]
  have hg : (L ^ (2 : ℝ))⁻¹ * L ^ (5/4 : ℝ) * L ^ (3/4 : ℝ) = 1 := by
    rw [mul_assoc, ← ENNReal.rpow_add (x := L) (5/4) (3/4) hl hlt,
      show (5/4 : ℝ)+(3/4)=2 by norm_num, mul_comm, ENNReal.mul_inv_cancel
        (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hl) hlt).ne'
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hlt)]
  calc
    _ = K ^ (2 : ℝ) * (B⁻¹*B) * ((L ^ (2 : ℝ))⁻¹ * L ^ (5/4 : ℝ) * L ^ (3/4 : ℝ)) := by ac_rfl
    _ = _ := by rw [hi, hg, mul_one, mul_one]

lemma weight_testing : testing volume (cubes 0) 2 (1/4) weight := by
  let C := testK ^ (2 : ℝ) * testD
  have hC : C ≠ ∞ := (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) testK_finite.ne)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 9/8) (by norm_num))).ne
  refine ⟨C.toNNReal, ?_⟩
  intro s hs f hf _ he q hq
  obtain ⟨a,b,hab,rfl⟩ := cube_box hs
  obtain ⟨c,d,hcd,rfl⟩ := cube_box hq
  obtain ⟨B,hB,hBt,hw,hi⟩ := average_local hf.1 he hab
  let A := avg volume (box a b) f
  let L := ENNReal.ofReal (b-a)
  have hL : L ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  have ha : A ≤ (testK * L ^ (5/8 : ℝ) / B ^ (1/2 : ℝ)) / L := by
    dsimp only [A, avg]
    rw [box_vol]
    exact mul_le_mul_right' hi _
  let G := A ^ (2 : ℝ) * (testD * B)
  have hbound :
      (∫⁻ x in box c d, ((box a b).indicator (fun _ => A) x) ^ (2 : ℝ) * weight x)
        ≤ G * volume (box a b ∩ box c d) := by
    calc
      _ ≤ ∫⁻ x in box c d, (box a b).indicator (fun _ => G) x := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ box a b
        · simpa only [indicator_of_mem hx] using mul_le_mul_left' (hw x hx) (A ^ (2 : ℝ))
        · simp [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ = _ := by rw [lintegral_indicator (box_meas _ _), setLIntegral_const,
        Measure.restrict_apply (box_meas _ _)]
  rw [ENNReal.coe_toNNReal hC]
  change _ ≤ C * volume (box c d) ^ (1/4 : ℝ)
  refine hbound.trans ?_
  have hvol := (box_inter_vol_le a b c d).trans (min_vol_power _ _)
  have hg : G * L ^ (3/4 : ℝ) ≤ C := by
    have hh := ENNReal.rpow_le_rpow ha (by norm_num : (0 : ℝ) ≤ 2)
    calc
      _ = A ^ (2 : ℝ) * B * L ^ (3/4 : ℝ) * testD := by dsimp [G]; ac_rfl
      _ ≤ ((testK * L ^ (5/8 : ℝ) / B ^ (1/2 : ℝ)) / L) ^ (2 : ℝ) * B *
            L ^ (3/4 : ℝ) * testD := by gcongr
      _ = _ := by rw [test_square _ _ _ hB hBt hL ofReal_ne_top]
  calc
    _ ≤ G * (volume (box a b) ^ (3/4 : ℝ) * volume (box c d) ^ (1/4 : ℝ)) :=
      mul_le_mul_left' hvol _
    _ ≤ _ := by rw [← mul_assoc, box_vol]; exact mul_le_mul_right' hg _

-- The input uses the first m^8 wells, with a small constant pulse at
-- each center. A two-unit interval carries its average to a region of weight one.
def scale (m : ℕ) : ℝ := 2 * m

noncomputable def rad (m : ℕ) : ℝ := 1 / scale m ^ 16

noncomputable def amp (m : ℕ) : ℝ≥0∞ := ENNReal.ofReal (scale m ^ 15)

def batch (m : ℕ) : Finset ℕ := Finset.range (m^8)

def core (m j : ℕ) : Set Line := box (center j) (center j + rad m)

def out (j : ℕ) : Set Line := box (center j+1) (center j+2)

def support (m : ℕ) : Set Line := ⋃ j ∈ batch m, core m j

noncomputable def sample (m : ℕ) : Line → ℝ≥0∞ := (support m).indicator (fun _ => amp m)

lemma support_meas (m : ℕ) : MeasurableSet (support m) :=
  (batch m).measurableSet_biUnion (fun _ _ => box_meas _ _)

lemma sample_meas (m : ℕ) : Measurable (sample m) :=
  measurable_const.indicator (support_meas m)

lemma sample_loc (m : ℕ) : locIntegrable volume (cubes 0) (sample m) := by
  refine ⟨sample_meas m, ?_⟩
  intro s hs
  obtain ⟨a,b,_,rfl⟩ := cube_box hs
  calc
    _ ≤ amp m * volume (box a b) := int_const_upper (g := sample m) (box_meas _ _) (fun x _ =>
      indicator_le (s := support m) (f := fun _ => amp m) (fun _ _ => le_rfl) x)
    _ < ∞ := by
      rw [box_vol]
      exact ENNReal.mul_lt_top ofReal_lt_top ofReal_lt_top

lemma scale_pos {m : ℕ} (hm : 0 < m) : 0 < scale m := by
  unfold scale
  positivity

lemma rad_pos {m : ℕ} (hm : 0 < m) : 0 < rad m := by
  unfold rad
  have := scale_pos hm
  positivity

lemma rad_le_one {m : ℕ} (hm : 0 < m) : rad m ≤ 1 := by
  unfold rad
  have hs : 1 ≤ scale m := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp [scale]
    linarith
  exact div_le_one (by positivity) |>.mpr (one_le_pow₀ hs)

lemma core_vol (m j : ℕ) : volume (core m j) = ENNReal.ofReal (rad m) := by
  rw [core, box_vol]
  congr 1
  ring

lemma core_weight {m j : ℕ} {x : Line} (hx : x ∈ core m j) :
    weight x ≤ ENNReal.ofReal (rad m) ^ (9/8 : ℝ) := by
  have hx' := mem_box.mp hx
  apply (weight_le x j).trans
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  apply ENNReal.ofReal_le_ofReal
  rw [abs_of_nonneg (sub_nonneg.mpr hx'.1)]
  exact (min_le_right ..).trans (by linarith [hx'.2])

lemma ofReal_rad {m : ℕ} (hm : 0 < m) :
    ENNReal.ofReal (rad m) = ENNReal.ofReal (scale m) ^ (-16 : ℝ) := by
  have hs := scale_pos hm
  rw [rad, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_pow hs.le, ENNReal.div_eq_inv_mul, mul_one]
  rw [show (-16 : ℝ) = -(16 : ℝ) by norm_num, ENNReal.rpow_neg, ENNReal.rpow_ofNat]

lemma amp_rpow (m : ℕ) : amp m = ENNReal.ofReal (scale m) ^ (15 : ℝ) := by
  rw [amp, ENNReal.ofReal_pow (by unfold scale; positivity), ENNReal.rpow_ofNat]

lemma sample_norm_calcs {m : ℕ} (hm : 0 < m) :
    (amp m) ^ (2 : ℝ) * ENNReal.ofReal (rad m) ^ (9/8 : ℝ) *
      ENNReal.ofReal (rad m) ^ (3/4 : ℝ) = 1 ∧
    (amp m) ^ (2 : ℝ) * ENNReal.ofReal (rad m) ^ (9/8 : ℝ) *
      ENNReal.ofReal (rad m) = (ENNReal.ofReal (scale m) ^ (4 : ℝ))⁻¹ := by
  have h0 := (ENNReal.ofReal_pos.mpr (scale_pos hm)).ne'
  constructor
  · rw [amp_rpow, ofReal_rad hm, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ h0 ofReal_ne_top,
      ← ENNReal.rpow_add _ _ h0 ofReal_ne_top]
    norm_num
  · rw [amp_rpow, ofReal_rad hm, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_add _ _ h0 ofReal_ne_top, ← ENNReal.rpow_add _ _ h0 ofReal_ne_top,
      ← ENNReal.rpow_neg]
    norm_num

lemma batch_hits_large {m : ℕ} {a b : ℝ} (hl : 1 ≤ b-a) :
    (((hits a b ∩ batch m).card : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal (scale m) ^ (4 : ℝ) * ENNReal.ofReal (b-a) ^ (1/4 : ℝ) := by
  let k := (hits a b ∩ batch m).card
  let l := b-a
  have hk₁ : (k : ℝ) ≤ m ^ 8 := by
    have hh := Finset.card_le_card (Finset.inter_subset_right (s₁ := hits a b) (s₂ := batch m))
    simpa [k, batch] using (show (k : ℝ) ≤ ((batch m).card : ℝ) by exact_mod_cast hh)
  have hk₂ : (k : ℝ) ≤ 2 * Real.sqrt l := by
    have hh : k ≤ (hits a b).card := Finset.card_le_card Finset.inter_subset_left
    exact (by exact_mod_cast hh : (k : ℝ) ≤ ((hits a b).card : ℝ)).trans (hits_card_large hl)
  have hm₀ : (0 : ℝ) ≤ m := by positivity
  have hd : 0 ≤ l := by dsimp [l]; linarith
  have hs : (k : ℝ)^2 ≤ scale m ^ 8 * l ^ (1/2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc
      (k : ℝ)^2 ≤ (m : ℝ)^8 * (2 * Real.sqrt l) :=
        pow_two (k : ℝ) ▸ mul_le_mul hk₁ hk₂ (by positivity) (by positivity)
      _ ≤ _ := by
        unfold scale
        rw [mul_pow]
        have hh : (2 * Real.sqrt l) ≤ 2^8 * Real.sqrt l :=
          mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
        calc
          _ ≤ (m : ℝ)^8 * (2^8 * Real.sqrt l) := mul_le_mul_of_nonneg_left hh (by positivity)
          _ = _ := by ring
  have ht := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hs) (by norm_num : (0 : ℝ) ≤ 1/2)
  have hL : ENNReal.ofReal ((k : ℝ)^2) ^ (1/2 : ℝ) = (k : ℝ≥0∞) := by
    rw [ENNReal.ofReal_pow (by positivity), ← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul,
      show (2 : ℝ)*(1/2) = 1 by norm_num, ENNReal.rpow_one, ENNReal.ofReal_natCast]
  have hR : ENNReal.ofReal (scale m ^ 8 * l ^ (1/2 : ℝ)) ^ (1/2 : ℝ) =
      ENNReal.ofReal (scale m) ^ (4 : ℝ) * ENNReal.ofReal l ^ (1/4 : ℝ) := by
    have hscale : 0 ≤ scale m := by unfold scale; positivity
    rw [ENNReal.ofReal_mul (pow_nonneg hscale _),
      ← ENNReal.ofReal_rpow_of_nonneg hd (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_mul (ENNReal.ofReal l),
      ENNReal.ofReal_pow hscale, ← ENNReal.rpow_ofNat (ENNReal.ofReal (scale m)) 8,
      ← ENNReal.rpow_mul, show (8 : ℝ)*(1/2) = 4 by norm_num,
      show (1/2 : ℝ)*(1/2) = 1/4 by norm_num]
  rwa [hL, hR] at ht

lemma sample_energy {m : ℕ} (hm : 0 < m) :
    energyBound volume (cubes 0) 2 (1/4) weight (sample m) 1 := by
  intro s hs
  obtain ⟨a,b,hab,rfl⟩ := cube_box hs
  let I := box a b
  let F := hits a b ∩ batch m
  let U := support m
  let L := ENNReal.ofReal (b-a)
  let R := ENNReal.ofReal (rad m)
  let A := amp m
  let E := A ^ (2 : ℝ) * R ^ (9/8 : ℝ)
  let g (x : Line) := A ^ (2 : ℝ) * weight x
  have hsub : U ∩ I ⊆ ⋃ j ∈ F, core m j ∩ I := by
    rintro x ⟨hx,hI⟩
    obtain ⟨j,hj,hcore⟩ := mem_iUnion₂.mp hx
    have hh := mem_box.mp hcore
    have hj' : |x 0-center j| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hh.1)]
      linarith [hh.2, rad_le_one hm]
    exact mem_iUnion₂.mpr ⟨j, Finset.mem_inter.mpr ⟨cover_hits hI hj',hj⟩, hcore,hI⟩
  have heq : (fun x => sample m x ^ (2 : ℝ) * weight x) = U.indicator g := by
    funext x
    by_cases hx : x ∈ U
    · simp [sample, U, g, A] at hx ⊢
      simp [hx]
    · have hnot : x ∉ support m := hx
      simp [sample, U, hnot, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hi :
      (∫⁻ x in I, sample m x ^ (2 : ℝ) * weight x) ≤
        ∑ j ∈ F, ∫⁻ x in core m j ∩ I, g x := by
    rw [heq, lintegral_indicator (support_meas m), Measure.restrict_restrict (support_meas m)]
    exact (lintegral_mono_set hsub).trans (volume_biUnion_le _ _ _)
  have hpiece (j : ℕ) : (∫⁻ x in core m j ∩ I, g x) ≤ E * min R L := by
    refine (int_const_upper ((box_meas _ _).inter (box_meas _ _))
      (fun x hx => mul_le_mul_left' (core_weight hx.1) _)).trans ?_
    apply mul_le_mul_left'
    change volume (core m j ∩ box a b) ≤ min (ENNReal.ofReal (rad m)) (ENNReal.ofReal (b-a))
    rw [← core_vol m j, ← box_vol a b]
    exact le_min (measure_mono inter_subset_left) (measure_mono inter_subset_right)
  have hcap : (∫⁻ x in I, sample m x ^ (2 : ℝ) * weight x) ≤ (F.card : ℝ≥0∞) * (E * min R L) := by
    refine hi.trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun j _ => hpiece j)
  have hcalcs := sample_norm_calcs hm
  change _ ≤ 1 * volume I ^ (1/4 : ℝ)
  rw [one_mul]
  change _ ≤ volume (box a b) ^ (1/4 : ℝ)
  rw [box_vol]
  change _ ≤ L ^ (1/4 : ℝ)
  by_cases h : b-a ≤ 1
  · have hk : F.card ≤ 1 := (Finset.card_le_card Finset.inter_subset_left).trans (hits_card_small h)
    refine hcap.trans ((mul_le_mul' (show (F.card : ℝ≥0∞) ≤ 1 by exact_mod_cast hk)
      (mul_le_mul_left' (min_vol_power R L) E)).trans_eq ?_)
    rw [one_mul, ← mul_assoc, show E * R ^ (3/4 : ℝ) = 1 from hcalcs.1, one_mul]
  · have hk := batch_hits_large (m := m) (le_of_not_ge h)
    let T := ENNReal.ofReal (scale m) ^ (4 : ℝ)
    have hT : T ≠ 0 := (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (scale_pos hm)) ofReal_ne_top).ne'
    have hTt : T ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ofReal_ne_top
    refine hcap.trans ((mul_le_mul' hk (mul_le_mul_left' (min_le_left R L) E)).trans_eq ?_)
    change (T * L ^ (1/4 : ℝ)) * (E * R) = L ^ (1/4 : ℝ)
    rw [show E * R = T⁻¹ from hcalcs.2]
    calc
      _ = (T*T⁻¹) * L ^ (1/4 : ℝ) := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel hT hTt, one_mul]

lemma out_weight {j : ℕ} {x : Line} (hx : x ∈ out j) : weight x = 1 := by
  apply weight_one
  intro i
  have hh := mem_box.mp hx
  have ht : 1 ≤ x 0-center j := by linarith [hh.1]
  by_cases hi : i = j
  · exact hi ▸ ht.trans (le_abs_self _)
  · have hs := center_sep hi
    have hd := abs_sub_le (center i) (x 0) (center j)
    have hdx : |x 0-center j| ≤ 2 := by
      rw [abs_of_nonneg (by linarith)]
      linarith [hh.2]
    rw [abs_sub_comm (center i) (x 0)] at hd
    linarith

lemma out_disjoint : Pairwise (Function.onFun Disjoint out) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have hi := mem_box.mp hxi
  have hj := mem_box.mp hxj
  rcases lt_or_gt_of_ne hij with h | h <;> linarith [center_gap h, hi.1, hi.2,hj.1,hj.2]

lemma maximal_sample_lower {m j : ℕ} (hm : 0 < m) (hj : j ∈ batch m)
    {x : Line} (hx : x ∈ out j) :
    amp m * ENNReal.ofReal (rad m) / 2 ≤ maximal volume (cubes 0) (sample m) x := by
  let J := box (center j) (center j+2)
  have hx' := mem_box.mp hx
  have hxJ : x ∈ J := mem_box.mpr ⟨by linarith [hx'.1], hx'.2⟩
  have hJ : J ∈ cubes 0 := box_cube (by linarith)
  refine le_trans ?_ (le_iSup (fun s : {s : Set Line // s ∈ cubes 0 ∧ x ∈ s} =>
    avg volume s.val (sample m)) ⟨J,hJ,hxJ⟩)
  have hvol : volume J = 2 := by
    dsimp only [J]
    rw [box_vol, show center j+2-center j = 2 by ring, ENNReal.ofReal_ofNat]
  have hsub : core m j ⊆ J := by
    intro y hy
    have hh := mem_box.mp hy
    exact mem_box.mpr ⟨hh.1, by linarith [hh.2, rad_le_one hm]⟩
  have hval : (∫⁻ y in core m j, sample m y) = amp m * ENNReal.ofReal (rad m) := by
    rw [setLIntegral_congr_fun (s := core m j) (box_meas _ _) (g := fun _ => amp m) (by
      intro y hy
      exact indicator_of_mem (mem_iUnion₂.mpr ⟨j,hj,hy⟩ : y ∈ support m) _),
      setLIntegral_const, core_vol]
  rw [avg, hvol, ← hval]
  exact mul_le_mul_right' (lintegral_mono_set hsub) _

lemma out_integral_lower {m : ℕ} (hm : 0 < m) :
    ((m : ℝ≥0∞)^8) * (amp m * ENNReal.ofReal (rad m) / 2) ^ (2 : ℝ) ≤
      ∫⁻ x in box 0 (center (m^8)+2), maximal volume (cubes 0) (sample m) x ^ (2 : ℝ) * weight x := by
  let G (x : Line) := maximal volume (cubes 0) (sample m) x ^ (2 : ℝ) * weight x
  let V := (amp m * ENNReal.ofReal (rad m) / 2) ^ (2 : ℝ)
  have hsub : (⋃ j ∈ batch m, out j) ⊆ box 0 (center (m^8)+2) := by
    intro x hx
    obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hx
    have hj' : j < m^8 := Finset.mem_range.mp hj
    have hh := mem_box.mp hxj
    have hc : 0 ≤ center j := by unfold center; positivity
    have hd := center_gap hj'
    exact mem_box.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩
  refine le_trans ?_ (lintegral_mono_set (f := G) hsub)
  rw [lintegral_biUnion_finset (fun i _ j _ hij => out_disjoint hij) (fun _ _ => box_meas _ _)]
  change (m : ℝ≥0∞)^8 * V ≤ _
  rw [show (m : ℝ≥0∞)^8 = ((batch m).card : ℝ≥0∞) by simp [batch], ← nsmul_eq_mul,
    ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro j hj
  have hvol : volume (out j) = 1 := by
    rw [out, box_vol, show center j+2-(center j+1) = 1 by ring, ENNReal.ofReal_one]
  have hlo : (∫⁻ _ in out j, V) ≤ ∫⁻ x in out j, G x := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (box_meas (center j+1) (center j+2))] with x hx
    dsimp only [G, V]
    rw [out_weight hx, mul_one]
    exact ENNReal.rpow_le_rpow (maximal_sample_lower hm hj hx) (by norm_num)
  rwa [setLIntegral_const, hvol, mul_one] at hlo

lemma unbounded_weight : ¬ bounded volume (cubes 0) 2 (1/4) weight := by
  rintro ⟨C,hC⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (32*(C : ℝ)+1)
  have hm0 : 0 < m := by
    have hc : (0 : ℝ) ≤ C := NNReal.coe_nonneg C
    by_contra! h
    have he : m = 0 := by omega
    rw [he, Nat.cast_zero] at hm
    linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hs : box 0 (center (m^8)+2) ∈ cubes 0 := by
    apply box_cube
    unfold center
    positivity
  have hb := (out_integral_lower hm0).trans
    (hC (sample m) (sample_loc m) (sample_energy hm0) _ hs)
  rw [box_vol, sub_zero, amp_rpow, ofReal_rad hm0] at hb
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
  have ht : 0 < scale m := scale_pos hm0
  have ht0 := (ENNReal.ofReal_pos.mpr ht).ne'
  rw [← ENNReal.rpow_add _ _ ht0 ofReal_ne_top,
    show (15 : ℝ) + -16 = -1 by norm_num, ENNReal.rpow_neg, ENNReal.rpow_one] at hb
  have hvol : ENNReal.ofReal (center (m^8)+2) ^ (1/4 : ℝ) ≤ ENNReal.ofReal (2*(m:ℝ)^4) := by
    have hL : center (m^8)+2 ≤ (2*(m:ℝ)^4)^4 := by
      unfold center
      push_cast
      rw [mul_pow, ← pow_mul, ← pow_mul]
      norm_num
      have hh : (1 : ℝ) ≤ (m : ℝ)^16 := one_le_pow₀ hm1
      nlinarith
    have hmono := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hL)
      (by norm_num : (0 : ℝ) ≤ 1/4)
    rw [ENNReal.ofReal_pow (by positivity), ← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul,
      show (4 : ℝ)*(1/4) = 1 by norm_num, ENNReal.rpow_one] at hmono
    exact hmono
  have hh := hb.trans (mul_le_mul_left' hvol (C : ℝ≥0∞))
  have hfin : ((m : ℝ≥0∞)^8) * ((ENNReal.ofReal (scale m))⁻¹ / 2) ^ (2 : ℝ) ≠ ∞ := by
    apply (ENNReal.mul_lt_top (by simp) _).ne
    apply ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    exact (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr ht)) (by norm_num)).ne
  have hfin' : (C : ℝ≥0∞) * ENNReal.ofReal (2*(m:ℝ)^4) ≠ ∞ :=
    (ENNReal.mul_lt_top (by simp) ofReal_lt_top).ne
  have hr := (ENNReal.toReal_le_toReal hfin hfin').mpr hh
  rw [square_eq_rpow, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal ht.le,
    ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (by positivity)] at hr
  have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [htwo] at hr
  change (m : ℝ)^8 * ((2*(m:ℝ))⁻¹ / 2)^2 ≤ (C : ℝ) * (2*(m:ℝ)^4) at hr
  have hineq : (m : ℝ)^8 ≤ ((C : ℝ) * (2*(m:ℝ)^4)) * (4*(m:ℝ))^2 := by
    have heq : ((2*(m:ℝ))⁻¹ / 2)^2 = 1 / (4*(m:ℝ))^2 := by field_simp <;> norm_num
    rw [heq] at hr
    apply (div_le_iff₀ (show (0 : ℝ) < (4*(m:ℝ))^2 by positivity)).mp
    simpa only [div_eq_mul_inv, one_mul] using hr
  have hcancel : (m : ℝ)^2 ≤ 32*(C : ℝ) := by
    refine le_of_mul_le_mul_right (a := (m : ℝ)^6) ?_ (by positivity)
    calc
      (m : ℝ)^2 * (m : ℝ)^6 = (m : ℝ)^8 := by ring
      _ ≤ _ := hineq
      _ = (32*(C : ℝ)) * (m : ℝ)^6 := by ring
  nlinarith [mul_nonneg (sub_nonneg.mpr hm1) hmpos.le]

end OMA.MorreyWells

open OMA.S_arxiv_2211_07974

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2211_07974.main) := by
  intro h
  exact OMA.MorreyWells.unbounded_weight
    (h 0 2 (1/4) OMA.MorreyWells.weight (by norm_num) (by norm_num) (by norm_num)
      OMA.MorreyWells.weight_loc OMA.MorreyWells.weight_testing)
