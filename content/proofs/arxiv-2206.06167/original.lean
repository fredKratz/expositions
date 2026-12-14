import OMAStatements.S_arxiv_2206_06167

open Set Filter Metric MeasureTheory
open scoped Topology NNReal

namespace OMA.S_arxiv_2206_06167

noncomputable section

abbrev UnitInterval := Set.Icc (0 : ℝ) 1
abbrev Signal := C(UnitInterval, ℝ)

private def gap (f : Signal) (st : UnitInterval × UnitInterval) : ℝ :=
  |(st.1 : ℝ) - st.2| + max 0 (1 - |f st.1 - f st.2|)

private theorem continuous_gap (f : Signal) : Continuous (gap f) := by
  unfold gap
  fun_prop

private theorem gap_pos (f : Signal) (st : UnitInterval × UnitInterval) : 0 < gap f st := by
  by_cases h : (st.1 : ℝ) = st.2
  · have hh : st.1 = st.2 := Subtype.ext h
    simp [gap, hh]
  · have hh : 0 < |(st.1 : ℝ) - st.2| := abs_pos.mpr (sub_ne_zero.mpr h)
    exact lt_of_lt_of_le hh (le_add_of_nonneg_right (le_max_left _ _))

/-- The minimum of a continuous positive function over pairs of points in the delay window. -/
noncomputable def softness (f : Signal) : ℝ := sInf (Set.range (gap f))

private theorem eq_gap_min (f : Signal) : ∃ st, softness f = gap f st := by
  have hc := isCompact_univ.image (continuous_gap f)
  rw [Set.image_univ] at hc
  have hn : (Set.range (gap f)).Nonempty := Set.range_nonempty _
  obtain ⟨st, h⟩ := hc.sInf_mem hn
  exact ⟨st, h.symm⟩

private theorem softness_pos (f : Signal) : 0 < softness f := by
  obtain ⟨st,h⟩ := eq_gap_min f
  rw [h]
  exact gap_pos f st

private theorem softness_le (f : Signal) (st : UnitInterval × UnitInterval) : softness f ≤ gap f st :=
  csInf_le ⟨0, by rintro _ ⟨p, rfl⟩; exact (gap_pos f p).le⟩ ⟨st,rfl⟩

private theorem softness_const (u : ℝ) : softness (ContinuousMap.const UnitInterval u) = 1 := by
  obtain ⟨st,h⟩ := eq_gap_min (ContinuousMap.const UnitInterval u)
  have l : 1 ≤ softness (ContinuousMap.const UnitInterval u) := by
    rw [h]
    simp [gap]
  let t : UnitInterval := ⟨0, by norm_num⟩
  have h := softness_le (ContinuousMap.const UnitInterval u) (t,t)
  exact le_antisymm (by simpa [gap] using h) l

private theorem softness_lipschitz : LipschitzWith 2 softness := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  change |softness f - softness g| ≤ 2 * dist f g
  have step (f g : Signal) : softness f ≤ softness g + 2 * dist f g := by
    obtain ⟨⟨u,v⟩, h⟩ := eq_gap_min g
    have hf := softness_le f (u,v)
    have h₁ := ContinuousMap.dist_apply_le_dist (f := f) (g := g) u
    have h₂ := ContinuousMap.dist_apply_le_dist (f := f) (g := g) v
    rw [Real.dist_eq] at h₁ h₂
    have hd : |g u - g v| - |f u - f v| ≤ 2 * dist f g := by
      calc
        _ ≤ |(g u - g v) - (f u - f v)| := by
          have h := abs_add_le ((g u - g v) - (f u - f v)) (f u - f v)
          rw [sub_add_cancel] at h
          linarith
        _ = |(f v - g v) + -(f u - g u)| := by congr 1; ring
        _ ≤ _ := by
          have h := abs_add_le (f v - g v) (-(f u - g u))
          rw [abs_neg] at h
          linarith
    have hh : max 0 (1 - |f u - f v|) ≤ max 0 (1 - |g u - g v|) + 2 * dist f g := by
      apply max_le
      · have : 0 ≤ dist f g := dist_nonneg
        linarith [le_max_left (0 : ℝ) (1 - |g u - g v|)]
      · linarith [le_max_right (0 : ℝ) (1 - |g u - g v|)]
    rw [h]
    unfold gap at hf ⊢
    linarith
  rw [abs_le]
  constructor
  · linarith [step g f, dist_comm f g]
  · linarith [step f g]

private def extend (z : C(History, ℝ)) (t : ℝ) : ℝ :=
  z (Set.projIcc (-3) 0 (by norm_num) t)

private theorem extend_continuous (z : C(History, ℝ)) : Continuous (extend z) :=
  z.continuous.comp continuous_projIcc

private def segment (z : C(History, ℝ)) (t : ℝ) : Signal where
  toFun s := extend z (t - 3 + s)
  continuous_toFun := (extend_continuous z).comp (by fun_prop)

private theorem segment_continuous (z : C(History, ℝ)) : Continuous (segment z) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun st : ℝ × UnitInterval => extend z (st.1 - 3 + st.2))
  exact (extend_continuous z).comp (by fun_prop)

private def cap (d x : ℝ) : ℝ := (min |x| d⁻¹) ^ 2

private theorem cap_nonneg (d x : ℝ) : 0 ≤ cap d x := sq_nonneg _

private theorem cap_le (d x : ℝ) (hd : 0 < d) : cap d x ≤ d⁻¹ ^ 2 := by
  apply pow_le_pow_left₀ (le_min (abs_nonneg _) (inv_nonneg.mpr hd.le)) (min_le_right _ _)

private theorem cap_lipschitz (d : ℝ) (hd : 0 < d) {K : ℝ≥0} (hK : 2 * d⁻¹ ≤ K) :
    LipschitzWith K (cap d) := by
  have hδ : 0 ≤ d⁻¹ := inv_nonneg.mpr hd.le
  have hmin : LipschitzWith 1 (fun x : ℝ => min |x| d⁻¹) :=
    by simpa [Real.norm_eq_abs] using (lipschitzWith_one_norm (E := ℝ)).min_const d⁻¹
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := hmin.dist_le_mul x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
  let a := min |x| d⁻¹
  let b := min |y| d⁻¹
  have ha : 0 ≤ a := le_min (abs_nonneg _) hδ
  have hb : 0 ≤ b := le_min (abs_nonneg _) hδ
  have hab : a + b ≤ 2 * d⁻¹ := by
    dsimp [a,b]
    linarith [min_le_right |x| d⁻¹, min_le_right |y| d⁻¹]
  change dist (a^2) (b^2) ≤ (K : ℝ) * dist x y
  rw [Real.dist_eq, show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul,
    abs_of_nonneg (add_nonneg ha hb), Real.dist_eq]
  exact mul_comm (↑K : ℝ) |x-y| ▸
    mul_le_mul h (hab.trans hK) (add_nonneg ha hb) (abs_nonneg _)



private def soft (z : C(History, ℝ)) (t : ℝ) : ℝ := softness (segment z t)

private theorem soft_continuous (z : C(History, ℝ)) : Continuous (soft z) :=
  softness_lipschitz.continuous.comp (segment_continuous z)

private theorem soft_far_left (z : C(History, ℝ)) (t : ℝ) (ht : t ≤ -1) : soft z t = 1 := by
  unfold soft
  have hh : segment z t = ContinuousMap.const UnitInterval (z ⟨-3, by norm_num⟩) := by
    ext s
    change extend z (t - 3 + s) = _
    rw [extend, Set.projIcc_of_le_left _ (by linarith [s.2.2])]
    rfl
  rw [hh, softness_const]

private theorem soft_far_right (z : C(History, ℝ)) (t : ℝ) (ht : 3 ≤ t) : soft z t = 1 := by
  unfold soft
  have hh : segment z t = ContinuousMap.const UnitInterval (z ⟨0, by norm_num⟩) := by
    ext s
    change extend z (t - 3 + s) = _
    rw [extend, Set.projIcc_of_right_le _ (by linarith [s.2.1])]
    rfl
  rw [hh, softness_const]

private theorem soft_uniform_lower (z : C(History, ℝ)) : ∃ ε > 0, ∀ t, ε ≤ soft z t := by
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 3)) (soft_continuous z).continuousOn
  refine ⟨min 1 (soft z t), lt_min (by norm_num) (softness_pos _), ?_⟩
  intro u
  by_cases hu : u ∈ Icc (-1 : ℝ) 3
  · exact (min_le_right _ _).trans (hm hu)
  · rw [mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with hu | hu
    · rw [soft_far_left _ _ hu.le]; exact min_le_left _ _
    · rw [soft_far_right _ _ hu.le]; exact min_le_left _ _

/-- For a fixed history, the time-dependent cap bounds the speed on the entire line. -/
private theorem exists_hidden (z : C(History, ℝ)) (x₀ : ℝ) :
    ∃ x : ℝ → ℝ, x 0 = x₀ ∧ ∀ t, HasDerivAt x (cap (soft z t) (x t)) t := by
  obtain ⟨ε,hε,hlo⟩ := soft_uniform_lower z
  let L : ℝ≥0 := ⟨ε⁻¹ ^ 2, sq_nonneg _⟩
  let K : ℝ≥0 := ⟨2 * ε⁻¹, by positivity⟩
  let v := fun t x => cap (soft z t) x
  have hp (t : ℝ) : 0 < soft z t := hε.trans_le (hlo t)
  have hv (t : ℝ) : LipschitzWith K (v t) := by
    apply cap_lipschitz _ (hp t)
    change 2 * (soft z t)⁻¹ ≤ 2 * ε⁻¹
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hε (hlo t)) (by norm_num)
  have hvc (x : ℝ) : Continuous (fun t => v t x) := by
    change Continuous (fun t => (min |x| (soft z t)⁻¹)^2)
    exact (continuous_const.min ((soft_continuous z).inv₀ fun t => (hp t).ne')).pow 2
  have hb (t x : ℝ) : ‖v t x‖ ≤ L := by
    change ‖cap (soft z t) x‖ ≤ ε⁻¹ ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (cap_nonneg _ _)]
    exact (cap_le _ _ (hp t)).trans (pow_le_pow_left₀ (inv_nonneg.mpr (hp t).le) (inv_anti₀ hε (hlo t)) 2)
  have hex (n : ℕ) : ∃ u : ℝ → ℝ, u 0 = x₀ ∧
      ∀ t ∈ Ioo (-(n+1 : ℝ)) (n+1), HasDerivAt u (v t (u t)) t := by
    let T : ℝ≥0 := n+1
    let t₀ : Icc (-(T : ℝ)) (T : ℝ) := ⟨0, ⟨neg_nonpos.mpr T.2, T.2⟩⟩
    have hl : IsPicardLindelof v t₀ x₀ (L*T) 0 L K := by
      refine ⟨fun t _ => (hv t).lipschitzOnWith, fun x _ => (hvc x).continuousOn,
        fun t _ x _ => hb t x, ?_⟩
      simp [t₀]
    obtain ⟨u,h0,hu⟩ := hl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    refine ⟨u,h0,?_⟩
    intro t ht
    change t ∈ Ioo (-(T : ℝ)) (T : ℝ) at ht
    exact (hu t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  choose u hu₀ hu using hex
  have eq (m n : ℕ) (t : ℝ) (hm : |t| < (m : ℝ)+1) (hn : |t| < (n : ℝ)+1) :
      u m t = u n t := by
    let R : ℝ := min ((m : ℝ)+1) ((n : ℝ)+1)
    have hR : 0 < R := lt_min (by positivity) (by positivity)
    have hh : EqOn (u m) (u n) (Ioo (-R) R) := by
      apply ODE_solution_unique_of_mem_Ioo (v := v) (s := fun _ => Set.univ)
        (K := K) (t₀ := 0) (fun t _ => (hv t).lipschitzOnWith) (by simp [hR])
      · intro t ht
        exact ⟨hu m t ⟨(neg_le_neg (min_le_left ((m : ℝ)+1) ((n : ℝ)+1))).trans_lt ht.1,
          ht.2.trans_le (min_le_left _ _)⟩, trivial⟩
      · intro t ht
        exact ⟨hu n t ⟨(neg_le_neg (min_le_right ((m : ℝ)+1) ((n : ℝ)+1))).trans_lt ht.1,
          ht.2.trans_le (min_le_right _ _)⟩, trivial⟩
      · rw [hu₀, hu₀]
    exact hh ((abs_lt.mp (lt_min hm hn)))
  let idx (t : ℝ) := ⌈|t|⌉₊
  have hi (t : ℝ) : |t| < (idx t : ℝ) + 1 := by
    linarith [Nat.le_ceil |t|]
  let x (t : ℝ) := u (idx t) t
  refine ⟨x, hu₀ _, ?_⟩
  intro t
  have hloc : x =ᶠ[𝓝 t] u (idx t) := by
    filter_upwards [Ioo_mem_nhds (abs_lt.mp (hi t)).1 (abs_lt.mp (hi t)).2] with s hs
    exact eq _ _ _ (hi s) (abs_lt.mpr hs)
  exact ((hu (idx t) t (abs_lt.mp (hi t))).congr_of_eventuallyEq hloc)

private def oscillatory (k : ℝ) : C(History, ℝ) where
  toFun s := Real.cos (k * (s : ℝ) * (2 * Real.pi))
  continuous_toFun := by fun_prop

private theorem soft_oscillatory (k t : ℝ) (hk : 2 ≤ k) (ht : t ∈ Icc (0 : ℝ) 1) :
    soft (oscillatory k) t ≤ k⁻¹ := by
  have hk' : 0 < k := by linarith
  let j : ℤ := ⌈k * (t-3)⌉
  let a : ℝ := j / k - (t-3)
  let b : ℝ := a + 1/(2*k)
  have h0 : 0 ≤ a := by
    have h₀ : k * (t-3) ≤ (j : ℝ) := Int.le_ceil _
    dsimp [a]
    apply sub_nonneg.mpr
    apply (le_div_iff₀ hk').mpr
    linarith
  have h1 : a < 1/k := by
    have h₁ : (j : ℝ) < k * (t-3) + 1 := Int.ceil_lt_add_one _
    dsimp [a]
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hk']
    calc
      (j : ℝ) < k * (t-3) + 1 := h₁
      _ = (1/k + (t-3)) * k := by field_simp; ring
  have h2 : 1 / k ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hk
  have h3 : 1 / (2*k) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h4 : 0 ≤ 1 / (2*k) := by positivity
  let u : UnitInterval := ⟨a, ⟨h0, by linarith⟩⟩
  let v : UnitInterval := ⟨b, ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩⟩
  have project (s : UnitInterval) :
      segment (oscillatory k) t s = Real.cos (k * (t - 3 + s) * (2 * Real.pi)) := by
    change (oscillatory k) (Set.projIcc (-3) 0 _ (t - 3 + ↑s)) = _
    rw [Set.projIcc_of_mem _ ⟨by linarith [ht.1,s.2.1], by linarith [ht.2,s.2.2]⟩]
    rfl
  have hu : segment (oscillatory k) t u = 1 := by
    rw [project]
    change Real.cos (k * (t - 3 + (↑j / k - (t-3))) * (2 * Real.pi)) = 1
    convert Real.cos_int_mul_two_pi j using 2
    field_simp
    ; ring
  have hv : segment (oscillatory k) t v = -1 := by
    rw [project]
    change Real.cos (k * (t - 3 + (↑j / k - (t-3) + 1/(2*k))) * (2 * Real.pi)) = -1
    convert Real.cos_int_mul_two_pi_add_pi j using 2
    field_simp
    ; ring
  have h := softness_le (segment (oscillatory k) t) (u,v)
  simp only [gap, hu, hv] at h
  have hb : |(u : ℝ) - v| = 1/(2*k) := by
    change |a - (a+1/(2*k))| = _
    rw [show a - (a+1/(2*k)) = -(1/(2*k)) by ring, abs_neg, abs_of_nonneg h4]
  rw [hb] at h
  norm_num at h
  exact h.trans (mul_le_of_le_one_right (inv_nonneg.mpr hk'.le) (by norm_num))

private theorem hidden_mono {z : C(History, ℝ)} {x : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (cap (soft z t) (x t)) t) : Monotone x := by
  apply monotone_of_deriv_nonneg
  · exact fun t => (hx t).differentiableAt
  · intro t
    rw [(hx t).deriv]
    exact cap_nonneg _ _

/-- On oscillatory histories the unregularized reciprocal equation holds until the large threshold is reached. -/
private theorem hidden_reaches (k : ℝ) (hk : 2 ≤ k) {x : ℝ → ℝ} (h0 : x 0 = 1)
    (hx : ∀ t, HasDerivAt x (cap (soft (oscillatory k) t) (x t)) t) : k ≤ x 1 := by
  have hmono := hidden_mono hx
  by_contra! h
  have lb (t : ℝ) (ht : 0 ≤ t) : 1 ≤ x t := h0 ▸ hmono ht
  have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t => (x t)⁻¹ + t) 0 t := by
    have hpos : 0 < x t := by linarith [lb t ht.1]
    have hs : x t ≤ (soft (oscillatory k) t)⁻¹ := by
      have hδ := soft_oscillatory k t hk ht
      exact (hmono ht.2).trans (h.le.trans (by simpa [soft] using inv_anti₀ (softness_pos _) hδ))
    have hcap : cap (soft (oscillatory k) t) (x t) = (x t)^2 := by
      rw [cap, abs_of_nonneg hpos.le, min_eq_left hs]
    have hd := (((hx t).inv hpos.ne').add (hasDerivAt_id t))
    apply hd.congr_deriv
    rw [hcap]
    field_simp
    ring
  have hanti : AntitoneOn (fun t => (x t)⁻¹ + t) (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t ht => (hder t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hder t (interior_subset ht)).deriv]
  have hh := hanti (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
  have hpos : 0 < (x 1)⁻¹ := inv_pos.mpr (by linarith [lb 1 (by norm_num)])
  change (x 1)⁻¹ + 1 ≤ (x 0)⁻¹ + 0 at hh
  rw [h0, inv_one, add_zero] at hh
  linarith

private def rate (x : ℝ → ℝ) (t : ℝ) : ℝ := (1 + max 0 (x t))⁻¹

private theorem rate_continuous {x : ℝ → ℝ} (hx : Continuous x) : Continuous (rate x) := by
  unfold rate
  exact (continuous_const.add (continuous_const.max hx)).inv₀ (fun t =>
    ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (le_max_left 0 (x t))))

private theorem rate_pos (x : ℝ → ℝ) (t : ℝ) : 0 < rate x t := by
  unfold rate
  positivity

private theorem rate_le_one (x : ℝ → ℝ) (t : ℝ) : rate x t ≤ 1 := by
  unfold rate
  exact (inv_le_one₀ (by positivity)).mpr (le_add_of_nonneg_right (le_max_left _ _))

private def attenuation (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(∫ s in 0..t, rate x s))

private theorem attenuation_deriv {x : ℝ → ℝ} (hx : Continuous x) (t : ℝ) :
    HasDerivAt (attenuation x) (-rate x t * attenuation x t) t := by
  have hc := rate_continuous hx
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he := hd.neg.exp
  change HasDerivAt (attenuation x) (attenuation x t * -(rate x t)) t at he
  exact he.congr_deriv (mul_comm _ _)

private theorem attenuation_le_one {x : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    attenuation x t ≤ 1 := by
  rw [attenuation, ← Real.exp_zero, Real.exp_le_exp, neg_nonpos]
  exact intervalIntegral.integral_nonneg ht (fun u _ => (rate_pos x u).le)

private theorem attenuation_bound_below {x : ℝ → ℝ} (hx : Continuous x) {T k : ℝ}
    (hT : 1 ≤ T) (hk : T ≤ k) (hbig : ∀ t ≥ 1, k ≤ x t) :
    Real.exp (-2) ≤ attenuation x T := by
  have hi (a b : ℝ) : IntervalIntegrable (rate x) volume a b :=
    (rate_continuous hx).intervalIntegrable a b
  have ha : (∫ s in 0..1, rate x s) ≤ 1 := by
    have h := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
      (hi 0 1) (continuous_const.intervalIntegrable 0 1) (fun u _ => rate_le_one x u)
    simpa using h
  have hb : (∫ s in 1..T, rate x s) ≤ 1 := by
    have h := intervalIntegral.integral_mono_on hT (hi 1 T)
      (continuous_const.intervalIntegrable 1 T) (fun u hu =>
        show rate x u ≤ (1+k)⁻¹ from
          inv_anti₀ (by linarith) (add_le_add_right ((hbig u hu.1).trans (le_max_right _ _)) _))
    have h' : (T-1) * (1+k)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
      linarith
    exact h.trans (by simpa [intervalIntegral.integral_const] using h')
  rw [attenuation, Real.exp_le_exp, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 T)]
  linarith

private theorem attenuation_tendsto {z : C(History, ℝ)} {x : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (cap (soft z t) (x t)) t) :
    Tendsto (attenuation x) atTop (𝓝 0) := by
  have hxc : Continuous x := continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt
  have hbound : AntitoneOn (fun t => x t - t) (Ici 3) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact (hxc.sub continuous_id).continuousOn
    · exact fun t _ => ((hx t).sub (hasDerivAt_id t)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hd : HasDerivAt (fun t => x t - t) (cap (soft z t) (x t) - 1) t :=
        (hx t).sub (hasDerivAt_id t)
      rw [hd.deriv, soft_far_right z t (interior_subset ht)]
      have hh := cap_le 1 (x t) (by norm_num)
      norm_num at hh
      linarith
  let C := 1 + max 0 (x 3)
  have hc : 1 ≤ C := le_add_of_nonneg_right (le_max_left _ _)
  have hrate (t : ℝ) (ht : 3 ≤ t) : 1 + max 0 (x t) ≤ C + t := by
    have hb := hbound (show (3 : ℝ) ∈ Ici 3 by simp) ht ht
    dsimp at hb
    unfold C
    have hmax : max 0 (x t) ≤ max 0 (x 3) + t := by
      apply max_le <;> linarith [le_max_left (0 : ℝ) (x 3), le_max_right (0 : ℝ) (x 3)]
    linarith
  have ant : AntitoneOn (fun t => (C+t) * attenuation x t) (Ici 3) := by
    have fder (t : ℝ) : HasDerivAt (fun t => (C+t) * attenuation x t)
        (1 * attenuation x t + (C+t) * (-rate x t * attenuation x t)) t :=
      ((hasDerivAt_id t).const_add C).mul (attenuation_deriv hxc t)
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun t _ => (fder t).continuousAt.continuousWithinAt
    · exact fun t _ => (fder t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(fder t).deriv]
      have h₁ : 1 ≤ (C+t) * rate x t := by
        rw [rate, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        simpa using hrate t (interior_subset ht)
      have h₂ : 0 ≤ attenuation x t := (Real.exp_pos _).le
      nlinarith [mul_nonneg (sub_nonneg.mpr h₁) h₂]
  have hb : ∀ᶠ t : ℝ in atTop,
      attenuation x t ≤ ((C+3)*attenuation x 3) / (C+t) := by
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with t ht
    rw [le_div_iff₀ (by linarith)]
    rw [mul_comm]
    exact ant (by simp) ht ht
  refine squeeze_zero' (Eventually.of_forall fun _ => (Real.exp_pos _).le) hb ?_
  exact tendsto_const_nhds.div_atTop ((tendsto_atTop_add_const_left atTop C) tendsto_id)

private def observed (φ : Past) : Signal :=
  ⟨fun s => (φ ⟨-3+s, by constructor <;> linarith [s.2.1,s.2.2]⟩).1,
    by fun_prop⟩

private def counterField (φ : Past) : State :=
  let x := (φ start).2.1
  let y := (φ start).2.2
  (0, cap (softness (observed φ)) x, -(rate (fun _ => x) 0) * y)

private def zPast (φ : Past) : C(History, ℝ) := ⟨fun s => (φ s).1, by fun_prop⟩

private theorem observed_eq (φ : Past) (u : Path)
    (hz : ∀ s ≥ -3, (u s).1 = extend (zPast φ) s) {t : ℝ} (ht : 0 ≤ t) :
    observed (historyAt u t) = segment (zPast φ) t := by
  ext s
  change (u (t + (-3 + (s : ℝ)))).1 = extend (zPast φ) (t-3+s)
  rw [hz _ (by linarith [s.2.1]), show t + (-3+(s:ℝ)) = t-3+s by ring]

private theorem make_sol (φ : Past) (x : ℝ → ℝ) (hx₀ : x 0 = (φ start).2.1)
    (hx : ∀ t, HasDerivAt x (cap (soft (zPast φ) t) (x t)) t) :
    ∃ u : Path, Solves counterField φ u ∧
      ∀ t ≥ 0, output u t = (φ start).2.2 * attenuation x t := by
  let old (t : ℝ) := φ (Set.projIcc (-3) 0 (by norm_num) t)
  let new (t : ℝ) : State := ((φ start).1, x t, (φ start).2.2 * attenuation x t)
  have hxc : Continuous x := continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt
  have hdc : Continuous (attenuation x) := continuous_iff_continuousAt.mpr fun t =>
    (attenuation_deriv hxc t).continuousAt
  have hnew : Continuous new := by unfold new; fun_prop
  have hold : Continuous old := φ.continuous.comp continuous_projIcc
  have hnew0 : new 0 = old 0 := by
    simp [new, old, start, hx₀, attenuation]
  let u : Path := ⟨(Iic 0).piecewise old new, hold.piecewise
    (by intro s hs; rw [frontier_Iic, mem_singleton_iff] at hs; rw [hs, hnew0]) hnew⟩
  have old_u (s : History) : u s = φ s := by
    change (Iic 0).piecewise old new s = φ s
    simp [piecewise, s.2.2, old, Set.projIcc_of_mem _ s.2]
  have new_u (t : ℝ) (ht : 0 ≤ t) : u t = new t := by
    rcases ht.eq_or_lt with e | e
    · subst t
      change (Iic 0).piecewise old new 0 = new 0
      simp [piecewise, hnew0]
    · simp [u, piecewise, not_le.mpr e]
  have hz (s : ℝ) (hs : -3 ≤ s) : (u s).1 = extend (zPast φ) s := by
    rcases le_or_gt s 0 with h | h
    · exact congrArg Prod.fst (old_u ⟨s,⟨hs,h⟩⟩) |>.trans
        (by simp [extend, zPast, Set.projIcc_of_mem _ (show s ∈ History from ⟨hs,h⟩)])
    · rw [new_u _ h.le, extend, Set.projIcc_of_right_le _ h.le]
      rfl
  refine ⟨u, ⟨old_u, ?_⟩, fun t ht => congrArg (fun a : State => a.2.2) (new_u _ ht)⟩
  intro t ht
  have he : EqOn (fun s => u s) new (Ici t) := by
    intro s hs
    exact new_u s (ht.trans hs)
  have heq := observed_eq φ u hz ht
  have hder := (hasDerivAt_const t (φ start).1).prodMk
    ((hx t).prodMk ((attenuation_deriv hxc t).const_mul (φ start).2.2))
  apply (hder.hasDerivWithinAt.congr (fun s hs => he hs) (new_u _ ht)).congr_deriv
  unfold counterField
  change (0, cap (soft (zPast φ) t) (x t), (φ start).2.2 * (-rate x t * attenuation x t)) =
    (0, cap (softness (observed (historyAt u t))) (u (t+0)).2.1,
     -rate (fun _ => (u (t+0)).2.1) 0 * (u (t+0)).2.2)
  rw [heq, add_zero, new_u _ ht]
  simp only [soft, new, Prod.mk.injEq, true_and]
  unfold rate
  ring

private theorem scalar_unique {v : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} {K : ℝ≥0}
    (hL : ∀ t, LipschitzWith K (v t)) (ha : Continuous a) (hb : Continuous b)
    (ha' : ∀ t ≥ 0, HasDerivWithinAt a (v t (a t)) (Ici t) t)
    (hb' : ∀ t ≥ 0, HasDerivWithinAt b (v t (b t)) (Ici t) t)
    (h0 : a 0 = b 0) : EqOn a b (Ici 0) := by
  intro t ht
  exact ODE_solution_unique hL ha.continuousOn (fun s hs => ha' s hs.1)
    hb.continuousOn (fun s hs => hb' s hs.1) h0 (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)

private theorem all_outputs (φ : Past) (u : Path) (h : Solves counterField φ u)
    (x : ℝ → ℝ) (hx₀ : x 0 = (φ start).2.1)
    (hx : ∀ t, HasDerivAt x (cap (soft (zPast φ) t) (x t)) t) :
    ∀ t ≥ 0, output u t = (φ start).2.2 * attenuation x t := by
  have u0 : u 0 = φ start := h.1 start
  have zconst : EqOn (fun t => (u t).1) (fun _ => (φ start).1) (Ici 0) := by
    refine scalar_unique (v := fun _ _ => 0) (K := 0) (fun _ => LipschitzWith.const' 0)
      u.continuous.fst continuous_const (fun t ht => (h.2 t ht).fst) (fun t _ =>
        (hasDerivAt_const t (φ start).1).hasDerivWithinAt) (congrArg Prod.fst u0)
  have hz (s : ℝ) (hs : -3 ≤ s) : (u s).1 = extend (zPast φ) s := by
    rcases le_or_gt s 0 with hh | hh
    · exact congrArg Prod.fst (h.1 ⟨s, ⟨hs, hh⟩⟩) |>.trans
        (by simp [extend, zPast, Set.projIcc_of_mem _ (show s ∈ History from ⟨hs,hh⟩)])
    · have hz' : (u s).1 = (φ start).1 := zconst (show s ∈ Ici 0 from hh.le)
      rw [hz', extend, Set.projIcc_of_right_le _ hh.le]
      rfl
  have hxc : Continuous x := continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt
  obtain ⟨ε,hε,hlo⟩ := soft_uniform_lower (zPast φ)
  let K : ℝ≥0 := ⟨2 * ε⁻¹, by positivity⟩
  have xeq : EqOn (fun t => (u t).2.1) x (Ici 0) := by
    apply scalar_unique (v := fun t => cap (soft (zPast φ) t)) (K := K)
    · intro t
      exact cap_lipschitz _ (hε.trans_le (hlo t))
        (mul_le_mul_of_nonneg_left (inv_anti₀ hε (hlo t)) (by norm_num))
    · exact u.continuous.snd.fst
    · exact hxc
    · intro t ht
      have hder := (h.2 t ht).snd.fst
      change HasDerivWithinAt (fun t => (u t).2.1)
        (cap (softness (observed (historyAt u t))) ((historyAt u t start).2.1)) (Ici t) t at hder
      rw [observed_eq φ u hz ht] at hder
      simpa [historyAt, start, soft] using hder
    · exact fun t _ => (hx t).hasDerivWithinAt
    · rw [u0, hx₀]
  have htc : Continuous (attenuation x) := continuous_iff_continuousAt.mpr fun t =>
    (attenuation_deriv hxc t).continuousAt
  apply scalar_unique (v := fun t y => -rate x t * y) (K := 1)
  · intro t
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul, abs_neg,
      abs_of_pos (rate_pos x t)]
    exact mul_le_of_le_one_left (abs_nonneg _) (rate_le_one x t)
  · exact u.continuous.snd.snd
  · exact continuous_const.mul htc
  · intro t ht
    have hder := (h.2 t ht).snd.snd
    change HasDerivWithinAt (fun s => (u s).2.2)
      (-rate (fun _ => (u (t+0)).2.1) 0 * (u (t+0)).2.2) (Ici t) t at hder
    have hx' : (u t).2.1 = x t := xeq (show t ∈ Ici 0 from ht)
    rw [add_zero, hx'] at hder
    exact hder
  · intro t ht
    exact ((attenuation_deriv hxc t).const_mul (φ start).2.2).hasDerivWithinAt.congr_deriv (by ring)
  · simp [output, attenuation, u0]

private theorem counter_complete : ForwardComplete counterField := by
  intro φ
  obtain ⟨x,h₀,hx⟩ := exists_hidden (zPast φ) (φ start).2.1
  obtain ⟨u,hu,_⟩ := make_sol φ x h₀ hx
  exact ⟨u,hu⟩

private theorem counter_ols : OLS counterField := by
  refine ⟨id, continuous_id.continuousOn, strictMonoOn_id, rfl, tendsto_id, ?_⟩
  intro φ u h t ht
  obtain ⟨x,h₀,hx⟩ := exists_hidden (zPast φ) (φ start).2.1
  have hw : 0 < attenuation x t := Real.exp_pos _
  rw [all_outputs φ u h x h₀ hx t ht, abs_mul, abs_of_pos hw]
  exact mul_le_of_le_one_right (abs_nonneg _) (attenuation_le_one ht)

private theorem counter_oag : OAG counterField := by
  intro φ u h
  obtain ⟨x,h₀,hx⟩ := exists_hidden (zPast φ) (φ start).2.1
  have ht : Tendsto (fun t => (φ start).2.2 * attenuation x t) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (attenuation_tendsto hx)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (all_outputs φ u h x h₀ hx t ht).symm

/-- At each arbitrarily late time, a history of norm at most one still has output at least exp(-2). -/
private theorem counter_not_ios : ¬ IOS counterField := by
  rintro ⟨β,hmono,hlim,hestimate⟩
  have ev := (hlim 1 (by norm_num)).2.eventually_lt_const (Real.exp_pos (-2))
  obtain ⟨T, hT, hβ⟩ := ((eventually_ge_atTop (1 : ℝ)).and ev).exists
  let k := max 2 T
  have hk : 2 ≤ k := le_max_left _ _
  let φ : Past := ⟨fun s => (oscillatory k s, (1 : ℝ), (1 : ℝ)), by fun_prop⟩
  have hn : ‖φ‖ ≤ 1 := by
    apply (ContinuousMap.norm_le φ (by norm_num)).2
    intro t
    change ‖(oscillatory k t, (1 : ℝ), (1 : ℝ))‖ ≤ 1
    simp [Prod.norm_def, Real.norm_eq_abs, oscillatory, Real.abs_cos_le_one]
  have hz : zPast φ = oscillatory k := by ext; rfl
  obtain ⟨x,h₀,hx⟩ := exists_hidden (zPast φ) (φ start).2.1
  obtain ⟨u,hu,hy⟩ := make_sol φ x h₀ hx
  have hx' : ∀ t, HasDerivAt x (cap (soft (oscillatory k) t) (x t)) t := hz ▸ hx
  have hb := hidden_reaches k hk h₀ hx'
  have hxc : Continuous x := continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt
  have hd := attenuation_bound_below hxc hT (le_max_right 2 T)
    (fun t ht => hb.trans (hidden_mono hx ht))
  have he := hestimate φ u hu T (by linarith)
  rw [hy T (by linarith)] at he
  change |1 * attenuation x T| ≤ _ at he
  have hw : 0 < attenuation x T := Real.exp_pos _
  rw [one_mul, abs_of_pos hw] at he
  exact (not_lt_of_ge (hd.trans <| he.trans <| (hmono T (by linarith)).2.1.monotoneOn
    (show ‖φ‖ ∈ Ici (0 : ℝ) from norm_nonneg φ)
    (show (1 : ℝ) ∈ Ici (0 : ℝ) by norm_num) hn)) hβ

private theorem softness_le_one (v : Signal) : softness v ≤ 1 := by
  let t : UnitInterval := ⟨0, by norm_num⟩
  simpa [gap] using softness_le v (t,t)

private theorem abs_product_diff (a b c d : ℝ) :
    |a*b - c*d| ≤ |a| * |b-d| + |d| * |a-c| := by
  rw [show a*b-c*d = a*(b-d)+(a-c)*d by ring]
  simpa only [abs_mul, mul_comm |a-c| |d|] using abs_add_le (a*(b-d)) ((a-c)*d)

private theorem abs_inv_diff (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |a⁻¹-b⁻¹| ≤ |a-b| := by
  have hp : 0 < a*b := mul_pos (by linarith) (by linarith)
  rw [show a⁻¹-b⁻¹ = (b-a)*(a*b)⁻¹ by field_simp,
    abs_mul, abs_of_nonneg (inv_nonneg.mpr hp.le), abs_sub_comm b a]
  exact mul_le_of_le_one_right (abs_nonneg _) ((inv_le_one₀ hp).mpr (one_le_mul_of_one_le_of_one_le ha hb))

private theorem abs_max_diff (a b c : ℝ) : |max c a - max c b| ≤ |a-b| := by
  have h := (LipschitzWith.id.const_max c).dist_le_mul a b
  simpa [Real.dist_eq] using h

private theorem clip_formula (a d : ℝ) (ha : 0 ≤ a) (hd : 0 < d) :
    min a d⁻¹ = a * (max 1 (a*d))⁻¹ := by
  rcases le_or_gt (a*d) 1 with h | h
  · rw [min_eq_left (by rw [← one_div]; exact (le_div_iff₀ hd).mpr h),
      max_eq_left h, inv_one, mul_one]
  · rw [min_eq_right (by rw [← one_div]; exact (div_le_iff₀ hd).mpr h.le), max_eq_right h.le]
    have ha' : a ≠ 0 := by rintro rfl; norm_num at h
    field_simp

private theorem counter_lipschitz : LipschitzOnBounded counterField := by
  intro R
  let B : ℝ := ↑R + 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let C : ℝ := 1 + B * (2*B+1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨⟨2*B*C + (B+1), by positivity⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro φ hφ ψ hψ
  let ρ := dist φ ψ
  have hρ : 0 ≤ ρ := dist_nonneg
  let x := (φ start).2.1
  let y := (φ start).2.2
  let x' := (ψ start).2.1
  let y' := (ψ start).2.2
  let d := softness (observed φ)
  let d' := softness (observed ψ)
  have hd : 0 < d := softness_pos _
  have hd' : 0 < d' := softness_pos _
  have hd1' : d' ≤ 1 := softness_le_one _
  have hrest : dist (observed φ) (observed ψ) ≤ ρ := by
    rw [ContinuousMap.dist_le_iff_of_nonempty]
    intro s
    let w : History := ⟨-3+s, by constructor <;> linarith [s.2.1,s.2.2]⟩
    exact (le_max_left _ _).trans (ContinuousMap.dist_apply_le_dist
      (f := φ) (g := ψ) w)
  have hdist : |d-d'| ≤ 2*ρ := by
    have h := softness_lipschitz.dist_le_mul (observed φ) (observed ψ)
    exact (show |d-d'| ≤ 2 * dist (observed φ) (observed ψ) by simpa [Real.dist_eq] using h).trans
      (mul_le_mul_of_nonneg_left hrest (by norm_num))
  have hp := ContinuousMap.dist_apply_le_dist (f := φ) (g := ψ) start
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq] at hp
  have hxd : |x-x'| ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans hp
  have hyd : |y-y'| ≤ ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans hp
  have hball (w : Past) (hw : w ∈ closedBall (0 : Past) R) :
      |(w start).2.1| ≤ B ∧ |(w start).2.2| ≤ B := by
    have h := (ContinuousMap.norm_coe_le_norm w start).trans (mem_closedBall_zero_iff.mp hw)
    rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at h
    exact ⟨((le_max_left _ _).trans (le_max_right _ _)).trans (h.trans (by dsimp [B]; linarith)),
      ((le_max_right _ _).trans (le_max_right _ _)).trans (h.trans (by dsimp [B]; linarith))⟩
  obtain ⟨hx,hy⟩ := hball φ hφ
  obtain ⟨hx',hy'⟩ := hball ψ hψ
  let a := |x|
  let a' := |x'|
  have ha : 0 ≤ a := abs_nonneg _
  have ha' : 0 ≤ a' := abs_nonneg _
  have had : |a-a'| ≤ ρ := (abs_abs_sub_abs_le_abs_sub _ _).trans hxd
  let q := max 1 (a*d)
  let q' := max 1 (a'*d')
  have hq : 1 ≤ q := le_max_left _ _
  have hq' : 1 ≤ q' := le_max_left _ _
  have hqd : |q-q'| ≤ (2*B+1)*ρ := by
    have h := (abs_max_diff (a*d) (a'*d') 1).trans (abs_product_diff a d a' d')
    rw [abs_of_nonneg ha, abs_of_nonneg hd'.le] at h
    calc
      _ ≤ a*|d-d'| + d'*|a-a'| := h
      _ ≤ B*(2*ρ)+1*ρ := add_le_add (mul_le_mul hx hdist (abs_nonneg _) hB)
        (mul_le_mul hd1' had (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  let l := min a d⁻¹
  let l' := min a' d'⁻¹
  have hl : 0 ≤ l := le_min ha (inv_nonneg.mpr hd.le)
  have hl' : 0 ≤ l' := le_min ha' (inv_nonneg.mpr hd'.le)
  have hld : |l-l'| ≤ C*ρ := by
    have h := abs_product_diff a q⁻¹ a' q'⁻¹
    rw [← clip_formula a d ha hd, ← clip_formula a' d' ha' hd'] at h
    have hi := (abs_inv_diff q q' hq hq').trans hqd
    have hp' : 0 ≤ q'⁻¹ := inv_nonneg.mpr (by linarith)
    rw [abs_of_nonneg ha, abs_of_nonneg hp'] at h
    calc
      _ ≤ a*|q⁻¹-q'⁻¹| + q'⁻¹*|a-a'| := h
      _ ≤ B*((2*B+1)*ρ) + 1*ρ := add_le_add (mul_le_mul hx hi (abs_nonneg _) hB)
        (mul_le_mul ((inv_le_one₀ (by linarith)).mpr hq') had (abs_nonneg _) (by norm_num))
      _ = _ := by dsimp [C]; ring
  have hc : |l^2-l'^2| ≤ (2*B*C)*ρ := by
    have h := abs_product_diff l l l' l'
    rw [abs_of_nonneg hl, abs_of_nonneg hl'] at h
    calc
      _ ≤ l*|l-l'| + l'*|l-l'| := by simpa [pow_two] using h
      _ ≤ B*(C*ρ)+B*(C*ρ) := add_le_add
        (mul_le_mul ((min_le_left _ _).trans hx) hld (abs_nonneg _) hB)
        (mul_le_mul ((min_le_left _ _).trans hx') hld (abs_nonneg _) hB)
      _ = _ := by ring
  let z := rate (fun _ => x) 0
  let z' := rate (fun _ => x') 0
  have hzd : |z-z'| ≤ ρ := by
    change |(1+max 0 x)⁻¹ - (1+max 0 x')⁻¹| ≤ ρ
    refine (abs_inv_diff _ _ (le_add_of_nonneg_right (le_max_left _ _))
      (le_add_of_nonneg_right (le_max_left _ _))).trans ?_
    rw [show 1+max 0 x-(1+max 0 x') = max 0 x-max 0 x' by ring]
    exact (abs_max_diff x x' 0).trans hxd
  have hout : |(-z)*y - (-z')*y'| ≤ (B+1)*ρ := by
    rw [show (-z)*y - (-z')*y' = -(z*y-z'*y') by ring, abs_neg]
    have h := abs_product_diff z y z' y'
    rw [abs_of_pos (rate_pos _ _ : 0 < z)] at h
    calc
      _ ≤ z*|y-y'| + |y'| * |z-z'| := h
      _ ≤ 1*ρ+B*ρ := add_le_add (mul_le_mul (rate_le_one _ _) hyd (abs_nonneg _) (by norm_num))
        (mul_le_mul hy' hzd (abs_nonneg _) hB)
      _ = _ := by ring
  change dist ((0 : ℝ), l^2, (-z)*y) (0, l'^2, (-z')*y') ≤ (2*B*C+(B+1))*ρ
  rw [Prod.dist_eq, Prod.dist_eq, dist_self, Real.dist_eq, Real.dist_eq, max_le_iff, max_le_iff]
  refine ⟨by positivity, hc.trans ?_, hout.trans ?_⟩
  · rw [add_mul]
    exact le_add_of_nonneg_right (show 0 ≤ (B+1)*ρ by positivity)
  · rw [add_mul]
    have hnonneg : 0 ≤ (2*B*C)*ρ := by positivity
    linarith

private theorem counter_zero : counterField 0 = 0 := by
  have h := inv_nonneg.mpr (softness_pos (observed 0)).le
  simp [counterField, cap, min_eq_left h]

private theorem counterexample :
    ¬ (∀ f : Field, f 0 = 0 → LipschitzOnBounded f → ForwardComplete f → OLS f → OAG f →
      OLS f ∧ IOS f) := by
  intro h
  exact counter_not_ios (h counterField counter_zero counter_lipschitz counter_complete
    counter_ols counter_oag).2

end

end OMA.S_arxiv_2206_06167

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2206_06167.main) :=
  OMA.S_arxiv_2206_06167.counterexample
