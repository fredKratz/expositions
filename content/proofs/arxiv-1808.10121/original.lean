import OMAStatements.S_arxiv_1808_10121

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BigOperators
namespace OMA.StairWork

noncomputable def U : Measure ℝ := volume.restrict (Ioc 0 1)
instance : IsProbabilityMeasure U := ⟨by simp [U, Real.volume_Ioc]⟩
noncomputable def P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => U)
instance : IsProbabilityMeasure P := by unfold P; infer_instance
lemma map_eval (n : ℕ) : P.map (fun w => w n) = U :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => U) n).map_eq
lemma coords : iIndepFun (fun (i : ℕ) (w : ℕ → ℝ) => w i) P := by
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)).2
  simp only [map_eval]
  exact Measure.map_id

def shift (n : ℕ) (w : ℕ → ℝ) (i : ℕ) := w (n+i)
lemma shift_meas (n : ℕ) : Measurable (shift n) := measurable_pi_lambda _ fun i => measurable_pi_apply (n+i)
lemma map_shift (n : ℕ) : P.map (shift n) = P := by
  have hc := coords.precomp (g := fun i : ℕ => n+i) (by intro i j h; exact Nat.add_left_cancel h)
  have he : (fun w i => w (n+i)) = shift n := rfl
  rw [← he, hc.map_fun_eq_infinitePi_map (fun i => measurable_pi_apply (n+i))]
  change (Measure.infinitePi fun i : ℕ => P.map (fun w => w (n+i))) = P
  simp only [map_eval]; rfl
lemma shift_prob (n : ℕ) {G : Set (ℕ → ℝ)} (hm : MeasurableSet G) : P (shift n ⁻¹' G) = P G := by
  rw [← Measure.map_apply (shift_meas n) hm, map_shift]

abbrev coord (i : ℕ) := MeasurableSpace.comap (fun (w : ℕ → ℝ) => w i) inferInstance
abbrev pastS (n : ℕ) := ⨆ i ∈ Iio n, coord i
abbrev tailS (n : ℕ) := ⨆ (i : ℕ) (_ : n ≤ i), coord i
lemma meas_coord (i : ℕ) : Measurable[coord i] (fun w : ℕ → ℝ => w i) := Measurable.of_comap_le le_rfl
lemma meas_past (n : ℕ) : Measurable[pastS n] (fun (w : ℕ → ℝ) (i : Iio n) => w i) := by
  refine @measurable_pi_lambda _ _ _ (pastS n) _ _ fun i => ?_
  exact (meas_coord i).mono (le_iSup₂ (f := fun i (_ : i ∈ Iio n) => coord i) (i : ℕ) i.property) le_rfl
lemma meas_tail {n k : ℕ} (h : n ≤ k) : Measurable[tailS n] (shift k) := by
  refine @measurable_pi_lambda _ _ _ (tailS n) _ _ fun i => ?_
  exact (meas_coord (k+i)).mono (le_iSup₂ (f := fun i (_ : n ≤ i) => coord i) (k+i) (by omega)) le_rfl
lemma past_future (n : ℕ) : IndepFun (fun (w : ℕ → ℝ) (i : Iio n) => w i) (shift n) P := by
  change Indep (MeasurableSpace.comap (fun (w : ℕ → ℝ) (i : Iio n) => w i) inferInstance) (MeasurableSpace.comap (shift n) inferInstance) P
  have h := indep_biSup_compl (fun i : ℕ => (measurable_pi_apply i : Measurable (fun w : ℕ → ℝ => w i)).comap_le) coords (Iio n)
  have he : (⨆ i ∈ (Iio n)ᶜ, coord i) = tailS n := by simp [tailS]
  rw [he] at h
  intro s t hs ht
  exact h s t ((meas_past n).comap_le s hs) ((meas_tail le_rfl).comap_le t ht)
lemma shift_ev (G : Set (ℕ → ℝ)) (hm : MeasurableSet G) (hp : 0 < P G) :
    ∀ᵐ w ∂P, ∃ n : ℕ, shift n w ∈ G := by
  let V (N : ℕ) := ⋃ n : Ici N, shift n ⁻¹' G
  let T := ⋂ N : ℕ, V N
  have hV (N : ℕ) : MeasurableSet (V N) := MeasurableSet.iUnion (fun n => hm.preimage (shift_meas n))
  have hant : Antitone V := by
    intro i j hij w hw
    simp only [V, mem_iUnion, Subtype.exists, mem_Ici] at hw ⊢
    obtain ⟨n, hn, h⟩ := hw
    exact ⟨n, hij.trans hn, h⟩
  have ht : MeasurableSet[Filter.limsup coord atTop] T := by
    rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
    intro K
    have hT : T = ⋂ j : ℕ, V (K+j) := by
      ext w; simp only [T, mem_iInter]; constructor
      · intro h j; exact h _
      · intro h j; exact hant (show j ≤ K+j by omega) (h j)
    rw [hT]
    refine @MeasurableSet.iInter _ _ (tailS K) _ _ fun j => ?_
    refine @MeasurableSet.iUnion _ _ (tailS K) _ _ fun i => ?_
    exact (meas_tail (show K ≤ (i : ℕ) from (Nat.le_add_right K j).trans i.property)) hm
  have hpos : 0 < P T := by
    change 0 < P (⋂ N : ℕ, V N)
    rw [hant.measure_iInter (fun n => (hV n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
    refine hp.trans_le (le_iInf fun n => ?_)
    have hle : shift n ⁻¹' G ⊆ V n := subset_iUnion (fun i : Ici n => shift i ⁻¹' G) ⟨n, by simp⟩
    rw [← shift_prob n hm]
    exact measure_mono hle
  have h1 : P T = 1 := (measure_zero_or_one_of_measurableSet_limsup_atTop (fun i => (measurable_pi_apply i : Measurable (fun w : ℕ → ℝ => w i)).comap_le) coords ht).resolve_left hpos.ne'
  have hae : ∀ᵐ w ∂P, w ∈ T := (mem_ae_iff_prob_eq_one (MeasurableSet.iInter hV)).2 h1
  filter_upwards [hae] with w hw
  obtain ⟨n, hn⟩ := mem_iUnion.1 (mem_iInter.1 hw (0 : ℕ))
  exact ⟨n, hn⟩

lemma small_of_ae (V : ℕ → Set (ℕ → ℝ)) (hm : ∀ n, MeasurableSet (V n)) (ha : Antitone V)
    (h : ∀ᵐ w ∂P, ∃ n, w ∉ V n) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ n, P (V n) < ε := by
  have hz : P (⋂ n, V n) = 0 := by
    rw [ae_iff] at h
    convert h using 2
    ext w; simp
  have hi := ha.measure_iInter (μ := P) (fun n => (hm n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩
  rw [hz] at hi
  by_contra! hc
  have hh := le_iInf hc
  rw [← hi] at hh
  exact hε.not_ge hh

lemma vol_left {x : ℝ} (h1 : x ≤ 1) : U (Iic x) = ENNReal.ofReal x := by
  rw [U, Measure.restrict_apply measurableSet_Iic]
  have : Iic x ∩ Ioc 0 1 = Ioc 0 x := by
    ext y; simp only [mem_inter_iff, mem_Iic, mem_Ioc]; constructor
    · rintro ⟨h,h',_⟩; exact ⟨h',h⟩
    · rintro ⟨h,h'⟩; exact ⟨h',h,h'.trans h1⟩
  rw [this, Real.volume_Ioc, sub_zero]
lemma vol_right {x : ℝ} (h0 : 0 ≤ x) : U (Ioi x) = ENNReal.ofReal (1-x) := by
  rw [U, Measure.restrict_apply measurableSet_Ioi]
  have : Ioi x ∩ Ioc 0 1 = Ioc x 1 := by
    ext y; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]; constructor
    · rintro ⟨h, _, h'⟩; exact ⟨h,h'⟩
    · rintro ⟨h,h'⟩; exact ⟨h,h0.trans_lt h,h'⟩
  rw [this, Real.volume_Ioc]
lemma vol_mid {x y : ℝ} (h0 : 0 ≤ x) (h1 : y ≤ 1) : U (Ioc x y) = ENNReal.ofReal (y-x) := by
  rw [U, Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr (show Ioc x y ⊆ Ioc 0 1 from fun _ h => ⟨h0.trans_lt h.1, h.2.trans h1⟩), Real.volume_Ioc]

noncomputable def inc (l r u : ℝ) : ℝ := (Iic l).indicator (fun _ => 1) u - (Ioi (1-r)).indicator (fun _ => 1) u
lemma inc_meas (l r : ℝ) : Measurable (inc l r) :=
  (measurable_const.indicator measurableSet_Iic).sub (measurable_const.indicator measurableSet_Ioi)
lemma inc_int (l r : ℝ) : Integrable (inc l r) U :=
  ((integrable_const (1 : ℝ)).indicator measurableSet_Iic).sub ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi)
lemma inc_mean {l r : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) : ∫ u, inc l r u ∂U = l-r := by
  unfold inc
  rw [integral_sub ((integrable_const (1 : ℝ)).indicator measurableSet_Iic) ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi),
      integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioi]
  simp only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_one]
  rw [vol_left hl', vol_right (by linarith), ENNReal.toReal_ofReal hl, sub_sub_cancel, ENNReal.toReal_ofReal hr]
noncomputable def sums (l r : ℝ) (w : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, inc l r (w i)
lemma sums_meas (l r : ℝ) (n : ℕ) : Measurable (fun w => sums l r w n) :=
  Finset.measurable_sum _ fun i _ => (inc_meas l r).comp (measurable_pi_apply i)
lemma sums_tendsto {l r : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) (h : r < l) :
    ∀ᵐ w ∂P, Tendsto (sums l r w) atTop atTop := by
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i w => inc l r (w i)
  have hm (i : ℕ) : Measurable (X i) := (inc_meas l r).comp (measurable_pi_apply i)
  have hin : Integrable (X 0) P := by
    have hi := inc_int l r
    rw [← map_eval 0] at hi
    exact hi.comp_measurable (measurable_pi_apply 0)
  have hi := coords.comp (fun _ => inc l r) (fun _ => inc_meas l r)
  have hid (i : ℕ) : IdentDistrib (X i) (X 0) P P := by
    refine ⟨(hm i).aemeasurable, (hm 0).aemeasurable, ?_⟩
    change P.map (inc l r ∘ (fun w : ℕ → ℝ => w i)) = P.map (inc l r ∘ (fun w : ℕ → ℝ => w 0))
    rw [← Measure.map_map (inc_meas l r) (measurable_pi_apply i), ← Measure.map_map (inc_meas l r) (measurable_pi_apply 0), map_eval, map_eval]
  have hex : ∫ w, X 0 w ∂P = l-r := by
    change ∫ w, inc l r (w 0) ∂P = _
    rw [← integral_map (measurable_pi_apply 0).aemeasurable, map_eval, inc_mean hl hl' hr hr']
    exact (inc_meas l r).aestronglyMeasurable
  filter_upwards [strong_law_ae_real X hin (fun _ _ hij => hi.indepFun hij) hid] with w hw
  rw [hex] at hw
  have hpos : 0 < (l-r)/2 := by linarith
  have hh := hw.eventually (Ioi_mem_nhds (show (l-r)/2 < l-r by linarith))
  apply tendsto_atTop_mono' (f₁ := fun n : ℕ => (l-r)/2 * (n : ℝ))
  · filter_upwards [hh, eventually_gt_atTop (0 : ℕ)] with n hn hn'
    have hn₁ : (l-r)/2 < sums l r w n / (n : ℝ) := hn
    exact ((le_div_iff₀ (by exact_mod_cast hn')).mp hn₁.le)
  · exact tendsto_natCast_atTop_atTop.const_mul_atTop hpos

lemma sums_lb (l r : ℝ) (w : ℕ → ℝ) (t : ℕ) : -(t : ℝ) ≤ sums l r w t := by
  induction t with
  | zero => simp [sums]
  | succ t ih =>
    rw [sums, Finset.sum_range_succ]
    change -(↑(t+1) : ℝ) ≤ sums l r w t + inc l r (w t)
    push_cast
    unfold inc
    simp only [indicator, mem_Iic, mem_Ioi]
    split_ifs <;> linarith

def survive (l r : ℝ) (D : ℕ) : Set (ℕ → ℝ) := {w | ∀ t, -(D : ℝ) ≤ sums l r w t}
lemma survive_meas (l r : ℝ) (D : ℕ) : MeasurableSet (survive l r D) := by
  have he : survive l r D = ⋂ t : ℕ, (fun w => sums l r w t) ⁻¹' Ici (-(D : ℝ)) := by ext w; simp [survive]
  rw [he]; exact MeasurableSet.iInter fun t => measurableSet_Ici.preimage (sums_meas _ _ t)
lemma survive_prob {l r : ℝ} (h : ∀ᵐ w ∂P, Tendsto (sums l r w) atTop atTop) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ D, P (survive l r D)ᶜ < ε := by
  apply small_of_ae (fun D => (survive l r D)ᶜ) (fun D => (survive_meas _ _ D).compl) _ _ hε
  · intro a b hab w hw ha
    exact hw (fun t => (neg_le_neg (by exact_mod_cast hab)).trans (ha t))
  · filter_upwards [h] with w hw
    obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 hw 0)
    refine ⟨N, fun hneg => hneg ?_⟩
    intro t
    by_cases ht : N ≤ t
    · exact (neg_nonpos.mpr (by positivity : (0 : ℝ) ≤ N)).trans (hN t ht)
    · exact (neg_le_neg (by exact_mod_cast (show t ≤ N by omega))).trans (sums_lb l r w t)

noncomputable def weight (x : ℕ) : ℝ := 1 / ((x / 2 + 1 : ℕ) : ℝ)^2
noncomputable def frac (x y : ℕ) : ℝ := weight y / (weight x + weight y)
noncomputable def p (a : ℝ) (x : ℕ) : ℝ := (1/2+4/a)*frac x (x+1)
noncomputable def q (a : ℝ) (x : ℕ) : ℝ := if x = 0 then 0 else (1/2-4/a)*frac x (x-1)
noncomputable def K (a : ℝ) (x y : ℕ) : ℝ≥0∞ := ENNReal.ofReal (if y = x then 1 - p a x - q a x else if y = x+1 then p a x else if y+1 = x then q a x else 0)
lemma frac_eq (x y : ℕ) : frac x y = ((x/2+1 : ℕ) : ℝ)^2 / (((x/2+1 : ℕ) : ℝ)^2 + ((y/2+1 : ℕ) : ℝ)^2) := by
  have hx : (0:ℝ) < ((x/2+1 : ℕ) : ℝ) := by positivity
  have hy : (0:ℝ) < ((y/2+1 : ℕ) : ℝ) := by positivity
  unfold frac weight
  field_simp
  ring
lemma frac_bounds (x y : ℕ) : 0 ≤ frac x y ∧ frac x y ≤ 1 := by
  rw [frac_eq]
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg ((y/2+1 : ℕ) : ℝ)])⟩
lemma frac_up (k : ℕ) : (1/5 : ℝ) ≤ frac k (k+1) ∧ frac k (k+1) ≤ 1/2 := by
  rw [frac_eq]
  let x : ℝ := ((k/2+1 : ℕ) : ℝ)
  let y : ℝ := (((k+1)/2+1 : ℕ) : ℝ)
  change 1/5 ≤ x^2/(x^2+y^2) ∧ x^2/(x^2+y^2) ≤ 1/2
  have hxy : x ≤ y := by dsimp [x,y]; exact_mod_cast (show k/2+1 ≤ (k+1)/2+1 by omega)
  have hyx : y ≤ 2*x := by dsimp [x,y]; exact_mod_cast (show (k+1)/2+1 ≤ 2*(k/2+1) by omega)
  have hx : 0 < x := by dsimp [x]; positivity
  have hd : 0 < x^2+y^2 := by positivity
  exact ⟨(le_div_iff₀ hd).2 (by nlinarith [mul_nonneg (sub_nonneg.mpr hyx) (show 0 ≤ 2*x+y by linarith)]),
    (div_le_iff₀ hd).2 (by nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ y+x by linarith)])⟩
lemma a_bounds {a : ℝ} (ha : 8 ≤ a) : 0 ≤ 4/a ∧ 4/a ≤ 1/2 := by
  have h : 0 < a := by linarith
  exact ⟨by positivity, (div_le_iff₀ h).2 (by linarith)⟩
lemma p_lb {a : ℝ} (ha : 8 ≤ a) (x : ℕ) : (1/10 : ℝ) ≤ p a x := by
  obtain ⟨h,_⟩ := a_bounds ha
  unfold p
  calc
    _ = (1/2 : ℝ)*(1/5) := by norm_num
    _ ≤ _ := mul_le_mul (by linarith) (frac_up x).1 (by norm_num) (by linarith)
lemma pq {a : ℝ} (ha : 8 ≤ a) (x : ℕ) : 0 ≤ p a x ∧ p a x ≤ 1/2 ∧ 0 ≤ q a x ∧ q a x ≤ 1/2 := by
  obtain ⟨h,h'⟩ := a_bounds ha
  have hf := frac_bounds x (x-1)
  refine ⟨(by norm_num : (0:ℝ) ≤ 1/10).trans (p_lb ha x), ?_, ?_⟩
  · unfold p
    calc
      _ ≤ 1*(1/2) := mul_le_mul (by linarith) (frac_up x).2 (frac_bounds x (x+1)).1 (by norm_num)
      _ = _ := one_mul _
  · unfold q
    split_ifs
    · norm_num
    · exact ⟨mul_nonneg (by linarith) hf.1, (mul_le_mul (show 1/2-4/a ≤ 1/2 by linarith) hf.2 hf.1 (by norm_num)).trans_eq (mul_one _)⟩
noncomputable def l (b : ℕ) : ℝ := 1/4+1/(b : ℝ)
noncomputable def r (b : ℕ) : ℝ := 1/4-1/(b : ℝ)
lemma ratio_bounds {B x : ℝ} (hB : 0 < B) (hx : B ≤ x) :
    1/2-1/B ≤ x^2/(x^2+(x+1)^2) ∧ (x+1)^2/(x^2+(x+1)^2) ≤ 1/2+1/B := by
  have hx0 : 0 < x := by linarith
  have hd : 0 < x^2+(x+1)^2 := by positivity
  have h : B*((x+1)^2-x^2) ≤ 2*(x^2+(x+1)^2) := by
    rw [show (x+1)^2-x^2 = 2*x+1 by ring]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 2*x+1 by linarith)]
  have h' : (x+1)^2-x^2 ≤ (2/B)*(x^2+(x+1)^2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hB]
    simpa [mul_comm] using h
  rw [show 2/B = 2*(1/B) by ring] at h'
  exact ⟨(le_div_iff₀ hd).2 (by nlinarith), (div_le_iff₀ hd).2 (by nlinarith)⟩
lemma ratio_eq {x : ℝ} (hx : 0 < x) : x^2/(x^2+x^2) = 1/2 :=
  (div_eq_iff (by positivity)).2 (by ring)
lemma drift {b k : ℕ} (hb : 8 ≤ b) (hk : 2*b ≤ k) : l b ≤ p b k ∧ q b k ≤ r b := by
  let B : ℝ := b
  have hB : (8 : ℝ) ≤ B := by dsimp [B]; exact_mod_cast hb
  have hB0 : 0 < B := by linarith
  have hi : 0 ≤ 1/B := by positivity
  have hu : 1/2-1/B ≤ frac k (k+1) := by
    rw [frac_eq]
    let x : ℝ := ((k/2+1 : ℕ) : ℝ)
    have hx : B ≤ x := by dsimp [B,x]; exact_mod_cast (show b ≤ k/2+1 by omega)
    have hcases : (k+1)/2+1 = k/2+1 ∨ (k+1)/2+1 = (k/2+1)+1 := by omega
    rcases hcases with h|h
    · rw [h]
      change 1/2-1/B ≤ x^2/(x^2+x^2)
      rw [ratio_eq (show 0 < x by linarith)]
      linarith
    · rw [h]
      simpa only [x, Nat.cast_add, Nat.cast_one] using (ratio_bounds hB0 hx).1
  have hd : frac k (k-1) ≤ 1/2+1/B := by
    rw [frac_eq]
    let x : ℝ := (((k-1)/2+1 : ℕ) : ℝ)
    have hx : B ≤ x := by dsimp [B,x]; exact_mod_cast (show b ≤ (k-1)/2+1 by omega)
    have hcases : k/2+1 = (k-1)/2+1 ∨ k/2+1 = ((k-1)/2+1)+1 := by omega
    rcases hcases with h|h
    · rw [h]
      change x^2/(x^2+x^2) ≤ 1/2+1/B
      rw [ratio_eq (show 0 < x by linarith)]
      linarith
    · rw [h, Nat.cast_add, Nat.cast_one, add_comm ((x+1)^2) (x^2)]
      exact (ratio_bounds hB0 hx).2
  have hk0 : k ≠ 0 := by omega
  unfold p q l r
  rw [if_neg hk0]
  change 1/4+1/B ≤ (1/2+4/B)*frac k (k+1) ∧ (1/2-4/B)*frac k (k-1) ≤ 1/4-1/B
  obtain ⟨h0,h1⟩ := a_bounds hB
  have he : 4/B = 4*(1/B) := by ring
  constructor
  · calc
      _ ≤ (1/2+4/B)*(1/2-1/B) := by
        rw [he]
        nlinarith [mul_nonneg hi (show 0 ≤ 1/2-4/B by linarith)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (by linarith)
  · calc
      _ ≤ (1/2-4/B)*(1/2+1/B) := mul_le_mul_of_nonneg_left hd (by linarith)
      _ ≤ _ := by rw [he]; nlinarith [sq_nonneg (1/B)]
lemma positive_drift {b : ℕ} (hb : 8 ≤ b) : ∀ᵐ w ∂P, Tendsto (sums (l b) (r b) w) atTop atTop := by
  have hB : (8 : ℝ) ≤ b := by exact_mod_cast hb
  have hp : (0 : ℝ) < b := by linarith
  have h : 0 < 1/(b : ℝ) := by positivity
  have hh : 1/(b : ℝ) ≤ 1/8 := (div_le_iff₀ hp).mpr (by linarith)
  apply sums_tendsto <;> simp only [l,r] <;> linarith

noncomputable def step (b : ℝ) (k : ℕ) (u : ℝ) : ℕ :=
  if u ≤ p b k then k + 1 else if 1 - q b k < u then k - 1 else k
lemma step_dom {b k : ℕ} (hb : 8 ≤ b) (hk : 2*b ≤ k) (u : ℝ) :
    (k : ℝ) + inc (l b) (r b) u ≤ (step b k u : ℝ) := by
  obtain ⟨hl,hr⟩ := drift hb hk
  have hK : (1 : ℕ) ≤ k := by omega
  unfold step inc
  simp only [indicator, mem_Iic, mem_Ioi]
  split_ifs <;> push_cast [hK] <;> linarith
lemma measurable_step (b : ℝ) : Measurable (fun z : ℕ × ℝ => step b z.1 z.2) := by
  have hp : Measurable (p b) := measurable_of_countable _
  have hq : Measurable (q b) := measurable_of_countable _
  unfold step
  apply Measurable.ite (measurableSet_le measurable_snd (hp.comp measurable_fst))
  · fun_prop
  apply Measurable.ite (measurableSet_lt (measurable_const.sub (hq.comp measurable_fst)) measurable_snd)
  · fun_prop
  · exact measurable_fst
noncomputable def run (a : ℕ → ℝ) (x : ℕ) (w : ℕ → ℝ) : ℕ → ℕ
  | 0 => x
  | n+1 => step (a n) (run a x w n) (w n)
lemma run_meas (a : ℕ → ℝ) (x n : ℕ) : Measurable (fun w => run a x w n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (measurable_step _).comp (ih.prodMk (measurable_pi_apply n))
lemma run_congr (a c : ℕ → ℝ) (x n : ℕ) (w : ℕ → ℝ) (h : ∀ i < n, a i = c i) : run a x w n = run c x w n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, run, ih (fun i hi => h i (by omega)), h n (by omega)]
lemma run_shift (a : ℕ → ℝ) (x : ℕ) (w : ℕ → ℝ) (s t : ℕ) :
    run a x w (s+t) = run (fun i => a (s+i)) (run a x w s) (shift s w) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.add_succ, run, run, ih]; rfl
noncomputable abbrev hom (b x : ℕ) (w : ℕ → ℝ) := run (fun _ => (b : ℝ)) x w
lemma hom_shift (b x : ℕ) (w : ℕ → ℝ) (s t : ℕ) :
    hom b x w (s+t) = hom b (hom b x w s) (shift s w) t := run_shift _ _ _ _ _
lemma run_dom {b x D : ℕ} (hb : 8 ≤ b) (hx : 2*b+D ≤ x) {w : ℕ → ℝ} (hw : w ∈ survive (l b) (r b) D) (t : ℕ) :
    (x : ℝ) + sums (l b) (r b) w t ≤ hom b x w t := by
  have hxR : (2 : ℝ)*b+D ≤ x := by exact_mod_cast hx
  induction t with
  | zero => simp [sums, run]
  | succ t ih =>
    have ht : 2*b ≤ hom b x w t := by
      have h := hw t
      have hh : (2 : ℝ)*b ≤ hom b x w t := by linarith
      exact_mod_cast hh
    have hd := step_dom hb ht (w t)
    rw [show sums (l b) (r b) w (t+1) = sums (l b) (r b) w t + inc (l b) (r b) (w t) by simp [sums, Finset.sum_range_succ]]
    change _ ≤ (step b (hom b x w t) (w t) : ℝ)
    linarith
lemma run_safe {b x D : ℕ} (hb : 8 ≤ b) (hx : 2*b+D ≤ x) {w : ℕ → ℝ} (hw : w ∈ survive (l b) (r b) D) (t : ℕ) :
    2*b ≤ hom b x w t := by
  have hxR : (2 : ℝ)*b+D ≤ x := by exact_mod_cast hx
  have h := hw t
  have hd := run_dom hb hx hw t
  have hh : (2 : ℝ)*b ≤ hom b x w t := by linarith
  exact_mod_cast hh
lemma run_ups {b : ℕ} (hb : 8 ≤ b) (x L : ℕ) {w : ℕ → ℝ} (hw : ∀ i < L, w i ≤ 1/10) :
    hom b x w L = x+L := by
  induction L with
  | zero => simp [run]
  | succ L ih =>
    have hr := ih (fun i hi => hw i (by omega))
    change step b (hom b x w L) (w L) = _
    rw [hr, step, if_pos ((hw L (by omega)).trans (p_lb (by exact_mod_cast hb) _)), Nat.add_assoc]

lemma hom_uniform {b : ℕ} (hb : 8 ≤ b) (H : ℕ) :
    ∀ᵐ w ∂P, ∃ N, ∀ t ≥ N, ∀ x, H ≤ hom b x w t := by
  have hsum := positive_drift hb
  obtain ⟨D, hD⟩ := survive_prob hsum (show (0 : ℝ≥0∞) < 1 by simp)
  let L := 2*b+D
  let A : Set (Iio L → ℝ) := ⋂ i : Iio L, (fun u : Iio L → ℝ => u i) ⁻¹' Iic (1/10)
  let past : (ℕ → ℝ) → (Iio L → ℝ) := fun w i => w i
  let S := survive (l b) (r b) D
  let G := past ⁻¹' A ∩ shift L ⁻¹' S
  have hmA : MeasurableSet A := MeasurableSet.iInter fun i => measurableSet_Iic.preimage (measurable_pi_apply i)
  have hmS : MeasurableSet S := survive_meas _ _ _
  have hmG : MeasurableSet G := (hmA.preimage (measurable_pi_lambda _ fun i => measurable_pi_apply (i : ℕ))).inter (hmS.preimage (shift_meas L))
  have hpA : 0 < P (past ⁻¹' A) := by
    have he : past ⁻¹' A = (↑(Finset.range L) : Set ℕ).pi (fun _ => Iic (1/10)) := by
      ext w; simp [past, A]
    rw [he, P, Measure.infinitePi_pi _ (fun _ _ => measurableSet_Iic), vol_left (by norm_num)]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => by norm_num)
  have hpS : 0 < P S := by
    by_contra! hp
    have hz : P S = 0 := le_antisymm hp bot_le
    change P Sᶜ < 1 at hD
    rw [measure_compl hmS (measure_ne_top _ _), hz, measure_univ, tsub_zero] at hD
    exact (lt_irrefl _ hD)
  have hpG : 0 < P G := by
    change 0 < P (past ⁻¹' A ∩ shift L ⁻¹' S)
    rw [(past_future L).measure_inter_preimage_eq_mul A S hmA hmS, shift_prob L hmS]
    exact pos_iff_ne_zero.mpr (mul_ne_zero hpA.ne' hpS.ne')
  have hsall : ∀ᵐ w ∂P, ∀ j : ℕ, Tendsto (sums (l b) (r b) (shift j w)) atTop atTop := by
    rw [ae_all_iff]
    intro j
    exact (show MeasurePreserving (shift j) P P from ⟨shift_meas j, map_shift j⟩).quasiMeasurePreserving.ae hsum
  filter_upwards [shift_ev G hmG hpG, hsall] with w hw hs
  obtain ⟨s, hG⟩ := hw
  have ha (i : ℕ) (hi : i < L) : shift s w i ≤ 1/10 := mem_iInter.1 hG.1 ⟨i, hi⟩
  have hsh : shift L (shift s w) = shift (s+L) w := by funext i; simp [shift, Nat.add_assoc]
  have hS : shift (s+L) w ∈ S := by rw [← hsh]; exact hG.2
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 (hs (s+L)) (H : ℝ))
  refine ⟨s+L+N, fun t ht x => ?_⟩
  have hx : L ≤ hom b x w (s+L) := by
    rw [hom_shift, run_ups hb _ L ha]
    omega
  let j := t-(s+L)
  have he : s+L+j = t := by dsimp [j]; omega
  have hsum' := hN j (by dsimp [j]; omega)
  have hd := run_dom hb hx hS j
  have hz : (H : ℝ) ≤ hom b (hom b x w (s+L)) (shift (s+L) w) j := by linarith [show 0 ≤ (hom b x w (s+L) : ℝ) by positivity]
  rw [← hom_shift, he] at hz
  exact_mod_cast hz

def low (b H t : ℕ) : Set (ℕ → ℝ) := {w | ∃ x, hom b x w t < H}
lemma low_meas (b H t : ℕ) : MeasurableSet (low b H t) := by
  have he : low b H t = ⋃ x : ℕ, (fun w => hom b x w t) ⁻¹' Iio H := by ext w; simp [low]
  rw [he]
  exact MeasurableSet.iUnion fun x => (Set.to_countable (Iio H)).measurableSet.preimage (run_meas _ x t)
lemma endpoint {b : ℕ} (hb : 8 ≤ b) (H : ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ m > 0, P (low b H m) < ε := by
  let V (n : ℕ) := ⋃ t : Ici n, low b H t
  have hM (n : ℕ) : MeasurableSet (V n) := MeasurableSet.iUnion fun t => low_meas b H t
  have hant : Antitone V := by
    intro a b hab w
    simp only [V, mem_iUnion, Subtype.exists, mem_Ici]
    rintro ⟨t, ht, hw⟩
    exact ⟨t, hab.trans ht, hw⟩
  obtain ⟨n, hn⟩ := small_of_ae V hM hant (by
    filter_upwards [hom_uniform hb H] with w hw
    obtain ⟨n, hn⟩ := hw
    refine ⟨n, ?_⟩
    simpa [V, low, not_lt] using hn) hε
  refine ⟨n+1, by omega, lt_of_le_of_lt (measure_mono ?_) hn⟩
  exact subset_iUnion (fun t : Ici n => low b H t) ⟨n+1, show n+1 ∈ Ici n from Nat.le_succ n⟩

lemma epoch_exists (T : ℕ → ℕ) (hT : StrictMono T) (t : ℕ) : ∃ n : ℕ, t < T (n+1) :=
  ⟨t, (Nat.lt_succ_self t).trans_le (hT.id_le (t+1))⟩
def epoch (T : ℕ → ℕ) (hT : StrictMono T) (t : ℕ) : ℕ := Nat.find (epoch_exists T hT t)
lemma epoch_lt (T : ℕ → ℕ) (hT : StrictMono T) (t : ℕ) : t < T (epoch T hT t + 1) := Nat.find_spec (epoch_exists T hT t)
lemma epoch_mono (T : ℕ → ℕ) (hT : StrictMono T) : Monotone (epoch T hT) := by
  intro t u htu
  exact Nat.find_min' (epoch_exists T hT t) (htu.trans_lt (epoch_lt T hT u))
lemma epoch_ge_bound (T : ℕ → ℕ) (hT : StrictMono T) {t n : ℕ} (hl : T n ≤ t) : n ≤ epoch T hT t := by
  by_contra! hh
  exact (epoch_lt T hT t).not_ge ((hT.monotone (by omega)).trans hl)
lemma epoch_eq (T : ℕ → ℕ) (hT : StrictMono T) {t n : ℕ} (hl : T n ≤ t) (hu : t < T (n+1)) : epoch T hT t = n :=
  le_antisymm (Nat.find_min' (epoch_exists T hT t) hu) (epoch_ge_bound T hT hl)
lemma epoch_lower (T : ℕ → ℕ) (hT : StrictMono T) (h0 : T 0 = 0) (t : ℕ) : T (epoch T hT t) ≤ t := by
  cases he : epoch T hT t with
  | zero => simp [h0]
  | succ n =>
    by_contra! h
    have hn : epoch T hT t ≤ n := Nat.find_min' (epoch_exists T hT t) h
    omega

lemma epochs (T : ℕ → ℕ) (hT : StrictMono T) (h0 : T 0 = 0)
    (X : (ℕ → ℝ) → ℕ → ℕ) (G : ℕ → Set (ℕ → ℝ)) (J : ℕ → ℕ)
    (hp : ∀ i, P (G i)ᶜ ≤ (1/2 : ℝ≥0∞)^i)
    (hend : ∀ i w, w ∈ G i → J (i+1) ≤ X w (T (i+1)))
    (hstay : ∀ i w, w ∈ G i → J i ≤ X w (T i) → ∀ t, T i ≤ t → t < T (i+1) → i ≤ X w t) :
    ∀ᵐ w ∂P, Tendsto (X w) atTop atTop := by
  have hsum : (∑' i : ℕ, P (G i)ᶜ) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hp)
    rw [ENNReal.tsum_geometric]
    norm_num
  filter_upwards [ae_eventually_notMem hsum] with w hw
  obtain ⟨N,hN⟩ := eventually_atTop.1 hw
  apply tendsto_atTop.2
  intro k
  let n := max k (N+1)
  filter_upwards [eventually_ge_atTop (T n)] with t ht
  let i := epoch T hT t
  have hi : n ≤ i := epoch_ge_bound T hT ht
  have hhi : i-1+1 = i := by dsimp [n] at hi; omega
  have h1 : w ∈ G (i-1) := by simpa using hN (i-1) (by dsimp [n] at hi; omega)
  have h2 : w ∈ G i := by simpa using hN i (by dsimp [n] at hi; omega)
  have hj := hend (i-1) w h1
  rw [hhi] at hj
  have hl := hstay i w h2 hj t (epoch_lower T hT h0 t) (epoch_lt T hT t)
  exact (le_max_left k (N+1)).trans (hi.trans hl)

lemma schedule : ∃ a : ℕ → ℝ, (∀ t, 8 ≤ a t) ∧ Monotone a ∧ Tendsto a atTop atTop ∧
    ∀ᵐ w ∂P, Tendsto (run a 0 w) atTop atTop := by
  classical
  let b (i : ℕ) := 8+i
  let ε (i : ℕ) := (1/2 : ℝ≥0∞)^(i+1)
  have hε (i : ℕ) : 0 < ε i := by
    exact pos_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  have hb (i : ℕ) : 8 ≤ b i := by dsimp [b]; omega
  choose D hD using fun i => survive_prob (positive_drift (hb i)) (hε i)
  let J (i : ℕ) := 2*b i+D i
  choose M hM hlow using fun i => endpoint (hb i) (J (i+1)) (hε i)
  let T : ℕ → ℕ := Nat.rec 0 (fun i s => s+M i)
  have h0 : T 0 = 0 := rfl
  have hstep (i : ℕ) : T (i+1) = T i + M i := rfl
  have hT : StrictMono T := strictMono_nat_of_lt_succ (fun i => by rw [hstep]; have := hM i; omega)
  let a (t : ℕ) : ℝ := (b (epoch T hT t) : ℕ)
  have ha (t : ℕ) : 8 ≤ a t := by
    change (8 : ℝ) ≤ (b (epoch T hT t) : ℝ)
    exact_mod_cast hb (epoch T hT t)
  have hm : Monotone a := by
    intro t u htu
    have h := epoch_mono T hT htu
    change (b (epoch T hT t) : ℝ) ≤ (b (epoch T hT u) : ℝ)
    exact_mod_cast (Nat.add_le_add_left h 8)
  have hlim : Tendsto a atTop atTop := by
    apply tendsto_atTop.2
    intro x
    obtain ⟨n, hn⟩ := exists_nat_ge x
    filter_upwards [eventually_ge_atTop (T n)] with t ht
    have h := epoch_ge_bound T hT ht
    change x ≤ (b (epoch T hT t) : ℝ)
    exact hn.trans (by exact_mod_cast (show n ≤ b (epoch T hT t) by dsimp [b]; omega))
  refine ⟨a, ha, hm, hlim, ?_⟩
  let G (i : ℕ) := shift (T i) ⁻¹' (survive (l (b i)) (r (b i)) (D i) ∩ (low (b i) (J (i+1)) (M i))ᶜ)
  have hprob (i : ℕ) : P (G i)ᶜ ≤ (1/2 : ℝ≥0∞)^i := by
    have hg : MeasurableSet (survive (l (b i)) (r (b i)) (D i) ∩ (low (b i) (J (i+1)) (M i))ᶜ) := (survive_meas _ _ _).inter (low_meas _ _ _).compl
    rw [show (G i)ᶜ = shift (T i) ⁻¹' (survive (l (b i)) (r (b i)) (D i) ∩ (low (b i) (J (i+1)) (M i))ᶜ)ᶜ from rfl,
      shift_prob (T i) hg.compl, compl_inter, compl_compl]
    refine (measure_union_le _ _).trans ((add_le_add (hD i).le (hlow i).le).trans ?_)
    have hhalf : (1/2 : ℝ≥0∞) + 1/2 = 1 := by simpa only [one_div] using ENNReal.inv_two_add_inv_two
    dsimp [ε]
    rw [pow_succ, ← mul_add, hhalf, mul_one]
  have hblock (i : ℕ) (w : ℕ → ℝ) (t : ℕ) (ht : t ≤ M i) :
      run a 0 w (T i + t) = hom (b i) (run a 0 w (T i)) (shift (T i) w) t := by
    rw [run_shift]
    apply run_congr
    intro j hj
    have hh := epoch_eq T hT (n := i) (Nat.le_add_right (T i) j) (by rw [hstep]; omega)
    change (b (epoch T hT (T i+j)) : ℝ) = b i
    rw [hh]
  apply epochs T hT h0 (run a 0) G J hprob
  · intro i w hw
    rw [hstep, hblock i w (M i) le_rfl]
    exact le_of_not_gt (fun h => hw.2 ⟨_, h⟩)
  · intro i w hw hj t ht ht'
    let j := t-T i
    have h : T i+j = t := Nat.add_sub_of_le ht
    rw [← h, hblock i w j (by rw [hstep] at ht'; dsimp [j]; omega)]
    exact (show i ≤ 2*b i by dsimp [b]; omega).trans (run_safe (hb i) hj hw.1 j)

lemma step_law {b : ℝ} (hb : 8 ≤ b) (k j : ℕ) : U {u | step b k u = j} = K b k j := by
  obtain ⟨hp,hp',hq,hq'⟩ := pq hb k
  have hsum : p b k ≤ 1-q b k := by linarith
  by_cases he : j = k
  · subst j
    rw [K, if_pos rfl]
    by_cases hk : k = 0
    · subst k
      have hs : {u | step b 0 u = 0} = Ioi (p b 0) := by
        ext u
        by_cases hu : u ≤ p b 0 <;> simp [step, hu, not_le.mp]
      rw [hs, vol_right hp]; simp [q]
    · have hkd : k-1 ≠ k := by omega
      have hs : {u | step b k u = k} = Ioc (p b k) (1-q b k) := by
        ext u
        by_cases hu : u ≤ p b k
        · simp [step, hu, not_lt.mpr hu]
        · by_cases hd : 1-q b k < u
          · simp [step, hu, hd, hkd, not_le.mpr hd]
          · simp [step, hu, hd, not_le.mp hu, not_lt.mp hd]
      rw [hs, vol_mid hp (by linarith), sub_right_comm]
  rw [K, if_neg he]
  by_cases hu : j = k+1
  · subst j
    rw [if_pos rfl]
    have hdu : k-1 ≠ k+1 := by omega
    have hs : {u | step b k u = k+1} = Iic (p b k) := by
      ext u
      by_cases h : u ≤ p b k
      · simp [step, h]
      · by_cases hd : 1-q b k < u <;> simp [step, h, hd, hdu]
    rw [hs, vol_left (by linarith)]
  rw [if_neg hu]
  by_cases hd : j+1 = k
  · rw [if_pos hd]
    have heq : k-1 = j := by omega
    have hs : {u | step b k u = j} = Ioi (1-q b k) := by
      ext u
      by_cases h : 1-q b k < u
      · simp [step, not_le.mpr (hsum.trans_lt h), h, heq]
      · by_cases h' : u ≤ p b k <;> simp [step, h, h', Ne.symm hu, Ne.symm he]
    rw [hs, vol_right (by linarith), sub_sub_cancel]
  rw [if_neg hd]
  have hkd : k-1 ≠ j := by omega
  have hs : {u | step b k u = j} = ∅ := by
    ext u
    by_cases h : u ≤ p b k <;> by_cases h' : 1-q b k < u <;> simp [step, h, h', hkd, Ne.symm he, Ne.symm hu]
  rw [hs, measure_empty, ENNReal.ofReal_zero]

def Law (a : ℕ → ℝ) (μ : Measure (ℕ → ℕ)) : Prop :=
  ∀ (n : ℕ) (segment : Fin (n+1) → ℕ), μ {path | ∀ i : Fin (n+1), path i.val = segment i} =
    if segment 0 = 0 then ∏ i : Fin n, K (a (i.val + 1)) (segment i.castSucc) (segment i.succ) else 0
lemma isLaw (c a : ℕ → ℝ) (hca : ∀ i, a (i+1) = c i) (h : ∀ i, 8 ≤ c i) : Law a (P.map (run c 0)) := by
  classical
  intro n seg
  let B (i : ℕ) : Set ℝ := if hi : i < n then {u | step (c i) (seg (Fin.castSucc ⟨i, hi⟩)) u = seg (Fin.succ ⟨i, hi⟩)} else univ
  have hB (i : ℕ) : MeasurableSet (B i) := by
    dsimp [B]; split_ifs
    · exact (measurableSet_singleton _).preimage ((measurable_step _).comp (measurable_const.prodMk measurable_id))
    · exact MeasurableSet.univ
  have hm : Measurable (run c 0) := measurable_pi_lambda _ (run_meas c 0)
  have hC : MeasurableSet {path : ℕ → ℕ | ∀ i : Fin (n+1), path i.val = seg i} := by
    rw [show {path : ℕ → ℕ | ∀ i : Fin (n+1), path i.val = seg i} = ⋂ i : Fin (n+1), (fun path : ℕ → ℕ => path i.val) ⁻¹' {seg i} by ext w; simp]
    exact MeasurableSet.iInter fun i => (measurableSet_singleton _).preimage (measurable_pi_apply i.val)
  rw [Measure.map_apply hm hC]
  by_cases h0 : seg 0 = 0
  · rw [if_pos h0]
    have he : run c 0 ⁻¹' {path | ∀ i : Fin (n+1), path i.val = seg i} = (↑(Finset.range n) : Set ℕ).pi B := by
      ext w
      simp only [mem_preimage, mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
      constructor
      · intro hw i hi
        have hp : run c 0 w i = seg (Fin.castSucc ⟨i,hi⟩) := hw (Fin.castSucc ⟨i,hi⟩)
        have hs : run c 0 w (i+1) = seg (Fin.succ ⟨i,hi⟩) := hw (Fin.succ ⟨i,hi⟩)
        simp only [B, dif_pos hi, mem_ofPred_eq, ← hp, ← hs, run]
      · intro hw i
        have hall (k : ℕ) : ∀ hk : k ≤ n, run c 0 w k = seg ⟨k, by omega⟩ := by
          intro hk
          induction k with
          | zero => exact h0.symm
          | succ k ih =>
            have hl : k < n := by omega
            have hs := hw k hl
            simp only [B, dif_pos hl, mem_ofPred_eq] at hs
            rw [run, ih (by omega)]
            exact hs
        exact hall i.val (by have := i.isLt; omega)
    rw [he, P, Measure.infinitePi_pi _ (fun i _ => hB i), Finset.prod_range]
    apply Finset.prod_congr rfl
    intro i _
    simp only [B, dif_pos i.isLt, hca]
    exact step_law (h i.val) _ _
  · rw [if_neg h0]
    have he : run c 0 ⁻¹' {path | ∀ i : Fin (n+1), path i.val = seg i} = ∅ := by
      ext w
      simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hw
      exact h0 (hw 0).symm
    rw [he, measure_empty]

lemma escape_meas : MeasurableSet {w : ℕ → ℕ | Tendsto w atTop atTop} := by
  have h : {w : ℕ → ℕ | Tendsto w atTop atTop} = ⋂ k : ℕ, ⋃ n : ℕ, ⋂ t : Ici n, (fun w : ℕ → ℕ => w t) ⁻¹' Ici k := by
    ext w; simp [tendsto_atTop, eventually_atTop]
  rw [h]
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n => MeasurableSet.iInter fun t => (Set.to_countable (Ici k)).measurableSet.preimage (measurable_pi_apply (t : ℕ))
end OMA.StairWork

open OMA.StairWork in
theorem OMA.solution : type_of% @OMA.S_arxiv_1808_10121.main := by
  change ∃ a : ℕ → ℝ, (∀ n, 8 ≤ a n) ∧ Monotone a ∧ Tendsto a atTop atTop ∧ ∃ μ : Measure (ℕ → ℕ), IsProbabilityMeasure μ ∧ Law a μ ∧ μ {path | Tendsto path atTop atTop} = 1
  obtain ⟨c, hc, hmono, hlim, hd⟩ := schedule
  let a (t : ℕ) := c (t-1)
  have hca (i : ℕ) : a (i+1) = c i := by simp [a]
  have ha : Tendsto a atTop atTop := by
    apply tendsto_atTop.2
    intro m
    obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 hlim m)
    filter_upwards [eventually_ge_atTop (N+1)] with t ht
    exact hN (t-1) (by omega)
  have hm : Measurable (run c 0) := measurable_pi_lambda _ (run_meas c 0)
  refine ⟨a, fun t => hc (t-1), fun i j hij => hmono (Nat.sub_le_sub_right hij 1), ha,
    P.map (run c 0), Measure.isProbabilityMeasure_map hm.aemeasurable, isLaw c a hca hc, ?_⟩
  rw [Measure.map_apply hm escape_meas]
  exact (mem_ae_iff_prob_eq_one (escape_meas.preimage hm)).1 hd