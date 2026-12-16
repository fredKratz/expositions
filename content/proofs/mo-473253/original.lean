import OMAStatements.S_mo_473253
open MeasureTheory Set Filter
open scoped NNReal ENNReal Interval
namespace OMA.S_mo_473253
private def clip (a x : ℝ) := max (min x 1) a
private lemma clip_lip (a : ℝ) : LipschitzWith 1 (clip a) :=
  (LipschitzWith.id.min_const 1).max_const a
private lemma clip_eq {a x : ℝ} (h : x ∈ Icc a 1) : clip a x = x := by
  simp only [clip,min_eq_left h.2,max_eq_left h.1]
private lemma clip_unit {a : ℝ} (ha : -1 ≤ a) (ha' : a ≤ 1) (x : ℝ) : |clip a x| ≤ 1 :=
  abs_le.mpr ⟨ha.trans (le_max_right ..),max_le (min_le_right ..) ha'⟩

private def center (x : ℝ) := 2 + clip 0 x
private def signal (v : Point) := center v.1.1 + clip 0 v.1.2 * clip (-1) v.2

private lemma center_ok : Admissible center := by
  refine ⟨⟨_, LipschitzWith.const 2 |>.add (clip_lip 0)⟩,?_⟩
  intro x
  have hx : 0 ≤ clip 0 x := le_max_right .. 
  dsimp [center]; linarith

private lemma mul_lip {E : Type*} [PseudoMetricSpace E] {f g : E → ℝ}
    (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g) (bf : ∀ x, |f x| ≤ 1) (bg : ∀ x, |g x| ≤ 1) :
    LipschitzWith 2 (fun x => f x*g x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hf' := hf.dist_le_mul x y
  have hg' := hg.dist_le_mul x y
  simp only [Real.dist_eq,NNReal.coe_one,one_mul] at hf' hg'
  rw [Real.dist_eq]
  have he : f x*g x-f y*g y = f x*(g x-g y)+(f x-f y)*g y := by ring
  rw [he]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  have h₁ := mul_le_mul_of_nonneg_right (bf x) (abs_nonneg (g x-g y))
  have h₂ := mul_le_mul_of_nonneg_left (bg y) (abs_nonneg (f x-f y))
  norm_num at h₁ h₂ ⊢
  linarith

private lemma signal_ok : Admissible signal := by
  let X := fun v : Point => v.1.1
  let Y := fun v : Point => v.1.2
  have hx : LipschitzWith 1 X := by simpa [X,Function.comp_def] using! LipschitzWith.prod_fst.comp (LipschitzWith.prod_fst (α := Pair) (β := ℝ))
  have hy : LipschitzWith 1 Y := by simpa [Y,Function.comp_def] using! LipschitzWith.prod_snd.comp (LipschitzWith.prod_fst (α := Pair) (β := ℝ))
  have hfy : LipschitzWith 1 (fun v : Point => clip 0 v.1.2) := by simpa [Y,Function.comp_def] using! (clip_lip 0).comp hy
  have hfz : LipschitzWith 1 (fun v : Point => clip (-1) v.2) := by simpa [Function.comp_def] using! (clip_lip (-1)).comp (LipschitzWith.prod_snd (α := Pair) (β := ℝ))
  obtain ⟨K,hK⟩ := center_ok.1
  refine ⟨⟨_, (hK.comp hx).add (mul_lip hfy hfz (fun _ => clip_unit (by norm_num) (by norm_num) _)
    (fun _ => clip_unit (by norm_num) (by norm_num) _))⟩,?_⟩
  intro v
  have hxy : -1 ≤ clip 0 v.1.2 * clip (-1) v.2 := (abs_le.mp ((abs_mul ..).trans_le
    ((mul_le_mul (clip_unit (by norm_num) (by norm_num) _) (clip_unit (by norm_num) (by norm_num) _)
      (abs_nonneg _) zero_le_one).trans (by norm_num)))).1
  have h₀ : 0 ≤ clip 0 v.1.1 := le_max_right ..
  dsimp [signal,center]; linarith

private lemma signal_varies : varies signal := by
  constructor
  · refine ⟨1/4,by constructor <;> norm_num,3/4,by constructor <;> norm_num,
      1/2,by constructor <;> norm_num,1/2,by constructor <;> norm_num,?_⟩
    norm_num [signal,center,clip]
  · refine ⟨1/2,by constructor <;> norm_num,1/4,by constructor <;> norm_num,
      3/4,by constructor <;> norm_num,1/2,by constructor <;> norm_num,?_⟩
    norm_num [signal,center,clip]
private lemma compact_box : IsCompact box := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
private lemma int_box {G : Point → ℝ} (hG : Continuous G) : IntegrableOn G box :=
  hG.continuousOn.integrableOn_compact compact_box

private lemma set_interval {a b : ℝ} (h : a ≤ b) (g : ℝ → ℝ) :
    (∫ x in Icc a b, g x) = ∫ x in a..b, g x := by
  rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le h]

private lemma centered_interval {p : ℝ} (hp : 0 < p) (d e : ℝ) (hd : 0 ≤ d) :
    (∫ t in (-d)..d, |t|^p) ≤ ∫ t in (e-d)..(e+d), |t|^p := by
  let q := fun t : ℝ => |t|^p
  have hq : Continuous q := continuous_abs.rpow_const (fun _ => Or.inr hp.le)
  have hpos (a : ℝ) (ha : 0 ≤ a) : (∫ t in (-d)..d,q t) ≤ ∫ t in (a-d)..(a+d),q t := by
    have H : (∫ s in 0..a,q (-d+s)) ≤ ∫ s in 0..a,q (d+s) := by
      refine intervalIntegral.integral_mono_on ha
        ((hq.comp (continuous_const.add continuous_id)).intervalIntegrable ..)
        ((hq.comp (continuous_const.add continuous_id)).intervalIntegrable ..) ?_
      intro s hs
      apply Real.rpow_le_rpow (abs_nonneg _) _ hp.le
      rw [abs_of_nonneg (add_nonneg hd hs.1)]
      exact abs_le.mpr ⟨by linarith [hs.1],by linarith⟩
    rw [intervalIntegral.integral_comp_add_left q (-d),intervalIntegral.integral_comp_add_left q d,
      add_zero,add_zero] at H
    have h₁ := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hq.intervalIntegrable (-d) d) (hq.intervalIntegrable d (d+a))
    have h₂ := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hq.intervalIntegrable (-d) (-d+a))
      (hq.intervalIntegrable (-d+a) (d+a))
    rw [show a-d = -d+a by ring, add_comm a d]
    linarith
  rcases le_total 0 e with he|he
  · exact hpos e he
  have hx := hpos (-e) (neg_nonneg.mpr he)
  have hneg := intervalIntegral.integral_comp_neg (a := e-d) (b := e+d) q
  have odd (z : ℝ) : q (-z) = q z := by simp [q]
  simp_rw [odd] at hneg
  rw [hneg, show -(e+d) = -e-d by ring, show -(e-d) = -e+d by ring]
  exact hx

private lemma scaled_interval {p : ℝ} (hp : 0 < p) (d e : ℝ) (hd : 0 ≤ d) :
    (∫ z in (-1:ℝ)..1, |d*z|^p) ≤ ∫ z in (-1:ℝ)..1, |e+d*z|^p := by
  rcases eq_or_lt_of_le hd with h|h
  · rw [← h]
    simp [Real.zero_rpow hp.ne',Real.rpow_nonneg]
  have transform (a : ℝ) : (∫ z in (-1:ℝ)..1, |a+d*z|^p) =
      d⁻¹*(∫ t in (a-d)..(a+d), |t|^p) := by
    rw [intervalIntegral.integral_comp_mul_left (fun u : ℝ => |a+u|^p) h.ne',
      intervalIntegral.integral_comp_add_left (fun t : ℝ => |t|^p) a]
    simp [sub_eq_add_neg]
  have hz := transform 0
  simp only [zero_add,zero_sub] at hz
  rw [hz,transform e]
  exact mul_le_mul_of_nonneg_left (centered_interval hp d e hd) (inv_nonneg.mpr hd)

private lemma min_loss_pos {p : ℝ} (hp : 0 < p) (g : Pair → ℝ) (hg : Continuous g) :
    loss p signal (fun u => center u.1) ≤ loss p signal g := by
  let M := fun v : Point => |signal v-center v.1.1|^p
  let R := fun v : Point => |signal v-g v.1|^p
  have hs := signal_ok.1.choose_spec.continuous
  have hc := center_ok.1.choose_spec.continuous
  have cm : Continuous M := ((hs.sub (hc.comp (continuous_fst.comp continuous_fst))).abs).rpow_const (fun _ => Or.inr hp.le)
  have cr : Continuous R := ((hs.sub (hg.comp continuous_fst)).abs).rpow_const (fun _ => Or.inr hp.le)
  have slices (G : Point → ℝ) (hG : Continuous G) :
      IntegrableOn (fun xy => ∫ z in J, G (xy,z)) (I ×ˢ I) := by
    have HH : Integrable G (((volume : Measure Pair).restrict (I ×ˢ I)).prod ((volume : Measure ℝ).restrict J)) := by
      rw [Measure.prod_restrict]
      exact int_box hG
    exact HH.integral_prod_left
  have each (xy : Pair) : (∫ z in J, M (xy,z)) ≤ ∫ z in J, R (xy,z) := by
    let e := center xy.1-g xy
    let d := clip 0 xy.2
    have leftEq : (∫ z in J,M (xy,z)) = ∫ z in (-1:ℝ)..1, |d*z|^p := by
      rw [set_interval (by norm_num)]
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_le (by norm_num)] at hz
      simp only [M,signal,clip_eq hz,add_sub_cancel_left,d]
    have rightEq : (∫ z in J,R (xy,z)) = ∫ z in (-1:ℝ)..1, |e+d*z|^p := by
      rw [set_interval (by norm_num)]
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_le (by norm_num)] at hz
      simp only [R,signal,clip_eq hz,e,d]
      congr 2; ring
    rw [leftEq,rightEq]
    exact scaled_interval hp d e (le_max_right ..)
  change (∫ v in (I ×ˢ I) ×ˢ J, M v ∂volume.prod volume)/2 ≤
    (∫ v in (I ×ˢ I) ×ˢ J, R v ∂volume.prod volume)/2
  rw [setIntegral_prod M (int_box cm),setIntegral_prod R (int_box cr)]
  exact div_le_div_of_nonneg_right (integral_mono (slices M cm) (slices R cr) each) (by norm_num)
private lemma unit_power {p : ℝ} (hp : 0 < p) :
    (∫ y in (0:ℝ)..1, |y|^p) = 1/(p+1) := by
  calc
    _ = ∫ y in (0:ℝ)..1, y^p := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le (by norm_num)] at hy
      simp only [abs_of_nonneg hy.1]
    _ = _ := by rw [integral_rpow (Or.inl (by linarith)),Real.one_rpow,Real.zero_rpow (by linarith),sub_zero]

private lemma sym_power {p : ℝ} (hp : 0 < p) :
    (∫ z in (-1:ℝ)..1, |z|^p) = 2/(p+1) := by
  have hf : Continuous (fun z : ℝ => |z|^p) := continuous_abs.rpow_const (fun _ => Or.inr (by linarith))
  have H := intervalIntegral.integral_comp_neg (a := 0) (b := 1) (fun z : ℝ => |z|^p)
  simp only [abs_neg,neg_zero] at H
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-1) 0) (hf.intervalIntegrable 0 1),
    ← H,unit_power hp]
  ring

private lemma achieved {p : ℝ} (hp : 0 < p) : loss p signal (fun v => center v.1) = 1/(p+1)^2 := by
  have integral_form : (∫ v in box, |signal v-center v.1.1|^p) =
      ∫ v : Point in box, |v.1.2|^p*|v.2|^p := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Point)) compact_box.measurableSet] with v hv
    simp only [signal,clip_eq hv.1.2,clip_eq hv.2,add_sub_cancel_left,abs_mul,
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have hy : (∫ xy : Pair in I ×ˢ I, |xy.2|^p) = 1/(p+1) := by
    have H := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun _ : ℝ => (1:ℝ)) (fun y : ℝ => |y|^p) I I
    simp only [one_mul] at H
    rw [show (∫ xy : Pair in I ×ˢ I, |xy.2|^p) =
        (∫ _y in I, (1:ℝ))*(∫ y : ℝ in I, |y|^p) from H,
      set_interval (by norm_num),set_interval (by norm_num),unit_power hp]
    simp
  unfold loss
  rw [integral_form, show (∫ v : Point in box, |v.1.2|^p*|v.2|^p) =
      (∫ xy : Pair in I ×ˢ I, |xy.2|^p)*(∫ z in J, |z|^p) from
    setIntegral_prod_mul (μ := (volume : Measure Pair)) (ν := (volume : Measure ℝ))
      (fun xy : Pair => |xy.2|^p) (fun z : ℝ => |z|^p) _ _,
    hy,set_interval (by norm_num),sym_power hp]
  field_simp [show p+1 ≠ 0 by linarith]

private lemma least_both {p : ℝ} (hp : 0 < p) :
    IsLeast (oneLosses p signal) (1/(p+1)^2) ∧ IsLeast (twoLosses p signal) (1/(p+1)^2) := by
  have h2 : Admissible (fun u : Pair => center u.1) :=
    ⟨⟨_,center_ok.1.choose_spec.comp LipschitzWith.prod_fst⟩,fun _ => center_ok.2 _⟩
  constructor
  · refine ⟨⟨center,center_ok,(achieved hp).symm⟩,?_⟩
    rintro r ⟨g,hg,rfl⟩
    rw [← achieved hp]
    exact min_loss_pos hp _ (hg.1.choose_spec.continuous.comp continuous_fst)
  · refine ⟨⟨_,h2,(achieved hp).symm⟩,?_⟩
    rintro r ⟨g,hg,rfl⟩
    rw [← achieved hp]
    exact min_loss_pos hp _ hg.1.choose_spec.continuous
private lemma uniform_center (v : Point) : |signal v-center v.1.1| ≤ 1 := by
  rw [signal,add_sub_cancel_left,abs_mul]
  exact (mul_le_mul (clip_unit (by norm_num) (by norm_num) _) (clip_unit (by norm_num) (by norm_num) _)
    (abs_nonneg _) zero_le_one).trans (by norm_num)

private lemma uniform_bound (g : Pair → ℝ) (hg : Continuous g) {r : ℝ}
    (hr : ∀ᵐ v ∂(volume : Measure Point).restrict box, |signal v-g v.1| ≤ r) : 1 ≤ r := by
  let E := fun v : Point => |signal v-g v.1|
  have hE : Continuous E := (signal_ok.1.choose_spec.continuous.sub (hg.comp continuous_fst)).abs
  have ha : (fun v => max (E v) r) =ᵐ[(volume : Measure Point).restrict box] (fun _ => r) :=
    hr.mono (fun _ hw => max_eq_right hw)
  have hreg : box ⊆ closure (interior box) := by
    simp only [box,interior_prod_eq,closure_prod_eq,closure_interior_Icc (by norm_num : (0:ℝ)≠1),
      closure_interior_Icc (by norm_num : (-1:ℝ)≠1),subset_refl]
  have he := Measure.eqOn_of_ae_eq ha (hE.max continuous_const).continuousOn continuousOn_const hreg
  have hb (z : ℝ) (hz : z ∈ J) : |signal ((0,1),z)-g (0,1)| ≤ r := by
    have hpt : ((0,1),z) ∈ box := ⟨⟨by constructor <;> norm_num,by constructor <;> norm_num⟩,hz⟩
    exact (le_max_left (E ((0,1),z)) r).trans_eq (he hpt)
  have h₁ := hb (-1) (by constructor <;> norm_num)
  have h₂ := hb 1 (by constructor <;> norm_num)
  norm_num [signal,center,clip] at h₁ h₂
  linarith [(abs_le.mp h₁).1,(abs_le.mp h₂).2]

end OMA.S_mo_473253

open OMA.S_mo_473253

theorem OMA.solution : type_of% @OMA.S_mo_473253.main := by
  exact ⟨signal,signal_ok,signal_varies,fun _ hp => least_both hp,
    ⟨center,center_ok,fun v _ => uniform_center v⟩,
    fun g hg _ hr => uniform_bound g hg.1.choose_spec.continuous hr⟩
