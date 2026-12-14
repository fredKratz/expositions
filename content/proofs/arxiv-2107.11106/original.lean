import OMAStatements.S_arxiv_2107_11106

namespace OMA.WaveSpeedProof

open Set Filter OMA.S_arxiv_2107_11106
open scoped Topology

noncomputable def oddsDen (κ d s : ℝ) := 1-d+d*Real.exp (-κ*s)
noncomputable def coef (κ d s : ℝ) := (1-d)/oddsDen κ d s

theorem den_pos {d : ℝ} (hd : d ∈ Ico (0:ℝ) 1) (κ s : ℝ) : 0 < oddsDen κ d s := by
  unfold oddsDen
  linarith [hd.2,mul_nonneg hd.1 (Real.exp_pos (-κ*s)).le]

theorem coef_cont {d : ℝ} (hd : d ∈ Ico (0:ℝ) 1) (κ : ℝ) : Continuous (coef κ d) :=
  continuous_const.div (by unfold oddsDen; fun_prop) (fun s => (den_pos hd _ s).ne')

theorem coef_bounds {d : ℝ} (hd : d ∈ Ico (0:ℝ) 1) {κ s : ℝ} (hk : 0 ≤ κ) (hs : 0 ≤ s) :
    1-d ≤ coef κ d s ∧ coef κ d s ≤ 1 := by
  have hp := den_pos hd κ s
  have he : Real.exp (-κ*s) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) hs)
  have hD : oddsDen κ d s ≤ 1 := by unfold oddsDen; nlinarith [mul_nonneg hd.1 (sub_nonneg.mpr he)]
  have hE : 1-d ≤ oddsDen κ d s := by unfold oddsDen; linarith [mul_nonneg hd.1 (Real.exp_pos (-κ*s)).le]
  constructor
  · apply (le_div_iff₀ hp).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hd.2.le) (sub_nonneg.mpr hD)]
  · apply (div_le_iff₀ hp).mpr
    simpa using hE

theorem coef_mono_rate {d : ℝ} (hd : d ∈ Ico (0:ℝ) 1) {k l s : ℝ} (hk : k ≤ l) (hs : 0 ≤ s) :
    coef k d s ≤ coef l d s := by
  apply div_le_div_of_nonneg_left (sub_nonneg.mpr hd.2.le) (den_pos hd l s)
  unfold oddsDen
  have he := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) hs] : -l*s ≤ -k*s)
  nlinarith [mul_nonneg hd.1 (sub_nonneg.mpr he)]

theorem coef_anti_density {d e : ℝ} (hd : d ∈ Ico (0:ℝ) 1) (he : e ∈ Ico (0:ℝ) 1) (hde : d ≤ e) (k s : ℝ) :
    coef k e s ≤ coef k d s := by
  apply (div_le_div_iff₀ (den_pos he k s) (den_pos hd k s)).mpr
  unfold oddsDen
  nlinarith [mul_nonneg (sub_nonneg.mpr hde) (Real.exp_pos (-k*s)).le]

theorem coef_deriv {d : ℝ} (hd : d ∈ Ico (0:ℝ) 1) (k s : ℝ) :
    HasDerivAt (coef k d) (k*coef k d s*(1-coef k d s)) s := by
  have h := (hasDerivAt_const s (1-d)).div (((((hasDerivAt_id s).const_mul (-k)).exp).const_mul d).const_add (1-d)) (den_pos hd k s).ne'
  convert! h using 1
  unfold coef oddsDen
  have h0 := (den_pos hd k s).ne'
  unfold oddsDen at h0
  simp only [id_eq,mul_one,zero_mul,zero_sub]
  simp only [neg_mul] at h0 ⊢
  set E := Real.exp (-(k*s))
  field_simp [h0]
  ring

structure Upper (c : ℝ) (a : ℝ → ℝ) where
  H : ℝ → ℝ
  F : ℝ → ℝ
  pos : ∀ s, 0 < s → 0 < H s
  ltOne : ∀ s, 0 < s → H s < 1
  mono : MonotoneOn H (Ioi 0)
  linBound : ∃ C : ℝ, 0 < C ∧ ∀ s, 0 < s → H s ≤ C*s
  cont : ContinuousOn H (Ioi 0)
  derivU : ∀ s, 0 < s → HasDerivAt (fun t => H t^2/2) (F s+c^2*H s) s
  derivF : ∀ s, 0 < s → ∃ j, HasDerivAt F j s ∧ j ≤ -c^2*a s*(1-H s)

noncomputable def Upper.lowerCoef {c : ℝ} {a b : ℝ → ℝ} (h : Upper c b)
    (hab : ∀ s, 0 < s → a s ≤ b s) : Upper c a := { h with
  derivF := fun s hs => by
    obtain ⟨j,hj,h'⟩ := h.derivF s hs
    refine ⟨j,hj,h'.trans ?_⟩
    nlinarith [mul_nonneg (sq_nonneg c) (mul_nonneg (sub_nonneg.mpr (hab s hs)) (sub_nonneg.mpr (h.ltOne s hs).le))] }

noncomputable def trialUpper (a : ℝ → ℝ) (ha : ∀ s, 0 < s → a s ≤ 1) : Upper 3 a := by
  let e := fun s : ℝ => Real.exp (-2*s)
  let h := fun s : ℝ => 1-e s
  have de (s : ℝ) : HasDerivAt e (-2*e s) s := by
    simpa [e,mul_comm] using ((hasDerivAt_id s).const_mul (-2:ℝ)).exp
  have dh (s : ℝ) : HasDerivAt h (2*e s) s := by simpa [h] using (de s).const_sub 1
  let F := fun s : ℝ => h s * (2*e s) - 9*h s
  refine ⟨h,F,fun s hs => sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)),fun s _ => ?_,?_,?_,?_,?_,?_⟩
  · unfold h e
    linarith [Real.exp_pos (-2*s)]
  · intro x _ y _ hxy
    exact sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) 1
  · refine ⟨2,by norm_num,fun s _ => ?_⟩
    unfold h e
    linarith [Real.add_one_le_exp (-2*s)]
  · exact (fun s _ => (dh s).continuousAt.continuousWithinAt)
  · intro s _
    convert! ((dh s).pow 2).div_const 2 using 1 <;> simp [F] <;> ring
  · intro s hs
    have hj := ((dh s).mul ((de s).const_mul 2)).sub ((dh s).const_mul 9)
    refine ⟨_,hj,?_⟩
    have he : 0 < e s := Real.exp_pos _
    have he1 : e s < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    unfold h
    nlinarith [mul_nonneg he.le (sub_nonneg.mpr (ha s hs)),mul_nonneg he.le (sub_nonneg.mpr he1.le)]

end OMA.WaveSpeedProof

namespace OMA.WaveSpeedProof

open Set Filter
open scoped Topology

theorem pos_interval {D : ℝ → ℝ} {a x b : ℝ} (hx : x ∈ Icc a b) (hc : ContinuousOn D (Icc a b))
    (ha : D a ≤ 0) (hb : D b ≤ 0) (h : 0 < D x) :
    ∃ l r, a ≤ l ∧ l < x ∧ x < r ∧ r ≤ b ∧ D l ≤ 0 ∧ D r ≤ 0 ∧ ∀ t ∈ Ioo l r, 0 < D t := by
  let A := {t : Icc a x | D t ≤ 0}
  let B := {t : Icc x b | D t ≤ 0}
  have hA : IsCompact A :=
    (isClosed_le (continuousOn_iff_continuous_restrict.mp (hc.mono (Icc_subset_Icc_right hx.2))) continuous_const).isCompact
  have hB : IsCompact B :=
    (isClosed_le (continuousOn_iff_continuous_restrict.mp (hc.mono (Icc_subset_Icc_left hx.1))) continuous_const).isCompact
  obtain ⟨l,hl,hlm⟩ := hA.exists_isMaxOn (show A.Nonempty from ⟨⟨a,le_rfl,hx.1⟩,ha⟩)
    (continuous_subtype_val.continuousOn : ContinuousOn (fun t : Icc a x => (t:ℝ)) A)
  obtain ⟨r,hr,hrm⟩ := hB.exists_isMinOn (show B.Nonempty from ⟨⟨b,hx.2,le_rfl⟩,hb⟩)
    (continuous_subtype_val.continuousOn : ContinuousOn (fun t : Icc x b => (t:ℝ)) B)
  have hl' : D l ≤ 0 := hl
  have hr' : D r ≤ 0 := hr
  have hlx : (l:ℝ) ≠ x := fun he => by rw [he] at hl'; linarith
  have hrx : (r:ℝ) ≠ x := fun he => by rw [he] at hr'; linarith
  refine ⟨l,r,l.property.1,l.property.2.lt_of_ne hlx,r.property.1.lt_of_ne hrx.symm,r.property.2,
    hl',hr',fun t ht => ?_⟩
  by_contra! hd
  rcases le_total t x with htx|hxt
  · exact (not_le_of_gt ht.1) (hlm (show (⟨t,l.property.1.trans ht.1.le,htx⟩ : Icc a x) ∈ A from hd))
  · exact (not_le_of_gt ht.2) (hrm (show (⟨t,hxt,ht.2.le.trans r.property.2⟩ : Icc x b) ∈ B from hd))

theorem flux_barrier {D V : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn D (Icc a b))
    (hv : ContinuousOn V (Icc a b)) (ha : D a ≤ 0) (hb : D b ≤ 0) (K : ℝ)
    (hd : ∀ t ∈ Ioo a b, 0 < D t → ∃ d v, HasDerivAt D d t ∧ HasDerivAt V v t ∧
      V t ≤ d ∧ d ≤ V t + K*D t ∧ 0 ≤ v) :
    ∀ x ∈ Icc a b, D x ≤ 0 := by
  intro x hx
  by_contra! h
  obtain ⟨l,r,hal,hl,hr,hrb,hdl,hdr,hpos⟩ := pos_interval hx hc ha hb h
  have hdata t (ht : t ∈ Ioo l r) := hd t ⟨hal.trans_lt ht.1,ht.2.trans_le hrb⟩ (hpos t ht)
  let w := fun t : ℝ => Real.exp (-K*t)
  have dw t : HasDerivAt w (-K*w t) t := by simpa [w,mul_comm] using ((hasDerivAt_id t).const_mul (-K)).exp
  have hw t : 0 < w t := Real.exp_pos _
  have hleft : ContinuousOn (fun t => w t * D t) (Icc l x) :=
    (continuous_iff_continuousAt.mpr fun t => (dw t).continuousAt).continuousOn.mul (hc.mono (Icc_subset_Icc hal hx.2))
  have hlD t (ht : t ∈ Ioo l x) : HasDerivAt (fun t => w t*D t)
      (w t*(deriv D t-K*D t)) t := by
    obtain ⟨d,_,hd',_⟩ := hdata t ⟨ht.1,ht.2.trans hr⟩
    rw [hd'.deriv]
    convert! (dw t).mul hd' using 1 <;> ring
  obtain ⟨p,hp,hp'⟩ := exists_hasDerivAt_eq_slope _ _ hl hleft hlD
  have hp0 : 0 < (w x*D x-w l*D l)/(x-l) :=
    div_pos (sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (hw l).le hdl) (mul_pos (hw x) h))) (sub_pos.mpr hl)
  rw [← hp'] at hp0
  obtain ⟨d,_,d',_,_,hdu,_⟩ := hdata p ⟨hp.1,hp.2.trans hr⟩
  rw [d'.deriv] at hp0
  have hpV : 0 < V p := by linarith [pos_of_mul_pos_right hp0 (hw p).le]
  have hrD t (ht : t ∈ Ioo x r) : HasDerivAt D (deriv D t) t := by
    obtain ⟨d,_,d',_⟩ := hdata t ⟨hl.trans ht.1,ht.2⟩
    rwa [d'.deriv]
  obtain ⟨q,hq,hq'⟩ := exists_hasDerivAt_eq_slope _ _ hr (hc.mono (Icc_subset_Icc hx.1 hrb)) hrD
  have hq0 : (D r-D x)/(r-x) < 0 := div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hr)
  rw [← hq'] at hq0
  obtain ⟨e,_,e',_,hel,_⟩ := hdata q ⟨hl.trans hq.1,hq.2⟩
  rw [e'.deriv] at hq0
  have hpq := hp.2.trans hq.1
  have hV t (ht : t ∈ Ioo p q) : HasDerivAt V (deriv V t) t := by
    obtain ⟨_,v,_,v',_⟩ := hdata t ⟨hp.1.trans ht.1,ht.2.trans hq.2⟩
    rwa [v'.deriv]
  obtain ⟨j,hj,hj'⟩ := exists_hasDerivAt_eq_slope _ _ hpq
    (hv.mono (Icc_subset_Icc (hal.trans hp.1.le) (hq.2.le.trans hrb))) hV
  obtain ⟨_,v,_,v',_,_,hv'⟩ := hdata j ⟨hp.1.trans hj.1,hj.2.trans hq.2⟩
  rw [v'.deriv] at hj'
  have hneg : (V q -V p)/(q-p) < 0 := div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hpq)
  linarith

end OMA.WaveSpeedProof

namespace OMA.WaveSpeedProof

open Set Filter
open scoped Topology NNReal

noncomputable def cut (T x : ℝ) := max (-T) (min T x)
noncomputable def capN (h H u : ℝ) := min H (Real.sqrt (max (h^2) (2*u)))

theorem cut_abs {T : ℝ} (hT : 0 ≤ T) (x : ℝ) : |cut T x| ≤ T := by
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
theorem cut_same {T x : ℝ} (h : |x| ≤ T) : cut T x = x := by
  simp [cut,min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]
theorem cut_lip (T x y : ℝ) : |cut T x-cut T y| ≤ |x-y| := by
  have h := abs_max_sub_max_le_max (-T) (min T x) (-T) (min T y)
  have h' := abs_min_sub_min_le_max T x T y
  simpa [cut] using h.trans (max_le (by simp) (h'.trans (by simp)))

theorem capN_bounds {h H : ℝ} (hh : 0 ≤ h) (hle : h ≤ H) (u : ℝ) :
    h ≤ capN h H u ∧ capN h H u ≤ H := by
  refine ⟨le_min hle ?_,min_le_left _ _⟩
  exact Real.le_sqrt_of_sq_le (le_max_left _ _)

theorem capN_lower {h H u : ℝ} (hh : 0 ≤ h) (hle : h ≤ H) (hu : 2*u ≤ h^2) : capN h H u = h := by
  simp [capN,max_eq_left hu,Real.sqrt_sq hh,min_eq_right hle]

theorem capN_upper {h H u : ℝ} (hh : 0 ≤ h) (hle : h ≤ H) (hu : H^2 ≤ 2*u) : capN h H u = H := by
  have h1 : H ≤ Real.sqrt (max (h^2) (2*u)) :=
    Real.le_sqrt_of_sq_le (hu.trans (le_max_right _ _))
  exact min_eq_left h1

theorem capN_mid {h H u : ℝ} (hh : 0 ≤ h) (hle : h ≤ H) (h1 : h^2 ≤ 2*u) (h2 : 2*u ≤ H^2) :
    capN h H u = Real.sqrt (2*u) := by
  simp only [capN,max_eq_right h1]
  exact min_eq_right (by simpa [Real.sqrt_sq (hh.trans hle)] using Real.sqrt_le_sqrt h2)

theorem capN_lip {h : ℝ} (hh : 0 < h) (H x y : ℝ) :
    |capN h H x - capN h H y| ≤ h⁻¹ * |x-y| := by
  let A := max (h^2) (2*x)
  let B := max (h^2) (2*y)
  have hA : h ≤ Real.sqrt A := Real.le_sqrt_of_sq_le (le_max_left _ _)
  have hB : h ≤ Real.sqrt B := Real.le_sqrt_of_sq_le (le_max_left _ _)
  have hAB : |A-B| ≤ 2*|x-y| := by
    have hh' := abs_max_sub_max_le_max (h^2) (2*x) (h^2) (2*y)
    simpa [A,B,← mul_sub,abs_mul] using hh'
  have hprod : |Real.sqrt A-Real.sqrt B| * (Real.sqrt A+Real.sqrt B) = |A-B| := by
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)),← abs_mul]
    congr 1
    nlinarith [Real.sq_sqrt ((sq_nonneg h).trans (le_max_left _ _) : 0 ≤ A),
      Real.sq_sqrt ((sq_nonneg h).trans (le_max_left _ _) : 0 ≤ B)]
  have hl : |Real.sqrt A-Real.sqrt B| ≤ h⁻¹*|x-y| := by
    rw [← div_eq_inv_mul,le_div_iff₀ hh]
    nlinarith [mul_nonneg (abs_nonneg (Real.sqrt A-Real.sqrt B))
      (show 0 ≤ Real.sqrt A+Real.sqrt B-2*h by linarith)]
  apply (abs_min_sub_min_le_max H (Real.sqrt A) H (Real.sqrt B)).trans
  simpa using hl

noncomputable def clippedField (c T : ℝ) (a : ℝ → ℝ) (P : ℝ → ℝ → ℝ)
    (s : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (cut T x.2+c^2*P s x.1,-c^2*a s*(1-P s x.1))

theorem clipped_lip {P : ℝ → ℝ → ℝ} {a : ℝ → ℝ} {s c T K : ℝ} (hK : 0 ≤ K)
    (hp : ∀ x y, |P s x-P s y| ≤ K*|x-y|) (ha : 0 ≤ a s) (ha' : a s ≤ 1) :
    LipschitzWith (Real.toNNReal (1+c^2*K)) (clippedField c T a P s) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h1 : |x.1-y.1| ≤ dist x y := le_max_left _ _
  have h2 : |x.2-y.2| ≤ dist x y := le_max_right _ _
  have hP := (hp x.1 y.1).trans (mul_le_mul_of_nonneg_left h1 hK)
  have hT := (cut_lip T x.2 y.2).trans h2
  rw [Real.coe_toNNReal _ (by positivity),Prod.dist_eq]
  apply max_le
  · change |(cut T x.2+c^2*P s x.1)-(cut T y.2+c^2*P s y.1)| ≤ _
    rw [show _ - _ = (cut T x.2-cut T y.2)+c^2*(P s x.1-P s y.1) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (sq_nonneg c)]
    nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hP)]
  · change |-c^2*a s*(1-P s x.1) - -c^2*a s*(1-P s y.1)| ≤ _
    rw [show _ - _ = (c^2*a s)*(P s x.1-P s y.1) by ring,abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg _) ha)]
    have hh := mul_le_mul_of_nonneg_left hP (mul_nonneg (sq_nonneg c) ha)
    nlinarith [dist_nonneg (x := x) (y := y),mul_nonneg (mul_nonneg (sq_nonneg c) (mul_nonneg hK (dist_nonneg (x := x) (y := y)))) (sub_nonneg.mpr ha')]

theorem clipped_bound {P : ℝ → ℝ → ℝ} {a : ℝ → ℝ} {s c T : ℝ} (hT : 0 ≤ T)
    (hp : ∀ u, P s u ∈ Icc (0:ℝ) 1) (ha : a s ∈ Icc (0:ℝ) 1) (x : ℝ × ℝ) :
    ‖clippedField c T a P s x‖ ≤ T+c^2 := by
  apply max_le
  · change |cut T x.2+c^2*P s x.1| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (hp _).1)]
    nlinarith [cut_abs hT x.2,mul_nonneg (sq_nonneg c) (sub_nonneg.mpr (hp x.1).2)]
  · change |-c^2*a s*(1-P s x.1)| ≤ _
    rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ha.1)
      (sub_nonneg.mpr (hp _).2))]
    have hb : 0 ≤ a s * P s x.1 := mul_nonneg ha.1 (hp _).1
    nlinarith [mul_nonneg (sq_nonneg c) (show 0 ≤ 1-a s*(1-P s x.1) by nlinarith [ha.2])]

end OMA.WaveSpeedProof

namespace OMA.WaveSpeedProof

open Set Filter Metric
open scoped Topology NNReal

theorem slope_bounds {b e lo hi : ℝ} {f : ℝ → ℝ} (hc : ContinuousOn f (Icc b e))
    (hd : ∀ s ∈ Ioo b e, ∃ d, HasDerivAt f d s ∧ lo ≤ d ∧ d ≤ hi)
    {t : ℝ} (ht : t ∈ Icc b e) :
    lo*(t-b) ≤ f t-f b ∧ f t-f b ≤ hi*(t-b) := by
  rcases ht.1.eq_or_lt with h|h
  · subst t; simp
  have hd' s (hs : s ∈ Ioo b t) : HasDerivAt f (deriv f s) s := by
    obtain ⟨d,hh,_⟩ := hd s ⟨hs.1,hs.2.trans_le ht.2⟩
    rwa [hh.deriv]
  obtain ⟨s,hs,hsl⟩ := exists_hasDerivAt_eq_slope _ _ h (hc.mono (Icc_subset_Icc_right ht.2)) hd'
  obtain ⟨d,hh,hl,hu⟩ := hd s ⟨hs.1,hs.2.trans_le ht.2⟩
  rw [hh.deriv] at hsl
  rw [hsl] at hl hu
  exact ⟨(le_div_iff₀ (sub_pos.mpr h)).mp hl,(div_le_iff₀ (sub_pos.mpr h)).mp hu⟩

theorem bounded_flow {b e : ℝ} (hbe : b < e) (p : ℝ × ℝ) (R L K : ℝ≥0)
    (f : ℝ → (ℝ × ℝ) → ℝ × ℝ)
    (hK : ∀ s ∈ Icc b e, LipschitzWith K (f s))
    (hc : ∀ x, ContinuousOn (fun s => f s x) (Icc b e))
    (hL : ∀ s ∈ Icc b e, ∀ x, ‖f s x‖ ≤ L) :
    ∃ flow : (ℝ × ℝ) → ℝ → ℝ × ℝ,
      (∀ x ∈ closedBall p R, flow x b = x ∧ ∀ s ∈ Icc b e,
        HasDerivWithinAt (flow x) (f s (flow x s)) (Icc b e) s) ∧
      ContinuousOn (fun x => flow x e) (closedBall p R) := by
  let a := R+L*(e-b).toNNReal
  let t0 : Icc b e := ⟨b,le_rfl,hbe.le⟩
  have hp : IsPicardLindelof f t0 p a R L K := {
    lipschitzOnWith := fun t ht => (hK t ht).lipschitzOnWith
    continuousOn := fun x _ => hc x
    norm_le := fun t ht x _ => hL t ht x
    mul_max_le := by
      simp [t0,a,Real.coe_toNNReal _ (sub_nonneg.mpr hbe.le),max_eq_left (sub_nonneg.mpr hbe.le)] }
  obtain ⟨α,hα,J,hJ⟩ := hp.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  exact ⟨α,hα,(hJ e ⟨hbe.le,le_rfl⟩).continuousOn⟩

theorem shoot_dirichlet {b e c u0 u1 K : ℝ} (hbe : b < e)
    {P : ℝ → ℝ → ℝ} {a : ℝ → ℝ} (hcP : ∀ x, ContinuousOn (fun t => P t x) (Icc b e))
    (hk : 0 ≤ K) (hkP : ∀ t ∈ Icc b e, ∀ x y, |P t x-P t y| ≤ K*|x-y|)
    (hP : ∀ t ∈ Icc b e, ∀ x, P t x ∈ Icc (0:ℝ) 1)
    (hca : ContinuousOn a (Icc b e)) (ha : ∀ t ∈ Icc b e, a t ∈ Icc (0:ℝ) 1) :
    ∃ U F : ℝ → ℝ, U b = u0 ∧ U e = u1 ∧ ∀ t ∈ Icc b e,
      HasDerivWithinAt U (F t+c^2*P t (U t)) (Icc b e) t ∧
      HasDerivWithinAt F (-c^2*a t*(1-P t (U t))) (Icc b e) t := by
  let D := e-b
  have hd : 0 < D := sub_pos.mpr hbe
  let Q := |u1-u0|/D + c^2*D + c^2 + 1
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  let T := Q+c^2*D+1
  have hT : 0 ≤ T := by dsimp [T]; positivity
  let f := clippedField c T a P
  obtain ⟨α,hα,hαc⟩ := bounded_flow hbe (u0,0) Q.toNNReal (T+c^2).toNNReal (1+c^2*K).toNNReal f
    (fun t ht => clipped_lip hk (hkP t ht) (ha t ht).1 (ha t ht).2)
    (fun x => (continuousOn_const.add (continuousOn_const.mul (hcP x.1))).prodMk
      ((continuousOn_const.mul hca).mul (continuousOn_const.sub (hcP x.1))))
    (fun t ht x => by rw [Real.coe_toNNReal _ (by positivity)]; exact clipped_bound hT (hP t ht) (ha t ht) x)
  have hball v (hv : v ∈ Icc (-Q) Q) : (u0,v) ∈ closedBall (u0,0) (Q.toNNReal:ℝ) := by
    simpa [Metric.mem_closedBall,Prod.dist_eq,Real.dist_eq,Real.coe_toNNReal _ hQ] using abs_le.mpr hv
  let U (v t : ℝ) := (α (u0,v) t).1
  let F (v t : ℝ) := (α (u0,v) t).2
  have hinit v (hv : v ∈ Icc (-Q) Q) : U v b = u0 ∧ F v b = v := by
    simp [U,F,(hα _ (hball v hv)).1]
  have hder v (hv : v ∈ Icc (-Q) Q) t (ht : t ∈ Icc b e) :
      HasDerivWithinAt (U v) (cut T (F v t)+c^2*P t (U v t)) (Icc b e) t ∧
      HasDerivWithinAt (F v) (-c^2*a t*(1-P t (U v t))) (Icc b e) t := by
    have hh := (hα _ (hball v hv)).2 t ht
    exact ⟨hh.fst,hh.snd⟩
  have hbF v (hv : v ∈ Icc (-Q) Q) t (ht : t ∈ Icc b e) :
      v-c^2*D ≤ F v t ∧ F v t ≤ v := by
    have hcF : ContinuousOn (F v) (Icc b e) := fun s hs => (hder v hv s hs).2.continuousWithinAt
    have hj := slope_bounds (lo := -c^2) (hi := 0) hcF (fun s hs => by
      refine ⟨_,(hder v hv s (Ioo_subset_Icc_self hs)).2.hasDerivAt (Icc_mem_nhds hs.1 hs.2),?_,?_⟩
      have hx := hP s (Ioo_subset_Icc_self hs) (U v s)
      have hy := ha s (Ioo_subset_Icc_self hs)
      · nlinarith [mul_nonneg (sq_nonneg c) (show 0 ≤ 1-a s*(1-P s (U v s)) by nlinarith [mul_nonneg hy.1 hx.1,hy.2])]
      · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (ha _ (Ioo_subset_Icc_self hs)).1)
          (sub_nonneg.mpr (hP _ (Ioo_subset_Icc_self hs) _).2)) ht
    rw [(hinit v hv).2] at hj
    dsimp [D]
    constructor <;> nlinarith [hj.1,hj.2,mul_nonneg (sq_nonneg c) (sub_nonneg.mpr ht.2)]
  have hcut v (hv : v ∈ Icc (-Q) Q) t (ht : t ∈ Icc b e) : cut T (F v t) = F v t := by
    have hb := hbF v hv t ht
    apply cut_same
    unfold T
    exact abs_le.mpr ⟨by linarith [hv.1,hb.1],by nlinarith [hv.2,hb.2,mul_nonneg (sq_nonneg c) hd.le]⟩
  have hend v (hv : v ∈ Icc (-Q) Q) :
      (v-c^2*D)*D ≤ U v e-u0 ∧ U v e-u0 ≤ (v+c^2)*D := by
    have hcU : ContinuousOn (U v) (Icc b e) := fun s hs => (hder v hv s hs).1.continuousWithinAt
    have hj := slope_bounds (lo := v-c^2*D) (hi := v+c^2) hcU (fun s hs => by
      have hs' := Ioo_subset_Icc_self hs
      obtain ⟨h1,h2⟩ := hbF v hv s hs'
      have hh := (hder v hv s hs').1.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
      rw [hcut v hv s hs'] at hh
      exact ⟨_,hh,by linarith [mul_nonneg (sq_nonneg c) (hP s hs' (U v s)).1],
        by nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr (hP s hs' (U v s)).2)]⟩) (right_mem_Icc.mpr hbe.le)
    rwa [(hinit v hv).1] at hj
  have hQ' : -Q ≤ Q := by linarith
  have hh1 := (hend (-Q) (left_mem_Icc.mpr hQ')).2
  have hh2 := (hend Q (right_mem_Icc.mpr hQ')).1
  have hmul : |u1-u0|/D*D = |u1-u0| := div_mul_cancel₀ _ hd.ne'
  have hend' : u1 ∈ Icc (U (-Q) e) (U Q e) := by
    dsimp [Q] at hh1 hh2
    constructor <;> nlinarith [le_abs_self (u1-u0),neg_abs_le (u1-u0),sq_nonneg c,
      mul_nonneg (sq_nonneg c) hd.le,mul_nonneg (sq_nonneg c) (sq_nonneg D)]
  have hmap : ContinuousOn (fun v => U v e) (Icc (-Q) Q) :=
    continuous_fst.continuousOn.comp (hαc.comp (continuous_const.prodMk continuous_id).continuousOn hball) (mapsTo_univ _ _)
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc hQ' hmap hend'
  refine ⟨U v,F v,(hinit v hv).1,hv',fun t ht => ?_⟩
  simpa only [hcut v hv t ht] using hder v hv t ht

end OMA.WaveSpeedProof

namespace OMA.WaveSpeedProof

open Set Filter
open scoped Topology

noncomputable def height (U : ℝ → ℝ) (t : ℝ) := Real.sqrt (2*U t)

structure Segment (c : ℝ) (a : ℝ → ℝ) (b e : ℝ) where
  U : ℝ → ℝ
  F : ℝ → ℝ
  lower : ∃ h : ℝ, 0 < h ∧ ∀ t ∈ Icc b e, h^2 ≤ 2*U t
  dU : ∀ t ∈ Icc b e, HasDerivWithinAt U (F t+c^2*height U t) (Icc b e) t
  dF : ∀ t ∈ Icc b e, HasDerivWithinAt F (-c^2*a t*(1-height U t)) (Icc b e) t

theorem Segment.pos {c b e a} (q : Segment c a b e) {s} (hs : s ∈ Icc b e) : 0 < q.U s := by
  obtain ⟨h,hh,h'⟩ := q.lower
  nlinarith [h' s hs,sq_pos_of_pos hh]

theorem Segment.contU {c b e a} (q : Segment c a b e) : ContinuousOn q.U (Icc b e) :=
  fun t ht => (q.dU t ht).continuousWithinAt
theorem Segment.contF {c b e a} (q : Segment c a b e) : ContinuousOn q.F (Icc b e) :=
  fun t ht => (q.dF t ht).continuousWithinAt

theorem dirichlet {c b e : ℝ} (hb : 0 < b) (hbe : b < e) {a : ℝ → ℝ}
    (hca : ContinuousOn a (Ioi 0)) (ha : ∀ s, 0 < s → a s ∈ Icc (0:ℝ) 1)
    (p : Upper c a) :
    ∃ q : Segment c a b e, q.U b = p.H b^2/2 ∧ q.U e = p.H e^2/2 ∧
      ∀ t ∈ Icc b e, q.U t ≤ p.H t^2/2 := by
  let h := p.H b/2
  have hh : 0 < h := half_pos (p.pos b hb)
  have hsub : Icc b e ⊆ Ioi (0:ℝ) := fun t ht => hb.trans_le ht.1
  have hH t (ht : t ∈ Icc b e) : h ≤ p.H t := (half_le_self (p.pos b hb).le).trans (p.mono hb (hsub ht) ht.1)
  let P t u := capN h (p.H t) u
  have hPc x : ContinuousOn (fun t => P t x) (Icc b e) :=
    continuous_min.comp_continuousOn ((p.cont.mono hsub).prodMk continuousOn_const)
  obtain ⟨U,F,hbU,heU,hs⟩ := shoot_dirichlet (u0 := p.H b^2/2) (u1 := p.H e^2/2)
    hbe (P := P) hPc (inv_nonneg.mpr hh.le) (fun t _ x y => capN_lip hh _ x y)
    (fun t ht x => ⟨hh.le.trans (capN_bounds hh.le (hH t ht) x).1,
      (capN_bounds hh.le (hH t ht) x).2.trans (p.ltOne t (hsub ht)).le⟩)
    (hca.mono hsub) (fun t ht => ha t (hsub ht))
  have hUc : ContinuousOn U (Icc b e) := fun t ht => (hs t ht).1.continuousWithinAt
  have hFc : ContinuousOn F (Icc b e) := fun t ht => (hs t ht).2.continuousWithinAt
  have hWc := ((p.cont.mono hsub).pow 2).div_const 2
  have hJc : ContinuousOn p.F (Icc b e) := fun t ht => (p.derivF t (hsub ht)).choose_spec.1.continuousAt.continuousWithinAt
  have hroof : ∀ t ∈ Icc b e, U t ≤ p.H t^2/2 := by
    have hh' := flux_barrier (D := fun t => U t - p.H t^2/2) (V := fun t => F t-p.F t)
      (hUc.sub hWc) (hFc.sub hJc) (by simp [hbU]) (by simp [heU]) 0 (fun t ht hpos => by
        have ht' := Ioo_subset_Icc_self ht
        have hcap : P t (U t) = p.H t := capN_upper hh.le (hH t ht') (by linarith)
        obtain ⟨j,hj,hj'⟩ := p.derivF t (hsub ht')
        obtain ⟨h1,h2⟩ := hs t ht'
        rw [hcap] at h1 h2
        refine ⟨_,_,(h1.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).sub (p.derivU t (hsub ht')),
          (h2.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).sub hj,?_,?_,?_⟩ <;> linarith)
    exact fun t ht => sub_nonpos.mp (hh' t ht)
  have hfloor : ∀ t ∈ Icc b e, h^2 ≤ 2*U t := by
    have hbeg : h^2/2 - U b ≤ 0 := by rw [hbU]; dsimp [h]; nlinarith [sq_nonneg (p.H b)]
    have hend : h^2/2 - U e ≤ 0 := by
      rw [heU]
      nlinarith [sq_le_sq' (by linarith [p.pos e (hb.trans hbe)]) (hH e (right_mem_Icc.mpr hbe.le))]
    have hh' := flux_barrier (D := fun t => h^2/2-U t) (V := fun t => -(F t+c^2*h))
      (continuousOn_const.sub hUc) (hFc.add continuousOn_const).neg hbeg hend 0 (fun t ht hpos => by
        have ht' := Ioo_subset_Icc_self ht
        have hcap : P t (U t) = h := capN_lower hh.le (hH t ht') (by linarith)
        obtain ⟨h1,h2⟩ := hs t ht'
        rw [hcap] at h1 h2
        refine ⟨_,_,(h1.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).const_sub _,
          ((h2.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).add_const _).neg,?_,?_,?_⟩
        · rfl
        · simp
        · have h1h := (hH t ht').trans (p.ltOne t (hsub ht')).le
          have ha' := (ha t (hsub ht')).1
          nlinarith [mul_nonneg (mul_nonneg (sq_nonneg c) ha') (sub_nonneg.mpr h1h)])
    exact fun t ht => by have h' := hh' t ht; linarith
  have hcap t (ht : t ∈ Icc b e) : P t (U t) = height U t :=
    capN_mid hh.le (hH t ht) (hfloor t ht) (by linarith [hroof t ht])
  refine ⟨⟨U,F,⟨h,hh,hfloor⟩,fun t ht => ?_,fun t ht => ?_⟩,hbU,heU,hroof⟩
  · simpa only [← hcap t ht] using (hs t ht).1
  · simpa only [← hcap t ht] using (hs t ht).2

theorem domain_comparison {c b e l r : ℝ} {a : ℝ → ℝ} (p : Segment c a l r) (q : Segment c a b e)
    (hl : l ≤ b) (hr : e ≤ r) (ha : ∀ t ∈ Icc b e, 0 ≤ a t)
    (hb : p.U b ≤ q.U b) (he : p.U e ≤ q.U e) : ∀ t ∈ Icc b e, p.U t ≤ q.U t := by
  obtain ⟨h,hh,hlo⟩ := q.lower
  have hc := Icc_subset_Icc hl hr
  have H := flux_barrier (D := fun t => p.U t-q.U t) (V := fun t => p.F t-q.F t)
    ((p.contU.mono hc).sub q.contU) ((p.contF.mono hc).sub q.contF)
    (sub_nonpos.mpr hb) (sub_nonpos.mpr he) (2*c^2/h) (fun t ht hp => by
      have ht' := Ioo_subset_Icc_self ht
      have ht1 := Icc_mem_nhds (hl.trans_lt ht.1) (ht.2.trans_le hr)
      have ht2 := Icc_mem_nhds ht.1 ht.2
      have hN : height q.U t < height p.U t := by
        apply Real.sqrt_lt_sqrt (by linarith [q.pos ht'])
        linarith
      have hmin : h ≤ height q.U t := Real.le_sqrt_of_sq_le (hlo t ht')
      have hprod : (height p.U t-height q.U t)*(height p.U t+height q.U t) = 2*(p.U t-q.U t) := by
        dsimp [height]
        nlinarith [Real.sq_sqrt (by linarith [p.pos (hc ht')] : 0 ≤ 2*p.U t),Real.sq_sqrt (by linarith [q.pos ht'] : 0 ≤ 2*q.U t)]
      have hgap : (height p.U t-height q.U t)*h ≤ 2*(p.U t-q.U t) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hN.le) (show 0 ≤ height p.U t+height q.U t-h by linarith)]
      refine ⟨_,_,((p.dU t (hc ht')).hasDerivAt ht1).sub ((q.dU t ht').hasDerivAt ht2),
        ((p.dF t (hc ht')).hasDerivAt ht1).sub ((q.dF t ht').hasDerivAt ht2),?_,?_,?_⟩
      · nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hN.le)]
      · have hgap' : c^2*(height p.U t-height q.U t) ≤ 2*c^2/h*(p.U t-q.U t) := by
          rw [div_mul_eq_mul_div,le_div_iff₀ hh]
          nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hgap)]
        linarith
      · nlinarith [mul_nonneg (mul_nonneg (sq_nonneg c) (ha t ht')) (sub_nonneg.mpr hN.le)])
  exact fun t ht => sub_nonpos.mp (H t ht)

end OMA.WaveSpeedProof

namespace OMA.WaveSpeedProof

open Set Filter MeasureTheory
open scoped Topology Interval NNReal

structure BoundedU (U : ℝ → ℝ) : Prop where
  meas : Measurable U
  bound : ∀ s, U s ∈ Icc (0:ℝ) (1/2)

theorem BoundedU.height_bound {U} (h : BoundedU U) (s) : height U s ∈ Icc (0:ℝ) 1 :=
  ⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr (by linarith [(h.bound s).2])⟩
theorem BoundedU.height_meas {U} (h : BoundedU U) : Measurable (height U) :=
  Real.continuous_sqrt.measurable.comp (measurable_const.mul h.meas)

theorem primitive_integrable {f B : ℝ → ℝ} (hf : Measurable f) (hB : Continuous B)
    (hb : ∀ x, ‖f x‖ ≤ B x) (a b : ℝ) : IntervalIntegrable f volume a b := by
  apply intervalIntegrable_iff.mpr
  exact (intervalIntegrable_iff.mp (hB.intervalIntegrable a b)).mono' hf.aestronglyMeasurable (Eventually.of_forall hb)

theorem primitive_limit {f : ℕ → ℝ → ℝ} {g B : ℝ → ℝ} (hf : ∀ n, Measurable (f n))
    (hB : Continuous B) (hb : ∀ n x, ‖f n x‖ ≤ B x) (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) (a b : ℝ) :
    Tendsto (fun n => ∫ x in a..b, f n x) atTop (𝓝 (∫ x in a..b, g x)) := by
  have hh (a b : ℝ) : Tendsto (fun n => ∫ x in Ioc a b, f n x) atTop (𝓝 (∫ x in Ioc a b, g x)) :=
    tendsto_integral_of_dominated_convergence B (fun n => (hf n).aestronglyMeasurable)
      (hB.intervalIntegrable a b).1 (fun n => Eventually.of_forall (hb n)) (Eventually.of_forall h)
  exact (hh a b).sub (hh b a)

noncomputable def reaction (c : ℝ) (a U : ℝ → ℝ) (s : ℝ) := c^2*a s*(1-height U s)
noncomputable def firstI (c : ℝ) (a U : ℝ → ℝ) (t : ℝ) := ∫ s in 1..t, reaction c a U s
noncomputable def secondI (c : ℝ) (a U : ℝ → ℝ) (t : ℝ) :=
  ∫ s in 1..t, c^2*height U s-firstI c a U s

theorem reaction_meas {c : ℝ} {a U : ℝ → ℝ} (ha : Measurable a) (hU : BoundedU U) : Measurable (reaction c a U) :=
  (measurable_const.mul ha).mul (measurable_const.sub hU.height_meas)

theorem reaction_bound {c : ℝ} {a U : ℝ → ℝ} (ha : ∀ s, a s ∈ Icc (0:ℝ) 1) (hU : BoundedU U) (s : ℝ) :
    ‖reaction c a U s‖ ≤ c^2 := by
  obtain ⟨h0,h1⟩ := hU.height_bound s
  obtain ⟨h2,h3⟩ := ha s
  unfold reaction
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) h2) (sub_nonneg.mpr h1))]
  nlinarith [mul_nonneg (sq_nonneg c) (show 0 ≤ 1-a s*(1-height U s) by nlinarith [mul_nonneg h2 h0])]

theorem firstI_cont {c : ℝ} {a U : ℝ → ℝ} (hm : Measurable a) (ha : ∀ s, a s ∈ Icc (0:ℝ) 1) (hU : BoundedU U) :
    Continuous (firstI c a U) :=
  intervalIntegral.continuous_primitive (primitive_integrable (reaction_meas hm hU) continuous_const (reaction_bound ha hU)) 1

theorem firstI_bound {c : ℝ} {a U : ℝ → ℝ} (ha : ∀ s, a s ∈ Icc (0:ℝ) 1) (hU : BoundedU U) (t : ℝ) :
    ‖firstI c a U t‖ ≤ c^2*|t-1| := intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => reaction_bound ha hU s)

theorem second_integrand_bound {c : ℝ} {a U : ℝ → ℝ} (ha : ∀ s, a s ∈ Icc (0:ℝ) 1) (hU : BoundedU U) (t : ℝ) :
    ‖c^2*height U t-firstI c a U t‖ ≤ c^2 + c^2*|t-1| := by
  apply (norm_sub_le _ _).trans
  apply add_le_add _ (firstI_bound ha hU t)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hU.height_bound t).1)]
  nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr (hU.height_bound t).2)]

theorem second_integrable {c : ℝ} {a U : ℝ → ℝ} (hm : Measurable a) (ha : ∀ s, a s ∈ Icc (0:ℝ) 1)
    (hU : BoundedU U) (b e : ℝ) : IntervalIntegrable (fun s => c^2*height U s-firstI c a U s) volume b e :=
  primitive_integrable ((measurable_const.mul hU.height_meas).sub (firstI_cont hm ha hU).measurable)
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const).abs)) (second_integrand_bound ha hU) b e

theorem secondI_cont {c : ℝ} {a U : ℝ → ℝ} (hm : Measurable a) (ha : ∀ s, a s ∈ Icc (0:ℝ) 1) (hU : BoundedU U) :
    Continuous (secondI c a U) := intervalIntegral.continuous_primitive (second_integrable hm ha hU) 1

theorem prim_limits {c : ℝ} {a U : ℝ → ℝ} {u : ℕ → ℝ → ℝ}
    (hm : Measurable a) (ha : ∀ s, a s ∈ Icc (0:ℝ) 1) (hs : ∀ n, BoundedU (u n))
    (ht : ∀ s, Tendsto (fun n => u n s) atTop (𝓝 (U s))) :
    (∀ t, Tendsto (fun n => firstI c a (u n) t) atTop (𝓝 (firstI c a U t))) ∧
    (∀ t, Tendsto (fun n => secondI c a (u n) t) atTop (𝓝 (secondI c a U t))) := by
  have hN (s) : Tendsto (fun n => height (u n) s) atTop (𝓝 (height U s)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp ((ht s).const_mul 2)
  have hh t : Tendsto (fun n => firstI c a (u n) t) atTop (𝓝 (firstI c a U t)) :=
    primitive_limit (fun n => reaction_meas hm (hs n)) continuous_const (fun n => reaction_bound ha (hs n))
      (fun s => (tendsto_const_nhds.sub (hN s)).const_mul _) _ _
  refine ⟨hh,fun t => ?_⟩
  exact primitive_limit (fun n => (measurable_const.mul (hs n).height_meas).sub (firstI_cont hm ha (hs n)).measurable)
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const).abs)) (fun n => second_integrand_bound ha (hs n))
    (fun s => ((hN s).const_mul _).sub (hh s)) _ _

end OMA.WaveSpeedProof

namespace OMA.WaveSpeedProof

open MeasureTheory Filter Set
open scoped Topology Interval

noncomputable def leftEnd (n : ℕ) : ℝ := 1/((n:ℝ)+2)
noncomputable def rightEnd (n : ℕ) : ℝ := n+3
theorem left_pos (n) : 0 < leftEnd n := by unfold leftEnd; positivity
theorem central_inside (n) : 1 ∈ Ioo (leftEnd n) (rightEnd n) ∧ 2 ∈ Ioo (leftEnd n) (rightEnd n) := by
  have hh : leftEnd n < 1 := (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+2)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hh' : 2 < rightEnd n := by unfold rightEnd; linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨⟨hh,by linarith⟩,⟨by linarith,hh'⟩⟩
theorem left_step (n) : leftEnd (n+1) ≤ leftEnd n := by
  unfold leftEnd
  apply one_div_le_one_div_of_le (by positivity)
  push_cast
  linarith
theorem right_step (n) : rightEnd n ≤ rightEnd (n+1) := by simp [rightEnd]
theorem eventually_inside {t : ℝ} (ht : 0 < t) : ∀ᶠ n : ℕ in atTop, t ∈ Ioo (leftEnd n) (rightEnd n) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max t (1/t))
  filter_upwards [eventually_ge_atTop N] with n hn
  have h1 : (N:ℝ) ≤ n := by exact_mod_cast hn
  have h2 := (le_max_right t (1/t)).trans_lt hN
  rw [div_lt_iff₀ ht] at h2
  constructor
  · apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+2)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) ht.le]
  · unfold rightEnd
    linarith [(le_max_left t (1/t)).trans_lt hN]

noncomputable def extendU {c a b e} (q : Segment c a b e) (t : ℝ) := if t ∈ Icc b e then q.U t else 1/2

theorem extend_bound {c a b e} (q : Segment c a b e) (hbe : b ≤ e) (hh : ∀ t ∈ Icc b e, q.U t ≤ 1/2) :
    BoundedU (extendU q) := by
  let pin := fun t : ℝ => max b (min e t)
  have hpin t : pin t ∈ Icc b e := ⟨le_max_left _ _,max_le hbe (min_le_left _ _)⟩
  have hp : Continuous (fun t => q.U (pin t)) := q.contU.comp_continuous (by unfold pin; fun_prop) hpin
  have he : extendU q = (Icc b e).piecewise (fun t => q.U (pin t)) (fun _ => 1/2) := by
    funext t
    by_cases ht : t ∈ Icc b e
    · simp [extendU,ht,pin,min_eq_right ht.2,max_eq_right ht.1]
    · simp [extendU,ht]
  refine ⟨by rw [he]; exact hp.measurable.piecewise measurableSet_Icc measurable_const,fun t => ?_⟩
  by_cases ht : t ∈ Icc b e
  · change 0 ≤ extendU q t ∧ extendU q t ≤ 1/2
    rw [extendU,if_pos ht]
    exact ⟨(q.pos ht).le,hh _ ht⟩
  · simp [extendU,ht]

theorem segment_identity {c a b e} (q : Segment c a b e) {u : ℝ → ℝ} (hu : BoundedU u)
    (heq : ∀ t ∈ Icc b e, u t = q.U t) (hm : Measurable a) (ha : ∀ s, a s ∈ Icc (0:ℝ) 1)
    (h1 : 1 ∈ Ioo b e) {t : ℝ} (ht : t ∈ Ioo b e) :
    q.U t = q.U 1+(t-1)*q.F 1+secondI c a u t := by
  have hF (x) (hx : x ∈ Ioo b e) : q.F 1-q.F x = firstI c a u x := by
    have hd s (hs : s ∈ uIcc 1 x) : HasDerivAt (fun s => -q.F s) (reaction c a u s) s := by
      have hsub := ordConnected_Ioo.uIcc_subset h1 hx hs
      have hj := ((q.dF s (Ioo_subset_Icc_self hsub)).hasDerivAt (Icc_mem_nhds hsub.1 hsub.2)).neg
      convert! hj using 1
      simp [reaction,height,heq s (Ioo_subset_Icc_self hsub)]
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (primitive_integrable (reaction_meas hm hu) continuous_const (reaction_bound ha hu) _ _)
    change q.F 1-q.F x = ∫ s in 1..x, reaction c a u s
    rw [hh]; ring
  have hd s (hs : s ∈ uIcc 1 t) : HasDerivAt (fun x => q.U x - x*q.F 1)
      (c^2*height u s-firstI c a u s) s := by
    have hsub := ordConnected_Ioo.uIcc_subset h1 ht hs
    have hsub' := Ioo_subset_Icc_self hsub
    have hj := ((q.dU s hsub').hasDerivAt (Icc_mem_nhds hsub.1 hsub.2)).sub ((hasDerivAt_id s).mul_const (q.F 1))
    convert! hj using 1
    rw [← hF s hsub]
    simp [height,heq s hsub']
    ring
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (second_integrable hm ha hu _ _)
  change (∫ s in 1..t, c^2*height u s-firstI c a u s) = _ at hh
  unfold secondI
  rw [hh]
  ring

theorem exhaust_limit {c : ℝ} {a : ℝ → ℝ} (hc : Continuous a) (ha : ∀ s, a s ∈ Icc (0:ℝ) 1)
    (p : Upper c a) : ∃ U : ℝ → ℝ, ∃ v : ℝ, BoundedU U ∧ ∀ t, 0 < t →
      U t ≤ p.H t^2/2 ∧ U t = U 1 + (t-1)*v + secondI c a U t := by
  have hbe n : leftEnd n < rightEnd n := (central_inside n).1.1.trans (central_inside n).1.2
  choose q qb qe qu using (fun n => dirichlet (left_pos n) (hbe n) hc.continuousOn (fun s _ => ha s) p)
  have hhalf n t (ht : t ∈ Icc (leftEnd n) (rightEnd n)) : (q n).U t ≤ 1/2 := by
    have hs : 0 < t := (left_pos n).trans_le ht.1
    have hp := p.pos t hs
    have hp' := p.ltOne t hs
    nlinarith [qu n t ht, mul_nonneg (show 0 ≤ 1-p.H t by linarith) (show 0 ≤ 1+p.H t by linarith)]
  let u n := extendU (q n)
  have hu n := extend_bound (q n) (hbe n).le (hhalf n)
  have hmono x : Antitone (fun n => u n x) := by
    apply antitone_nat_of_succ_le
    intro n
    have hs := Icc_subset_Icc (left_step n) (right_step n)
    by_cases ht : x ∈ Icc (leftEnd n) (rightEnd n)
    · simp only [u,extendU,if_pos ht,if_pos (hs ht)]
      apply domain_comparison (q (n+1)) (q n) (left_step n) (right_step n) (fun t _ => (ha t).1) _ _ x ht
      · rw [qb]
        exact qu _ _ (hs (left_mem_Icc.mpr (hbe n).le))
      · rw [qe]
        exact qu _ _ (hs (right_mem_Icc.mpr (hbe n).le))
    · simpa only [u,extendU,if_neg ht] using (hu (n+1)).bound x |>.2
  let U := fun x => ⨅ n, u n x
  have hlim x : Tendsto (fun n => u n x) atTop (𝓝 (U x)) :=
    tendsto_atTop_ciInf (hmono x) ⟨0,fun y ⟨n,hn⟩ => hn ▸ ((hu n).bound x).1⟩
  have hU : BoundedU U := ⟨Measurable.iInf (fun n => (hu n).meas),fun x =>
    isClosed_Icc.mem_of_tendsto (hlim x) (Eventually.of_forall (fun n => (hu n).bound x))⟩
  have hval n t (ht : t ∈ Icc (leftEnd n) (rightEnd n)) : u n t = (q n).U t := if_pos ht
  have hi t (ht : 0 < t) : ∀ᶠ n in atTop,
      u n t = u n 1+(t-1)*(q n).F 1+secondI c a (u n) t := by
    filter_upwards [eventually_inside ht] with n hn
    rw [hval n t (Ioo_subset_Icc_self hn),hval n 1 (Ioo_subset_Icc_self (central_inside n).1)]
    exact segment_identity (q n) (hu n) (hval n) hc.measurable ha (central_inside n).1 hn
  obtain ⟨_,hsec⟩ := prim_limits (c := c) hc.measurable ha hu hlim
  let v := U 2-U 1-secondI c a U 2
  have hv : Tendsto (fun n => (q n).F 1) atTop (𝓝 v) := by
    apply (((hlim 2).sub (hlim 1)).sub (hsec 2)).congr'
    filter_upwards [hi 2 (by norm_num)] with n hn
    change u n 2 - u n 1 - secondI c a (u n) 2 = _
    linarith
  refine ⟨U,v,hU,fun t ht => ⟨?_,?_⟩⟩
  · apply le_of_tendsto (hlim t)
    filter_upwards [eventually_inside ht] with n hn
    exact (hval n t (Ioo_subset_Icc_self hn)).le.trans (qu n t (Ioo_subset_Icc_self hn))
  · exact tendsto_nhds_unique (hlim t) ((((hlim 1).add (hv.const_mul (t-1))).add (hsec t)).congr' ((hi t ht).mono fun _ h => h.symm))

end OMA.WaveSpeedProof

namespace OMA.WaveSpeedProof

open Set Filter MeasureTheory
open scoped Topology Interval

structure SmoothMass (c : ℝ) (a : ℝ → ℝ) where
  U : ℝ → ℝ
  F : ℝ → ℝ
  measurableU : Measurable U
  bound : ∀ t, 0 < t → 0 ≤ U t ∧ U t < 1/2
  small : ∃ C : ℝ, 0 < C ∧ ∀ t, 0 < t → height U t ≤ C*t
  contF : Continuous F
  dU : ∀ t, 0 < t → HasDerivAt U (F t + c^2*height U t) t
  dF : ∀ t, 0 < t → HasDerivAt F (-c^2*a t*(1-height U t)) t

theorem smooth_mass {c : ℝ} {a : ℝ → ℝ} (hc : Continuous a) (ha : ∀ s, a s ∈ Icc (0:ℝ) 1)
    (p : Upper c a) : Nonempty (SmoothMass c a) := by
  obtain ⟨U,v,hU,hsol⟩ := exhaust_limit hc ha p
  let F := fun t => v - firstI c a U t
  have hFc : Continuous F := continuous_const.sub (firstI_cont hc.measurable ha hU)
  let G := fun t : ℝ => U 1+(t-1)*v+secondI c a U t
  have hGc : Continuous G := (continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)).add
    (secondI_cont hc.measurable ha hU)
  have heq t (ht : 0 < t) : U =ᶠ[𝓝 t] G := (eventually_gt_nhds ht).mono fun x hx => (hsol x hx).2
  have hheight t (ht : 0 < t) : ContinuousAt (height U) t :=
    Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul (hGc.continuousAt.congr (heq t ht).symm))
  refine ⟨⟨U,F,hU.meas,fun t ht => ⟨(hU.bound t).1,?_⟩,?_,hFc,?_,?_⟩⟩
  · have hp := p.pos t ht
    have hp' := p.ltOne t ht
    nlinarith [(hsol t ht).1, mul_pos (sub_pos.mpr hp') (show 0 < 1+p.H t by linarith)]
  · obtain ⟨C,hC,hh⟩ := p.linBound
    refine ⟨C,hC,fun t ht => le_trans ?_ (hh t ht)⟩
    apply (Real.sqrt_le_iff).mpr
    exact ⟨(p.pos t ht).le,by linarith [(hsol t ht).1]⟩
  · intro t ht
    have hm : Measurable (fun s => c^2*height U s-firstI c a U s) := (measurable_const.mul hU.height_meas).sub (firstI_cont (c := c) hc.measurable ha hU).measurable
    have h' := intervalIntegral.integral_hasDerivAt_right (second_integrable (c := c) hc.measurable ha hU 1 t)
      hm.stronglyMeasurable.stronglyMeasurableAtFilter ((continuousAt_const.mul (hheight t ht)).sub (firstI_cont hc.measurable ha hU).continuousAt)
    have hG := ((((hasDerivAt_id t).sub_const 1).mul_const v).const_add (U 1)).add h'
    apply (show HasDerivAt G (F t+c^2*height U t) t by
      convert! hG using 1 <;> simp [F] <;> ring).congr_of_eventuallyEq (heq t ht)
  · intro t ht
    have hm := reaction_meas (c := c) hc.measurable hU
    have h' := intervalIntegral.integral_hasDerivAt_right (primitive_integrable hm continuous_const (reaction_bound ha hU) 1 t)
      hm.stronglyMeasurable.stronglyMeasurableAtFilter ((continuousAt_const.mul hc.continuousAt).mul (continuousAt_const.sub (hheight t ht)))
    convert! h'.const_sub v using 1 <;> dsimp [reaction] <;> ring

theorem ray_lower {f : ℝ → ℝ} {b C B : ℝ} (h : ∀ s, b ≤ s → B ≤ f s)
    (hd : ∀ t, b ≤ t → ∃ v, HasDerivAt f v t ∧ v ≤ C) : 0 ≤ C := by
  by_contra! hc
  let x := b+(|f b-B|+1)/(-C)
  have hbx : b < x := by dsimp [x]; linarith [div_pos (by positivity : 0 < |f b-B|+1) (neg_pos.mpr hc)]
  have hf t (ht : t ∈ Icc b x) := (hd t ht.1).choose_spec.1
  have hh := exists_hasDerivAt_eq_slope f (fun t => deriv f t) hbx
    (fun t (ht : t ∈ Icc b x) => (hf t ht).continuousAt.continuousWithinAt)
    (fun t (ht : t ∈ Ioo b x) => (hf t (Ioo_subset_Icc_self ht)).differentiableAt.hasDerivAt)
  obtain ⟨t,ht,H⟩ := hh
  obtain ⟨v,hv,hv'⟩ := hd t ht.1.le
  rw [hv.deriv] at H
  have h1 := (div_le_iff₀ (sub_pos.mpr hbx)).mp (H.symm.trans_le hv')
  have h2 : (x-b)*(-C) = |f b-B|+1 := by dsimp [x]; rw [add_sub_cancel_left,div_mul_cancel₀ _ (neg_ne_zero.mpr hc.ne)]
  linarith [h x hbx.le,le_abs_self (f b-B)]

noncomputable def speedSlope {c a} (p : SmoothMass c a) (t : ℝ) := p.F t+c^2*height p.U t

theorem height_lt {c a} (p : SmoothMass c a) {t : ℝ} (ht : 0 < t) : height p.U t < 1 := by
  exact Real.sqrt_lt' (by norm_num) |>.mpr (by nlinarith [(p.bound t ht).2])

theorem flux_decreases {c a} (p : SmoothMass c a) (hc : 0 < c) (ha : ∀ s, 0 < s → 0 < a s) :
    StrictAntiOn p.F (Ioi 0) := by
  intro x hx y hy hxy
  have hd t (ht : t ∈ Ioo x y) := p.dF t (lt_trans hx ht.1)
  obtain ⟨t,ht,hh⟩ := exists_hasDerivAt_eq_slope _ _ hxy p.contF.continuousOn hd
  have hneg : -c^2*a t*(1-height p.U t) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hc)) (ha t (lt_trans hx ht.1))) (sub_pos.mpr (height_lt p (lt_trans hx ht.1)))
  rw [hh] at hneg
  exact sub_neg.mp (neg_of_div_neg_left hneg (sub_nonneg.mpr hxy.le))

theorem mass_pos {c a} (p : SmoothMass c a) (hc : 0 < c) (ha : ∀ s, 0 < s → 0 < a s) {s : ℝ} (hs : 0 < s) : 0 < p.U s := by
  by_contra! h0
  have hu : p.U s = 0 := le_antisymm h0 (p.bound s hs).1
  have hm : IsLocalMin p.U s := by
    filter_upwards [eventually_gt_nhds hs] with t ht
    rw [hu]
    exact (p.bound t ht).1
  have hF := hm.deriv_eq_zero
  rw [(p.dU s hs).deriv] at hF
  simp [height,hu] at hF
  have hhalf := half_pos hs
  have hd t (ht : t ∈ Ioo (s/2) s) := p.dU t (hhalf.trans ht.1)
  obtain ⟨t,ht,H⟩ := exists_hasDerivAt_eq_slope _ _ (half_lt_self hs)
    (fun t (ht : t ∈ Icc (s/2) s) => (p.dU t (hhalf.trans_le ht.1)).continuousAt.continuousWithinAt) hd
  have hF' := flux_decreases p hc ha (hhalf.trans ht.1) hs ht.2
  have hZ : 0 < p.F t+c^2*height p.U t := add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg (sq_nonneg c) (Real.sqrt_nonneg _))
  rw [H] at hZ
  have hu' := (div_pos_iff_of_pos_right (sub_pos.mpr (half_lt_self hs))).mp hZ
  linarith [(p.bound (s/2) hhalf).1]

theorem flux_lower {c a} (p : SmoothMass c a) (hc : 0 < c) (ha : ∀ s, 0 < s → 0 < a s) {b : ℝ} (hb : 0 < b) :
    -c^2 ≤ p.F b := by
  have hF := (flux_decreases p hc ha).antitoneOn
  have h := ray_lower (C := p.F b+c^2) (B := 0) (fun s hs => (p.bound s (hb.trans_le hs)).1)
    (fun t ht => ⟨_,p.dU t (hb.trans_le ht),by
      nlinarith [hF hb (hb.trans_le ht) ht,mul_nonneg (sq_nonneg c) (sub_nonneg.mpr (height_lt p (hb.trans_le ht)).le)]⟩)
  linarith

end OMA.WaveSpeedProof

namespace OMA.WaveSpeedProof

open Filter Set
open scoped Topology

theorem initial_barrier {D : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn D (Icc a b))
    (ha : D a ≤ 0) (K : ℝ) (hd : ∀ t ∈ Ioo a b, 0 < D t →
      ∃ d, HasDerivAt D d t ∧ d ≤ K*D t) : D b ≤ 0 := by
  by_contra! hb
  let A := {t : Icc a b | D t ≤ 0}
  have hA : IsCompact A :=
    (isClosed_le (continuousOn_iff_continuous_restrict.mp hc) continuous_const).isCompact
  obtain ⟨l,hl,hlm⟩ := hA.exists_isMaxOn (show A.Nonempty from ⟨⟨a,le_rfl,hab⟩,ha⟩)
    (continuous_subtype_val.continuousOn : ContinuousOn (fun t : Icc a b => (t:ℝ)) A)
  have hl' : D l ≤ 0 := hl
  have hlb : (l:ℝ) < b := l.property.2.lt_of_ne (fun he => by rw [he] at hl'; linarith)
  let w := fun t : ℝ => Real.exp (-K*t)
  have dw t : HasDerivAt w (-K*w t) t := by simpa [w,mul_comm] using ((hasDerivAt_id t).const_mul (-K)).exp
  have hw t : 0 < w t := Real.exp_pos _
  have hdiff t (ht : t ∈ Ioo (l:ℝ) b) : ∃ d, HasDerivAt (fun t => w t*D t) d t ∧ d ≤ 0 := by
    have hpos : 0 < D t := by
      by_contra! hh
      exact ht.1.not_ge (hlm (show (⟨t,l.property.1.trans ht.1.le,ht.2.le⟩ : Icc a b) ∈ A from hh))
    obtain ⟨d,h',hd'⟩ := hd t ⟨l.property.1.trans_lt ht.1,ht.2⟩ hpos
    refine ⟨_,(dw t).mul h',?_⟩
    nlinarith [mul_nonneg (hw t).le (sub_nonneg.mpr hd')]
  have hcont : Continuous w := continuous_iff_continuousAt.mpr fun t => (dw t).continuousAt
  obtain ⟨t,ht,H⟩ := exists_hasDerivAt_eq_slope _ (fun t => deriv (fun x => w x*D x) t) hlb
    (hcont.continuousOn.mul (hc.mono (Icc_subset_Icc_left l.property.1)))
    (fun t ht => (hdiff t ht).choose_spec.1.differentiableAt.hasDerivAt)
  obtain ⟨d,h',hd'⟩ := hdiff t ht
  rw [h'.deriv] at H
  have hp : 0 < (w b*D b-w l*D l)/(b-l) :=
    div_pos (by linarith [mul_pos (hw b) hb,mul_nonpos_of_nonneg_of_nonpos (hw l).le hl']) (sub_pos.mpr hlb)
  change d = (w b*D b-w l*D l)/(b-l) at H
  linarith

theorem exceeds_level {c a} (p : SmoothMass c a) (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ)
    (ha : ∀ s, 0 < s → δ ≤ a s) {b k : ℝ} (hb : 0 < b) (hk : k < 1) :
    ∃ t, b ≤ t ∧ k < height p.U t := by
  by_contra! H
  have hbound := ray_lower (C := -c^2*δ*(1-k)) (B := -c^2) (f := p.F)
    (fun s hs => flux_lower p hc (fun s hs => hδ.trans_le (ha s hs)) (hb.trans_le hs))
    (fun s hs => by
      have hs' := hb.trans_le hs
      refine ⟨_,p.dF s hs',?_⟩
      have hprod := mul_le_mul (ha s hs') (sub_le_sub_left (H s hs) 1) (sub_nonneg.mpr hk.le) (hδ.trans_le (ha s hs')).le
      nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hprod)])
  exact (not_le_of_gt (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hc)) hδ) (sub_pos.mpr hk))) hbound

theorem slope_pos {c a} (p : SmoothMass c a) (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ)
    (ha : ∀ s, 0 < s → δ ≤ a s) {b : ℝ} (hb : 0 < b) : 0 < speedSlope p b := by
  have ha' := fun s hs => hδ.trans_le (ha s hs)
  have hN : 0 < height p.U b := Real.sqrt_pos.mpr (by linarith [mass_pos p hc ha' hb])
  by_contra! h
  obtain ⟨t,ht,hgt⟩ := exceeds_level p hc hδ ha hb (height_lt p hb)
  have hU : p.U b < p.U t := by
    by_contra! hle
    exact hgt.not_ge (Real.sqrt_le_sqrt (by linarith : 2*p.U t ≤ 2*p.U b))
  have hUC : ContinuousOn p.U (Icc b t) := fun s hs => (p.dU s (hb.trans_le hs.1)).continuousAt.continuousWithinAt
  have hbar := initial_barrier (D := fun s => p.U s-p.U b) ht
    (hUC.sub continuousOn_const) (by simp) (2*c^2/height p.U b) (fun s hs hpos => by
      have hs' := hb.trans hs.1
      have hF := (flux_decreases p hc ha').antitoneOn hb hs' hs.1.le
      have hsN : height p.U b ≤ height p.U s := Real.sqrt_le_sqrt (by linarith)
      have hh : (height p.U s-height p.U b)*(height p.U s+height p.U b) = 2*(p.U s-p.U b) := by
        unfold height
        nlinarith [Real.sq_sqrt (by linarith [(p.bound s hs').1] : 0 ≤ 2*p.U s),
          Real.sq_sqrt (by linarith [(p.bound b hb).1] : 0 ≤ 2*p.U b)]
      have hgap : c^2*(height p.U s-height p.U b) ≤ (2*c^2/height p.U b)*(p.U s-p.U b) := by
        rw [div_mul_eq_mul_div,le_div_iff₀ hN]
        have haux : (height p.U s-height p.U b)*height p.U b ≤ 2*(p.U s-p.U b) := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hsN) (hN.le.trans hsN)]
        nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr haux)]
      refine ⟨_,(p.dU s hs').sub_const _,?_⟩
      unfold speedSlope at h
      linarith)
  linarith

theorem height_deriv {c a} (p : SmoothMass c a) (hc : 0 < c) (ha : ∀ t, 0 < t → 0 < a t) {s : ℝ}
    (hs : 0 < s) : HasDerivAt (height p.U) (speedSlope p s / height p.U s) s := by
  have hh := ((p.dU s hs).const_mul 2).sqrt (by linarith [mass_pos p hc ha hs] : 2*p.U s ≠ 0)
  convert! hh using 1
  unfold speedSlope height
  ring

theorem height_mono {c a} (p : SmoothMass c a) (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ)
    (ha : ∀ s, 0 < s → δ ≤ a s) : MonotoneOn (height p.U) (Ioi 0) := by
  have hD s (hs : 0 < s) := height_deriv p hc (fun t ht => hδ.trans_le (ha t ht)) hs
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with h|h
  · rw [h]
  have hcont : ContinuousOn (height p.U) (Icc x y) := fun s hs => (hD s (lt_of_lt_of_le hx hs.1)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,H⟩ := exists_hasDerivAt_eq_slope _ _ h hcont (fun s (hs : s ∈ Ioo x y) => hD s (lt_trans hx hs.1))
  have hrate : 0 ≤ speedSlope p t/height p.U t := div_nonneg (slope_pos p hc hδ ha (lt_trans hx ht.1)).le (Real.sqrt_nonneg _)
  rw [H] at hrate
  have he := (le_div_iff₀ (sub_pos.mpr h)).mp hrate
  linarith

theorem height_infty {c a} (p : SmoothMass c a) (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ)
    (ha : ∀ s, 0 < s → δ ≤ a s) : Tendsto (height p.U) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro k hk
    obtain ⟨t,ht,ht'⟩ := exceeds_level p hc hδ ha (b := 1) (by norm_num) hk
    filter_upwards [eventually_ge_atTop t] with s hs
    exact ht'.trans_le (height_mono p hc hδ ha (by linarith : 0 < t) (by linarith : 0 < s) hs)
  · intro k hk
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    exact (height_lt p hs).trans hk

end OMA.WaveSpeedProof

namespace OMA.WaveSpeedProof

open Filter Set
open scoped Topology

theorem height_at_zero {c a} (p : SmoothMass c a) : Tendsto (height p.U) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := p.small
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := continuous_id.continuousWithinAt
  have hh : Tendsto (fun t : ℝ => C*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using hi.const_mul C
  exact tendsto_const_nhds.squeeze' hh (Eventually.of_forall fun t => Real.sqrt_nonneg _)
    (by filter_upwards [self_mem_nhdsWithin] with t ht; exact hC t ht)

theorem slope_endpoints {c a} (p : SmoothMass c a) (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ)
    (ha : ∀ s, 0 < s → δ ≤ a s) :
    Tendsto (speedSlope p) (𝓝[>] (0:ℝ)) (𝓝 0) ∧ Tendsto (speedSlope p) atTop (𝓝 0) := by
  have ha' := fun s hs => hδ.trans_le (ha s hs)
  have hF := (flux_decreases p hc ha').antitoneOn
  have hN := height_mono p hc hδ ha
  have hpos s (hs : 0 < s) := (slope_pos p hc hδ ha hs).le
  obtain ⟨C,hC,hh⟩ := p.small
  have hslope s (hs : 0 < s) : ∃ r ∈ Ioo (s/2) s, speedSlope p r = (p.U s-p.U (s/2))/(s/2) := by
    have hp := half_pos hs
    obtain ⟨r,hr,hr'⟩ := exists_hasDerivAt_eq_slope _ _ (half_lt_self hs)
      (fun t (ht : t ∈ Icc (s/2) s) => (p.dU t (hp.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t (ht : t ∈ Ioo (s/2) s) => p.dU t (hp.trans ht.1))
    refine ⟨r,hr,?_⟩
    unfold speedSlope
    rwa [show s-s/2 = s/2 by ring] at hr'
  have near s (hs : 0 < s) : speedSlope p s ≤ (C^2+c^2*C)*s := by
    obtain ⟨r,hr,he⟩ := hslope s hs
    have hr' := (half_pos hs).trans hr.1
    have hU : 2*p.U s ≤ (C*s)^2 := by
      have hheight : 0 ≤ height p.U s := Real.sqrt_nonneg _
      have hsq : (height p.U s)^2 = 2*p.U s := Real.sq_sqrt (by linarith [(p.bound s hs).1])
      nlinarith [sq_le_sq' (by nlinarith [hheight,mul_nonneg hC.le hs.le]) (hh s hs)]
    have hZr : speedSlope p r ≤ C^2*s := by
      rw [he, div_le_iff₀ (half_pos hs)]
      nlinarith [(p.bound (s/2) (half_pos hs)).1]
    unfold speedSlope at hZr ⊢
    nlinarith [hF hr' hs hr.2.le,mul_nonneg (sq_nonneg c) (show 0 ≤ height p.U r from Real.sqrt_nonneg _),
      mul_nonneg (sq_nonneg c) (sub_nonneg.mpr (hh s hs))]
  have far s (hs : 0 < s) : speedSlope p s ≤ 2/s+c^2*(1-height p.U (s/2)) := by
    obtain ⟨r,hr,he⟩ := hslope s hs
    have hr' := (half_pos hs).trans hr.1
    have hZr : speedSlope p r ≤ 2/s := by
      rw [he,div_le_div_iff₀ (half_pos hs) hs]
      have hh : p.U s-p.U (s/2) ≤ 1 := by linarith [(p.bound s hs).2,(p.bound (s/2) (half_pos hs)).1]
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) hs.le]
    unfold speedSlope at hZr ⊢
    have h1 := hN (half_pos hs) hr' hr.1.le
    nlinarith [hF hr' hs hr.2.le,mul_nonneg (sq_nonneg c) (sub_nonneg.mpr h1),
      mul_nonneg (sq_nonneg c) (sub_nonneg.mpr (height_lt p hs).le)]
  have hright : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  constructor
  · have ht : Tendsto (fun s : ℝ => (C^2+c^2*C)*s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have hi : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := continuous_id.continuousWithinAt
      simpa using hi.const_mul (C^2+c^2*C)
    exact tendsto_const_nhds.squeeze' ht (hright.mono fun t ht => hpos t ht)
      (hright.mono fun t ht => near t ht)
  · have ht : Tendsto (fun s : ℝ => 2/s+c^2*(1-height p.U (s/2))) atTop (𝓝 0) := by
      have hn := (height_infty p hc hδ ha).comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))
      have hZ : Tendsto (fun s : ℝ => 2/s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      simpa using hZ.add ((tendsto_const_nhds (x := (1:ℝ))).sub hn |>.const_mul (c^2))
    exact tendsto_const_nhds.squeeze' ht ((eventually_gt_atTop (0:ℝ)).mono fun s hs => hpos s hs)
      ((eventually_gt_atTop (0:ℝ)).mono fun s hs => far s hs)

end OMA.WaveSpeedProof

namespace OMA.WaveSpeedProof

open Set Filter
open scoped Topology

structure Coordinates where
  mass : ℝ → ℝ
  time : ℝ → ℝ
  pos : ∀ y, 0 < mass y
  mass_time : ∀ s, 0 < s → mass (time s) = s
  time_mass : ∀ y, time (mass y) = y
  antiMass : StrictAnti mass
  antiTime : StrictAntiOn time (Ioi 0)

noncomputable def ofMass (S : ℝ → ℝ) (hpos : ∀ y, 0 < S y) (hm : StrictAnti S)
    (hs : ∀ s, 0 < s → ∃ y, S y = s) : Coordinates := by
  let Y := Function.invFun S
  have hSY s (hs' : 0 < s) : S (Y s) = s := Function.invFun_eq (hs s hs')
  refine ⟨S,Y,hpos,hSY,Function.leftInverse_invFun hm.injective,hm,?_⟩
  intro u hu v hv huv
  by_contra! hy
  have h := hm.antitone hy
  rw [hSY u hu,hSY v hv] at h
  exact huv.not_ge h

noncomputable def ofTime (Y : ℝ → ℝ) (hm : StrictAntiOn Y (Ioi 0))
    (hs : ∀ y, ∃ s, 0 < s ∧ Y s = y) : Coordinates := by
  let S := Function.invFunOn Y (Ioi 0)
  have hY : SurjOn Y (Ioi 0) univ := fun y _ => hs y
  have hS y : 0 < S y := hY.mapsTo_invFunOn (mem_univ y)
  have hYS y : Y (S y) = y := hY.rightInvOn_invFunOn (mem_univ y)
  refine ⟨S,Y,hS,fun _ h => hm.injOn.leftInvOn_invFunOn h,hYS,?_,hm⟩
  intro x y hxy
  by_contra! hh
  have h := hm.antitoneOn (hS x) (hS y) hh
  rw [hYS,hYS] at h
  exact hxy.not_ge h

theorem Coordinates.mass_cont (p : Coordinates) : Continuous p.mass := by
  apply continuous_iff_continuousAt.mpr
  intro y
  apply tendsto_order.mpr
  constructor
  · intro b hb
    by_cases hb' : 0 < b
    · have h : y < p.time b := by
        by_contra! hh
        have he := p.antiMass.antitone hh
        rw [p.mass_time b hb'] at he
        linarith
      filter_upwards [eventually_lt_nhds h] with u hu
      simpa only [p.mass_time b hb'] using p.antiMass hu
    · exact Eventually.of_forall (fun t => lt_of_le_of_lt (le_of_not_gt hb') (p.pos t))
  · intro b hb
    have hp := (p.pos y).trans hb
    have h : p.time b < y := by
      by_contra! hh
      have he := p.antiMass.antitone hh
      rw [p.mass_time b hp] at he
      linarith
    filter_upwards [eventually_gt_nhds h] with u hu
    simpa only [p.mass_time b hp] using p.antiMass hu

theorem Coordinates.time_cont {p : Coordinates} {s : ℝ} (hs : 0 < s) : ContinuousAt p.time s := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have h := p.antiMass hb
    rw [p.mass_time s hs] at h
    filter_upwards [eventually_lt_nhds h,eventually_gt_nhds hs] with u hu hu0
    simpa only [p.time_mass] using p.antiTime hu0 (p.pos b) hu
  · intro b hb
    have h := p.antiMass hb
    rw [p.mass_time s hs] at h
    filter_upwards [eventually_gt_nhds h] with u hu
    simpa only [p.time_mass] using p.antiTime (p.pos b) ((p.pos b).trans hu) hu

theorem Coordinates.mass_front (p : Coordinates) : Tendsto p.mass atTop (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_order.mpr ⟨fun b hb => Eventually.of_forall (fun t => hb.trans (p.pos t)),?_⟩,Eventually.of_forall p.pos⟩
  intro b hb
  filter_upwards [eventually_gt_atTop (p.time b)] with y hy
  simpa only [p.mass_time b hb] using p.antiMass hy

theorem Coordinates.mass_back (p : Coordinates) : Tendsto p.mass atBot atTop := by
  apply tendsto_atTop.mpr
  intro b
  have hp : 0 < max b 1 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  filter_upwards [eventually_le_atBot (p.time (max b 1))] with t ht
  exact (le_max_left _ _).trans (by simpa only [p.mass_time _ hp] using p.antiMass.antitone ht)

theorem Coordinates.time_zero (p : Coordinates) : Tendsto p.time (𝓝[>] (0:ℝ)) atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (p.pos b)).filter_mono nhdsWithin_le_nhds] with t ht ht'
  simpa only [p.time_mass] using (p.antiTime ht (p.pos b) ht').le

theorem Coordinates.time_infty (p : Coordinates) : Tendsto p.time atTop atBot := by
  apply tendsto_atBot.mpr
  intro b
  filter_upwards [eventually_ge_atTop (p.mass b)] with s hs
  simpa only [p.time_mass] using p.antiTime.antitoneOn (p.pos b) ((p.pos b).trans_le hs) hs

theorem Coordinates.time_deriv {p : Coordinates} {s d : ℝ} (hs : 0 < s)
    (hd : HasDerivAt p.mass d (p.time s)) (hne : d ≠ 0) : HasDerivAt p.time d⁻¹ s :=
  hd.of_local_left_inverse (p.time_cont hs) hne ((eventually_gt_nhds hs).mono fun t ht => p.mass_time t ht)

theorem Coordinates.mass_deriv {p : Coordinates} {y d : ℝ}
    (hd : HasDerivAt p.time d (p.mass y)) (hne : d ≠ 0) : HasDerivAt p.mass d⁻¹ y :=
  hd.of_local_left_inverse p.mass_cont.continuousAt hne (Eventually.of_forall p.time_mass)

end OMA.WaveSpeedProof

namespace OMA.WaveSpeedProof

open MeasureTheory Set Filter
open scoped Topology Interval

theorem decreases_on {f : ℝ → ℝ} (hd : ∀ t, 0 < t → ∃ z, HasDerivAt f z t ∧ z ≤ 0) :
    AntitoneOn f (Ioi 0) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with h|h
  · rw [h]
  obtain ⟨t,ht,H⟩ := exists_hasDerivAt_eq_slope f (fun t => deriv f t) h
    (fun r (hr : r ∈ Icc x y) => (hd r (lt_of_lt_of_le hx hr.1)).choose_spec.1.continuousAt.continuousWithinAt)
    (fun r (hr : r ∈ Ioo x y) => (hd r (lt_trans hx hr.1)).choose_spec.1.differentiableAt.hasDerivAt)
  obtain ⟨z,hz,hz'⟩ := hd t (lt_trans hx ht.1)
  rw [hz.deriv] at H
  have he := (div_le_iff₀ (sub_pos.mpr h)).mp (H.symm.trans_le hz')
  linarith

noncomputable def physClock {c a} (p : SmoothMass c a) (s : ℝ) := -c*∫ t in 1..s, (height p.U t)⁻¹

theorem phys_deriv {c a} (p : SmoothMass c a) (hc : 0 < c) (ha : ∀ t, 0 < t → 0 < a t)
    {s : ℝ} (hs : 0 < s) : HasDerivAt (physClock p) (-c / height p.U s) s := by
  have hn t (ht : 0 < t) : 0 < height p.U t := Real.sqrt_pos.mpr (by linarith [mass_pos p hc ha ht])
  have hcont t (ht : 0 < t) : ContinuousAt (fun t => (height p.U t)⁻¹) t :=
    (height_deriv p hc ha ht).continuousAt.inv₀ (hn t ht).ne'
  have hmeas : Measurable (fun t => (height p.U t)⁻¹) :=
    (Real.continuous_sqrt.measurable.comp (measurable_const.mul p.measurableU)).inv
  have hint : IntervalIntegrable (fun t => (height p.U t)⁻¹) volume 1 s :=
    (show ContinuousOn _ (uIcc 1 s) from fun t ht => (hcont t (ordConnected_Ioi.uIcc_subset
      (by norm_num : (1:ℝ) ∈ Ioi 0) hs ht)).continuousWithinAt).intervalIntegrable
  change HasDerivAt (fun t => -c*∫ u in 1..t, (height p.U u)⁻¹) _ s
  simpa only [div_eq_mul_inv] using
    (intervalIntegral.integral_hasDerivAt_right hint hmeas.stronglyMeasurable.stronglyMeasurableAtFilter (hcont s hs)).const_mul (-c)

theorem phys_chart {c a} (p : SmoothMass c a) (hc : 0 < c) (ha : ∀ t, 0 < t → 0 < a t) :
    ∃ ch : Coordinates, ch.time = physClock p := by
  have hN s (hs : 0 < s) : 0 < height p.U s := Real.sqrt_pos.mpr (by linarith [mass_pos p hc ha hs])
  have hanti : StrictAntiOn (physClock p) (Ioi 0) := by
    intro x hx y hy hxy
    obtain ⟨t,ht,H⟩ := exists_hasDerivAt_eq_slope _ _ hxy
      (fun t (ht : t ∈ Icc x y) => (phys_deriv p hc ha (lt_of_lt_of_le hx ht.1)).continuousAt.continuousWithinAt)
      (fun t (ht : t ∈ Ioo x y) => phys_deriv p hc ha (lt_trans hx ht.1))
    have hh : -c/height p.U t < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hc) (hN t (lt_trans hx ht.1))
    rw [H] at hh
    exact sub_neg.mp (neg_of_div_neg_left hh (sub_nonneg.mpr hxy.le))
  have htime : ∀ y, ∃ s, 0 < s ∧ physClock p s = y := by
    obtain ⟨C,hC,hh⟩ := p.small
    have hz : physClock p 1 = 0 := by simp [physClock]
    have hhi : AntitoneOn (fun t => physClock p t + c*t) (Ioi 0) := by
      apply decreases_on
      intro t ht
      refine ⟨_,(phys_deriv p hc ha ht).add ((hasDerivAt_id t).const_mul c),?_⟩
      have h1 := height_lt p ht
      have h2 : c*height p.U t ≤ c := by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr h1.le)]
      have h3 : c ≤ c/height p.U t := (le_div_iff₀ (hN t ht)).mpr h2
      rw [neg_div]
      linarith
    have hlo : AntitoneOn (fun t => physClock p t + (c/C)*Real.log t) (Ioi 0) := by
      apply decreases_on
      intro t ht
      refine ⟨_,(phys_deriv p hc ha ht).add ((Real.hasDerivAt_log ht.ne').const_mul (c/C)),?_⟩
      have h2 : c/(C*t) ≤ c/height p.U t := div_le_div_of_nonneg_left hc.le (hN t ht) (hh t ht)
      rw [div_mul_eq_div_div,div_eq_mul_inv (c/C) t] at h2
      rw [neg_div]
      linarith
    intro y
    let s := Real.exp (-(C/c)*(|y|+1))
    let t := 1+(|y|+1)/c
    have hs : 0 < s := Real.exp_pos _
    have hs' : s ≤ 1 := Real.exp_le_one_iff.mpr (by have hh : 0 < C/c := div_pos hC hc; nlinarith [mul_nonneg hh.le (abs_nonneg y)])
    have ht : 1 ≤ t := le_add_of_nonneg_right (div_nonneg (by positivity) hc.le)
    have hst : s ≤ t := hs'.trans ht
    have h1 := hhi (by norm_num : (1:ℝ) ∈ Ioi 0) (show (0:ℝ) < t from zero_lt_one.trans_le ht) ht
    have h2 := hlo hs (by norm_num : (1:ℝ) ∈ Ioi 0) hs'
    change physClock p t + c*t ≤ physClock p 1+c*1 at h1
    change physClock p 1+c/C*Real.log 1 ≤ physClock p s+c/C*Real.log s at h2
    rw [hz,Real.log_one,show Real.log s = -(C/c)*(|y|+1) by exact Real.log_exp _] at h2
    rw [hz] at h1
    have he : c/C * (-(C/c)*(|y|+1)) = -(|y|+1) := by field_simp <;> ring
    have he' : c*t = c+(|y|+1) := by dsimp [t]; field_simp <;> ring
    rw [he] at h2
    rw [he'] at h1
    have hcont : ContinuousOn (physClock p) (Icc s t) :=
      fun r hr => (phys_deriv p hc ha (hs.trans_le hr.1)).continuousAt.continuousWithinAt
    obtain ⟨r,hr,hy⟩ := intermediate_value_Icc' hst hcont (show y ∈ Icc (physClock p t) (physClock p s) from
      ⟨by linarith [neg_abs_le y],by linarith [le_abs_self y]⟩)
    exact ⟨r,hs.trans_le hr.1,hy⟩
  exact ⟨ofTime _ hanti htime,rfl⟩

end OMA.WaveSpeedProof

namespace OMA.WaveSpeedProof

open Set Filter OMA.S_arxiv_2107_11106
open scoped Topology

theorem coef_range {κ d : ℝ} (hd : d ∈ Ico (0:ℝ) 1) (s : ℝ) :
    coef κ d s ∈ Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (sub_nonneg.mpr hd.2.le) (den_pos hd _ s).le,(div_le_iff₀ (den_pos hd _ s)).mpr ?_⟩
  unfold oddsDen
  linarith [mul_nonneg hd.1 (Real.exp_pos (-κ*s)).le]

theorem coef_strict {κ d s : ℝ} (hd : d ∈ Ico (0:ℝ) 1) (hk : 0 < κ) (hs : 0 < s) (hd' : 0 < d) :
    1-d < coef κ d s ∧ coef κ d s < 1 := by
  have he : Real.exp (-κ*s) < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hk) hs)
  have h1 : oddsDen κ d s < 1 := by unfold oddsDen; nlinarith [mul_pos hd' (sub_pos.mpr he)]
  have h2 : 1-d < oddsDen κ d s := by unfold oddsDen; linarith [mul_pos hd' (Real.exp_pos (-κ*s))]
  exact ⟨(lt_div_iff₀ (den_pos hd _ s)).mpr (by nlinarith [mul_pos (sub_pos.mpr hd.2) (sub_pos.mpr h1)]),
    (div_lt_iff₀ (den_pos hd _ s)).mpr (by simpa using h2)⟩

theorem coef_zero (κ : ℝ) (d : ℝ) : coef κ d 0 = 1-d := by simp [coef,oddsDen]
theorem coef_infty {κ d : ℝ} (hk : 0 < κ) (hd : d ∈ Ico (0:ℝ) 1) : Tendsto (coef κ d) atTop (𝓝 1) := by
  have ht : Tendsto (fun s : ℝ => -κ*s) atTop atBot := (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hk)).2 tendsto_id
  have he := Real.tendsto_exp_atBot.comp ht
  have hD : Tendsto (oddsDen κ d) atTop (𝓝 (1-d)) := by
    change Tendsto (fun s : ℝ => 1-d+d*Real.exp (-κ*s)) atTop (𝓝 (1-d))
    simpa [Function.comp_def] using (tendsto_const_nhds (x := 1-d)).add (he.const_mul d)
  change Tendsto (fun s => (1-d)/oddsDen κ d s) atTop (𝓝 1)
  simpa [Pi.div_def,(sub_pos.mpr hd.2).ne'] using (tendsto_const_nhds (x := 1-d)).div hD (sub_pos.mpr hd.2).ne'

theorem upper_to_wave {c κ d : ℝ} (hc : 0 < c) (hk : 0 < κ) (hd : d ∈ Ico (0:ℝ) 1)
    (up : Upper c (coef κ d)) : c ∈ waveSpeeds κ d := by
  let a := coef κ d
  have ha t (ht : 0 < t) : 1-d ≤ a t := (coef_bounds hd hk.le ht.le).1
  have hδ := sub_pos.mpr hd.2
  have ha' := fun s hs => hδ.trans_le (ha s hs)
  obtain ⟨p⟩ := smooth_mass (coef_cont hd κ) (coef_range hd) up
  obtain ⟨ch,hch⟩ := phys_chart p hc ha'
  let n y := height p.U (ch.mass y)
  let v y := -speedSlope p (ch.mass y)/c
  let m y := 1-a (ch.mass y)
  have hn y : 0 < n y := Real.sqrt_pos.mpr (by linarith [mass_pos p hc ha' (ch.pos y)])
  have ds y : HasDerivAt ch.mass (-n y/c) y := by
    have ht := phys_deriv p hc ha' (ch.pos y)
    rw [← hch] at ht
    have he := ch.mass_deriv ht (div_ne_zero (neg_ne_zero.mpr hc.ne') (hn y).ne')
    convert! he using 1
    simp [n,div_neg,neg_div]
  have dZ s (hs : 0 < s) : HasDerivAt (speedSlope p) (-c^2*a s*(1-height p.U s)+c^2*(speedSlope p s/height p.U s)) s :=
    (p.dF s hs).add ((height_deriv p hc ha' hs).const_mul _)
  refine ⟨hc,n,v,m,fun y => ?_,fun y => ?_,?_,?_⟩
  · constructor
    · convert! (height_deriv p hc ha' (ch.pos y)).comp y (ds y) using 1
      unfold v n
      have h0 : height p.U (ch.mass y) ≠ 0 := (hn y).ne'
      field_simp [h0,hc.ne'] <;> ring
    · constructor
      · have H := (((dZ _ (ch.pos y)).comp y (ds y)).neg).div_const c
        convert! H using 1
        unfold v m n
        have h0 : height p.U (ch.mass y) ≠ 0 := (hn y).ne'
        field_simp [h0,hc.ne']
        ring
      · have H := ((coef_deriv hd κ (ch.mass y)).comp y (ds y)).const_sub 1
        convert! H using 1
        unfold m a
        ring
  · refine ⟨hn y,height_lt p (ch.pos y),div_neg_of_neg_of_pos (neg_lt_zero.mpr (slope_pos p hc hδ ha (ch.pos y))) hc,?_⟩
    rcases hd.1.eq_or_lt with h | h
    · left
      exact ⟨h.symm,by simp [m,a,h.symm,coef,oddsDen]⟩
    · right
      obtain ⟨h1,h2⟩ := coef_strict hd hk (ch.pos y) h
      unfold m a
      exact ⟨sub_pos.mpr h2,by linarith⟩
  · have hh1 := (height_infty p hc hδ ha).comp ch.mass_back
    have hh2 := (((slope_endpoints p hc hδ ha).2.comp ch.mass_back).neg).div_const c
    have hh3 := (tendsto_const_nhds (x := (1:ℝ))).sub ((coef_infty hk hd).comp ch.mass_back)
    simpa [n,v,m,a,Function.comp_def,Pi.neg_def,Pi.div_def] using hh1.prodMk_nhds (hh2.prodMk_nhds hh3)
  · have hh1 := (height_at_zero p).comp ch.mass_front
    have hh2 := (((slope_endpoints p hc hδ ha).1.comp ch.mass_front).neg).div_const c
    have ha0 : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 (a 0)) := (coef_cont hd κ).continuousWithinAt
    have hh3 := (tendsto_const_nhds (x := (1:ℝ))).sub (Filter.Tendsto.comp ha0 ch.mass_front)
    simpa [n,v,m,a,Function.comp_def,Pi.neg_def,Pi.div_def,coef_zero] using hh1.prodMk_nhds (hh2.prodMk_nhds hh3)

theorem speeds_nonempty {κ d : ℝ} (hk : 0 < κ) (hd : d ∈ Ico (0:ℝ) 1) : (waveSpeeds κ d).Nonempty :=
  ⟨3,upper_to_wave (by norm_num) hk hd (trialUpper _ (fun t _ => (coef_range hd t).2))⟩

end OMA.WaveSpeedProof

namespace OMA.WaveSpeedProof

open MeasureTheory Set Filter OMA.S_arxiv_2107_11106
open scoped Topology Interval

structure OldWave (κ d c : ℝ) where
  n : ℝ → ℝ
  p : ℝ → ℝ
  m : ℝ → ℝ
  dc : 0 < c
  dn : ∀ y, HasDerivAt n (p y) y
  dp : ∀ y, HasDerivAt p (-c*p y-(1-n y)*n y*(1-m y)) y
  dm : ∀ y, HasDerivAt m (κ/c*m y*(1-m y)*n y) y
  positive : ∀ y, 0 < n y
  small : ∀ y, n y < 1
  falling : ∀ y, p y < 0
  mf : ∀ y, m y ≤ d
  nEnd : Tendsto n atTop (𝓝 0)
  pEnd : Tendsto p atTop (𝓝 0)
  mEnd : Tendsto m atTop (𝓝 d)

theorem old_of_speed {c κ d : ℝ} (h : c ∈ waveSpeeds κ d) : Nonempty (OldWave κ d c) := by
  obtain ⟨hc,n,p,m,hd,hb,_,hf⟩ := h
  refine ⟨⟨n,p,m,hc,fun y => (hd y).1,fun y => (hd y).2.1,fun y => (hd y).2.2,
    fun y => (hb y).1,fun y => (hb y).2.1,fun y => (hb y).2.2.1,?_,hf.fst_nhds,hf.snd_nhds.fst_nhds,hf.snd_nhds.snd_nhds⟩⟩
  intro y
  rcases (hb y).2.2.2 with ⟨h1,h2⟩ | h
  · rw [h1,h2]
  · exact h.2.le

theorem old_chart {c κ d : ℝ} (w : OldWave κ d c) (hd : d < 1) :
    ∃ ch : Coordinates, ∀ y, HasDerivAt ch.mass (-w.n y/c) y := by
  let A := fun y : ℝ => ∫ t in 0..y, w.n t/c
  have hn : StrictAnti w.n := strictAnti_of_hasDerivAt_neg w.dn w.falling
  have hncont : Continuous (fun y => w.n y/c) := (continuous_iff_continuousAt.mpr (fun y => (w.dn y).continuousAt)).div_const c
  have dA y : HasDerivAt A (w.n y/c) y := intervalIntegral.integral_hasDerivAt_right
    (hncont.intervalIntegrable 0 y) hncont.stronglyMeasurable.stronglyMeasurableAtFilter hncont.continuousAt
  have hA : StrictMono A := strictMono_of_hasDerivAt_pos dA (fun y => div_pos (w.positive y) w.dc)
  let J := fun y => w.p y+c*w.n y
  have dJ y : HasDerivAt J (-(1-w.n y)*w.n y*(1-w.m y)) y := by
    convert! (w.dp y).add ((w.dn y).const_mul c) using 1 <;> ring
  have hJ : Antitone J := (strictAnti_of_hasDerivAt_neg dJ (fun y => by
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr (w.small y))) (w.positive y))
      (sub_pos.mpr ((w.mf y).trans_lt hd)))).antitone
  have hJend : Tendsto J atTop (𝓝 0) := by simpa [J] using w.pEnd.add (w.nEnd.const_mul c)
  let K := c*((1-w.n 0)*(1-d))
  have hK : 0 < K := mul_pos w.dc (mul_pos (sub_pos.mpr (w.small 0)) (sub_pos.mpr hd))
  have hdown : AntitoneOn (fun y => J y+K*A y) (Ioi 0) := by
    apply decreases_on
    intro y hy
    refine ⟨_,(dJ y).add ((dA y).const_mul K),?_⟩
    have hprod := mul_le_mul (sub_le_sub_left (hn.antitone hy.le) 1) (sub_le_sub_left (w.mf y) 1)
      (sub_nonneg.mpr hd.le) (sub_nonneg.mpr (w.small y).le)
    have he : K*(w.n y/c) = ((1-w.n 0)*(1-d))*w.n y := by dsimp [K]; field_simp [w.dc.ne'] <;> ring
    rw [he]
    nlinarith [mul_nonneg (sub_nonneg.mpr hprod) (w.positive y).le]
  have hb : BddAbove (range A) := by
    refine ⟨max (A 1) ((J 1+K*A 1)/K),?_⟩
    rintro z ⟨y,rfl⟩
    by_cases hy : y ≤ 1
    · exact (hA.monotone hy).trans (le_max_left _ _)
    · have hz : 1 ≤ y := le_of_lt (lt_of_not_ge hy)
      have h := hdown (show (0:ℝ) < 1 by norm_num) (zero_lt_one.trans_le hz) hz
      refine le_trans ((le_div_iff₀ hK).mpr ?_) (le_max_right _ _)
      change J y+K*A y ≤ J 1+K*A 1 at h
      linarith [hJ.le_of_tendsto hJend y]
  let L := ⨆ y, A y
  have hL : Tendsto A atTop (𝓝 L) := tendsto_atTop_ciSup hA.monotone hb
  let S := fun y => L-A y
  have dS y : HasDerivAt S (-w.n y/c) y := by simpa [S,neg_div] using (dA y).const_sub L
  have hS : StrictAnti S := strictAnti_of_hasDerivAt_neg dS (fun y => div_neg_of_neg_of_pos (neg_lt_zero.mpr (w.positive y)) w.dc)
  have pos y : 0 < S y := sub_pos.mpr ((hA (lt_add_one y)).trans_le (le_ciSup hb (y+1)))
  have hzero : Tendsto S atTop (𝓝 0) := by simpa [S] using (tendsto_const_nhds (x := L)).sub hL
  have surj s (hs : 0 < s) : ∃ y, S y = s := by
    have he : ∃ x, s < S x := by
      by_contra! H
      have hh := ray_lower (f := fun t => A (-t)) (b := 0) (C := -(w.n 0/c)) (B := L-s)
        (fun t _ => by have h := H (-t); change L-A (-t) ≤ s at h; linarith)
        (fun t ht => by
          refine ⟨_,(dA (-t)).comp t (hasDerivAt_id t).neg,?_⟩
          have hh := div_le_div_of_nonneg_right (hn.antitone (neg_nonpos.mpr ht)) w.dc.le
          simpa only [mul_neg_one,neg_le_neg_iff] using hh)
      exact (not_le_of_gt (neg_lt_zero.mpr (div_pos (w.positive 0) w.dc))) hh
    obtain ⟨x,hx⟩ := he
    obtain ⟨y,hy⟩ := (hzero.eventually_lt_const hs).exists
    have hxy : x < y := by
      by_contra! hh
      exact (hy.trans hx).not_ge (hS.antitone hh)
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc' hxy.le
      (fun t (_ : t ∈ Icc x y) => (dS t).continuousAt.continuousWithinAt) (show s ∈ Icc (S y) (S x) from ⟨hy.le,hx.le⟩)
    exact ⟨t,ht⟩
  exact ⟨ofMass S pos hS surj,dS⟩

end OMA.WaveSpeedProof

namespace OMA.WaveSpeedProof

open Set Filter OMA.S_arxiv_2107_11106
open scoped Topology

theorem logistic_identification {κ d : ℝ} {M : ℝ → ℝ} (hd : d ∈ Ico (0:ℝ) 1)
    (small : ∀ s, 0 < s → M s < 1) (front : Tendsto M (𝓝[>] (0:ℝ)) (𝓝 d))
    (diff : ∀ s, 0 < s → HasDerivAt M (-κ*M s*(1-M s)) s) {s : ℝ} (hs : 0 < s) :
    1-M s = coef κ d s := by
  let E := fun t : ℝ => Real.exp (κ*t)
  have dE t : HasDerivAt E (κ*E t) t := by
    simpa [E,mul_comm] using ((hasDerivAt_id t).const_mul κ).exp
  let G := fun t => M t/(1-M t)*E t
  have dG t (ht : 0 < t) : HasDerivAt G 0 t := by
    have h0 := (sub_pos.mpr (small t ht)).ne'
    have h := ((diff t ht).div ((diff t ht).const_sub 1) h0).mul (dE t)
    convert! h using 1 <;> simp only [Pi.div_apply] <;> field_simp [h0] <;> ring
  obtain ⟨b,hb⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun t (ht : t ∈ Ioi (0:ℝ)) => (dG t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (dG t ht).deriv)
  have he : Tendsto E (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have h : Tendsto E (𝓝[>] (0:ℝ)) (𝓝 (E 0)) := (dE 0).continuousAt.continuousWithinAt
    rwa [show E 0 = 1 by simp [E]] at h
  have hg : Tendsto G (𝓝[>] (0:ℝ)) (𝓝 (d/(1-d))) := by
    simpa [G] using (front.div (tendsto_const_nhds.sub front) (sub_pos.mpr hd.2).ne').mul he
  have hge : G =ᶠ[𝓝[>] (0:ℝ)] (fun _ => b) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hb t ht
  have hb' : d/(1-d) = b := tendsto_nhds_unique hg (tendsto_const_nhds.congr' hge.symm)
  have H := (hb s hs).trans hb'.symm
  change M s/(1-M s)*E s = d/(1-d) at H
  have hm := (sub_pos.mpr (small s hs)).ne'
  have hdd := (sub_pos.mpr hd.2).ne'
  field_simp [hm,hdd] at H
  apply (eq_div_iff (den_pos hd κ s).ne').mpr
  unfold oddsDen
  rw [neg_mul,Real.exp_neg]
  change (1-M s)*(1-d+d*(E s)⁻¹) = 1-d
  field_simp [(Real.exp_pos (κ*s)).ne',show E s ≠ 0 from (Real.exp_pos _).ne']
  nlinarith only [H]

theorem front_upper {f : ℝ → ℝ} (hanti : AntitoneOn f (Ioi 0))
    (hfront : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0)) {s : ℝ} (hs : 0 < s) : f s ≤ 0 := by
  apply ge_of_tendsto hfront
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hs).filter_mono nhdsWithin_le_nhds] with t ht ht'
  exact hanti ht hs ht'.le

theorem wave_to_upper {κ d c : ℝ} (hd : d ∈ Ico (0:ℝ) 1) (h : c ∈ waveSpeeds κ d) :
    Nonempty (Upper c (coef κ d)) := by
  obtain ⟨w⟩ := old_of_speed h
  obtain ⟨ch,dS⟩ := old_chart w hd.2
  let N := fun s => w.n (ch.time s)
  let M := fun s => w.m (ch.time s)
  let Z := fun s => -c*w.p (ch.time s)
  let F := fun s => Z s-c^2*N s
  have hn s : 0 < N s := w.positive _
  have hm s : M s < 1 := (w.mf _).trans_lt hd.2
  have dt s (hs : 0 < s) : HasDerivAt ch.time (-c/N s) s := by
    have H := ch.time_deriv hs (dS (ch.time s)) (div_ne_zero (neg_ne_zero.mpr (hn s).ne') w.dc.ne')
    convert! H using 1
    simp [N,div_neg,neg_div]
  have dN s (hs : 0 < s) : HasDerivAt N (Z s/N s) s := by
    convert! (w.dn (ch.time s)).comp s (dt s hs) using 1
    dsimp [Z]
    ring
  have dM s (hs : 0 < s) : HasDerivAt M (-κ*M s*(1-M s)) s := by
    have H := (w.dm (ch.time s)).comp s (dt s hs)
    convert! H using 1
    have hn0 : w.n (ch.time s) ≠ 0 := (hn s).ne'
    dsimp [M,N]
    field_simp [hn0,w.dc.ne'] <;> ring
  have hn0 : Tendsto N (𝓝[>] (0:ℝ)) (𝓝 0) := w.nEnd.comp ch.time_zero
  have hM0 : Tendsto M (𝓝[>] (0:ℝ)) (𝓝 d) := w.mEnd.comp ch.time_zero
  have Mcoef s (hs : 0 < s) := logistic_identification hd (fun t _ => hm t) hM0 dM hs
  have dF s (hs : 0 < s) : HasDerivAt F (-c^2*coef κ d s*(1-N s)) s := by
    have H := (((w.dp (ch.time s)).comp s (dt s hs)).const_mul (-c)).sub ((dN s hs).const_mul (c^2))
    convert! H using 1
    rw [← Mcoef s hs]
    have hn' : w.n (ch.time s) ≠ 0 := (hn s).ne'
    dsimp [M,N,Z]
    field_simp [hn'] <;> ring
  have Fzero : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [F,Z,Function.comp_def] using ((w.pEnd.comp ch.time_zero).const_mul (-c)).sub (hn0.const_mul (c^2))
  have Fdown : AntitoneOn F (Ioi 0) := decreases_on fun s hs => ⟨_,dF s hs,
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg c)) (coef_range hd s).1)
      (sub_nonneg.mpr (w.small _).le)⟩
  have dBound s (hs : 0 < s) : Z s/N s ≤ c^2 := by
    have H := front_upper Fdown Fzero hs
    change Z s-c^2*N s ≤ 0 at H
    exact (div_le_iff₀ (hn s)).mpr (by linarith)
  have linear : AntitoneOn (fun t => N t-c^2*t) (Ioi 0) := decreases_on (fun t ht =>
    ⟨_,(dN t ht).sub ((hasDerivAt_id t).const_mul (c^2)),by simpa using sub_nonpos.mpr (dBound t ht)⟩)
  have frontN : Tendsto (fun t => N t-c^2*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := continuous_id.continuousWithinAt
    simpa using hn0.sub (hi.const_mul (c^2))
  refine ⟨⟨N,F,fun s _ => hn s,fun _ _ => w.small _,?_,⟨c^2,sq_pos_of_pos w.dc,?_⟩,
    fun s hs => (dN s hs).continuousAt.continuousWithinAt,?_,fun s hs => ⟨_,dF s hs,le_rfl⟩⟩⟩
  · have hfall := (strictAnti_of_hasDerivAt_neg w.dn w.falling).antitone
    exact fun _ hu _ hv huv => hfall (ch.antiTime.antitoneOn hu hv huv)
  · intro s hs
    exact sub_nonpos.mp (front_upper linear frontN hs)
  · intro s hs
    convert! ((dN s hs).pow 2).div_const 2 using 1
    dsimp [F]
    field_simp [(hn s).ne'] <;> ring

theorem entire_statement :
    (∀ d ∈ Ico (0 : ℝ) 1, MonotoneOn (fun κ => minimalSpeed κ d) (Ioi 0)) ∧
    (∀ κ ∈ Ioi (0 : ℝ), AntitoneOn (minimalSpeed κ) (Ico 0 1)) := by
  have bounded k d : BddBelow (waveSpeeds k d) := ⟨0,fun _ h => h.1.le⟩
  constructor
  · intro d hd k hk l hl hkl
    apply csInf_le_csInf (bounded k d) (speeds_nonempty hl hd)
    intro c hc
    obtain ⟨p⟩ := wave_to_upper hd hc
    exact upper_to_wave hc.1 hk hd (p.lowerCoef fun _ hs => coef_mono_rate hd hkl hs.le)
  · intro k hk d hd e he hde
    apply csInf_le_csInf (bounded k e) (speeds_nonempty hk hd)
    intro c hc
    obtain ⟨p⟩ := wave_to_upper hd hc
    exact upper_to_wave hc.1 hk he (p.lowerCoef fun s _ => coef_anti_density hd he hde k s)

end OMA.WaveSpeedProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_11106.main := by
  exact OMA.WaveSpeedProof.entire_statement
