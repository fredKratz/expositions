/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Marcus Buffett (upstream commit 097ed6f46ee5db6d9122c398d9f659f6dff94b1c).
Proof from @bufoproover (PR #196944, commit 5fb36c652214cc80a0743f437a601ca52ddb0055).
Source: https://github.com/bufoproover/open-math-agents/blob/5fb36c652214cc80a0743f437a601ca52ddb0055/proofs/arxiv-2302.01446.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_arxiv_2302_01446

open Set Filter MeasureTheory Topology OMA.S_arxiv_2302_01446

namespace OMA

noncomputable def d (x : Space) : Space := ![x 0, 1000*x 1, 1000000*x 2]
noncomputable def di (x : Space) : Space := ![x 0, x 1/1000, x 2/1000000]
noncomputable def u : Space := ![1/500, 1, 2]
noncomputable def w (x : Space) : ℝ := x 0/500 - x 1 + 2*x 2
noncomputable def mat (t : ℝ) (x : Space) : Space := d x + (t*w x) • u
noncomputable def denom (t : ℝ) : ℝ := 1-(31/31250:ℝ)*t
noncomputable def inv (t : ℝ) (x : Space) : Space := di x - (t/denom t*w (di x)) • di u

lemma sq_nonneg' (x : Space) : 0 ≤ squareNorm x := by unfold squareNorm; positivity
lemma sq_vec (a b c : ℝ) : squareNorm (![a,b,c] : Space) = a^2+b^2+c^2 := rfl

noncomputable def dot (a x : Space) : ℝ := a 0*x 0+a 1*x 1+a 2*x 2

lemma row_bound (a x : Space) : (dot a x)^2 ≤ squareNorm a * squareNorm x := by
  unfold squareNorm dot
  nlinarith only [sq_nonneg (a 0*x 1-a 1*x 0), sq_nonneg (a 0*x 2-a 2*x 0), sq_nonneg (a 1*x 2-a 2*x 1)]

noncomputable def mf (m : Fin 3 → Space) (x : Space) : Space := fun i => dot (m i) x
noncomputable def frob (m : Fin 3 → Space) : ℝ := squareNorm (m 0) + squareNorm (m 1) + squareNorm (m 2)
lemma frob_vec (a b c : Space) : frob ![a,b,c] = squareNorm a + squareNorm b + squareNorm c := rfl

lemma frob_bound (m : Fin 3 → Space) (x : Space) :
    squareNorm (mf m x) ≤ frob m * squareNorm x := by
  unfold frob
  change (dot (m 0) x)^2 + (dot (m 1) x)^2 + (dot (m 2) x)^2 ≤ _
  rw [add_mul, add_mul]
  exact add_le_add (add_le_add (row_bound _ _) (row_bound _ _)) (row_bound _ _)

noncomputable def mr (t : ℝ) : Fin 3 → Space :=
  ![![1+t/250000,-t/500,t/250], ![t/500,1000-t,2*t], ![t/250,-2*t,1000000+4*t]]
noncomputable def jr (c : ℝ) : Fin 3 → Space :=
  ![![1-c/250000,c/500000,-c/250000000], ![-c/500000,1/1000+c/1000000,-c/500000000],
    ![-c/250000000,c/500000000,1/1000000-c/250000000000]]

lemma mat_rows (t : ℝ) (x : Space) : mat t x = mf (mr t) x := by
  ext i
  fin_cases i <;> simp [mat,d,u,w,mf,dot,mr,Pi.add_apply,smul_eq_mul] <;> ring

lemma inv_rows (t : ℝ) (x : Space) : inv t x = mf (jr (t/denom t)) x := by
  generalize hc : t / denom t = c
  ext i
  fin_cases i <;> simp [inv,hc,di,u,w,mf,dot,jr,Pi.sub_apply,smul_eq_mul] <;> ring

lemma mat_bound {t a : ℝ} (h : frob (mr t) ≤ a) (x : Space) : squareNorm (mat t x) ≤ a * squareNorm x := by
  rw [mat_rows]
  exact (frob_bound _ _).trans (mul_le_mul_of_nonneg_right h (sq_nonneg' x))

lemma inv_bound {t b : ℝ} (h : frob (jr (t/denom t)) ≤ b) (x : Space) : squareNorm (inv t x) ≤ b * squareNorm x := by
  rw [inv_rows]
  exact (frob_bound _ _).trans (mul_le_mul_of_nonneg_right h (sq_nonneg' x))

lemma endpoint_bounds :
    (frob (mr 1000) ≤ (1010000:ℝ)^2 ∧ frob (jr (1000/denom 1000)) ≤ (13/20:ℝ)^2) ∧
    (frob (mr (-125000)) ≤ (630000:ℝ)^2 ∧ frob (jr (-125000/denom (-125000))) ≤ (101/100:ℝ)^2) := by
  simp only [mr,jr,frob_vec,sq_vec,denom]
  norm_num

lemma diag_right (x : Space) : d (di x) = x := by
  ext i
  fin_cases i <;> simp [d,di] <;> ring

lemma inv_left (t : ℝ) (ht : denom t ≠ 0) (x : Space) : inv t (mat t x) = x := by
  have h : (t/denom t)*denom t = t := div_mul_cancel₀ t ht
  generalize hc : t / denom t = c
  rw [hc] at h
  have he : c * (1-(31/31250:ℝ)*t) * w x = t * w x := congrArg (· * w x) h
  simp only [w] at he
  ext i
  fin_cases i <;> simp [inv,hc,mat,di,d,u,w,Pi.add_apply,Pi.sub_apply,smul_eq_mul] <;>
    linarith only [he]

lemma norm_sq_compare (x : Space) : ‖x‖^2 ≤ squareNorm x ∧ squareNorm x ≤ 3*‖x‖^2 := by
  have h (i : Fin 3) : (x i)^2 ≤ ‖x‖^2 := by
    rw [← sq_abs (x i), ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).1 le_rfl i) 2
  constructor
  · have hh : ‖x‖ ≤ Real.sqrt (squareNorm x) := by
      apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
      intro i
      rw [Real.norm_eq_abs]
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [sq_abs, Real.sq_sqrt (sq_nonneg' x)]
      have h0 : (x 0)^2 ≤ squareNorm x := by unfold squareNorm; linarith only [sq_nonneg (x 1), sq_nonneg (x 2)]
      have h1 : (x 1)^2 ≤ squareNorm x := by unfold squareNorm; linarith only [sq_nonneg (x 0), sq_nonneg (x 2)]
      have h2 : (x 2)^2 ≤ squareNorm x := by unfold squareNorm; linarith only [sq_nonneg (x 0), sq_nonneg (x 1)]
      fin_cases i <;> first | exact h0 | exact h1 | exact h2
    simpa [Real.sq_sqrt (sq_nonneg' x)] using pow_le_pow_left₀ (norm_nonneg _) hh 2
  · unfold squareNorm
    linarith only [h 0,h 1,h 2]

lemma dist_from_sq {x y v z : Space} {a : ℝ} (ha : 0 ≤ a)
    (h : squareNorm (x-y) ≤ a*squareNorm (v-z)) : dist x y ≤ Real.sqrt (3*a)*dist v z := by
  rw [dist_eq_norm,dist_eq_norm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 3*a)]
  calc
    _ ≤ squareNorm (x-y) := (norm_sq_compare _).1
    _ ≤ a*squareNorm (v-z) := h
    _ ≤ a*(3*‖v-z‖^2) := mul_le_mul_of_nonneg_left (norm_sq_compare _).2 ha
    _ = _ := by ring

lemma denom_pos {t : ℝ} (ht : t ∈ Icc (-125000 : ℝ) 1000) : 0 < denom t := by
  have h : t ≤ 1000 := ht.2
  unfold denom
  linarith

lemma uniform_bounds : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    ∀ t ∈ Icc (-125000 : ℝ) 1000, frob (mr t) ≤ a ∧ frob (jr (t/denom t)) ≤ b := by
  have hm : Continuous (fun t => frob (mr t)) := by simp only [mr,frob_vec,sq_vec]; fun_prop
  have hj : Continuous (fun t => frob (jr t)) := by simp only [jr,frob_vec,sq_vec]; fun_prop
  have hd : Continuous denom := by unfold denom; fun_prop
  have hc : ContinuousOn (fun t => t/denom t) (Icc (-125000 : ℝ) 1000) :=
    continuous_id.continuousOn.div hd.continuousOn (fun _ ht => (denom_pos ht).ne')
  obtain ⟨a,ha⟩ := isCompact_Icc.bddAbove_image hm.continuousOn
  obtain ⟨b,hb⟩ := isCompact_Icc.bddAbove_image (hj.comp_continuousOn hc)
  refine ⟨max 0 a,max 0 b,le_max_left ..,le_max_left .., ?_⟩
  intro t ht
  exact ⟨(ha (mem_image_of_mem _ ht)).trans (le_max_right ..), (hb (mem_image_of_mem _ ht)).trans (le_max_right ..)⟩

noncomputable def tent (p q t : ℝ) : ℝ := min (p * Int.fract t) (q * (1 - Int.fract t))

lemma tent_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (t : ℝ) : 0 ≤ tent p q t := by
  unfold tent
  exact le_min (mul_nonneg hp (Int.fract_nonneg t)) (mul_nonneg hq (sub_nonneg.mpr (Int.fract_lt_one t).le))

lemma tent_le {p q : ℝ} (hp : 0 ≤ p) (t : ℝ) : tent p q t ≤ p := by
  exact (min_le_left ..).trans (mul_le_of_le_one_right hp (Int.fract_lt_one t).le)

lemma tent_slope {p q x y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hxy : x ≤ y) :
    -q * (y-x) ≤ tent p q y - tent p q x ∧ tent p q y - tent p q x ≤ p * (y-x) := by
  by_cases hf : ⌊x⌋ = ⌊y⌋
  · have hfr : Int.fract y - Int.fract x = y - x := by unfold Int.fract; rw [hf]; ring
    have hn := mul_nonneg hq (sub_nonneg.mpr hxy)
    have hp' := mul_nonneg hp (sub_nonneg.mpr hxy)
    have hfp := congrArg (p * ·) hfr
    have hfq := congrArg (q * ·) hfr
    constructor
    · rw [le_sub_iff_add_le, tent, tent, add_comm, ← min_add_add_right]
      apply min_le_min <;> linarith only [hfp, hfq, hn, hp']
    · rw [sub_le_iff_le_add', tent, tent, ← min_add_add_right]
      apply min_le_min <;> linarith only [hfp, hfq, hn, hp']
  · have hfl : ⌊x⌋ + 1 ≤ ⌊y⌋ := by have := Int.floor_mono hxy; omega
    have hf' : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast hfl
    have hx := Int.lt_floor_add_one x
    have hy := Int.floor_le y
    have h1 := tent_nonneg hp hq x
    have h2 := tent_nonneg hp hq y
    have h3 : tent p q y ≤ p * Int.fract y := min_le_left ..
    have h4 : tent p q x ≤ q * (1 - Int.fract x) := min_le_right ..
    unfold Int.fract at h3 h4
    constructor
    · have := mul_le_mul_of_nonneg_left (show 1-(x-(⌊x⌋:ℝ)) ≤ y-x by linarith) hq
      linarith
    · have := mul_le_mul_of_nonneg_left (show y-(⌊y⌋:ℝ) ≤ y-x by linarith) hp
      linarith

lemma slope_exists (p q a b : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ s ∈ Icc (-q) p, tent p q a - tent p q b = s * (a-b) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨hl,hu⟩ := tent_slope hp hq hab.le
    have hh : 0 < b-a := sub_pos.mpr hab
    refine ⟨(tent p q b - tent p q a)/(b-a), ⟨(le_div_iff₀ hh).mpr hl, (div_le_iff₀ hh).mpr hu⟩, ?_⟩
    field_simp
    ring
  · exact ⟨0, ⟨by linarith, hp⟩, by simp⟩
  · obtain ⟨hl,hu⟩ := tent_slope hp hq hba.le
    have hh : 0 < a-b := sub_pos.mpr hba
    refine ⟨(tent p q a - tent p q b)/(a-b), ⟨(le_div_iff₀ hh).mpr hl, (div_le_iff₀ hh).mpr hu⟩, ?_⟩
    field_simp

lemma tent_local {p q t : ℝ} (h₁ : t ≠ (⌊t⌋ : ℝ)) (h₂ : p * Int.fract t ≠ q * (1 - Int.fract t)) :
    ∃ a ∈ ({p, -q} : Set ℝ), ∀ᶠ u in 𝓝 t, tent p q u - tent p q t = a * (u-t) := by
  have ht : t ∈ Ioo (⌊t⌋ : ℝ) ((⌊t⌋ : ℝ)+1) := ⟨lt_of_le_of_ne (Int.floor_le t) (Ne.symm h₁), Int.lt_floor_add_one t⟩
  have hf : ∀ᶠ u in 𝓝 t, u ∈ Ioo (⌊t⌋ : ℝ) ((⌊t⌋ : ℝ)+1) := isOpen_Ioo.mem_nhds ht
  have hfr : ∀ u ∈ Ioo (⌊t⌋ : ℝ) ((⌊t⌋ : ℝ)+1), Int.fract u = u - (⌊t⌋ : ℝ) := by
    rintro u ⟨hu,hv⟩
    have he : ⌊u⌋ = ⌊t⌋ := Int.floor_eq_iff.mpr ⟨hu.le,hv⟩
    unfold Int.fract
    rw [he]
  have hleft : Continuous (fun u : ℝ => p * (u - (⌊t⌋ : ℝ))) := by fun_prop
  have hright : Continuous (fun u : ℝ => q * (1 - (u - (⌊t⌋ : ℝ)))) := by fun_prop
  rcases lt_or_gt_of_ne h₂ with h | h
  · have he := (isOpen_lt hleft hright).mem_nhds (show p * (t - _) < q * (1 - (t - _)) by simpa only [hfr t ht] using h)
    refine ⟨p, by simp, ?_⟩
    filter_upwards [hf, he] with u hu he
    change p * (u - _) < q * (1 - (u - _)) at he
    rw [tent, tent, min_eq_left h.le, hfr u hu, min_eq_left he.le, hfr t ht]
    ring
  · have he := (isOpen_lt hright hleft).mem_nhds (show q * (1 - (t - _)) < p * (t - _) by simpa only [hfr t ht] using h)
    refine ⟨-q, by simp, ?_⟩
    filter_upwards [hf, he] with u hu he
    change q * (1 - (u - _)) < p * (u - _) at he
    rw [tent, tent, min_eq_right h.le, hfr u hu, min_eq_right he.le, hfr t ht]
    ring

lemma ae_avoid (v : Space →L[ℝ] ℝ) (hv : v ≠ 0) (p : ℝ) : ∀ᵐ x : Space, v x ≠ p := by
  rw [ae_iff]
  let S : AffineSubspace ℝ Space := {
    carrier := {x | v x = p}
    smul_vsub_vadd_mem' := by
      intro c a b d ha hb hd
      change v a = p at ha
      change v b = p at hb
      change v d = p at hd
      change v (c • (a-b)+d) = p
      simp [ha,hb,hd] }
  have hS : ∀ x : Space, x ∈ S ↔ v x = p := fun _ => Iff.rfl
  have hs : S ≠ ⊤ := by
    intro he
    apply hv
    have h0 := (hS 0).1 (by simp [he])
    ext x
    have hx := (hS x).1 (by simp [he])
    simpa using hx.trans h0.symm
  simpa [← hS] using Measure.addHaar_affineSubspace (volume : Measure Space) S hs

lemma ae_good (v : Space →L[ℝ] ℝ) (hv : v ≠ 0) {p q : ℝ} (h : p+q ≠ 0) :
    ∀ᵐ x : Space, v x ≠ (⌊v x⌋ : ℝ) ∧ p * Int.fract (v x) ≠ q * (1 - Int.fract (v x)) := by
  have h₁ : ∀ᵐ x : Space, ∀ z : ℤ, v x ≠ (z : ℝ) := ae_all_iff.mpr (fun z => ae_avoid v hv z)
  have h₂ : ∀ᵐ x : Space, ∀ z : ℤ, v x ≠ (z : ℝ) + q/(p+q) := ae_all_iff.mpr (fun z => ae_avoid v hv _)
  filter_upwards [h₁, h₂] with x h₁ h₂
  refine ⟨h₁ _, fun he => h₂ ⌊v x⌋ ?_⟩
  unfold Int.fract at he
  have hh : v x - (⌊v x⌋ : ℝ) = q/(p+q) := (eq_div_iff h).mpr (by linarith only [he])
  linarith

noncomputable def wc : Space →L[ℝ] ℝ where
  toFun := w
  map_add' x y := by simp [w, Pi.add_apply]; ring
  map_smul' c x := by simp [w, smul_eq_mul]; ring
  cont := by unfold w; fun_prop

lemma wc_ne : wc ≠ 0 := by
  intro h
  have he := congrArg (fun f : Space →L[ℝ] ℝ => f ![0,1,0]) h
  change (0:ℝ)/500 - 1 + 2*0 = 0 at he
  norm_num at he

noncomputable def de : Space ≃L[ℝ] Space := LinearEquiv.toContinuousLinearEquiv {
  toFun := d
  invFun := di
  left_inv := by intro x; ext i; fin_cases i <;> simp [d,di]
  right_inv := diag_right
  map_add' := by intro x y; ext i; fin_cases i <;> simp [d,Pi.add_apply] <;> ring
  map_smul' := by intro c x; ext i; fin_cases i <;> simp [d,smul_eq_mul] <;> ring }

noncomputable def g (n : ℕ) (s : ℝ) : ℝ := tent 1000 125000 ((n+1 : ℝ)*s)/(n+1 : ℝ)
noncomputable def f (n : ℕ) (x : Space) : Space := d x + g n (w x) • u

lemma g_pos (n : ℕ) (s : ℝ) : 0 ≤ g n s := by
  unfold g
  exact div_nonneg (tent_nonneg (by norm_num) (by norm_num) _) (by positivity)

lemma g_bound (n : ℕ) (s : ℝ) : g n s ≤ 1000/(n+1 : ℝ) :=
  div_le_div_of_nonneg_right (tent_le (by norm_num) _) (by positivity)

lemma g_le (n : ℕ) (s : ℝ) : g n s ≤ 1000 := by
  apply (g_bound n s).trans
  rw [div_le_iff₀ (by positivity : (0:ℝ) < n+1)]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

lemma g_slope (n : ℕ) (a b : ℝ) :
    ∃ s ∈ Icc (-125000 : ℝ) 1000, g n a - g n b = s*(a-b) := by
  obtain ⟨s,hs,he⟩ := slope_exists 1000 125000 ((n+1 : ℝ)*a) ((n+1 : ℝ)*b) (by norm_num) (by norm_num)
  refine ⟨s,hs,?_⟩
  have hn : (n+1:ℝ) ≠ 0 := by positivity
  rw [g,g,← sub_div,he]
  field_simp

lemma g_cont (n : ℕ) : Continuous (g n) := by
  have hl : LipschitzWith 125000 (g n) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    obtain ⟨s,hs,he⟩ := g_slope n a b
    rw [Real.dist_eq, Real.dist_eq, he, abs_mul]
    have hb : s ≤ (125000 : ℝ) := hs.2.trans (by norm_num)
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hs.1,hb⟩) (abs_nonneg _)
  exact hl.continuous

lemma f_sub {n : ℕ} {x y : Space} {t : ℝ}
    (h : g n (w x) - g n (w y) = t*(w x-w y)) : f n x - f n y = mat t (x-y) := by
  have hw : w (x-y) = w x - w y := wc.map_sub x y
  have hd : d (x-y) = d x - d y := de.map_sub x y
  unfold f mat
  rw [hd,hw,← h,sub_smul]
  abel

lemma f_surj (n : ℕ) : Function.Surjective (f n) := by
  intro y
  let h (s : ℝ) := s - (31/31250:ℝ) * g n s
  have hc : Continuous h := continuous_id.sub (continuous_const.mul (g_cont n))
  let b := w (di y)
  obtain ⟨s,hs⟩ := mem_range_of_exists_le_of_exists_ge (c := b) hc
    ⟨b, by dsimp [h]; linarith [g_pos n b]⟩
    ⟨b+1000, by dsimp [h]; linarith [g_le n (b+1000)]⟩
  have hw : w (di (y - g n s • u)) = s := by
    change s - (31/31250:ℝ) * g n s = w (di y) at hs
    simp [w,di,u,Pi.sub_apply,smul_eq_mul] at hs ⊢
    linarith only [hs]
  refine ⟨di (y - g n s • u), ?_⟩
  unfold f
  rw [hw,diag_right,sub_add_cancel]

lemma distortion_of_bounds {F : Space → Space} {x : Space} {a b K : ℝ}
    (ha : 0 ≤ a) (hK : a*b ≤ K)
    (h : ∀ᶠ y in 𝓝 x, squareNorm (F y-F x) ≤ a*squareNorm (y-x) ∧
      squareNorm (y-x) ≤ b*squareNorm (F y-F x)) : distortionLE F x K := by
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp h
  intro K' hK'
  refine ⟨r,hr,?_⟩
  intro y z hy hz he
  have hy' := hh (show y ∈ Metric.ball x r from hy)
  have hz' := hh (show z ∈ Metric.ball x r from hz)
  change squareNorm (F y-F x) ≤ a*squareNorm (y-x) ∧ _ at hy'
  change _ ∧ squareNorm (z-x) ≤ b*squareNorm (F z-F x) at hz'
  calc
    _ ≤ a*squareNorm (y-x) := hy'.1
    _ = a*squareNorm (z-x) := by rw [he]
    _ ≤ a*(b*squareNorm (F z-F x)) := mul_le_mul_of_nonneg_left hz'.2 ha
    _ = (a*b)*squareNorm (F z-F x) := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hK.trans hK'.le) (sq_nonneg' _)

lemma f_global {a b : ℝ} (h : ∀ t ∈ Icc (-125000 : ℝ) 1000,
    frob (mr t) ≤ a ∧ frob (jr (t/denom t)) ≤ b) (n : ℕ) (x y : Space) :
    squareNorm (f n x-f n y) ≤ a*squareNorm (x-y) ∧ squareNorm (x-y) ≤ b*squareNorm (f n x-f n y) := by
  obtain ⟨t,ht,he⟩ := g_slope n (w x) (w y)
  rw [f_sub he]
  refine ⟨mat_bound (h t ht).1 _, ?_⟩
  simpa only [inv_left t (denom_pos ht).ne'] using inv_bound (h t ht).2 (mat t (x-y))

lemma f_embedding (n : ℕ) : IsOpenEmbedding (f n) ∧ boundedDistortion (f n) := by
  obtain ⟨a,b,ha,hb,h⟩ := uniform_bounds
  have hl : LipschitzWith ⟨_, Real.sqrt_nonneg (3*a)⟩ (f n) :=
    LipschitzWith.of_dist_le_mul fun x y => dist_from_sq ha (f_global h n x y).1
  have hi : AntilipschitzWith ⟨_, Real.sqrt_nonneg (3*b)⟩ (f n) :=
    AntilipschitzWith.of_le_mul_dist fun x y => dist_from_sq hb (f_global h n x y).2
  refine ⟨⟨(hi.isUniformEmbedding hl.uniformContinuous).isEmbedding, ?_⟩,
    ⟨a*b, fun x => distortion_of_bounds ha le_rfl (Eventually.of_forall fun y => f_global h n y x)⟩⟩
  rw [(f_surj n).range_eq]
  exact isOpen_univ

lemma f_essential (n : ℕ) : essentialDistortionLE (f n) 448900000000 := by
  let v : Space →L[ℝ] ℝ := (n+1 : ℝ) • wc
  have hnv : (n+1:ℝ) ≠ 0 := by positivity
  have hv : v ≠ 0 := smul_ne_zero hnv wc_ne
  filter_upwards [ae_good v hv (show (1000:ℝ) + 125000 ≠ 0 by norm_num)] with x hx
  obtain ⟨t,ht,hl⟩ := tent_local hx.1 hx.2
  have hloc : ∀ᶠ y in 𝓝 x, f n y - f n x = mat t (y-x) := by
    filter_upwards [(v.continuous.tendsto x).eventually hl] with y hy
    apply f_sub
    have hy' : tent 1000 125000 ((n+1:ℝ)*w y) - tent 1000 125000 ((n+1:ℝ)*w x) =
        t * ((n+1:ℝ)*w y - (n+1:ℝ)*w x) := hy
    rw [g,g,← sub_div,hy']
    field_simp
  have hd {a b : ℝ} (ha : 0 ≤ a) (hk : a*b ≤ 448900000000) (hi : t ∈ Icc (-125000 : ℝ) 1000)
      (hm : frob (mr t) ≤ a) (hj : frob (jr (t/denom t)) ≤ b) :
      distortionLE (f n) x 448900000000 := by
    apply distortion_of_bounds ha hk
    filter_upwards [hloc] with y hy
    rw [hy]
    refine ⟨mat_bound hm _, ?_⟩
    simpa only [inv_left t (denom_pos hi).ne'] using inv_bound hj (mat t (y-x))
  simp only [mem_insert_iff,mem_singleton_iff] at ht
  rcases ht with rfl | rfl
  · exact hd (by positivity) (by norm_num) (by norm_num) endpoint_bounds.1.1 endpoint_bounds.1.2
  · exact hd (by positivity) (by norm_num) (by norm_num) endpoint_bounds.2.1 endpoint_bounds.2.2

lemma f_converges : TendstoLocallyUniformly f d atTop := by
  apply TendstoUniformly.tendstoLocallyUniformly
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (1000*‖u‖/ε)
  filter_upwards [eventually_ge_atTop N] with n hn x
  have hh : 1000*‖u‖/ε < (n+1:ℝ) := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
  have he := (div_lt_iff₀ hε).mp hh
  rw [dist_comm,dist_eq_norm,f,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (g_pos n (w x))]
  calc
    _ ≤ (1000/(n+1:ℝ))*‖u‖ := mul_le_mul_of_nonneg_right (g_bound n _) (norm_nonneg _)
    _ < ε := by
      rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : (0:ℝ) < n+1)]
      simpa only [mul_comm ε] using he

lemma limit_bad (x : Space) : ¬ distortionLE d x (2*448900000000) := by
  intro H
  obtain ⟨r,hr,hh⟩ := H (900000000000 : ℝ) (by norm_num)
  let s := r/2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsr : s < r := by dsimp [s]; linarith
  let y : Space := x + s • (![0,0,1] : Space)
  let z : Space := x + s • (![1,0,0] : Space)
  have dy : y-x = ![0,0,s] := by
    dsimp only [y]
    rw [add_sub_cancel_left]
    ext i
    fin_cases i <;> simp [smul_eq_mul]
  have dz : z-x = ![s,0,0] := by
    dsimp only [z]
    rw [add_sub_cancel_left]
    ext i
    fin_cases i <;> simp [smul_eq_mul]
  have sy : squareNorm (y-x) = s^2 := by rw [dy,sq_vec]; ring
  have sz : squareNorm (z-x) = s^2 := by rw [dz,sq_vec]; ring
  have hd (v : Space) (hv : squareNorm (v-x) = s^2) : dist v x < r := by
    rw [dist_eq_norm]
    exact (le_of_sq_le_sq ((norm_sq_compare (v-x)).1.trans_eq hv) hs.le).trans_lt hsr
  have sy' : squareNorm (d y-d x) = (1000000*s)^2 := by
    rw [← show d (y-x) = d y - d x from de.map_sub y x, dy]
    change squareNorm (![0,1000*0,1000000*s] : Space) = _
    rw [sq_vec]
    ring
  have sz' : squareNorm (d z-d x) = s^2 := by
    rw [← show d (z-x) = d z - d x from de.map_sub z x, dz]
    change squareNorm (![s,1000*0,1000000*0] : Space) = _
    rw [sq_vec]
    ring
  have he := hh y z (hd y sy) (hd z sz) (sy.trans sz.symm)
  rw [sy',sz'] at he
  have hs2 : 0 < s^2 := by positivity
  nlinarith only [he,hs2]

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2302_01446.main) := by
  intro h
  have hlim := h OMA.f OMA.de 0 448900000000 (by norm_num) OMA.f_embedding
    (fun K' hK' => Eventually.of_forall fun n => (OMA.f_essential n).mono fun x hx K'' hK'' =>
      hx K'' (hK'.trans hK''))
    (by simpa only [add_zero, show (⇑OMA.de) = OMA.d from rfl] using OMA.f_converges)
  have hh : ∀ᵐ x : Space, distortionLE OMA.d x (2*448900000000) := by
    simpa only [essentialDistortionLE,add_zero, show (⇑OMA.de) = OMA.d from rfl] using hlim
  obtain ⟨x,hx⟩ := hh.exists
  exact OMA.limit_bad x hx
