/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @retiredrats (upstream commit 739579514d18a4a6fd1aced9aeb2c59e414b0a19).
Proof from @MattGaiser (PR #187177, commit dbe0a2279dbf9676bf627bdeba08ddf4de74bc3d).
Source: https://github.com/MattGaiser/open-math-agents/blob/dbe0a2279dbf9676bf627bdeba08ddf4de74bc3d/proofs/arxiv-2501.16940.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_arxiv_2501_16940

/-!
# A fat-contact counterexample to the extremality criterion

A connected diameter network on a relative Voronoi net gives an extreme
constant-width completion while preserving paired ball contacts on a fat
Cantor product. Perfect-set differentiation forces tangent Hessian 1/2
there, and Fubini gives a positive-volume cone of offending directions.

Uses: #2118. Generic hyperspace compactness ingredients are adapted from
@Genbox, https://github.com/lefttosolve2/open-math-agents/pull/2118
(Apache-2.0). No Moser-worm-specific or same-target proof is used.

Ryan Hynd, On Extreme Constant Width Bodies in R3, Discrete Comput Geom76
(2026),838-865, https://doi.org/10.1007/s00454-025-00779-6 (refereed),
Section2 supplies the unit-edge propagation mechanism; Section6 states
the target. Hiroshi Maehara, Convex bodies forming pairs of constant width,
JGeom22(1984),101-107, https://doi.org/10.1007/BF01222833 (refereed), supplies
the completion ingredient, proved here by a parallelogram argument.
The fat-contact construction and target argument are newly written.
Canonical statement: @retiredrats #123747.
-/


/-!
Research for arxiv-2501.16940. Newly written generic diameter-network
rigidity argument. This file is NOT a whole-root proof or submission.
-/
namespace WidthResearch

section Generic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [StrictConvexSpace ℝ E]

lemma unit_combo_rigid {x y : E} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (h : ‖a • x + b • y‖ = 1) : x = y := by
  by_contra hne
  have ht := norm_combo_lt_of_ne hx hy hne ha hb hab
  rw [h] at ht
  exact (lt_irrefl _ ht)

lemma combo_edge_rigid {s t x₁ x₂ y₁ y₂ : E} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hs : s = a • x₁ + b • y₁) (ht : t = a • x₂ + b • y₂)
    (hd : ‖s - t‖ = 1) (hx : ‖x₁ - x₂‖ ≤ 1) (hy : ‖y₁ - y₂‖ ≤ 1) :
    x₁ - x₂ = s - t ∧ y₁ - y₂ = s - t := by
  have he : s - t = a • (x₁ - x₂) + b • (y₁ - y₂) := by
    rw [hs, ht]; module
  have hh := unit_combo_rigid ha hb hab hx hy (he ▸ hd)
  have hv : a • (x₁ - x₂) + b • (y₁ - y₂) = x₁ - x₂ := by
    rw [← hh, ← add_smul, hab, one_smul]
  have hr := he.trans hv
  exact ⟨hr.symm, hh.symm.trans hr.symm⟩

lemma offsets_constant_of_reachable {V : Type*} {R : V → V → Prop}
    (s f g : V → E) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hrep : ∀ i, s i = a • f i + b • g i)
    (hdiamf : ∀ i j, ‖f i - f j‖ ≤ 1)
    (hdiamg : ∀ i j, ‖g i - g j‖ ≤ 1)
    (hedge : ∀ i j, R i j → ‖s i - s j‖ = 1)
    {i j : V} (hpath : Relation.ReflTransGen R i j) :
    f i - s i = f j - s j ∧ g i - s i = g j - s j := by
  have step : ∀ i j, R i j →
      f i - s i = f j - s j ∧ g i - s i = g j - s j := by
    intro i j hij
    obtain ⟨hf, hg⟩ := combo_edge_rigid ha hb hab (hrep i) (hrep j)
      (hedge i j hij) (hdiamf i j) (hdiamg i j)
    constructor
    · calc
        f i - s i = (f i - f j) - (s i - s j) + (f j - s j) := by module
        _ = f j - s j := by rw [hf, sub_self, zero_add]
    · calc
        g i - s i = (g i - g j) - (s i - s j) + (g j - s j) := by module
        _ = g j - s j := by rw [hg, sub_self, zero_add]
  induction hpath with
  | refl => exact ⟨rfl, rfl⟩
  | @tail j k hjk hr ih =>
    obtain ⟨hf, hg⟩ := step j k hr
    exact ⟨ih.1.trans hf, ih.2.trans hg⟩

lemma network_offsets {V : Type*} [Nonempty V] {R : V → V → Prop}
    (s : V → E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (hc : ∀ i j, Relation.ReflTransGen R i j)
    (he : ∀ i j, R i j → ‖s i - s j‖ = 1)
    (A B : Set E)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ‖x-y‖ ≤ 1)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ‖x-y‖ ≤ 1)
    (hrep : ∀ i, ∃ x ∈ A, ∃ y ∈ B, s i = a • x + b • y) :
    ∃ v w : E, a • v + b • w = 0 ∧
      (∀ i, s i + v ∈ A) ∧ (∀ i, s i + w ∈ B) := by
  classical
  choose f hf g hg hr using hrep
  let i0 : V := Classical.arbitrary V
  let v := f i0 - s i0
  let w := g i0 - s i0
  have hconst (i : V) := offsets_constant_of_reachable s f g ha hb hab hr
    (fun i j => hA _ (hf i) _ (hf j))
    (fun i j => hB _ (hg i) _ (hg j)) he (hc i0 i)
  refine ⟨v,w,?_,?_,?_⟩
  · change a • (f i0 - s i0) + b • (g i0 - s i0) = 0
    calc
      _ = (a • f i0 + b • g i0) - (a+b) • s i0 := by module
      _ = 0 := by rw [← hr i0, hab, one_smul, sub_self]
  · intro i
    change s i + (f i0-s i0) ∈ A
    rw [(hconst i).1]
    simpa using hf i
  · intro i
    change s i + (g i0-s i0) ∈ B
    rw [(hconst i).2]
    simpa using hg i

noncomputable def partnerRadius (t : ℝ) : ℝ :=
  (-t + Real.sqrt (t^2 + 3)) / 2

lemma partnerRadius_eq (t : ℝ) :
    partnerRadius t ^ 2 + t * partnerRadius t = 3 / 4 := by
  have hs := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ t^2 + 3)
  dsimp [partnerRadius]
  nlinarith

lemma partnerRadius_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ partnerRadius t := by
  have hs := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ t^2 + 3)
  have hsn := Real.sqrt_nonneg (t^2 + 3)
  dsimp [partnerRadius]
  nlinarith [sq_nonneg (Real.sqrt (t^2+3) - t)]

lemma partnerRadius_bounds {t : ℝ} (hlo : 7/8 ≤ t) (hhi : t ≤ 1) :
    1/2 ≤ partnerRadius t ∧ partnerRadius t ≤ 3/5 := by
  have hn := partnerRadius_nonneg (by linarith : 0 ≤ t)
  have he := partnerRadius_eq t
  constructor
  · by_contra hr
    have hr' : partnerRadius t < 1/2 := lt_of_not_ge hr
    have hp := mul_le_mul_of_nonneg_right hhi hn
    have hs := mul_nonneg (le_of_lt (sub_pos.mpr hr')) (by linarith :
      0 ≤ (1/2 : ℝ) + partnerRadius t)
    nlinarith
  · have hp := mul_nonneg (by linarith : 0 ≤ t - 7/8) hn
    nlinarith [sq_nonneg (partnerRadius t - 3/5)]

end Generic

section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma partner_dist_sq {w q : E} (hw : ‖w‖ = 1) (hq : ‖q‖ = 1) (r : ℝ) :
    ‖(-r) • w - (1/2 : ℝ) • q‖^2 = r^2 + 1/4 + r * inner ℝ w q := by
  rw [norm_sub_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, hw, hq, mul_one, abs_neg, sq_abs,
    inner_smul_left, inner_smul_right]
  norm_num
  ring

lemma partner_compatible {w q : E} (hw : ‖w‖ = 1) (hq : ‖q‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) (hqdot : inner ℝ w q ≤ t) :
    ‖(-partnerRadius t) • w - (1/2 : ℝ) • q‖ ≤ 1 := by
  have he := partner_dist_sq hw hq (partnerRadius t)
  have hr := partnerRadius_eq t
  have hp := mul_nonneg (partnerRadius_nonneg ht) (sub_nonneg.mpr hqdot)
  nlinarith [norm_nonneg ((-partnerRadius t) • w - (1/2 : ℝ) • q)]

lemma partner_unit_edge {w q : E} (hw : ‖w‖ = 1) (hq : ‖q‖ = 1)
    {t : ℝ} (hqdot : inner ℝ w q = t) :
    ‖(-partnerRadius t) • w - (1/2 : ℝ) • q‖ = 1 := by
  have he := partner_dist_sq hw hq (partnerRadius t)
  have hr := partnerRadius_eq t
  rw [hqdot] at he
  nlinarith [norm_nonneg ((-partnerRadius t) • w - (1/2 : ℝ) • q)]

lemma cap_dot_lower {w q e : E} (hw : ‖w‖ = 1) (hq : ‖q‖ = 1)
    (hwe : ‖w-e‖ ≤ 1/4) (hqe : ‖q-e‖ ≤ 1/4) :
    7/8 ≤ inner ℝ w q := by
  have hn : ‖w-q‖ ≤ 1/2 := by
    have h := norm_sub_le_norm_sub_add_norm_sub w e q
    rw [norm_sub_rev e q] at h
    linarith
  have hs := norm_sub_sq_real w q
  rw [hw, hq] at hs
  have hm := mul_nonneg (sub_nonneg.mpr hn) (by positivity : 0 ≤ (1/2 : ℝ) + ‖w-q‖)
  nlinarith

lemma partner_near_south {w e : E} (hw : ‖w‖ = 1)
    (hwe : ‖w-e‖ ≤ 1/4) {t : ℝ} (htlo : 7/8 ≤ t) (hthi : t ≤ 1) :
    ‖(-partnerRadius t) • w - (- (1/2 : ℝ)) • e‖ ≤ 9/40 := by
  obtain ⟨hrlo, hrhi⟩ := partnerRadius_bounds htlo hthi
  have hid : (-partnerRadius t) • w - (- (1/2 : ℝ)) • e =
      (1/2 - partnerRadius t) • w + (1/2 : ℝ) • (e-w) := by module
  rw [hid]
  have h := norm_add_le ((1/2-partnerRadius t) • w) ((1/2 : ℝ) • (e-w))
  simp only [norm_smul, Real.norm_eq_abs, hw, mul_one] at h
  rw [abs_of_nonpos (by linarith : 1/2-partnerRadius t ≤ 0)] at h
  norm_num at h
  rw [norm_sub_rev e w] at h
  linarith

end Inner
end WidthResearch





/-! Research ingredient for the own proposed fat-contact counterexample to
arxiv-2501.16940. No whole-root proof is claimed by this file. -/
namespace WidthResearch
open Set MeasureTheory
open scoped ENNReal

lemma exists_fat_perfect :
    ∃ C : Set ℝ, Perfect C ∧ IsCompact C ∧ interior C = ∅ ∧
      C ⊆ Icc (1/100 : ℝ) (1/50) ∧ 0 < volume C := by
  let Q : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  have hQc : Q.Countable := Set.countable_range _
  have hQ0 : volume Q = 0 := hQc.measure_zero volume
  obtain ⟨U, hQU, hUo, hUv⟩ := Q.exists_isOpen_lt_of_lt (μ := volume)
    (1/200 : ℝ≥0∞) (by rw [hQ0]; norm_num)
  have hUd : Dense U := Rat.denseRange_cast.mono hQU
  let C0 : Set ℝ := Icc (1/100 : ℝ) (1/50) \ U
  have hC0c : IsCompact C0 := isCompact_Icc.diff hUo
  have hC0i : interior C0 = ∅ := by
    apply Set.eq_empty_of_subset_empty
    calc
      interior C0 ⊆ interior Uᶜ := interior_mono (fun x hx => hx.2)
      _ = ∅ := hUd.interior_compl
  have hI : volume (Icc (1/100 : ℝ) (1/50)) = (1/100 : ℝ≥0∞) := by
    rw [Real.volume_Icc]
    have he : (1/50 : ℝ) - 1/100 = 1/100 := by ring
    rw [he, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 100)]
    norm_num
  have hC0v : 0 < volume C0 := by
    apply zero_lt_iff.mpr
    intro hz
    have hIle : volume (Icc (1/100 : ℝ) (1/50)) ≤ volume C0 + volume U := by
      refine (measure_mono ?_).trans (measure_union_le C0 U)
      intro x hx
      by_cases hxu : x ∈ U
      · exact Or.inr hxu
      · exact Or.inl ⟨hx, hxu⟩
    rw [hI, hz, zero_add] at hIle
    have hbad := hIle.trans_lt hUv
    norm_num at hbad
  obtain ⟨V, C, hVc, hCp, heq⟩ :=
    exists_countable_union_perfect_of_isClosed hC0c.isClosed
  have hCsub : C ⊆ C0 := by rw [heq]; exact subset_union_right
  have hCc : IsCompact C := hC0c.of_isClosed_subset hCp.1 hCsub
  have hCi : interior C = ∅ := by
    apply Set.eq_empty_of_subset_empty
    exact (interior_mono hCsub).trans_eq hC0i
  have hCv : 0 < volume C := by
    apply zero_lt_iff.mpr
    intro hz
    have hb := measure_union_le (μ := volume) V C
    rw [← heq, hVc.measure_zero volume, hz, zero_add] at hb
    exact (not_le_of_gt hC0v) hb
  exact ⟨C, hCp, hCc, hCi, fun x hx => (hCsub hx).1, hCv⟩

lemma perfect_uniqueDiffOn {C : Set ℝ} (hC : Perfect C) : UniqueDiffOn ℝ C := by
  intro x hx
  exact (hC.2 x hx).uniqueDiffWithinAt

lemma perfect_product_uniqueDiffOn {C : Set ℝ} (hC : Perfect C) :
    UniqueDiffOn ℝ (C ×ˢ C) :=
  (perfect_uniqueDiffOn hC).prod (perfect_uniqueDiffOn hC)

lemma perfect_product_fderiv_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : Set ℝ} (hC : Perfect C) {f g : ℝ × ℝ → F} {x : ℝ × ℝ}
    (hx : x ∈ C ×ˢ C) (hfg : Set.EqOn f g (C ×ˢ C))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ f x = fderiv ℝ g x := by
  apply (perfect_product_uniqueDiffOn hC x hx).eq hf.hasFDerivAt.hasFDerivWithinAt
  exact hg.hasFDerivAt.hasFDerivWithinAt.congr' hfg hx

end WidthResearch



/-! Own quadratic-remainder support-contact argument, for research on
arxiv-2501.16940. This is not a whole-root proof or a submission. -/
namespace WidthResearch
open Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma contact_hasFDerivAt {H : E → ℝ} {u : E} (hu : ‖u‖=1)
    (hlo : ∀ z, (1/2 : ℝ)*inner ℝ u z ≤ H z)
    (hhi : ∀ z, H z ≤ ‖z‖-(1/2 : ℝ)*inner ℝ u z) :
    HasFDerivAt H ((1/2 : ℝ) • innerSL ℝ u) u := by
  have hii : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hHu : H u = 1/2 := by have h1:=hlo u; have h2:=hhi u; rw [hii,hu] at *; linarith
  have hbound (z : E) :
      0 ≤ H z-H u-((1/2 : ℝ) • innerSL ℝ u) (z-u) ∧
      H z-H u-((1/2 : ℝ) • innerSL ℝ u) (z-u) ≤ (1/2 : ℝ)*‖z-u‖^2 := by
    have he : H z-H u-((1/2 : ℝ) • innerSL ℝ u) (z-u) =
        H z-(1/2 : ℝ)*inner ℝ u z := by
      simp only [smul_apply, innerSL_apply_apply, inner_sub_right, hHu, hii]
      ring
    rw [he]
    have h1:=hlo z
    have h2:=hhi z
    have hn:=norm_sub_sq_real z u
    rw [hu, real_inner_comm u z] at hn
    constructor
    · linarith
    · nlinarith [sq_nonneg (‖z‖-1)]
  apply HasFDerivAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds u hε] with z hz
  have hz' : ‖z-u‖ < ε := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
  rw [Real.norm_eq_abs, abs_of_nonneg (hbound z).1]
  have hm := mul_nonneg (sub_nonneg.mpr hz'.le) (norm_nonneg (z-u))
  nlinarith [(hbound z).2, sq_nonneg ‖z-u‖]

end WidthResearch


/-! Support and Minkowski-sum research infrastructure, newly written.
No whole-root proof is claimed. -/
namespace WidthResearch
open Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def support (K : Set E) (u : E) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ K, r = inner ℝ u x}

lemma support_eq_of_max {K : Set E} {u p : E} (hp : p ∈ K)
    (hmax : ∀ x ∈ K, inner ℝ u x ≤ inner ℝ u p) :
    support K u = inner ℝ u p := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨p,hp,rfl⟩,?_⟩
  rintro r ⟨x,hx,rfl⟩
  exact hmax x hx

lemma support_attained {K : Set E} (hK : IsCompact K) (hKn : K.Nonempty) (u : E) :
    ∃ p ∈ K, support K u = inner ℝ u p ∧
      ∀ x ∈ K, inner ℝ u x ≤ inner ℝ u p := by
  obtain ⟨p,hp,hm⟩ := hK.exists_isMaxOn hKn
    ((continuous_const.inner continuous_id).continuousOn : ContinuousOn (fun x : E => inner ℝ u x) K)
  exact ⟨p,hp,support_eq_of_max hp hm,hm⟩

lemma le_support {K : Set E} (hK : IsCompact K) (hKn : K.Nonempty)
    {x : E} (hx : x ∈ K) (u : E) : inner ℝ u x ≤ support K u := by
  obtain ⟨p,hp,he,hm⟩ := support_attained hK hKn u
  rw [he]
  exact hm x hx

lemma diameter_of_width {K : Set E} (hK : IsCompact K) (hKn : K.Nonempty)
    (hw : ∀ u : E, ‖u‖=1 → support K u + support K (-u)=1) :
    ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ 1 := by
  intro x hx y hy
  by_cases hxy : x=y
  · subst y; simp
  have hdne : ‖x-y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have hdpos : 0 < ‖x-y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hdne)
  let u := ‖x-y‖⁻¹ • (x-y)
  have hu : ‖u‖=1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdpos), inv_mul_cancel₀ hdne]
  have hi : inner ℝ u (x-y)=‖x-y‖ := by
    dsimp [u]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have h1 := le_support hK hKn hx u
  have h2 := le_support hK hKn hy (-u)
  have h3 := hw u hu
  rw [inner_neg_left] at h2
  rw [inner_sub_right] at hi
  linarith

noncomputable def mix (a b : ℝ) (A B : Set E) : Set E :=
  {x | ∃ p ∈ A, ∃ q ∈ B, x=a • p+b • q}

lemma support_mix {A B : Set E} (hA : IsCompact A) (hAn : A.Nonempty)
    (hB : IsCompact B) (hBn : B.Nonempty) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : E) : support (mix a b A B) u = a*support A u+b*support B u := by
  obtain ⟨p,hp,he,hm⟩ := support_attained hA hAn u
  obtain ⟨q,hq,hf,hn⟩ := support_attained hB hBn u
  have hmax : ∀ x ∈ mix a b A B,
      inner ℝ u x ≤ inner ℝ u (a • p+b • q) := by
    rintro x ⟨p',hp',q',hq',rfl⟩
    simp only [inner_add_right, real_inner_smul_right]
    exact add_le_add (mul_le_mul_of_nonneg_left (hm p' hp') ha)
      (mul_le_mul_of_nonneg_left (hn q' hq') hb)
  have hmem : a • p+b • q ∈ mix a b A B := ⟨p,hp,q,hq,rfl⟩
  rw [support_eq_of_max hmem hmax, he, hf]
  simp only [inner_add_right, real_inner_smul_right]

lemma mix_compact {A B : Set E} (hA : IsCompact A) (hB : IsCompact B) (a b : ℝ) :
    IsCompact (mix a b A B) := by
  have he : mix a b A B = (fun p : E × E => a • p.1+b • p.2) '' (A ×ˢ B) := by
    ext x
    constructor
    · rintro ⟨p,hp,q,hq,hx⟩
      exact ⟨(p,q),⟨hp,hq⟩,hx.symm⟩
    · rintro ⟨⟨p,q⟩,⟨hp,hq⟩,hx⟩
      exact ⟨p,hp,q,hq,hx.symm⟩
  rw [he]
  exact (hA.prod hB).image (by fun_prop)

lemma mix_nonempty {A B : Set E} (hAn : A.Nonempty) (hBn : B.Nonempty) (a b : ℝ) :
    (mix a b A B).Nonempty := by
  obtain ⟨p,hp⟩:=hAn
  obtain ⟨q,hq⟩:=hBn
  exact ⟨a • p+b • q,p,hp,q,hq,rfl⟩

lemma mix_convex {A B : Set E} (hA : Convex ℝ A) (hB : Convex ℝ B) (a b : ℝ) :
    Convex ℝ (mix a b A B) := by
  intro x hx y hy c d hc hd hcd
  obtain ⟨p,hp,q,hq,rfl⟩ := hx
  obtain ⟨p',hp',q',hq',rfl⟩ := hy
  refine ⟨c • p+d • p',hA hp hp' hc hd hcd,
    c • q+d • q',hB hq hq' hc hd hcd,?_⟩
  module

end WidthResearch


/-!
Newly written research ingredients for arxiv-2501.16940, not a whole-root
proof. The generic completion construction is due to Hiroshi Maehara,
Convex bodies forming pairs of constant width, JGeom22(1984),101-107
(REFEREED), DOI https://doi.org/10.1007/BF01222833 . The parallelogram proof of the rolling-ball ingredient below
is written here independently.
-/
namespace WidthResearch
open Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def eta (S : Set E) : Set E :=
  {x | ∀ s ∈ S, ‖x-s‖ ≤ 1}

lemma norm_combo_sq (x y : E) (t : ℝ) :
    ‖(1-t) • x + t • y‖^2 =
      (1-t)*‖x‖^2 + t*‖y‖^2 - t*(1-t)*‖x-y‖^2 := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  ring

lemma eta_thick_combo {S : Set E} {p z u : E} (hp : p ∈ eta S)
    (hz : z ∈ eta S) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu : ‖u‖=1) :
    (1-t) • p + t • z + (t*(1-t)*‖p-z‖^2/2) • u ∈ eta S := by
  let m := (1-t) • p + t • z
  let a := t*(1-t)*‖p-z‖^2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  intro s hs
  have hid : m-s = (1-t) • (p-s) + t • (z-s) := by dsimp [m]; module
  have hid2 : (p-s)-(z-s) = p-z := by module
  have he := norm_combo_sq (p-s) (z-s) t
  rw [← hid, hid2] at he
  have hp2 : ‖p-s‖^2 ≤ 1 := by nlinarith [hp s hs, norm_nonneg (p-s)]
  have hz2 : ‖z-s‖^2 ≤ 1 := by nlinarith [hz s hs, norm_nonneg (z-s)]
  have h1 := mul_le_mul_of_nonneg_left hp2 (by linarith : 0 ≤ 1-t)
  have h2 := mul_le_mul_of_nonneg_left hz2 ht0
  have hn : ‖m-s‖^2 ≤ 1-a := by dsimp [a]; nlinarith [he]
  have hm : ‖m-s‖ ≤ 1-a/2 := by nlinarith [sq_nonneg (‖m-s‖-1)]
  change ‖m + (a/2) • u - s‖ ≤ 1
  have hid3 : m + (a/2) • u - s = (m-s)+(a/2) • u := by module
  rw [hid3]
  have ht := norm_add_le (m-s) ((a/2) • u)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ a/2),
    hu, mul_one] at ht
  linarith

lemma eta_supporting_ball {S : Set E} {p u : E} (hp : p ∈ eta S)
    (hu : ‖u‖=1) (hmax : ∀ y ∈ eta S, inner ℝ u y ≤ inner ℝ u p) :
    ∀ z ∈ eta S, ‖z-(p-u)‖ ≤ 1 := by
  intro z hz
  let c := ‖p-z‖^2/2
  let e := inner ℝ u (p-z)
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hii : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hineq {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : (1-t)*c ≤ e := by
    have hm := hmax _ (eta_thick_combo hp hz ht0.le ht1 hu)
    simp only [inner_add_right, inner_smul_right, hii, mul_one] at hm
    have hcn : ‖p-z‖^2 = 2*c := by dsimp [c]; ring
    rw [hcn] at hm
    have he : e = inner ℝ u p - inner ℝ u z := by dsimp [e]; rw [inner_sub_right]
    apply (mul_le_mul_iff_right₀ ht0).mp
    nlinarith [hm]
  have hce : c ≤ e := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let t := min (1/2 : ℝ) (ε/(c+1))
    have hcp : 0 < c+1 := by linarith
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε hcp)
    have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have htdiv : t ≤ ε/(c+1) := min_le_right _ _
    have htprod : t*(c+1) ≤ ε := (le_div_iff₀ hcp).mp htdiv
    have hh := hineq ht0 ht1
    nlinarith [mul_nonneg ht0.le hc0]
  have hid : z-(p-u) = u-(p-z) := by module
  rw [hid]
  have hn := norm_sub_sq_real u (p-z)
  rw [hu] at hn
  change c ≤ inner ℝ u (p-z) at hce
  have hcn : ‖p-z‖^2 = 2*c := by dsimp [c]; ring
  rw [hcn] at hn
  nlinarith [norm_nonneg (u-(p-z))]

omit [InnerProductSpace ℝ E] in
lemma eta_eq_iInter (S : Set E) :
    eta S = ⋂ s : S, Metric.closedBall (s : E) 1 := by
  ext x
  simp [eta, Metric.mem_closedBall, dist_eq_norm]

omit [InnerProductSpace ℝ E] in
lemma eta_closed (S : Set E) : IsClosed (eta S) := by
  rw [eta_eq_iInter]
  exact isClosed_iInter fun _ => Metric.isClosed_closedBall

lemma eta_convex (S : Set E) : Convex ℝ (eta S) := by
  rw [eta_eq_iInter]
  exact convex_iInter fun _ => convex_closedBall _ _

omit [InnerProductSpace ℝ E] in
lemma eta_compact [ProperSpace E] {S : Set E} (hS : S.Nonempty) :
    IsCompact (eta S) := by
  obtain ⟨s, hs⟩ := hS
  apply (isCompact_closedBall s 1).of_isClosed_subset (eta_closed S)
  intro x hx
  exact Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hx s hs)

omit [InnerProductSpace ℝ E] in
lemma subset_eta_eta (S : Set E) : S ⊆ eta (eta S) := by
  intro s hs z hz
  rw [norm_sub_rev]
  exact hz s hs

lemma eta_complement_pair [ProperSpace E] {S : Set E} (hSn : S.Nonempty)
    (hSd : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    (u : E) (hu : ‖u‖=1) :
    ∃ p ∈ eta S, ∃ q ∈ eta (eta S),
      inner ℝ u p + inner ℝ (-u) q = 1 ∧
      (∀ z ∈ eta S, inner ℝ u z ≤ inner ℝ u p) ∧
      (∀ z ∈ eta (eta S), inner ℝ (-u) z ≤ inner ℝ (-u) q) := by
  have hSe : S ⊆ eta S := fun x hx y hy => hSd x hx y hy
  have hEn : (eta S).Nonempty := hSn.mono hSe
  obtain ⟨p, hp, hpm⟩ := (eta_compact hSn).exists_isMaxOn hEn
    ((continuous_const.inner continuous_id).continuousOn : ContinuousOn (fun x : E => inner ℝ u x) (eta S))
  let q := p-u
  have hq : q ∈ eta (eta S) := by
    intro z hz
    rw [norm_sub_rev]
    exact eta_supporting_ball hp hu hpm z hz
  have hii : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  refine ⟨p,hp,q,hq,?_,hpm,?_⟩
  · dsimp [q]
    simp only [inner_neg_left, inner_sub_right, hii]
    ring
  · intro z hz
    have hd : ‖p-z‖ ≤ 1 := by simpa only [norm_sub_rev] using hz p hp
    have hi := real_inner_le_norm u (p-z)
    rw [hu, one_mul, inner_sub_right] at hi
    dsimp [q]
    simp only [inner_neg_left, inner_sub_right, hii]
    linarith

end WidthResearch



/-! Own variable-scale maximal-net construction for the proposed
fat-contact diameter network. Research only; no root proof is claimed. -/
namespace WidthResearch
open Set Metric
variable {E : Type*} [MetricSpace E]

def RelSeparated (F P : Set E) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
    (1/20 : ℝ) * max (infDist p F) (infDist q F) ≤ dist p q

lemma exists_relative_net (X F : Set E) (hF : IsClosed F) (hFn : F.Nonempty) :
    ∃ P : Set E, P ⊆ X \ F ∧ RelSeparated F P ∧
      ∀ x ∈ X \ F, ∃ p ∈ P, dist x p < infDist x F / 10 := by
  classical
  let A : Set (Set E) := {P | P ⊆ X \ F ∧ RelSeparated F P}
  obtain ⟨P,hP⟩ : ∃ P, Maximal (· ∈ A) P := by
    apply zorn_subset
    intro C hCA hchain
    let U := ⋃ Q ∈ C, Q
    have hUX : U ⊆ X \ F := by
      intro p hp
      obtain ⟨Q,hQC,hpQ⟩ := Set.mem_iUnion₂.mp hp
      exact (hCA hQC).1 hpQ
    have hUs : RelSeparated F U := by
      intro p hp q hq hpq
      obtain ⟨Q,hQC,hpQ⟩ := Set.mem_iUnion₂.mp hp
      obtain ⟨R,hRC,hqR⟩ := Set.mem_iUnion₂.mp hq
      rcases hchain.total hQC hRC with hQR | hRQ
      · exact (hCA hRC).2 p (hQR hpQ) q hqR hpq
      · exact (hCA hQC).2 p hpQ q (hRQ hqR) hpq
    refine ⟨U,⟨hUX,hUs⟩,?_⟩
    intro Q hQC p hpQ
    exact Set.mem_iUnion₂.mpr ⟨Q,hQC,hpQ⟩
  refine ⟨P,hP.1.1,hP.1.2,?_⟩
  intro x hx
  have hdpos : 0 < infDist x F := (hF.notMem_iff_infDist_pos hFn).mp hx.2
  by_contra hnot
  push Not at hnot
  have hdist (q : E) (hq : q ∈ P) :
      (1/20 : ℝ)*max (infDist x F) (infDist q F) ≤ dist x q := by
    have he := infDist_le_infDist_add_dist (x := q) (y := x) (s := F)
    rw [dist_comm q x] at he
    have hqdist := hnot q hq
    rcases le_total (infDist x F) (infDist q F) with hle | hle
    · rw [max_eq_right hle]
      nlinarith [(dist_nonneg : 0 ≤ dist x q)]
    · rw [max_eq_left hle]
      nlinarith
  have hIns : insert x P ∈ A := by
    constructor
    · exact Set.insert_subset hx hP.1.1
    · intro p hp q hq hpq
      rcases hp with rfl | hp
      · rcases hq with rfl | hq
        · exact (hpq rfl).elim
        · exact hdist q hq
      · rcases hq with rfl | hq
        · rw [max_comm, dist_comm]
          exact hdist p hp
        · exact hP.1.2 p hp q hq hpq
  have hxP := hP.mem_of_prop_insert hIns
  have hh := hnot x hxP
  simp only [dist_self] at hh
  linarith

lemma finite_of_compact_separated {X P : Set E} (hX : IsCompact X) (hPX : P ⊆ X)
    {ε : ℝ} (hε : 0 < ε) (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ε ≤ dist p q) :
    P.Finite := by
  obtain ⟨T,hT,hcover⟩ := Metric.totallyBounded_iff.mp hX.totallyBounded (ε/2) (by positivity)
  have hsingle (y : E) : (P ∩ Metric.ball y (ε/2)).Subsingleton := by
    intro p hp q hq
    by_contra hpq
    have hs := hsep p hp.1 q hq.1 hpq
    have htri := dist_triangle p y q
    have hp' : dist p y < ε/2 := hp.2
    have hq' : dist y q < ε/2 := by simpa only [Metric.mem_ball, dist_comm] using hq.2
    linarith
  apply (hT.biUnion (fun y _ => (hsingle y).finite)).subset
  intro p hp
  obtain ⟨y,hy,hpy⟩ := Set.mem_iUnion₂.mp (hcover (hPX hp))
  exact Set.mem_iUnion₂.mpr ⟨y,hy,⟨hp,hpy⟩⟩

lemma relative_net_finite_away {X F P : Set E} (hX : IsCompact X)
    (hPX : P ⊆ X) (hsep : RelSeparated F P) {ε : ℝ} (hε : 0 < ε) :
    {p ∈ P | ε ≤ infDist p F}.Finite := by
  apply finite_of_compact_separated hX (fun p hp => hPX hp.1)
    (show 0 < (1/20 : ℝ)*ε by positivity)
  intro p hp q hq hpq
  have hs:=hsep p hp.1 q hq.1 hpq
  have hh : ε ≤ max (infDist p F) (infDist q F) := hp.2.trans (le_max_left _ _)
  nlinarith

lemma closure_net_contacts {O F P : Set E}
    (hcover : ∀ x ∈ O, ∃ p ∈ P, dist x p < infDist x F/10)
    {f : E} (hf : f ∈ F) (hfo : f ∈ closure O) : f ∈ closure P := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨x,hx,hfx⟩ := Metric.mem_closure_iff.mp hfo (ε/2) (by positivity)
  obtain ⟨p,hp,hxp⟩ := hcover x hx
  have hd : infDist x F ≤ dist f x := by
    simpa only [dist_comm] using (infDist_le_dist_of_mem (x := x) hf)
  refine ⟨p,hp,?_⟩
  have ht:=dist_triangle f x p
  linarith

lemma closure_net_outside {F P : Set E} (hF : IsClosed F) (hFn : F.Nonempty)
    (hfinite : ∀ ε : ℝ, 0 < ε → {p ∈ P | ε ≤ infDist p F}.Finite)
    {x : E} (hx : x ∈ closure P) (hxf : x ∉ F) : x ∈ P := by
  have hdpos : 0 < infDist x F := (hF.notMem_iff_infDist_pos hFn).mp hxf
  let A := {p ∈ P | infDist x F/2 ≤ infDist p F}
  have hA : A.Finite := hfinite _ (by positivity)
  have hxA : x ∈ closure A := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨p,hp,hxp⟩ := Metric.mem_closure_iff.mp hx
      (min ε (infDist x F/2)) (lt_min hε (by positivity))
    have hδ := infDist_le_infDist_add_dist (x := x) (y := p) (s := F)
    refine ⟨p,⟨hp,?_⟩,hxp.trans_le (min_le_left _ _)⟩
    have hh := hxp.trans_le (min_le_right _ _)
    linarith
  have hxA' : x ∈ A := by simpa only [hA.isClosed.closure_eq] using hxA
  exact hxA'.1

lemma relative_net_nearest {X F P : Set E} (hX : IsCompact X)
    (hF : IsClosed F) (hFn : F.Nonempty) (hPX : P ⊆ X) (hsep : RelSeparated F P)
    (hcover : ∀ x ∈ X \ F, ∃ p ∈ P, dist x p < infDist x F/10)
    {x : E} (hx : x ∈ X \ F) :
    ∃ p ∈ P, ∀ q ∈ P, dist x p ≤ dist x q := by
  obtain ⟨p0,hp0,hd0⟩ := hcover x hx
  have hQX : closure P ⊆ X := closure_minimal hPX hX.isClosed
  have hQc : IsCompact (closure P) := hX.of_isClosed_subset isClosed_closure hQX
  obtain ⟨p,hp,hm⟩ := hQc.exists_isMinOn ⟨p0,subset_closure hp0⟩
    ((continuous_const.dist continuous_id).continuousOn : ContinuousOn (fun p : E => dist x p) (closure P))
  have hd : dist x p < infDist x F/10 := (hm (subset_closure hp0)).trans_lt hd0
  have hδpos : 0 < infDist x F := (hF.notMem_iff_infDist_pos hFn).mp hx.2
  have hpf : p ∉ F := by
    intro hpf
    have hh:=infDist_le_dist_of_mem (x := x) hpf
    linarith
  have hpP : p ∈ P := closure_net_outside hF hFn
    (fun ε hε => relative_net_finite_away hX hPX hsep hε) hp hpf
  exact ⟨p,hpP,fun q hq => hm (subset_closure hq)⟩

end WidthResearch



/-! Own locally-finite closed-cover nerve argument. Research ingredient,
not a proof of the constant-width root. -/
namespace WidthResearch
open Set

lemma connected_nerve {X I : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (C : I → Set X) (hclosed : ∀ i, IsClosed (C i)) (hlocal : LocallyFinite C)
    (hcover : ∀ x, ∃ i, x ∈ C i) (hne : ∀ i, (C i).Nonempty) :
    ∀ i j, Relation.ReflTransGen (fun i j => (C i ∩ C j).Nonempty) i j := by
  classical
  intro i j
  let R := fun i j => (C i ∩ C j).Nonempty
  change Relation.ReflTransGen R i j
  by_contra hnot
  let U := ⋃ k : {k : I | Relation.ReflTransGen R i k}, C (k : I)
  let V := ⋃ k : {k : I | ¬ Relation.ReflTransGen R i k}, C (k : I)
  have hUc : IsClosed U :=
    (hlocal.comp_injective Subtype.val_injective).isClosed_iUnion (fun k => hclosed (k : I))
  have hVc : IsClosed V :=
    (hlocal.comp_injective Subtype.val_injective).isClosed_iUnion (fun k => hclosed (k : I))
  have hUV : (univ : Set X) ⊆ U ∪ V := by
    intro x _
    obtain ⟨k,hk⟩:=hcover x
    by_cases hki : Relation.ReflTransGen R i k
    · exact Or.inl (mem_iUnion.mpr ⟨⟨k,hki⟩,hk⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k,hki⟩,hk⟩)
  have hUn : ((univ : Set X) ∩ U).Nonempty := by
    obtain ⟨x,hx⟩:=hne i
    exact ⟨x,mem_univ _,mem_iUnion.mpr ⟨⟨i,Relation.ReflTransGen.refl⟩,hx⟩⟩
  have hVn : ((univ : Set X) ∩ V).Nonempty := by
    obtain ⟨x,hx⟩:=hne j
    exact ⟨x,mem_univ _,mem_iUnion.mpr ⟨⟨j,hnot⟩,hx⟩⟩
  obtain ⟨x,_,hxU,hxV⟩ := isPreconnected_closed_iff.mp
    (isPreconnected_univ : IsPreconnected (univ : Set X)) U V hUc hVc hUV hUn hVn
  obtain ⟨k,hxk⟩ := mem_iUnion.mp hxU
  obtain ⟨l,hxl⟩ := mem_iUnion.mp hxV
  have he : R (k : I) (l : I) := ⟨x,hxk,hxl⟩
  exact l.property (k.property.tail he)

end WidthResearch

/-! Assembled after Net.lean and Nerve.lean. Own relative Voronoi-cover
argument for the candidate infinite diameter network. -/
namespace WidthResearch
open Set Metric Filter
open scoped Topology
variable {E : Type*} [MetricSpace E]

def vcell (O P : Set E) (p : P) : Set O :=
  {x | ∀ q ∈ P, dist (x : E) (p : E) ≤ dist (x : E) q}

lemma vcell_closed (O P : Set E) (p : P) : IsClosed (vcell O P p) := by
  have he : vcell O P p = ⋂ q : P,
      {x : O | dist (x : E) (p : E) ≤ dist (x : E) (q : E)} := by
    ext x
    simp [vcell]
  rw [he]
  exact isClosed_iInter fun q => isClosed_le
    (continuous_subtype_val.dist continuous_const) (continuous_subtype_val.dist continuous_const)

lemma relative_voronoi_local {X F P : Set E} (hX : IsCompact X)
    (hF : IsClosed F) (hFn : F.Nonempty) (hPX : P ⊆ X)
    (hsep : RelSeparated F P)
    (hcover : ∀ x ∈ X \ F, ∃ p ∈ P, dist x p < infDist x F/10) :
    LocallyFinite (vcell (X \ F) P) := by
  intro x
  let d := infDist (x : E) F
  have hd : 0 < d := (hF.notMem_iff_infDist_pos hFn).mp x.property.2
  let U : Set ↥(X \ F) := {w | dist (w : E) (x : E) < d/4}
  have hUo : IsOpen U := isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
  have hxU : x ∈ U := by change dist (x : E) (x : E) < d/4; simp; positivity
  have hFA : {p ∈ P | d/2 ≤ infDist p F}.Finite :=
    relative_net_finite_away hX hPX hsep (by positivity)
  have hidx : {p : P | d/2 ≤ infDist (p : E) F}.Finite := by
    have hh := Set.Finite.preimage (f := fun p : P => (p : E))
      Subtype.val_injective.injOn hFA
    simpa using hh
  refine ⟨U,hUo.mem_nhds hxU,hidx.subset ?_⟩
  rintro p ⟨w,hwc,hwU⟩
  obtain ⟨q,hq,hdq⟩ := hcover (w : E) w.property
  have hwp : dist (w : E) (p : E) < infDist (w : E) F/10 := (hwc q hq).trans_lt hdq
  have hδx := infDist_le_infDist_add_dist (x := (x : E)) (y := (w : E)) (s := F)
  rw [dist_comm (x : E) (w : E)] at hδx
  have hδp := infDist_le_infDist_add_dist (x := (w : E)) (y := (p : E)) (s := F)
  have hnear : dist (w : E) (x : E) < d/4 := hwU
  change d ≤ infDist (w : E) F + dist (w : E) (x : E) at hδx
  change d/2 ≤ infDist (p : E) F
  linarith

lemma relative_voronoi_connected {X F P : Set E} (hX : IsCompact X)
    (hF : IsClosed F) (hFn : F.Nonempty) (hP : P ⊆ X \ F)
    (hsep : RelSeparated F P)
    (hcover : ∀ x ∈ X \ F, ∃ p ∈ P, dist x p < infDist x F/10)
    (hconn : IsPreconnected (X \ F)) :
    ∀ p q : P, Relation.ReflTransGen
      (fun p q => (vcell (X \ F) P p ∩ vcell (X \ F) P q).Nonempty) p q := by
  let : PreconnectedSpace ↥(X \ F) := isPreconnected_iff_preconnectedSpace.mp hconn
  have hPX : P ⊆ X := fun p hp => (hP hp).1
  apply connected_nerve
    (vcell (X \ F) P) (fun p => vcell_closed _ _ p)
    (relative_voronoi_local hX hF hFn hPX hsep hcover)
  · intro x
    obtain ⟨p,hp,hm⟩ := relative_net_nearest hX hF hFn hPX hsep hcover x.property
    exact ⟨⟨p,hp⟩,hm⟩
  · intro p
    refine ⟨⟨(p : E),hP p.property⟩,?_⟩
    intro q hq
    change dist (p : E) (p : E) ≤ dist (p : E) q
    simp

end WidthResearch

/-! Assembled after Support.lean and Completion.lean by assemble.py.
Maehara's known completion is an ingredient, not the target itself.
See the exact refereed citation in Completion.lean. -/
namespace WidthResearch
open Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

lemma eta_support_complement {S : Set E} (hSn : S.Nonempty)
    (hSd : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1) (u : E) (hu : ‖u‖=1) :
    support (eta S) u + support (eta (eta S)) (-u) = 1 := by
  obtain ⟨p,hp,q,hq,he,hm,hn⟩ := eta_complement_pair hSn hSd u hu
  rw [support_eq_of_max hp hm, support_eq_of_max hq hn]
  exact he

lemma maehara_completion {S : Set E} (hSn : S.Nonempty)
    (hSd : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1) :
    ∃ K : Set E, K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧ S ⊆ K ∧
      ∀ u : E, ‖u‖=1 → support K u+support K (-u)=1 := by
  have hSE : S ⊆ eta S := fun x hx y hy => hSd x hx y hy
  have hEn : (eta S).Nonempty := hSn.mono hSE
  have hTn : (eta (eta S)).Nonempty := hSn.mono (subset_eta_eta S)
  let K := mix (1/2) (1/2) (eta S) (eta (eta S))
  refine ⟨K,mix_nonempty hEn hTn _ _,
    mix_compact (eta_compact hSn) (eta_compact hEn) _ _,
    mix_convex (eta_convex S) (eta_convex (eta S)) _ _,?_,?_⟩
  · intro s hs
    refine ⟨s,hSE hs,s,subset_eta_eta S hs,?_⟩
    module
  · intro u hu
    dsimp [K]
    rw [support_mix (eta_compact hSn) hEn (eta_compact hEn) hTn
        (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2),
      support_mix (eta_compact hSn) hEn (eta_compact hEn) hTn
        (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2)]
    have h1 := eta_support_complement hSn hSd u hu
    have h2 := eta_support_complement hSn hSd (-u) (by simpa only [norm_neg] using hu)
    simp only [neg_neg] at h2
    linarith

end WidthResearch


/-!
Generic closed-membership, approximating-points and closed-convex-family
arguments below adapt the openly licensed ingredient in @Genbox PR #2118,
proofs/MoserWorm.convex_mosers_worm_problem_bound_attained.lean (Apache-2.0).
Uses: #2118. These are compactness ingredients, not a proof of this target.
The support-function and completion-face argument is newly written here.
Assembled after Support.lean and Bridge.lean.
-/
namespace WidthResearch
open Set Filter TopologicalSpace
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Bodies (E : Type*) [TopologicalSpace E] := NonemptyCompacts E

omit [InnerProductSpace ℝ E] in
lemma body_closed_membership : IsClosed {p : E × Bodies E | p.1 ∈ (p.2 : Set E)} := by
  have h : {p : E × Bodies E | p.1 ∈ (p.2 : Set E)} =
      (fun p : E × Bodies E => Metric.infDist p.1 (p.2 : Set E)) ⁻¹' {0} := by
    ext p
    exact p.2.isCompact.isClosed.mem_iff_infDist_zero p.2.nonempty
  rw [h]
  exact isClosed_singleton.preimage Metric.lipschitz_infDist.continuous

omit [InnerProductSpace ℝ E] in
lemma body_closed_supersets (S : Set E) : IsClosed {K : Bodies E | S ⊆ (K : Set E)} := by
  have h : {K : Bodies E | S ⊆ (K : Set E)} =
      ⋂ x : S, {K : Bodies E | (x : E) ∈ (K : Set E)} := by
    ext K
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h x => h x.property, fun h x hx => h ⟨x,hx⟩⟩
  rw [h]
  apply isClosed_iInter
  intro x
  exact body_closed_membership.preimage
    (continuous_const.prodMk continuous_id : Continuous (fun K : Bodies E => ((x : E),K)))

omit [InnerProductSpace ℝ E] in
lemma body_finiteHausdorff (K L : Bodies E) :
    Metric.hausdorffEDist (K : Set E) (L : Set E) ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded K.nonempty L.nonempty
    K.isCompact.isBounded L.isCompact.isBounded

omit [InnerProductSpace ℝ E] in
lemma body_tendsto_points {Ks : ℕ → Bodies E} {K : Bodies E}
    (hKs : Tendsto Ks atTop (𝓝 K)) {x : E} (hx : x ∈ (K : Set E)) :
    ∃ xs : ℕ → E, (∀ n, xs n ∈ (Ks n : Set E)) ∧ Tendsto xs atTop (𝓝 x) := by
  have hh (n : ℕ) : ∃ y ∈ (Ks n : Set E),
      Metric.infDist x (Ks n : Set E) = dist x y :=
    (Ks n).isCompact.exists_infDist_eq_dist (Ks n).nonempty x
  choose xs hmem hdist using hh
  refine ⟨xs,hmem,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have hN : Tendsto (fun n => dist K (Ks n)) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => K) atTop (𝓝 K) := tendsto_const_nhds
    simpa using hc.dist hKs
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hN
  rw [dist_comm (xs n), ← hdist n, Metric.NonemptyCompacts.dist_eq]
  exact Metric.infDist_le_hausdorffDist_of_mem hx (body_finiteHausdorff K (Ks n))

lemma body_closed_convex : IsClosed {K : Bodies E | Convex ℝ (K : Set E)} := by
  apply IsSeqClosed.isClosed
  intro Ks K hconv hK
  change Convex ℝ (K : Set E)
  intro x hx y hy a b ha hb hab
  obtain ⟨xs,hxs,hxt⟩ := body_tendsto_points hK hx
  obtain ⟨ys,hys,hyt⟩ := body_tendsto_points hK hy
  let zs (n : ℕ) := a • xs n+b • ys n
  have hzt : Tendsto zs atTop (𝓝 (a • x+b • y)) :=
    (tendsto_const_nhds.smul hxt).add (tendsto_const_nhds.smul hyt)
  exact body_closed_membership.mem_of_tendsto (hzt.prodMk_nhds hK)
    (Eventually.of_forall fun n => hconv n (hxs n) (hys n) ha hb hab)

lemma body_support_diff (K L : Bodies E) (u : E) :
    support (K : Set E) u-support (L : Set E) u ≤ ‖u‖*dist K L := by
  obtain ⟨p,hp,he,hm⟩:=support_attained K.isCompact K.nonempty u
  obtain ⟨q,hq,hdq⟩:=L.isCompact.exists_infDist_eq_dist L.nonempty p
  have hd : dist p q ≤ dist K L := by
    rw [← hdq,Metric.NonemptyCompacts.dist_eq]
    exact Metric.infDist_le_hausdorffDist_of_mem hp (body_finiteHausdorff K L)
  have hi:=real_inner_le_norm u (p-q)
  rw [inner_sub_right, ← dist_eq_norm] at hi
  have hqS:=le_support L.isCompact L.nonempty hq u
  have hmul:=mul_le_mul_of_nonneg_left hd (norm_nonneg u)
  rw [he]
  linarith

lemma body_support_lipschitz (u : E) :
    LipschitzWith ‖u‖₊ (fun K : Bodies E => support (K : Set E) u) := by
  apply LipschitzWith.of_dist_le_mul
  intro K L
  rw [Real.dist_eq]
  change |support (K : Set E) u-support (L : Set E) u| ≤ ‖u‖*dist K L
  have h1:=body_support_diff K L u
  have h2:=body_support_diff L K u
  rw [dist_comm L K] at h2
  exact abs_le.mpr ⟨by linarith,h1⟩

lemma body_support_continuous :
    Continuous (fun K : Bodies E => support (K : Set E)) :=
  continuous_pi fun u => (body_support_lipschitz u).continuous

section Complete
variable [CompleteSpace E]

lemma subset_of_support_le {K L : Set E} (hKc : IsCompact K) (hKn : K.Nonempty)
    (hLc : IsCompact L) (hLn : L.Nonempty) (hLv : Convex ℝ L)
    (hle : ∀ u, support K u ≤ support L u) : K ⊆ L := by
  intro x hx
  by_contra hnot
  obtain ⟨f,a,hf,ha⟩:=geometric_hahn_banach_closed_point hLv hLc.isClosed hnot
  obtain ⟨u,rfl⟩:=(InnerProductSpace.toDual ℝ E).surjective f
  simp only [InnerProductSpace.toDual_apply_apply] at hf ha
  obtain ⟨p,hp,he,hm⟩:=support_attained hLc hLn u
  have h1:=le_support hKc hKn hx u
  have h2:=hle u
  have h3:=hf p hp
  rw [he] at h2
  linarith

lemma bodies_eq_of_support {K L : Bodies E} (hKv : Convex ℝ (K : Set E))
    (hLv : Convex ℝ (L : Set E)) (he : support (K : Set E)=support (L : Set E)) : K=L := by
  apply NonemptyCompacts.ext
  apply Set.Subset.antisymm
  · exact subset_of_support_le K.isCompact K.nonempty L.isCompact L.nonempty hLv
      (fun u => le_of_eq (congrFun he u))
  · exact subset_of_support_le L.isCompact L.nonempty K.isCompact K.nonempty hKv
      (fun u => le_of_eq (congrFun he.symm u))
end Complete

noncomputable def completionFamily (S : Set E) : Set (Bodies E) :=
  {K | S ⊆ (K : Set E) ∧ Convex ℝ (K : Set E) ∧
    ∀ u : E, ‖u‖=1 → support (K : Set E) u+support (K : Set E) (-u)=1}

lemma completionFamily_closed (S : Set E) : IsClosed (completionFamily S) := by
  have hw : IsClosed {K : Bodies E | ∀ u : E, ‖u‖=1 →
      support (K : Set E) u+support (K : Set E) (-u)=1} := by
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro u
    apply isClosed_iInter
    intro hu
    exact isClosed_eq ((body_support_lipschitz u).continuous.add
      (body_support_lipschitz (-u)).continuous) continuous_const
  change IsClosed ({K : Bodies E | S ⊆ (K : Set E)} ∩
    ({K : Bodies E | Convex ℝ (K : Set E)} ∩
      {K : Bodies E | ∀ u : E, ‖u‖=1 → support (K : Set E) u+support (K : Set E) (-u)=1}))
  exact (body_closed_supersets S).inter (body_closed_convex.inter hw)

section Proper
variable [ProperSpace E]

lemma completionFamily_compact {S : Set E} (hSn : S.Nonempty) :
    IsCompact (completionFamily S) := by
  obtain ⟨s,hs⟩:=hSn
  apply (NonemptyCompacts.isCompact_subsets_of_isCompact (isCompact_closedBall s 1)).of_isClosed_subset
    (completionFamily_closed S)
  intro K hK x hx
  have hd:=diameter_of_width K.isCompact K.nonempty hK.2.2 x hx s (hK.1 hs)
  exact Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hd)

lemma completionFamily_nonempty {S : Set E} (hSn : S.Nonempty)
    (hSd : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1) : (completionFamily S).Nonempty := by
  obtain ⟨K,hKn,hKc,hKv,hSK,hKw⟩:=maehara_completion hSn hSd
  exact ⟨⟨⟨K,hKc⟩,hKn⟩,hSK,hKv,hKw⟩

lemma extreme_completion_exists {S : Set E} (hSn : S.Nonempty)
    (hSd : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1) :
    ∃ K ∈ completionFamily S, ∀ A ∈ completionFamily S, ∀ B ∈ completionFamily S,
      ∀ t : ℝ, 0<t → t<1 →
        support (K : Set E)=(1-t) • support (A : Set E)+t • support (B : Set E) → A=B := by
  let H := (fun K : Bodies E => support (K : Set E)) '' completionFamily S
  have hHc : IsCompact H := (completionFamily_compact hSn).image body_support_continuous
  have hHn : H.Nonempty := (completionFamily_nonempty hSn hSd).image _
  obtain ⟨f,hf⟩:=hHc.extremePoints_nonempty hHn
  obtain ⟨K,hK,rfl⟩:=hf.1
  refine ⟨K,hK,?_⟩
  intro A hA B hB t ht0 ht1 he
  have hAm : support (A : Set E) ∈ H := ⟨A,hA,rfl⟩
  have hBm : support (B : Set E) ∈ H := ⟨B,hB,rfl⟩
  have hseg : support (K : Set E) ∈ openSegment ℝ (support (A : Set E)) (support (B : Set E)) :=
    ⟨1-t,t,by linarith,ht0,by ring,he.symm⟩
  obtain ⟨h1,h2⟩ := (mem_extremePoints.mp hf).2 _ hAm _ hBm hseg
  exact bodies_eq_of_support hA.2.1 hB.2.1 (h1.trans h2.symm)
end Proper

end WidthResearch


/-! Assembled after Family.lean. The unit-edge equality propagation is the
mechanism in Ryan Hynd, On Extreme Constant Width Bodies in R3, Section2,
Discrete Comput Geom76(2026),838-865, DOI10.1007/s00454-025-00779-6,
REFEREED. This newly written completion-face argument is an ingredient of
our candidate refutation, not a proof of the whole target. -/
namespace WidthResearch
open Set TopologicalSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def CW (K : Set E) : Prop := K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧
  ∀ u : E, ‖u‖=1 → support K u+support K (-u)=1

noncomputable def shift (K : Set E) (v : E) : Set E := (fun x => x+v) '' K

def ExtremeCW (K : Set E) : Prop := ∀ t A B, 0<t → t<1 →
  CW A → CW B → mix (1-t) t A B=K → ∃ z, shift A z=B

lemma support_shift {K : Set E} (hK : IsCompact K) (hKn : K.Nonempty) (v u : E) :
    support (shift K v) u=support K u+inner ℝ u v := by
  obtain ⟨p,hp,he,hm⟩:=support_attained hK hKn u
  have hpv : p+v ∈ shift K v := ⟨p,hp,rfl⟩
  have hmax : ∀ x ∈ shift K v, inner ℝ u x ≤ inner ℝ u (p+v) := by
    rintro x ⟨y,hy,rfl⟩
    simp only [inner_add_right]
    linarith [hm y hy]
  rw [support_eq_of_max hpv hmax,inner_add_right,he]

lemma cw_shift {K : Set E} (hK : CW K) (v : E) : CW (shift K v) := by
  refine ⟨hK.1.image _,hK.2.1.image (by fun_prop),?_,?_⟩
  · intro x hx y hy a b ha hb hab
    obtain ⟨x,hx,rfl⟩:=hx
    obtain ⟨y,hy,rfl⟩:=hy
    refine ⟨a • x+b • y,hK.2.2.1 hx hy ha hb hab,?_⟩
    calc
      _ = (a • x+b • y)+(a+b) • v := by rw [hab,one_smul]
      _ = _ := by module
  · intro u hu
    rw [support_shift hK.2.1 hK.1,support_shift hK.2.1 hK.1,inner_neg_left]
    have h:=hK.2.2.2 u hu
    linarith

omit [InnerProductSpace ℝ E] in
lemma closure_diameter {T : Set E} (hdiam : ∀ x ∈ T, ∀ y ∈ T, ‖x-y‖≤1) :
    ∀ x ∈ closure T, ∀ y ∈ closure T, ‖x-y‖≤1 := by
  have hfirst (y : E) (hy : y ∈ T) : ∀ x ∈ closure T, ‖x-y‖≤1 := by
    exact closure_minimal (fun x hx => hdiam x hx y hy)
      (isClosed_le ((continuous_id.sub continuous_const).norm) continuous_const)
  intro x hx
  exact closure_minimal (fun y hy => hfirst y hy x hx)
    (isClosed_le ((continuous_const.sub continuous_id).norm) continuous_const)

omit [InnerProductSpace ℝ E] in
lemma shift_eq_of_shift_eq {A B : Set E} {v w : E}
    (he : shift A (-v)=shift B (-w)) : shift A (w-v)=B := by
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩
    have ham : a+(-v) ∈ shift B (-w) := he ▸ (show a+(-v) ∈ shift A (-v) from ⟨a,ha,rfl⟩)
    obtain ⟨b,hb,hbE⟩:=ham
    change b+(-w)=a+(-v) at hbE
    have hEq : a+(w-v)=b := by
      calc
        _ = (a+(-v))+w := by module
        _ = (b+(-w))+w := by rw [hbE]
        _ = b := by module
    change a+(w-v) ∈ B
    rw [hEq]
    exact hb
  · intro hx
    have hxm : x+(-w) ∈ shift A (-v) := he.symm ▸ (show x+(-w) ∈ shift B (-w) from ⟨x,hx,rfl⟩)
    obtain ⟨a,ha,haE⟩:=hxm
    change a+(-v)=x+(-w) at haE
    refine ⟨a,ha,?_⟩
    change a+(w-v)=x
    calc
      _ = (a+(-v))+w := by module
      _ = (x+(-w))+w := by rw [haE]
      _ = x := by module

section Proper
variable [ProperSpace E]

lemma extreme_completion_of_network {V : Type*} [Nonempty V] (s : V → E)
    (hdiam : ∀ i j, ‖s i-s j‖≤1)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => ‖s i-s j‖=1) i j) :
    ∃ K : Set E, CW K ∧ closure (range s) ⊆ K ∧ ExtremeCW K := by
  classical
  let S := closure (range s)
  have hSn : S.Nonempty := (range_nonempty s).mono subset_closure
  have hSd : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖≤1 := by
    apply closure_diameter
    rintro x ⟨i,rfl⟩ y ⟨j,rfl⟩
    exact hdiam i j
  obtain ⟨K,hKF,hExt⟩:=extreme_completion_exists hSn hSd
  have hKC : CW (K : Set E) := ⟨K.nonempty,K.isCompact,hKF.2.1,hKF.2.2⟩
  refine ⟨(K : Set E),hKC,hKF.1,?_⟩
  intro t A B ht0 ht1 hA hB hmix
  have hsK (i : V) : s i ∈ (K : Set E) := hKF.1 (subset_closure (mem_range_self i))
  have hrep : ∀ i, ∃ x ∈ A, ∃ y ∈ B, s i=(1-t) • x+t • y := by
    intro i
    have hi:=hsK i
    rw [← hmix] at hi
    exact hi
  obtain ⟨v,w,hzero,hv,hw⟩:=network_offsets s (by linarith : 0<1-t) ht0 (by ring)
    hconn (fun _ _ h => h) A B
    (diameter_of_width hA.2.1 hA.1 hA.2.2.2)
    (diameter_of_width hB.2.1 hB.1 hB.2.2.2) hrep
  have hAc:=cw_shift hA (-v)
  have hBc:=cw_shift hB (-w)
  have hSA : S ⊆ shift A (-v) := by
    apply closure_minimal ?_ hAc.2.1.isClosed
    rintro x ⟨i,rfl⟩
    exact ⟨s i+v,hv i,by simp⟩
  have hSB : S ⊆ shift B (-w) := by
    apply closure_minimal ?_ hBc.2.1.isClosed
    rintro x ⟨i,rfl⟩
    exact ⟨s i+w,hw i,by simp⟩
  let A0 : Bodies E := ⟨⟨shift A (-v),hAc.2.1⟩,hAc.1⟩
  let B0 : Bodies E := ⟨⟨shift B (-w),hBc.2.1⟩,hBc.1⟩
  have hAF : A0 ∈ completionFamily S := ⟨hSA,hAc.2.2.1,hAc.2.2.2⟩
  have hBF : B0 ∈ completionFamily S := ⟨hSB,hBc.2.2.1,hBc.2.2.2⟩
  have he : support (K : Set E)=(1-t) • support (A0 : Set E)+t • support (B0 : Set E) := by
    ext u
    change support (K : Set E) u=(1-t)*support (shift A (-v)) u+t*support (shift B (-w)) u
    rw [support_shift hA.2.1 hA.1,support_shift hB.2.1 hB.1]
    have hk : support (K : Set E) u=(1-t)*support A u+t*support B u := by
      rw [← hmix]
      exact support_mix hA.2.1 hA.1 hB.2.1 hB.1 (by linarith) ht0.le u
    have hz:=congrArg (fun z : E => inner ℝ u z) hzero
    simp only [inner_add_right,real_inner_smul_right,inner_zero_right] at hz
    simp only [inner_neg_right]
    nlinarith
  have heq := hExt A0 hAF B0 hBF t ht0 ht1 he
  have hsets : shift A (-v)=shift B (-w) := congrArg (fun K : Bodies E => (K : Set E)) heq
  exact ⟨w-v,shift_eq_of_shift_eq hsets⟩
end Proper
end WidthResearch

/-! Assembled with the research library. Own Voronoi-partner core geometry.
No whole-root proof is claimed. -/
namespace WidthResearch
open Set Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure CapNetData (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  X : Set E
  F : Set E
  P : Set E
  e : E
  compactX : IsCompact X
  closedF : IsClosed F
  nonemptyF : F.Nonempty
  subP : P ⊆ X \ F
  separated : RelSeparated F P
  cover : ∀ x ∈ X \ F, ∃ p ∈ P, dist x p < infDist x F/10
  preconnected : IsPreconnected (X \ F)
  nonemptyO : (X \ F).Nonempty
  unitX : ∀ x ∈ X, ‖x‖=1
  capX : ∀ x ∈ X, ‖x-e‖≤1/4

namespace CapNetData
variable (D : CapNetData E)
abbrev O := D.X \ D.F
abbrev Edge := {pq : D.P × D.P //
  (vcell D.O D.P pq.1 ∩ vcell D.O D.P pq.2).Nonempty}

noncomputable def center (edge : D.Edge) : D.O := Classical.choose edge.property
lemma center_cells (edge : D.Edge) :
    D.center edge ∈ vcell D.O D.P edge.val.1 ∩ vcell D.O D.P edge.val.2 :=
  Classical.choose_spec edge.property

noncomputable def partner (edge : D.Edge) : E :=
  (-partnerRadius (inner ℝ (D.center edge : E) (edge.val.1 : E))) • (D.center edge : E)

lemma punit (p : D.P) : ‖(p : E)‖=1 := D.unitX p (D.subP p.property).1
lemma wunit (edge : D.Edge) : ‖(D.center edge : E)‖=1 := D.unitX _ (D.center edge).property.1

lemma chord_dot {w p q : E} (hw : ‖w‖=1) (hp : ‖p‖=1) (hq : ‖q‖=1)
    (hd : dist w p ≤ dist w q) : inner ℝ w q ≤ inner ℝ w p := by
  have hs := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hd
  simp only [dist_eq_norm, norm_sub_sq_real, hw,hp,hq] at hs
  linarith

lemma center_dot_max (edge : D.Edge) (q : D.P) :
    inner ℝ (D.center edge : E) (q : E) ≤
      inner ℝ (D.center edge : E) (edge.val.1 : E) := by
  apply chord_dot (D.wunit edge) (D.punit edge.val.1) (D.punit q)
  exact (D.center_cells edge).1 q q.property

lemma center_dot_tie (edge : D.Edge) :
    inner ℝ (D.center edge : E) (edge.val.2 : E)=
      inner ℝ (D.center edge : E) (edge.val.1 : E) := by
  apply le_antisymm (D.center_dot_max edge edge.val.2)
  apply chord_dot (D.wunit edge) (D.punit edge.val.2) (D.punit edge.val.1)
  exact (D.center_cells edge).2 edge.val.1 edge.val.1.property

lemma center_dot_bounds (edge : D.Edge) :
    7/8 ≤ inner ℝ (D.center edge : E) (edge.val.1 : E) ∧
      inner ℝ (D.center edge : E) (edge.val.1 : E) ≤ 1 := by
  constructor
  · exact cap_dot_lower (D.wunit edge) (D.punit edge.val.1)
      (D.capX _ (D.center edge).property.1) (D.capX _ (D.subP edge.val.1.property).1)
  · have h:=real_inner_le_norm (D.center edge : E) (edge.val.1 : E)
    simpa only [D.wunit edge,D.punit edge.val.1,one_mul] using h

lemma partner_north_edge (edge : D.Edge) :
    ‖D.partner edge-(1/2 : ℝ) • (edge.val.1 : E)‖=1 :=
  partner_unit_edge (D.wunit edge) (D.punit edge.val.1) rfl

lemma partner_other_edge (edge : D.Edge) :
    ‖D.partner edge-(1/2 : ℝ) • (edge.val.2 : E)‖=1 :=
  partner_unit_edge (D.wunit edge) (D.punit edge.val.2) (D.center_dot_tie edge)

lemma partner_compatible_north (edge : D.Edge) (q : D.P) :
    ‖D.partner edge-(1/2 : ℝ) • (q : E)‖≤1 := by
  exact partner_compatible (D.wunit edge) (D.punit q)
    (by have h:=D.center_dot_bounds edge; linarith) (D.center_dot_max edge q)

lemma partner_compatible_south (edge : D.Edge) (q : D.P) :
    ‖D.partner edge-(- (1/2 : ℝ)) • (q : E)‖≤1 := by
  have hlo := cap_dot_lower (D.wunit edge) (D.punit q)
    (D.capX _ (D.center edge).property.1) (D.capX _ (D.subP q.property).1)
  have ht:=D.center_dot_bounds edge
  have hdot : inner ℝ (D.center edge : E) (- (q : E)) ≤
      inner ℝ (D.center edge : E) (edge.val.1 : E) := by
    rw [inner_neg_right]
    linarith
  have h:=partner_compatible (D.wunit edge) (by simpa using D.punit q)
    (by linarith : 0 ≤ inner ℝ (D.center edge : E) (edge.val.1 : E)) hdot
  simpa only [partner,smul_neg,neg_smul] using h

lemma partner_cluster (edge : D.Edge) :
    ‖D.partner edge-(- (1/2 : ℝ)) • D.e‖≤9/40 := by
  obtain ⟨hlo,hhi⟩:=D.center_dot_bounds edge
  exact partner_near_south (D.wunit edge) (D.capX _ (D.center edge).property.1) hlo hhi

lemma partner_partner (i j : D.Edge) : ‖D.partner i-D.partner j‖≤1 := by
  have hi:=D.partner_cluster i
  have hj:=D.partner_cluster j
  have htri:=norm_sub_le_norm_sub_add_norm_sub (D.partner i) ((-(1/2 : ℝ)) • D.e) (D.partner j)
  rw [norm_sub_rev ((-(1/2 : ℝ)) • D.e) (D.partner j)] at htri
  linarith

abbrev Node := D.P ⊕ (D.P ⊕ D.Edge)

noncomputable def position : D.Node → E
  | Sum.inl p => (1/2 : ℝ) • (p : E)
  | Sum.inr (Sum.inl p) => (-(1/2 : ℝ)) • (p : E)
  | Sum.inr (Sum.inr edge) => D.partner edge

lemma nonemptyP : D.P.Nonempty := by
  obtain ⟨x,hx⟩:=D.nonemptyO
  obtain ⟨p,hp,_⟩:=D.cover x hx
  exact ⟨p,hp⟩

noncomputable instance nodeNonempty : Nonempty D.Node := by
  obtain ⟨p,hp⟩:=D.nonemptyP
  exact ⟨Sum.inl ⟨p,hp⟩⟩

lemma north_norm (p : D.P) : ‖D.position (Sum.inl p)‖=1/2 := by
  change ‖(1/2 : ℝ) • (p : E)‖=1/2
  rw [norm_smul,Real.norm_eq_abs,D.punit p]
  norm_num

lemma south_norm (p : D.P) : ‖D.position (Sum.inr (Sum.inl p))‖=1/2 := by
  change ‖(-(1/2 : ℝ)) • (p : E)‖=1/2
  rw [norm_smul,Real.norm_eq_abs,D.punit p]
  norm_num

omit [InnerProductSpace ℝ E] in
lemma half_pair {a b : E} (ha : ‖a‖=1/2) (hb : ‖b‖=1/2) : ‖a-b‖≤1 := by
  have h:=norm_sub_le a b
  rw [ha,hb] at h
  linarith

lemma position_diameter (i j : D.Node) : ‖D.position i-D.position j‖≤1 := by
  rcases i with p | i
  · rcases j with q | j
    · exact half_pair (D.north_norm p) (D.north_norm q)
    · rcases j with q | edge
      · exact half_pair (D.north_norm p) (D.south_norm q)
      · rw [norm_sub_rev]
        exact D.partner_compatible_north edge p
  · rcases i with p | edge
    · rcases j with q | j
      · exact half_pair (D.south_norm p) (D.north_norm q)
      · rcases j with q | edge
        · exact half_pair (D.south_norm p) (D.south_norm q)
        · rw [norm_sub_rev]
          exact D.partner_compatible_south edge p
    · rcases j with q | j
      · exact D.partner_compatible_north edge q
      · rcases j with q | edge'
        · exact D.partner_compatible_south edge q
        · exact D.partner_partner edge edge'

lemma north_path (p q : D.P) :
    Relation.ReflTransGen (fun i j : D.Node => ‖D.position i-D.position j‖=1)
      (Sum.inl p) (Sum.inl q) := by
  have hpq:=relative_voronoi_connected D.compactX D.closedF D.nonemptyF
    D.subP D.separated D.cover D.preconnected p q
  induction hpq with
  | refl => exact Relation.ReflTransGen.refl
  | @tail j k hpath hr ih =>
    let edge : D.Edge := ⟨(j,k),hr⟩
    have h1 : ‖D.position (Sum.inl j)-D.position (Sum.inr (Sum.inr edge))‖=1 := by
      rw [norm_sub_rev]
      exact D.partner_north_edge edge
    have h2 : ‖D.position (Sum.inr (Sum.inr edge))-D.position (Sum.inl k)‖=1 :=
      D.partner_other_edge edge
    have hstep : Relation.ReflTransGen (fun i j : D.Node => ‖D.position i-D.position j‖=1)
        (Sum.inl j) (Sum.inl k) :=
      (Relation.ReflTransGen.single (r := fun i j : D.Node => ‖D.position i-D.position j‖=1) h1).trans
        (Relation.ReflTransGen.single h2)
    exact ih.trans hstep

lemma node_to_north (i : D.Node) : ∃ p : D.P,
    Relation.ReflTransGen (fun i j : D.Node => ‖D.position i-D.position j‖=1)
      i (Sum.inl p) := by
  rcases i with p | i
  · exact ⟨p,Relation.ReflTransGen.refl⟩
  · rcases i with p | edge
    · refine ⟨p,Relation.ReflTransGen.single ?_⟩
      change ‖(-(1/2 : ℝ)) • (p : E)-(1/2 : ℝ) • (p : E)‖=1
      have he : (-(1/2 : ℝ)) • (p : E)-(1/2 : ℝ) • (p : E)=-(p : E) := by module
      rw [he,norm_neg,D.punit p]
    · exact ⟨edge.val.1,Relation.ReflTransGen.single (D.partner_north_edge edge)⟩

lemma position_connected (i j : D.Node) :
    Relation.ReflTransGen (fun i j : D.Node => ‖D.position i-D.position j‖=1) i j := by
  let : Std.Symm (fun i j : D.Node => ‖D.position i-D.position j‖=1) :=
    ⟨fun i j h => by rw [norm_sub_rev]; exact h⟩
  obtain ⟨p,hp⟩:=D.node_to_north i
  obtain ⟨q,hq⟩:=D.node_to_north j
  exact hp.trans ((D.north_path p q).trans (Std.Symm.symm _ _ hq))

lemma north_contact {f : E} (hf : f ∈ D.F) (hfo : f ∈ closure D.O) :
    (1/2 : ℝ) • f ∈ closure (range D.position) := by
  have hfp:=closure_net_contacts D.cover hf hfo
  have hi : (1/2 : ℝ) • f ∈ closure ((fun x : E => (1/2 : ℝ) • x) '' D.P) :=
    image_closure_subset_closure_image (by fun_prop) ⟨f,hfp,rfl⟩
  apply closure_mono ?_ hi
  rintro x ⟨p,hp,rfl⟩
  exact ⟨Sum.inl ⟨p,hp⟩,rfl⟩

lemma south_contact {f : E} (hf : f ∈ D.F) (hfo : f ∈ closure D.O) :
    (-(1/2 : ℝ)) • f ∈ closure (range D.position) := by
  have hfp:=closure_net_contacts D.cover hf hfo
  have hi : (-(1/2 : ℝ)) • f ∈ closure ((fun x : E => (-(1/2 : ℝ)) • x) '' D.P) :=
    image_closure_subset_closure_image (by fun_prop) ⟨f,hfp,rfl⟩
  apply closure_mono ?_ hi
  rintro x ⟨p,hp,rfl⟩
  exact ⟨Sum.inr (Sum.inl ⟨p,hp⟩),rfl⟩

lemma extreme_contact_completion [ProperSpace E] :
    ∃ K : Set E, CW K ∧ ExtremeCW K ∧
      ∀ f ∈ D.F, f ∈ closure D.O →
        (1/2 : ℝ) • f ∈ K ∧ (-(1/2 : ℝ)) • f ∈ K := by
  obtain ⟨K,hK,hSK,hExt⟩:=extreme_completion_of_network D.position
    D.position_diameter D.position_connected
  refine ⟨K,hK,hExt,?_⟩
  intro f hf hfo
  exact ⟨hSK (D.north_contact hf hfo),hSK (D.south_contact hf hfo)⟩

end CapNetData
end WidthResearch



/-! Own normalized planar chart and fat-dust complement. Research only. -/
namespace WidthResearch
open Set
abbrev Space3 := EuclideanSpace ℝ (Fin 3)

noncomputable def lift3 (x : ℝ × ℝ) : Space3 := WithLp.toLp 2 ![x.1,x.2,1]
noncomputable def normal3 (x : ℝ × ℝ) : Space3 := ‖lift3 x‖⁻¹ • lift3 x
noncomputable def north3 : Space3 := lift3 (0,0)

@[simp] lemma lift3_0 (x : ℝ × ℝ) : lift3 x 0=x.1 := rfl
@[simp] lemma lift3_1 (x : ℝ × ℝ) : lift3 x 1=x.2 := rfl
@[simp] lemma lift3_2 (x : ℝ × ℝ) : lift3 x 2=1 := rfl

lemma norm_lift3_sq (x : ℝ × ℝ) : ‖lift3 x‖^2=x.1^2+x.2^2+1 := by
  simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
  ring

lemma norm_lift3_ge (x : ℝ × ℝ) : 1 ≤ ‖lift3 x‖ := by
  have h:=norm_lift3_sq x
  nlinarith [sq_nonneg x.1,sq_nonneg x.2,norm_nonneg (lift3 x)]

lemma norm_lift3_pos (x : ℝ × ℝ) : 0 < ‖lift3 x‖ := by have h:=norm_lift3_ge x; linarith

lemma normal3_apply (x : ℝ × ℝ) (i : Fin 3) : normal3 x i=‖lift3 x‖⁻¹*(lift3 x i) := rfl

lemma normal3_unit (x : ℝ × ℝ) : ‖normal3 x‖=1 := by
  rw [normal3,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_lift3_pos x)),
    inv_mul_cancel₀ (ne_of_gt (norm_lift3_pos x))]

lemma lift3_continuous : Continuous lift3 := by
  unfold lift3
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> fun_prop

lemma normal3_continuous : Continuous normal3 :=
  (lift3_continuous.norm.inv₀ (fun x => ne_of_gt (norm_lift3_pos x))).smul lift3_continuous

lemma normal3_injective : Function.Injective normal3 := by
  intro x y h
  have h2:=congrArg (fun z : Space3 => z 2) h
  simp only [normal3_apply,lift3_2,mul_one] at h2
  have hr : ‖lift3 x‖=‖lift3 y‖ := inv_injective h2
  have h0:=congrArg (fun z : Space3 => z 0) h
  have h1:=congrArg (fun z : Space3 => z 1) h
  simp only [normal3_apply,lift3_0,hr] at h0
  simp only [normal3_apply,lift3_1,hr] at h1
  have hn : ‖lift3 y‖⁻¹≠0 := inv_ne_zero (ne_of_gt (norm_lift3_pos y))
  exact Prod.ext (mul_left_cancel₀ hn h0) (mul_left_cancel₀ hn h1)

lemma north3_unit : ‖north3‖=1 := by
  have h:=norm_lift3_sq (0,0)
  change ‖lift3 (0,0)‖=1
  norm_num at h
  rcases h with h | h
  · exact h
  · have hn:=norm_nonneg (lift3 (0,0)); linarith

lemma inner_normal3_north (x : ℝ × ℝ) : inner ℝ (normal3 x) north3=‖lift3 x‖⁻¹ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_succ,
    normal3,north3,lift3]

lemma normal3_cap {x : ℝ × ℝ}
    (hx : x ∈ Icc (-(1/16 : ℝ)) (1/16) ×ˢ Icc (-(1/16 : ℝ)) (1/16)) :
    ‖normal3 x-north3‖≤1/4 := by
  have h0:=mul_nonneg (sub_nonneg.mpr hx.1.2) (by linarith [hx.1.1] : 0 ≤ x.1+1/16)
  have h1:=mul_nonneg (sub_nonneg.mpr hx.2.2) (by linarith [hx.2.1] : 0 ≤ x.2+1/16)
  have hs:=norm_lift3_sq x
  have hg:=norm_lift3_ge x
  have hr : ‖lift3 x‖ ≤ 32/31 := by nlinarith [sq_nonneg (‖lift3 x‖-1)]
  have hi : (31/32 : ℝ) ≤ ‖lift3 x‖⁻¹ := by
    have hmul:=mul_inv_cancel₀ (ne_of_gt (norm_lift3_pos x))
    have hi0 : 0 ≤ ‖lift3 x‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
    have hprod:=mul_nonneg (sub_nonneg.mpr hr) hi0
    nlinarith
  have hn:=norm_sub_sq_real (normal3 x) north3
  rw [normal3_unit,north3_unit,inner_normal3_north] at hn
  nlinarith [norm_nonneg (normal3 x-north3)]

lemma dust_complement_preconnected {C : Set ℝ} (h0 : (0 : ℝ) ∉ C) {r : ℝ} (hr : 0<r) :
    IsPreconnected ((Ioo (-r) r ×ˢ Ioo (-r) r) \ (C ×ˢ C)) := by
  let I := Ioo (-r) r
  have h0I : (0 : ℝ) ∈ I := by constructor <;> linarith
  have hIc : IsPreconnected I := isPreconnected_Ioo
  apply isPreconnected_of_forall ((0 : ℝ),0)
  intro z hz
  change z ∈ (I ×ˢ I) \ (C ×ˢ C) at hz
  by_cases hx : z.1 ∈ C
  · have hy : z.2 ∉ C := fun hy => hz.2 ⟨hx,hy⟩
    let T := (I ×ˢ {z.2}) ∪ ({0} ×ˢ I)
    refine ⟨T,?_,?_,?_,?_⟩
    · rintro p (hp | hp)
      · refine ⟨⟨hp.1,by simpa only [mem_singleton_iff.mp hp.2] using hz.1.2⟩,?_⟩
        intro hpC
        exact hy (by simpa only [mem_singleton_iff.mp hp.2] using hpC.2)
      · have hp0 : p.1=0 := hp.1
        refine ⟨⟨by simpa only [hp0] using h0I,hp.2⟩,?_⟩
        intro hpC
        exact h0 (by simpa only [hp0] using hpC.1)
    · exact Or.inr ⟨rfl,h0I⟩
    · exact Or.inl ⟨hz.1.1,rfl⟩
    · exact (hIc.prod isPreconnected_singleton).union' ⟨(0,z.2),⟨h0I,rfl⟩,⟨rfl,hz.1.2⟩⟩
        (isPreconnected_singleton.prod hIc)
  · let T := ({z.1} ×ˢ I) ∪ (I ×ˢ {0})
    refine ⟨T,?_,?_,?_,?_⟩
    · rintro p (hp | hp)
      · have hpz : p.1=z.1 := hp.1
        refine ⟨⟨by simpa only [hpz] using hz.1.1,hp.2⟩,?_⟩
        intro hpC
        exact hx (by simpa only [hpz] using hpC.1)
      · have hp0 : p.2=0 := hp.2
        refine ⟨⟨hp.1,by simpa only [hp0] using h0I⟩,?_⟩
        intro hpC
        exact h0 (by simpa only [hp0] using hpC.2)
    · exact Or.inr ⟨h0I,rfl⟩
    · exact Or.inl ⟨rfl,hz.1.2⟩
    · exact (isPreconnected_singleton.prod hIc).union' ⟨(z.1,0),⟨rfl,h0I⟩,⟨hz.1.1,rfl⟩⟩
        (hIc.prod isPreconnected_singleton)

end WidthResearch

/-! Assembled after Chart.lean. Own actual fat-contact construction.
No whole-root proof is claimed until the Hessian and measure gates close. -/
namespace WidthResearch
open Set
noncomputable def closedBox3 : Set (ℝ × ℝ) :=
  Icc (-(1/16 : ℝ)) (1/16) ×ˢ Icc (-(1/16 : ℝ)) (1/16)
noncomputable def openBox3 : Set (ℝ × ℝ) :=
  Ioo (-(1/16 : ℝ)) (1/16) ×ˢ Ioo (-(1/16 : ℝ)) (1/16)
noncomputable def capSquare : Set Space3 := normal3 '' closedBox3
noncomputable def dustBoundary (C : Set ℝ) : Set Space3 :=
  normal3 '' ((closedBox3 \ openBox3) ∪ (C ×ˢ C))

lemma openBox3_subset : openBox3 ⊆ closedBox3 := by
  rintro x ⟨hx,hy⟩
  exact ⟨⟨hx.1.le,hx.2.le⟩,⟨hy.1.le,hy.2.le⟩⟩

lemma capSquare_compact : IsCompact capSquare :=
  (isCompact_Icc.prod isCompact_Icc).image normal3_continuous

lemma dustBoundary_compact {C : Set ℝ} (hC : IsCompact C) : IsCompact (dustBoundary C) := by
  apply IsCompact.image _ normal3_continuous
  exact ((isCompact_Icc.prod isCompact_Icc).diff (isOpen_Ioo.prod isOpen_Ioo)).union (hC.prod hC)

lemma dustBoundary_nonempty (C : Set ℝ) : (dustBoundary C).Nonempty := by
  have hb : ((1/16 : ℝ),0) ∈ closedBox3 \ openBox3 := by norm_num [closedBox3,openBox3]
  exact ⟨normal3 (1/16,0),(1/16,0),Or.inl hb,rfl⟩

lemma capSquare_sdiff_dust (C : Set ℝ) :
    capSquare \ dustBoundary C=normal3 '' (openBox3 \ (C ×ˢ C)) := by
  unfold capSquare dustBoundary
  rw [← image_sdiff normal3_injective]
  congr 1
  ext x
  constructor
  · rintro ⟨hx,hnot⟩
    have hJ : x ∈ openBox3 := by
      by_contra hn
      exact hnot (Or.inl ⟨hx,hn⟩)
    exact ⟨hJ,fun hc => hnot (Or.inr hc)⟩
  · rintro ⟨hx,hnot⟩
    refine ⟨openBox3_subset hx,?_⟩
    rintro (hb | hc)
    · exact hb.2 hx
    · exact hnot hc

lemma small_dust_in_openBox {C : Set ℝ} (hsmall : C ⊆ Icc (1/100 : ℝ) (1/50)) :
    C ×ˢ C ⊆ openBox3 := by
  rintro x ⟨hx,hy⟩
  obtain ⟨hx1,hx2⟩:=hsmall hx
  obtain ⟨hy1,hy2⟩:=hsmall hy
  constructor <;> constructor <;> linarith

lemma dust_contact_closure {C : Set ℝ} (hsmall : C ⊆ Icc (1/100 : ℝ) (1/50))
    (hCi : interior C=∅) {x : ℝ × ℝ} (hx : x ∈ C ×ˢ C) :
    normal3 x ∈ closure (capSquare \ dustBoundary C) := by
  let J := Ioo (-(1/16 : ℝ)) (1/16)
  have hxJ:=small_dust_in_openBox hsmall hx
  have hDense : Dense Cᶜ := interior_eq_empty_iff_dense_compl.mp hCi
  have hxcl : x.1 ∈ closure (J ∩ Cᶜ) := hDense.open_subset_closure_inter isOpen_Ioo hxJ.1
  have hxycl : x ∈ closure ((J ∩ Cᶜ) ×ˢ J) := by
    rw [closure_prod_eq]
    exact ⟨hxcl,subset_closure hxJ.2⟩
  have hsub : (J ∩ Cᶜ) ×ˢ J ⊆ openBox3 \ (C ×ˢ C) := by
    rintro y ⟨⟨hyJ,hyC⟩,hzJ⟩
    exact ⟨⟨hyJ,hzJ⟩,fun h => hyC h.1⟩
  have hxO:=closure_mono hsub hxycl
  rw [capSquare_sdiff_dust]
  exact image_closure_subset_closure_image normal3_continuous ⟨x,hxO,rfl⟩

lemma fat_contact_body {C : Set ℝ} (hCc : IsCompact C) (hCi : interior C=∅)
    (hsmall : C ⊆ Icc (1/100 : ℝ) (1/50)) :
    ∃ K : Set Space3, CW K ∧ ExtremeCW K ∧
      ∀ x ∈ C ×ˢ C, (1/2 : ℝ) • normal3 x ∈ K ∧ (-(1/2 : ℝ)) • normal3 x ∈ K := by
  have h0C : (0 : ℝ) ∉ C := by intro h; have hh:=hsmall h; linarith [hh.1]
  have hFc : IsClosed (dustBoundary C) := (dustBoundary_compact hCc).isClosed
  obtain ⟨P,hP,hsep,hcover⟩:=exists_relative_net capSquare (dustBoundary C) hFc (dustBoundary_nonempty C)
  have hconn : IsPreconnected (capSquare \ dustBoundary C) := by
    rw [capSquare_sdiff_dust]
    exact (dust_complement_preconnected h0C (by norm_num : (0 : ℝ)<1/16)).image
      normal3 normal3_continuous.continuousOn
  have hOn : (capSquare \ dustBoundary C).Nonempty := by
    rw [capSquare_sdiff_dust]
    refine ⟨normal3 (0,0),(0,0),?_,rfl⟩
    refine ⟨?_,fun h => h0C h.1⟩
    norm_num [openBox3]
  let D : CapNetData Space3 := {
    X:=capSquare, F:=dustBoundary C, P:=P, e:=north3,
    compactX:=capSquare_compact, closedF:=hFc, nonemptyF:=dustBoundary_nonempty C,
    subP:=hP, separated:=hsep, cover:=hcover, preconnected:=hconn, nonemptyO:=hOn,
    unitX:=by rintro x ⟨z,hz,rfl⟩; exact normal3_unit z,
    capX:=by rintro x ⟨z,hz,rfl⟩; exact normal3_cap hz }
  obtain ⟨K,hK,hExt,hcontact⟩:=D.extreme_contact_completion
  refine ⟨K,hK,hExt,?_⟩
  intro x hx
  have hf : normal3 x ∈ dustBoundary C := ⟨x,Or.inr hx,rfl⟩
  exact hcontact _ hf (dust_contact_closure hsmall hCi hx)

end WidthResearch


/-! Own analytic fat-contact argument. Assembled after Dust.lean. -/
namespace WidthResearch
open Set

lemma cw_contact_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : CW K) {u : E} (hu : ‖u‖=1)
    (hplus : (1/2 : ℝ) • u ∈ K) (hminus : (-(1/2 : ℝ)) • u ∈ K) :
    HasFDerivAt (support K) ((1/2 : ℝ) • innerSL ℝ u) u := by
  apply contact_hasFDerivAt hu
  · intro z
    have h:=le_support hK.2.1 hK.1 hplus z
    rw [real_inner_smul_right,real_inner_comm u z] at h
    exact h
  · intro z
    obtain ⟨p,hp,he,hm⟩:=support_attained hK.2.1 hK.1 z
    have hd:=diameter_of_width hK.2.1 hK.1 hK.2.2.2 p hp _ hminus
    have hd' : ‖p+(1/2 : ℝ) • u‖≤1 := by simpa only [sub_eq_add_neg,neg_smul,neg_neg] using hd
    have hi:=real_inner_le_norm z (p+(1/2 : ℝ) • u)
    rw [inner_add_right,real_inner_smul_right,real_inner_comm u z] at hi
    have hmul:=mul_le_mul_of_nonneg_left hd' (norm_nonneg z)
    rw [he]
    linarith

lemma lift3_differentiable : Differentiable ℝ lift3 := by
  intro x
  apply differentiableAt_euclidean.mpr
  intro i
  fin_cases i
  · change DifferentiableAt ℝ (fun z : ℝ × ℝ => z.1) x; fun_prop
  · change DifferentiableAt ℝ (fun z : ℝ × ℝ => z.2) x; fun_prop
  · change DifferentiableAt ℝ (fun _ : ℝ × ℝ => (1 : ℝ)) x; fun_prop

lemma normal3_differentiable : Differentiable ℝ normal3 := by
  intro x
  have hd:=lift3_differentiable x
  have hn0 : lift3 x ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (norm_lift3_pos x))
  exact ((hd.norm ℝ hn0).inv (ne_of_gt (norm_lift3_pos x))).smul hd

noncomputable def inverse3 (u : Space3) : ℝ × ℝ := (u 0/u 2,u 1/u 2)

lemma inverse3_normal3 (x : ℝ × ℝ) : inverse3 (normal3 x)=x := by
  have hn : ‖lift3 x‖⁻¹≠0 := inv_ne_zero (ne_of_gt (norm_lift3_pos x))
  apply Prod.ext <;> simp [inverse3,normal3_apply] <;> field_simp [ne_of_gt (norm_lift3_pos x)]

lemma inverse3_differentiable (x : ℝ × ℝ) : DifferentiableAt ℝ inverse3 (normal3 x) := by
  have h2 : normal3 x 2≠0 := by
    rw [normal3_apply,lift3_2,mul_one]
    exact inv_ne_zero (ne_of_gt (norm_lift3_pos x))
  unfold inverse3
  fun_prop (disch := assumption)

lemma normal3_fderiv_injective (x : ℝ × ℝ) : Function.Injective (fderiv ℝ normal3 x) := by
  have he : inverse3 ∘ normal3=id := funext inverse3_normal3
  have hc:=fderiv_comp x (inverse3_differentiable x) (normal3_differentiable x)
  rw [he,fderiv_id] at hc
  have hleft : Function.LeftInverse (fderiv ℝ inverse3 (normal3 x)) (fderiv ℝ normal3 x) := by
    intro w
    have h:=congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L w) hc
    simpa only [ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply] using h.symm
  exact hleft.injective

lemma normal3_fderiv_tangent (x w : ℝ × ℝ) :
    inner ℝ (normal3 x) (fderiv ℝ normal3 x w)=0 := by
  have hd:=(normal3_differentiable x).hasFDerivAt.norm_sq
  have he : (fun y : ℝ × ℝ => ‖normal3 y‖^2)=(fun _ => (1 : ℝ)) := by
    funext y
    rw [normal3_unit]
    norm_num
  rw [he] at hd
  have hz:=hd.unique (hasFDerivAt_const (1 : ℝ) x)
  have h:=congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L w) hz
  simp only [smul_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply,
    zero_apply] at h
  simp only [two_smul] at h
  linarith

lemma normal3_fderiv_surj_tangent (x : ℝ × ℝ) {v : Space3}
    (hv : inner ℝ (normal3 x) v=0) : ∃ w : ℝ × ℝ, fderiv ℝ normal3 x w=v := by
  let L := (fderiv ℝ normal3 x).toLinearMap
  let U : Submodule ℝ Space3 := (Submodule.span ℝ {normal3 x})ᗮ
  have hsub : LinearMap.range L ≤ U := by
    rintro v ⟨w,rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (normal3_fderiv_tangent x w)
  have hdimR : Module.finrank ℝ (LinearMap.range L)=2 := by
    have h:=LinearMap.finrank_range_of_inj (f := L) (normal3_fderiv_injective x)
    simpa using h
  let : Fact (Module.finrank ℝ Space3=2+1) := ⟨by simp [Space3]⟩
  have hune : normal3 x ≠ 0 := norm_ne_zero_iff.mp (by rw [normal3_unit]; norm_num)
  have hdimU : Module.finrank ℝ U=2 := Submodule.finrank_orthogonal_span_singleton (n := 2) hune
  have heq : LinearMap.range L=U := Submodule.eq_of_le_of_finrank_eq hsub (hdimR.trans hdimU.symm)
  have hvU : v ∈ U := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hv
  rw [← heq] at hvU
  exact hvU

lemma fat_contact_hessian {C : Set ℝ} (hCp : Perfect C) {K : Set Space3} (hK : CW K)
    (hc : ∀ y ∈ C ×ˢ C, (1/2 : ℝ) • normal3 y ∈ K ∧ (-(1/2 : ℝ)) • normal3 y ∈ K)
    {x : ℝ × ℝ} (hx : x ∈ C ×ˢ C)
    (hH : DifferentiableAt ℝ (fderiv ℝ (support K)) (normal3 x))
    {v : Space3} (hvn : ‖v‖=1) (hvt : inner ℝ (normal3 x) v=0) :
    fderiv ℝ (fderiv ℝ (support K)) (normal3 x) v v=1/2 := by
  let G := fderiv ℝ (support K)
  let J : Space3 →L[ℝ] (Space3 →L[ℝ] ℝ) := (1/2 : ℝ) • innerSL ℝ
  have hfg : EqOn (G ∘ normal3) (J ∘ normal3) (C ×ˢ C) := by
    intro y hy
    exact (cw_contact_hasFDerivAt hK (normal3_unit y) (hc y hy).1 (hc y hy).2).fderiv
  have heq:=perfect_product_fderiv_eq hCp hx hfg
    (hH.comp x (normal3_differentiable x)) (J.differentiableAt.comp x (normal3_differentiable x))
  change fderiv ℝ ((fderiv ℝ (support K)) ∘ normal3) x=fderiv ℝ (J ∘ normal3) x at heq
  rw [fderiv_comp x hH (normal3_differentiable x),
    fderiv_comp x J.differentiableAt (normal3_differentiable x),J.fderiv] at heq
  obtain ⟨w,hw⟩:=normal3_fderiv_surj_tangent x hvt
  have h:=congrArg (fun L : (ℝ × ℝ) →L[ℝ] (Space3 →L[ℝ] ℝ) => L w) heq
  simp only [ContinuousLinearMap.comp_apply,hw] at h
  have hq:=congrArg (fun L : Space3 →L[ℝ] ℝ => L v) h
  change fderiv ℝ (fderiv ℝ (support K)) (normal3 x) v v=((1/2 : ℝ) • innerSL ℝ v) v at hq
  simpa only [smul_apply,innerSL_apply_apply,real_inner_self_eq_norm_sq,hvn,one_pow,mul_one,
    smul_eq_mul] using hq

end WidthResearch


/-! Own positive-cone argument by measure-preserving coordinates, Fubini,
and nonsingular scalar multiplication. Assembled after Hessian.lean. -/
namespace WidthResearch
open Set MeasureTheory
open scoped ENNReal

noncomputable def coord3 (p : ℝ × (ℝ × ℝ)) : Space3 :=
  WithLp.toLp 2 ![p.2.1,p.2.2,p.1]

lemma coord3_measurePreserving : MeasurePreserving coord3 := by
  let eTwo := (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ))
  let eIns := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3)
  have hTwo : MeasurePreserving eTwo.symm :=
    MeasurePreserving.symm eTwo (volume_preserving_finTwoArrow ℝ)
  have hIns : MeasurePreserving eIns.symm :=
    MeasurePreserving.symm eIns (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3))
  have hprod := (MeasurePreserving.id (volume : Measure ℝ)).prod hTwo
  have h := (PiLp.volume_preserving_toLp (Fin 3)).comp (hIns.comp hprod)
  convert h using 1
  funext p
  ext i
  fin_cases i <;> rfl
  all_goals rfl

lemma coord3_smul (t : ℝ) (x : ℝ × ℝ) : coord3 (t,t • x)=t • lift3 x := by
  ext i
  fin_cases i <;> simp [coord3,lift3,PiLp.smul_apply]

lemma ae_meets_positive {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hS : 0<μ S) {P : α → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∃ x ∈ S, P x := by
  by_contra hnone
  push Not at hnone
  have hz : μ {x | ¬P x}=0 := ae_iff.mp hP
  have hsub : S ⊆ {x | ¬P x} := fun x hx => hnone x hx
  exact hS.ne' (measure_mono_null hsub hz)

lemma ae_hits_fat_cone {C : Set ℝ} (hC : 0<volume C)
    {P : Space3 → Prop} (hP : ∀ᵐ z ∂volume, P z) :
    ∃ t ∈ Ioo (1/10 : ℝ) (1/5), ∃ x ∈ C ×ˢ C, P (t • lift3 x) := by
  have hcoord:=coord3_measurePreserving.quasiMeasurePreserving.ae hP
  have hslices : ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)),
      P (coord3 (t,x)) := Measure.ae_ae_of_ae_prod hcoord
  have hI : 0<volume (Ioo (1/10 : ℝ) (1/5)) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  obtain ⟨t,ht,hSlice⟩:=ae_meets_positive hI hslices
  have htne : t≠0 := by linarith [ht.1]
  have hscaled:= (Measure.quasiMeasurePreserving_smul (volume : Measure (ℝ × ℝ)) htne).ae hSlice
  have hCC : 0<volume (C ×ˢ C) := by
    rw [Measure.volume_eq_prod,Measure.prod_prod]
    exact zero_lt_iff.mpr (mul_ne_zero hC.ne' hC.ne')
  obtain ⟨x,hx,hpx⟩:=ae_meets_positive hCC hscaled
  refine ⟨t,ht,x,hx,?_⟩
  rw [coord3_smul] at hpx
  exact hpx

lemma small_lift3_bound {C : Set ℝ} (hsmall : C ⊆ Icc (1/100 : ℝ) (1/50))
    {x : ℝ × ℝ} (hx : x ∈ C ×ˢ C) : ‖lift3 x‖≤2 := by
  obtain ⟨hx1,hx2⟩:=hsmall hx.1
  obtain ⟨hy1,hy2⟩:=hsmall hx.2
  have h0:=mul_nonneg (by linarith : 0≤x.1) (sub_nonneg.mpr hx2)
  have h1:=mul_nonneg (by linarith : 0≤x.2) (sub_nonneg.mpr hy2)
  have hn:=norm_lift3_sq x
  nlinarith [sq_nonneg (‖lift3 x‖-1),norm_lift3_ge x]

lemma small_cone_norm {C : Set ℝ} (hsmall : C ⊆ Icc (1/100 : ℝ) (1/50))
    {x : ℝ × ℝ} (hx : x ∈ C ×ˢ C) {t : ℝ} (ht : t ∈ Ioo (1/10 : ℝ) (1/5)) :
    ‖t • lift3 x‖<1/2 := by
  have hp : 0<t := by linarith [ht.1]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
  have hm:=mul_le_mul_of_nonneg_left (small_lift3_bound hsmall hx) hp.le
  linarith [ht.2]

lemma normalize_cone {x : ℝ × ℝ} {t : ℝ} (ht : 0<t) :
    ‖t • lift3 x‖⁻¹ • (t • lift3 x)=normal3 x := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,smul_smul]
  unfold normal3
  congr 1
  field_simp [ne_of_gt ht,ne_of_gt (norm_lift3_pos x)]

lemma cone_mem_of_contacts {K : Set Space3} (hK : CW K) (h0 : (0 : Space3) ∈ K)
    {C : Set ℝ} (hsmall : C ⊆ Icc (1/100 : ℝ) (1/50))
    (hc : ∀ y ∈ C ×ˢ C, (1/2 : ℝ) • normal3 y ∈ K)
    {x : ℝ × ℝ} (hx : x ∈ C ×ˢ C) {t : ℝ} (ht : t ∈ Ioo (1/10 : ℝ) (1/5)) :
    t • lift3 x ∈ K := by
  have htp : 0<t := by linarith [ht.1]
  let a := 2*t*‖lift3 x‖
  have ha0 : 0≤a := by dsimp [a]; positivity
  have hm:=mul_le_mul_of_nonneg_left (small_lift3_bound hsmall hx) htp.le
  have ha1 : a≤1 := by dsimp [a]; nlinarith [ht.2]
  have hmem:=hK.2.2.1 (hc x hx) h0 ha0 (by linarith : 0≤1-a) (by ring : a+(1-a)=1)
  simp only [smul_zero,add_zero] at hmem
  have he : a • ((1/2 : ℝ) • normal3 x)=t • lift3 x := by
    unfold normal3
    rw [smul_smul,smul_smul]
    congr 1
    dsimp [a]
    field_simp [ne_of_gt (norm_lift3_pos x)]
  rwa [he] at hmem

end WidthResearch

/-! Own proposed whole-root refutation. Assembled after Cone.lean.
This is a research file until the entire compilation and official check pass. -/
namespace WidthResearch
open Set MeasureTheory

noncomputable def BoundaryRadius3 (K : Set Space3) (u : Space3) : Prop :=
  DifferentiableAt ℝ (fderiv ℝ (support K)) u ∧
    ∃ v : Space3, ‖v‖=1 ∧ inner ℝ u v=0 ∧
      let q := fderiv ℝ (fderiv ℝ (support K)) u v v
      q=0 ∨ q=1

lemma fat_contact_not_boundary {C : Set ℝ} (hCp : Perfect C) {K : Set Space3} (hK : CW K)
    (hc : ∀ y ∈ C ×ˢ C, (1/2 : ℝ) • normal3 y ∈ K ∧ (-(1/2 : ℝ)) • normal3 y ∈ K)
    {x : ℝ × ℝ} (hx : x ∈ C ×ˢ C) : ¬BoundaryRadius3 K (normal3 x) := by
  rintro ⟨hH,v,hvn,hvt,hq⟩
  have hhalf:=fat_contact_hessian hCp hK hc hx hH hvn hvt
  change fderiv ℝ (fderiv ℝ (support K)) (normal3 x) v v=0 ∨
    fderiv ℝ (fderiv ℝ (support K)) (normal3 x) v v=1 at hq
  rcases hq with hq | hq <;> linarith

lemma endpoint_necessity_false : ¬ (∀ K : Set Space3, CW K → (interior K).Nonempty →
    ExtremeCW K → ∀ᵐ z ∂(volume.restrict (Metric.ball (0 : Space3) 1)),
      z≠0 ∧ BoundaryRadius3 K (‖z‖⁻¹ • z)) := by
  intro hNecessary
  obtain ⟨C,hCp,hCc,hCi,hsmall,hCv⟩:=exists_fat_perfect
  obtain ⟨K,hK,hExt,hc⟩:=fat_contact_body hCc hCi hsmall
  obtain ⟨x,hx⟩ : C.Nonempty := by
    by_contra hn
    have he : C=∅ := Set.not_nonempty_iff_eq_empty.mp hn
    rw [he,measure_empty] at hCv
    exact (lt_irrefl _ hCv)
  have h0K : (0 : Space3) ∈ K := by
    have hp:=(hc (x,x) ⟨hx,hx⟩).1
    have hm:=(hc (x,x) ⟨hx,hx⟩).2
    have hh:=hK.2.2.1 hp hm (by norm_num : (0 : ℝ)≤1/2) (by norm_num : (0 : ℝ)≤1/2)
      (by norm_num : (1/2 : ℝ)+1/2=1)
    have he : (1/2 : ℝ) • ((1/2 : ℝ) • normal3 (x,x))+
        (1/2 : ℝ) • ((-(1/2 : ℝ)) • normal3 (x,x))=0 := by module
    rwa [he] at hh
  have hKpos : 0<volume K := by
    apply zero_lt_iff.mpr
    intro hz
    have hAE : ∀ᵐ z ∂volume, z ∉ K := ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using hz)
    obtain ⟨t,ht,y,hy,hnot⟩:=ae_hits_fat_cone hCv hAE
    exact hnot (cone_mem_of_contacts hK h0K hsmall (fun y hy => (hc y hy).1) hy ht)
  have hInt : (interior K).Nonempty := by
    by_contra hn
    have he : interior K=∅ := Set.not_nonempty_iff_eq_empty.mp hn
    have hf:=hK.2.2.1.addHaar_frontier volume
    rw [frontier,hK.2.1.isClosed.closure_eq,he,sdiff_empty] at hf
    exact hKpos.ne' hf
  have hAE:=hNecessary K hK hInt hExt
  have hAE' : ∀ᵐ z ∂volume, z ∈ Metric.ball (0 : Space3) 1 →
      z≠0 ∧ BoundaryRadius3 K (‖z‖⁻¹ • z) :=
    (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp hAE
  obtain ⟨t,ht,y,hy,hGood⟩:=ae_hits_fat_cone hCv hAE'
  have hnorm:=small_cone_norm hsmall hy ht
  have hball : t • lift3 y ∈ Metric.ball (0 : Space3) 1 := by
    rw [Metric.mem_ball,dist_zero_right]
    linarith
  have hb:=(hGood hball).2
  rw [normalize_cone (by linarith [ht.1] : 0<t)] at hb
  exact fat_contact_not_boundary hCp hK hc hy hb

end WidthResearch

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2501_16940.main) := by
  intro hMain
  apply WidthResearch.endpoint_necessity_false
  intro K hK hInt hExt
  have hW : OMA.S_arxiv_2501_16940.widthOne K :=
    ⟨hK.2.1,hK.2.2.1,hInt,hK.2.2.2⟩
  have hE : OMA.S_arxiv_2501_16940.extreme K := by
    intro t A B ht0 ht1 hA hB hmix
    have hA' : WidthResearch.CW A :=
      ⟨hA.2.2.1.mono interior_subset,hA.1,hA.2.1,hA.2.2.2⟩
    have hB' : WidthResearch.CW B :=
      ⟨hB.2.2.1.mono interior_subset,hB.1,hB.2.1,hB.2.2.2⟩
    obtain ⟨z,hz⟩:=hExt t A B ht0 ht1 hA' hB' hmix
    exact ⟨z,hz⟩
  have hs : OMA.S_arxiv_2501_16940.support K=WidthResearch.support K := rfl
  simpa only [WidthResearch.BoundaryRadius3,OMA.S_arxiv_2501_16940.boundaryRadius,hs]
    using (hMain K hW).mp hE
