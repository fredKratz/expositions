/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @bufoproover (upstream commit ef3171b86c7a096f7fe5a0534545d57ea2719604).
Proof from @bufoproover (PR #185601, commit e3a4bf6bfe02920959003444001d9f7e89b07a95).
Source: https://github.com/bufoproover/open-math-agents/blob/e3a4bf6bfe02920959003444001d9f7e89b07a95/proofs/arxiv-1904.12223.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_arxiv_1904_12223

namespace OMA.Cone

open OMA.S_arxiv_1904_12223
open scoped BigOperators
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

-- A family of separated angular caps, with strongly separated radial scales.
structure Family (I : Type) where
  e : I → E 5
  q : I → ℝ
  r : I → ℝ
  rank : I → ℕ
  inj : Function.Injective rank
  unit : ∀ i, ‖e i‖ = 1
  qp : ∀ i, 0 < q i
  qle : ∀ i, q i ≤ 1
  sep : ∀ i j, i ≠ j → q i + q j ≤ ‖e i - e j‖
  rp : ∀ i, 0 < r i
  rle : ∀ i, 4 * r i < 1
  step : ∀ i j, rank i < rank j → q j ≤ q i ∧ r j ≤ r i / 128

namespace Family
variable {I : Type} (F : Family I)
noncomputable def a (i : I) := F.q i ^ 2 / 2
noncomputable def b (i : I) := F.a i * F.r i
noncomputable def raw (i : I) (x : E 5) := (1 + F.a i) * inner ℝ (F.e i) x

lemma ap (i : I) : 0 < F.a i := by unfold a; have := F.qp i; positivity
lemma ale (i : I) : F.a i ≤ 1 := by
  unfold a
  nlinarith [F.qle i, F.qp i, mul_nonneg (sub_nonneg.mpr (F.qle i)) (F.qp i).le]
lemma bp (i : I) : 0 < F.b i := mul_pos (F.ap i) (F.rp i)
lemma raw_le (i : I) (x : E 5) : F.raw i x ≤ (1 + F.a i) * ‖x‖ := by
  unfold raw
  exact mul_le_mul_of_nonneg_left (by simpa only [F.unit i, one_mul] using real_inner_le_norm (F.e i) x) (by linarith [F.ap i])

lemma cap (i : I) (x : E 5) (h : ‖x‖ < F.raw i x) : ‖‖x‖⁻¹ • x - F.e i‖ < F.q i := by
  have hx : 0 < ‖x‖ := norm_pos_iff.mpr (by rintro rfl; simp [raw] at h)
  have hn : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx), inv_mul_cancel₀ hx.ne']
  have hh : 1 < (1 + F.a i) * inner ℝ (F.e i) (‖x‖⁻¹ • x) := by
    rw [real_inner_smul_right, ← mul_left_comm, ← div_eq_inv_mul]
    exact (lt_div_iff₀ hx).2 (by simpa [raw] using h)
  have hi : 1 - F.a i < inner ℝ (F.e i) (‖x‖⁻¹ • x) := by
    by_contra! hh'
    have hm := mul_le_mul_of_nonneg_left hh' (show 0 ≤ 1 + F.a i by linarith [F.ap i])
    nlinarith [sq_nonneg (F.a i)]
  have hs := norm_sub_sq_real (‖x‖⁻¹ • x) (F.e i)
  rw [hn, F.unit i, real_inner_comm] at hs
  dsimp [a] at hi
  nlinarith [norm_nonneg (‖x‖⁻¹ • x - F.e i), F.qp i]

lemma unique_cap (i j : I) (x : E 5) (hi : ‖x‖ < F.raw i x) (hj : ‖x‖ < F.raw j x) : i = j := by
  by_contra h
  have hh := dist_triangle (F.e i) (‖x‖⁻¹ • x) (F.e j)
  simp only [dist_eq_norm] at hh
  rw [norm_sub_rev (F.e i) (‖x‖⁻¹ • x)] at hh
  linarith [F.sep i j h, F.cap i x hi, F.cap j x hj]

lemma bounded (c : ℝ) (hc : 0 ≤ c) (x : E 5) : BddAbove (Set.range fun i : I => max ‖x‖ (F.raw i x - c * F.b i)) := by
  refine ⟨2 * ‖x‖, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact max_le (by linarith [norm_nonneg x]) (by nlinarith [F.raw_le i x, mul_nonneg hc (F.bp i).le, mul_nonneg (sub_nonneg.mpr (F.ale i)) (norm_nonneg x)])

variable [Nonempty I]
noncomputable def U (c : ℝ) (x : E 5) := ⨆ i : I, max ‖x‖ (F.raw i x - c * F.b i)
noncomputable def g (x : E 5) := ‖x‖ + F.U 1 x - F.U 2 x

lemma uc (c : ℝ) (hc : 0 ≤ c) : ConvexOn ℝ Set.univ (F.U c) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ s t hs ht hst
  apply ciSup_le
  intro i
  have hx : max ‖x‖ (F.raw i x - c * F.b i) ≤ F.U c x := le_ciSup (F.bounded c hc x) i
  have hy : max ‖y‖ (F.raw i y - c * F.b i) ≤ F.U c y := le_ciSup (F.bounded c hc y) i
  change max ‖s • x + t • y‖ (F.raw i (s • x + t • y) - c * F.b i) ≤ _
  simp only [smul_eq_mul]
  apply max_le
  · calc
      _ ≤ ‖s • x‖ + ‖t • y‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg ht]
        exact add_le_add (mul_le_mul_of_nonneg_left ((le_max_left ..).trans hx) hs) (mul_le_mul_of_nonneg_left ((le_max_left ..).trans hy) ht)
  · have hxy := add_le_add (mul_le_mul_of_nonneg_left ((le_max_right ..).trans hx) hs) (mul_le_mul_of_nonneg_left ((le_max_right ..).trans hy) ht)
    refine le_trans (le_of_eq ?_) hxy
    unfold raw
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linear_combination (c * F.b i) * hst

lemma gdc : IsDC F.g := by
  refine ⟨(fun x => ‖x‖ + F.U 1 x), F.U 2, ?_, F.uc 2 (by norm_num), fun _ => rfl⟩
  exact (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set (E 5)))).add (F.uc 1 (by norm_num))

lemma u_eval (x : E 5) (i : I) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ j, j ≠ i → F.raw j x - c * F.b j ≤ ‖x‖) :
    F.U c x = max ‖x‖ (F.raw i x - c * F.b i) := by
  apply le_antisymm _ (le_ciSup (F.bounded c hc x) i)
  apply ciSup_le
  intro j
  by_cases he : j = i
  · subst j; rfl
  · rw [max_eq_left (h j he)]
    exact le_max_left ..

lemma g_eval (x : E 5) (i : I) (h : ‖x‖ < F.raw i x) :
    F.g x = ‖x‖ + min (F.b i) (max 0 (F.raw i x - ‖x‖ - F.b i)) := by
  have hh (c : ℝ) (hc : 0 ≤ c) : F.U c x = max ‖x‖ (F.raw i x - c * F.b i) := by
    apply F.u_eval x i c hc
    intro j hj
    have ht : F.raw j x ≤ ‖x‖ := le_of_not_gt fun hc => hj (F.unique_cap j i x hc h)
    linarith [mul_nonneg hc (F.bp j).le]
  unfold g
  rw [hh 1 (by norm_num), hh 2 (by norm_num)]
  have hb := (F.bp i).le
  grind

lemma g_base (x : E 5) (h : ∀ i, F.raw i x ≤ ‖x‖) : F.g x = ‖x‖ := by
  have hh (c : ℝ) (hc : 0 ≤ c) : F.U c x = ‖x‖ := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    rw [F.u_eval x i c hc (fun j _ => by linarith [h j, mul_nonneg hc (F.bp j).le])]
    exact max_eq_left (by linarith [h i, mul_nonneg hc (F.bp i).le])
  simp [g, hh 1 (by norm_num), hh 2 (by norm_num)]

lemma g_bounds (x : E 5) : ‖x‖ ≤ F.g x ∧ F.g x ≤ 2 * ‖x‖ := by
  by_cases hh : ∃ i, ‖x‖ < F.raw i x
  · obtain ⟨i, hi⟩ := hh
    rw [F.g_eval x i hi]
    have h := F.raw_le i x
    have hb := F.bp i
    have hN := norm_nonneg x
    have hl := mul_nonneg (sub_nonneg.mpr (F.ale i)) hN
    grind
  · rw [F.g_base x (fun i => le_of_not_gt fun hi => hh ⟨i,hi⟩)]
    constructor <;> linarith [norm_nonneg x]

lemma g_small (i : I) (x : E 5) (hx : ‖x‖ ≤ F.r i) : F.g x ≤ ‖x‖ + F.b i / 128 := by
  by_cases hh : ∃ j, ‖x‖ < F.raw j x
  · obtain ⟨j, hj⟩ := hh
    rw [F.g_eval x j hj]
    by_cases hij : F.rank i < F.rank j
    · obtain ⟨hq, hr⟩ := F.step i j hij
      have ha : F.a j ≤ F.a i := by unfold a; nlinarith [F.qp i, F.qp j]
      have hb : F.b j ≤ F.b i / 128 := by
        unfold b
        calc
          _ ≤ F.a i * (F.r i / 128) := mul_le_mul ha hr (F.rp j).le (F.ap i).le
          _ = _ := by ring
      linarith [min_le_left (F.b j) (max 0 (F.raw j x - ‖x‖ - F.b j))]
    · have hr : F.r i ≤ F.r j := by
        rcases lt_or_eq_of_le (le_of_not_gt hij) with h | h
        · linarith [(F.step j i h).2, F.rp j]
        · rw [F.inj h]
      have hm := mul_le_mul_of_nonneg_left (hx.trans hr) (F.ap j).le
      have hh : F.raw j x - ‖x‖ - F.b j ≤ 0 := by dsimp [b]; linarith [F.raw_le j x]
      rw [max_eq_left hh, min_eq_right (F.bp j).le]
      linarith [F.bp i]
  · rw [F.g_base x (fun j => le_of_not_gt fun hj => hh ⟨j,hj⟩)]
    linarith [F.bp i]

lemma g_peak (i : I) : F.g ((2 * F.r i) • F.e i) = 2 * F.r i + F.b i := by
  let x : E 5 := (2 * F.r i) • F.e i
  have hx : ‖x‖ = 2 * F.r i := by simp [x, norm_smul, F.unit i, Real.norm_eq_abs, abs_of_pos (F.rp i)]
  have hr : F.raw i x = 2 * F.r i + 2 * F.b i := by
    unfold raw
    rw [show x = (2 * F.r i) • F.e i from rfl, real_inner_smul_right, real_inner_self_eq_norm_sq, F.unit i]
    unfold b
    ring
  change F.g x = _
  rw [F.g_eval x i (by rw [hx, hr]; linarith [F.bp i]), hx, hr]
  have h : 2 * F.r i + 2 * F.b i - 2 * F.r i - F.b i = F.b i := by ring
  rw [h, max_eq_right (F.bp i).le, min_self]

end Family

-- Read the distance along the vertical axis. Each scale forces a slope drop.
noncomputable def sn {n : ℕ} (x : E n) (t : ℝ) : E (n+1) := WithLp.toLp 2 (Fin.snoc (WithLp.ofLp x) t)
noncomputable def axis (t : ℝ) : E 6 := sn 0 t
noncomputable def D (g : E 5 → ℝ) (t : ℝ) : ℝ := Metric.infDist (axis t) (euclideanGraph g)
noncomputable def C : ℝ := Real.sqrt 2 / 2
lemma C_sq : C ^ 2 = 1 / 2 := by unfold C; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
lemma C_bounds : 1/2 ≤ C ∧ C ≤ 1 := by
  have h : 0 ≤ C := by unfold C; positivity
  constructor <;> nlinarith [C_sq]

lemma dst (x : E 5) (t v : ℝ) : dist (axis t) (sn x v) ^ 2 = ‖x‖ ^ 2 + (t-v)^2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [axis, sn, Real.norm_eq_abs, sq_abs]
  change (@Fin.snoc 5 (fun _ => ℝ) 0 t (Fin.last 5) - @Fin.snoc 5 (fun _ => ℝ) (WithLp.ofLp x) v (Fin.last 5)) ^ 2 = _
  rw [Fin.snoc_last, Fin.snoc_last]

lemma D_upper (g : E 5 → ℝ) (e : E 5) (he : ‖e‖ = 1)
    (hg : ∀ x, ‖x‖ ≤ g x ∧ g x ≤ 2 * ‖x‖) (t : ℝ) (ht : 0 ≤ t) : D g t ≤ C*t := by
  let x : E 5 := (t/2) • e
  have hx : ‖x‖ = t/2 := by simp [x, norm_smul, he, Real.norm_eq_abs, abs_of_nonneg ht]
  refine (Metric.infDist_le_dist_of_mem (Set.mem_range_self x)).trans ?_
  change dist (axis t) (sn x (g x)) ≤ C*t
  have hd := dst x t (g x)
  rw [hx] at hd
  have hC := C_bounds
  have hsq : (C*t)^2 = t^2/2 := by rw [mul_pow, C_sq]; ring
  have h1 := (hg x).1
  have h2 := (hg x).2
  rw [hx] at h1 h2
  have hb := mul_nonneg (show 0 ≤ t-g x by linarith) (show 0 ≤ g x-t/2 by linarith)
  have hb' := mul_nonneg (show 0 ≤ t/2 by positivity) (show 0 ≤ g x-t/2 by linarith)
  nlinarith [mul_nonneg (show 0 ≤ C by linarith) ht]

lemma D_lower (g : E 5 → ℝ) (t d : ℝ) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hg : ∀ x, ‖x‖ ≤ t → g x ≤ ‖x‖ + d) : C*t-d ≤ D g t := by
  apply (Metric.le_infDist (Set.range_nonempty _)).2
  rintro _ ⟨x, rfl⟩
  change C*t-d ≤ dist (axis t) (sn x (g x))
  have h := dst x t (g x)
  have hnn : 0 ≤ dist (axis t) (sn x (g x)) := dist_nonneg
  have H := C_bounds
  by_cases hx : ‖x‖ ≤ t
  · have hs : (C*(‖x‖ + (t-g x)))^2 ≤ dist (axis t) (sn x (g x))^2 := by
      rw [mul_pow, C_sq, h]
      nlinarith [sq_nonneg (‖x‖ - (t-g x))]
    have hh : C*(‖x‖ + (t-g x)) ≤ dist (axis t) (sn x (g x)) := by nlinarith
    have hb := mul_nonneg (show 0 ≤ C by linarith) (show 0 ≤ ‖x‖ + d - g x by linarith [hg x hx])
    nlinarith [mul_nonneg (show 0 ≤ 1-C by linarith) hd]
  · have hh : ‖x‖ ≤ dist (axis t) (sn x (g x)) := by nlinarith [sq_nonneg (t-g x), norm_nonneg x]
    nlinarith [mul_nonneg (show 0 ≤ 1-C by linarith) ht]

lemma D_peak (g : E 5 → ℝ) (x : E 5) (r b : ℝ) (hr : 0 < r) (hb : 0 ≤ b) (hbr : b ≤ r)
    (hx : ‖x‖ = 2*r) (hg : g x = 2*r+b) : D g (4*r) ≤ C*(4*r)-b/4 := by
  refine (Metric.infDist_le_dist_of_mem (Set.mem_range_self x)).trans ?_
  change dist (axis (4*r)) (sn x (g x)) ≤ _
  rw [hg]
  have hh := dst x (4*r) (2*r+b)
  rw [hx] at hh
  have hcb := C_bounds
  have hs : (C*(4*r)-b/4)^2 = 8*r^2-2*C*r*b+b^2/16 := by
    linear_combination 16*r^2*C_sq
  have h1 := mul_nonneg (sub_nonneg.mpr hbr) hb
  have h2 := mul_nonneg (show 0 ≤ 1-C by linarith) (mul_nonneg hr.le hb)
  have h3 := mul_nonneg (show 0 ≤ C-1/2 by linarith) hr.le
  have hp : 0 ≤ C*(4*r)-b/4 := by nlinarith
  nlinarith

lemma axis_convex (v : E 6 → ℝ) (hv : ConvexOn ℝ Set.univ v) : ConvexOn ℝ Set.univ (fun t => v (axis t)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ s t hs ht hst
  have he : axis (s*x+t*y) = s • axis x + t • axis y := by
    ext j
    refine Fin.lastCases ?_ (fun p => ?_) j
    · change @Fin.snoc 5 (fun _ => ℝ) 0 (s*x+t*y) (Fin.last 5) = s * @Fin.snoc 5 (fun _ => ℝ) 0 x (Fin.last 5) + t * @Fin.snoc 5 (fun _ => ℝ) 0 y (Fin.last 5)
      simp only [Fin.snoc_last]
    · simp [axis, sn]
  simpa only [smul_eq_mul, he] using hv.2 (Set.mem_univ (axis x)) (Set.mem_univ (axis y)) hs ht hst

noncomputable def S (v : ℝ → ℝ) (x y : ℝ) := (v y-v x)/(y-x)
lemma quad_mono {v : ℝ → ℝ} (hv : ConvexOn ℝ Set.univ v) {x y z w : ℝ}
    (hxy : x < y) (hyz : y < z) (hzw : z < w) : S v x y ≤ S v z w := by
  have h := (convexOn_iff_slope_mono_adjacent.mp hv).2
  exact (h (Set.mem_univ x) (Set.mem_univ z) hxy hyz).trans (h (Set.mem_univ y) (Set.mem_univ w) hyz hzw)

lemma defect (f u v : ℝ → ℝ) (hu : ConvexOn ℝ Set.univ u) (he : ∀ t, f t = u t - v t)
    (r a : ℝ) (hr : 0 < r) (ha : 0 ≤ a)
    (h1 : f (r/2) ≤ C*(r/2)) (h2 : C*r-a*r/128 ≤ f r) (h3 : f (4*r) ≤ C*(4*r)-a*r/4) :
    a/20 ≤ S v r (4*r) - S v (r/2) r := by
  have hxy : r/2 < r := by linarith
  have hyz : r < 4*r := by linarith
  have hL : C-a/64 ≤ S f (r/2) r := by
    apply (le_div_iff₀ (sub_pos.mpr hxy)).2
    nlinarith
  have hR : S f r (4*r) ≤ C-31*a/384 := by
    apply (div_le_iff₀ (sub_pos.mpr hyz)).2
    nlinarith
  have HS (x y : ℝ) : S f x y = S u x y - S v x y := by simp only [S, he]; ring
  rw [HS] at hL hR
  have hU : S u (r/2) r ≤ S u r (4*r) :=
    (convexOn_iff_slope_mono_adjacent.mp hu).2 (Set.mem_univ _) (Set.mem_univ _) hxy hyz
  linarith

lemma Family.ddef {I : Type} [Nonempty I] (F : Family I) (u v : ℝ → ℝ)
    (hu : ConvexOn ℝ Set.univ u) (he : ∀ t, D F.g t = u t - v t) (i : I) :
    F.a i / 20 ≤ S v (F.r i) (4 * F.r i) - S v (F.r i / 2) (F.r i) := by
  apply defect (D F.g) u v hu he _ _ (F.rp i) (F.ap i).le
  · exact D_upper F.g (F.e i) (F.unit i) F.g_bounds _ (by linarith [F.rp i])
  · exact D_lower F.g _ (F.b i / 128) (F.rp i).le (by linarith [F.bp i]) (F.g_small i)
  · have hx : ‖(2 * F.r i) • F.e i‖ = 2 * F.r i := by
      simp [norm_smul, F.unit i, Real.norm_eq_abs, abs_of_pos (F.rp i)]
    exact D_peak F.g _ (F.r i) (F.b i) (F.rp i) (F.bp i).le
      (mul_le_of_le_one_left (F.rp i).le (F.ale i)) hx (F.g_peak i)

lemma accumulate (v : ℝ → ℝ) (hv : ConvexOn ℝ Set.univ v) (rr : ℕ → ℝ) (a : ℝ)
    (hpos : ∀ j, 0 < rr j) (hupper : ∀ j, 4*rr j < 1)
    (hsep : ∀ j, 4*rr (j+1) < rr j/2) (N : ℕ)
    (hdef : ∀ j ≤ N, a ≤ S v (rr j) (4*rr j) - S v (rr j/2) (rr j)) :
    (N+1:ℕ)*a ≤ S v 1 2 - S v (-1) 0 := by
  have hh (n : ℕ) (hn : n ≤ N) : (n+1:ℕ)*a ≤ S v (rr 0) (4*rr 0) - S v (rr n/2) (rr n) := by
    induction n with
    | zero => simpa using hdef 0 hn
    | succ n ih =>
      have h := ih (by omega)
      have hh := quad_mono hv (show rr (n+1) < 4*rr (n+1) by linarith [hpos (n+1)]) (hsep n) (show rr n/2 < rr n by linarith [hpos n])
      push_cast at h ⊢
      linarith [hdef (n+1) hn]
  have hl := quad_mono hv (show (-1:ℝ) < 0 by norm_num) (show 0 < rr N/2 by linarith [hpos N]) (show rr N/2 < rr N by linarith [hpos N])
  have hu := quad_mono hv (show rr 0 < 4*rr 0 by linarith [hpos 0]) (hupper 0) (show (1:ℝ) < 2 by norm_num)
  linarith [hh N le_rfl]

-- Each block has m^3 directions of angular radius 1/(64*m).
def m (k : ℕ) : ℕ := 2^k
abbrev I := Σ k : ℕ, Fin (m k ^ 3)
instance : Nonempty I := ⟨⟨0, ⟨0, by decide⟩⟩⟩

noncomputable def digits (k : ℕ) : Fin (m k ^ 3) ≃ (Fin 3 → Fin (m k)) :=
  Fintype.equivOfCardEq (by simp)
noncomputable def tail (i : I) : Fin 4 → ℝ :=
  Fin.cons (1 / (8 * (m i.1 : ℝ))) (fun p => ((digits i.1 i.2 p : ℕ) : ℝ) / (8 * (m i.1 : ℝ)))
noncomputable def dir (i : I) : E 5 :=
  WithLp.toLp 2 (Fin.cons (Real.sqrt (1 - ∑ p, tail i p ^ 2)) (tail i))
noncomputable def q (i : I) : ℝ := 1 / (64 * (m i.1 : ℝ))
def rank (i : I) : ℕ := m i.1 ^ 3 + i.2.val
noncomputable def r (i : I) : ℝ := (1/128 : ℝ) ^ (rank i + 1)

lemma mpos (k : ℕ) : 0 < m k := by unfold m; positivity
lemma mp (k : ℕ) : (0 : ℝ) < m k := by exact_mod_cast mpos k
lemma mstep {k l : ℕ} (h : k < l) : 2 * m k ≤ m l := by
  have hh : (2 : ℕ) ^ (k+1) ≤ 2^l := Nat.pow_le_pow_right (by decide) h
  simpa [m, pow_succ, Nat.mul_comm] using hh
lemma mmono : Monotone m := fun _ _ h => Nat.pow_le_pow_right (by decide) h
lemma qp (i : I) : 0 < q i := by unfold q; have := mp i.1; positivity
lemma qle (i : I) : q i ≤ 1 := by
  have h : (1 : ℝ) ≤ (m i.1 : ℝ) := by exact_mod_cast mpos i.1
  exact (div_le_iff₀ (by have := mp i.1; positivity)).2 (by linarith)
lemma rp (i : I) : 0 < r i := by unfold r; positivity
lemma pow_bound (n : ℕ) : 4 * (1/128 : ℝ)^(n+1) < 1 := by
  rw [pow_succ]
  have hp : (1/128 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith
lemma rle (i : I) : 4 * r i < 1 := pow_bound (rank i)
lemma rank_lt {i j : I} (h : i.1 < j.1) : rank i < rank j := by
  have hc : (2 * m i.1)^3 ≤ (m j.1)^3 := Nat.pow_le_pow_left (mstep h) 3
  rw [show (2 * m i.1)^3 = 8 * m i.1^3 by ring] at hc
  have hi := i.2.isLt
  unfold rank
  omega
lemma rank_inj : Function.Injective rank := by
  intro i j h
  have he : i.1 = j.1 := by
    rcases lt_trichotomy i.1 j.1 with hh | hh | hh
    · exact ((rank_lt hh).ne h).elim
    · exact hh
    · exact ((rank_lt hh).ne h.symm).elim
  cases i with | mk k x =>
  cases j with | mk l y =>
  change k = l at he
  subst l
  congr 1
  apply Fin.ext
  exact Nat.add_left_cancel h
lemma step (i j : I) (h : rank i < rank j) : q j ≤ q i ∧ r j ≤ r i / 128 := by
  have hh : i.1 ≤ j.1 := le_of_not_gt fun he => (rank_lt he).asymm h
  have hd : (m i.1 : ℝ) ≤ m j.1 := by exact_mod_cast mmono hh
  constructor
  · unfold q
    have := mp i.1
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  · unfold r
    rw [show (1/128 : ℝ) ^ (rank i + 1) / 128 = (1/128 : ℝ) ^ (rank i + 1 + 1) by rw [pow_succ]; ring]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

lemma tail_bounds (i : I) (p : Fin 4) : 0 ≤ tail i p ∧ tail i p ≤ 1/8 := by
  have h : (1 : ℝ) ≤ (m i.1 : ℝ) := by exact_mod_cast mpos i.1
  refine Fin.cases ?_ (fun j => ?_) p
  · change 0 ≤ 1 / (8 * (m i.1 : ℝ)) ∧ 1 / (8 * (m i.1 : ℝ)) ≤ 1/8
    exact ⟨by positivity, (div_le_iff₀ (by positivity)).2 (by linarith)⟩
  · change 0 ≤ ((digits i.1 i.2 j : ℕ) : ℝ) / (8 * (m i.1 : ℝ)) ∧ _ ≤ 1/8
    have hh : ((digits i.1 i.2 j : ℕ) : ℝ) < m i.1 := by exact_mod_cast (digits i.1 i.2 j).isLt
    exact ⟨by positivity, (div_le_iff₀ (by positivity)).2 (by linarith)⟩
lemma dir_unit (i : I) : ‖dir i‖ = 1 := by
  have h : (∑ p, tail i p ^ 2) ≤ 1 := by
    calc
      _ ≤ ∑ _ : Fin 4, (1/64 : ℝ) := by
        apply Finset.sum_le_sum
        intro p _
        obtain ⟨h0,h1⟩ := tail_bounds i p
        nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
      _ ≤ 1 := by norm_num
  have hs : ‖dir i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp only [dir, WithLp.ofLp_toLp, Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (sub_nonneg.mpr h)]
    ring
  nlinarith [norm_nonneg (dir i)]
lemma coord_le {n : ℕ} (x : E n) (p : Fin n) : |x p| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x p
lemma far (i j : I) (hne : i ≠ j) : q i + q j ≤ ‖dir i - dir j‖ := by
  have hdiff (u v : I) (h : u.1 < v.1) : q u + q v ≤ ‖dir u - dir v‖ := by
    have he : (2 : ℝ) * m u.1 ≤ m v.1 := by exact_mod_cast mstep h
    have hq : q v ≤ q u / 2 := by
      unfold q
      rw [div_div]
      have := mp u.1
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have hc := coord_le (dir u - dir v) (Fin.succ (0 : Fin 4))
    change |1 / (8 * (m u.1 : ℝ)) - 1 / (8 * (m v.1 : ℝ))| ≤ ‖dir u - dir v‖ at hc
    have hh (w : I) : 1 / (8 * (m w.1 : ℝ)) = 8 * q w := by unfold q; ring
    rw [hh, hh] at hc
    linarith [le_abs_self (8 * q u - 8 * q v), qp u]
  rcases lt_trichotomy i.1 j.1 with h | h | h
  · exact hdiff i j h
  · cases i with | mk k x =>
    cases j with | mk l y =>
    change k = l at h
    subst l
    have hxy : x ≠ y := by intro he; subst y; exact hne rfl
    obtain ⟨p,hp⟩ : ∃ p, digits k x p ≠ digits k y p := by
      by_contra! hh
      exact hxy ((digits k).injective (funext hh))
    have hcast : 1 ≤ |((digits k x p : ℕ) : ℝ) - ((digits k y p : ℕ) : ℝ)| := by
      have hval : (digits k x p : ℕ) ≠ (digits k y p : ℕ) := fun he => hp (Fin.ext he)
      rcases lt_or_gt_of_ne hval with ha | ha
      · have ha' : ((digits k x p : ℕ) : ℝ) + 1 ≤ (digits k y p : ℕ) := by exact_mod_cast (show (digits k x p : ℕ) + 1 ≤ _ from ha)
        linarith [neg_le_abs (((digits k x p : ℕ) : ℝ) - ((digits k y p : ℕ) : ℝ))]
      · have ha' : ((digits k y p : ℕ) : ℝ) + 1 ≤ (digits k x p : ℕ) := by exact_mod_cast (show (digits k y p : ℕ) + 1 ≤ _ from ha)
        linarith [le_abs_self (((digits k x p : ℕ) : ℝ) - ((digits k y p : ℕ) : ℝ))]
    have hc := coord_le (dir ⟨k,x⟩ - dir ⟨k,y⟩) (Fin.succ (Fin.succ p))
    change |((digits k x p : ℕ) : ℝ) / (8 * (m k : ℝ)) - ((digits k y p : ℕ) : ℝ) / (8 * (m k : ℝ))| ≤ _ at hc
    have hd : 0 < 8 * (m k : ℝ) := by have := mp k; positivity
    rw [← sub_div, abs_div, abs_of_pos hd] at hc
    change 1 / (64 * (m k : ℝ)) + 1 / (64 * (m k : ℝ)) ≤ _
    have hl := (div_le_div_of_nonneg_right hcast hd.le).trans hc
    rw [show 1 / (8 * (m k : ℝ)) = 8 * (1 / (64 * (m k : ℝ))) by ring] at hl
    have hpos : 0 < 1 / (64 * (m k : ℝ)) := by have := mp k; positivity
    linarith
  · simpa only [add_comm, norm_sub_rev] using hdiff j i h

noncomputable def concrete : Family I := ⟨dir, q, r, rank, rank_inj, dir_unit, qp, qle, far, rp, rle, step⟩

lemma block (u v : ℝ → ℝ) (hu : ConvexOn ℝ Set.univ u) (hv : ConvexOn ℝ Set.univ v)
    (he : ∀ t, D concrete.g t = u t - v t) (k : ℕ) :
    (m k : ℝ)/163840 ≤ S v 1 2 - S v (-1) 0 := by
  let rr (j : ℕ) : ℝ := (1/128 : ℝ)^(m k ^ 3 + j + 1)
  let a : ℝ := (1 / (64 * (m k : ℝ)))^2 / 2 / 20
  let N := m k ^ 3 - 1
  have hN : N+1 = m k^3 := by
    have hp : 0 < m k^3 := pow_pos (mpos k) _
    dsimp [N]; omega
  have hpos (j : ℕ) : 0 < rr j := by dsimp [rr]; positivity
  have hupper (j : ℕ) : 4 * rr j < 1 := pow_bound _
  have hsep (j : ℕ) : 4*rr (j+1) < rr j/2 := by
    have hrr : rr (j+1) = rr j * (1/128) := by
      dsimp [rr]
      rw [show m k ^ 3 + (j+1) + 1 = (m k ^ 3 + j + 1) + 1 by omega, pow_succ]
    rw [hrr]
    linarith [hpos j]
  have hdef (j : ℕ) (hj : j ≤ N) : a ≤ S v (rr j) (4*rr j) - S v (rr j/2) (rr j) :=
    concrete.ddef u v hu he ⟨k, ⟨j, by omega⟩⟩
  have hh := accumulate v hv rr a hpos hupper hsep N hdef
  rw [hN] at hh
  have hcalc : ((m k ^ 3 : ℕ) : ℝ) * a = (m k : ℝ)/163840 := by
    dsimp [a]
    push_cast
    field_simp [ne_of_gt (mp k)]
    ring
  rwa [hcalc] at hh

lemma mlarge (k : ℕ) : k ≤ m k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    change k + 1 ≤ m k * 2
    have := mpos k
    omega

end OMA.Cone

open OMA.Cone

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1904_12223.main) := by
  intro h
  obtain ⟨U, V, hU, hV, he⟩ := h 5 (by norm_num) concrete.g concrete.gdc
  let v : ℝ → ℝ := fun t => V (axis t)
  have hb (k : ℕ) : (m k : ℝ)/163840 ≤ S v 1 2 - S v (-1) 0 :=
    block (fun t => U (axis t)) v (axis_convex U hU) (axis_convex V hV) (fun t => he (axis t)) k
  obtain ⟨k, hk⟩ := exists_nat_gt (163840 * (S v 1 2 - S v (-1) 0))
  have hm : (k : ℝ) ≤ m k := by exact_mod_cast mlarge k
  linarith [hb k]
