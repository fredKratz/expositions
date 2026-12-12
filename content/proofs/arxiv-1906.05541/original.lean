import OMAStatements.S_arxiv_1906_05541
import Mathlib
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace OMA.Aux190605541

/-- odd bump centred at 1/2 -/
noncomputable def g0 (e y : ℝ) : ℝ := (y-1/2) * max 0 (e - |y-1/2|)

noncomputable def eta (l : ℝ) : ℝ := (1-2*l)/8

noncomputable def gk (l : ℝ) : ℕ → ℝ → ℝ
  | 0 => g0 (eta l)
  | k+1 => fun y => gk l k (y/l) + gk l k ((y-(1-l))/l)

def SS (l : ℝ) : ℕ → Set ℝ
  | 0 => Icc (l + eta l) (l + 2*eta l)
  | N+1 => {x | x/l ∈ SS l N ∨ (x-(1-l))/l ∈ SS l N}

lemma g0_zero {e y : ℝ} (h : e ≤ |y-1/2|) : g0 e y = 0 := by
  rw [g0, max_eq_left (by linarith), mul_zero]

lemma g0_cont (e : ℝ) : Continuous (g0 e) := by unfold g0; fun_prop

lemma g0_abs {e y : ℝ} (he : e ≤ 1) : |g0 e y| ≤ 1 := by
  rcases le_or_gt e |y-1/2| with h | h
  · rw [g0_zero h]; simp
  · rw [g0, abs_mul, max_eq_right (by linarith), abs_of_nonneg (by linarith : 0 ≤ e - |y-1/2|)]
    have := abs_nonneg (y-1/2)
    nlinarith

section
variable {l : ℝ} (hl0 : 0 < l) (hl : 2*l < 1)
include hl0 hl

lemma eta_pos : 0 < eta l := by unfold eta; linarith

lemma gk_supp (k : ℕ) : ∀ y, gk l k y ≠ 0 → l^(k+1) ≤ y ∧ y ≤ 1 - l^(k+1) := by
  have he := eta_pos hl0 hl
  have hee : eta l = (1-2*l)/8 := rfl
  induction k with
  | zero =>
    intro y hy
    have : |y-1/2| < eta l := by
      by_contra hc
      exact hy (g0_zero (not_lt.1 hc))
    rw [abs_lt] at this
    simp only [zero_add, pow_one]
    constructor <;> linarith
  | succ k ih =>
    intro y hy
    have hp : 0 < l^(k+1) := pow_pos hl0 _
    have hp2 : l^(k+1) ≤ 1 := pow_le_one₀ hl0.le (by linarith)
    have hps : l^(k+1+1) = l^(k+1)*l := pow_succ _ _
    have h3 : l^(k+1)*l ≤ l := by nlinarith
    rw [hps]
    have : gk l k (y/l) ≠ 0 ∨ gk l k ((y-(1-l))/l) ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hy
      simp only [gk, hc.1, hc.2, add_zero]
    rcases this with h | h
    · obtain ⟨h1, h2⟩ := ih _ h
      rw [le_div_iff₀ hl0] at h1
      rw [div_le_iff₀ hl0] at h2
      constructor <;> nlinarith
    · obtain ⟨h1, h2⟩ := ih _ h
      rw [le_div_iff₀ hl0] at h1
      rw [div_le_iff₀ hl0] at h2
      constructor <;> nlinarith

lemma gk_zero_le (k : ℕ) {y : ℝ} (h : y ≤ 0) : gk l k y = 0 := by
  by_contra hc
  have := (gk_supp hl0 hl k y hc).1
  have := pow_pos hl0 (k+1)
  linarith

lemma gk_zero_ge (k : ℕ) {y : ℝ} (h : 1 ≤ y) : gk l k y = 0 := by
  by_contra hc
  have := (gk_supp hl0 hl k y hc).2
  have := pow_pos hl0 (k+1)
  linarith

lemma gk_left (k : ℕ) {y : ℝ} (h : y ≤ 1-l) : gk l (k+1) y = gk l k (y/l) := by
  have : gk l k ((y-(1-l))/l) = 0 := gk_zero_le hl0 hl k (div_nonpos_of_nonpos_of_nonneg (by linarith) hl0.le)
  simp only [gk, this, add_zero]

lemma gk_right (k : ℕ) {y : ℝ} (h : l ≤ y) : gk l (k+1) y = gk l k ((y-(1-l))/l) := by
  have : gk l k (y/l) = 0 := gk_zero_ge hl0 hl k (by rw [le_div_iff₀ hl0]; linarith)
  simp only [gk, this, zero_add]

omit hl0 hl in
lemma gk_cont (k : ℕ) : Continuous (gk l k) := by
  induction k with
  | zero => exact g0_cont _
  | succ k ih =>
    show Continuous fun y => gk l k (y/l) + gk l k ((y-(1-l))/l)
    exact (ih.comp (by fun_prop)).add (ih.comp (by fun_prop))

lemma gk_abs (k : ℕ) : ∀ y, |gk l k y| ≤ 1 := by
  induction k with
  | zero => intro y; exact g0_abs (by unfold eta; linarith)
  | succ k ih =>
    intro y
    rcases le_total y (1-l) with h | h
    · rw [gk_left hl0 hl k h]; exact ih _
    · rw [gk_right hl0 hl k (by linarith)]; exact ih _

lemma gk_zero_mid {y : ℝ} (h1 : l ≤ y) (h2 : y ≤ 1-l) (k : ℕ) : gk l (k+1) y = 0 := by
  rw [gk_left hl0 hl k h2]
  exact gk_zero_ge hl0 hl k (by rw [le_div_iff₀ hl0]; linarith)

lemma g0_supp {y : ℝ} (h : gk l 0 y ≠ 0) : l ≤ y ∧ y ≤ 1-l := by
  simpa using gk_supp hl0 hl 0 y h

lemma gk_disj : ∀ (k m : ℕ) (y : ℝ), gk l k y ≠ 0 → gk l m y ≠ 0 → k = m := by
  intro k
  induction k with
  | zero =>
    intro m y h1 h2
    rcases m with _ | m
    · rfl
    · obtain ⟨h3, h4⟩ := g0_supp hl0 hl h1
      exact absurd (gk_zero_mid hl0 hl h3 h4 m) h2
  | succ k ih =>
    intro m y h1 h2
    rcases m with _ | m
    · obtain ⟨h3, h4⟩ := g0_supp hl0 hl h2
      exact absurd (gk_zero_mid hl0 hl h3 h4 k) h1
    · rcases le_total y (1-l) with h | h
      · rw [gk_left hl0 hl _ h] at h1 h2
        rw [ih m _ h1 h2]
      · rw [gk_right hl0 hl _ (by linarith)] at h1 h2
        rw [ih m _ h1 h2]

lemma SS_sub (N : ℕ) : ∀ x ∈ SS l N, 0 < x ∧ x < 1 := by
  have he := eta_pos hl0 hl
  have hee : eta l = (1-2*l)/8 := rfl
  induction N with
  | zero => rintro x ⟨h1, h2⟩; constructor <;> linarith
  | succ N ih =>
    rintro x (h | h)
    · obtain ⟨h1, h2⟩ := ih _ h
      rw [lt_div_iff₀ hl0] at h1
      rw [div_lt_iff₀ hl0] at h2
      constructor <;> linarith
    · obtain ⟨h1, h2⟩ := ih _ h
      rw [lt_div_iff₀ hl0] at h1
      rw [div_lt_iff₀ hl0] at h2
      constructor <;> linarith

lemma SS_van (N : ℕ) : ∀ x ∈ SS l N, ∃ r > 0, ∀ k y, |y-x| < r → gk l k y = 0 := by
  have he := eta_pos hl0 hl
  have hee : eta l = (1-2*l)/8 := rfl
  induction N with
  | zero =>
    rintro x ⟨h1, h2⟩
    refine ⟨eta l, he, fun k y hy => ?_⟩
    rw [abs_lt] at hy
    rcases k with _ | k
    · apply g0_zero
      rw [le_abs]; right; linarith
    · exact gk_zero_mid hl0 hl (by linarith) (by linarith) k
  | succ N ih =>
    rintro x (h | h)
    · obtain ⟨h1, h2⟩ := SS_sub hl0 hl N _ h
      rw [lt_div_iff₀ hl0] at h1
      rw [div_lt_iff₀ hl0] at h2
      obtain ⟨r, hr, hrr⟩ := ih _ h
      refine ⟨min (l*r) (eta l), lt_min (mul_pos hl0 hr) he, fun k y hy => ?_⟩
      obtain ⟨hy1, hy2⟩ := lt_min_iff.1 hy
      have hy3 := abs_lt.1 hy2
      rcases k with _ | k
      · apply g0_zero
        rw [le_abs]; right; linarith
      · rw [gk_left hl0 hl k (by linarith)]
        apply hrr
        rw [← sub_div, abs_div, abs_of_pos hl0, div_lt_iff₀ hl0]; linarith
    · obtain ⟨h1, h2⟩ := SS_sub hl0 hl N _ h
      rw [lt_div_iff₀ hl0] at h1
      rw [div_lt_iff₀ hl0] at h2
      obtain ⟨r, hr, hrr⟩ := ih _ h
      refine ⟨min (l*r) (eta l), lt_min (mul_pos hl0 hr) he, fun k y hy => ?_⟩
      obtain ⟨hy1, hy2⟩ := lt_min_iff.1 hy
      have hy3 := abs_lt.1 hy2
      rcases k with _ | k
      · apply g0_zero
        rw [le_abs]; left; linarith
      · rw [gk_right hl0 hl k (by linarith)]
        apply hrr
        rw [← sub_div, abs_div, abs_of_pos hl0, div_lt_iff₀ hl0]
        rw [show y - (1-l) - (x - (1-l)) = y - x by ring]; linarith

lemma out_van (k : ℕ) (x : ℝ) (hx : x ≤ 0 ∨ 1 ≤ x) : ∃ r > 0, ∀ y, |y-x| < r → gk l k y = 0 := by
  refine ⟨l^(k+1), pow_pos hl0 _, fun y hy => ?_⟩
  by_contra hc
  obtain ⟨h1, h2⟩ := gk_supp hl0 hl k y hc
  rw [abs_lt] at hy
  rcases hx with h | h <;> linarith
end

/-- admissible cut-off profile -/
structure RH (p : ℝ → ℝ) : Prop where
  cont : Continuous p
  nn : ∀ z, 0 ≤ p z
  le1 : ∀ z, p z ≤ 1
  anti : ∀ a b, 0 ≤ a → a ≤ b → p b ≤ p a
  mono : ∀ a b, 0 ≤ a → a ≤ b → p (-b) ≤ p (-a)

lemma RH.scale {p : ℝ → ℝ} (h : RH p) {l : ℝ} (hl : 0 < l) : RH (fun z => p (l*z)) where
  cont := h.cont.comp (by fun_prop)
  nn := fun z => h.nn _
  le1 := fun z => h.le1 _
  anti := fun a b h1 h2 => h.anti _ _ (by positivity) (by nlinarith)
  mono := fun a b h1 h2 => by
    simp only [mul_neg]
    exact h.mono _ _ (by positivity) (by nlinarith)

noncomputable def Ik (l : ℝ) (k : ℕ) (x : ℝ) (p : ℝ → ℝ) : ℝ := ∫ y, gk l k y * (p (x-y)/(x-y))

lemma van_int {f p : ℝ → ℝ} (hf : Continuous f) (hp : Continuous p) (h0 : ∀ y, f y ≠ 0 → 0 ≤ y ∧ y ≤ 1)
    {x : ℝ} (hx : ∃ r > 0, ∀ y, |y-x| < r → f y = 0) :
    Continuous (fun y => f y * (p (x-y)/(x-y))) ∧ Integrable (fun y => f y * (p (x-y)/(x-y))) := by
  have hc : Continuous (fun y => f y * (p (x-y)/(x-y))) := by
    obtain ⟨r, hr, h⟩ := hx
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y = x
    · subst hy
      have : (fun z => f z * (p (y-z)/(y-z))) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [Metric.ball_mem_nhds y hr] with z hz
        rw [h z (by simpa [Real.dist_eq] using hz), zero_mul]
      exact continuousAt_const.congr this.symm
    · refine hf.continuousAt.mul (ContinuousAt.div ?_ ?_ (sub_ne_zero.2 (Ne.symm hy)))
      · exact (hp.comp (by fun_prop)).continuousAt
      · fun_prop
  refine ⟨hc, hc.integrable_of_hasCompactSupport ?_⟩
  refine HasCompactSupport.intro (isCompact_Icc (a := (0:ℝ)) (b := 1)) fun y hy => ?_
  by_contra hne
  exact hy (h0 y fun h => hne (by rw [h, zero_mul]))

lemma K_mono {p : ℝ → ℝ} (hp : RH p) {a b j : ℝ} (ha : 0 < a) (hab : a ≤ b) (hj : j = 0 ∨ (b ≤ 1 ∧ j ≤ p b)) :
    j*(b-a) ≤ p a/a - p b/b := by
  have hb : 0 < b := by linarith
  have h1 : p b/a ≤ p a/a := div_le_div_of_nonneg_right (hp.anti a b ha.le hab) ha.le
  have h2 : p b/a - p b/b = p b*(b-a)/(a*b) := by field_simp
  have hn := hp.nn b
  have h3 : j*(b-a) ≤ p b*(b-a)/(a*b) := by
    rcases hj with rfl | ⟨h4, h5⟩
    · rw [zero_mul]
      exact div_nonneg (mul_nonneg hn (by linarith)) (by positivity)
    · rw [le_div_iff₀ (by positivity)]
      have h6 : a*b ≤ 1 := by nlinarith
      have h7 : j*(b-a) ≤ p b*(b-a) := mul_le_mul_of_nonneg_right h5 (by linarith)
      have h8 : 0 ≤ p b*(b-a) := mul_nonneg hn (by linarith)
      have : j*(b-a)*(a*b) ≤ p b*(b-a)*(a*b) := mul_le_mul_of_nonneg_right h7 (by positivity)
      nlinarith
  linarith

lemma RH.neg {p : ℝ → ℝ} (h : RH p) : RH (fun z => p (-z)) where
  cont := h.cont.comp (by fun_prop)
  nn := fun z => h.nn _
  le1 := fun z => h.le1 _
  anti := h.mono
  mono := fun a b h1 h2 => by simpa using h.anti a b h1 h2

lemma g0_int (e : ℝ) : ∫ y, g0 e y = 0 := by
  have h := integral_sub_left_eq_self (fun y => g0 e y) volume (1:ℝ)
  have h2 : ∀ y, g0 e (1-y) = - g0 e y := by
    intro y
    rw [g0, g0, show (1:ℝ) - y - 1/2 = -(y-1/2) by ring, abs_neg]; ring
  simp only [h2, integral_neg] at h
  linarith

noncomputable def kap (l : ℝ) : ℝ := ∫ y, (y-1/2) * g0 (eta l) y

lemma kap_int (l : ℝ) : Integrable fun y => (y-1/2) * g0 (eta l) y := by
  refine Continuous.integrable_of_hasCompactSupport ((by fun_prop : Continuous fun y:ℝ => y-1/2).mul (g0_cont _)) ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := 1/2 - eta l) (b := 1/2 + eta l)) fun y hy => ?_
  rw [g0_zero, mul_zero]
  by_contra hc
  rw [not_le, abs_lt] at hc
  exact hy ⟨by linarith, by linarith⟩

lemma g0_integrable (e : ℝ) : Integrable (g0 e) := by
  refine (g0_cont e).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := 1/2 - e) (b := 1/2 + e)) fun y hy => ?_
  apply g0_zero
  by_contra hc
  rw [not_le, abs_lt] at hc
  exact hy ⟨by linarith, by linarith⟩

lemma kap_pos {l : ℝ} (hl0 : 0 < l) (hl : 2*l < 1) : 0 < kap l := by
  have he := eta_pos hl0 hl
  have hnn : ∀ y, 0 ≤ (y-1/2) * g0 (eta l) y := fun y => by
    rw [g0, ← mul_assoc]; exact mul_nonneg (mul_self_nonneg _) (le_max_left _ _)
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1/2 + eta l/2)
    ((by fun_prop : Continuous fun y:ℝ => y-1/2).mul (g0_cont _)) ?_ hnn ?_
  · refine HasCompactSupport.intro (isCompact_Icc (a := 1/2 - eta l) (b := 1/2 + eta l)) fun y hy => ?_
    rw [g0_zero, mul_zero]
    by_contra hc
    rw [not_le, abs_lt] at hc
    exact hy ⟨by linarith, by linarith⟩
  · simp only [g0]
    rw [show 1/2 + eta l/2 - 1/2 = eta l/2 by ring, abs_of_pos (by linarith), max_eq_right (by linarith)]
    have : 0 < eta l - eta l/2 := by linarith
    positivity

lemma I0_lower {l : ℝ} (hl0 : 0 < l) (hl : 2*l < 1) {p : ℝ → ℝ} (hp : RH p) {x j : ℝ}
    (hx : 2*eta l ≤ |x-1/2|) (hj : j = 0 ∨ ((0 ≤ x ∧ x ≤ 1) ∧ ∀ z, |z| ≤ 1 → j ≤ p z)) :
    j * kap l ≤ Ik l 0 x p := by
  have he := eta_pos hl0 hl
  have hee : eta l = (1-2*l)/8 := rfl
  have hvan : ∃ r > 0, ∀ y, |y-x| < r → gk l 0 y = 0 := by
    refine ⟨eta l, he, fun y hy => g0_zero ?_⟩
    have := abs_sub_abs_le_abs_sub (x-1/2) (x-y)
    rw [show x-1/2-(x-y) = y-1/2 by ring, abs_sub_comm x y] at this
    linarith
  have hint : Integrable (fun y => g0 (eta l) y * (p (x-y)/(x-y))) := (van_int (gk_cont (l := l) 0) hp.cont (fun y h => by
    have := g0_supp hl0 hl h; constructor <;> linarith) hvan).2
  have e1 : Ik l 0 x p = ∫ y, g0 (eta l) y * (p (x-y)/(x-y) - p (x-1/2)/(x-1/2)) := by
    simp only [mul_sub]
    rw [integral_sub hint ((g0_integrable _).mul_const _), integral_mul_const, g0_int, zero_mul, sub_zero]
    rfl
  have e2 : j * kap l = ∫ y, j * ((y-1/2) * g0 (eta l) y) := by rw [integral_const_mul]; rfl
  rw [e1, e2]
  refine integral_mono ((kap_int l).const_mul j) ?_ fun y => ?_
  · simp only [mul_sub]
    exact hint.sub ((g0_integrable _).mul_const _)
  show j * ((y-1/2) * g0 (eta l) y) ≤ g0 (eta l) y * (p (x-y)/(x-y) - p (x-1/2)/(x-1/2))
  rcases le_or_gt (eta l) |y-1/2| with hy | hy
  · rw [g0_zero hy]; simp
  have hy2 := abs_lt.1 hy
  -- two-sided monotonicity
  have key : ∀ a b, a ≤ b → (0 < a ∨ b < 0) → (j = 0 ∨ (|a| ≤ 1 ∧ |b| ≤ 1)) → j*(b-a) ≤ p a/a - p b/b := by
    intro a b hab hs hr
    rcases hs with h | h
    · refine K_mono hp h hab ?_
      rcases hj with hj | hj
      · exact Or.inl hj
      · rcases hr with hr | hr
        · exact Or.inl hr
        · exact Or.inr ⟨(abs_le.1 hr.2).2, hj.2 _ hr.2⟩
    · have := K_mono hp.neg (a := -b) (b := -a) (j := j) (by linarith) (by linarith) (by
        rcases hj with hj | hj
        · exact Or.inl hj
        · rcases hr with hr | hr
          · exact Or.inl hr
          · refine Or.inr ⟨by linarith [(abs_le.1 hr.1).1], ?_⟩
            rw [neg_neg]; exact hj.2 _ hr.1)
      simp only [neg_neg, div_neg] at this
      linarith
  have hside : (eta l < x - y ∧ 0 < x - 1/2) ∨ (x - y < -eta l ∧ x - 1/2 < 0) := by
    rcases le_abs.1 hx with h | h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have hr : j = 0 ∨ (|x-y| ≤ 1 ∧ |x-1/2| ≤ 1) := by
    rcases hj with hj | hj
    · exact Or.inl hj
    · right
      obtain ⟨⟨h1, h2⟩, _⟩ := hj
      constructor <;> rw [abs_le] <;> constructor <;> linarith
  rw [g0, max_eq_right (by linarith)]
  set w := eta l - |y-1/2|
  have hw : 0 ≤ w := by simp only [w]; linarith
  rcases le_total (1/2) y with h | h
  · have hk := key (x-y) (x-1/2) (by linarith) (by rcases hside with h' | h'; left; linarith; right; linarith) hr
    have h2 : 0 ≤ (y-1/2)*w := mul_nonneg (by linarith) hw
    nlinarith
  · have hk := key (x-1/2) (x-y) (by linarith) (by rcases hside with h' | h'; left; linarith; right; linarith)
      (hr.imp id And.symm)
    have h2 : 0 ≤ (1/2-y)*w := mul_nonneg (by linarith) hw
    nlinarith

end OMA.Aux190605541
namespace OMA.Aux190605541

lemma Ik_succ {l : ℝ} (hl0 : 0 < l) (hl : 2*l < 1) {p : ℝ → ℝ} (hp : RH p) (k : ℕ) (x : ℝ)
    (hA : ∃ r > 0, ∀ y, |y-x/l| < r → gk l k y = 0)
    (hB : ∃ r > 0, ∀ y, |y-(x-(1-l))/l| < r → gk l k y = 0) :
    Ik l (k+1) x p = Ik l k (x/l) (fun z => p (l*z)) + Ik l k ((x-(1-l))/l) (fun z => p (l*z)) := by
  have h01 : ∀ y, gk l k y ≠ 0 → 0 ≤ y ∧ y ≤ 1 := by
    intro y h
    obtain ⟨h1, h2⟩ := gk_supp hl0 hl k y h
    have := pow_pos hl0 (k+1)
    constructor <;> linarith
  have i1 := (van_int (gk_cont (l := l) k) (hp.scale hl0).cont h01 hA).2
  have i2 := (van_int (gk_cont (l := l) k) (hp.scale hl0).cont h01 hB).2
  set F1 : ℝ → ℝ := fun y => gk l k y * (p (l*(x/l-y))/(x/l-y)) with hF1
  set F2 : ℝ → ℝ := fun y => gk l k y * (p (l*((x-(1-l))/l-y))/((x-(1-l))/l-y)) with hF2
  have j1 : Integrable (fun y => F1 (y/l)) := i1.comp_div hl0.ne'
  have j2 : Integrable (fun y => F2 ((y-(1-l))/l)) := (i2.comp_div hl0.ne').comp_sub_right (1-l)
  have t1 : ∫ y, F1 (y/l) = l * ∫ y, F1 y := by
    rw [Measure.integral_comp_div, abs_of_pos hl0, smul_eq_mul]
  have t2 : ∫ y, F2 ((y-(1-l))/l) = l * ∫ y, F2 y := by
    rw [integral_sub_right_eq_self (fun y => F2 (y/l)) (1-l), Measure.integral_comp_div, abs_of_pos hl0, smul_eq_mul]
  have e : ∀ y, gk l (k+1) y * (p (x-y)/(x-y)) = l⁻¹ * F1 (y/l) + l⁻¹ * F2 ((y-(1-l))/l) := by
    intro y
    have a1 : l*(x/l-y/l) = x - y := by field_simp
    have a2 : l*((x-(1-l))/l-(y-(1-l))/l) = x - y := by field_simp; ring
    have a3 : x/l - y/l = (x-y)/l := by ring
    have a4 : (x-(1-l))/l-(y-(1-l))/l = (x-y)/l := by ring
    simp only [hF1, hF2, a1, a2]
    rw [a3, a4]
    show (gk l k (y/l) + gk l k ((y-(1-l))/l)) * _ = _
    rw [div_div_eq_mul_div]
    field_simp
  show ∫ y, gk l (k+1) y * (p (x-y)/(x-y)) = (∫ y, F1 y) + ∫ y, F2 y
  simp only [e]
  rw [integral_add (j1.const_mul _) (j2.const_mul _), integral_const_mul, integral_const_mul, t1, t2,
    inv_mul_cancel_left₀ hl0.ne', inv_mul_cancel_left₀ hl0.ne']

lemma Ik_out {l : ℝ} (hl0 : 0 < l) (hl : 2*l < 1) (k : ℕ) : ∀ (x : ℝ) (p : ℝ → ℝ), RH p → (x ≤ 0 ∨ 1 ≤ x) → 0 ≤ Ik l k x p := by
  have he := eta_pos hl0 hl
  have hee : eta l = (1-2*l)/8 := rfl
  induction k with
  | zero =>
    intro x p hp hx
    have := I0_lower hl0 hl hp (x := x) (j := 0) (by
      rw [le_abs]
      rcases hx with h | h
      · right; linarith
      · left; linarith) (Or.inl rfl)
    simpa using this
  | succ k ih =>
    intro x p hp hx
    have h1 : x/l ≤ 0 ∨ 1 ≤ x/l := by
      rcases hx with h | h
      · left; exact div_nonpos_of_nonpos_of_nonneg h hl0.le
      · right; rw [le_div_iff₀ hl0]; linarith
    have h2 : (x-(1-l))/l ≤ 0 ∨ 1 ≤ (x-(1-l))/l := by
      rcases hx with h | h
      · left; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hl0.le
      · right; rw [le_div_iff₀ hl0]; linarith
    rw [Ik_succ hl0 hl hp k x (out_van hl0 hl k _ h1) (out_van hl0 hl k _ h2)]
    exact add_nonneg (ih _ _ (hp.scale hl0) h1) (ih _ _ (hp.scale hl0) h2)

lemma Ik_SS {l : ℝ} (hl0 : 0 < l) (hl : 2*l < 1) (k : ℕ) : ∀ (N : ℕ) (x : ℝ) (p : ℝ → ℝ) (j : ℝ), RH p → 0 ≤ j →
    (∀ z, |z| ≤ 1 → j ≤ p z) → x ∈ SS l N → 0 ≤ Ik l k x p ∧ (k ≤ N → j * kap l ≤ Ik l k x p) := by
  have he := eta_pos hl0 hl
  have hee : eta l = (1-2*l)/8 := rfl
  have hkap := kap_pos hl0 hl
  have van : ∀ k N x, x ∈ SS l N → ∃ r > 0, ∀ y, |y-x| < r → gk l k y = 0 := by
    intro k N x hx
    obtain ⟨r, hr, h⟩ := SS_van hl0 hl N x hx
    exact ⟨r, hr, h k⟩
  induction k with
  | zero =>
    intro N x p j hp hj hpj hx
    have hx01 := SS_sub hl0 hl N x hx
    have hd : 2*eta l ≤ |x-1/2| := by
      rw [le_abs]
      rcases N with _ | N
      · obtain ⟨h1, h2⟩ := hx; right; linarith
      · rcases hx with h | h
        · have := (SS_sub hl0 hl N _ h).2
          rw [div_lt_iff₀ hl0] at this
          right; linarith
        · have := (SS_sub hl0 hl N _ h).1
          rw [lt_div_iff₀ hl0] at this
          left; linarith
    have := I0_lower hl0 hl hp (x := x) (j := j) hd (Or.inr ⟨⟨hx01.1.le, hx01.2.le⟩, hpj⟩)
    exact ⟨le_trans (mul_nonneg hj hkap.le) this, fun _ => this⟩
  | succ k ih =>
    intro N x p j hp hj hpj hx
    have hp' := hp.scale hl0
    have hpj' : ∀ z, |z| ≤ 1 → j ≤ p (l*z) := by
      intro z hz
      apply hpj
      rw [abs_mul, abs_of_pos hl0]; nlinarith [abs_nonneg z]
    rcases N with _ | N
    · obtain ⟨h1, h2⟩ := hx
      have o1 : x/l ≤ 0 ∨ 1 ≤ x/l := by right; rw [le_div_iff₀ hl0]; linarith
      have o2 : (x-(1-l))/l ≤ 0 ∨ 1 ≤ (x-(1-l))/l := by
        left; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hl0.le
      rw [Ik_succ hl0 hl hp k x (out_van hl0 hl k _ o1) (out_van hl0 hl k _ o2)]
      exact ⟨add_nonneg (Ik_out hl0 hl k _ _ hp' o1) (Ik_out hl0 hl k _ _ hp' o2), fun h => absurd h (by omega)⟩
    · rcases hx with h | h
      · have := (SS_sub hl0 hl N _ h).2
        rw [div_lt_iff₀ hl0] at this
        have o2 : (x-(1-l))/l ≤ 0 ∨ 1 ≤ (x-(1-l))/l := by
          left; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hl0.le
        rw [Ik_succ hl0 hl hp k x (van k N _ h) (out_van hl0 hl k _ o2)]
        have a := ih N _ _ j hp' hj hpj' h
        have b := Ik_out hl0 hl k _ _ hp' o2
        exact ⟨add_nonneg a.1 b, fun hk => by linarith [a.2 (by omega)]⟩
      · have := (SS_sub hl0 hl N _ h).1
        rw [lt_div_iff₀ hl0] at this
        have o1 : x/l ≤ 0 ∨ 1 ≤ x/l := by right; rw [le_div_iff₀ hl0]; linarith
        rw [Ik_succ hl0 hl hp k x (out_van hl0 hl k _ o1) (van k N _ h)]
        have a := ih N _ _ j hp' hj hpj' h
        have b := Ik_out hl0 hl k _ _ hp' o1
        exact ⟨add_nonneg b a.1, fun hk => by linarith [a.2 (by omega)]⟩

/-! ### the infinite sum -/
noncomputable def vt (l : ℝ) (k : ℕ) (y : ℝ) : ℝ := gk l k y / (k+1)
noncomputable def vf (l : ℝ) (y : ℝ) : ℝ := ∑' k, vt l k y

section
variable {l : ℝ} (hl0 : 0 < l) (hl : 2*l < 1)
include hl0 hl

lemma vt_abs (k : ℕ) (y : ℝ) : |vt l k y| ≤ 1/(k+1) := by
  rw [vt, abs_div, abs_of_pos (by positivity : (0:ℝ) < k+1)]
  exact div_le_div_of_nonneg_right (gk_abs hl0 hl k y) (by positivity)

omit hl0 hl in
lemma vt_ne {k : ℕ} {y : ℝ} (h : vt l k y ≠ 0) : gk l k y ≠ 0 := fun h' => h (by rw [vt, h', zero_div])

lemma v_single (y : ℝ) : ∃ k, ∀ m, m ≠ k → vt l m y = 0 := by
  by_cases h : ∃ k, vt l k y ≠ 0
  · obtain ⟨k, hk⟩ := h
    refine ⟨k, fun m hm => ?_⟩
    by_contra hc
    exact hm (gk_disj hl0 hl _ _ _ (vt_ne hc) (vt_ne hk))
  · push Not at h
    exact ⟨0, fun m _ => h m⟩

lemma vf_sub (M : ℕ) (y : ℝ) : |vf l y - ∑ k ∈ Finset.range M, vt l k y| ≤ 1/(M+1) := by
  obtain ⟨k, hk⟩ := v_single hl0 hl y
  have h1 : vf l y = vt l k y := tsum_eq_single k hk
  rw [h1]
  by_cases hkM : k < M
  · rw [Finset.sum_eq_single k (fun m _ hm => hk m hm) (fun h => absurd (Finset.mem_range.2 hkM) h), sub_self, abs_zero]
    positivity
  · rw [Finset.sum_eq_zero (fun m hm => hk m (by rw [Finset.mem_range] at hm; omega)), sub_zero]
    refine (vt_abs hl0 hl k y).trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    have : (M:ℝ) ≤ k := by exact_mod_cast (not_lt.1 hkM)
    linarith

lemma vsum_abs (M : ℕ) (y : ℝ) : |∑ k ∈ Finset.range M, vt l k y| ≤ 1 := by
  obtain ⟨k, hk⟩ := v_single hl0 hl y
  by_cases hkM : k < M
  · rw [Finset.sum_eq_single k (fun m _ hm => hk m hm) (fun h => absurd (Finset.mem_range.2 hkM) h)]
    refine (vt_abs hl0 hl k y).trans ?_
    rw [div_le_one (by positivity)]
    have : (0:ℝ) ≤ k := by positivity
    linarith
  · rw [Finset.sum_eq_zero (fun m hm => hk m (by rw [Finset.mem_range] at hm; omega))]; simp

lemma vf_cont : Continuous (vf l) := by
  have : TendstoUniformly (fun M y => ∑ k ∈ Finset.range M, vt l k y) (vf l) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro e he
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt he
    filter_upwards [eventually_ge_atTop M] with m hm y
    rw [Real.dist_eq]
    refine ((vf_sub hl0 hl m y).trans ?_).trans_lt hM
    apply one_div_le_one_div_of_le (by positivity)
    have : (M:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  refine this.continuous (Eventually.frequently (Eventually.of_forall fun M => ?_))
  refine continuous_finsetSum _ fun k _ => ?_
  exact (gk_cont k).div_const _

lemma vf_supp {y : ℝ} (h : vf l y ≠ 0) : 0 ≤ y ∧ y ≤ 1 := by
  by_contra hc
  apply h
  have : ∀ k, vt l k y = 0 := by
    intro k
    rw [vt]
    rcases le_total y 0 with h1 | h1
    · rw [gk_zero_le hl0 hl k h1, zero_div]
    · rw [gk_zero_ge hl0 hl k, zero_div]
      by_contra h2
      exact hc ⟨h1, by linarith⟩
  simp [vf, this]

lemma vf_van (N : ℕ) (x : ℝ) (hx : x ∈ SS l N) : ∃ r > 0, ∀ y, |y-x| < r → vf l y = 0 := by
  obtain ⟨r, hr, h⟩ := SS_van hl0 hl N x hx
  refine ⟨r, hr, fun y hy => ?_⟩
  have : ∀ k, vt l k y = 0 := fun k => by rw [vt, h k y hy, zero_div]
  simp [vf, this]

/-- harmonic number -/
noncomputable def hA (N : ℕ) : ℝ := ∑ k ∈ Finset.range (N+1), 1/((k:ℝ)+1)

lemma vf_lower (N : ℕ) (x : ℝ) (hx : x ∈ SS l N) (p : ℝ → ℝ) (hp : RH p) (j : ℝ) (hj : 0 ≤ j)
    (hpj : ∀ z, |z| ≤ 1 → j ≤ p z) : j * kap l * hA N ≤ ∫ y, vf l y * (p (x-y)/(x-y)) := by
  obtain ⟨r, hr, hvan⟩ := SS_van hl0 hl N x hx
  have hint : ∀ k, Integrable (fun y => gk l k y * (p (x-y)/(x-y))) := fun k =>
    (van_int (gk_cont k) hp.cont (fun y h => by
      obtain ⟨h1, h2⟩ := gk_supp hl0 hl k y h
      have := pow_pos hl0 (k+1)
      constructor <;> linarith) ⟨r, hr, hvan k⟩).2
  have hM : ∀ M, N+1 ≤ M → j * kap l * hA N ≤ ∫ y, (∑ k ∈ Finset.range M, vt l k y) * (p (x-y)/(x-y)) := by
    intro M hNM
    have e : ∀ y, (∑ k ∈ Finset.range M, vt l k y) * (p (x-y)/(x-y)) =
        ∑ k ∈ Finset.range M, (1/((k:ℝ)+1)) * (gk l k y * (p (x-y)/(x-y))) := by
      intro y
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [vt]; ring
    simp only [e]
    rw [integral_finsetSum _ fun k _ => (hint k).const_mul _]
    simp only [integral_const_mul]
    rw [hA, Finset.mul_sum]
    have hI := fun k => Ik_SS hl0 hl k N x p j hp hj hpj hx
    calc ∑ k ∈ Finset.range (N+1), j * kap l * (1/((k:ℝ)+1))
        ≤ ∑ k ∈ Finset.range (N+1), (1/((k:ℝ)+1)) * ∫ y, gk l k y * (p (x-y)/(x-y)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_left ((hI k).2 ?_) (by positivity)
          rw [Finset.mem_range] at hk; omega
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM) fun k _ _ => ?_
          exact mul_nonneg (by positivity) (hI k).1
  have hlim : Tendsto (fun M => ∫ y, (∑ k ∈ Finset.range M, vt l k y) * (p (x-y)/(x-y))) atTop
      (𝓝 (∫ y, vf l y * (p (x-y)/(x-y)))) := by
    refine tendsto_integral_of_dominated_convergence (indicator (Icc 0 1) fun _ => 1/r) ?_ ?_ ?_ ?_
    · intro M
      have e : ∀ y, (∑ k ∈ Finset.range M, vt l k y) * (p (x-y)/(x-y)) =
        ∑ k ∈ Finset.range M, (1/((k:ℝ)+1)) * (gk l k y * (p (x-y)/(x-y))) := by
        intro y
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [vt]; ring
      simp only [e]
      exact (integrable_finsetSum _ fun k _ => (hint k).const_mul _).aestronglyMeasurable
    · exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
    · intro M
      refine Eventually.of_forall fun y => ?_
      by_cases hy : y ∈ Icc (0:ℝ) 1
      · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_mul]
        by_cases hyx : |y-x| < r
        · rw [Finset.sum_eq_zero (fun k _ => by rw [vt, hvan k y hyx, zero_div]), abs_zero, zero_mul]
          positivity
        · have h1 := vsum_abs hl0 hl M y
          have h2 : |p (x-y)/(x-y)| ≤ 1/r := by
            rw [abs_div, abs_of_nonneg (hp.nn _), abs_sub_comm]
            exact div_le_div₀ zero_le_one (hp.le1 _) hr (not_lt.1 hyx)
          calc _ ≤ 1 * (1/r) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
            _ = _ := one_mul _
      · rw [indicator_of_notMem hy, Finset.sum_eq_zero, zero_mul, norm_zero]
        intro k _
        rw [vt]
        rcases le_total y 0 with h1 | h1
        · rw [gk_zero_le hl0 hl k h1, zero_div]
        · rw [gk_zero_ge hl0 hl k, zero_div]
          by_contra h2
          exact hy ⟨h1, by linarith⟩
    · refine Eventually.of_forall fun y => ?_
      refine Tendsto.mul_const _ ?_
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun M => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      rw [Real.dist_eq, abs_sub_comm]
      exact vf_sub hl0 hl M y
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (N+1)] with M hNM using hM M hNM

end

lemma hA_tendsto : Tendsto hA atTop atTop := by
  have := (tendsto_add_atTop_iff_nat 1).2 Real.tendsto_sum_range_one_div_nat_succ_atTop
  exact this

end OMA.Aux190605541
namespace OMA.Aux190605541

abbrev EE (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def psi {n : ℕ} (w : EE n) : ℝ := max 0 (min 1 (2-‖w‖))

lemma psi_cont {n : ℕ} : Continuous (psi (n := n)) := by unfold psi; fun_prop

lemma psi_nn {n : ℕ} (w : EE n) : 0 ≤ psi w := le_max_left _ _

lemma psi_le {n : ℕ} (w : EE n) : psi w ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma psi_cmp {n : ℕ} {a b : EE n} (h : ‖a‖ ≤ max 1 ‖b‖) : psi b ≤ psi a := by
  unfold psi
  refine max_le_max le_rfl (le_min (min_le_left _ _) ?_)
  rcases le_total ‖b‖ 1 with h1 | h1
  · rw [max_eq_left h1] at h
    exact (min_le_left _ _).trans (by linarith)
  · rw [max_eq_right h1] at h
    exact (min_le_right _ _).trans (by linarith)

lemma psi_zero {n : ℕ} {w : EE n} (h : 2 ≤ ‖w‖) : psi w = 0 := by
  unfold psi
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

lemma norm_ray {n : ℕ} {x w : EE n} (hx : ‖x‖ ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ‖x - a•w‖ ≤ max 1 ‖x - b•w‖ := by
  rcases eq_or_lt_of_le (ha.trans hab) with hb | hb
  · have : a = 0 := by linarith
    subst this; simp [hx]
  · set t := a/b
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by rw [div_le_one hb]; exact hab
    have e : x - a•w = (1-t)•x + t•(x - b•w) := by
      have : a = t*b := by simp only [t]; field_simp
      rw [this, mul_smul, smul_sub, sub_smul, one_smul]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht0, abs_of_nonneg (by linarith)]
    have m1 := le_max_left 1 ‖x - b•w‖
    have m2 := le_max_right 1 ‖x - b•w‖
    nlinarith

lemma psi_RH {n : ℕ} {x : EE n} (hx : ‖x‖ ≤ 1) (w : EE n) : RH (fun z => psi (x - z•w)) where
  cont := psi_cont.comp (by fun_prop)
  nn := fun z => psi_nn _
  le1 := fun z => psi_le _
  anti := fun a b h1 h2 => psi_cmp (norm_ray hx h1 h2)
  mono := fun a b h1 h2 => by
    have := psi_cmp (norm_ray (w := -w) hx h1 h2)
    simpa [smul_neg, neg_smul] using this

noncomputable def wt {n : ℕ} (w : EE n) : ℝ := (1+‖w‖^2) ^ (-((n:ℝ)+2)/2)

lemma wt_pos {n : ℕ} (w : EE n) : 0 < wt w := Real.rpow_pos_of_pos (by positivity) _

lemma wt_int (n : ℕ) : Integrable (wt (n := n)) := by
  have := integrable_rpow_neg_one_add_norm_sq (E := EE n) (μ := volume) (r := (n:ℝ)+2) (by simp)
  exact this

lemma wt_cont {n : ℕ} : Continuous (wt (n := n)) := by
  unfold wt
  refine Continuous.rpow_const (by fun_prop) fun w => Or.inl (by positivity)

noncomputable def rs {n : ℕ} (x : ℝ × EE n) : ℝ := x.1^2 + ‖x.2‖^2

noncomputable def Phi (l : ℝ) {n : ℕ} (x : ℝ × EE n) (z : ℝ × EE n) : ℝ :=
  (vf l (x.1-z.1) * psi (x.2-z.2)) * (z.1 / rs z ^ (((n:ℝ)+2)/2))

noncomputable def cst (l : ℝ) (n : ℕ) : ℝ := 1/2 * kap l * ∫ w in Metric.closedBall (0 : EE n) (1/2), wt w

section
variable {l : ℝ} (hl0 : 0 < l) (hl : 2*l < 1)
include hl0 hl

lemma cst_pos (n : ℕ) : 0 < cst l n := by
  refine mul_pos (mul_pos (by norm_num) (kap_pos hl0 hl)) ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun w => (wt_pos w).le) (wt_int n).integrableOn]
  have : Function.support (wt (n := n)) = univ := by
    ext w; simp [(wt_pos w).ne']
  rw [this, univ_inter]
  exact Metric.measure_closedBall_pos _ _ (by norm_num)

lemma Phi_van {n : ℕ} (N : ℕ) (x : ℝ × EE n) (hx : x.1 ∈ SS l N) :
    ∃ r > 0, ∀ z : ℝ × EE n, |z.1| < r → vf l (x.1-z.1) = 0 := by
  obtain ⟨r, hr, h⟩ := vf_van hl0 hl N x.1 hx
  refine ⟨r, hr, fun z hz => h _ ?_⟩
  rw [sub_sub_cancel_left, abs_neg]; exact hz

lemma Phi_int {n : ℕ} (N : ℕ) (x : ℝ × EE n) (hx : x.1 ∈ SS l N) (hx2 : ‖x.2‖ ≤ 1) :
    Integrable (Phi l x) ((volume : Measure ℝ).prod (volume : Measure (EE n))) := by
  obtain ⟨r, hr, h⟩ := Phi_van hl0 hl N x hx
  have hx01 := SS_sub hl0 hl N _ hx
  have hc : Continuous (Phi l x) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z.1 = 0
    · have : Phi l x =ᶠ[𝓝 z] fun _ => 0 := by
        have ho : IsOpen {w : ℝ × EE n | |w.1| < r} := isOpen_lt (by fun_prop) continuous_const
        filter_upwards [ho.mem_nhds (show |z.1| < r by rw [hz, abs_zero]; exact hr)] with w hw
        rw [Phi, h w hw, zero_mul, zero_mul]
      exact continuousAt_const.congr this.symm
    · have hp : 0 < rs z := by unfold rs; positivity
      refine ContinuousAt.mul (Continuous.continuousAt ?_) (ContinuousAt.div ?_ ?_ ?_)
      · exact ((vf_cont hl0 hl).comp (by fun_prop)).mul (psi_cont.comp (by fun_prop))
      · fun_prop
      · refine ContinuousAt.rpow_const ?_ (Or.inl hp.ne')
        unfold rs; fun_prop
      · exact (Real.rpow_pos_of_pos hp _).ne'
  refine hc.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod (isCompact_closedBall (0 : EE n) 3)) fun z hz => ?_
  by_contra hne
  apply hz
  have h1 : vf l (x.1-z.1) ≠ 0 := fun h' => hne (by rw [Phi, h', zero_mul, zero_mul])
  have h2 : psi (x.2-z.2) ≠ 0 := fun h' => hne (by rw [Phi, h', mul_zero, zero_mul])
  obtain ⟨h3, h4⟩ := vf_supp hl0 hl h1
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [mem_closedBall_zero_iff]
  have h5 : ‖x.2-z.2‖ < 2 := by
    by_contra hc'; exact h2 (psi_zero (not_lt.1 hc'))
  have h6 := norm_sub_norm_le z.2 x.2
  rw [norm_sub_rev] at h6
  linarith

omit hl0 hl in
lemma inner_eq {n : ℕ} (x : ℝ × EE n) (a : ℝ) : ∫ w, Phi l x (a, w) =
    ∫ w, (vf l (x.1-a) * (1/a) * wt w) * psi (x.2 - a•w) := by
  by_cases ha : a = 0
  · subst ha; simp [Phi]
  have h := Measure.integral_comp_smul (volume : Measure (EE n)) (fun w => Phi l x (a, w)) a
  rw [finrank_euclideanSpace_fin, smul_eq_mul, abs_inv] at h
  have hp : 0 < |a^n| := by positivity
  have h2 : ∫ w, Phi l x (a, w) = ∫ w, |a^n| * Phi l x (a, a•w) := by
    rw [integral_const_mul, h, mul_inv_cancel_left₀ hp.ne']
  rw [h2]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have e1 : rs ((a, a•w) : ℝ × EE n) = a^2 * (1+‖w‖^2) := by
    simp only [rs, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have e2 : (a^2)^(((n:ℝ)+2)/2) = |a^n| * a^2 := by
    rw [← sq_abs, ← Real.rpow_natCast |a| 2, ← Real.rpow_mul (abs_nonneg a)]
    rw [show ((2:ℕ):ℝ) * (((n:ℝ)+2)/2) = ((n+2 : ℕ) : ℝ) by push_cast; ring]
    rw [Real.rpow_natCast, Real.rpow_natCast, pow_add, abs_pow]
  have e3 : wt w = ((1+‖w‖^2)^(((n:ℝ)+2)/2))⁻¹ := by
    rw [wt, neg_div, Real.rpow_neg (by positivity)]
  have hq : 0 < (1+‖w‖^2)^(((n:ℝ)+2)/2) := Real.rpow_pos_of_pos (by positivity) _
  show |a^n| * Phi l x (a, a•w) = vf l (x.1-a) * (1/a) * wt w * psi (x.2 - a•w)
  rw [Phi, e1, Real.mul_rpow (by positivity) (by positivity), e2, e3]
  simp only []
  field_simp

lemma V_lower {n : ℕ} (N : ℕ) (x : ℝ × EE n) (hx : x.1 ∈ SS l N) (hx2 : ‖x.2‖ ≤ 1) :
    cst l n * hA N ≤ ∫ z, Phi l x z ∂((volume : Measure ℝ).prod (volume : Measure (EE n))) := by
  have hkap := kap_pos hl0 hl
  have hhA : 0 ≤ hA N := Finset.sum_nonneg fun k _ => by positivity
  rw [integral_prod _ (Phi_int hl0 hl N x hx hx2)]
  simp only [inner_eq]
  -- integrability on the product
  have hone : Continuous (fun _ : ℝ => (1:ℝ)) := continuous_const
  have h1 := (van_int (vf_cont hl0 hl) hone (fun y h => vf_supp hl0 hl h) (vf_van hl0 hl N x.1 hx)).2
  have h2 : Integrable (fun a => vf l (x.1-a) * (1/a)) := by
    have := h1.comp_sub_left x.1
    simpa using this
  have h3 : Integrable (fun z : ℝ × EE n => vf l (x.1-z.1) * (1/z.1) * wt z.2)
      ((volume : Measure ℝ).prod (volume : Measure (EE n))) := h2.mul_prod (wt_int n)
  have h4 : Integrable (fun z : ℝ × EE n => (vf l (x.1-z.1) * (1/z.1) * wt z.2) * psi (x.2 - z.1•z.2))
      ((volume : Measure ℝ).prod (volume : Measure (EE n))) := by
    refine h3.mono (h3.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_)) (Eventually.of_forall fun z => ?_)
    · exact psi_cont.comp (by fun_prop)
    · rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (psi_nn _)]; exact psi_le _
  rw [integral_integral_swap (f := fun a (w : EE n) => (vf l (x.1-a) * (1/a) * wt w) * psi (x.2 - a•w)) h4]
  have h5 : Integrable (fun w : EE n => ∫ a, (vf l (x.1-a) * (1/a) * wt w) * psi (x.2 - a•w)) := h4.integral_prod_right
  have h6 : ∀ w : EE n, ∫ a, (vf l (x.1-a) * (1/a) * wt w) * psi (x.2 - a•w) =
      wt w * ∫ y, vf l y * (psi (x.2 - (x.1-y)•w)/(x.1-y)) := by
    intro w
    rw [← integral_const_mul, ← integral_sub_left_eq_self (fun a => (vf l (x.1-a) * (1/a) * wt w) * psi (x.2 - a•w)) volume x.1]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [sub_sub_cancel]
    ring
  simp only [h6] at h5 ⊢
  have h7 : ∀ w : EE n, 0 ≤ wt w * ∫ y, vf l y * (psi (x.2 - (x.1-y)•w)/(x.1-y)) := by
    intro w
    have := vf_lower hl0 hl N x.1 hx _ (psi_RH hx2 w) 0 le_rfl (fun z _ => psi_nn _)
    rw [zero_mul, zero_mul] at this
    exact mul_nonneg (wt_pos w).le this
  have h8 := setIntegral_le_integral (s := Metric.closedBall (0 : EE n) (1/2)) h5 (Eventually.of_forall h7)
  refine le_trans ?_ h8
  have h9 : cst l n * hA N = ∫ w in Metric.closedBall (0 : EE n) (1/2), wt w * (1/2 * kap l * hA N) := by
    rw [integral_mul_const, cst]; ring
  rw [h9]
  refine setIntegral_mono_on ((wt_int n).integrableOn.mul_const _) h5.integrableOn measurableSet_closedBall fun w hw => ?_
  refine mul_le_mul_of_nonneg_left ?_ (wt_pos w).le
  refine vf_lower hl0 hl N x.1 hx _ (psi_RH hx2 w) (1/2) (by norm_num) fun z hz => ?_
  rw [mem_closedBall_zero_iff] at hw
  have : ‖x.2 - z•w‖ ≤ 3/2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have : |z| * ‖w‖ ≤ 1 * (1/2) := mul_le_mul hz hw (norm_nonneg _) zero_le_one
    linarith
  show 1/2 ≤ psi (x.2 - z•w)
  unfold psi
  refine le_max_of_le_right (le_min (by norm_num) (by linarith))

end

/-! ### Hoelder map and content -/

noncomputable def Fm (l : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun x => max 0 (min 1 ((x-(l+eta l))/eta l))
  | N+1 => fun x => 1/2 * Fm l N (x/l) + 1/2 * Fm l N ((x-(1-l))/l)

section
variable {l : ℝ} (hl0 : 0 < l) (hl : 2*l < 1)
include hl0 hl

lemma Fm_01 (N : ℕ) : ∀ x, 0 ≤ Fm l N x ∧ Fm l N x ≤ 1 := by
  induction N with
  | zero => intro x; exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  | succ N ih =>
    intro x
    have a := ih (x/l)
    have b := ih ((x-(1-l))/l)
    simp only [Fm]
    constructor <;> linarith

lemma Fm_low (N : ℕ) : ∀ x, x ≤ 0 → Fm l N x = 0 := by
  have he := eta_pos hl0 hl
  induction N with
  | zero =>
    intro x hx
    refine max_eq_left ((min_le_right _ _).trans ?_)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) he.le
  | succ N ih =>
    intro x hx
    simp only [Fm]
    rw [ih _ (div_nonpos_of_nonpos_of_nonneg hx hl0.le), ih _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hl0.le)]
    ring

lemma Fm_high (N : ℕ) : ∀ x, 1 ≤ x → Fm l N x = 1 := by
  have he := eta_pos hl0 hl
  have hee : eta l = (1-2*l)/8 := rfl
  induction N with
  | zero =>
    intro x hx
    simp only [Fm]
    rw [min_eq_left, max_eq_right zero_le_one]
    rw [le_div_iff₀ he]; linarith
  | succ N ih =>
    intro x hx
    simp only [Fm]
    rw [ih (x/l) (by rw [le_div_iff₀ hl0]; linarith), ih ((x-(1-l))/l) (by rw [le_div_iff₀ hl0]; linarith)]
    ring

lemma Fm_holder {s C : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hls : 2 * l^s = 1) (hC1 : 1 ≤ C * (eta l))
    (hC2 : 1 ≤ C * (1-2*l)^s) (hC : 0 ≤ C) (N : ℕ) :
    ∀ x y, x ≤ y → Fm l N y - Fm l N x ≤ C * (y-x)^s := by
  have he := eta_pos hl0 hl
  have hee : eta l = (1-2*l)/8 := rfl
  have hsc : ∀ t : ℝ, 0 ≤ t → 1/2 * (C * (t/l)^s) = C * t^s := by
    intro t ht
    rw [Real.div_rpow ht hl0.le]
    have : l^s = 1/2 := by linarith
    rw [this]; ring
  induction N with
  | zero =>
    intro x y hxy
    have h01 := Fm_01 hl0 hl 0
    rcases le_total 1 (y-x) with h | h
    · have h1 : 1 ≤ C := by nlinarith
      have h2 : 1 ≤ (y-x)^s := Real.one_le_rpow h hs0.le
      have := (h01 x).1; have := (h01 y).2
      nlinarith
    · have h1 : y - x ≤ (y-x)^s := by
        have := Real.rpow_le_rpow_of_exponent_ge' (by linarith) h hs0.le hs1
        rwa [Real.rpow_one] at this
      have h2 : Fm l 0 y - Fm l 0 x ≤ (y-x)/eta l := by
        simp only [Fm]
        have e : (y-(l+eta l))/eta l = (x-(l+eta l))/eta l + (y-x)/eta l := by ring
        have hp : 0 ≤ (y-x)/eta l := div_nonneg (by linarith) he.le
        rw [e]
        set A := (x-(l+eta l))/eta l
        set B := (y-x)/eta l
        have : max 0 (min 1 (A+B)) ≤ max 0 (min 1 A) + B := by
          refine max_le (by have := le_max_left 0 (min 1 A); linarith) ?_
          have h3 := le_max_right 0 (min 1 A)
          rcases le_total 1 A with h4 | h4
          · rw [min_eq_left h4] at h3 ⊢
            exact (min_le_left _ _).trans (by linarith)
          · rw [min_eq_right h4] at h3 ⊢
            exact (min_le_right _ _).trans (by linarith)
        linarith
      have h3 : (y-x)/eta l ≤ C*(y-x) := by
        rw [div_le_iff₀ he]; nlinarith
      have h4 : C*(y-x) ≤ C*(y-x)^s := mul_le_mul_of_nonneg_left h1 hC
      linarith
  | succ N ih =>
    intro x y hxy
    have h01 := Fm_01 hl0 hl (N+1)
    rcases le_total (1-2*l) (y-x) with h | h
    · have h2 : (1-2*l)^s ≤ (y-x)^s := Real.rpow_le_rpow (by linarith) h hs0.le
      have := (h01 x).1; have := (h01 y).2
      have : C*(1-2*l)^s ≤ C*(y-x)^s := mul_le_mul_of_nonneg_left h2 hC
      linarith
    · simp only [Fm]
      rcases le_total y (1-l) with hy | hy
      · rw [Fm_low hl0 hl N ((y-(1-l))/l) (div_nonpos_of_nonpos_of_nonneg (by linarith) hl0.le),
          Fm_low hl0 hl N ((x-(1-l))/l) (div_nonpos_of_nonpos_of_nonneg (by linarith) hl0.le)]
        have := ih (x/l) (y/l) (div_le_div_of_nonneg_right hxy hl0.le)
        rw [← sub_div] at this
        have h2 := hsc (y-x) (by linarith)
        linarith
      · rw [Fm_high hl0 hl N (y/l) (by rw [le_div_iff₀ hl0]; linarith),
          Fm_high hl0 hl N (x/l) (by rw [le_div_iff₀ hl0]; linarith)]
        have := ih ((x-(1-l))/l) ((y-(1-l))/l) (div_le_div_of_nonneg_right (by linarith) hl0.le)
        rw [← sub_div, show y-(1-l)-(x-(1-l)) = y - x by ring] at this
        have h2 := hsc (y-x) (by linarith)
        linarith

lemma Fm_mono (N : ℕ) : Monotone (Fm l N) := by
  have he := eta_pos hl0 hl
  induction N with
  | zero =>
    intro x y h
    simp only [Fm]
    refine max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) he.le))
  | succ N ih =>
    intro x y h
    simp only [Fm]
    have a := ih (div_le_div_of_nonneg_right h hl0.le : x/l ≤ y/l)
    have b := ih (div_le_div_of_nonneg_right (by linarith) hl0.le : (x-(1-l))/l ≤ (y-(1-l))/l)
    linarith

lemma Fm_surj (N : ℕ) : ∀ t, 0 ≤ t → t ≤ 1 → ∃ x ∈ SS l N, Fm l N x = t := by
  have he := eta_pos hl0 hl
  induction N with
  | zero =>
    intro t h0 h1
    refine ⟨l + eta l + t*eta l, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    simp only [Fm]
    rw [show (l + eta l + t*eta l - (l+eta l))/eta l = t by field_simp; ring, min_eq_right h1, max_eq_right h0]
  | succ N ih =>
    intro t h0 h1
    rcases le_total t (1/2) with h | h
    · obtain ⟨x, hx, hF⟩ := ih (2*t) (by linarith) (by linarith)
      have hx1 := SS_sub hl0 hl N x hx
      have e : l*x/l = x := by field_simp
      refine ⟨l*x, Or.inl (by rw [e]; exact hx), ?_⟩
      simp only [Fm]
      rw [e, hF, Fm_low hl0 hl N _ (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hl0.le)]
      ring
    · obtain ⟨x, hx, hF⟩ := ih (2*t-1) (by linarith) (by linarith)
      have hx1 := SS_sub hl0 hl N x hx
      have e : (l*x+(1-l)-(1-l))/l = x := by field_simp; ring
      refine ⟨l*x+(1-l), Or.inr (by rw [e]; exact hx), ?_⟩
      simp only [Fm]
      rw [e, hF, Fm_high hl0 hl N _ (by rw [le_div_iff₀ hl0]; nlinarith)]
      ring

end
end OMA.Aux190605541
namespace OMA.Aux190605541
open OMA.S_arxiv_1906_05541

lemma content_empty {n : ℕ} {s : ℝ} (hs : 0 < s) : content s (∅ : Set (Ambient n)) = 0 := by
  refine le_antisymm ?_ (zero_le)
  unfold content
  refine (iInf_le _ ⟨fun _ => (0, 0), empty_subset _⟩).trans ?_
  simp [ENNReal.zero_rpow_of_pos hs]

lemma content_lower {l : ℝ} (hl0 : 0 < l) (hl : 2*l < 1) (n : ℕ) {s' C : ℝ} (hs0 : 0 < s') (hs1 : s' ≤ 1)
    (hls : 2 * l^s' = 1) (hC1 : 1 ≤ C * (eta l)) (hC2 : 1 ≤ C * (1-2*l)^s') (hC : 0 ≤ C) :
    ∃ c0 : ℝ≥0∞, c0 ≠ 0 ∧ ∀ (N : ℕ) (A : Set (Ambient n)), {x | x.1 ∈ SS l N ∧ ‖x.2‖ ≤ 1} ⊆ A →
      c0 ≤ content ((n:ℝ)+s') A := by
  let b : ℝ≥0∞ := volume (Metric.closedBall (0 : EE n) 1)
  let D : ℝ≥0∞ := ENNReal.ofReal (C*2^s') * volume (Metric.ball (0 : EE n) 1)
  have hb : b ≠ 0 := (Metric.measure_closedBall_pos _ _ zero_lt_one).ne'
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  refine ⟨b / D, ENNReal.div_ne_zero.2 ⟨hb, hD⟩, fun N A hA => ?_⟩
  unfold content
  refine le_iInf fun c => ?_
  refine ENNReal.div_le_of_le_mul ?_
  let B : ℕ → Set (ℝ × EE n) := fun j =>
    Icc (Fm l N ((c.1 j).1.1 - (c.1 j).2)) (Fm l N ((c.1 j).1.1 + (c.1 j).2)) ×ˢ Metric.ball (c.1 j).1.2 (c.1 j).2
  have hsub : Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0 : EE n) 1 ⊆ ⋃ j, B j := by
    rintro ⟨t, w⟩ ⟨⟨ht0, ht1⟩, hw⟩
    obtain ⟨x, hx, rfl⟩ := Fm_surj hl0 hl N t ht0 ht1
    rw [mem_closedBall_zero_iff] at hw
    have hm := c.2 (hA (show ((x, w) : Ambient n) ∈ _ from ⟨hx, hw⟩))
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    obtain ⟨hr, hj⟩ := hj
    have hr' : (0:ℝ) < (c.1 j).2 := hr
    have hj' : (x - (c.1 j).1.1)^2 + ‖w - (c.1 j).1.2‖^2 < ((c.1 j).2 : ℝ)^2 := hj
    have h1 : |x - (c.1 j).1.1| < (c.1 j).2 := by
      apply abs_lt_of_sq_lt_sq _ hr'.le
      have := sq_nonneg ‖w - (c.1 j).1.2‖
      linarith
    have h2 : ‖w - (c.1 j).1.2‖ < (c.1 j).2 := by
      apply lt_of_pow_lt_pow_left₀ 2 hr'.le
      have := sq_nonneg (x - (c.1 j).1.1)
      linarith
    rw [abs_lt] at h1
    refine mem_iUnion.2 ⟨j, ⟨Fm_mono hl0 hl N (by linarith), Fm_mono hl0 hl N (by linarith)⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]; exact h2
  have hvol : ((volume : Measure ℝ).prod (volume : Measure (EE n))) (Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0 : EE n) 1) = b := by
    rw [Measure.prod_prod, Real.volume_Icc]; simp [b]
  have hBj : ∀ j, ((volume : Measure ℝ).prod (volume : Measure (EE n))) (B j) ≤ D * ((c.1 j).2 : ℝ≥0∞)^((n:ℝ)+s') := by
    intro j
    rw [Measure.prod_prod, Real.volume_Icc]
    rcases eq_or_lt_of_le (zero_le : 0 ≤ (c.1 j).2) with h0 | h0
    · rw [← h0]; simp
    have hr : (0:ℝ) < (c.1 j).2 := h0
    rw [Measure.addHaar_ball_of_pos _ _ hr, finrank_euclideanSpace_fin]
    have h1 := Fm_holder hl0 hl hs0 hs1 hls hC1 hC2 hC N ((c.1 j).1.1 - (c.1 j).2) ((c.1 j).1.1 + (c.1 j).2) (by linarith)
    rw [show (c.1 j).1.1 + ((c.1 j).2:ℝ) - ((c.1 j).1.1 - (c.1 j).2) = 2*(c.1 j).2 by ring, Real.mul_rpow (by norm_num) hr.le] at h1
    have h2 : ((c.1 j).2 : ℝ≥0∞)^((n:ℝ)+s') = ENNReal.ofReal (((c.1 j).2:ℝ)^s') * ENNReal.ofReal (((c.1 j).2:ℝ)^n) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_add hr,
        ← ENNReal.ofReal_rpow_of_pos hr, ENNReal.ofReal_coe_nnreal, add_comm]
    rw [h2]
    calc _ ≤ ENNReal.ofReal (C * (2^s' * ((c.1 j).2:ℝ)^s')) * (ENNReal.ofReal (((c.1 j).2:ℝ)^n) * volume (Metric.ball (0 : EE n) 1)) := by
          gcongr
      _ = _ := by
          rw [← mul_assoc C, ENNReal.ofReal_mul (by positivity)]
          ring
  calc b = _ := hvol.symm
    _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_iUnion_le _
    _ ≤ ∑' j, D * ((c.1 j).2 : ℝ≥0∞)^((n:ℝ)+s') := ENNReal.tsum_le_tsum hBj
    _ = _ := by rw [ENNReal.tsum_mul_left, mul_comm]

noncomputable def uf (l : ℝ) (n : ℕ) (x : Ambient n) : ℝ := vf l x.1 * psi x.2

lemma riesz_lower {l : ℝ} (hl0 : 0 < l) (hl : 2*l < 1) {n : ℕ} (N : ℕ) (x : Ambient n) (hx : x.1 ∈ SS l N) (hx2 : ‖x.2‖ ≤ 1) :
    cst l n * hA N ≤ Real.sqrt (radiusSquared (riesz (uf l n) x)) := by
  obtain ⟨r, hr, hv⟩ := Phi_van hl0 hl N x hx
  have hz : ∀ ε < r^2, ∀ z : Ambient n, z ∉ {z | ε < radiusSquared z} → uf l n (x-z) = 0 := by
    intro ε hε z hz
    have h1 : z.1^2 + ‖z.2‖^2 ≤ ε := not_lt.1 hz
    have h2 : |z.1| < r := by
      apply abs_lt_of_sq_lt_sq _ hr.le
      have := sq_nonneg ‖z.2‖
      linarith
    show vf l (x.1-z.1) * psi (x.2-z.2) = 0
    rw [hv z h2, zero_mul]
  let V := ∫ z, Phi l x z ∂((volume : Measure ℝ).prod (volume : Measure (EE n)))
  let W : EE n := ∫ z : Ambient n, (uf l n (x-z) / radiusSquared z ^ (((n:ℝ)+2)/2)) • z.2
    ∂((volume : Measure ℝ).prod (volume : Measure (EE n)))
  have hlim : riesz (uf l n) x = (V, W) := by
    unfold riesz
    apply Tendsto.limUnder_eq
    refine tendsto_const_nhds.congr' ?_
    have hmem : Iio (r^2) ∈ 𝓝[>] (0:ℝ) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
    filter_upwards [hmem] with ε hε
    refine Prod.ext ?_ ?_
    · refine (setIntegral_eq_integral_of_forall_compl_eq_zero (f := Phi l x) fun z hz' => ?_).symm
      show uf l n (x-z) * _ = 0
      rw [hz ε hε z hz', zero_mul]
    · refine (setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun z : Ambient n => (uf l n (x-z) / radiusSquared z ^ (((n:ℝ)+2)/2)) • z.2) fun z hz' => ?_).symm
      rw [hz ε hε z hz', zero_div, zero_smul]
  rw [hlim]
  refine (V_lower hl0 hl N x hx hx2).trans ?_
  apply Real.le_sqrt_of_sq_le
  show V^2 ≤ V^2 + ‖W‖^2
  have := sq_nonneg ‖W‖
  linarith

theorem solve : ∀ n : ℕ, 0 < n → ∀ β : ℝ, 0 < β → β < 1 →
    ∃ u : Ambient n → ℝ, InContentL1 (n + 1 - β) u ∧
      (⨆ t : ℝ, ⨆ _ : 0 < t,
        ENNReal.ofReal t * content (n + 1 - β) {x | t < Real.sqrt (radiusSquared (riesz u x))}) = ⊤ := by
  intro n _ β hb0 hb1
  set s' := 1 - β with hs'
  have hs0 : 0 < s' := by linarith
  have hs1 : s' ≤ 1 := by linarith
  have hs1' : s' < 1 := by linarith
  have hse : (n:ℝ) + 1 - β = n + s' := by rw [hs']; ring
  let l : ℝ := (1/2:ℝ)^(1/s')
  have hl0 : 0 < l := by positivity
  have hls : l^s' = 1/2 := by
    simp only [l]
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hs0.ne', Real.rpow_one]
  have hl : 2*l < 1 := by
    have : l < (1/2:ℝ)^(1:ℝ) := by
      apply Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num)
      rw [lt_div_iff₀ hs0]; linarith
    rw [Real.rpow_one] at this
    linarith
  have he := eta_pos hl0 hl
  have hg : 0 < (1-2*l)^s' := Real.rpow_pos_of_pos (by linarith) _
  let C : ℝ := 1/eta l + 1/(1-2*l)^s'
  have hC1 : 1 ≤ C * eta l := by
    have : C * eta l = 1 + 1/(1-2*l)^s' * eta l := by simp only [C]; field_simp
    rw [this]
    have : 0 ≤ 1/(1-2*l)^s' * eta l := by positivity
    linarith
  have hC2 : 1 ≤ C * (1-2*l)^s' := by
    have : C * (1-2*l)^s' = 1 + 1/eta l * (1-2*l)^s' := by simp only [C]; field_simp; ring
    rw [this]
    have : 0 ≤ 1/eta l * (1-2*l)^s' := by positivity
    linarith
  obtain ⟨c0, hc0, hcon⟩ := content_lower hl0 hl n hs0 hs1 (by rw [hls]; norm_num) hC1 hC2 (by positivity)
  have hcst := cst_pos hl0 hl n
  refine ⟨uf l n, ?_, ?_⟩
  · intro ε hε
    refine ⟨uf l n, ?_, ?_, ?_⟩
    · exact ((vf_cont hl0 hl).comp continuous_fst).mul (psi_cont.comp continuous_snd)
    · refine HasCompactSupport.intro ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_closedBall (0 : EE n) 2)) fun z hz => ?_
      by_contra hne
      apply hz
      have h1 : vf l z.1 ≠ 0 := fun h' => hne (by rw [uf, h', zero_mul])
      have h2 : psi z.2 ≠ 0 := fun h' => hne (by rw [uf, h', mul_zero])
      refine ⟨vf_supp hl0 hl h1, ?_⟩
      rw [mem_closedBall_zero_iff]
      by_contra hc
      exact h2 (psi_zero (not_le.1 hc).le)
    · have : choquet ((n:ℝ)+1-β) (uf l n - uf l n) = 0 := by
        unfold choquet
        rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi]
        · simp
        · intro t ht
          have : {x : Ambient n | t < |(uf l n - uf l n) x|} = ∅ := by
            ext x
            simp only [sub_self, Pi.zero_apply, abs_zero, mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
            exact (mem_Ioi.1 ht).le
          show content _ {x : Ambient n | t < |(uf l n - uf l n) x|} = 0
          rw [this, content_empty]
          have : (0:ℝ) ≤ n := by positivity
          linarith
      rw [this]
      exact ENNReal.ofReal_pos.2 hε
  · by_contra hne
    set S := (⨆ t : ℝ, ⨆ _ : 0 < t,
        ENNReal.ofReal t * content ((n:ℝ) + 1 - β) {x | t < Real.sqrt (radiusSquared (riesz (uf l n) x))}) with hS
    have hApos : ∀ N, 0 < hA N := fun N => Finset.sum_pos (fun k _ => by positivity) ⟨0, by simp⟩
    have key : ∀ N, ENNReal.ofReal (cst l n * hA N / 2) * c0 ≤ S := by
      intro N
      have hp : 0 < cst l n * hA N := mul_pos hcst (hApos N)
      have ht : 0 < cst l n * hA N / 2 := by linarith
      have h1 : c0 ≤ content ((n:ℝ)+1-β) {x | cst l n * hA N / 2 < Real.sqrt (radiusSquared (riesz (uf l n) x))} := by
        rw [hse]
        refine hcon N _ ?_
        rintro x ⟨hx, hx2⟩
        have := riesz_lower hl0 hl N x hx hx2
        show cst l n * hA N / 2 < Real.sqrt (radiusSquared (riesz (uf l n) x))
        linarith
      refine (mul_le_mul_of_nonneg_left h1 zero_le).trans ?_
      exact le_iSup₂_of_le (f := fun (t : ℝ) (_ : 0 < t) => ENNReal.ofReal t * content ((n:ℝ) + 1 - β) {x | t < Real.sqrt (radiusSquared (riesz (uf l n) x))}) _ ht le_rfl
    have hfin : S / c0 ≠ ⊤ := ENNReal.div_ne_top hne hc0
    have hb : ∀ N, cst l n * hA N / 2 ≤ (S/c0).toReal := by
      intro N
      rw [← ENNReal.ofReal_le_iff_le_toReal hfin]
      by_cases hct : c0 = ⊤
      · exfalso
        have := key N
        rw [hct, ENNReal.mul_top (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; have := mul_pos hcst (hApos N); linarith)] at this
        exact hne (top_le_iff.1 this)
      · exact (ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hct)).2 (key N)
    have ht : Tendsto (fun N => cst l n * hA N / 2) atTop atTop :=
      (hA_tendsto.const_mul_atTop hcst).atTop_div_const (by norm_num)
    obtain ⟨N, hN⟩ := (ht.eventually_gt_atTop (S/c0).toReal).exists
    exact absurd (hb N) (not_le.2 hN)

end OMA.Aux190605541

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_05541.main :=
  OMA.Aux190605541.solve
