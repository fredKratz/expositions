import OMAStatements.S_arxiv_2404_10106
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace DisproofArxiv240410106

open Filter MeasureTheory Finset OMA.S_arxiv_2404_10106
open scoped BigOperators Topology BoundedContinuousFunction Classical

noncomputable section

/-! ### Part A: Phase-coexistence point at `α = 90` -/

lemma exp_one_gt : (2.718 : ℝ) < Real.exp 1 :=
  lt_trans (by norm_num) Real.exp_one_gt_d9

lemma exp_nat_gt_pow2 (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
  calc (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k :=
        pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt]) k
    _ = Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul]; simp

lemma log_lt_of_lt_exp_nat {x : ℝ} (hx : 0 < x) {k : ℕ} (hk0 : k ≠ 0)
    (hk : x < (2.718 : ℝ) ^ k) : Real.log x < (k : ℝ) := by
  rw [Real.log_lt_iff_lt_exp hx]
  calc x < (2.718 : ℝ) ^ k := hk
    _ < (Real.exp 1) ^ k := pow_lt_pow_left₀ exp_one_gt (by norm_num) hk0
    _ = Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul]; simp

def binEnt (u : ℝ) : ℝ := u * Real.log u + (1 - u) * Real.log (1 - u)

lemma freeEnergy_90 (h u : ℝ) :
    freeEnergy 90 h u = 15 * u ^ 3 + h * u / 2 - binEnt u / 2 := by
  unfold freeEnergy binEnt; ring

lemma continuous_binEnt : Continuous binEnt := by
  have h1 : Continuous (fun u : ℝ => u * Real.log u) := Real.continuous_mul_log
  exact h1.add (h1.comp (continuous_const.sub continuous_id))

lemma continuous_freeEnergy (h : ℝ) : Continuous (freeEnergy 90 h) := by
  have heq : freeEnergy 90 h = fun u => 15 * u ^ 3 + h * u / 2 - binEnt u / 2 := by
    ext u; exact freeEnergy_90 h u
  rw [heq]
  exact (((continuous_pow 3).const_mul 15).add
    ((continuous_id.const_mul h).div_const 2)).sub (continuous_binEnt.div_const 2)

lemma continuousOn_freeEnergy (h : ℝ) : ContinuousOn (freeEnergy 90 h) (Set.Icc 0 1) :=
  (continuous_freeEnergy h).continuousOn

lemma binEnt_nonpos {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : binEnt u ≤ 0 := by
  unfold binEnt
  have h1 : u * Real.log u ≤ 0 := by
    rcases eq_or_lt_of_le hu.1 with rfl | hpos
    · simp
    · exact mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hpos.le hu.2)
  have h2 : (1 - u) * Real.log (1 - u) ≤ 0 := by
    rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · simp
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (Real.log_nonpos (by linarith) (by linarith [hu.1]))
  linarith

lemma neg_binEnt_le_log_two {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : -binEnt u ≤ Real.log 2 := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · simp [binEnt]; positivity
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · simp [binEnt]; positivity
  have h1u : 0 < 1 - u := by linarith
  have h1 : u * Real.log (1 / (2 * u)) ≤ u * (1 / (2 * u) - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hu0.le
  have h2 : (1 - u) * Real.log (1 / (2 * (1 - u))) ≤ (1 - u) * (1 / (2 * (1 - u)) - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) h1u.le
  have h1' : u * (-Real.log 2 - Real.log u) ≤ 1 / 2 - u := by
    have : Real.log (1 / (2 * u)) = -Real.log 2 - Real.log u := by
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hu0.ne']; ring
    rw [this] at h1
    exact h1.trans_eq (by field_simp)
  have h2' : (1 - u) * (-Real.log 2 - Real.log (1 - u)) ≤ 1 / 2 - (1 - u) := by
    have : Real.log (1 / (2 * (1 - u))) = -Real.log 2 - Real.log (1 - u) := by
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) h1u.ne']; ring
    rw [this] at h2
    exact h2.trans_eq (by field_simp)
  unfold binEnt; linarith

lemma neg_one_sub_mul_log_le {x : ℝ} (hx1 : x < 1) :
    -(1 - x) * Real.log (1 - x) ≤ x := by
  have hpos : 0 < 1 - x := by linarith
  have hlog : Real.log (1 / (1 - x)) ≤ 1 / (1 - x) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [one_div, Real.log_inv] at hlog
  have hm := mul_le_mul_of_nonneg_left hlog hpos.le
  have hrhs : (1 - x) * ((1 - x)⁻¹ - 1) = x := by field_simp; ring
  linarith

lemma neg_binEnt_le_small {x : ℝ} (hx1 : x < 1) :
    -binEnt x ≤ x * (1 - Real.log x) := by
  have h := neg_one_sub_mul_log_le hx1
  unfold binEnt; linarith

lemma binEnt_symm (x : ℝ) : binEnt (1 - x) = binEnt x := by
  unfold binEnt; ring_nf

def fDeriv (h u : ℝ) : ℝ := (90 * u ^ 2 + h - Real.log u + Real.log (1 - u)) / 2

lemma hasDerivAt_freeEnergy (h : ℝ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (freeEnergy 90 h) (fDeriv h u) u := by
  have h1u : 0 < 1 - u := by linarith
  have heq : freeEnergy 90 h = fun x => 15 * x ^ 3 + h * x / 2 - binEnt x / 2 := by
    ext x; exact freeEnergy_90 h x
  rw [heq]
  have hd1 := ((hasDerivAt_id u).pow 3).const_mul (15 : ℝ)
  have hd2 := ((hasDerivAt_id u).const_mul h).div_const (2 : ℝ)
  have hd3 := Real.hasDerivAt_mul_log hu0.ne'
  have hd4 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x))
      ((Real.log (1 - u) + 1) * -1) u :=
    ((Real.hasDerivAt_mul_log h1u.ne').comp u
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u))).congr_deriv (by ring)
  exact ((hd1.add hd2).sub ((hd3.add hd4).div_const 2)).congr_deriv
    (by unfold fDeriv; dsimp only [id]; ring)

lemma hasDerivAt_fDeriv (h : ℝ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fDeriv h) ((180 * u ^ 2 * (1 - u) - 1) / (2 * u * (1 - u))) u := by
  have h1u : 0 < 1 - u := by linarith
  have hd1 := (((hasDerivAt_id u).pow 2).const_mul (90 : ℝ)).add_const h
  have hd2 := Real.hasDerivAt_log hu0.ne'
  have hd3 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 - u)⁻¹) u :=
    (HasDerivAt.comp u (Real.hasDerivAt_log h1u.ne')
      ((hasDerivAt_const u 1).sub (hasDerivAt_id u))).congr_deriv (by ring)
  refine (((hd1.sub hd2).add hd3).div_const 2).congr_deriv ?_
  have hu0' : u ≠ 0 := hu0.ne'
  have h1u' : 1 - u ≠ 0 := h1u.ne'
  dsimp only [id]; field_simp; ring

lemma deriv2_freeEnergy (h : ℝ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    deriv^[2] (freeEnergy 90 h) x = (180 * x ^ 2 * (1 - x) - 1) / (2 * x * (1 - x)) := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  have hdeq : ∀ᶠ y in 𝓝 x, deriv (freeEnergy 90 h) y = fDeriv h y := by
    filter_upwards [Ioo_mem_nhds hx0 hx1] with y hy
    exact (hasDerivAt_freeEnergy h hy.1 hy.2).deriv
  rw [Filter.EventuallyEq.deriv_eq hdeq, (hasDerivAt_fDeriv h hx0 hx1).deriv]

def hLo : ℝ := -30
def hHi : ℝ := -30 + 1 / 1000000

lemma strictConcaveOn_left (h : ℝ) : StrictConcaveOn ℝ (Set.Icc 0 (1 / 16)) (freeEnergy 90 h) := by
  apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _)
    ((continuousOn_freeEnergy h).mono (Set.Icc_subset_Icc (by norm_num) (by norm_num)))
  intro x hx; rw [interior_Icc] at hx
  rw [deriv2_freeEnergy h hx.1 (by linarith [hx.2])]
  exact div_neg_of_neg_of_pos (by nlinarith [hx.1, hx.2, sq_nonneg x])
    (mul_pos (mul_pos (by norm_num) hx.1) (by linarith [hx.2]))

lemma strictConcaveOn_right (h : ℝ) :
    StrictConcaveOn ℝ (Set.Icc (199 / 200) 1) (freeEnergy 90 h) := by
  apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _)
    ((continuousOn_freeEnergy h).mono (Set.Icc_subset_Icc (by norm_num) (by norm_num)))
  intro x hx; rw [interior_Icc] at hx
  rw [deriv2_freeEnergy h (by linarith [hx.1]) hx.2]
  exact div_neg_of_neg_of_pos (by nlinarith [hx.1, hx.2, sq_nonneg (1 - x)])
    (mul_pos (mul_pos (by norm_num) (by linarith [hx.1])) (by linarith [hx.2]))

lemma strictConvexOn_mid (h : ℝ) :
    StrictConvexOn ℝ (Set.Icc (1 / 10) (99 / 100)) (freeEnergy 90 h) := by
  apply strictConvexOn_of_deriv2_pos (convex_Icc _ _)
    ((continuousOn_freeEnergy h).mono (Set.Icc_subset_Icc (by norm_num) (by norm_num)))
  intro x hx; rw [interior_Icc] at hx
  rw [deriv2_freeEnergy h (by linarith [hx.1]) (by linarith [hx.2])]
  refine div_pos ?_
    (mul_pos (mul_pos (by norm_num) (by linarith [hx.1])) (by linarith [hx.2]))
  by_cases hcase : x ≤ 2 / 3
  · have : 0 ≤ (x - 1 / 10) * (180 * x * (2 / 3 - x) + 18 * (2 / 3 - x) + 42 * x) :=
      mul_nonneg (by linarith [hx.1]) (by nlinarith [hx.1])
    nlinarith
  · have : 0 ≤ (99 / 100 - x) * (180 * (x - 2 / 3) * x + 2) :=
      mul_nonneg (by linarith [hx.2]) (by nlinarith)
    nlinarith

lemma strictAntiOn_bridge1 {h : ℝ} (hh : h ≤ hHi) :
    StrictAntiOn (freeEnergy 90 h) (Set.Icc (1 / 16) (1 / 10)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    ((continuousOn_freeEnergy h).mono (Set.Icc_subset_Icc (by norm_num) (by norm_num)))
  intro x hx; rw [interior_Icc] at hx
  have hx0 : 0 < x := by linarith [hx.1]
  have hx1 : x < 1 := by linarith [hx.2]
  rw [(hasDerivAt_freeEnergy h hx0 hx1).deriv]; unfold fDeriv
  have hratio : 1 / 15 < x / (1 - x) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith [hx.1]
  have hlog15 : Real.log 15 < 3 := log_lt_of_lt_exp_nat (by norm_num) (by norm_num) (by norm_num)
  have hlog : -3 < Real.log x - Real.log (1 - x) := by
    rw [← Real.log_div hx0.ne' (by linarith)]
    have := Real.log_lt_log (by norm_num) hratio
    rw [one_div, Real.log_inv] at this; linarith
  unfold hHi at hh
  nlinarith [hx.1, hx.2]

lemma strictMonoOn_bridge2 {h : ℝ} (hh : hLo ≤ h) :
    StrictMonoOn (freeEnergy 90 h) (Set.Icc (99 / 100) (199 / 200)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    ((continuousOn_freeEnergy h).mono (Set.Icc_subset_Icc (by norm_num) (by norm_num)))
  intro x hx; rw [interior_Icc] at hx
  have hx0 : 0 < x := by linarith [hx.1]
  have hx1 : x < 1 := by linarith [hx.2]
  rw [(hasDerivAt_freeEnergy h hx0 hx1).deriv]; unfold fDeriv
  have hratio : x / (1 - x) < 199 := by rw [div_lt_iff₀ (by linarith)]; linarith [hx.2]
  have hlog199 : Real.log 199 < 6 := log_lt_of_lt_exp_nat (by norm_num) (by norm_num) (by norm_num)
  have hlog : Real.log x - Real.log (1 - x) < 6 := by
    rw [← Real.log_div hx0.ne' (by linarith)]
    linarith [Real.log_lt_log (by positivity) hratio]
  unfold hLo at hh
  nlinarith [hx.1]

lemma sup_Icc_continuous {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ 1) :
    Continuous (fun h : ℝ => sSup (freeEnergy 90 h '' Set.Icc a b)) := by
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab
  rw [continuous_iff_continuousAt]; intro h₀; rw [Metric.continuousAt_iff]; intro ε hε
  refine ⟨ε, hε, fun {h} hh => ?_⟩
  rw [Real.dist_eq] at hh ⊢
  have hbd : ∀ h' : ℝ, BddAbove (freeEnergy 90 h' '' Set.Icc a b) := fun h' =>
    (isCompact_Icc.image_of_continuousOn
      ((continuousOn_freeEnergy h').mono (Set.Icc_subset_Icc ha hb))).bddAbove
  have hpt : ∀ u ∈ Set.Icc a b, |freeEnergy 90 h u - freeEnergy 90 h₀ u| ≤ |h - h₀| / 2 := by
    intro u hu
    have hu0 : 0 ≤ u := le_trans ha hu.1
    have hu1 : u ≤ 1 := le_trans hu.2 hb
    have : freeEnergy 90 h u - freeEnergy 90 h₀ u = (h - h₀) * u / 2 := by
      unfold freeEnergy; ring
    rw [this, abs_div, abs_mul, abs_of_nonneg hu0, show |(2 : ℝ)| = 2 by norm_num]
    linarith [mul_le_mul_of_nonneg_left hu1 (abs_nonneg (h - h₀))]
  have hle1 : sSup (freeEnergy 90 h '' Set.Icc a b) ≤
      sSup (freeEnergy 90 h₀ '' Set.Icc a b) + |h - h₀| / 2 := by
    apply csSup_le (hne.image _); rintro _ ⟨u, hu, rfl⟩
    linarith [(abs_le.mp (hpt u hu)).2, le_csSup (hbd h₀) ⟨u, hu, rfl⟩]
  have hle2 : sSup (freeEnergy 90 h₀ '' Set.Icc a b) ≤
      sSup (freeEnergy 90 h '' Set.Icc a b) + |h - h₀| / 2 := by
    apply csSup_le (hne.image _); rintro _ ⟨u, hu, rfl⟩
    linarith [(abs_le.mp (hpt u hu)).1, le_csSup (hbd h) ⟨u, hu, rfl⟩]
  rw [abs_lt]; constructor <;> linarith

lemma left_upper_bound {h u : ℝ} (hh : h ≤ hHi) (hu : u ∈ Set.Icc (0 : ℝ) (1 / 16)) :
    freeEnergy 90 h u ≤ Real.exp (-28) := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · unfold freeEnergy; simp; exact (Real.exp_pos _).le
  rw [freeEnergy_90]
  have hent := neg_binEnt_le_small (by linarith [hu.2] : u < 1)
  have hpoly : 15 * u ^ 3 + h * u / 2 ≤ -14.5 * u := by
    unfold hHi at hh; nlinarith [hu.2, sq_nonneg u]
  have hlog2 : Real.log (Real.exp (-28) / u) ≤ Real.exp (-28) / u - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (Real.exp_pos _).ne' hu0.ne', Real.log_exp] at hlog2
  have hm2 := mul_le_mul_of_nonneg_left hlog2 hu0.le
  rw [show u * (Real.exp (-28) / u - 1) = Real.exp (-28) - u by field_simp] at hm2
  nlinarith [Real.exp_pos (-28)]

lemma exists_coexistence_h :
    ∃ h ∈ Set.Icc hLo hHi,
      sSup (freeEnergy 90 h '' Set.Icc 0 (1 / 16)) =
      sSup (freeEnergy 90 h '' Set.Icc (199 / 200) 1) := by
  let M₁ : ℝ → ℝ := fun h => sSup (freeEnergy 90 h '' Set.Icc 0 (1 / 16))
  let M₂ : ℝ → ℝ := fun h => sSup (freeEnergy 90 h '' Set.Icc (199 / 200) 1)
  have hcont : Continuous (fun h => M₂ h - M₁ h) :=
    (sup_Icc_continuous (by norm_num) (by norm_num) (by norm_num)).sub
      (sup_Icc_continuous (by norm_num) (by norm_num) (by norm_num))
  have h_at_lo : M₂ hLo - M₁ hLo ≤ 0 := by
    have hm2 : M₂ hLo ≤ Real.exp (-57) := by
      apply csSup_le ((Set.nonempty_Icc.mpr (by norm_num : (199 / 200 : ℝ) ≤ 1)).image _)
      rintro _ ⟨u, hu, rfl⟩
      rcases eq_or_lt_of_le hu.2 with rfl | hu1
      · unfold freeEnergy hLo; norm_num; positivity
      set e := 1 - u
      have he0 : 0 < e := by linarith
      have he1 : e ≤ 1 / 200 := by linarith [hu.1]
      rw [freeEnergy_90, show binEnt u = binEnt e by dsimp [e]; rw [binEnt_symm]]
      have hent := neg_binEnt_le_small (by linarith : e < 1)
      have hpoly : 15 * u ^ 3 + hLo * u / 2 ≤ -29.5 * e := by
        rw [show u = 1 - e by ring, hLo]; nlinarith [sq_nonneg e]
      have hlog : Real.log (Real.exp (-57) / e) ≤ Real.exp (-57) / e - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (Real.exp_pos _).ne' he0.ne', Real.log_exp] at hlog
      have hm := mul_le_mul_of_nonneg_left hlog he0.le
      rw [show e * (Real.exp (-57) / e - 1) = Real.exp (-57) - e by field_simp] at hm
      nlinarith [Real.exp_pos (-57)]
    have hm1 : (1 / 4 : ℝ) * Real.exp (-30) ≤ M₁ hLo := by
      set x := Real.exp (-30)
      have hx0 : 0 < x := Real.exp_pos _
      have hx16 : x ≤ 1 / 16 := by
        have h16 : (16 : ℝ) ≤ Real.exp 30 := le_trans (by norm_num) (exp_nat_gt_pow2 30)
        rw [show x = (Real.exp 30)⁻¹ by rw [← Real.exp_neg], one_div]
        exact inv_anti₀ (by norm_num) h16
      have hmem : freeEnergy 90 hLo x ≤ M₁ hLo :=
        le_csSup ((isCompact_Icc.image_of_continuousOn
          ((continuousOn_freeEnergy hLo).mono (Set.Icc_subset_Icc (by norm_num) (by norm_num)))).bddAbove)
          ⟨x, ⟨hx0.le, hx16⟩, rfl⟩
      have hlog1x : Real.log (1 - x) ≤ -x := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 - x by linarith)]
      have hfx : (1 / 4 : ℝ) * x ≤ freeEnergy 90 hLo x := by
        rw [freeEnergy_90]; unfold binEnt hLo
        have hlx : Real.log x = -30 := Real.log_exp (-30)
        rw [hlx]
        have : (1 - x) * x ≤ -(1 - x) * Real.log (1 - x) := by
          nlinarith [mul_le_mul_of_nonneg_left hlog1x (show 0 ≤ 1 - x by linarith)]
        nlinarith [pow_pos hx0 3]
      linarith
    have hexp : Real.exp (-57) < (1 / 4 : ℝ) * Real.exp (-30) := by
      have : (4 : ℝ) < Real.exp 27 := lt_of_lt_of_le (by norm_num) (exp_nat_gt_pow2 27)
      rw [show Real.exp (-30) = Real.exp 27 * Real.exp (-57) by rw [← Real.exp_add]; norm_num]
      have hm := mul_lt_mul_of_pos_right this (Real.exp_pos (-57)); linarith
    linarith
  have h_at_hi : 0 ≤ M₂ hHi - M₁ hHi := by
    have hm1 : M₁ hHi ≤ Real.exp (-28) := by
      apply csSup_le ((Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1 / 16)).image _)
      rintro _ ⟨u, hu, rfl⟩; exact left_upper_bound le_rfl hu
    have hm2 : (1 / 2000000 : ℝ) ≤ M₂ hHi := by
      have hmem : freeEnergy 90 hHi 1 ≤ M₂ hHi :=
        le_csSup ((isCompact_Icc.image_of_continuousOn
          ((continuousOn_freeEnergy hHi).mono (Set.Icc_subset_Icc (by norm_num) (by norm_num)))).bddAbove)
          ⟨1, by norm_num, rfl⟩
      have hf1 : freeEnergy 90 hHi 1 = 1 / 2000000 := by unfold freeEnergy hHi; simp; norm_num
      linarith
    have hexp : Real.exp (-28) < 1 / 2000000 := by
      have : (2000000 : ℝ) < Real.exp 28 := lt_of_lt_of_le (by norm_num) (exp_nat_gt_pow2 28)
      rw [show Real.exp (-28) = (Real.exp 28)⁻¹ by rw [← Real.exp_neg], one_div]
      exact inv_strictAnti₀ (by norm_num) this
    linarith
  obtain ⟨h, hh, hzero⟩ := intermediate_value_Icc (by unfold hLo hHi; norm_num)
    hcont.continuousOn ⟨h_at_lo, h_at_hi⟩
  exact ⟨h, hh, by dsimp at hzero; linarith⟩

lemma not_max_of_deriv_neg {f : ℝ → ℝ} {a b f' : ℝ} (hab : a < b)
    (hd : HasDerivAt f f' b) (hneg : f' < 0) : ¬ IsMaxOn f (Set.Icc a b) b := by
  intro hmax
  have hslope : Tendsto (slope f b) (𝓝[<] b) (𝓝 f') :=
    hasDerivWithinAt_iff_tendsto_slope.mp (hd.hasDerivWithinAt (s := Set.Iio b)) |> fun hs => by
      simpa [show Set.Iio b \ {b} = Set.Iio b by ext x; simp only [Set.mem_sdiff, Set.mem_Iio, Set.mem_singleton_iff, and_iff_left_iff_imp]; exact ne_of_lt] using hs
  obtain ⟨y, hys, hyi⟩ := ((hslope.eventually (gt_mem_nhds hneg)).and (Ioo_mem_nhdsLT hab)).exists
  rw [slope_def_field] at hys
  have hgt : f b < f y := by
    have := (div_lt_iff_of_neg (by linarith [hyi.2] : y - b < 0)).mp hys; nlinarith
  have hle : f y ≤ f b := hmax ⟨hyi.1.le, hyi.2.le⟩; linarith

lemma not_max_of_deriv_pos {f : ℝ → ℝ} {a b f' : ℝ} (hab : a < b)
    (hd : HasDerivAt f f' a) (hpos : 0 < f') : ¬ IsMaxOn f (Set.Icc a b) a := by
  intro hmax
  have hslope : Tendsto (slope f a) (𝓝[>] a) (𝓝 f') :=
    hasDerivWithinAt_iff_tendsto_slope.mp (hd.hasDerivWithinAt (s := Set.Ioi a)) |> fun hs => by
      simpa [show Set.Ioi a \ {a} = Set.Ioi a by ext x; simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff, and_iff_left_iff_imp]; exact ne_of_gt] using hs
  obtain ⟨y, hys, hyi⟩ := ((hslope.eventually (lt_mem_nhds hpos)).and (Ioo_mem_nhdsGT hab)).exists
  rw [slope_def_field] at hys
  have hgt : f a < f y := by
    have := (lt_div_iff₀ (by linarith [hyi.1] : 0 < y - a)).mp hys; linarith
  have hle : f y ≤ f a := hmax ⟨hyi.1.le, hyi.2.le⟩; linarith

lemma exists_coexistence :
    ∃ h u₁ u₂ : ℝ,
      hLo ≤ h ∧ h ≤ hHi ∧
      0 < u₁ ∧ u₁ < 1 / 16 ∧
      199 / 200 < u₂ ∧ u₂ < 1 ∧
      1 - u₂ ≤ Real.exp (-59) ∧
      fDeriv h u₂ = 0 ∧
      0 ≤ freeEnergy 90 h u₁ ∧ freeEnergy 90 h u₁ ≤ Real.exp (-28) ∧
      (∀ u, Maximizes 90 h u ↔ u = u₁ ∨ u = u₂) ∧
      0 < mass 90 u₁ ∧ 0 < mass 90 u₂ := by
  obtain ⟨h, hh, hMeq⟩ := exists_coexistence_h
  obtain ⟨u₁, hu₁, hu₁max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1 / 16))
    ((continuousOn_freeEnergy h).mono (Set.Icc_subset_Icc (by norm_num) (by norm_num)))
  obtain ⟨u₂, hu₂, hu₂max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (199 / 200 : ℝ) ≤ 1))
    ((continuousOn_freeEnergy h).mono (Set.Icc_subset_Icc (by norm_num) (by norm_num)))
  have hfeq : freeEnergy 90 h u₁ = freeEnergy 90 h u₂ := by
    have h1 : freeEnergy 90 h u₁ = sSup (freeEnergy 90 h '' Set.Icc 0 (1 / 16)) :=
      le_antisymm
        (le_csSup ((isCompact_Icc.image_of_continuousOn
          ((continuousOn_freeEnergy h).mono (Set.Icc_subset_Icc (by norm_num) (by norm_num)))).bddAbove)
          ⟨u₁, hu₁, rfl⟩)
        (csSup_le ((Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1 / 16)).image _)
          (by rintro _ ⟨v, hv, rfl⟩; exact hu₁max hv))
    have h2 : freeEnergy 90 h u₂ = sSup (freeEnergy 90 h '' Set.Icc (199 / 200) 1) :=
      le_antisymm
        (le_csSup ((isCompact_Icc.image_of_continuousOn
          ((continuousOn_freeEnergy h).mono (Set.Icc_subset_Icc (by norm_num) (by norm_num)))).bddAbove)
          ⟨u₂, hu₂, rfl⟩)
        (csSup_le ((Set.nonempty_Icc.mpr (by norm_num : (199 / 200 : ℝ) ≤ 1)).image _)
          (by rintro _ ⟨v, hv, rfl⟩; exact hu₂max hv))
    linarith
  have hu₁_pos : 0 < u₁ := by
    rcases eq_or_lt_of_le hu₁.1 with rfl | hpos
    · exfalso
      set x := Real.exp (-30)
      have hx0 : 0 < x := Real.exp_pos _
      have hx16 : x ≤ 1 / 16 := by
        rw [show x = (Real.exp 30)⁻¹ by rw [← Real.exp_neg], one_div]
        exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (exp_nat_gt_pow2 30))
      have hle : freeEnergy 90 h x ≤ freeEnergy 90 h 0 := hu₁max ⟨hx0.le, hx16⟩
      have hf0 : freeEnergy 90 h 0 = 0 := by unfold freeEnergy; norm_num
      have hlog1x : Real.log (1 - x) ≤ -x := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 - x by linarith)]
      have hfx : 0 < freeEnergy 90 h x := by
        rw [freeEnergy_90]; unfold binEnt; rw [Real.log_exp]
        have hh0 : -30 ≤ h := hh.1
        have : (1 - x) * x ≤ -(1 - x) * Real.log (1 - x) := by
          nlinarith [mul_le_mul_of_nonneg_left hlog1x (show 0 ≤ 1 - x by linarith)]
        nlinarith [pow_pos hx0 3]
      linarith
    · exact hpos
  have hu₁_lt : u₁ < 1 / 16 := by
    rcases eq_or_lt_of_le hu₁.2 with rfl | hlt
    · exfalso; refine not_max_of_deriv_neg (by norm_num)
        (hasDerivAt_freeEnergy h (by norm_num) (by norm_num)) ?_ hu₁max
      unfold fDeriv
      have hlog15 : Real.log 15 < 3 := log_lt_of_lt_exp_nat (by norm_num) (by norm_num) (by norm_num)
      have : Real.log (1 / 16) - Real.log (1 - 1 / 16) = -Real.log 15 := by
        rw [← Real.log_div (by norm_num) (by norm_num),
          show (1 / 16 : ℝ) / (1 - 1 / 16) = 15⁻¹ by norm_num, Real.log_inv]
      have hh1 : h ≤ -29 := by have := hh.2; unfold hHi at this; linarith
      linarith
    · exact hlt
  have hu₂_lt : u₂ < 1 := by
    rcases eq_or_lt_of_le hu₂.2 with rfl | hlt
    · exfalso
      set e := Real.exp (-62)
      have he0 : 0 < e := Real.exp_pos _
      have he200 : e ≤ 1 / 200 := by
        rw [show e = (Real.exp 62)⁻¹ by rw [← Real.exp_neg], one_div]
        exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (exp_nat_gt_pow2 62))
      have hle : freeEnergy 90 h (1 - e) ≤ freeEnergy 90 h 1 := hu₂max ⟨by linarith, by linarith⟩
      have hf1 : freeEnergy 90 h 1 = 15 + h / 2 := by unfold freeEnergy; simp; norm_num
      have hlog1e : Real.log (1 - e) ≤ -e := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 - e by linarith)]
      have hdiff : 0 < freeEnergy 90 h (1 - e) - (15 + h / 2) := by
        rw [freeEnergy_90, binEnt_symm]; unfold binEnt; rw [Real.log_exp]
        have hh1 : h ≤ -29 := by have := hh.2; unfold hHi at this; linarith
        have : (1 - e) * e ≤ -(1 - e) * Real.log (1 - e) := by
          nlinarith [mul_le_mul_of_nonneg_left hlog1e (show 0 ≤ 1 - e by linarith)]
        nlinarith [sq_nonneg e]
      linarith
    · exact hlt
  have hu₂_gt : 199 / 200 < u₂ := by
    rcases eq_or_lt_of_le hu₂.1 with rfl | hgt
    · exfalso; refine not_max_of_deriv_pos (by norm_num)
        (hasDerivAt_freeEnergy h (by norm_num) (by norm_num)) ?_ hu₂max
      unfold fDeriv
      have hlog199 : Real.log 199 < 6 := log_lt_of_lt_exp_nat (by norm_num) (by norm_num) (by norm_num)
      have : Real.log (199 / 200) - Real.log (1 - 199 / 200) = Real.log 199 := by
        rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
      have hh0 : -30 ≤ h := hh.1
      linarith
    · exact hgt
  have hdu₂ : fDeriv h u₂ = 0 :=
    (hu₂max.isLocalMax (Icc_mem_nhds hu₂_gt hu₂_lt)).hasDerivAt_eq_zero
      (hasDerivAt_freeEnergy h (by linarith) hu₂_lt)
  have heps : 1 - u₂ ≤ Real.exp (-59) := by
    have h1 : Real.log u₂ - Real.log (1 - u₂) = 90 * u₂ ^ 2 + h := by
      unfold fDeriv at hdu₂; linarith
    have h2 : 59 ≤ 90 * u₂ ^ 2 + h := by have hh0 : -30 ≤ h := hh.1; nlinarith [hu₂_gt]
    have h3 : Real.log ((1 - u₂) / u₂) ≤ -59 := by
      rw [Real.log_div (by linarith) (by linarith)]; linarith
    exact (le_div_self (by linarith) (by linarith) hu₂_lt.le).trans
      ((Real.log_le_iff_le_exp (by positivity)).mp h3)
  have hstrict : ∀ u ∈ Set.Icc (0 : ℝ) 1, u ≠ u₁ → u ≠ u₂ → freeEnergy 90 h u < freeEnergy 90 h u₁ := by
    intro u hu hne1 hne2
    by_cases h1 : u ≤ 1 / 16
    · have hmid := (strictConcaveOn_left h).2 ⟨hu.1, h1⟩ hu₁ hne1
        (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
      have hle : freeEnergy 90 h ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • u₁) ≤ freeEnergy 90 h u₁ := hu₁max ⟨by simp only [smul_eq_mul]; linarith [hu.1, hu₁.1], by simp only [smul_eq_mul]; linarith [h1, hu₁.2]⟩
      simp only [smul_eq_mul] at hmid hle; linarith
    by_cases h2 : u ≤ 1 / 10
    · exact lt_of_lt_of_le
        (strictAntiOn_bridge1 hh.2 (show (1 / 16 : ℝ) ∈ Set.Icc (1 / 16) (1 / 10) by norm_num) ⟨by linarith, h2⟩ (by linarith))
        (hu₁max (show (1 / 16 : ℝ) ∈ Set.Icc 0 (1 / 16) by norm_num))
    by_cases h3 : u < 99 / 100
    · set t := (u - 1 / 10) / (99 / 100 - 1 / 10)
      have ht0 : 0 < t := div_pos (by linarith) (by norm_num)
      have ht1 : 0 < 1 - t := by rw [sub_pos, div_lt_one (by norm_num)]; linarith
      have hcvx := (strictConvexOn_mid h).2 (show (1 / 10 : ℝ) ∈ Set.Icc (1 / 10) (99 / 100) by norm_num) (show (99 / 100 : ℝ) ∈ Set.Icc (1 / 10) (99 / 100) by norm_num) (by norm_num)
        ht1 ht0 (by ring)
      simp only [smul_eq_mul] at hcvx
      rw [show (1 - t) * (1 / 10) + t * (99 / 100) = u by dsimp [t]; ring] at hcvx
      have ha : freeEnergy 90 h (1 / 10) < freeEnergy 90 h u₁ :=
        lt_of_lt_of_le (strictAntiOn_bridge1 hh.2 (show (1 / 16 : ℝ) ∈ Set.Icc (1 / 16) (1 / 10) by norm_num) (show (1 / 10 : ℝ) ∈ Set.Icc (1 / 16) (1 / 10) by norm_num) (by norm_num))
          (hu₁max (show (1 / 16 : ℝ) ∈ Set.Icc 0 (1 / 16) by norm_num))
      have hb : freeEnergy 90 h (99 / 100) < freeEnergy 90 h u₁ := by
        rw [hfeq]
        exact lt_of_lt_of_le (strictMonoOn_bridge2 hh.1 (show (99 / 100 : ℝ) ∈ Set.Icc (99 / 100) (199 / 200) by norm_num) (show (199 / 200 : ℝ) ∈ Set.Icc (99 / 100) (199 / 200) by norm_num) (by norm_num))
          (hu₂max (show (199 / 200 : ℝ) ∈ Set.Icc (199 / 200) 1 by norm_num))
      nlinarith
    by_cases h4 : u < 199 / 200
    · rw [hfeq]
      exact lt_of_lt_of_le (strictMonoOn_bridge2 hh.1 ⟨by linarith, h4.le⟩ (show (199 / 200 : ℝ) ∈ Set.Icc (99 / 100) (199 / 200) by norm_num) h4)
        (hu₂max (show (199 / 200 : ℝ) ∈ Set.Icc (199 / 200) 1 by norm_num))
    · rw [hfeq]
      have hmid := (strictConcaveOn_right h).2 ⟨by linarith, hu.2⟩ hu₂ hne2
        (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
      have hle : freeEnergy 90 h ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • u₂) ≤ freeEnergy 90 h u₂ := hu₂max ⟨by simp only [smul_eq_mul]; linarith [hu₂.1], by simp only [smul_eq_mul]; linarith [hu.2, hu₂.2]⟩
      simp only [smul_eq_mul] at hmid hle; linarith
  have hmax_iff : ∀ u, Maximizes 90 h u ↔ u = u₁ ∨ u = u₂ := by
    intro u; constructor
    · rintro ⟨hu, hle⟩; by_contra hnor; push Not at hnor
      exact lt_irrefl _ (lt_of_lt_of_le (hstrict u hu hnor.1 hnor.2)
        (hle u₁ ⟨hu₁.1, by linarith⟩))
    · rintro (rfl | rfl)
      · refine ⟨⟨hu₁.1, by linarith⟩, fun v hv => ?_⟩
        by_cases hv1 : v = u; · rw [hv1]
        by_cases hv2 : v = u₂; · rw [hv2]; exact hfeq.ge
        exact (hstrict v hv hv1 hv2).le
      · refine ⟨⟨by linarith, hu₂.2⟩, fun v hv => ?_⟩
        rw [← hfeq]
        by_cases hv1 : v = u₁; · rw [hv1]
        by_cases hv2 : v = u; · rw [hv2]; exact hfeq.ge
        exact (hstrict v hv hv1 hv2).le
  have hfu₁_nn : 0 ≤ freeEnergy 90 h u₁ := by
    have : freeEnergy 90 h 0 = 0 := by unfold freeEnergy; norm_num
    have h0le : freeEnergy 90 h 0 ≤ freeEnergy 90 h u₁ := hu₁max (by norm_num); linarith
  have hstab₁ : 0 < stability 90 u₁ := by unfold stability; nlinarith [hu₁_pos, hu₁_lt, sq_nonneg u₁]
  have hstab₂ : 0 < stability 90 u₂ := by unfold stability; nlinarith [hu₂_gt, hu₂_lt, sq_nonneg (1 - u₂)]
  exact ⟨h, u₁, u₂, hh.1, hh.2, hu₁_pos, hu₁_lt, hu₂_gt, hu₂_lt, heps, hdu₂,
    hfu₁_nn, left_upper_bound hh.2 hu₁, hmax_iff,
    by unfold mass; positivity, by unfold mass; positivity⟩

/-! ### Part B: Graph encoding, Jensen lower bound, mid-density bound, and Peierls reduction -/

abbrev Pairs (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

lemma two_mul_card_pairs (n : ℕ) : 2 * Fintype.card (Pairs n) = n * (n - 1) := by
  have h1 : Fintype.card {p : Fin n × Fin n // p.1 ≠ p.2} =
      Fintype.card (Pairs n) + Fintype.card {p : Fin n × Fin n // p.2 < p.1} := by
    rw [← Fintype.card_sum]
    refine Fintype.card_congr
      { toFun := fun ⟨p, h⟩ =>
          if hlt : p.1 < p.2 then Sum.inl ⟨p, hlt⟩
          else Sum.inr ⟨p, lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩
        invFun := Sum.elim (fun ⟨p, h⟩ => ⟨p, ne_of_lt h⟩) (fun ⟨p, h⟩ => ⟨p, ne_of_gt h⟩)
        left_inv := by rintro ⟨p, h⟩; by_cases hlt : p.1 < p.2 <;> simp [hlt]
        right_inv := by
          rintro (⟨p, h⟩ | ⟨p, h⟩)
          · simp [h]
          · simp [lt_asymm h] }
  have h2 : Fintype.card {p : Fin n × Fin n // p.2 < p.1} = Fintype.card (Pairs n) :=
    Fintype.card_congr
      { toFun := fun ⟨p, h⟩ => ⟨p.swap, h⟩
        invFun := fun ⟨p, h⟩ => ⟨p.swap, h⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have h3 : Fintype.card {p : Fin n × Fin n // p.1 ≠ p.2} = n * (n - 1) := by
    have hdiag : Fintype.card {p : Fin n × Fin n // p.1 = p.2} = n :=
      (Fintype.card_congr
        { toFun := fun p : {p : Fin n × Fin n // p.1 = p.2} => p.1.1
          invFun := fun i : Fin n => ⟨(i, i), rfl⟩
          left_inv := fun ⟨⟨i, j⟩, h⟩ => by dsimp at h; subst h; rfl
          right_inv := fun _ => rfl }).trans (Fintype.card_fin n)
    have htot : Fintype.card {p : Fin n × Fin n // p.1 ≠ p.2} +
        Fintype.card {p : Fin n × Fin n // p.1 = p.2} = n * n := by
      rw [Fintype.card_subtype_compl, Nat.sub_add_cancel (Fintype.card_subtype_le _)]
      simp [Fintype.card_prod]
    rcases n with _ | m
    · rw [hdiag] at htot; omega
    · simp only [Nat.add_sub_cancel_right] at *
      have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      omega
  omega

lemma card_pairs_real (n : ℕ) :
    (Fintype.card (Pairs n) : ℝ) = ((n : ℝ) ^ 2 - (n : ℝ)) / 2 := by
  have h := two_mul_card_pairs n
  rcases n with _ | m
  · simp at h; simp
  · have hr : (2 : ℝ) * (Fintype.card (Pairs (m + 1)) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
      exact_mod_cast h
    push_cast at hr ⊢
    linarith

def graphEquivCfg (n : ℕ) : Graph n ≃ (Pairs n → Bool) where
  toFun G e := decide (G.Adj e.1.1 e.1.2)
  invFun x :=
    { Adj := fun i j =>
        if h : i < j then x ⟨(i, j), h⟩ = true
        else if h' : j < i then x ⟨(j, i), h'⟩ = true
        else False
      symm := ⟨by
        intro i j hij
        by_cases h1 : i < j
        · have h2 : ¬ j < i := lt_asymm h1
          simp [h1] at hij; simp [h2, h1, hij]
        · by_cases h2 : j < i
          · simp [h1, h2] at hij; simp [h2, hij]
          · simp [h1, h2] at hij⟩
      loopless := ⟨fun i => by simp⟩ }
  left_inv G := by
    ext i j
    by_cases h1 : i < j
    · simp [h1]
    · by_cases h2 : j < i
      · simp [h1, h2, G.adj_comm]
      · have hij : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        subst hij; simp
  right_inv x := by
    ext e
    simp [e.2]

def cfgEdges {n : ℕ} (x : Pairs n → Bool) : ℕ :=
  (univ.filter fun e : Pairs n => x e = true).card

lemma edges_eq_cfgEdges {n : ℕ} (G : Graph n) :
    edges G = cfgEdges (graphEquivCfg n G) := by
  unfold edges cfgEdges graphEquivCfg
  simp only [Equiv.coe_fn_mk, decide_eq_true_eq]
  rw [← sum_product', card_eq_sum_ones, ← sum_filter]
  refine sum_bij (fun p hp => ⟨p, (mem_filter.mp hp).2.1⟩) ?_ ?_ ?_ ?_
  · intro p hp; simp [(mem_filter.mp hp).2.2]
  · rintro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h
    exact Prod.ext (congrArg (fun e : Pairs n => e.1.1) h) (congrArg (fun e : Pairs n => e.1.2) h)
  · rintro ⟨p, hlt⟩ hp
    exact ⟨p, mem_filter.mpr ⟨mem_univ _, hlt, (mem_filter.mp hp).2⟩, rfl⟩
  · intros; rfl

abbrev Triples (n : ℕ) := {t : Fin n × Fin n × Fin n // t.1 < t.2.1 ∧ t.2.1 < t.2.2}

def triEdge12 {n : ℕ} (t : Triples n) : Pairs n := ⟨(t.1.1, t.1.2.1), t.2.1⟩
def triEdge13 {n : ℕ} (t : Triples n) : Pairs n := ⟨(t.1.1, t.1.2.2), lt_trans t.2.1 t.2.2⟩
def triEdge23 {n : ℕ} (t : Triples n) : Pairs n := ⟨(t.1.2.1, t.1.2.2), t.2.2⟩

lemma six_mul_card_triples (n : ℕ) :
    6 * (Fintype.card (Triples n) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  induction n with
  | zero =>
    have hempty : IsEmpty (Triples 0) := ⟨fun t => Fin.elim0 t.1.1⟩
    simp [Fintype.card_eq_zero]
  | succ m ih =>
    -- Split Triples (m + 1) by whether t.1.2.2 = Fin.last m
    have hcard : Fintype.card (Triples (m + 1)) =
        Fintype.card (Triples m) + Fintype.card (Pairs m) := by
      rw [← Fintype.card_sum]
      refine Fintype.card_congr
        { toFun := fun ⟨⟨a, b, c⟩, hab, hbc⟩ =>
            if hc : c.1 < m then
              Sum.inl ⟨(⟨a.1, lt_trans (lt_trans hab hbc) hc⟩,
                        ⟨b.1, lt_trans hbc hc⟩, ⟨c.1, hc⟩), hab, hbc⟩
            else
              Sum.inr ⟨(⟨a.1, lt_of_lt_of_le (lt_trans hab hbc) (Nat.lt_succ_iff.mp c.2)⟩,
                        ⟨b.1, lt_of_lt_of_le hbc (Nat.lt_succ_iff.mp c.2)⟩), hab⟩
          invFun := Sum.elim
            (fun ⟨⟨a, b, c⟩, hab, hbc⟩ => ⟨(a.castSucc, b.castSucc, c.castSucc), hab, hbc⟩)
            (fun ⟨⟨a, b⟩, hab⟩ => ⟨(a.castSucc, b.castSucc, Fin.last m), hab, b.2⟩)
          left_inv := by
            rintro ⟨⟨a, b, c⟩, hab, hbc⟩
            by_cases hc : c.1 < m
            · simp [hc]
            · have hc2 := c.2
              have hcm : c = Fin.last m := Fin.ext (by dsimp [Fin.last]; omega)
              subst hcm; simp [Fin.last]
          right_inv := by
            rintro (⟨⟨a, b, c⟩, hab, hbc⟩ | ⟨⟨a, b⟩, hab⟩)
            · simp [c.2]
            · simp [Fin.last] }
    rw [hcard, Nat.cast_add, mul_add, ih, card_pairs_real, Nat.cast_succ]
    ring

def indBool (b : Bool) : ℝ := if b then 1 else 0

def cfgTriangles {n : ℕ} (x : Pairs n → Bool) : ℝ :=
  ∑ t : Triples n, indBool (x (triEdge12 t)) * indBool (x (triEdge13 t)) * indBool (x (triEdge23 t))

lemma triangles_eq_cfgTriangles {n : ℕ} (G : Graph n) :
    triangles G = cfgTriangles (graphEquivCfg n G) := by
  unfold triangles cfgTriangles
  rw [show (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i < j ∧ j < k ∧ G.Adj i j ∧ G.Adj i k ∧ G.Adj j k then (1 : ℝ) else 0) =
      ∑ p ∈ (univ : Finset (Fin n × Fin n × Fin n)).filter
        (fun p => p.1 < p.2.1 ∧ p.2.1 < p.2.2),
        if G.Adj p.1 p.2.1 ∧ G.Adj p.1 p.2.2 ∧ G.Adj p.2.1 p.2.2 then (1 : ℝ) else 0 by
    rw [sum_filter, ← sum_product', ← sum_product']
    refine sum_bij (fun p _ => (p.1.1, p.1.2, p.2)) (fun _ _ => mem_univ _)
      (by rintro ⟨⟨_, _⟩, _⟩ _ ⟨⟨_, _⟩, _⟩ _ h; simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl)
      (by rintro ⟨a, b, c⟩ _; exact ⟨((a, b), c), mem_univ _, rfl⟩) ?_
    rintro ⟨⟨a, b⟩, c⟩ _
    by_cases h1 : a < b ∧ b < c
    · simp [h1.1, h1.2]
    · have : ¬(a < b ∧ b < c ∧ G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := fun h => h1 ⟨h.1, h.2.1⟩
      simp [h1, this]]
  rw [← Finset.sum_attach (s := univ.filter (fun p : Fin n × Fin n × Fin n => p.1 < p.2.1 ∧ p.2.1 < p.2.2))]
  refine sum_bij (fun p _ => ⟨p.1, (mem_filter.mp p.2).2⟩) (fun _ _ => mem_univ _)
    (by rintro ⟨a, _⟩ _ ⟨b, _⟩ _ h; exact Subtype.ext (Subtype.mk.inj h))
    (by rintro ⟨a, ha⟩ _; exact ⟨⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩, mem_univ _, rfl⟩) ?_
  rintro ⟨⟨a, b, c⟩, hp⟩ _
  simp only [graphEquivCfg, Equiv.coe_fn_mk, triEdge12, triEdge13, triEdge23, indBool,
    decide_eq_true_eq]
  by_cases h1 : G.Adj a b <;> by_cases h2 : G.Adj a c <;> by_cases h3 : G.Adj b c <;>
    simp [h1, h2, h3]

def berWeight {n : ℕ} (q : ℝ) (x : Pairs n → Bool) : ℝ :=
  ∏ e : Pairs n, if x e then q else 1 - q

lemma berWeight_nonneg {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x : Pairs n → Bool) :
    0 ≤ berWeight q x :=
  prod_nonneg fun e _ => by cases x e <;> simp <;> linarith

lemma sum_berWeight_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ) (g : ι → Bool → ℝ) :
    ∑ x : ι → Bool, ∏ e : ι, (if x e then q else 1 - q) * g e (x e) =
      ∏ e : ι, (q * g e true + (1 - q) * g e false) := by
  have h := (Fintype.prod_sum (fun (e : ι) (b : Bool) => (if b then q else 1 - q) * g e b)).symm
  exact h.trans (prod_congr rfl fun e _ => by simp)

lemma sum_berWeight (n : ℕ) (q : ℝ) : ∑ x : Pairs n → Bool, berWeight q x = 1 := by
  have := sum_berWeight_prod (ι := Pairs n) q (fun _ _ => 1)
  simp only [mul_one, add_sub_cancel, prod_const_one] at this
  exact this

lemma sum_berWeight_ind {n : ℕ} (q : ℝ) (e₀ : Pairs n) :
    ∑ x : Pairs n → Bool, berWeight q x * indBool (x e₀) = q := by
  have heq : ∀ x : Pairs n → Bool, berWeight q x * indBool (x e₀) =
      ∏ e : Pairs n, (if x e then q else 1 - q) * (if e = e₀ then indBool (x e) else 1) := by
    intro x; rw [prod_mul_distrib]; simp [berWeight]
  simp_rw [heq]
  rw [sum_berWeight_prod q (fun e b => if e = e₀ then indBool b else 1)]
  have hfac : ∀ e : Pairs n,
      (q * (if e = e₀ then indBool true else 1) +
       (1 - q) * (if e = e₀ then indBool false else 1)) =
      if e = e₀ then q else 1 := by
    intro e; by_cases h : e = e₀ <;> simp [h, indBool]
  simp_rw [hfac]; simp

lemma sum_berWeight_triple {n : ℕ} (q : ℝ) (t : Triples n) :
    ∑ x : Pairs n → Bool, berWeight q x *
      (indBool (x (triEdge12 t)) * indBool (x (triEdge13 t)) * indBool (x (triEdge23 t))) =
      q ^ 3 := by
  set e1 := triEdge12 t; set e2 := triEdge13 t; set e3 := triEdge23 t
  have h12 : e1 ≠ e2 := fun h => (ne_of_lt t.2.2) (congrArg (fun e : Pairs n => e.1.2) h)
  have h13 : e1 ≠ e3 := fun h => (ne_of_lt t.2.1) (congrArg (fun e : Pairs n => e.1.1) h)
  have h23 : e2 ≠ e3 := fun h => (ne_of_lt t.2.1) (congrArg (fun e : Pairs n => e.1.1) h)
  let S : Finset (Pairs n) := {e1, e2, e3}
  have hcard : S.card = 3 := by
    simp [S, h12, h13, h23]
  have heq : ∀ x : Pairs n → Bool,
      berWeight q x * (indBool (x e1) * indBool (x e2) * indBool (x e3)) =
      ∏ e : Pairs n, (if x e then q else 1 - q) * (if e ∈ S then indBool (x e) else 1) := by
    intro x
    rw [prod_mul_distrib, ← berWeight]
    congr 1
    rw [prod_ite, prod_const_one, mul_one, show univ.filter (· ∈ S) = S by ext; simp]
    rw [prod_insert (by simp [h12, h13]), prod_insert (by simp [h23]), prod_singleton, mul_assoc]
  simp_rw [heq]
  rw [sum_berWeight_prod q (fun e b => if e ∈ S then indBool b else 1)]
  have hfac : ∀ e : Pairs n,
      (q * (if e ∈ S then indBool true else 1) +
       (1 - q) * (if e ∈ S then indBool false else 1)) =
      if e ∈ S then q else 1 := by
    intro e; by_cases h : e ∈ S <;> simp [h, indBool]
  simp_rw [hfac]
  rw [prod_ite, prod_const_one, mul_one, show univ.filter (· ∈ S) = S by ext; simp, prod_const, hcard]

lemma partition_lower_bound {n : ℕ} (hn : 1 ≤ n) {h u₁ : ℝ}
    (hu₁0 : 0 < u₁) (hu₁1 : u₁ < 1 / 16) (hfu₁ : freeEnergy 90 h u₁ ≤ Real.exp (-28)) :
    Real.exp ((n : ℝ) ^ 2 * freeEnergy 90 h u₁ - (n : ℝ)) ≤
      ∑ G : Graph n, weight 90 h G := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hu1_lt1 : u₁ < 1 := by linarith
  have h1u : 0 < 1 - u₁ := by linarith
  have hsum : ∑ G : Graph n, weight 90 h G =
      ∑ x : Pairs n → Bool, berWeight u₁ x *
        Real.exp (90 / (n : ℝ) * cfgTriangles x +
          (h - Real.log u₁ + Real.log (1 - u₁)) * (cfgEdges x : ℝ) -
          (Fintype.card (Pairs n) : ℝ) * Real.log (1 - u₁)) := by
    rw [← Equiv.sum_comp (graphEquivCfg n).symm]
    refine Fintype.sum_congr _ _ fun x => ?_
    unfold weight
    rw [edges_eq_cfgEdges, triangles_eq_cfgTriangles, Equiv.apply_symm_apply]
    have hber : berWeight u₁ x = Real.exp ((cfgEdges x : ℝ) * Real.log u₁ +
        ((Fintype.card (Pairs n) : ℝ) - (cfgEdges x : ℝ)) * Real.log (1 - u₁)) := by
      unfold berWeight
      have hpos : ∀ e : Pairs n, (if x e then u₁ else 1 - u₁) =
          Real.exp (if x e then Real.log u₁ else Real.log (1 - u₁)) := by
        intro e; cases x e <;> simp [Real.exp_log hu₁0, Real.exp_log h1u]
      simp_rw [hpos, ← Real.exp_sum]
      congr 1
      have : ∀ e : Pairs n, (if x e then Real.log u₁ else Real.log (1 - u₁)) =
          indBool (x e) * (Real.log u₁ - Real.log (1 - u₁)) + Real.log (1 - u₁) := by
        intro e; cases x e <;> simp [indBool]
      simp_rw [this, sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul]
      have hce : ∑ e : Pairs n, indBool (x e) = (cfgEdges x : ℝ) := by
        unfold cfgEdges indBool
        rw [← sum_filter]; simp
      rw [hce]; ring
    rw [hber, ← Real.exp_add]
    congr 1; ring
  rw [hsum]
  have hjensen := convexOn_exp.map_sum_le
    (t := univ) (w := berWeight u₁)
    (p := fun x : Pairs n → Bool => 90 / (n : ℝ) * cfgTriangles x +
      (h - Real.log u₁ + Real.log (1 - u₁)) * (cfgEdges x : ℝ) -
      (Fintype.card (Pairs n) : ℝ) * Real.log (1 - u₁))
    (fun x _ => berWeight_nonneg hu₁0.le hu1_lt1.le x)
    (by simpa using sum_berWeight n u₁)
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hjensen
  refine le_trans (Real.exp_le_exp.mpr ?_) hjensen
  have hexp_tri : ∑ x : Pairs n → Bool, berWeight u₁ x * cfgTriangles x =
      (Fintype.card (Triples n) : ℝ) * u₁ ^ 3 := by
    unfold cfgTriangles
    simp_rw [mul_sum]
    rw [sum_comm]
    simp_rw [sum_berWeight_triple, sum_const, card_univ, nsmul_eq_mul]
  have hexp_edg : ∑ x : Pairs n → Bool, berWeight u₁ x * (cfgEdges x : ℝ) =
      (Fintype.card (Pairs n) : ℝ) * u₁ := by
    have hce : ∀ x : Pairs n → Bool, (cfgEdges x : ℝ) = ∑ e : Pairs n, indBool (x e) := by
      intro x; unfold cfgEdges indBool; rw [← sum_filter]; simp
    simp_rw [hce, mul_sum]
    rw [sum_comm]
    simp_rw [sum_berWeight_ind, sum_const, card_univ, nsmul_eq_mul]
  have hlin : ∑ x : Pairs n → Bool, berWeight u₁ x *
      (90 / (n : ℝ) * cfgTriangles x +
        (h - Real.log u₁ + Real.log (1 - u₁)) * (cfgEdges x : ℝ) -
        (Fintype.card (Pairs n) : ℝ) * Real.log (1 - u₁)) =
      90 / (n : ℝ) * ((Fintype.card (Triples n) : ℝ) * u₁ ^ 3) +
        (h - Real.log u₁ + Real.log (1 - u₁)) * ((Fintype.card (Pairs n) : ℝ) * u₁) -
        (Fintype.card (Pairs n) : ℝ) * Real.log (1 - u₁) := by
    have : ∀ x : Pairs n → Bool, berWeight u₁ x *
        (90 / (n : ℝ) * cfgTriangles x +
          (h - Real.log u₁ + Real.log (1 - u₁)) * (cfgEdges x : ℝ) -
          (Fintype.card (Pairs n) : ℝ) * Real.log (1 - u₁)) =
        90 / (n : ℝ) * (berWeight u₁ x * cfgTriangles x) +
          (h - Real.log u₁ + Real.log (1 - u₁)) * (berWeight u₁ x * (cfgEdges x : ℝ)) -
          berWeight u₁ x * ((Fintype.card (Pairs n) : ℝ) * Real.log (1 - u₁)) := by
      intro x; ring
    simp_rw [this, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul,
      hexp_tri, hexp_edg, sum_berWeight, one_mul]
  rw [hlin, card_pairs_real]
  have htri : 90 / (n : ℝ) * ((Fintype.card (Triples n) : ℝ) * u₁ ^ 3) =
      15 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * u₁ ^ 3 := by
    have h6 := six_mul_card_triples n
    have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
    field_simp
    nlinarith [h6]
  rw [htri]
  have hid : 15 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * u₁ ^ 3 +
      (h - Real.log u₁ + Real.log (1 - u₁)) * (((n : ℝ) ^ 2 - (n : ℝ)) / 2 * u₁) -
      ((n : ℝ) ^ 2 - (n : ℝ)) / 2 * Real.log (1 - u₁) =
      (n : ℝ) ^ 2 * freeEnergy 90 h u₁ - (n : ℝ) * (freeEnergy 90 h u₁ + 30 * u₁ ^ 3) +
        30 * u₁ ^ 3 := by
    rw [freeEnergy_90]; unfold binEnt; ring
  rw [hid]
  have hexp29 : Real.exp (-28) ≤ 1 / 2 := by
    have : (2 : ℝ) < Real.exp 28 := by
      exact lt_of_lt_of_le (by norm_num) (exp_nat_gt_pow2 28)
    rw [show Real.exp (-28) = (Real.exp 28)⁻¹ by rw [← Real.exp_neg]]
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  have hu3 : 30 * u₁ ^ 3 ≤ 1 / 2 := by nlinarith [hu₁0, hu₁1, sq_nonneg u₁]
  have hcoef : freeEnergy 90 h u₁ + 30 * u₁ ^ 3 ≤ 1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hcoef hnpos.le, pow_pos hu₁0 3]

/-! ### Triangle-edge inequality `(6 T)^2 ≤ (2 E)^3` and mid-density bound -/

lemma sum_adj_triple_eq {n : ℕ} (G : Graph n) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      (if G.Adj i j then (1 : ℝ) else 0) * (if G.Adj i k then 1 else 0) *
        (if G.Adj j k then 1 else 0)) = 6 * triangles G := by
  let a : Fin n → Fin n → ℝ := fun i j => if G.Adj i j then 1 else 0
  change (∑ i, ∑ j, ∑ k, a i j * a i k * a j k) = 6 * triangles G
  unfold triangles
  have h6 : ∀ i j k : Fin n, a i j * a i k * a j k =
      (if i < j ∧ j < k ∧ G.Adj i j ∧ G.Adj i k ∧ G.Adj j k then (1 : ℝ) else 0) +
      (if i < k ∧ k < j ∧ G.Adj i k ∧ G.Adj i j ∧ G.Adj k j then (1 : ℝ) else 0) +
      (if j < i ∧ i < k ∧ G.Adj j i ∧ G.Adj j k ∧ G.Adj i k then (1 : ℝ) else 0) +
      (if j < k ∧ k < i ∧ G.Adj j k ∧ G.Adj j i ∧ G.Adj k i then (1 : ℝ) else 0) +
      (if k < i ∧ i < j ∧ G.Adj k i ∧ G.Adj k j ∧ G.Adj i j then (1 : ℝ) else 0) +
      (if k < j ∧ j < i ∧ G.Adj k j ∧ G.Adj k i ∧ G.Adj j i then (1 : ℝ) else 0) := by
    have one_case : ∀ {u v w : Fin n}, u < v → v < w →
        a u v * a u w * a v w =
          if u < v ∧ v < w ∧ G.Adj u v ∧ G.Adj u w ∧ G.Adj v w then (1 : ℝ) else 0 := by
      intro u v w huv hvw; dsimp [a]; simp only [huv, hvw, true_and]
      by_cases g1 : G.Adj u v <;> by_cases g2 : G.Adj u w <;> by_cases g3 : G.Adj v w <;>
        simp [g1, g2, g3]
    have sym : ∀ u v : Fin n, a u v = a v u := fun u v => by dsimp [a]; simp [G.adj_comm]
    have kill : ∀ {u v w : Fin n}, ¬ (u < v ∧ v < w) →
        (if u < v ∧ v < w ∧ G.Adj u v ∧ G.Adj u w ∧ G.Adj v w then (1 : ℝ) else 0) = 0 :=
      fun h => if_neg fun c => h ⟨c.1, c.2.1⟩
    have bad : ∀ {u v w : Fin n}, v < u → ¬ (u < v ∧ v < w) := fun h c => lt_asymm h c.1
    have bad2 : ∀ {u v w : Fin n}, w < v → ¬ (u < v ∧ v < w) := fun h c => lt_asymm h c.2
    intro i j k
    by_cases hij : i = j; · subst hij; simp [a]
    by_cases hik : i = k; · subst hik; simp [a]
    by_cases hjk : j = k; · subst hjk; simp [a]
    rcases lt_or_gt_of_ne hij with h1 | h1 <;>
      rcases lt_or_gt_of_ne hik with h2 | h2 <;>
      rcases lt_or_gt_of_ne hjk with h3 | h3
    · rw [kill (bad2 h3), kill (bad h1), kill (bad2 h2), kill (bad h2), kill (bad h3)]
      simpa using one_case h1 h3
    · rw [kill (bad2 h3), kill (bad h1), kill (bad h3), kill (bad h2), kill (bad2 h1)]
      rw [show a i j * a i k * a j k = a i k * a i j * a k j by rw [sym j k]; ring]
      simpa using one_case h2 h3
    · exact absurd (lt_trans h2 h1) (lt_asymm h3)
    · rw [kill (bad2 h3), kill (bad h2), kill (bad h1), kill (bad h3), kill (bad2 h1)]
      rw [show a i j * a i k * a j k = a k i * a k j * a i j by rw [sym i k, sym j k]; ring]
      simpa using one_case h2 h1
    · rw [kill (bad h1), kill (bad2 h3), kill (bad2 h2), kill (bad h2), kill (bad h3)]
      rw [show a i j * a i k * a j k = a j i * a j k * a i k by rw [sym i j]; ring]
      simpa using one_case h1 h2
    · exact absurd (lt_trans h1 h2) (lt_asymm h3)
    · rw [kill (bad h1), kill (bad h2), kill (bad2 h2), kill (bad2 h1), kill (bad h3)]
      rw [show a i j * a i k * a j k = a j k * a j i * a k i by rw [sym i j, sym i k]; ring]
      simpa using one_case h3 h2
    · rw [kill (bad h1), kill (bad h2), kill (bad2 h2), kill (bad h3), kill (bad2 h1)]
      rw [show a i j * a i k * a j k = a k j * a k i * a j i by rw [sym i j, sym i k, sym j k]; ring]
      simpa using one_case h3 h1
  let T := ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    if i < j ∧ j < k ∧ G.Adj i j ∧ G.Adj i k ∧ G.Adj j k then (1 : ℝ) else 0
  have s2 : (∑ i, ∑ j, ∑ k, if i < k ∧ k < j ∧ G.Adj i k ∧ G.Adj i j ∧ G.Adj k j then (1 : ℝ) else 0) = T := by
    refine sum_congr rfl fun i _ => ?_; rw [sum_comm]
  have s3 : (∑ i, ∑ j, ∑ k, if j < i ∧ i < k ∧ G.Adj j i ∧ G.Adj j k ∧ G.Adj i k then (1 : ℝ) else 0) = T := by
    rw [sum_comm]
  have s4 : (∑ i, ∑ j, ∑ k, if j < k ∧ k < i ∧ G.Adj j k ∧ G.Adj j i ∧ G.Adj k i then (1 : ℝ) else 0) = T := by
    rw [sum_comm]; refine sum_congr rfl fun j _ => ?_; rw [sum_comm]
  have s5 : (∑ i, ∑ j, ∑ k, if k < i ∧ i < j ∧ G.Adj k i ∧ G.Adj k j ∧ G.Adj i j then (1 : ℝ) else 0) = T := by
    calc _ = ∑ i, ∑ k, ∑ j, if k < i ∧ i < j ∧ G.Adj k i ∧ G.Adj k j ∧ G.Adj i j then (1 : ℝ) else 0 :=
          sum_congr rfl fun i _ => sum_comm
      _ = T := sum_comm
  have s6 : (∑ i, ∑ j, ∑ k, if k < j ∧ j < i ∧ G.Adj k j ∧ G.Adj k i ∧ G.Adj j i then (1 : ℝ) else 0) = T := by
    calc _ = ∑ i, ∑ k, ∑ j, if k < j ∧ j < i ∧ G.Adj k j ∧ G.Adj k i ∧ G.Adj j i then (1 : ℝ) else 0 :=
          sum_congr rfl fun i _ => sum_comm
      _ = ∑ k, ∑ i, ∑ j, if k < j ∧ j < i ∧ G.Adj k j ∧ G.Adj k i ∧ G.Adj j i then (1 : ℝ) else 0 := sum_comm
      _ = T := sum_congr rfl fun k _ => sum_comm
  have hsum6 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, a i j * a i k * a j k) =
      T + T + T + T + T + T := by
    trans (∑ i, ∑ j, ∑ k,
      ((if i < j ∧ j < k ∧ G.Adj i j ∧ G.Adj i k ∧ G.Adj j k then (1 : ℝ) else 0) +
       (if i < k ∧ k < j ∧ G.Adj i k ∧ G.Adj i j ∧ G.Adj k j then 1 else 0) +
       (if j < i ∧ i < k ∧ G.Adj j i ∧ G.Adj j k ∧ G.Adj i k then 1 else 0) +
       (if j < k ∧ k < i ∧ G.Adj j k ∧ G.Adj j i ∧ G.Adj k i then 1 else 0) +
       (if k < i ∧ i < j ∧ G.Adj k i ∧ G.Adj k j ∧ G.Adj i j then 1 else 0) +
       (if k < j ∧ j < i ∧ G.Adj k j ∧ G.Adj k i ∧ G.Adj j i then 1 else 0)))
    · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => h6 i j k
    · simp only [sum_add_distrib]; rw [s2, s3, s4, s5, s6]
  rw [hsum6]; dsimp [T]; ring

lemma six_triangles_sq_le {n : ℕ} (G : Graph n) :
    (6 * triangles G) ^ 2 ≤ (2 * (edges G : ℝ)) ^ 3 := by
  let a : Fin n → Fin n → ℝ := fun i j => if G.Adj i j then 1 else 0
  have ha0 : ∀ i j, 0 ≤ a i j := fun i j => by dsimp [a]; split_ifs <;> norm_num
  have ha1 : ∀ i j, a i j ≤ 1 := fun i j => by dsimp [a]; split_ifs <;> norm_num
  have hasq : ∀ i j, a i j ^ 2 = a i j := fun i j => by dsimp [a]; split_ifs <;> norm_num
  have hsum_a : ∑ i : Fin n, ∑ j : Fin n, a i j = 2 * (edges G : ℝ) := by
    unfold edges; push_cast
    have hsplit : ∀ i j : Fin n, a i j =
        (if i < j ∧ G.Adj i j then (1 : ℝ) else 0) +
        (if j < i ∧ G.Adj j i then (1 : ℝ) else 0) := by
      intro i j; dsimp [a]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, lt_asymm h]
      · simp
      · simp [h, lt_asymm h, G.adj_comm]
    simp_rw [hsplit, sum_add_distrib]
    rw [sum_comm (f := fun i j : Fin n => if j < i ∧ G.Adj j i then (1 : ℝ) else 0)]
    ring
  rw [← sum_adj_triple_eq G]
  change (∑ i, ∑ j, ∑ k, a i j * a i k * a j k) ^ 2 ≤ (2 * (edges G : ℝ)) ^ 3
  have hcs : (∑ p : Fin n × Fin n, a p.1 p.2 * (a p.1 p.2 * ∑ k : Fin n, a p.1 k * a p.2 k)) ^ 2 ≤
      (∑ p : Fin n × Fin n, a p.1 p.2 ^ 2) *
      (∑ p : Fin n × Fin n, (a p.1 p.2 * ∑ k : Fin n, a p.1 k * a p.2 k) ^ 2) :=
    sum_mul_sq_le_sq_mul_sq univ (fun p : Fin n × Fin n => a p.1 p.2)
      (fun p => a p.1 p.2 * ∑ k, a p.1 k * a p.2 k)
  have hlhs : ∑ p : Fin n × Fin n, a p.1 p.2 * (a p.1 p.2 * ∑ k : Fin n, a p.1 k * a p.2 k) =
      ∑ i, ∑ j, ∑ k, a i j * a i k * a j k := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← sq, hasq, mul_sum]
    refine sum_congr rfl fun k _ => by ring
  have hr1 : ∑ p : Fin n × Fin n, a p.1 p.2 ^ 2 = 2 * (edges G : ℝ) := by
    simp_rw [hasq]; rw [Fintype.sum_prod_type, hsum_a]
  have hr2 : ∑ p : Fin n × Fin n, (a p.1 p.2 * ∑ k : Fin n, a p.1 k * a p.2 k) ^ 2 ≤
      (2 * (edges G : ℝ)) ^ 2 := by
    calc ∑ p : Fin n × Fin n, (a p.1 p.2 * ∑ k : Fin n, a p.1 k * a p.2 k) ^ 2
        ≤ ∑ p : Fin n × Fin n, (∑ k : Fin n, a p.1 k) * (∑ l : Fin n, a p.2 l) := by
          refine sum_le_sum fun p _ => ?_
          rw [mul_pow, hasq]
          have hsub : ∑ k : Fin n, a p.1 k * a p.2 k ≤ ∑ k : Fin n, a p.1 k :=
            sum_le_sum fun k _ => mul_le_of_le_one_right (ha0 _ _) (ha1 _ _)
          have hsub2 : ∑ l : Fin n, a p.1 l * a p.2 l ≤ ∑ l : Fin n, a p.2 l :=
            sum_le_sum fun l _ => mul_le_of_le_one_left (ha0 _ _) (ha1 _ _)
          have hnn : 0 ≤ ∑ k : Fin n, a p.1 k * a p.2 k :=
            sum_nonneg fun k _ => mul_nonneg (ha0 _ _) (ha0 _ _)
          calc a p.1 p.2 * (∑ k, a p.1 k * a p.2 k) ^ 2
              ≤ 1 * (∑ k, a p.1 k * a p.2 k) ^ 2 :=
                mul_le_mul_of_nonneg_right (ha1 _ _) (sq_nonneg _)
            _ = (∑ k, a p.1 k * a p.2 k) * (∑ l, a p.1 l * a p.2 l) := by ring
            _ ≤ (∑ k, a p.1 k) * (∑ l, a p.2 l) :=
                mul_le_mul hsub hsub2 hnn (sum_nonneg fun k _ => ha0 _ _)
      _ = (2 * (edges G : ℝ)) ^ 2 := by
          rw [Fintype.sum_prod_type]
          simp_rw [← mul_sum]; rw [← sum_mul, hsum_a]; ring
  rw [hlhs, hr1] at hcs
  have h2e : 0 ≤ 2 * (edges G : ℝ) := by positivity
  calc (∑ i, ∑ j, ∑ k, a i j * a i k * a j k) ^ 2
      ≤ 2 * (edges G : ℝ) * ∑ p : Fin n × Fin n, (a p.1 p.2 * ∑ k, a p.1 k * a p.2 k) ^ 2 := hcs
    _ ≤ 2 * (edges G : ℝ) * (2 * (edges G : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hr2 h2e
    _ = (2 * (edges G : ℝ)) ^ 3 := by ring

lemma edges_ge_third_of_density {n : ℕ} (hn : 1 ≤ n) {G : Graph n}
    (hd : 1 / 4 ≤ triangleDensity G) :
    Fintype.card (Pairs n) ≤ 3 * edges G := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  unfold triangleDensity at hd
  have h6t : (n : ℝ) ^ 3 / 4 ≤ 6 * triangles G := by
    have := (le_div_iff₀ (pow_pos hnpos 3)).mp hd; linarith
  have hsq : ((n : ℝ) ^ 3 / 4) ^ 2 ≤ (2 * (edges G : ℝ)) ^ 3 :=
    le_trans (pow_le_pow_left₀ (by positivity) h6t 2) (six_triangles_sq_le G)
  have he : (n : ℝ) ^ 2 ≤ 6 * (edges G : ℝ) := by
    by_contra hlt; push Not at hlt
    have : (2 * (edges G : ℝ)) ^ 3 < ((n : ℝ) ^ 2 / 3) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
    have : (n : ℝ) ^ 6 / 16 < (n : ℝ) ^ 6 / 27 := by linarith
    have hp6 : 0 < (n : ℝ) ^ 6 := pow_pos hnpos 6
    linarith
  have hcp : (Fintype.card (Pairs n) : ℝ) ≤ 3 * (edges G : ℝ) := by
    rw [card_pairs_real]; linarith
  exact_mod_cast hcp

lemma choose_le_exp_neg_binEnt {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) :
    (Nat.choose N k : ℝ) ≤ Real.exp (-(N : ℝ) * binEnt ((k : ℝ) / (N : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set v : ℝ := (k : ℝ) / (N : ℝ)
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
  · simp [v, binEnt]
  rcases eq_or_lt_of_le hk with rfl | hkN
  · simp [v, binEnt, div_self hNpos.ne']
  have hv0 : 0 < v := div_pos (by exact_mod_cast hk0) hNpos
  have hv1 : 0 < 1 - v := by
    rw [sub_pos, div_lt_one hNpos]; exact_mod_cast hkN
  have hterm : v ^ k * (1 - v) ^ (N - k) * (Nat.choose N k : ℝ) ≤ (v + (1 - v)) ^ N := by
    rw [add_pow]
    exact single_le_sum (f := fun i => v ^ i * (1 - v) ^ (N - i) * (Nat.choose N i : ℝ)) (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hk))
  rw [add_sub_cancel, one_pow] at hterm
  have hexp : v ^ k * (1 - v) ^ (N - k) = Real.exp ((N : ℝ) * binEnt v) := by
    rw [← Real.exp_log (pow_pos hv0 k), ← Real.exp_log (pow_pos hv1 (N - k)),
      ← Real.exp_add, Real.log_pow, Real.log_pow, Nat.cast_sub hk]
    congr 1; unfold binEnt
    have hk_eq : (k : ℝ) = (N : ℝ) * v := by simp [v, mul_div_cancel₀ _ hNpos.ne']
    rw [hk_eq]; ring
  rw [hexp] at hterm
  calc (Nat.choose N k : ℝ)
      = Real.exp (-(N : ℝ) * binEnt v) * (Real.exp ((N : ℝ) * binEnt v) * (Nat.choose N k : ℝ)) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (-(N : ℝ) * binEnt v) * 1 :=
        mul_le_mul_of_nonneg_left hterm (Real.exp_pos _).le
    _ = Real.exp (-(N : ℝ) * binEnt v) := mul_one _

lemma psi_upper {h v : ℝ} (hh : h ≤ hHi)
    (hv0 : 1 / 3 ≤ v) (hv1 : v ≤ 1 - (1 / 100000 : ℝ)) :
    15 * v * Real.sqrt v + h * v / 2 - binEnt v / 2 ≤ -(8 : ℝ) * (1 / 1000000 : ℝ) := by
  by_cases hcase : v ≤ 4 / 5
  · have hsq : Real.sqrt v ≤ 9 / 10 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hh' : h / 2 ≤ -14.999 := by unfold hHi at hh; linarith
    have h1 : 15 * v * Real.sqrt v + h * v / 2 ≤ v * (15 * (9 / 10) - 14.999) := by
      nlinarith [hv0]
    have h2 : -binEnt v ≤ Real.log 2 := neg_binEnt_le_log_two ⟨by linarith, by linarith⟩
    have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
    nlinarith
  · push Not at hcase
    set t : ℝ := 1 - v
    have ht0 : (1 / 100000 : ℝ) ≤ t := by linarith
    have ht1 : t < 1 / 5 := by linarith
    have htpos : 0 < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 100000) ht0
    have hsqrt : v * Real.sqrt v ≤ 1 - (3 / 2) * t + (1 / 2) * t ^ 2 := by
      have hrhs : 0 ≤ 1 - (3 / 2) * t + (1 / 2) * t ^ 2 := by nlinarith
      have hsq : (v * Real.sqrt v) ^ 2 ≤ (1 - (3 / 2) * t + (1 / 2) * t ^ 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        have hv : v = 1 - t := by ring
        rw [hv]
        have : (1 - (3 / 2) * t + (1 / 2) * t ^ 2) ^ 2 - (1 - t) ^ 3 =
            (t * (1 - t)) ^ 2 / 4 := by ring
        nlinarith [sq_nonneg (t * (1 - t))]
      exact le_of_sq_le_sq hsq hrhs
    have hent : -binEnt v ≤ t * (1 - Real.log t) := by
      rw [show v = 1 - t by ring, binEnt_symm]
      exact neg_binEnt_le_small (by linarith)
    have hh' : h / 2 ≤ -15 + (5 : ℝ) * (1 / 10000000 : ℝ) := by unfold hHi at hh; linarith
    -- Bound g(t) = -14 + 15 * t - log t ≤ -1.9 on [1e-5, 1/5] by convexity of -log
    have hg : -14 + 15 * t - Real.log t ≤ -1.9 := by
      set a : ℝ := (1 / 100000 : ℝ)
      set b : ℝ := 1 / 5
      set s : ℝ := (t - a) / (b - a)
      have hs0 : 0 ≤ s := div_nonneg (by linarith) (by dsimp [a, b]; norm_num)
      have hs1 : 0 ≤ 1 - s := by
        rw [sub_nonneg, div_le_one (by dsimp [a, b]; norm_num)]; linarith
      have hcomb : (1 - s) * a + s * b = t := by
        dsimp [s]; have : b - a ≠ 0 := by dsimp [a, b]; norm_num
        field_simp; ring
      have hlog_conc : (1 - s) * Real.log a + s * Real.log b ≤ Real.log t := by
        have := strictConcaveOn_log_Ioi.concaveOn.2
          (show a ∈ Set.Ioi 0 by dsimp [a]; norm_num)
          (show b ∈ Set.Ioi 0 by dsimp [b]; norm_num) hs1 hs0 (by ring)
        simpa [smul_eq_mul, hcomb] using this
      have hga : -14 + 15 * a - Real.log a ≤ -1.9 := by
        have h10 : Real.log ((10 : ℝ) ^ (10 : ℕ)) < 24 :=
          log_lt_of_lt_exp_nat (by norm_num) (by norm_num) (by norm_num)
        rw [Real.log_pow] at h10
        have hla : Real.log a = -(5 : ℝ) * Real.log 10 := by
          dsimp [a]
          rw [show (1 / 100000 : ℝ) = ((10 : ℝ) ^ (5 : ℕ))⁻¹ by norm_num,
            Real.log_inv, Real.log_pow]; push_cast; ring
        rw [hla]; dsimp [a]; push_cast at h10; norm_num at *; linarith
      have hgb : -14 + 15 * b - Real.log b ≤ -1.9 := by
        have h5 : Real.log 5 < 2 := log_lt_of_lt_exp_nat (by norm_num) (by norm_num) (by norm_num)
        have hlb : Real.log b = -Real.log 5 := by show Real.log (1 / 5) = -Real.log 5; rw [one_div, Real.log_inv]
        rw [hlb]; dsimp [b]; linarith
      calc -14 + 15 * t - Real.log t
          ≤ -14 + 15 * ((1 - s) * a + s * b) - ((1 - s) * Real.log a + s * Real.log b) := by
            rw [hcomb]; linarith
        _ = (1 - s) * (-14 + 15 * a - Real.log a) + s * (-14 + 15 * b - Real.log b) := by ring
        _ ≤ (1 - s) * (-1.9) + s * (-1.9) := by nlinarith
        _ = -1.9 := by ring
    have hv_eq : v = 1 - t := by ring
    have hmain : 15 * v * Real.sqrt v + h * v / 2 - binEnt v / 2 ≤
        (5 : ℝ) * (1 / 10000000 : ℝ) + (t / 2) * (-14 + 15 * t - Real.log t) := by
      have : h * v / 2 ≤ (-15 + (5 : ℝ) * (1 / 10000000 : ℝ)) * (1 - t) := by
        rw [← hv_eq]; nlinarith [hv0]
      nlinarith
    have hprod : (t / 2) * (-14 + 15 * t - Real.log t) ≤
        ((1 / 100000 : ℝ) / 2) * (-1.9) := by nlinarith
    linarith

lemma mid_density_sum_le {n : ℕ} (hn : 2 ≤ n) {h : ℝ} (hh0 : hLo ≤ h) (hh1 : h ≤ hHi) :
    ∑ G ∈ univ.filter (fun G : Graph n =>
        Fintype.card (Pairs n) ≤ 3 * edges G ∧
        100000 * edges G ≤ 99999 * Fintype.card (Pairs n)),
      weight 90 h G ≤
      (n : ℝ) ^ 2 * Real.exp (-(8 : ℝ) * (1 / 1000000 : ℝ) * (n : ℝ) ^ 2 + 15 * (n : ℝ)) := by
  set N := Fintype.card (Pairs n)
  have hN1 : 1 ≤ N := by
    have h2 := two_mul_card_pairs n
    have : 2 * 1 ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega)
    omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  let ks : Finset ℕ := (range (N + 1)).filter (fun k => N ≤ 3 * k ∧ 100000 * k ≤ 99999 * N)
  have hpart : ∑ G ∈ univ.filter (fun G : Graph n => N ≤ 3 * edges G ∧ 100000 * edges G ≤ 99999 * N),
      weight 90 h G =
      ∑ k ∈ ks, ∑ G ∈ univ.filter (fun G : Graph n => edges G = k), weight 90 h G := by
    rw [← sum_biUnion]
    · congr 1; ext G
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, ks, mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨edges G, ⟨?_, h1, h2⟩, rfl⟩
        rw [edges_eq_cfgEdges]; exact Nat.lt_succ_of_le (card_filter_le _ _)
      · rintro ⟨k, ⟨_, h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
    · intro k1 _ k2 _ hne s hs1 hs2 G hG
      exact absurd ((mem_filter.mp (hs1 hG)).2.symm.trans (mem_filter.mp (hs2 hG)).2) hne
  rw [hpart]
  have hper_k : ∀ k ∈ ks,
      ∑ G ∈ univ.filter (fun G : Graph n => edges G = k), weight 90 h G ≤
      Real.exp (-(8 : ℝ) * (1 / 1000000 : ℝ) * (n : ℝ) ^ 2 + 15 * (n : ℝ)) := by
    intro k hk
    simp only [ks, mem_filter, mem_range] at hk
    obtain ⟨hkN, hk1, hk2⟩ := hk
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp hkN
    set v : ℝ := (k : ℝ) / (N : ℝ)
    have hv0 : 1 / 3 ≤ v := by
      rw [div_le_div_iff₀ (by norm_num) hNpos]
      have : (N : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hk1
      linarith
    have hv1 : v ≤ 1 - (1 / 100000 : ℝ) := by
      rw [div_le_iff₀ hNpos]
      have : (100000 : ℝ) * (k : ℝ) ≤ 99999 * (N : ℝ) := by exact_mod_cast hk2
      norm_num; linarith
    have hcard_k : (univ.filter (fun G : Graph n => edges G = k)).card = Nat.choose N k := by
      have : (univ.filter (fun G : Graph n => edges G = k)).card =
          (univ.powersetCard k : Finset (Finset (Pairs n))).card := by
        refine card_bij (fun G _ => univ.filter (fun e => graphEquivCfg n G e = true)) ?_ ?_ ?_
        · intro G hG
          rw [mem_powersetCard]; refine ⟨subset_univ _, ?_⟩
          have := (mem_filter.mp hG).2; rwa [edges_eq_cfgEdges] at this
        · intro G1 _ G2 _ heq
          apply (graphEquivCfg n).injective; ext e
          have := Finset.ext_iff.mp heq e
          simp only [mem_filter, mem_univ, true_and] at this
          cases h1 : graphEquivCfg n G1 e <;> cases h2 : graphEquivCfg n G2 e <;>
            simp [h1, h2] at this ⊢
        · intro S hS
          let x : Pairs n → Bool := fun e => decide (e ∈ S)
          refine ⟨(graphEquivCfg n).symm x, ?_, ?_⟩
          · simp only [mem_filter, mem_univ, true_and, edges_eq_cfgEdges, Equiv.apply_symm_apply,
              cfgEdges, x, decide_eq_true_eq]
            rw [show univ.filter (fun e => e ∈ S) = S by ext e; simp]; exact (mem_powersetCard.mp hS).2
          · ext e; simp [x]
      rw [this, card_powersetCard, card_univ]
    have hw_le : ∀ G ∈ univ.filter (fun G : Graph n => edges G = k),
        weight 90 h G ≤ Real.exp (15 * (n : ℝ) ^ 2 * (v * Real.sqrt v) +
          (n : ℝ) ^ 2 * (h * v / 2) + 15 * (n : ℝ)) := by
      intro G hG
      have hGk : edges G = k := (mem_filter.mp hG).2
      unfold weight; apply Real.exp_le_exp.mpr
      rw [hGk]
      have h2k : 2 * (k : ℝ) = ((n : ℝ) ^ 2 - (n : ℝ)) * v := by
        have hk_eq : (k : ℝ) = (N : ℝ) * v := by simp [v, mul_div_cancel₀ _ hNpos.ne']
        rw [hk_eq, show (N : ℝ) = ((n : ℝ) ^ 2 - (n : ℝ)) / 2 from card_pairs_real n]; ring
      have h2k_le : 2 * (k : ℝ) ≤ (n : ℝ) ^ 2 * v := by
        rw [h2k]; nlinarith [hv0, hnpos]
      have h6t : 6 * triangles G ≤ (n : ℝ) ^ 3 * (v * Real.sqrt v) := by
        have hsq := six_triangles_sq_le G
        rw [hGk] at hsq
        have h3 : (2 * (k : ℝ)) ^ 3 ≤ ((n : ℝ) ^ 3 * (v * Real.sqrt v)) ^ 2 := by
          calc (2 * (k : ℝ)) ^ 3 ≤ ((n : ℝ) ^ 2 * v) ^ 3 :=
                pow_le_pow_left₀ (by positivity) h2k_le 3
            _ = ((n : ℝ) ^ 3 * (v * Real.sqrt v)) ^ 2 := by
                rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
        exact le_of_sq_le_sq (le_trans hsq h3) (by positivity)
      have htri : 90 / (n : ℝ) * triangles G ≤ 15 * (n : ℝ) ^ 2 * (v * Real.sqrt v) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hnpos]; linarith
      have hhk : h * (k : ℝ) ≤ (n : ℝ) ^ 2 * (h * v / 2) + 15 * (n : ℝ) := by
        have : (k : ℝ) = ((n : ℝ) ^ 2 - (n : ℝ)) * v / 2 := by linarith [h2k]
        rw [this]
        have : -h * v ≤ 30 := by unfold hLo at hh0; nlinarith [hv0, hv1]
        nlinarith [hnpos]
      linarith
    calc ∑ G ∈ univ.filter (fun G : Graph n => edges G = k), weight 90 h G
        ≤ (Nat.choose N k : ℝ) * Real.exp (15 * (n : ℝ) ^ 2 * (v * Real.sqrt v) +
            (n : ℝ) ^ 2 * (h * v / 2) + 15 * (n : ℝ)) := by
          rw [← hcard_k, ← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ hw_le
      _ ≤ Real.exp (-(N : ℝ) * binEnt v) * Real.exp (15 * (n : ℝ) ^ 2 * (v * Real.sqrt v) +
            (n : ℝ) ^ 2 * (h * v / 2) + 15 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (choose_le_exp_neg_binEnt hN1 hk_le) (Real.exp_pos _).le
      _ = Real.exp (-(N : ℝ) * binEnt v + 15 * (n : ℝ) ^ 2 * (v * Real.sqrt v) +
            (n : ℝ) ^ 2 * (h * v / 2) + 15 * (n : ℝ)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(8 : ℝ) * (1 / 1000000 : ℝ) * (n : ℝ) ^ 2 + 15 * (n : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hbe : binEnt v ≤ 0 := binEnt_nonpos ⟨by linarith, by linarith⟩
          have hNle : (N : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by rw [card_pairs_real]; linarith
          have hent : -(N : ℝ) * binEnt v ≤ (n : ℝ) ^ 2 * (-binEnt v / 2) := by nlinarith
          have hpsi := psi_upper hh1 hv0 hv1
          have hmul := mul_le_mul_of_nonneg_left hpsi (sq_nonneg (n : ℝ))
          linarith
  calc ∑ k ∈ ks, ∑ G ∈ univ.filter (fun G : Graph n => edges G = k), weight 90 h G
      ≤ (ks.card : ℝ) * Real.exp (-(8 : ℝ) * (1 / 1000000 : ℝ) * (n : ℝ) ^ 2 + 15 * (n : ℝ)) := by
        rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ hper_k
    _ ≤ (n : ℝ) ^ 2 * Real.exp (-(8 : ℝ) * (1 / 1000000 : ℝ) * (n : ℝ) ^ 2 + 15 * (n : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have hkc : ks.card ≤ N + 1 := (card_filter_le _ _).trans (by simp)
        have hN2 : (N : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by
          rw [card_pairs_real]
          have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith
        exact le_trans (by exact_mod_cast hkc) hN2

/-! ### Peierls reduction to bounded non-degree graphs -/

def nonDeg {n : ℕ} (G : Graph n) (i : Fin n) : ℕ :=
  (univ.filter fun j : Fin n => j ≠ i ∧ ¬ G.Adj i j).card

def badVerts {n : ℕ} (G : Graph n) : Finset (Fin n) :=
  univ.filter fun i : Fin n => n < 100 * nonDeg G i

def isGoodDeg {n : ℕ} (G : Graph n) : Prop :=
  ∀ i : Fin n, 100 * nonDeg G i ≤ n

lemma sum_nonDeg {n : ℕ} (G : Graph n) :
    ∑ i : Fin n, nonDeg G i = 2 * (Fintype.card (Pairs n) - edges G) := by
  have h1 : ∀ i : Fin n, nonDeg G i + (univ.filter fun j : Fin n => G.Adj i j).card = n - 1 := by
    intro i; unfold nonDeg
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun j _ h1 h2 => h1.2 h2)]
    have : (univ.filter fun j : Fin n => j ≠ i ∧ ¬ G.Adj i j) ∪
        (univ.filter fun j : Fin n => G.Adj i j) = univ.erase i := by
      ext j; simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase]
      by_cases hij : j = i
      · subst hij; simp
      · simp only [hij, ne_eq, not_false_eq_true, true_and]; tauto
    rw [this, card_erase_of_mem (mem_univ _), card_fin]
  have h2 : ∑ i : Fin n, (univ.filter fun j : Fin n => G.Adj i j).card = 2 * edges G := by
    unfold edges
    have : ∀ i : Fin n, (univ.filter fun j : Fin n => G.Adj i j).card =
        (∑ j : Fin n, if i < j ∧ G.Adj i j then 1 else 0) +
        (∑ j : Fin n, if j < i ∧ G.Adj j i then 1 else 0) := by
      intro i; rw [card_eq_sum_ones, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, lt_asymm h]
      · simp
      · simp [h, lt_asymm h, G.adj_comm]
    simp_rw [this, sum_add_distrib]
    rw [sum_comm (f := fun i j : Fin n => if j < i ∧ G.Adj j i then 1 else 0), two_mul]
  have h3 : ∑ i : Fin n, (nonDeg G i + (univ.filter fun j : Fin n => G.Adj i j).card) =
      n * (n - 1) := by
    simp_rw [h1, sum_const, card_fin, smul_eq_mul]
  rw [sum_add_distrib, h2, ← two_mul_card_pairs] at h3
  have hle : edges G ≤ Fintype.card (Pairs n) := by
    rw [edges_eq_cfgEdges]; exact card_filter_le _ _
  omega

def healGraph {n : ℕ} (B : Finset (Fin n)) (G : Graph n) : Graph n where
  Adj i j := i ≠ j ∧ (G.Adj i j ∨ i ∈ B ∨ j ∈ B)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by
    rcases h with h | h | h
    · exact Or.inl ((G.adj_comm _ _).mp h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

lemma healGraph_goodDeg {n : ℕ} (G : Graph n) : isGoodDeg (healGraph (badVerts G) G) := by
  intro i
  by_cases hi : i ∈ badVerts G
  · have : nonDeg (healGraph (badVerts G) G) i = 0 := by
      unfold nonDeg; rw [card_eq_zero, filter_eq_empty_iff]
      intro j _; dsimp [healGraph]; tauto
    simp [this]
  · have hle : nonDeg (healGraph (badVerts G) G) i ≤ nonDeg G i :=
      card_le_card fun j hj => by
        rw [mem_filter] at hj ⊢
        exact ⟨mem_univ _, hj.2.1, fun hadj => hj.2.2 ⟨hj.2.1.symm, Or.inl hadj⟩⟩
    simp only [badVerts, mem_filter, mem_univ, true_and, not_lt] at hi
    omega

def bSlice {n : ℕ} (B : Finset (Fin n)) (G : Graph n) (i : Fin n) : Finset (Fin n) :=
  (univ \ B).filter (fun j => ¬ G.Adj i j)

lemma peierls_edge_diff {n : ℕ} (B : Finset (Fin n)) (G H : Graph n)
    (hGH : healGraph B G = H) :
    ((edges H : ℝ) - (edges G : ℝ)) ≤
      (∑ i ∈ B, ((bSlice B G i).card : ℝ)) + (B.card : ℝ) ^ 2 / 2 := by
  set b := B.card
  have hsub : ∀ e : Pairs n, graphEquivCfg n G e = true → graphEquivCfg n H e = true := by
    intro e he; rw [← hGH]
    simp only [graphEquivCfg, Equiv.coe_fn_mk, decide_eq_true_eq, healGraph] at he ⊢
    exact ⟨ne_of_lt e.2, Or.inl he⟩
  let diffE := univ.filter (fun e : Pairs n => ¬ G.Adj e.1.1 e.1.2 ∧ H.Adj e.1.1 e.1.2)
  have hcd : edges H - edges G = diffE.card := by
    rw [edges_eq_cfgEdges H, edges_eq_cfgEdges G]; unfold cfgEdges
    have hss : (univ.filter fun e : Pairs n => graphEquivCfg n G e = true) ⊆
        (univ.filter fun e : Pairs n => graphEquivCfg n H e = true) :=
      fun e he => mem_filter.mpr ⟨mem_univ _, hsub e (mem_filter.mp he).2⟩
    rw [← card_sdiff_of_subset hss]; congr 1; ext e
    rw [Finset.mem_sdiff, mem_filter, mem_filter, mem_filter]
    simp only [mem_univ, true_and, graphEquivCfg, Equiv.coe_fn_mk, decide_eq_true_eq]; tauto
  have hle_e : edges G ≤ edges H := by
    rw [edges_eq_cfgEdges G, edges_eq_cfgEdges H]
    exact card_le_card fun e he => mem_filter.mpr ⟨mem_univ _, hsub e (mem_filter.mp he).2⟩
  let dCross := diffE.filter (fun e => ¬ (e.1.1 ∈ B ∧ e.1.2 ∈ B))
  let dInt := diffE.filter (fun e => e.1.1 ∈ B ∧ e.1.2 ∈ B)
  have hsplit : diffE.card = dCross.card + dInt.card := by
    dsimp [dCross, dInt]; rw [add_comm]; exact (card_filter_add_card_filter_not _).symm
  have hcross : dCross.card ≤ ∑ i ∈ B, (bSlice B G i).card := by
    rw [← card_sigma]
    refine card_le_card_of_injOn
      (fun e => if e.1.1 ∈ B then ⟨e.1.1, e.1.2⟩ else ⟨e.1.2, e.1.1⟩) ?_ ?_
    · intro e he
      rw [mem_coe, mem_filter] at he; obtain ⟨he1, hnotboth⟩ := he
      rw [mem_filter] at he1; obtain ⟨_, hnadj, hHa⟩ := he1
      rw [← hGH] at hHa; obtain ⟨_, hHadj⟩ := hHa
      rcases hHadj with hg | h1 | h2
      · exact absurd hg hnadj
      · have h2 : e.1.2 ∉ B := fun h2 => hnotboth ⟨h1, h2⟩
        dsimp only; rw [if_pos h1, mem_coe, mem_sigma]
        exact ⟨h1, mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_univ _, h2⟩, hnadj⟩⟩
      · have h1 : e.1.1 ∉ B := fun h1 => hnotboth ⟨h1, h2⟩
        dsimp only; rw [if_neg h1, mem_coe, mem_sigma]
        exact ⟨h2, mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_univ _, h1⟩,
          fun ha => hnadj ((G.adj_comm _ _).mp ha)⟩⟩
    · intro e1 _ e2 _ heq
      by_cases h1 : e1.1.1 ∈ B <;> by_cases h2 : e2.1.1 ∈ B <;>
        simp only [h1, h2, ↓reduceIte, Sigma.mk.injEq] at heq
      · exact Subtype.ext (Prod.ext heq.1 (eq_of_heq heq.2))
      · exfalso; have h2' : e2.1.1 = e1.1.2 := (eq_of_heq heq.2).symm
        exact absurd (lt_trans e1.2 (h2' ▸ e2.2)) (by rw [heq.1]; exact lt_irrefl _)
      · exfalso; have h1' : e1.1.1 = e2.1.2 := eq_of_heq heq.2
        exact absurd (lt_trans e2.2 (h1' ▸ e1.2)) (by rw [← heq.1]; exact lt_irrefl _)
      · exact Subtype.ext (Prod.ext (eq_of_heq heq.2) heq.1)
  have hint : 2 * dInt.card ≤ b * b := by
    have h1 : dInt.card ≤ ((B ×ˢ B).filter (fun p => p.1 < p.2)).card :=
      card_le_card_of_injOn (fun e => e.1)
        (fun e he => by rw [mem_coe, mem_filter] at he; exact mem_filter.mpr ⟨mem_product.mpr he.2, e.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
    have h2 : 2 * ((B ×ˢ B).filter (fun p => p.1 < p.2)).card ≤ (B ×ˢ B).card := by
      have hsw : ((B ×ˢ B).filter (fun p => p.1 < p.2)).card =
          ((B ×ˢ B).filter (fun p => p.2 < p.1)).card :=
        card_bij (fun p _ => p.swap)
          (fun p hp => by rw [mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
          (fun _ _ _ _ h => Prod.swap_injective h)
          (fun p hp => ⟨p.swap, by rw [mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, by simp⟩)
      have hdisj : Disjoint ((B ×ˢ B).filter (fun p => p.1 < p.2))
          ((B ×ˢ B).filter (fun p => p.2 < p.1)) :=
        disjoint_filter.mpr fun _ _ a1 a2 => lt_asymm a1 a2
      have hle' := card_le_card (union_subset (filter_subset (fun p : Fin n × Fin n => p.1 < p.2) (B ×ˢ B)) (filter_subset (fun p : Fin n × Fin n => p.2 < p.1) (B ×ˢ B)))
      rw [card_union_of_disjoint hdisj, ← hsw] at hle'; omega
    rw [card_product] at h2; dsimp [b]; omega
  have hr1 : (edges H : ℝ) - (edges G : ℝ) = (dCross.card : ℝ) + (dInt.card : ℝ) := by
    rw [← Nat.cast_sub hle_e, hcd, hsplit, Nat.cast_add]
  have hr2 : (dCross.card : ℝ) ≤ ∑ i ∈ B, ((bSlice B G i).card : ℝ) := by exact_mod_cast hcross
  have hr3 : 2 * (dInt.card : ℝ) ≤ (b : ℝ) * (b : ℝ) := by exact_mod_cast hint
  linarith

def mkSorted3 {n : ℕ} (i j k : Fin n) : Fin n × Fin n × Fin n :=
  if i < j then (i, j, k) else if i < k then (j, i, k) else (j, k, i)

lemma mkSorted3_set {n : ℕ} (i j k : Fin n) :
    ({(mkSorted3 i j k).1, (mkSorted3 i j k).2.1, (mkSorted3 i j k).2.2} : Finset (Fin n)) =
      {i, j, k} := by
  unfold mkSorted3
  by_cases h1 : i < j
  · rw [if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : i < k
    · rw [if_pos h2]; ext w; simp only [mem_insert, mem_singleton]; tauto
    · rw [if_neg h2]; ext w; simp only [mem_insert, mem_singleton]; tauto

lemma peierls_ord_lb {n : ℕ} (hn : 200 ≤ n) (B : Finset (Fin n)) (hb1000 : 1000 * B.card ≤ n)
    (G H : Graph n) (hHgood : isGoodDeg H) (i : Fin n) :
    (0.96 : ℝ) * (n : ℝ) * ((bSlice B G i).card : ℝ) ≤
      ((((univ \ B) ×ˢ (univ \ B)).filter
        (fun p => H.Adj p.1 p.2 ∧ (p.1 ∈ bSlice B G i ∨ p.2 ∈ bSlice B G i))).card : ℝ) := by
  set b := B.card
  set S := bSlice B G i
  set R := (univ \ B) \ S
  set OP := ((univ \ B) ×ˢ (univ \ B)).filter (fun p => H.Adj p.1 p.2 ∧ (p.1 ∈ S ∨ p.2 ∈ S))
  have hSsub : S ⊆ univ \ B := filter_subset _ _
  have hSR_disj : Disjoint S R := disjoint_sdiff
  have hSR_card : S.card + R.card = n - b := by
    rw [card_sdiff_of_subset hSsub, Nat.add_sub_cancel' (card_le_card hSsub),
      card_sdiff_of_subset (subset_univ B), card_fin]
  let P1 := (S ×ˢ R).filter (fun p => H.Adj p.1 p.2)
  let P2 := (R ×ˢ S).filter (fun p => H.Adj p.1 p.2)
  let P3 := (S ×ˢ S).filter (fun p => H.Adj p.1 p.2)
  have h12 : Disjoint P1 P2 := disjoint_filter_filter
    (disjoint_left.mpr fun _ a1 a2 => disjoint_left.mp hSR_disj (mem_product.mp a1).1 (mem_product.mp a2).1)
  have h13 : Disjoint P1 P3 := disjoint_filter_filter
    (disjoint_left.mpr fun _ a1 a2 => disjoint_right.mp hSR_disj (mem_product.mp a1).2 (mem_product.mp a2).2)
  have h23 : Disjoint P2 P3 := disjoint_filter_filter
    (disjoint_left.mpr fun _ a1 a2 => disjoint_right.mp hSR_disj (mem_product.mp a1).1 (mem_product.mp a2).1)
  have hunion : P1 ∪ P2 ∪ P3 ⊆ OP := by
    intro p hp
    rcases mem_union.mp hp with hp12 | hp3
    · rcases mem_union.mp hp12 with hp1 | hp2
      · obtain ⟨hpr, ha⟩ := mem_filter.mp hp1; obtain ⟨h1, h2⟩ := mem_product.mp hpr
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hSsub h1, (Finset.mem_sdiff.mp h2).1⟩, ha, Or.inl h1⟩
      · obtain ⟨hpr, ha⟩ := mem_filter.mp hp2; obtain ⟨h1, h2⟩ := mem_product.mp hpr
        exact mem_filter.mpr ⟨mem_product.mpr ⟨(Finset.mem_sdiff.mp h1).1, hSsub h2⟩, ha, Or.inr h2⟩
    · obtain ⟨hpr, ha⟩ := mem_filter.mp hp3; obtain ⟨h1, h2⟩ := mem_product.mp hpr
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hSsub h1, hSsub h2⟩, ha, Or.inl h1⟩
  have hp21 : P2.card = P1.card :=
    card_bij (fun p _ => p.swap)
      (fun p hp => by obtain ⟨hpr, ha⟩ := mem_filter.mp hp; obtain ⟨h1, h2⟩ := mem_product.mp hpr
                      exact mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, (H.adj_comm _ _).mp ha⟩)
      (fun _ _ _ _ h => Prod.swap_injective h)
      (fun p hp => ⟨p.swap, by obtain ⟨hpr, ha⟩ := mem_filter.mp hp; obtain ⟨h1, h2⟩ := mem_product.mp hpr
                               exact mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, (H.adj_comm _ _).mp ha⟩, by simp⟩)
  have hcard_ge : 2 * P1.card + P3.card ≤ OP.card := by
    have := card_le_card hunion
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨h13, h23⟩),
      card_union_of_disjoint h12, hp21] at this; omega
  have hp1_lb : (S.card : ℝ) * ((R.card : ℝ) - (n : ℝ) / 100) ≤ (P1.card : ℝ) := by
    have hc : P1.card = ∑ j ∈ S, (R.filter (fun k => H.Adj j k)).card := by
      dsimp [P1]; rw [card_filter, sum_product]; simp_rw [← card_filter]
    rw [hc, Nat.cast_sum, show (S.card : ℝ) * ((R.card : ℝ) - (n : ℝ) / 100) =
      ∑ _j ∈ S, ((R.card : ℝ) - (n : ℝ) / 100) by rw [sum_const, nsmul_eq_mul]]
    refine sum_le_sum fun j hj => ?_
    have hcomp := card_filter_add_card_filter_not (s := R) (p := fun k => H.Adj j k)
    have hnd : (R.filter (fun k => ¬ H.Adj j k)).card ≤ nonDeg H j :=
      card_le_card fun k hk => by
        obtain ⟨hkR, hna⟩ := mem_filter.mp hk
        exact mem_filter.mpr ⟨mem_univ _, fun hkj => (Finset.mem_sdiff.mp hkR).2 (hkj ▸ hj), hna⟩
    have h100 : (100 : ℝ) * (nonDeg H j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hHgood j
    have hcr : ((R.filter (fun k => H.Adj j k)).card : ℝ) +
        ((R.filter (fun k => ¬ H.Adj j k)).card : ℝ) = (R.card : ℝ) := by exact_mod_cast hcomp
    have hndr : ((R.filter (fun k => ¬ H.Adj j k)).card : ℝ) ≤ (nonDeg H j : ℝ) := by exact_mod_cast hnd
    linarith
  have hp3_lb : (S.card : ℝ) * ((S.card : ℝ) - 1 - (n : ℝ) / 100) ≤ (P3.card : ℝ) := by
    have hc : P3.card = ∑ j ∈ S, ((S.erase j).filter (fun k => H.Adj j k)).card := by
      simp only [P3, card_filter, sum_product]
      refine sum_congr rfl fun j hj => ?_; rw [← sum_erase_add _ _ hj]; simp
    rw [hc, Nat.cast_sum, show (S.card : ℝ) * ((S.card : ℝ) - 1 - (n : ℝ) / 100) =
      ∑ _j ∈ S, ((S.card : ℝ) - 1 - (n : ℝ) / 100) by rw [sum_const, nsmul_eq_mul]]
    refine sum_le_sum fun j hj => ?_
    have hcomp := card_filter_add_card_filter_not (s := S.erase j) (p := fun k => H.Adj j k)
    have hnd : ((S.erase j).filter (fun k => ¬ H.Adj j k)).card ≤ nonDeg H j :=
      card_le_card fun k hk => by
        obtain ⟨hkS, hna⟩ := mem_filter.mp hk
        exact mem_filter.mpr ⟨mem_univ _, (mem_erase.mp hkS).1, hna⟩
    have h100 : (100 : ℝ) * (nonDeg H j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hHgood j
    have hse : ((S.erase j).card : ℝ) = (S.card : ℝ) - 1 := by
      rw [card_erase_of_mem hj, Nat.cast_sub (card_pos.mpr ⟨j, hj⟩), Nat.cast_one]
    have hcr : (((S.erase j).filter (fun k => H.Adj j k)).card : ℝ) +
        (((S.erase j).filter (fun k => ¬ H.Adj j k)).card : ℝ) = (S.card : ℝ) - 1 := by
      rw [← hse]; exact_mod_cast hcomp
    have hndr : (((S.erase j).filter (fun k => ¬ H.Adj j k)).card : ℝ) ≤ (nonDeg H j : ℝ) := by exact_mod_cast hnd
    linarith
  have hsr : (S.card : ℝ) + (R.card : ℝ) = (n : ℝ) - (b : ℝ) := by
    rw [← Nat.cast_sub (by omega : b ≤ n)]; exact_mod_cast hSR_card
  have hbr : (1000 : ℝ) * (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hb1000
  have hn200 : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcg : 2 * (P1.card : ℝ) + (P3.card : ℝ) ≤ (OP.card : ℝ) := by exact_mod_cast hcard_ge
  have hfac : 0.96 * (n : ℝ) ≤ 2 * ((R.card : ℝ) - (n : ℝ) / 100) +
      ((S.card : ℝ) - 1 - (n : ℝ) / 100) := by
    linarith [Nat.cast_nonneg (α := ℝ) R.card, Nat.cast_nonneg (α := ℝ) S.card]
  nlinarith [mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg (α := ℝ) S.card)]

lemma peierls_tri_diff {n : ℕ} (hn : 200 ≤ n) (B : Finset (Fin n)) (hb1000 : 1000 * B.card ≤ n)
    (G H : Graph n) (hHgood : isGoodDeg H) (hGH : healGraph B G = H) :
    (0.48 : ℝ) * (n : ℝ) * (∑ i ∈ B, ((bSlice B G i).card : ℝ)) ≤
      triangles H - triangles G := by
  let diffT := univ.filter (fun t : Triples n =>
    (H.Adj t.1.1 t.1.2.1 ∧ H.Adj t.1.1 t.1.2.2 ∧ H.Adj t.1.2.1 t.1.2.2) ∧
    ¬(G.Adj t.1.1 t.1.2.1 ∧ G.Adj t.1.1 t.1.2.2 ∧ G.Adj t.1.2.1 t.1.2.2))
  have htd : triangles H - triangles G = (diffT.card : ℝ) := by
    have hHsub : ∀ t : Triples n,
        G.Adj t.1.1 t.1.2.1 ∧ G.Adj t.1.1 t.1.2.2 ∧ G.Adj t.1.2.1 t.1.2.2 →
        H.Adj t.1.1 t.1.2.1 ∧ H.Adj t.1.1 t.1.2.2 ∧ H.Adj t.1.2.1 t.1.2.2 := by
      rintro t ⟨h1, h2, h3⟩; rw [← hGH]
      exact ⟨⟨ne_of_lt t.2.1, Or.inl h1⟩, ⟨ne_of_lt (lt_trans t.2.1 t.2.2), Or.inl h2⟩,
        ⟨ne_of_lt t.2.2, Or.inl h3⟩⟩
    rw [triangles_eq_cfgTriangles H, triangles_eq_cfgTriangles G]
    unfold cfgTriangles; rw [← sum_sub_distrib, card_eq_sum_ones, Nat.cast_sum, sum_filter]
    refine Fintype.sum_congr _ _ fun t => ?_
    simp only [graphEquivCfg, Equiv.coe_fn_mk, triEdge12, triEdge13, triEdge23, indBool,
      decide_eq_true_eq, Nat.cast_one]
    by_cases g1 : G.Adj t.1.1 t.1.2.1 <;> by_cases g2 : G.Adj t.1.1 t.1.2.2 <;>
      by_cases g3 : G.Adj t.1.2.1 t.1.2.2
    · obtain ⟨h1, h2, h3⟩ := hHsub t ⟨g1, g2, g3⟩; simp [g1, g2, g3, h1, h2, h3]
    all_goals
      by_cases h1 : H.Adj t.1.1 t.1.2.1 <;> by_cases h2 : H.Adj t.1.1 t.1.2.2 <;>
        by_cases h3 : H.Adj t.1.2.1 t.1.2.2 <;> simp [g1, g2, g3, h1, h2, h3]
  rw [htd]
  let ordPairs : Fin n → Finset (Fin n × Fin n) := fun i =>
    ((univ \ B) ×ˢ (univ \ B)).filter
      (fun p => H.Adj p.1 p.2 ∧ (p.1 ∈ bSlice B G i ∨ p.2 ∈ bSlice B G i))
  let halfPairs : Fin n → Finset (Fin n × Fin n) := fun i =>
    (ordPairs i).filter (fun p => p.1 < p.2)
  have heven : ∀ i ∈ B, (ordPairs i).card = 2 * (halfPairs i).card := by
    intro i _
    have hp := (card_filter_add_card_filter_not (s := ordPairs i) (p := fun p => p.1 < p.2)).symm
    have hsw : (halfPairs i).card = ((ordPairs i).filter (fun p => ¬ p.1 < p.2)).card :=
      card_bij (fun p _ => p.swap)
        (fun p h => by
          obtain ⟨ho, hlt⟩ := mem_filter.mp h; obtain ⟨hpr, ha, hm⟩ := mem_filter.mp ho
          obtain ⟨h1, h2⟩ := mem_product.mp hpr
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩,
            (H.adj_comm _ _).mp ha, hm.symm⟩, not_lt.mpr hlt.le⟩)
        (fun _ _ _ _ h => Prod.swap_injective h)
        (fun p h => ⟨p.swap, by
          obtain ⟨ho, hnlt⟩ := mem_filter.mp h; obtain ⟨hpr, ha, hm⟩ := mem_filter.mp ho
          obtain ⟨h1, h2⟩ := mem_product.mp hpr
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩,
            (H.adj_comm _ _).mp ha, hm.symm⟩,
            lt_of_le_of_ne (not_lt.mp hnlt) (H.ne_of_adj ha).symm⟩, by simp⟩)
    dsimp [halfPairs] at hsw ⊢; omega
  have hinj_tri : (B.sigma halfPairs).card ≤ diffT.card := by
    have hsub_t : ∀ x ∈ B.sigma halfPairs,
        ∃ hlt : (mkSorted3 x.1 x.2.1 x.2.2).1 < (mkSorted3 x.1 x.2.1 x.2.2).2.1 ∧
                (mkSorted3 x.1 x.2.1 x.2.2).2.1 < (mkSorted3 x.1 x.2.1 x.2.2).2.2,
          (⟨mkSorted3 x.1 x.2.1 x.2.2, hlt⟩ : Triples n) ∈ diffT := by
      rintro ⟨i, j, k⟩ hx
      obtain ⟨hiB, hhp⟩ := mem_sigma.mp hx
      obtain ⟨ho, hjk_lt⟩ := mem_filter.mp hhp
      obtain ⟨hpr, hjk, hmiss⟩ := mem_filter.mp ho
      have hjB : j ∉ B := (Finset.mem_sdiff.mp (mem_product.mp hpr).1).2
      have hkB : k ∉ B := (Finset.mem_sdiff.mp (mem_product.mp hpr).2).2
      have hij_ne : i ≠ j := fun h => hjB (h ▸ hiB)
      have hik_ne : i ≠ k := fun h => hkB (h ▸ hiB)
      have hHij : H.Adj i j := by rw [← hGH]; exact ⟨hij_ne, Or.inr (Or.inl hiB)⟩
      have hHik : H.Adj i k := by rw [← hGH]; exact ⟨hik_ne, Or.inr (Or.inl hiB)⟩
      have hnotG : ¬(G.Adj i j ∧ G.Adj i k) := by
        rcases hmiss with hm | hm
        · exact fun hc => (mem_filter.mp hm).2 hc.1
        · exact fun hc => (mem_filter.mp hm).2 hc.2
      dsimp only
      have mkMem : ∀ (p : Fin n × Fin n × Fin n) (hp : p.1 < p.2.1 ∧ p.2.1 < p.2.2),
          (H.Adj p.1 p.2.1 ∧ H.Adj p.1 p.2.2 ∧ H.Adj p.2.1 p.2.2) →
          ¬(G.Adj p.1 p.2.1 ∧ G.Adj p.1 p.2.2 ∧ G.Adj p.2.1 p.2.2) →
          ∃ hlt : p.1 < p.2.1 ∧ p.2.1 < p.2.2, (⟨p, hlt⟩ : Triples n) ∈ diffT :=
        fun p hp hHa hGa => ⟨hp, mem_filter.mpr ⟨mem_univ _, hHa, hGa⟩⟩
      by_cases h1 : i < j
      · rw [show mkSorted3 i j k = (i, j, k) from if_pos h1]
        exact mkMem _ ⟨h1, hjk_lt⟩ ⟨hHij, hHik, hjk⟩ (fun hc => hnotG ⟨hc.1, hc.2.1⟩)
      · have hji : j < i := lt_of_le_of_ne (not_lt.mp h1) hij_ne.symm
        by_cases h2 : i < k
        · rw [show mkSorted3 i j k = (j, i, k) by unfold mkSorted3; rw [if_neg h1, if_pos h2]]
          exact mkMem _ ⟨hji, h2⟩ ⟨(H.adj_comm _ _).mp hHij, hjk, hHik⟩
            (fun hc => hnotG ⟨(G.adj_comm _ _).mp hc.1, hc.2.2⟩)
        · have hki : k < i := lt_of_le_of_ne (not_lt.mp h2) hik_ne.symm
          rw [show mkSorted3 i j k = (j, k, i) by unfold mkSorted3; rw [if_neg h1, if_neg h2]]
          exact mkMem _ ⟨hjk_lt, hki⟩ ⟨hjk, (H.adj_comm _ _).mp hHij, (H.adj_comm _ _).mp hHik⟩
            (fun hc => hnotG ⟨(G.adj_comm _ _).mp hc.2.1, (G.adj_comm _ _).mp hc.2.2⟩)
    let defT : Triples n := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), by simp⟩
    let toT : (i : Fin n) × (Fin n × Fin n) → Triples n :=
      fun x => if hx : x ∈ B.sigma halfPairs then ⟨mkSorted3 x.1 x.2.1 x.2.2, (hsub_t x hx).1⟩ else defT
    refine card_le_card_of_injOn toT
      (fun x hx => by rw [mem_coe] at hx ⊢; dsimp only [toT]; rw [dif_pos hx]; exact (hsub_t x hx).2) ?_
    rintro ⟨i1, j1, k1⟩ hx1 ⟨i2, j2, k2⟩ hx2 heq
    rw [mem_coe] at hx1 hx2
    dsimp only [toT] at heq
    rw [dif_pos hx1, dif_pos hx2] at heq
    have hval := Subtype.mk.inj heq
    have hset : ({i1, j1, k1} : Finset (Fin n)) = {i2, j2, k2} := by
      rw [← mkSorted3_set i1 j1 k1, ← mkSorted3_set i2 j2 k2, hval]
    obtain ⟨hi1B, hhp1⟩ := mem_sigma.mp hx1; obtain ⟨ho1, hlt1⟩ := mem_filter.mp hhp1
    obtain ⟨hpr1, _⟩ := mem_filter.mp ho1
    have hj1B : j1 ∉ B := (Finset.mem_sdiff.mp (mem_product.mp hpr1).1).2
    have hk1B : k1 ∉ B := (Finset.mem_sdiff.mp (mem_product.mp hpr1).2).2
    obtain ⟨hi2B, hhp2⟩ := mem_sigma.mp hx2; obtain ⟨ho2, hlt2⟩ := mem_filter.mp hhp2
    obtain ⟨hpr2, _⟩ := mem_filter.mp ho2
    have hj2B : j2 ∉ B := (Finset.mem_sdiff.mp (mem_product.mp hpr2).1).2
    have hk2B : k2 ∉ B := (Finset.mem_sdiff.mp (mem_product.mp hpr2).2).2
    have hi_eq : i1 = i2 := by
      have hm : i1 ∈ ({i2, j2, k2} : Finset (Fin n)) := hset ▸ by simp
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · rfl
      · exact absurd hi1B hj2B
      · exact absurd hi1B hk2B
    subst hi_eq
    have hj1m : j1 = j2 ∨ j1 = k2 := by
      have hm : j1 ∈ ({i1, j2, k2} : Finset (Fin n)) := hset ▸ by simp
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h | h | h
      · exact absurd (h ▸ hi1B) hj1B
      · exact Or.inl h
      · exact Or.inr h
    have hk1m : k1 = j2 ∨ k1 = k2 := by
      have hm : k1 ∈ ({i1, j2, k2} : Finset (Fin n)) := hset ▸ by simp
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h | h | h
      · exact absurd (h ▸ hi1B) hk1B
      · exact Or.inl h
      · exact Or.inr h
    have hj2m : j2 = j1 ∨ j2 = k1 := by
      have hm : j2 ∈ ({i1, j1, k1} : Finset (Fin n)) := hset.symm ▸ by simp
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h | h | h
      · exact absurd (h ▸ hi1B) hj2B
      · exact Or.inl h
      · exact Or.inr h
    have hj_eq : j1 = j2 := by
      rcases hj1m with h | rfl
      · exact h
      · rcases hj2m with rfl | rfl
        · exact absurd hlt2 (lt_irrefl _)
        · exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
    subst hj_eq
    have hk_eq : k1 = k2 := by
      rcases hk1m with rfl | h
      · exact absurd hlt1 (lt_irrefl _)
      · exact h
    subst hk_eq; rfl
  have h2diff : ∑ i ∈ B, (ordPairs i).card ≤ 2 * diffT.card := by
    rw [sum_congr rfl heven, ← mul_sum, ← card_sigma]
    exact Nat.mul_le_mul_left 2 hinj_tri
  have hsum_lb : 0.96 * (n : ℝ) * ∑ i ∈ B, ((bSlice B G i).card : ℝ) ≤
      ∑ i ∈ B, ((ordPairs i).card : ℝ) := by
    rw [mul_sum]; exact sum_le_sum fun i _ => peierls_ord_lb hn B hb1000 G H hHgood i
  have h2d : (∑ i ∈ B, ((ordPairs i).card : ℝ)) ≤ 2 * (diffT.card : ℝ) := by exact_mod_cast h2diff
  linarith

lemma sum_powerset_exp (n : ℕ) (a : ℝ) :
    ∑ T ∈ (univ : Finset (Fin n)).powerset, Real.exp (a * (T.card : ℝ)) =
      (1 + Real.exp a) ^ n := by
  let eqv : Finset (Fin n) ≃ (Fin n → Bool) :=
    { toFun := fun T i => decide (i ∈ T)
      invFun := fun f => univ.filter (fun i => f i = true)
      left_inv := fun T => by ext i; simp
      right_inv := fun f => by ext i; cases h : f i <;> simp [h] }
  have h1 : ∑ T ∈ (univ : Finset (Fin n)).powerset, Real.exp (a * (T.card : ℝ)) =
      ∑ f : Fin n → Bool, ∏ i : Fin n, (if f i then Real.exp a else 1) := by
    rw [show (univ : Finset (Fin n)).powerset = univ by ext T; simp, ← Equiv.sum_comp eqv.symm]
    refine Fintype.sum_congr _ _ fun f => ?_
    have hc : ∀ i : Fin n, (if f i then Real.exp a else (1 : ℝ)) =
        Real.exp (if f i then a else 0) := fun i => by cases f i <;> simp
    simp_rw [hc, ← Real.exp_sum]; congr 1
    dsimp [eqv]; rw [← sum_filter]; simp [mul_comm]
  rw [h1, (Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then Real.exp a else (1 : ℝ))).symm]
  simp [add_comm]

lemma sum_pi_prod_eq {n : ℕ} (B : Finset (Fin n)) (Heavy : Finset (Finset (Fin n)))
    (w : Finset (Fin n) → ℝ) :
    ∑ g ∈ B.pi (fun _ => Heavy), ∏ i ∈ B.attach, w (g i.1 i.2) =
      (∑ T ∈ Heavy, w T) ^ B.card := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a B' ha ih =>
    rw [card_insert_of_notMem ha, pow_succ']
    let eqv : {g // g ∈ (insert a B').pi (fun _ => Heavy)} ≃
        {T // T ∈ Heavy} × {g // g ∈ B'.pi (fun _ => Heavy)} :=
      { toFun := fun ⟨g, hg⟩ =>
          (⟨g a (mem_insert_self a B'), (mem_pi.mp hg) a (mem_insert_self a B')⟩,
           ⟨fun i hi => g i (mem_insert_of_mem hi),
            mem_pi.mpr fun i hi => (mem_pi.mp hg) i (mem_insert_of_mem hi)⟩)
        invFun := fun ⟨⟨T, hT⟩, ⟨g, hg⟩⟩ =>
          ⟨fun i hi => if hia : i = a then T else g i (mem_of_mem_insert_of_ne hi hia),
           mem_pi.mpr fun i hi => by
             by_cases hia : i = a
             · simp [hia, hT]
             · simp [hia, (mem_pi.mp hg) i (mem_of_mem_insert_of_ne hi hia)]⟩
        left_inv := fun ⟨g, _⟩ => by
          apply Subtype.ext; funext i hi
          by_cases hia : i = a
          · subst hia; simp
          · simp [hia]
        right_inv := fun ⟨⟨T, _⟩, ⟨g, _⟩⟩ => by
          apply Prod.ext
          · apply Subtype.ext; exact dif_pos rfl
          · apply Subtype.ext; funext i hi; exact dif_neg (fun h : i = a => ha (h ▸ hi)) }
    have hstep1 : ∑ g ∈ (insert a B').pi (fun _ => Heavy),
          ∏ i ∈ (insert a B').attach, w (g i.1 i.2) =
        ∑ t : {T // T ∈ Heavy}, ∑ g : {g // g ∈ B'.pi (fun _ => Heavy)},
          ∏ i ∈ (insert a B').attach, w ((eqv.symm (t, g)).1 i.1 i.2) := by
      rw [← sum_coe_sort ((insert a B').pi (fun _ => Heavy)),
          ← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
    rw [hstep1]
    have hfac : ∀ (t : {T // T ∈ Heavy}) (g : {g // g ∈ B'.pi (fun _ => Heavy)}),
        ∏ i ∈ (insert a B').attach, w ((eqv.symm (t, g)).1 i.1 i.2) =
        w t.1 * ∏ i ∈ B'.attach, w (g.1 i.1 i.2) := by
      intro t g
      rw [attach_insert, prod_insert (by simp [ha]),
          prod_image (fun x _ y _ h => Subtype.ext (Subtype.mk.inj h))]
      congr 1
      · simp [eqv]
      · refine prod_congr rfl fun i _ => ?_
        have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
        simp [eqv, hne]
    simp_rw [hfac, ← mul_sum, ← sum_mul]
    rw [sum_coe_sort Heavy, sum_coe_sort (B'.pi (fun _ => Heavy)) (fun g => ∏ i_1 ∈ B'.attach, w (g i_1.1 i_1.2)), ih]

lemma peierls_sum_le {n : ℕ} (hn : 200 ≤ n) {h : ℝ} (hh0 : hLo ≤ h) :
    ∑ G ∈ univ.filter (fun G : Graph n =>
        99999 * Fintype.card (Pairs n) < 100000 * edges G ∧ ¬ isGoodDeg G),
      weight 90 h G ≤
      ∑ H ∈ univ.filter (fun H : Graph n => isGoodDeg H), weight 90 h H := by
  set N := Fintype.card (Pairs n)
  set Good := univ.filter (fun H : Graph n => isGoodDeg H)
  set Bad := univ.filter (fun G : Graph n => 99999 * N < 100000 * edges G ∧ ¬ isGoodDeg G)
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  -- Every G ∈ Bad has 1 ≤ (badVerts G).card and 1000 * (badVerts G).card ≤ n
  have hbad_card : ∀ G ∈ Bad, 1 ≤ (badVerts G).card ∧ 1000 * (badVerts G).card ≤ n := by
    intro G hG
    obtain ⟨hedg, hng⟩ := (mem_filter.mp hG).2
    have hne : (badVerts G).Nonempty := by
      unfold isGoodDeg at hng; push Not at hng
      obtain ⟨i, hi⟩ := hng; exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    have hsum : (badVerts G).card * n < 100 * ∑ i ∈ badVerts G, nonDeg G i := by
      rw [mul_sum]
      have : ∑ _i ∈ badVerts G, n < ∑ i ∈ badVerts G, 100 * nonDeg G i :=
        sum_lt_sum_of_nonempty hne fun i hi => (mem_filter.mp hi).2
      simpa using this
    have htot : ∑ i ∈ badVerts G, nonDeg G i ≤ 2 * (N - edges G) :=
      (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans (sum_nonDeg G).le
    have h2N : 2 * N ≤ n * n := by
      have := two_mul_card_pairs n
      have : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le _ _)
      omega
    have hle : edges G ≤ N := by rw [edges_eq_cfgEdges]; exact card_filter_le _ _
    have hdiff : 100000 * (N - edges G) < N := by omega
    exact ⟨card_pos.mpr hne, by nlinarith⟩
  -- Group Bad by H = healGraph (badVerts G) G ∈ Good
  have hgroup : ∑ G ∈ Bad, weight 90 h G =
      ∑ H ∈ Good, ∑ G ∈ Bad.filter (fun G => healGraph (badVerts G) G = H), weight 90 h G := by
    rw [← sum_fiberwise_of_maps_to (fun G hG => mem_filter.mpr ⟨mem_univ _, healGraph_goodDeg G⟩)]
  rw [hgroup]
  refine sum_le_sum fun H hH => ?_
  have hHgood : isGoodDeg H := (mem_filter.mp hH).2
  -- Further group by B = badVerts G among Bs = {B | 1 ≤ B.card ∧ 1000 * B.card ≤ n}
  let Bs := (univ : Finset (Finset (Fin n))).filter (fun B => 1 ≤ B.card ∧ 1000 * B.card ≤ n)
  have hgroupB : ∑ G ∈ Bad.filter (fun G => healGraph (badVerts G) G = H), weight 90 h G =
      ∑ B ∈ Bs, ∑ G ∈ Bad.filter (fun G => badVerts G = B ∧ healGraph B G = H), weight 90 h G := by
    rw [← sum_fiberwise_of_maps_to (g := badVerts) (t := Bs)
      (fun G hG => mem_filter.mpr ⟨mem_univ _, hbad_card G (mem_filter.mp hG).1⟩)]
    refine sum_congr rfl fun B _ => sum_congr (by
      ext G; simp only [mem_filter]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h3, h3 ▸ h2⟩,
             fun ⟨h1, h3, h2⟩ => ⟨⟨h1, h3.symm ▸ h2⟩, h3⟩⟩) (fun _ _ => rfl)
  rw [hgroupB]
  -- Bound each fixed-B fiber
  have hfiberB : ∀ B ∈ Bs,
      ∑ G ∈ Bad.filter (fun G => badVerts G = B ∧ healGraph B G = H), weight 90 h G ≤
      weight 90 h H * Real.exp (-(0.04 : ℝ) * (n : ℝ) * (B.card : ℝ)) := by
    intro B hB
    obtain ⟨hb1, hb1000⟩ := (mem_filter.mp hB).2
    set b := B.card
    let Fib := Bad.filter (fun G => badVerts G = B ∧ healGraph B G = H)
    -- Pointwise energy comparison between G ∈ Fib and H
    let slice : Graph n → Fin n → Finset (Fin n) :=
      fun G i => (univ \ B).filter (fun j => ¬ G.Adj i j)
    have hslice_card : ∀ G ∈ Fib, ∀ i ∈ B, 9 * n ≤ 1000 * (slice G i).card := by
      intro G hG i hi
      have hBi : i ∈ badVerts G := (mem_filter.mp hG).2.1 ▸ hi
      have hnd : n < 100 * nonDeg G i := (mem_filter.mp hBi).2
      have hsub : nonDeg G i ≤ (slice G i).card + b := by
        have : (univ.filter fun j : Fin n => j ≠ i ∧ ¬ G.Adj i j) ⊆ slice G i ∪ B := by
          intro j hj
          rw [mem_filter] at hj; rw [mem_union]
          by_cases hjB : j ∈ B
          · exact Or.inr hjB
          · exact Or.inl (mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_univ _, hjB⟩, hj.2.2⟩)
        exact (card_le_card this).trans (card_union_le _ _)
      omega
    have hw_ratio : ∀ G ∈ Fib,
        weight 90 h G ≤ weight 90 h H *
          Real.exp (-(13 : ℝ) * (∑ i ∈ B, ((slice G i).card : ℝ)) + 15 * (b : ℝ) ^ 2) := by
      intro G hG
      have hGH : healGraph B G = H := (mem_filter.mp hG).2.2
      unfold weight; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hedge_diff : (edges H : ℝ) - (edges G : ℝ) ≤
          (∑ i ∈ B, ((slice G i).card : ℝ)) + (b : ℝ) ^ 2 / 2 :=
        peierls_edge_diff B G H hGH
      have htri_diff : (0.48 : ℝ) * (n : ℝ) * (∑ i ∈ B, ((slice G i).card : ℝ)) ≤
          triangles H - triangles G :=
        peierls_tri_diff hn B hb1000 G H hHgood hGH
      have htri_term : 43.2 * (∑ i ∈ B, ((slice G i).card : ℝ)) ≤
          90 / (n : ℝ) * (triangles H - triangles G) := by
        have hm := mul_le_mul_of_nonneg_left htri_diff (show (0 : ℝ) ≤ 90 / (n : ℝ) by positivity)
        have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
        have hs : 90 / (n : ℝ) * (0.48 * (n : ℝ) * ∑ i ∈ B, ((slice G i).card : ℝ)) =
            43.2 * ∑ i ∈ B, ((slice G i).card : ℝ) := by
          rw [div_mul_eq_mul_div, div_eq_iff hn0]; ring
        linarith
      have hnn : 0 ≤ (edges H : ℝ) - (edges G : ℝ) := by
        have hle : edges G ≤ edges H := by
          rw [edges_eq_cfgEdges G, edges_eq_cfgEdges H]
          refine card_le_card fun e he => mem_filter.mpr ⟨mem_univ _, ?_⟩
          have heG : G.Adj e.1.1 e.1.2 := of_decide_eq_true (mem_filter.mp he).2
          change decide (H.Adj e.1.1 e.1.2) = true
          rw [← hGH]; exact decide_eq_true ⟨ne_of_lt e.2, Or.inl heG⟩
        exact sub_nonneg.mpr (by exact_mod_cast hle)
      have hh_le : -h ≤ 30 := by unfold hLo at hh0; linarith
      have hedge_term : h * (edges G : ℝ) - h * (edges H : ℝ) ≤
          30 * (∑ i ∈ B, ((slice G i).card : ℝ)) + 15 * (b : ℝ) ^ 2 := by
        calc h * (edges G : ℝ) - h * (edges H : ℝ) = (-h) * ((edges H : ℝ) - (edges G : ℝ)) := by ring
          _ ≤ 30 * ((edges H : ℝ) - (edges G : ℝ)) := mul_le_mul_of_nonneg_right hh_le hnn
          _ ≤ 30 * ((∑ i ∈ B, ((slice G i).card : ℝ)) + (b : ℝ) ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left hedge_diff (by norm_num)
          _ = _ := by ring
      have hsnn : 0 ≤ ∑ i ∈ B, ((slice G i).card : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
      linarith
    -- Sum over G ∈ Fib by injecting into (Powerset (B ×ˢ B)) × (Π i ∈ B, heavy subsets of univ \ B)
    let Heavy : Finset (Finset (Fin n)) :=
      (univ \ B).powerset.filter (fun T => 9 * n ≤ 1000 * T.card)
    let IntSub : Finset (Finset (Fin n × Fin n)) := (B ×ˢ B).powerset
    let Code := IntSub ×ˢ B.pi (fun _ => Heavy)
    have hinj : ∃ f : Graph n → Finset (Fin n × Fin n) × ((i : Fin n) → i ∈ B → Finset (Fin n)),
        (∀ G ∈ Fib, f G ∈ Code ∧ ∀ i (hi : i ∈ B), (f G).2 i hi = slice G i) ∧
        Set.InjOn f Fib := by
      refine ⟨fun G => ((B ×ˢ B).filter (fun p => ¬ G.Adj p.1 p.2), fun i _ => slice G i), ?_, ?_⟩
      · intro G hG
        refine ⟨mem_product.mpr ⟨mem_powerset.mpr (filter_subset _ _),
          mem_pi.mpr fun i hi => mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),
            hslice_card G hG i hi⟩⟩, fun _ _ => rfl⟩
      · intro G1 hG1 G2 hG2 heq
        have hH1 : healGraph B G1 = H := (mem_filter.mp hG1).2.2
        have hH2 : healGraph B G2 = H := (mem_filter.mp hG2).2.2
        obtain ⟨h11, h12⟩ := Prod.mk.inj heq
        ext u v
        by_cases huv : u = v; · subst huv; exact iff_of_false (G1.loopless.irrefl u) (G2.loopless.irrefl u)
        by_cases huB : u ∈ B
        · by_cases hvB : v ∈ B
          · have hiff := Finset.ext_iff.mp h11 (u, v)
            rw [mem_filter, mem_filter] at hiff
            have hmem : (u, v) ∈ B ×ˢ B := mem_product.mpr ⟨huB, hvB⟩
            exact not_iff_not.mp ⟨fun h => (hiff.mp ⟨hmem, h⟩).2, fun h => (hiff.mpr ⟨hmem, h⟩).2⟩
          · have hiff := Finset.ext_iff.mp (congrFun (congrFun h12 u) huB) v
            rw [mem_filter, mem_filter] at hiff
            have hmem : v ∈ univ \ B := Finset.mem_sdiff.mpr ⟨mem_univ _, hvB⟩
            exact not_iff_not.mp ⟨fun h => (hiff.mp ⟨hmem, h⟩).2, fun h => (hiff.mpr ⟨hmem, h⟩).2⟩
        · by_cases hvB : v ∈ B
          · have hiff := Finset.ext_iff.mp (congrFun (congrFun h12 v) hvB) u
            rw [mem_filter, mem_filter] at hiff
            have hmem : u ∈ univ \ B := Finset.mem_sdiff.mpr ⟨mem_univ _, huB⟩
            rw [G1.adj_comm, G2.adj_comm]
            exact not_iff_not.mp ⟨fun h => (hiff.mp ⟨hmem, h⟩).2, fun h => (hiff.mpr ⟨hmem, h⟩).2⟩
          · have hiff : (healGraph B G1).Adj u v ↔ (healGraph B G2).Adj u v := by rw [hH1, hH2]
            dsimp [healGraph] at hiff; tauto
    obtain ⟨f, hf_mem, hf_inj⟩ := hinj
    have hheavy_sum : ∑ T ∈ Heavy, Real.exp (-(13 : ℝ) * (T.card : ℝ)) ≤
        Real.exp (-(0.06 : ℝ) * (n : ℝ)) := by
      have h1 : ∀ T ∈ Heavy, Real.exp (-(13 : ℝ) * (T.card : ℝ)) ≤
          Real.exp (-(0.063 : ℝ) * (n : ℝ)) * Real.exp (-(6 : ℝ) * (T.card : ℝ)) := by
        intro T hT
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have : (9 : ℝ) * (n : ℝ) ≤ 1000 * (T.card : ℝ) := by exact_mod_cast (mem_filter.mp hT).2
        linarith
      have h2 := sum_powerset_exp n (-(6 : ℝ))
      have he6 : Real.exp (-6) ≤ 1 / 400 := by
        have : (400 : ℝ) < Real.exp 6 := by
          calc (400 : ℝ) < (2.718 : ℝ) ^ 6 := by norm_num
            _ < (Real.exp 1) ^ 6 := pow_lt_pow_left₀ exp_one_gt (by norm_num) (by norm_num)
            _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; simp
        rw [show Real.exp (-6) = (Real.exp 6)⁻¹ by rw [← Real.exp_neg]]
        rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
      have hpow : (1 + Real.exp (-6)) ^ n ≤ Real.exp ((0.003 : ℝ) * (n : ℝ)) := by
        calc (1 + Real.exp (-6)) ^ n
            ≤ (Real.exp (Real.exp (-6))) ^ n := pow_le_pow_left₀ (by linarith [Real.exp_pos (-6)]) (by linarith [Real.add_one_le_exp (Real.exp (-6))]) n
          _ = Real.exp ((n : ℝ) * Real.exp (-6)) := by rw [← Real.exp_nat_mul]
          _ ≤ Real.exp ((0.003 : ℝ) * (n : ℝ)) := by
              apply Real.exp_le_exp.mpr; nlinarith
      calc ∑ T ∈ Heavy, Real.exp (-(13 : ℝ) * (T.card : ℝ))
          ≤ ∑ T ∈ Heavy, Real.exp (-(0.063 : ℝ) * (n : ℝ)) * Real.exp (-(6 : ℝ) * (T.card : ℝ)) :=
            sum_le_sum h1
        _ = Real.exp (-(0.063 : ℝ) * (n : ℝ)) * ∑ T ∈ Heavy, Real.exp (-(6 : ℝ) * (T.card : ℝ)) := by
            rw [← mul_sum]
        _ ≤ Real.exp (-(0.063 : ℝ) * (n : ℝ)) *
            ∑ T ∈ (univ : Finset (Fin n)).powerset, Real.exp (-(6 : ℝ) * (T.card : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
              (Real.exp_pos _).le) (Real.exp_pos _).le
            intro T hT; exact mem_powerset.mpr (subset_univ _)
        _ ≤ Real.exp (-(0.063 : ℝ) * (n : ℝ)) * Real.exp ((0.003 : ℝ) * (n : ℝ)) := by
            rw [h2]; exact mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
        _ = Real.exp (-(0.06 : ℝ) * (n : ℝ)) := by rw [← Real.exp_add]; ring_nf
    have hcode_sum : ∑ c ∈ Code,
        Real.exp (-(13 : ℝ) * (∑ i ∈ B.attach, ((c.2 i.1 i.2).card : ℝ))) ≤
        (2 : ℝ) ^ (b * b) * Real.exp (-(0.06 : ℝ) * (n : ℝ) * (b : ℝ)) := by
      rw [sum_product]
      have hpi : ∀ _s : Finset (Fin n × Fin n),
          ∑ g ∈ B.pi (fun _ => Heavy),
            Real.exp (-(13 : ℝ) * (∑ i ∈ B.attach, ((g i.1 i.2).card : ℝ))) =
          (∑ T ∈ Heavy, Real.exp (-(13 : ℝ) * (T.card : ℝ))) ^ b := fun _ => by
        simp_rw [mul_sum, Real.exp_sum]
        exact sum_pi_prod_eq B Heavy (fun T => Real.exp (-(13 : ℝ) * (T.card : ℝ)))
      dsimp only
      rw [sum_congr rfl fun s _ => hpi s, sum_const, nsmul_eq_mul]
      have hci : (IntSub.card : ℝ) = (2 : ℝ) ^ (b * b) := by
        simp [IntSub, card_powerset, card_product, b]
      rw [hci]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (∑ T ∈ Heavy, Real.exp (-(13 : ℝ) * (T.card : ℝ))) ^ b
          ≤ (Real.exp (-(0.06 : ℝ) * (n : ℝ))) ^ b :=
            pow_le_pow_left₀ (sum_nonneg fun _ _ => (Real.exp_pos _).le) hheavy_sum b
        _ = Real.exp (-(0.06 : ℝ) * (n : ℝ) * (b : ℝ)) := by
            rw [← Real.exp_nat_mul]; ring_nf
    calc ∑ G ∈ Fib, weight 90 h G
        ≤ ∑ G ∈ Fib, weight 90 h H *
            Real.exp (15 * (b : ℝ) ^ 2) *
            Real.exp (-(13 : ℝ) * (∑ i ∈ B, ((slice G i).card : ℝ))) := by
          refine sum_le_sum fun G hG => ?_
          rw [mul_assoc, ← Real.exp_add, add_comm (15 * (b : ℝ) ^ 2)]; exact hw_ratio G hG
      _ = weight 90 h H * Real.exp (15 * (b : ℝ) ^ 2) *
          ∑ G ∈ Fib, Real.exp (-(13 : ℝ) * (∑ i ∈ B.attach, (((f G).2 i.1 i.2).card : ℝ))) := by
          rw [← mul_sum]; congr 1; refine sum_congr rfl fun G hG => ?_
          congr 2
          have : ∑ i ∈ B.attach, (((f G).2 i.1 i.2).card : ℝ) =
              ∑ i ∈ B.attach, ((slice G i.1).card : ℝ) :=
            sum_congr rfl fun i _ => by rw [(hf_mem G hG).2]
          rw [this, sum_attach B (fun i => ((slice G i).card : ℝ))]
      _ ≤ weight 90 h H * Real.exp (15 * (b : ℝ) ^ 2) *
          ∑ c ∈ Code, Real.exp (-(13 : ℝ) * (∑ i ∈ B.attach, ((c.2 i.1 i.2).card : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          let gCode : Finset (Fin n × Fin n) × ((i : Fin n) → i ∈ B → Finset (Fin n)) → ℝ :=
            fun c => Real.exp (-(13 : ℝ) * (∑ i ∈ B.attach, ((c.2 i.1 i.2).card : ℝ)))
          change ∑ G ∈ Fib, gCode (f G) ≤ ∑ c ∈ Code, gCode c
          rw [← sum_image (f := gCode) (fun x hx y hy h => hf_inj hx hy h)]
          exact sum_le_sum_of_subset_of_nonneg
            (image_subset_iff.mpr fun G hG => (hf_mem G hG).1)
            (fun _ _ _ => (Real.exp_pos _).le)
      _ ≤ weight 90 h H * Real.exp (15 * (b : ℝ) ^ 2) *
          ((2 : ℝ) ^ (b * b) * Real.exp (-(0.06 : ℝ) * (n : ℝ) * (b : ℝ))) :=
          mul_le_mul_of_nonneg_left hcode_sum (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ ≤ weight 90 h H * Real.exp (-(0.04 : ℝ) * (n : ℝ) * (b : ℝ)) := by
          have h2pow : (2 : ℝ) ^ (b * b) ≤ Real.exp ((b : ℝ) ^ 2) := by
            exact (exp_nat_gt_pow2 (b * b)).trans_eq (by push_cast; ring_nf)
          calc weight 90 h H * Real.exp (15 * (b : ℝ) ^ 2) *
                ((2 : ℝ) ^ (b * b) * Real.exp (-(0.06 : ℝ) * (n : ℝ) * (b : ℝ)))
              ≤ weight 90 h H * (Real.exp (15 * (b : ℝ) ^ 2) *
                (Real.exp ((b : ℝ) ^ 2) * Real.exp (-(0.06 : ℝ) * (n : ℝ) * (b : ℝ)))) := by
                rw [mul_assoc]; refine mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right h2pow (Real.exp_pos _).le)
                    (Real.exp_pos _).le) (Real.exp_pos _).le
            _ = weight 90 h H * Real.exp (16 * (b : ℝ) ^ 2 - 0.06 * (n : ℝ) * (b : ℝ)) := by
                rw [← Real.exp_add, ← Real.exp_add]; ring_nf
            _ ≤ weight 90 h H * Real.exp (-(0.04 : ℝ) * (n : ℝ) * (b : ℝ)) := by
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
                have hbr : (1000 : ℝ) * (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hb1000
                have hbnn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
                nlinarith
  -- Sum over B ∈ Bs: ∑ B ∈ Bs, exp (-0.04 * n * B.card) ≤ (1 + exp (-0.04 * n))^n - 1 ≤ 1
  have hsumBs : ∑ B ∈ Bs, Real.exp (-(0.04 : ℝ) * (n : ℝ) * (B.card : ℝ)) ≤ 1 := by
    have hne0 : ∅ ∉ Bs := by simp [Bs]
    have hsub : insert (∅ : Finset (Fin n)) Bs ⊆ (univ : Finset (Fin n)).powerset :=
      fun B _ => mem_powerset.mpr (subset_univ _)
    have htot : 1 + ∑ B ∈ Bs, Real.exp (-(0.04 : ℝ) * (n : ℝ) * (B.card : ℝ)) ≤
        (1 + Real.exp (-(0.04 : ℝ) * (n : ℝ))) ^ n := by
      have hbin := sum_powerset_exp n (-(0.04 : ℝ) * (n : ℝ))
      rw [← hbin]
      have hins : ∑ B ∈ insert (∅ : Finset (Fin n)) Bs,
          Real.exp (-(0.04 : ℝ) * (n : ℝ) * (B.card : ℝ)) =
          1 + ∑ B ∈ Bs, Real.exp (-(0.04 : ℝ) * (n : ℝ) * (B.card : ℝ)) := by
        rw [sum_insert hne0]; simp
      rw [← hins]
      exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
    -- n * exp (-0.04 * n) ≤ log 2 for n ≥ 200
    have hprod : (n : ℝ) * Real.exp (-(0.04 : ℝ) * (n : ℝ)) ≤ 1 / 2 := by
      -- exp (0.04 * n) ≥ (0.04 * n)^2 / 2, and (0.04)^2 / 2 * n = 0.0008 * n, wait for n=200: 0.16;
      -- use (0.04 * n)^3 / 6: (0.04)^3 / 6 * n^2 = 1.066e-5 * 40000 = 0.426;
      -- use (0.04 * n)^4 / 24: (0.04)^4 / 24 * n^3 = (2.56e-6 / 24) * 8e6 * (n/200)^3 >= 0.853 * n >= 2 * n!
      set y : ℝ := (0.04 : ℝ) * (n : ℝ)
      have hnr : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hy8 : 8 ≤ y := by dsimp [y]; linarith
      have hypos : 0 < y := by linarith
      have hpow7 : y ^ 7 / 5040 ≤ Real.exp y := by
        have h1 : y ^ 7 / (Nat.factorial 7 : ℝ) ≤
            ∑ k ∈ range 8, y ^ k / (Nat.factorial k : ℝ) :=
          single_le_sum (f := fun k : ℕ => y ^ k / (Nat.factorial k : ℝ)) (fun k _ => by positivity) (mem_range.mpr (show 7 < 8 by norm_num))
        have h2 := Real.sum_le_exp_of_nonneg hypos.le 8
        have hfac7 : (Nat.factorial 7 : ℝ) = 5040 := by norm_num [Nat.factorial]
        rw [hfac7] at h1
        exact h1.trans h2
      have h2n : 2 * (n : ℝ) ≤ Real.exp y := by
        have hy6 : (8 : ℝ) ^ 6 ≤ y ^ 6 := pow_le_pow_left₀ (by norm_num) hy8 6
        have hn_eq : (n : ℝ) = 25 * y := by dsimp [y]; ring
        have : 2 * (n : ℝ) ≤ y ^ 7 / 5040 := by
          rw [hn_eq, show y ^ 7 = y ^ 6 * y by ring]
          nlinarith
        linarith
      rw [show -(0.04 : ℝ) * (n : ℝ) = -y by dsimp [y]; ring, Real.exp_neg]
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
    have hpow_le : (1 + Real.exp (-(0.04 : ℝ) * (n : ℝ))) ^ n ≤ 2 := by
      calc (1 + Real.exp (-(0.04 : ℝ) * (n : ℝ))) ^ n
          ≤ (Real.exp (Real.exp (-(0.04 : ℝ) * (n : ℝ)))) ^ n := pow_le_pow_left₀ (by linarith [Real.exp_pos (-(0.04 : ℝ) * (n : ℝ))]) (by linarith [Real.add_one_le_exp (Real.exp (-(0.04 : ℝ) * (n : ℝ)))]) n
        _ = Real.exp ((n : ℝ) * Real.exp (-(0.04 : ℝ) * (n : ℝ))) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hprod
        _ ≤ 2 := by
            have : (1 / 2 : ℝ) ≤ Real.log 2 := by
              rw [Real.le_log_iff_exp_le (by norm_num)]
              have hlt : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
              have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
              nlinarith [Real.exp_pos (1 / 2)]
            calc Real.exp (1 / 2) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr this
              _ = 2 := Real.exp_log (by norm_num)
    linarith
  calc ∑ B ∈ Bs, ∑ G ∈ Bad.filter (fun G => badVerts G = B ∧ healGraph B G = H), weight 90 h G
      ≤ ∑ B ∈ Bs, weight 90 h H * Real.exp (-(0.04 : ℝ) * (n : ℝ) * (B.card : ℝ)) :=
        sum_le_sum hfiberB
    _ = weight 90 h H * ∑ B ∈ Bs, Real.exp (-(0.04 : ℝ) * (n : ℝ) * (B.card : ℝ)) := by
        rw [← mul_sum]
    _ ≤ weight 90 h H * 1 := mul_le_mul_of_nonneg_left hsumBs (Real.exp_pos _).le
    _ = weight 90 h H := mul_one _

/-! ### Part C: Supermartingale and 1D sub-Gaussian bound on `isGoodDeg` graphs -/

lemma finset_cs {α : Type*} (s : Finset α) (p a b : α → ℝ)
    (hp : ∀ x ∈ s, 0 ≤ p x) :
    ∑ x ∈ s, p x * (a x * b x) ≤
      Real.sqrt (∑ x ∈ s, p x * a x ^ 2) * Real.sqrt (∑ x ∈ s, p x * b x ^ 2) := by
  have h1 : ∀ x ∈ s, p x * (a x * b x) =
      (Real.sqrt (p x) * a x) * (Real.sqrt (p x) * b x) := by
    intro x hx
    calc p x * (a x * b x) = (Real.sqrt (p x) * Real.sqrt (p x)) * (a x * b x) := by
          rw [Real.mul_self_sqrt (hp x hx)]
      _ = _ := by ring
  have h2 : ∀ (f : α → ℝ), ∑ x ∈ s, (Real.sqrt (p x) * f x) ^ 2 = ∑ x ∈ s, p x * f x ^ 2 := by
    intro f; refine sum_congr rfl fun x hx => by rw [mul_pow, Real.sq_sqrt (hp x hx)]
  have hsq := sum_mul_sq_le_sq_mul_sq s (fun x => Real.sqrt (p x) * a x)
    (fun x => Real.sqrt (p x) * b x)
  rw [h2 a, h2 b, ← sum_congr rfl h1] at hsq
  by_cases hneg : ∑ x ∈ s, p x * (a x * b x) ≤ 0
  · exact le_trans hneg (by positivity)
  · push Not at hneg
    rw [← Real.sqrt_sq hneg.le, ← Real.sqrt_mul (sum_nonneg fun x hx => mul_nonneg (hp x hx) (sq_nonneg _))]
    exact Real.sqrt_le_sqrt hsq

lemma exp_cs2 {α : Type*} (s : Finset α) (p f g : α → ℝ) (hp : ∀ x ∈ s, 0 ≤ p x) :
    ∑ x ∈ s, p x * Real.exp (f x + g x) ≤
      Real.sqrt (∑ x ∈ s, p x * Real.exp (2 * f x)) *
      Real.sqrt (∑ x ∈ s, p x * Real.exp (2 * g x)) := by
  simp_rw [Real.exp_add]
  refine (finset_cs s p (fun x => Real.exp (f x)) (fun x => Real.exp (g x)) hp).trans ?_
  have hsq : ∀ (r : α → ℝ) (x : α), (Real.exp (r x)) ^ 2 = Real.exp (2 * r x) := fun r x => by
    rw [← Real.exp_nat_mul]; push_cast; rfl
  simp_rw [hsq]; exact le_rfl

lemma exp_cs4_le {α : Type*} (s : Finset α) (p f1 f2 f3 f4 : α → ℝ)
    (hp : ∀ x ∈ s, 0 ≤ p x) {B : ℝ} (hB : 0 ≤ B)
    (h1 : ∑ x ∈ s, p x * Real.exp (4 * f1 x) ≤ B)
    (h2 : ∑ x ∈ s, p x * Real.exp (4 * f2 x) ≤ B)
    (h3 : ∑ x ∈ s, p x * Real.exp (4 * f3 x) ≤ B)
    (h4 : ∑ x ∈ s, p x * Real.exp (4 * f4 x) ≤ B) :
    ∑ x ∈ s, p x * Real.exp (f1 x + f2 x + f3 x + f4 x) ≤ B := by
  have heq : ∀ x, f1 x + f2 x + f3 x + f4 x = (f1 x + f2 x) + (f3 x + f4 x) := fun _ => by ring
  simp_rw [heq]
  have ha : ∑ x ∈ s, p x * Real.exp (2 * (f1 x + f2 x)) ≤ B := by
    simp_rw [mul_add]
    calc _ ≤ Real.sqrt (∑ x ∈ s, p x * Real.exp (2 * (2 * f1 x))) *
             Real.sqrt (∑ x ∈ s, p x * Real.exp (2 * (2 * f2 x))) :=
          exp_cs2 s p _ _ hp
      _ ≤ Real.sqrt B * Real.sqrt B := by
          simp_rw [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num]
          exact mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = B := Real.mul_self_sqrt hB
  have hb : ∑ x ∈ s, p x * Real.exp (2 * (f3 x + f4 x)) ≤ B := by
    simp_rw [mul_add]
    calc _ ≤ Real.sqrt (∑ x ∈ s, p x * Real.exp (2 * (2 * f3 x))) *
             Real.sqrt (∑ x ∈ s, p x * Real.exp (2 * (2 * f4 x))) :=
          exp_cs2 s p _ _ hp
      _ ≤ Real.sqrt B * Real.sqrt B := by
          simp_rw [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num]
          exact mul_le_mul (Real.sqrt_le_sqrt h3) (Real.sqrt_le_sqrt h4)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = B := Real.mul_self_sqrt hB
  calc _ ≤ Real.sqrt (∑ x ∈ s, p x * Real.exp (2 * (f1 x + f2 x))) *
           Real.sqrt (∑ x ∈ s, p x * Real.exp (2 * (f3 x + f4 x))) :=
        exp_cs2 s p _ _ hp
    _ ≤ Real.sqrt B * Real.sqrt B :=
        mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = B := Real.mul_self_sqrt hB

def zEdge (q : ℝ) (b : Bool) : ℝ := indBool b - q

lemma abs_zEdge_le_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b : Bool) :
    |zEdge q b| ≤ 1 := by
  cases b <;> simp [zEdge, indBool, abs_le] <;> constructor <;> linarith

lemma ber_mgf_le {q c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : |c| ≤ 1) (t : ℝ) :
    q * Real.exp (t * (c * zEdge q true)) + (1 - q) * Real.exp (t * (c * zEdge q false)) ≤
      Real.exp (t ^ 2 / 2) := by
  have hlin : ∀ y : ℝ, |y| ≤ 1 →
      Real.exp (t * y) ≤ ((1 + y) / 2) * Real.exp t + ((1 - y) / 2) * Real.exp (-t) := by
    intro y hy
    rw [abs_le] at hy
    have hcomb : ((1 - y) / 2) • (-1 : ℝ) + ((1 + y) / 2) • (1 : ℝ) = y := by
      simp [smul_eq_mul]; ring
    have hcvx := convexOn_exp.2 (Set.mem_univ (-t)) (Set.mem_univ t)
      (show 0 ≤ (1 - y) / 2 by linarith) (show 0 ≤ (1 + y) / 2 by linarith) (by ring)
    simp only [smul_eq_mul] at hcvx
    have harg : (1 - y) / 2 * -t + (1 + y) / 2 * t = t * y := by ring
    rw [harg] at hcvx; linarith
  have hy1 : |c * zEdge q true| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ hc (abs_nonneg _) (abs_zEdge_le_one hq0 hq1 true)
  have hy0 : |c * zEdge q false| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ hc (abs_nonneg _) (abs_zEdge_le_one hq0 hq1 false)
  have h1 := mul_le_mul_of_nonneg_left (hlin _ hy1) hq0
  have h0 := mul_le_mul_of_nonneg_left (hlin _ hy0) (sub_nonneg.mpr hq1)
  have hmean : q * (c * zEdge q true) + (1 - q) * (c * zEdge q false) = 0 := by
    simp [zEdge, indBool]; ring
  have hcomb2 : q * ((1 + c * zEdge q true) / 2 * Real.exp t + (1 - c * zEdge q true) / 2 * Real.exp (-t)) +
      (1 - q) * ((1 + c * zEdge q false) / 2 * Real.exp t + (1 - c * zEdge q false) / 2 * Real.exp (-t)) =
      (Real.exp t + Real.exp (-t)) / 2 := by
    linear_combination ((Real.exp t - Real.exp (-t)) / 2) * hmean
  calc q * Real.exp (t * (c * zEdge q true)) + (1 - q) * Real.exp (t * (c * zEdge q false))
      ≤ (Real.exp t + Real.exp (-t)) / 2 := (add_le_add h1 h0).trans_eq hcomb2
    _ ≤ Real.exp (t ^ 2 / 2) := by
        let ch : ℝ → ℝ := fun z => (Real.exp z + Real.exp (-z)) / 2
        let sh : ℝ → ℝ := fun z => (Real.exp z - Real.exp (-z)) / 2
        have hch_pos : ∀ z : ℝ, 0 < ch z := fun z => by
          dsimp [ch]; linarith [Real.exp_pos z, Real.exp_pos (-z)]
        have hd_ch : ∀ z : ℝ, HasDerivAt ch (sh z) z := fun z => by
          have hn := (Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_id z).neg
          exact ((Real.hasDerivAt_exp z).add hn).div_const 2 |>.congr_deriv (by dsimp [sh]; ring)
        have hd_sh : ∀ z : ℝ, HasDerivAt sh (ch z) z := fun z => by
          have hn := (Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_id z).neg
          exact ((Real.hasDerivAt_exp z).sub hn).div_const 2 |>.congr_deriv (by dsimp [ch]; ring)
        have hsh_le : ∀ r : ℝ, 0 ≤ r → sh r ≤ r * ch r := fun r hr => by
          have hd : ∀ x : ℝ, HasDerivAt (fun z => z * ch z - sh z) (x * sh x) x := fun x =>
            (((hasDerivAt_id x).mul (hd_ch x)).sub (hd_sh x)).congr_deriv (by dsimp only [id]; ring)
          have hm : MonotoneOn (fun z => z * ch z - sh z) (Set.Ici 0) :=
            monotoneOn_of_deriv_nonneg (convex_Ici 0)
              (fun x _ => (hd x).continuousAt.continuousWithinAt)
              (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
              (fun x hx => by
                have hx0 : 0 < x := by simpa [interior_Ici] using hx
                rw [(hd x).deriv]
                refine mul_nonneg hx0.le ?_
                dsimp [sh]; linarith [Real.exp_le_exp.mpr (show -x ≤ x by linarith)])
          have h0 := hm (Set.mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0)) (Set.mem_Ici.mpr hr) hr
          have hz : (0 : ℝ) * ch 0 - sh 0 = 0 := by simp [ch, sh]
          dsimp only at h0; rw [hz] at h0; linarith
        suffices hnn : ∀ s : ℝ, 0 ≤ s → ch s ≤ Real.exp (s ^ 2 / 2) by
          rcases le_total 0 t with ht | ht
          · exact hnn t ht
          · change ch t ≤ Real.exp (t ^ 2 / 2)
            have hsym : ch t = ch (-t) := by dsimp [ch]; rw [neg_neg, add_comm]
            rw [hsym, show t ^ 2 / 2 = (-t) ^ 2 / 2 by ring]
            exact hnn (-t) (by linarith)
        intro s hs
        have hd2 : ∀ x : ℝ, HasDerivAt (fun z => z ^ 2 / 2 - Real.log (ch z))
            (x - sh x / ch x) x := fun x => by
          have h1 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) x x :=
            (((hasDerivAt_id x).pow 2).div_const 2).congr_deriv (by dsimp only [id]; ring)
          have h2 := (Real.hasDerivAt_log (hch_pos x).ne').comp x (hd_ch x)
          exact (h1.sub h2).congr_deriv (by ring)
        have hm2 : MonotoneOn (fun z => z ^ 2 / 2 - Real.log (ch z)) (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (fun x _ => (hd2 x).continuousAt.continuousWithinAt)
            (fun x _ => (hd2 x).differentiableAt.differentiableWithinAt)
            (fun x hx => by
              have hx0 : 0 < x := by simpa [interior_Ici] using hx
              rw [(hd2 x).deriv, sub_nonneg, div_le_iff₀ (hch_pos x)]
              exact hsh_le x hx0.le)
        have h0 := hm2 (Set.mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0)) (Set.mem_Ici.mpr hs) hs
        have hz : (0 : ℝ) ^ 2 / 2 - Real.log (ch 0) = 0 := by simp [ch]
        dsimp only at h0; rw [hz] at h0
        exact (Real.log_le_iff_le_exp (hch_pos s)).mp (by linarith)

lemma exp_sq_eq_gauss_integral {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    Real.exp (s ^ 2 / (4 * (n : ℝ))) =
      (Real.sqrt Real.pi)⁻¹ *
        ∫ t : ℝ, Real.exp (-(t ^ 2) + (s / Real.sqrt (n : ℝ)) * t) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set a : ℝ := s / Real.sqrt (n : ℝ)
  have hsq : a ^ 2 / 4 = s ^ 2 / (4 * (n : ℝ)) := by
    dsimp [a]; rw [div_pow, Real.sq_sqrt hnpos.le]; ring
  have hcomp : ∀ t : ℝ, Real.exp (-(t ^ 2) + a * t) =
      Real.exp (a ^ 2 / 4) * Real.exp (-((t - a / 2) ^ 2)) := fun t => by
    rw [← Real.exp_add]; congr 1; ring
  simp_rw [hcomp, MeasureTheory.integral_const_mul]
  have hint : ∫ t : ℝ, Real.exp (-((t - a / 2) ^ 2)) = Real.sqrt Real.pi := by
    rw [MeasureTheory.integral_sub_right_eq_self (fun t : ℝ => Real.exp (-(t ^ 2))) (a / 2)]
    simpa using integral_gaussian (1 : ℝ)
  rw [hint, hsq]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

lemma subgauss_slice_le_two {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card ι ≤ n) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (c : ι → ℝ) (hc : ∀ e, |c e| ≤ 1) :
    ∑ y : ι → Bool, (∏ e : ι, if y e then q else 1 - q) *
      Real.exp ((∑ e : ι, c e * zEdge q (y e)) ^ 2 / (4 * (n : ℝ))) ≤ 2 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
  let p : (ι → Bool) → ℝ := fun y => ∏ e : ι, if y e then q else 1 - q
  let S : (ι → Bool) → ℝ := fun y => ∑ e : ι, c e * zEdge q (y e)
  have hp : ∀ y, 0 ≤ p y := fun y => prod_nonneg fun e _ => by cases y e <;> simp <;> linarith
  have hint_each : ∀ y : ι → Bool,
      Integrable (fun t : ℝ => p y * Real.exp (-(t ^ 2) + (S y / Real.sqrt (n : ℝ)) * t)) := by
    intro y
    set a := S y / Real.sqrt (n : ℝ)
    have heq : (fun t : ℝ => p y * Real.exp (-(t ^ 2) + a * t)) =
        fun t : ℝ => (p y * Real.exp (a ^ 2 / 4)) * Real.exp (-(1 : ℝ) * (t - a / 2) ^ 2) := by
      ext t; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [heq]
    exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).comp_sub_right (a / 2)).const_mul _
  have hlhs : ∑ y : ι → Bool, p y * Real.exp (S y ^ 2 / (4 * (n : ℝ))) =
      (Real.sqrt Real.pi)⁻¹ *
        ∫ t : ℝ, Real.exp (-(t ^ 2)) *
          (∑ y : ι → Bool, p y * Real.exp ((t / Real.sqrt (n : ℝ)) * S y)) := by
    simp_rw [exp_sq_eq_gauss_integral hn]
    have : ∀ y : ι → Bool,
        p y * ((Real.sqrt Real.pi)⁻¹ * ∫ t : ℝ, Real.exp (-(t ^ 2) + (S y / Real.sqrt (n : ℝ)) * t)) =
        (Real.sqrt Real.pi)⁻¹ * ∫ t : ℝ, p y * Real.exp (-(t ^ 2) + (S y / Real.sqrt (n : ℝ)) * t) := by
      intro y; rw [MeasureTheory.integral_const_mul]; ring
    simp_rw [this, ← mul_sum, ← MeasureTheory.integral_finsetSum univ (fun y _ => hint_each y)]
    congr 1; apply MeasureTheory.integral_congr_ae; filter_upwards with t
    rw [mul_sum]; refine sum_congr rfl fun y _ => ?_
    rw [← mul_assoc, mul_comm (Real.exp _) (p y), mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hlhs]
  have hmgf : ∀ t : ℝ,
      ∑ y : ι → Bool, p y * Real.exp ((t / Real.sqrt (n : ℝ)) * S y) ≤
        Real.exp (t ^ 2 / 2) := by
    intro t
    set lam := t / Real.sqrt (n : ℝ)
    have hfac : ∀ y : ι → Bool, p y * Real.exp (lam * S y) =
        ∏ e : ι, (if y e then q else 1 - q) * Real.exp (lam * (c e * zEdge q (y e))) := by
      intro y; dsimp [p, S]; rw [mul_sum, Real.exp_sum, prod_mul_distrib]
    simp_rw [hfac]
    rw [sum_berWeight_prod q (fun e b => Real.exp (lam * (c e * zEdge q b)))]
    calc ∏ e : ι, (q * Real.exp (lam * (c e * zEdge q true)) +
            (1 - q) * Real.exp (lam * (c e * zEdge q false)))
        ≤ ∏ _e : ι, Real.exp (lam ^ 2 / 2) :=
          prod_le_prod (fun e _ => by
            have := hc e; positivity) (fun e _ => ber_mgf_le hq0 hq1 (hc e) lam)
      _ = Real.exp ((Fintype.card ι : ℝ) * (lam ^ 2 / 2)) := by
          rw [prod_const, card_univ, ← Real.exp_nat_mul]
      _ ≤ Real.exp ((n : ℝ) * (lam ^ 2 / 2)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity))
      _ = Real.exp (t ^ 2 / 2) := by
          congr 1; dsimp [lam]; rw [div_pow, Real.sq_sqrt hnpos.le]; have : (n : ℝ) ≠ 0 := hnpos.ne'; field_simp
  have hint_rhs : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hint_lhs : Integrable (fun t : ℝ => Real.exp (-(t ^ 2)) *
      ∑ y : ι → Bool, p y * Real.exp (t / Real.sqrt (n : ℝ) * S y)) := by
    have : (fun t : ℝ => Real.exp (-(t ^ 2)) *
        ∑ y : ι → Bool, p y * Real.exp (t / Real.sqrt (n : ℝ) * S y)) =
        fun t : ℝ => ∑ y : ι → Bool, p y * Real.exp (-(t ^ 2) + S y / Real.sqrt (n : ℝ) * t) := by
      ext t; rw [mul_sum]; refine sum_congr rfl fun y _ => ?_
      rw [← mul_assoc, mul_comm (Real.exp _) (p y), mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [this]; exact integrable_finsetSum univ fun y _ => hint_each y
  have hint_le : ∫ t : ℝ, Real.exp (-(t ^ 2)) *
      (∑ y : ι → Bool, p y * Real.exp (t / Real.sqrt (n : ℝ) * S y)) ≤
      ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    refine MeasureTheory.integral_mono hint_lhs hint_rhs fun t => ?_
    calc Real.exp (-(t ^ 2)) * ∑ y : ι → Bool, p y * Real.exp (t / Real.sqrt (n : ℝ) * S y)
        ≤ Real.exp (-(t ^ 2)) * Real.exp (t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (hmgf t) (Real.exp_pos _).le
      _ = Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  have hval : (Real.sqrt Real.pi)⁻¹ * ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2) = Real.sqrt 2 := by
    rw [integral_gaussian (1 / 2 : ℝ), show Real.pi / (1 / 2 : ℝ) = Real.pi * 2 by ring,
      Real.sqrt_mul Real.pi_pos.le, ← mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne', one_mul]
  calc _ ≤ (Real.sqrt Real.pi)⁻¹ * ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = Real.sqrt 2 := hval
    _ ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)

/- Split a sum over `U → Bool` along a subset `A ⊆ U` -/
lemma sum_split_finset {α : Type*} [DecidableEq α] (U A : Finset α) (hAU : A ⊆ U)
    (q : ℝ) (F : (α → Bool) → ℝ)
    (hF : ∀ x1 x2 : α → Bool, (∀ e ∈ U, x1 e = x2 e) → F x1 = F x2) :
    ∑ x : U → Bool, (∏ e : ↥U, if x e then q else 1 - q) *
      F (fun e => if h : e ∈ U then x ⟨e, h⟩ else false) =
    ∑ xR : ↥(U \ A) → Bool, (∏ e : ↥(U \ A), if xR e then q else 1 - q) *
      (∑ xA : A → Bool, (∏ e : ↥A, if xA e then q else 1 - q) *
        F (fun e => if hA : e ∈ A then xA ⟨e, hA⟩
                    else if hR : e ∈ U \ A then xR ⟨e, hR⟩ else false)) := by
  let eqv : (↥U → Bool) ≃ ((↥(U \ A) → Bool) × (↥A → Bool)) :=
    { toFun := fun x =>
        (fun e => x ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩, fun e => x ⟨e.1, hAU e.2⟩)
      invFun := fun ⟨xR, xA⟩ e =>
        if hA : e.1 ∈ A then xA ⟨e.1, hA⟩ else xR ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, hA⟩⟩
      left_inv := fun x => by ext e; by_cases hA : e.1 ∈ A <;> simp [hA]
      right_inv := fun ⟨xR, xA⟩ => by
        ext e
        · have hA : e.1 ∉ A := (Finset.mem_sdiff.mp e.2).2; simp [hA]
        · simp [e.2] }
  rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun xR => ?_
  rw [mul_sum]
  refine Fintype.sum_congr _ _ fun xA => ?_
  rw [← mul_assoc]
  congr 1
  · -- Product splits across U \ A and A
    let pf : α → ℝ := fun e =>
      if hA : e ∈ A then (if xA ⟨e, hA⟩ then q else 1 - q)
      else if hR : e ∈ U \ A then (if xR ⟨e, hR⟩ then q else 1 - q) else 1
    have hprod : (∏ e : ↥U, if eqv.symm (xR, xA) e then q else 1 - q) = ∏ e ∈ U, pf e := by
      rw [← prod_attach U]
      refine prod_congr rfl fun e _ => ?_
      dsimp [pf]
      by_cases hA : e.1 ∈ A
      · simp [eqv, hA]
      · have hR : e.1 ∈ U \ A := Finset.mem_sdiff.mpr ⟨e.2, hA⟩
        simp [eqv, hA, hR]
    have hUeq : U = U \ A ∪ A := (sdiff_union_of_subset hAU).symm
    rw [hprod]
    have hpu : ∏ e ∈ U, pf e = (∏ e ∈ U \ A, pf e) * (∏ e ∈ A, pf e) := by
      conv_lhs => rw [hUeq]
      exact prod_union disjoint_sdiff_self_left
    rw [hpu]
    congr 1
    · rw [← prod_attach (U \ A)]
      refine prod_congr rfl fun e _ => ?_
      have hA : e.1 ∉ A := (Finset.mem_sdiff.mp e.2).2
      dsimp [pf]; rw [dif_neg hA, dif_pos e.2]
    · rw [← prod_attach A]
      refine prod_congr rfl fun e _ => by dsimp [pf]; rw [dif_pos e.2]
  · apply hF; intro e he
    by_cases hA : e ∈ A
    · simp [eqv, he, hA]
    · have hR : e ∈ U \ A := Finset.mem_sdiff.mpr ⟨he, hA⟩
      simp [eqv, he, hA, hR]

/- Bound product of exp(S_r^2 / (4n)) over pairwise disjoint slices inside U -/
lemma disjoint_slices_le {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {ρ : Type*} [DecidableEq ρ] (R : Finset ρ) (U : Finset (Pairs n))
    (S : ρ → Finset (Pairs n)) (c : ρ → Pairs n → ℝ)
    (hSU : ∀ r ∈ R, S r ⊆ U)
    (hdisj : ∀ r1 ∈ R, ∀ r2 ∈ R, r1 ≠ r2 → Disjoint (S r1) (S r2))
    (hcard : ∀ r ∈ R, (S r).card ≤ n)
    (hc : ∀ r ∈ R, ∀ e ∈ S r, |c r e| ≤ 1) :
    ∑ x : U → Bool, (∏ e : ↥U, if x e then q else 1 - q) *
      Real.exp (∑ r ∈ R,
        (∑ e ∈ S r, c r e * zEdge q (if h : e ∈ U then x ⟨e, h⟩ else false)) ^ 2 /
          (4 * (n : ℝ))) ≤ (2 : ℝ) ^ R.card := by
  induction R using Finset.induction_on generalizing U with
  | empty =>
    simp only [sum_empty, Real.exp_zero, mul_one, card_empty, pow_zero]
    have := sum_berWeight_prod (ι := ↥U) q (fun _ _ => 1)
    simp only [mul_one, add_sub_cancel, prod_const_one] at this
    exact this.le
  | @insert r₀ R' hr₀ ih =>
    have hr₀_mem : r₀ ∈ insert r₀ R' := mem_insert_self r₀ R'
    have hSr₀ : S r₀ ⊆ U := hSU r₀ hr₀_mem
    have hsplit := sum_split_finset U (S r₀) hSr₀ q
      (fun g => Real.exp (∑ r ∈ insert r₀ R',
        (∑ e ∈ S r, c r e * zEdge q (g e)) ^ 2 / (4 * (n : ℝ))))
      (fun g1 g2 hg => by
        congr 1; refine sum_congr rfl fun r hr => ?_
        congr 2; refine sum_congr rfl fun e he => by rw [hg e (hSU r hr he)])
    rw [hsplit]
    have hinner : ∀ xR : ↥(U \ S r₀) → Bool,
        ∑ xA : ↥(S r₀) → Bool, (∏ e : ↥(S r₀), if xA e then q else 1 - q) *
          Real.exp (∑ r ∈ insert r₀ R',
            (∑ e ∈ S r, c r e * zEdge q
              (if hA : e ∈ S r₀ then xA ⟨e, hA⟩
               else if hR : e ∈ U \ S r₀ then xR ⟨e, hR⟩ else false)) ^ 2 / (4 * (n : ℝ))) ≤
        2 * Real.exp (∑ r ∈ R',
          (∑ e ∈ S r, c r e * zEdge q
            (if hR : e ∈ U \ S r₀ then xR ⟨e, hR⟩ else false)) ^ 2 / (4 * (n : ℝ))) := by
      intro xR
      have hsep : ∀ xA : ↥(S r₀) → Bool,
          Real.exp (∑ r ∈ insert r₀ R',
            (∑ e ∈ S r, c r e * zEdge q
              (if hA : e ∈ S r₀ then xA ⟨e, hA⟩
               else if hR : e ∈ U \ S r₀ then xR ⟨e, hR⟩ else false)) ^ 2 / (4 * (n : ℝ))) =
          Real.exp ((∑ e : ↥(S r₀), c r₀ e.1 * zEdge q (xA e)) ^ 2 / (4 * (n : ℝ))) *
          Real.exp (∑ r ∈ R',
            (∑ e ∈ S r, c r e * zEdge q
              (if hR : e ∈ U \ S r₀ then xR ⟨e, hR⟩ else false)) ^ 2 / (4 * (n : ℝ))) := by
        intro xA
        rw [sum_insert hr₀, Real.exp_add]
        congr 2
        · congr 2; rw [← sum_attach (S r₀)]
          refine sum_congr rfl fun e _ => by simp [e.2]
        · refine sum_congr rfl fun r hr => ?_
          congr 2; refine sum_congr rfl fun e he => ?_
          have hnot : e ∉ S r₀ :=
            disjoint_left.mp (hdisj r (mem_insert_of_mem hr) r₀ hr₀_mem (fun h => hr₀ (h ▸ hr))) he
          simp [hnot]
      simp_rw [hsep, ← mul_assoc]; rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hcr0 : Fintype.card ↥(S r₀) ≤ n := by rw [Fintype.card_coe]; exact hcard r₀ hr₀_mem
      exact subgauss_slice_le_two hn hcr0 hq0 hq1
        (fun e => c r₀ e.1) (fun e => hc r₀ hr₀_mem e.1 e.2)
    have hstep : ∑ xR : ↥(U \ S r₀) → Bool, (∏ e : ↥(U \ S r₀), if xR e then q else 1 - q) *
        (2 * Real.exp (∑ r ∈ R',
          (∑ e ∈ S r, c r e * zEdge q
            (if hR : e ∈ U \ S r₀ then xR ⟨e, hR⟩ else false)) ^ 2 / (4 * (n : ℝ)))) ≤
        2 * (2 : ℝ) ^ R'.card := by
      have : ∀ xR : ↥(U \ S r₀) → Bool,
          (∏ e : ↥(U \ S r₀), if xR e then q else 1 - q) *
          (2 * Real.exp (∑ r ∈ R',
            (∑ e ∈ S r, c r e * zEdge q
              (if hR : e ∈ U \ S r₀ then xR ⟨e, hR⟩ else false)) ^ 2 / (4 * (n : ℝ)))) =
          2 * ((∏ e : ↥(U \ S r₀), if xR e then q else 1 - q) *
            Real.exp (∑ r ∈ R',
              (∑ e ∈ S r, c r e * zEdge q
                (if hR : e ∈ U \ S r₀ then xR ⟨e, hR⟩ else false)) ^ 2 / (4 * (n : ℝ)))) :=
        fun _ => by ring
      simp_rw [this, ← mul_sum]
      refine mul_le_mul_of_nonneg_left (ih (U \ S r₀) ?_ ?_ ?_ ?_) (by norm_num)
      · intro r hr e he
        exact Finset.mem_sdiff.mpr ⟨hSU r (mem_insert_of_mem hr) he,
          disjoint_left.mp (hdisj r (mem_insert_of_mem hr) r₀ hr₀_mem (fun h => hr₀ (h ▸ hr))) he⟩
      · intro r1 h1 r2 h2 hne
        exact hdisj r1 (mem_insert_of_mem h1) r2 (mem_insert_of_mem h2) hne
      · intro r hr; exact hcard r (mem_insert_of_mem hr)
      · intro r hr; exact hc r (mem_insert_of_mem hr)
    calc _ ≤ ∑ xR : ↥(U \ S r₀) → Bool, (∏ e : ↥(U \ S r₀), if xR e then q else 1 - q) *
            (2 * Real.exp (∑ r ∈ R',
              (∑ e ∈ S r, c r e * zEdge q
                (if hR : e ∈ U \ S r₀ then xR ⟨e, hR⟩ else false)) ^ 2 / (4 * (n : ℝ)))) :=
          sum_le_sum fun xR _ => mul_le_mul_of_nonneg_left (hinner xR)
            (prod_nonneg fun e _ => by cases xR e <;> simp <;> linarith)
      _ ≤ 2 * (2 : ℝ) ^ R'.card := hstep
      _ = (2 : ℝ) ^ (insert r₀ R').card := by rw [card_insert_of_notMem hr₀, pow_succ']

lemma disjoint_slices_univ {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {ρ : Type*} [DecidableEq ρ] (R : Finset ρ) (hR : R.card ≤ n)
    (S : ρ → Finset (Pairs n)) (c : ρ → Pairs n → ℝ)
    (hdisj : ∀ r1 ∈ R, ∀ r2 ∈ R, r1 ≠ r2 → Disjoint (S r1) (S r2))
    (hcard : ∀ r ∈ R, (S r).card ≤ n)
    (hc : ∀ r ∈ R, ∀ e ∈ S r, |c r e| ≤ 1) :
    ∑ x : Pairs n → Bool, berWeight q x *
      Real.exp (∑ r ∈ R, (∑ e ∈ S r, c r e * zEdge q (x e)) ^ 2 / (4 * (n : ℝ))) ≤
      (2 : ℝ) ^ n := by
  have h := disjoint_slices_le hn hq0 hq1 R univ S c (fun _ _ => subset_univ _) hdisj hcard hc
  let eqv : (Pairs n → Bool) ≃ (↥(univ : Finset (Pairs n)) → Bool) :=
    { toFun := fun x e => x e.1
      invFun := fun y e => y ⟨e, mem_univ e⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hlhs : ∑ x : Pairs n → Bool, berWeight q x *
      Real.exp (∑ r ∈ R, (∑ e ∈ S r, c r e * zEdge q (x e)) ^ 2 / (4 * (n : ℝ))) =
      ∑ y : ↥(univ : Finset (Pairs n)) → Bool, (∏ e : ↥(univ : Finset (Pairs n)), if y e then q else 1 - q) *
        Real.exp (∑ r ∈ R, (∑ e ∈ S r, c r e * zEdge q (if h : e ∈ (univ : Finset (Pairs n)) then y ⟨e, h⟩ else false)) ^ 2 / (4 * (n : ℝ))) := by
    rw [← Equiv.sum_comp eqv.symm]
    refine Fintype.sum_congr _ _ fun y => ?_
    simp only [eqv, Equiv.coe_fn_symm_mk, mem_univ, ↓reduceDIte]
    congr 1; unfold berWeight
    rw [← prod_attach univ]; rfl
  rw [hlhs]
  exact h.trans (pow_le_pow_right₀ (by norm_num) hR)

/- Average over `t : Fin n` via convexity of `Real.exp` -/
lemma exp_avg_fin {n : ℕ} (hn : 1 ≤ n) (g : Fin n → ℝ) :
    Real.exp ((1 / (n : ℝ)) * ∑ i : Fin n, g i) ≤ (1 / (n : ℝ)) * ∑ i : Fin n, Real.exp (g i) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have := convexOn_exp.map_sum_le (t := (univ : Finset (Fin n)))
    (w := fun _ => 1 / (n : ℝ)) (p := g)
    (fun _ _ => by positivity)
    (by simp [hnpos.ne'])
    (fun _ _ => Set.mem_univ _)
  simpa [smul_eq_mul, mul_sum] using this

/- Martingale decomposition and clamped MGF lemma -/
def edgeRank {n : ℕ} (e : Pairs n) : ℕ := e.1.2.1 * n + e.1.1.1

lemma edgeRank_inj {n : ℕ} : Function.Injective (edgeRank (n := n)) := by
  rintro ⟨⟨i1, j1⟩, _⟩ ⟨⟨i2, j2⟩, _⟩ h
  dsimp [edgeRank] at h
  have hj : j1.1 = j2.1 := by
    have hi1 := i1.2; have hi2 := i2.2
    have hn0 : 0 < n := by omega
    have h1 : (i1.1 + j1.1 * n) / n = j1.1 := by
      rw [Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt hi1, zero_add]
    have h2 : (i2.1 + j2.1 * n) / n = j2.1 := by
      rw [Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt hi2, zero_add]
    have heq : i1.1 + j1.1 * n = i2.1 + j2.1 * n := by linarith
    rw [← h1, ← h2, heq]
  have hi : i1.1 = i2.1 := by rw [hj] at h; omega
  exact Subtype.ext (Prod.ext (Fin.ext hi) (Fin.ext hj))

def s1Slice {n : ℕ} (e : Pairs n) : Finset (Pairs n) :=
  univ.filter fun e' => e'.1.1 = e.1.1 ∧ e'.1.2 < e.1.2

def s2Slice {n : ℕ} (e : Pairs n) : Finset (Pairs n) :=
  univ.filter fun e' => e'.1.2 = e.1.1

def s3Slice {n : ℕ} (e : Pairs n) : Finset (Pairs n) :=
  univ.filter fun e' => e'.1.1 < e.1.1 ∧ e'.1.2 = e.1.2

def u1Term {n : ℕ} (q : ℝ) (e : Pairs n) (x : Pairs n → Bool) : ℝ :=
  ∑ e' ∈ s1Slice e, zEdge q (x e')

def u2Term {n : ℕ} (q : ℝ) (e : Pairs n) (x : Pairs n → Bool) : ℝ :=
  ∑ e' ∈ s2Slice e, zEdge q (x e')

def u3Term {n : ℕ} (q : ℝ) (e : Pairs n) (x : Pairs n → Bool) : ℝ :=
  ∑ e' ∈ s3Slice e, zEdge q (x e')

def u4Clean {n : ℕ} (q : ℝ) (e : Pairs n) (x : Pairs n → Bool) : ℝ :=
  ∑ k : {k : Fin n // k < e.1.1},
    zEdge q (x ⟨(k.1, e.1.1), k.2⟩) * zEdge q (x ⟨(k.1, e.1.2), lt_trans k.2 e.2⟩)

def wCoeff {n : ℕ} (q : ℝ) (e : Pairs n) (x : Pairs n → Bool) : ℝ :=
  (90 * q / (n : ℝ)) * (u1Term q e x + u2Term q e x + u3Term q e x) +
    (90 / (n : ℝ)) * u4Clean q e x

lemma wCoeff_depends_lt {n : ℕ} (q : ℝ) (e : Pairs n) {x1 x2 : Pairs n → Bool}
    (h : ∀ e' : Pairs n, edgeRank e' < edgeRank e → x1 e' = x2 e') :
    wCoeff q e x1 = wCoeff q e x2 := by
  have hlt1 : ∀ e' ∈ s1Slice e, edgeRank e' < edgeRank e := by
    intro e' he'; simp only [s1Slice, mem_filter, mem_univ, true_and] at he'
    dsimp [edgeRank]
    have h1 : e'.1.2.1 + 1 ≤ e.1.2.1 := he'.2
    have h2 : (e'.1.2.1 + 1) * n ≤ e.1.2.1 * n := Nat.mul_le_mul_right n h1
    have := e'.1.1.2; nlinarith
  have hlt2 : ∀ e' ∈ s2Slice e, edgeRank e' < edgeRank e := by
    intro e' he'; simp only [s2Slice, mem_filter, mem_univ, true_and] at he'
    dsimp [edgeRank]
    have h1 : e'.1.2.1 + 1 ≤ e.1.2.1 := by rw [he']; exact e.2
    have h2 : (e'.1.2.1 + 1) * n ≤ e.1.2.1 * n := Nat.mul_le_mul_right n h1
    have := e'.1.1.2; nlinarith
  have hlt3 : ∀ e' ∈ s3Slice e, edgeRank e' < edgeRank e := by
    intro e' he'; simp only [s3Slice, mem_filter, mem_univ, true_and] at he'
    dsimp [edgeRank]; rw [he'.2]; exact Nat.add_lt_add_left he'.1 _
  unfold wCoeff u1Term u2Term u3Term u4Clean
  congr 2
  · congr 1
    · congr 1
      · exact sum_congr rfl fun e' he' => by rw [h e' (hlt1 e' he')]
      · exact sum_congr rfl fun e' he' => by rw [h e' (hlt2 e' he')]
    · exact sum_congr rfl fun e' he' => by rw [h e' (hlt3 e' he')]
  · refine Fintype.sum_congr _ _ fun k => ?_
    have hk1 : edgeRank (⟨(k.1, e.1.1), k.2⟩ : Pairs n) < edgeRank e :=
      hlt2 _ (by simp [s2Slice])
    have hk2 : edgeRank (⟨(k.1, e.1.2), lt_trans k.2 e.2⟩ : Pairs n) < edgeRank e :=
      hlt3 _ (by simp [s3Slice, k.2])
    rw [h _ hk1, h _ hk2]

lemma phi_eq_martingale {n : ℕ} (q : ℝ) (x : Pairs n → Bool) :
    (90 * q / (n : ℝ)) *
      (∑ t : Triples n,
        (zEdge q (x (triEdge12 t)) * zEdge q (x (triEdge13 t)) +
         zEdge q (x (triEdge12 t)) * zEdge q (x (triEdge23 t)) +
         zEdge q (x (triEdge13 t)) * zEdge q (x (triEdge23 t)))) +
    (90 / (n : ℝ)) *
      (∑ t : Triples n,
        zEdge q (x (triEdge12 t)) * zEdge q (x (triEdge13 t)) * zEdge q (x (triEdge23 t))) =
    ∑ e : Pairs n, wCoeff q e x * zEdge q (x e) := by
  have hb1 : ∑ t : Triples n, zEdge q (x (triEdge12 t)) * zEdge q (x (triEdge13 t)) =
      ∑ e : Pairs n, u1Term q e x * zEdge q (x e) := by
    unfold u1Term; simp_rw [sum_mul]; rw [sum_sigma' (univ : Finset (Pairs n)) s1Slice]
    refine sum_bij (fun t _ => ⟨triEdge13 t, triEdge12 t⟩)
      (fun t _ => mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, rfl, t.2.2⟩⟩)
      (by rintro ⟨⟨a1, b1, c1⟩, _⟩ _ ⟨⟨a2, b2, c2⟩, _⟩ _ h
          simp only [Sigma.mk.injEq, triEdge13, triEdge12, Subtype.mk.injEq, Prod.mk.injEq] at h
          have h2 := eq_of_heq h.2
          simp only [Subtype.mk.injEq, Prod.mk.injEq] at h2
          exact Subtype.ext (by simp [h.1.1, h.1.2, h2.2]))
      (by rintro ⟨e, e'⟩ h
          simp only [mem_sigma, mem_univ, true_and, s1Slice, mem_filter] at h
          refine ⟨⟨(e.1.1, e'.1.2, e.1.2), h.1 ▸ e'.2, h.2⟩, mem_univ _, ?_⟩
          rcases e with ⟨⟨i, j⟩, hij⟩; rcases e' with ⟨⟨i', k⟩, hik⟩
          dsimp at h; obtain ⟨rfl, _⟩ := h; rfl)
      (fun _ _ => rfl)
  have hb2 : ∑ t : Triples n, zEdge q (x (triEdge12 t)) * zEdge q (x (triEdge23 t)) =
      ∑ e : Pairs n, u2Term q e x * zEdge q (x e) := by
    unfold u2Term; simp_rw [sum_mul]; rw [sum_sigma' (univ : Finset (Pairs n)) s2Slice]
    refine sum_bij (fun t _ => ⟨triEdge23 t, triEdge12 t⟩)
      (fun t _ => mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩)
      (by rintro ⟨⟨a1, b1, c1⟩, _⟩ _ ⟨⟨a2, b2, c2⟩, _⟩ _ h
          simp only [Sigma.mk.injEq, triEdge23, triEdge12, Subtype.mk.injEq, Prod.mk.injEq] at h
          have h2 := eq_of_heq h.2
          simp only [Subtype.mk.injEq, Prod.mk.injEq] at h2
          exact Subtype.ext (by simp [h2.1, h.1.1, h.1.2]))
      (by rintro ⟨e, e'⟩ h
          simp only [mem_sigma, mem_univ, true_and, s2Slice, mem_filter] at h
          refine ⟨⟨(e'.1.1, e.1.1, e.1.2), h ▸ e'.2, e.2⟩, mem_univ _, ?_⟩
          rcases e with ⟨⟨i, j⟩, hij⟩; rcases e' with ⟨⟨k, i'⟩, hki⟩
          dsimp at h; subst h; rfl)
      (fun _ _ => rfl)
  have hb3 : ∑ t : Triples n, zEdge q (x (triEdge13 t)) * zEdge q (x (triEdge23 t)) =
      ∑ e : Pairs n, u3Term q e x * zEdge q (x e) := by
    unfold u3Term; simp_rw [sum_mul]; rw [sum_sigma' (univ : Finset (Pairs n)) s3Slice]
    refine sum_bij (fun t _ => ⟨triEdge23 t, triEdge13 t⟩)
      (fun t _ => mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, t.2.1, rfl⟩⟩)
      (by rintro ⟨⟨a1, b1, c1⟩, _⟩ _ ⟨⟨a2, b2, c2⟩, _⟩ _ h
          simp only [Sigma.mk.injEq, triEdge23, triEdge13, Subtype.mk.injEq, Prod.mk.injEq] at h
          have h2 := eq_of_heq h.2
          simp only [Subtype.mk.injEq, Prod.mk.injEq] at h2
          exact Subtype.ext (by simp [h2.1, h.1.1, h.1.2]))
      (by rintro ⟨e, e'⟩ h
          simp only [mem_sigma, mem_univ, true_and, s3Slice, mem_filter] at h
          refine ⟨⟨(e'.1.1, e.1.1, e.1.2), h.1, e.2⟩, mem_univ _, ?_⟩
          rcases e with ⟨⟨i, j⟩, hij⟩; rcases e' with ⟨⟨k, j'⟩, hkj⟩
          dsimp at h; obtain ⟨_, rfl⟩ := h; rfl)
      (fun _ _ => rfl)
  have hb4 : ∑ t : Triples n,
      zEdge q (x (triEdge12 t)) * zEdge q (x (triEdge13 t)) * zEdge q (x (triEdge23 t)) =
      ∑ e : Pairs n, u4Clean q e x * zEdge q (x e) := by
    unfold u4Clean; simp_rw [sum_mul]; rw [sum_sigma' (univ : Finset (Pairs n)) (fun e => (univ : Finset {k : Fin n // k < e.1.1}))]
    refine sum_bij (fun t _ => ⟨triEdge23 t, ⟨t.1.1, t.2.1⟩⟩)
      (fun _ _ => mem_sigma.mpr ⟨mem_univ _, mem_univ _⟩)
      (by rintro ⟨⟨a1, b1, c1⟩, _⟩ _ ⟨⟨a2, b2, c2⟩, _⟩ _ h
          obtain ⟨h1, h2⟩ := Sigma.mk.inj h
          have h1p := Prod.mk.inj (Subtype.mk.inj h1)
          dsimp [triEdge23] at h1p
          obtain ⟨hb, hc⟩ := h1p; subst hb; subst hc
          have ha : a1 = a2 := congrArg Subtype.val (eq_of_heq h2)
          subst ha; rfl)
      (by rintro ⟨⟨⟨i, j⟩, hij⟩, ⟨k, hki⟩⟩ _
          exact ⟨⟨(k, i, j), hki, hij⟩, mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  simp_rw [sum_add_distrib]
  rw [hb1, hb2, hb3, hb4]
  have hrhs : ∑ e : Pairs n, wCoeff q e x * zEdge q (x e) =
      (90 * q / (n : ℝ)) * ((∑ e, u1Term q e x * zEdge q (x e)) +
        (∑ e, u2Term q e x * zEdge q (x e)) + (∑ e, u3Term q e x * zEdge q (x e))) +
      (90 / (n : ℝ)) * (∑ e, u4Clean q e x * zEdge q (x e)) := by
    unfold wCoeff
    have hpt : ∀ e : Pairs n,
        ((90 * q / (n : ℝ)) * (u1Term q e x + u2Term q e x + u3Term q e x) +
          (90 / (n : ℝ)) * u4Clean q e x) * zEdge q (x e) =
        (90 * q / (n : ℝ)) * (u1Term q e x * zEdge q (x e)) +
        (90 * q / (n : ℝ)) * (u2Term q e x * zEdge q (x e)) +
        (90 * q / (n : ℝ)) * (u3Term q e x * zEdge q (x e)) +
        (90 / (n : ℝ)) * (u4Clean q e x * zEdge q (x e)) := fun _ => by ring
    simp_rw [hpt, sum_add_distrib, ← mul_sum]; ring
  rw [hrhs]

lemma abs_wCoeff_le_three {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (heps : 1 - q ≤ Real.exp (-59)) {G : Graph n} (hG : isGoodDeg G) (e : Pairs n) :
    |wCoeff q e (graphEquivCfg n G)| ≤ 3 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set x := graphEquivCfg n G
  have heps_small : 1 - q ≤ 1 / 1000 := by
    have : (1000 : ℝ) < Real.exp 59 := by
      calc (1000 : ℝ) < (2 : ℝ) ^ 59 := by norm_num
        _ < (Real.exp 1) ^ 59 := pow_lt_pow_left₀ (by linarith [exp_one_gt]) (by norm_num) (by norm_num)
        _ = Real.exp 59 := by rw [← Real.exp_nat_mul]; simp
    have hinv : Real.exp (-59) ≤ 1 / 1000 := by
      rw [show Real.exp (-59) = (Real.exp 59)⁻¹ by rw [← Real.exp_neg], one_div]
      exact inv_anti₀ (by norm_num) this.le
    exact le_trans heps hinv
  have hz_abs : ∀ e' : Pairs n, |zEdge q (x e')| ≤ (if G.Adj e'.1.1 e'.1.2 then 1 - q else 1) := by
    intro e'
    by_cases ha : G.Adj e'.1.1 e'.1.2
    · simp [x, graphEquivCfg, ha, zEdge, indBool, abs_of_nonneg (by linarith : 0 ≤ 1 - q)]
    · simp [x, graphEquivCfg, ha, zEdge, indBool, abs_of_nonneg hq0.le, hq1.le]
  -- Bound |u1 + u2| ≤ nonDeg G e.1.1 + n * (1 - q)
  have hu12 : |u1Term q e x + u2Term q e x| ≤ (1.1 : ℝ) * (n : ℝ) / 100 := by
    have hdisj : Disjoint (s1Slice e) (s2Slice e) :=
      disjoint_filter.mpr fun e' _ h1 h2 => (ne_of_lt e'.2) (h1.1.trans h2.symm)
    rw [u1Term, u2Term, ← sum_union hdisj]
    calc |∑ e' ∈ s1Slice e ∪ s2Slice e, zEdge q (x e')|
        ≤ ∑ e' ∈ s1Slice e ∪ s2Slice e, |zEdge q (x e')| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ e' ∈ s1Slice e ∪ s2Slice e,
            ((if ¬ G.Adj e'.1.1 e'.1.2 then (1 : ℝ) else 0) + (1 - q)) := by
          refine sum_le_sum fun e' _ => (hz_abs e').trans ?_
          by_cases ha : G.Adj e'.1.1 e'.1.2 <;> simp [ha]; linarith
      _ = (((s1Slice e ∪ s2Slice e).filter (fun e' => ¬ G.Adj e'.1.1 e'.1.2)).card : ℝ) +
          ((s1Slice e ∪ s2Slice e).card : ℝ) * (1 - q) := by
          rw [sum_add_distrib, ← sum_filter]; simp; ring
      _ ≤ (nonDeg G e.1.1 : ℝ) + (n : ℝ) * (1 - q) := by
          have hc1 : ((s1Slice e ∪ s2Slice e).filter (fun e' => ¬ G.Adj e'.1.1 e'.1.2)).card ≤
              nonDeg G e.1.1 := by
            refine card_le_card_of_injOn
              (fun e' => if e'.1.1 = e.1.1 then e'.1.2 else e'.1.1) ?_ ?_
            · intro e' he'
              rw [mem_coe, mem_filter] at he'; obtain ⟨he'u, he'adj⟩ := he'; rw [mem_union] at he'u; simp only [s1Slice, s2Slice, mem_filter, mem_univ, true_and] at he'u; have he' := And.intro he'u he'adj
              rcases he'.1 with ⟨h1, _⟩ | h2
              · dsimp only; rw [if_pos h1, mem_coe]; rw [mem_filter]
                exact ⟨mem_univ _, h1 ▸ (ne_of_lt e'.2).symm, h1 ▸ he'.2⟩
              · have h1 : e'.1.1 ≠ e.1.1 := h2 ▸ ne_of_lt e'.2
                dsimp only; rw [if_neg h1, mem_coe]; rw [mem_filter]
                exact ⟨mem_univ _, ne_of_lt (h2 ▸ e'.2),
                  fun ha => he'.2 (h2 ▸ (G.adj_comm _ _).mp ha)⟩
            · intro e1 h1 e2 h2 heq
              rw [mem_coe, mem_filter] at h1 h2; obtain ⟨h1u, h1a⟩ := h1; obtain ⟨h2u, h2a⟩ := h2; rw [mem_union] at h1u h2u; simp only [s1Slice, s2Slice, mem_filter, mem_univ, true_and] at h1u h2u; have h1 := And.intro h1u h1a; have h2 := And.intro h2u h2a
              rcases h1.1 with ⟨a1, _⟩ | a1 <;> rcases h2.1 with ⟨a2, _⟩ | a2
              · simp [a1, a2] at heq; exact Subtype.ext (Prod.ext (a1.trans a2.symm) heq)
              · have b2 : e2.1.1 ≠ e.1.1 := a2 ▸ ne_of_lt e2.2
                simp [a1, b2] at heq
                exact absurd (lt_trans (a1 ▸ e1.2) (heq ▸ a2 ▸ e2.2)) (lt_irrefl _)
              · have b1 : e1.1.1 ≠ e.1.1 := a1 ▸ ne_of_lt e1.2
                simp [b1, a2] at heq
                exact absurd (lt_trans (a2 ▸ e2.2) (heq.symm ▸ a1 ▸ e1.2)) (lt_irrefl _)
              · have b1 : e1.1.1 ≠ e.1.1 := a1 ▸ ne_of_lt e1.2
                have b2 : e2.1.1 ≠ e.1.1 := a2 ▸ ne_of_lt e2.2
                simp [b1, b2] at heq; exact Subtype.ext (Prod.ext heq (a1.trans a2.symm))
          have hc2 : (s1Slice e ∪ s2Slice e).card ≤ n := by
            refine (card_le_card_of_injOn
              (fun e' => if e'.1.1 = e.1.1 then e'.1.2 else e'.1.1)
              (fun _ _ => mem_univ _) ?_).trans (by simp)
            intro e1 h1 e2 h2 heq
            rw [mem_coe, mem_union] at h1 h2; simp only [s1Slice, s2Slice, mem_filter, mem_univ, true_and] at h1 h2
            rcases h1 with ⟨a1, _⟩ | a1 <;> rcases h2 with ⟨a2, _⟩ | a2
            · simp [a1, a2] at heq; exact Subtype.ext (Prod.ext (a1.trans a2.symm) heq)
            · have b2 : e2.1.1 ≠ e.1.1 := a2 ▸ ne_of_lt e2.2
              simp [a1, b2] at heq; exact absurd (lt_trans (a1 ▸ e1.2) (heq ▸ a2 ▸ e2.2)) (lt_irrefl _)
            · have b1 : e1.1.1 ≠ e.1.1 := a1 ▸ ne_of_lt e1.2
              simp [b1, a2] at heq; exact absurd (lt_trans (a2 ▸ e2.2) (heq.symm ▸ a1 ▸ e1.2)) (lt_irrefl _)
            · have b1 : e1.1.1 ≠ e.1.1 := a1 ▸ ne_of_lt e1.2
              have b2 : e2.1.1 ≠ e.1.1 := a2 ▸ ne_of_lt e2.2
              simp [b1, b2] at heq; exact Subtype.ext (Prod.ext heq (a1.trans a2.symm))
          exact add_le_add (by exact_mod_cast hc1)
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hc2) (by linarith))
      _ ≤ (1.1 : ℝ) * (n : ℝ) / 100 := by
          have : (100 : ℝ) * (nonDeg G e.1.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hG e.1.1
          nlinarith

  have hu3 : |u3Term q e x| ≤ (1.1 : ℝ) * (n : ℝ) / 100 := by
    unfold u3Term
    calc |∑ e' ∈ s3Slice e, zEdge q (x e')|
        ≤ ∑ e' ∈ s3Slice e, ((if ¬ G.Adj e'.1.1 e'.1.2 then (1 : ℝ) else 0) + (1 - q)) :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e' _ => (hz_abs e').trans (by
            by_cases ha : G.Adj e'.1.1 e'.1.2 <;> simp [ha]; linarith))
      _ = (((s3Slice e).filter (fun e' => ¬ G.Adj e'.1.1 e'.1.2)).card : ℝ) +
          ((s3Slice e).card : ℝ) * (1 - q) := by
          rw [sum_add_distrib, ← sum_filter]; simp; ring
      _ ≤ (nonDeg G e.1.2 : ℝ) + (n : ℝ) * (1 - q) := by
          have hc1 : ((s3Slice e).filter (fun e' => ¬ G.Adj e'.1.1 e'.1.2)).card ≤ nonDeg G e.1.2 :=
            card_le_card_of_injOn (fun e' => e'.1.1)
              (fun e' he' => by
                rw [mem_coe, mem_filter] at he'; obtain ⟨he'1, he'2⟩ := he'; rw [s3Slice, mem_filter] at he'1; have he' := And.intro he'1.2 he'2
                exact mem_filter.mpr ⟨mem_univ _, he'.1.2 ▸ ne_of_lt e'.2,
                  fun ha => he'.2 (he'.1.2 ▸ (G.adj_comm _ _).mp ha)⟩)
              (fun e1 h1 e2 h2 h => Subtype.ext (Prod.ext h
                ((mem_filter.mp (mem_filter.mp h1).1).2.2.trans
                 (mem_filter.mp (mem_filter.mp h2).1).2.2.symm)))
          have hc2 : (s3Slice e).card ≤ n :=
            (card_le_card_of_injOn (fun e' => e'.1.1) (fun _ _ => mem_univ _)
              (fun e1 h1 e2 h2 h => Subtype.ext (Prod.ext h
                ((mem_filter.mp h1).2.2.trans (mem_filter.mp h2).2.2.symm)))).trans (by simp)
          exact add_le_add (by exact_mod_cast hc1)
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hc2) (by linarith))
      _ ≤ (1.1 : ℝ) * (n : ℝ) / 100 := by
          have : (100 : ℝ) * (nonDeg G e.1.2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hG e.1.2
          nlinarith
  have hu4 : |u4Clean q e x| ≤ (1.1 : ℝ) * (n : ℝ) / 100 := by
    unfold u4Clean
    calc |∑ k : {k : Fin n // k < e.1.1},
            zEdge q (x ⟨(k.1, e.1.1), k.2⟩) * zEdge q (x ⟨(k.1, e.1.2), lt_trans k.2 e.2⟩)|
        ≤ ∑ k : {k : Fin n // k < e.1.1},
            ((if ¬ G.Adj k.1 e.1.1 then (1 : ℝ) else 0) + (1 - q)) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
          rw [abs_mul]
          have h1 := hz_abs ⟨(k.1, e.1.1), k.2⟩
          have h2 := abs_zEdge_le_one hq0.le hq1.le (x ⟨(k.1, e.1.2), lt_trans k.2 e.2⟩)
          have hm : |zEdge q (x ⟨(k.1, e.1.1), k.2⟩)| *
              |zEdge q (x ⟨(k.1, e.1.2), lt_trans k.2 e.2⟩)| ≤
              if G.Adj k.1 e.1.1 then 1 - q else 1 :=
            (mul_le_of_le_one_right (abs_nonneg _) h2).trans h1
          refine hm.trans ?_
          by_cases ha : G.Adj k.1 e.1.1 <;> simp [ha]; linarith
      _ ≤ (nonDeg G e.1.1 : ℝ) + (n : ℝ) * (1 - q) := by
          rw [sum_add_distrib, ← sum_filter]; simp only [sum_const, nsmul_eq_mul, mul_one, card_univ]
          have hc1 : (univ.filter (fun k : {k : Fin n // k < e.1.1} => ¬ G.Adj k.1 e.1.1)).card ≤
              nonDeg G e.1.1 :=
            card_le_card_of_injOn (fun k => k.1)
              (fun k hk => mem_filter.mpr ⟨mem_univ _, ne_of_lt k.2,
                fun ha => (mem_filter.mp hk).2 ((G.adj_comm _ _).mp ha)⟩)
              (fun _ _ _ _ h => Subtype.ext h)
          have hc2 : Fintype.card {k : Fin n // k < e.1.1} ≤ n :=
            (Fintype.card_subtype_le _).trans (by simp)
          exact add_le_add (by exact_mod_cast hc1)
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hc2) (by linarith))
      _ ≤ (1.1 : ℝ) * (n : ℝ) / 100 := by
          have : (100 : ℝ) * (nonDeg G e.1.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hG e.1.1
          nlinarith
  unfold wCoeff
  calc |90 * q / (n : ℝ) * (u1Term q e x + u2Term q e x + u3Term q e x) +
          90 / (n : ℝ) * u4Clean q e x|
      ≤ |90 * q / (n : ℝ)| * (|u1Term q e x + u2Term q e x| + |u3Term q e x|) +
        |90 / (n : ℝ)| * |u4Clean q e x| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ (by rw [abs_mul]))
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
    _ ≤ (90 / (n : ℝ)) * ((1.1 : ℝ) * (n : ℝ) / 100 + (1.1 : ℝ) * (n : ℝ) / 100) +
        (90 / (n : ℝ)) * ((1.1 : ℝ) * (n : ℝ) / 100) := by
        rw [abs_of_pos (by positivity : 0 < 90 * q / (n : ℝ)),
            abs_of_pos (by positivity : 0 < 90 / (n : ℝ))]
        refine add_le_add (mul_le_mul ?_ (add_le_add hu12 hu3) (by positivity) (by positivity))
          (mul_le_mul_of_nonneg_left hu4 (by positivity))
        exact div_le_div_of_nonneg_right (by nlinarith) hnpos.le
    _ = 2.97 := by field_simp; norm_num
    _ ≤ 3 := by norm_num

def clamp12 (w : ℝ) : ℝ := max (-12) (min 12 w)

lemma abs_clamp12 (w : ℝ) : |clamp12 w| ≤ 12 := by
  unfold clamp12; rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

lemma clamp12_eq_of_abs_le {w : ℝ} (hw : |w| ≤ 12) : clamp12 w = w := by
  rw [abs_le] at hw; unfold clamp12; rw [min_eq_right hw.2, max_eq_right hw.1]

lemma clamp12_sq_le (w : ℝ) : (clamp12 w) ^ 2 ≤ w ^ 2 := by
  unfold clamp12
  by_cases h1 : 12 ≤ w
  · rw [min_eq_left h1, max_eq_right (by norm_num)]; nlinarith
  · rw [min_eq_right (le_of_not_ge h1)]
    by_cases h2 : w ≤ -12
    · rw [max_eq_left h2]; nlinarith
    · rw [max_eq_right (le_of_not_ge h2)]

lemma ber_mgf_clamped {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {w : ℝ} (hw : |w| ≤ 12) :
    q * Real.exp (w * zEdge q true) + (1 - q) * Real.exp (w * zEdge q false) ≤
      Real.exp (Real.exp 12 * (1 - q) * w ^ 2) := by
  set eps := 1 - q
  have heps0 : 0 < eps := by dsimp [eps]; linarith
  -- Use elementary inequality: for y ≤ 12, exp y ≤ 1 + y + (exp 12 / 2) * y^2
  have hexp_quad : ∀ y : ℝ, y ≤ 12 → Real.exp y ≤ 1 + y + (Real.exp 12 / 2) * y ^ 2 := by
    intro y hy
    let g : ℝ → ℝ := fun t => 1 + t + (Real.exp 12 / 2) * t ^ 2 - Real.exp t
    let g' : ℝ → ℝ := fun t => 1 + Real.exp 12 * t - Real.exp t
    have hdg : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
      have h2 : HasDerivAt (fun s : ℝ => (Real.exp 12 / 2) * s ^ 2) (Real.exp 12 * t) t := by
        exact (((hasDerivAt_id t).pow 2).const_mul (Real.exp 12 / 2)).congr_deriv (by dsimp only [id]; ring)
      exact (h1.add h2).sub (Real.hasDerivAt_exp t)
    have hdg' : ∀ t : ℝ, HasDerivAt g' (Real.exp 12 - Real.exp t) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => 1 + Real.exp 12 * s) (Real.exp 12) t := by
        simpa using ((hasDerivAt_id t).const_mul (Real.exp 12)).const_add 1
      exact h1.sub (Real.hasDerivAt_exp t)
    have hg'_mono : MonotoneOn g' (Set.Iic 12) := by
      apply monotoneOn_of_deriv_nonneg (convex_Iic 12)
        (fun t _ => (hdg' t).continuousAt.continuousWithinAt)
        (fun t _ => (hdg' t).differentiableAt.differentiableWithinAt)
      intro t ht
      rw [interior_Iic] at ht
      rw [(hdg' t).deriv]; linarith [Real.exp_le_exp.mpr ht.le]
    have hg0 : g 0 = 0 := by simp [g]
    have hg'0 : g' 0 = 0 := by simp [g']
    have hgy : 0 ≤ g y := by
      rcases le_or_gt 0 y with hy0 | hy0
      · have hmono : MonotoneOn g (Set.Icc 0 12) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc 0 12)
            (fun t _ => (hdg t).continuousAt.continuousWithinAt)
            (fun t _ => (hdg t).differentiableAt.differentiableWithinAt)
          intro t ht; rw [interior_Icc] at ht; rw [(hdg t).deriv]
          rw [← hg'0]; exact hg'_mono (by norm_num) ht.2.le ht.1.le
        rw [← hg0]; exact hmono ⟨le_rfl, by norm_num⟩ ⟨hy0, hy⟩ hy0
      · have hanti : AntitoneOn g (Set.Iic 0) := by
          apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
            (fun t _ => (hdg t).continuousAt.continuousWithinAt)
            (fun t _ => (hdg t).differentiableAt.differentiableWithinAt)
          intro t ht; rw [interior_Iic] at ht; rw [(hdg t).deriv]
          rw [← hg'0]; have ht0 : t < 0 := ht; exact hg'_mono (show t ∈ Set.Iic 12 by change t ≤ 12; linarith) (show (0 : ℝ) ∈ Set.Iic 12 by norm_num) ht0.le
        rw [← hg0]; exact hanti (show y ∈ Set.Iic 0 from hy0.le) (show (0 : ℝ) ∈ Set.Iic 0 by norm_num) hy0.le
    dsimp [g] at hgy; linarith
  rw [abs_le] at hw
  have hy1 : w * zEdge q true ≤ 12 := by
    have : zEdge q true = eps := by simp [zEdge, indBool, eps]
    rw [this]; nlinarith [heps0, hq0]
  have hy0 : w * zEdge q false ≤ 12 := by
    simp only [zEdge, indBool]; simp; nlinarith [hq0, hq1]
  have h1 := mul_le_mul_of_nonneg_left (hexp_quad _ hy1) hq0.le
  have h0 := mul_le_mul_of_nonneg_left (hexp_quad _ hy0) heps0.le
  have hzt : zEdge q true = eps := by simp [zEdge, indBool, eps]
  have hzf : zEdge q false = -q := by simp [zEdge, indBool]
  rw [hzt] at h1; rw [hzf] at h0
  calc q * Real.exp (w * zEdge q true) + eps * Real.exp (w * zEdge q false)
      ≤ 1 + (Real.exp 12 / 2) * eps * q * w ^ 2 := by
        rw [hzt, hzf]
        have hsum : q * (1 + w * eps + Real.exp 12 / 2 * (w * eps) ^ 2) +
            eps * (1 + w * (-q) + Real.exp 12 / 2 * (w * (-q)) ^ 2) =
            1 + (Real.exp 12 / 2) * eps * q * w ^ 2 := by
          have : q + eps = 1 := by dsimp [eps]; ring
          nlinarith [this]
        linarith
    _ ≤ 1 + Real.exp 12 * eps * w ^ 2 := by
        have hc : 0 ≤ Real.exp 12 * eps * w ^ 2 := by positivity
        have hmul : (Real.exp 12 * eps * w ^ 2) * q ≤ (Real.exp 12 * eps * w ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hq1.le hc
        linarith
    _ ≤ Real.exp (Real.exp 12 * eps * w ^ 2) := by linarith [Real.add_one_le_exp (Real.exp 12 * eps * w ^ 2)]

def smTerm {n : ℕ} (q : ℝ) (e : Pairs n) (g : Pairs n → Bool) : ℝ :=
  clamp12 (4 * wCoeff q e g) * zEdge q (g e) -
    Real.exp 12 * (1 - q) * (4 * wCoeff q e g) ^ 2

lemma smTerm_congr {n : ℕ} (q : ℝ) (e : Pairs n) {g1 g2 : Pairs n → Bool}
    (hlt : ∀ e' : Pairs n, edgeRank e' < edgeRank e → g1 e' = g2 e')
    (he : g1 e = g2 e) : smTerm q e g1 = smTerm q e g2 := by
  unfold smTerm; rw [wCoeff_depends_lt q e hlt, he]

lemma singleton_bool_sum {α : Type*} [DecidableEq α] (e₀ : α) (q : ℝ) (F : Bool → ℝ) :
    ∑ xA : ↥({e₀} : Finset α) → Bool,
      (∏ e : ↥({e₀} : Finset α), if xA e then q else 1 - q) *
        F (xA ⟨e₀, mem_singleton_self e₀⟩) =
      q * F true + (1 - q) * F false := by
  let eqb : (↥({e₀} : Finset α) → Bool) ≃ Bool :=
    { toFun := fun f => f ⟨e₀, mem_singleton_self e₀⟩
      invFun := fun b _ => b
      left_inv := fun f => by ext ⟨e, he⟩; cases mem_singleton.mp he; rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp eqb.symm, Fintype.sum_bool]
  have hp : ∀ b : Bool, (∏ _e : ↥({e₀} : Finset α), if b then q else 1 - q) =
      if b then q else 1 - q := fun b => by
    rw [prod_const, card_univ, Fintype.card_coe, card_singleton, pow_one]
  dsimp only [eqb, Equiv.coe_fn_symm_mk]; rw [hp true, hp false]; simp

lemma supermartingale_le_one {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    let U := univ.filter (fun e : Pairs n => edgeRank e < k)
    ∑ x : ↥U → Bool, (∏ e : ↥U, if x e then q else 1 - q) *
      Real.exp (∑ e ∈ U, smTerm q e (fun e' => if h : e' ∈ U then x ⟨e', h⟩ else false)) ≤ 1 := by
  induction k with
  | zero =>
    intro U
    have hU : U = ∅ := by ext e; simp [U]
    rw [hU]; simp only [sum_empty, Real.exp_zero, mul_one]
    have h := sum_berWeight_prod (ι := ↥(∅ : Finset (Pairs n))) q (fun _ _ => 1)
    simp only [mul_one, add_sub_cancel, prod_const_one] at h
    exact h.le
  | succ k ih =>
    intro U
    let U' := univ.filter (fun e : Pairs n => edgeRank e < k)
    by_cases hex : ∃ e₀ : Pairs n, edgeRank e₀ = k
    · obtain ⟨e₀, he₀⟩ := hex
      have he₀U : e₀ ∈ U := mem_filter.mpr ⟨mem_univ _, by omega⟩
      have he₀_not : e₀ ∉ U' := by rw [mem_filter]; intro h; have := h.2; omega
      have hU_sdiff : U \ {e₀} = U' := by
        ext e; rw [Finset.mem_sdiff, mem_singleton, mem_filter, mem_filter]
        simp only [mem_univ, true_and]
        constructor
        · rintro ⟨hlt, hne⟩
          have : edgeRank e ≠ k := fun h => hne (edgeRank_inj (h.trans he₀.symm))
          omega
        · intro hlt; exact ⟨by omega, fun h => by subst h; omega⟩
      have hU_ins : U = insert e₀ U' := by
        ext e; rw [mem_insert, mem_filter, mem_filter]; simp only [mem_univ, true_and]
        constructor
        · intro hlt
          by_cases hk : edgeRank e = k
          · exact Or.inl (edgeRank_inj (hk.trans he₀.symm))
          · exact Or.inr (by omega)
        · rintro (rfl | hlt) <;> omega
      rw [sum_split_finset U {e₀} (singleton_subset_iff.mpr he₀U) q
        (fun g => Real.exp (∑ e ∈ U, smTerm q e g))
        (fun g1 g2 hg => by
          congr 1; refine sum_congr rfl fun e he => smTerm_congr q e
            (fun e' h' => hg e' (mem_filter.mpr ⟨mem_univ _, lt_trans h' (mem_filter.mp he).2⟩))
            (hg e he))]
      have hstep : ∀ xR : ↥(U \ {e₀}) → Bool,
          ∑ xA : ↥({e₀} : Finset (Pairs n)) → Bool,
            (∏ e : ↥({e₀} : Finset (Pairs n)), if xA e then q else 1 - q) *
            Real.exp (∑ e ∈ U, smTerm q e (fun e' =>
              if hA : e' ∈ ({e₀} : Finset (Pairs n)) then xA ⟨e', hA⟩
              else if hR : e' ∈ U \ {e₀} then xR ⟨e', hR⟩ else false)) ≤
          Real.exp (∑ e ∈ U \ {e₀}, smTerm q e (fun e' =>
            if hR : e' ∈ U \ {e₀} then xR ⟨e', hR⟩ else false)) := by
        intro xR
        let g0 : Pairs n → Bool := fun e' => if hR : e' ∈ U \ {e₀} then xR ⟨e', hR⟩ else false
        set w₀ := 4 * wCoeff q e₀ g0
        set R0 := Real.exp (∑ e ∈ U \ {e₀}, smTerm q e g0)
        set Q0 := Real.exp (-(Real.exp 12 * (1 - q) * w₀ ^ 2))
        have hsep : ∀ xA : ↥({e₀} : Finset (Pairs n)) → Bool,
            Real.exp (∑ e ∈ U, smTerm q e (fun e' =>
              if hA : e' ∈ ({e₀} : Finset (Pairs n)) then xA ⟨e', hA⟩
              else if hR : e' ∈ U \ {e₀} then xR ⟨e', hR⟩ else false)) =
            Real.exp (clamp12 w₀ * zEdge q (xA ⟨e₀, mem_singleton_self e₀⟩)) * (Q0 * R0) := by
          intro xA
          let g : Pairs n → Bool := fun e' =>
            if hA : e' ∈ ({e₀} : Finset (Pairs n)) then xA ⟨e', hA⟩
            else if hR : e' ∈ U \ {e₀} then xR ⟨e', hR⟩ else false
          have hagree : ∀ e' : Pairs n, edgeRank e' < k → g e' = g0 e' := fun e' hlt =>
            dif_neg (by rw [mem_singleton]; rintro rfl; omega)
          have hsum_eq : ∑ e ∈ U, smTerm q e g =
              smTerm q e₀ g + ∑ e ∈ U \ {e₀}, smTerm q e g0 := by
            have htail : ∑ e ∈ U', smTerm q e g = ∑ e ∈ U \ {e₀}, smTerm q e g0 := by
              rw [hU_sdiff]
              refine sum_congr rfl fun e he => ?_
              have hlt : edgeRank e < k := (mem_filter.mp he).2
              exact smTerm_congr q e (fun e' h' => hagree e' (lt_trans h' hlt)) (hagree e hlt)
            conv_lhs => rw [hU_ins, sum_insert he₀_not]
            rw [htail]
          have h0_eq : smTerm q e₀ g =
              clamp12 w₀ * zEdge q (xA ⟨e₀, mem_singleton_self e₀⟩) +
              (-(Real.exp 12 * (1 - q) * w₀ ^ 2)) := by
            unfold smTerm
            have hw : 4 * wCoeff q e₀ g = w₀ := by
              dsimp [w₀]; rw [wCoeff_depends_lt q e₀ fun e' hlt => hagree e' (by omega)]
            have hg0e : g e₀ = xA ⟨e₀, mem_singleton_self e₀⟩ := dif_pos (mem_singleton_self e₀)
            rw [hw, hg0e, sub_eq_add_neg]
          rw [hsum_eq, h0_eq, Real.exp_add, Real.exp_add, mul_assoc]
        simp_rw [hsep, ← mul_assoc]; rw [← sum_mul, ← sum_mul]
        have hbool := singleton_bool_sum e₀ q (fun b => Real.exp (clamp12 w₀ * zEdge q b))
        rw [hbool]
        have hcl : (q * Real.exp (clamp12 w₀ * zEdge q true) +
            (1 - q) * Real.exp (clamp12 w₀ * zEdge q false)) * Q0 ≤ 1 := by
          have h1 := (ber_mgf_clamped hq0 hq1 (abs_clamp12 w₀)).trans
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (clamp12_sq_le w₀) (by positivity)))
          calc _ ≤ Real.exp (Real.exp 12 * (1 - q) * w₀ ^ 2) * Q0 :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
            _ = 1 := by dsimp [Q0]; rw [← Real.exp_add]; simp
        exact mul_le_of_le_one_left (Real.exp_pos _).le hcl
      refine (sum_le_sum fun xR _ => mul_le_mul_of_nonneg_left (hstep xR)
        (prod_nonneg fun e _ => by cases xR e <;> simp <;> linarith)).trans ?_
      rw [hU_sdiff]; exact ih
    · have hUeq : U = U' := by
        ext e; rw [mem_filter, mem_filter]; simp only [mem_univ, true_and]
        exact ⟨fun hlt => by have : edgeRank e ≠ k := fun h => hex ⟨e, h⟩; omega,
               fun hlt => by omega⟩
      rw [hUeq]; exact ih

lemma supermartingale_univ_le_one {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∑ x : Pairs n → Bool, berWeight q x *
      Real.exp (∑ e : Pairs n,
        (clamp12 (4 * wCoeff q e x) * zEdge q (x e) -
         Real.exp 12 * (1 - q) * (4 * wCoeff q e x) ^ 2)) ≤ 1 := by
  have hU : univ.filter (fun e : Pairs n => edgeRank e < n * n + n) = univ :=
    filter_eq_self.mpr fun e _ =>
      add_lt_add_of_le_of_lt (Nat.mul_le_mul_right n e.1.2.2.le) e.1.1.2
  have h := supermartingale_le_one (n := n) hq0 hq1 (n * n + n)
  dsimp only at h; rw [hU] at h
  let eqv : (Pairs n → Bool) ≃ (↥(univ : Finset (Pairs n)) → Bool) :=
    { toFun := fun x e => x e.1, invFun := fun y e => y ⟨e, mem_univ e⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp eqv.symm]
  refine (le_of_eq ?_).trans h
  refine Fintype.sum_congr _ _ fun y => ?_
  simp only [eqv, Equiv.coe_fn_symm_mk, smTerm, mem_univ, ↓reduceDIte]
  congr 1; unfold berWeight; rw [← prod_attach univ]; rfl

lemma sum_fintype_split {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (q : ℝ) (F : (α → Bool) → ℝ) :
    ∑ x : α → Bool, (∏ a : α, if x a then q else 1 - q) * F x =
      ∑ xR : ↥(univ \ A) → Bool,
        (∏ a : ↥(univ \ A), if xR a then q else 1 - q) *
        ∑ xA : ↥A → Bool,
          (∏ a : ↥A, if xA a then q else 1 - q) *
          F (fun a => if hA : a ∈ A then xA ⟨a, hA⟩
                      else if hR : a ∈ univ \ A then xR ⟨a, hR⟩ else false) := by
  let eqv : (α → Bool) ≃ (↥(univ : Finset α) → Bool) :=
    { toFun := fun x a => x a.1, invFun := fun y a => y ⟨a, mem_univ a⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp eqv.symm]
  have hrew : ∀ y : ↥(univ : Finset α) → Bool,
      (∏ a : α, if eqv.symm y a then q else 1 - q) * F (eqv.symm y) =
      (∏ a : ↥(univ : Finset α), if y a then q else 1 - q) *
        F (fun a => if h : a ∈ (univ : Finset α) then y ⟨a, h⟩ else false) := fun y => by
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [← prod_coe_sort (univ : Finset α)]; rfl
    · exact congrArg F (funext fun a => by dsimp only [eqv, Equiv.coe_fn_symm_mk]; rw [dif_pos (mem_univ a)])
  rw [Fintype.sum_congr _ _ hrew]
  exact sum_split_finset (univ : Finset α) A (subset_univ A) q F
    (fun g1 g2 hg => congrArg F (funext fun a => hg a (mem_univ a)))

lemma quad_var_term4_per_i {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (i : Fin n) :
    let Sj : Fin n → Finset (Pairs n) :=
      fun j => univ.filter fun e' : Pairs n => e'.1.1 < i ∧ e'.1.2 = j
    ∑ x : Pairs n → Bool, berWeight q x *
      Real.exp (∑ j ∈ univ.filter (fun j : Fin n => i < j),
        (∑ e' ∈ Sj j,
          (if hki : e'.1.1 < i then zEdge q (x ⟨(e'.1.1, i), hki⟩) else 0) *
            zEdge q (x e')) ^ 2 / (4 * (n : ℝ))) ≤ (2 : ℝ) ^ n := by
  intro Sj
  let A : Finset (Pairs n) := univ.filter fun e' => i < e'.1.2
  let Rj : Finset (Fin n) := univ.filter fun j => i < j
  have hSA : ∀ j ∈ Rj, Sj j ⊆ A := fun j hj e' he' =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he').2.2 ▸ (mem_filter.mp hj).2⟩
  let F : (Pairs n → Bool) → ℝ := fun g =>
    Real.exp (∑ j ∈ Rj,
      (∑ e' ∈ Sj j,
        (if hki : e'.1.1 < i then zEdge q (g ⟨(e'.1.1, i), hki⟩) else 0) *
          zEdge q (g e')) ^ 2 / (4 * (n : ℝ)))
  change ∑ x : Pairs n → Bool, (∏ e : Pairs n, if x e then q else 1 - q) * F x ≤ (2 : ℝ) ^ n
  rw [sum_fintype_split A q F]
  have hinner : ∀ xR : ↥(univ \ A) → Bool,
      ∑ xA : ↥A → Bool, (∏ e : ↥A, if xA e then q else 1 - q) *
        F (fun e => if hA : e ∈ A then xA ⟨e, hA⟩
                    else if hR : e ∈ univ \ A then xR ⟨e, hR⟩ else false) ≤ (2 : ℝ) ^ n := by
    intro xR
    let gMix : (↥A → Bool) → Pairs n → Bool := fun xA e =>
      if hA : e ∈ A then xA ⟨e, hA⟩ else if hR : e ∈ univ \ A then xR ⟨e, hR⟩ else false
    let cR : Fin n → Pairs n → ℝ := fun _ e' =>
      if hki : e'.1.1 < i then
        zEdge q (if hR : (⟨(e'.1.1, i), hki⟩ : Pairs n) ∈ univ \ A then xR ⟨_, hR⟩ else false)
      else 0
    have hcoeff_eq : ∀ (xA : ↥A → Bool) (e' : Pairs n),
        (if hki : e'.1.1 < i then zEdge q (gMix xA ⟨(e'.1.1, i), hki⟩) else 0) = cR i e' := by
      intro xA e'; dsimp only [cR]
      by_cases hki : e'.1.1 < i
      · rw [dif_pos hki, dif_pos hki]
        have hnotA : (⟨(e'.1.1, i), hki⟩ : Pairs n) ∉ A := fun hc => lt_irrefl i (mem_filter.mp hc).2
        exact congrArg (zEdge q) (dif_neg hnotA)
      · rw [dif_neg hki, dif_neg hki]
    have heq_in : ∀ xA : ↥A → Bool,
        F (gMix xA) = Real.exp (∑ j ∈ Rj,
          (∑ e' ∈ Sj j, cR j e' * zEdge q (if hA : e' ∈ A then xA ⟨e', hA⟩ else false)) ^ 2 /
            (4 * (n : ℝ))) := by
      intro xA
      refine congrArg Real.exp (sum_congr rfl fun j hj =>
        congrArg (fun z : ℝ => z ^ 2 / (4 * (n : ℝ))) (sum_congr rfl fun e' he' => ?_))
      have he'A : e' ∈ A := hSA j hj he'
      refine congrArg₂ (· * ·) (hcoeff_eq xA e') (congrArg (zEdge q) ?_)
      show gMix xA e' = _; dsimp only [gMix]; rw [dif_pos he'A, dif_pos he'A]
    refine (le_of_eq (Fintype.sum_congr _ _ fun xA => by
      change _ * F (gMix xA) = _; rw [heq_in xA])).trans ?_
    have hRj : Rj.card ≤ n := (card_filter_le _ _).trans (by simp)
    exact (disjoint_slices_le hn hq0 hq1 Rj A Sj cR hSA
      (fun j1 _ j2 _ hne => disjoint_filter.mpr fun _ _ a1 a2 => hne (a1.2.symm.trans a2.2))
      (fun _ _ => (card_le_card_of_injOn (fun e' => e'.1.1) (fun _ _ => mem_univ _)
        (fun e1 a1 e2 a2 h => Subtype.ext (Prod.ext h
          ((mem_filter.mp a1).2.2.trans (mem_filter.mp a2).2.2.symm)))).trans (by simp))
      (fun _ _ e' _ => by
        dsimp only [cR]
        by_cases hki : e'.1.1 < i
        · rw [dif_pos hki]; exact abs_zEdge_le_one hq0 hq1 _
        · rw [dif_neg hki]; norm_num)).trans
      (pow_le_pow_right₀ (by norm_num) hRj)
  have hsumR : ∑ xR : ↥(univ \ A) → Bool, (∏ e : ↥(univ \ A), if xR e then q else 1 - q) = 1 := by
    have h := sum_berWeight_prod (ι := ↥(univ \ A)) q (fun _ _ => 1)
    simp only [mul_one, add_sub_cancel, prod_const_one] at h; exact h
  refine (sum_le_sum fun xR _ => mul_le_mul_of_nonneg_left (hinner xR)
    (prod_nonneg fun e _ => by cases xR e <;> simp <;> linarith)).trans ?_
  rw [← sum_mul, hsumR, one_mul]

lemma quad_var_mgf_le {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (heps : 1 - q ≤ Real.exp (-59)) :
    ∑ x : Pairs n → Bool, berWeight q x *
      Real.exp (16 * Real.exp 12 * (1 - q) * ∑ e : Pairs n, (wCoeff q e x) ^ 2) ≤
      (2 : ℝ) ^ n := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  -- Pointwise bound: 16 * exp 12 * (1 - q) * (wCoeff q e x)^2 ≤ (u1^2 + u2^2 + u3^2 + u4^2) / (16 * n^2)
  have hcoeff : 16 * Real.exp 12 * (1 - q) * (4 * (90 : ℝ) ^ 2) ≤ 1 / 16 := by
    have h1 : Real.exp 12 * (1 - q) ≤ Real.exp (-47) := by
      calc Real.exp 12 * (1 - q) ≤ Real.exp 12 * Real.exp (-59) :=
            mul_le_mul_of_nonneg_left heps (Real.exp_pos _).le
        _ = Real.exp (-47) := by rw [← Real.exp_add]; norm_num
    have h2 : (16 * 16 * (4 * 90 ^ 2) : ℝ) ≤ Real.exp 47 := by
      calc (16 * 16 * (4 * 90 ^ 2) : ℝ) ≤ (2 : ℝ) ^ 47 := by norm_num
        _ ≤ (Real.exp 1) ^ 47 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt]) 47
        _ = Real.exp 47 := by rw [← Real.exp_nat_mul]; simp
    have h3 : Real.exp (-47) * (16 * (4 * 90 ^ 2)) ≤ 1 / 16 := by
      rw [show Real.exp (-47) = (Real.exp 47)⁻¹ by rw [← Real.exp_neg]]
      rw [inv_mul_le_iff₀ (Real.exp_pos _)]; linarith
    nlinarith [Real.exp_pos 12]
  have hpt : ∀ x : Pairs n → Bool,
      16 * Real.exp 12 * (1 - q) * ∑ e : Pairs n, (wCoeff q e x) ^ 2 ≤
      (∑ e : Pairs n, (u1Term q e x) ^ 2) / (16 * (n : ℝ) ^ 2) +
      (∑ e : Pairs n, (u2Term q e x) ^ 2) / (16 * (n : ℝ) ^ 2) +
      (∑ e : Pairs n, (u3Term q e x) ^ 2) / (16 * (n : ℝ) ^ 2) +
      (∑ e : Pairs n, (u4Clean q e x) ^ 2) / (16 * (n : ℝ) ^ 2) := by
    intro x
    have hw4 : ∀ e : Pairs n, (wCoeff q e x) ^ 2 ≤
        (4 * (90 : ℝ) ^ 2 / (n : ℝ) ^ 2) *
          ((u1Term q e x) ^ 2 + (u2Term q e x) ^ 2 + (u3Term q e x) ^ 2 + (u4Clean q e x) ^ 2) := by
      intro e; unfold wCoeff
      set a := u1Term q e x; set b := u2Term q e x; set c := u3Term q e x; set d := u4Clean q e x
      have hq_sq : q ^ 2 ≤ 1 := by nlinarith
      have h4sq : (q * a + q * b + q * c + d) ^ 2 ≤
          4 * ((q * a) ^ 2 + (q * b) ^ 2 + (q * c) ^ 2 + d ^ 2) := by
        nlinarith [sq_nonneg (q * a - q * b), sq_nonneg (q * a - q * c), sq_nonneg (q * a - d),
          sq_nonneg (q * b - q * c), sq_nonneg (q * b - d), sq_nonneg (q * c - d)]
      have hle : (q * a) ^ 2 + (q * b) ^ 2 + (q * c) ^ 2 + d ^ 2 ≤
          a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
        simp_rw [mul_pow]
        nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
      have hlhs : (90 * q / (n : ℝ) * (a + b + c) + 90 / (n : ℝ) * d) ^ 2 =
          ((90 : ℝ) ^ 2 / (n : ℝ) ^ 2) * (q * a + q * b + q * c + d) ^ 2 := by ring
      rw [hlhs]
      have hfac : (0 : ℝ) ≤ (90 : ℝ) ^ 2 / (n : ℝ) ^ 2 := by positivity
      calc ((90 : ℝ) ^ 2 / (n : ℝ) ^ 2) * (q * a + q * b + q * c + d) ^ 2
          ≤ ((90 : ℝ) ^ 2 / (n : ℝ) ^ 2) * (4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) hfac
        _ = _ := by ring
    calc 16 * Real.exp 12 * (1 - q) * ∑ e : Pairs n, (wCoeff q e x) ^ 2
        ≤ 16 * Real.exp 12 * (1 - q) * ((4 * (90 : ℝ) ^ 2 / (n : ℝ) ^ 2) *
            ∑ e : Pairs n, ((u1Term q e x) ^ 2 + (u2Term q e x) ^ 2 +
              (u3Term q e x) ^ 2 + (u4Clean q e x) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 12).le) (by linarith))
          rw [mul_sum]; exact sum_le_sum fun e _ => hw4 e
      _ = (16 * Real.exp 12 * (1 - q) * (4 * (90 : ℝ) ^ 2)) / (n : ℝ) ^ 2 *
            ∑ e : Pairs n, ((u1Term q e x) ^ 2 + (u2Term q e x) ^ 2 +
              (u3Term q e x) ^ 2 + (u4Clean q e x) ^ 2) := by ring
      _ ≤ (1 / 16) / (n : ℝ) ^ 2 *
            ∑ e : Pairs n, ((u1Term q e x) ^ 2 + (u2Term q e x) ^ 2 +
              (u3Term q e x) ^ 2 + (u4Clean q e x) ^ 2) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcoeff (sq_nonneg _))
            (sum_nonneg fun _ _ => by positivity)
      _ = _ := by simp_rw [sum_add_distrib]; ring
  -- Apply 4-way Cauchy-Schwarz: need each E[exp (∑ u_r^2 / (4 n^2))] ≤ 2^n
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hpt x))
    (berWeight_nonneg hq0.le hq1.le x)).trans ?_
  have hsimp4 : ∀ s : ℝ, 4 * (s / (16 * (n : ℝ) ^ 2)) = (1 / (n : ℝ)) * (s / (4 * (n : ℝ))) :=
    fun _ => by ring
  refine exp_cs4_le univ (berWeight q)
    (fun x => (∑ e : Pairs n, (u1Term q e x) ^ 2) / (16 * (n : ℝ) ^ 2))
    (fun x => (∑ e : Pairs n, (u2Term q e x) ^ 2) / (16 * (n : ℝ) ^ 2))
    (fun x => (∑ e : Pairs n, (u3Term q e x) ^ 2) / (16 * (n : ℝ) ^ 2))
    (fun x => (∑ e : Pairs n, (u4Clean q e x) ^ 2) / (16 * (n : ℝ) ^ 2))
    (fun x _ => berWeight_nonneg hq0.le hq1.le x) (by positivity) ?_ ?_ ?_ ?_
  · -- Term 1: u1Term, average over j = e.1.2 : Fin n, disjoint slices across i < j
    simp_rw [hsimp4]
    have hpart : ∀ x : Pairs n → Bool,
        (∑ e : Pairs n, (u1Term q e x) ^ 2) / (4 * (n : ℝ)) =
        ∑ j : Fin n, ∑ i ∈ univ.filter (fun i : Fin n => i < j),
          (∑ e' ∈ univ.filter (fun e' : Pairs n => e'.1.1 = i ∧ e'.1.2 < j),
            (1 : ℝ) * zEdge q (x e')) ^ 2 / (4 * (n : ℝ)) := by
      intro x; simp_rw [one_mul, ← sum_div, sum_div]
      rw [← sum_fiberwise_of_maps_to (g := fun e : Pairs n => e.1.2) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun j _ => ?_
      refine sum_bij (fun e _ => e.1.1)
        (fun e he => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2 ▸ e.2⟩)
        (fun e1 h1 e2 h2 h => Subtype.ext (Prod.ext h
          ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)))
        (fun i hi => ⟨⟨(i, j), (mem_filter.mp hi).2⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
        (fun e he => by
          have hj : e.1.2 = j := (mem_filter.mp he).2
          simp [u1Term, s1Slice, hj])
    calc _ ≤ ∑ x : Pairs n → Bool, berWeight q x *
            ((1 / (n : ℝ)) * ∑ j : Fin n, Real.exp (∑ i ∈ univ.filter (fun i : Fin n => i < j),
              (∑ e' ∈ univ.filter (fun e' : Pairs n => e'.1.1 = i ∧ e'.1.2 < j),
                (1 : ℝ) * zEdge q (x e')) ^ 2 / (4 * (n : ℝ)))) := by
          refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (berWeight_nonneg hq0.le hq1.le x)
          rw [hpart x]; exact exp_avg_fin hn _
      _ = (1 / (n : ℝ)) * ∑ j : Fin n, ∑ x : Pairs n → Bool, berWeight q x *
            Real.exp (∑ i ∈ univ.filter (fun i : Fin n => i < j),
              (∑ e' ∈ univ.filter (fun e' : Pairs n => e'.1.1 = i ∧ e'.1.2 < j),
                (1 : ℝ) * zEdge q (x e')) ^ 2 / (4 * (n : ℝ))) := by
          simp_rw [← mul_assoc, mul_comm (berWeight q _) (1 / (n : ℝ)), mul_assoc, ← mul_sum,
            mul_sum]; rw [sum_comm]
      _ ≤ (1 / (n : ℝ)) * ∑ _j : Fin n, (2 : ℝ) ^ n := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by positivity)
          exact disjoint_slices_univ hn hq0.le hq1.le _
            ((card_filter_le _ _).trans (by simp))
            (fun i => univ.filter fun e' : Pairs n => e'.1.1 = i ∧ e'.1.2 < j)
            (fun _ _ => 1)
            (fun i1 _ i2 _ hne => disjoint_filter.mpr fun e' _ h1 h2 => hne (h1.1.symm.trans h2.1))
            (fun i _ => (card_le_card_of_injOn (fun e' => e'.1.2) (fun _ _ => mem_univ _)
              (fun e1 h1 e2 h2 h => Subtype.ext (Prod.ext
                ((mem_filter.mp h1).2.1.trans (mem_filter.mp h2).2.1.symm) h))).trans (by simp))
            (fun _ _ _ _ => by norm_num)
      _ = (2 : ℝ) ^ n := by simp [hnpos.ne']
  · -- Term 2: u2Term depends only on i = e.1.1, ≤ n terms per i, disjoint across i : Fin n
    have hle2 : ∀ x : Pairs n → Bool,
        4 * ((∑ e : Pairs n, (u2Term q e x) ^ 2) / (16 * (n : ℝ) ^ 2)) ≤
        ∑ i : Fin n,
          (∑ e' ∈ univ.filter (fun e' : Pairs n => e'.1.2 = i),
            (1 : ℝ) * zEdge q (x e')) ^ 2 / (4 * (n : ℝ)) := by
      intro x; simp_rw [one_mul, ← sum_div]
      have hsub : ∑ e : Pairs n, (u2Term q e x) ^ 2 ≤
          (n : ℝ) * ∑ i : Fin n,
            (∑ e' ∈ univ.filter (fun e' : Pairs n => e'.1.2 = i), zEdge q (x e')) ^ 2 := by
        rw [← sum_fiberwise_of_maps_to (g := fun e : Pairs n => e.1.1) (fun _ _ => mem_univ _),
          mul_sum]
        refine sum_le_sum fun i _ => ?_
        have hcon : ∀ e ∈ univ.filter (fun e : Pairs n => e.1.1 = i),
            (u2Term q e x) ^ 2 =
            (∑ e' ∈ univ.filter (fun e' : Pairs n => e'.1.2 = i), zEdge q (x e')) ^ 2 :=
          fun e he => by simp [u2Term, s2Slice, (mem_filter.mp he).2]
        rw [sum_congr rfl hcon, sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hc : (univ.filter (fun e : Pairs n => e.1.1 = i)).card ≤ n :=
          (card_le_card_of_injOn (fun e => e.1.2) (fun _ _ => mem_univ _)
            (fun e1 h1 e2 h2 h => Subtype.ext (Prod.ext
              ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm) h))).trans (by simp)
        exact_mod_cast hc
      have hdiv := div_le_div_of_nonneg_right hsub (show (0 : ℝ) ≤ 4 * (n : ℝ) ^ 2 by positivity)
      refine (le_of_eq (by ring)).trans (hdiv.trans (le_of_eq ?_))
      have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'; field_simp
    refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hle2 x))
      (berWeight_nonneg hq0.le hq1.le x)).trans ?_
    exact disjoint_slices_univ hn hq0.le hq1.le univ (by simp)
      (fun i => univ.filter fun e' : Pairs n => e'.1.2 = i) (fun _ _ => 1)
      (fun i1 _ i2 _ hne => disjoint_filter.mpr fun e' _ h1 h2 => hne (h1.symm.trans h2))
      (fun i _ => (card_le_card_of_injOn (fun e' => e'.1.1) (fun _ _ => mem_univ _)
        (fun e1 h1 e2 h2 h => Subtype.ext (Prod.ext h
          ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)))).trans (by simp))
      (fun _ _ _ _ => by norm_num)
  · -- Term 3: u3Term, average over i = e.1.1 : Fin n, disjoint slices across j > i
    simp_rw [hsimp4]
    have hpart : ∀ x : Pairs n → Bool,
        (∑ e : Pairs n, (u3Term q e x) ^ 2) / (4 * (n : ℝ)) =
        ∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => i < j),
          (∑ e' ∈ univ.filter (fun e' : Pairs n => e'.1.1 < i ∧ e'.1.2 = j),
            (1 : ℝ) * zEdge q (x e')) ^ 2 / (4 * (n : ℝ)) := by
      intro x; simp_rw [one_mul, ← sum_div, sum_div]
      rw [← sum_fiberwise_of_maps_to (g := fun e : Pairs n => e.1.1) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun i _ => ?_
      refine sum_bij (fun e _ => e.1.2)
        (fun e he => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2 ▸ e.2⟩)
        (fun e1 h1 e2 h2 h => Subtype.ext (Prod.ext
          ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm) h))
        (fun j hj => ⟨⟨(i, j), (mem_filter.mp hj).2⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
        (fun e he => by simp [u3Term, s3Slice, (mem_filter.mp he).2])
    calc _ ≤ ∑ x : Pairs n → Bool, berWeight q x *
            ((1 / (n : ℝ)) * ∑ i : Fin n, Real.exp (∑ j ∈ univ.filter (fun j : Fin n => i < j),
              (∑ e' ∈ univ.filter (fun e' : Pairs n => e'.1.1 < i ∧ e'.1.2 = j),
                (1 : ℝ) * zEdge q (x e')) ^ 2 / (4 * (n : ℝ)))) := by
          refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (berWeight_nonneg hq0.le hq1.le x)
          rw [hpart x]; exact exp_avg_fin hn _
      _ = (1 / (n : ℝ)) * ∑ i : Fin n, ∑ x : Pairs n → Bool, berWeight q x *
            Real.exp (∑ j ∈ univ.filter (fun j : Fin n => i < j),
              (∑ e' ∈ univ.filter (fun e' : Pairs n => e'.1.1 < i ∧ e'.1.2 = j),
                (1 : ℝ) * zEdge q (x e')) ^ 2 / (4 * (n : ℝ))) := by
          simp_rw [← mul_assoc, mul_comm (berWeight q _) (1 / (n : ℝ)), mul_assoc, ← mul_sum,
            mul_sum]; rw [sum_comm]
      _ ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, (2 : ℝ) ^ n := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
          exact disjoint_slices_univ hn hq0.le hq1.le _
            ((card_filter_le _ _).trans (by simp))
            (fun j => univ.filter fun e' : Pairs n => e'.1.1 < i ∧ e'.1.2 = j)
            (fun _ _ => 1)
            (fun j1 _ j2 _ hne => disjoint_filter.mpr fun e' _ h1 h2 => hne (h1.2.symm.trans h2.2))
            (fun j _ => (card_le_card_of_injOn (fun e' => e'.1.1) (fun _ _ => mem_univ _)
              (fun e1 h1 e2 h2 h => Subtype.ext (Prod.ext h
                ((mem_filter.mp h1).2.2.trans (mem_filter.mp h2).2.2.symm)))).trans (by simp))
            (fun _ _ _ _ => by norm_num)
      _ = (2 : ℝ) ^ n := by simp [hnpos.ne']
  · -- Term 4: u4Clean, average over i = e.1.1 : Fin n, condition on {e' | e'.1.2 ≤ i},
    -- then apply disjoint_slices_le on A = {e' | i < e'.1.2} across j > i!
    simp_rw [hsimp4]
    let Sj : Fin n → Fin n → Finset (Pairs n) :=
      fun i j => univ.filter fun e' : Pairs n => e'.1.1 < i ∧ e'.1.2 = j
    have hpart : ∀ x : Pairs n → Bool,
        (∑ e : Pairs n, (u4Clean q e x) ^ 2) / (4 * (n : ℝ)) =
        ∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => i < j),
          (∑ e' ∈ Sj i j,
            (if hki : e'.1.1 < i then zEdge q (x ⟨(e'.1.1, i), hki⟩) else 0) *
              zEdge q (x e')) ^ 2 / (4 * (n : ℝ)) := by
      intro x; simp_rw [← sum_div, sum_div]
      rw [← sum_fiberwise_of_maps_to (g := fun e : Pairs n => e.1.1) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun i _ => ?_
      refine sum_bij (fun e _ => e.1.2)
        (fun e he => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2 ▸ e.2⟩)
        (fun e1 h1 e2 h2 h => Subtype.ext (Prod.ext
          ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm) h))
        (fun j hj => ⟨⟨(i, j), (mem_filter.mp hj).2⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
        (fun e he => ?_)
      rcases e with ⟨⟨i', j⟩, hij⟩
      have hi : i' = i := (mem_filter.mp he).2
      subst hi
      congr 2; unfold u4Clean
      refine sum_bij (fun k _ => ⟨(k.1, j), lt_trans k.2 hij⟩)
        (fun k _ => mem_filter.mpr ⟨mem_univ _, k.2, rfl⟩)
        (fun k1 _ k2 _ h => Subtype.ext (congrArg (fun e' : Pairs n => e'.1.1) h))
        (fun e' he' => by
          obtain ⟨hk, hj'⟩ := (mem_filter.mp he').2
          refine ⟨⟨e'.1.1, hk⟩, mem_univ _, ?_⟩
          exact Subtype.ext (Prod.ext rfl hj'.symm))
        (fun k _ => by simp [k.2])
    have hper_i := fun i : Fin n => quad_var_term4_per_i hn hq0.le hq1.le i
    calc _ ≤ ∑ x : Pairs n → Bool, berWeight q x *
            ((1 / (n : ℝ)) * ∑ i : Fin n, Real.exp (∑ j ∈ univ.filter (fun j : Fin n => i < j),
              (∑ e' ∈ Sj i j,
                (if hki : e'.1.1 < i then zEdge q (x ⟨(e'.1.1, i), hki⟩) else 0) *
                  zEdge q (x e')) ^ 2 / (4 * (n : ℝ)))) := by
          refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (berWeight_nonneg hq0.le hq1.le x)
          rw [hpart x]; exact exp_avg_fin hn _
      _ = (1 / (n : ℝ)) * ∑ i : Fin n, ∑ x : Pairs n → Bool, berWeight q x *
            Real.exp (∑ j ∈ univ.filter (fun j : Fin n => i < j),
              (∑ e' ∈ Sj i j,
                (if hki : e'.1.1 < i then zEdge q (x ⟨(e'.1.1, i), hki⟩) else 0) *
                  zEdge q (x e')) ^ 2 / (4 * (n : ℝ))) := by
          simp_rw [← mul_assoc, mul_comm (berWeight q _) (1 / (n : ℝ)), mul_assoc, ← mul_sum,
            mul_sum]; rw [sum_comm]
      _ ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, (2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hper_i i) (by positivity)
      _ = (2 : ℝ) ^ n := by simp [hnpos.ne']

lemma goodDeg_sum_le {n : ℕ} (hn : 2 ≤ n) {h u₂ : ℝ}
    (hu₂_gt : 199 / 200 < u₂) (hu₂_lt : u₂ < 1)
    (heps : 1 - u₂ ≤ Real.exp (-59)) (hdu₂ : fDeriv h u₂ = 0)
    (hfu₂_nn : 0 ≤ freeEnergy 90 h u₂) :
    ∑ G ∈ univ.filter (fun G : Graph n => isGoodDeg G), weight 90 h G ≤
      Real.exp ((n : ℝ) ^ 2 * freeEnergy 90 h u₂ - 28 * (n : ℝ) + 17000) := by
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hu₂0 : 0 < u₂ := by linarith
  have h1u : 0 < 1 - u₂ := by linarith
  have hstat : Real.log u₂ - Real.log (1 - u₂) = 90 * u₂ ^ 2 + h := by
    unfold fDeriv at hdu₂; linarith
  -- Change of measure to G(n, u₂)
  let a1 : (Pairs n → Bool) → ℝ := fun x => -(180 * u₂ ^ 2 / (n : ℝ)) * ∑ e : Pairs n, zEdge u₂ (x e)
  let phi : (Pairs n → Bool) → ℝ := fun x => ∑ e : Pairs n, wCoeff u₂ e x * zEdge u₂ (x e)
  have hweight_eq : ∀ G : Graph n,
      let x := graphEquivCfg n G
      weight 90 h G =
        Real.exp ((n : ℝ) ^ 2 * freeEnergy 90 h u₂ -
          (n : ℝ) * (freeEnergy 90 h u₂ + 30 * u₂ ^ 3) + 30 * u₂ ^ 3) *
        (berWeight u₂ x * Real.exp (a1 x + phi x)) := by
    intro G x
    have hber : berWeight u₂ x = Real.exp ((cfgEdges x : ℝ) * (Real.log u₂ - Real.log (1 - u₂)) +
        (Fintype.card (Pairs n) : ℝ) * Real.log (1 - u₂)) := by
      unfold berWeight
      have hpos : ∀ e : Pairs n, (if x e then u₂ else 1 - u₂) =
          Real.exp (indBool (x e) * (Real.log u₂ - Real.log (1 - u₂)) + Real.log (1 - u₂)) := by
        intro e; cases x e <;> simp [indBool, Real.exp_log hu₂0, Real.exp_log h1u]
      simp_rw [hpos, ← Real.exp_sum, sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul]
      have hce : ∑ e : Pairs n, indBool (x e) = (cfgEdges x : ℝ) := by
        unfold cfgEdges indBool; rw [← sum_filter]; simp
      rw [hce]
    rw [hber, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    unfold weight; rw [edges_eq_cfgEdges, triangles_eq_cfgTriangles]
    congr 1
    -- Expand cfgTriangles x in zEdge u₂
    have htri_exp : cfgTriangles x =
        (Fintype.card (Triples n) : ℝ) * u₂ ^ 3 +
        u₂ ^ 2 * ((n : ℝ) - 2) * (∑ e : Pairs n, zEdge u₂ (x e)) +
        u₂ * (∑ t : Triples n,
          (zEdge u₂ (x (triEdge12 t)) * zEdge u₂ (x (triEdge13 t)) +
           zEdge u₂ (x (triEdge12 t)) * zEdge u₂ (x (triEdge23 t)) +
           zEdge u₂ (x (triEdge13 t)) * zEdge u₂ (x (triEdge23 t)))) +
        (∑ t : Triples n,
          zEdge u₂ (x (triEdge12 t)) * zEdge u₂ (x (triEdge13 t)) * zEdge u₂ (x (triEdge23 t))) := by
      have hpt_t : ∀ t : Triples n,
          indBool (x (triEdge12 t)) * indBool (x (triEdge13 t)) * indBool (x (triEdge23 t)) =
          u₂ ^ 3 +
          u₂ ^ 2 * (zEdge u₂ (x (triEdge12 t)) + zEdge u₂ (x (triEdge13 t)) + zEdge u₂ (x (triEdge23 t))) +
          u₂ * (zEdge u₂ (x (triEdge12 t)) * zEdge u₂ (x (triEdge13 t)) +
                zEdge u₂ (x (triEdge12 t)) * zEdge u₂ (x (triEdge23 t)) +
                zEdge u₂ (x (triEdge13 t)) * zEdge u₂ (x (triEdge23 t))) +
          zEdge u₂ (x (triEdge12 t)) * zEdge u₂ (x (triEdge13 t)) * zEdge u₂ (x (triEdge23 t)) := by
        intro t; simp only [zEdge]; ring
      have hlin_t : ∑ t : Triples n,
          (zEdge u₂ (x (triEdge12 t)) + zEdge u₂ (x (triEdge13 t)) + zEdge u₂ (x (triEdge23 t))) =
          ((n : ℝ) - 2) * ∑ e : Pairs n, zEdge u₂ (x e) := by
        have hcount : ∀ e : Pairs n,
            ((univ.filter (fun t : Triples n => triEdge12 t = e)).card : ℝ) +
            ((univ.filter (fun t : Triples n => triEdge13 t = e)).card : ℝ) +
            ((univ.filter (fun t : Triples n => triEdge23 t = e)).card : ℝ) = (n : ℝ) - 2 := by
          intro e
          let S1 := univ.filter (fun k : Fin n => e.1.2 < k)
          let S2 := univ.filter (fun k : Fin n => e.1.1 < k ∧ k < e.1.2)
          let S3 := univ.filter (fun k : Fin n => k < e.1.1)
          have c1 : (univ.filter (fun t : Triples n => triEdge12 t = e)).card = S1.card :=
            card_bij (fun t _ => t.1.2.2)
              (fun t ht => mem_filter.mpr ⟨mem_univ _, (congrArg (fun p : Pairs n => p.1.2) (mem_filter.mp ht).2) ▸ t.2.2⟩)
              (fun t1 h1 t2 h2 hk => by
                have e1 := (mem_filter.mp h1).2; have e2 := (mem_filter.mp h2).2
                have p1 := Prod.mk.inj (show (t1.1.1, t1.1.2.1) = (t2.1.1, t2.1.2.1) from congrArg Subtype.val (e1.trans e2.symm))
                exact Subtype.ext (Prod.ext p1.1 (Prod.ext p1.2 hk)))
              (fun k hk => ⟨⟨(e.1.1, e.1.2, k), e.2, (mem_filter.mp hk).2⟩,
                mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
          have c2 : (univ.filter (fun t : Triples n => triEdge13 t = e)).card = S2.card :=
            card_bij (fun t _ => t.1.2.1)
              (fun t ht => by
                have he' : (t.1.1, t.1.2.2) = (e.1.1, e.1.2) := congrArg Subtype.val (mem_filter.mp ht).2
                have he1 : t.1.1 = e.1.1 := (Prod.mk.inj he').1
                have he2 : t.1.2.2 = e.1.2 := (Prod.mk.inj he').2
                exact mem_filter.mpr ⟨mem_univ _, he1 ▸ t.2.1, he2 ▸ t.2.2⟩)
              (fun t1 h1 t2 h2 hk => by
                have p1 := Prod.mk.inj (show (t1.1.1, t1.1.2.2) = (t2.1.1, t2.1.2.2) from congrArg Subtype.val ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm))
                exact Subtype.ext (Prod.ext p1.1 (Prod.ext hk p1.2)))
              (fun k hk => ⟨⟨(e.1.1, k, e.1.2), (mem_filter.mp hk).2.1, (mem_filter.mp hk).2.2⟩,
                mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
          have c3 : (univ.filter (fun t : Triples n => triEdge23 t = e)).card = S3.card :=
            card_bij (fun t _ => t.1.1)
              (fun t ht => mem_filter.mpr ⟨mem_univ _, (congrArg (fun p : Pairs n => p.1.1) (mem_filter.mp ht).2) ▸ t.2.1⟩)
              (fun t1 h1 t2 h2 hk => by
                have p1 := Prod.mk.inj (show (t1.1.2.1, t1.1.2.2) = (t2.1.2.1, t2.1.2.2) from congrArg Subtype.val ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm))
                exact Subtype.ext (Prod.ext hk (Prod.ext p1.1 p1.2)))
              (fun k hk => ⟨⟨(k, e.1.1, e.1.2), (mem_filter.mp hk).2, e.2⟩,
                mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
          have htot : S1.card + S2.card + S3.card = n - 2 := by
            have d12 : Disjoint S1 S2 := disjoint_filter.mpr fun k _ h1 h2 => lt_asymm h1 h2.2
            have d13 : Disjoint S1 S3 := disjoint_filter.mpr fun k _ h1 h2 => lt_asymm h1 (lt_trans h2 e.2)
            have d23 : Disjoint S2 S3 := disjoint_filter.mpr fun k _ h1 h2 => lt_asymm h1.1 h2
            have hun : S1 ∪ S2 ∪ S3 = (univ.erase e.1.1).erase e.1.2 := by
              ext k; simp only [mem_union, S1, S2, S3, mem_filter, mem_univ, true_and, mem_erase]
              constructor
              · rintro ((h | ⟨h1, h2⟩) | h)
                · exact ⟨(ne_of_lt h).symm, (ne_of_lt (lt_trans e.2 h)).symm, trivial⟩
                · exact ⟨ne_of_lt h2, (ne_of_lt h1).symm, trivial⟩
                · exact ⟨ne_of_lt (lt_trans h e.2), ne_of_lt h, trivial⟩
              · rintro ⟨hk2, hk1, _⟩
                rcases lt_or_gt_of_ne hk1 with h1 | h1
                · exact Or.inr h1
                · rcases lt_or_gt_of_ne hk2 with h2 | h2
                  · exact Or.inl (Or.inr ⟨h1, h2⟩)
                  · exact Or.inl (Or.inl h2)
            rw [← card_union_of_disjoint d12, ← card_union_of_disjoint (disjoint_union_left.mpr ⟨d13, d23⟩),
              hun, card_erase_of_mem (mem_erase.mpr ⟨(ne_of_lt e.2).symm, mem_univ _⟩),
              card_erase_of_mem (mem_univ _), card_fin]; omega
          rw [c1, c2, c3]
          have : (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) = ((n - 2 : ℕ) : ℝ) := by
            exact_mod_cast htot
          rw [this, Nat.cast_sub hn]; norm_num
        simp_rw [sum_add_distrib]
        have hf1 : ∀ (proj : Triples n → Pairs n),
            ∑ t : Triples n, zEdge u₂ (x (proj t)) =
            ∑ e : Pairs n, ((univ.filter (fun t : Triples n => proj t = e)).card : ℝ) * zEdge u₂ (x e) := by
          intro proj
          rw [← sum_fiberwise_of_maps_to (g := proj) (fun _ _ => mem_univ _)]
          refine sum_congr rfl fun e _ => by
            rw [sum_congr rfl (fun t ht => by rw [(mem_filter.mp ht).2]), sum_const, nsmul_eq_mul]
        rw [hf1 triEdge12, hf1 triEdge13, hf1 triEdge23, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun e _ => by rw [← add_mul, ← add_mul, hcount e]
      unfold cfgTriangles
      simp_rw [hpt_t, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, hlin_t]
      simp_rw [← sum_add_distrib]; ring
    have hedge_exp : (cfgEdges x : ℝ) =
        (Fintype.card (Pairs n) : ℝ) * u₂ + ∑ e : Pairs n, zEdge u₂ (x e) := by
      have : ∑ e : Pairs n, zEdge u₂ (x e) = (cfgEdges x : ℝ) - (Fintype.card (Pairs n) : ℝ) * u₂ := by
        simp only [zEdge, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
        congr 1; unfold cfgEdges indBool; rw [← sum_filter]; simp
      linarith
    have hphi_eq := (phi_eq_martingale u₂ x).symm
    have htri_const : 90 / (n : ℝ) * ((Fintype.card (Triples n) : ℝ) * u₂ ^ 3) =
        15 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * u₂ ^ 3 := by
      have h6 := six_mul_card_triples n
      have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
      field_simp; nlinarith [h6]
    rw [htri_exp, hstat, hedge_exp]
    dsimp only [a1, phi]
    rw [hphi_eq, card_pairs_real, freeEnergy_90]
    unfold binEnt
    have hlog_sub : Real.log u₂ = 90 * u₂ ^ 2 + h + Real.log (1 - u₂) := by linarith [hstat]
    have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
    have hlin_c : 90 / (n : ℝ) * (u₂ ^ 2 * ((n : ℝ) - 2) * ∑ e : Pairs n, zEdge u₂ (x e)) -
        90 * u₂ ^ 2 * ∑ e : Pairs n, zEdge u₂ (x e) =
        -(180 * u₂ ^ 2 / (n : ℝ)) * ∑ e : Pairs n, zEdge u₂ (x e) := by field_simp; ring
    have h90_dist : 90 / (n : ℝ) *
        ((Fintype.card (Triples n) : ℝ) * u₂ ^ 3 +
         u₂ ^ 2 * ((n : ℝ) - 2) * (∑ e : Pairs n, zEdge u₂ (x e)) +
         u₂ * (∑ t : Triples n,
           (zEdge u₂ (x (triEdge12 t)) * zEdge u₂ (x (triEdge13 t)) +
            zEdge u₂ (x (triEdge12 t)) * zEdge u₂ (x (triEdge23 t)) +
            zEdge u₂ (x (triEdge13 t)) * zEdge u₂ (x (triEdge23 t)))) +
         (∑ t : Triples n,
           zEdge u₂ (x (triEdge12 t)) * zEdge u₂ (x (triEdge13 t)) * zEdge u₂ (x (triEdge23 t)))) =
        15 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * u₂ ^ 3 +
        90 / (n : ℝ) * (u₂ ^ 2 * ((n : ℝ) - 2) * ∑ e : Pairs n, zEdge u₂ (x e)) +
        (90 * u₂ / (n : ℝ)) * (∑ t : Triples n,
           (zEdge u₂ (x (triEdge12 t)) * zEdge u₂ (x (triEdge13 t)) +
            zEdge u₂ (x (triEdge12 t)) * zEdge u₂ (x (triEdge23 t)) +
            zEdge u₂ (x (triEdge13 t)) * zEdge u₂ (x (triEdge23 t)))) +
        (90 / (n : ℝ)) * (∑ t : Triples n,
           zEdge u₂ (x (triEdge12 t)) * zEdge u₂ (x (triEdge13 t)) * zEdge u₂ (x (triEdge23 t))) := by
      rw [← htri_const]; ring
    rw [h90_dist, hlog_sub]
    linarith [hlin_c]
  -- Bound E[1_good exp(a1 + phi)]
  let GoodCfg := univ.filter (fun x : Pairs n → Bool => isGoodDeg ((graphEquivCfg n).symm x))
  have hsum_cfg : ∑ G ∈ univ.filter (fun G : Graph n => isGoodDeg G), weight 90 h G =
      Real.exp ((n : ℝ) ^ 2 * freeEnergy 90 h u₂ -
        (n : ℝ) * (freeEnergy 90 h u₂ + 30 * u₂ ^ 3) + 30 * u₂ ^ 3) *
      ∑ x ∈ GoodCfg, berWeight u₂ x * Real.exp (a1 x + phi x) := by
    simp_rw [hweight_eq, ← mul_sum]
    congr 1
    refine sum_bij (fun G _ => graphEquivCfg n G)
      (fun G hG => by simp [GoodCfg, (mem_filter.mp hG).2])
      (fun _ _ _ _ h => (graphEquivCfg n).injective h)
      (fun x hx => ⟨(graphEquivCfg n).symm x, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩,
        Equiv.apply_symm_apply _ _⟩)
      (fun _ _ => rfl)
  rw [hsum_cfg]
  -- CS #1: separate a1 and phi
  have ha1_mgf : ∑ x ∈ GoodCfg, berWeight u₂ x * Real.exp (2 * a1 x) ≤ Real.exp 32400 := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
      mul_nonneg (berWeight_nonneg hu₂0.le hu₂_lt.le x) (Real.exp_pos _).le).trans ?_
    set lam := -(360 * u₂ ^ 2 / (n : ℝ))
    have hfac : ∀ x : Pairs n → Bool, berWeight u₂ x * Real.exp (2 * a1 x) =
        ∏ e : Pairs n, (if x e then u₂ else 1 - u₂) * Real.exp (lam * ((1 : ℝ) * zEdge u₂ (x e))) := by
      intro x; dsimp [a1, berWeight]
      rw [show 2 * (-(180 * u₂ ^ 2 / (n : ℝ)) * ∑ e : Pairs n, zEdge u₂ (x e)) =
        ∑ e : Pairs n, lam * ((1 : ℝ) * zEdge u₂ (x e)) by rw [← mul_sum]; simp [lam]; ring,
        Real.exp_sum, prod_mul_distrib]
    simp_rw [hfac]
    rw [sum_berWeight_prod u₂ (fun _ b => Real.exp (lam * ((1 : ℝ) * zEdge u₂ b)))]
    calc _ ≤ ∏ _e : Pairs n, Real.exp (lam ^ 2 / 2) :=
          prod_le_prod (fun _ _ => by positivity)
            (fun _ _ => ber_mgf_le hu₂0.le hu₂_lt.le (by norm_num) lam)
      _ = Real.exp ((Fintype.card (Pairs n) : ℝ) * (lam ^ 2 / 2)) := by
          rw [prod_const, card_univ, ← Real.exp_nat_mul]
      _ ≤ Real.exp 32400 := by
          apply Real.exp_le_exp.mpr
          rw [card_pairs_real]; dsimp [lam]
          have hu4 : u₂ ^ 4 ≤ 1 := by
            have : u₂ ^ 2 ≤ 1 := by nlinarith
            nlinarith [sq_nonneg u₂]
          have hNle : ((n : ℝ) ^ 2 - (n : ℝ)) / 2 ≤ (n : ℝ) ^ 2 / 2 := by linarith
          calc ((n : ℝ) ^ 2 - (n : ℝ)) / 2 * ((-(360 * u₂ ^ 2 / (n : ℝ))) ^ 2 / 2)
              ≤ ((n : ℝ) ^ 2 / 2) * ((-(360 * u₂ ^ 2 / (n : ℝ))) ^ 2 / 2) :=
                mul_le_mul_of_nonneg_right hNle (by positivity)
            _ = 32400 * u₂ ^ 4 := by field_simp; ring
            _ ≤ 32400 := by linarith
  -- CS #2 on GoodCfg: separate supermartingale and quadratic variation
  have hphi_mgf : ∑ x ∈ GoodCfg, berWeight u₂ x * Real.exp (2 * phi x) ≤
      Real.sqrt ((2 : ℝ) ^ n) := by
    let sm : (Pairs n → Bool) → ℝ := fun x => (1 / 2 : ℝ) * ∑ e : Pairs n,
      (clamp12 (4 * wCoeff u₂ e x) * zEdge u₂ (x e) -
       Real.exp 12 * (1 - u₂) * (4 * wCoeff u₂ e x) ^ 2)
    let qv : (Pairs n → Bool) → ℝ := fun x =>
      8 * Real.exp 12 * (1 - u₂) * ∑ e : Pairs n, (wCoeff u₂ e x) ^ 2
    have hsplit_phi : ∀ x ∈ GoodCfg, 2 * phi x = sm x + qv x := by
      intro x hx
      have hgood : isGoodDeg ((graphEquivCfg n).symm x) := (mem_filter.mp hx).2
      have hcl : ∀ e : Pairs n, clamp12 (4 * wCoeff u₂ e x) = 4 * wCoeff u₂ e x := by
        intro e; apply clamp12_eq_of_abs_le
        have := abs_wCoeff_le_three hn1 hu₂0 hu₂_lt heps hgood e
        rw [Equiv.apply_symm_apply] at this
        rw [abs_mul, show |(4 : ℝ)| = 4 by norm_num]; linarith
      dsimp [phi, sm, qv]
      simp_rw [hcl, sum_sub_distrib, ← mul_sum]
      have : ∀ e : Pairs n, (4 * wCoeff u₂ e x) ^ 2 = 16 * (wCoeff u₂ e x) ^ 2 := fun _ => by ring
      simp_rw [this, ← mul_sum]; simp_rw [mul_assoc, ← mul_sum]; ring
    have heq_s : ∑ x ∈ GoodCfg, berWeight u₂ x * Real.exp (2 * phi x) =
        ∑ x ∈ GoodCfg, berWeight u₂ x * Real.exp (sm x + qv x) :=
      sum_congr rfl fun x hx => by rw [hsplit_phi x hx]
    rw [heq_s]
    have hsm_le : ∑ x ∈ GoodCfg, berWeight u₂ x * Real.exp (2 * sm x) ≤ 1 := by
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
        mul_nonneg (berWeight_nonneg hu₂0.le hu₂_lt.le x) (Real.exp_pos _).le).trans ?_
      have : ∀ x, 2 * sm x = ∑ e : Pairs n,
          (clamp12 (4 * wCoeff u₂ e x) * zEdge u₂ (x e) -
           Real.exp 12 * (1 - u₂) * (4 * wCoeff u₂ e x) ^ 2) := fun _ => by dsimp [sm]; ring
      simp_rw [this]
      exact supermartingale_univ_le_one hu₂0 hu₂_lt
    have hqv_le : ∑ x ∈ GoodCfg, berWeight u₂ x * Real.exp (2 * qv x) ≤ (2 : ℝ) ^ n := by
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
        mul_nonneg (berWeight_nonneg hu₂0.le hu₂_lt.le x) (Real.exp_pos _).le).trans ?_
      have : ∀ x, 2 * qv x = 16 * Real.exp 12 * (1 - u₂) * ∑ e : Pairs n, (wCoeff u₂ e x) ^ 2 :=
        fun _ => by dsimp [qv]; ring
      simp_rw [this]
      exact quad_var_mgf_le hn1 hu₂0 hu₂_lt heps
    calc _ ≤ Real.sqrt (∑ x ∈ GoodCfg, berWeight u₂ x * Real.exp (2 * sm x)) *
             Real.sqrt (∑ x ∈ GoodCfg, berWeight u₂ x * Real.exp (2 * qv x)) :=
          exp_cs2 GoodCfg (berWeight u₂) sm qv fun x _ => berWeight_nonneg hu₂0.le hu₂_lt.le x
      _ ≤ Real.sqrt 1 * Real.sqrt ((2 : ℝ) ^ n) :=
          mul_le_mul (Real.sqrt_le_sqrt hsm_le) (Real.sqrt_le_sqrt hqv_le)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt ((2 : ℝ) ^ n) := by simp
  have h2n_exp : Real.sqrt (Real.sqrt ((2 : ℝ) ^ n)) ≤ Real.exp ((n : ℝ)) := by
    have h1 : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
      calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n :=
            pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt]) n
        _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul]; simp
    have hge1 : (1 : ℝ) ≤ Real.exp (n : ℝ) := Real.one_le_exp hnpos.le
    have hs1 : Real.sqrt ((2 : ℝ) ^ n) ≤ Real.exp (n : ℝ) :=
      (Real.sqrt_le_sqrt h1).trans (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
    exact (Real.sqrt_le_sqrt hs1).trans (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
  have hcs1 : ∑ x ∈ GoodCfg, berWeight u₂ x * Real.exp (a1 x + phi x) ≤
      Real.exp (16200 + (n : ℝ)) := by
    calc _ ≤ Real.sqrt (∑ x ∈ GoodCfg, berWeight u₂ x * Real.exp (2 * a1 x)) *
             Real.sqrt (∑ x ∈ GoodCfg, berWeight u₂ x * Real.exp (2 * phi x)) :=
          exp_cs2 GoodCfg (berWeight u₂) a1 phi fun x _ => berWeight_nonneg hu₂0.le hu₂_lt.le x
      _ ≤ Real.sqrt (Real.exp 32400) * Real.sqrt (Real.sqrt ((2 : ℝ) ^ n)) :=
          mul_le_mul (Real.sqrt_le_sqrt ha1_mgf) (Real.sqrt_le_sqrt hphi_mgf)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ ≤ Real.exp 16200 * Real.exp (n : ℝ) := by
          have : Real.sqrt (Real.exp 32400) = Real.exp 16200 := by
            rw [show (32400 : ℝ) = 16200 + 16200 by norm_num, Real.exp_add,
              Real.sqrt_mul_self (Real.exp_pos _).le]
          rw [this]; exact mul_le_mul_of_nonneg_left h2n_exp (Real.exp_pos _).le
      _ = Real.exp (16200 + (n : ℝ)) := (Real.exp_add _ _).symm
  calc _ ≤ Real.exp ((n : ℝ) ^ 2 * freeEnergy 90 h u₂ -
            (n : ℝ) * (freeEnergy 90 h u₂ + 30 * u₂ ^ 3) + 30 * u₂ ^ 3) *
           Real.exp (16200 + (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hcs1 (Real.exp_pos _).le
    _ = Real.exp ((n : ℝ) ^ 2 * freeEnergy 90 h u₂ -
          (n : ℝ) * (freeEnergy 90 h u₂ + 30 * u₂ ^ 3) + 30 * u₂ ^ 3 + 16200 + (n : ℝ)) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp ((n : ℝ) ^ 2 * freeEnergy 90 h u₂ - 28 * (n : ℝ) + 17000) := by
        apply Real.exp_le_exp.mpr
        have hu3_lb : (29 : ℝ) ≤ 30 * u₂ ^ 3 := by
          have : (199 / 200 : ℝ) ^ 3 ≤ u₂ ^ 3 :=
            pow_le_pow_left₀ (by norm_num) hu₂_gt.le 3
          linarith
        have hu3_ub : 30 * u₂ ^ 3 ≤ 30 := by
          have : u₂ ^ 3 ≤ 1 := pow_le_one₀ hu₂0.le hu₂_lt.le
          linarith
        have hcoef : 29 ≤ freeEnergy 90 h u₂ + 30 * u₂ ^ 3 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hcoef hnpos.le]

/-! ### Part D: Bounded continuous test function and final refutation -/

def testFun : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun t => max 0 (min 1 (4 * (t - 1 / 4))),
     continuous_const.max (continuous_const.min (continuous_const.mul (continuous_id.sub continuous_const)))⟩
    2
    (fun x y => by
      have hx0 : (0 : ℝ) ≤ max 0 (min 1 (4 * (x - 1 / 4))) := le_max_left _ _
      have hx1 : max 0 (min 1 (4 * (x - 1 / 4))) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
      have hy0 : (0 : ℝ) ≤ max 0 (min 1 (4 * (y - 1 / 4))) := le_max_left _ _
      have hy1 : max 0 (min 1 (4 * (y - 1 / 4))) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
      change |max (0 : ℝ) (min 1 (4 * (x - 1 / 4))) - max 0 (min 1 (4 * (y - 1 / 4)))| ≤ 2
      rw [abs_le]; constructor <;> linarith)

lemma tendsto_expectation_zero {h u₁ u₂ : ℝ}
    (hh0 : hLo ≤ h) (hh1 : h ≤ hHi)
    (hu₁0 : 0 < u₁) (hu₁1 : u₁ < 1 / 16)
    (hu₂_gt : 199 / 200 < u₂) (hu₂_lt : u₂ < 1)
    (heps : 1 - u₂ ≤ Real.exp (-59)) (hdu₂ : fDeriv h u₂ = 0)
    (hfu₁_nn : 0 ≤ freeEnergy 90 h u₁) (hfu₁_ub : freeEnergy 90 h u₁ ≤ Real.exp (-28))
    (hfeq : freeEnergy 90 h u₁ = freeEnergy 90 h u₂) :
    Tendsto (fun n : ℕ => expectation 90 h (fun G : Graph n => testFun (triangleDensity G)))
      atTop (𝓝 0) := by
  let bound : ℕ → ℝ := fun n =>
    (n : ℝ) ^ 2 * Real.exp (-(8 : ℝ) * (1 / 1000000 : ℝ) * (n : ℝ) ^ 2 + 16 * (n : ℝ)) +
    2 * Real.exp (-27 * (n : ℝ) + 17000)
  have hbd_zero : Tendsto bound atTop (𝓝 0) := by
    rw [show (0 : ℝ) = 0 + 2 * 0 by ring]
    refine Tendsto.add ?_ (tendsto_const_nhds.mul ?_)
    · -- For large n, -(8e-6) * n^2 + 16 * n ≤ -n, and n^2 * exp (-n) → 0
      have hdom : ∀ᶠ n : ℕ in atTop,
          (n : ℝ) ^ 2 * Real.exp (-(8 : ℝ) * (1 / 1000000 : ℝ) * (n : ℝ) ^ 2 + 16 * (n : ℝ)) ≤
          24 / (n : ℝ) := by
        filter_upwards [eventually_ge_atTop (3000000 : ℕ)] with n hn
        have hnr : (3000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
        have hexp_arg : -(8 : ℝ) * (1 / 1000000 : ℝ) * (n : ℝ) ^ 2 + 16 * (n : ℝ) ≤ -(n : ℝ) := by
          have : (17 : ℝ) ≤ (8 : ℝ) * (1 / 1000000 : ℝ) * (n : ℝ) := by linarith
          nlinarith
        have hpow3 : (n : ℝ) ^ 3 / 6 ≤ Real.exp (n : ℝ) := by
          have := Real.sum_le_exp_of_nonneg hnpos.le 4
          simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
        calc (n : ℝ) ^ 2 * Real.exp (-(8 : ℝ) * (1 / 1000000 : ℝ) * (n : ℝ) ^ 2 + 16 * (n : ℝ))
            ≤ (n : ℝ) ^ 2 * Real.exp (-(n : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (sq_nonneg _)
          _ = (n : ℝ) ^ 2 / Real.exp (n : ℝ) := by rw [Real.exp_neg, div_eq_mul_inv]
          _ ≤ 24 / (n : ℝ) := by
              rw [div_le_div_iff₀ (Real.exp_pos _) hnpos]
              have : (n : ℝ) ^ 2 * (n : ℝ) = (n : ℝ) ^ 3 := by ring
              rw [this]; nlinarith [Real.exp_pos (n : ℝ)]
      refine squeeze_zero' (Eventually.of_forall fun n => by positivity) hdom ?_
      simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    · have : (fun n : ℕ => Real.exp (-27 * (n : ℝ) + 17000)) =
          fun n : ℕ => Real.exp 17000 * Real.exp (-(27 * (n : ℝ))) := by
        ext n; rw [← Real.exp_add]; congr 1; ring
      rw [this, show (0 : ℝ) = Real.exp 17000 * 0 by ring]
      exact tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)))
  refine squeeze_zero' ?_ ?_ hbd_zero
  · filter_upwards [eventually_ge_atTop 1] with n _
    unfold expectation
    refine div_nonneg (sum_nonneg fun G _ => mul_nonneg (Real.exp_pos _).le ?_)
      (sum_nonneg fun G _ => by unfold weight; positivity)
    exact le_max_left _ _
  · filter_upwards [eventually_ge_atTop 200] with n hn
    unfold expectation
    set N := Fintype.card (Pairs n)
    have hden_pos : 0 < ∑ G : Graph n, weight 90 h G :=
      lt_of_lt_of_le (Real.exp_pos _) (partition_lower_bound (by omega) hu₁0 hu₁1 hfu₁_ub)
    have hden := partition_lower_bound (n := n) (by omega) hu₁0 hu₁1 hfu₁_ub
    have hnum : ∑ G : Graph n, weight 90 h G * testFun (triangleDensity G) ≤
        ∑ G ∈ univ.filter (fun G : Graph n => N ≤ 3 * edges G ∧ 100000 * edges G ≤ 99999 * N),
          weight 90 h G +
        2 * ∑ G ∈ univ.filter (fun G : Graph n => isGoodDeg G), weight 90 h G := by
      have h1 : ∑ G : Graph n, weight 90 h G * testFun (triangleDensity G) ≤
          ∑ G ∈ univ.filter (fun G : Graph n => N ≤ 3 * edges G), weight 90 h G := by
        rw [sum_filter]
        refine sum_le_sum fun G _ => ?_
        have hw : 0 ≤ weight 90 h G := by unfold weight; positivity
        by_cases hd : 1 / 4 ≤ triangleDensity G
        · rw [if_pos (edges_ge_third_of_density (by omega) hd)]
          have hf1 : testFun (triangleDensity G) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
          exact mul_le_of_le_one_right hw hf1
        · have hf0 : testFun (triangleDensity G) = 0 := by
            show max (0 : ℝ) (min 1 (4 * (triangleDensity G - 1 / 4))) = 0
            rw [max_eq_left (le_trans (min_le_right _ _) (by linarith))]
          rw [hf0, mul_zero]; split_ifs <;> linarith
      have h2 : ∑ G ∈ univ.filter (fun G : Graph n => N ≤ 3 * edges G), weight 90 h G ≤
          ∑ G ∈ univ.filter (fun G : Graph n => N ≤ 3 * edges G ∧ 100000 * edges G ≤ 99999 * N),
            weight 90 h G +
          ∑ G ∈ univ.filter (fun G : Graph n => 99999 * N < 100000 * edges G), weight 90 h G := by
        rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
        refine sum_le_sum fun G _ => ?_
        have hw : 0 ≤ weight 90 h G := by unfold weight; positivity
        by_cases ha : N ≤ 3 * edges G <;> by_cases hb : 100000 * edges G ≤ 99999 * N
        · simp [ha, hb, not_lt.mpr hb]
        · simp [ha, hb, Nat.lt_of_not_ge hb]
        · simp [ha]; split_ifs <;> linarith
        · simp [ha, Nat.lt_of_not_ge hb, hw]
      have h3 : ∑ G ∈ univ.filter (fun G : Graph n => 99999 * N < 100000 * edges G), weight 90 h G ≤
          2 * ∑ G ∈ univ.filter (fun G : Graph n => isGoodDeg G), weight 90 h G := by
        have hsp : ∑ G ∈ univ.filter (fun G : Graph n => 99999 * N < 100000 * edges G), weight 90 h G =
            ∑ G ∈ univ.filter (fun G : Graph n => 99999 * N < 100000 * edges G ∧ isGoodDeg G), weight 90 h G +
            ∑ G ∈ univ.filter (fun G : Graph n => 99999 * N < 100000 * edges G ∧ ¬ isGoodDeg G), weight 90 h G := by
          rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
          refine sum_congr rfl fun G _ => by
            by_cases ha : 99999 * N < 100000 * edges G <;> by_cases hb : isGoodDeg G <;> simp [ha, hb]
        have hsub : ∑ G ∈ univ.filter (fun G : Graph n => 99999 * N < 100000 * edges G ∧ isGoodDeg G),
            weight 90 h G ≤ ∑ G ∈ univ.filter (fun G : Graph n => isGoodDeg G), weight 90 h G :=
          sum_le_sum_of_subset_of_nonneg (fun G hG => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hG).2.2⟩)
            (fun _ _ _ => by unfold weight; positivity)
        have hpr := peierls_sum_le hn hh0
        linarith
      linarith
    have hmid := mid_density_sum_le (n := n) (by omega) hh0 hh1
    have hgood := goodDeg_sum_le (n := n) (by omega) hu₂_gt hu₂_lt heps hdu₂ (hfeq ▸ hfu₁_nn)
    rw [← hfeq] at hgood
    calc (∑ G : Graph n, weight 90 h G * testFun (triangleDensity G)) / (∑ G : Graph n, weight 90 h G)
        ≤ ((n : ℝ) ^ 2 * Real.exp (-(8 : ℝ) * (1 / 1000000 : ℝ) * (n : ℝ) ^ 2 + 15 * (n : ℝ)) +
           2 * Real.exp ((n : ℝ) ^ 2 * freeEnergy 90 h u₁ - 28 * (n : ℝ) + 17000)) /
          Real.exp ((n : ℝ) ^ 2 * freeEnergy 90 h u₁ - (n : ℝ)) := by
          refine div_le_div₀ (by positivity) (by linarith) (Real.exp_pos _) hden
      _ = (n : ℝ) ^ 2 * Real.exp (-(8 : ℝ) * (1 / 1000000 : ℝ) * (n : ℝ) ^ 2 + 16 * (n : ℝ) -
            (n : ℝ) ^ 2 * freeEnergy 90 h u₁) +
          2 * Real.exp (-27 * (n : ℝ) + 17000) := by
          rw [add_div, mul_div_assoc, mul_div_assoc, ← Real.exp_sub, ← Real.exp_sub]
          congr 2 <;> (congr 1; ring)
      _ ≤ bound n := by
          dsimp [bound]
          refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)) le_rfl
          have : 0 ≤ (n : ℝ) ^ 2 * freeEnergy 90 h u₁ := mul_nonneg (sq_nonneg _) hfu₁_nn
          linarith

theorem refute_conj1 :
    ¬ (∀ α h u₁ u₂ : ℝ, -2 < α → u₁ < u₂ →
        (∀ u, Maximizes α h u ↔ u = u₁ ∨ u = u₂) →
        ∀ f : ℝ →ᵇ ℝ,
          Tendsto (fun n : ℕ => expectation α h (fun G : Graph n => f (triangleDensity G)))
            atTop (𝓝 ((mass α u₁ * f (u₁ ^ 3) + mass α u₂ * f (u₂ ^ 3)) /
              (mass α u₁ + mass α u₂)))) := by
  intro hconj
  obtain ⟨h, u₁, u₂, hh0, hh1, hu₁0, hu₁1, hu₂_gt, hu₂_lt, heps, hdu₂,
    hfu₁_nn, hfu₁_ub, hmax, hm1, hm2⟩ := exists_coexistence
  have hfeq : freeEnergy 90 h u₁ = freeEnergy 90 h u₂ := by
    have h1 := (hmax u₁).mpr (Or.inl rfl)
    have h2 := (hmax u₂).mpr (Or.inr rfl)
    exact le_antisymm (h2.2 u₁ h1.1) (h1.2 u₂ h2.1)
  have ht1 := hconj 90 h u₁ u₂ (by norm_num) (by linarith) hmax testFun
  have ht0 := tendsto_expectation_zero hh0 hh1 hu₁0 hu₁1 hu₂_gt hu₂_lt heps hdu₂
    hfu₁_nn hfu₁_ub hfeq
  have heq := tendsto_nhds_unique ht0 ht1
  have hfu1 : testFun (u₁ ^ 3) = 0 := by
    show max (0 : ℝ) (min 1 (4 * (u₁ ^ 3 - 1 / 4))) = 0
    have : u₁ ^ 3 < 1 / 4 := by
      calc u₁ ^ 3 < (1 / 16 : ℝ) ^ 3 := pow_lt_pow_left₀ hu₁1 hu₁0.le (by norm_num)
        _ < 1 / 4 := by norm_num
    rw [max_eq_left (le_trans (min_le_right _ _) (by linarith))]
  have hfu2 : testFun (u₂ ^ 3) = 1 := by
    show max (0 : ℝ) (min 1 (4 * (u₂ ^ 3 - 1 / 4))) = 1
    have : (1 / 2 : ℝ) < u₂ ^ 3 := by
      calc (1 / 2 : ℝ) < (199 / 200 : ℝ) ^ 3 := by norm_num
        _ < u₂ ^ 3 := pow_lt_pow_left₀ hu₂_gt (by norm_num) (by norm_num)
    rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  rw [hfu1, hfu2, mul_zero, zero_add, mul_one] at heq
  have hpos : 0 < mass 90 u₂ / (mass 90 u₁ + mass 90 u₂) := div_pos hm2 (add_pos hm1 hm2)
  linarith

end

end DisproofArxiv240410106

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2404_10106.main) :=
  fun h => DisproofArxiv240410106.refute_conj1 h.1
