import OMAStatements.S_arxiv_2111_02731

open scoped BigOperators Topology in
open OMA.S_arxiv_2111_02731 MeasureTheory Set Real Filter ProbabilityTheory in
lemma oma_unfold_pkWeight_eq (α : ℝ) (f : ℝ → ℝ) (ell : ℝ) (n k : ℕ) :
    OMA.S_arxiv_2111_02731.pkWeight α f ell n k = (
    if α = 1 / 2 then
      (2 : ℝ) ^ (n - k) * ell ^ (k - 1) * hermite (2 * n - k - 1) ell
    else
      let t := (sqrt 2 * ell) ^ (-(1 / α))
      α ^ k / (t ^ n * Gamma ((n : ℝ) - k * α) * f t) *
        ∫ x in Ioo 0 t, f x * (t - x) ^ ((n : ℝ) - k * α - 1) : ℝ) :=
  rfl

namespace OMA.S_arxiv_2111_02731

end OMA.S_arxiv_2111_02731

namespace OMA.S_arxiv_2111_02731

end OMA.S_arxiv_2111_02731

namespace OMA.S_arxiv_2111_02731

end OMA.S_arxiv_2111_02731

section
open OMA.S_arxiv_2111_02731 MeasureTheory Set Real
lemma hermite_zero_gamma (m : ℕ) (hm : m ≠ 0) :
  hermite m 0 = (2 : ℝ)^((m : ℝ)/2-1) / (m-1).factorial * Gamma ((m:ℝ)/2) := by
  rw [hermite, if_neg hm, Gamma_eq_integral (by positivity : 0 < (m:ℝ)/2)]
  simp
end

namespace OMA.S_arxiv_2111_02731

end OMA.S_arxiv_2111_02731

section
open OMA.S_arxiv_2111_02731 MeasureTheory Set Real
lemma hermite_cont_nonneg (m : ℕ) (hm : m ≠ 0) : Continuous (fun e : Ici (0:ℝ) => hermite m e) := by
  simp only [hermite, if_neg hm]
  apply Continuous.const_mul
  apply continuous_of_dominated (bound := fun x : ℝ => exp (-x) * x ^ ((m:ℝ)/2-1))
  · intro e; fun_prop
  · intro e
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply mul_le_of_le_one_right (by positivity)
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (mul_nonneg e.property (sqrt_nonneg _))
  · exact GammaIntegral_convergent (by positivity)
  · exact Filter.Eventually.of_forall (fun x => by fun_prop)
end

namespace OMA.S_arxiv_2111_02731

end OMA.S_arxiv_2111_02731

section
open OMA.S_arxiv_2111_02731 MeasureTheory Set Real
end

namespace OMA.S_arxiv_2111_02731

end OMA.S_arxiv_2111_02731

section
open OMA.S_arxiv_2111_02731 MeasureTheory Set Real
open OMA.S_arxiv_2111_02731 Real
lemma hermite_two_at_zero : hermite 2 0 = 1 := by
  rw [hermite_zero_gamma 2 (by decide)]
  norm_num [Real.Gamma_one]
end

namespace OMA.S_arxiv_2111_02731

end OMA.S_arxiv_2111_02731

section
open OMA.S_arxiv_2111_02731 MeasureTheory Set Real
open OMA.S_arxiv_2111_02731 Real
lemma hermite_four_at_zero : hermite 4 0 = 1 / 3 := by
  rw [hermite_zero_gamma 4 (by decide)]
  norm_num [Nat.factorial, Real.Gamma_nat_eq_factorial]
end

namespace OMA.S_arxiv_2111_02731

end OMA.S_arxiv_2111_02731

section
open OMA.S_arxiv_2111_02731 MeasureTheory Set Real
open OMA.S_arxiv_2111_02731 Real
lemma hermite_three_at_zero : hermite 3 0 = sqrt 2 / 2 * (1 / 2 * sqrt π) := by
  rw [hermite_zero_gamma 3 (by decide)]
  norm_num [Nat.factorial]
  rw [show (3/2:ℝ) = 1/2+1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq, Real.sqrt_eq_rpow 2]
end

namespace OMA.S_arxiv_2111_02731

end OMA.S_arxiv_2111_02731

section
open OMA.S_arxiv_2111_02731 MeasureTheory Set Real
open OMA.S_arxiv_2111_02731 Real
lemma hermite_gap_zero : 4 * hermite 4 0 - 4 * hermite 3 0 + hermite 2 0 < 0 := by
  rw [hermite_four_at_zero, hermite_three_at_zero, hermite_two_at_zero]
  have hp := sq_sqrt pi_pos.le
  have ht := sq_sqrt (by norm_num : 0 ≤ (2:ℝ))
  have hh : (sqrt 2 * sqrt π)^2 = 2 * π := by rw [mul_pow, hp, ht]
  nlinarith [pi_gt_three, mul_nonneg (sqrt_nonneg 2) (sqrt_nonneg π)]
end

namespace OMA.S_arxiv_2111_02731

end OMA.S_arxiv_2111_02731

section
open OMA.S_arxiv_2111_02731 MeasureTheory Set Real
open OMA.S_arxiv_2111_02731 Real
end

namespace OMA.S_arxiv_2111_02731

end OMA.S_arxiv_2111_02731

section
open OMA.S_arxiv_2111_02731 MeasureTheory Set Real
open OMA.S_arxiv_2111_02731 Real
end

namespace OMA.S_arxiv_2111_02731

end OMA.S_arxiv_2111_02731

section
open OMA.S_arxiv_2111_02731 MeasureTheory Set Real
open OMA.S_arxiv_2111_02731 Real
end

namespace OMA.S_arxiv_2111_02731

end OMA.S_arxiv_2111_02731

section
open OMA.S_arxiv_2111_02731 MeasureTheory Set Real
open OMA.S_arxiv_2111_02731 Real
end

namespace OMA.S_arxiv_2111_02731

end OMA.S_arxiv_2111_02731

namespace OMA.S_arxiv_2111_02731
end OMA.S_arxiv_2111_02731

namespace OMA.S_arxiv_2111_02731

end OMA.S_arxiv_2111_02731

namespace OMA.S_arxiv_2111_02731
end OMA.S_arxiv_2111_02731

namespace OMA.S_arxiv_2111_02731

end OMA.S_arxiv_2111_02731

namespace OMA.S_arxiv_2111_02731
end OMA.S_arxiv_2111_02731

namespace OMA.S_arxiv_2111_02731

end OMA.S_arxiv_2111_02731

namespace OMA.S_arxiv_2111_02731
lemma cp_three_square_nonneg (z e : ℝ) (hz : 0 < z) :
    0 ≤ e^2 * cpWeight (1/2) 3 z 1 - 2*e * cpWeight (1/2) 3 z 2 + cpWeight (1/2) 3 z 3 := by
  unfold cpWeight
  let d := ∑ j ∈ Finset.range (3+1), factorialCoefficient (1/2) 3 j * z ^ j
  change 0 ≤ e^2 * ((1 / 2 * z)^1 / d) - 2*e * ((1 / 2 * z)^2 / d) + (1 / 2 * z)^3 / d
  have hd : 0 < d := by
    dsimp [d]
    norm_num [Finset.sum_range_succ, factorialCoefficient]
    positivity
  calc
    0 ≤ (z/2 * (e-z/2)^2) / d := by positivity
    _ = _ := by ring
end OMA.S_arxiv_2111_02731

namespace OMA.S_arxiv_2111_02731

end OMA.S_arxiv_2111_02731

namespace OMA.S_arxiv_2111_02731
end OMA.S_arxiv_2111_02731

namespace OMA.S_arxiv_2111_02731

end OMA.S_arxiv_2111_02731

namespace OMA.S_arxiv_2111_02731
end OMA.S_arxiv_2111_02731

namespace OMA.S_arxiv_2111_02731

end OMA.S_arxiv_2111_02731

namespace OMA.S_arxiv_2111_02731
end OMA.S_arxiv_2111_02731

namespace OMA.S_arxiv_2111_02731

end OMA.S_arxiv_2111_02731

namespace OMA.S_arxiv_2111_02731
end OMA.S_arxiv_2111_02731

namespace OMA.S_arxiv_2111_02731

end OMA.S_arxiv_2111_02731

namespace OMA.S_arxiv_2111_02731
end OMA.S_arxiv_2111_02731

namespace OMA.S_arxiv_2111_02731

end OMA.S_arxiv_2111_02731

namespace OMA.S_arxiv_2111_02731
end OMA.S_arxiv_2111_02731

namespace OMA.S_arxiv_2111_02731
end OMA.S_arxiv_2111_02731

namespace OMA.S_arxiv_2111_02731

open OMA.S_arxiv_2111_02731 MeasureTheory Set Real Filter

open scoped Topology

lemma exists_pos_hermite_gap : ∃ e : ℝ, 0 < e ∧ 4 * hermite 4 e - 4 * hermite 3 e + hermite 2 e < 0 := by
  let u : Ici (0 : ℝ) := ⟨0, by simp⟩
  let g := fun t : Ici (0 : ℝ) => 4 * hermite 4 t - 4 * hermite 3 t + hermite 2 t
  have hc : Continuous g := ((continuous_const.mul (hermite_cont_nonneg 4 (by decide))).sub (continuous_const.mul (hermite_cont_nonneg 3 (by decide)))).add (hermite_cont_nonneg 2 (by decide))
  have hn : g ⁻¹' Iio 0 ∈ 𝓝 u := hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (show g u < 0 from hermite_gap_zero))
  obtain ⟨d, hd, hb⟩ := Metric.mem_nhds_iff.mp hn
  let v : Ici (0 : ℝ) := ⟨d/2, by simpa using (show 0 ≤ d/2 by positivity)⟩
  refine ⟨v, (show 0 < d/2 by positivity), hb ?_⟩
  change dist (d/2) (0 : ℝ) < d
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  linarith

open OMA.S_arxiv_2111_02731 MeasureTheory Set Real Filter

lemma pkWeight_half_three_one (f : ℝ → ℝ) (e : ℝ) :
    pkWeight (1 / 2 : ℝ) f e 3 1 = 4 * hermite 4 e := by
  rw [oma_unfold_pkWeight_eq]
  norm_num

lemma pkWeight_half_three_two (f : ℝ → ℝ) (e : ℝ) :
    pkWeight (1 / 2 : ℝ) f e 3 2 = 2 * e * hermite 3 e := by
  rw [oma_unfold_pkWeight_eq]
  norm_num

lemma pkWeight_half_three_three (f : ℝ → ℝ) (e : ℝ) :
    pkWeight (1 / 2 : ℝ) f e 3 3 = e^2 * hermite 2 e := by
  rw [oma_unfold_pkWeight_eq]
  norm_num

open OMA.S_arxiv_2111_02731 MeasureTheory Set Real Filter

lemma pk_three_square_neg (f : ℝ → ℝ) {e : ℝ} (he : 0 < e)
    (hg : 4 * hermite 4 e - 4 * hermite 3 e + hermite 2 e < 0) :
    e^2 * pkWeight (1 / 2 : ℝ) f e 3 1 - 2*e * pkWeight (1 / 2 : ℝ) f e 3 2 + pkWeight (1 / 2 : ℝ) f e 3 3 < 0 := by
  rw [pkWeight_half_three_one, pkWeight_half_three_two, pkWeight_half_three_three]
  nlinarith only [mul_neg_of_pos_of_neg (sq_pos_of_pos he) hg]

open MeasureTheory OMA.S_arxiv_2111_02731

lemma weighted_cp_integral_nonneg (μ : Measure ℝ) (he : ∀ᵐ z ∂μ, 0 < z) (e : ℝ)
    (i1 : Integrable (fun z => cpWeight (1/2) 3 z 1) μ)
    (i2 : Integrable (fun z => cpWeight (1/2) 3 z 2) μ)
    (i3 : Integrable (fun z => cpWeight (1/2) 3 z 3) μ) :
    0 ≤ e^2 * (∫ z, cpWeight (1/2) 3 z 1 ∂μ) - (2*e) * (∫ z, cpWeight (1/2) 3 z 2 ∂μ) + (∫ z, cpWeight (1/2) 3 z 3 ∂μ) := by
  have hn : 0 ≤ ∫ z, (e^2 * cpWeight (1/2) 3 z 1 - (2*e) * cpWeight (1/2) 3 z 2 + cpWeight (1/2) 3 z 3) ∂μ := integral_nonneg_of_ae (he.mono fun z hz => cp_three_square_nonneg z e hz)
  have h1 : Integrable (fun z => e^2 * cpWeight (1/2) 3 z 1) μ := i1.const_mul _
  have h2 : Integrable (fun z => (2*e) * cpWeight (1/2) 3 z 2) μ := i2.const_mul _
  have h12 : Integrable (fun z => e^2 * cpWeight (1/2) 3 z 1 - (2*e) * cpWeight (1/2) 3 z 2) μ := h1.sub h2
  have hi : (∫ z, e^2 * cpWeight (1/2) 3 z 1 - (2*e) * cpWeight (1/2) 3 z 2 + cpWeight (1/2) 3 z 3 ∂μ) =
      e^2 * (∫ z, cpWeight (1/2) 3 z 1 ∂μ) - (2*e) * (∫ z, cpWeight (1/2) 3 z 2 ∂μ) + (∫ z, cpWeight (1/2) 3 z 3 ∂μ) := by
    rw [show (fun z => e^2 * cpWeight (1/2) 3 z 1 - (2*e) * cpWeight (1/2) 3 z 2 + cpWeight (1/2) 3 z 3) = (fun z => (e^2 * cpWeight (1/2) 3 z 1 - (2*e) * cpWeight (1/2) 3 z 2) + cpWeight (1/2) 3 z 3) by funext z; ring]
    rw [integral_add h12 i3, integral_sub h1 h2, integral_const_mul, integral_const_mul]
  rw [hi] at hn
  exact hn

end OMA.S_arxiv_2111_02731

open OMA.S_arxiv_2111_02731 MeasureTheory Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2111_02731.main) := by
  intro hmain
  obtain ⟨e, he, hgap⟩ := exists_pos_hermite_gap
  let γ : Measure ℝ := Measure.dirac e
  haveI : IsProbabilityMeasure γ := ⟨by simp [γ]⟩
  have hγpos : ∀ᵐ ell ∂γ, 0 < ell := by
    rw [show γ = Measure.dirac e by rfl, ae_dirac_iff measurableSet_Ioi]
    exact he
  have hrep := hmain (1 / 2 : ℝ) levyDensity (by norm_num) (by norm_num) (by simp [StableDensity]) γ inferInstance hγpos 3 (by omega)
  rcases hrep with ⟨μ, hμprob, hμpos, hmix, hmom⟩
  obtain ⟨i1, eq1⟩ := hmom 1 (by omega) (by omega)
  obtain ⟨i2, eq2⟩ := hmom 2 (by omega) (by omega)
  obtain ⟨i3, eq3⟩ := hmom 3 (by omega) (by omega)
  have hnon := weighted_cp_integral_nonneg μ hμpos e i1 i2 i3
  rw [← eq1, ← eq2, ← eq3] at hnon
  simp only [γ, integral_dirac] at hnon
  exact (not_lt_of_ge hnon) (pk_three_square_neg levyDensity he hgap)
