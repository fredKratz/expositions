import OMAStatements.S_mo_345793

open Real Set Filter MeasureTheory
open scoped Topology BigOperators
open OMA.S_mo_345793
namespace OMA

noncomputable def stirHead (z : ℂ) : ℂ := (z + 1 / 2) * Complex.log z - z
noncomputable def stirErr (z : ℂ) : ℝ := Real.log ‖Complex.Gamma (z+1)‖ - (stirHead z).re - Real.log (2*π)/2

lemma log_mul_right_half {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    Complex.log (z*w) = Complex.log z + Complex.log w := by
  apply Complex.log_mul (by intro h; simp [h] at hz) (by intro h; simp [h] at hw)
  have hz' := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (b := z = 0) hz)
  have hw' := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (b := w = 0) hw)
  rw [abs_lt] at hz' hw'
  exact ⟨by linarith [hz'.1, hw'.1], by linarith [hz'.2, hw'.2]⟩

lemma stirHead_step (z : ℂ) (hz : 2 ≤ z.re) :
    ‖stirHead (z + 1) - stirHead z - Complex.log (z + 1)‖ ≤ 2 / ‖z‖ ^ 2 := by
  have hp : 0 < z.re := by linarith
  have hn : 2 ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have hn' : 0 < ‖z‖ := by linarith
  have hz0 : z ≠ 0 := norm_pos_iff.mp hn'
  have hinv : ‖z⁻¹‖ ≤ 1 / 2 := by
    rw [norm_inv, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hn
  have hLog : Complex.log (z + 1) = Complex.log z + Complex.log (1 + z⁻¹) := by
    rw [show z + 1 = z * (1 + z⁻¹) by rw [mul_add, mul_one, mul_inv_cancel₀ hz0]]
    apply log_mul_right_half hp
    simp only [Complex.add_re, Complex.one_re]
    have hh := Complex.abs_re_le_norm (z⁻¹)
    rw [abs_le] at hh
    linarith [hh.1]
  have ht := Complex.norm_log_sub_logTaylor_le 2 (show ‖z⁻¹‖ < 1 by linarith)
  have hTaylor (w : ℂ) : Complex.logTaylor 3 w = w - w ^ 2 / 2 := by
    simp only [Complex.logTaylor_succ 2, Complex.logTaylor_succ 1, Complex.logTaylor_succ 0,
      Complex.logTaylor_zero, Pi.add_apply]
    norm_num
    ring
  rw [hTaylor] at ht
  have hc : (1 - ‖z⁻¹‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith
  have ht' : ‖Complex.log (1 + z⁻¹) - (z⁻¹ - (z⁻¹)^2 / 2)‖ ≤ (2 / 3) * ‖z⁻¹‖^3 := by
    calc
      _ ≤ ‖z⁻¹‖ ^ 3 * (1 - ‖z⁻¹‖)⁻¹ / 3 := by simpa only [Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num] using ht
      _ ≤ ‖z⁻¹‖ ^ 3 * 2 / 3 := by gcongr
      _ = _ := by ring
  have hsplit : stirHead (z + 1) - stirHead z - Complex.log (z + 1) =
      (z + 1/2) * (Complex.log (1 + z⁻¹) - (z⁻¹ - (z⁻¹)^2 / 2)) - (z⁻¹)^2 / 4 := by
    unfold stirHead
    rw [hLog]
    field_simp
    ring
  rw [hsplit]
  calc
    _ ≤ ‖(z + 1/2) * (Complex.log (1 + z⁻¹) - (z⁻¹ - (z⁻¹)^2 / 2))‖ + ‖(z⁻¹)^2 / 4‖ := norm_sub_le _ _
    _ ≤ (‖z‖ + 1/2) * ((2/3) * ‖z⁻¹‖^3) + ‖z⁻¹‖^2 / 4 := by
      rw [norm_mul, norm_div, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num]
      gcongr
      simpa using (norm_add_le z (1/2))
    _ ≤ _ := by
      rw [norm_inv]
      field_simp
      nlinarith

lemma stirHead_step_bound (z : ℂ) (hz : 2 ≤ z.re) :
    ‖stirHead (z + 1) - stirHead z - Complex.log (z + 1)‖ ≤
      2 / (z.re - 1) - 2 / z.re := by
  have hr : 0 < z.re := by linarith
  have hr' : 0 < z.re - 1 := by linarith
  calc
    _ ≤ 2 / ‖z‖ ^ 2 := stirHead_step z hz
    _ ≤ 2 / z.re ^ 2 := by gcongr; exact Complex.re_le_norm z
    _ ≤ _ := by field_simp; nlinarith

lemma stirHead_steps (z : ℂ) (hz : 2 ≤ z.re) (n : ℕ) :
    ‖stirHead (z + n) - stirHead z - ∑ k ∈ Finset.range n, Complex.log (z + (k + 1 : ℂ))‖ ≤
      2 / (z.re - 1) - 2 / (z.re + n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Finset.sum_range_succ, ← add_assoc z]
    have h := stirHead_step_bound (z + n) (by simpa using hz.trans (le_add_of_nonneg_right (Nat.cast_nonneg n)))
    simp only [Complex.add_re, Complex.natCast_re] at h
    rw [show stirHead (z + n + 1) - stirHead z -
          ((∑ k ∈ Finset.range n, Complex.log (z + ((k : ℂ) + 1))) + Complex.log (z + n + 1)) =
        (stirHead (z + n) - stirHead z - ∑ k ∈ Finset.range n, Complex.log (z + ((k : ℂ) + 1))) +
        (stirHead (z + n + 1) - stirHead (z + n) - Complex.log (z + n + 1)) by abel]
    refine (norm_add_le _ _).trans ((add_le_add ih h).trans ?_)
    rw [Nat.cast_succ, show z.re + ((n : ℝ) + 1) - 1 = z.re + n by ring]
    linarith

lemma tendsto_stirHead_shift (z : ℂ) (hz : 0 < z.re) :
    Tendsto (fun n : ℕ => stirHead (z + n) - stirHead n - z * Complex.log n) atTop (𝓝 0) := by
  have he : (fun n : ℕ => (n : ℂ) * (z / n)) =ᶠ[atTop] fun _ => z := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  have hlog := Complex.tendsto_nat_mul_log_one_add_of_tendsto (tendsto_const_nhds.congr' he.symm)
  have hzdiv : Tendsto (fun n : ℕ => z / (n : ℂ)) atTop (𝓝 0) := by
    have hh := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def, div_eq_mul_inv] using
      (tendsto_const_nhds (x := z)).mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hh)
  have hadd : Tendsto (fun n : ℕ => 1 + z / n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).add hzdiv
  have hcont : Tendsto (fun n : ℕ => Complex.log (1 + z / n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.hasDerivAt_log (z := 1) (by simp [Complex.mem_slitPlane_iff])).continuousAt.tendsto.comp hadd
  have hcomb := (hlog.add ((tendsto_const_nhds (x := z + 1/2)).mul hcont)).sub (tendsto_const_nhds (x := z))
  rw [mul_zero, add_zero, sub_self] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn'' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hfac : z + (n : ℂ) = (n : ℂ) * (1 + z / n) := by field_simp; ring
  have hp : (1 + z / n : ℂ) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hfac
    have hh := congrArg Complex.re hfac
    simp at hh
    linarith
  have hl : Complex.log (z + n) = Complex.log n + Complex.log (1 + z / n) := by
    rw [hfac, ← Complex.ofReal_natCast, Complex.log_ofReal_mul hn'' (by simpa using hp), Complex.ofReal_log hn''.le]
  dsimp [stirHead]
  rw [hl]
  ring

lemma log_factorial_shift (n : ℕ) (hn : n ≠ 0) :
    Real.log (n.factorial : ℝ) - (stirHead n).re =
      Real.log (Stirling.stirlingSeq n) + Real.log 2 / 2 := by
  have hn' : (0 : ℝ) < n := by positivity
  rw [Stirling.log_stirlingSeq_formula, Real.log_mul (by norm_num) hn'.ne',
    Real.log_div hn'.ne' (Real.exp_pos _).ne', Real.log_exp]
  simp [stirHead, Complex.mul_re, Complex.log_re, Complex.log_im]
  ring

lemma log_gammaSeq_mul (z : ℂ) (hz : 0 < z.re) (n : ℕ) (hn : n ≠ 0) :
    Real.log ‖z * Complex.GammaSeq z n‖ =
     (z * Complex.log n).re + Real.log (n.factorial : ℝ) -
        ∑ k ∈ Finset.range n, Real.log ‖z + (k + 1 : ℂ)‖ := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hpos (k : ℕ) : z + (k : ℂ) ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hz0 : z ≠ 0 := by simpa using hpos 0
  have hpos' (k : ℕ) : z + (k + 1 : ℂ) ≠ 0 := by simpa [Nat.cast_succ] using hpos (k + 1)
  have hprod : (∏ k ∈ Finset.range n, (z + (k + 1 : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _ => hpos' k)
  rw [Complex.GammaSeq, Finset.prod_range_succ', Nat.cast_zero, add_zero]
  simp only [Nat.cast_succ]
  rw [show z * ((n : ℂ) ^ z * ↑n.factorial / ((∏ x ∈ Finset.range n, (z + (↑x + 1))) * z)) =
    (n : ℂ) ^ z * ↑n.factorial / (∏ x ∈ Finset.range n, (z + (↑x + 1))) by field_simp,
    norm_div, norm_mul, Complex.norm_natCast,
    Real.log_div (mul_ne_zero (norm_ne_zero_iff.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hn'))) hf) (norm_ne_zero_iff.mpr hprod),
    Real.log_mul (norm_ne_zero_iff.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hn'))) hf, norm_prod]
  rw [Real.log_prod (fun k _ => norm_ne_zero_iff.mpr (hpos' k))]
  rw [Complex.cpow_def_of_ne_zero hn', Complex.norm_exp, Real.log_exp, mul_comm z]

lemma stir_gamma (z : ℂ) (hz : 2 ≤ z.re) : |stirErr z| ≤ 2 / (z.re - 1) := by
  unfold stirErr
  have hp : 0 < z.re := by linarith
  have hz0 : z ≠ 0 := by intro h; simp [h] at hp
  have hp' : 0 < (z+1).re := by simpa using (show 0 < z.re + 1 by linarith)
  have hnz : ‖Complex.Gamma (z+1)‖ ≠ 0 := norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hp')
  have hg : Tendsto (fun n : ℕ => Real.log ‖z * Complex.GammaSeq z n‖) atTop (𝓝 (Real.log ‖Complex.Gamma (z+1)‖)) := by
    have ht := ((tendsto_const_nhds (x := z)).mul (Complex.GammaSeq_tendsto_Gamma z)).norm
    rw [← Complex.Gamma_add_one z hz0] at ht
    exact (Real.continuousAt_log hnz).tendsto.comp ht
  have hs := Complex.continuous_re.continuousAt.tendsto.comp (tendsto_stirHead_shift z hp)
  have hfact : Tendsto (fun n : ℕ => Real.log (n.factorial : ℝ) - (stirHead n).re) atTop (𝓝 (Real.log (2 * π) / 2)) := by
    have hh := ((Real.continuousAt_log (Real.sqrt_pos.2 pi_pos).ne').tendsto.comp Stirling.tendsto_stirlingSeq_sqrt_pi).add (tendsto_const_nhds (x := Real.log 2 / 2))
    rw [Real.log_sqrt pi_pos.le, add_comm (Real.log π / 2), ← add_div, ← Real.log_mul (by norm_num) pi_pos.ne'] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (log_factorial_shift n (by omega)).symm
  have ht := ((hg.sub (tendsto_const_nhds (x := (stirHead z).re))).sub hfact).add hs
  simp only [Complex.zero_re, add_zero] at ht
  apply le_of_tendsto ht.abs
  filter_upwards [eventually_ge_atTop 1] with n hn
  have he := log_gammaSeq_mul z hp n (by omega)
  simp only [Function.comp_apply, Complex.sub_re]
  rw [he]
  have hre : (∑ k ∈ Finset.range n, Complex.log (z + (k + 1 : ℂ))).re =
      ∑ k ∈ Finset.range n, Real.log ‖z + (k + 1 : ℂ)‖ := by simp only [Complex.re_sum, Complex.log_re]
  rw [← hre]
  have hn' : 0 < z.re + (n : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb := (stirHead_steps z hz n).trans (sub_le_self _ (by positivity : 0 ≤ 2/(z.re+n-1)))
  refine le_trans ?_ ((Complex.abs_re_le_norm _).trans hb)
  simp only [Complex.sub_re]
  ring_nf
  exact le_rfl

lemma mellin_uniform (f : ℝ → ℂ) (a b : ℝ) (hab : a ≤ b)
    (hc : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → MellinConvergent f z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖mellin f z‖ ≤ C := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let k (s : ℂ) (t : ℝ) := (t : ℂ) ^ (s-1) • f t
  have ha' : Integrable (fun t => ‖k a t‖) μ := (hc a (by simp) (by simpa)).norm
  have hb' : Integrable (fun t => ‖k b t‖) μ := (hc b (by simpa) (by simp)).norm
  refine ⟨∫ t, (‖k a t‖ + ‖k b t‖) ∂μ, integral_nonneg (fun t => by positivity), ?_⟩
  intro z haz hzb
  have hh (s : ℂ) (t : ℝ) (ht : 0 < t) : ‖k s t‖ = t ^ (s.re - 1) * ‖f t‖ := by
    simp [k, Complex.norm_cpow_eq_rpow_re_of_pos ht]
  have hzae : ∀ᵐ t ∂μ, ‖k z t‖ ≤ ‖k a t‖ + ‖k b t‖ := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t (ht : 0 < t)
    rw [hh _ t ht, hh _ t ht, hh _ t ht, Complex.ofReal_re, Complex.ofReal_re]
    rcases le_total t 1 with h | h
    · exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge ht h (by linarith)) (norm_nonneg _)).trans
        (le_add_of_nonneg_right (by positivity))
    · exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h (by linarith)) (norm_nonneg _)).trans
        (le_add_of_nonneg_left (by positivity))
  exact (norm_integral_le_integral_norm _).trans (integral_mono_ae (hc z haz hzb).norm (ha'.add hb') hzae)

lemma completed_strip : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, -2 ≤ z.re → z.re ≤ 2 → ‖completedRiemannZeta₀ z‖ ≤ C := by
  let P := HurwitzZeta.hurwitzEvenFEPair 0
  have h (z : ℂ) : MellinConvergent P.f_modif z := (P.isStrongFEPair_toStrongFEPair.hasMellin z).1
  obtain ⟨C, hC, hh⟩ := mellin_uniform P.f_modif (-1) 1 (by norm_num) (fun z _ _ => h z)
  refine ⟨C, hC, fun z hz₁ hz₂ => ?_⟩
  change ‖mellin P.f_modif (z / 2) / (2:ℂ)‖ ≤ C
  have hx : (z / (2:ℂ)).re = z.re / 2 := by simp [div_eq_mul_inv, Complex.mul_re]
  rw [norm_div, show ‖(2:ℂ)‖ = 2 by norm_num]
  have := hh (z/2) (by rw [hx]; linarith) (by rw [hx]; linarith)
  linarith

lemma gamma_strip : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 3 → ‖Complex.Gamma z‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := mellin_uniform (fun x => (Real.exp (-x) : ℂ)) 1 3 (by norm_num) (by
    intro z hz _
    have hh := Complex.GammaIntegral_convergent (show 0 < z.re by linarith)
    simpa [MellinConvergent, smul_eq_mul, mul_comm] using hh)
  refine ⟨C,hC,fun z hz hz' => ?_⟩
  rw [Complex.Gamma_eq_integral (by linarith), Complex.GammaIntegral_eq_mellin]
  exact h z hz hz'

lemma norm_sin_bound (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  unfold Complex.sin
  rw [norm_div, norm_mul, Complex.norm_I, mul_one, show ‖(2:ℂ)‖ = 2 by norm_num, div_le_iff₀ (by norm_num)]
  refine (norm_sub_le _ _).trans ?_
  simp only [Complex.norm_exp, Complex.mul_I_re, Complex.neg_im, neg_neg]
  have h1 := Real.exp_le_exp.mpr (le_abs_self z.im)
  have h2 := Real.exp_le_exp.mpr (neg_le_abs z.im)
  linarith

lemma zeta_strip : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, -2 ≤ z.re → z.re ≤ 2 → 4 ≤ ‖z‖ →
    ‖riemannZeta z‖ ≤ C * Real.exp (π / 2 * ‖z‖) := by
  obtain ⟨C,hC,h⟩ := completed_strip
  obtain ⟨D,hD,h'⟩ := gamma_strip
  refine ⟨(C+2)*D, by positivity, ?_⟩
  intro z hz₁ hz₂ hz
  have h0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  set w : ℂ := z / 2 with hw
  have hwre : w.re = z.re / 2 := by simp [hw, div_eq_mul_inv, Complex.mul_re]
  have hnorm : ‖w‖ = ‖z‖ / 2 := by rw [hw, norm_div]; norm_num
  have hdist : 1 ≤ ‖1 - w‖ := by
    have hh := norm_sub_norm_le w 1
    rw [norm_sub_rev, norm_one, hnorm] at hh
    linarith
  have hdist' : 1 ≤ ‖1 - z‖ := by
    have hh := norm_sub_norm_le z 1
    rw [norm_sub_rev, norm_one] at hh
    linarith
  have him : w.im ≠ 0 := by
    intro hz0
    have he : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [hz0])
    have hh := congrArg norm he
    rw [hnorm, Complex.norm_real, Real.norm_eq_abs] at hh
    have hle : |w.re| ≤ 1 := by rw [abs_le, hwre]; constructor <;> linarith
    linarith
  have hsin : Complex.sin (π * w) ≠ 0 := by
    intro hh
    obtain ⟨n, hn⟩ := Complex.sin_eq_zero_iff.mp hh
    have hh' : π*w.im = 0 := by simpa [Complex.mul_im] using congrArg Complex.im hn
    exact him ((mul_eq_zero.mp hh').resolve_left pi_ne_zero)
  have hΓ : (Complex.Gamma w)⁻¹ = Complex.Gamma (2 - w) / (1-w) * Complex.sin (π*w) / π := by
    have hEq := (eq_div_iff hsin).1 (Complex.Gamma_mul_Gamma_one_sub w)
    have hnΓ : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero fun n hn => him (by simpa using congrArg Complex.im hn)
    have hn1 : 1-w ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [show (2-w : ℂ) = (1-w)+1 by ring, Complex.Gamma_add_one _ hn1, mul_div_cancel_left₀ _ hn1]
    apply (eq_div_iff (Complex.ofReal_ne_zero.mpr pi_ne_zero)).2
    calc
      _ = (Complex.Gamma w)⁻¹ * (Complex.Gamma w * Complex.Gamma (1-w) * Complex.sin (π*w)) :=
        congrArg (fun u => (Complex.Gamma w)⁻¹ * u) hEq.symm
      _ = _ := by field_simp
  have hnum : ‖completedRiemannZeta₀ z - 1/z - 1/(1-z)‖ ≤ C+2 := by
    have h1 : ‖1/z‖ ≤ 1 := by rw [norm_div, norm_one, div_le_iff₀ (by linarith)]; linarith
    have h2 : ‖1/(1-z)‖ ≤ 1 := by rw [norm_div, norm_one, div_le_iff₀ (by linarith)]; linarith
    linarith [norm_sub_le (completedRiemannZeta₀ z-1/z) (1/(1-z)), norm_sub_le (completedRiemannZeta₀ z) (1/z), h z hz₁ hz₂]
  have hgamma : ‖Complex.Gamma (2-w)‖ / ‖1-w‖ ≤ D := by
    rw [div_le_iff₀ (by linarith)]
    apply (h' _ ?_ ?_).trans (le_mul_of_one_le_right hD hdist)
    all_goals rw [Complex.sub_re, hwre]; norm_num; linarith
  have hsin' : ‖Complex.sin (π*w)‖ ≤ Real.exp (π/2*‖z‖) := by
    refine (norm_sin_bound _).trans (Real.exp_le_exp.mpr ?_)
    rw [show (π*w : ℂ).im = π*w.im by simp [Complex.mul_im], abs_mul, abs_of_pos pi_pos]
    rw [show π / 2 * ‖z‖ = π * (‖z‖/2) by ring, ← hnorm]
    exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) pi_pos.le
  have hpow : ‖(π : ℂ) ^ (-z / 2)‖⁻¹ ≤ π := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos pi_pos, ← Real.rpow_neg pi_pos.le]
    rw [show (-z / (2:ℂ)).re = -w.re by rw [hw, neg_div, Complex.neg_re], neg_neg]
    exact (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ π by linarith [pi_gt_three]) (show w.re ≤ 1 by rw [hwre]; linarith)).trans_eq (Real.rpow_one π)
  rw [riemannZeta_eq_completedRiemannZeta₀ h0, ← hw, div_eq_mul_inv, mul_inv, hΓ]
  simp only [norm_mul, norm_inv, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pi_pos]
  calc
    _ ≤ (C+2) * (π * (D * Real.exp (π/2*‖z‖) / π)) := by gcongr
    _ = _ := by field_simp

noncomputable def tailC : ℝ := ∑' n : ℕ, (1 / ((n : ℝ)+2)^2)
lemma tailC_nonneg : 0 ≤ tailC := tsum_nonneg (fun _ => by positivity)

lemma zeta_tail (s : ℂ) (hs : 2 ≤ s.re) :
    ‖riemannZeta s - 1‖ ≤ tailC * (2:ℝ) ^ (2 - s.re) := by
  have hs' : 1 < s.re := by linarith
  let f : ℕ → ℂ := fun n => 1 / ((n : ℂ)+1)^s
  have hf : Summable f := by
    simpa [f, Nat.cast_add] using (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 hs')
  have hfs : Summable (fun n => f (n+1)) := (summable_nat_add_iff 1).2 hf
  have hg : Summable (fun n : ℕ => 1 / ((n : ℝ)+2)^2) := by
    simpa [Nat.cast_add, Real.rpow_natCast] using
      (summable_nat_add_iff 2).2 (summable_nat_rpow_inv.2 (by norm_num : (1:ℝ)<(2:ℕ)))
  have he : riemannZeta s - 1 = ∑' n, f (n+1) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs']
    change (∑' n, f n) - 1 = _
    rw [hf.tsum_eq_zero_add]
    have : f 0 = 1 := by simp [f]
    rw [this, add_comm, add_sub_cancel_right]
  have hi (n : ℕ) : ‖f (n+1)‖ ≤ (1 / ((n : ℝ)+2)^2) * 2 ^ (2 - s.re) := by
    have hn : 0 < (n : ℝ) + 2 := by positivity
    have h2 : (2:ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle : ((n : ℝ)+2) ^ (2 - s.re) ≤ (2:ℝ) ^ (2 - s.re) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) h2 (by linarith)
    unfold f
    push_cast
    rw [show (n : ℂ) + 1 + 1 = ((n : ℝ) + 2 : ℝ) by push_cast; ring]
    rw [norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hn, one_div, ← Real.rpow_neg hn.le,
      show -s.re = -(2:ℝ) + (2-s.re) by ring, Real.rpow_add hn, Real.rpow_neg hn.le, Real.rpow_two, ← one_div]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  rw [he, tailC, ← hg.tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hfs.norm).trans (hfs.norm.tsum_le_tsum hi (hg.mul_right _))

lemma norm_zeta_tail (s : ℂ) (hs : 2 ≤ s.re) :
    |‖riemannZeta s‖ - 1| ≤ tailC * (2:ℝ) ^ (2 - s.re) := by
  simpa using (abs_norm_sub_norm_le (riemannZeta s) 1).trans (zeta_tail s hs)

noncomputable def cosFactor (w : ℂ) : ℝ := 2 * ‖Complex.cos (π * (1+w) / 2)‖ / Real.exp (π/2 * w.im)

lemma cosFactor_nonneg (w : ℂ) : 0 ≤ cosFactor w := by unfold cosFactor; positivity

lemma cos_norm_sides (z : ℂ) :
    |2 * ‖Complex.cos z‖ / Real.exp z.im - 1| ≤ Real.exp (-2 * z.im) := by
  have hp := exp_pos z.im
  unfold Complex.cos
  rw [norm_div, show ‖(2:ℂ)‖ = 2 by norm_num]
  set a := Complex.exp (z * Complex.I)
  set b := Complex.exp (-z * Complex.I)
  have ha : ‖a‖ = Real.exp (-z.im) := by simp [a, Complex.norm_exp, Complex.mul_re]
  have hb : ‖b‖ = Real.exp z.im := by simp [b, Complex.norm_exp, Complex.mul_re]
  have H : |‖a + b‖ - ‖b‖| ≤ ‖a‖ := by simpa using abs_norm_sub_norm_le (a + b) b
  rw [show 2 * (‖a+b‖ / 2) / Real.exp z.im - 1 = (‖a+b‖ - Real.exp z.im) / Real.exp z.im by field_simp,
    abs_div, abs_of_pos hp, div_le_iff₀ hp, ← Real.exp_add,
    show -2 * z.im + z.im = -z.im by ring, ← ha, ← hb]
  exact H

lemma cosFactor_err (w : ℂ) : |cosFactor w - 1| ≤ Real.exp (-π * w.im) := by
  have h : (π * (1+w) / 2 : ℂ).im = π/2*w.im := by
    simp [div_eq_mul_inv, Complex.mul_im, Complex.mul_re]; ring
  have he := cos_norm_sides (π * (1+w) / 2)
  rw [h, show -2 * (π/2 * w.im) = -π * w.im by ring] at he
  exact he

noncomputable def shape (L t : ℝ) : ℝ := (L-1) * cos t + (π/2-t) * sin t

lemma left_formula (w : ℂ) (hx : 2 ≤ w.re) : ‖riemannZeta (-w)‖ =
    zetaEquivalent ‖w‖ w.arg * (Real.exp (stirErr w) * ‖riemannZeta (1+w)‖ * cosFactor w) := by
  have hr : 0 < ‖w‖ := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (hx.trans (Complex.re_le_norm _))
  have hπ : 0 < 2 * π := by positivity
  have hre : (1+w).re = 1 + w.re := by simp
  have hγ := Complex.Gamma_ne_zero_of_re_pos (s := w+1) (by simp; linarith)
  have hG : ‖Complex.Gamma (1+w)‖ = Real.exp (stirErr w + (stirHead w).re + Real.log (2*π)/2) := by
    rw [show stirErr w + (stirHead w).re + Real.log (2*π)/2 = Real.log ‖Complex.Gamma (w+1)‖ by unfold stirErr; ring,
      Real.exp_log (norm_pos_iff.mpr hγ), add_comm]
  have hfe := riemannZeta_one_sub (s := 1+w) (by
    intro n hn
    have h := congrArg Complex.re hn
    simp [hre] at h
    linarith [Nat.cast_nonneg (α := ℝ) n]) (by
    intro hn
    have h := congrArg Complex.re hn
    simp [hre] at h
    linarith)
  rw [show 1-(1+w)=-w by ring] at hfe
  rw [hfe]
  simp only [norm_mul, show ‖(2:ℂ)‖ = 2 by norm_num]
  have hpow : ‖(2 * (π:ℂ)) ^ (-(1+w))‖ = Real.exp ((-1-w.re) * Real.log (2*π)) := by
    rw [show 2 * (π:ℂ) = ((2*π : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hπ, Real.rpow_def_of_pos hπ]
    simp
    ring
  have hhead : (stirHead w).re = (w.re+1/2)*Real.log ‖w‖ - w.im*w.arg - w.re := by
    simp [stirHead, Complex.mul_re, Complex.log_re, Complex.log_im]
  have hshape : ‖w‖ * shape (zetaLogRadius ‖w‖) w.arg =
      (zetaLogRadius ‖w‖ - 1) * w.re + (π/2 - w.arg)*w.im := by
    unfold shape
    rw [mul_add, mul_left_comm ‖w‖, mul_left_comm ‖w‖,
      Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  have hsqrt : Real.sqrt (‖w‖ / (2*π)) = Real.exp (Real.log (‖w‖ / (2*π)) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hr hπ)]
    congr 1
    ring
  rw [hpow, hG, hhead]
  unfold zetaEquivalent cosFactor
  rw [hsqrt, show (zetaLogRadius ‖w‖-1)*cos w.arg + (π/2-w.arg)*sin w.arg = shape (zetaLogRadius ‖w‖) w.arg by rfl, hshape]
  simp only [div_eq_mul_inv, ← Real.exp_neg]
  have he : Real.exp ((-1 - w.re) * log (2*π)) *
      Real.exp (stirErr w + ((w.re+1/2)*Real.log ‖w‖ - w.im*w.arg - w.re) + Real.log (2*π)/2) =
      Real.exp (Real.log (‖w‖/(2*π))/2) *
      Real.exp ((zetaLogRadius ‖w‖-1)*w.re + (π/2-w.arg)*w.im) *
      Real.exp (stirErr w) * Real.exp (-(π/2*w.im)) := by
    simp only [← Real.exp_add]
    congr 1
    unfold zetaLogRadius
    rw [Real.log_div hr.ne' hπ.ne']
    ring
  simp only [div_eq_mul_inv] at he
  linear_combination 2 * ‖riemannZeta (1+w)‖ * ‖Complex.cos (π * (1+w) * (2:ℂ)⁻¹)‖ * he

lemma growth_angle (L : ℝ) (hL : 0 < L) :
    ∃! t : ℝ, t ∈ Ioo (0 : ℝ) (π / 2) ∧ L * tan t = π / 2 - t := by
  let f : ℝ → ℝ := fun t => L * sin t - (π / 2 - t) * cos t
  have hf : Continuous f := by fun_prop
  have h₀ : f 0 < 0 := by simpa [f] using (neg_lt_zero.mpr pi_div_two_pos)
  have h₁ : 0 < f (π / 2) := by simpa [f] using hL
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc pi_div_two_pos.le hf.continuousOn
    (show (0 : ℝ) ∈ Icc (f 0) (f (π / 2)) from ⟨h₀.le, h₁.le⟩)
  have ht' : t ∈ Ioo (0 : ℝ) (π / 2) := by
    refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
    · rintro rfl
      linarith
    · rintro rfl
      linarith
  have he : L * tan t = π / 2 - t := by
    rw [tan_eq_sin_div_cos, ← mul_div_assoc, div_eq_iff]
    · exact sub_eq_zero.mp hz
    · exact (cos_pos_of_mem_Ioo ⟨by linarith [ht'.1, pi_div_two_pos], ht'.2⟩).ne'
  refine ⟨t, ⟨ht', he⟩, ?_⟩
  rintro u ⟨hu, heu⟩
  rcases lt_trichotomy u t with h | h | h
  · have := mul_lt_mul_of_pos_left (tan_lt_tan_of_nonneg_of_lt_pi_div_two hu.1.le ht'.2 h) hL
    linarith
  · exact h
  · have := mul_lt_mul_of_pos_left (tan_lt_tan_of_nonneg_of_lt_pi_div_two ht'.1.le hu.2 h) hL
    linarith

lemma shape_deriv (L t : ℝ) : HasDerivAt (shape L) (-L * sin t + (π/2-t) * cos t) t := by
  have h₁ : HasDerivAt (fun x : ℝ => π/2-x) (0-1) t := (hasDerivAt_const t (π/2)).sub (hasDerivAt_id t)
  have h : HasDerivAt (shape L) ((L-1)*(-sin t)+((0-1)*sin t+(π/2-t)*cos t)) t :=
    ((hasDerivAt_cos t).const_mul (L-1)).add (h₁.mul (hasDerivAt_sin t))
  rw [show (L-1)*(-sin t)+((0-1)*sin t+(π/2-t)*cos t) = -L*sin t+(π/2-t)*cos t by ring] at h
  exact h

lemma shape_max {L a t : ℝ} (hL : 0 < L) (ha : a ∈ Ioo 0 (π/2)) (he : L * tan a = π/2-a)
    (ht : t ∈ Icc 0 (π/2)) : shape L t ≤ shape L a := by
  have ha₀ := ha.1
  have ha₁ := ha.2
  have Hc : Continuous (shape L) := by unfold shape; fun_prop
  have hcos (x : ℝ) (hx : x ∈ Ioo 0 (π/2)) : 0 < cos x :=
    cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_div_two_pos], hx.2⟩
  have hd (x : ℝ) (hx : x ∈ Ioo 0 (π/2)) :
      deriv (shape L) x = (π/2-x-L*tan x)*cos x := by
    rw [(shape_deriv L x).deriv, tan_eq_sin_div_cos]
    field_simp [(hcos x hx).ne']
    ring
  rcases le_total t a with H | H
  · refine (monotoneOn_of_deriv_nonneg (convex_Icc 0 a) Hc.continuousOn ?_ ?_) ⟨ht.1,H⟩ ⟨ha₀.le, le_rfl⟩ H
    · intro x hx
      exact (shape_deriv L x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx' : x ∈ Ioo 0 (π/2) := ⟨hx.1, hx.2.trans ha₁⟩
      rw [hd x hx']
      have := mul_lt_mul_of_pos_left (tan_lt_tan_of_nonneg_of_lt_pi_div_two hx.1.le ha₁ hx.2) hL
      exact mul_nonneg (by linarith [hx.2]) (hcos x hx').le
  · refine (antitoneOn_of_deriv_nonpos (convex_Icc a (π/2)) Hc.continuousOn ?_ ?_) ⟨le_rfl, ha₁.le⟩ ⟨H, ht.2⟩ H
    · intro x hx
      exact (shape_deriv L x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx' : x ∈ Ioo 0 (π/2) := ⟨ha₀.trans hx.1, hx.2⟩
      rw [hd x hx']
      have := mul_lt_mul_of_pos_left (tan_lt_tan_of_nonneg_of_lt_pi_div_two ha₀.le hx.2 hx.1) hL
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.1]) (hcos x hx').le

lemma shape_gap {L a : ℝ} (hL : 2 ≤ L) (ha : a ∈ Ioo 0 (π/2)) (he : L * tan a = π/2-a) :
    1/2 ≤ cos a ∧ 1 / (4*L) ≤ sin a ∧ L - 1 + 1 / (32*L) ≤ shape L a := by
  have ha0 := ha.1
  have ha1 := ha.2
  have hp : 0 < L := by linarith
  have hac : a < π/4 := by
    by_contra! hc
    have ht : 1 ≤ tan a := by
      rw [← tan_pi_div_four]
      rcases eq_or_lt_of_le hc with h | h
      · rw [h]
      · exact (tan_lt_tan_of_nonneg_of_lt_pi_div_two (by positivity) ha1 h).le
    nlinarith [pi_lt_four]
  have hc : 1/2 ≤ cos a := by
    have h := strictAntiOn_cos ⟨ha0.le, by linarith⟩ ⟨by positivity, by linarith [pi_pos]⟩ hac
    rw [cos_pi_div_four] at h
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2), sqrt_nonneg 2]
  have hd : (1:ℝ)/2 ≤ π/2-a := by linarith [pi_gt_three]
  have he' : L * sin a = (π/2-a) * cos a := by
    rw [tan_eq_sin_div_cos, ← mul_div_assoc, div_eq_iff (by linarith : cos a ≠ 0)] at he
    exact he
  have hs : 1 / (4*L) ≤ sin a := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul hd hc (by norm_num : (0:ℝ) ≤ 1/2) (by linarith : 0 ≤ π/2-a)]
  refine ⟨hc, hs, ?_⟩
  have hh : shape L a = L / cos a - cos a := by
    unfold shape
    field_simp [(by linarith : cos a ≠ 0)]
    nlinarith [sin_sq_add_cos_sq a, congrArg (fun x : ℝ => x * sin a) he',
      congrArg (fun x : ℝ => L * x) (sin_sq_add_cos_sq a)]
  have hb : sin a ^ 2 / 2 ≤ 1 - cos a := by nlinarith [sin_sq_add_cos_sq a, sq_nonneg (1 - cos a)]
  have hc' := cos_le_one a
  calc
    _ ≤ L - 1 + L * (sin a ^ 2 / 2) := by
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / (4*L)) hs 2
      have hh' : L * ((1 / (4 * L)) ^ 2 / 2) = 1 / (32 * L) := by field_simp; ring
      rw [← hh']
      gcongr
    _ ≤ L - 1 + L * (1-cos a) := by gcongr
    _ ≤ shape L a := by
      rw [hh, le_sub_iff_add_le, le_div_iff₀ (by linarith)]
      have h := mul_nonneg (show 0 ≤ L by positivity) (sq_nonneg (1 - cos a))
      nlinarith [mul_nonneg (sub_nonneg.mpr hc') (show 0 ≤ cos a by linarith)]

lemma phase_compare (r L a t x y : ℝ) (hr : 0 < r) (hL : 10 ≤ L) (ht : t ∈ Icc 0 (π/2))
    (hx : x = r*cos t) (hy : y = r*sin t) (hmax : shape L t ≤ shape L a)
    (hgap : L-1+1/(32*L) ≤ shape L a) :
    let D := r * (shape L t - shape L a)
    Real.exp D * (1+Real.exp (-π*y)) ≤ 1 + Real.exp (-(r / (32*L))) ∧
    (x ≤ r/2 → Real.exp D * (1+Real.exp (-π*y)) ≤ 2 * Real.exp (-r)) := by
  dsimp only
  have ht0 := ht.1
  have ht1 := ht.2
  have hy0 : 0 ≤ y := by rw [hy]; exact mul_nonneg hr.le (sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [pi_pos]))
  have hyr : y ≤ r := by rw [hy]; nlinarith [sin_le_one t]
  have hident : r * shape L t = (L-1)*x+(π/2-t)*y := by rw [hx, hy]; unfold shape; ring
  have hx' : x ≤ r := by rw [hx]; nlinarith [cos_le_one t]
  have hg' : L - 1 ≤ shape L a := by linarith [show 0 ≤ 1/(32*L) by positivity]
  constructor
  · rw [mul_add, mul_one, ← Real.exp_add]
    apply add_le_add
    · apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr hmax)
    · apply Real.exp_le_exp.mpr
      have h1 : r*(shape L t - shape L a) - π*y ≤ r*(L-1) - r*shape L a := by
        have H1 := mul_le_mul_of_nonneg_left hx' (show 0 ≤ L-1 by linarith)
        have H2 := mul_nonpos_of_nonpos_of_nonneg (show π/2-t-π ≤ 0 by linarith [pi_pos]) hy0
        nlinarith only [hident, H1, H2]
      have h2 := mul_le_mul_of_nonneg_left hgap hr.le
      rw [show r/(32*L) = r*(1/(32*L)) by ring]
      linarith only [h1, h2]
  · intro hhx
    have h1 := mul_le_mul_of_nonneg_left hhx (show 0 ≤ L-1 by linarith)
    have h2 : (π/2-t)*y ≤ (π/2)*r := mul_le_mul (by linarith) hyr hy0 (by positivity)
    have h3 : 1+(L-1)/2+π/2 ≤ L-1 := by linarith [pi_lt_four]
    have h4 := mul_le_mul_of_nonneg_left (h3.trans hg') hr.le
    have he : Real.exp (r*(shape L t-shape L a)) ≤ Real.exp (-r) := Real.exp_le_exp.mpr (by nlinarith only [h1,h2,h4,hident])
    have he' : Real.exp (-π*y) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pi_pos.le) hy0)
    simpa [mul_comm (2:ℝ)] using mul_le_mul he (show 1+Real.exp (-π*y) ≤ 2 by linarith) (by positivity) (Real.exp_pos (-r)).le

lemma bd_circle {r : ℝ} (hr : 1 < r) : BddAbove ((fun s : ℂ => ‖riemannZeta s‖) '' Metric.sphere (0 : ℂ) r) := by
  have hc : ContinuousOn (fun s : ℂ => ‖riemannZeta s‖) (Metric.sphere 0 r) := by
    intro s hs
    refine ((differentiableAt_riemannZeta ?_).continuousAt.norm).continuousWithinAt
    rintro rfl
    simp at hs
    linarith
  exact ((isCompact_sphere 0 r).image_of_continuousOn hc).bddAbove

lemma choose_polar (r t : ℝ) (hr : 0 < r) (ht : t ∈ Ioo 0 (π/2)) :
    ∃ w : ℂ, ‖w‖ = r ∧ w.re = r*cos t ∧ w.im = r*sin t ∧ w.arg = t := by
  let w : ℂ := (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · simp [w, Complex.norm_exp, abs_of_pos hr]
  · simp [w, Complex.exp_re, Complex.mul_re]
  · simp [w, Complex.exp_im, Complex.mul_im]
  · rw [show w = (r:ℂ) * Complex.exp ((t:ℂ)*Complex.I) by rfl, Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I]
    apply (toIocMod_eq_self two_pi_pos).2
    constructor <;> linarith [ht.1, ht.2, pi_pos]

lemma logR_top : Tendsto zetaLogRadius atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity : 0 < 2*π))

lemma logR_ratio_top : Tendsto (fun r : ℝ => r / zetaLogRadius r) atTop atTop := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop (2*π) 0 1 (by positivity : (2*π : ℝ) ≠ 0)).comp
    (tendsto_id.atTop_div_const (by positivity : 0 < 2*π))
  have h' : Tendsto (fun r : ℝ => zetaLogRadius r / r) atTop (𝓝 0) := by
    convert h using 1
    ext r
    simp [zetaLogRadius, mul_div_cancel₀ _ (show 2*π ≠ 0 by positivity)]
  have hp : ∀ᶠ r : ℝ in atTop, 0 < zetaLogRadius r / r := by
    filter_upwards [eventually_gt_atTop (0:ℝ), (tendsto_atTop.1 logR_top 1)] with r hr hR
    positivity
  have ht := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨h', hp⟩)
  simpa [Function.comp_def, inv_div] using ht

lemma decay (c : ℝ) (hc : 0 < c) : Tendsto (fun r : ℝ => Real.exp (-c * (r / zetaLogRadius r))) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => c * (r / zetaLogRadius r)) atTop atTop := logR_ratio_top.const_mul_atTop hc
  simpa [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)

lemma shift_top (c : ℝ) : Tendsto (fun r : ℝ => r / 2 - c) atTop atTop :=
  tendsto_atTop_add_const_right atTop (-c) (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2))

lemma dyadic (c : ℝ) : Tendsto (fun r : ℝ => (2:ℝ) ^ (c - r / 2)) atTop (𝓝 0) := by
  have h' := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ((shift_top c).const_mul_atTop (Real.log_pos (by norm_num : (1:ℝ)<2))))
  convert h' using 1
  ext r
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  simp only [Function.comp_apply]
  congr 1
  ring

noncomputable def tb (A r : ℝ) : ℝ := A*(2:ℝ)^(1-r/2)
noncomputable def eb (r : ℝ) : ℝ := 2/(r/2-1)
noncomputable def pb (r : ℝ) : ℝ := Real.exp (-(r/(32*zetaLogRadius r)))
noncomputable def qb (r : ℝ) : ℝ := Real.exp (-π*r/(4*zetaLogRadius r))
noncomputable def ub (A r : ℝ) : ℝ := max (Real.exp (eb r)*(1+tb A r)*(1+pb r)) 1
noncomputable def lb (A r : ℝ) : ℝ := Real.exp (-eb r)*(1-tb A r)*(1-qb r)

lemma limit_squeeze (A C : ℝ) (θ : ℝ → ℝ)
    (he : ∀ (r : ℝ), 10 ≤ r → 10 ≤ zetaLogRadius r → tb A r < 1 → C*Real.exp (-r) ≤ 1 →
      (Real.exp 2*(1+A)*2)*Real.exp (-r) ≤ 1 →
      lb A r ≤ zetaCircleMax r / zetaEquivalent r (θ r) ∧ zetaCircleMax r / zetaEquivalent r (θ r) ≤ ub A r) :
    Tendsto (fun r => zetaCircleMax r / zetaEquivalent r (θ r)) atTop (𝓝 1) := by
  have hE : Tendsto eb atTop (𝓝 0) := by
    unfold eb
    simpa [Function.comp_def, div_eq_mul_inv] using (tendsto_const_nhds (x := (2:ℝ))).mul (tendsto_inv_atTop_zero.comp (shift_top 1))
  have hT : Tendsto (tb A) atTop (𝓝 0) := by
    unfold tb
    simpa using (tendsto_const_nhds (x := A)).mul (dyadic 1)
  have hP : Tendsto pb atTop (𝓝 0) := by convert decay (1/32) (by norm_num) using 1; ext r; dsimp [pb]; congr 1; ring
  have hQ : Tendsto qb atTop (𝓝 0) := by convert decay (π/4) (by positivity) using 1; ext r; dsimp [qb]; congr 1; ring
  have he₁ : Tendsto (fun r => Real.exp (eb r)) atTop (𝓝 1) := by
    simpa only [Real.exp_zero, Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hE
  have he₂ : Tendsto (fun r => Real.exp (-eb r)) atTop (𝓝 1) := by
    have hh : Tendsto (fun r => -eb r) atTop (𝓝 0) := by simpa using hE.neg
    simpa only [Real.exp_zero, Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hh
  have hU : Tendsto (ub A) atTop (𝓝 1) := by
    unfold ub
    simpa using ((he₁.mul ((tendsto_const_nhds (x := (1:ℝ))).add hT)).mul
      ((tendsto_const_nhds (x := (1:ℝ))).add hP)).max (tendsto_const_nhds (x := (1:ℝ)))
  have hV : Tendsto (lb A) atTop (𝓝 1) := by
    unfold lb
    simpa using (he₂.mul ((tendsto_const_nhds (x := (1:ℝ))).sub hT)).mul
      ((tendsto_const_nhds (x := (1:ℝ))).sub hQ)
  have hdec : Tendsto (fun r : ℝ => Real.exp (-r)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hconst (c : ℝ) : ∀ᶠ r : ℝ in atTop, c*Real.exp (-r) ≤ 1 := by
    have hh : Tendsto (fun r : ℝ => c*Real.exp (-r)) atTop (𝓝 0) := by simpa using (tendsto_const_nhds (x := c)).mul hdec
    exact ((tendsto_order.1 hh).2 1 zero_lt_one).mono fun _ h => h.le
  have hgood : ∀ᶠ r : ℝ in atTop, lb A r ≤ zetaCircleMax r / zetaEquivalent r (θ r) ∧ zetaCircleMax r / zetaEquivalent r (θ r) ≤ ub A r := by
    filter_upwards [eventually_ge_atTop (10:ℝ), tendsto_atTop.1 logR_top 10, (tendsto_order.1 hT).2 1 zero_lt_one,
      hconst C, hconst (Real.exp 2*(1+A)*2)] with r h₁ h₂ h₃ h₄ h₅
    exact he r h₁ h₂ h₃ h₄ h₅
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hV hU (hgood.mono fun _ h => h.1) (hgood.mono fun _ h => h.2)

lemma coarse_zeta (C : ℝ) (hC : 0 ≤ C)
    (strip : ∀ z : ℂ, -2 ≤ z.re → z.re ≤ 2 → 4 ≤ ‖z‖ → ‖riemannZeta z‖ ≤ C*Real.exp (π/2*‖z‖))
    (s : ℂ) (hx : -2 ≤ s.re) (hr : 4 ≤ ‖s‖) : ‖riemannZeta s‖ ≤ (C+1+tailC)*Real.exp (π/2*‖s‖) := by
  have hA := tailC_nonneg
  by_cases hh : s.re ≤ 2
  · exact (strip s hx hh hr).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · have ht := (abs_le.mp (norm_zeta_tail s (by linarith))).2
    have hpow : (2:ℝ) ^ (2-s.re) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have hbound := mul_le_mul_of_nonneg_left hpow hA
    have H := (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ π/2*‖s‖))
    nlinarith [mul_le_mul_of_nonneg_left H (show 0 ≤ C+1+tailC by linarith)]

lemma ratio_phase (r t a : ℝ) (hr : 0 < r) :
    zetaEquivalent r t / zetaEquivalent r a = Real.exp (r*(shape (zetaLogRadius r) t-shape (zetaLogRadius r) a)) := by
  unfold zetaEquivalent shape
  rw [mul_div_mul_left _ _ (Real.sqrt_pos.2 (by positivity)).ne', ← Real.exp_sub]
  congr 1
  ring

lemma coarse_ratio (C r a : ℝ) (hr : 10 ≤ r) (hL : 10 ≤ zetaLogRadius r)
    (hg' : zetaLogRadius r - 1 ≤ shape (zetaLogRadius r) a) (hC : C*Real.exp (-r) ≤ 1)
    (z : ℂ) (hz : ‖riemannZeta z‖ ≤ C*Real.exp (π/2*r)) : ‖riemannZeta z‖ ≤ zetaEquivalent r a := by
  have hr' : 0 < r := by linarith
  have hrπ : 2*π < r := by linarith [pi_lt_four]
  have hS : 1 ≤ Real.sqrt (r/(2*π)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ (by positivity : 0 < 2*π)).2 (by simpa using hrπ.le))
  have hX : Real.exp (π/2*r+r) ≤ Real.exp (r*shape (zetaLogRadius r) a) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left (show π/2+1 ≤ shape (zetaLogRadius r) a by linarith [pi_lt_four]) hr'.le]
  refine hz.trans ?_
  calc
    _ = (C*Real.exp (-r))*Real.exp (π/2*r+r) := by rw [mul_assoc, ← Real.exp_add, show -r+(π/2*r+r)=π/2*r by ring]
    _ ≤ 1*Real.exp (r*shape (zetaLogRadius r) a) := mul_le_mul hC hX (Real.exp_pos _).le zero_le_one
    _ ≤ zetaEquivalent r a := by unfold zetaEquivalent; exact mul_le_mul_of_nonneg_right hS (Real.exp_pos _).le

lemma lower_ratio (r a : ℝ) (hr : 10 ≤ r) (hL : 10 ≤ zetaLogRadius r)
    (w : ℂ) (hw : ‖w‖ = r) (hx' : r/2 ≤ w.re) (hy' : r/(4*zetaLogRadius r) ≤ w.im) (ht : w.arg = a)
    (hTr : tb tailC r < 1) : lb tailC r ≤ ‖riemannZeta (-w)‖ / zetaEquivalent r a := by
  have hr' : 0 < r := by linarith
  have hp : 0 < zetaEquivalent r a := by unfold zetaEquivalent; positivity
  have hp' : 0 < r/2-1 := by linarith
  have hx : 2 ≤ w.re := by linarith
  have hA := tailC_nonneg
  have herr := stir_gamma w hx
  have hz := norm_zeta_tail (1+w) (by simp; linarith)
  have hc := cosFactor_err w
  have hEw : 2 / (w.re-1) ≤ 2/(r/2-1) := by gcongr
  have H₁ : Real.exp (-(2/(r/2-1))) ≤ Real.exp (stirErr w) := Real.exp_le_exp.mpr (by linarith [(abs_le.mp herr).1])
  have H₀ : tailC * (2:ℝ) ^ (2-(1+w).re) ≤ tailC * (2:ℝ)^(1-r/2) := by
    simp only [Complex.add_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hA
  have H₂ : 1-tailC*(2:ℝ)^(1-r/2) ≤ ‖riemannZeta (1+w)‖ := by linarith [(abs_le.mp hz).1]
  have hQw : Real.exp (-π*w.im) ≤ Real.exp (-π*r/(4*zetaLogRadius r)) := by
    apply Real.exp_le_exp.mpr
    rw [show -π*r/(4*zetaLogRadius r) = -π*(r/(4*zetaLogRadius r)) by ring]
    nlinarith [mul_le_mul_of_nonneg_left hy' pi_pos.le]
  have H₃ : 1-Real.exp (-π*r/(4*zetaLogRadius r)) ≤ cosFactor w := by linarith [(abs_le.mp hc).1]
  have H₄ : 0 ≤ 1-Real.exp (-π*r/(4*zetaLogRadius r)) := by
    rw [sub_nonneg, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [pi_pos]) (by linarith)
  rw [left_formula w hx, hw, ht, mul_div_cancel_left₀ _ hp.ne']
  exact mul_le_mul (mul_le_mul H₁ H₂ (sub_nonneg.mpr hTr.le) (Real.exp_pos _).le) H₃ H₄ (by positivity)

lemma upper_ratio (r a : ℝ) (hr : 10 ≤ r) (hL : 10 ≤ zetaLogRadius r) (ha : a ∈ Ioo 0 (π/2))
    (he : zetaLogRadius r*tan a = π/2-a)
    (hgap : zetaLogRadius r-1+1/(32*zetaLogRadius r) ≤ shape (zetaLogRadius r) a)
    (hD' : (Real.exp 2*(1+tailC)*2)*Real.exp (-r) ≤ 1)
    (w : ℂ) (hw : ‖w‖ = r) (hx : 2 ≤ w.re) (hy : 0 ≤ w.im) :
    ‖riemannZeta (-w)‖ / zetaEquivalent r a ≤ ub tailC r := by
  have hr' : 0 < r := by linarith
  have hp : 0 < r/2-1 := by linarith
  have hx' : 0 < w.re-1 := by linarith
  have hA := tailC_nonneg
  have ht : w.arg ∈ Icc 0 (π/2) := ⟨Complex.arg_nonneg_iff.mpr hy,
    (Complex.arg_lt_pi_div_two_iff.mpr (.inl (by linarith))).le⟩
  have hphase := phase_compare r (zetaLogRadius r) a w.arg w.re w.im hr' hL ht
    (by rw [← hw]; exact (Complex.norm_mul_cos_arg w).symm)
    (by rw [← hw]; exact (Complex.norm_mul_sin_arg w).symm) (shape_max (by linarith) ha he ht) hgap
  let D := r*(shape (zetaLogRadius r) w.arg-shape (zetaLogRadius r) a)
  have hratio : zetaEquivalent r w.arg / zetaEquivalent r a = Real.exp D := ratio_phase r w.arg a hr'
  have hcr := (abs_le.mp (cosFactor_err w)).2
  have hzt := (abs_le.mp (norm_zeta_tail (1+w) (by simp; linarith))).2
  have hst := (abs_le.mp (stir_gamma w hx)).2
  have h1 : Real.exp D * cosFactor w ≤ Real.exp D * (1+Real.exp (-π*w.im)) :=
    mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  rw [left_formula w hx, hw, mul_comm, mul_div_assoc, hratio]
  rw [show Real.exp (stirErr w) * ‖riemannZeta (1+w)‖ * cosFactor w * Real.exp D =
    (Real.exp (stirErr w)*‖riemannZeta (1+w)‖)*(Real.exp D*cosFactor w) by ring]
  by_cases HH : w.re ≤ r/2
  · apply le_trans _ (le_max_right _ _)
    have hF : stirErr w ≤ 2 := hst.trans (by rw [div_le_iff₀ hx']; linarith)
    have hZ : ‖riemannZeta (1+w)‖ ≤ 1+tailC := by
      have hpow : (2:ℝ) ^ (2-(1+w).re) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp; linarith)
      linarith [mul_le_mul_of_nonneg_left hpow hA]
    refine le_trans ?_ hD'
    have hh := mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr hF) hZ (norm_nonneg _) (Real.exp_pos _).le)
      (h1.trans (hphase.2 HH)) (mul_nonneg (Real.exp_pos _).le (cosFactor_nonneg w)) (by positivity : 0 ≤ Real.exp 2*(1+tailC))
    simpa only [mul_assoc] using hh
  · apply le_trans _ (le_max_left _ _)
    have hF : stirErr w ≤ 2/(r/2-1) := by apply hst.trans; gcongr; linarith
    have hZ : ‖riemannZeta (1+w)‖ ≤ 1+tailC*(2:ℝ)^(1-r/2) := by
      have hpow : (2:ℝ) ^ (2-(1+w).re) ≤ (2:ℝ) ^ (1-r/2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simp; linarith)
      linarith [mul_le_mul_of_nonneg_left hpow hA]
    exact mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr hF) hZ (norm_nonneg _) (Real.exp_pos _).le)
      (h1.trans hphase.1) (mul_nonneg (Real.exp_pos _).le (cosFactor_nonneg w)) (by unfold eb tb; positivity)

lemma circle_bounds (r a : ℝ) (hr : 10 ≤ r) (ha : a ∈ Ioo 0 (π/2))
    (hg : 1/2 ≤ cos a ∧ 1/(4*zetaLogRadius r) ≤ sin a)
    (lower : ∀ w : ℂ, ‖w‖ = r → r/2 ≤ w.re → r/(4*zetaLogRadius r) ≤ w.im → w.arg = a →
      lb tailC r ≤ ‖riemannZeta (-w)‖ / zetaEquivalent r a)
    (upper : ∀ w : ℂ, ‖w‖ = r → 2 ≤ w.re → 0 ≤ w.im →
      ‖riemannZeta (-w)‖ / zetaEquivalent r a ≤ ub tailC r)
    (coarse : ∀ s : ℂ, ‖s‖ = r → -2 ≤ s.re → ‖riemannZeta s‖ ≤ zetaEquivalent r a) :
    lb tailC r ≤ zetaCircleMax r / zetaEquivalent r a ∧ zetaCircleMax r / zetaEquivalent r a ≤ ub tailC r := by
  have hr' : 0 < r := by linarith
  have hp : 0 < zetaEquivalent r a := by unfold zetaEquivalent; positivity
  constructor
  · obtain ⟨w, hw, hx, hy, ht⟩ := choose_polar r a hr' ha
    have hx' : r/2 ≤ w.re := by rw [hx]; nlinarith [hg.1]
    have hy' : r/(4*zetaLogRadius r) ≤ w.im := by
      rw [hy, show r/(4*zetaLogRadius r)=r*(1/(4*zetaLogRadius r)) by ring]
      exact mul_le_mul_of_nonneg_left hg.2 hr'.le
    refine (lower w hw hx' hy' ht).trans (div_le_div_of_nonneg_right ?_ hp.le)
    exact le_csSup (bd_circle (by linarith)) ⟨-w, by simpa using hw, rfl⟩
  · apply (div_le_iff₀ hp).2
    apply csSup_le (by exact ⟨‖riemannZeta (r:ℂ)‖, ⟨r, by simp [abs_of_pos hr'], rfl⟩⟩)
    rintro v ⟨s, hs', rfl⟩
    have hsn : ‖s‖ = r := by simpa using hs'
    apply (div_le_iff₀ hp).1
    by_cases hsr : -2 ≤ s.re
    · exact ((div_le_iff₀ hp).2 (by simpa using coarse s hsn hsr)).trans (le_max_right _ _)
    · by_cases hi : 0 ≤ (-s).im
      · simpa using upper (-s) (by simpa using hsn) (by simp; linarith) hi
      · have hh := upper ((starRingEnd ℂ) (-s)) (by simpa using hsn) (by simp; linarith)
          (by simpa using (neg_nonneg.mpr (le_of_not_ge hi)))
        rw [← map_neg, neg_neg, riemannZeta_conj, Complex.norm_conj] at hh
        exact hh

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_345793.main := by
  classical
  have h (r : ℝ) (hr : 2 * π < r) := OMA.growth_angle (zetaLogRadius r)
    (Real.log_pos ((lt_div_iff₀ (by positivity : 0 < 2 * π)).2 (by simpa using hr)))
  let θ : ℝ → ℝ := fun r => if hr : 2 * π < r then (h r hr).exists.choose else 0
  have hθ (r : ℝ) (hr : 2*π < r) : θ r ∈ Ioo 0 (π/2) ∧ zetaLogRadius r*tan (θ r) = π/2-θ r := by
    simpa only [θ, dif_pos hr] using (h r hr).exists.choose_spec
  refine ⟨θ, ?_, ?_⟩
  · intro r hr t
    constructor
    · intro hh
      simpa only [θ, dif_pos hr] using (h r hr).unique hh (h r hr).exists.choose_spec
    · intro hh
      rw [hh]
      exact hθ r hr
  · obtain ⟨C,hC,hstrip⟩ := OMA.zeta_strip
    apply OMA.limit_squeeze OMA.tailC (C+1+OMA.tailC) θ
    intro r hr hL hT hC' hD'
    obtain ⟨ha,he⟩ := hθ r (by linarith [pi_lt_four])
    obtain ⟨hc,hs,hgap⟩ := OMA.shape_gap (by linarith : 2 ≤ zetaLogRadius r) ha he
    refine OMA.circle_bounds r (θ r) hr ha ⟨hc,hs⟩ (fun w hw hx hy ht => OMA.lower_ratio r (θ r) hr hL w hw hx hy ht hT)
      (OMA.upper_ratio r (θ r) hr hL ha he hgap hD') ?_
    intro s hsn hsr
    have hg' : zetaLogRadius r - 1 ≤ OMA.shape (zetaLogRadius r) (θ r) := by
      linarith [show 0 ≤ 1/(32*zetaLogRadius r) by positivity]
    apply OMA.coarse_ratio (C+1+OMA.tailC) r (θ r) hr hL hg' hC'
    rw [← hsn]
    exact OMA.coarse_zeta C hC hstrip s hsr (by rw [hsn]; linarith)