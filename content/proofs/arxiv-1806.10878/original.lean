import OMAStatements.S_arxiv_1806_10878
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_10878.main := by
  intro p hlo hhi
  have hp : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  let F (u : unitInterval × unitInterval) : ℝ :=
    ((u.1 : ℝ) + u.2) ^ p + (u.1 : ℝ) ^ p + (1 + (u.2 : ℝ)) ^ p
  have hFc : Continuous F := by dsimp [F]; fun_prop (disch := positivity)
  have mono (t : unitInterval) : StrictMono fun s : unitInterval => F (t, s) := fun a b hab => by
    have hlt : (a : ℝ) < b := hab
    exact add_lt_add_of_lt_of_le
      (add_lt_add_left (Real.rpow_lt_rpow (add_nonneg t.2.1 a.2.1) (add_lt_add_right hlt _) hp0) _)
      (Real.rpow_le_rpow (by linarith [a.2.1]) (by linarith) hp0.le)
  have hex (t : unitInterval) : ∃ s : unitInterval, F (t, s) = 3 := by
    have hc : Continuous fun s : unitInterval => F (t, s) :=
      hFc.comp (continuous_const.prodMk continuous_id)
    have h0 : F (t, 0) ≤ 3 := by
      have := Real.rpow_le_rpow t.2.1 t.2.2 hp0.le
      simp [F] at this ⊢; linarith
    have h1 : 3 ≤ F (t, 1) := by
      have r1 := Real.rpow_le_rpow zero_le_one (by linarith [t.2.1] : 1 ≤ (t : ℝ) + 1) hp0.le
      have r2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp.le
      simp only [F, Icc.coe_one, Real.one_rpow, Real.rpow_one] at r1 r2 ⊢
      norm_num at *; linarith [Real.rpow_nonneg t.2.1 p]
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc (zero_le_one : (0 : unitInterval) ≤ 1)
      hc.continuousOn ⟨h0, h1⟩
    exact ⟨s, hs⟩
  choose s hs using hex
  have hsc : Continuous s := continuous_iff_isClosed.mpr fun K hK => by
    have he : s ⁻¹' K = Prod.fst '' ({u | F u = 3} ∩ Prod.snd ⁻¹' K) := by
      ext t; refine ⟨fun h => ⟨(t, s t), ⟨hs t, h⟩, rfl⟩, ?_⟩
      rintro ⟨⟨w, b⟩, ⟨hb, hK'⟩, rfl⟩
      simpa [(mono w).injective ((hs w).trans hb.symm)] using hK'
    exact he ▸ isClosedMap_fst_of_compactSpace _
      ((isClosed_eq hFc continuous_const).inter (hK.preimage continuous_snd))
  have hs1 : s 1 = 0 := (mono 1).injective (by rw [hs]; norm_num [F])
  let g (t : unitInterval) : ℝ := (s t : ℝ) ^ p + (1 - (t : ℝ)) ^ p + (1 + (t : ℝ) + s t) ^ p
  have hg : Continuous g := by dsimp [g]; fun_prop (disch := positivity)
  have g1 : g 1 ≤ 3 := by
    have := (Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)).mp hhi
    simpa [g, hs1, Real.zero_rpow hp0.ne', show (1 : ℝ) + 1 = 2 by norm_num] using this
  have g0 : 3 ≤ g 0 := by
    have := hs 0
    simp [F, g, Real.zero_rpow hp0.ne'] at this ⊢; linarith
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc' (zero_le_one : (0 : unitInterval) ≤ 1)
    hg.continuousOn ⟨g1, g0⟩
  let c : ℝ := (3⁻¹ : ℝ) ^ p⁻¹
  have hc : 0 ≤ c := by positivity
  have hcp : c ^ p = 3⁻¹ := Real.rpow_inv_rpow (by norm_num) hp0.ne'
  have ha : 0 ≤ (t : ℝ) := t.2.1
  have hb : 0 ≤ (s t : ℝ) := (s t).2.1
  refine ⟨c * (t + s t), c * t, c * (1 + s t), mul_nonneg hc ha,
    mul_le_mul_of_nonneg_left (by linarith) hc, mul_le_mul_of_nonneg_left (by linarith [t.2.2]) hc,
    ?_, ?_, ?_⟩
  · rw [Real.mul_rpow hc (by positivity), Real.mul_rpow hc ha, Real.mul_rpow hc (by positivity), hcp]
    linarith [hs t]
  · rw [show c * (t + s t) - c * t = c * s t by ring,
      show c * (1 + s t) - c * (t + s t) = c * (1 - t) by ring,
      show c * t + c * (1 + s t) = c * (1 + t + s t) by ring,
      Real.mul_rpow hc hb, Real.mul_rpow hc (by linarith [t.2.2]), Real.mul_rpow hc (by positivity), hcp]
    linarith [ht]
  · rw [show -(c * (t + s t)) + c * t + c * (1 + s t) = c by ring, hcp]; norm_num
