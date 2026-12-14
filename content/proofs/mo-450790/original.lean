import OMAStatements.S_mo_450790

open OMA.S_mo_450790
open MeasureTheory Set Filter
open scoped ENNReal

namespace OMA.P_mo_450790

instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

lemma two_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

noncomputable def transVec (k : ℤ) (v : H) : H :=
  ⟨fun i => v (i + k), memℓp_gen (by
    exact (Equiv.addRight k).summable_iff.mpr ((lp.memℓp v).summable two_pos))⟩

lemma trans_norm (k : ℤ) (v : H) : ‖transVec k v‖ = ‖v‖ := by
  rw [lp.norm_eq_tsum_rpow two_pos, lp.norm_eq_tsum_rpow two_pos]
  congr 1
  exact (Equiv.addRight k).tsum_eq (fun i => ‖v i‖ ^ (2 : ℝ≥0∞).toReal)

noncomputable def shift (k : ℤ) : Operators :=
  LinearMap.mkContinuous
    { toFun := transVec k
      map_add' := by intros; apply lp.ext; rfl
      map_smul' := by intros; apply lp.ext; rfl } 1 (by
        intro v
        change ‖transVec k v‖ ≤ 1 * ‖v‖
        rw [trans_norm, one_mul])

lemma shift_apply (k : ℤ) (v : H) (i : ℤ) : shift k v i = v (i+k) := rfl

lemma shift_bound (k : ℤ) : ‖shift k‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖transVec k v‖ ≤ 1 * ‖v‖
  rw [trans_norm, one_mul]

noncomputable def P (i : ℤ) : Operators :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ℤ => ℂ) 2 i).comp
    (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 i)

lemma P_apply (i : ℤ) (v : H) : P i v = lp.single 2 i (v i) := rfl

lemma corner (i j k : ℤ) (h : i+k ≠ j) : P i * shift k * P j = 0 := by
  ext v : 1
  change P i (shift k (P j v)) = 0
  rw [P_apply, shift_apply, P_apply, lp.single_apply_ne _ _ _ h, lp.single_zero]

lemma const_adm (u : Operators) : admissible (fun _ => u) :=
  ⟨stronglyMeasurable_const, ‖u‖, fun _ => le_rfl⟩

lemma mul_adm {f g : OperatorFunctions} (hf : admissible f) (hg : admissible g) :
    admissible (f*g) := by
  obtain ⟨hmf, A, hA⟩ := hf
  obtain ⟨hmg, B, hB⟩ := hg
  exact ⟨hmf.mul hmg, A*B, fun x => (norm_mul_le _ _).trans
    (mul_le_mul (hA x) (hB x) (norm_nonneg _) ((norm_nonneg _).trans (hA x)))⟩

noncomputable def gate (q : ℚ × ℚ) : OperatorFunctions :=
  (Ioo (q.1 : ℝ) (q.2 : ℝ)).indicator (fun _ => 1)

lemma gate_adm (q : ℚ × ℚ) : admissible (gate q) := by
  refine ⟨stronglyMeasurable_const.indicator measurableSet_Ioo, ‖(1 : Operators)‖, ?_⟩
  intro x
  by_cases hx : x ∈ Ioo (q.1 : ℝ) (q.2 : ℝ)
  · simp [gate, Set.indicator_of_mem hx]
  · simp [gate, Set.indicator_of_notMem hx]

noncomputable def idx (t x : ℝ) : ℤ := ⌊(|x-t|)⁻¹⌋

lemma idx_meas (t : ℝ) : Measurable (idx t) := by
  unfold idx
  fun_prop

lemma shift_adm (t : ℝ) (s : ℤ → ℤ) : admissible (fun x => shift (s (idx t x))) := by
  refine ⟨?_, 1, fun x => shift_bound _⟩
  exact (continuous_of_discreteTopology : Continuous (shift ∘ s)).comp_stronglyMeasurable
    (idx_meas t).stronglyMeasurable

end OMA.P_mo_450790

open OMA.P_mo_450790

theorem OMA.solution : type_of% @OMA.S_mo_450790.main := by
  classical
  rintro ⟨L, hrep, heq, hmul, hone⟩
  let p : ℤ → OperatorFunctions := fun i _ => P i
  have hp : ∀ i, admissible (p i) := fun i => const_adm _
  have hz : admissible (0 : OperatorFunctions) := const_adm 0
  have hπ : ∀ᵐ t ∂probability, ∀ i, L (p i) t = P i :=
    ae_all_iff.2 (fun i => hrep _ (hp i))
  have hg : ∀ᵐ t ∂probability, ∀ q, L (gate q) t = gate q t :=
    ae_all_iff.2 (fun q => hrep _ (gate_adm q))
  have hnonzero : probability ≠ 0 := by
    intro h
    have := congrArg (fun m : Measure ℝ => m univ) h
    simp [probability, Real.volume_Icc] at this
  letI : NeBot (ae probability) := ae_neBot.2 hnonzero
  obtain ⟨t, ht, hgt, hzt⟩ := (hπ.and (hg.and (hrep _ hz))).exists
  let f : OperatorFunctions := fun x => shift (idx t x)
  let g : OperatorFunctions := fun x => shift (-idx t x)
  have hf : admissible f := shift_adm t id
  have hg' : admissible g := shift_adm t (fun k => -k)
  have hcorn : ∀ i j, P i * L f t * P j = 0 := by
    intro i j
    let N : ℤ := |j-i| + 1
    have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by dsimp [N]; positivity)
    obtain ⟨a, ha, hat⟩ := exists_rat_btwn (show t - (N : ℝ)⁻¹ < t by linarith [inv_pos.mpr hN])
    obtain ⟨b, htb, hb⟩ := exists_rat_btwn (show t < t + (N : ℝ)⁻¹ by linarith [inv_pos.mpr hN])
    let q : ℚ × ℚ := (a,b)
    have hq : gate q t = 1 := Set.indicator_of_mem (show t ∈ Ioo (a : ℝ) (b : ℝ) from ⟨hat, htb⟩) _
    have hlocal : (p i * f * p j) * gate q =ᵐ[probability] 0 := by
      have hne : ∀ᵐ x ∂probability, x ≠ t := by
        unfold probability
        exact Measure.ae_ne _ _
      filter_upwards [hne] with x hxt
      change (P i * shift (idx t x) * P j) * gate q x = 0
      by_cases hx : x ∈ Ioo (a : ℝ) (b : ℝ)
      · have hd : 0 < |x-t| := abs_pos.mpr (sub_ne_zero.mpr hxt)
        have hdist : |x-t| ≤ (N : ℝ)⁻¹ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hidx : N ≤ idx t x := Int.le_floor.mpr ((le_inv_comm₀ hN hd).2 hdist)
        have hk : i + idx t x ≠ j := by
          have := le_abs_self (j-i)
          dsimp [N] at hidx
          omega
        rw [corner _ _ _ hk, zero_mul]
      · have : gate q x = 0 := Set.indicator_of_notMem hx _
        rw [this, mul_zero]
    have he := heq _ _ (mul_adm (mul_adm (mul_adm (hp i) hf) (hp j)) (gate_adm q)) hz hlocal
    rw [hmul _ _ (mul_adm (mul_adm (hp i) hf) (hp j)) (gate_adm q),
      hmul _ _ (mul_adm (hp i) hf) (hp j), hmul _ _ (hp i) hf] at he
    have hv := congrFun he t
    change (L (p i) t * L f t * L (p j) t) * L (gate q) t = L 0 t at hv
    rw [ht i, ht j, hgt q, hq, mul_one, hzt] at hv
    exact hv
  have hLf : L f t = 0 := by
    apply lp.ext_continuousLinearMap (by norm_num)
    intro j
    apply ContinuousLinearMap.ext
    intro z
    apply lp.ext
    funext i
    have hi := congrArg (fun u : Operators => u (lp.single 2 j z) i) (hcorn i j)
    change P i (L f t (P j (lp.single 2 j z))) i = 0 at hi
    rw [P_apply j, lp.single_apply_self, P_apply i, lp.single_apply_self] at hi
    simpa using hi
  have hfg : f * g = 1 := by
    funext x
    ext v : 1
    apply lp.ext
    funext i
    change shift (idx t x) (shift (-idx t x) v) i = v i
    rw [shift_apply, shift_apply]
    have hi : i + idx t x + -idx t x = i := by omega
    rw [hi]
  have he := hmul f g hf hg'
  rw [hfg, hone] at he
  have hv := congrFun he t
  change (1 : Operators) = L f t * L g t at hv
  rw [hLf, zero_mul] at hv
  have hh := congrArg (fun u : Operators => u (lp.single 2 (0 : ℤ) 1) 0) hv
  change (lp.single (E := fun _ : ℤ => ℂ) 2 (0 : ℤ) (1 : ℂ)) 0 = 0 at hh
  simpa using hh
