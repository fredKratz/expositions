import OMAStatements.S_arxiv_2609_27384
import Mathlib

open MeasureTheory Set OMA.S_arxiv_2609_27384
open scoped ENNReal
noncomputable section

private def c : Constants := ⟨0, 3, 1, 1, 1/2, 1/2, 1/2, 1/4, by norm_num⟩
private def q1 (s : ℝ) : Measure ℝ := volume.restrict (Ioc s (s+1))
private def q2 : ℝ≥0∞ := 2⁻¹
private def q3 (s : ℝ) : Measure ℝ :=
  if s < 1 then q2 • q1 s + q2 • Measure.dirac (s+4)
  else if s = 1 then q1 1 else Measure.dirac s

private theorem q4 (s : ℝ) : q1 s univ = 1 := by simp [q1, Real.volume_Ioc]
private theorem q5 : q2 + q2 = 1 := by rw [← two_mul, q2]; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private theorem q6 : Measurable q3 := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hu : Measurable (fun s : ℝ => q1 s A) := by
    have h : MeasurableSet {p : ℝ × ℝ | p.2 ∈ A ∧ p.1 < p.2 ∧ p.2 ≤ p.1+1} :=
      (hA.preimage measurable_snd).inter ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.add_const 1)))
    have eq (s : ℝ) : Prod.mk s ⁻¹' {p : ℝ × ℝ | p.2 ∈ A ∧ p.1 < p.2 ∧ p.2 ≤ p.1+1} = A ∩ Ioc s (s+1) := rfl
    simpa only [q1, Measure.restrict_apply hA, eq] using measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) h
  have hd : Measurable (fun s : ℝ => Measure.dirac s A) :=
    (Measure.measurable_coe hA).comp Measure.measurable_dirac
  have hshift := hd.comp (measurable_id.add_const (4:ℝ))
  have kk (s : ℝ) : q3 s A = if s<1 then q2*q1 s A + q2*Measure.dirac (s+4) A else if s=1 then q1 1 A else Measure.dirac s A := by
    unfold q3; split_ifs <;> simp [Measure.smul_apply, smul_eq_mul]
  simp_rw [kk]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    ((measurable_const.mul hu).add (measurable_const.mul hshift))
    (Measurable.ite (measurableSet_singleton 1) measurable_const hd)

private theorem q7 (s : ℝ) : q1 s (Iio s) = 0 := by
  rw [q1, Measure.restrict_apply measurableSet_Iio]
  have hs : Iio s ∩ Ioc s (s+1) = ∅ := by ext y; simp; grind
  simp [hs]

private theorem q8 (s y : ℝ) (h : s < y) : 0 < q1 s (Iio y) := by
  rw [q1, Measure.restrict_apply measurableSet_Iio]
  let z := min y (s+1)
  have hz : s < z := lt_min h (by linarith)
  have inc : Ioo s z ⊆ Iio y ∩ Ioc s (s+1) := by
    intro x hx
    exact ⟨hx.2.trans_le (min_le_left _ _), hx.1, hx.2.le.trans (min_le_right _ _)⟩
  exact lt_of_lt_of_le (by simpa [Real.volume_Ioo] using ENNReal.ofReal_pos.mpr (sub_pos.mpr hz)) (measure_mono inc)

private theorem q9 (s : ℝ) : q3 s univ = 1 := by
  unfold q3
  split_ifs <;> simp [Measure.smul_apply, q4, smul_eq_mul, q5]

private theorem q10 (s : ℝ) : q3 s (Iio s) = 0 ∧ ∀ y > s, 0 < q3 s (Iio y) := by
  by_cases hs : s < 1
  · constructor
    · simp [q3, hs, Measure.smul_apply, smul_eq_mul, q7, Measure.dirac_apply' _ measurableSet_Iio,
        show ¬s+4 < s by linarith]
    · intro y hy
      simp only [q3, hs, if_true, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      exact lt_of_lt_of_le (pos_iff_ne_zero.mpr (mul_ne_zero (by norm_num [q2]) (q8 s y hy).ne')) (le_add_right le_rfl)
  · by_cases h : s = 1
    · subst s
      simpa [q3] using And.intro (q7 1) (q8 1)
    · simp [q3, hs, h, Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_apply]
      intro y hy; simp [hy]

private theorem q11 : candidate q3 id := by
  refine ⟨q6, ?_, fun s _ => q10 s, fun _ _ _ _ h => h⟩
  intro s hs
  exact ⟨(q9 s).le, measure_mono_null (Iio_subset_Iio hs) (q10 s).1⟩

private def q12 : Set ℝ := Icc 0 (1/4)
private def q13 (A : Set ℝ) : Set ℝ := (fun y : ℝ => y-4) ⁻¹' (A ∩ q12)

private theorem q14 {A : Set ℝ} (hA : MeasurableSet A) : MeasurableSet (q13 A) :=
  (hA.inter measurableSet_Icc).preimage (measurable_id.sub_const _)

private theorem q15 (A : Set ℝ) (hA : MeasurableSet A) {s : ℝ} (hs : s ≤ 2) :
    q1 s (q13 A) = 0 := by
  rw [q1, Measure.restrict_apply (q14 hA)]
  have hh : q13 A ∩ Ioc s (s+1) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro y ⟨⟨_, h₁, _⟩, _, h₂⟩
    change 0 ≤ y-4 at h₁
    linarith
  simp [hh]

private theorem q16 (A : Set ℝ) (hA : MeasurableSet A) {s : ℝ} (hs : s ∈ Icc 0 2) :
    q3 s (q13 A) = (A ∩ q12).indicator (fun _ => q2) s := by
  by_cases h : s < 1
  · have key : s+4 ∈ q13 A ↔ s ∈ A ∩ q12 := by simp [q13]
    simp only [q3, h, if_true, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      q15 A hA hs.2, mul_zero, zero_add, Measure.dirac_apply' _ (q14 hA),
      Set.indicator_apply, key]
    by_cases hb : s ∈ A ∩ q12
    · simp [Set.indicator_of_mem hb, Set.indicator_of_mem (key.mpr hb)]
    · simp [Set.indicator_of_notMem hb, Set.indicator_of_notMem (fun h => hb (key.mp h))]
  · have away : s ∉ A ∩ q12 := by
      rintro ⟨_, _, hu⟩
      change s ≤ 1/4 at hu
      linarith
    have empty : s ∉ q13 A := by
      rintro ⟨_, hl, _⟩
      change 0 ≤ s-4 at hl
      linarith [hs.2]
    rw [Set.indicator_of_notMem away]
    by_cases he : s = 1
    · subst s
      simpa [q3] using q15 A hA (s:=1) (by norm_num)
    · simp [q3, h, he, Measure.dirac_apply' _ (q14 hA), empty]

private theorem q17 (F : Measure ℝ) (hF : prior 2 F) (A : Set ℝ) (hA : MeasurableSet A) :
    F.bind q3 (q13 A) = q2 * F (A ∩ q12) := by
  rw [Measure.bind_apply (q14 hA) q6.aemeasurable]
  change (∫⁻ s, q3 s (q13 A) ∂F) = _
  calc
    _ = ∫⁻ s, (A ∩ q12).indicator (fun _ => q2) s ∂F := lintegral_congr_ae (hF.2.mono (fun _ hs => q16 A hA hs))
    _ = _ := by rw [lintegral_indicator (show MeasurableSet (A∩q12) from hA.inter measurableSet_Icc)]; simp

private theorem q18 (F G : Measure ℝ) (hF : prior 2 F) (hG : prior 2 G)
    (he : F.bind q3 = G.bind q3) : F.restrict q12 = G.restrict q12 := by
  ext A hA
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
  have h := congrArg (fun μ : Measure ℝ => μ (q13 A)) he
  rw [q17 F hF A hA, q17 G hG A hA] at h
  exact (ENNReal.mul_right_inj (by norm_num [q2]) (by norm_num [q2])).mp h

private theorem q19 : (Measure.dirac (1:ℝ)).bind q3 = (q1 1).bind q3 := by
  have hh : q3 =ᵐ[q1 1] (Measure.dirac : ℝ → Measure ℝ) := by
    apply (ae_restrict_mem (μ:=volume) (s:=Ioc (1:ℝ) (1+1)) measurableSet_Ioc).mono
    intro s hs
    simp [q3, not_lt.mpr hs.1.le, ne_of_gt hs.1]
  rw [Measure.bind_congr_right hh, Measure.bind_dirac, Measure.dirac_bind q6]
  simp [q3]

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2609_27384.main) := by
  intro h
  have hId : ∀ F G, prior 2 F → prior 2 G → regular c q3 id F → regular c q3 id G →
      F.bind q3 = G.bind q3 → scale (F.restrict q12) = scale (G.restrict q12) ∧
        F q12 = G q12 := by
    intro F G hF hG _ _ he
    have e := q18 F G hF hG he
    exact ⟨congrArg scale e, by simpa using congrArg (fun μ : Measure ℝ => μ univ) e⟩
  have p : prior 2 (Measure.dirac (1:ℝ)) := ⟨inferInstance, by simp⟩
  have q : prior 2 (q1 1) := by
    refine ⟨⟨q4 1⟩, ?_⟩
    apply (ae_restrict_mem (μ:=volume) (s:=Ioc (1:ℝ) (1+1)) measurableSet_Ioc).mono
    rintro x ⟨h₁,h₂⟩
    exact ⟨by linarith,by linarith⟩
  have e := (h c 2 (by norm_num) q3 id q11).mp hId _ _ p q q19
  have bad := congrArg (fun μ : Measure ℝ => μ {1}) e
  simpa [q1, Measure.restrict_apply (measurableSet_singleton (1:ℝ)), Set.singleton_inter_of_notMem] using bad

