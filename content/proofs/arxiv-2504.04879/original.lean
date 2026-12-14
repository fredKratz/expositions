import OMAStatements.S_arxiv_2504_04879
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.StrongLaw

namespace Arxiv250404879Disproof

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal Classical
open OMA.S_arxiv_2504_04879

abbrev Ω5 : Type := (ℕ × ℕ) → Bool

noncomputable def bernBool : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

instance : IsProbabilityMeasure bernBool where
  measure_univ := by
    simp [bernBool, ENNReal.inv_two_add_inv_two]

noncomputable def μ5 : Measure Ω5 :=
  Measure.infinitePi (fun _ : ℕ × ℕ => bernBool)

instance : IsProbabilityMeasure μ5 := by
  unfold μ5; infer_instance

def ξ5 (ν i : ℕ) (ω : Ω5) : ℝ :=
  if ω (ν, i) then 1 else -1

noncomputable def F2 (x : ℝ) : ℝ := (1 / 2 : ℝ) * x ^ 2

noncomputable def m5 : Fin 5 → ℝ := ![5 / 8, 3 / 8, 3 / 8, 1 / 8, 1 / 8]

lemma deriv_F2 (x : ℝ) : deriv F2 x = x := by
  have h : HasDerivAt F2 x x := by
    unfold F2
    have h1 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * t ^ 2) ((1 / 2 : ℝ) * (2 * x ^ (2 - 1))) x :=
      HasDerivAt.const_mul (1 / 2 : ℝ) (hasDerivAt_pow 2 x)
    convert h1 using 1
    ring
  exact h.deriv

lemma contDiff_F2 : ContDiff ℝ ⊤ F2 := by
  unfold F2
  fun_prop

lemma odd_deriv_F2 : Function.Odd (deriv F2) := by
  intro x
  simp [deriv_F2]

def rowFieldInt (r : Fin 5 → Bool) : ℤ :=
  (if r 0 then 5 else -5) + (if r 1 then 3 else -3) + (if r 2 then 3 else -3) +
  (if r 3 then 1 else -1) + (if r 4 then 1 else -1)

lemma rowFieldInt_ne_zero : ∀ r : Fin 5 → Bool, rowFieldInt r ≠ 0 := by
  decide

def rowOverlapInt (ν : Fin 5) (r : Fin 5 → Bool) : ℤ :=
  (if 0 < rowFieldInt r then 1 else -1) * (if r ν then 1 else -1)

lemma sum_rowOverlapInt (ν : Fin 5) :
    (∑ r : Fin 5 → Bool, rowOverlapInt ν r) =
      match ν with
      | ⟨0, _⟩ => 20
      | ⟨1, _⟩ => 12
      | ⟨2, _⟩ => 12
      | ⟨3, _⟩ => 4
      | ⟨4, _⟩ => 4 := by
  revert ν
  decide

lemma rowField_eq (r : Fin 5 → Bool) :
    (∑ μ : Fin 5, if m5 μ ≠ 0 then (if r μ then (1 : ℝ) else -1) * deriv F2 (m5 μ) else 0) =
      (rowFieldInt r : ℝ) / 8 := by
  rw [Fin.sum_univ_five]
  simp only [m5, deriv_F2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
    rowFieldInt]
  have h1 : (5 / 8 : ℝ) ≠ 0 := by norm_num
  have h2 : (3 / 8 : ℝ) ≠ 0 := by norm_num
  have h3 : (1 / 8 : ℝ) ≠ 0 := by norm_num
  simp only [h1, h2, h3, ne_eq, not_false_eq_true, ite_true]
  cases r 0 <;> cases r 1 <;> cases r 2 <;> cases r 3 <;> cases r 4 <;> norm_num

lemma hopfieldSign_rowField (r : Fin 5 → Bool) :
    hopfieldSign (∑ μ : Fin 5,
      if m5 μ ≠ 0 then (if r μ then (1 : ℝ) else -1) * deriv F2 (m5 μ) else 0) =
      if 0 < rowFieldInt r then (1 : ℝ) else -1 := by
  rw [rowField_eq]
  have hne := rowFieldInt_ne_zero r
  unfold hopfieldSign
  by_cases hpos : 0 < rowFieldInt r
  · have hposR : (0 : ℝ) < (rowFieldInt r : ℝ) / 8 := by positivity
    simp [hpos, hposR]
  · have hneg : rowFieldInt r < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
    have hnegR : (rowFieldInt r : ℝ) / 8 < 0 := by
      have : (rowFieldInt r : ℝ) < 0 := Int.cast_lt_zero.mpr hneg
      linarith
    have hnotpos : ¬ (0 : ℝ) < (rowFieldInt r : ℝ) / 8 := not_lt.mpr hnegR.le
    simp [hpos, hnegR, hnotpos]

def rowOf (i : ℕ) (ω : Ω5) : Fin 5 → Bool :=
  fun μ => ω (μ.val, i)

lemma mixedConfigCoord_eq (i : ℕ) (ω : Ω5) :
    mixedConfigCoord ξ5 F2 m5 i ω = if 0 < rowFieldInt (rowOf i ω) then 1 else -1 := by
  unfold mixedConfigCoord ξ5 rowOf
  exact hopfieldSign_rowField (fun μ => ω (μ.val, i))

lemma prod_coord_eq (ν : Fin 5) (i : ℕ) (ω : Ω5) :
    mixedConfigCoord ξ5 F2 m5 i ω * ξ5 ν.val i ω = (rowOverlapInt ν (rowOf i ω) : ℝ) := by
  rw [mixedConfigCoord_eq]
  unfold ξ5 rowOverlapInt rowOf
  by_cases h : 0 < rowFieldInt (fun μ : Fin 5 => ω (μ.val, i)) <;>
    cases ω (ν.val, i) <;> simp [h]

lemma measurable_ξ5 (ν i : ℕ) : Measurable (ξ5 ν i) := by
  have hf : Measurable (fun b : Bool => if b then (1 : ℝ) else -1) := measurable_of_countable _
  exact hf.comp (measurable_pi_apply (ν, i))

lemma iIndepFun_ξ5 : iIndepFun (fun p : ℕ × ℕ => ξ5 p.1 p.2) μ5 := by
  unfold μ5 ξ5
  exact iIndepFun_infinitePi
    (X := fun (_ : ℕ × ℕ) (b : Bool) => if b then (1 : ℝ) else -1)
    (fun _ => measurable_of_countable _)

lemma ξ5_prob_one (ν i : ℕ) : μ5 {ω | ξ5 ν i ω = 1} = 1 / 2 := by
  have hset : {ω : Ω5 | ξ5 ν i ω = 1} = (fun ω : Ω5 => ω (ν, i)) ⁻¹' {true} := by
    ext ω
    unfold ξ5
    cases ω (ν, i) <;> norm_num
  rw [hset]
  have hmp : (μ5.map (fun ω : Ω5 => ω (ν, i))) {true} = μ5 ((fun ω : Ω5 => ω (ν, i)) ⁻¹' {true}) :=
    Measure.map_apply (measurable_pi_apply (ν, i)) (measurableSet_singleton true)
  rw [← hmp, show μ5.map (fun ω : Ω5 => ω (ν, i)) = bernBool from Measure.infinitePi_map_eval _ _]
  simp [bernBool]

lemma map_rowOf (i : ℕ) :
    μ5.map (rowOf i) = Measure.infinitePi (fun _ : Fin 5 => bernBool) := by
  unfold μ5 rowOf
  have hinj : Function.Injective (fun μ : Fin 5 => (μ.val, i)) := by
    intro a b h
    exact Fin.ext (Prod.mk.inj h).1
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ × ℕ => bernBool) hinj

lemma integral_rowOverlap (ν : Fin 5) :
    ∫ ω, (rowOverlapInt ν (rowOf 0 ω) : ℝ) ∂μ5 = m5 ν := by
  have hmeas_row : Measurable (rowOf 0) :=
    measurable_pi_lambda _ (fun μ => measurable_pi_apply (μ.val, 0))
  have hmeas_g : Measurable (fun r : Fin 5 → Bool => (rowOverlapInt ν r : ℝ)) :=
    measurable_of_countable _
  rw [← integral_map hmeas_row.aemeasurable hmeas_g.aestronglyMeasurable, map_rowOf]
  have hfin : Measure.infinitePi (fun _ : Fin 5 => bernBool) = Measure.pi (fun _ : Fin 5 => bernBool) := by
    symm
    refine Measure.pi_eq (fun s _ => ?_)
    have hpi := Measure.infinitePi_pi (μ := fun _ : Fin 5 => bernBool) (s := Finset.univ) (t := s)
      (fun _ _ => MeasurableSpace.measurableSet_top)
    simpa using hpi
  rw [hfin, integral_fintype (Integrable.of_finite)]
  have hpt : ∀ r : Fin 5 → Bool, (Measure.pi (fun _ : Fin 5 => bernBool)).real {r} = (1 / 32 : ℝ) := by
    intro r
    have hset : ({r} : Set (Fin 5 → Bool)) = Set.univ.pi (fun μ => {r μ}) := by
      ext f
      simp [funext_iff]
    rw [Measure.real, hset, Measure.pi_pi]
    have h1 : ∀ μ : Fin 5, bernBool {r μ} = 1 / 2 := by
      intro μ; cases r μ <;> simp [bernBool]
    simp [h1]
    norm_num
  simp_rw [smul_eq_mul, hpt, ← Finset.mul_sum]
  have hsum : (∑ r : Fin 5 → Bool, (rowOverlapInt ν r : ℝ)) =
      ((∑ r : Fin 5 → Bool, rowOverlapInt ν r : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hsum, sum_rowOverlapInt ν]
  fin_cases ν <;> norm_num [m5]

lemma isMixedMemory_m5 : IsMixedMemory μ5 ξ5 F2 5 5 m5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro μ; fin_cases μ <;> norm_num [m5]
  · have hfilt : Finset.univ.filter (fun μ : Fin 5 => m5 μ ≠ 0) = Finset.univ := by
      ext μ; fin_cases μ <;> norm_num [m5]
    rw [hfilt]; simp
  · intro i ω
    rw [mixedConfigCoord_eq]
    split_ifs <;> simp
  · intro ν
    let Y : ℕ → Ω5 → ℝ := fun i ω => mixedConfigCoord ξ5 F2 m5 i ω * ξ5 ν.val i ω
    have hY_eq : ∀ i ω, Y i ω = (rowOverlapInt ν (rowOf i ω) : ℝ) := prod_coord_eq ν
    have hmeas_row : ∀ i, Measurable (rowOf i) := fun i =>
      measurable_pi_lambda _ (fun μ => measurable_pi_apply (μ.val, i))
    have hmeas_g : Measurable (fun r : Fin 5 → Bool => (rowOverlapInt ν r : ℝ)) :=
      measurable_of_countable _
    have hmeas_Y : ∀ i, Measurable (Y i) := fun i => by
      have : Y i = (fun r => (rowOverlapInt ν r : ℝ)) ∘ rowOf i := funext (hY_eq i)
      rw [this]; exact hmeas_g.comp (hmeas_row i)
    have hint : Integrable (Y 0) μ5 := by
      refine Integrable.of_bound (hmeas_Y 0).aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
      rw [hY_eq, Real.norm_eq_abs]
      unfold rowOverlapInt
      split_ifs <;> norm_num
    have hident : ∀ i, IdentDistrib (Y i) (Y 0) μ5 μ5 := fun i => by
      refine ⟨(hmeas_Y i).aemeasurable, (hmeas_Y 0).aemeasurable, ?_⟩
      have h1 : Y i = (fun r => (rowOverlapInt ν r : ℝ)) ∘ rowOf i := funext (hY_eq i)
      have h2 : Y 0 = (fun r => (rowOverlapInt ν r : ℝ)) ∘ rowOf 0 := funext (hY_eq 0)
      rw [h1, h2, ← Measure.map_map hmeas_g (hmeas_row i), ← Measure.map_map hmeas_g (hmeas_row 0),
        map_rowOf i, map_rowOf 0]
    have hindep : Pairwise (fun i j => Y i ⟂ᵢ[μ5] Y j) := by
      intro i j hij
      let S : ℕ → Finset (ℕ × ℕ) := fun k => Finset.univ.image (fun μ : Fin 5 => (μ.val, k))
      have hdisj : Disjoint (S i) (S j) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hp1 hp2
        obtain ⟨_, rfl⟩ := hp1
        obtain ⟨_, h2⟩ := hp2
        exact hij (Prod.mk.inj h2).2.symm
      have hind_eval : iIndepFun (fun (p : ℕ × ℕ) (ω : Ω5) => ω p) μ5 := by
        unfold μ5
        exact iIndepFun_infinitePi (X := fun _ (b : Bool) => b) (fun _ => measurable_id)
      have hpair := hind_eval.indepFun_finset (S i) (S j) hdisj (fun p => measurable_pi_apply p)
      let proj : ∀ k, ((p : S k) → Bool) → ℝ := fun k f =>
        (rowOverlapInt ν (fun μ : Fin 5 => f ⟨(μ.val, k), by
          simp only [S, Finset.mem_image, Finset.mem_univ, true_and]; exact ⟨μ, rfl⟩⟩) : ℝ)
      have hY_proj : ∀ k, Y k = proj k ∘ (fun ω (p : S k) => ω p.1) := fun k => by
        ext ω
        exact hY_eq k ω
      rw [hY_proj i, hY_proj j]
      exact hpair.comp (measurable_of_countable _) (measurable_of_countable _)
    have hslln := ProbabilityTheory.strong_law_ae_real Y hint hindep hident
    have hexp : μ5[Y 0] = m5 ν := by
      have : Y 0 = fun ω => (rowOverlapInt ν (rowOf 0 ω) : ℝ) := funext (hY_eq 0)
      rw [this]
      exact integral_rowOverlap ν
    rw [hexp] at hslln
    have hae : ∀ᵐ ω ∂μ5, Tendsto (fun N : ℕ => ((N : ℝ)⁻¹) * ∑ i ∈ Finset.range N, Y i ω)
        atTop (𝓝 (m5 ν)) := by
      filter_upwards [hslln] with ω hω
      simpa [div_eq_inv_mul, mul_comm] using hω
    have hmeas_set : MeasurableSet {ω : Ω5 | Tendsto
        (fun N : ℕ => ((N : ℝ)⁻¹) * ∑ i ∈ Finset.range N, Y i ω) atTop (𝓝 (m5 ν))} := by
      refine measurableSet_tendsto (𝓝 (m5 ν)) (fun N => ?_)
      exact measurable_const.mul (Finset.measurable_sum _ (fun i _ => hmeas_Y i))
    have hcompl_zero : μ5 ({ω : Ω5 | Tendsto
        (fun N : ℕ => ((N : ℝ)⁻¹) * ∑ i ∈ Finset.range N, Y i ω) atTop (𝓝 (m5 ν))}ᶜ) = 0 := by
      rwa [ae_iff] at hae
    have hprob := measure_compl hmeas_set (measure_ne_top μ5 _)
    rw [measure_univ] at hprob
    rw [hcompl_zero] at hprob
    exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hprob.symm)

lemma allowable_five (L : List ℕ) (hL : IsAllowableComposition 5 L) :
    L = [5] ∨ L = [4, 1] ∨ L = [2, 3] ∨ L = [2, 2, 1] := by
  obtain ⟨hne, hsum, hdrop, hlast1, hlastOdd⟩ := hL
  match L with
  | [] => exact (hne rfl).elim
  | [a] =>
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    left; simp [hsum]
  | [a, b] =>
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have ha : 2 ≤ a ∧ Even a := hdrop a (by simp)
    have hb : 1 ≤ b ∧ Odd b := ⟨by simpa using hlast1, by simpa using hlastOdd⟩
    obtain ⟨ka, hka⟩ := ha.2
    obtain ⟨kb, hkb⟩ := hb.2
    have hcases : (a = 2 ∧ b = 3) ∨ (a = 4 ∧ b = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right; right; left; rfl
    · right; left; rfl
  | [a, b, c] =>
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have ha : 2 ≤ a ∧ Even a := hdrop a (by simp)
    have hb : 2 ≤ b ∧ Even b := hdrop b (by simp)
    have hc : 1 ≤ c ∧ Odd c := ⟨by simpa using hlast1, by simpa using hlastOdd⟩
    right; right; right
    have : a = 2 ∧ b = 2 ∧ c = 1 := by omega
    rcases this with ⟨rfl, rfl, rfl⟩; rfl
  | a :: b :: c :: d :: rest =>
    have ha : 2 ≤ a := (hdrop a (by simp)).1
    have hb : 2 ≤ b := (hdrop b (by simp)).1
    have hc : 2 ≤ c := (hdrop c (by simp)).1
    simp only [List.sum_cons] at hsum
    omega

lemma alphaCoeff_1 : alphaCoeff 1 = 1 := by unfold alphaCoeff; norm_num
lemma alphaCoeff_2 : alphaCoeff 2 = 1 / 2 := by unfold alphaCoeff; norm_num
lemma alphaCoeff_3 : alphaCoeff 3 = 1 / 2 := by unfold alphaCoeff; norm_num [Nat.choose]
lemma alphaCoeff_4 : alphaCoeff 4 = 3 / 8 := by unfold alphaCoeff; norm_num [Nat.choose]
lemma alphaCoeff_5 : alphaCoeff 5 = 3 / 8 := by unfold alphaCoeff; norm_num [Nat.choose]

lemma expandBlocks_5 : expandBlocks [5] = [3 / 8, 3 / 8, 3 / 8, 3 / 8, 3 / 8] := by
  have hg0 : gammaCoeff [5] 0 = 3 / 8 := by
    simp [gammaCoeff, alphaCoeff_5]
  simp [expandBlocks, List.range_succ, hg0]

lemma expandBlocks_41 : expandBlocks [4, 1] = [3 / 8, 3 / 8, 3 / 8, 3 / 8, 3 / 8] := by
  have hg0 : gammaCoeff [4, 1] 0 = 3 / 8 := by
    simp [gammaCoeff, alphaCoeff_4]
  have hg1 : gammaCoeff [4, 1] 1 = 3 / 8 := by
    simp [gammaCoeff, Finset.prod_range_succ, alphaCoeff_4, alphaCoeff_1]
  simp [expandBlocks, List.range_succ, hg0, hg1]

lemma expandBlocks_23 : expandBlocks [2, 3] = [1 / 2, 1 / 2, 1 / 4, 1 / 4, 1 / 4] := by
  have hg0 : gammaCoeff [2, 3] 0 = 1 / 2 := by
    simp [gammaCoeff, alphaCoeff_2]
  have hg1 : gammaCoeff [2, 3] 1 = 1 / 4 := by
    simp [gammaCoeff, Finset.prod_range_succ, alphaCoeff_2, alphaCoeff_3]; norm_num
  simp [expandBlocks, List.range_succ, hg0, hg1]

lemma expandBlocks_221 : expandBlocks [2, 2, 1] = [1 / 2, 1 / 2, 1 / 4, 1 / 4, 1 / 4] := by
  have hg0 : gammaCoeff [2, 2, 1] 0 = 1 / 2 := by
    simp [gammaCoeff, alphaCoeff_2]
  have hg1 : gammaCoeff [2, 2, 1] 1 = 1 / 4 := by
    simp [gammaCoeff, Finset.prod_range_succ, alphaCoeff_2]; norm_num
  have hg2 : gammaCoeff [2, 2, 1] 2 = 1 / 4 := by
    simp [gammaCoeff, Finset.prod_range_succ, alphaCoeff_2, alphaCoeff_1]; norm_num
  simp [expandBlocks, List.range_succ, hg0, hg1, hg2]

lemma canonicalVec_mem_small (L : List ℕ) (hL : IsAllowableComposition 5 L) (μ : Fin 5) :
    canonicalVec 5 L μ = 3 / 8 ∨ canonicalVec 5 L μ = 1 / 2 ∨ canonicalVec 5 L μ = 1 / 4 := by
  rcases allowable_five L hL with rfl | rfl | rfl | rfl
  · left; unfold canonicalVec; rw [expandBlocks_5]; fin_cases μ <;> simp
  · left; unfold canonicalVec; rw [expandBlocks_41]; fin_cases μ <;> simp
  · unfold canonicalVec; rw [expandBlocks_23]; fin_cases μ <;> simp
  · unfold canonicalVec; rw [expandBlocks_221]; fin_cases μ <;> simp

lemma not_inConstructedMixedSet_m5 : ¬ InConstructedMixedSet F2 5 5 m5 := by
  rintro ⟨L, π, ε, hallow, _, hε, hodd, _⟩
  have h0 := hodd odd_deriv_F2 0
  have hval := canonicalVec_mem_small L hallow (π 0)
  have hs := hε 0
  have hm0 : m5 0 = 5 / 8 := by simp [m5]
  rw [hm0] at h0
  rcases hs with h1 | h1 <;> rcases hval with h2 | h2 | h2 <;>
    (rw [h1, h2] at h0; norm_num at h0)

theorem disproof : ¬ (type_of% @OMA.S_arxiv_2504_04879.main) := by
  intro hmain
  have hiff := hmain Ω5 μ5 ξ5 measurable_ξ5 iIndepFun_ξ5
    (fun ν i ω => by unfold ξ5; cases ω (ν, i) <;> simp)
    ξ5_prob_one F2 contDiff_F2 (fun x hx => by rwa [deriv_F2])
    5 5 ⟨2, rfl⟩ le_rfl m5
  exact not_inConstructedMixedSet_m5 (hiff.mp isMixedMemory_m5)

end Arxiv250404879Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2504_04879.main) :=
  Arxiv250404879Disproof.disproof
