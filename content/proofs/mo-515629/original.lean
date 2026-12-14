import OMAStatements.S_mo_515629
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

open Filter Finset Function
open scoped Topology

namespace OMA.S_mo_515629

noncomputable section

private lemma eval_cont (i : Index) : Continuous (fun x : H ↦ x i) :=
  (lp.lipschitzWith_one_eval 2 i).continuous

private lemma single_eq (i : Index) (a : ℂ) : lp.single 2 i a = a • e i := by
  rw [e, ← lp.single_smul]
  simp

private lemma u_apply (x : H) (i : Index) : U x i = x (i.1 - 1, i.2) := by
  change 1 * x (i.1 - 1, i.2) = x (i.1 - 1, i.2)
  simp

private lemma phase_norm (θ : ℝ) : ‖phase θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private def vIso (θ : ℝ) : H ≃ₗᵢ[ℂ] H :=
  weightedPermutation secondShift (fun j ↦ phase θ ^ j.1)
    (fun j ↦ by rw [norm_zpow, phase_norm, one_zpow])

private lemma v_apply (θ : ℝ) (x : H) (i : Index) :
    V θ x i = phase θ ^ i.1 * x (i.1, i.2 - 1) := rfl

private lemma v_star_apply (θ : ℝ) (x : H) (i : Index) :
    (star (V θ)) x i = (phase θ ^ i.1)⁻¹ * x (i.1, i.2 + 1) := by
  change (star (vIso θ : Operator)) x i = _
  rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.adjoint_eq_symm]
  rfl

private def gauge (t : ℝ) : H ≃ₗᵢ[ℂ] H :=
  weightedPermutation (Equiv.refl Index) (fun j ↦ phase t ^ j.2)
    (fun j ↦ by rw [norm_zpow, phase_norm, one_zpow])

private def rotate (t : ℝ) : Operator ≃⋆ₐ[ℂ] Operator :=
  (gauge t).conjStarAlgEquiv

private lemma gauge_apply (t : ℝ) (x : H) (i : Index) :
    gauge t x i = phase t ^ i.2 * x i := rfl

private lemma gauge_symm_apply (t : ℝ) (x : H) (i : Index) :
    (gauge t).symm x i = (phase t ^ i.2)⁻¹ * x i := rfl

private lemma phase_ne_zero (t : ℝ) : phase t ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [phase_norm]; exact one_ne_zero)

private lemma phase_irrational_zpow_ne_one {t : ℝ} (ht : Irrational t) {j : ℤ} (hj : j ≠ 0) :
    phase t ^ j ≠ 1 := by
  intro h
  have hz : Complex.exp ((j : ℂ) * ((↑(2 * Real.pi * t) : ℂ) * Complex.I)) = 1 := by
    rwa [Complex.exp_int_mul]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hz
  have hi := congrArg Complex.im hk
  simp [Complex.mul_im, Complex.mul_re] at hi
  have heq : (j : ℝ) * t = (k : ℝ) := by
    apply mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
    linear_combination hi
  apply ht
  refine ⟨(k : ℚ) / (j : ℚ), ?_⟩
  push_cast
  apply (div_eq_iff (Int.cast_ne_zero.mpr hj)).2
  rw [mul_comm, heq]

private lemma rotate_U (t : ℝ) : rotate t U = U := by
  ext x i
  change gauge t (U ((gauge t).symm x)) i = U x i
  rw [gauge_apply, u_apply, gauge_symm_apply, u_apply]
  field_simp [phase_ne_zero]

private lemma rotate_V (t θ : ℝ) : rotate t (V θ) = phase t • V θ := by
  ext x i
  change gauge t (V θ ((gauge t).symm x)) i = phase t * V θ x i
  rw [gauge_apply, v_apply, gauge_symm_apply, v_apply]
  dsimp only
  rw [zpow_sub₀ (phase_ne_zero t), zpow_one]
  field_simp [phase_ne_zero]

private abbrev commutant (θ : ℝ) : StarSubalgebra ℂ Operator :=
  StarSubalgebra.centralizer ℂ ({U, V θ} : Set Operator)

private lemma mem_commutant_iff (θ : ℝ) (g : Operator) :
    g ∈ commutant θ ↔
      (U * g = g * U ∧ star U * g = g * star U) ∧
      (V θ * g = g * V θ ∧ star (V θ) * g = g * star (V θ)) := by
  rw [StarSubalgebra.mem_centralizer_iff]
  simp

private lemma mem_M_iff (θ : ℝ) (f : Operator) :
    f ∈ M θ ↔ ∀ g ∈ commutant θ, g * f = f * g ∧ star g * f = f * star g := by
  rw [M, StarSubalgebra.mem_centralizer_iff]
  rfl

private lemma v_mem (θ : ℝ) : V θ ∈ M θ := by
  apply (mem_M_iff θ (V θ)).2
  intro g hg
  exact ⟨((mem_commutant_iff θ g).1 hg).2.1.symm,
    ((mem_commutant_iff θ (star g)).1 (star_mem hg)).2.1.symm⟩

private lemma rotate_symm_mem_commutant (θ t : ℝ) {g : Operator} (hg : g ∈ commutant θ) :
    (rotate t).symm g ∈ commutant θ := by
  rcases (mem_commutant_iff θ g).mp hg with ⟨⟨hU, hUs⟩, ⟨hV, hVs⟩⟩
  apply (mem_commutant_iff θ _).mpr
  let β := rotate t
  have hstar (x : Operator) : β (star x) = star (β x) := map_star β x
  have hcancel : β (β.symm g) = g := β.apply_symm_apply g
  have hU' : β U = U := rotate_U t
  have hV' : β (V θ) = phase t • V θ := rotate_V t θ
  have pull (a : Operator) (ha : β a * g = g * β a) :
      a * β.symm g = β.symm g * a := by
    apply β.injective
    rw [β.map_mul, β.map_mul]
    change β a * β (β.symm g) = β (β.symm g) * β a
    rw [hcancel]
    exact ha
  exact ⟨⟨pull U (by rwa [hU']), pull (star U) (by rwa [hstar, hU'])⟩,
    ⟨pull (V θ) (by rw [hV', smul_mul_assoc, mul_smul_comm, hV]),
      pull (star (V θ)) (by rw [hstar, hV', star_smul, smul_mul_assoc, mul_smul_comm, hVs])⟩⟩

private lemma rotate_mem (θ t : ℝ) {f : Operator} (hf : f ∈ M θ) :
    rotate t f ∈ M θ := by
  apply (mem_M_iff θ _).2
  intro g hg
  have h := (mem_M_iff θ _).1 hf _
    (rotate_symm_mem_commutant θ t hg)
  constructor
  · simpa only [map_mul, StarAlgEquiv.apply_symm_apply] using congrArg (rotate t) h.1
  · simpa only [map_mul, map_star, StarAlgEquiv.apply_symm_apply] using congrArg (rotate t) h.2

private lemma norm_rotate (t : ℝ) (f : Operator) : ‖rotate t f‖ ≤ ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
  intro x
  change ‖gauge t (f ((gauge t).symm x))‖ ≤ ‖f‖ * ‖x‖
  simpa only [LinearIsometryEquiv.norm_map] using f.le_opNorm ((gauge t).symm x)

private def average (t : ℝ) (f : Operator) (N : ℕ) : Operator :=
  (N : ℂ)⁻¹ • ∑ j ∈ range N, (rotate t)^[j] f

private lemma norm_average (t : ℝ) (f : Operator) (N : ℕ) :
    ‖average t f N‖ ≤ ‖f‖ := by
  have hiter (j : ℕ) : ‖(rotate t)^[j] f‖ ≤ ‖f‖ := by
    induction j with
    | zero => simp
    | succ j ih => rw [iterate_succ_apply']; exact (norm_rotate t _).trans ih
  unfold average
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  by_cases hN : N = 0
  · simp [hN]
  · have hNp : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    calc
      (N : ℝ)⁻¹ * ‖∑ j ∈ range N, (rotate t)^[j] f‖
          ≤ (N : ℝ)⁻¹ * ∑ j ∈ range N, ‖f‖ :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ hiter j))
          (inv_nonneg.mpr hNp.le)
      _ = ‖f‖ := by simp [nsmul_eq_mul, hNp.ne']

private lemma average_mem (θ t : ℝ) {f : Operator} (hf : f ∈ M θ) (N : ℕ) :
    average t f N ∈ M θ := by
  have hiter (j : ℕ) : (rotate t)^[j] f ∈ M θ := by
    induction j with
    | zero => exact hf
    | succ j ih => rw [iterate_succ_apply']; exact rotate_mem θ t ih
  exact (M θ).smul_mem (sum_mem fun j _ ↦ hiter j) _

private def gaugeAt (t : ℝ) (i : Index) : Operator :=
  (phase t ^ i.2)⁻¹ • (gauge t).toContinuousLinearEquiv.toContinuousLinearMap

private lemma gaugeAt_norm (t : ℝ) (i : Index) : ‖gaugeAt t i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖(phase t ^ i.2)⁻¹ • gauge t x‖ ≤ 1 * ‖x‖
  simp [norm_smul, norm_inv, norm_zpow, phase_norm]

private lemma rotate_apply_e (t : ℝ) (f : Operator) (i : Index) :
    rotate t f (e i) = gaugeAt t i (f (e i)) := by
  have h : (gauge t).symm (e i) = (phase t ^ i.2)⁻¹ • e i := by
    ext j
    rw [gauge_symm_apply]
    change (phase t ^ j.2)⁻¹ * e i j = (phase t ^ i.2)⁻¹ * e i j
    by_cases hji : j = i
    · rw [hji]
    · have hz : e i j = 0 := lp.single_apply_ne (E := fun _ : Index ↦ ℂ) 2 i 1 hji
      rw [hz, mul_zero, mul_zero]
  change gauge t (f ((gauge t).symm (e i))) = (phase t ^ i.2)⁻¹ • gauge t (f (e i))
  rw [h, map_smul, map_smul]

private lemma average_apply_e (t : ℝ) (f : Operator) (N : ℕ) (i : Index) :
    average t f N (e i) = birkhoffAverage ℂ (gaugeAt t i) id N (f (e i)) := by
  have h (j : ℕ) : (rotate t)^[j] f (e i) = (gaugeAt t i)^[j] (f (e i)) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply', iterate_succ_apply', rotate_apply_e, ih]
  simp only [average, smul_apply, _root_.sum_apply,
    birkhoffAverage, birkhoffSum, id_eq, h]

/-- Uniformly bounded operators that converge on the Fourier basis converge strongly. -/
private lemma exists_strongLimit (F : ℕ → Operator) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ n, ‖F n‖ ≤ C)
    (he : ∀ i, ∃ y, Tendsto (fun n ↦ F n (e i)) atTop (𝓝 y)) :
    ∃ T : Operator, ∀ x, Tendsto (fun n ↦ F n x) atTop (𝓝 (T x)) := by
  let S : Submodule ℂ H :=
    { carrier := {x | ∃ y, Tendsto (fun n ↦ F n x) atTop (𝓝 y)}
      zero_mem' := ⟨0, by simpa only [map_zero] using tendsto_const_nhds⟩
      add_mem' := by
        rintro x z ⟨y, hy⟩ ⟨w, hw⟩
        exact ⟨y + w, by simpa only [map_add] using hy.add hw⟩
      smul_mem' := by
        rintro a x ⟨y, hy⟩
        exact ⟨a • y, by simpa only [map_smul] using tendsto_const_nhds.smul hy⟩ }
  have hd (x : H) : x ∈ closure (S : Set H) := by
    apply mem_closure_of_tendsto (lp.hasSum_single (p := 2) (by norm_num) x)
    exact Eventually.of_forall fun s ↦ by
      change ∑ i ∈ s, lp.single 2 i (x i) ∈ S
      exact sum_mem fun i _ ↦ by
        rw [single_eq]
        exact S.smul_mem _ (he i)
  have hdist (n : ℕ) (x y : H) : dist (F n x) (F n y) ≤ C * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (F n).le_of_opNorm_le (hF n) _
  have hseq (x : H) : CauchySeq (fun n ↦ F n x) := by
    refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
    have hCp : 0 < C + 1 := by linarith
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hd x)
      (ε / (3 * (C + 1))) (by positivity)
    obtain ⟨z, hz⟩ := show ∃ z, Tendsto (fun n ↦ F n y) atTop (𝓝 z) from hy
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq (ε / 3) (by positivity)
    have hs : C * dist x y < ε / 3 := by
      have hh : (C + 1) * dist x y < (C + 1) * (ε / (3 * (C + 1))) :=
        mul_lt_mul_of_pos_left hxy hCp
      have hle : C * dist x y ≤ (C + 1) * dist x y := by gcongr; linarith
      have heq : (C + 1) * (ε / (3 * (C + 1))) = ε / 3 := by
        field_simp [hCp.ne']
      exact hle.trans_lt (heq ▸ hh)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm' := hdist m x y
    have hn' := hdist n x y
    have hmid := hN m hm n hn
    have htri := dist_triangle (F m x) (F m y) (F n x)
    have htri' := dist_triangle (F m y) (F n y) (F n x)
    rw [dist_comm (F n y) (F n x)] at htri'
    linarith
  choose L hL using fun x ↦ cauchySeq_tendsto_of_complete (hseq x)
  have hlim : Tendsto (fun n ↦ (F n : H → H)) atTop (𝓝 L) :=
    tendsto_pi_nhds.2 hL
  have hclosed := ContinuousLinearMap.isClosed_image_coe_closedBall (0 : Operator) C
  obtain ⟨T, -, rfl⟩ := hclosed.mem_of_tendsto hlim (Eventually.of_forall fun n ↦
    ⟨F n, by simpa [Metric.mem_closedBall, dist_zero_right] using hF n, rfl⟩)
  exact ⟨T, hL⟩

private lemma strong_limit_mem (θ : ℝ) {F : ℕ → Operator} {T : Operator}
    (hF : ∀ n, F n ∈ M θ)
    (hT : ∀ x, Tendsto (fun n ↦ F n x) atTop (𝓝 (T x))) : T ∈ M θ := by
  have commute_limit (g : Operator) (hg : ∀ n, g * F n = F n * g) :
      g * T = T * g := by
    ext1 x
    change g (T x) = T (g x)
    have hl := (g.continuous.tendsto (T x)).comp (hT x)
    have hr := hT (g x)
    exact tendsto_nhds_unique (hl.congr fun n ↦
      DFunLike.congr_fun (hg n) x) hr
  apply (mem_M_iff θ T).2
  intro g hg
  exact ⟨commute_limit g fun n ↦ ((mem_M_iff θ _).1 (hF n) g hg).1,
    commute_limit (star g) fun n ↦ ((mem_M_iff θ _).1 (hF n) g hg).2⟩

/-- Averaging an irrational gauge rotation gives the Fourier row of degree zero in `V`. -/
private lemma exists_zero_row (θ : ℝ) {f : Operator} (hf : f ∈ M θ) :
    ∃ g : Operator, g ∈ M θ ∧
      ∀ m l : ℤ, coeff g m l = if l = 0 then coeff f m l else 0 := by
  classical
  let t := Real.sqrt 2
  have hb (i : Index) := (gaugeAt t i).tendsto_birkhoffAverage_orthogonalProjection
    (gaugeAt_norm t i) (f (e i))
  obtain ⟨g, hg⟩ := exists_strongLimit (average t f) ‖f‖ (norm_nonneg _)
    (norm_average t f) (fun i ↦ ⟨_, (hb i).congr fun N ↦ (average_apply_e t f N i).symm⟩)
  refine ⟨g, strong_limit_mem θ (average_mem θ t hf) hg, ?_⟩
  let D := gaugeAt t (0, 0)
  let y : H := (D.eqLocus (1 : Operator)).orthogonalProjectionOnto (f (e (0, 0)))
  have hgy : g (e (0, 0)) = y := tendsto_nhds_unique (hg _) <|
    (hb (0, 0)).congr fun N ↦ (average_apply_e t f N (0, 0)).symm
  have hfixed : D y = y := by
    change D ((D.eqLocus (1 : Operator)).orthogonalProjectionOnto (f (e (0, 0)))) = _
    have h := ((D.eqLocus (1 : Operator)).orthogonalProjectionOnto (f (e (0, 0)))).property
    exact h
  have hD (x : H) (j : Index) : D x j = phase t ^ j.2 * x j := by
    change (phase t ^ (0 : ℤ))⁻¹ * (phase t ^ j.2 * x j) = _
    simp
  intro m l
  change (g (e (0, 0))) (m, l) = _
  rw [hgy]
  by_cases hl : l = 0
  · subst l
    rw [if_pos rfl]
    have hiter (k : ℕ) (x : H) : D^[k] x (m, 0) = x (m, 0) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply', hD]; simpa using ih
    have hc : Tendsto (fun N ↦ (birkhoffAverage ℂ D id N (f (e (0, 0)))) (m, 0))
        atTop (𝓝 (y (m, 0))) := (eval_cont (m, 0)).continuousAt.tendsto.comp (hb (0, 0))
    have hc' : Tendsto (fun N ↦ (birkhoffAverage ℂ D id N (f (e (0, 0)))) (m, 0))
        atTop (𝓝 (coeff f m 0)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with N hN
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      change coeff f m 0 = (N : ℂ)⁻¹ * (∑ k ∈ range N, D^[k] (f (e (0, 0))) : H) (m, 0)
      rw [lp.coeFn_sum, Finset.sum_apply]
      simp [hiter, nsmul_eq_mul, hNc, coeff]
    exact tendsto_nhds_unique hc hc'
  · rw [if_neg hl]
    have hh := congrArg (fun x : H ↦ x (m, l)) hfixed
    rw [hD] at hh
    have hz : phase t ^ l ≠ 1 := phase_irrational_zpow_ne_one irrational_sqrt_two hl
    exact (mul_eq_zero.mp (show (phase t ^ l - 1) * y (m, l) = 0 by
      rw [sub_mul, hh, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr hz)

private lemma u_star_apply (x : H) (i : Index) :
    (star U) x i = x (i.1 + 1, i.2) := by
  let uIso := weightedPermutation firstShift (fun _ ↦ 1) (fun _ ↦ norm_one)
  change (star (uIso : Operator)) x i = _
  rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.adjoint_eq_symm]
  change (1 : ℂ)⁻¹ * x (i.1 + 1, i.2) = _
  simp

private lemma phase_zero : phase 0 = 1 := by simp [phase]

private lemma vertical_shift_mem (θ : ℝ) : V 0 ∈ commutant θ := by
  apply (mem_commutant_iff θ _).mpr
  constructor <;> constructor <;> ext x i <;>
    simp only [mul_apply_eq_comp, u_apply, u_star_apply, v_apply, v_star_apply,
      phase_zero, one_zpow, one_mul, add_sub_cancel_right, sub_add_cancel]

private lemma vertical_pow_apply (n : ℕ) (x : H) (m l : ℤ) :
    (V 0 ^ n) x (m, l) = x (m, l - (n : ℤ)) := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, v_apply, phase_zero, one_zpow, one_mul, ih]
    rw [show l - 1 - (n : ℤ) = l - ((n + 1 : ℕ) : ℤ) by push_cast; ring]

private lemma vertical_star_pow_apply (n : ℕ) (x : H) (m l : ℤ) :
    (star (V 0) ^ n) x (m, l) = x (m, l + (n : ℤ)) := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, v_star_apply, phase_zero, one_zpow, inv_one,
      one_mul, ih]
    rw [show l + 1 + (n : ℤ) = l + ((n + 1 : ℕ) : ℤ) by push_cast; ring]

private lemma v_e_vertical (θ : ℝ) (k : ℤ) : V θ (e (0, k)) = e (0, k + 1) := by
  ext i
  rcases i with ⟨m, l⟩
  rw [v_apply]
  by_cases hi : (m, l) = ((0 : ℤ), k + 1)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
    simp [e]
  · have hi' : (m, l - 1) ≠ ((0 : ℤ), k) := by
      intro hh
      obtain ⟨hm, hl⟩ := Prod.mk.inj hh
      exact hi (Prod.ext hm (by omega))
    simp only [e, lp.single_apply_ne _ _ _ hi, lp.single_apply_ne _ _ _ hi', mul_zero]

private lemma v_star_e_vertical (θ : ℝ) (k : ℤ) :
    (star (V θ)) (e (0, k)) = e (0, k - 1) := by
  ext i
  rcases i with ⟨m, l⟩
  rw [v_star_apply]
  by_cases hi : (m, l) = ((0 : ℤ), k - 1)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
    simp [e]
  · have hi' : (m, l + 1) ≠ ((0 : ℤ), k) := by
      intro hh
      obtain ⟨hm, hl⟩ := Prod.mk.inj hh
      exact hi (Prod.ext hm (by omega))
    simp only [e, lp.single_apply_ne _ _ _ hi, lp.single_apply_ne _ _ _ hi', mul_zero]

private lemma v_pow_e_zero (θ : ℝ) (n : ℕ) : (V θ ^ n) (e (0, 0)) = e (0, (n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, v_e_vertical, Int.natCast_succ]

private lemma v_star_pow_e_zero (θ : ℝ) (n : ℕ) :
    (star (V θ) ^ n) (e (0, 0)) = e (0, -(n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, v_star_e_vertical]
    congr 2
    push_cast
    ring

private lemma coeff_mul_v_star_pow (θ : ℝ) {f : Operator} (hf : f ∈ M θ)
    (n : ℕ) (m l : ℤ) : coeff (f * star (V θ) ^ n) m l = coeff f m (l + (n : ℤ)) := by
  have h : Commute (star (V 0)) f :=
    ((mem_M_iff θ _).1 hf _ (vertical_shift_mem θ)).2
  unfold coeff
  rw [mul_apply_eq_comp, v_star_pow_e_zero, ← v_star_pow_e_zero 0 n,
    ← mul_apply_eq_comp, ← (h.pow_left n).eq, mul_apply_eq_comp,
    vertical_star_pow_apply]

private lemma coeff_mul_v_pow (θ : ℝ) {f : Operator} (hf : f ∈ M θ)
    (n : ℕ) (m l : ℤ) : coeff (f * V θ ^ n) m l = coeff f m (l - (n : ℤ)) := by
  have h : Commute (V 0) f :=
    ((mem_M_iff θ _).1 hf _ (vertical_shift_mem θ)).1
  unfold coeff
  rw [mul_apply_eq_comp, v_pow_e_zero, ← v_pow_e_zero 0 n,
    ← mul_apply_eq_comp, ← (h.pow_left n).eq, mul_apply_eq_comp,
    vertical_pow_apply]

/-- Sum the Fourier expansion by its nonnegative second indices. -/
private lemma hasSum_rows (x : H) (r : ℕ → H) (hx : ∀ m l : ℤ, l < 0 → x (m, l) = 0)
    (hr : ∀ (n : ℕ) (m l : ℤ), r n (m, l) = if l = (n : ℤ) then x (m, l) else 0) :
    HasSum r x := by
  classical
  let rows : ℤ → H := fun l ↦ if 0 ≤ l then r l.toNat else 0
  have hrows (l m j : ℤ) : rows l (m, j) = if j = l then x (m, j) else 0 := by
    by_cases hl : 0 ≤ l
    · simp only [rows, if_pos hl, hr, Int.toNat_of_nonneg hl]
    · simp only [rows, if_neg hl, lp.coeFn_zero, Pi.zero_apply]
      by_cases hj : j = l
      · subst j
        simp [hx m l (lt_of_not_ge hl)]
      · simp [hj]
  have hrow (l : ℤ) : HasSum (fun m : ℤ ↦ lp.single 2 (m, l) (x (m, l))) (rows l) := by
    have hinj : Injective (fun m : ℤ ↦ (m, l)) := fun _ _ h ↦ congrArg Prod.fst h
    have hzero (j : Index) (hj : j ∉ Set.range (fun m : ℤ ↦ (m, l))) :
        (lp.single 2 j (rows l j) : H) = 0 := by
      rcases j with ⟨m, k⟩
      have hkl : k ≠ l := fun h ↦ hj ⟨m, by rw [h]⟩
      rw [hrows, if_neg hkl, lp.single_zero]
    have hs := (hinj.hasSum_iff hzero).2 (lp.hasSum_single (p := 2) (by norm_num) (rows l))
    simpa only [Function.comp_def, hrows, if_pos rfl, if_true] using hs
  have hall : HasSum rows x := by
    have hx' := lp.hasSum_single (p := 2) (by norm_num) x
    have hs := (Equiv.prodComm ℤ ℤ).hasSum_iff.2 hx'
    exact hs.prod_fiberwise hrow
  have hz (l : ℤ) (hl : l ∉ Set.range (fun n : ℕ ↦ (n : ℤ))) : rows l = 0 := by
    have hneg : ¬ 0 ≤ l := fun h ↦ hl ⟨l.toNat, Int.toNat_of_nonneg h⟩
    simp [rows, hneg]
  have hcast : Injective (fun n : ℕ ↦ (n : ℤ)) := fun _ _ hab ↦ Int.ofNat.inj hab
  simpa only [Function.comp_def, rows, Int.natCast_nonneg, if_true, Int.toNat_natCast] using
    (hcast.hasSum_iff hz).2 hall

end

end OMA.S_mo_515629

open OMA.S_mo_515629 in
theorem OMA.solution : type_of% @OMA.S_mo_515629.main := by
  classical
  intro θ f hf
  obtain ⟨hfM, hfpos⟩ := hf
  have h (n : ℕ) : ∃ g : Operator, g ∈ M θ ∧
      ∀ m l : ℤ, coeff g m l = if l = 0 then coeff f m (l + (n : ℤ)) else 0 := by
    obtain ⟨g, hg, hcoeff⟩ := exists_zero_row θ
      (mul_mem hfM (pow_mem (star_mem (v_mem θ)) n))
    exact ⟨g, hg, fun m l ↦ by rw [hcoeff, coeff_mul_v_star_pow θ hfM]⟩
  choose c hc hcCoeff using h
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨hc n, ?_⟩
    intro m l hml
    by_cases hl : l = 0
    · subst l
      simpa [hcCoeff] using hfpos m (n : ℤ) (.inl (by simpa using hml))
    · simp [hcCoeff, hl]
  · intro n m l hl
    simp [hcCoeff, hl]
  · intro n m
    simp [hcCoeff]
  · apply hasSum_rows
    · exact fun m l hl ↦ hfpos m l (.inr hl)
    · intro n m l
      change coeff (c n * V θ ^ n) m l = _
      rw [coeff_mul_v_pow θ (hc n), hcCoeff, sub_add_cancel]
      simp only [sub_eq_zero, coeff]
