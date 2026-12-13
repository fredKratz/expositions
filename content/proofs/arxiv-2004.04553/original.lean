import OMAStatements.S_arxiv_2004_04553

namespace OMA.S_arxiv_2004_04553

open Matrix Filter Set
open scoped Topology BigOperators

private abbrev Z3 := Coordinates 3

private def axial (z : Z3) : ℤ := z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2

private def bodyCoords (z : Z3) : Z3 :=
  ![2 * z 0 + z 2, 2 * z 1 + z 2, z 2]

private theorem body_injective : Function.Injective bodyCoords := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [bodyCoords] at h0 h1 h2
  ext i
  fin_cases i <;> simp_all

private theorem axial_nonneg (z : Z3) : 0 ≤ axial z := by
  unfold axial
  positivity

private theorem axial_pos {z : Z3} (hz : z ≠ 0) : 0 < axial z := by
  by_contra! h
  apply hz
  ext i
  unfold axial at h
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]

private theorem body_ge {z : Z3} (hz : z ≠ 0) : 3 ≤ axial (bodyCoords z) := by
  simp [bodyCoords, axial]
  by_cases h : z 2 = 0
  · have hp := axial_pos hz
    simp [h, axial] at hp
    simp [h]
    nlinarith
  · by_cases h2 : z 2 = 1 ∨ z 2 = -1
    · have ha : 2 * z 0 + z 2 ≠ 0 := by omega
      have hb : 2 * z 1 + z 2 ≠ 0 := by omega
      have ha' : 1 ≤ (2 * z 0 + z 2) ^ 2 := by
        rcases lt_or_gt_of_ne ha with ha | ha <;> nlinarith
      have hb' : 1 ≤ (2 * z 1 + z 2) ^ 2 := by
        rcases lt_or_gt_of_ne hb with hb | hb <;> nlinarith
      rcases h2 with h2 | h2 <;> nlinarith
    · have hh : z 2 ≤ -2 ∨ 2 ≤ z 2 := by omega
      rcases hh with hh | hh <;> nlinarith [sq_nonneg (2 * z 0 + z 2), sq_nonneg (2 * z 1 + z 2)]

private noncomputable def cubeRadius (z : Z3) : ℝ := axial z
private noncomputable def bodyRadius (z : Z3) : ℝ := (axial (bodyCoords z) : ℝ) / 3

private theorem cube_ge {z : Z3} (hz : z ≠ 0) : 1 ≤ cubeRadius z := by
  unfold cubeRadius
  exact_mod_cast (show 1 ≤ axial z from axial_pos hz)

private theorem body_radius_ge {z : Z3} (hz : z ≠ 0) : 1 ≤ bodyRadius z := by
  have h : (3 : ℝ) ≤ (axial (bodyCoords z) : ℝ) := by exact_mod_cast body_ge hz
  unfold bodyRadius
  linarith

private noncomputable def bodyCharge (z : Z3) : ℝ :=
  if z 2 % 2 = 0 then 1 else -1

private theorem sign_mul (a b : ℤ) :
    (if (a+b) % 2 = 0 then (1 : ℝ) else -1) =
      (if a % 2 = 0 then 1 else -1) * (if b % 2 = 0 then 1 else -1) := by
  rw [Int.add_emod]
  rcases Int.emod_two_eq_zero_or_one a with h | h <;>
    rcases Int.emod_two_eq_zero_or_one b with k | k <;> simp [h, k]

private theorem alternate_mul (a b : Z3) : alternate (a + b) = alternate a * alternate b := by
  simpa [alternate, Finset.sum_add_distrib] using sign_mul (∑ i, a i) (∑ i, b i)

private theorem body_charge_mul (a b : Z3) : bodyCharge (a + b) = bodyCharge a * bodyCharge b :=
  sign_mul _ _

private theorem alternate_sq (z : Z3) : alternate z ^ 2 = 1 := by
  unfold alternate
  split <;> norm_num

private theorem body_charge_sq (z : Z3) : bodyCharge z ^ 2 = 1 := by
  unfold bodyCharge
  split <;> norm_num

private theorem correlation_two (c : Z3 → ℝ)
    (hmul : ∀ a b, c (a + b) = c a * c b) (hsq : ∀ a, c a ^ 2 = 1) (z : Z3) :
    correlation 2 c z = c z := by
  unfold correlation
  simp_rw [hmul, ← mul_assoc, ← sq, hsq, one_mul]
  norm_num [Fintype.card_fun]

private theorem body_admissible : Admissible 2 bodyCharge := by
  refine ⟨by decide, by norm_num [bodyCharge], ?_, ?_⟩
  · intro x i
    change bodyCharge (x + Pi.single i (2 : ℤ)) = bodyCharge x
    rw [body_charge_mul]
    suffices bodyCharge (Pi.single i 2) = 1 by rw [this, mul_one]
    by_cases hi : i = 2
    · subst i
      norm_num [bodyCharge, Pi.single_apply]
    · rw [bodyCharge, Pi.single_eq_of_ne (Ne.symm hi)]
      norm_num
  · simp only [body_charge_sq, Finset.sum_const, Finset.card_univ]
    norm_num [Fintype.card_fun]

private theorem cube_basis (s : ℝ) (z : Z3) :
    sqDistance (s • (1 : BasisMatrix 3)) z = s ^ 2 * cubeRadius z := by
  simp [sqDistance, cubeRadius, axial, Matrix.smul_mulVec, Fin.sum_univ_three]
  ring

private noncomputable def bodyMatrix : BasisMatrix 3 :=
  !![2, 0, 1; 0, 2, 1; 0, 0, 1]

private theorem body_basis (s : ℝ) (z : Z3) :
    sqDistance ((s / Real.sqrt 3) • bodyMatrix) z = s ^ 2 * bodyRadius z := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hn : Real.sqrt 3 ≠ 0 := by positivity
  simp [sqDistance, bodyRadius, bodyCoords, axial, bodyMatrix,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  field_simp
  rw [hs]
  ring

private theorem body_det (s : ℝ) (hs : 0 < s) :
    (((s / Real.sqrt 3) • bodyMatrix) : BasisMatrix 3).det ≠ 0 := by
  have hn : 0 < s / Real.sqrt 3 := by positivity
  simp [bodyMatrix, Matrix.det_fin_three, hn.ne']

private noncomputable def weights (r : Z3 → ℝ) (c : Z3 → ℝ) (n : ℕ) (z : Z3) : ℝ :=
  if z = 0 then 0 else c z * (r z)⁻¹ ^ n

private noncomputable def series (r : Z3 → ℝ) (c : Z3 → ℝ) (n : ℕ) : ℝ :=
  ∑' z, weights r c n z

private theorem weight_limit (r : Z3 → ℝ) (c : Z3 → ℝ)
    (hr : ∀ z ≠ 0, 1 ≤ r z)
    (hs : Summable (weights r (fun _ => 1) 2)) (hc : ∀ z, |c z| ≤ 1) :
    Tendsto (series r c) atTop
      (𝓝 (∑' z : Z3, if z ≠ 0 ∧ r z = 1 then c z else 0)) := by
  apply tendsto_tsum_of_dominated_convergence hs
  · intro z
    by_cases hz : z = 0
    · simp [weights, hz]
    · rcases eq_or_lt_of_le (hr z hz) with he | he
      · simp [weights, hz, ← he]
      · have h := tendsto_pow_atTop_nhds_zero_of_lt_one
          (show 0 ≤ (r z)⁻¹ by positivity) (inv_lt_one_of_one_lt₀ he)
        simpa [weights, hz, he.ne.symm] using h.const_mul (c z)
  · filter_upwards [eventually_ge_atTop 2] with n hn z
    by_cases hz : z = 0
    · simp [weights, hz]
    · have hi : 0 ≤ (r z)⁻¹ := inv_nonneg.mpr ((by norm_num : (0 : ℝ) ≤ 1).trans (hr z hz))
      simp only [weights, hz, if_false, one_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (pow_nonneg hi n)]
      calc |c z| * (r z)⁻¹ ^ n ≤ (r z)⁻¹ ^ n := by
             simpa using mul_le_mul_of_nonneg_right (hc z) (pow_nonneg hi n)
           _ ≤ (r z)⁻¹ ^ 2 := pow_le_pow_of_le_one hi
             (inv_le_one_of_one_le₀ (hr z hz)) hn

private noncomputable def standardLattice : Submodule ℤ (Fin 3 → ℝ) :=
  Submodule.span ℤ (range (Pi.basisFun ℝ (Fin 3)))

private noncomputable def embed (z : Z3) : standardLattice :=
  ⟨fun i => (z i : ℝ), ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ _).mpr
    (fun i => ⟨z i, by simp⟩)⟩

private theorem embed_inj : Function.Injective embed := by
  intro x y h
  ext i
  apply Int.cast_injective (α := ℝ)
  exact congrFun (congrArg Subtype.val h) i

private theorem norm_sq_le_cubeRadius (z : Z3) : ‖embed z‖ ^ 2 ≤ cubeRadius z := by
  have hn : 0 ≤ cubeRadius z := by
    unfold cubeRadius
    exact_mod_cast axial_nonneg z
  have hs := Real.sq_sqrt hn
  have he : ‖(embed z : Fin 3 → ℝ)‖ ≤ Real.sqrt (cubeRadius z) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    intro i
    have hh := Finset.single_le_sum
      (f := fun j : Fin 3 => (z j : ℝ) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Fin.sum_univ_three] at hh
    change |(z i : ℝ)| ≤ Real.sqrt (cubeRadius z)
    have hr : ((z i : ℝ) ^ 2) ≤ cubeRadius z := by
      simpa [cubeRadius, axial] using hh
    nlinarith [sq_abs ((z i : ℝ)), abs_nonneg (z i : ℝ), Real.sqrt_nonneg (cubeRadius z)]
  change ‖(embed z : Fin 3 → ℝ)‖ ^ 2 ≤ cubeRadius z
  nlinarith [norm_nonneg (embed z : Fin 3 → ℝ), Real.sqrt_nonneg (cubeRadius z)]

private theorem summable_cube : Summable (weights cubeRadius (fun _ => 1) 2) := by
  have : DiscreteTopology standardLattice := by unfold standardLattice; infer_instance
  have : IsZLattice ℝ standardLattice := by unfold standardLattice; infer_instance
  have hf := ZLattice.summable_norm_zpow standardLattice (-4) (by
    rw [ZLattice.rank ℝ standardLattice]
    simp)
  apply (hf.comp_injective embed_inj).of_norm_bounded
  intro z
  by_cases hz : z = 0
  · simp [weights, hz, Function.comp_apply]
  · have hr := cube_ge hz
    simp only [weights, hz, if_false, one_mul, Real.norm_eq_abs, Function.comp_apply, _root_.zpow_neg,
      zpow_ofNat]
    rw [abs_of_nonneg (by positivity : 0 ≤ (cubeRadius z)⁻¹ ^ 2), inv_pow]
    apply inv_anti₀
    · have he : embed z ≠ 0 := fun h => hz (embed_inj (h.trans (show (0 : standardLattice) = embed 0 by
        apply Subtype.ext; ext i; simp [embed])))
      positivity
    · rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (norm_sq_le_cubeRadius z) _

private theorem summable_body : Summable (weights bodyRadius (fun _ => 1) 2) := by
  have he : weights bodyRadius (fun _ => 1) 2 =
      fun z => 9 * weights cubeRadius (fun _ => 1) 2 (bodyCoords z) := by
    funext z
    have h0 : bodyCoords 0 = 0 := by decide +kernel
    have hz : bodyCoords z = 0 ↔ z = 0 :=
      ⟨fun h => body_injective (h.trans h0.symm), fun h => h.symm ▸ h0⟩
    by_cases h : z = 0
    · simp only [weights, if_pos h, if_pos (hz.mpr h), mul_zero]
    · simp only [weights, if_neg h, if_neg (mt hz.mp h), one_mul, bodyRadius, cubeRadius]
      rw [inv_div, div_eq_mul_inv, mul_pow]
      norm_num
  rw [he]
  exact (summable_cube.comp_injective body_injective).mul_left 9

private theorem summable_weights (r : Z3 → ℝ) (c : Z3 → ℝ)
    (hr : ∀ z ≠ 0, 1 ≤ r z) (hs : Summable (weights r (fun _ => 1) 2))
    (hc : ∀ z, |c z| ≤ 1) (n : ℕ) (hn : 2 ≤ n) : Summable (weights r c n) := by
  apply hs.of_norm_bounded
  intro z
  by_cases hz : z = 0
  · simp [weights, hz]
  · have hi : 0 ≤ (r z)⁻¹ := inv_nonneg.mpr ((by norm_num : (0 : ℝ) ≤ 1).trans (hr z hz))
    simp only [weights, hz, if_false, one_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (pow_nonneg hi n)]
    calc |c z| * (r z)⁻¹ ^ n ≤ (r z)⁻¹ ^ n := by
           simpa using mul_le_mul_of_nonneg_right (hc z) (pow_nonneg hi n)
         _ ≤ (r z)⁻¹ ^ 2 := pow_le_pow_of_le_one hi (inv_le_one_of_one_le₀ (hr z hz)) hn

private theorem energy_series (B : BasisMatrix 3) (r : Z3 → ℝ) (c : Z3 → ℝ)
    (s : ℝ) (hs : 0 < s) (n : ℕ) (hn : 2 ≤ n)
    (hB : ∀ z, sqDistance B z = s ^ 2 * r z)
    (hC : ∀ z, correlation 2 c z = c z)
    (hr : ∀ z ≠ 0, 1 ≤ r z) (hS : Summable (weights r (fun _ => 1) 2))
    (hc : ∀ z, |c z| ≤ 1) :
    energy B 2 c (inversePower (2 * n)) (inversePower n) =
      ((s ^ 2)⁻¹ ^ n) ^ 2 * series r (fun _ => 1) (2 * n) +
        (s ^ 2)⁻¹ ^ n * series r c n := by
  have ha := summable_weights r (fun _ => 1) hr hS (by simp) (2 * n) (by omega)
  have hb := summable_weights r c hr hS hc n hn
  rw [energy, series, series, ← Summable.tsum_mul_left _ ha, ← Summable.tsum_mul_left _ hb,
    ← (ha.mul_left _).tsum_add (hb.mul_left _)]
  apply tsum_congr
  intro z
  by_cases hz : z = 0
  · simp [weights, hz]
  · have hp : 0 ≤ r z := (by norm_num : (0 : ℝ) ≤ 1).trans (hr z hz)
    rw [if_neg hz, hB, hC]
    have hpow (k : ℕ) :
        inversePower (k : ℝ) (s ^ 2 * r z) =
          (s ^ 2)⁻¹ ^ k * (r z)⁻¹ ^ k := by
      rw [inversePower, Real.rpow_neg (by positivity), Real.rpow_natCast, mul_pow, mul_inv, inv_pow, inv_pow]
    simp only [weights, hz, if_false, one_mul]
    have he : (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) := by norm_num
    rw [he, hpow, hpow, mul_comm 2 n, pow_mul]
    ring

private def grid : Finset Z3 :=
  Finset.univ.image (fun v : Fin 3 → Fin 3 => fun i => ((v i).val : ℤ) - 1)

private theorem mem_grid {z : Z3} (h : ∀ i, -1 ≤ z i ∧ z i ≤ 1) : z ∈ grid := by
  refine Finset.mem_image.mpr ⟨fun i => ⟨(z i + 1).toNat, by have := h i; omega⟩,
    Finset.mem_univ _, ?_⟩
  ext i
  have := h i
  dsimp
  omega

private theorem axial_eq_one_bounds {z : Z3} (h : axial z = 1) :
    ∀ i, -1 ≤ z i ∧ z i ≤ 1 := by
  intro i
  have h' : z i ^ 2 ≤ axial z := by
    fin_cases i <;> simp [axial] <;>
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]
  rw [h] at h'
  constructor <;> by_contra! hc <;>
    first
    | have hh : z i ≤ -2 := by omega
      nlinarith
    | have hh : 2 ≤ z i := by omega
      nlinarith

private theorem body_eq_three_bounds {z : Z3} (h : axial (bodyCoords z) = 3) :
    ∀ i, -1 ≤ z i ∧ z i ≤ 1 := by
  have hh : ∀ i, -1 ≤ bodyCoords z i ∧ bodyCoords z i ≤ 1 := by
    intro i
    have h' : bodyCoords z i ^ 2 ≤ 3 := by
      rw [← h]
      fin_cases i <;> simp [axial] <;>
        nlinarith [sq_nonneg (bodyCoords z 0), sq_nonneg (bodyCoords z 1),
          sq_nonneg (bodyCoords z 2)]
    constructor <;> by_contra! hc <;>
      first
      | have hh : bodyCoords z i ≤ -2 := by omega
        nlinarith
      | have hh : 2 ≤ bodyCoords z i := by omega
        nlinarith
  have h0 := hh 0
  have h1 := hh 1
  have h2 := hh 2
  simp [bodyCoords] at h0 h1 h2
  intro i
  fin_cases i <;> simp_all <;> omega

private def cubeShell : Finset Z3 := grid.filter (fun z => axial z = 1)
private def bodyShell : Finset Z3 := grid.filter (fun z => axial (bodyCoords z) = 3)

private theorem cube_shell_mem (z : Z3) : z ∈ cubeShell ↔ z ≠ 0 ∧ cubeRadius z = 1 := by
  rw [cubeShell, Finset.mem_filter]
  have h : cubeRadius z = 1 ↔ axial z = 1 := by
    unfold cubeRadius
    exact_mod_cast (show (axial z : ℝ) = 1 ↔ (axial z : ℝ) = 1 from Iff.rfl)
  rw [h]
  constructor
  · rintro ⟨_, hx⟩
    exact ⟨fun he => by simp [he, axial] at hx, hx⟩
  · rintro ⟨_, hx⟩
    exact ⟨mem_grid (axial_eq_one_bounds hx), hx⟩

private theorem body_shell_mem (z : Z3) : z ∈ bodyShell ↔ z ≠ 0 ∧ bodyRadius z = 1 := by
  rw [bodyShell, Finset.mem_filter]
  have h : bodyRadius z = 1 ↔ axial (bodyCoords z) = 3 := by
    unfold bodyRadius
    rw [div_eq_iff (by norm_num : (3 : ℝ) ≠ 0), one_mul]
    exact_mod_cast (show (axial (bodyCoords z) : ℝ) = 3 ↔ (axial (bodyCoords z) : ℝ) = 3 from Iff.rfl)
  rw [h]
  constructor
  · rintro ⟨_, hx⟩
    exact ⟨fun he => by simp [he, axial, bodyCoords] at hx, hx⟩
  · rintro ⟨_, hx⟩
    exact ⟨mem_grid (body_eq_three_bounds hx), hx⟩

private theorem cube_card : cubeShell.card = 6 := by decide +kernel
private theorem body_card : bodyShell.card = 8 := by decide +kernel

private theorem cube_shell_sign {z : Z3} (hz : z ∈ cubeShell) : alternate z = -1 := by
  have hex : ∀ v : Fin 3 → Fin 3,
      let x : Z3 := fun i => ((v i).val : ℤ) - 1
      axial x = 1 → (∑ i, x i) % 2 ≠ 0 := by decide +kernel
  obtain ⟨hg, ha⟩ := Finset.mem_filter.mp hz
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hg
  exact if_neg (hex v ha)

private theorem body_shell_sign {z : Z3} (hz : z ∈ bodyShell) : bodyCharge z = -1 := by
  have hex : ∀ v : Fin 3 → Fin 3,
      let x : Z3 := fun i => ((v i).val : ℤ) - 1
      axial (bodyCoords x) = 3 → x 2 % 2 ≠ 0 := by decide +kernel
  obtain ⟨hg, ha⟩ := Finset.mem_filter.mp hz
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hg
  exact if_neg (hex v ha)

private theorem limit_sum (r : Z3 → ℝ) (c : Z3 → ℝ) (S : Finset Z3) (a : ℝ)
    (hmem : ∀ z, z ∈ S ↔ z ≠ 0 ∧ r z = 1)
    (hval : ∀ z ∈ S, c z = a) :
    (∑' z, if z ≠ 0 ∧ r z = 1 then c z else 0) = (S.card : ℝ) * a := by
  simp_rw [← hmem]
  rw [tsum_eq_sum (s := S) (fun z hz => if_neg hz)]
  calc
    _ = ∑ z ∈ S, a := Finset.sum_congr rfl fun z hz => by rw [if_pos hz, hval z hz]
    _ = _ := by simp

private theorem alt_abs (z : Z3) : |alternate z| ≤ 1 := by
  unfold alternate
  split <;> norm_num

private theorem body_abs (z : Z3) : |bodyCharge z| ≤ 1 := by
  unfold bodyCharge
  split <;> norm_num

private theorem cube_unsigned :
    Tendsto (series cubeRadius (fun _ => 1)) atTop (𝓝 6) := by
  have h := weight_limit cubeRadius (fun _ => 1) (fun _ => cube_ge) summable_cube (by simp)
  rw [limit_sum _ _ cubeShell 1 cube_shell_mem (fun _ _ => rfl), cube_card] at h
  simpa using h

private theorem cube_signed :
    Tendsto (series cubeRadius alternate) atTop (𝓝 (-6)) := by
  have h := weight_limit _ _ (fun _ => cube_ge) summable_cube alt_abs
  rw [limit_sum _ _ cubeShell (-1) cube_shell_mem (fun _ => cube_shell_sign), cube_card] at h
  simpa using h

private theorem body_unsigned :
    Tendsto (series bodyRadius (fun _ => 1)) atTop (𝓝 8) := by
  have h := weight_limit bodyRadius (fun _ => 1) (fun _ => body_radius_ge) summable_body (by simp)
  rw [limit_sum _ _ bodyShell 1 body_shell_mem (fun _ _ => rfl), body_card] at h
  simpa using h

private theorem body_signed :
    Tendsto (series bodyRadius bodyCharge) atTop (𝓝 (-8)) := by
  have h := weight_limit _ _ (fun _ => body_radius_ge) summable_body body_abs
  rw [limit_sum _ _ bodyShell (-1) body_shell_mem (fun _ => body_shell_sign), body_card] at h
  simpa using h

private theorem beats_cube (δ : ℝ) :
    ∃ n : ℕ, 2 ≤ n ∧ δ < n ∧ ∀ s : ℝ, 0 < s →
      ∃ t : ℝ, 0 < t ∧
      energy ((t / Real.sqrt 3) • bodyMatrix) 2 bodyCharge (inversePower (2 * n))
        (inversePower n) <
      energy (s • (1 : BasisMatrix 3)) 2 alternate (inversePower (2 * n)) (inversePower n) := by
  have ht : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2 * n; omega) tendsto_id
  have hc1 := (tendsto_order.mp (cube_unsigned.comp ht)).1 (59/10) (by norm_num)
  have hc2 := (tendsto_order.mp cube_signed).1 (-61/10) (by norm_num)
  have hb1 := (tendsto_order.mp (body_unsigned.comp ht)).2 (81/10) (by norm_num)
  have hb2 := (tendsto_order.mp body_signed).2 (-79/10) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt δ
  have hev : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ N ≤ n ∧
      (59 / 10 : ℝ) < series cubeRadius (fun _ => 1) (2 * n) ∧
      (-61 / 10 : ℝ) < series cubeRadius alternate n ∧
      series bodyRadius (fun _ => 1) (2 * n) < (81 / 10 : ℝ) ∧
      series bodyRadius bodyCharge n < (-79 / 10 : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop N, hc1, hc2, hb1, hb2]
      with n h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨n, hn, hNn, ha, hb, hc, hd⟩ := hev.exists
  refine ⟨n, hn, hN.trans_le (by exact_mod_cast hNn), fun s hs => ?_⟩
  let t := (2 : ℝ) ^ (((2 * n : ℕ) : ℝ)⁻¹)
  have htpos : 0 < t := by unfold t; positivity
  have htval : (t ^ 2)⁻¹ ^ n = 1 / 2 := by
    rw [inv_pow, ← pow_mul]
    unfold t
    rw [Real.rpow_inv_natCast_pow (by norm_num) (by omega)]
    norm_num
  refine ⟨t, htpos, ?_⟩
  rw [energy_series _ _ _ t htpos n hn (body_basis t)
      (correlation_two _ body_charge_mul body_charge_sq) (fun _ => body_radius_ge) summable_body body_abs,
    energy_series _ _ _ s hs n hn (cube_basis s)
      (correlation_two _ alternate_mul alternate_sq) (fun _ => cube_ge) summable_cube alt_abs, htval]
  change (59 / 10 : ℝ) < series cubeRadius (fun _ => 1) (2 * n) at ha
  change (-61 / 10 : ℝ) < series cubeRadius alternate n at hb
  change series bodyRadius (fun _ => 1) (2 * n) < (81 / 10 : ℝ) at hc
  change series bodyRadius bodyCharge n < (-79 / 10 : ℝ) at hd
  set y := (s ^ 2)⁻¹ ^ n
  have hy : 0 ≤ y := by positivity
  have h1 : (59 / 10 : ℝ) * y ^ 2 ≤ y ^ 2 * series cubeRadius (fun _ => 1) (2 * n) := by
    rw [mul_comm (59 / 10 : ℝ)]
    exact mul_le_mul_of_nonneg_left ha.le (sq_nonneg y)
  have h2 : (-61 / 10 : ℝ) * y ≤ y * series cubeRadius alternate n := by
    rw [mul_comm (-61 / 10 : ℝ)]
    exact mul_le_mul_of_nonneg_left hb.le hy
  nlinarith [sq_nonneg (y - 1 / 2)]

end OMA.S_arxiv_2004_04553

open OMA.S_arxiv_2004_04553 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2004_04553.main) := by
  intro h
  obtain ⟨δ, _, _, _, hp, _⟩ := h 3 (by decide)
  obtain ⟨n, hn, hδ, hbad⟩ := beats_cube δ
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨s, hs, _, _, _, hmin⟩ := hp (2 * n) n (by norm_num; linarith)
    (by norm_num; linarith) (by linarith)
  obtain ⟨t, ht, hlt⟩ := hbad s hs
  exact (not_lt_of_ge (hmin _ 2 bodyCharge (body_det t ht) body_admissible)) hlt
