import OMAStatements.S_arxiv_2107_08587

namespace Proof_S_arxiv_2107_08587

open Polynomial Algebra IntermediateField
open scoped IntermediateField BigOperators ComplexConjugate
open OMA.S_arxiv_2107_08587 (B c IsREPlus)

private noncomputable def theta : ℝ := Real.pi / 4096

private noncomputable def root : ℂ := Complex.exp ((theta : ℂ) * Complex.I)

private noncomputable abbrev K := ℚ⟮root⟯

private noncomputable def z : K := AdjoinSimple.gen ℚ root

private lemma root_primitive : IsPrimitiveRoot root 8192 := by
  convert Complex.isPrimitiveRoot_exp 8192 (by decide) using 2
  unfold root theta
  push_cast
  congr 1
  ring

private lemma z_primitive : IsPrimitiveRoot z 8192 := by
  refine ⟨?_, ?_⟩
  · exact Subtype.ext root_primitive.pow_eq_one
  · intro k hk
    exact root_primitive.dvd_of_pow_eq_one k (congrArg Subtype.val hk)

private lemma z_integral : IsIntegral ℤ z := z_primitive.isIntegral (by decide)

private lemma z_pow_half : z ^ 4096 = -1 := by
  have hne : z ^ 4096 ≠ 1 := fun h =>
    (by decide : ¬ (8192 : ℕ) ∣ 4096) ((z_primitive.pow_eq_one_iff_dvd _).mp h)
  have hsq : (z ^ 4096) ^ 2 = 1 := by
    rw [← pow_mul]
    exact z_primitive.pow_eq_one
  have hmul : (z ^ 4096 - 1) * (z ^ 4096 + 1) = 0 := by
    linear_combination hsq
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne))

private noncomputable def zBasis : PowerBasis ℚ K :=
  IntermediateField.adjoin.powerBasis (root_primitive.isIntegral (by decide : 0 < 8192)).tower_top

local instance : FiniteDimensional ℚ K :=
  IntermediateField.adjoin.finiteDimensional
    (root_primitive.isIntegral (by decide : 0 < 8192)).tower_top

private lemma zBasis_gen : zBasis.gen = z := by
  exact IntermediateField.adjoin.powerBasis_gen _

private lemma cyclotomic_two_power (k : ℕ) :
    cyclotomic (2 ^ (k + 1)) ℚ = X ^ (2 ^ k) + C 1 := by
  rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
  simp [Finset.sum_range_succ, add_comm]

private lemma z_neg_root : aeval (-z) (minpoly ℚ zBasis.gen) = 0 := by
  have hzpow : z ^ 4097 = -z := by
    rw [show (4097 : ℕ) = 4096 + 1 by decide, pow_succ, z_pow_half, neg_one_mul]
  have hneg : IsPrimitiveRoot (-z) 8192 :=
    hzpow ▸ z_primitive.pow_of_coprime 4097 (by decide)
  have hirr : Irreducible (cyclotomic 8192 ℚ) := cyclotomic.irreducible_rat (by decide)
  rw [zBasis_gen, ← z_primitive.minpoly_eq_cyclotomic_of_irreducible hirr,
    hneg.minpoly_eq_cyclotomic_of_irreducible hirr]
  exact minpoly.aeval ℚ (-z)

private noncomputable def zSign : K →ₐ[ℚ] K := zBasis.lift (-z) z_neg_root

private lemma zSign_z : zSign z = -z := by
  rw [← zBasis_gen]
  exact zBasis.lift_gen _ _

private lemma normalized_z_pow (k : ℕ) (hk : 0 < k) (hkl : k < 4096) :
    normalizedTrace ℚ K (z ^ k) = 0 := by
  have hd : orderOf (z ^ k) ∣ 2 ^ 13 :=
    (orderOf_pow_dvd k).trans (z_primitive.eq_orderOf.symm ▸ dvd_refl 8192)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hj₂ : 2 ≤ j := by
    by_contra! hh
    have he : (z ^ k) ^ 2 = 1 := by
      apply orderOf_dvd_iff_pow_eq_one.mp
      rw [hj]
      interval_cases j <;> decide
    rw [← pow_mul, z_primitive.pow_eq_one_iff_dvd] at he
    have := Nat.le_of_dvd (by omega : 0 < k * 2) he
    omega
  obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
  have hprim : IsPrimitiveRoot (z ^ k) (2 ^ (l + 1)) :=
    hj ▸ IsPrimitiveRoot.orderOf (z ^ k)
  have hmin : minpoly ℚ (z ^ k) = X ^ (2 ^ l) + C 1 := by
    rw [← hprim.minpoly_eq_cyclotomic_of_irreducible
      (cyclotomic.irreducible_rat (Nat.two_pow_pos _)), cyclotomic_two_power]
  have hp : 1 < 2 ^ l := by
    have hl : 0 < l := by omega
    exact one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hl.ne'
  rw [normalizedTrace_minpoly, hmin, nextCoeff, natDegree_X_pow_add_C]
  simp [coeff_X_pow, coeff_one, show 2 ^ l - 1 ≠ 0 by omega,
    show 2 ^ l - 1 ≠ 2 ^ l by omega]

private lemma normalized_z_div (a b : ℕ) (ha : a < 4096) (hb : b < 4096) :
    normalizedTrace ℚ K (z ^ a * (z⁻¹) ^ b) = if a = b then 1 else 0 := by
  have hz : z ≠ 0 := z_primitive.ne_zero (by decide)
  rw [inv_pow]
  rcases lt_trichotomy a b with hab | rfl | hba
  · have he : z ^ a = z ^ b * (-(z ^ (4096 + a - b))) := by
      have hadd : b + (4096 + a - b) = 4096 + a := by omega
      rw [mul_neg, ← pow_add, hadd, pow_add, z_pow_half]
      ring
    rw [he]
    rw [mul_comm (z ^ b), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hz), mul_one, map_neg,
      normalized_z_pow _ (by omega) (by omega), neg_zero, if_neg hab.ne]
  · rw [mul_inv_cancel₀ (pow_ne_zero _ hz), if_pos rfl]
    simpa using normalizedTrace_algebraMap_apply_eq_self ℚ K 1
  · have he : z ^ a = z ^ (a - b) * z ^ b := by rw [← pow_add, Nat.sub_add_cancel hba.le]
    rw [he, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hz), mul_one,
      normalized_z_pow _ (by omega) (by omega), if_neg hba.ne']


/-
The integer polynomial representing the unit modulo X^4096 + 1 has a constant
term 1 and two families of blocks, each shifted by multiples of 42.
-/
private def lowExponent : Fin 8 → ℕ := ![2, 5, 9, 10, 12, 13, 17, 20]
private def highExponent : Fin 8 → ℕ := ![23, 26, 30, 31, 33, 34, 38, 41]
private def lowCoeff : Fin 8 → ℤ := ![2, 2, 2, -2, 2, -2, -2, -2]
private def highCoeff : Fin 8 → ℤ := ![-2, -2, -2, 2, -2, 2, 2, 2]

private def Low {R : Type*} [CommRing R] (w : R) : R :=
  ∑ i : Fin 8, (lowCoeff i : R) * w ^ lowExponent i

private def High {R : Type*} [CommRing R] (w : R) : R :=
  ∑ i : Fin 8, (highCoeff i : R) * w ^ highExponent i

private abbrev Terms := Option ((Fin 98 × Fin 8) ⊕ (Fin 97 × Fin 8))

private def exponents : Terms → ℕ
  | none => 0
  | some (.inl (j, i)) => 42 * j.val + lowExponent i
  | some (.inr (j, i)) => 42 * j.val + highExponent i

private def coefficients : Terms → ℤ
  | none => 1
  | some (.inl (_, i)) => lowCoeff i
  | some (.inr (_, i)) => highCoeff i

private def certificate {R : Type*} [CommRing R] (w : R) : R :=
  ∑ i : Terms, (coefficients i : R) * w ^ exponents i

private lemma Low_expand {R : Type*} [CommRing R] (w : R) :
    Low w = 2*w^2 + 2*w^5 + 2*w^9 - 2*w^10 + 2*w^12 - 2*w^13 - 2*w^17 - 2*w^20 := by
  simp [Low, Fin.sum_univ_succ, lowCoeff, lowExponent]
  ring

private lemma High_expand {R : Type*} [CommRing R] (w : R) :
    High w = -2*w^23 - 2*w^26 - 2*w^30 + 2*w^31 - 2*w^33 + 2*w^34 + 2*w^38 + 2*w^41 := by
  simp [High, Fin.sum_univ_succ, highCoeff, highExponent]
  ring

private lemma certificate_blocks {R : Type*} [CommRing R] (w : R) :
    certificate w = 1 + Low w * (∑ j ∈ Finset.range 98, (w ^ 42) ^ j) +
      High w * (∑ j ∈ Finset.range 97, (w ^ 42) ^ j) := by
  classical
  simp only [certificate, Fintype.sum_option, Fintype.sum_sum_type, exponents, coefficients,
    Int.cast_one, pow_zero, mul_one, ← Finset.univ_product_univ, Finset.sum_product, pow_add,
    pow_mul, Low, High]
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  simp only [Finset.mul_sum, Finset.sum_mul]
  simp only [add_assoc]
  congr 2 <;> apply Finset.sum_congr rfl
  all_goals
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ac_rfl

private def denom {R : Type*} [CommRing R] (w : R) : R :=
  (w^14 - w^7 + 1) * (w^2 + w + 1)

private def numer {R : Type*} [CommRing R] (w : R) : R :=
  (w^14 + w^7 + 1) * (w^2 - w + 1)

private def correction {R : Type*} [CommRing R] (w : R) : R :=
  2*(w^6 + w^5 + w^4 + w^3 + w^2 + w - w^14 - w^13 - w^12 - w^11 - w^10 - w^9)

private lemma denom_dvd {R : Type*} [CommRing R] (w : R) :
    denom w ∣ w ^ 42 - 1 := by
  refine ⟨w^26 - w^25 + w^23 - w^22 + w^20 - w^18 + w^17 - w^15 + w^14 -
    w^12 + w^11 - w^9 + w^8 - w^6 + w^4 - w^3 + w - 1, ?_⟩
  unfold denom
  ring

-- Multiplying by the denominator telescopes the blocks to a multiple of X^4096 + 1.
private lemma denom_certificate {R : Type*} [CommRing R] (w : R) (hw : w ^ 4096 = -1) :
    denom w * certificate w = numer w := by
  have hlow : denom w * (1 + Low w) = numer w + correction w * (w ^ 22 + 1) := by
    rw [Low_expand]
    unfold denom numer correction
    ring
  have hhigh : denom w * (High w + w ^ 42 * Low w) =
      correction w * w ^ 22 * (w ^ 42 - 1) := by
    rw [Low_expand, High_expand]
    unfold denom correction
    ring
  rw [certificate_blocks, show (98 : ℕ) = 97 + 1 by decide, geom_sum_succ]
  set G := ∑ j ∈ Finset.range 97, (w ^ 42) ^ j
  have hgeom : G * (w ^ 42 - 1) = w ^ (42 * 97) - 1 := by
    rw [pow_mul]
    exact geom_sum_mul (w ^ 42) 97
  calc
    _ = denom w * (1 + Low w) + denom w * (High w + w ^ 42 * Low w) * G := by ring
    _ = numer w + correction w * (w ^ 4096 + 1) := by
      rw [hlow, hhigh]
      have hpow : w ^ 22 * w ^ (42 * 97) = w ^ 4096 := by
        rw [← pow_add]
      linear_combination correction w * w ^ 22 * hgeom + correction w * hpow
    _ = numer w := by rw [hw, neg_add_cancel, mul_zero, add_zero]

private lemma exponents_lt (i : Terms) : exponents i < 4096 := by
  rcases i with _ | ⟨⟨j,i⟩ | ⟨j,i⟩⟩
  · decide
  · have hi : lowExponent i < 22 := by decide +revert
    have hj := j.isLt
    change 42 * j.val + lowExponent i < 4096
    omega
  · have hi : highExponent i < 42 := by decide +revert
    have hj := j.isLt
    change 42 * j.val + highExponent i < 4096
    omega

private lemma exponents_injective : Function.Injective exponents := by
  have low_pos : ∀ i, 0 < lowExponent i := by decide
  have low_lt : ∀ i, lowExponent i < 22 := by decide
  have high_gt : ∀ i, 22 < highExponent i := by decide
  have high_lt : ∀ i, highExponent i < 42 := by decide
  have low_inj : Function.Injective lowExponent := by decide
  have high_inj : Function.Injective highExponent := by decide
  rintro (_ | ⟨⟨j,i⟩ | ⟨j,i⟩⟩) (_ | ⟨⟨k,l⟩ | ⟨k,l⟩⟩) h
  · rfl
  all_goals
    simp only [exponents] at h
  all_goals
    first
    | have := low_pos i; omega
    | have := low_pos l; omega
    | have := high_gt i; omega
    | have := high_gt l; omega
    | skip
  · have hjk : j = k := by
      apply Fin.ext
      have := low_lt i
      have := low_lt l
      omega
    subst k
    have hil : i = l := low_inj (by omega)
    subst l
    rfl
  · have := low_lt i
    have := high_gt l
    have := high_lt l
    omega
  · have := high_gt i
    have := high_lt i
    have := low_lt l
    omega
  · have hjk : j = k := by
      apply Fin.ext
      have := high_lt i
      have := high_lt l
      omega
    subst k
    have hil : i = l := high_inj (by omega)
    subst l
    rfl

-- Trace orthogonality reduces the computation to the sum of squared coefficients.
private lemma normalized_certificate :
    normalizedTrace ℚ K (certificate z * certificate z⁻¹) = 6241 := by
  classical
  have hterm (i j : Terms) :
      normalizedTrace ℚ K
        (((coefficients i : K) * z ^ exponents i) *
          ((coefficients j : K) * (z⁻¹) ^ exponents j)) =
      if i = j then (coefficients i : ℚ) ^ 2 else 0 := by
    have hcast : (coefficients i : K) * (coefficients j : K) =
        algebraMap ℚ K ((coefficients i : ℚ) * (coefficients j : ℚ)) := by simp
    rw [mul_mul_mul_comm, hcast, ← Algebra.smul_def, map_smul,
      normalized_z_div _ _ (exponents_lt i) (exponents_lt j)]
    simp only [exponents_injective.eq_iff]
    split_ifs with h
    · subst j
      simp [pow_two]
    · simp
  simp only [certificate, Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_sum, hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hlo (i : Fin 8) : (lowCoeff i : ℚ) ^ 2 = 4 := by decide +revert
  have hhi (i : Fin 8) : (highCoeff i : ℚ) ^ 2 = 4 := by decide +revert
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  simp only [coefficients, Int.cast_one, one_pow, hlo, hhi, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin]
  norm_num


private noncomputable def realCos (n : ℕ) : ℝ := Real.cos (Real.pi / 2 ^ (n + 1))

private lemma cos_step (n : ℕ) : realCos n = 2 * realCos (n+1) ^ 2 - 1 := by
  unfold realCos
  rw [show Real.pi / 2 ^ (n + 1) = 2 * (Real.pi / 2 ^ (n + 1 + 1)) by
    rw [pow_succ]; ring]
  rw [Real.cos_two_mul]

private noncomputable def cosinePoly : ℕ → ℚ[X]
  | 0 => X
  | n + 1 => (cosinePoly n).comp (C 2 * X ^ 2 - 1)

private lemma cosinePoly_degree (n : ℕ) : (cosinePoly n).natDegree = 2 ^ n := by
  induction n with
  | zero => simp [cosinePoly]
  | succ n ih =>
    have hd : (C (2 : ℚ) * X ^ 2).natDegree = 2 := by
      rw [natDegree_C_mul (by norm_num), natDegree_X_pow]
    have hsub : (C (2 : ℚ) * X ^ 2 - 1).natDegree = 2 := by
      rw [natDegree_sub_eq_left_of_natDegree_lt, hd]
      simp [hd]
    rw [cosinePoly, natDegree_comp, ih, hsub, pow_succ]

private lemma cosinePoly_root (n : ℕ) : aeval (realCos n) (cosinePoly n) = 0 := by
  induction n with
  | zero => norm_num [cosinePoly, realCos, Real.cos_pi_div_two]
  | succ n ih =>
    rw [cosinePoly, aeval_comp]
    have h : aeval (realCos (n + 1)) (C (2 : ℚ) * X ^ 2 - 1) = realCos n := by
      rw [cos_step n]
      simp
    rw [h, ih]

private lemma cosinePoly_nonzero (n : ℕ) : cosinePoly n ≠ 0 := by
  intro h
  have hp := cosinePoly_degree n
  rw [h, natDegree_zero] at hp
  exact (Nat.two_pow_pos n).ne hp

private lemma realCos_integral (n : ℕ) : IsIntegral ℚ (realCos n) :=
  (show IsAlgebraic ℚ (realCos n) from
    ⟨cosinePoly n, cosinePoly_nonzero n, cosinePoly_root n⟩).isIntegral

private noncomputable def generator (n : ℕ) : B n := AdjoinSimple.gen ℚ (realCos n)

private noncomputable def realBasis (n : ℕ) : PowerBasis ℚ (B n) :=
  IntermediateField.adjoin.powerBasis (realCos_integral n)

private lemma realBasis_gen (n : ℕ) : (realBasis n).gen = generator n :=
  IntermediateField.adjoin.powerBasis_gen _

local instance (n : ℕ) : FiniteDimensional ℚ (B n) :=
  IntermediateField.adjoin.finiteDimensional (realCos_integral n)

private lemma real_finrank_bound (n : ℕ) : Module.finrank ℚ (B n) ≤ 2 ^ n := by
  change Module.finrank ℚ ℚ⟮realCos n⟯ ≤ _
  rw [IntermediateField.adjoin.finrank (realCos_integral n), ← cosinePoly_degree n]
  exact natDegree_le_natDegree
    (minpoly.degree_le_of_ne_zero ℚ _ (cosinePoly_nonzero n) (cosinePoly_root n))

private noncomputable def realToComplex : ℝ →ₐ[ℚ] ℂ where
  toRingHom := Complex.ofRealHom
  commutes' := Complex.ofReal_ratCast

private lemma root_conj : conj root = root⁻¹ := by
  unfold root
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [mul_neg]

private lemma root_cos : (realCos 11 : ℂ) = (root + root⁻¹) / 2 := by
  have ht : realCos 11 = Real.cos theta := by
    unfold realCos theta
    norm_num
  rw [ht, Complex.ofReal_cos]
  simp [Complex.cos, root, Complex.exp_neg, neg_mul]

private lemma embed_mem {r : ℝ} (hr : r ∈ B 11) : (r : ℂ) ∈ K := by
  change _ ∈ ℚ⟮root⟯
  change r ∈ ℚ⟮realCos 11⟯ at hr
  have h : ℚ⟮realCos 11⟯ ≤ K.comap realToComplex := by
    apply adjoin_simple_le_iff.mpr
    change (realCos 11 : ℂ) ∈ K
    rw [root_cos]
    have hroot : root ∈ K := mem_adjoin_simple_self ℚ root
    exact K.div_mem (K.add_mem hroot (K.inv_mem hroot)) (K.natCast_mem 2)
  exact h hr

private noncomputable def embed : B 11 →ₐ[ℚ] K :=
  ((realToComplex.comp (B 11).val).codRestrict K.toSubalgebra (fun t => embed_mem t.property))

private lemma embed_gen : embed (generator 11) = (z + z⁻¹) / 2 := by
  apply Subtype.ext
  exact root_cos

private lemma zSign_embed_gen : zSign (embed (generator 11)) = -(embed (generator 11)) := by
  rw [embed_gen]
  simp only [map_div₀, map_add, map_inv₀, zSign_z, map_ofNat, inv_neg]
  ring

private lemma real_neg_root : aeval (-(generator 11)) (minpoly ℚ (realBasis 11).gen) = 0 := by
  rw [realBasis_gen]
  apply embed.injective
  change embed (aeval (-(generator 11)) (minpoly ℚ (generator 11))) = embed 0
  rw [← aeval_algHom_apply embed, map_neg, ← zSign_embed_gen, aeval_algHom_apply zSign,
    aeval_algHom_apply embed, minpoly.aeval]
  simp only [map_zero]

private noncomputable def realSignHom : B 11 →ₐ[ℚ] B 11 :=
  (realBasis 11).lift (-(generator 11)) real_neg_root

private lemma realSignHom_gen : realSignHom (generator 11) = -(generator 11) := by
  rw [← realBasis_gen]
  exact (realBasis 11).lift_gen _ _

private lemma realSignHom_sq : realSignHom.comp realSignHom = AlgHom.id ℚ (B 11) := by
  apply (realBasis 11).algHom_ext
  simp [realBasis_gen, realSignHom_gen]

private noncomputable def realSign : B 11 ≃ₐ[ℚ] B 11 :=
  AlgEquiv.ofAlgHom realSignHom realSignHom realSignHom_sq realSignHom_sq

private lemma realSign_gen : realSign (generator 11) = -(generator 11) := realSignHom_gen

private lemma smaller_in_bigger : B 10 ≤ B 11 := by
  change ℚ⟮realCos 10⟯ ≤ ℚ⟮realCos 11⟯
  apply adjoin_simple_le_iff.mpr
  rw [cos_step 10]
  have hg : realCos 11 ∈ B 11 := mem_adjoin_simple_self ℚ _
  exact (B 11).sub_mem ((B 11).mul_mem ((B 11).natCast_mem 2) ((B 11).pow_mem hg 2))
    ((B 11).one_mem)

private lemma include_gen : inclusion smaller_in_bigger (generator 10) =
    2 * (generator 11) ^ 2 - 1 := by
  apply Subtype.ext
  exact cos_step 10

private lemma realSign_fixes (a : B 11) (ha : (a : ℝ) ∈ B 10) : realSign a = a := by
  have he : realSign.toAlgHom.comp (inclusion smaller_in_bigger) =
      inclusion smaller_in_bigger := by
    apply (realBasis 10).algHom_ext
    change realSign (inclusion smaller_in_bigger (realBasis 10).gen) =
      inclusion smaller_in_bigger (realBasis 10).gen
    rw [realBasis_gen, include_gen, map_sub, map_mul, map_pow, map_ofNat, map_one, realSign_gen]
    ring
  exact DFunLike.congr_fun he (⟨(a : ℝ), ha⟩ : B 10)

private lemma fixing_eq (σ : B 11 ≃ₐ[ℚ] B 11)
    (hσ : ∀ a : B 11, (a : ℝ) ∈ B 10 → σ a = a) :
    σ = AlgEquiv.refl ∨ σ = realSign := by
  have hfixed := hσ (inclusion smaller_in_bigger (generator 10)) (generator 10).property
  rw [include_gen, map_sub, map_mul, map_pow, map_ofNat, map_one] at hfixed
  have hsq : (σ (generator 11)) ^ 2 = (generator 11) ^ 2 := by linear_combination hfixed / 2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · left
    have he : σ.toAlgHom = (AlgEquiv.refl : B 11 ≃ₐ[ℚ] B 11).toAlgHom := by
      apply (realBasis 11).algHom_ext
      simpa [realBasis_gen] using h
    exact AlgEquiv.ext (fun a => DFunLike.congr_fun he a)
  · right
    have he : σ.toAlgHom = realSign.toAlgHom := by
      apply (realBasis 11).algHom_ext
      simpa [realBasis_gen, realSign_gen] using h
    exact AlgEquiv.ext (fun a => DFunLike.congr_fun he a)


private def seventh {R : Type*} [CommRing R] (t : R) : R :=
  t ^ 7 - 7 * t ^ 5 + 14 * t ^ 3 - 7 * t

private noncomputable def x : B 11 := 2 * generator 11

-- The two cosine values are x = 2 cos(theta) and seventh x = 2 cos(7 theta).
private noncomputable def unit : B 11 :=
  ((seventh x + 1) * (x - 1)) / ((seventh x - 1) * (x + 1))

private lemma z_nonzero : z ≠ 0 := z_primitive.ne_zero (by decide)

private lemma denom_z_ne : denom z ≠ 0 := by
  have hpow : z ^ 42 ≠ 1 := fun h =>
    (by decide : ¬ (8192 : ℕ) ∣ 42) ((z_primitive.pow_eq_one_iff_dvd 42).mp h)
  obtain ⟨r, hr⟩ := denom_dvd z
  intro h
  apply hpow
  apply sub_eq_zero.mp
  rw [hr, h, zero_mul]

private lemma numer_z_ne : numer z ≠ 0 := by
  have he : zSign (denom z) = numer z := by
    simp only [denom, numer, map_mul, map_add, map_sub, map_pow, map_one, zSign_z]
    ring
  rw [← he]
  exact (_root_.map_ne_zero zSign).mpr denom_z_ne

private lemma embed_x : embed x = z + z⁻¹ := by
  rw [x, map_mul, map_ofNat, embed_gen]
  ring


private lemma cyclotomic_dim : Module.finrank ℚ K = 4096 := by
  change Module.finrank ℚ ℚ⟮root⟯ = _
  rw [IntermediateField.adjoin.finrank
      (root_primitive.isIntegral (by decide : 0 < 8192)).tower_top,
    ← root_primitive.minpoly_eq_cyclotomic_of_irreducible
      (cyclotomic.irreducible_rat (by decide : 0 < 8192)),
    natDegree_cyclotomic]
  calc
    _ = Nat.totient (2 ^ (12 + 1)) := congrArg Nat.totient (by decide)
    _ = _ := by rw [Nat.totient_prime_pow_succ Nat.prime_two]; decide

-- The root of unity solves a quadratic over the embedded real field.
private lemma real_dim : Module.finrank ℚ (B 11) = 2048 := by
  let : Algebra (B 11) K := embed.toRingHom.toAlgebra
  let : IsScalarTower ℚ (B 11) K :=
    IsScalarTower.of_algebraMap_eq (fun q => (embed.commutes q).symm)
  have htopQ : (ℚ⟮z⟯ : IntermediateField ℚ K) = ⊤ := by
    apply top_unique
    change (⊤ : Subalgebra ℚ K) ≤ ℚ⟮z⟯.toSubalgebra
    rw [← zBasis.adjoin_gen_eq_top, zBasis_gen]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr (mem_adjoin_simple_self ℚ z))
  have htop : ((B 11)⟮z⟯ : IntermediateField (B 11) K) = ⊤ :=
    IntermediateField.adjoin_eq_top_of_adjoin_eq_top ℚ htopQ
  let q : (B 11)[X] := X ^ 2 - C x * X + 1
  have hlinear : (C x * X).natDegree ≤ 1 := by
    simpa using (natDegree_mul_le (p := C x) (q := X))
  have hsub : (X ^ 2 - C x * X).natDegree = 2 := by
    have hlt : (C x * X).natDegree < (X ^ 2 : (B 11)[X]).natDegree := by
      rw [natDegree_X_pow]
      omega
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hqdeg : q.natDegree = 2 := by
    unfold q
    have hlt : (1 : (B 11)[X]).natDegree < (X ^ 2 - C x * X).natDegree := by
      rw [hsub, natDegree_one]
      decide
    exact (natDegree_add_eq_left_of_natDegree_lt hlt).trans hsub
  have hqne : q ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hqdeg
    omega
  have hqeval : aeval z q = 0 := by
    simp only [q, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one]
    change z ^ 2 - embed x * z + 1 = 0
    rw [embed_x]
    field_simp [z_nonzero]
    ring
  have hzint : IsIntegral (B 11) z :=
    (show IsAlgebraic (B 11) z from ⟨q, hqne, hqeval⟩).isIntegral
  have hreldim : Module.finrank (B 11) K ≤ 2 := by
    have hd := IntermediateField.adjoin.finrank hzint
    rw [htop, IntermediateField.finrank_top'] at hd
    rw [hd, ← hqdeg]
    exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hqne hqeval)
  have hmul := Module.finrank_mul_finrank ℚ (B 11) K
  have hlo := Nat.mul_le_mul_left (Module.finrank ℚ (B 11)) hreldim
  rw [hmul, cyclotomic_dim] at hlo
  have hhi := real_finrank_bound 11
  norm_num at hhi
  omega

private lemma embed_seventh : embed (seventh x) = z ^ 7 + (z⁻¹) ^ 7 := by
  simp only [seventh, map_sub, map_add, map_pow, map_mul, map_ofNat, embed_x]
  field_simp [z_nonzero]
  ring

private lemma denom_image :
    denom z = z ^ 8 * embed ((seventh x - 1) * (x + 1)) := by
  simp only [denom, map_mul, map_sub, map_add, map_one, embed_seventh, embed_x]
  field_simp [z_nonzero]
  ring

private lemma numer_image :
    numer z = z ^ 8 * embed ((seventh x + 1) * (x - 1)) := by
  simp only [numer, map_mul, map_sub, map_add, map_one, embed_seventh, embed_x]
  field_simp [z_nonzero]
  ring

private lemma unit_ne_zero : unit ≠ 0 := by
  apply div_ne_zero
  · intro h
    exact numer_z_ne (by simp only [numer_image, h, map_zero, mul_zero])
  · intro h
    exact denom_z_ne (by simp only [denom_image, h, map_zero, mul_zero])

private lemma embed_unit : embed unit = certificate z := by
  rw [unit, map_div₀]
  have hd : embed ((seventh x - 1) * (x + 1)) ≠ 0 := by
    intro h
    exact denom_z_ne (by rw [denom_image, h, mul_zero])
  apply (div_eq_iff hd).2
  have he := denom_certificate z z_pow_half
  rw [denom_image, numer_image, mul_assoc] at he
  exact (mul_left_cancel₀ (pow_ne_zero _ z_nonzero) he).symm.trans (mul_comm _ _)

private lemma realSign_unit : realSign unit = unit⁻¹ := by
  have hx : realSign x = -x := by
    simp only [x, map_mul, map_ofNat, realSign_gen]
    ring
  have hs : realSign (seventh x) = -seventh x := by
    simp only [seventh, map_add, map_sub, map_mul, map_pow, map_ofNat, hx]
    ring
  simp only [unit, map_div₀, map_mul, map_add, map_sub, map_one, hx, hs, inv_div]
  congr 1 <;> ring

private lemma certificate_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (w : R) : f (certificate w) = certificate (f w) := by
  unfold certificate
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, map_intCast, map_pow]

private lemma inverse_certificate :
    certificate (z⁻¹) = certificate z := by
  apply K.val.injective
  have hroot : conj (z : ℂ) = ((z⁻¹ : K) : ℂ) := root_conj
  calc
    K.val (certificate (z⁻¹)) = certificate ((z⁻¹ : K) : ℂ) :=
      certificate_map K.val.toRingHom _
    _ = certificate (conj (z : ℂ)) := congrArg certificate hroot.symm
    _ = conj (certificate (z : ℂ)) := (certificate_map (starRingEnd ℂ) _).symm
    _ = conj (K.val (certificate z)) := congrArg (starRingEnd ℂ)
      (certificate_map K.val.toRingHom z).symm
    _ = K.val (certificate z) := by
      rw [← embed_unit]
      exact Complex.conj_ofReal (unit : ℝ)

private lemma norm_trace_unit : normalizedTrace ℚ (B 11) (unit ^ 2) = 6241 := by
  have he := normalizedTrace_map ℚ K embed (unit ^ 2)
  rw [map_pow, embed_unit, pow_two] at he
  rw [← he]
  simpa only [inverse_certificate] using normalized_certificate

private lemma normalized_one : normalizedTrace ℚ (B 11) 1 = 1 := by
  simpa using normalizedTrace_algebraMap_apply_eq_self ℚ (B 11) 1

private lemma unit_pow_ne_one : unit ^ 2 ≠ 1 := by
  intro h
  have hh := norm_trace_unit
  rw [h, normalized_one] at hh
  norm_num at hh

private lemma realSign_ne_refl : realSign ≠ AlgEquiv.refl := by
  intro he
  have h : unit = unit⁻¹ := by simpa [he] using realSign_unit
  apply unit_pow_ne_one
  calc
    unit ^ 2 = unit * unit := pow_two _
    _ = unit * unit⁻¹ := congrArg (unit * ·) h
    _ = 1 := mul_inv_cancel₀ unit_ne_zero

private lemma integral_unit : IsIntegral ℤ unit := by
  have hcert : IsIntegral ℤ (certificate z) := by
    apply IsIntegral.sum
    intro i _
    exact (isIntegral_intCast _).mul (z_integral.pow _)
  rw [← embed_unit] at hcert
  obtain ⟨p, hm, hp⟩ := hcert
  refine ⟨p, hm, embed.injective ?_⟩
  change embed (aeval unit p) = embed 0
  rw [map_zero]
  exact (Polynomial.aeval_algHom_apply (embed.restrictScalars ℤ) unit p).symm.trans hp

private lemma relative_unit : IsREPlus 11 unit := by
  refine ⟨integral_unit.map (B 11).val, ?_, ?_⟩
  · have hi := integral_unit.map realSign
    rw [realSign_unit] at hi
    exact hi.map (B 11).val
  · change (∏ᶠ σ ∈ {σ : B 11 ≃ₐ[ℚ] B 11 |
      ∀ a : B 11, (a : ℝ) ∈ B 10 → σ a = a}, σ unit) = 1
    have hset : {σ : B 11 ≃ₐ[ℚ] B 11 | ∀ a : B 11, (a : ℝ) ∈ B 10 → σ a = a} =
        {AlgEquiv.refl, realSign} := by
      ext σ
      constructor
      · exact fixing_eq σ
      · intro h
        rcases Set.mem_insert_iff.mp h with rfl | h
        · exact fun _ _ => rfl
        · have h' := Set.mem_singleton_iff.mp h
          subst σ
          exact realSign_fixes
    rw [hset, finprod_mem_insert _ (by simpa using realSign_ne_refl.symm) (Set.finite_singleton _),
      finprod_mem_singleton]
    change unit * realSign unit = 1
    rw [realSign_unit, mul_inv_cancel₀ unit_ne_zero]

private lemma trace_value : trace ℚ (B 11) (unit ^ 2) = 12781568 := by
  have h := norm_trace_unit
  rw [normalizedTrace_eq_of_finiteDimensional_apply, smul_eq_mul, real_dim] at h
  norm_num at h
  linarith

lemma level_eleven :
    ¬ IsLeast {t : ℚ | ∃ ε : B 11, IsREPlus 11 ε ∧ ε ≠ 1 ∧ ε ≠ -1 ∧
      t = trace ℚ (B 11) (ε ^ 2)} ((2 : ℚ) ^ 11 * (1 + 8 * (c 11 : ℚ))) := by
  intro h
  have hne : unit ≠ 1 := by
    intro he
    exact unit_pow_ne_one (by simp [he])
  have hneg : unit ≠ -1 := by
    intro he
    exact unit_pow_ne_one (by rw [he]; ring)
  have hh := h.2 (show trace ℚ (B 11) (unit ^ 2) ∈
    {t : ℚ | ∃ ε : B 11, IsREPlus 11 ε ∧ ε ≠ 1 ∧ ε ≠ -1 ∧
      t = trace ℚ (B 11) (ε ^ 2)} from ⟨unit, relative_unit, hne, hneg, rfl⟩)
  have hc : c 11 = 820 := by
    unfold c
    rw [if_neg (by decide : (11 : ℕ) ≠ 1), round_eq]
    have hfloor : ⌊(2 : ℚ) ^ 11 / 5 + 1 / 2⌋ = 410 := by
      rw [Int.floor_eq_iff]
      norm_num
    rw [hfloor]
    norm_num
  rw [hc, trace_value] at hh
  norm_num at hh

end Proof_S_arxiv_2107_08587

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2107_08587.main) := by
  intro h
  exact Proof_S_arxiv_2107_08587.level_eleven (h 11 (by decide))
