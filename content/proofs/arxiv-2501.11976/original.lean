import OMAStatements.S_arxiv_2501_11976

namespace Sol_arxiv_2501_11976

open MvPolynomial Polynomial
open OMA.S_arxiv_2501_11976

noncomputable section

/-! ### Section 1: Basic utilities for univariate/multivariate polynomials and `Parametrizes` -/

private abbrev toPoly1 : Polynomial ℝ →ₐ[ℝ] Polys ℝ 1 :=
  Polynomial.aeval (MvPolynomial.X (0 : Fin 1))

private abbrev ofPoly1 : Polys ℝ 1 →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval ![Polynomial.X]

private lemma ofPoly1_toPoly1 (f : Polynomial ℝ) : ofPoly1 (toPoly1 f) = f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial n a =>
    simp only [toPoly1, ofPoly1, Polynomial.aeval_monomial, map_mul, map_pow,
      MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Polynomial.algebraMap_eq, Polynomial.C_mul_X_pow_eq_monomial]

private lemma toPoly1_ofPoly1 (g : Polys ℝ 1) : toPoly1 (ofPoly1 g) = g := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    simp only [toPoly1, ofPoly1, MvPolynomial.aeval_C, Polynomial.algebraMap_eq,
      Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp =>
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [map_mul, map_mul, hp]
    simp only [toPoly1, ofPoly1, MvPolynomial.aeval_X, Matrix.cons_val_zero, Polynomial.aeval_X]

private lemma toPoly1_injective : Function.Injective toPoly1 :=
  Function.LeftInverse.injective ofPoly1_toPoly1

private lemma aeval_toPoly1_pair (u b : Polynomial ℝ) (q : Polys ℝ 2) :
    MvPolynomial.aeval ![toPoly1 u, toPoly1 b] q =
      toPoly1 (MvPolynomial.aeval ![u, b] q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C, AlgHom.commutes]
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf =>
    match i with
    | 0 => simp only [map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero, hf]
    | 1 => simp only [map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, hf]

private lemma aeval_toPoly1_eq_zero_iff (u b : Polynomial ℝ) (q : Polys ℝ 2) :
    MvPolynomial.aeval ![toPoly1 u, toPoly1 b] q = 0 ↔ MvPolynomial.aeval ![u, b] q = 0 := by
  rw [aeval_toPoly1_pair]
  exact ⟨fun h => toPoly1_injective (by simpa using h), fun h => by simp [h]⟩

private lemma aeval_comp_toPoly1 {m : ℕ} (T : Polys ℝ m) (f : Polynomial ℝ) :
    MvPolynomial.aeval ![T] (toPoly1 f) = Polynomial.aeval T f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | monomial n a =>
    simp only [toPoly1, Polynomial.aeval_monomial, map_mul, map_pow,
      MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero]

private lemma surfaceEquation_aeval {R : Type*} [CommRing R] [Algebra ℝ R]
    (P : Fin 3 → R) (q : Polys ℝ 2) :
    MvPolynomial.aeval P (surfaceEquation q) =
      MvPolynomial.aeval ![P 0 ^ 2 + P 1 ^ 2, P 2] q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp only [surfaceEquation, MvPolynomial.aeval_C, AlgHom.commutes]
  | add f g hf hg => simp only [surfaceEquation, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f i hf =>
    match i with
    | 0 =>
      simp only [surfaceEquation, map_mul, map_add, map_pow, MvPolynomial.aeval_X,
        Matrix.cons_val_zero] at hf ⊢
      rw [hf]
    | 1 =>
      simp only [surfaceEquation, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one,
        Matrix.cons_val_zero] at hf ⊢
      rw [hf]

private lemma eval_aeval_eq {m n : ℕ} (x : Fin m → ℝ) (P : Fin n → Polys ℝ m) (f : Polys ℝ n) :
    MvPolynomial.eval x (MvPolynomial.aeval P f) =
      MvPolynomial.eval (fun j => MvPolynomial.eval x (P j)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C, MvPolynomial.eval_C, MvPolynomial.algebraMap_eq]
  | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  | mul_X f₁ j h₁ => rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, h₁]

private lemma eval_poly_aeval {m : ℕ} (x : Fin m → ℝ) (T : Polys ℝ m) (f : Polynomial ℝ) :
    MvPolynomial.eval x (Polynomial.aeval T f) = f.eval (MvPolynomial.eval x T) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | monomial n c => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]

private lemma poly_aeval_C {m : ℕ} (c : ℝ) (f : Polynomial ℝ) :
    Polynomial.aeval (MvPolynomial.C c : Polys ℝ m) f = MvPolynomial.C (f.eval c) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | monomial n a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial, map_mul, map_pow]

private lemma poly_natDegree_eq_zero_of_isUnit {R : Type*} [CommRing R] [IsDomain R]
    {f : Polynomial R} (hf : IsUnit f) : f.natDegree = 0 := by
  obtain ⟨g, hg⟩ := hf.exists_right_inv
  have hg0 : g ≠ 0 := fun h => by simp [h] at hg
  have hdeg := congrArg Polynomial.natDegree hg
  rw [Polynomial.natDegree_mul hf.ne_zero hg0, Polynomial.natDegree_one] at hdeg
  omega

private lemma fin2_finsupp_sum (m : Fin 2 →₀ ℕ) : m.sum (fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl), Fin.sum_univ_two]

private lemma surfaceEquation_eval (x : Fin 3 → ℝ) (q : Polys ℝ 2) :
    MvPolynomial.eval x (surfaceEquation q) =
      MvPolynomial.eval ![x 0 ^ 2 + x 1 ^ 2, x 2] q := by
  rw [surfaceEquation, eval_aeval_eq]
  have hfun : (fun j : Fin 2 =>
      MvPolynomial.eval x (![MvPolynomial.X (0 : Fin 3) ^ 2 + MvPolynomial.X 1 ^ 2, MvPolynomial.X 2] j)) =
      ![x 0 ^ 2 + x 1 ^ 2, x 2] := by
    ext j
    fin_cases j <;> simp
  rw [hfun]

private lemma surfaceEquation_mul (f g : Polys ℝ 2) :
    surfaceEquation (f * g) = surfaceEquation f * surfaceEquation g := by
  simp only [surfaceEquation, map_mul]

private lemma surfaceEquation_dvd_surfaceEquation {f g : Polys ℝ 2} (h : f ∣ g) :
    surfaceEquation f ∣ surfaceEquation g := by
  rcases h with ⟨k, rfl⟩
  exact ⟨surfaceEquation k, surfaceEquation_mul f k⟩

private lemma aeval_sq_X0_injective :
    Function.Injective (MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2) ^ 2, MvPolynomial.X 1] :
      Polys ℝ 2 →ₐ[ℝ] Polys ℝ 2) := by
  have hcoeff : ∀ (f : Polys ℝ 2) (d : Fin 2 →₀ ℕ),
      MvPolynomial.coeff (Finsupp.single 0 (2 * d 0) + Finsupp.single 1 (d 1))
        (MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2) ^ 2, MvPolynomial.X 1] f) =
      MvPolynomial.coeff d f := by
    intro f
    induction f using MvPolynomial.induction_on' with
    | add p q hp hq =>
      intro d
      rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq]
    | monomial m a =>
      intro d
      have hm : MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2) ^ 2, MvPolynomial.X 1]
          (MvPolynomial.monomial m a) =
          MvPolynomial.monomial (Finsupp.single 0 (2 * m 0) + Finsupp.single 1 (m 1)) a := by
        have hm_eq : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
          ext i; fin_cases i <;> simp
        conv_lhs => rw [hm_eq]
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          Finsupp.prod_add_index']
        · simp only [Finsupp.prod_single_index, pow_zero, map_mul, map_pow, MvPolynomial.aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, ← pow_mul]
          rw [MvPolynomial.monomial_eq, Finsupp.prod_add_index']
          · simp only [Finsupp.prod_single_index, pow_zero]
          · intro _; exact pow_zero _
          · intro _ _ _; exact pow_add _ _ _
        · intro _; exact pow_zero _
        · intro _ _ _; exact pow_add _ _ _
      rw [hm, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hiff : Finsupp.single (0 : Fin 2) (2 * m 0) + Finsupp.single 1 (m 1) =
          Finsupp.single 0 (2 * d 0) + Finsupp.single 1 (d 1) ↔ m = d := by
        constructor
        · intro heq
          ext i
          match i with
          | 0 =>
            have h0 := congrArg (fun f => f (0 : Fin 2)) heq
            simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte,
              if_neg (by decide : (1 : Fin 2) ≠ 0), add_zero] at h0
            omega
          | 1 =>
            have h1 := congrArg (fun f => f (1 : Fin 2)) heq
            simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte,
              if_neg (by decide : (0 : Fin 2) ≠ 1), zero_add] at h1
            exact h1
        · rintro rfl; rfl
      simp only [hiff]
  intro f g hfg
  ext d
  rw [← hcoeff f d, ← hcoeff g d, hfg]

private lemma surfaceEquation_dvd_iff (F q : Polys ℝ 2) :
    surfaceEquation F ∣ surfaceEquation q ↔ F ∣ q := by
  constructor
  · rintro ⟨G, hG⟩
    let φ : Polys ℝ 3 →ₐ[ℝ] Polys ℝ 2 :=
      MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2), 0, MvPolynomial.X 1]
    let σ : Polys ℝ 2 →ₐ[ℝ] Polys ℝ 2 :=
      MvPolynomial.aeval ![-MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1]
    let ψ : Polys ℝ 2 →ₐ[ℝ] Polys ℝ 2 :=
      MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2) ^ 2, MvPolynomial.X 1]
    have hφs : ∀ f : Polys ℝ 2, φ (surfaceEquation f) = ψ f := by
      intro f
      simpa [φ, ψ] using surfaceEquation_aeval ![MvPolynomial.X (0 : Fin 2), (0 : Polys ℝ 2), MvPolynomial.X 1] f
    have hσψ : ∀ f : Polys ℝ 2, σ (ψ f) = ψ f := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C a => simp only [σ, ψ, MvPolynomial.aeval_C, AlgHom.commutes]
      | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      | mul_X f₁ i h₁ =>
        match i with
        | 0 =>
          rw [map_mul, map_mul, h₁]
          simp only [σ, ψ, MvPolynomial.aeval_X, Matrix.cons_val_zero, map_pow, neg_sq]
        | 1 =>
          rw [map_mul, map_mul, h₁]
          simp only [σ, ψ, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
    have h1 : ψ q = ψ F * φ G := by
      have := congrArg φ hG
      simpa [map_mul, hφs] using this
    have h2 : ψ q = ψ F * σ (φ G) := by
      have := congrArg σ h1
      simpa [map_mul, hσψ] using this
    let H : Polys ℝ 2 := MvPolynomial.C (1 / 2 : ℝ) * (φ G + σ (φ G))
    have hqH : ψ q = ψ F * H := by
      have hsum : ψ q + ψ q = ψ F * (φ G + σ (φ G)) := by
        rw [mul_add, ← h1, ← h2]
      calc ψ q = MvPolynomial.C (1 / 2 : ℝ) * (ψ q + ψ q) := by
            rw [← two_mul, ← mul_assoc, ← map_ofNat (MvPolynomial.C) 2, ← map_mul]
            norm_num
        _ = MvPolynomial.C (1 / 2 : ℝ) * (ψ F * (φ G + σ (φ G))) := by rw [hsum]
        _ = ψ F * H := by simp only [H]; ring
    have hσH : σ H = H := by
      have hσσ : ∀ f : Polys ℝ 2, σ (σ f) = f := by
        intro f
        induction f using MvPolynomial.induction_on with
        | C a => simp only [σ, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
        | mul_X f₁ i h₁ =>
          match i with
          | 0 =>
            rw [map_mul, map_mul, h₁]
            simp only [σ, MvPolynomial.aeval_X, Matrix.cons_val_zero, map_neg, neg_neg]
          | 1 =>
            rw [map_mul, map_mul, h₁]
            simp only [σ, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hσC : σ (MvPolynomial.C (1 / 2 : ℝ)) = MvPolynomial.C (1 / 2 : ℝ) := by
        simp only [σ, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      simp only [H, map_mul, map_add, hσC, hσσ, add_comm]
    -- Every σ-invariant polynomial is in the range of ψ
    have hσ_coeff : ∀ (f : Polys ℝ 2) (d : Fin 2 →₀ ℕ),
        MvPolynomial.coeff d (σ f) = (-1 : ℝ) ^ (d 0) * MvPolynomial.coeff d f := by
      intro f
      induction f using MvPolynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ =>
        intro d; rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, h₁, h₂, mul_add]
      | monomial m a =>
        intro d
        have hm : σ (MvPolynomial.monomial m a) = MvPolynomial.monomial m ((-1 : ℝ) ^ (m 0) * a) := by
          have hm_eq : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
            ext i; fin_cases i <;> simp
          conv_lhs => rw [hm_eq]
          rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
            Finsupp.prod_add_index']
          · simp only [Finsupp.prod_single_index, pow_zero, map_mul, map_pow, MvPolynomial.aeval_X,
              Matrix.cons_val_zero, Matrix.cons_val_one, σ]
            have hneg : (-MvPolynomial.X (0 : Fin 2) : Polys ℝ 2) ^ m 0 =
                MvPolynomial.C ((-1 : ℝ) ^ m 0) * MvPolynomial.X (0 : Fin 2) ^ m 0 := by
              rw [neg_eq_neg_one_mul, mul_pow, map_pow, map_neg, map_one]
            rw [hneg]
            conv_rhs => rw [MvPolynomial.monomial_eq]; arg 2; rw [hm_eq, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
            simp only [Finsupp.prod_single_index, pow_zero, map_mul]
            ring
          · intro _; exact pow_zero _
          · intro _ _ _; exact pow_add _ _ _
        rw [hm, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        split_ifs with hmd
        · subst hmd; rfl
        · ring
    let H' : Polys ℝ 2 :=
      ∑ d ∈ H.support, MvPolynomial.monomial
        (Finsupp.single 0 (d 0 / 2) + Finsupp.single 1 (d 1)) (MvPolynomial.coeff d H)
    have hψH' : ψ H' = H := by
      rw [map_sum]
      conv_rhs => rw [H.as_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hc0 : MvPolynomial.coeff d H ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      have heven : Even (d 0) := by
        have hce := congrArg (MvPolynomial.coeff d) hσH
        rw [hσ_coeff] at hce
        by_contra hodd
        rw [Nat.not_even_iff_odd] at hodd
        rw [hodd.neg_one_pow] at hce
        exact hc0 (by linarith)
      have hmul2 : 2 * (d 0 / 2) = d 0 := by
        rcases heven with ⟨k, hk⟩; omega
      have hd_eq : d = Finsupp.single 0 (2 * (d 0 / 2)) + Finsupp.single 1 (d 1) := by
        ext i; fin_cases i <;> simp [hmul2]
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        Finsupp.prod_add_index']
      · simp only [Finsupp.prod_single_index, pow_zero, map_mul, map_pow, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, ψ, ← pow_mul]
        conv_rhs => rw [MvPolynomial.monomial_eq]; arg 2; rw [hd_eq, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
        simp only [Finsupp.prod_single_index, pow_zero]
      · intro _; exact pow_zero _
      · intro _ _ _; exact pow_add _ _ _
    refine ⟨H', aeval_sq_X0_injective ?_⟩
    rw [map_mul, hψH']
    exact hqH
  · exact surfaceEquation_dvd_surfaceEquation

private lemma surfaceEquation_eq_zero_iff (F : Polys ℝ 2) :
    surfaceEquation F = 0 ↔ F = 0 := by
  constructor
  · intro h
    have hdvd : surfaceEquation (0 : Polys ℝ 2) ∣ surfaceEquation F := by
      rw [h]; exact dvd_zero _
    rw [surfaceEquation_dvd_iff] at hdvd
    exact zero_dvd_iff.mp hdvd
  · rintro rfl; simp only [surfaceEquation, map_zero]

private lemma parametrizes_eval_self {K : Type} [Field K] {m n : ℕ}
    {F : Polys K n} {P : Fin n → Polys K m} (hP : Parametrizes F P) :
    MvPolynomial.aeval P F = 0 :=
  (hP F).2 dvd_rfl

private lemma parametrizes_not_isUnit {K : Type} [Field K] {m n : ℕ}
    {F : Polys K n} {P : Fin n → Polys K m} (hP : Parametrizes F P) :
    ¬ IsUnit F := by
  intro hu
  have h1 : MvPolynomial.aeval P (1 : Polys K n) = 0 := (hP 1).2 hu.dvd
  simp at h1

private lemma parametrizes_prime {K : Type} [Field K] {m n : ℕ}
    {F : Polys K n} {P : Fin n → Polys K m} (hP : Parametrizes F P) (hF0 : F ≠ 0) :
    Prime F := by
  refine ⟨hF0, parametrizes_not_isUnit hP, fun a b hab => ?_⟩
  have h0 : MvPolynomial.aeval P (a * b) = 0 := (hP (a * b)).2 hab
  rw [map_mul, mul_eq_zero] at h0
  exact h0.imp (hP a).1 (hP b).1

private lemma prime_of_map_complex_prime {n : ℕ} {S : Polys ℝ n}
    (hSC : Prime (MvPolynomial.map (algebraMap ℝ ℂ) S)) : Prime S := by
  refine ⟨fun h => hSC.ne_zero (by simp [h]), fun hu => hSC.not_unit (hu.map _), fun a b hab => ?_⟩
  have hC : MvPolynomial.map (algebraMap ℝ ℂ) S ∣
      MvPolynomial.map (algebraMap ℝ ℂ) a * MvPolynomial.map (algebraMap ℝ ℂ) b := by
    rw [← map_mul]
    exact map_dvd (MvPolynomial.map (algebraMap ℝ ℂ)) hab
  have hlift : ∀ g : Polys ℝ n,
      MvPolynomial.map (algebraMap ℝ ℂ) S ∣ MvPolynomial.map (algebraMap ℝ ℂ) g → S ∣ g := by
    rintro g ⟨Q, hQ⟩
    let Qre : Polys ℝ n :=
      ∑ d ∈ Q.support, MvPolynomial.monomial d (MvPolynomial.coeff d Q).re
    refine ⟨Qre, ?_⟩
    ext d
    have hcoeffQ : ∀ m, MvPolynomial.coeff m Qre = (MvPolynomial.coeff m Q).re := by
      intro m
      simp only [Qre, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      by_cases hm : m ∈ Q.support
      · rw [Finset.sum_eq_single m]
        · simp
        · intro b _ hbm; simp [hbm]
        · intro h; exact absurd hm h
      · rw [Finset.sum_eq_zero]
        · simp [MvPolynomial.notMem_support_iff.mp hm]
        · intro b hb; simp [ne_of_mem_of_not_mem hb hm]
    have hQd := congrArg (fun p => (MvPolynomial.coeff d p).re) hQ
    have hmapR : ∀ r : ℝ, (algebraMap ℝ ℂ r).re = r := fun r => Complex.ofReal_re r
    have hmapI : ∀ r : ℝ, (algebraMap ℝ ℂ r).im = 0 := fun r => Complex.ofReal_im r
    simp only [MvPolynomial.coeff_map, hmapR, MvPolynomial.coeff_mul, Complex.re_sum] at hQd
    rw [MvPolynomial.coeff_mul]
    rw [hQd]
    refine Finset.sum_congr rfl fun xy _ => ?_
    simp [hcoeffQ, Complex.mul_re, hmapR, hmapI]
  exact (hSC.dvd_or_dvd hC).imp (hlift a) (hlift b)

/-! ### Section 2: Algebraic dependence (`F ≠ 0`) and nonconstancy of `p * a^2` -/

private lemma exists_ne_zero_aeval_pair (u b : Polynomial ℝ) :
    ∃ q : Polys ℝ 2, q ≠ 0 ∧ MvPolynomial.aeval ![u, b] q = 0 := by
  let D : ℕ := max (max u.natDegree b.natDegree) 1
  let N : ℕ := 2 * D + 2
  let M : ℕ := 2 * (N - 1) * D + 1
  let Φ : (Fin N × Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ) :=
    { toFun := fun c k =>
        (∑ ij : Fin N × Fin N, Polynomial.C (c ij) * u ^ ij.1.1 * b ^ ij.2.1).coeff k.1
      map_add' := fun c₁ c₂ => by
        ext k
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, Polynomial.coeff_add]
      map_smul' := fun r c => by
        ext k
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul, mul_assoc,
          ← Finset.mul_sum, Polynomial.coeff_C_mul] }
  have hlt : Module.finrank ℝ (Fin M → ℝ) < Module.finrank ℝ (Fin N × Fin N → ℝ) := by
    simp only [Module.finrank_pi, Fintype.card_fin, Fintype.card_prod]
    have hN1 : N - 1 = 2 * D + 1 := by dsimp only [N]; omega
    dsimp only [M]
    rw [hN1]
    dsimp only [N]
    nlinarith
  have hker : LinearMap.ker Φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hlt
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let q : Polys ℝ 2 :=
    ∑ ij : Fin N × Fin N,
      MvPolynomial.C (c ij) * MvPolynomial.X (0 : Fin 2) ^ ij.1.1 * MvPolynomial.X 1 ^ ij.2.1
  have hq_ne : q ≠ 0 := by
    have ⟨ij₀, hij₀⟩ : ∃ ij : Fin N × Fin N, c ij ≠ 0 := by
      by_contra h
      push_neg at h
      exact hc_ne (funext h)
    intro hq0
    let m₀ : Fin 2 →₀ ℕ := Finsupp.single 0 ij₀.1.1 + Finsupp.single 1 ij₀.2.1
    have hcoeff := congrArg (MvPolynomial.coeff m₀) hq0
    simp only [q, MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
    have hterm : ∀ ij : Fin N × Fin N,
        MvPolynomial.coeff m₀
          (MvPolynomial.C (c ij) * MvPolynomial.X (0 : Fin 2) ^ ij.1.1 * MvPolynomial.X 1 ^ ij.2.1) =
        if ij = ij₀ then c ij else 0 := by
      intro ij
      have hmon : MvPolynomial.C (c ij) * MvPolynomial.X (0 : Fin 2) ^ ij.1.1 * MvPolynomial.X 1 ^ ij.2.1 =
          MvPolynomial.monomial (Finsupp.single 0 ij.1.1 + Finsupp.single 1 ij.2.1) (c ij) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
        simp [Finsupp.prod_single_index, mul_assoc]
      rw [hmon, MvPolynomial.coeff_monomial]
      have hiff : Finsupp.single (0 : Fin 2) ij.1.1 + Finsupp.single 1 ij.2.1 = m₀ ↔ ij = ij₀ := by
        constructor
        · intro heq
          ext
          · have h0 := congrArg (fun f => f (0 : Fin 2)) heq
            simpa [m₀] using h0
          · have h1 := congrArg (fun f => f (1 : Fin 2)) heq
            simpa [m₀] using h1
        · rintro rfl; rfl
      simp [hiff]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoeff
    exact hij₀ hcoeff
  have hq_eval : MvPolynomial.aeval ![u, b] q = 0 := by
    have hval : MvPolynomial.aeval ![u, b] q =
        ∑ ij : Fin N × Fin N, Polynomial.C (c ij) * u ^ ij.1.1 * b ^ ij.2.1 := by
      simp [q, map_sum, map_mul, map_pow]
    rw [hval]
    ext k
    rw [Polynomial.coeff_zero]
    by_cases hk : k < M
    · have := congrArg (fun f : Fin M → ℝ => f ⟨k, hk⟩) (LinearMap.mem_ker.mp hc_mem)
      simpa [Φ] using this
    · refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_lt]
      refine ⟨by omega, fun ij _ => ?_⟩
      have hdeg1 : (Polynomial.C (c ij) * u ^ ij.1.1 * b ^ ij.2.1).natDegree ≤
          (Polynomial.C (c ij) * u ^ ij.1.1).natDegree + (b ^ ij.2.1).natDegree :=
        Polynomial.natDegree_mul_le
      have hdeg2 : (Polynomial.C (c ij) * u ^ ij.1.1).natDegree ≤
          (Polynomial.C (c ij)).natDegree + (u ^ ij.1.1).natDegree :=
        Polynomial.natDegree_mul_le
      have hdu : (u ^ ij.1.1).natDegree ≤ ij.1.1 * u.natDegree := Polynomial.natDegree_pow_le
      have hdb : (b ^ ij.2.1).natDegree ≤ ij.2.1 * b.natDegree := Polynomial.natDegree_pow_le
      have huD : u.natDegree ≤ D := le_trans (le_max_left _ _) (le_max_left _ _)
      have hbD : b.natDegree ≤ D := le_trans (le_max_right _ _) (le_max_left _ _)
      have hi : ij.1.1 ≤ N - 1 := by omega
      have hj : ij.2.1 ≤ N - 1 := by omega
      have h1 : ij.1.1 * u.natDegree ≤ (N - 1) * D := Nat.mul_le_mul hi huD
      have h2 : ij.2.1 * b.natDegree ≤ (N - 1) * D := Nat.mul_le_mul hj hbD
      simp only [Polynomial.natDegree_C, zero_add] at hdeg2
      have hkM : (N - 1) * D + (N - 1) * D + 1 ≤ k := by
        have h1M : M ≤ k := Nat.le_of_not_lt hk
        have h2M : M = (N - 1) * D + (N - 1) * D + 1 := by dsimp only [M]; ring
        omega
      dsimp only [Function.comp]
      omega
  exact ⟨q, hq_ne, hq_eval⟩

private lemma curve_F_ne_zero {F : Polys ℝ 2} {u b : Polynomial ℝ}
    (hF : Parametrizes F ![toPoly1 u, toPoly1 b]) : F ≠ 0 := by
  obtain ⟨q, hq0, hqe⟩ := exists_ne_zero_aeval_pair u b
  have hdvd : F ∣ q := (hF q).1 ((aeval_toPoly1_eq_zero_iff u b q).2 hqe)
  intro hF0
  rw [hF0, zero_dvd_iff] at hdvd
  exact hq0 hdvd

private lemma radius_nonconst_of_complex_param {F : Polys ℝ 2} {u b : Polynomial ℝ}
    (hF : Parametrizes F ![toPoly1 u, toPoly1 b])
    (hC : ∃ P : Fin 3 → Polys ℂ 2,
      Parametrizes (MvPolynomial.map (algebraMap ℝ ℂ) (surfaceEquation F)) P) :
    1 ≤ u.natDegree := by
  by_contra hlt
  have hdeg0 : u.natDegree = 0 := by omega
  let c : ℝ := u.coeff 0
  have hu : u = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have hFdvd : F ∣ MvPolynomial.X (0 : Fin 2) - MvPolynomial.C c := by
    rw [← hF, aeval_toPoly1_eq_zero_iff]
    simp [hu]
  rcases hFdvd with ⟨G, hG⟩
  have hFne : F ≠ 0 := curve_F_ne_zero hF
  have hFnu : ¬ IsUnit F := parametrizes_not_isUnit hF
  have htd_lin : (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C c : Polys ℝ 2).totalDegree = 1 := by
    have hle : (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C c : Polys ℝ 2).totalDegree ≤ 1 := by
      refine le_trans (MvPolynomial.totalDegree_sub _ _) ?_
      simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
    have hge : 1 ≤ (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C c : Polys ℝ 2).totalDegree := by
      have hc1 : MvPolynomial.coeff (Finsupp.single (0 : Fin 2) 1)
          (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C c : Polys ℝ 2) = 1 := by
        have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (0 : Fin 2) 1 := by
          intro h; have := congrArg (fun f => f (0 : Fin 2)) h; simp at this
        simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne0]
      have hmem : Finsupp.single (0 : Fin 2) 1 ∈
          (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C c : Polys ℝ 2).support := by
        rw [MvPolynomial.mem_support_iff, hc1]; exact one_ne_zero
      have := MvPolynomial.le_totalDegree hmem
      simpa using this
    omega
  have hGne : G ≠ 0 := by
    intro hG0
    rw [hG0, mul_zero] at hG
    rw [hG] at htd_lin
    simp at htd_lin
  have htd_sum : 1 = F.totalDegree + G.totalDegree := by
    rw [← htd_lin, hG, MvPolynomial.totalDegree_mul_of_isDomain hFne hGne]
  have hF_td_pos : 1 ≤ F.totalDegree := by
    by_contra h0
    have hFz : F.totalDegree = 0 := by omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hFz
    have hFc0 : F.coeff 0 ≠ 0 := fun h => hFne (by rw [hFz, h, map_zero])
    exact hFnu (by rw [hFz]; exact (IsUnit.mk0 _ hFc0).map MvPolynomial.C)
  have hG_td0 : G.totalDegree = 0 := by omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hG_td0
  let lam : ℝ := (G.coeff 0)⁻¹
  have hG0ne : G.coeff 0 ≠ 0 := fun h => hGne (by rw [hG_td0, h, map_zero])
  have hlam_ne : lam ≠ 0 := inv_ne_zero hG0ne
  have hFeq : F = MvPolynomial.C lam * (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C c) := by
    rw [hG, hG_td0, mul_comm F, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hG0ne, map_one, one_mul]
  have hSeq : surfaceEquation F =
      MvPolynomial.C lam * (MvPolynomial.X (0 : Fin 3) ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.C c) := by
    simp [surfaceEquation, hFeq, map_mul, map_sub]
  rcases hC with ⟨P, hP⟩
  have hSC : MvPolynomial.map (algebraMap ℝ ℂ) (surfaceEquation F) =
      MvPolynomial.C (lam : ℂ) *
        (MvPolynomial.X (0 : Fin 3) ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.C (c : ℂ)) := by
    simp [hSeq, map_mul, map_sub, map_add, map_pow]
  have hP01 : (P 0 + MvPolynomial.C Complex.I * P 1) * (P 0 - MvPolynomial.C Complex.I * P 1) =
      MvPolynomial.C (c : ℂ) := by
    have hzero := parametrizes_eval_self hP
    rw [hSC] at hzero
    simp only [map_mul, map_sub, map_add, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Algebra.algebraMap_self, RingHom.id_apply] at hzero
    have hlamC : (MvPolynomial.C (lam : ℂ) : Polys ℂ 2) ≠ 0 := by
      simp [hlam_ne]
    have hsq : P 0 ^ 2 + P 1 ^ 2 - MvPolynomial.C (c : ℂ) = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hlamC
    have hI2 : (MvPolynomial.C Complex.I : Polys ℂ 2) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    calc (P 0 + MvPolynomial.C Complex.I * P 1) * (P 0 - MvPolynomial.C Complex.I * P 1)
        = P 0 ^ 2 - (MvPolynomial.C Complex.I) ^ 2 * P 1 ^ 2 := by ring
      _ = P 0 ^ 2 + P 1 ^ 2 := by rw [hI2]; ring
      _ = MvPolynomial.C (c : ℂ) := sub_eq_zero.mp hsq
  have hSC_td : (MvPolynomial.map (algebraMap ℝ ℂ) (surfaceEquation F)).totalDegree = 2 := by
    rw [hSC]
    have hmc : MvPolynomial.coeff (Finsupp.single (0 : Fin 3) 2)
        (MvPolynomial.C (lam : ℂ) *
          (MvPolynomial.X (0 : Fin 3) ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.C (c : ℂ))) =
        (lam : ℂ) := by
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_add,
        MvPolynomial.coeff_C]
      have h0 : MvPolynomial.coeff (Finsupp.single (0 : Fin 3) 2) (MvPolynomial.X (0 : Fin 3) ^ 2 : Polys ℂ 3) = 1 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]; simp
      have h1 : MvPolynomial.coeff (Finsupp.single (0 : Fin 3) 2) (MvPolynomial.X (1 : Fin 3) ^ 2 : Polys ℂ 3) = 0 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        have hne : Finsupp.single (1 : Fin 3) 2 ≠ Finsupp.single (0 : Fin 3) 2 := by
          intro h
          have := congrArg (fun f => f (1 : Fin 3)) h
          simp at this
        simp [hne]
      have hne0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single (0 : Fin 3) 2 := by
        intro h
        have := congrArg (fun f => f (0 : Fin 3)) h
        simp at this
      simp [h0, h1, hne0]
    have hge : 2 ≤ (MvPolynomial.C (lam : ℂ) *
        (MvPolynomial.X (0 : Fin 3) ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.C (c : ℂ))).totalDegree := by
      have hmem : Finsupp.single (0 : Fin 3) 2 ∈
          (MvPolynomial.C (lam : ℂ) *
            (MvPolynomial.X (0 : Fin 3) ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.C (c : ℂ))).support := by
        rw [MvPolynomial.mem_support_iff, hmc]; exact_mod_cast hlam_ne
      simpa using MvPolynomial.le_totalDegree hmem
    have hle : (MvPolynomial.C (lam : ℂ) *
        (MvPolynomial.X (0 : Fin 3) ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.C (c : ℂ))).totalDegree ≤ 2 := by
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ (by simp))
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · exact le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [MvPolynomial.totalDegree_X])
      · exact le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [MvPolynomial.totalDegree_X])
    omega
  have hno_lin : ∀ (a₀ a₁ c₀ : ℂ), a₀ ≠ 0 →
      ¬ (MvPolynomial.map (algebraMap ℝ ℂ) (surfaceEquation F) ∣
        MvPolynomial.C a₀ * MvPolynomial.X (0 : Fin 3) +
        MvPolynomial.C a₁ * MvPolynomial.X 1 + MvPolynomial.C c₀) := by
    intro a₀ a₁ c₀ ha₀ hdvd
    let L : Polys ℂ 3 := MvPolynomial.C a₀ * MvPolynomial.X (0 : Fin 3) +
      MvPolynomial.C a₁ * MvPolynomial.X 1 + MvPolynomial.C c₀
    have hLne : L ≠ 0 := by
      intro h0
      have hc := congrArg (MvPolynomial.coeff (Finsupp.single (0 : Fin 3) 1)) h0
      have hne0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single (0 : Fin 3) 1 := by
        intro h; have := congrArg (fun f => f (0 : Fin 3)) h; simp at this
      have hne1 : Finsupp.single (1 : Fin 3) 1 ≠ Finsupp.single (0 : Fin 3) 1 := by
        intro h; have := congrArg (fun f => f (1 : Fin 3)) h; simp at this
      simp [L, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne0, hne1] at hc
      exact ha₀ hc
    have hLtd : L.totalDegree ≤ 1 := by
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (by simp))
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [MvPolynomial.totalDegree_X])
      · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [MvPolynomial.totalDegree_X])
    have hle : (MvPolynomial.map (algebraMap ℝ ℂ) (surfaceEquation F)).totalDegree ≤ L.totalDegree :=
      MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdvd hLne
    rw [hSC_td] at hle
    omega
  by_cases hc : c = 0
  · rw [hc, Complex.ofReal_zero, map_zero, mul_eq_zero] at hP01
    rcases hP01 with h1 | h2
    · apply hno_lin 1 Complex.I 0 one_ne_zero
      rw [← hP]
      simpa using h1
    · apply hno_lin 1 (-Complex.I) 0 one_ne_zero
      rw [← hP]
      simpa [sub_eq_add_neg] using h2
  · have huc : IsUnit (MvPolynomial.C (c : ℂ) : Polys ℂ 2) :=
      (IsUnit.mk0 (c : ℂ) (by exact_mod_cast hc)).map MvPolynomial.C
    have hu1 : IsUnit (P 0 + MvPolynomial.C Complex.I * P 1) :=
      isUnit_of_mul_isUnit_left (hP01.symm ▸ huc)
    have hu2 : IsUnit (P 0 - MvPolynomial.C Complex.I * P 1) :=
      isUnit_of_mul_isUnit_right (hP01.symm ▸ huc)
    obtain ⟨z₁, _, hz₁⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hu1
    obtain ⟨z₂, _, hz₂⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hu2
    have hP0 : P 0 = MvPolynomial.C ((z₁ + z₂) / 2) := by
      have hsum : (2 : Polys ℂ 2) * P 0 = MvPolynomial.C (z₁ + z₂) := by
        rw [map_add, ← hz₁, ← hz₂]; ring
      calc P 0 = MvPolynomial.C (1 / 2 : ℂ) * ((2 : Polys ℂ 2) * P 0) := by
            rw [← mul_assoc, ← map_ofNat MvPolynomial.C 2, ← map_mul]; norm_num
        _ = MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.C (z₁ + z₂) := by rw [hsum]
        _ = MvPolynomial.C ((z₁ + z₂) / 2) := by rw [← map_mul]; congr 1; ring
    apply hno_lin 1 0 (-((z₁ + z₂) / 2)) one_ne_zero
    rw [← hP]
    simp [hP0]

/-! ### Section 3: Real univariate polynomials (roots, sign changes, sums of two squares) -/

private lemma exists_quadratic_dvd_of_no_real_roots (q : Polynomial ℝ)
    (hdeg : 1 ≤ q.natDegree) (hno : ∀ x : ℝ, q.eval x ≠ 0) :
    ∃ α β : ℝ, β ≠ 0 ∧ ((Polynomial.X - Polynomial.C α) ^ 2 + Polynomial.C (β ^ 2)) ∣ q := by
  let qC : Polynomial ℂ := q.map (algebraMap ℝ ℂ)
  have hdegC : 0 < qC.degree := by
    rw [Polynomial.degree_map_eq_of_injective Complex.ofReal_injective]
    exact Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
  obtain ⟨z, hz⟩ := Complex.exists_root hdegC
  let α : ℝ := z.re
  let β : ℝ := z.im
  have hβ : β ≠ 0 := by
    intro h0
    have hzR : z = algebraMap ℝ ℂ α := Complex.ext rfl (by simp [β, h0])
    rw [Polynomial.IsRoot, hzR, Polynomial.eval_map, Polynomial.eval₂_at_apply] at hz
    have : q.eval α = 0 := Complex.ofReal_injective (by simpa using hz)
    exact hno α this
  let m : Polynomial ℝ := (Polynomial.X - Polynomial.C α) ^ 2 + Polynomial.C (β ^ 2)
  have hm_monic : m.Monic := by
    have h1 : ((Polynomial.X - Polynomial.C α) ^ 2 : Polynomial ℝ).Monic :=
      (Polynomial.monic_X_sub_C α).pow 2
    have hdeg1 : ((Polynomial.X - Polynomial.C α) ^ 2 : Polynomial ℝ).natDegree = 2 := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
    have hlt : (Polynomial.C (β ^ 2) : Polynomial ℝ).degree <
        ((Polynomial.X - Polynomial.C α) ^ 2 : Polynomial ℝ).degree := by
      rw [Polynomial.degree_eq_natDegree h1.ne_zero, hdeg1]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
    exact h1.add_of_left hlt
  have hm_deg : m.natDegree = 2 := by
    have h1 : ((Polynomial.X - Polynomial.C α) ^ 2 : Polynomial ℝ).Monic :=
      (Polynomial.monic_X_sub_C α).pow 2
    have hdeg1 : ((Polynomial.X - Polynomial.C α) ^ 2 : Polynomial ℝ).natDegree = 2 := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hdeg1
    · rw [Polynomial.natDegree_C, hdeg1]; norm_num
  have hm_ne1 : m ≠ 1 := by
    intro h1
    have := congrArg Polynomial.natDegree h1
    rw [hm_deg, Polynomial.natDegree_one] at this
    omega
  let r : Polynomial ℝ := q %ₘ m
  have hdiv : r + m * (q /ₘ m) = q := Polynomial.modByMonic_add_div q m
  have hr_deg : r.natDegree < 2 := by
    rw [← hm_deg]
    exact Polynomial.natDegree_modByMonic_lt q hm_monic hm_ne1
  have hr_eq : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < n + 2)]
  have hm_z : Polynomial.eval z (m.map (algebraMap ℝ ℂ)) = 0 := by
    simp only [m, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    apply Complex.ext
    · simp [α, β, sq]
    · simp [α, β, sq]
  have hr_z : Polynomial.eval z (r.map (algebraMap ℝ ℂ)) = 0 := by
    have hq_z : Polynomial.eval z (q.map (algebraMap ℝ ℂ)) = 0 := hz
    rw [← hdiv, Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
      Polynomial.eval_mul, hm_z, zero_mul, add_zero] at hq_z
    exact hq_z
  rw [hr_eq] at hr_z
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hr_z
  have him : r.coeff 1 * β = 0 := by
    have := congrArg Complex.im hr_z
    simpa [β] using this
  have hr1 : r.coeff 1 = 0 := (mul_eq_zero.mp him).resolve_right hβ
  have hre : r.coeff 0 + r.coeff 1 * α = 0 := by
    have := congrArg Complex.re hr_z
    simpa [α] using this
  have hr0 : r.coeff 0 = 0 := by rw [hr1, zero_mul, add_zero] at hre; exact hre
  have hr_zero : r = 0 := by rw [hr_eq, hr0, hr1]; simp
  refine ⟨α, β, hβ, q /ₘ m, ?_⟩
  conv_lhs => rw [← hdiv, hr_zero, zero_add]

private lemma exists_sq_add_sq_of_pos (q : Polynomial ℝ) (hpos : ∀ x : ℝ, 0 < q.eval x) :
    ∃ u v : Polynomial ℝ, q = u ^ 2 + v ^ 2 := by
  induction hn : q.natDegree using Nat.strong_induction_on generalizing q with
  | h d ih =>
    by_cases hd : d = 0
    · subst hd
      have hq : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hn
      have hc : 0 < q.coeff 0 := by
        have := hpos 0
        rw [hq, Polynomial.eval_C] at this
        exact this
      refine ⟨Polynomial.C (Real.sqrt (q.coeff 0)), 0, ?_⟩
      conv_lhs => rw [hq]
      rw [zero_pow two_ne_zero, add_zero, ← map_pow, Real.sq_sqrt hc.le]
    · have hno : ∀ x : ℝ, q.eval x ≠ 0 := fun x => (hpos x).ne'
      obtain ⟨α, β, hβ, q₁, hq₁⟩ :=
        exists_quadratic_dvd_of_no_real_roots q (by omega) hno
      have hpos₁ : ∀ x : ℝ, 0 < q₁.eval x := by
        intro x
        have hqx := hpos x
        rw [hq₁, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C] at hqx
        have hmpos : 0 < (x - α) ^ 2 + β ^ 2 := by positivity
        exact pos_of_mul_pos_right hqx hmpos.le
      have hq₁_ne : q₁ ≠ 0 := fun h => by have := hpos₁ 0; simp [h] at this
      have hm_ne : ((Polynomial.X - Polynomial.C α) ^ 2 + Polynomial.C (β ^ 2) : Polynomial ℝ) ≠ 0 := by
        intro h
        have := congrArg (Polynomial.eval 0) h
        simp at this
        nlinarith [sq_pos_of_ne_zero hβ]
      have hm_deg : ((Polynomial.X - Polynomial.C α) ^ 2 + Polynomial.C (β ^ 2) : Polynomial ℝ).natDegree = 2 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
        · rw [Polynomial.natDegree_C, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]; norm_num
      have hdeg₁ : q₁.natDegree < d := by
        have := congrArg Polynomial.natDegree hq₁
        rw [Polynomial.natDegree_mul hm_ne hq₁_ne, hm_deg, hn] at this
        omega
      obtain ⟨u₁, v₁, huv₁⟩ := ih q₁.natDegree hdeg₁ q₁ hpos₁ rfl
      refine ⟨(Polynomial.X - Polynomial.C α) * u₁ - Polynomial.C β * v₁,
        (Polynomial.X - Polynomial.C α) * v₁ + Polynomial.C β * u₁, ?_⟩
      rw [hq₁, huv₁, map_pow]
      ring

private lemma sign_constant_of_no_real_roots (q : Polynomial ℝ) (hno : ∀ x : ℝ, q.eval x ≠ 0) :
    (∀ x : ℝ, 0 < q.eval x) ∨ (∀ x : ℝ, q.eval x < 0) := by
  rcases lt_or_gt_of_ne (hno 0) with hneg | hpos
  · right
    intro x
    by_contra h
    push_neg at h
    have hxpos : 0 < q.eval x := lt_of_le_of_ne h (hno x).symm
    rcases le_total 0 x with h0x | hx0
    · have hmem : (0 : ℝ) ∈ Set.Icc (q.eval 0) (q.eval x) := ⟨hneg.le, hxpos.le⟩
      obtain ⟨c, _, hc⟩ := intermediate_value_Icc h0x q.continuous.continuousOn hmem
      exact hno c hc
    · have hmem : (0 : ℝ) ∈ Set.Icc (q.eval 0) (q.eval x) := ⟨hneg.le, hxpos.le⟩
      obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hx0 q.continuous.continuousOn hmem
      exact hno c hc
  · left
    intro x
    by_contra h
    push_neg at h
    have hxneg : q.eval x < 0 := lt_of_le_of_ne h (hno x)
    rcases le_total 0 x with h0x | hx0
    · have hmem : (0 : ℝ) ∈ Set.Icc (q.eval x) (q.eval 0) := ⟨hxneg.le, hpos.le⟩
      obtain ⟨c, _, hc⟩ := intermediate_value_Icc' h0x q.continuous.continuousOn hmem
      exact hno c hc
    · have hmem : (0 : ℝ) ∈ Set.Icc (q.eval x) (q.eval 0) := ⟨hxneg.le, hpos.le⟩
      obtain ⟨c, _, hc⟩ := intermediate_value_Icc hx0 q.continuous.continuousOn hmem
      exact hno c hc

private lemma exists_mem_Ioo_eval_ne_zero (f : Polynomial ℝ) (hf : f ≠ 0) {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Set.Ioo a b, f.eval x ≠ 0 := by
  have hinf : (Set.Ioo a b).Infinite := Set.Ioo_infinite hab
  have hfin : (f.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
  obtain ⟨x, hxI, hxR⟩ := (hinf.diff hfin).nonempty
  refine ⟨x, hxI, ?_⟩
  intro h0
  apply hxR
  simp [Polynomial.mem_roots hf, Polynomial.IsRoot, h0]

private lemma polynomial_aeval_ne_zero_of_nonconst {m : ℕ} (f : Polynomial ℝ) (hf : f ≠ 0)
    {T : Polys ℝ m} (a b : Fin m → ℝ) (hab : MvPolynomial.eval a T ≠ MvPolynomial.eval b T) :
    Polynomial.aeval T f ≠ 0 := by
  intro h0
  let γ : ℝ → ℝ := fun s => MvPolynomial.eval (fun i => (1 - s) * a i + s * b i) T
  have hcont : Continuous γ := by
    refine T.continuous_eval.comp (continuous_pi fun i => ?_)
    fun_prop
  have hγ0 : γ 0 = MvPolynomial.eval a T := by simp [γ]
  have hγ1 : γ 1 = MvPolynomial.eval b T := by simp [γ]
  have hfeval : ∀ s : ℝ, f.eval (γ s) = 0 := by
    intro s
    have := congrArg (MvPolynomial.eval (fun i => (1 - s) * a i + s * b i)) h0
    simpa [γ, eval_poly_aeval] using this
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · obtain ⟨y, hyI, hyne⟩ := exists_mem_Ioo_eval_ne_zero f hf hlt
    have hmem : y ∈ Set.Icc (γ 0) (γ 1) := by rw [hγ0, hγ1]; exact ⟨hyI.1.le, hyI.2.le⟩
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hcont.continuousOn hmem
    exact hyne (hs ▸ hfeval s)
  · obtain ⟨y, hyI, hyne⟩ := exists_mem_Ioo_eval_ne_zero f hf hgt
    have hmem : y ∈ Set.Icc (γ 1) (γ 0) := by rw [hγ0, hγ1]; exact ⟨hyI.1.le, hyI.2.le⟩
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcont.continuousOn hmem
    exact hyne (hs ▸ hfeval s)

private lemma squarefree_sign_change {p : Polynomial ℝ} (hp : Squarefree p)
    {r : ℝ} (hr : p.eval r = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧
      (((∀ t ∈ Set.Ioo r (r + δ), 0 < p.eval t) ∧ (∀ t ∈ Set.Ioo (r - δ) r, p.eval t < 0)) ∨
       ((∀ t ∈ Set.Ioo r (r + δ), p.eval t < 0) ∧ (∀ t ∈ Set.Ioo (r - δ) r, 0 < p.eval t))) := by
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  have hqr : q.eval r ≠ 0 := by
    intro h0
    obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr h0
    have hdvd2 : (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C r) ∣ p := by
      refine ⟨q₁, ?_⟩
      rw [hq, hq₁, mul_assoc]
    have hu := hp (Polynomial.X - Polynomial.C r) hdvd2
    have hdeg := poly_natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_X_sub_C] at hdeg
    omega
  rcases lt_or_gt_of_ne hqr with hneg | hpos
  · have hopen : ∀ᶠ t in nhds r, q.eval t < 0 :=
      (q.continuous.continuousAt.eventually (Iio_mem_nhds hneg))
    obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hopen
    let δ := min (δ₀ / 2) (ε / 2)
    have hδpos : 0 < δ := lt_min (half_pos hδ₀pos) (half_pos hε)
    have hδlt : δ < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
    refine ⟨δ, hδpos, hδlt, Or.inr ⟨?_, ?_⟩⟩
    · intro t ht
      have hqt : q.eval t < 0 := hδ₀ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, min_le_left (δ₀ / 2) (ε / 2)])
      rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact mul_neg_of_pos_of_neg (by linarith [ht.1]) hqt
    · intro t ht
      have hqt : q.eval t < 0 := hδ₀ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, min_le_left (δ₀ / 2) (ε / 2)])
      rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact mul_pos_of_neg_of_neg (by linarith [ht.2]) hqt
  · have hopen : ∀ᶠ t in nhds r, 0 < q.eval t :=
      (q.continuous.continuousAt.eventually (Ioi_mem_nhds hpos))
    obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hopen
    let δ := min (δ₀ / 2) (ε / 2)
    have hδpos : 0 < δ := lt_min (half_pos hδ₀pos) (half_pos hε)
    have hδlt : δ < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
    refine ⟨δ, hδpos, hδlt, Or.inl ⟨?_, ?_⟩⟩
    · intro t ht
      have hqt : 0 < q.eval t := hδ₀ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, min_le_left (δ₀ / 2) (ε / 2)])
      rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact mul_pos (by linarith [ht.1]) hqt
    · intro t ht
      have hqt : 0 < q.eval t := hδ₀ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, min_le_left (δ₀ / 2) (ε / 2)])
      rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact mul_neg_of_neg_of_pos (by linarith [ht.2]) hqt

/-! ### Section 4: Partial derivatives, variable elimination, and the Jacobian criterion -/

private lemma pderiv_aeval_chain {m n : ℕ} (P : Fin n → Polys ℝ m) (f : Polys ℝ n) (k : Fin m) :
    MvPolynomial.pderiv k (MvPolynomial.aeval P f) =
      ∑ j : Fin n, MvPolynomial.aeval P (MvPolynomial.pderiv j f) * MvPolynomial.pderiv k (P j) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [MvPolynomial.pderiv_C]
  | add f₁ f₂ h₁ h₂ =>
    simp only [map_add, h₁, h₂, add_mul, Finset.sum_add_distrib]
  | mul_X f₁ i h₁ =>
    rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_mul, h₁, Finset.sum_mul]
    have hsum : (∑ j : Fin n, MvPolynomial.aeval P (MvPolynomial.pderiv j (f₁ * MvPolynomial.X i)) *
        MvPolynomial.pderiv k (P j)) =
        (∑ j : Fin n, MvPolynomial.aeval P (MvPolynomial.pderiv j f₁) * P i * MvPolynomial.pderiv k (P j)) +
        MvPolynomial.aeval P f₁ * MvPolynomial.pderiv k (P i) := by
      have hterm : ∀ j : Fin n,
          MvPolynomial.aeval P (MvPolynomial.pderiv j (f₁ * MvPolynomial.X i)) * MvPolynomial.pderiv k (P j) =
          MvPolynomial.aeval P (MvPolynomial.pderiv j f₁) * P i * MvPolynomial.pderiv k (P j) +
          (if i = j then MvPolynomial.aeval P f₁ * MvPolynomial.pderiv k (P j) else 0) := by
        intro j
        rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.aeval_X, add_mul]
        by_cases hij : i = j
        · subst hij
          rw [MvPolynomial.pderiv_X_self, map_one, mul_one, if_pos rfl]
        · rw [MvPolynomial.pderiv_X_of_ne hij, map_zero, mul_zero, zero_mul, if_neg hij]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hsum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring

private lemma pderiv_comm {n : ℕ} (i j : Fin n) (f : Polys ℝ n) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j f) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i f) := by
  by_cases hij : i = j
  · subst hij; rfl
  · ext m
    simp only [MvPolynomial.coeff_pderiv, Finsupp.add_apply, Finsupp.single_eq_of_ne hij,
      Finsupp.single_eq_of_ne (Ne.symm hij), add_zero]
    rw [add_right_comm m (Finsupp.single i 1) (Finsupp.single j 1), mul_right_comm]

private lemma exists_pderiv_ne_zero {n : ℕ} {f : Polys ℝ n} (htd : 1 ≤ f.totalDegree) :
    ∃ i : Fin n, MvPolynomial.pderiv i f ≠ 0 := by
  by_contra hall
  push_neg at hall
  have hdeg0 : f.totalDegree = 0 := by
    change MvPolynomial.totalDegree f = ⊥
    rw [MvPolynomial.totalDegree, Finset.sup_eq_bot_iff]
    intro d hd
    have hcoeff : MvPolynomial.coeff d f ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hd0 : ∀ i : Fin n, d i = 0 := by
      intro i
      by_contra hdi
      have hpos : 0 < d i := Nat.pos_of_ne_zero hdi
      let m : Fin n →₀ ℕ := d - Finsupp.single i 1
      have hms : m + Finsupp.single i 1 = d := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [m]; omega
        · simp [m, hj]
      have h0 := congrArg (MvPolynomial.coeff m) (hall i)
      rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero, hms] at h0
      have hcast : ((m i : ℝ) + 1) ≠ 0 := by positivity
      exact hcoeff ((mul_eq_zero.mp h0).resolve_right hcast)
    show d.sum (fun _ e => e) = 0
    simp [Finsupp.sum, hd0]
  omega

private lemma totalDegree_pderiv_lt {n : ℕ} {f : Polys ℝ n} (i : Fin n)
    (htd : 1 ≤ f.totalDegree) : (MvPolynomial.pderiv i f).totalDegree < f.totalDegree := by
  rw [MvPolynomial.totalDegree]
  rw [Finset.sup_lt_iff (Nat.pos_of_ne_zero (by omega))]
  intro m hm
  have hc : MvPolynomial.coeff m (MvPolynomial.pderiv i f) ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hc
  have hm1 : m + Finsupp.single i 1 ∈ f.support := by
    rw [MvPolynomial.mem_support_iff]
    exact left_ne_zero_of_mul hc
  have hle : (m + Finsupp.single i 1).sum (fun _ e => e) ≤ f.totalDegree :=
    MvPolynomial.le_totalDegree hm1
  have hsum : (m + Finsupp.single i 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  omega

/-- Variable elimination: given an irreducible `h` depending on variable `v` (`pderiv v h ≠ 0`)
and a polynomial `q` not divisible by `h`, there exist `A, B` and nonzero `r` independent of `v`
such that `A * h + B * q = r`. -/
private lemma eliminate_var {n : ℕ} (v : Fin (n + 1)) {h q : Polys ℝ (n + 1)}
    (hh_irr : Irreducible h) (hh_dep : MvPolynomial.pderiv v h ≠ 0) (hn : ¬ h ∣ q) :
    ∃ (A B : Polys ℝ (n + 1)) (r : Polys ℝ n),
      r ≠ 0 ∧ A * h + B * q =
        (MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin (n + 1)) v)).symm
          ((MvPolynomial.finSuccEquiv ℝ n).symm (Polynomial.C r)) := by
  let σ := Equiv.swap (0 : Fin (n + 1)) v
  let e : Polys ℝ (n + 1) ≃ₐ[ℝ] Polynomial (Polys ℝ n) :=
    (MvPolynomial.renameEquiv ℝ σ).trans (MvPolynomial.finSuccEquiv ℝ n)
  let R := Polys ℝ n
  let h₁ : Polynomial R := e h
  let q₁ : Polynomial R := e q
  have hh₁_irr : Irreducible h₁ := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hh_irr
  have hndvd : ¬ h₁ ∣ q₁ := by
    rintro ⟨w, hw⟩
    exact hn ⟨e.symm w, e.injective (by rw [map_mul, AlgEquiv.apply_symm_apply]; exact hw)⟩
  -- `h₁` has degree ≥ 1 because `pderiv v h ≠ 0`
  have hh₁_deg : 1 ≤ h₁.natDegree := by
    by_contra h0
    have hdz : h₁.natDegree = 0 := by omega
    have hC : h₁ = Polynomial.C (h₁.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdz
    have hpre : MvPolynomial.rename σ h =
        (MvPolynomial.finSuccEquiv ℝ n).symm (Polynomial.C (h₁.coeff 0)) := by
      have : MvPolynomial.finSuccEquiv ℝ n (MvPolynomial.rename σ h) = Polynomial.C (h₁.coeff 0) := by
        simpa [e, h₁] using hC
      exact (MvPolynomial.finSuccEquiv ℝ n).injective (by simpa using this)
    have hpd0 : MvPolynomial.pderiv (0 : Fin (n + 1)) (MvPolynomial.rename σ h) = 0 := by
      rw [hpre]
      generalize h₁.coeff 0 = g
      induction g using MvPolynomial.induction_on with
      | C a =>
        have hCa : (MvPolynomial.finSuccEquiv ℝ n).symm (Polynomial.C (MvPolynomial.C a)) = MvPolynomial.C a := by
          simpa [RingHom.comp_apply] using
            RingHom.congr_fun (MvPolynomial.finSuccEquiv_comp_C_eq_C (R := ℝ) n) a
        rw [hCa, MvPolynomial.pderiv_C]
      | add g₁ g₂ hg₁ hg₂ => simp [map_add, hg₁, hg₂]
      | mul_X g₁ j hg₁ =>
        have hX : (MvPolynomial.finSuccEquiv ℝ n).symm (Polynomial.C (MvPolynomial.X j)) =
            MvPolynomial.X j.succ := by
          apply (MvPolynomial.finSuccEquiv ℝ n).injective
          simp [MvPolynomial.finSuccEquiv_X_succ]
        rw [map_mul, map_mul, hX, MvPolynomial.pderiv_mul, hg₁, zero_mul, zero_add,
          MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero j), mul_zero]
    have hpdv : MvPolynomial.pderiv (σ v) (MvPolynomial.rename σ h) =
        MvPolynomial.rename σ (MvPolynomial.pderiv v h) :=
      MvPolynomial.pderiv_rename σ.injective v h
    have hσv : σ v = 0 := Equiv.swap_apply_right 0 v
    rw [hσv, hpd0] at hpdv
    exact hh_dep (MvPolynomial.rename_injective σ σ.injective (by simpa using hpdv.symm))
  -- `h₁` is primitive because it is irreducible of degree ≥ 1
  have hh₁_prim : h₁.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    rcases hr with ⟨g, hg⟩
    rcases hh₁_irr.isUnit_or_isUnit hg with huC | hug
    · exact Polynomial.isUnit_C.mp huC
    · exfalso
      have hdeg := congrArg Polynomial.natDegree hg
      have hr0 : r ≠ 0 := fun h => hh₁_irr.ne_zero (by rw [hg, h, map_zero, zero_mul])
      have hg0 : g ≠ 0 := hug.ne_zero
      rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hr0) hg0,
        Polynomial.natDegree_C, zero_add, poly_natDegree_eq_zero_of_isUnit hug] at hdeg
      omega
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  let : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  let : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  have hh₁K_irr : Irreducible (h₁.map ι) :=
    (hh₁_prim.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hh₁_irr
  have hh₁K_ndvd : ¬ h₁.map ι ∣ q₁.map ι := by
    rintro ⟨g, hg⟩
    obtain ⟨c, hc0, hcg⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) g
    let g' : Polynomial R := IsLocalization.integerNormalization (nonZeroDivisors R) g
    have hc_ne : c ≠ 0 := nonZeroDivisors.ne_zero hc0
    have heq : Polynomial.C c * q₁ = h₁ * g' := by
      apply Polynomial.map_injective ι (IsFractionRing.injective R K)
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hg]
      have hcg' : g'.map ι = Polynomial.C (ι c) * g := by
        simpa [g', Algebra.smul_def, Polynomial.algebraMap_eq] using hcg
      rw [hcg']
      ring
    have hh₁_prime : Prime h₁ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hh₁_irr
    have hdvd_mul : h₁ ∣ Polynomial.C c * q₁ := ⟨g', heq⟩
    rcases hh₁_prime.dvd_or_dvd hdvd_mul with hC_dvd | hq_dvd
    · rcases hC_dvd with ⟨w, hw⟩
      have hw0 : w ≠ 0 := fun h => by
        rw [h, mul_zero] at hw
        exact Polynomial.C_ne_zero.mpr hc_ne hw
      have hdeg := congrArg Polynomial.natDegree hw
      rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hh₁_irr.ne_zero hw0] at hdeg
      omega
    · exact hndvd hq_dvd
  have hcop : IsCoprime (h₁.map ι) (q₁.map ι) :=
    (hh₁K_irr.isCoprime_or_dvd (q₁.map ι)).resolve_right hh₁K_ndvd
  rcases hcop with ⟨A₀, B₀, hAB₀⟩
  obtain ⟨cA, hcA0, hA_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) A₀
  obtain ⟨cB, hcB0, hB_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) B₀
  let A' : Polynomial R := IsLocalization.integerNormalization (nonZeroDivisors R) A₀
  let B' : Polynomial R := IsLocalization.integerNormalization (nonZeroDivisors R) B₀
  have hcA_ne : cA ≠ 0 := nonZeroDivisors.ne_zero hcA0
  have hcB_ne : cB ≠ 0 := nonZeroDivisors.ne_zero hcB0
  have hbez : Polynomial.C cB * A' * h₁ + Polynomial.C cA * B' * q₁ = Polynomial.C (cA * cB) := by
    apply Polynomial.map_injective ι (IsFractionRing.injective R K)
    have hA' : A'.map ι = Polynomial.C (ι cA) * A₀ := by
      simpa [A', Algebra.smul_def, Polynomial.algebraMap_eq] using hA_eq
    have hB' : B'.map ι = Polynomial.C (ι cB) * B₀ := by
      simpa [B', Algebra.smul_def, Polynomial.algebraMap_eq] using hB_eq
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hA', hB', map_mul]
    calc Polynomial.C (ι cB) * (Polynomial.C (ι cA) * A₀) * h₁.map ι +
          Polynomial.C (ι cA) * (Polynomial.C (ι cB) * B₀) * q₁.map ι
        = Polynomial.C (ι cA) * Polynomial.C (ι cB) * (A₀ * h₁.map ι + B₀ * q₁.map ι) := by ring
      _ = Polynomial.C (ι cA) * Polynomial.C (ι cB) * 1 := by rw [hAB₀]
      _ = Polynomial.C (ι cA) * Polynomial.C (ι cB) := by rw [mul_one]
  refine ⟨e.symm (Polynomial.C cB * A'), e.symm (Polynomial.C cA * B'), cA * cB,
    mul_ne_zero hcA_ne hcB_ne, ?_⟩
  have h1 := congrArg e.symm hbez
  simp only [h₁, q₁, map_add, map_mul, AlgEquiv.symm_apply_apply] at h1
  simpa [e, AlgEquiv.symm_trans_apply, σ, Equiv.symm_swap] using h1

private lemma pderiv_finSucc_C_zero {n : ℕ} (v : Fin (n + 1)) (r : Polys ℝ n) :
    MvPolynomial.pderiv v
      ((MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin (n + 1)) v)).symm
        ((MvPolynomial.finSuccEquiv ℝ n).symm (Polynomial.C r))) = 0 := by
  let σ := Equiv.swap (0 : Fin (n + 1)) v
  have h0 : MvPolynomial.pderiv (0 : Fin (n + 1))
      ((MvPolynomial.finSuccEquiv ℝ n).symm (Polynomial.C r)) = 0 := by
    induction r using MvPolynomial.induction_on with
    | C a =>
      have hCa : (MvPolynomial.finSuccEquiv ℝ n).symm (Polynomial.C (MvPolynomial.C a)) = MvPolynomial.C a := by
        simpa [RingHom.comp_apply] using
          RingHom.congr_fun (MvPolynomial.finSuccEquiv_comp_C_eq_C (R := ℝ) n) a
      rw [hCa, MvPolynomial.pderiv_C]
    | add r₁ r₂ hr₁ hr₂ => simp [map_add, hr₁, hr₂]
    | mul_X r₁ j hr₁ =>
      have hX : (MvPolynomial.finSuccEquiv ℝ n).symm (Polynomial.C (MvPolynomial.X j)) =
          MvPolynomial.X j.succ := by
        apply (MvPolynomial.finSuccEquiv ℝ n).injective
        simp [MvPolynomial.finSuccEquiv_X_succ]
      rw [map_mul, map_mul, hX, MvPolynomial.pderiv_mul, hr₁, zero_mul, zero_add,
        MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero j), mul_zero]
  have hsymm : (MvPolynomial.renameEquiv ℝ σ).symm = MvPolynomial.renameEquiv ℝ σ := by
    ext x
    simp [σ]
  rw [hsymm]
  have hren := MvPolynomial.pderiv_rename σ.injective (0 : Fin (n + 1))
    ((MvPolynomial.finSuccEquiv ℝ n).symm (Polynomial.C r))
  have hσ0 : σ 0 = v := Equiv.swap_apply_left 0 v
  rw [hσ0, h0, map_zero] at hren
  exact hren

private lemma two_orthogonal_implies_false {P : Fin 3 → Polys ℝ 2}
    (hinv : ∀ i : Fin 2, ∃ num den : Polys ℝ 3,
      MvPolynomial.aeval P den ≠ 0 ∧
      MvPolynomial.aeval P num = MvPolynomial.X i * MvPolynomial.aeval P den)
    (v₁ v₂ : Fin 3 → Polys ℝ 2)
    (hv₁ : ∀ k : Fin 2, ∑ j : Fin 3, v₁ j * MvPolynomial.pderiv k (P j) = 0)
    (hv₂ : ∀ k : Fin 2, ∑ j : Fin 3, v₂ j * MvPolynomial.pderiv k (P j) = 0)
    (v j₀ : Fin 3) (hnev : v ≠ j₀) (h1v : v₁ v ≠ 0) (h2v : v₂ v = 0) (h2j : v₂ j₀ ≠ 0) :
    False := by
  obtain ⟨N₀, D₀, hD₀, hND₀⟩ := hinv 0
  obtain ⟨N₁, D₁, hD₁, hND₁⟩ := hinv 1
  let α : Fin 3 → Polys ℝ 2 := fun j =>
    MvPolynomial.aeval P (MvPolynomial.pderiv j N₀) -
      MvPolynomial.X (0 : Fin 2) * MvPolynomial.aeval P (MvPolynomial.pderiv j D₀)
  let β : Fin 3 → Polys ℝ 2 := fun j =>
    MvPolynomial.aeval P (MvPolynomial.pderiv j N₁) -
      MvPolynomial.X (1 : Fin 2) * MvPolynomial.aeval P (MvPolynomial.pderiv j D₁)
  have hα : ∀ k : Fin 2,
      ∑ j : Fin 3, α j * MvPolynomial.pderiv k (P j) =
        if k = 0 then MvPolynomial.aeval P D₀ else 0 := by
    intro k
    have hpd := congrArg (MvPolynomial.pderiv k) hND₀
    rw [pderiv_aeval_chain, MvPolynomial.pderiv_mul, pderiv_aeval_chain,
      MvPolynomial.pderiv_X, Pi.single_apply] at hpd
    have hsub : ∑ j : Fin 3, α j * MvPolynomial.pderiv k (P j) =
        (∑ j : Fin 3, MvPolynomial.aeval P (MvPolynomial.pderiv j N₀) * MvPolynomial.pderiv k (P j)) -
        MvPolynomial.X (0 : Fin 2) *
          (∑ j : Fin 3, MvPolynomial.aeval P (MvPolynomial.pderiv j D₀) * MvPolynomial.pderiv k (P j)) := by
      simp only [α, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    rw [hsub, hpd]
    fin_cases k <;> simp
  have hβ : ∀ k : Fin 2,
      ∑ j : Fin 3, β j * MvPolynomial.pderiv k (P j) =
        if k = 1 then MvPolynomial.aeval P D₁ else 0 := by
    intro k
    have hpd := congrArg (MvPolynomial.pderiv k) hND₁
    rw [pderiv_aeval_chain, MvPolynomial.pderiv_mul, pderiv_aeval_chain,
      MvPolynomial.pderiv_X, Pi.single_apply] at hpd
    have hsub : ∑ j : Fin 3, β j * MvPolynomial.pderiv k (P j) =
        (∑ j : Fin 3, MvPolynomial.aeval P (MvPolynomial.pderiv j N₁) * MvPolynomial.pderiv k (P j)) -
        MvPolynomial.X (1 : Fin 2) *
          (∑ j : Fin 3, MvPolynomial.aeval P (MvPolynomial.pderiv j D₁) * MvPolynomial.pderiv k (P j)) := by
      simp only [β, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    rw [hsub, hpd]
    fin_cases k <;> simp
  -- Find the third index `k₀ : Fin 3` distinct from `v` and `j₀`
  have ⟨k₀, hsum3⟩ : ∃ k₀ : Fin 3, ∀ f : Fin 3 → Polys ℝ 2,
      ∑ j : Fin 3, f j = f v + f j₀ + f k₀ := by
    match v, j₀ with
    | 0, 0 => exact absurd rfl hnev
    | 0, 1 => exact ⟨2, fun f => by rw [Fin.sum_univ_three]⟩
    | 0, 2 => exact ⟨1, fun f => by rw [Fin.sum_univ_three]; ring⟩
    | 1, 0 => exact ⟨2, fun f => by rw [Fin.sum_univ_three]; ring⟩
    | 1, 1 => exact absurd rfl hnev
    | 1, 2 => exact ⟨0, fun f => by rw [Fin.sum_univ_three]; ring⟩
    | 2, 0 => exact ⟨1, fun f => by rw [Fin.sum_univ_three]; ring⟩
    | 2, 1 => exact ⟨0, fun f => by rw [Fin.sum_univ_three]; ring⟩
    | 2, 2 => exact absurd rfl hnev
  let W : Polys ℝ 2 := v₁ v * v₂ j₀
  have hW : W ≠ 0 := mul_ne_zero h1v h2j
  let Cx : Polys ℝ 2 := v₁ j₀ * v₂ k₀ - v₁ k₀ * v₂ j₀
  let Cy : Polys ℝ 2 := -(v₁ v * v₂ k₀)
  let A : Polys ℝ 2 := α v * Cx + α j₀ * Cy + α k₀ * W
  let B : Polys ℝ 2 := β v * Cx + β j₀ * Cy + β k₀ * W
  have hrel : ∀ k : Fin 2,
      W * MvPolynomial.pderiv k (P v) = Cx * MvPolynomial.pderiv k (P k₀) ∧
      W * MvPolynomial.pderiv k (P j₀) = Cy * MvPolynomial.pderiv k (P k₀) := by
    intro k
    have h1 := hv₁ k; rw [hsum3] at h1
    have h2 := hv₂ k; rw [hsum3, h2v, zero_mul, zero_add] at h2
    constructor
    · dsimp only [W, Cx]; linear_combination v₂ j₀ * h1 - v₁ j₀ * h2
    · dsimp only [W, Cy]; linear_combination v₁ v * h2
  have hA0 : W * MvPolynomial.aeval P D₀ = A * MvPolynomial.pderiv 0 (P k₀) := by
    have h0 := hα 0; rw [hsum3] at h0; simp only [↓reduceIte] at h0
    obtain ⟨hx, hy⟩ := hrel 0
    dsimp only [A]
    linear_combination -W * h0 + α v * hx + α j₀ * hy
  have hA1 : 0 = A * MvPolynomial.pderiv 1 (P k₀) := by
    have h1 := hα 1; rw [hsum3] at h1; simp only [Fin.reduceEq, ↓reduceIte] at h1
    obtain ⟨hx, hy⟩ := hrel 1
    dsimp only [A]
    linear_combination -W * h1 + α v * hx + α j₀ * hy
  have hB1 : W * MvPolynomial.aeval P D₁ = B * MvPolynomial.pderiv 1 (P k₀) := by
    have h1 := hβ 1; rw [hsum3] at h1; simp only [↓reduceIte] at h1
    obtain ⟨hx, hy⟩ := hrel 1
    dsimp only [B]
    linear_combination -W * h1 + β v * hx + β j₀ * hy
  have hWD₀ : W * MvPolynomial.aeval P D₀ ≠ 0 := mul_ne_zero hW hD₀
  have hAne : A ≠ 0 := by
    intro hA; rw [hA, zero_mul] at hA0; exact hWD₀ hA0
  have hz1 : MvPolynomial.pderiv 1 (P k₀) = 0 :=
    (mul_eq_zero.mp hA1.symm).resolve_left hAne
  rw [hz1, mul_zero] at hB1
  exact mul_ne_zero hW hD₁ hB1

/-- Key criterion: if `S` is prime, `aeval P S = 0`, and `P` is birationally invertible,
then `Parametrizes S P`. -/
private lemma parametrizes_of_prime_and_proper {S : Polys ℝ 3} (hS : Prime S)
    {P : Fin 3 → Polys ℝ 2} (hS0 : MvPolynomial.aeval P S = 0)
    (hinv : ∀ i : Fin 2, ∃ num den : Polys ℝ 3,
      MvPolynomial.aeval P den ≠ 0 ∧
      MvPolynomial.aeval P num = MvPolynomial.X i * MvPolynomial.aeval P den) :
    Parametrizes S P := by
  classical
  intro q
  refine ⟨fun hq0 => ?_, ?_⟩
  · by_contra hndvd
    -- Pick nonzero `h` in `ker (aeval P)` of minimal `totalDegree`
    have hker_nonempty : ∃ d : ℕ, ∃ h : Polys ℝ 3, h ≠ 0 ∧ MvPolynomial.aeval P h = 0 ∧ h.totalDegree = d :=
      ⟨S.totalDegree, S, hS.ne_zero, hS0, rfl⟩
    let d_min := Nat.find hker_nonempty
    obtain ⟨h, hh0, hh_eval, hh_deg⟩ := Nat.find_spec hker_nonempty
    have hh_min : ∀ f : Polys ℝ 3, f ≠ 0 → MvPolynomial.aeval P f = 0 → d_min ≤ f.totalDegree := by
      intro f hf0 hfe
      exact Nat.find_min' hker_nonempty ⟨f, hf0, hfe, rfl⟩
    have hh_td_pos : 1 ≤ h.totalDegree := by
      by_contra h0
      have hz : h.totalDegree = 0 := by omega
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hz
      have hc0 : h.coeff 0 ≠ 0 := fun hc => hh0 (by rw [hz, hc, map_zero])
      rw [hz, MvPolynomial.aeval_C] at hh_eval
      exact hc0 (by simpa using congrArg (MvPolynomial.coeff 0) hh_eval)
    obtain ⟨v, hhv⟩ := exists_pderiv_ne_zero hh_td_pos
    have hhv_eval : MvPolynomial.aeval P (MvPolynomial.pderiv v h) ≠ 0 := by
      intro hev
      have hle := hh_min _ hhv hev
      have hlt := totalDegree_pderiv_lt v hh_td_pos
      omega
    have hh_irr : Irreducible h := by
      refine ⟨fun hu => ?_, fun a b hab => ?_⟩
      · have h1 : h ∣ 1 := hu.dvd
        rcases h1 with ⟨w, hw⟩
        have := congrArg (MvPolynomial.aeval P) hw
        rw [map_one, map_mul, hh_eval, zero_mul] at this
        exact one_ne_zero this
      · have hab_eval : MvPolynomial.aeval P a * MvPolynomial.aeval P b = 0 := by
          rw [← map_mul, ← hab, hh_eval]
        have ha0 : a ≠ 0 := fun h0 => hh0 (by rw [hab, h0, zero_mul])
        have hb0 : b ≠ 0 := fun h0 => hh0 (by rw [hab, h0, mul_zero])
        have htd : h.totalDegree = a.totalDegree + b.totalDegree := by
          rw [hab, MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0]
        rcases mul_eq_zero.mp hab_eval with ha | hb
        · right
          have hle := hh_min a ha0 ha
          have hb_td0 : b.totalDegree = 0 := by omega
          rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hb_td0
          have hbc : b.coeff 0 ≠ 0 := fun hc => hb0 (by rw [hb_td0, hc, map_zero])
          rw [hb_td0]
          exact (IsUnit.mk0 _ hbc).map MvPolynomial.C
        · left
          have hle := hh_min b hb0 hb
          have ha_td0 : a.totalDegree = 0 := by omega
          rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at ha_td0
          have hac : a.coeff 0 ≠ 0 := fun hc => ha0 (by rw [ha_td0, hc, map_zero])
          rw [ha_td0]
          exact (IsUnit.mk0 _ hac).map MvPolynomial.C
    -- Find `q'` in `ker (aeval P)` not divisible by `h`
    obtain ⟨q', hq'_eval, hq'_ndvd⟩ : ∃ q' : Polys ℝ 3, MvPolynomial.aeval P q' = 0 ∧ ¬ h ∣ q' := by
      by_cases hhq : h ∣ q
      · refine ⟨S, hS0, fun hhS => ?_⟩
        rcases hhS with ⟨u, hu⟩
        rcases hS.irreducible.isUnit_or_isUnit hu with hhu | huu
        · exact hh_irr.not_isUnit hhu
        · rcases huu with ⟨u', rfl⟩
          exact hndvd (dvd_trans ⟨(u'⁻¹ : (Polys ℝ 3)ˣ), by
            rw [hu, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]⟩ hhq)
      · exact ⟨q, hq0, hhq⟩
    -- Eliminate variable `v` between `h` and `q'`
    obtain ⟨A, B, r_base, hr_base0, hAB⟩ := eliminate_var v hh_irr hhv hq'_ndvd
    let r_init : Polys ℝ 3 :=
      (MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 3) v)).symm
        ((MvPolynomial.finSuccEquiv ℝ 2).symm (Polynomial.C r_base))
    have hr_init_ne : r_init ≠ 0 := by
      intro h0
      have h1 : Polynomial.C r_base = 0 := by
        apply (MvPolynomial.finSuccEquiv ℝ 2).symm.injective
        apply (MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 3) v)).symm.injective
        simpa [r_init] using h0
      exact hr_base0 (Polynomial.C_eq_zero.mp h1)
    have hr_init_eval : MvPolynomial.aeval P r_init = 0 := by
      dsimp only [r_init]
      rw [← hAB, map_add, map_mul, map_mul, hh_eval, hq'_eval, mul_zero, mul_zero, add_zero]
    have hr_init_pv : MvPolynomial.pderiv v r_init = 0 := pderiv_finSucc_C_zero v r_base
    -- Pick minimal `totalDegree` among nonzero `r` with `pderiv v r = 0` and `aeval P r = 0`
    have hr_nonempty : ∃ d : ℕ, ∃ r : Polys ℝ 3,
        r ≠ 0 ∧ MvPolynomial.pderiv v r = 0 ∧ MvPolynomial.aeval P r = 0 ∧ r.totalDegree = d :=
      ⟨r_init.totalDegree, r_init, hr_init_ne, hr_init_pv, hr_init_eval, rfl⟩
    let dr_min := Nat.find hr_nonempty
    obtain ⟨r₀, hr₀0, hr₀_pv, hr₀_eval, hr₀_deg⟩ := Nat.find_spec hr_nonempty
    have hr₀_min : ∀ r : Polys ℝ 3, r ≠ 0 → MvPolynomial.pderiv v r = 0 →
        MvPolynomial.aeval P r = 0 → dr_min ≤ r.totalDegree := by
      intro r hr0 hpv hev
      exact Nat.find_min' hr_nonempty ⟨r, hr0, hpv, hev, rfl⟩
    have hr₀_td_pos : 1 ≤ r₀.totalDegree := by
      by_contra h0
      have hz : r₀.totalDegree = 0 := by omega
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hz
      have hc0 : r₀.coeff 0 ≠ 0 := fun hc => hr₀0 (by rw [hz, hc, map_zero])
      rw [hz, MvPolynomial.aeval_C] at hr₀_eval
      exact hc0 (by simpa using congrArg (MvPolynomial.coeff 0) hr₀_eval)
    obtain ⟨j₀, hj₀⟩ := exists_pderiv_ne_zero hr₀_td_pos
    have hnev : v ≠ j₀ := by
      rintro rfl; exact hj₀ hr₀_pv
    have hj₀_pv : MvPolynomial.pderiv v (MvPolynomial.pderiv j₀ r₀) = 0 := by
      rw [pderiv_comm, hr₀_pv, map_zero]
    have hj₀_eval : MvPolynomial.aeval P (MvPolynomial.pderiv j₀ r₀) ≠ 0 := by
      intro hev
      have hle := hr₀_min _ hj₀ hj₀_pv hev
      have hlt := totalDegree_pderiv_lt j₀ hr₀_td_pos
      omega
    exact two_orthogonal_implies_false hinv
      (fun j => MvPolynomial.aeval P (MvPolynomial.pderiv j h))
      (fun j => MvPolynomial.aeval P (MvPolynomial.pderiv j r₀))
      (fun k => by rw [← pderiv_aeval_chain, hh_eval, map_zero])
      (fun k => by rw [← pderiv_aeval_chain, hr₀_eval, map_zero])
      v j₀ hnev hhv_eval (by rw [hr₀_pv, map_zero]) hj₀_eval
  · rintro ⟨g, rfl⟩
    rw [map_mul, hS0, zero_mul]

/-! ### Section 5: Rational function subfield `ratField P` for clean properness proofs -/

private def ratField (P : Fin 3 → Polys ℝ 2) : Subfield (FractionRing (Polys ℝ 2)) where
  carrier := { x | ∃ num den : Polys ℝ 3,
    MvPolynomial.aeval P den ≠ 0 ∧
    x = algebraMap (Polys ℝ 2) (FractionRing (Polys ℝ 2)) (MvPolynomial.aeval P num) /
        algebraMap (Polys ℝ 2) (FractionRing (Polys ℝ 2)) (MvPolynomial.aeval P den) }
  mul_mem' := by
    rintro _ _ ⟨n₁, d₁, hd₁, rfl⟩ ⟨n₂, d₂, hd₂, rfl⟩
    refine ⟨n₁ * n₂, d₁ * d₂, by rw [map_mul]; exact mul_ne_zero hd₁ hd₂, ?_⟩
    simp only [map_mul, div_mul_div_comm]
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨n₁, d₁, hd₁, rfl⟩ ⟨n₂, d₂, hd₂, rfl⟩
    refine ⟨n₁ * d₂ + n₂ * d₁, d₁ * d₂, by rw [map_mul]; exact mul_ne_zero hd₁ hd₂, ?_⟩
    have hd₁' : algebraMap (Polys ℝ 2) (FractionRing (Polys ℝ 2)) (MvPolynomial.aeval P d₁) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hd₁
    have hd₂' : algebraMap (Polys ℝ 2) (FractionRing (Polys ℝ 2)) (MvPolynomial.aeval P d₂) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hd₂
    simp only [map_add, map_mul]
    rw [div_add_div _ _ hd₁' hd₂']
    ring
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨n, d, hd, rfl⟩
    refine ⟨-n, d, hd, ?_⟩
    simp [neg_div]
  inv_mem' := by
    rintro _ ⟨n, d, hd, rfl⟩
    by_cases hn : MvPolynomial.aeval P n = 0
    · refine ⟨0, 1, by simp, ?_⟩
      rw [hn, map_zero, zero_div, inv_zero, map_zero, map_zero, zero_div]
    · refine ⟨d, n, hn, ?_⟩
      rw [inv_div]

private lemma mem_ratField_aeval (P : Fin 3 → Polys ℝ 2) (q : Polys ℝ 3) :
    algebraMap (Polys ℝ 2) (FractionRing (Polys ℝ 2)) (MvPolynomial.aeval P q) ∈ ratField P :=
  ⟨q, 1, by simp, by simp⟩

private lemma mem_ratField_P (P : Fin 3 → Polys ℝ 2) (j : Fin 3) :
    algebraMap (Polys ℝ 2) (FractionRing (Polys ℝ 2)) (P j) ∈ ratField P := by
  simpa using mem_ratField_aeval P (MvPolynomial.X j)

private lemma mem_ratField_C (P : Fin 3 → Polys ℝ 2) (c : ℝ) :
    algebraMap (Polys ℝ 2) (FractionRing (Polys ℝ 2)) (MvPolynomial.C c) ∈ ratField P := by
  simpa using mem_ratField_aeval P (MvPolynomial.C c)

private lemma mem_ratField_poly_aeval (P : Fin 3 → Polys ℝ 2) {T : Polys ℝ 2}
    (hT : algebraMap (Polys ℝ 2) (FractionRing (Polys ℝ 2)) T ∈ ratField P) (f : Polynomial ℝ) :
    algebraMap (Polys ℝ 2) (FractionRing (Polys ℝ 2)) (Polynomial.aeval T f) ∈ ratField P := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ =>
    rw [map_add, map_add]
    exact (ratField P).add_mem h₁ h₂
  | monomial n c =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow]
    exact (ratField P).mul_mem (mem_ratField_C P c) ((ratField P).pow_mem hT n)

private lemma mem_ratField_of_mul_eq (P : Fin 3 → Polys ℝ 2) {f g h : Polys ℝ 2}
    (hg : g ≠ 0)
    (hg_mem : algebraMap (Polys ℝ 2) (FractionRing (Polys ℝ 2)) g ∈ ratField P)
    (hh_mem : algebraMap (Polys ℝ 2) (FractionRing (Polys ℝ 2)) h ∈ ratField P)
    (heq : f * g = h) :
    algebraMap (Polys ℝ 2) (FractionRing (Polys ℝ 2)) f ∈ ratField P := by
  have hg' : algebraMap (Polys ℝ 2) (FractionRing (Polys ℝ 2)) g ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg
  have hdiv : algebraMap (Polys ℝ 2) (FractionRing (Polys ℝ 2)) f =
      algebraMap (Polys ℝ 2) (FractionRing (Polys ℝ 2)) h /
      algebraMap (Polys ℝ 2) (FractionRing (Polys ℝ 2)) g := by
    rw [eq_div_iff hg', ← map_mul, heq]
  rw [hdiv]
  exact (ratField P).div_mem hh_mem hg_mem

private lemma proper_of_X_mem_ratField (P : Fin 3 → Polys ℝ 2) {i : Fin 2}
    (hi : algebraMap (Polys ℝ 2) (FractionRing (Polys ℝ 2)) (MvPolynomial.X i) ∈ ratField P) :
    ∃ num den : Polys ℝ 3, MvPolynomial.aeval P den ≠ 0 ∧
      MvPolynomial.aeval P num = MvPolynomial.X i * MvPolynomial.aeval P den := by
  rcases hi with ⟨num, den, hden, heq⟩
  refine ⟨num, den, hden, ?_⟩
  have hden' : algebraMap (Polys ℝ 2) (FractionRing (Polys ℝ 2)) (MvPolynomial.aeval P den) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hden
  have hmul : algebraMap (Polys ℝ 2) (FractionRing (Polys ℝ 2)) (MvPolynomial.aeval P num) =
      algebraMap (Polys ℝ 2) (FractionRing (Polys ℝ 2)) (MvPolynomial.X i * MvPolynomial.aeval P den) := by
    rw [map_mul, heq, div_mul_cancel₀ _ hden']
  exact IsFractionRing.injective (Polys ℝ 2) (FractionRing (Polys ℝ 2)) hmul

private lemma T_mem_ratField {F : Polys ℝ 2} {u b : Polynomial ℝ}
    (hprop : ProperParametrizes F ![toPoly1 u, toPoly1 b])
    {P : Fin 3 → Polys ℝ 2} {T : Polys ℝ 2}
    (hT_nc : ∃ x y : Fin 2 → ℝ, MvPolynomial.eval x T ≠ MvPolynomial.eval y T)
    (hP01 : P 0 ^ 2 + P 1 ^ 2 = Polynomial.aeval T u)
    (hP2 : P 2 = Polynomial.aeval T b) :
    algebraMap (Polys ℝ 2) (FractionRing (Polys ℝ 2)) T ∈ ratField P := by
  obtain ⟨num, den, hden_ne, hnum_eq⟩ := hprop.2 0
  have hden_u : MvPolynomial.aeval ![u, b] den ≠ 0 :=
    fun h => hden_ne ((aeval_toPoly1_eq_zero_iff u b den).2 h)
  have hnum_u : MvPolynomial.aeval ![u, b] num = Polynomial.X * MvPolynomial.aeval ![u, b] den := by
    apply toPoly1_injective
    rw [← aeval_toPoly1_pair, hnum_eq, map_mul, aeval_toPoly1_pair]
    simp [toPoly1]
  have hcomp_T : ∀ q : Polys ℝ 2,
      MvPolynomial.aeval ![Polynomial.aeval T u, Polynomial.aeval T b] q =
      MvPolynomial.aeval ![T] (MvPolynomial.aeval ![toPoly1 u, toPoly1 b] q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.aeval_C, AlgHom.commutes]
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | mul_X f i hf =>
      match i with
      | 0 =>
        rw [map_mul, map_mul, map_mul, hf]
        simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero, aeval_comp_toPoly1]
      | 1 =>
        rw [map_mul, map_mul, map_mul, hf]
        simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, aeval_comp_toPoly1]
  have hdenP : MvPolynomial.aeval P (surfaceEquation den) =
      Polynomial.aeval T (MvPolynomial.aeval ![u, b] den) := by
    rw [surfaceEquation_aeval, hP01, hP2, hcomp_T den, aeval_toPoly1_pair, aeval_comp_toPoly1]
  have hnumP : MvPolynomial.aeval P (surfaceEquation num) =
      T * MvPolynomial.aeval P (surfaceEquation den) := by
    rw [surfaceEquation_aeval, hP01, hP2, hdenP, hcomp_T num, aeval_toPoly1_pair, aeval_comp_toPoly1,
      hnum_u, map_mul, Polynomial.aeval_X]
  rcases hT_nc with ⟨x, y, hxy⟩
  have hdenP_ne : MvPolynomial.aeval P (surfaceEquation den) ≠ 0 := by
    rw [hdenP]
    exact polynomial_aeval_ne_zero_of_nonconst _ hden_u x y hxy
  exact mem_ratField_of_mul_eq P hdenP_ne (mem_ratField_aeval P (surfaceEquation den))
    (mem_ratField_aeval P (surfaceEquation num)) hnumP.symm

private lemma aeval_surfaceEquation_eq_zero_of_T {F : Polys ℝ 2} {u b : Polynomial ℝ}
    (hF : Parametrizes F ![toPoly1 u, toPoly1 b])
    {P : Fin 3 → Polys ℝ 2} {T : Polys ℝ 2}
    (hP01 : P 0 ^ 2 + P 1 ^ 2 = Polynomial.aeval T u)
    (hP2 : P 2 = Polynomial.aeval T b) :
    MvPolynomial.aeval P (surfaceEquation F) = 0 := by
  rw [surfaceEquation_aeval, hP01, hP2]
  have h1 : ∀ q : Polys ℝ 2,
      MvPolynomial.aeval ![Polynomial.aeval T u, Polynomial.aeval T b] q =
      MvPolynomial.aeval ![T] (MvPolynomial.aeval ![toPoly1 u, toPoly1 b] q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.aeval_C, AlgHom.commutes]
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | mul_X f i hf =>
      match i with
      | 0 =>
        rw [map_mul, map_mul, map_mul, hf]
        simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero, aeval_comp_toPoly1]
      | 1 =>
        rw [map_mul, map_mul, map_mul, hf]
        simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, aeval_comp_toPoly1]
  rw [h1 F, parametrizes_eval_self hF, map_zero]

/-! ### Section 6: `HasRealSurfacePoint` implies `∃ t, p.eval t > 0` -/

private lemma exists_pos_of_hasRealSurfacePoint {F : Polys ℝ 2} {p a b : Polynomial ℝ}
    (hprop : ProperParametrizes F ![toPoly1 (p * a ^ 2), toPoly1 b])
    (hpt : HasRealSurfacePoint (surfaceEquation F)) :
    ∃ t : ℝ, 0 < p.eval t := by
  let u := p * a ^ 2
  have hFne : F ≠ 0 := curve_F_ne_zero hprop.1
  have hFprime : Prime F := parametrizes_prime hprop.1 hFne
  obtain ⟨num, den, hden_ne, hnum_eq⟩ := hprop.2 0
  have hFndvd_den : ¬ F ∣ den := fun hd => hden_ne ((hprop.1 den).2 hd)
  obtain ⟨x, hx0, i, hxi⟩ := hpt
  let U₀ : ℝ := x 0 ^ 2 + x 1 ^ 2
  let Z₀ : ℝ := x 2
  have hFUZ : MvPolynomial.eval ![U₀, Z₀] F = 0 := by
    simpa [U₀, Z₀, surfaceEquation_eval] using hx0
  have hpd_surf : ∀ k : Fin 3, MvPolynomial.pderiv k (surfaceEquation F) =
      match k with
      | 0 => 2 * MvPolynomial.X 0 * surfaceEquation (MvPolynomial.pderiv 0 F)
      | 1 => 2 * MvPolynomial.X 1 * surfaceEquation (MvPolynomial.pderiv 0 F)
      | 2 => surfaceEquation (MvPolynomial.pderiv 1 F) := by
    intro k
    have hc := pderiv_aeval_chain
      ![MvPolynomial.X (0 : Fin 3) ^ 2 + MvPolynomial.X 1 ^ 2, MvPolynomial.X 2] F k
    rw [Fin.sum_univ_two] at hc
    fin_cases k
    · simp only [surfaceEquation] at hc ⊢
      rw [hc]
      simp [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne]
      ring
    · simp only [surfaceEquation] at hc ⊢
      rw [hc]
      simp [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne]
      ring
    · simp only [surfaceEquation] at hc ⊢
      rw [hc]
      simp [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne]
  -- Helper: from a smooth 1D zero `(c₀, d₀)` of a 2-variable polynomial, produce opposite signs
  have hsign1d : ∀ (g : Polynomial ℝ) (z₀ : ℝ), g.eval z₀ = 0 → g.derivative.eval z₀ ≠ 0 →
      ∀ ε₀ : ℝ, 0 < ε₀ → ∃ ε : ℝ, 0 < ε ∧ ε < ε₀ ∧ g.eval (z₀ - ε) * g.eval (z₀ + ε) < 0 := by
    intro g z₀ hz₀ hdz₀ ε₀ hε₀
    obtain ⟨h, hh⟩ := Polynomial.dvd_iff_isRoot.mpr hz₀
    have hhz : h.eval z₀ ≠ 0 := by
      have hderiv := congrArg Polynomial.derivative hh
      rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul] at hderiv
      have hev := congrArg (Polynomial.eval z₀) hderiv
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hev
      rwa [← hev]
    have hcont : ContinuousAt (fun z => h.eval (z₀ - z) * h.eval (z₀ + z)) 0 := by
      fun_prop
    have hpos0 : 0 < h.eval (z₀ - 0) * h.eval (z₀ + 0) := by
      simp [mul_self_pos.mpr hhz]
    have hev := hcont.eventually (Ioi_mem_nhds hpos0)
    obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
    let ε := min (δ / 2) (ε₀ / 2)
    have hεpos : 0 < ε := lt_min (half_pos hδpos) (half_pos hε₀)
    have hεlt : ε < ε₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₀)
    have hprod : 0 < h.eval (z₀ - ε) * h.eval (z₀ + ε) :=
      hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hεpos]; linarith [min_le_left (δ / 2) (ε₀ / 2)])
    refine ⟨ε, hεpos, hεlt, ?_⟩
    rw [hh]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hrew : (z₀ - ε - z₀) * h.eval (z₀ - ε) * ((z₀ + ε - z₀) * h.eval (z₀ + ε)) =
        -(ε ^ 2 * (h.eval (z₀ - ε) * h.eval (z₀ + ε))) := by ring
    rw [hrew]
    exact neg_lt_zero.mpr (mul_pos (sq_pos_of_pos hεpos) hprod)
  -- Helper: derivative of 1D slice of `F` equals `eval` of `pderiv`
  have hderiv_slice1 : ∀ (q : Polys ℝ 2) (U : ℝ),
      (MvPolynomial.aeval ![Polynomial.C U, Polynomial.X] q).derivative =
      MvPolynomial.aeval ![Polynomial.C U, Polynomial.X] (MvPolynomial.pderiv 1 q) := by
    intro q U
    induction q using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.aeval_C, MvPolynomial.pderiv_C, map_zero, Polynomial.algebraMap_eq,
        Polynomial.derivative_C]
    | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
    | mul_X f₁ j hj =>
      match j with
      | 0 =>
        rw [map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero, Polynomial.derivative_mul,
          Polynomial.derivative_C, mul_zero, add_zero, hj, MvPolynomial.pderiv_mul,
          MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, add_zero,
          map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero]
      | 1 =>
        rw [map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
          Polynomial.derivative_mul, Polynomial.derivative_X, mul_one, hj, MvPolynomial.pderiv_mul,
          MvPolynomial.pderiv_X_self, mul_one, map_add, map_mul, MvPolynomial.aeval_X,
          Matrix.cons_val_one, Matrix.cons_val_zero]
  have hderiv_slice0 : ∀ (q : Polys ℝ 2) (Z : ℝ),
      (MvPolynomial.aeval ![Polynomial.X, Polynomial.C Z] q).derivative =
      MvPolynomial.aeval ![Polynomial.X, Polynomial.C Z] (MvPolynomial.pderiv 0 q) := by
    intro q Z
    induction q using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.aeval_C, MvPolynomial.pderiv_C, map_zero, Polynomial.algebraMap_eq,
        Polynomial.derivative_C]
    | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
    | mul_X f₁ j hj =>
      match j with
      | 0 =>
        rw [map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero, Polynomial.derivative_mul,
          Polynomial.derivative_X, mul_one, hj, MvPolynomial.pderiv_mul,
          MvPolynomial.pderiv_X_self, mul_one, map_add, map_mul, MvPolynomial.aeval_X,
          Matrix.cons_val_zero]
      | 1 =>
        rw [map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
          Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero, hj,
          MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
          mul_zero, add_zero, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
  -- Helper: evaluating `aeval ![C U, X] q` at `z` gives `eval ![U, z] q`
  have heval_slice1 : ∀ (q : Polys ℝ 2) (U z : ℝ),
      (MvPolynomial.aeval ![Polynomial.C U, Polynomial.X] q).eval z = MvPolynomial.eval ![U, z] q := by
    intro q U z
    induction q using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.eval_C, MvPolynomial.eval_C]
    | add f₁ f₂ h₁ h₂ => rw [map_add, Polynomial.eval_add, map_add, h₁, h₂]
    | mul_X f₁ j hj =>
      match j with
      | 0 =>
        simp only [map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X,
          Matrix.cons_val_zero, Polynomial.eval_C, hj]
      | 1 =>
        simp only [map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X,
          Matrix.cons_val_one, Matrix.cons_val_zero, Polynomial.eval_X, hj]
  have heval_slice0 : ∀ (q : Polys ℝ 2) (U z : ℝ),
      (MvPolynomial.aeval ![Polynomial.X, Polynomial.C z] q).eval U = MvPolynomial.eval ![U, z] q := by
    intro q U z
    induction q using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.eval_C, MvPolynomial.eval_C]
    | add f₁ f₂ h₁ h₂ => rw [map_add, Polynomial.eval_add, map_add, h₁, h₂]
    | mul_X f₁ j hj =>
      match j with
      | 0 =>
        simp only [map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X,
          Matrix.cons_val_zero, Polynomial.eval_X, hj]
      | 1 =>
        simp only [map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X,
          Matrix.cons_val_one, Matrix.cons_val_zero, Polynomial.eval_C, hj]
  -- Find a real point `(U, Z)` with `0 < U`, `eval ![U, Z] F = 0`, and `eval ![U, Z] den ≠ 0`
  have ⟨U, Z, hUpos, hFUZ', hdenUZ'⟩ :
      ∃ U Z : ℝ, 0 < U ∧ MvPolynomial.eval ![U, Z] F = 0 ∧ MvPolynomial.eval ![U, Z] den ≠ 0 := by
    fin_cases i
    · -- `i = 0`: `2 * x 0 * F_U(U₀, Z₀) ≠ 0`, so `U₀ > 0` and `F_U(U₀, Z₀) ≠ 0`
      change MvPolynomial.eval x (MvPolynomial.pderiv 0 (surfaceEquation F)) ≠ 0 at hxi
      rw [hpd_surf 0] at hxi
      simp only [map_mul, MvPolynomial.eval_X, surfaceEquation_eval] at hxi
      have hx0_ne : x 0 ≠ 0 := fun h => hxi (by simp [h])
      have hU₀pos : 0 < U₀ := by dsimp [U₀]; positivity
      have hFU_ne : MvPolynomial.eval ![U₀, Z₀] (MvPolynomial.pderiv 0 F) ≠ 0 :=
        fun h => hxi (by simp [U₀, Z₀, h])
      have hpd0_ne : MvPolynomial.pderiv (0 : Fin 2) F ≠ 0 := fun h => hFU_ne (by simp [h])
      obtain ⟨A, B, r, hr0, hAB⟩ := eliminate_var (0 : Fin 2) hFprime.irreducible hpd0_ne hFndvd_den
      let R : Polynomial ℝ := ofPoly1 r
      have hR0 : R ≠ 0 := fun h => hr0 (by rw [← toPoly1_ofPoly1 r, show ofPoly1 r = 0 from h, map_zero])
      have hAB_eval : ∀ u₁ z₁ : ℝ, MvPolynomial.eval ![u₁, z₁] F = 0 →
          MvPolynomial.eval ![u₁, z₁] den = 0 → R.eval z₁ = 0 := by
        intro u₁ z₁ h1 h2
        have h3 := congrArg (MvPolynomial.eval ![u₁, z₁]) hAB
        simp only [map_add, map_mul, h1, h2, mul_zero, add_zero] at h3
        have hsymm : (MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 0)).symm = AlgEquiv.refl := by
          ext; simp
        rw [hsymm] at h3
        change 0 = MvPolynomial.eval ![u₁, z₁] ((MvPolynomial.finSuccEquiv ℝ 1).symm (Polynomial.C r)) at h3
        have hfin : ∀ g : Polys ℝ 1,
            MvPolynomial.eval ![u₁, z₁] ((MvPolynomial.finSuccEquiv ℝ 1).symm (Polynomial.C g)) =
            (ofPoly1 g).eval z₁ := by
          intro g
          induction g using MvPolynomial.induction_on with
          | C c =>
            have hCc : (MvPolynomial.finSuccEquiv ℝ 1).symm (Polynomial.C (MvPolynomial.C c)) = MvPolynomial.C c := by
              simpa [RingHom.comp_apply] using
                RingHom.congr_fun (MvPolynomial.finSuccEquiv_comp_C_eq_C (R := ℝ) 1) c
            simp [hCc, ofPoly1]
          | add g₁ g₂ hg₁ hg₂ => rw [map_add, map_add, map_add, map_add, Polynomial.eval_add, hg₁, hg₂]
          | mul_X g₁ j hg₁ =>
            obtain rfl : j = 0 := Subsingleton.elim j 0
            have hX : (MvPolynomial.finSuccEquiv ℝ 1).symm (Polynomial.C (MvPolynomial.X (0 : Fin 1))) =
                MvPolynomial.X (1 : Fin 2) := by
              apply (MvPolynomial.finSuccEquiv ℝ 1).injective
              rw [AlgEquiv.apply_symm_apply]
              exact (MvPolynomial.finSuccEquiv_X_succ (R := ℝ) (n := 1) (j := (0 : Fin 1))).symm
            rw [map_mul, map_mul, map_mul, hX, MvPolynomial.eval_X, Matrix.cons_val_one,
              Matrix.cons_val_zero, hg₁, map_mul, Polynomial.eval_mul]
            simp only [ofPoly1, MvPolynomial.aeval_X, Matrix.cons_val_zero, Polynomial.eval_X]
        rw [hfin] at h3
        exact h3.symm
      let g : Polynomial ℝ := MvPolynomial.aeval ![Polynomial.X, Polynomial.C Z₀] F
      have hg0 : g.eval U₀ = 0 := by rw [heval_slice0, hFUZ]
      have hdg0 : g.derivative.eval U₀ ≠ 0 := by rw [hderiv_slice0, heval_slice0]; exact hFU_ne
      obtain ⟨ε, hεpos, hεlt, hprod⟩ := hsign1d g U₀ hg0 hdg0 (U₀ / 2) (half_pos hU₀pos)
      have hcont : ContinuousAt
          (fun z => MvPolynomial.eval ![U₀ - ε, z] F * MvPolynomial.eval ![U₀ + ε, z] F) Z₀ := by
        have h1 : Continuous (fun z => MvPolynomial.eval ![U₀ - ε, z] F) :=
          F.continuous_eval.comp (continuous_pi fun j => by fin_cases j <;> fun_prop)
        have h2 : Continuous (fun z => MvPolynomial.eval ![U₀ + ε, z] F) :=
          F.continuous_eval.comp (continuous_pi fun j => by fin_cases j <;> fun_prop)
        exact (h1.mul h2).continuousAt
      have hprod' : MvPolynomial.eval ![U₀ - ε, Z₀] F * MvPolynomial.eval ![U₀ + ε, Z₀] F < 0 := by
        simpa [g, heval_slice0] using hprod
      obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (Iio_mem_nhds hprod'))
      obtain ⟨Z, hZI, hZR⟩ := exists_mem_Ioo_eval_ne_zero R hR0 (show Z₀ < Z₀ + δ by linarith)
      have hZprod : MvPolynomial.eval ![U₀ - ε, Z] F * MvPolynomial.eval ![U₀ + ε, Z] F < 0 :=
        hδ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hZI.1, hZI.2])
      have hcontU : Continuous (fun u₁ => MvPolynomial.eval ![u₁, Z] F) :=
        F.continuous_eval.comp (continuous_pi fun j => by fin_cases j <;> fun_prop)
      have hleU : U₀ - ε ≤ U₀ + ε := by linarith
      obtain ⟨U, hUI, hFUZ'⟩ : ∃ U ∈ Set.Icc (U₀ - ε) (U₀ + ε), MvPolynomial.eval ![U, Z] F = 0 := by
        rcases mul_neg_iff.mp hZprod with ⟨hp1, hn2⟩ | ⟨hn1, hp2⟩
        · exact intermediate_value_Icc' hleU hcontU.continuousOn ⟨hn2.le, hp1.le⟩
        · exact intermediate_value_Icc hleU hcontU.continuousOn ⟨hn1.le, hp2.le⟩
      refine ⟨U, Z, by linarith [hUI.1], hFUZ', fun hden0 => hZR (hAB_eval U Z hFUZ' hden0)⟩
    · -- `i = 1`: identical to `i = 0`
      change MvPolynomial.eval x (MvPolynomial.pderiv 1 (surfaceEquation F)) ≠ 0 at hxi
      rw [hpd_surf 1] at hxi
      simp only [map_mul, MvPolynomial.eval_X, surfaceEquation_eval] at hxi
      have hx1_ne : x 1 ≠ 0 := fun h => hxi (by simp [h])
      have hU₀pos : 0 < U₀ := by dsimp [U₀]; positivity
      have hFU_ne : MvPolynomial.eval ![U₀, Z₀] (MvPolynomial.pderiv 0 F) ≠ 0 :=
        fun h => hxi (by simp [U₀, Z₀, h])
      have hpd0_ne : MvPolynomial.pderiv (0 : Fin 2) F ≠ 0 := fun h => hFU_ne (by simp [h])
      obtain ⟨A, B, r, hr0, hAB⟩ := eliminate_var (0 : Fin 2) hFprime.irreducible hpd0_ne hFndvd_den
      let R : Polynomial ℝ := ofPoly1 r
      have hR0 : R ≠ 0 := fun h => hr0 (by rw [← toPoly1_ofPoly1 r, show ofPoly1 r = 0 from h, map_zero])
      have hAB_eval : ∀ u₁ z₁ : ℝ, MvPolynomial.eval ![u₁, z₁] F = 0 →
          MvPolynomial.eval ![u₁, z₁] den = 0 → R.eval z₁ = 0 := by
        intro u₁ z₁ h1 h2
        have h3 := congrArg (MvPolynomial.eval ![u₁, z₁]) hAB
        simp only [map_add, map_mul, h1, h2, mul_zero, add_zero] at h3
        have hsymm : (MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 0)).symm = AlgEquiv.refl := by
          ext; simp
        rw [hsymm] at h3
        change 0 = MvPolynomial.eval ![u₁, z₁] ((MvPolynomial.finSuccEquiv ℝ 1).symm (Polynomial.C r)) at h3
        have hfin : ∀ g : Polys ℝ 1,
            MvPolynomial.eval ![u₁, z₁] ((MvPolynomial.finSuccEquiv ℝ 1).symm (Polynomial.C g)) =
            (ofPoly1 g).eval z₁ := by
          intro g
          induction g using MvPolynomial.induction_on with
          | C c =>
            have hCc : (MvPolynomial.finSuccEquiv ℝ 1).symm (Polynomial.C (MvPolynomial.C c)) = MvPolynomial.C c := by
              simpa [RingHom.comp_apply] using
                RingHom.congr_fun (MvPolynomial.finSuccEquiv_comp_C_eq_C (R := ℝ) 1) c
            simp [hCc, ofPoly1]
          | add g₁ g₂ hg₁ hg₂ => rw [map_add, map_add, map_add, map_add, Polynomial.eval_add, hg₁, hg₂]
          | mul_X g₁ j hg₁ =>
            obtain rfl : j = 0 := Subsingleton.elim j 0
            have hX : (MvPolynomial.finSuccEquiv ℝ 1).symm (Polynomial.C (MvPolynomial.X (0 : Fin 1))) =
                MvPolynomial.X (1 : Fin 2) := by
              apply (MvPolynomial.finSuccEquiv ℝ 1).injective
              rw [AlgEquiv.apply_symm_apply]
              exact (MvPolynomial.finSuccEquiv_X_succ (R := ℝ) (n := 1) (j := (0 : Fin 1))).symm
            rw [map_mul, map_mul, map_mul, hX, MvPolynomial.eval_X, Matrix.cons_val_one,
              Matrix.cons_val_zero, hg₁, map_mul, Polynomial.eval_mul]
            simp only [ofPoly1, MvPolynomial.aeval_X, Matrix.cons_val_zero, Polynomial.eval_X]
        rw [hfin] at h3
        exact h3.symm
      let g : Polynomial ℝ := MvPolynomial.aeval ![Polynomial.X, Polynomial.C Z₀] F
      have hg0 : g.eval U₀ = 0 := by rw [heval_slice0, hFUZ]
      have hdg0 : g.derivative.eval U₀ ≠ 0 := by rw [hderiv_slice0, heval_slice0]; exact hFU_ne
      obtain ⟨ε, hεpos, hεlt, hprod⟩ := hsign1d g U₀ hg0 hdg0 (U₀ / 2) (half_pos hU₀pos)
      have hcont : ContinuousAt
          (fun z => MvPolynomial.eval ![U₀ - ε, z] F * MvPolynomial.eval ![U₀ + ε, z] F) Z₀ := by
        have h1 : Continuous (fun z => MvPolynomial.eval ![U₀ - ε, z] F) :=
          F.continuous_eval.comp (continuous_pi fun j => by fin_cases j <;> fun_prop)
        have h2 : Continuous (fun z => MvPolynomial.eval ![U₀ + ε, z] F) :=
          F.continuous_eval.comp (continuous_pi fun j => by fin_cases j <;> fun_prop)
        exact (h1.mul h2).continuousAt
      have hprod' : MvPolynomial.eval ![U₀ - ε, Z₀] F * MvPolynomial.eval ![U₀ + ε, Z₀] F < 0 := by
        simpa [g, heval_slice0] using hprod
      obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (Iio_mem_nhds hprod'))
      obtain ⟨Z, hZI, hZR⟩ := exists_mem_Ioo_eval_ne_zero R hR0 (show Z₀ < Z₀ + δ by linarith)
      have hZprod : MvPolynomial.eval ![U₀ - ε, Z] F * MvPolynomial.eval ![U₀ + ε, Z] F < 0 :=
        hδ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hZI.1, hZI.2])
      have hcontU : Continuous (fun u₁ => MvPolynomial.eval ![u₁, Z] F) :=
        F.continuous_eval.comp (continuous_pi fun j => by fin_cases j <;> fun_prop)
      have hleU : U₀ - ε ≤ U₀ + ε := by linarith
      obtain ⟨U, hUI, hFUZ'⟩ : ∃ U ∈ Set.Icc (U₀ - ε) (U₀ + ε), MvPolynomial.eval ![U, Z] F = 0 := by
        rcases mul_neg_iff.mp hZprod with ⟨hp1, hn2⟩ | ⟨hn1, hp2⟩
        · exact intermediate_value_Icc' hleU hcontU.continuousOn ⟨hn2.le, hp1.le⟩
        · exact intermediate_value_Icc hleU hcontU.continuousOn ⟨hn1.le, hp2.le⟩
      refine ⟨U, Z, by linarith [hUI.1], hFUZ', fun hden0 => hZR (hAB_eval U Z hFUZ' hden0)⟩
    · -- `i = 2`: `F_Z(U₀, Z₀) ≠ 0`, works even when `U₀ = 0` by taking `U ∈ (U₀, U₀ + δ)`
      change MvPolynomial.eval x (MvPolynomial.pderiv 2 (surfaceEquation F)) ≠ 0 at hxi
      rw [hpd_surf 2, surfaceEquation_eval] at hxi
      have hFZ_ne : MvPolynomial.eval ![U₀, Z₀] (MvPolynomial.pderiv 1 F) ≠ 0 := hxi
      have hpd1_ne : MvPolynomial.pderiv (1 : Fin 2) F ≠ 0 := fun h => hFZ_ne (by simp [h])
      obtain ⟨A, B, r, hr0, hAB⟩ := eliminate_var (1 : Fin 2) hFprime.irreducible hpd1_ne hFndvd_den
      let R : Polynomial ℝ := ofPoly1 r
      have hR0 : R ≠ 0 := fun h => hr0 (by rw [← toPoly1_ofPoly1 r, show ofPoly1 r = 0 from h, map_zero])
      have hAB_eval : ∀ u₁ z₁ : ℝ, MvPolynomial.eval ![u₁, z₁] F = 0 →
          MvPolynomial.eval ![u₁, z₁] den = 0 → R.eval u₁ = 0 := by
        intro u₁ z₁ h1 h2
        have h3 := congrArg (MvPolynomial.eval ![u₁, z₁]) hAB
        simp only [map_add, map_mul, h1, h2, mul_zero, add_zero] at h3
        have hfin : ∀ g : Polys ℝ 1,
            MvPolynomial.eval ![u₁, z₁]
              ((MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)).symm
                ((MvPolynomial.finSuccEquiv ℝ 1).symm (Polynomial.C g))) =
            (ofPoly1 g).eval u₁ := by
          intro g
          induction g using MvPolynomial.induction_on with
          | C c =>
            have hCc : (MvPolynomial.finSuccEquiv ℝ 1).symm (Polynomial.C (MvPolynomial.C c)) = MvPolynomial.C c := by
              simpa [RingHom.comp_apply] using
                RingHom.congr_fun (MvPolynomial.finSuccEquiv_comp_C_eq_C (R := ℝ) 1) c
            simp [hCc, ofPoly1]
          | add g₁ g₂ hg₁ hg₂ => rw [map_add, map_add, map_add, map_add, map_add, Polynomial.eval_add, hg₁, hg₂]
          | mul_X g₁ j hg₁ =>
            obtain rfl : j = 0 := Subsingleton.elim j 0
            have hX : (MvPolynomial.finSuccEquiv ℝ 1).symm (Polynomial.C (MvPolynomial.X (0 : Fin 1))) =
                MvPolynomial.X (1 : Fin 2) := by
              apply (MvPolynomial.finSuccEquiv ℝ 1).injective
              rw [AlgEquiv.apply_symm_apply]
              exact (MvPolynomial.finSuccEquiv_X_succ (R := ℝ) (n := 1) (j := (0 : Fin 1))).symm
            have hsw : (MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)).symm
                (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.X (0 : Fin 2) := by
              simp
            rw [map_mul, map_mul, map_mul, map_mul, hX, hsw, MvPolynomial.eval_X,
              Matrix.cons_val_zero, hg₁, map_mul, Polynomial.eval_mul]
            simp only [ofPoly1, MvPolynomial.aeval_X, Matrix.cons_val_zero, Polynomial.eval_X]
        rw [hfin] at h3
        exact h3.symm
      let g : Polynomial ℝ := MvPolynomial.aeval ![Polynomial.C U₀, Polynomial.X] F
      have hg0 : g.eval Z₀ = 0 := by rw [heval_slice1, hFUZ]
      have hdg0 : g.derivative.eval Z₀ ≠ 0 := by rw [hderiv_slice1, heval_slice1]; exact hFZ_ne
      obtain ⟨ε, hεpos, _, hprod⟩ := hsign1d g Z₀ hg0 hdg0 1 zero_lt_one
      have hcont : ContinuousAt
          (fun u₁ => MvPolynomial.eval ![u₁, Z₀ - ε] F * MvPolynomial.eval ![u₁, Z₀ + ε] F) U₀ := by
        have h1 : Continuous (fun u₁ => MvPolynomial.eval ![u₁, Z₀ - ε] F) :=
          F.continuous_eval.comp (continuous_pi fun j => by fin_cases j <;> fun_prop)
        have h2 : Continuous (fun u₁ => MvPolynomial.eval ![u₁, Z₀ + ε] F) :=
          F.continuous_eval.comp (continuous_pi fun j => by fin_cases j <;> fun_prop)
        exact (h1.mul h2).continuousAt
      have hprod' : MvPolynomial.eval ![U₀, Z₀ - ε] F * MvPolynomial.eval ![U₀, Z₀ + ε] F < 0 := by
        simpa [g, heval_slice1] using hprod
      obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (Iio_mem_nhds hprod'))
      obtain ⟨U, hUI, hUR⟩ := exists_mem_Ioo_eval_ne_zero R hR0 (show U₀ < U₀ + δ by linarith)
      have hUprod : MvPolynomial.eval ![U, Z₀ - ε] F * MvPolynomial.eval ![U, Z₀ + ε] F < 0 :=
        hδ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hUI.1, hUI.2])
      have hcontZ : Continuous (fun z₁ => MvPolynomial.eval ![U, z₁] F) :=
        F.continuous_eval.comp (continuous_pi fun j => by fin_cases j <;> fun_prop)
      have hleZ : Z₀ - ε ≤ Z₀ + ε := by linarith
      obtain ⟨Z, _, hFUZ'⟩ : ∃ Z ∈ Set.Icc (Z₀ - ε) (Z₀ + ε), MvPolynomial.eval ![U, Z] F = 0 := by
        rcases mul_neg_iff.mp hUprod with ⟨hp1, hn2⟩ | ⟨hn1, hp2⟩
        · exact intermediate_value_Icc' hleZ hcontZ.continuousOn ⟨hn2.le, hp1.le⟩
        · exact intermediate_value_Icc hleZ hcontZ.continuousOn ⟨hn1.le, hp2.le⟩
      have hU₀nn : 0 ≤ U₀ := by dsimp [U₀]; positivity
      refine ⟨U, Z, by linarith [hUI.1], hFUZ', fun hden0 => hUR (hAB_eval U Z hFUZ' hden0)⟩
  -- Pull `(U, Z)` back via `t₀ = num(U, Z) / den(U, Z)`
  let d := u.natDegree
  let Q : Polys ℝ 2 :=
    (∑ k ∈ Finset.range (d + 1), MvPolynomial.C (u.coeff k) * num ^ k * den ^ (d - k)) -
      MvPolynomial.X (0 : Fin 2) * den ^ d
  have hQ_eval : MvPolynomial.aeval ![toPoly1 u, toPoly1 b] Q = 0 := by
    have hnum_eq' : MvPolynomial.aeval ![toPoly1 u, toPoly1 b] num =
        MvPolynomial.X (0 : Fin 1) * MvPolynomial.aeval ![toPoly1 u, toPoly1 b] den := hnum_eq
    simp only [Q, map_sub, map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, hnum_eq']
    have hsum : (∑ k ∈ Finset.range (d + 1),
        MvPolynomial.C (u.coeff k) * (MvPolynomial.X (0 : Fin 1) * MvPolynomial.aeval ![toPoly1 u, toPoly1 b] den) ^ k *
          MvPolynomial.aeval ![toPoly1 u, toPoly1 b] den ^ (d - k)) =
        toPoly1 u * MvPolynomial.aeval ![toPoly1 u, toPoly1 b] den ^ d := by
      have hterm : ∀ k ∈ Finset.range (d + 1),
          MvPolynomial.C (u.coeff k) * (MvPolynomial.X (0 : Fin 1) * MvPolynomial.aeval ![toPoly1 u, toPoly1 b] den) ^ k *
            MvPolynomial.aeval ![toPoly1 u, toPoly1 b] den ^ (d - k) =
          (MvPolynomial.C (u.coeff k) * MvPolynomial.X (0 : Fin 1) ^ k) *
            MvPolynomial.aeval ![toPoly1 u, toPoly1 b] den ^ d := by
        intro k hk
        have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [mul_pow, mul_assoc, mul_assoc, ← pow_add, Nat.add_sub_of_le hkd]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      congr 1
      conv_rhs => rw [u.as_sum_range]
      simp [toPoly1, map_sum, MvPolynomial.algebraMap_eq]
      rfl
    rw [hsum, sub_self]
  have hFdvdQ : F ∣ Q := (hprop.1 Q).1 hQ_eval
  have hQUZ : MvPolynomial.eval ![U, Z] Q = 0 := by
    rcases hFdvdQ with ⟨G, hG⟩
    rw [hG, map_mul, hFUZ', zero_mul]
  let t₀ : ℝ := MvPolynomial.eval ![U, Z] num / MvPolynomial.eval ![U, Z] den
  have hu_t₀ : u.eval t₀ = U := by
    have hpow : MvPolynomial.eval ![U, Z] den ^ d ≠ 0 := pow_ne_zero d hdenUZ'
    apply mul_right_cancel₀ hpow
    rw [u.eval_eq_sum_range, Finset.sum_mul]
    have hterm : ∀ k ∈ Finset.range (d + 1),
        u.coeff k * t₀ ^ k * MvPolynomial.eval ![U, Z] den ^ d =
        u.coeff k * MvPolynomial.eval ![U, Z] num ^ k * MvPolynomial.eval ![U, Z] den ^ (d - k) := by
      intro k hk
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp only [t₀]
      rw [div_pow, mul_assoc, div_mul_eq_mul_div,
        show MvPolynomial.eval ![U, Z] den ^ d =
          MvPolynomial.eval ![U, Z] den ^ k * MvPolynomial.eval ![U, Z] den ^ (d - k) by
          rw [← pow_add, Nat.add_sub_of_le hkd]]
      have hdk : MvPolynomial.eval ![U, Z] den ^ k ≠ 0 := pow_ne_zero k hdenUZ'
      field_simp [hdk]
    rw [Finset.sum_congr rfl hterm]
    simpa [Q, sub_eq_zero] using hQUZ
  refine ⟨t₀, ?_⟩
  have hpa : 0 < p.eval t₀ * (a.eval t₀) ^ 2 := by
    rw [← hu_t₀] at hUpos
    simpa [u, Polynomial.eval_mul, Polynomial.eval_pow] using hUpos
  exact pos_of_mul_pos_left hpa (sq_nonneg _)

/-! ### Section 7: Backward direction (`⇐`) -/

private lemma backward_direction {F : Polys ℝ 2} {p a b : Polynomial ℝ}
    (hp : Squarefree p)
    (hprop : ProperParametrizes F ![toPoly1 (p * a ^ 2), toPoly1 b])
    (hC : ∃ P : Fin 3 → Polys ℂ 2,
      Parametrizes (MvPolynomial.map (algebraMap ℝ ℂ) (surfaceEquation F)) P)
    (hpt : HasRealSurfacePoint (surfaceEquation F))
    (hroots : ∀ x y : ℝ, p.eval x = 0 → p.eval y = 0 → x = y) :
    ∃ P : Fin 3 → Polys ℝ 2, ProperParametrizes (surfaceEquation F) P := by
  let u := p * a ^ 2
  let S := surfaceEquation F
  have hFne : F ≠ 0 := curve_F_ne_zero hprop.1
  have hSne : S ≠ 0 := fun h => hFne ((surfaceEquation_eq_zero_iff F).mp h)
  have hSprime : Prime S := by
    rcases hC with ⟨PC, hPC⟩
    have hSC_ne : MvPolynomial.map (algebraMap ℝ ℂ) S ≠ 0 := by
      intro h
      exact hSne (MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective (by simpa using h))
    exact prime_of_map_complex_prime (parametrizes_prime hPC hSC_ne)
  have hu_deg : 1 ≤ u.natDegree := radius_nonconst_of_complex_param hprop.1 hC
  have hu_ne : u ≠ 0 := fun h => by simp [h] at hu_deg
  have ha_ne : a ≠ 0 := fun h => hu_ne (by simp [u, h])
  have hp_ne : p ≠ 0 := fun h => hu_ne (by simp [u, h])
  let s : Polys ℝ 2 := MvPolynomial.X 0
  let w : Polys ℝ 2 := MvPolynomial.X 1
  let ι := algebraMap (Polys ℝ 2) (FractionRing (Polys ℝ 2))
  -- Split on whether `p` has a real root
  by_cases hhas : ∃ r : ℝ, p.eval r = 0
  · -- Case 2: `p` has a unique real root `r`
    rcases hhas with ⟨r, hr⟩
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
    have hq_no : ∀ x : ℝ, q.eval x ≠ 0 := by
      intro x hx
      by_cases hxr : x = r
      · subst hxr
        obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hx
        have hdvd2 : (Polynomial.X - Polynomial.C x) * (Polynomial.X - Polynomial.C x) ∣ p :=
          ⟨q₁, by rw [hq, hq₁, mul_assoc]⟩
        have hdeg := poly_natDegree_eq_zero_of_isUnit (hp _ hdvd2)
        rw [Polynomial.natDegree_X_sub_C] at hdeg
        omega
      · have hpx : p.eval x = 0 := by rw [hq, Polynomial.eval_mul, hx, mul_zero]
        exact hxr (hroots x r hpx hr)
    have ⟨ε, hε2, hεq_pos⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧ ∀ x : ℝ, 0 < (Polynomial.C ε * q).eval x := by
      rcases sign_constant_of_no_real_roots q hq_no with hpos | hneg
      · exact ⟨1, by norm_num, fun x => by simpa using hpos x⟩
      · exact ⟨-1, by norm_num, fun x => by simp [hneg x]⟩
    have hε_ne : ε ≠ 0 := fun h => by rw [h] at hε2; norm_num at hε2
    obtain ⟨u₀, v₀, huv₀⟩ := exists_sq_add_sq_of_pos (Polynomial.C ε * q) hεq_pos
    have hp_fac : p = Polynomial.C ε * (Polynomial.X - Polynomial.C r) * (u₀ ^ 2 + v₀ ^ 2) := by
      rw [← huv₀, hq]
      have hεC : Polynomial.C ε * Polynomial.C ε = 1 := by
        rw [← map_mul, ← sq, hε2, map_one]
      calc (Polynomial.X - Polynomial.C r) * q
          = (Polynomial.C ε * Polynomial.C ε) * ((Polynomial.X - Polynomial.C r) * q) := by
            rw [hεC, one_mul]
        _ = Polynomial.C ε * (Polynomial.X - Polynomial.C r) * (Polynomial.C ε * q) := by ring
    let T : Polys ℝ 2 := MvPolynomial.C r + MvPolynomial.C ε * (s ^ 2 + w ^ 2)
    let aT := Polynomial.aeval T a
    let u₀T := Polynomial.aeval T u₀
    let v₀T := Polynomial.aeval T v₀
    let P : Fin 3 → Polys ℝ 2 := ![aT * (s * u₀T - w * v₀T), aT * (s * v₀T + w * u₀T), Polynomial.aeval T b]
    have hT_nc : MvPolynomial.eval ![0, 0] T ≠ MvPolynomial.eval ![1, 0] T := by
      simp [T, s, w, hε_ne]
    have hP01 : P 0 ^ 2 + P 1 ^ 2 = Polynomial.aeval T u := by
      have hpT : Polynomial.aeval T p = (s ^ 2 + w ^ 2) * (u₀T ^ 2 + v₀T ^ 2) := by
        rw [hp_fac, map_mul, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X,
          Polynomial.aeval_C, map_add, map_pow, map_pow]
        have hεC : MvPolynomial.C ε * MvPolynomial.C ε = (1 : Polys ℝ 2) := by
          rw [← map_mul, ← sq, hε2, map_one]
        change MvPolynomial.C ε * (MvPolynomial.C r + MvPolynomial.C ε * (s ^ 2 + w ^ 2) - MvPolynomial.C r) *
            (u₀T ^ 2 + v₀T ^ 2) = (s ^ 2 + w ^ 2) * (u₀T ^ 2 + v₀T ^ 2)
        calc MvPolynomial.C ε * (MvPolynomial.C r + MvPolynomial.C ε * (s ^ 2 + w ^ 2) - MvPolynomial.C r) *
              (u₀T ^ 2 + v₀T ^ 2)
            = (MvPolynomial.C ε * MvPolynomial.C ε) * (s ^ 2 + w ^ 2) * (u₀T ^ 2 + v₀T ^ 2) := by ring
          _ = (s ^ 2 + w ^ 2) * (u₀T ^ 2 + v₀T ^ 2) := by rw [hεC, one_mul]
      simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, u, map_mul, map_pow, hpT]
      change (aT * (s * u₀T - w * v₀T)) ^ 2 + (aT * (s * v₀T + w * u₀T)) ^ 2 =
        (s ^ 2 + w ^ 2) * (u₀T ^ 2 + v₀T ^ 2) * aT ^ 2
      ring
    have hP2 : P 2 = Polynomial.aeval T b := rfl
    have hS0 : MvPolynomial.aeval P S = 0 := aeval_surfaceEquation_eq_zero_of_T hprop.1 hP01 hP2
    have hT_mem : ι T ∈ ratField P := T_mem_ratField hprop ⟨![0, 0], ![1, 0], hT_nc⟩ hP01 hP2
    have hq_ne : q ≠ 0 := fun h => hq_no 0 (by simp [h])
    have hdenom_ne : aT * (u₀T ^ 2 + v₀T ^ 2) ≠ 0 := by
      have h1 : u₀T ^ 2 + v₀T ^ 2 = Polynomial.aeval T (Polynomial.C ε * q) := by
        rw [huv₀, map_add, map_pow, map_pow]
      rw [h1, show aT * Polynomial.aeval T (Polynomial.C ε * q) =
        Polynomial.aeval T (a * (Polynomial.C ε * q)) by simp [aT, map_mul]]
      exact polynomial_aeval_ne_zero_of_nonconst _
        (mul_ne_zero ha_ne (mul_ne_zero (Polynomial.C_ne_zero.mpr hε_ne) hq_ne)) ![0, 0] ![1, 0] hT_nc
    have haT_mem : ι aT ∈ ratField P := mem_ratField_poly_aeval P hT_mem a
    have hu₀T_mem : ι u₀T ∈ ratField P := mem_ratField_poly_aeval P hT_mem u₀
    have hv₀T_mem : ι v₀T ∈ ratField P := mem_ratField_poly_aeval P hT_mem v₀
    have hP0_mem : ι (P 0) ∈ ratField P := mem_ratField_P P 0
    have hP1_mem : ι (P 1) ∈ ratField P := mem_ratField_P P 1
    have hdenom_mem : ι (aT * (u₀T ^ 2 + v₀T ^ 2)) ∈ ratField P := by
      simp only [map_mul, map_add, map_pow]
      exact (ratField P).mul_mem haT_mem ((ratField P).add_mem ((ratField P).pow_mem hu₀T_mem 2)
        ((ratField P).pow_mem hv₀T_mem 2))
    have hs_mem : ι s ∈ ratField P := by
      refine mem_ratField_of_mul_eq P (h := P 0 * u₀T + P 1 * v₀T) hdenom_ne hdenom_mem ?_ ?_
      · rw [map_add, map_mul, map_mul]
        exact (ratField P).add_mem ((ratField P).mul_mem hP0_mem hu₀T_mem)
          ((ratField P).mul_mem hP1_mem hv₀T_mem)
      · simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
    have hw_mem : ι w ∈ ratField P := by
      refine mem_ratField_of_mul_eq P (h := P 1 * u₀T - P 0 * v₀T) hdenom_ne hdenom_mem ?_ ?_
      · rw [map_sub, map_mul, map_mul]
        exact (ratField P).sub_mem ((ratField P).mul_mem hP1_mem hu₀T_mem)
          ((ratField P).mul_mem hP0_mem hv₀T_mem)
      · simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
    have hinv : ∀ i : Fin 2, ∃ num den : Polys ℝ 3,
        MvPolynomial.aeval P den ≠ 0 ∧
        MvPolynomial.aeval P num = MvPolynomial.X i * MvPolynomial.aeval P den := by
      intro i
      fin_cases i
      · exact proper_of_X_mem_ratField P hs_mem
      · exact proper_of_X_mem_ratField P hw_mem
    exact ⟨P, parametrizes_of_prime_and_proper hSprime hS0 hinv, hinv⟩
  · -- Case 1: `p` has no real roots
    push_neg at hhas
    have hp_pos : ∀ x : ℝ, 0 < p.eval x := by
      rcases sign_constant_of_no_real_roots p hhas with hpos | hneg
      · exact hpos
      · exfalso
        obtain ⟨t₀, ht₀⟩ := exists_pos_of_hasRealSurfacePoint hprop hpt
        linarith [hneg t₀]
    by_cases hpdeg : p.natDegree = 0
    · -- Subcase 1b(i): `p = C c` with `c > 0`, and `a` has degree ≥ 1
      let c : ℝ := p.coeff 0
      have hp_eq : p = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hpdeg
      have hc_pos : 0 < c := by have := hp_pos 0; rw [hp_eq, Polynomial.eval_C] at this; exact this
      let a₁ : Polynomial ℝ := Polynomial.C (Real.sqrt c) * a
      have hu_eq : u = a₁ ^ 2 := by
        simp only [u, a₁, hp_eq, mul_pow, ← map_pow, Real.sq_sqrt hc_pos.le]
      have ha₁_deg : 1 ≤ a₁.natDegree := by
        by_contra h0
        have hz : a₁.natDegree = 0 := by omega
        have h2 : u.natDegree = 0 := by rw [hu_eq, Polynomial.natDegree_pow, hz]
        omega
      have ha₁_ne : a₁ ≠ 0 := fun h => by simp [h] at ha₁_deg
      by_cases ha_real : ∃ α : ℝ, a₁.eval α = 0
      · -- `a₁` has a real root `α`
        rcases ha_real with ⟨α, hα⟩
        obtain ⟨ã, hã⟩ := Polynomial.dvd_iff_isRoot.mpr hα
        have hã_ne : ã ≠ 0 := fun h => ha₁_ne (by rw [hã, h, mul_zero])
        let T : Polys ℝ 2 := MvPolynomial.C α + s * (1 + w ^ 2)
        let Q : Polys ℝ 2 := s * Polynomial.aeval T ã
        let P : Fin 3 → Polys ℝ 2 := ![(1 - w ^ 2) * Q, 2 * w * Q, Polynomial.aeval T b]
        have hT_nc : MvPolynomial.eval ![0, 0] T ≠ MvPolynomial.eval ![1, 0] T := by
          simp [T, s, w]
        have ha₁T : Polynomial.aeval T a₁ = (1 + w ^ 2) * Q := by
          rw [hã, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
          simp only [T, Q]
          ring
        have hP01 : P 0 ^ 2 + P 1 ^ 2 = Polynomial.aeval T u := by
          rw [hu_eq, map_pow, ha₁T]
          simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          ring
        have hP2 : P 2 = Polynomial.aeval T b := rfl
        have hS0 : MvPolynomial.aeval P S = 0 := aeval_surfaceEquation_eq_zero_of_T hprop.1 hP01 hP2
        have hT_mem : ι T ∈ ratField P := T_mem_ratField hprop ⟨![0, 0], ![1, 0], hT_nc⟩ hP01 hP2
        have hQ_ne : Q ≠ 0 := by
          refine mul_ne_zero (MvPolynomial.X_ne_zero 0) ?_
          exact polynomial_aeval_ne_zero_of_nonconst ã hã_ne ![0, 0] ![1, 0] hT_nc
        have hdenw_ne : Polynomial.aeval T a₁ + P 0 ≠ 0 := by
          have : Polynomial.aeval T a₁ + P 0 = 2 * Q := by
            rw [ha₁T]; simp only [P, Matrix.cons_val_zero]; ring
          rw [this]
          exact mul_ne_zero two_ne_zero hQ_ne
        have ha₁T_mem : ι (Polynomial.aeval T a₁) ∈ ratField P := mem_ratField_poly_aeval P hT_mem a₁
        have hw_mem : ι w ∈ ratField P := by
          refine mem_ratField_of_mul_eq P hdenw_ne
            (by rw [map_add]; exact (ratField P).add_mem ha₁T_mem (mem_ratField_P P 0))
            (mem_ratField_P P 1) ?_
          rw [ha₁T]
          simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          ring
        have h1w2_ne : (1 : Polys ℝ 2) + w ^ 2 ≠ 0 := by
          intro h0
          have := congrArg (MvPolynomial.eval ![0, 0]) h0
          simp [w] at this
        have hs_mem : ι s ∈ ratField P := by
          refine mem_ratField_of_mul_eq P h1w2_ne
            (by rw [map_add, map_one, map_pow]; exact (ratField P).add_mem (ratField P).one_mem ((ratField P).pow_mem hw_mem 2))
            (by rw [map_sub]; exact (ratField P).sub_mem hT_mem (mem_ratField_C P α)) ?_
          simp only [T]; ring
        have hinv : ∀ i : Fin 2, ∃ num den : Polys ℝ 3,
            MvPolynomial.aeval P den ≠ 0 ∧
            MvPolynomial.aeval P num = MvPolynomial.X i * MvPolynomial.aeval P den := by
          intro i
          fin_cases i
          · exact proper_of_X_mem_ratField P hs_mem
          · exact proper_of_X_mem_ratField P hw_mem
        exact ⟨P, parametrizes_of_prime_and_proper hSprime hS0 hinv, hinv⟩
      · -- `a₁` has no real roots: factor out a quadratic `(X - α)^2 + β^2`
        push_neg at ha_real
        obtain ⟨α, β, hβ, ã, hã⟩ := exists_quadratic_dvd_of_no_real_roots a₁ ha₁_deg ha_real
        have hã_ne : ã ≠ 0 := fun h => ha₁_ne (by rw [hã, h, mul_zero])
        let T : Polys ℝ 2 := MvPolynomial.C α + MvPolynomial.C β * w + s * (1 + w ^ 2)
        let K₀ : Polys ℝ 2 := MvPolynomial.C (β ^ 2) + 2 * MvPolynomial.C β * s * w + s ^ 2 * (1 + w ^ 2)
        let Q : Polys ℝ 2 := K₀ * Polynomial.aeval T ã
        let P : Fin 3 → Polys ℝ 2 := ![(1 - w ^ 2) * Q, 2 * w * Q, Polynomial.aeval T b]
        have hT_nc : MvPolynomial.eval ![0, 0] T ≠ MvPolynomial.eval ![1, 0] T := by
          simp [T, s, w]
        have ha₁T : Polynomial.aeval T a₁ = (1 + w ^ 2) * Q := by
          rw [hã, map_mul, map_add, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
            Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
          simp only [T, Q, K₀, map_pow]
          ring
        have hP01 : P 0 ^ 2 + P 1 ^ 2 = Polynomial.aeval T u := by
          rw [hu_eq, map_pow, ha₁T]
          simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          ring
        have hP2 : P 2 = Polynomial.aeval T b := rfl
        have hS0 : MvPolynomial.aeval P S = 0 := aeval_surfaceEquation_eq_zero_of_T hprop.1 hP01 hP2
        have hT_mem : ι T ∈ ratField P := T_mem_ratField hprop ⟨![0, 0], ![1, 0], hT_nc⟩ hP01 hP2
        have hK₀_ne : K₀ ≠ 0 := by
          intro h0
          have := congrArg (MvPolynomial.eval ![0, 0]) h0
          simp [K₀, s, w] at this
          exact hβ this
        have hQ_ne : Q ≠ 0 :=
          mul_ne_zero hK₀_ne (polynomial_aeval_ne_zero_of_nonconst ã hã_ne ![0, 0] ![1, 0] hT_nc)
        have hdenw_ne : Polynomial.aeval T a₁ + P 0 ≠ 0 := by
          have : Polynomial.aeval T a₁ + P 0 = 2 * Q := by
            rw [ha₁T]; simp only [P, Matrix.cons_val_zero]; ring
          rw [this]
          exact mul_ne_zero two_ne_zero hQ_ne
        have ha₁T_mem : ι (Polynomial.aeval T a₁) ∈ ratField P := mem_ratField_poly_aeval P hT_mem a₁
        have hw_mem : ι w ∈ ratField P := by
          refine mem_ratField_of_mul_eq P hdenw_ne
            (by rw [map_add]; exact (ratField P).add_mem ha₁T_mem (mem_ratField_P P 0))
            (mem_ratField_P P 1) ?_
          rw [ha₁T]
          simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          ring
        have h1w2_ne : (1 : Polys ℝ 2) + w ^ 2 ≠ 0 := by
          intro h0
          have := congrArg (MvPolynomial.eval ![0, 0]) h0
          simp [w] at this
        have hs_mem : ι s ∈ ratField P := by
          refine mem_ratField_of_mul_eq P (h := T - MvPolynomial.C α - MvPolynomial.C β * w) h1w2_ne
            (by rw [map_add, map_one, map_pow]; exact (ratField P).add_mem (ratField P).one_mem ((ratField P).pow_mem hw_mem 2))
            (by
              rw [map_sub, map_sub, map_mul]
              exact (ratField P).sub_mem ((ratField P).sub_mem hT_mem (mem_ratField_C P α))
                ((ratField P).mul_mem (mem_ratField_C P β) hw_mem)) ?_
          simp only [T]; ring
        have hinv : ∀ i : Fin 2, ∃ num den : Polys ℝ 3,
            MvPolynomial.aeval P den ≠ 0 ∧
            MvPolynomial.aeval P num = MvPolynomial.X i * MvPolynomial.aeval P den := by
          intro i
          fin_cases i
          · exact proper_of_X_mem_ratField P hs_mem
          · exact proper_of_X_mem_ratField P hw_mem
        exact ⟨P, parametrizes_of_prime_and_proper hSprime hS0 hinv, hinv⟩
    · -- Subcase 1b(ii): `p > 0` everywhere and `p.natDegree ≥ 1`
      obtain ⟨α, β, hβ, q, hq⟩ := exists_quadratic_dvd_of_no_real_roots p (by omega) hhas
      have hq_pos : ∀ x : ℝ, 0 < q.eval x := by
        intro x
        have hpx := hp_pos x
        rw [hq, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C] at hpx
        exact pos_of_mul_pos_right hpx (by positivity : (0 : ℝ) ≤ (x - α) ^ 2 + β ^ 2)
      have hq_ne : q ≠ 0 := fun h => by have := hq_pos 0; simp [h] at this
      obtain ⟨u₀, v₀, huv₀⟩ := exists_sq_add_sq_of_pos q hq_pos
      let T : Polys ℝ 2 := MvPolynomial.C α + MvPolynomial.C β * w + s * (1 + w ^ 2)
      let E : Polys ℝ 2 := MvPolynomial.C β * w + s * (w ^ 2 - 1)
      let G : Polys ℝ 2 := MvPolynomial.C β + 2 * s * w
      let aT := Polynomial.aeval T a
      let u₀T := Polynomial.aeval T u₀
      let v₀T := Polynomial.aeval T v₀
      let P : Fin 3 → Polys ℝ 2 := ![aT * (E * u₀T - G * v₀T), aT * (E * v₀T + G * u₀T), Polynomial.aeval T b]
      have hT_nc : MvPolynomial.eval ![0, 0] T ≠ MvPolynomial.eval ![1, 0] T := by
        simp [T, s, w]
      have hEG : E ^ 2 + G ^ 2 = (T - MvPolynomial.C α) ^ 2 + MvPolynomial.C (β ^ 2) := by
        simp only [E, G, T, map_pow]; ring
      have hP01 : P 0 ^ 2 + P 1 ^ 2 = Polynomial.aeval T u := by
        have hpT : Polynomial.aeval T p = (E ^ 2 + G ^ 2) * (u₀T ^ 2 + v₀T ^ 2) := by
          rw [hq, huv₀, map_mul, map_add, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
            Polynomial.aeval_C, MvPolynomial.algebraMap_eq, ← hEG,
            map_add, map_pow, map_pow]
        simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, u, map_mul, map_pow, hpT]
        change (aT * (E * u₀T - G * v₀T)) ^ 2 + (aT * (E * v₀T + G * u₀T)) ^ 2 =
          (E ^ 2 + G ^ 2) * (u₀T ^ 2 + v₀T ^ 2) * aT ^ 2
        ring
      have hP2 : P 2 = Polynomial.aeval T b := rfl
      have hS0 : MvPolynomial.aeval P S = 0 := aeval_surfaceEquation_eq_zero_of_T hprop.1 hP01 hP2
      have hT_mem : ι T ∈ ratField P := T_mem_ratField hprop ⟨![0, 0], ![1, 0], hT_nc⟩ hP01 hP2
      have hdenom_ne : aT * (u₀T ^ 2 + v₀T ^ 2) ≠ 0 := by
        have : aT * (u₀T ^ 2 + v₀T ^ 2) = Polynomial.aeval T (a * q) := by
          rw [huv₀, map_mul, map_add, map_pow, map_pow]
        rw [this]
        exact polynomial_aeval_ne_zero_of_nonconst (a * q) (mul_ne_zero ha_ne hq_ne) ![0, 0] ![1, 0] hT_nc
      have haT_mem : ι aT ∈ ratField P := mem_ratField_poly_aeval P hT_mem a
      have hu₀T_mem : ι u₀T ∈ ratField P := mem_ratField_poly_aeval P hT_mem u₀
      have hv₀T_mem : ι v₀T ∈ ratField P := mem_ratField_poly_aeval P hT_mem v₀
      have hP0_mem : ι (P 0) ∈ ratField P := mem_ratField_P P 0
      have hP1_mem : ι (P 1) ∈ ratField P := mem_ratField_P P 1
      have hdenom_mem : ι (aT * (u₀T ^ 2 + v₀T ^ 2)) ∈ ratField P := by
        simp only [map_mul, map_add, map_pow]
        exact (ratField P).mul_mem haT_mem ((ratField P).add_mem ((ratField P).pow_mem hu₀T_mem 2)
          ((ratField P).pow_mem hv₀T_mem 2))
      have hE_mem : ι E ∈ ratField P := by
        refine mem_ratField_of_mul_eq P (h := P 0 * u₀T + P 1 * v₀T) hdenom_ne hdenom_mem ?_ ?_
        · rw [map_add, map_mul, map_mul]
          exact (ratField P).add_mem ((ratField P).mul_mem hP0_mem hu₀T_mem)
            ((ratField P).mul_mem hP1_mem hv₀T_mem)
        · simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
      have hG_mem : ι G ∈ ratField P := by
        refine mem_ratField_of_mul_eq P (h := P 1 * u₀T - P 0 * v₀T) hdenom_ne hdenom_mem ?_ ?_
        · rw [map_sub, map_mul, map_mul]
          exact (ratField P).sub_mem ((ratField P).mul_mem hP1_mem hu₀T_mem)
            ((ratField P).mul_mem hP0_mem hv₀T_mem)
        · simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
      let dw : Polys ℝ 2 :=
        ((T - MvPolynomial.C α) ^ 2 + MvPolynomial.C (β ^ 2)) -
          (E * (T - MvPolynomial.C α) - G * MvPolynomial.C β)
      have hdw_ne : dw ≠ 0 := by
        intro h0
        have := congrArg (MvPolynomial.eval ![0, 0]) h0
        simp [dw, T, E, G, s, w] at this
        have : β ^ 2 = 0 := by linarith
        exact hβ (sq_eq_zero_iff.mp this)
      have hdw_mem : ι dw ∈ ratField P := by
        have hTa : ι T - ι (MvPolynomial.C α) ∈ ratField P :=
          (ratField P).sub_mem hT_mem (mem_ratField_C P α)
        simp only [dw, map_sub, map_add, map_pow, map_mul]
        exact (ratField P).sub_mem
          ((ratField P).add_mem ((ratField P).pow_mem hTa 2) ((ratField P).pow_mem (mem_ratField_C P β) 2))
          ((ratField P).sub_mem ((ratField P).mul_mem hE_mem hTa)
            ((ratField P).mul_mem hG_mem (mem_ratField_C P β)))
      have hw_mem : ι w ∈ ratField P := by
        have hTa : ι (T - MvPolynomial.C α) ∈ ratField P := by
          rw [map_sub]; exact (ratField P).sub_mem hT_mem (mem_ratField_C P α)
        refine mem_ratField_of_mul_eq P (h := E * MvPolynomial.C β + G * (T - MvPolynomial.C α)) hdw_ne hdw_mem ?_ ?_
        · rw [map_add, map_mul, map_mul]
          exact (ratField P).add_mem ((ratField P).mul_mem hE_mem (mem_ratField_C P β))
            ((ratField P).mul_mem hG_mem hTa)
        · simp only [dw, T, E, G, map_pow]; ring
      have h1w2_ne : (1 : Polys ℝ 2) + w ^ 2 ≠ 0 := by
        intro h0
        have := congrArg (MvPolynomial.eval ![0, 0]) h0
        simp [w] at this
      have hs_mem : ι s ∈ ratField P := by
        refine mem_ratField_of_mul_eq P (h := T - MvPolynomial.C α - MvPolynomial.C β * w) h1w2_ne
          (by rw [map_add, map_one, map_pow]; exact (ratField P).add_mem (ratField P).one_mem ((ratField P).pow_mem hw_mem 2))
          (by
            rw [map_sub, map_sub, map_mul]
            exact (ratField P).sub_mem ((ratField P).sub_mem hT_mem (mem_ratField_C P α))
              ((ratField P).mul_mem (mem_ratField_C P β) hw_mem)) ?_
        simp only [T]; ring
      have hinv : ∀ i : Fin 2, ∃ num den : Polys ℝ 3,
          MvPolynomial.aeval P den ≠ 0 ∧
          MvPolynomial.aeval P num = MvPolynomial.X i * MvPolynomial.aeval P den := by
        intro i
        fin_cases i
        · exact proper_of_X_mem_ratField P hs_mem
        · exact proper_of_X_mem_ratField P hw_mem
      exact ⟨P, parametrizes_of_prime_and_proper hSprime hS0 hinv, hinv⟩

/-! ### Section 8: Forward direction (`⇒`) -/

/-- Any polynomial `M(x, y, z)` decomposes as `A(x, x^2 + y^2, z) + y * B(x, x^2 + y^2, z)`. -/
private lemma exists_decompose_surface (M : Polys ℝ 3) :
    ∃ A B : Polys ℝ 3,
      M = MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2, MvPolynomial.X 2] A +
          MvPolynomial.X 1 *
          MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2, MvPolynomial.X 2] B := by
  let φ : Polys ℝ 3 →ₐ[ℝ] Polys ℝ 3 :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2, MvPolynomial.X 2]
  change ∃ A B : Polys ℝ 3, M = φ A + MvPolynomial.X 1 * φ B
  induction M using MvPolynomial.induction_on with
  | C c =>
    refine ⟨MvPolynomial.C c, 0, ?_⟩
    simp only [φ, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_zero, mul_zero, add_zero]
  | add M₁ M₂ h₁ h₂ =>
    rcases h₁ with ⟨A₁, B₁, h₁⟩
    rcases h₂ with ⟨A₂, B₂, h₂⟩
    refine ⟨A₁ + A₂, B₁ + B₂, ?_⟩
    rw [map_add, map_add, h₁, h₂]; ring
  | mul_X M₁ i h₁ =>
    rcases h₁ with ⟨A, B, h₁⟩
    match i with
    | 0 =>
      refine ⟨A * MvPolynomial.X 0, B * MvPolynomial.X 0, ?_⟩
      rw [h₁, map_mul, map_mul]
      have h0 : φ (MvPolynomial.X 0) = MvPolynomial.X 0 := by
        simp only [φ, MvPolynomial.aeval_X, Matrix.cons_val_zero]
      rw [h0]; ring
    | 1 =>
      refine ⟨(MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2) * B, A, ?_⟩
      rw [h₁, map_mul, map_sub, map_pow]
      have h0 : φ (MvPolynomial.X 0) = MvPolynomial.X 0 := by
        simp only [φ, MvPolynomial.aeval_X, Matrix.cons_val_zero]
      have h1 : φ (MvPolynomial.X 1) = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 := by
        simp only [φ, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [h0, h1]; ring
    | 2 =>
      refine ⟨A * MvPolynomial.X 2, B * MvPolynomial.X 2, ?_⟩
      rw [h₁, map_mul, map_mul]
      have h2 : φ (MvPolynomial.X 2) = MvPolynomial.X 2 := by
        simp only [φ, MvPolynomial.aeval_X, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [h2]; ring

/-- If `M : Polys ℝ 3` vanishes on the circles `x^2 + y^2 = u(t), z = b(t)` for all `t`
in a nonempty open interval where `u(t) > 0`, then `surfaceEquation F ∣ M`. -/
private lemma surfaceEquation_dvd_of_vanishes_on_interval {F : Polys ℝ 2} {u b : Polynomial ℝ}
    (hF : Parametrizes F ![toPoly1 u, toPoly1 b]) {M : Polys ℝ 3}
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂)
    (hu_pos : ∀ t ∈ Set.Ioo t₁ t₂, 0 < u.eval t)
    (hvan : ∀ t ∈ Set.Ioo t₁ t₂, ∀ x y : ℝ, x ^ 2 + y ^ 2 = u.eval t →
      MvPolynomial.eval ![x, y, b.eval t] M = 0) :
    surfaceEquation F ∣ M := by
  obtain ⟨A, B, hAB⟩ := exists_decompose_surface M
  let ψ := MvPolynomial.finSuccEquiv ℝ 2
  -- First prove `F ∣ coeff k (ψ A)` and `F ∣ coeff k (ψ B)` for all `k`
  have hdiv_part : ∀ (H : Polys ℝ 3),
      (∀ t ∈ Set.Ioo t₁ t₂, ∀ x : ℝ, |x| < Real.sqrt (u.eval t) →
        MvPolynomial.eval ![x, u.eval t, b.eval t] H = 0) →
      surfaceEquation F ∣
        MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2, MvPolynomial.X 2] H := by
    intro H hH
    let H₁ : Polynomial (Polys ℝ 2) := ψ H
    have hcoeff_dvd : ∀ k : ℕ, F ∣ H₁.coeff k := by
      intro k
      rw [← hF, aeval_toPoly1_eq_zero_iff]
      -- Show the univariate polynomial `aeval ![u, b] (H₁.coeff k)` vanishes on `(t₁, t₂)`
      let g : Polynomial ℝ := MvPolynomial.aeval ![u, b] (H₁.coeff k)
      by_contra hg_ne
      obtain ⟨t, htI, hgt⟩ := exists_mem_Ioo_eval_ne_zero g hg_ne ht₁₂
      -- For this fixed `t`, the univariate polynomial in `x` vanishes on `(-√u(t), √u(t))`
      let gx : Polynomial ℝ := H₁.map (MvPolynomial.eval ![u.eval t, b.eval t])
      have hgx_van : ∀ x ∈ Set.Ioo (-Real.sqrt (u.eval t)) (Real.sqrt (u.eval t)), gx.eval x = 0 := by
        intro x hx
        have hxabs : |x| < Real.sqrt (u.eval t) := abs_lt.mpr ⟨hx.1, hx.2⟩
        have h1 : gx.eval x = MvPolynomial.eval ![x, u.eval t, b.eval t] H := by
          have hev : ∀ q : Polys ℝ 3,
              ((ψ q).map (MvPolynomial.eval ![u.eval t, b.eval t])).eval x =
              MvPolynomial.eval ![x, u.eval t, b.eval t] q := by
            intro q
            induction q using MvPolynomial.induction_on with
            | C c =>
              have hC : ψ (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
                simp only [ψ, MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
              rw [hC, Polynomial.map_C, Polynomial.eval_C, MvPolynomial.eval_C, MvPolynomial.eval_C]
            | add q₁ q₂ hq₁ hq₂ => rw [map_add, Polynomial.map_add, Polynomial.eval_add, map_add, hq₁, hq₂]
            | mul_X q₁ j hq₁ =>
              match j with
              | 0 =>
                rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, map_mul, hq₁]
                simp only [ψ, MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.eval_X,
                  MvPolynomial.eval_X, Matrix.cons_val_zero]
              | 1 =>
                rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, map_mul, hq₁]
                have h1 : ψ (MvPolynomial.X (Fin.succ (0 : Fin 2))) = Polynomial.C (MvPolynomial.X (0 : Fin 2)) :=
                  MvPolynomial.finSuccEquiv_X_succ (R := ℝ) (n := 2) (j := (0 : Fin 2))
                change MvPolynomial.eval ![x, u.eval t, b.eval t] q₁ *
                    ((ψ (MvPolynomial.X (Fin.succ (0 : Fin 2)))).map (MvPolynomial.eval ![u.eval t, b.eval t])).eval x =
                  MvPolynomial.eval ![x, u.eval t, b.eval t] q₁ * MvPolynomial.eval ![x, u.eval t, b.eval t] (MvPolynomial.X (1 : Fin 3))
                rw [h1, Polynomial.map_C, Polynomial.eval_C, MvPolynomial.eval_X, MvPolynomial.eval_X]
                rfl
              | 2 =>
                rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, map_mul, hq₁]
                have h2 : ψ (MvPolynomial.X (Fin.succ (1 : Fin 2))) = Polynomial.C (MvPolynomial.X (1 : Fin 2)) :=
                  MvPolynomial.finSuccEquiv_X_succ (R := ℝ) (n := 2) (j := (1 : Fin 2))
                change MvPolynomial.eval ![x, u.eval t, b.eval t] q₁ *
                    ((ψ (MvPolynomial.X (Fin.succ (1 : Fin 2)))).map (MvPolynomial.eval ![u.eval t, b.eval t])).eval x =
                  MvPolynomial.eval ![x, u.eval t, b.eval t] q₁ * MvPolynomial.eval ![x, u.eval t, b.eval t] (MvPolynomial.X (2 : Fin 3))
                rw [h2, Polynomial.map_C, Polynomial.eval_C, MvPolynomial.eval_X, MvPolynomial.eval_X]
                rfl
          exact hev H
        rw [h1]
        exact hH t htI x hxabs
      have hgx_zero : gx = 0 := by
        by_contra hne
        have hsqrt : 0 < Real.sqrt (u.eval t) := Real.sqrt_pos.mpr (hu_pos t htI)
        obtain ⟨x, hxI, hxn⟩ := exists_mem_Ioo_eval_ne_zero gx hne
          (a := -Real.sqrt (u.eval t)) (b := Real.sqrt (u.eval t)) (by linarith)
        exact hxn (hgx_van x hxI)
      have hck : gx.coeff k = 0 := by rw [hgx_zero, Polynomial.coeff_zero]
      have hgk : g.eval t = gx.coeff k := by
        simp only [gx, Polynomial.coeff_map, g]
        generalize H₁.coeff k = c
        induction c using MvPolynomial.induction_on with
        | C r => simp only [MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.eval_C, MvPolynomial.eval_C]
        | add c₁ c₂ hc₁ hc₂ => rw [map_add, Polynomial.eval_add, map_add, hc₁, hc₂]
        | mul_X c₁ j hc₁ =>
          match j with
          | 0 =>
            simp only [map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X,
              Matrix.cons_val_zero, hc₁]
          | 1 =>
            simp only [map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X,
              Matrix.cons_val_one, Matrix.cons_val_zero, hc₁]
      exact hgt (hgk.trans hck)
    -- Reconstruct `H` from `H₁.as_sum_range`
    have hH_sum : H = ∑ k ∈ Finset.range (H₁.natDegree + 1),
        MvPolynomial.X (0 : Fin 3) ^ k *
          (MvPolynomial.finSuccEquiv ℝ 2).symm (Polynomial.C (H₁.coeff k)) := by
      apply (MvPolynomial.finSuccEquiv ℝ 2).injective
      simp only [map_sum, map_mul, map_pow, MvPolynomial.finSuccEquiv_X_zero,
        AlgEquiv.apply_symm_apply]
      conv_lhs => change H₁; rw [H₁.as_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hH_sum, map_sum]
    refine Finset.dvd_sum fun k _ => ?_
    rw [map_mul]
    refine dvd_mul_of_dvd_right ?_ _
    have hlift : ∀ c : Polys ℝ 2,
        MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2, MvPolynomial.X 2]
          ((MvPolynomial.finSuccEquiv ℝ 2).symm (Polynomial.C c)) = surfaceEquation c := by
      intro c
      induction c using MvPolynomial.induction_on with
      | C r =>
        have hCr : (MvPolynomial.finSuccEquiv ℝ 2).symm (Polynomial.C (MvPolynomial.C r)) = MvPolynomial.C r := by
          simpa [RingHom.comp_apply] using
            RingHom.congr_fun (MvPolynomial.finSuccEquiv_comp_C_eq_C (R := ℝ) 2) r
        rw [hCr]
        simp only [surfaceEquation, MvPolynomial.aeval_C]
      | add c₁ c₂ hc₁ hc₂ =>
        simp only [surfaceEquation] at hc₁ hc₂ ⊢
        rw [map_add, map_add, map_add, map_add, hc₁, hc₂]
      | mul_X c₁ j hc₁ =>
        match j with
        | 0 =>
          have hX : (MvPolynomial.finSuccEquiv ℝ 2).symm (Polynomial.C (MvPolynomial.X (0 : Fin 2))) =
              MvPolynomial.X (1 : Fin 3) := by
            apply (MvPolynomial.finSuccEquiv ℝ 2).injective
            rw [AlgEquiv.apply_symm_apply]
            exact (MvPolynomial.finSuccEquiv_X_succ (R := ℝ) (n := 2) (j := (0 : Fin 2))).symm
          rw [map_mul, map_mul, map_mul, hX, hc₁, surfaceEquation_mul]
          simp only [surfaceEquation, MvPolynomial.aeval_X, Matrix.cons_val_one,
            Matrix.cons_val_zero]
        | 1 =>
          have hX : (MvPolynomial.finSuccEquiv ℝ 2).symm (Polynomial.C (MvPolynomial.X (1 : Fin 2))) =
              MvPolynomial.X (2 : Fin 3) := by
            apply (MvPolynomial.finSuccEquiv ℝ 2).injective
            rw [AlgEquiv.apply_symm_apply]
            exact (MvPolynomial.finSuccEquiv_X_succ (R := ℝ) (n := 2) (j := (1 : Fin 2))).symm
          rw [map_mul, map_mul, map_mul, hX, hc₁, surfaceEquation_mul]
          simp only [surfaceEquation, MvPolynomial.aeval_X, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero]
    rw [hlift]
    exact surfaceEquation_dvd_surfaceEquation (hcoeff_dvd k)
  have hAB_van : ∀ t ∈ Set.Ioo t₁ t₂, ∀ x : ℝ, |x| < Real.sqrt (u.eval t) →
      MvPolynomial.eval ![x, u.eval t, b.eval t] A = 0 ∧
      MvPolynomial.eval ![x, u.eval t, b.eval t] B = 0 := by
    intro t htI x hx
    have hsq_lt : x ^ 2 < u.eval t := by
      have h0 : 0 ≤ u.eval t := (hu_pos t htI).le
      nlinarith [sq_abs x, Real.sq_sqrt h0, abs_nonneg x]
    let y : ℝ := Real.sqrt (u.eval t - x ^ 2)
    have hy_pos : 0 < y := Real.sqrt_pos.mpr (by linarith)
    have hxy : x ^ 2 + y ^ 2 = u.eval t := by
      dsimp only [y]; rw [Real.sq_sqrt (by linarith)]; ring
    have hxy' : x ^ 2 + (-y) ^ 2 = u.eval t := by rw [neg_sq]; exact hxy
    have hplus := hvan t htI x y hxy
    have hminus := hvan t htI x (-y) hxy'
    have hev_comp : ∀ (H : Polys ℝ 3) (y₀ : ℝ), x ^ 2 + y₀ ^ 2 = u.eval t →
        MvPolynomial.eval ![x, y₀, b.eval t]
          (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2, MvPolynomial.X 2] H) =
        MvPolynomial.eval ![x, u.eval t, b.eval t] H := by
      intro H y₀ hy₀
      induction H using MvPolynomial.induction_on with
      | C c => simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
      | add H₁ H₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
      | mul_X H₁ j h₁ =>
        match j with
        | 0 =>
          rw [map_mul, map_mul, map_mul, h₁]
          simp only [MvPolynomial.aeval_X, MvPolynomial.eval_X, Matrix.cons_val_zero]
        | 1 =>
          rw [map_mul, map_mul, map_mul, h₁]
          simp only [MvPolynomial.aeval_X, map_add, map_pow, MvPolynomial.eval_X,
            Matrix.cons_val_one, Matrix.cons_val_zero, hy₀]
        | 2 =>
          rw [map_mul, map_mul, map_mul, h₁]
          simp only [MvPolynomial.aeval_X, MvPolynomial.eval_X, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero]
    rw [hAB, map_add, map_mul, MvPolynomial.eval_X, hev_comp A y hxy, hev_comp B y hxy] at hplus
    rw [hAB, map_add, map_mul, MvPolynomial.eval_X, hev_comp A (-y) hxy', hev_comp B (-y) hxy'] at hminus
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hplus hminus
    constructor
    · linarith
    · have : 2 * y * MvPolynomial.eval ![x, u.eval t, b.eval t] B = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
  rw [hAB]
  exact dvd_add (hdiv_part A fun t ht x hx => (hAB_van t ht x hx).1)
    (dvd_mul_of_dvd_right (hdiv_part B fun t ht x hx => (hAB_van t ht x hx).2) _)

/-- A nonconstant real polynomial in 2 variables has unbounded values on `ℝ^2`. -/
private lemma unbounded_of_nonconst {T : Polys ℝ 2} (htd : 1 ≤ T.totalDegree) (M : ℝ) :
    ∃ x : Fin 2 → ℝ, M < |MvPolynomial.eval x T| := by
  obtain ⟨v, hv⟩ := exists_pderiv_ne_zero htd
  -- Separate variable `v` using `renameEquiv (swap 0 v)` and `finSuccEquiv`
  let σ := Equiv.swap (0 : Fin 2) v
  let e := (MvPolynomial.renameEquiv ℝ σ).trans (MvPolynomial.finSuccEquiv ℝ 1)
  let T₁ : Polynomial (Polys ℝ 1) := e T
  have hT₁_deg : 1 ≤ T₁.natDegree := by
    by_contra h0
    have hdz : T₁.natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hdz
    have hpre : T = (MvPolynomial.renameEquiv ℝ σ).symm
        ((MvPolynomial.finSuccEquiv ℝ 1).symm (Polynomial.C (T₁.coeff 0))) := by
      apply e.injective
      simpa [e, T₁] using hC
    rw [hpre] at hv
    exact hv (pderiv_finSucc_C_zero v (T₁.coeff 0))
  have hlc_ne : T₁.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun h => by simp [h] at hT₁_deg)
  -- Pick `c₀ : ℝ` where `T₁.leadingCoeff` (in `Polys ℝ 1`) does not vanish
  have ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, MvPolynomial.eval ![c₀] T₁.leadingCoeff ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hlc_ne
    apply MvPolynomial.funext
    intro x
    have hx : x = ![x 0] := by ext i; fin_cases i; rfl
    rw [hx]
    exact hall (x 0)
  let g : Polynomial ℝ := T₁.map (MvPolynomial.eval ![c₀])
  have hg_deg : 0 < g.degree := by
    have hnat : g.natDegree = T₁.natDegree :=
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (by simpa using hc₀)
    exact Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
  have htend := Polynomial.abs_tendsto_atTop g hg_deg
  obtain ⟨s₀, hs₀⟩ := (Filter.tendsto_atTop.mp htend (M + 1)).exists
  have hev_g : ∀ s : ℝ, g.eval s = MvPolynomial.eval (fun i => if i = v then s else c₀) T := by
    intro s
    have hgen : ∀ f : Polys ℝ 2,
        ((e f).map (MvPolynomial.eval ![c₀])).eval s =
        MvPolynomial.eval (fun i => if i = v then s else c₀) f := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C a =>
        have hC : e (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
          simp only [e, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C,
            MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
        rw [hC, Polynomial.map_C, Polynomial.eval_C, MvPolynomial.eval_C, MvPolynomial.eval_C]
      | add f₁ f₂ h₁ h₂ => rw [map_add, Polynomial.map_add, Polynomial.eval_add, map_add, h₁, h₂]
      | mul_X f₁ j hj =>
        rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, map_mul, hj, MvPolynomial.eval_X]
        congr 1
        by_cases hjv : j = v
        · subst hjv
          have hσv : σ j = 0 := Equiv.swap_apply_right 0 j
          simp only [e, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
            hσv, MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.eval_X, ↓reduceIte]
        · have hσj : σ j = 1 := by
            fin_cases v <;> fin_cases j <;> simp [σ] at hjv ⊢
          have hX1 : MvPolynomial.finSuccEquiv ℝ 1 (MvPolynomial.X (Fin.succ (0 : Fin 1))) =
              Polynomial.C (MvPolynomial.X (0 : Fin 1)) :=
            MvPolynomial.finSuccEquiv_X_succ (R := ℝ) (n := 1) (j := (0 : Fin 1))
          have hσj' : σ j = Fin.succ (0 : Fin 1) := hσj
          simp only [e, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
            hσj', hX1, Polynomial.map_C, Polynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
            hjv, ↓reduceIte]
    exact hgen T
  refine ⟨fun i => if i = v then s₀ else c₀, ?_⟩
  rw [← hev_g s₀]
  linarith

private lemma forward_direction {F : Polys ℝ 2} {p a b : Polynomial ℝ}
    (hp : Squarefree p)
    (hprop : ProperParametrizes F ![toPoly1 (p * a ^ 2), toPoly1 b])
    (hC : ∃ P : Fin 3 → Polys ℂ 2,
      Parametrizes (MvPolynomial.map (algebraMap ℝ ℂ) (surfaceEquation F)) P)
    (hreal : ∃ P : Fin 3 → Polys ℝ 2, ProperParametrizes (surfaceEquation F) P) :
    HasRealSurfacePoint (surfaceEquation F) ∧
      ∀ x y : ℝ, p.eval x = 0 → p.eval y = 0 → x = y := by
  let u := p * a ^ 2
  let S := surfaceEquation F
  have hFne : F ≠ 0 := curve_F_ne_zero hprop.1
  have hSne : S ≠ 0 := fun h => hFne ((surfaceEquation_eq_zero_iff F).mp h)
  have hu_deg : 1 ≤ u.natDegree := radius_nonconst_of_complex_param hprop.1 hC
  have hu_ne : u ≠ 0 := fun h => by simp [h] at hu_deg
  have ha_ne : a ≠ 0 := fun h => hu_ne (by simp [u, h])
  have hp_ne : p ≠ 0 := fun h => hu_ne (by simp [u, h])
  rcases hreal with ⟨P, hP_param, hP_inv⟩
  -- Part 1: `HasRealSurfacePoint S`
  have hpt : HasRealSurfacePoint S := by
    have hS_td : 1 ≤ S.totalDegree := by
      by_contra h0
      have hz : S.totalDegree = 0 := by omega
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hz
      have hc0 : S.coeff 0 ≠ 0 := fun hc => hSne (by rw [hz, hc, map_zero])
      exact parametrizes_not_isUnit hP_param (by change IsUnit S; rw [hz]; exact (IsUnit.mk0 _ hc0).map MvPolynomial.C)
    obtain ⟨i, hi⟩ := exists_pderiv_ne_zero hS_td
    have hndvd : ¬ S ∣ MvPolynomial.pderiv i S := by
      intro hd
      have hle := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hd hi
      have hlt := totalDegree_pderiv_lt i hS_td
      omega
    have hae_ne : MvPolynomial.aeval P (MvPolynomial.pderiv i S) ≠ 0 :=
      fun h => hndvd ((hP_param _).1 h)
    have ⟨pt, hpt_ne⟩ : ∃ pt : Fin 2 → ℝ, MvPolynomial.eval pt (MvPolynomial.aeval P (MvPolynomial.pderiv i S)) ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hae_ne (MvPolynomial.funext hall)
    refine ⟨fun j => MvPolynomial.eval pt (P j), ?_, i, ?_⟩
    · have h0 := congrArg (MvPolynomial.eval pt) (parametrizes_eval_self hP_param)
      rw [eval_aeval_eq, map_zero] at h0
      exact h0
    · rw [eval_aeval_eq] at hpt_ne
      exact hpt_ne
  refine ⟨hpt, ?_⟩
  -- Part 2: Construct the polynomial `T : Polys ℝ 2` with `u(T) = P 0 ^ 2 + P 1 ^ 2` and `b(T) = P 2`
  obtain ⟨num, den, hden_ne, hnum_eq⟩ := hprop.2 0
  let snum : Polys ℝ 3 := surfaceEquation num
  let sden : Polys ℝ 3 := surfaceEquation den
  have hD_ne : MvPolynomial.aeval P sden ≠ 0 := by
    intro h0
    have hdvd : surfaceEquation F ∣ surfaceEquation den := (hP_param sden).1 h0
    rw [surfaceEquation_dvd_iff] at hdvd
    exact hden_ne ((hprop.1 den).2 hdvd)
  let N : Polys ℝ 2 := MvPolynomial.aeval P snum
  let D : Polys ℝ 2 := MvPolynomial.aeval P sden
  let d := u.natDegree
  -- Algebraic relation: `D^d * (P 0^2 + P 1^2) = ∑ k, u_k * N^k * D^(d-k)`
  have hu_rel : (∑ k ∈ Finset.range (d + 1), MvPolynomial.C (u.coeff k) * N ^ k * D ^ (d - k)) =
      (P 0 ^ 2 + P 1 ^ 2) * D ^ d := by
    let Q : Polys ℝ 2 :=
      (∑ k ∈ Finset.range (d + 1), MvPolynomial.C (u.coeff k) * num ^ k * den ^ (d - k)) -
        MvPolynomial.X (0 : Fin 2) * den ^ d
    have hQ0 : MvPolynomial.aeval ![toPoly1 u, toPoly1 b] Q = 0 := by
      have hnum_eq' : MvPolynomial.aeval ![toPoly1 u, toPoly1 b] num =
          MvPolynomial.X (0 : Fin 1) * MvPolynomial.aeval ![toPoly1 u, toPoly1 b] den := hnum_eq
      simp only [Q, map_sub, map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, hnum_eq']
      have hterm : ∀ k ∈ Finset.range (d + 1),
          MvPolynomial.C (u.coeff k) * (MvPolynomial.X (0 : Fin 1) * MvPolynomial.aeval ![toPoly1 u, toPoly1 b] den) ^ k *
            MvPolynomial.aeval ![toPoly1 u, toPoly1 b] den ^ (d - k) =
          (MvPolynomial.C (u.coeff k) * MvPolynomial.X (0 : Fin 1) ^ k) *
            MvPolynomial.aeval ![toPoly1 u, toPoly1 b] den ^ d := by
        intro k hk
        have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [mul_pow, mul_assoc, mul_assoc, ← pow_add, Nat.add_sub_of_le hkd]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hsum : (∑ k ∈ Finset.range (d + 1),
          MvPolynomial.C (u.coeff k) * MvPolynomial.X (0 : Fin 1) ^ k) = toPoly1 u := by
        conv_rhs => rw [u.as_sum_range]
        simp [toPoly1, map_sum, MvPolynomial.algebraMap_eq]
        rfl
      rw [hsum, sub_self]
    have hSQ0 : MvPolynomial.aeval P (surfaceEquation Q) = 0 :=
      (hP_param _).2 (surfaceEquation_dvd_surfaceEquation ((hprop.1 Q).1 hQ0))
    have hSQ_exp : MvPolynomial.aeval P (surfaceEquation Q) =
        (∑ k ∈ Finset.range (d + 1), MvPolynomial.C (u.coeff k) * N ^ k * D ^ (d - k)) -
          (P 0 ^ 2 + P 1 ^ 2) * D ^ d := by
      simp only [Q, surfaceEquation_aeval, map_sub, map_sum, map_mul, map_pow,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
        Matrix.cons_val_zero]
      have hN' : MvPolynomial.aeval ![P 0 ^ 2 + P 1 ^ 2, P 2] num = N := (surfaceEquation_aeval P num).symm
      have hD' : MvPolynomial.aeval ![P 0 ^ 2 + P 1 ^ 2, P 2] den = D := (surfaceEquation_aeval P den).symm
      rw [hN', hD']
    exact sub_eq_zero.mp (hSQ_exp ▸ hSQ0)
  -- Since `Polys ℝ 2` is a UFD and `u` has degree `d ≥ 1` with unit leading coeff, `D ∣ N`
  have hD_dvd_N : D ∣ N := by
    let : StrongNormalizationMonoid (Polys ℝ 2) :=
      UniqueFactorizationMonoid.strongNormalizationMonoid
    let : NormalizedGCDMonoid (Polys ℝ 2) :=
      UniqueFactorizationMonoid.toNormalizedGCDMonoid (Polys ℝ 2)
    let g := gcd N D
    have hg0 : g ≠ 0 := fun h => hD_ne (zero_dvd_iff.mp (h ▸ gcd_dvd_right N D))
    obtain ⟨N₁, hN₁'⟩ := gcd_dvd_left N D
    obtain ⟨D₁, hD₁'⟩ := gcd_dvd_right N D
    have hN₁ : N = g * N₁ := hN₁'
    have hD₁ : D = g * D₁ := hD₁'
    have hD₁_ne : D₁ ≠ 0 := fun h => hD_ne (by show D = 0; rw [hD₁, h, mul_zero])
    have hD₁_unit : IsUnit D₁ := by
      by_contra hnu
      obtain ⟨π, hπ_irr, hπ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hD₁_ne
      have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
      -- Split off the `k = d` term from `hu_rel`
      have hsplit : (∑ k ∈ Finset.range (d + 1), MvPolynomial.C (u.coeff k) * N ^ k * D ^ (d - k)) =
          MvPolynomial.C u.leadingCoeff * N ^ d +
            ∑ k ∈ Finset.range d, MvPolynomial.C (u.coeff k) * N ^ k * D ^ (d - k) := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Polynomial.leadingCoeff, add_comm]
      rw [hsplit] at hu_rel
      -- Cancel `g^d`
      have hgd_ne : g ^ d ≠ 0 := pow_ne_zero d hg0
      have hcancel : MvPolynomial.C u.leadingCoeff * N₁ ^ d =
          D₁ * ((P 0 ^ 2 + P 1 ^ 2) * D₁ ^ (d - 1) -
            ∑ k ∈ Finset.range d, MvPolynomial.C (u.coeff k) * N₁ ^ k * D₁ ^ (d - 1 - k)) := by
        apply mul_left_cancel₀ hgd_ne
        have hlhs : g ^ d * (MvPolynomial.C u.leadingCoeff * N₁ ^ d) =
            MvPolynomial.C u.leadingCoeff * N ^ d := by
          rw [hN₁, mul_pow]; ring
        have hrhs1 : g ^ d * (D₁ * ((P 0 ^ 2 + P 1 ^ 2) * D₁ ^ (d - 1))) =
            (P 0 ^ 2 + P 1 ^ 2) * D ^ d := by
          rw [hD₁, mul_pow]
          have h1 : D₁ * D₁ ^ (d - 1) = D₁ ^ d := by
            rw [← pow_succ', Nat.sub_add_cancel hu_deg]
          calc g ^ d * (D₁ * ((P 0 ^ 2 + P 1 ^ 2) * D₁ ^ (d - 1)))
              = (P 0 ^ 2 + P 1 ^ 2) * (g ^ d * (D₁ * D₁ ^ (d - 1))) := by ring
            _ = (P 0 ^ 2 + P 1 ^ 2) * (g ^ d * D₁ ^ d) := by rw [h1]
        have hrhs2 : g ^ d * (D₁ * ∑ k ∈ Finset.range d,
              MvPolynomial.C (u.coeff k) * N₁ ^ k * D₁ ^ (d - 1 - k)) =
            ∑ k ∈ Finset.range d, MvPolynomial.C (u.coeff k) * N ^ k * D ^ (d - k) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkd : k < d := Finset.mem_range.mp hk
          rw [hN₁, hD₁, mul_pow, mul_pow]
          have hDpow : D₁ * D₁ ^ (d - 1 - k) = D₁ ^ (d - k) := by
            rw [← pow_succ', show d - 1 - k + 1 = d - k by omega]
          have hgpow : g ^ k * g ^ (d - k) = g ^ d := by
            rw [← pow_add, Nat.add_sub_of_le hkd.le]
          calc g ^ d * (D₁ * (MvPolynomial.C (u.coeff k) * N₁ ^ k * D₁ ^ (d - 1 - k)))
              = MvPolynomial.C (u.coeff k) * (N₁ ^ k * (D₁ * D₁ ^ (d - 1 - k))) * g ^ d := by ring
            _ = MvPolynomial.C (u.coeff k) * (N₁ ^ k * D₁ ^ (d - k)) * (g ^ k * g ^ (d - k)) := by
                rw [hDpow, hgpow]
            _ = MvPolynomial.C (u.coeff k) * (g ^ k * N₁ ^ k) * (g ^ (d - k) * D₁ ^ (d - k)) := by ring
        rw [mul_sub D₁, mul_sub (g ^ d), hlhs, hrhs1, hrhs2]
        exact eq_sub_of_add_eq hu_rel
      have hπ_dvd_lcN : π ∣ MvPolynomial.C u.leadingCoeff * N₁ ^ d :=
        dvd_trans hπ_dvd ⟨_, hcancel⟩
      have hlc_unit : IsUnit (MvPolynomial.C u.leadingCoeff : Polys ℝ 2) :=
        (IsUnit.mk0 _ (Polynomial.leadingCoeff_ne_zero.mpr hu_ne)).map MvPolynomial.C
      have hπ_dvd_N1d : π ∣ N₁ ^ d := (hπ_prime.dvd_or_dvd hπ_dvd_lcN).resolve_left (fun h => hπ_prime.not_unit (isUnit_of_dvd_unit h hlc_unit))
      have hπ_dvd_N1 : π ∣ N₁ := hπ_prime.dvd_of_dvd_pow hπ_dvd_N1d
      have hπg_dvd_N : g * π ∣ N := by rw [hN₁]; exact mul_dvd_mul_left g hπ_dvd_N1
      have hπg_dvd_D : g * π ∣ D := by rw [hD₁]; exact mul_dvd_mul_left g hπ_dvd
      have hπg_dvd_g : g * π ∣ g := dvd_gcd hπg_dvd_N hπg_dvd_D
      rcases hπg_dvd_g with ⟨w, hw⟩
      have hπw : π * w = 1 := mul_left_cancel₀ hg0 (by rw [← mul_assoc, ← hw, mul_one])
      exact hπ_prime.not_unit ⟨⟨π, w, hπw, mul_comm π w ▸ hπw⟩, rfl⟩
    rcases hD₁_unit with ⟨uD, huD⟩
    refine ⟨N₁ * (uD⁻¹ : (Polys ℝ 2)ˣ), ?_⟩
    rw [hN₁, hD₁, ← huD]
    have hinvD : (uD : Polys ℝ 2) * (uD⁻¹ : (Polys ℝ 2)ˣ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc g * N₁ = g * (N₁ * ((uD : Polys ℝ 2) * (uD⁻¹ : (Polys ℝ 2)ˣ))) := by rw [hinvD, mul_one]
      _ = g * (uD : Polys ℝ 2) * (N₁ * (uD⁻¹ : (Polys ℝ 2)ˣ)) := by ring
  obtain ⟨T, hNT⟩ := hD_dvd_N
  -- `u(T) = P 0^2 + P 1^2`
  have huT : Polynomial.aeval T u = P 0 ^ 2 + P 1 ^ 2 := by
    apply mul_right_cancel₀ (pow_ne_zero d hD_ne)
    rw [← hu_rel]
    conv_lhs => rw [u.as_sum_range, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, hNT, mul_pow]
    have hDpow : D ^ k * D ^ (d - k) = D ^ d := by rw [← pow_add, Nat.add_sub_of_le hkd]
    calc MvPolynomial.C (u.coeff k) * T ^ k * D ^ d
        = MvPolynomial.C (u.coeff k) * T ^ k * (D ^ k * D ^ (d - k)) := by rw [hDpow]
      _ = MvPolynomial.C (u.coeff k) * (D ^ k * T ^ k) * D ^ (d - k) := by ring
  -- `T` is nonconstant (`T.totalDegree ≥ 1`)
  have hT_td : 1 ≤ T.totalDegree := by
    by_contra h0
    have hz : T.totalDegree = 0 := by omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hz
    let c₀ : ℝ := T.coeff 0
    have hTc : T = MvPolynomial.C c₀ := hz
    -- Then `P 0^2 + P 1^2 = C (u.eval c₀)` and `P 2 = C (b.eval c₀)`
    have hP01_c : P 0 ^ 2 + P 1 ^ 2 = MvPolynomial.C (u.eval c₀) := by
      rw [← huT, hTc, poly_aeval_C]
    -- Also get `b(T) = P 2`
    let db := b.natDegree
    let Qb : Polys ℝ 2 :=
      (∑ k ∈ Finset.range (db + 1), MvPolynomial.C (b.coeff k) * num ^ k * den ^ (db - k)) -
        MvPolynomial.X (1 : Fin 2) * den ^ db
    have hQb0 : MvPolynomial.aeval ![toPoly1 u, toPoly1 b] Qb = 0 := by
      have hnum_eq' : MvPolynomial.aeval ![toPoly1 u, toPoly1 b] num =
          MvPolynomial.X (0 : Fin 1) * MvPolynomial.aeval ![toPoly1 u, toPoly1 b] den := hnum_eq
      simp only [Qb, map_sub, map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        MvPolynomial.algebraMap_eq, Matrix.cons_val_one, Matrix.cons_val_zero, hnum_eq']
      have hterm : ∀ k ∈ Finset.range (db + 1),
          MvPolynomial.C (b.coeff k) * (MvPolynomial.X (0 : Fin 1) * MvPolynomial.aeval ![toPoly1 u, toPoly1 b] den) ^ k *
            MvPolynomial.aeval ![toPoly1 u, toPoly1 b] den ^ (db - k) =
          (MvPolynomial.C (b.coeff k) * MvPolynomial.X (0 : Fin 1) ^ k) *
            MvPolynomial.aeval ![toPoly1 u, toPoly1 b] den ^ db := by
        intro k hk
        have hkd : k ≤ db := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [mul_pow, mul_assoc, mul_assoc, ← pow_add, Nat.add_sub_of_le hkd]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hsum : (∑ k ∈ Finset.range (db + 1),
          MvPolynomial.C (b.coeff k) * MvPolynomial.X (0 : Fin 1) ^ k) = toPoly1 b := by
        conv_rhs => rw [b.as_sum_range]
        simp [toPoly1, map_sum, MvPolynomial.algebraMap_eq]
        rfl
      rw [hsum, sub_self]
    have hSQb0 : MvPolynomial.aeval P (surfaceEquation Qb) = 0 :=
      (hP_param _).2 (surfaceEquation_dvd_surfaceEquation ((hprop.1 Qb).1 hQb0))
    have hb_rel : (∑ k ∈ Finset.range (db + 1), MvPolynomial.C (b.coeff k) * N ^ k * D ^ (db - k)) =
        P 2 * D ^ db := by
      have hSQb_exp : MvPolynomial.aeval P (surfaceEquation Qb) =
          (∑ k ∈ Finset.range (db + 1), MvPolynomial.C (b.coeff k) * N ^ k * D ^ (db - k)) -
            P 2 * D ^ db := by
        simp only [Qb, surfaceEquation_aeval, map_sub, map_sum, map_mul, map_pow,
          MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
          Matrix.cons_val_one, Matrix.cons_val_zero]
        have hN' : MvPolynomial.aeval ![P 0 ^ 2 + P 1 ^ 2, P 2] num = N := (surfaceEquation_aeval P num).symm
        have hD' : MvPolynomial.aeval ![P 0 ^ 2 + P 1 ^ 2, P 2] den = D := (surfaceEquation_aeval P den).symm
        rw [hN', hD']
      exact sub_eq_zero.mp (hSQb_exp ▸ hSQb0)
    have hP2_c : P 2 = MvPolynomial.C (b.eval c₀) := by
      apply mul_right_cancel₀ (pow_ne_zero db hD_ne)
      rw [← hb_rel, ← poly_aeval_C, ← hTc]
      conv_rhs => rw [b.as_sum_range, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkd : k ≤ db := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, hNT, mul_pow]
      have hDpow : D ^ k * D ^ (db - k) = D ^ db := by rw [← pow_add, Nat.add_sub_of_le hkd]
      calc MvPolynomial.C (b.coeff k) * (D ^ k * T ^ k) * D ^ (db - k)
          = MvPolynomial.C (b.coeff k) * T ^ k * (D ^ k * D ^ (db - k)) := by ring
        _ = MvPolynomial.C (b.coeff k) * T ^ k * D ^ db := by rw [hDpow]
    have hdvd1 : S ∣ MvPolynomial.X (0 : Fin 3) ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.C (u.eval c₀) := by
      rw [← hP_param]; simp [hP01_c]
    have hdvd2 : S ∣ MvPolynomial.X (2 : Fin 3) - MvPolynomial.C (b.eval c₀) := by
      rw [← hP_param]; simp [hP2_c]
    rcases hdvd2 with ⟨G, hG⟩
    have hGne : G ≠ 0 := by
      intro hG0
      rw [hG0, mul_zero] at hG
      have := congrArg (MvPolynomial.eval ![0, 0, b.eval c₀ + 1]) hG
      simp at this
    have hS_td : 1 ≤ S.totalDegree := by
      by_contra h1
      have hSz : S.totalDegree = 0 := by omega
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hSz
      have hSc : S.coeff 0 ≠ 0 := fun hc => hSne (by rw [hSz, hc, map_zero])
      exact parametrizes_not_isUnit hP_param (by change IsUnit S; rw [hSz]; exact (IsUnit.mk0 _ hSc).map MvPolynomial.C)
    have hlin_td : (MvPolynomial.X (2 : Fin 3) - MvPolynomial.C (b.eval c₀) : Polys ℝ 3).totalDegree ≤ 1 :=
      le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp [MvPolynomial.totalDegree_X]) (by simp))
    have hG_td0 : G.totalDegree = 0 := by
      have := congrArg MvPolynomial.totalDegree hG
      rw [MvPolynomial.totalDegree_mul_of_isDomain hSne hGne] at this
      omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hG_td0
    have hGc : G.coeff 0 ≠ 0 := fun hc => hGne (by rw [hG_td0, hc, map_zero])
    have hlin_dvd_S : (MvPolynomial.X (2 : Fin 3) - MvPolynomial.C (b.eval c₀)) ∣ S := by
      refine ⟨MvPolynomial.C (G.coeff 0)⁻¹, ?_⟩
      rw [hG, mul_assoc]
      conv_rhs => arg 2; arg 1; rw [hG_td0]
      rw [← map_mul, mul_inv_cancel₀ hGc, map_one, mul_one]
    have hlin_dvd_circ := dvd_trans hlin_dvd_S hdvd1
    rcases hlin_dvd_circ with ⟨W, hW⟩
    have htest := congrArg (MvPolynomial.eval ![Real.sqrt (|u.eval c₀| + 1), 0, b.eval c₀]) hW
    simp only [map_sub, map_add, map_pow, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, sub_self, zero_mul] at htest
    rw [Real.sq_sqrt (by positivity), zero_pow two_ne_zero, add_zero] at htest
    have : u.eval c₀ ≤ |u.eval c₀| := le_abs_self _
    linarith
  -- Step 3: `p(T(x)) ≥ 0` for ALL `x : Fin 2 → ℝ`
  have hpT_nonneg : ∀ x : Fin 2 → ℝ, 0 ≤ p.eval (MvPolynomial.eval x T) := by
    intro x
    by_contra hneg
    push_neg at hneg
    have ⟨y, hxy⟩ : ∃ y : Fin 2 → ℝ, MvPolynomial.eval y T ≠ MvPolynomial.eval x T := by
      obtain ⟨y, hy⟩ := unbounded_of_nonconst hT_td (|MvPolynomial.eval x T| + 1)
      refine ⟨y, fun heq => ?_⟩
      rw [heq] at hy; linarith
    let t₀ := MvPolynomial.eval x T
    let t₁ := MvPolynomial.eval y T
    have hcontp : ContinuousAt (fun t => p.eval t) t₀ := p.continuous.continuousAt
    obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp (hcontp.eventually (Iio_mem_nhds hneg))
    let γ : ℝ → ℝ := fun s => MvPolynomial.eval (fun i => (1 - s) * x i + s * y i) T
    have hcontγ : Continuous γ :=
      T.continuous_eval.comp (continuous_pi fun i => by fun_prop)
    have hγ0 : γ 0 = t₀ := by simp [γ, t₀]
    have hγ1 : γ 1 = t₁ := by simp [γ, t₁]
    -- Find a point `t_*` strictly between `t₀` and `t₁` within `δ` of `t₀` where `a(t_*) ≠ 0`
    have ⟨tstar, htstar_neg, htstar_a, htstar_im⟩ :
        ∃ tstar : ℝ, p.eval tstar < 0 ∧ a.eval tstar ≠ 0 ∧ ∃ z : Fin 2 → ℝ, MvPolynomial.eval z T = tstar := by
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · let lo := max t₁ (t₀ - δ / 2)
        have hlo_lt : lo < t₀ := max_lt hlt (by linarith)
        obtain ⟨tstar, htI, hta⟩ := exists_mem_Ioo_eval_ne_zero a ha_ne hlo_lt
        have hmem : tstar ∈ Set.Icc (γ 1) (γ 0) := by
          rw [hγ0, hγ1]
          exact ⟨le_trans (le_max_left _ _) htI.1.le, htI.2.le⟩
        obtain ⟨s, _, hs⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcontγ.continuousOn hmem
        have hp_lt : p.eval tstar < 0 := hδ (by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [htI.1, htI.2, le_max_right t₁ (t₀ - δ / 2)])
        exact ⟨tstar, hp_lt, hta, _, hs⟩
      · let hi := min t₁ (t₀ + δ / 2)
        have ht₀_lt : t₀ < hi := lt_min hgt (by linarith)
        obtain ⟨tstar, htI, hta⟩ := exists_mem_Ioo_eval_ne_zero a ha_ne ht₀_lt
        have hmem : tstar ∈ Set.Icc (γ 0) (γ 1) := by
          rw [hγ0, hγ1]
          exact ⟨htI.1.le, le_trans htI.2.le (min_le_left _ _)⟩
        obtain ⟨s, _, hs⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hcontγ.continuousOn hmem
        have hp_lt : p.eval tstar < 0 := hδ (by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [htI.1, htI.2, min_le_right t₁ (t₀ + δ / 2)])
        exact ⟨tstar, hp_lt, hta, _, hs⟩
    rcases htstar_im with ⟨z, hz⟩
    have hu_ev := congrArg (MvPolynomial.eval z) huT
    rw [eval_poly_aeval, hz] at hu_ev
    simp only [map_add, map_pow] at hu_ev
    have hnonneg : 0 ≤ u.eval tstar := by
      rw [hu_ev]; positivity
    have hneg_u : u.eval tstar < 0 := by
      simp only [u, Polynomial.eval_mul, Polynomial.eval_pow]
      exact mul_neg_of_neg_of_pos htstar_neg (sq_pos_of_ne_zero htstar_a)
    linarith
  -- Step 4: Density: for any nonempty open interval `(t₁, t₂)` on which `p > 0`, `T(ℝ^2)` intersects `(t₁, t₂)`
  obtain ⟨N₀, D₀, hD₀_ne, hND₀⟩ := hP_inv 0
  obtain ⟨N₁, D₁, hD₁_ne, hND₁⟩ := hP_inv 1
  have hT_hits : ∀ t₁ t₂ : ℝ, t₁ < t₂ → (∀ t ∈ Set.Ioo t₁ t₂, 0 < p.eval t) →
      ∃ z : Fin 2 → ℝ, MvPolynomial.eval z T ∈ Set.Ioo t₁ t₂ := by
    intro t₁ t₂ ht₁₂ hp_posI
    -- Shrink to a subinterval `(c₁, c₂) ⊆ (t₁, t₂)` where `a ≠ 0` (hence `u > 0`)
    obtain ⟨t₀, ht₀I, hta₀⟩ := exists_mem_Ioo_eval_ne_zero a ha_ne ht₁₂
    have hcont_a : ContinuousAt (fun t => a.eval t) t₀ := a.continuous.continuousAt
    obtain ⟨η, hηpos, hη⟩ := Metric.eventually_nhds_iff.mp (hcont_a.eventually (compl_singleton_mem_nhds hta₀))
    let δ := min (η / 2) (min ((t₀ - t₁) / 2) ((t₂ - t₀) / 2))
    have hδpos : 0 < δ := lt_min (half_pos hηpos) (lt_min (half_pos (by linarith [ht₀I.1])) (half_pos (by linarith [ht₀I.2])))
    have hc_sub : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), t ∈ Set.Ioo t₁ t₂ := by
      intro t ht
      have h1 : δ ≤ (t₀ - t₁) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have h2 : δ ≤ (t₂ - t₀) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      exact ⟨by linarith [ht.1, ht₀I.1], by linarith [ht.2, ht₀I.2]⟩
    have hu_pos_sub : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), 0 < u.eval t := by
      intro t ht
      have ha_t : a.eval t ≠ 0 := hη (by
        rw [Real.dist_eq, abs_lt]
        have h1 : δ ≤ η / 2 := min_le_left _ _
        constructor <;> linarith [ht.1, ht.2])
      simp only [u, Polynomial.eval_mul, Polynomial.eval_pow]
      exact mul_pos (hp_posI t (hc_sub t ht)) (sq_pos_of_ne_zero ha_t)
    let M : Polys ℝ 3 := D₀ * D₁ * sden
    have hM_ndvd : ¬ S ∣ M := by
      intro hd
      have h0 : MvPolynomial.aeval P M = 0 := (hP_param M).2 hd
      simp only [M, map_mul] at h0
      exact mul_ne_zero (mul_ne_zero hD₀_ne hD₁_ne) hD_ne h0
    -- So `M` cannot vanish on all circles over `(t₀ - δ, t₀ + δ)`
    have ⟨t, htI, x₁, y₁, hxy₁, hM_ne⟩ :
        ∃ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∃ x₁ y₁ : ℝ,
          x₁ ^ 2 + y₁ ^ 2 = u.eval t ∧ MvPolynomial.eval ![x₁, y₁, b.eval t] M ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hM_ndvd (surfaceEquation_dvd_of_vanishes_on_interval hprop.1 (by linarith : t₀ - δ < t₀ + δ)
        hu_pos_sub hall)
    let pt : Fin 3 → ℝ := ![x₁, y₁, b.eval t]
    have hD₀_pt : MvPolynomial.eval pt D₀ ≠ 0 := by
      intro h0; apply hM_ne; simp [M, pt, h0]
    have hD₁_pt : MvPolynomial.eval pt D₁ ≠ 0 := by
      intro h0; apply hM_ne; simp [M, pt, h0]
    have hsden_pt : MvPolynomial.eval pt sden ≠ 0 := by
      intro h0; apply hM_ne; simp [M, pt, h0]
    have hS_pt : MvPolynomial.eval pt S = 0 := by
      rw [surfaceEquation_eval]
      have : ![pt 0 ^ 2 + pt 1 ^ 2, pt 2] = ![u.eval t, b.eval t] := by
        ext j; fin_cases j <;> simp [pt, hxy₁]
      rw [this]
      have h0 := parametrizes_eval_self hprop.1
      rw [aeval_toPoly1_eq_zero_iff] at h0
      have hev := congrArg (Polynomial.eval t) h0
      have hcomm : ∀ q : Polys ℝ 2, (MvPolynomial.aeval ![u, b] q).eval t = MvPolynomial.eval ![u.eval t, b.eval t] q := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C c => simp only [MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.eval_C, MvPolynomial.eval_C]
        | add q₁ q₂ h₁ h₂ => rw [map_add, Polynomial.eval_add, map_add, h₁, h₂]
        | mul_X q₁ j h₁ =>
          match j with
          | 0 =>
            simp only [map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X,
              Matrix.cons_val_zero, h₁]
          | 1 =>
            simp only [map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X,
              Matrix.cons_val_one, Matrix.cons_val_zero, h₁]
      rw [hcomm, Polynomial.eval_zero] at hev
      exact hev
    -- Pull `pt` back to `z = (N₀(pt)/D₀(pt), N₁(pt)/D₁(pt))`
    let z : Fin 2 → ℝ := ![MvPolynomial.eval pt N₀ / MvPolynomial.eval pt D₀,
      MvPolynomial.eval pt N₁ / MvPolynomial.eval pt D₁]
    have hPz : ∀ j : Fin 3, MvPolynomial.eval z (P j) = pt j := by
      intro j
      let dj := (P j).totalDegree
      let E : Polys ℝ 3 :=
        (∑ m ∈ (P j).support,
          MvPolynomial.C (MvPolynomial.coeff m (P j)) *
            N₀ ^ (m 0) * D₀ ^ (dj - m 0) * N₁ ^ (m 1) * D₁ ^ (dj - m 1)) -
        MvPolynomial.X j * D₀ ^ dj * D₁ ^ dj
      have hE0 : MvPolynomial.aeval P E = 0 := by
        simp only [E, map_sub, map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, hND₀, hND₁]
        have hterm : ∀ m ∈ (P j).support,
            MvPolynomial.C (MvPolynomial.coeff m (P j)) *
              (MvPolynomial.X (0 : Fin 2) * MvPolynomial.aeval P D₀) ^ (m 0) *
              MvPolynomial.aeval P D₀ ^ (dj - m 0) *
              (MvPolynomial.X (1 : Fin 2) * MvPolynomial.aeval P D₁) ^ (m 1) *
              MvPolynomial.aeval P D₁ ^ (dj - m 1) =
            MvPolynomial.monomial m (MvPolynomial.coeff m (P j)) *
              (MvPolynomial.aeval P D₀ ^ dj * MvPolynomial.aeval P D₁ ^ dj) := by
          intro m hm
          have hm_le : m.sum (fun _ e => e) ≤ dj := MvPolynomial.le_totalDegree hm
          have hm_sum := fin2_finsupp_sum m
          have hm0 : m 0 ≤ dj := by omega
          have hm1 : m 1 ≤ dj := by omega
          have hmon : MvPolynomial.monomial m (MvPolynomial.coeff m (P j)) =
              MvPolynomial.C (MvPolynomial.coeff m (P j)) *
                MvPolynomial.X (0 : Fin 2) ^ (m 0) * MvPolynomial.X (1 : Fin 2) ^ (m 1) := by
            have hm_eq : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
              ext k; fin_cases k <;> simp
            conv_lhs => rw [MvPolynomial.monomial_eq]; arg 2; rw [hm_eq,
              Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
            simp only [Finsupp.prod_single_index, pow_zero]
            ring
          rw [hmon, mul_pow, mul_pow]
          have hd0 : MvPolynomial.aeval P D₀ ^ (m 0) * MvPolynomial.aeval P D₀ ^ (dj - m 0) =
              MvPolynomial.aeval P D₀ ^ dj := by rw [← pow_add, Nat.add_sub_of_le hm0]
          have hd1 : MvPolynomial.aeval P D₁ ^ (m 1) * MvPolynomial.aeval P D₁ ^ (dj - m 1) =
              MvPolynomial.aeval P D₁ ^ dj := by rw [← pow_add, Nat.add_sub_of_le hm1]
          calc MvPolynomial.C (MvPolynomial.coeff m (P j)) *
                (MvPolynomial.X 0 ^ (m 0) * MvPolynomial.aeval P D₀ ^ (m 0)) *
                MvPolynomial.aeval P D₀ ^ (dj - m 0) *
                (MvPolynomial.X 1 ^ (m 1) * MvPolynomial.aeval P D₁ ^ (m 1)) *
                MvPolynomial.aeval P D₁ ^ (dj - m 1)
              = MvPolynomial.C (MvPolynomial.coeff m (P j)) * MvPolynomial.X 0 ^ (m 0) *
                  MvPolynomial.X 1 ^ (m 1) *
                  ((MvPolynomial.aeval P D₀ ^ (m 0) * MvPolynomial.aeval P D₀ ^ (dj - m 0)) *
                   (MvPolynomial.aeval P D₁ ^ (m 1) * MvPolynomial.aeval P D₁ ^ (dj - m 1))) := by ring
            _ = MvPolynomial.C (MvPolynomial.coeff m (P j)) * MvPolynomial.X 0 ^ (m 0) *
                  MvPolynomial.X 1 ^ (m 1) *
                  (MvPolynomial.aeval P D₀ ^ dj * MvPolynomial.aeval P D₁ ^ dj) := by rw [hd0, hd1]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← MvPolynomial.as_sum]
        ring
      have hE_pt : MvPolynomial.eval pt E = 0 := by
        rcases (hP_param E).1 hE0 with ⟨W, hW⟩
        rw [hW, map_mul, hS_pt, zero_mul]
      have hpow_ne : MvPolynomial.eval pt D₀ ^ dj * MvPolynomial.eval pt D₁ ^ dj ≠ 0 :=
        mul_ne_zero (pow_ne_zero dj hD₀_pt) (pow_ne_zero dj hD₁_pt)
      apply mul_right_cancel₀ hpow_ne
      conv_lhs => rw [(P j).as_sum, map_sum, Finset.sum_mul]
      have hterm2 : ∀ m ∈ (P j).support,
          MvPolynomial.eval z (MvPolynomial.monomial m (MvPolynomial.coeff m (P j))) *
            (MvPolynomial.eval pt D₀ ^ dj * MvPolynomial.eval pt D₁ ^ dj) =
          MvPolynomial.coeff m (P j) *
            MvPolynomial.eval pt N₀ ^ (m 0) * MvPolynomial.eval pt D₀ ^ (dj - m 0) *
            MvPolynomial.eval pt N₁ ^ (m 1) * MvPolynomial.eval pt D₁ ^ (dj - m 1) := by
        intro m hm
        have hm_le : m.sum (fun _ e => e) ≤ dj := MvPolynomial.le_totalDegree hm
        have hm_sum := fin2_finsupp_sum m
        have hm0 : m 0 ≤ dj := by omega
        have hm1 : m 1 ≤ dj := by omega
        have hmon : MvPolynomial.eval z (MvPolynomial.monomial m (MvPolynomial.coeff m (P j))) =
            MvPolynomial.coeff m (P j) * (z 0) ^ (m 0) * (z 1) ^ (m 1) := by
          have hm_eq : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
            ext k; fin_cases k <;> simp
          conv_lhs => arg 2; rw [MvPolynomial.monomial_eq]; arg 2; rw [hm_eq,
            Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
          simp only [Finsupp.prod_single_index, pow_zero, map_mul, map_pow, MvPolynomial.eval_C,
            MvPolynomial.eval_X]
          ring
        rw [hmon]
        dsimp only [z]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_pow]
        have hd0 : MvPolynomial.eval pt D₀ ^ dj =
            MvPolynomial.eval pt D₀ ^ (m 0) * MvPolynomial.eval pt D₀ ^ (dj - m 0) := by
          rw [← pow_add, Nat.add_sub_of_le hm0]
        have hd1 : MvPolynomial.eval pt D₁ ^ dj =
            MvPolynomial.eval pt D₁ ^ (m 1) * MvPolynomial.eval pt D₁ ^ (dj - m 1) := by
          rw [← pow_add, Nat.add_sub_of_le hm1]
        rw [hd0, hd1]
        have h0' : MvPolynomial.eval pt D₀ ^ (m 0) ≠ 0 := pow_ne_zero _ hD₀_pt
        have h1' : MvPolynomial.eval pt D₁ ^ (m 1) ≠ 0 := pow_ne_zero _ hD₁_pt
        field_simp [h0', h1']
      rw [Finset.sum_congr rfl hterm2]
      have hE_eq : (∑ m ∈ (P j).support,
            MvPolynomial.coeff m (P j) *
              MvPolynomial.eval pt N₀ ^ (m 0) * MvPolynomial.eval pt D₀ ^ (dj - m 0) *
              MvPolynomial.eval pt N₁ ^ (m 1) * MvPolynomial.eval pt D₁ ^ (dj - m 1)) =
          pt j * MvPolynomial.eval pt D₀ ^ dj * MvPolynomial.eval pt D₁ ^ dj := by
        simpa [E, sub_eq_zero] using hE_pt
      rw [hE_eq, mul_assoc]
    -- Now prove `T(z) = t`
    have hTz : MvPolynomial.eval z T = t := by
      have hNT_z := congrArg (MvPolynomial.eval z) hNT
      simp only [N, D, map_mul, eval_aeval_eq] at hNT_z
      have hPz_fun : (fun j => MvPolynomial.eval z (P j)) = pt := funext hPz
      rw [hPz_fun] at hNT_z
      have hsnum_pt : MvPolynomial.eval pt snum = t * MvPolynomial.eval pt sden := by
        simp only [snum, sden, surfaceEquation_eval]
        have hvec : ![pt 0 ^ 2 + pt 1 ^ 2, pt 2] = ![u.eval t, b.eval t] := by
          ext j; fin_cases j <;> simp [pt, hxy₁]
        rw [hvec]
        have hnum_u : MvPolynomial.aeval ![u, b] num = Polynomial.X * MvPolynomial.aeval ![u, b] den := by
          have hnum_eq' : MvPolynomial.aeval ![toPoly1 u, toPoly1 b] num =
              MvPolynomial.X (0 : Fin 1) * MvPolynomial.aeval ![toPoly1 u, toPoly1 b] den := hnum_eq
          apply toPoly1_injective
          rw [← aeval_toPoly1_pair, hnum_eq']
          conv_rhs => rw [map_mul, ← aeval_toPoly1_pair]
          simp only [toPoly1, Polynomial.aeval_X]
        have hev := congrArg (Polynomial.eval t) hnum_u
        have hcomm : ∀ q : Polys ℝ 2,
            (MvPolynomial.aeval ![u, b] q).eval t = MvPolynomial.eval ![u.eval t, b.eval t] q := by
          intro q
          induction q using MvPolynomial.induction_on with
          | C c => simp only [MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.eval_C, MvPolynomial.eval_C]
          | add q₁ q₂ h₁ h₂ => rw [map_add, Polynomial.eval_add, map_add, h₁, h₂]
          | mul_X q₁ j h₁ =>
            match j with
            | 0 =>
              simp only [map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X,
                Matrix.cons_val_zero, h₁]
            | 1 =>
              simp only [map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X,
                Matrix.cons_val_one, Matrix.cons_val_zero, h₁]
        simpa [hcomm] using hev
      rw [hsnum_pt] at hNT_z
      exact mul_left_cancel₀ hsden_pt (by linarith)
    exact ⟨z, hTz.symm ▸ hc_sub t htI⟩
  -- Step 5: Derive contradiction if `p` has two distinct real roots `x ≠ y`
  intro x y hx hy
  by_contra hne
  let R : Finset ℝ := p.roots.toFinset
  have hxR : x ∈ R := by simp [R, Polynomial.mem_roots hp_ne, Polynomial.IsRoot, hx]
  have hyR : y ∈ R := by simp [R, Polynomial.mem_roots hp_ne, Polynomial.IsRoot, hy]
  have hR_ne : R.Nonempty := ⟨x, hxR⟩
  let rmin := R.min' hR_ne
  let rmax := R.max' hR_ne
  have hrmin_mem : rmin ∈ R := Finset.min'_mem R hR_ne
  have hrmax_mem : rmax ∈ R := Finset.max'_mem R hR_ne
  have hrmin_root : p.eval rmin = 0 := by
    have := hrmin_mem; simp only [R, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne] at this; exact this
  have hrmax_root : p.eval rmax = 0 := by
    have := hrmax_mem; simp only [R, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne] at this; exact this
  have hmin_lt_max : rmin < rmax := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact lt_of_le_of_lt (Finset.min'_le R x hxR) (lt_of_lt_of_le hlt (Finset.le_max' R y hyR))
    · exact lt_of_le_of_lt (Finset.min'_le R y hyR) (lt_of_lt_of_le hgt (Finset.le_max' R x hxR))
  -- No roots strictly below `rmin` or strictly above `rmax`
  have hno_left : ∀ t : ℝ, t < rmin → p.eval t ≠ 0 := by
    intro t ht h0
    have htR : t ∈ R := by simp [R, Polynomial.mem_roots hp_ne, Polynomial.IsRoot, h0]
    linarith [Finset.min'_le R t htR]
  have hno_right : ∀ t : ℝ, rmax < t → p.eval t ≠ 0 := by
    intro t ht h0
    have htR : t ∈ R := by simp [R, Polynomial.mem_roots hp_ne, Polynomial.IsRoot, h0]
    linarith [Finset.le_max' R t htR]
  -- Helper: constant sign on `(-∞, rmin)` and `(rmax, ∞)`
  have hleft_sign : (∀ t < rmin, 0 < p.eval t) ∨ (∀ t < rmin, p.eval t < 0) := by
    rcases lt_or_gt_of_ne (hno_left (rmin - 1) (by linarith)) with hneg | hpos
    · right
      intro t ht
      by_contra h
      push_neg at h
      have htpos : 0 < p.eval t := lt_of_le_of_ne h (hno_left t ht).symm
      rcases le_total (rmin - 1) t with hle | hle
      · obtain ⟨c, hcI, hc0⟩ := intermediate_value_Icc hle p.continuous.continuousOn ⟨hneg.le, htpos.le⟩
        exact hno_left c (lt_of_le_of_lt hcI.2 ht) hc0
      · obtain ⟨c, hcI, hc0⟩ := intermediate_value_Icc' hle p.continuous.continuousOn ⟨hneg.le, htpos.le⟩
        exact hno_left c (by linarith [hcI.2]) hc0
    · left
      intro t ht
      by_contra h
      push_neg at h
      have htneg : p.eval t < 0 := lt_of_le_of_ne h (hno_left t ht)
      rcases le_total (rmin - 1) t with hle | hle
      · obtain ⟨c, hcI, hc0⟩ := intermediate_value_Icc' hle p.continuous.continuousOn ⟨htneg.le, hpos.le⟩
        exact hno_left c (lt_of_le_of_lt hcI.2 ht) hc0
      · obtain ⟨c, hcI, hc0⟩ := intermediate_value_Icc hle p.continuous.continuousOn ⟨htneg.le, hpos.le⟩
        exact hno_left c (by linarith [hcI.2]) hc0
  have hright_sign : (∀ t, rmax < t → 0 < p.eval t) ∨ (∀ t, rmax < t → p.eval t < 0) := by
    rcases lt_or_gt_of_ne (hno_right (rmax + 1) (by linarith)) with hneg | hpos
    · right
      intro t ht
      by_contra h
      push_neg at h
      have htpos : 0 < p.eval t := lt_of_le_of_ne h (hno_right t ht).symm
      rcases le_total (rmax + 1) t with hle | hle
      · obtain ⟨c, hcI, hc0⟩ := intermediate_value_Icc hle p.continuous.continuousOn ⟨hneg.le, htpos.le⟩
        exact hno_right c (by linarith [hcI.1]) hc0
      · obtain ⟨c, hcI, hc0⟩ := intermediate_value_Icc' hle p.continuous.continuousOn ⟨hneg.le, htpos.le⟩
        exact hno_right c (lt_of_lt_of_le ht hcI.1) hc0
    · left
      intro t ht
      by_contra h
      push_neg at h
      have htneg : p.eval t < 0 := lt_of_le_of_ne h (hno_right t ht)
      rcases le_total (rmax + 1) t with hle | hle
      · obtain ⟨c, hcI, hc0⟩ := intermediate_value_Icc' hle p.continuous.continuousOn ⟨htneg.le, hpos.le⟩
        exact hno_right c (by linarith [hcI.1]) hc0
      · obtain ⟨c, hcI, hc0⟩ := intermediate_value_Icc hle p.continuous.continuousOn ⟨htneg.le, hpos.le⟩
        exact hno_right c (lt_of_lt_of_le ht hcI.1) hc0
  -- Helper: if `z₁, z₂` have `T(z₁) < tbad < T(z₂)` with `p(tbad) < 0`, contradiction via IVT
  have hbridge_contra : ∀ (z₁ z₂ : Fin 2 → ℝ) (tbad : ℝ),
      MvPolynomial.eval z₁ T < tbad → tbad < MvPolynomial.eval z₂ T → p.eval tbad < 0 → False := by
    intro z₁ z₂ tbad h1 h2 hbad
    let γ : ℝ → ℝ := fun s => MvPolynomial.eval (fun i => (1 - s) * z₁ i + s * z₂ i) T
    have hcont : Continuous γ := T.continuous_eval.comp (continuous_pi fun i => by fun_prop)
    have hγ0 : γ 0 = MvPolynomial.eval z₁ T := by simp [γ]
    have hγ1 : γ 1 = MvPolynomial.eval z₂ T := by simp [γ]
    have hmem : tbad ∈ Set.Icc (γ 0) (γ 1) := by rw [hγ0, hγ1]; exact ⟨h1.le, h2.le⟩
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hcont.continuousOn hmem
    have hnn := hpT_nonneg (fun i => (1 - s) * z₁ i + s * z₂ i)
    change 0 ≤ p.eval (γ s) at hnn
    rw [hs] at hnn
    linarith
  rcases hleft_sign with hLpos | hLneg
  · -- Case B: `p > 0` on `(-∞, rmin)`
    obtain ⟨δ₁, hδ₁pos, hδ₁lt, hchg₁⟩ := squarefree_sign_change hp hrmin_root (show 0 < (rmax - rmin) / 2 by linarith)
    have hneg_right_rmin : ∀ t ∈ Set.Ioo rmin (rmin + δ₁), p.eval t < 0 := by
      rcases hchg₁ with ⟨_, hlt⟩ | ⟨hrt, _⟩
      · exfalso
        have ht1 := hlt (rmin - δ₁ / 2) ⟨by linarith, by linarith⟩
        have ht2 := hLpos (rmin - δ₁ / 2) (by linarith)
        linarith
      · exact hrt
    obtain ⟨δ₂, hδ₂pos, hδ₂lt, hchg₂⟩ := squarefree_sign_change hp hrmax_root (show 0 < (rmax - rmin) / 2 by linarith)
    obtain ⟨a₂, b₂, ha₂b₂, ha₂_gt, hp_pos2⟩ :
        ∃ a₂ b₂ : ℝ, a₂ < b₂ ∧ rmin + δ₁ < a₂ ∧ ∀ t ∈ Set.Ioo a₂ b₂, 0 < p.eval t := by
      rcases hchg₂ with ⟨hrt, _⟩ | ⟨_, hlt⟩
      · exact ⟨rmax, rmax + δ₂, by linarith, by linarith, hrt⟩
      · exact ⟨rmax - δ₂, rmax, by linarith, by linarith, hlt⟩
    obtain ⟨z₁, hz₁⟩ := hT_hits (rmin - 1) rmin (by linarith) (fun t ht => hLpos t ht.2)
    obtain ⟨z₂, hz₂⟩ := hT_hits a₂ b₂ ha₂b₂ hp_pos2
    exact hbridge_contra z₁ z₂ (rmin + δ₁ / 2) (by linarith [hz₁.2]) (by linarith [hz₂.1])
      (hneg_right_rmin (rmin + δ₁ / 2) ⟨by linarith, by linarith⟩)
  · rcases hright_sign with hRpos | hRneg
    · -- Case C: `p > 0` on `(rmax, ∞)`
      obtain ⟨δ₂, hδ₂pos, hδ₂lt, hchg₂⟩ := squarefree_sign_change hp hrmax_root (show 0 < (rmax - rmin) / 2 by linarith)
      have hneg_left_rmax : ∀ t ∈ Set.Ioo (rmax - δ₂) rmax, p.eval t < 0 := by
        rcases hchg₂ with ⟨_, hlt⟩ | ⟨hrt, _⟩
        · exact hlt
        · exfalso
          have ht1 := hrt (rmax + δ₂ / 2) ⟨by linarith, by linarith⟩
          have ht2 := hRpos (rmax + δ₂ / 2) (by linarith)
          linarith
      obtain ⟨δ₁, hδ₁pos, hδ₁lt, hchg₁⟩ := squarefree_sign_change hp hrmin_root (show 0 < (rmax - rmin) / 2 by linarith)
      obtain ⟨a₁, b₁, ha₁b₁, hb₁_lt, hp_pos1⟩ :
          ∃ a₁ b₁ : ℝ, a₁ < b₁ ∧ b₁ < rmax - δ₂ ∧ ∀ t ∈ Set.Ioo a₁ b₁, 0 < p.eval t := by
        rcases hchg₁ with ⟨hrt, _⟩ | ⟨_, hlt⟩
        · exact ⟨rmin, rmin + δ₁, by linarith, by linarith, hrt⟩
        · exact ⟨rmin - δ₁, rmin, by linarith, by linarith, hlt⟩
      obtain ⟨z₁, hz₁⟩ := hT_hits a₁ b₁ ha₁b₁ hp_pos1
      obtain ⟨z₂, hz₂⟩ := hT_hits rmax (rmax + 1) (by linarith) (fun t ht => hRpos t ht.1)
      exact hbridge_contra z₁ z₂ (rmax - δ₂ / 2) (by linarith [hz₁.2]) (by linarith [hz₂.1])
        (hneg_left_rmax (rmax - δ₂ / 2) ⟨by linarith, by linarith⟩)
    · -- Case A: `p < 0` on both `(-∞, rmin)` and `(rmax, ∞)`, contradicting unboundedness of `T`
      let M := max |rmin| |rmax| + 1
      obtain ⟨z, hz⟩ := unbounded_of_nonconst hT_td M
      have hnn := hpT_nonneg z
      rcases lt_or_ge (MvPolynomial.eval z T) rmin with hlt | hge
      · linarith [hLneg (MvPolynomial.eval z T) hlt]
      · have hgt : rmax < MvPolynomial.eval z T := by
          have habs : M < |MvPolynomial.eval z T| := hz
          have h1 : |rmin| < M := by dsimp only [M]; linarith [le_max_left |rmin| |rmax|]
          have h2 : |rmax| < M := by dsimp only [M]; linarith [le_max_right |rmin| |rmax|]
          rcases le_or_gt 0 (MvPolynomial.eval z T) with hp0 | hn0
          · rw [abs_of_nonneg hp0] at habs
            linarith [le_abs_self rmax]
          · rw [abs_of_neg hn0] at habs
            linarith [neg_le_abs rmin]
        linarith [hRneg (MvPolynomial.eval z T) hgt]

end

end Sol_arxiv_2501_11976

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_11976.main := by
  intro F p a b hp hprop hC
  exact ⟨Sol_arxiv_2501_11976.forward_direction hp hprop hC,
    fun ⟨hpt, hroots⟩ => Sol_arxiv_2501_11976.backward_direction hp hprop hC hpt hroots⟩
