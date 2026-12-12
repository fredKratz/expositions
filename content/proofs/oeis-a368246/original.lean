import OMAStatements.S_oeis_a368246

/-!
# Proof of oeis-a368246: A368246(n) ~ exp(-γ) (n - 1)!

Conjugating `Equiv.Perm.decomposeFin` by index reversal maps inserting `0` to inserting `n` as
the largest element, giving the generating function
`∑_{σ ∈ S_n} X^(cycleMinSum σ) = X * ∏_{k=2}^n ((k - 1) + X^k)`.
Hence `a(n) / (n - 1)! = [X^(n - 1)] Q_n(X)` where `Q_n(X) = ∏_{k=2}^n (1 + X^k / (k - 1))`.

Approximating `1 - X` modulo `X^(n + 1)` by `∏_{k=1}^n E_{n, k}(X)` where `E_{D, k}` is the
degree-`D` Taylor polynomial of `exp(-X^k / k)`, we express `[X^(n - 1)] Q_n(X)` as the degree-`< n`
partial coefficient sum of `F_{n, n}(X) = Q_n(X) * ∏_{k=1}^n E_{n, k}(X)`. Elementary `ℓ¹` norm
estimates show the degree-`≥ n` tail sum of `F_{n, n}` vanishes as `n → ∞`, while
`F_{n, n}(1) = n * ∏_{k=1}^n E_{n, k}(1) → exp(-γ)` by `Real.tendsto_harmonic_sub_log`.
-/

noncomputable section

namespace OMA.A368246

open Polynomial Finset Filter
open scoped Topology

/-! ### Part 1: Combinatorial Generating Function -/

private def revPerm (m : ℕ) : Equiv.Perm (Fin m) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

@[simp] private lemma revPerm_apply {m : ℕ} (i : Fin m) : revPerm m i = Fin.rev i := rfl

@[simp] private lemma revPerm_symm (m : ℕ) : (revPerm m).symm = revPerm m := rfl

private noncomputable def equivMax {n : ℕ} :
    Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)) :=
  (Equiv.prodCongr (revPerm (n + 1)) (Equiv.permCongr (revPerm n))).trans
    (Equiv.Perm.decomposeFin.symm.trans (Equiv.permCongr (revPerm (n + 1))))

@[simp] private lemma equivMax_last {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    equivMax (p, σ) (Fin.last n) = p := by
  simp [equivMax, Fin.rev_last, Equiv.Perm.decomposeFin_symm_apply_zero]

@[simp] private lemma equivMax_castSucc {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n))
    (i : Fin n) :
    equivMax (p, σ) (Fin.castSucc i) = Equiv.swap (Fin.last n) p (Fin.castSucc (σ i)) := by
  have h1 : (equivMax (p, σ)) (Fin.castSucc i) =
      Fin.rev (Equiv.Perm.decomposeFin.symm (Fin.rev p, Equiv.permCongr (revPerm n) σ)
        (Fin.rev i).succ) := by
    simp [equivMax, Fin.rev_castSucc]
  rw [h1, Equiv.Perm.decomposeFin_symm_apply_succ]
  simp only [Equiv.permCongr_apply, revPerm_symm, revPerm_apply, Fin.rev_rev]
  rw [← Fin.rev_castSucc (σ i)]
  rw [← Equiv.swap_comm, Equiv.swap_apply_def]
  split_ifs with hA hB
  · have hA' : Fin.castSucc (σ i) = p := by
      have := congrArg Fin.rev hA
      simpa [Fin.rev_rev] using this
    rw [hA', Fin.rev_zero, Equiv.swap_apply_right]
  · have hB' : Fin.castSucc (σ i) = Fin.last n := by
      have := congrArg Fin.rev hB
      simp at this
    exact absurd hB' (Fin.castSucc_ne_last _)
  · rw [Fin.rev_rev, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _)]
    intro h
    apply hA
    rw [h]

private lemma cycleMinSum_equivMax_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    OMA.S_oeis_a368246.cycleMinSum (equivMax (Fin.last n, σ)) =
      OMA.S_oeis_a368246.cycleMinSum σ + (n + 1) := by
  let τ := equivMax (Fin.last n, σ)
  have hlast : ∀ k : ℕ, (τ ^ k) (Fin.last n) = Fin.last n := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      exact equivMax_last (Fin.last n) σ
  have hcast : ∀ k : ℕ, ∀ i : Fin n,
      (τ ^ k) (Fin.castSucc i) = Fin.castSucc ((σ ^ k) i) := by
    intro k
    induction k with
    | zero => intro i; rfl
    | succ k ih =>
      intro i
      rw [pow_succ', Equiv.Perm.mul_apply, ih, equivMax_castSucc, Equiv.swap_self,
        Equiv.refl_apply, pow_succ', Equiv.Perm.mul_apply]
  unfold OMA.S_oeis_a368246.cycleMinSum
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : (∀ k : ℕ, Fin.castSucc i ≤ (τ ^ k) (Fin.castSucc i)) ↔
        (∀ k : ℕ, i ≤ (σ ^ k) i) := by
      simp only [hcast, Fin.castSucc_le_castSucc_iff]
    rw [Fin.val_castSucc]
    by_cases h : ∀ k : ℕ, Fin.castSucc i ≤ (τ ^ k) (Fin.castSucc i)
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun hm => h (hiff.mpr hm))]
  · rw [if_pos (fun k => by rw [hlast k]), Fin.val_last]

private lemma cycleMinSum_equivMax_castSucc {n : ℕ} (q : Fin n) (σ : Equiv.Perm (Fin n)) :
    OMA.S_oeis_a368246.cycleMinSum (equivMax (Fin.castSucc q, σ)) =
      OMA.S_oeis_a368246.cycleMinSum σ := by
  let τ := equivMax (Fin.castSucc q, σ)
  have hlast_not : ¬ ∀ k : ℕ, Fin.last n ≤ (τ ^ k) (Fin.last n) := by
    intro h
    have h1 := h 1
    simp only [pow_one, τ, equivMax_last] at h1
    exact absurd h1 (not_le_of_gt (Fin.castSucc_lt_last q))
  have horb_fwd : ∀ i : Fin n, ∀ m : ℕ,
      ∃ k : ℕ, (τ ^ k) (Fin.castSucc i) = Fin.castSucc ((σ ^ m) i) := by
    intro i m
    induction m with
    | zero => exact ⟨0, rfl⟩
    | succ m ih =>
      rcases ih with ⟨k, hk⟩
      by_cases hq : σ ((σ ^ m) i) = q
      · refine ⟨k + 2, ?_⟩
        rw [show k + 2 = 2 + k by omega, pow_add, Equiv.Perm.mul_apply, hk,
          pow_two, Equiv.Perm.mul_apply, equivMax_castSucc, hq, Equiv.swap_apply_right,
          equivMax_last, pow_succ', Equiv.Perm.mul_apply, hq]
      · refine ⟨k + 1, ?_⟩
        rw [pow_succ', Equiv.Perm.mul_apply, hk, equivMax_castSucc,
          Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _)
            (fun h => hq (Fin.castSucc_injective _ h)),
          pow_succ', Equiv.Perm.mul_apply]
  have horb_bwd : ∀ i : Fin n, ∀ k : ℕ,
      (∃ m : ℕ, (τ ^ k) (Fin.castSucc i) = Fin.castSucc ((σ ^ m) i)) ∨
        ((τ ^ k) (Fin.castSucc i) = Fin.last n ∧ ∃ m : ℕ, q = (σ ^ m) i) := by
    intro i k
    induction k with
    | zero => exact Or.inl ⟨0, rfl⟩
    | succ k ih =>
      rcases ih with ⟨m, hm⟩ | ⟨hlast, m, hqm⟩
      · by_cases hq : σ ((σ ^ m) i) = q
        · right
          refine ⟨?_, m + 1, ?_⟩
          · rw [pow_succ', Equiv.Perm.mul_apply, hm, equivMax_castSucc, hq,
              Equiv.swap_apply_right]
          · rw [pow_succ', Equiv.Perm.mul_apply, hq]
        · left
          refine ⟨m + 1, ?_⟩
          rw [pow_succ', Equiv.Perm.mul_apply, hm, equivMax_castSucc,
            Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _)
              (fun h => hq (Fin.castSucc_injective _ h)),
            pow_succ', Equiv.Perm.mul_apply]
      · left
        refine ⟨m, ?_⟩
        rw [pow_succ', Equiv.Perm.mul_apply, hlast, equivMax_last, hqm]
  unfold OMA.S_oeis_a368246.cycleMinSum
  rw [Fin.sum_univ_castSucc, if_neg hlast_not, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hiff : (∀ k : ℕ, Fin.castSucc i ≤ (τ ^ k) (Fin.castSucc i)) ↔
      (∀ m : ℕ, i ≤ (σ ^ m) i) := by
    constructor
    · intro h m
      rcases horb_fwd i m with ⟨k, hk⟩
      have := h k
      rw [hk, Fin.castSucc_le_castSucc_iff] at this
      exact this
    · intro h k
      rcases horb_bwd i k with ⟨m, hm⟩ | ⟨hlast, _, _⟩
      · rw [hm, Fin.castSucc_le_castSucc_iff]
        exact h m
      · rw [hlast]
        exact Fin.le_last _
  rw [Fin.val_castSucc]
  by_cases h : ∀ k : ℕ, Fin.castSucc i ≤ (τ ^ k) (Fin.castSucc i)
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun hm => h (hiff.mpr hm))]

private noncomputable def gfPoly (n : ℕ) : Polynomial ℝ :=
  ∑ σ : Equiv.Perm (Fin n), Polynomial.X ^ OMA.S_oeis_a368246.cycleMinSum σ

private lemma gfPoly_zero : gfPoly 0 = 1 := by
  unfold gfPoly
  rw [Finset.univ_unique]
  simp [OMA.S_oeis_a368246.cycleMinSum]

private lemma gfPoly_succ (n : ℕ) :
    gfPoly (n + 1) = (Polynomial.C (n : ℝ) + Polynomial.X ^ (n + 1)) * gfPoly n := by
  have hcast : ∑ q : Fin n, ∑ σ : Equiv.Perm (Fin n),
      Polynomial.X ^ OMA.S_oeis_a368246.cycleMinSum (equivMax (Fin.castSucc q, σ)) =
      Polynomial.C (n : ℝ) * gfPoly n := by
    simp_rw [cycleMinSum_equivMax_castSucc]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Polynomial.C_eq_natCast]
    rfl
  have hlast : ∑ σ : Equiv.Perm (Fin n),
      Polynomial.X ^ OMA.S_oeis_a368246.cycleMinSum (equivMax (Fin.last n, σ)) =
      Polynomial.X ^ (n + 1) * gfPoly n := by
    simp_rw [cycleMinSum_equivMax_last, pow_add]
    rw [← Finset.sum_mul, mul_comm]
    rfl
  calc
    gfPoly (n + 1)
        = ∑ p : Fin (n + 1), ∑ σ : Equiv.Perm (Fin n),
            Polynomial.X ^ OMA.S_oeis_a368246.cycleMinSum (equivMax (p, σ)) := by
          unfold gfPoly
          rw [← equivMax.sum_comp, Fintype.sum_prod_type]
    _ = (∑ q : Fin n, ∑ σ : Equiv.Perm (Fin n),
            Polynomial.X ^ OMA.S_oeis_a368246.cycleMinSum (equivMax (Fin.castSucc q, σ))) +
          ∑ σ : Equiv.Perm (Fin n),
            Polynomial.X ^ OMA.S_oeis_a368246.cycleMinSum (equivMax (Fin.last n, σ)) :=
          Fin.sum_univ_castSucc _
    _ = Polynomial.C (n : ℝ) * gfPoly n + Polynomial.X ^ (n + 1) * gfPoly n := by
          rw [hcast, hlast]
    _ = (Polynomial.C (n : ℝ) + Polynomial.X ^ (n + 1)) * gfPoly n := (add_mul _ _ _).symm

private noncomputable def qPoly (n : ℕ) : Polynomial ℝ :=
  ∏ k ∈ Finset.Ico 2 (n + 1), (1 + Polynomial.C (((k - 1 : ℕ) : ℝ)⁻¹) * Polynomial.X ^ k)

private lemma gfPoly_eq_qPoly {n : ℕ} (hn : 1 ≤ n) :
    gfPoly n = Polynomial.C ((n - 1).factorial : ℝ) * Polynomial.X * qPoly n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | k
    · simp [gfPoly_succ, gfPoly_zero, qPoly]
    · have ih' := ih (by omega)
      rw [gfPoly_succ, ih']
      unfold qPoly
      rw [Finset.prod_Ico_succ_top (by omega : 2 ≤ k + 1 + 1)]
      have hsplit : Polynomial.C ((k + 1 : ℕ) : ℝ) + Polynomial.X ^ (k + 2) =
          Polynomial.C ((k + 1 : ℕ) : ℝ) *
            (1 + Polynomial.C (((k + 1 : ℕ) : ℝ)⁻¹) * Polynomial.X ^ (k + 2)) := by
        rw [mul_add, mul_one, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ (by positivity),
          Polynomial.C_1, one_mul]
      simp only [Nat.add_sub_cancel]
      rw [hsplit]
      rw [show ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) by
        rw [Nat.factorial_succ, Nat.cast_mul]]
      simp only [Polynomial.C_mul]
      ring

private lemma coeff_gfPoly_eq_a {n : ℕ} :
    (gfPoly n).coeff n = (OMA.S_oeis_a368246.a n : ℝ) := by
  unfold gfPoly OMA.S_oeis_a368246.a
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : OMA.S_oeis_a368246.cycleMinSum σ = n
  · simp [h]
  · simp [h, Ne.symm h]

private lemma a_div_factorial_eq_coeff {n : ℕ} (hn : 1 ≤ n) :
    (OMA.S_oeis_a368246.a n : ℝ) / ((n - 1).factorial : ℝ) = (qPoly n).coeff (n - 1) := by
  have h := congrArg (fun p : Polynomial ℝ => p.coeff n) (gfPoly_eq_qPoly hn)
  rw [coeff_gfPoly_eq_a, mul_assoc, Polynomial.coeff_C_mul] at h
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  subst hm
  simp only [Polynomial.coeff_X_mul] at h
  rw [h]
  exact mul_div_cancel_left₀ _ (by positivity)

/-! ### Part 2: Degree-Truncated Congruence and Taylor Factors -/

private def ModDeg (n : ℕ) (p q : Polynomial ℝ) : Prop :=
  ∀ j ≤ n, p.coeff j = q.coeff j

private lemma ModDeg.refl (n : ℕ) (p : Polynomial ℝ) : ModDeg n p p := fun _ _ => rfl

private lemma ModDeg.symm {n : ℕ} {p q : Polynomial ℝ} (h : ModDeg n p q) : ModDeg n q p :=
  fun j hj => (h j hj).symm

private lemma ModDeg.trans {n : ℕ} {p q r : Polynomial ℝ}
    (hpq : ModDeg n p q) (hqr : ModDeg n q r) : ModDeg n p r :=
  fun j hj => (hpq j hj).trans (hqr j hj)

private lemma ModDeg.add {n : ℕ} {p₁ q₁ p₂ q₂ : Polynomial ℝ}
    (h₁ : ModDeg n p₁ q₁) (h₂ : ModDeg n p₂ q₂) : ModDeg n (p₁ + p₂) (q₁ + q₂) := by
  intro j hj
  simp [Polynomial.coeff_add, h₁ j hj, h₂ j hj]

private lemma ModDeg.mul {n : ℕ} {p₁ q₁ p₂ q₂ : Polynomial ℝ}
    (h₁ : ModDeg n p₁ q₁) (h₂ : ModDeg n p₂ q₂) : ModDeg n (p₁ * p₂) (q₁ * q₂) := by
  intro j hj
  simp only [Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [h₁ x.1 (by omega), h₂ x.2 (by omega)]

private lemma ModDeg.prod {ι : Type*} (n : ℕ) (s : Finset ι) (f g : ι → Polynomial ℝ)
    (h : ∀ i ∈ s, ModDeg n (f i) (g i)) :
    ModDeg n (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [ModDeg.refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma ModDeg.of_deriv {n : ℕ} {p q : Polynomial ℝ}
    (h0 : p.coeff 0 = q.coeff 0)
    (hd : ∀ j < n, (Polynomial.derivative p).coeff j = (Polynomial.derivative q).coeff j) :
    ModDeg n p q := by
  intro j hj
  cases j with
  | zero => exact h0
  | succ k =>
    have hdk := hd k (by omega)
    simp only [Polynomial.coeff_derivative] at hdk
    exact mul_right_cancel₀ (by positivity : ((k : ℝ) + 1) ≠ 0) hdk

private noncomputable def expMonomialPoly (c : ℝ) (k D : ℕ) : Polynomial ℝ :=
  ∑ m ∈ Finset.range (D + 1), Polynomial.C (c ^ m / (m.factorial : ℝ)) * Polynomial.X ^ (k * m)

private noncomputable def ePoly (D k : ℕ) : Polynomial ℝ :=
  expMonomialPoly (-((k : ℝ)⁻¹)) k D

private noncomputable def ePosPoly (D k : ℕ) : Polynomial ℝ :=
  expMonomialPoly ((k : ℝ)⁻¹) k D

@[simp] private lemma coeff_zero_expMonomialPoly (c : ℝ) (k D : ℕ) (hk : 1 ≤ k) :
    (expMonomialPoly c k D).coeff 0 = 1 := by
  unfold expMonomialPoly
  rw [Finset.sum_range_succ', Polynomial.coeff_add, Polynomial.finsetSum_coeff]
  simp only [mul_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
    Polynomial.coeff_C_zero]
  have hzero : ∑ m ∈ Finset.range D,
      (Polynomial.C (c ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        Polynomial.X ^ (k * (m + 1))).coeff 0 = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by nlinarith), mul_zero]
  rw [hzero, zero_add]

private lemma deriv_expMonomialPoly (c : ℝ) {k D : ℕ} (hk : 1 ≤ k) (hD : 1 ≤ D) :
    ModDeg (D - 1) (Polynomial.derivative (expMonomialPoly c k D))
      (Polynomial.C (c * (k : ℝ)) * Polynomial.X ^ (k - 1) * expMonomialPoly c k D) := by
  have hd : Polynomial.derivative (expMonomialPoly c k D) =
      Polynomial.C (c * (k : ℝ)) * Polynomial.X ^ (k - 1) * expMonomialPoly c k (D - 1) := by
    unfold expMonomialPoly
    rw [Finset.sum_range_succ', map_add, map_sum]
    simp only [mul_zero, pow_zero, mul_one, Polynomial.derivative_C]
    have hterm : ∀ m ∈ Finset.range D,
        Polynomial.derivative (Polynomial.C (c ^ (m + 1) / ((m + 1).factorial : ℝ)) *
          Polynomial.X ^ (k * (m + 1))) =
          Polynomial.C (c * (k : ℝ)) * Polynomial.X ^ (k - 1) *
            (Polynomial.C (c ^ m / (m.factorial : ℝ)) * Polynomial.X ^ (k * m)) := by
      intro m _
      rw [Polynomial.derivative_C_mul_X_pow]
      have hpow : k * (m + 1) - 1 = (k - 1) + k * m := by
        rw [mul_add, mul_one]
        omega
      have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hcoef : c ^ (m + 1) / ((m + 1).factorial : ℝ) * ((k * (m + 1) : ℕ) : ℝ) =
          c * (k : ℝ) * (c ^ m / (m.factorial : ℝ)) := by
        rw [hfac, pow_succ]
        push_cast
        field_simp [hm1]
      rw [hcoef, hpow, pow_add]
      simp only [Polynomial.C_mul]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, add_zero, show D - 1 + 1 = D by omega]
  rw [hd]
  intro j hj
  have hdiff : expMonomialPoly c k D = expMonomialPoly c k (D - 1) +
      Polynomial.C (c ^ D / (D.factorial : ℝ)) * Polynomial.X ^ (k * D) := by
    unfold expMonomialPoly
    rw [show D + 1 = D - 1 + 1 + 1 by omega, Finset.sum_range_succ,
      show D - 1 + 1 = D by omega]
  rw [hdiff, mul_add, Polynomial.coeff_add]
  have hj0 : (Polynomial.C (c * (k : ℝ)) * Polynomial.X ^ (k - 1) *
      (Polynomial.C (c ^ D / (D.factorial : ℝ)) * Polynomial.X ^ (k * D))).coeff j = 0 := by
    rw [show Polynomial.C (c * (k : ℝ)) * Polynomial.X ^ (k - 1) *
        (Polynomial.C (c ^ D / (D.factorial : ℝ)) * Polynomial.X ^ (k * D)) =
        Polynomial.C (c * (k : ℝ) * (c ^ D / (D.factorial : ℝ))) *
          Polynomial.X ^ ((k - 1) + k * D) by simp only [Polynomial.C_mul]; ring]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hlt : j ≠ (k - 1) + k * D := by
      have : D ≤ (k - 1) + k * D := by nlinarith
      omega
    rw [if_neg hlt, mul_zero]
  rw [hj0, add_zero]

private lemma modDeg_ePoly_mul_ePosPoly {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ModDeg n (ePoly n k * ePosPoly n k) 1 := by
  apply ModDeg.of_deriv
  · simp [ePoly, ePosPoly, hk]
  · intro j hj
    have hd1 := deriv_expMonomialPoly (-((k : ℝ)⁻¹)) hk hn
    have hd2 := deriv_expMonomialPoly ((k : ℝ)⁻¹) hk hn
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd_prod :
        ModDeg (n - 1) (Polynomial.derivative (ePoly n k * ePosPoly n k)) 0 := by
      rw [Polynomial.derivative_mul]
      have h1 : ModDeg (n - 1) (Polynomial.derivative (ePoly n k) * ePosPoly n k)
          (-(Polynomial.X ^ (k - 1) * ePoly n k * ePosPoly n k)) := by
        have h := hd1.mul (ModDeg.refl (n - 1) (ePosPoly n k))
        have hck : (-((k : ℝ)⁻¹) * (k : ℝ)) = -1 := by field_simp [hk0]
        simpa [ePoly, ePosPoly, hck, Polynomial.C_neg, Polynomial.C_1] using h
      have h2 : ModDeg (n - 1) (ePoly n k * Polynomial.derivative (ePosPoly n k))
          (Polynomial.X ^ (k - 1) * ePoly n k * ePosPoly n k) := by
        have h := (ModDeg.refl (n - 1) (ePoly n k)).mul hd2
        have hck : ((k : ℝ)⁻¹ * (k : ℝ)) = 1 := by field_simp [hk0]
        simp only [ePoly, ePosPoly, hck, Polynomial.C_1, one_mul] at h ⊢
        rw [show Polynomial.X ^ (k - 1) * expMonomialPoly (-((k : ℝ)⁻¹)) k n *
            expMonomialPoly ((k : ℝ)⁻¹) k n =
            expMonomialPoly (-((k : ℝ)⁻¹)) k n *
              (Polynomial.X ^ (k - 1) * expMonomialPoly ((k : ℝ)⁻¹) k n) by ring]
        exact h
      have hs := h1.add h2
      simpa only [neg_add_cancel] using hs
    simpa using hd_prod j (by omega)

private lemma modDeg_deriv_prod_ePosPoly {n : ℕ} (hn : 1 ≤ n) (s : Finset ℕ)
    (hs : ∀ k ∈ s, 1 ≤ k) :
    ModDeg (n - 1) (Polynomial.derivative (∏ k ∈ s, ePosPoly n k))
      ((∑ k ∈ s, Polynomial.X ^ (k - 1)) * ∏ k ∈ s, ePosPoly n k) := by
  classical
  induction s using Finset.induction with
  | empty => simp [ModDeg.refl]
  | insert a s ha ih =>
    have ha1 : 1 ≤ a := hs a (Finset.mem_insert_self a s)
    have hs1 : ∀ k ∈ s, 1 ≤ k := fun k hk => hs k (Finset.mem_insert_of_mem hk)
    have ih' := ih hs1
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Polynomial.derivative_mul, add_mul]
    have ha_deriv : ModDeg (n - 1) (Polynomial.derivative (ePosPoly n a))
        (Polynomial.X ^ (a - 1) * ePosPoly n a) := by
      have h := deriv_expMonomialPoly ((a : ℝ)⁻¹) ha1 hn
      have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hck : ((a : ℝ)⁻¹ * (a : ℝ)) = 1 := by field_simp [ha0]
      simpa [ePosPoly, hck] using h
    have hleft := ha_deriv.mul (ModDeg.refl (n - 1) (∏ k ∈ s, ePosPoly n k))
    have hright := (ModDeg.refl (n - 1) (ePosPoly n a)).mul ih'
    have hcomb := hleft.add hright
    have heq : Polynomial.X ^ (a - 1) * ePosPoly n a * ∏ k ∈ s, ePosPoly n k +
        ePosPoly n a * ((∑ k ∈ s, Polynomial.X ^ (k - 1)) * ∏ k ∈ s, ePosPoly n k) =
        Polynomial.X ^ (a - 1) * (ePosPoly n a * ∏ k ∈ s, ePosPoly n k) +
          (∑ k ∈ s, Polynomial.X ^ (k - 1)) * (ePosPoly n a * ∏ k ∈ s, ePosPoly n k) := by
      ring
    rwa [heq] at hcomb

private lemma geom_sum_Ico_one (n : ℕ) :
    ((1 - Polynomial.X : Polynomial ℝ) *
        ∑ k ∈ Finset.Ico 1 (n + 1), (Polynomial.X : Polynomial ℝ) ^ (k - 1)) =
      (1 : Polynomial ℝ) - (Polynomial.X : Polynomial ℝ) ^ n := by
  rw [Finset.sum_Ico_eq_sum_range, show n + 1 - 1 = n by omega]
  simp_rw [Nat.add_sub_cancel_left]
  have h := geom_sum_mul (Polynomial.X : Polynomial ℝ) n
  have hs : (1 - Polynomial.X : Polynomial ℝ) = -(Polynomial.X - 1) := by ring
  rw [hs, neg_mul, mul_comm (Polynomial.X - 1), h]
  ring

private lemma modDeg_one_sub_X_mul_prod_ePosPoly {n : ℕ} (hn : 1 ≤ n) :
    ModDeg n ((1 - Polynomial.X) * ∏ k ∈ Finset.Ico 1 (n + 1), ePosPoly n k) 1 := by
  let gp := ∏ k ∈ Finset.Ico 1 (n + 1), ePosPoly n k
  apply ModDeg.of_deriv
  · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, sub_zero, one_mul, Polynomial.eval_prod]
    rw [Finset.prod_eq_one]
    · simp
    · intro k hk
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      exact coeff_zero_expMonomialPoly _ k n (Finset.mem_Ico.mp hk).1
  · intro j hj
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_sub, neg_one_mul]
    have hgp := modDeg_deriv_prod_ePosPoly hn (Finset.Ico 1 (n + 1))
      (fun k hk => (Finset.mem_Ico.mp hk).1)
    have hmul : ModDeg (n - 1)
        (-gp + (1 - Polynomial.X) * Polynomial.derivative gp)
        (-gp + (1 - Polynomial.X) * (∑ k ∈ Finset.Ico 1 (n + 1), Polynomial.X ^ (k - 1)) * gp) := by
      apply (ModDeg.refl (n - 1) (-gp)).add
      have h := (ModDeg.refl (n - 1) (1 - Polynomial.X)).mul hgp
      simpa only [mul_assoc] using h
    have hsimp : -gp + (1 - Polynomial.X) *
        (∑ k ∈ Finset.Ico 1 (n + 1), Polynomial.X ^ (k - 1)) * gp =
        -(Polynomial.X ^ n * gp) := by
      rw [geom_sum_Ico_one]
      ring
    rw [hsimp] at hmul
    have hzero : (-(Polynomial.X ^ n * gp)).coeff j = 0 := by
      rw [Polynomial.coeff_neg, Polynomial.coeff_X_pow_mul']
      rw [if_neg (by omega), neg_zero]
    rw [hmul j (by omega), hzero]
    simp

private lemma modDeg_prod_ePoly {n : ℕ} (hn : 1 ≤ n) :
    ModDeg n (∏ k ∈ Finset.Ico 1 (n + 1), ePoly n k) (1 - Polynomial.X) := by
  let ep := ∏ k ∈ Finset.Ico 1 (n + 1), ePoly n k
  let gp := ∏ k ∈ Finset.Ico 1 (n + 1), ePosPoly n k
  have hprod : ModDeg n (ep * gp) 1 := by
    have hmul_eq : ep * gp = ∏ k ∈ Finset.Ico 1 (n + 1), (ePoly n k * ePosPoly n k) := by
      rw [← Finset.prod_mul_distrib]
    rw [hmul_eq]
    have h1 : ModDeg n (∏ k ∈ Finset.Ico 1 (n + 1), (ePoly n k * ePosPoly n k))
        (∏ _k ∈ Finset.Ico 1 (n + 1), (1 : Polynomial ℝ)) :=
      ModDeg.prod n _ _ _ fun k hk => modDeg_ePoly_mul_ePosPoly hn (Finset.mem_Ico.mp hk).1
    simpa using h1
  have h1x : ModDeg n ((1 - Polynomial.X) * gp) 1 := modDeg_one_sub_X_mul_prod_ePosPoly hn
  have hs1 : ModDeg n ep (ep * ((1 - Polynomial.X) * gp)) := by
    simpa only [mul_one] using (ModDeg.refl n ep).mul h1x.symm
  have hs2 : ModDeg n (ep * ((1 - Polynomial.X) * gp)) (1 - Polynomial.X) := by
    rw [show ep * ((1 - Polynomial.X) * gp) = (1 - Polynomial.X) * (ep * gp) by ring]
    simpa only [mul_one] using (ModDeg.refl n (1 - Polynomial.X)).mul hprod
  exact hs1.trans hs2

private lemma sum_range_one_sub_X_mul_coeff (p : Polynomial ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range n, ((1 - Polynomial.X) * p).coeff j = p.coeff (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h0 : ((1 - Polynomial.X) * p).coeff 0 = p.coeff 0 := by simp [sub_mul]
  have hs : ∀ j : ℕ, ((1 - Polynomial.X) * p).coeff (j + 1) = p.coeff (j + 1) - p.coeff j := by
    intro j
    rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul]
  rw [Finset.sum_range_succ', h0]
  simp_rw [hs, Finset.sum_range_sub]
  simp

/-! ### Part 3: Elementary `ℓ¹` Polynomial Norm and Tail Bound -/

private noncomputable def l1Norm (p : Polynomial ℝ) : ℝ :=
  ∑ i ∈ p.support, |p.coeff i|

private lemma l1Norm_eq_sum_of_subset {p : Polynomial ℝ} {s : Finset ℕ} (hs : p.support ⊆ s) :
    l1Norm p = ∑ i ∈ s, |p.coeff i| := by
  unfold l1Norm
  refine Finset.sum_subset hs fun i _ hi => ?_
  rw [Polynomial.notMem_support_iff.mp hi, abs_zero]

private lemma l1Norm_nonneg (p : Polynomial ℝ) : 0 ≤ l1Norm p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

@[simp] private lemma l1Norm_zero : l1Norm 0 = 0 := by simp [l1Norm]

@[simp] private lemma l1Norm_one : l1Norm 1 = 1 := by
  have hsub : (1 : Polynomial ℝ).support ⊆ {0} := by
    intro i hi
    simp only [Polynomial.mem_support_iff, Polynomial.coeff_one] at hi
    split_ifs at hi with h
    · simp [h]
    · exact absurd rfl hi
  rw [l1Norm_eq_sum_of_subset hsub]
  simp

private lemma l1Norm_C_mul_X_pow (c : ℝ) (k : ℕ) :
    l1Norm (Polynomial.C c * Polynomial.X ^ k) = |c| := by
  have hsub : (Polynomial.C c * Polynomial.X ^ k).support ⊆ {k} := by
    intro i hi
    rw [Polynomial.mem_support_iff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hi
    simp only [Finset.mem_singleton]
    by_contra hne
    exact hi (by rw [if_neg hne, mul_zero])
  rw [l1Norm_eq_sum_of_subset hsub]
  simp

private lemma l1Norm_neg (p : Polynomial ℝ) : l1Norm (-p) = l1Norm p := by
  unfold l1Norm
  simp [Polynomial.support_neg]

private lemma l1Norm_add (p q : Polynomial ℝ) : l1Norm (p + q) ≤ l1Norm p + l1Norm q := by
  let s := p.support ∪ q.support
  have hpq : (p + q).support ⊆ s := Polynomial.support_add
  rw [l1Norm_eq_sum_of_subset hpq,
    l1Norm_eq_sum_of_subset (Finset.subset_union_left : p.support ⊆ s),
    l1Norm_eq_sum_of_subset (Finset.subset_union_right : q.support ⊆ s),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Polynomial.coeff_add]
  exact abs_add_le _ _

private lemma l1Norm_sub (p q : Polynomial ℝ) : l1Norm (p - q) ≤ l1Norm p + l1Norm q := by
  rw [sub_eq_add_neg]
  exact (l1Norm_add p (-q)).trans (by rw [l1Norm_neg])

private lemma l1Norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) :
    l1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1Norm (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1Norm_add _ _).trans (add_le_add le_rfl ih)

private lemma l1Norm_C_mul_X_pow_mul (c : ℝ) (k : ℕ) (q : Polynomial ℝ) :
    l1Norm (Polynomial.C c * Polynomial.X ^ k * q) = |c| * l1Norm q := by
  have hsub : (Polynomial.C c * Polynomial.X ^ k * q).support ⊆ q.support.image (· + k) := by
    intro j hj
    rw [Polynomial.mem_support_iff] at hj
    have hk : k ≤ j := by
      by_contra hlt
      have h0 : (Polynomial.C c * Polynomial.X ^ k * q).coeff j = 0 := by
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
          if_neg hlt, mul_zero]
      exact hj h0
    rw [Finset.mem_image]
    refine ⟨j - k, ?_, Nat.sub_add_cancel hk⟩
    rw [Polynomial.mem_support_iff]
    intro h0
    apply hj
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
      if_pos hk, h0, mul_zero]
  rw [l1Norm_eq_sum_of_subset hsub, Finset.sum_image (by intro a _ b _ h; exact Nat.add_right_cancel h)]
  unfold l1Norm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul, abs_mul]

private lemma l1Norm_mul (p q : Polynomial ℝ) : l1Norm (p * q) ≤ l1Norm p * l1Norm q := by
  conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow p, Finset.sum_mul]
  refine (l1Norm_sum_le p.support fun i => Polynomial.C (p.coeff i) * Polynomial.X ^ i * q).trans ?_
  simp_rw [l1Norm_C_mul_X_pow_mul]
  unfold l1Norm
  rw [Finset.sum_mul]

private lemma l1Norm_prod_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) :
    l1Norm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, l1Norm (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (l1Norm_mul _ _).trans (mul_le_mul le_rfl ih (l1Norm_nonneg _) (l1Norm_nonneg _))

private lemma l1Norm_prod_one_add_sub_one_le {ι : Type*} (s : Finset ι) (r : ι → Polynomial ℝ) :
    l1Norm (∏ i ∈ s, (1 + r i) - 1) ≤ Real.exp (∑ i ∈ s, l1Norm (r i)) - 1 := by
  classical
  have h1 : l1Norm (∏ i ∈ s, (1 + r i) - 1) ≤ ∏ i ∈ s, (1 + l1Norm (r i)) - 1 := by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      let P := ∏ i ∈ s, (1 + r i)
      let U := ∏ i ∈ s, (1 + l1Norm (r i))
      have hU : 1 ≤ U := Finset.one_le_prod fun i _ => by linarith [l1Norm_nonneg (r i)]
      have heq : (1 + r a) * P - 1 = (1 + r a) * (P - 1) + r a := by ring
      rw [heq]
      refine (l1Norm_add _ _).trans ?_
      have h1a : l1Norm (1 + r a) ≤ 1 + l1Norm (r a) := by
        simpa only [l1Norm_one] using l1Norm_add 1 (r a)
      have hmul : l1Norm ((1 + r a) * (P - 1)) ≤ (1 + l1Norm (r a)) * (U - 1) :=
        (l1Norm_mul _ _).trans (mul_le_mul h1a ih (l1Norm_nonneg _) (by linarith [l1Norm_nonneg (r a)]))
      nlinarith
  refine h1.trans ?_
  rw [Real.exp_sum]
  refine sub_le_sub_right
    (Finset.prod_le_prod (fun i _ => by linarith [l1Norm_nonneg (r i)]) ?_) 1
  intro i _
  linarith [Real.add_one_le_exp (l1Norm (r i))]

private lemma l1Norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (f g : ι → Polynomial ℝ)
    (C δ : ℝ) (hC : 1 ≤ C) (hδ : 0 ≤ δ)
    (hf : ∀ i ∈ s, l1Norm (f i) ≤ C) (hg : ∀ i ∈ s, l1Norm (g i) ≤ C)
    (hfg : ∀ i ∈ s, l1Norm (f i - g i) ≤ δ) :
    l1Norm (∏ i ∈ s, f i - ∏ i ∈ s, g i) ≤ (s.card : ℝ) * C ^ s.card * δ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hga := hg a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have ih' := ih
      (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hg i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    have hPf : l1Norm (∏ i ∈ s, f i) ≤ C ^ s.card := by
      refine (l1Norm_prod_le s f).trans ?_
      calc
        ∏ i ∈ s, l1Norm (f i) ≤ ∏ _i ∈ s, C :=
          Finset.prod_le_prod (fun _ _ => l1Norm_nonneg _)
            fun i hi => hf i (Finset.mem_insert_of_mem hi)
        _ = C ^ s.card := Finset.prod_const C
    let Pf := ∏ i ∈ s, f i
    let Pg := ∏ i ∈ s, g i
    have heq : f a * Pf - g a * Pg = (f a - g a) * Pf + g a * (Pf - Pg) := by ring
    rw [heq]
    refine (l1Norm_add _ _).trans ?_
    have ht1 : l1Norm ((f a - g a) * Pf) ≤ δ * C ^ s.card :=
      (l1Norm_mul _ _).trans (mul_le_mul hfga hPf (l1Norm_nonneg _) hδ)
    have ht2 : l1Norm (g a * (Pf - Pg)) ≤ C * ((s.card : ℝ) * C ^ s.card * δ) :=
      (l1Norm_mul _ _).trans (mul_le_mul hga ih' (l1Norm_nonneg _) (by positivity))
    have hCpow : 0 ≤ C ^ s.card := by positivity
    have hstep : δ * C ^ s.card ≤ C * C ^ s.card * δ := by
      calc
        δ * C ^ s.card = 1 * (C ^ s.card * δ) := by ring
        _ ≤ C * (C ^ s.card * δ) := mul_le_mul_of_nonneg_right hC (by positivity)
        _ = C * C ^ s.card * δ := by ring
    have hcast : ((s.card + 1 : ℕ) : ℝ) = (s.card : ℝ) + 1 := Nat.cast_succ _
    rw [hcast, pow_succ']
    linarith

private noncomputable def tailSum (n : ℕ) (p : Polynomial ℝ) : ℝ :=
  p.eval 1 - ∑ j ∈ Finset.range n, p.coeff j

private lemma tailSum_add (n : ℕ) (p q : Polynomial ℝ) :
    tailSum n (p + q) = tailSum n p + tailSum n q := by
  unfold tailSum
  simp only [Polynomial.eval_add, Polynomial.coeff_add, Finset.sum_add_distrib]
  ring

private lemma abs_tailSum_le_l1Norm (n : ℕ) (p : Polynomial ℝ) :
    |tailSum n p| ≤ l1Norm p := by
  let N := max n (p.natDegree + 1)
  have hsub : p.support ⊆ Finset.range N := fun i hi =>
    Finset.mem_range.mpr
      (lt_of_le_of_lt (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi))
        (by omega))
  have heval : p.eval 1 = ∑ j ∈ Finset.range N, p.coeff j := by
    rw [Polynomial.eval_eq_sum_range' (by omega : p.natDegree < N)]
    simp
  have hrange : Finset.range n ⊆ Finset.range N := Finset.range_mono (le_max_left _ _)
  unfold tailSum
  rw [heval, ← Finset.sum_sdiff hrange, add_sub_cancel_right]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [l1Norm_eq_sum_of_subset hsub]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => abs_nonneg _)

private lemma tailSum_eq_zero_of_natDegree_lt {n : ℕ} {p : Polynomial ℝ} (hp : p.natDegree < n) :
    tailSum n p = 0 := by
  unfold tailSum
  rw [Polynomial.eval_eq_sum_range' hp]
  simp

/-! ### Part 4: Quantitative Estimates on `ePoly`, `rPoly`, `fPoly` -/

private lemma l1Norm_ePoly_le (D k : ℕ) : l1Norm (ePoly D k) ≤ Real.exp (1 / (k : ℝ)) := by
  unfold ePoly expMonomialPoly
  refine (l1Norm_sum_le _ _).trans ?_
  have hterm : ∀ m ∈ Finset.range (D + 1),
      l1Norm (Polynomial.C ((-((k : ℝ)⁻¹)) ^ m / (m.factorial : ℝ)) * Polynomial.X ^ (k * m)) =
        (1 / (k : ℝ)) ^ m / (m.factorial : ℝ) := by
    intro m _
    rw [l1Norm_C_mul_X_pow, abs_div, abs_pow, abs_neg, abs_inv, Nat.abs_cast, Nat.abs_cast,
      one_div]
  rw [Finset.sum_congr rfl hterm]
  exact Real.sum_le_exp_of_nonneg (by positivity) (D + 1)

private lemma two_pow_le_factorial {m : ℕ} (hm : 4 ≤ m) : 2 ^ m ≤ m.factorial := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hm with h4 | hgt
    · have hm3 : m = 3 := by omega
      subst hm3
      norm_num
    · have ih' := ih (by omega)
      rw [pow_succ', Nat.factorial_succ]
      nlinarith

private lemma l1Norm_ePoly_sub_le {D n k : ℕ} (hD : 3 ≤ D) (hDn : D ≤ n) (hk : 1 ≤ k) :
    l1Norm (ePoly n k - ePoly D k) ≤ (1 / 2 : ℝ) ^ D := by
  unfold ePoly expMonomialPoly
  have hsplit := Finset.sum_Ico_consecutive
    (fun m => Polynomial.C ((-((k : ℝ)⁻¹)) ^ m / (m.factorial : ℝ)) * Polynomial.X ^ (k * m))
    (Nat.zero_le (D + 1)) (by omega : D + 1 ≤ n + 1)
  simp_rw [Nat.Ico_zero_eq_range] at hsplit
  rw [← hsplit, add_sub_cancel_left]
  refine (l1Norm_sum_le _ _).trans ?_
  have hterm : ∀ m ∈ Finset.Ico (D + 1) (n + 1),
      l1Norm (Polynomial.C ((-((k : ℝ)⁻¹)) ^ m / (m.factorial : ℝ)) * Polynomial.X ^ (k * m)) ≤
        (1 / 2 : ℝ) ^ m := by
    intro m hm
    have hm4 : 4 ≤ m := by
      have := (Finset.mem_Ico.mp hm).1
      omega
    rw [l1Norm_C_mul_X_pow, abs_div, abs_pow, abs_neg, abs_inv, Nat.abs_cast, Nat.abs_cast]
    have hk1 : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hk)
    have hpow1 : ((k : ℝ)⁻¹) ^ m ≤ 1 := pow_le_one₀ (by positivity) hk1
    have hfac : (2 : ℝ) ^ m ≤ (m.factorial : ℝ) := by exact_mod_cast two_pow_le_factorial hm4
    calc
      ((k : ℝ)⁻¹) ^ m / (m.factorial : ℝ)
          ≤ 1 / (m.factorial : ℝ) := div_le_div_of_nonneg_right hpow1 (by positivity)
      _ ≤ 1 / (2 : ℝ) ^ m := one_div_le_one_div_of_le (by positivity) hfac
      _ = (1 / 2 : ℝ) ^ m := by rw [div_pow, one_pow]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_Ico_eq_sum_range]
  have hsum : ∀ r : ℕ, ∑ m ∈ Finset.range r, (1 / 2 : ℝ) ^ (D + 1 + m) ≤ (1 / 2 : ℝ) ^ D := by
    intro r
    have hgeo : ∑ m ∈ Finset.range r, (1 / 2 : ℝ) ^ (D + 1 + m) =
        (1 / 2 : ℝ) ^ D * (1 - (1 / 2 : ℝ) ^ r) := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, ih, pow_add, pow_add, pow_one, pow_succ]
        ring
    rw [hgeo]
    have hp : 0 ≤ (1 / 2 : ℝ) ^ r := by positivity
    nlinarith [show 0 ≤ (1 / 2 : ℝ) ^ D by positivity]
  exact hsum _

private noncomputable def rPoly (D k : ℕ) : Polynomial ℝ :=
  (1 + Polynomial.C (((k - 1 : ℕ) : ℝ)⁻¹) * Polynomial.X ^ k) * ePoly D k - 1

private lemma l1Norm_rPoly_le {D k : ℕ} (hD : 2 ≤ D) (hk : 3 ≤ k) :
    l1Norm (rPoly D k) ≤ 4 / ((k : ℝ) * ((k : ℝ) - 1)) := by
  have hk3R : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hk10 : (k : ℝ) - 1 ≠ 0 := by linarith
  have hk1pos : 0 < (k : ℝ) - 1 := by linarith
  have hkpos : 0 < (k : ℝ) := by linarith
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  let head : Polynomial ℝ := 1 - Polynomial.C ((k : ℝ)⁻¹) * Polynomial.X ^ k
  let tail : Polynomial ℝ := ∑ m ∈ Finset.Ico 2 (D + 1),
    Polynomial.C ((-((k : ℝ)⁻¹)) ^ m / (m.factorial : ℝ)) * Polynomial.X ^ (k * m)
  have heSplit : ePoly D k = head + tail := by
    unfold ePoly expMonomialPoly
    have hsplit := Finset.sum_Ico_consecutive
      (fun m => Polynomial.C ((-((k : ℝ)⁻¹)) ^ m / (m.factorial : ℝ)) * Polynomial.X ^ (k * m))
      (by omega : 0 ≤ 2) (by omega : 2 ≤ D + 1)
    simp_rw [Nat.Ico_zero_eq_range] at hsplit
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hsplit
    rw [← hsplit]
    simp [head, tail, mul_zero, mul_one, sub_eq_add_neg]
  have hhead : (1 + Polynomial.C (((k - 1 : ℕ) : ℝ)⁻¹) * Polynomial.X ^ k) * head - 1 =
      Polynomial.C (1 / ((k : ℝ) * ((k : ℝ) - 1))) * Polynomial.X ^ k -
        Polynomial.C (1 / ((k : ℝ) * ((k : ℝ) - 1))) * Polynomial.X ^ (2 * k) := by
    dsimp only [head]
    rw [hk_cast]
    have h1 : (((k : ℝ) - 1)⁻¹ - (k : ℝ)⁻¹) = 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
      field_simp [hk0, hk10]
      ring
    have h2 : (((k : ℝ) - 1)⁻¹ * (k : ℝ)⁻¹) = 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
      field_simp [hk0, hk10]
    have hpow2 : (Polynomial.X : Polynomial ℝ) ^ k * Polynomial.X ^ k = Polynomial.X ^ (2 * k) := by
      rw [← pow_add, two_mul]
    calc
      (1 + Polynomial.C (((k : ℝ) - 1)⁻¹) * Polynomial.X ^ k) *
          (1 - Polynomial.C ((k : ℝ)⁻¹) * Polynomial.X ^ k) - 1
          = (Polynomial.C (((k : ℝ) - 1)⁻¹) - Polynomial.C ((k : ℝ)⁻¹)) * Polynomial.X ^ k -
              (Polynomial.C (((k : ℝ) - 1)⁻¹) * Polynomial.C ((k : ℝ)⁻¹)) *
                (Polynomial.X ^ k * Polynomial.X ^ k) := by ring
      _ = Polynomial.C (1 / ((k : ℝ) * ((k : ℝ) - 1))) * Polynomial.X ^ k -
            Polynomial.C (1 / ((k : ℝ) * ((k : ℝ) - 1))) * Polynomial.X ^ (2 * k) := by
          rw [← Polynomial.C_sub, ← Polynomial.C_mul, h1, h2, hpow2]
  have hrSplit : rPoly D k =
      ((1 + Polynomial.C (((k - 1 : ℕ) : ℝ)⁻¹) * Polynomial.X ^ k) * head - 1) +
        (1 + Polynomial.C (((k - 1 : ℕ) : ℝ)⁻¹) * Polynomial.X ^ k) * tail := by
    unfold rPoly
    rw [heSplit, mul_add]
    ring
  have hl1_head : l1Norm ((1 + Polynomial.C (((k - 1 : ℕ) : ℝ)⁻¹) * Polynomial.X ^ k) * head - 1) ≤
      2 / ((k : ℝ) * ((k : ℝ) - 1)) := by
    rw [hhead]
    refine (l1Norm_sub _ _).trans ?_
    rw [l1Norm_C_mul_X_pow, l1Norm_C_mul_X_pow, abs_of_nonneg (by positivity)]
    ring_nf
    exact le_rfl
  have hl1_tail : l1Norm tail ≤ 3 / (4 * (k : ℝ) ^ 2) := by
    refine (l1Norm_sum_le _ _).trans ?_
    have hterm : ∀ m ∈ Finset.Ico 2 (D + 1),
        l1Norm (Polynomial.C ((-((k : ℝ)⁻¹)) ^ m / (m.factorial : ℝ)) * Polynomial.X ^ (k * m)) ≤
          (1 / (2 * (k : ℝ) ^ 2)) * (1 / 3 : ℝ) ^ (m - 2) := by
      intro m hm
      have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
      rw [l1Norm_C_mul_X_pow, abs_div, abs_pow, abs_neg, abs_inv, Nat.abs_cast, Nat.abs_cast]
      have h2f : (2 : ℝ) ≤ (m.factorial : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos m) (Nat.factorial_dvd_factorial hm2)
      have hk3 : (k : ℝ)⁻¹ ≤ (1 / 3 : ℝ) := by
        rw [one_div]
        exact inv_anti₀ (by norm_num) hk3R
      have hpow : ((k : ℝ)⁻¹) ^ m = ((k : ℝ)⁻¹) ^ 2 * ((k : ℝ)⁻¹) ^ (m - 2) := by
        rw [← pow_add, Nat.add_sub_cancel' hm2]
      rw [hpow]
      have hsub : ((k : ℝ)⁻¹) ^ (m - 2) ≤ (1 / 3 : ℝ) ^ (m - 2) :=
        pow_le_pow_left₀ (by positivity) hk3 _
      calc
        ((k : ℝ)⁻¹) ^ 2 * ((k : ℝ)⁻¹) ^ (m - 2) / (m.factorial : ℝ)
            ≤ ((k : ℝ)⁻¹) ^ 2 * (1 / 3 : ℝ) ^ (m - 2) / 2 :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hsub (by positivity))
            (by norm_num) h2f
        _ = (1 / (2 * (k : ℝ) ^ 2)) * (1 / 3 : ℝ) ^ (m - 2) := by
          rw [inv_pow]
          ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_Ico_eq_sum_range]
    have hshift : ∀ r : ℕ,
        ∑ m ∈ Finset.range r, (1 / (2 * (k : ℝ) ^ 2)) * (1 / 3 : ℝ) ^ ((2 + m) - 2) ≤
          3 / (4 * (k : ℝ) ^ 2) := by
      intro r
      simp_rw [Nat.add_sub_cancel_left, ← Finset.mul_sum]
      have hgeo : ∑ m ∈ Finset.range r, (1 / 3 : ℝ) ^ m ≤ 3 / 2 := by
        have hg := geom_sum_mul (1 / 3 : ℝ) r
        linarith [show (0 : ℝ) ≤ (1 / 3 : ℝ) ^ r by positivity]
      calc
        (1 / (2 * (k : ℝ) ^ 2)) * ∑ m ∈ Finset.range r, (1 / 3 : ℝ) ^ m
            ≤ (1 / (2 * (k : ℝ) ^ 2)) * (3 / 2) :=
          mul_le_mul_of_nonneg_left hgeo (by positivity)
        _ = 3 / (4 * (k : ℝ) ^ 2) := by ring
    exact hshift _
  have hl1_fac : l1Norm (1 + Polynomial.C (((k - 1 : ℕ) : ℝ)⁻¹) * Polynomial.X ^ k) ≤ 3 / 2 := by
    refine (l1Norm_add _ _).trans ?_
    rw [l1Norm_one, l1Norm_C_mul_X_pow, hk_cast, abs_of_nonneg (by positivity)]
    have hinv : ((k : ℝ) - 1)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by linarith)
    linarith
  rw [hrSplit]
  refine (l1Norm_add _ _).trans ?_
  have hl1_prod : l1Norm ((1 + Polynomial.C (((k - 1 : ℕ) : ℝ)⁻¹) * Polynomial.X ^ k) * tail) ≤
      (3 / 2) * (3 / (4 * (k : ℝ) ^ 2)) :=
    (l1Norm_mul _ _).trans (mul_le_mul hl1_fac hl1_tail (l1Norm_nonneg _) (by norm_num))
  have hk_sq : 1 / (k : ℝ) ^ 2 ≤ 1 / ((k : ℝ) * ((k : ℝ) - 1)) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h12 : (3 / 2 : ℝ) * (3 / (4 * (k : ℝ) ^ 2)) = (9 / 8) * (1 / (k : ℝ) ^ 2) := by ring
  have hterm_nonneg : 0 ≤ 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by positivity
  calc
    l1Norm ((1 + Polynomial.C (((k - 1 : ℕ) : ℝ)⁻¹) * Polynomial.X ^ k) * head - 1) +
        l1Norm ((1 + Polynomial.C (((k - 1 : ℕ) : ℝ)⁻¹) * Polynomial.X ^ k) * tail)
        ≤ 2 / ((k : ℝ) * ((k : ℝ) - 1)) + (9 / 8) * (1 / (k : ℝ) ^ 2) := by
          linarith [hl1_head, hl1_prod, h12]
    _ ≤ 2 / ((k : ℝ) * ((k : ℝ) - 1)) + (9 / 8) * (1 / ((k : ℝ) * ((k : ℝ) - 1))) := by
          linarith [mul_le_mul_of_nonneg_left hk_sq (by norm_num : (0 : ℝ) ≤ 9 / 8)]
    _ ≤ 4 / ((k : ℝ) * ((k : ℝ) - 1)) := by
          linarith [show 2 / ((k : ℝ) * ((k : ℝ) - 1)) +
              (9 / 8) * (1 / ((k : ℝ) * ((k : ℝ) - 1))) =
              (25 / 8) * (1 / ((k : ℝ) * ((k : ℝ) - 1))) by ring,
            show 4 / ((k : ℝ) * ((k : ℝ) - 1)) = 4 * (1 / ((k : ℝ) * ((k : ℝ) - 1))) by ring]

private lemma sum_Ico_inv_mul_pred_le {a b : ℕ} (ha : 2 ≤ a) (_hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a (b + 1), 1 / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 / ((a : ℝ) - 1) := by
  have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hterm : ∀ k ∈ Finset.Ico a (b + 1),
      1 / ((k : ℝ) * ((k : ℝ) - 1)) = 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
    intro k hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast le_trans ha (Finset.mem_Ico.mp hk).1
    field_simp [show (k : ℝ) ≠ 0 by linarith, show (k : ℝ) - 1 ≠ 0 by linarith]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_Ico_eq_sum_range]
  have htele : ∀ r : ℕ,
      ∑ k ∈ Finset.range r, (1 / (((a + k : ℕ) : ℝ) - 1) - 1 / ((a + k : ℕ) : ℝ)) =
        1 / ((a : ℝ) - 1) - 1 / (((a + r : ℕ) : ℝ) - 1) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [htele]
  have ha1 : 0 < ((a + (b + 1 - a) : ℕ) : ℝ) - 1 := by
    push_cast
    linarith
  linarith [one_div_pos.mpr ha1]

private noncomputable def fPoly (D M : ℕ) : Polynomial ℝ :=
  qPoly M * ∏ k ∈ Finset.Ico 1 (M + 1), ePoly D k

private lemma fPoly_eq_tail_prod {D M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) :
    fPoly D N = fPoly D M * ∏ k ∈ Finset.Ico (M + 1) (N + 1), (1 + rPoly D k) := by
  unfold fPoly qPoly
  rw [← Finset.prod_Ico_consecutive _ (by omega : 2 ≤ M + 1) (by omega : M + 1 ≤ N + 1)]
  rw [← Finset.prod_Ico_consecutive _ (by omega : 1 ≤ M + 1) (by omega : M + 1 ≤ N + 1)]
  have hr : ∏ k ∈ Finset.Ico (M + 1) (N + 1), (1 + rPoly D k) =
      (∏ k ∈ Finset.Ico (M + 1) (N + 1), (1 + Polynomial.C (((k - 1 : ℕ) : ℝ)⁻¹) * Polynomial.X ^ k)) *
        ∏ k ∈ Finset.Ico (M + 1) (N + 1), ePoly D k := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [rPoly]
  rw [hr]
  ring

private lemma fPoly_eq_factor {D M : ℕ} (hM : 3 ≤ M) :
    fPoly D M = (1 + Polynomial.X ^ 2) * ePoly D 1 * ePoly D 2 *
      ∏ k ∈ Finset.Ico 3 (M + 1), (1 + rPoly D k) := by
  unfold fPoly qPoly
  rw [← Finset.prod_Ico_consecutive _ (by omega : 2 ≤ 3) (by omega : 3 ≤ M + 1)]
  rw [← Finset.prod_Ico_consecutive _ (by omega : 1 ≤ 3) (by omega : 3 ≤ M + 1)]
  have h13 : Finset.Ico 1 3 = {1, 2} := by decide
  have h23 : Finset.Ico 2 3 = {2} := by decide
  rw [h13, h23, Finset.prod_pair (by omega), Finset.prod_singleton]
  have hr : ∏ k ∈ Finset.Ico 3 (M + 1), (1 + rPoly D k) =
      (∏ k ∈ Finset.Ico 3 (M + 1), (1 + Polynomial.C (((k - 1 : ℕ) : ℝ)⁻¹) * Polynomial.X ^ k)) *
        ∏ k ∈ Finset.Ico 3 (M + 1), ePoly D k := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [rPoly]
  rw [hr]
  simp only [Nat.reduceSub, Nat.cast_one, inv_one, Polynomial.C_1, one_mul]
  ring

private lemma l1Norm_fPoly_le {D M : ℕ} (hD : 2 ≤ D) (hM : 3 ≤ M) :
    l1Norm (fPoly D M) ≤ 2 * Real.exp (7 / 2) := by
  rw [fPoly_eq_factor hM]
  have h1x2 : l1Norm (1 + Polynomial.X ^ 2) ≤ 2 := by
    refine (l1Norm_add 1 (Polynomial.X ^ 2)).trans ?_
    have hX2 : l1Norm (Polynomial.X ^ 2) = 1 := by
      simpa using l1Norm_C_mul_X_pow 1 2
    rw [l1Norm_one, hX2]
    norm_num
  have he1 : l1Norm (ePoly D 1) ≤ Real.exp 1 := by
    simpa using l1Norm_ePoly_le D 1
  have he2 : l1Norm (ePoly D 2) ≤ Real.exp (1 / 2) := by
    simpa using l1Norm_ePoly_le D 2
  have htail : l1Norm (∏ k ∈ Finset.Ico 3 (M + 1), (1 + rPoly D k)) ≤ Real.exp 2 := by
    have h1 := l1Norm_prod_one_add_sub_one_le (Finset.Ico 3 (M + 1)) (rPoly D)
    have hsub : l1Norm (∏ k ∈ Finset.Ico 3 (M + 1), (1 + rPoly D k)) ≤
        1 + l1Norm (∏ k ∈ Finset.Ico 3 (M + 1), (1 + rPoly D k) - 1) := by
      have heq : ∏ k ∈ Finset.Ico 3 (M + 1), (1 + rPoly D k) =
          1 + (∏ k ∈ Finset.Ico 3 (M + 1), (1 + rPoly D k) - 1) := by ring
      conv_lhs => rw [heq]
      exact (l1Norm_add _ _).trans (by rw [l1Norm_one])
    have hsum : ∑ k ∈ Finset.Ico 3 (M + 1), l1Norm (rPoly D k) ≤ 2 := by
      have hterm : ∑ k ∈ Finset.Ico 3 (M + 1), l1Norm (rPoly D k) ≤
          4 * ∑ k ∈ Finset.Ico 3 (M + 1), 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        have hk3 : 3 ≤ k := (Finset.mem_Ico.mp hk).1
        calc
          l1Norm (rPoly D k) ≤ 4 / ((k : ℝ) * ((k : ℝ) - 1)) := l1Norm_rPoly_le hD hk3
          _ = 4 * (1 / ((k : ℝ) * ((k : ℝ) - 1))) := by ring
      have htele := sum_Ico_inv_mul_pred_le (a := 3) (b := M) (by omega) hM
      have hhalf : (1 : ℝ) / ((3 : ℕ) : ℝ) - 1 = -2/3 := by norm_num
      have htele2 : ∑ k ∈ Finset.Ico 3 (M + 1), 1 / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 / 2 :=
        htele.trans_eq (by norm_num)
      linarith
    exact hsub.trans (by linarith [Real.exp_le_exp.mpr hsum])
  have h12 : l1Norm ((1 + Polynomial.X ^ 2) * ePoly D 1) ≤ 2 * Real.exp 1 :=
    (l1Norm_mul _ _).trans (mul_le_mul h1x2 he1 (l1Norm_nonneg _) (by norm_num))
  have h123 : l1Norm ((1 + Polynomial.X ^ 2) * ePoly D 1 * ePoly D 2) ≤
      (2 * Real.exp 1) * Real.exp (1 / 2) :=
    (l1Norm_mul _ _).trans (mul_le_mul h12 he2 (l1Norm_nonneg _) (by positivity))
  have hfull : l1Norm ((1 + Polynomial.X ^ 2) * ePoly D 1 * ePoly D 2 *
      ∏ k ∈ Finset.Ico 3 (M + 1), (1 + rPoly D k)) ≤
      ((2 * Real.exp 1) * Real.exp (1 / 2)) * Real.exp 2 :=
    (l1Norm_mul _ _).trans (mul_le_mul h123 htail (l1Norm_nonneg _) (by positivity))
  refine hfull.trans_eq ?_
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  norm_num

/-! ### Part 5: Evaluation `F_{n, n}(1) → exp(-γ)` -/

private lemma eval_one_qPoly {n : ℕ} (hn : 1 ≤ n) : (qPoly n).eval 1 = (n : ℝ) := by
  unfold qPoly
  rw [Polynomial.eval_prod]
  have hterm : ∀ k ∈ Finset.Ico 2 (n + 1),
      (1 + Polynomial.C (((k - 1 : ℕ) : ℝ)⁻¹) * Polynomial.X ^ k).eval 1 =
        (k : ℝ) / ((k - 1 : ℕ) : ℝ) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk1 : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkc : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      ring
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
    field_simp [hk1]
    exact hkc
  have hprod_id : ∀ m : ℕ, 1 ≤ m →
      ∏ k ∈ Finset.Ico 2 (m + 1), ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) = (m : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ih =>
      rcases r with _ | k
      · simp
      · rw [Finset.prod_Ico_succ_top (by omega : 2 ≤ k + 1 + 1), ih (by omega)]
        simp only [Nat.add_sub_cancel]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hk1]
  rw [Finset.prod_congr rfl hterm, hprod_id n hn]

private lemma scalar_prod_one_add_sub_one_le {ι : Type*} (s : Finset ι) (d : ι → ℝ) :
    |∏ i ∈ s, (1 + d i) - 1| ≤ Real.exp (∑ i ∈ s, |d i|) - 1 := by
  classical
  have h1 : |∏ i ∈ s, (1 + d i) - 1| ≤ ∏ i ∈ s, (1 + |d i|) - 1 := by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      let P := ∏ i ∈ s, (1 + d i)
      let U := ∏ i ∈ s, (1 + |d i|)
      have hU : 1 ≤ U := Finset.one_le_prod fun i _ => by linarith [abs_nonneg (d i)]
      have heq : (1 + d a) * P - 1 = (1 + d a) * (P - 1) + d a := by ring
      rw [heq]
      refine (abs_add_le _ _).trans ?_
      have h1a : |1 + d a| ≤ 1 + |d a| := (abs_add_le 1 (d a)).trans (by simp)
      have hmul : |(1 + d a) * (P - 1)| ≤ (1 + |d a|) * (U - 1) := by
        rw [abs_mul]
        exact mul_le_mul h1a ih (abs_nonneg _) (by positivity)
      nlinarith
  refine h1.trans ?_
  rw [Real.exp_sum]
  refine sub_le_sub_right
    (Finset.prod_le_prod (fun i _ => by linarith [abs_nonneg (d i)]) ?_) 1
  intro i _
  linarith [Real.add_one_le_exp |d i|]

private lemma tendsto_prod_ePoly_mul_exp_harmonic :
    Filter.Tendsto
      (fun n : ℕ => (∏ k ∈ Finset.Ico 1 (n + 1), (ePoly n k).eval 1) * Real.exp (harmonic n))
      Filter.atTop (nhds 1) := by
  have hharm : ∀ n : ℕ, (harmonic n : ℝ) = ∑ k ∈ Finset.Ico 1 (n + 1), (k : ℝ)⁻¹ := by
    intro n
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => by ring_nf
  have hratio : ∀ n : ℕ, 1 ≤ n →
      (∏ k ∈ Finset.Ico 1 (n + 1), (ePoly n k).eval 1) * Real.exp (harmonic n) =
        ∏ k ∈ Finset.Ico 1 (n + 1), (1 + ((ePoly n k).eval 1 * Real.exp ((k : ℝ)⁻¹) - 1)) := by
    intro n _
    rw [hharm n, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => by ring
  have hbound : ∀ n : ℕ, 1 ≤ n →
      |(∏ k ∈ Finset.Ico 1 (n + 1), (ePoly n k).eval 1) * Real.exp (harmonic n) - 1| ≤
        Real.exp (2 * Real.exp 1 / (n : ℝ)) - 1 := by
    intro n hn
    rw [hratio n hn]
    refine (scalar_prod_one_add_sub_one_le _ _).trans ?_
    refine sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1
    have hterm : ∀ k ∈ Finset.Ico 1 (n + 1),
        |(ePoly n k).eval 1 * Real.exp ((k : ℝ)⁻¹) - 1| ≤
          2 * Real.exp 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have heval : (ePoly n k).eval 1 =
          ∑ m ∈ Finset.range (n + 1), (-((k : ℝ)⁻¹)) ^ m / (m.factorial : ℝ) := by
        unfold ePoly expMonomialPoly
        rw [Polynomial.eval_finsetSum]
        simp
      have hexp : |Real.exp (-((k : ℝ)⁻¹)) - (ePoly n k).eval 1| ≤
          (|-((k : ℝ)⁻¹)|) ^ (n + 1) *
            (((n + 1).succ : ℝ) / (((n + 1).factorial : ℝ) * ((n + 1 : ℕ) : ℝ))) := by
        rw [heval]
        exact Real.exp_bound
          (by rw [abs_neg, abs_inv, Nat.abs_cast]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hk1))
          (Nat.succ_pos n)
      have hpow1 : (|-((k : ℝ)⁻¹)|) ^ (n + 1) ≤ 1 := by
        rw [abs_neg, abs_inv, Nat.abs_cast]
        exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hk1))
      have hfrac2 : ((n + 1).succ : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : (n : ℝ) ≥ 1 := by exact_mod_cast hn
        push_cast
        linarith
      have hfac_n : (n : ℝ) ≤ (n.factorial : ℝ) := by
        exact_mod_cast Nat.self_le_factorial n
      have hfac_prod : (n : ℝ) * ((n : ℝ) + 1) ≤ ((n + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        push_cast
        rw [mul_comm (n : ℝ)]
        exact mul_le_mul_of_nonneg_left hfac_n (by positivity)
      have hdiff_le : |(ePoly n k).eval 1 - Real.exp (-((k : ℝ)⁻¹))| ≤
          2 / ((n : ℝ) * ((n : ℝ) + 1)) := by
        rw [abs_sub_comm]
        calc
          |Real.exp (-((k : ℝ)⁻¹)) - (ePoly n k).eval 1|
              ≤ 1 * ((((n + 1).succ : ℝ) / ((n + 1 : ℕ) : ℝ)) / ((n + 1).factorial : ℝ)) := by
                refine hexp.trans ?_
                have hnonneg :
                    0 ≤ (((n + 1).succ : ℝ) / (((n + 1).factorial : ℝ) * ((n + 1 : ℕ) : ℝ))) := by
                  positivity
                calc
                  (|-((k : ℝ)⁻¹)|) ^ (n + 1) *
                      (((n + 1).succ : ℝ) / (((n + 1).factorial : ℝ) * ((n + 1 : ℕ) : ℝ)))
                      ≤ 1 * (((n + 1).succ : ℝ) /
                          (((n + 1).factorial : ℝ) * ((n + 1 : ℕ) : ℝ))) :=
                    mul_le_mul_of_nonneg_right hpow1 hnonneg
                  _ = 1 * ((((n + 1).succ : ℝ) / ((n + 1 : ℕ) : ℝ)) /
                          ((n + 1).factorial : ℝ)) := by ring
          _ ≤ 2 / ((n + 1).factorial : ℝ) := by
                rw [one_mul]
                exact div_le_div_of_nonneg_right hfrac2 (by positivity)
          _ ≤ 2 / ((n : ℝ) * ((n : ℝ) + 1)) := by
                have hn_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) + 1) := by
                  have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
                  positivity
                exact div_le_div_of_nonneg_left (by norm_num) hn_pos hfac_prod
      have heqk : (ePoly n k).eval 1 * Real.exp ((k : ℝ)⁻¹) - 1 =
          ((ePoly n k).eval 1 - Real.exp (-((k : ℝ)⁻¹))) * Real.exp ((k : ℝ)⁻¹) := by
        rw [sub_mul, Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _)]
      rw [heqk, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp1 : Real.exp ((k : ℝ)⁻¹) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hk1))
      calc
        |(ePoly n k).eval 1 - Real.exp (-((k : ℝ)⁻¹))| * Real.exp ((k : ℝ)⁻¹)
            ≤ (2 / ((n : ℝ) * ((n : ℝ) + 1))) * Real.exp 1 :=
          mul_le_mul hdiff_le hexp1 (by positivity) (by positivity)
        _ = 2 * Real.exp 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, show n + 1 - 1 = n by omega, nsmul_eq_mul]
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hden : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
    calc
      (n : ℝ) * (2 * Real.exp 1 / ((n : ℝ) * ((n : ℝ) + 1)))
          = 2 * Real.exp 1 / ((n : ℝ) + 1) := by field_simp [hn0]
      _ ≤ 2 * Real.exp 1 / (n : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) hden
  have hlim : Filter.Tendsto (fun n : ℕ => Real.exp (2 * Real.exp 1 / (n : ℝ)) - 1)
      Filter.atTop (nhds 0) := by
    have hdiv : Filter.Tendsto (fun n : ℕ => 2 * Real.exp 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using ((Real.continuous_exp.tendsto 0).comp hdiv).sub_const 1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun n => abs_nonneg _)
    (Filter.eventually_atTop.mpr ⟨1, hbound⟩) hlim

private lemma tendsto_eval_one_fPoly :
    Filter.Tendsto (fun n : ℕ => (fPoly n n).eval 1) Filter.atTop
      (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
  have h1 : Filter.Tendsto
      (fun n : ℕ => Real.exp (-((harmonic n : ℝ) - Real.log (n : ℝ))))
      Filter.atTop (nhds (Real.exp (-Real.eulerMascheroniConstant))) :=
    (Real.continuous_exp.tendsto _).comp Real.tendsto_harmonic_sub_log.neg
  have hprod := h1.mul tendsto_prod_ePoly_mul_exp_harmonic
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [fPoly, Polynomial.eval_mul, eval_one_qPoly hn, Polynomial.eval_prod]
  have hexp : Real.exp (-((harmonic n : ℝ) - Real.log (n : ℝ))) =
      (n : ℝ) * (Real.exp (harmonic n))⁻¹ := by
    rw [neg_sub, Real.exp_sub, Real.exp_log hnpos, div_eq_mul_inv]
  rw [hexp]
  field_simp [Real.exp_ne_zero (harmonic n : ℝ)]

/-! ### Part 6: Main Proof -/

theorem main_proof : type_of% @OMA.S_oeis_a368246.main := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hratio : Filter.Tendsto
      (fun n : ℕ => (OMA.S_oeis_a368246.a n : ℝ) / ((n - 1).factorial : ℝ))
      Filter.atTop (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
    have hcoeff_eq : ∀ᶠ n : ℕ in Filter.atTop,
        (OMA.S_oeis_a368246.a n : ℝ) / ((n - 1).factorial : ℝ) =
          (fPoly n n).eval 1 - tailSum n (fPoly n n) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [a_div_factorial_eq_coeff hn, ← sum_range_one_sub_X_mul_coeff (qPoly n) hn]
      have hmod_f : ModDeg n (fPoly n n) ((1 - Polynomial.X) * qPoly n) := by
        rw [fPoly, mul_comm]
        exact (modDeg_prod_ePoly hn).mul (ModDeg.refl n (qPoly n))
      have hsum_eq : ∑ j ∈ Finset.range n, ((1 - Polynomial.X) * qPoly n).coeff j =
          ∑ j ∈ Finset.range n, (fPoly n n).coeff j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        exact (hmod_f j (by have := Finset.mem_range.mp hj; omega)).symm
      rw [hsum_eq, tailSum]
      ring
    have htail_zero : Filter.Tendsto (fun n : ℕ => tailSum n (fPoly n n)) Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hC_pos : 0 < 2 * Real.exp (7 / 2) := by positivity
      have hexp0 : Filter.Tendsto (fun m : ℕ => 2 * Real.exp (7 / 2) * (Real.exp (4 / (m : ℝ)) - 1))
          Filter.atTop (nhds 0) := by
        have hdiv : Filter.Tendsto (fun m : ℕ => 4 / (m : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hexp : Filter.Tendsto (fun m : ℕ => Real.exp (4 / (m : ℝ)) - 1) Filter.atTop (nhds 0) := by
          simpa using ((Real.continuous_exp.tendsto 0).comp hdiv).sub_const 1
        simpa using tendsto_const_nhds.mul hexp
      obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hexp0) (ε / 2) (by linarith)
      let M := max M₀ 3
      have hM3 : 3 ≤ M := le_max_right M₀ 3
      have hM_bound : 2 * Real.exp (7 / 2) * (Real.exp (4 / (M : ℝ)) - 1) < ε / 2 := by
        have h := hM₀ M (le_max_left M₀ 3)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg] at h
        · exact h
        · have : 0 ≤ Real.exp (4 / (M : ℝ)) - 1 := by
            linarith [Real.one_le_exp (by positivity : 0 ≤ 4 / (M : ℝ))]
          positivity
      let K := l1Norm (qPoly M) * (M : ℝ) * (Real.exp 1) ^ M
      have hpow0 : Filter.Tendsto (fun d : ℕ => K * (1 / 2 : ℝ) ^ d) Filter.atTop (nhds 0) := by
        have hgeom := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)
        simpa using tendsto_const_nhds.mul hgeom
      obtain ⟨D₀, hD₀⟩ := (Metric.tendsto_atTop.mp hpow0) (ε / 2) (by linarith)
      let D := max D₀ 3
      have hD3 : 3 ≤ D := le_max_right D₀ 3
      have hD_bound : K * (1 / 2 : ℝ) ^ D < ε / 2 := by
        have h := hD₀ D (le_max_left D₀ 3)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg] at h
        · exact h
        · have : 0 ≤ l1Norm (qPoly M) := l1Norm_nonneg _
          positivity
      let N := max (max M D) ((fPoly D M).natDegree + 1)
      refine ⟨N, fun n hn => ?_⟩
      have hMn : M ≤ n := le_trans (le_max_left M D) (le_trans (le_max_left _ _) hn)
      have hDn : D ≤ n := le_trans (le_max_right M D) (le_trans (le_max_left _ _) hn)
      have hdegn : (fPoly D M).natDegree < n := by
        have := le_trans (le_max_right _ _) hn
        omega
      have hdecomp : fPoly n n = (fPoly n n - fPoly n M) + (fPoly n M - fPoly D M) + fPoly D M := by
        ring
      rw [Real.dist_eq, sub_zero]
      have hts : tailSum n (fPoly n n) =
          tailSum n (fPoly n n - fPoly n M) + tailSum n (fPoly n M - fPoly D M) := by
        conv_lhs => rw [hdecomp]
        rw [tailSum_add, tailSum_add, tailSum_eq_zero_of_natDegree_lt hdegn, add_zero]
      rw [hts]
      have hp1 : |tailSum n (fPoly n n - fPoly n M)| ≤
          2 * Real.exp (7 / 2) * (Real.exp (4 / (M : ℝ)) - 1) := by
        refine (abs_tailSum_le_l1Norm _ _).trans ?_
        rw [fPoly_eq_tail_prod (by omega : 2 ≤ M) hMn]
        have heq : fPoly n M * ∏ k ∈ Finset.Ico (M + 1) (n + 1), (1 + rPoly n k) - fPoly n M =
            fPoly n M * (∏ k ∈ Finset.Ico (M + 1) (n + 1), (1 + rPoly n k) - 1) := by ring
        rw [heq]
        have hfM : l1Norm (fPoly n M) ≤ 2 * Real.exp (7 / 2) :=
          l1Norm_fPoly_le (by omega) hM3
        have htail : l1Norm (∏ k ∈ Finset.Ico (M + 1) (n + 1), (1 + rPoly n k) - 1) ≤
            Real.exp (4 / (M : ℝ)) - 1 := by
          refine (l1Norm_prod_one_add_sub_one_le _ _).trans ?_
          refine sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1
          by_cases hMn_eq : M = n
          · subst hMn_eq
            simp
            positivity
          · have hMn1 : M + 1 ≤ n := by omega
            have hterm : ∑ k ∈ Finset.Ico (M + 1) (n + 1), l1Norm (rPoly n k) ≤
                4 * ∑ k ∈ Finset.Ico (M + 1) (n + 1), 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun k hk => ?_
              have hk3 : 3 ≤ k := by
                have := (Finset.mem_Ico.mp hk).1
                omega
              calc
                l1Norm (rPoly n k) ≤ 4 / ((k : ℝ) * ((k : ℝ) - 1)) :=
                  l1Norm_rPoly_le (by omega) hk3
                _ = 4 * (1 / ((k : ℝ) * ((k : ℝ) - 1))) := by ring
            have htele := sum_Ico_inv_mul_pred_le (a := M + 1) (b := n) (by omega) hMn1
            have hm_cast : ((M + 1 : ℕ) : ℝ) - 1 = (M : ℝ) := by push_cast; ring
            rw [hm_cast] at htele
            calc
              ∑ k ∈ Finset.Ico (M + 1) (n + 1), l1Norm (rPoly n k)
                  ≤ 4 * ∑ k ∈ Finset.Ico (M + 1) (n + 1), 1 / ((k : ℝ) * ((k : ℝ) - 1)) := hterm
              _ ≤ 4 * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left htele (by norm_num)
              _ = 4 / (M : ℝ) := by ring
        refine (l1Norm_mul _ _).trans ?_
        exact mul_le_mul hfM htail (l1Norm_nonneg _) (by positivity)
      have hp2 : |tailSum n (fPoly n M - fPoly D M)| ≤ K * (1 / 2 : ℝ) ^ D := by
        refine (abs_tailSum_le_l1Norm _ _).trans ?_
        have heq : fPoly n M - fPoly D M =
            qPoly M * (∏ k ∈ Finset.Ico 1 (M + 1), ePoly n k -
              ∏ k ∈ Finset.Ico 1 (M + 1), ePoly D k) := by
          unfold fPoly
          ring
        rw [heq]
        refine (l1Norm_mul _ _).trans ?_
        have hdiff := l1Norm_prod_sub_prod_le (Finset.Ico 1 (M + 1)) (ePoly n) (ePoly D)
          (Real.exp 1) ((1 / 2 : ℝ) ^ D) (Real.one_le_exp (by norm_num)) (by positivity)
          (fun k hk => (l1Norm_ePoly_le n k).trans (Real.exp_le_exp.mpr (by
            rw [one_div]
            exact inv_le_one_of_one_le₀ (by exact_mod_cast (Finset.mem_Ico.mp hk).1))))
          (fun k hk => (l1Norm_ePoly_le D k).trans (Real.exp_le_exp.mpr (by
            rw [one_div]
            exact inv_le_one_of_one_le₀ (by exact_mod_cast (Finset.mem_Ico.mp hk).1))))
          (fun k hk => l1Norm_ePoly_sub_le hD3 hDn (Finset.mem_Ico.mp hk).1)
        simp only [Nat.card_Ico] at hdiff
        have hcard : M + 1 - 1 = M := by omega
        rw [hcard] at hdiff
        have hq : 0 ≤ l1Norm (qPoly M) := l1Norm_nonneg _
        calc
          l1Norm (qPoly M) *
              l1Norm (∏ k ∈ Finset.Ico 1 (M + 1), ePoly n k -
                ∏ k ∈ Finset.Ico 1 (M + 1), ePoly D k)
              ≤ l1Norm (qPoly M) * ((M : ℝ) * (Real.exp 1) ^ M * (1 / 2 : ℝ) ^ D) :=
            mul_le_mul_of_nonneg_left hdiff hq
          _ = K * (1 / 2 : ℝ) ^ D := by dsimp only [K]; ring
      exact (abs_add_le _ _).trans_lt (by linarith)
    have hsub := tendsto_eval_one_fPoly.sub htail_zero
    rw [sub_zero] at hsub
    exact hsub.congr' (by filter_upwards [hcoeff_eq] with n hn; exact hn.symm)
  have h1 : Filter.Tendsto
      (fun n : ℕ => ((OMA.S_oeis_a368246.a n : ℝ) / ((n - 1).factorial : ℝ)) /
        Real.exp (-Real.eulerMascheroniConstant))
      Filter.atTop (nhds 1) := by
    simpa [div_self (Real.exp_ne_zero _)] using
      hratio.div_const (Real.exp (-Real.eulerMascheroniConstant))
  refine h1.congr' ?_
  filter_upwards with n
  simp only [Pi.div_apply]
  rw [div_div, mul_comm ((n - 1).factorial : ℝ)]

end OMA.A368246

theorem OMA.solution : type_of% @OMA.S_oeis_a368246.main := OMA.A368246.main_proof
