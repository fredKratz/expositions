import OMAStatements.S_arxiv_2506_06457

-- Problem: arxiv-2506.06457
-- Credit: @apullin
-- The Hasse–Witt matrix and conjecture are from Bouchet, Davis, Groen, Porat, and York,
-- arXiv:2506.06457, Sections 2.2 and 4.3.

namespace HasseWitt

open OMA.S_arxiv_2506_06457 Polynomial

theorem rank_lt_iff_det_eq_zero {k : Type*} [Field k] {g : ℕ}
    (A : Matrix (Fin g) (Fin g) k) : A.rank < g ↔ A.det = 0 := by
  constructor
  · intro hr
    by_contra h
    have := Matrix.rank_of_det_ne_zero h
    simp at this
    omega
  · intro hd
    by_contra! hr
    have he : A.rank = g := le_antisymm A.rank_le_width hr
    have hi : LinearIndependent k A.col := by
      rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
        ← Matrix.rank_eq_finrank_span_cols, he]
    exact (isUnit_iff_ne_zero.mp <|
      (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hi)) hd

theorem det_semilinearPower_eq_zero {k : Type*} [Field k] (p : ℕ) [ExpChar k p]
    {g : ℕ} (A : Matrix (Fin g) (Fin g) k) (n : ℕ) (hn : 0 < n) :
    (semilinearPower p A n).det = 0 ↔ A.det = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    have hm := (iterateFrobenius k p n).map_det A
    change _ = (A.map (fun a ↦ a ^ (p ^ n))).det at hm
    rw [semilinearPower, Matrix.det_mul, ← hm]
    have hf : iterateFrobenius k p n A.det = 0 ↔ A.det = 0 :=
      map_eq_zero_iff _ (RingHom.injective _)
    rw [mul_eq_zero, hf]
    cases n with
    | zero => simp [semilinearPower]
    | succ n =>
      rw [det_semilinearPower_eq_zero p A (n + 1) (Nat.succ_pos _), or_self]

theorem pRank_le_pred_iff {k : Type*} [Field k] (p : ℕ) [ExpChar k p]
    {g : ℕ} (hg : 0 < g) (f : k[X]) :
    pRank p g f ≤ g - 1 ↔ (hasseWittMatrix p g f).det = 0 := by
  rw [pRank, ← det_semilinearPower_eq_zero p _ g hg, ← rank_lt_iff_det_eq_zero]
  omega

/-- Ring version of the matrix in the statement, for the generic polynomial. -/
noncomputable def matrix {R : Type*} [CommRing R] (p g : ℕ) (f : R[X]) : Matrix (Fin g) (Fin g) R :=
  Matrix.of fun i j ↦
    if (i : ℕ) + 1 ≤ ((j : ℕ) + 1) * p then
      (f ^ ((p - 1) / 2)).coeff (((j : ℕ) + 1) * p - ((i : ℕ) + 1))
    else 0

noncomputable def determinant {R : Type*} [CommRing R] (p g : ℕ) (f : R[X]) : R :=
  (matrix p g f).det

theorem determinant_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (p g : ℕ) (f : R[X]) :
    φ (determinant p g f) = determinant p g (f.map φ) := by
  rw [determinant, φ.map_det, determinant]
  congr 1
  ext i j
  change φ (if (i : ℕ) + 1 ≤ ((j : ℕ) + 1) * p then _ else 0) =
    if (i : ℕ) + 1 ≤ ((j : ℕ) + 1) * p then _ else 0
  by_cases h : (i : ℕ) + 1 ≤ ((j : ℕ) + 1) * p <;>
    simp only [h, if_true, if_false, map_zero, ← Polynomial.map_pow, Polynomial.coeff_map]

theorem determinant_X_sq_mul {R : Type*} [CommRing R] {p : ℕ} (r : ℕ)
    (hp : p = 2 * r + 1) (g : ℕ) (f : R[X]) :
    determinant p (g + 1) (X ^ 2 * f) = (f.coeff 0) ^ r * determinant p g f := by
  have he : (p - 1) / 2 = r := by omega
  have hpow : (X ^ 2 * f) ^ ((p - 1) / 2) = X ^ (p - 1) * f ^ r := by
    rw [he, mul_pow, ← pow_mul]
    congr 2
    omega
  unfold determinant
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hzero (i : Fin g) : matrix p (g + 1) (X ^ 2 * f) i.succ 0 = 0 := by
    have hv : (i.succ : ℕ) = (i : ℕ) + 1 := rfl
    simp only [matrix, Matrix.of_apply, Fin.val_zero, Nat.zero_add, one_mul]
    by_cases hi : (i.succ : ℕ) + 1 ≤ p
    · have hl : p - (↑i.succ + 1) < p - 1 := by omega
      rw [if_pos hi, hpow, coeff_X_pow_mul', if_neg (not_le_of_gt hl)]
    · rw [if_neg hi]
  have hhead : matrix p (g + 1) (X ^ 2 * f) 0 0 = (f.coeff 0) ^ r := by
    have hp' : 1 ≤ p := by omega
    simp only [matrix, Matrix.of_apply, Fin.val_zero, Nat.zero_add, one_mul]
    rw [if_pos hp', hpow, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
    exact map_pow Polynomial.constantCoeff f r
  have htail : (matrix p (g + 1) (X ^ 2 * f)).submatrix Fin.succ Fin.succ =
      matrix p g f := by
    ext i j
    have h₁ : ((j.succ : ℕ) + 1) * p = ((j : ℕ) + 1) * p + p := by
      simp [Nat.add_mul]
    have h₂ : (i.succ : ℕ) + 1 = (i : ℕ) + 2 := rfl
    change (if (i.succ : ℕ) + 1 ≤ ((j.succ : ℕ) + 1) * p then
        ((X ^ 2 * f) ^ ((p - 1) / 2)).coeff
          (((j.succ : ℕ) + 1) * p - ((i.succ : ℕ) + 1)) else 0) =
      if (i : ℕ) + 1 ≤ ((j : ℕ) + 1) * p then _ else 0
    rw [h₁, h₂, hpow]
    by_cases hij : (i : ℕ) + 1 ≤ ((j : ℕ) + 1) * p
    · have h₃ : (i : ℕ) + 2 ≤ ((j : ℕ) + 1) * p + p := by omega
      have h₄ : p - 1 ≤ ((j : ℕ) + 1) * p + p - ((i : ℕ) + 2) := by omega
      have h₅ : ((j : ℕ) + 1) * p + p - ((i : ℕ) + 2) - (p - 1) =
          ((j : ℕ) + 1) * p - ((i : ℕ) + 1) := by omega
      rw [if_pos h₃, if_pos hij, coeff_X_pow_mul', if_pos h₄, h₅, he]
    · rw [if_neg hij]
      split_ifs with h₄
      · rw [coeff_X_pow_mul', if_neg (by omega)]
      · rfl
  simp [hzero, hhead, htail]

theorem determinant_drop_top {R : Type*} [CommRing R] {p : ℕ} (r : ℕ)
    (hp : p = 2 * r + 1) (g : ℕ) (f : R[X]) (hf : f.natDegree ≤ 2 * g + 2) :
    determinant p (g + 1) f = (f.coeff (2 * g + 2)) ^ r * determinant p g f := by
  have he : (p - 1) / 2 = r := by omega
  have hidx : (g + 1) * p = r * (2 * g + 2) + (g + 1) := by rw [hp]; ring
  have hd := Polynomial.natDegree_pow_le_of_le r hf
  have hzero (i : Fin g) : matrix p (g + 1) f i.castSucc (Fin.last g) = 0 := by
    simp only [matrix, Matrix.of_apply, Fin.val_castSucc, Fin.val_last, he, hidx]
    split_ifs
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by have := i.isLt; omega)
    · rfl
  have hlast : matrix p (g + 1) f (Fin.last g) (Fin.last g) = (f.coeff (2 * g + 2)) ^ r := by
    simp only [matrix, Matrix.of_apply, Fin.val_last, he, hidx]
    rw [if_pos (by omega), Nat.add_sub_cancel]
    exact Polynomial.coeff_pow_of_natDegree_le hf
  have hsub : (matrix p (g + 1) f).submatrix Fin.castSucc Fin.castSucc = matrix p g f := rfl
  unfold determinant
  rw [Matrix.det_succ_column _ (Fin.last g), Fin.sum_univ_castSucc]
  simp [hzero, hlast, hsub]

theorem determinant_one {R : Type*} [CommRing R] {p : ℕ} (r : ℕ) (hp : p = 2 * r + 1)
    (f : R[X]) : determinant p 1 f = (f ^ r).coeff (2 * r) := by
  rw [determinant, Matrix.det_fin_one]
  simp only [matrix, Matrix.of_apply, Fin.val_zero, Nat.zero_add, one_mul]
  have he : (p - 1) / 2 = r := by omega
  rw [if_pos (by omega), he, show p - 1 = 2 * r by omega]

section Coefficients

variable {R : Type*} [CommRing R]

noncomputable def coefficientPolynomial {n : ℕ} (c : Fin n → R) : R[X] :=
  ∑ i : Fin n, C (c i) * X ^ (i : ℕ)

theorem coefficientPolynomial_coeff {n : ℕ} (c : Fin n → R) (m : ℕ) :
    (coefficientPolynomial c).coeff m = if hm : m < n then c ⟨m, hm⟩ else 0 := by
  classical
  simp only [coefficientPolynomial, finsetSum_coeff, coeff_C_mul_X_pow]
  split_ifs with hm
  · rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin n)]
    · simp
    · intro i _ hi
      exact if_neg (fun he ↦ hi (Fin.ext he.symm))
    · simp
  · apply Finset.sum_eq_zero
    intro i _
    apply if_neg
    intro he
    exact hm (he.symm ▸ i.isLt)

theorem coefficientPolynomial_natDegree_le {n : ℕ} (c : Fin (n + 1) → R) :
    (coefficientPolynomial c).natDegree ≤ n := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro m hm
  rw [coefficientPolynomial_coeff, dif_neg (by omega)]

theorem coefficientPolynomial_coeffs {n : ℕ} (f : R[X]) (hf : f.natDegree ≤ n) :
    coefficientPolynomial (fun i : Fin (n + 1) ↦ f.coeff i) = f := by
  ext m
  rw [coefficientPolynomial_coeff]
  split_ifs with hm
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

noncomputable def generic (p g : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin (2 * g + 3)) R :=
  determinant p g (coefficientPolynomial MvPolynomial.X)

theorem generic_aeval {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    (p g : ℕ) (c : Fin (2 * g + 3) → S) :
    MvPolynomial.aeval c (generic p g k) = determinant p g (coefficientPolynomial c) := by
  unfold generic
  change (MvPolynomial.aeval (R := k) c).toRingHom (determinant p g _) = _
  rw [determinant_map]
  congr 1
  simp [coefficientPolynomial, Polynomial.map_sum, Polynomial.map_mul]

theorem mem_nonOrdinaryLocus_iff {p : ℕ} [Fact p.Prime] {g : ℕ} (hg : 0 < g)
    (c : Fin (2 * g + 3) → AlgebraicClosure (ZMod p)) :
    c ∈ nonOrdinaryLocus p g ↔ 2 * g + 1 ≤ (polyOfCoeffs c).natDegree ∧
      (polyOfCoeffs c).Separable ∧
        MvPolynomial.aeval c (generic p g (AlgebraicClosure (ZMod p))) = 0 := by
  simp only [nonOrdinaryLocus, Set.mem_ofPred_eq, pRank_le_pred_iff p hg, generic_aeval]
  rfl

end Coefficients

section Weights

open MvPolynomial in
theorem coeff_pow_weighted {k σ : Type*} [CommRing k] {w : σ → ℕ}
    (f : Polynomial (MvPolynomial σ k)) (a b : ℕ)
    (hf : ∀ m, (f.coeff m).IsWeightedHomogeneous w (a * m + b)) (r n : ℕ) :
    ((f ^ r).coeff n).IsWeightedHomogeneous w (a * n + b * r) := by
  induction r generalizing n with
  | zero =>
    cases n with
    | zero => simpa using isWeightedHomogeneous_one k w
    | succ n =>
      rw [pow_zero, Polynomial.coeff_one, if_neg (Nat.succ_ne_zero _)]
      exact isWeightedHomogeneous_zero k w _
  | succ r ih =>
    rw [pow_succ, Polynomial.coeff_mul]
    apply IsWeightedHomogeneous.sum
    intro ij hij
    have hsum : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    convert (ih ij.1).mul (hf ij.2) using 1
    rw [← hsum]
    ring

open MvPolynomial in
theorem generic_weighted {k : Type*} [CommRing k] (r g a b : ℕ) :
    (generic (2 * r + 1) g k).IsWeightedHomogeneous
      (fun i : Fin (2 * g + 3) ↦ a * (i : ℕ) + b)
      (a * (r * g * (g + 1)) + b * r * g) := by
  classical
  let w : Fin (2 * g + 3) → ℕ := fun i ↦ a * (i : ℕ) + b
  let f : Polynomial (MvPolynomial (Fin (2 * g + 3)) k) := coefficientPolynomial MvPolynomial.X
  have hf (m : ℕ) : (f.coeff m).IsWeightedHomogeneous w (a * m + b) := by
    dsimp only [f]
    rw [coefficientPolynomial_coeff]
    split_ifs with hm
    · exact isWeightedHomogeneous_X k w ⟨m, hm⟩
    · exact isWeightedHomogeneous_zero k w _
  have hs (g : ℕ) : 2 * (∑ i : Fin g, ((i : ℕ) + 1)) = g * (g + 1) := by
    induction g with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc, mul_add, ← show 2 * (∑ i : Fin n, ((i : ℕ) + 1)) =
        2 * (∑ i : Fin n, ((i.castSucc : ℕ) + 1)) by rfl, ih, Fin.val_last]
      ring
  change (matrix (2 * r + 1) g f).det.IsWeightedHomogeneous w _
  rw [Matrix.det_apply]
  apply IsWeightedHomogeneous.sum
  intro τ _
  by_cases hv : ∀ j : Fin g, (τ j : ℕ) + 1 ≤ ((j : ℕ) + 1) * (2 * r + 1)
  · have hval : ∑ j : Fin g, (((j : ℕ) + 1) * (2 * r + 1) - ((τ j : ℕ) + 1)) =
        r * g * (g + 1) := by
      have h₁ : ∑ j : Fin g, ((τ j : ℕ) + 1) = ∑ j : Fin g, ((j : ℕ) + 1) :=
        Equiv.sum_comp τ (fun j ↦ (j : ℕ) + 1)
      have h₂ : (∑ j : Fin g, ((((j : ℕ) + 1) * (2 * r + 1) - ((τ j : ℕ) + 1)) +
          ((τ j : ℕ) + 1))) = ∑ j : Fin g, ((j : ℕ) + 1) * (2 * r + 1) :=
        Finset.sum_congr rfl (fun j _ ↦ Nat.sub_add_cancel (hv j))
      rw [Finset.sum_add_distrib, h₁, ← Finset.sum_mul] at h₂
      -- Cancel the sum of the row indices.
      have h₃ : (∑ j : Fin g, ((j : ℕ) + 1)) * (2 * r + 1) =
          r * g * (g + 1) + ∑ j : Fin g, ((j : ℕ) + 1) := by
        calc
          _ = r * (2 * (∑ j : Fin g, ((j : ℕ) + 1))) + _ := by ring
          _ = _ := by rw [hs]; ring
      omega
    have hp := IsWeightedHomogeneous.prod (Finset.univ : Finset (Fin g))
      (fun j ↦ matrix (2 * r + 1) g f (τ j) j)
      (fun j ↦ a * (((j : ℕ) + 1) * (2 * r + 1) - ((τ j : ℕ) + 1)) + b * r)
      (w := w) (fun j _ ↦ by
        simp only [matrix, Matrix.of_apply, if_pos (hv j), show
          (2 * r + 1 - 1) / 2 = r by omega]
        exact coeff_pow_weighted f a b hf r _)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hval] at hp
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at hp
    rw [show g * (b * r) = b * r * g by ring] at hp
    simpa only [Units.smul_def, zsmul_eq_mul, map_intCast] using
      hp.C_mul (↑(Equiv.Perm.sign τ) : k)
  · push Not at hv
    obtain ⟨j, hj⟩ := hv
    have hz : matrix (2 * r + 1) g f (τ j) j = 0 := by
      simp only [matrix, Matrix.of_apply, if_neg (not_le_of_gt hj)]
    have hz' : (∏ i, matrix (2 * r + 1) g f (τ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hz
    rw [hz', smul_zero]
    exact isWeightedHomogeneous_zero k w _

end Weights

section Scaling

open MvPolynomial

variable {k S σ : Type*} [CommRing k] [CommRing S] [Algebra k S]

theorem aeval_scaled_monomial (v : σ → S) (w : σ → ℕ) (m : σ →₀ ℕ) (c : k) :
    aeval (fun i ↦ Polynomial.C (v i) * Polynomial.X ^ w i) (monomial m c) =
      Polynomial.C (aeval v (monomial m c)) * Polynomial.X ^ Finsupp.weight w m := by
  classical
  simp only [MvPolynomial.aeval_monomial, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul,
    Polynomial.algebraMap_apply, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
    ← pow_mul, ← Finset.prod_pow_eq_pow_sum, map_mul]
  simp only [Nat.cast_id, Nat.mul_comm, mul_assoc]

theorem aeval_scaled {w : σ → ℕ} {n : ℕ} {F : MvPolynomial σ k}
    (hF : F.IsWeightedHomogeneous w n) (v : σ → S) :
    aeval (fun i ↦ Polynomial.C (v i) * Polynomial.X ^ w i) F =
      Polynomial.C (aeval v F) * Polynomial.X ^ n := by
  refine IsWeightedHomogeneous.induction_on (motive := fun F _ ↦
    MvPolynomial.aeval (fun i ↦ Polynomial.C (v i) * Polynomial.X ^ w i) F =
      Polynomial.C (MvPolynomial.aeval v F) * Polynomial.X ^ n) ?_ ?_ ?_ hF
  · simp
  · intro P Q hP hQ iP iQ
    simp [iP, iQ, add_mul]
  · intro m c hm
    rw [aeval_scaled_monomial, hm]

theorem coeff_aeval_scaled_variables (F : MvPolynomial σ k) (w : σ → ℕ) (i : ℕ) :
    (aeval (fun s : σ ↦ Polynomial.C (MvPolynomial.X s : MvPolynomial σ k) *
      Polynomial.X ^ w s) F).coeff i = weightedHomogeneousComponent w i F := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [aeval_scaled_monomial, MvPolynomial.aeval_X_left_apply, Polynomial.coeff_C_mul_X_pow]
    by_cases h : i = Finsupp.weight w m
    · rw [if_pos h, h, (isWeightedHomogeneous_monomial w m c rfl).weightedHomogeneousComponent_same]
    · rw [if_neg h, (isWeightedHomogeneous_monomial w m c rfl).weightedHomogeneousComponent_ne i h]
  | add P Q iP iQ => simp [iP, iQ]

theorem weighted_of_scaled_variables {w : σ → ℕ} {F H : MvPolynomial σ k} {n : ℕ}
    (h : aeval (fun s : σ ↦ Polynomial.C (MvPolynomial.X s : MvPolynomial σ k) *
      Polynomial.X ^ w s) F = Polynomial.C H * Polynomial.X ^ n) :
    F.IsWeightedHomogeneous w n := by
  intro m hm
  by_contra! hnm
  have h' := congrArg (fun P : Polynomial (MvPolynomial σ k) ↦ P.coeff (Finsupp.weight w m)) h
  rw [coeff_aeval_scaled_variables, Polynomial.coeff_C_mul_X_pow, if_neg hnm] at h'
  have h'' := congrArg (MvPolynomial.coeff m) h'
  simp [coeff_weightedHomogeneousComponent] at h''
  exact hm h''

theorem monomial_of_trailing_eq_degree {R : Type*} [Semiring R] (F : Polynomial R)
    (h : F.natTrailingDegree = F.natDegree) :
    F = Polynomial.C (F.coeff F.natDegree) * Polynomial.X ^ F.natDegree := by
  ext j
  rw [Polynomial.coeff_C_mul_X_pow]
  rcases lt_trichotomy j F.natDegree with hj | rfl | hj
  · rw [if_neg hj.ne, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (h.symm ▸ hj)]
  · rw [if_pos rfl]
  · rw [if_neg hj.ne', Polynomial.coeff_eq_zero_of_natDegree_lt hj]

theorem weighted_factors [IsDomain k] {w : σ → ℕ} {F G : MvPolynomial σ k} {n : ℕ}
    (hFG : F * G ≠ 0) (h : (F * G).IsWeightedHomogeneous w n) :
    ∃ a b, F.IsWeightedHomogeneous w a ∧ G.IsWeightedHomogeneous w b := by
  let φ : MvPolynomial σ k →ₐ[k] Polynomial (MvPolynomial σ k) :=
    aeval fun i ↦ Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ w i
  have hφ : φ F * φ G = Polynomial.C (F * G) * Polynomial.X ^ n := by
    rw [← map_mul]
    simpa only [MvPolynomial.aeval_X_left_apply] using
      aeval_scaled h (MvPolynomial.X : σ → MvPolynomial σ k)
  have hnz := mul_ne_zero (Polynomial.C_ne_zero.mpr hFG) (pow_ne_zero n Polynomial.X_ne_zero)
  have hf : φ F ≠ 0 := fun hz ↦ hnz (hφ.symm.trans (by rw [hz, zero_mul]))
  have hg : φ G ≠ 0 := fun hz ↦ hnz (hφ.symm.trans (by rw [hz, mul_zero]))
  have htd : (φ F).natTrailingDegree + (φ G).natTrailingDegree = n := by
    rw [← Polynomial.natTrailingDegree_mul hf hg, hφ, Polynomial.C_mul_X_pow_eq_monomial]
    simp [Polynomial.natTrailingDegree_monomial, hFG]
  have hd : (φ F).natDegree + (φ G).natDegree = n := by
    rw [← Polynomial.natDegree_mul hf hg, hφ, Polynomial.natDegree_C_mul_X_pow _ _ hFG]
  have h₁ := Polynomial.natTrailingDegree_le_natDegree (φ F)
  have h₂ := Polynomial.natTrailingDegree_le_natDegree (φ G)
  exact ⟨_, _, weighted_of_scaled_variables (monomial_of_trailing_eq_degree (φ F) (by omega)),
    weighted_of_scaled_variables (monomial_of_trailing_eq_degree (φ G) (by omega))⟩

theorem weighted_aeval {τ : Type*} {w : σ → ℕ} {w' : τ → ℕ}
    {d : ℕ} {F : MvPolynomial σ k} (hF : F.IsWeightedHomogeneous w d)
    {c : σ → MvPolynomial τ k} (hc : ∀ i, (c i).IsWeightedHomogeneous w' (w i)) :
    (MvPolynomial.aeval c F).IsWeightedHomogeneous w' d := by
  apply weighted_of_scaled_variables
  let φ : MvPolynomial τ k →ₐ[k] Polynomial (MvPolynomial τ k) :=
    MvPolynomial.aeval (fun i ↦ Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ w' i)
  change φ (MvPolynomial.aeval c F) = _
  rw [MvPolynomial.comp_aeval_apply]
  have he (i : σ) : φ (c i) = Polynomial.C (c i) * Polynomial.X ^ w i := by
    simpa only [MvPolynomial.aeval_X_left_apply] using
      aeval_scaled (hc i) (MvPolynomial.X : τ → MvPolynomial τ k)
  simpa only [he] using aeval_scaled hF c

end Scaling

section GenusTwo

variable {k : Type*} [Field k]

noncomputable def quadratic (a : k) : k[X] := X ^ 2 + C a * X + 1

theorem quadratic_pow_recurrence (a : k) (e n : ℕ) :
    ((quadratic a ^ e).coeff (n + 2)) * (↑n + 2) +
        a * ((quadratic a ^ e).coeff (n + 1) * (↑n + 1)) + (quadratic a ^ e).coeff n * ↑n =
      (e : k) * a * (quadratic a ^ e).coeff (n + 1) +
        (2 * (e : k)) * (quadratic a ^ e).coeff n := by
  let q := quadratic a
  have he : q * derivative (q ^ e) = C (e : k) * derivative q * q ^ e := by
    cases e with
    | zero => simp
    | succ e => rw [derivative_pow_succ, pow_succ]; push_cast; ring
  have hqD : derivative q = C (2 : k) * X + C a := by
    simp [q, quadratic, show (2 : k) = 1 + 1 by ring]
  have hout := congrArg (fun v : k[X] ↦ v.coeff (n + 1)) he
  rw [show q * derivative (q ^ e) =
        X ^ 2 * derivative (q ^ e) + C a * (X * derivative (q ^ e)) + derivative (q ^ e) by
      unfold q quadratic; ring, hqD,
    show C (e : k) * (C 2 * X + C a) * q ^ e =
        C (2 * (e : k)) * (X * q ^ e) + C ((e : k) * a) * q ^ e by simp [map_mul]; ring] at hout
  change (q ^ e).coeff (n + 2) * (↑n + 2) + a * ((q ^ e).coeff (n + 1) * (↑n + 1)) +
    (q ^ e).coeff n * ↑n = (e : k) * a * (q ^ e).coeff (n + 1) +
    (2 * (e : k)) * (q ^ e).coeff n
  cases n with
  | zero =>
    simp only [coeff_add, coeff_C_mul, coeff_X_pow_mul', coeff_X_mul, coeff_derivative,
      Nat.cast_zero, Nat.cast_one, if_neg (by decide : ¬ 2 ≤ 1),
      mul_zero, zero_add, add_zero, mul_one] at hout ⊢
    linear_combination hout
  | succ n =>
    simp only [coeff_add, coeff_C_mul, coeff_X_pow_mul', coeff_X_mul, coeff_derivative,
      Nat.cast_add, Nat.cast_one, if_pos (by omega : 2 ≤ n + 1 + 1),
      show n + 1 + 1 - 2 = n by omega] at hout
    push_cast
    linear_combination hout

theorem quadratic_middle_adjacent {p e : ℕ} [CharP k p] (hp : p = 2 * e + 1) (he : 0 < e)
    (a : k) (hmid : (quadratic a ^ e).coeff e = 0) : (quadratic a ^ e).coeff (e + 1) ≠ 0 := by
  have nz {n : ℕ} (h₁ : 0 < n) (h₂ : n < p) : (n : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p n]
    exact fun h ↦ (Nat.le_of_dvd h₁ h).not_gt h₂
  intro hadj
  let P := quadratic a ^ e
  have hn : e - 1 + 1 = e := by omega
  have hn₂ : e - 1 + 2 = e + 1 := by omega
  have hr := quadratic_pow_recurrence a e (e - 1)
  have hr' : P.coeff (e - 1) * ((e - 1 : ℕ) : k) = (2 * (e : k)) * P.coeff (e - 1) := by
    simpa only [hn, hn₂, hmid, hadj, mul_zero, zero_mul, add_zero, zero_add] using hr
  have hc : (((e - 1 : ℕ) : k) + 1) = e := by
    exact_mod_cast congrArg (Nat.cast : ℕ → k) hn
  have hprev : P.coeff (e - 1) = 0 := by
    have hz : (((e + 1 : ℕ) : k) * P.coeff (e - 1)) = 0 := by
      push_cast
      linear_combination -hr' + hc * P.coeff (e - 1)
    exact (mul_eq_zero.mp hz).resolve_left (nz (by omega) (by omega))
  have hdown : P.coeff 0 = 0 ∧ P.coeff (0 + 1) = 0 := by
    refine Nat.decreasingInduction' (P := fun n ↦ P.coeff n = 0 ∧ P.coeff (n + 1) = 0)
      (n := e - 1) ?_ (Nat.zero_le _) ⟨hprev, by simpa only [hn] using hmid⟩
    intro n hne _ ih
    have hh' : P.coeff n * (n : k) = (2 * (e : k)) * P.coeff n := by
      simpa only [P, ih.1, ih.2, mul_zero, zero_mul, add_zero, zero_add, Nat.add_assoc] using
        quadratic_pow_recurrence a e n
    have hnat : 2 * e - n + n = 2 * e := by omega
    have hcast : ((2 * e - n : ℕ) : k) + (n : k) = 2 * (e : k) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → k) hnat
    have hzero : ((2 * e - n : ℕ) : k) * P.coeff n = 0 := by
      linear_combination -hh' + hcast * P.coeff n
    exact ⟨(mul_eq_zero.mp hzero).resolve_left (nz (by omega) (by omega)), ih.1⟩
  have hone : P.coeff 0 = 1 := by
    change Polynomial.constantCoeff (quadratic a ^ e) = 1
    rw [map_pow]
    have hq : Polynomial.constantCoeff (quadratic a) = 1 := by
      change (quadratic a).coeff 0 = _
      simp [quadratic, coeff_X_pow]
    rw [hq, one_pow]
  exact one_ne_zero (hone.symm.trans hdown.1)

end GenusTwo

section Induction

variable (k : Type*) [Field k]

abbrev Coef (g : ℕ) := MvPolynomial (Fin (2 * g + 3)) k

noncomputable def universal (g : ℕ) : (Coef k g)[X] := coefficientPolynomial MvPolynomial.X

noncomputable def lowVars (g : ℕ) (i : Fin (2 * (g + 1) + 3)) : Coef k g :=
  if hi : 2 ≤ (i : ℕ) then MvPolynomial.X ⟨i - 2, by have := i.isLt; omega⟩ else 0

noncomputable def highVars (g : ℕ) (i : Fin (2 * (g + 1) + 3)) : Coef k g :=
  if hi : (i : ℕ) < 2 * g + 3 then MvPolynomial.X ⟨i, hi⟩ else 0

theorem lowVars_polynomial (g : ℕ) :
    coefficientPolynomial (lowVars k g) = X ^ 2 * universal k g := by
  have hdeg : (X ^ 2 * universal k g).natDegree ≤ 2 * (g + 1) + 2 := by
    refine natDegree_mul_le.trans ?_
    have h₁ : (X ^ 2 : (Coef k g)[X]).natDegree = 2 := natDegree_X_pow _
    have h₂ : (universal k g).natDegree ≤ 2 * g + 2 := coefficientPolynomial_natDegree_le _
    omega
  rw [← coefficientPolynomial_coeffs _ hdeg]
  apply congrArg coefficientPolynomial
  funext i
  rw [coeff_X_pow_mul']
  unfold lowVars universal
  split_ifs with hi
  · rw [coefficientPolynomial_coeff, dif_pos (by have := i.isLt; omega)]
  · rfl

theorem highVars_polynomial (g : ℕ) :
    coefficientPolynomial (highVars k g) = universal k g := by
  have hdeg : (universal k g).natDegree ≤ 2 * (g + 1) + 2 := by
    have h : (universal k g).natDegree ≤ 2 * g + 2 := coefficientPolynomial_natDegree_le _
    omega
  rw [← coefficientPolynomial_coeffs _ hdeg]
  apply congrArg coefficientPolynomial
  funext i
  simp only [universal, highVars, coefficientPolynomial_coeff]

theorem aeval_low_generic (e g : ℕ) :
    MvPolynomial.aeval (lowVars k g) (generic (2 * e + 1) (g + 1) k) =
      MvPolynomial.X (0 : Fin (2 * g + 3)) ^ e * generic (2 * e + 1) g k := by
  rw [generic_aeval, lowVars_polynomial, determinant_X_sq_mul e rfl]
  have h0 : (universal k g).coeff 0 = MvPolynomial.X (0 : Fin (2 * g + 3)) := by
    simp [universal, coefficientPolynomial_coeff]
  rw [h0]
  rfl

theorem aeval_high_generic (e g : ℕ) :
    MvPolynomial.aeval (highVars k g) (generic (2 * e + 1) (g + 1) k) =
      MvPolynomial.X (Fin.last (2 * g + 2)) ^ e * generic (2 * e + 1) g k := by
  have hdeg : (universal k g).natDegree ≤ 2 * g + 2 := coefficientPolynomial_natDegree_le _
  rw [generic_aeval, highVars_polynomial, determinant_drop_top e rfl g _ hdeg]
  have htop : (universal k g).coeff (2 * g + 2) = MvPolynomial.X (Fin.last (2 * g + 2)) := by
    simp [universal, coefficientPolynomial_coeff, Fin.ext_iff]
  rw [htop]
  rfl

theorem generic_ne_zero (e g : ℕ) : generic (2 * e + 1) g k ≠ 0 := by
  induction g with
  | zero => simp [generic, determinant]
  | succ g ih =>
    intro hz
    have h := aeval_low_generic k e g
    rw [hz, map_zero] at h
    exact mul_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero _)) ih h.symm

variable {k}

theorem lowVars_weighted {g a b d : ℕ} {F : Coef k (g + 1)}
    (hF : F.IsWeightedHomogeneous (fun i : Fin (2 * (g + 1) + 3) ↦ a * (i : ℕ) + b) d) :
    (MvPolynomial.aeval (lowVars k g) F).IsWeightedHomogeneous
      (fun j : Fin (2 * g + 3) ↦ a * (j : ℕ) + (2 * a + b)) d := by
  apply weighted_aeval hF
  intro i
  unfold lowVars
  split_ifs with hi
  · have h : a * ((i : ℕ) - 2) + (2 * a + b) = a * (i : ℕ) + b := by
      have hv : (i : ℕ) - 2 + 2 = (i : ℕ) := by omega
      calc
        _ = a * ((i : ℕ) - 2 + 2) + b := by ring
        _ = _ := by rw [hv]
    rw [← h]
    apply MvPolynomial.isWeightedHomogeneous_X
  · exact MvPolynomial.isWeightedHomogeneous_zero k _ _

theorem highVars_weighted {g a b d : ℕ} {F : Coef k (g + 1)}
    (hF : F.IsWeightedHomogeneous (fun i : Fin (2 * (g + 1) + 3) ↦ a * (i : ℕ) + b) d) :
    (MvPolynomial.aeval (highVars k g) F).IsWeightedHomogeneous
      (fun j : Fin (2 * g + 3) ↦ a * (j : ℕ) + b) d := by
  apply weighted_aeval hF
  intro i
  unfold highVars
  split_ifs
  · apply MvPolynomial.isWeightedHomogeneous_X
  · exact MvPolynomial.isWeightedHomogeneous_zero k _ _

theorem associated_weighted {σ : Type*} {F G : MvPolynomial σ k} {w : σ → ℕ} {d : ℕ}
    (h : Associated F G) (hG : G.IsWeightedHomogeneous w d) : F.IsWeightedHomogeneous w d := by
  obtain ⟨u, hu⟩ := h.symm
  obtain ⟨a, _, ha⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [← hu, ha, mul_comm]
  exact hG.C_mul a

theorem factors_pow_prime {R : Type*} [CommRing R] [IsDomain R]
    {x y A B : R} (hx : Prime x) (hy : Prime y) {e : ℕ} (h : A * B = x ^ e * y) :
    (∃ i, Associated A (x ^ i)) ∨ (∃ i, Associated A (x ^ i * y)) := by
  have hdiv : y ∣ A * B := h.symm ▸ dvd_mul_left y (x ^ e)
  rcases hy.dvd_mul.mp hdiv with hA | hB
  · obtain ⟨A', rfl⟩ := hA
    have h' : A' * B = x ^ e :=
      mul_left_cancel₀ hy.ne_zero (by simpa [mul_assoc, mul_left_comm, mul_comm] using h)
    obtain ⟨i, _, hi⟩ := (dvd_prime_pow hx e).mp (h' ▸ dvd_mul_right A' B)
    exact Or.inr ⟨i, by simpa only [mul_comm y (x ^ i)] using hi.mul_left y⟩
  · obtain ⟨B', rfl⟩ := hB
    have h' : A * B' = x ^ e :=
      mul_left_cancel₀ hy.ne_zero (by simpa [mul_assoc, mul_left_comm, mul_comm] using h)
    obtain ⟨i, _, hi⟩ := (dvd_prime_pow hx e).mp (h' ▸ dvd_mul_right A B')
    exact Or.inl ⟨i, hi⟩

open MvPolynomial in
theorem generic_totalDegree (e g : ℕ) : (generic (2 * e + 1) g k).totalDegree = e * g := by
  apply IsHomogeneous.totalDegree _ (generic_ne_zero k e g)
  change (generic (2 * e + 1) g k).IsWeightedHomogeneous (fun _ ↦ 1) _
  simpa only [zero_mul, one_mul, zero_add] using (generic_weighted (k := k) e g 0 1)

open MvPolynomial in
theorem generic_irreducible_succ {e g : ℕ} (he : 0 < e) (hg : 2 ≤ g)
    (hi : Irreducible (generic (2 * e + 1) g k)) :
    Irreducible (generic (2 * e + 1) (g + 1) k) := by
  classical
  let H := generic (2 * e + 1) g k
  let L := MvPolynomial.aeval (R := k) (lowVars k g)
  let U := MvPolynomial.aeval (R := k) (highVars k g)
  let x : Coef k g := MvPolynomial.X (0 : Fin (2 * g + 3))
  let y : Coef k g := MvPolynomial.X (Fin.last (2 * g + 2))
  have hpx : Prime x := MvPolynomial.X_prime
  have hpy : Prime y := MvPolynomial.X_prime
  have hH : Prime H := UniqueFactorizationMonoid.irreducible_iff_prime.mp hi
  have lo : L (generic (2 * e + 1) (g + 1) k) = x ^ e * H := aeval_low_generic k e g
  have up : U (generic (2 * e + 1) (g + 1) k) = y ^ e * H := aeval_high_generic k e g
  refine ⟨?_, ?_⟩
  · intro hu
    have hz := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
    rw [generic_totalDegree] at hz
    exact (Nat.mul_pos he (by omega)).ne' hz
  · intro F G hFG
    have step : ∀ (F G : Coef k (g + 1)), generic (2 * e + 1) (g + 1) k = F * G →
        H ∣ L G → IsUnit F := by
      intro F G hFG' hdiv
      have hsL : L F * L G = x ^ e * H := by rw [← map_mul, ← hFG', lo]
      have hsU : U F * U G = y ^ e * H := by rw [← map_mul, ← hFG', up]
      have hnz : F * G ≠ 0 := hFG' ▸ generic_ne_zero k e (g + 1)
      obtain ⟨d, _, hFd, _⟩ := weighted_factors hnz (hFG' ▸ generic_weighted (k := k) e (g + 1) 0 1)
      obtain ⟨w, _, hFw, _⟩ := weighted_factors hnz (hFG' ▸ generic_weighted (k := k) e (g + 1) 1 0)
      have hLF : L F ≠ 0 := left_ne_zero_of_mul (hsL.symm ▸ mul_ne_zero (pow_ne_zero _ hpx.ne_zero) hH.ne_zero)
      have hUF : U F ≠ 0 := left_ne_zero_of_mul (hsU.symm ▸ mul_ne_zero (pow_ne_zero _ hpy.ne_zero) hH.ne_zero)
      obtain ⟨T, hT⟩ := hdiv
      have hdiv' : L F ∣ x ^ e := by
        use T
        apply mul_right_cancel₀ hH.ne_zero
        simpa [hT, mul_left_comm, mul_assoc, mul_comm] using hsL.symm
      obtain ⟨i, _, hi⟩ := (dvd_prime_pow hpx e).mp hdiv'
      have hdL := lowVars_weighted hFd
      have hwL := lowVars_weighted hFw
      have hLx (a b : ℕ) : (x ^ i).IsWeightedHomogeneous
          (fun j : Fin (2 * g + 3) ↦ a * (j : ℕ) + (2 * a + b)) (i * (2 * a + b)) := by
        simpa only [x, nsmul_eq_mul, Nat.cast_id, Fin.val_zero, mul_zero, zero_add] using
          (MvPolynomial.isWeightedHomogeneous_X k
            (fun j : Fin (2 * g + 3) ↦ a * (j : ℕ) + (2 * a + b)) 0).pow i
      have hd : d = i := by
        have h := IsWeightedHomogeneous.inj_right hLF hdL (associated_weighted hi (hLx 0 1))
        simpa using h
      have hw : w = i * 2 := by
        have h := IsWeightedHomogeneous.inj_right hLF hwL (associated_weighted hi (hLx 1 0))
        simpa using h
      have hk (i j : ℕ) (hF : Associated (U F) (y ^ i * H ^ j)) : (g + 1) * d ≤ w := by
        have hom (a b : ℕ) : (y ^ i * H ^ j).IsWeightedHomogeneous
            (fun l : Fin (2 * g + 3) ↦ a * (l : ℕ) + b)
            (i * (a * (2 * g + 2) + b) + j * (a * (e * g * (g + 1)) + b * e * g)) := by
          simpa only [y, H, nsmul_eq_mul, Nat.cast_id, Fin.val_last] using
            ((MvPolynomial.isWeightedHomogeneous_X k
              (fun l : Fin (2 * g + 3) ↦ a * (l : ℕ) + b) (Fin.last (2 * g + 2))).pow i).mul
              ((generic_weighted (k := k) e g a b).pow j)
        have hd₁ : d = i + j * (e * g) := by
          have h := IsWeightedHomogeneous.inj_right hUF (highVars_weighted hFd)
            (associated_weighted hF (hom 0 1))
          simpa only [zero_mul, one_mul, zero_add, mul_one] using h
        have hw₁ : w = i * (2 * g + 2) + j * (e * g * (g + 1)) := by
          have h := IsWeightedHomogeneous.inj_right hUF (highVars_weighted hFw)
            (associated_weighted hF (hom 1 0))
          simpa only [zero_mul, one_mul, add_zero] using h
        rw [hd₁, hw₁, show (g + 1) * (i + j * (e * g)) =
          i * (g + 1) + j * (e * g * (g + 1)) by ring]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left i (by omega)) _
      have hwU : (g + 1) * d ≤ w :=
        (factors_pow_prime hpy hH hsU).elim
          (fun ⟨j, hj⟩ ↦ hk j 0 (by simpa using hj))
          (fun ⟨j, hj⟩ ↦ hk j 1 (by simpa using hj))
      have hmul := Nat.mul_le_mul_right d (show 3 ≤ g + 1 by omega)
      have hd₀ : d = 0 := by omega
      have hf0 : F ≠ 0 := left_ne_zero_of_mul hnz
      have hhom : F.IsHomogeneous d := by
        change F.IsWeightedHomogeneous (fun _ ↦ 1) d
        simpa only [zero_mul, zero_add] using hFd
      exact MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mpr
        ⟨(isUnit_iff_ne_zero.mpr (by
          exact fun h ↦ hf0 ((MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
            ((hhom.totalDegree hf0).trans hd₀)).trans (by rw [h, map_zero])))),
          (hhom.totalDegree hf0).trans hd₀⟩
    have hdiv : H ∣ L F * L G := by rw [← map_mul, ← hFG, lo]; exact dvd_mul_left _ _
    exact (hH.dvd_mul.mp hdiv).elim
      (fun hx ↦ Or.inr (step G F (hFG.trans (mul_comm _ _)) hx))
      (fun hx ↦ Or.inl (step F G hFG hx))

end Induction

section Smoothing

variable {R : Type*} [CommRing R] [IsDomain R]

noncomputable def scaledCoeff (P Q : R[X]) (j : ℕ) : R[X] :=
  ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal j,
    C (P.coeff ij.1 * Q.coeff ij.2) * X ^ (P.natDegree - ij.1 - (P.natDegree - j))

omit [IsDomain R] in
theorem coeff_scaleRoots_mul (P Q : R[X]) (j : ℕ) :
    ((P.map C).scaleRoots X * Q.map C).coeff j = X ^ (P.natDegree - j) * scaledCoeff P Q j := by
  rw [Polynomial.coeff_mul, scaledCoeff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij hmem
  have hle := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
  rw [Polynomial.coeff_scaleRoots, Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective,
    Polynomial.coeff_map, Polynomial.coeff_map]
  have hp : P.natDegree - ij.1 = (P.natDegree - j) + (P.natDegree - ij.1 - (P.natDegree - j)) := by omega
  conv_lhs => rw [hp, pow_add]
  rw [map_mul]
  ring

omit [IsDomain R] in
theorem scaledCoeff_constant (P Q : R[X]) (j : ℕ) :
    (scaledCoeff P Q j).coeff 0 =
      P.coeff (min P.natDegree j) * Q.coeff (j - min P.natDegree j) := by
  let m := P.natDegree
  have he : m - min m j - (m - j) = 0 := by omega
  dsimp only [scaledCoeff]
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (min m j, j - min m j)]
  · simp only [m, Polynomial.coeff_C_mul_X_pow, he, if_true]
  · rintro ⟨i, n⟩ hi hne
    have hij := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
    by_cases hi' : i ≤ m
    · have ht : 0 ≠ m - i - (m - j) := by
        intro hz
        apply hne
        exact Prod.ext (by omega) (by omega)
      exact Polynomial.coeff_C_mul_X_pow (P.coeff i * Q.coeff n) _ 0 |>.trans (if_neg ht)
    · have hz : P.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi')
      simp [hz]
  · exact fun h ↦ (h <| Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)).elim

noncomputable def model (P Q : R[X]) : (R[X])[X] := (P.map C).scaleRoots X * Q.map C

theorem model_pow (P Q : R[X]) (e : ℕ) : model P Q ^ e = model (P ^ e) (Q ^ e) := by
  simp only [model, mul_pow, Polynomial.map_pow, Polynomial.pow_scaleRoots_of_isReduced]

omit [IsDomain R] in
theorem determinant_two {e : ℕ} (he : 0 < e) (f : R[X]) :
    determinant (2 * e + 1) 2 f =
      (f ^ e).coeff (2 * e) * (f ^ e).coeff (4 * e) -
      (f ^ e).coeff (4 * e + 1) * (f ^ e).coeff (2 * e - 1) := by
  rw [determinant, Matrix.det_fin_two]
  have h : (2 * e + 1 - 1) / 2 = e := by omega
  simp only [matrix, Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.zero_add, one_mul,
    if_pos (by omega : 1 ≤ 2 * e + 1), if_pos (by omega : 2 ≤ 2 * e + 1),
    show (1 : ℕ) + 1 = 2 by decide, if_pos (by omega : 1 ≤ 2 * (2 * e + 1)),
    if_pos (by omega : 2 ≤ 2 * (2 * e + 1)), h]
  congr 3 <;> omega

theorem determinant_model {e : ℕ} (he : 0 < e) (P Q : R[X])
    (hP : P.Monic) (hpd : P.natDegree = 3) (hq0 : Q.coeff 0 = 1) :
    ∃ U W Z V : R[X],
      determinant (2 * e + 1) 2 (model P Q) = X ^ e * (U * V - X * W * Z) ∧
      U.coeff 0 = (P ^ e).coeff (2 * e) ∧ W.coeff 0 = (P ^ e).coeff (2 * e - 1) ∧
      Z.coeff 0 = (Q ^ e).coeff (e + 1) ∧ V.coeff 0 = (Q ^ e).coeff e := by
  let A := P ^ e
  let B := Q ^ e
  let U := scaledCoeff A B (2 * e)
  let W := scaledCoeff A B (2 * e - 1)
  let Z := scaledCoeff A B (4 * e + 1)
  let V := scaledCoeff A B (4 * e)
  have hAd : A.natDegree = 3 * e := by dsimp [A]; rw [hP.natDegree_pow, hpd]; omega
  have hAl : A.coeff (3 * e) = 1 := by rw [← hAd, coeff_natDegree]; exact (hP.pow _).leadingCoeff
  have hBl : B.coeff 0 = 1 := by
    change Polynomial.constantCoeff (Q ^ e) = 1
    rw [map_pow]
    change Q.coeff 0 ^ e = 1
    simp [hq0]
  have hcoeff (j : ℕ) : ((model P Q ^ e).coeff j) = X ^ (3 * e - j) * scaledCoeff A B j := by
    rw [model_pow, model, coeff_scaleRoots_mul]
    rw [hAd]
  refine ⟨U, W, Z, V, ?_, ?_, ?_, ?_, ?_⟩
  · rw [determinant_two he]
    simp only [hcoeff, show 3 * e - 2 * e = e by omega, show 3 * e - (2 * e - 1) = e + 1 by omega,
      show 3 * e - (4 * e + 1) = 0 by omega, show 3 * e - 4 * e = 0 by omega, pow_zero, one_mul]
    change X ^ e * U * V - Z * (X ^ (e + 1) * W) = _
    rw [pow_succ]
    ring
  · rw [show U = scaledCoeff A B (2 * e) from rfl, scaledCoeff_constant, hAd,
      min_eq_right (by omega : 2 * e ≤ 3 * e), Nat.sub_self, hBl, mul_one]
  · rw [show W = scaledCoeff A B (2 * e - 1) from rfl, scaledCoeff_constant, hAd,
      min_eq_right (by omega : 2 * e - 1 ≤ 3 * e), Nat.sub_self, hBl, mul_one]
  · simp [Z, scaledCoeff_constant, hAd, hAl, show min (3 * e) (4 * e + 1) = 3 * e by omega,
      show 4 * e + 1 - 3 * e = e + 1 by omega]
    rfl
  · simp [V, scaledCoeff_constant, hAd, hAl, show min (3 * e) (4 * e) = 3 * e by omega,
      show 4 * e - 3 * e = e by omega]
    rfl

end Smoothing

end HasseWitt

namespace HasseWitt

open Polynomial
open scoped Polynomial

section Line

variable {R : Type*} [CommRing R]

def lineVars (a b c : R) : Fin 7 → R := ![0, 0, a, b, c, 0, 0]

@[simp] theorem lineVars_map {S : Type*} [CommRing S] (φ : R →+* S) (a b c : R)
    (i : Fin 7) : φ (lineVars a b c i) = lineVars (φ a) (φ b) (φ c) i := by
  fin_cases i <;> simp [lineVars]

theorem coefficientPolynomial_lineVars (a b c : R) :
    coefficientPolynomial (lineVars a b c) = X ^ 2 * (C a + C b * X + C c * X ^ 2) := by
  simp [coefficientPolynomial, lineVars, Fin.sum_univ_succ]
  ring

theorem determinant_line {k : Type*} [CommRing k] [Algebra k R] (e : ℕ) (z : R) :
    MvPolynomial.aeval (lineVars 1 z 1) (generic (2 * e + 1) 2 k) = (1 : R) := by
  rw [generic_aeval (k := k) (2 * e + 1) 2 (lineVars 1 z 1), coefficientPolynomial_lineVars, determinant_X_sq_mul e rfl,
    determinant_one e rfl, map_one, one_mul]
  let f : R[X] := 1 + C z * X + X ^ 2
  have h₁ : f.coeff 0 = 1 := by simp [f, coeff_X_pow, coeff_one]
  have h₂ : f.coeff 2 = 1 := by simp [f, coeff_X_pow, coeff_one]
  have hdeg : f.natDegree ≤ 2 := by
    dsimp [f]
    compute_degree!
  change f.coeff 0 ^ e * (f ^ e).coeff (2 * e) = 1
  rw [show 2 * e = e * 2 by ring, coeff_pow_of_natDegree_le hdeg, h₁, h₂, one_pow, one_mul]

end Line

section Endpoint

variable {k : Type*} [Field k]

theorem eval_aEval_lineVars (F : Coef k 2) (a b c : k[X]) (z : k) :
    (MvPolynomial.aeval (lineVars a b c) F).eval z =
      MvPolynomial.aeval (lineVars (a.eval z) (b.eval z) (c.eval z)) F := by
  change Polynomial.aeval z (MvPolynomial.aeval (lineVars a b c) F) = _
  rw [MvPolynomial.comp_aeval_apply]
  have h : (fun i ↦ Polynomial.aeval z (lineVars a b c i)) =
      lineVars (a.eval z) (b.eval z) (c.eval z) :=
    funext fun i ↦ lineVars_map (Polynomial.evalRingHom z) a b c i
  rw [h]

theorem homogeneous_eval_scale {σ : Type*} {F : MvPolynomial σ k} {d : ℕ}
    (hF : F.IsHomogeneous d) (v : σ → k) (s : k) :
    MvPolynomial.aeval (fun i ↦ s * v i) F = s ^ d * MvPolynomial.aeval v F := by
  have h := congrArg (Polynomial.aeval s) (aeval_scaled hF v)
  rw [MvPolynomial.comp_aeval_apply] at h
  simpa only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_self_apply, mul_comm (s ^ d), mul_comm s, Pi.one_apply, pow_one] using h

theorem factor_endpoint [Infinite k] {e : ℕ} {F G : Coef k 2}
    (hFG : generic (2 * e + 1) 2 k = F * G) (hFn : ¬ IsUnit F) :
    MvPolynomial.aeval (lineVars (0 : k) 1 0) F = 0 := by
  let U := MvPolynomial.aeval (lineVars 1 (X : k[X]) 1) F
  let V := MvPolynomial.aeval (lineVars (X : k[X]) 1 X) F
  have hU : IsUnit U := by
    apply IsUnit.of_mul_eq_one (MvPolynomial.aeval (lineVars 1 (X : k[X]) 1) G)
    change U * _ = 1
    dsimp only [U]
    rw [← map_mul, ← hFG, determinant_line]
  have hUc := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hU)
  have hnz : F * G ≠ 0 := hFG ▸ generic_ne_zero k e 2
  have hhom := generic_weighted (k := k) e 2 0 1
  rw [hFG] at hhom
  have hhom' : (F * G).IsHomogeneous (e * 2) := by
    change (F * G).IsWeightedHomogeneous (fun _ ↦ 1) _
    simpa only [zero_mul, one_mul, zero_add] using hhom
  obtain ⟨d, _, hFd, _⟩ := weighted_factors hnz hhom'
  have hd : 0 < d := by
    have hh : F.IsHomogeneous d := hFd
    have hm : F.totalDegree = d := hh.totalDegree (left_ne_zero_of_mul hnz)
    have hn : F ≠ 0 := left_ne_zero_of_mul hnz
    by_contra! hz
    have hF : F = MvPolynomial.C (F.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega)
    have hc : F.coeff 0 ≠ 0 := fun h ↦ hn (hF.trans (by rw [h, map_zero]))
    exact hFn (hF.symm ▸ (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C)
  have hV : X * V = X * (C (U.coeff 0) * X ^ d) := by
    apply Polynomial.funext
    intro t
    simp only [eval_mul, eval_C, eval_X, eval_pow]
    by_cases ht : t = 0
    · simp [ht]
    have heq : lineVars t 1 t = fun i ↦ t * lineVars 1 t⁻¹ 1 i := by
      funext i
      fin_cases i <;> simp [lineVars, ht]
    have hv : V.eval t = t ^ d * U.coeff 0 := by
      calc
        V.eval t = MvPolynomial.aeval (lineVars t 1 t) F := by
          simp [V, eval_aEval_lineVars]
        _ = t ^ d * MvPolynomial.aeval (lineVars 1 t⁻¹ 1) F := by
          rw [heq, homogeneous_eval_scale hFd]
        _ = t ^ d * U.coeff 0 := by
          have hu : U.eval t⁻¹ = MvPolynomial.aeval (lineVars 1 t⁻¹ 1) F := by
            simp [U, eval_aEval_lineVars]
          rw [← hu]
          congr 1
          simpa only [eval_C] using congrArg (Polynomial.eval t⁻¹) hUc
    rw [hv, mul_comm (t ^ d)]
  have hv := congrArg (Polynomial.eval 0) (mul_left_cancel₀ Polynomial.X_ne_zero hV)
  simpa [V, eval_aEval_lineVars, zero_pow hd.ne'] using hv

end Endpoint

section Family

variable {R S : Type*} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]

noncomputable def front (a b : R) : R[X] := X ^ 2 + C a * X + C b
noncomputable def tail (a b : R) : R[X] := 1 + C a * X + C b * X ^ 2
noncomputable def nose (a b : R) : R[X] := X * front a b

theorem natDegree_front (a b : R) : (front a b).natDegree = 2 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold front; compute_degree!
  · simp [front, coeff_X_pow]

theorem monic_front (a b : R) : (front a b).Monic := by
  rw [Monic, ← coeff_natDegree, natDegree_front]
  simp [front, coeff_X_pow]

theorem monic_nose (a b : R) : (nose a b).Monic := monic_X.mul (monic_front a b)

theorem natDegree_nose (a b : R) : (nose a b).natDegree = 3 := by
  rw [nose, natDegree_mul X_ne_zero (monic_front a b).ne_zero, natDegree_X, natDegree_front]

omit [IsDomain R] in
theorem tail_const (a b : R) : (tail a b).coeff 0 = 1 := by
  simp [tail, coeff_X_pow]

theorem reverse_front (a b : R) : (front a b).reverse = tail a b := by
  ext n
  rw [coeff_reverse, natDegree_front]
  by_cases h : n ≤ 2
  · rw [revAt_le h]
    interval_cases n <;> simp [front, tail, coeff_X_pow, coeff_one]
  · have hn : 2 < n := by omega
    have ht : (tail a b).natDegree ≤ 2 := by unfold tail; compute_degree!
    rw [revAt_eq_self_of_lt hn, coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_front]),
      coeff_eq_zero_of_natDegree_lt (ht.trans_lt hn)]

theorem nose_pow_coeff (a b : R) (e j : ℕ) (hj : j ≤ 2 * e) :
    (nose a b ^ e).coeff (e + j) = (tail a b ^ e).coeff (2 * e - j) := by
  have hr (m : ℕ) : ((front a b) ^ m).reverse = tail a b ^ m := by
    induction m with
    | zero => simp only [pow_zero, ← C_1, reverse_C]
    | succ n ih => rw [pow_succ, reverse_mul_of_domain, ih, reverse_front, pow_succ]
  rw [nose, mul_pow, coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel_left,
    ← hr e, coeff_reverse, (monic_front a b).natDegree_pow, natDegree_front, Nat.mul_comm e 2,
    revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hj]

noncomputable def curve (a b c : R) : (R[X])[X] := model (nose a b) (tail c b)

theorem curve_degree (a b c : R) : (curve a b c).natDegree ≤ 6 := by
  unfold curve model
  refine natDegree_mul_le.trans ?_
  rw [natDegree_scaleRoots, (monic_nose a b).natDegree_map, natDegree_nose]
  have ht : (tail c b).natDegree ≤ 2 := by unfold tail; compute_degree!
  have h := (natDegree_map_le (p := tail c b) (f := C)).trans ht
  omega

omit [IsDomain R] [IsDomain S] in
theorem tail_map (φ : R →+* S) (a b : R) :
    (tail a b).map φ = tail (φ a) (φ b) := by simp [tail, Polynomial.map_add, Polynomial.map_mul]

theorem curve_map (φ : R →+* S) (a b c : R) :
    (curve a b c).map (Polynomial.mapRingHom φ) = curve (φ a) (φ b) (φ c) := by
  have h : (mapRingHom φ) ((nose a b).map C).leadingCoeff ≠ 0 := by
    rw [((monic_nose a b).map C).leadingCoeff, map_one]
    exact one_ne_zero
  have hn : (nose a b).map φ = nose (φ a) (φ b) := by
    simp [nose, front, Polynomial.map_add, Polynomial.map_mul]
  have hm (f : R[X]) : (f.map C).map (Polynomial.mapRingHom φ) = (f.map φ).map C := by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    ext r
    simp
  simp only [curve, model, Polynomial.map_mul, map_scaleRoots _ _ _ h, hm,
    coe_mapRingHom, Polynomial.map_X, Polynomial.map_C, hn, tail_map]

theorem curve_zero : curve (0 : R) 0 0 = X ^ 3 := by
  simp only [curve, nose, front, tail, model, map_zero, zero_mul, add_zero,
    mul_one, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  rw [← pow_succ', show (2 + 1 : ℕ) = 3 by decide]
  ext n
  by_cases hn : n = 3
  · subst n
    simp [coeff_X_pow]
  · simp [coeff_X_pow, hn]

omit [IsDomain R] in
theorem middle_zero (a : R) (e : ℕ) :
    (tail a 0 ^ e).coeff e = a ^ e := by
  have h : (tail a 0).natDegree ≤ 1 := by
    simp only [tail, map_zero, zero_mul, add_zero]
    compute_degree!
  simpa [show e * 1 = e by omega, tail, coeff_X_pow, coeff_one] using
    (coeff_pow_of_natDegree_le (m := e) h)

theorem determinant_curve {e : ℕ} (he : 0 < e) (a b c : R) :
    ∃ U W Z V : R[X],
      determinant (2 * e + 1) 2 (curve a b c) = X ^ e * (U * V - X * W * Z) ∧
      U.coeff 0 = (tail a b ^ e).coeff e ∧ W.coeff 0 = (tail a b ^ e).coeff (e + 1) ∧
      Z.coeff 0 = (tail c b ^ e).coeff (e + 1) ∧ V.coeff 0 = (tail c b ^ e).coeff e := by
  obtain ⟨U, W, Z, V, h, hu, hw, hz, hv⟩ := determinant_model he (nose a b) (tail c b)
    (monic_nose a b) (natDegree_nose a b) (tail_const c b)
  refine ⟨U, W, Z, V, h, ?_, ?_, hz, hv⟩
  · rw [hu, show 2 * e = e + e by omega, nose_pow_coeff a b e e (by omega)]
    congr 1
    omega
  · rw [hw, show 2 * e - 1 = e + (e - 1) by omega,
      nose_pow_coeff a b e (e - 1) (by omega)]
    congr 1
    omega

end Family

end HasseWitt

namespace HasseWitt

open Polynomial

section Grid

variable {k : Type*} [Field k] [IsAlgClosed k]

abbrev Plane (k : Type*) [Field k] := MvPolynomial (Fin 2) k

def pairVars (a c : k) : Fin 2 → k := ![a, c]

noncomputable def lineFactor (i : Fin 2) (r : k) : Plane k :=
  MvPolynomial.X i - MvPolynomial.C r

omit [IsAlgClosed k] in
theorem prime_lineFactor (i : Fin 2) (r : k) : Prime (lineFactor i r) := by
  let shift (s : k) : Plane k →ₐ[k] Plane k :=
    MvPolynomial.aeval fun j ↦ MvPolynomial.X j + MvPolynomial.C (if j = i then s else 0)
  have h (s : k) : (shift s).comp (shift (-s)) = AlgHom.id k (Plane k) := by
    apply MvPolynomial.algHom_ext
    intro j
    change shift s (shift (-s) (MvPolynomial.X j)) = MvPolynomial.X j
    by_cases hj : j = i <;> simp [shift, hj]
  let e := AlgEquiv.ofAlgHom (shift (-r)) (shift r) (by simpa using h (-r)) (h r)
  have he : e (MvPolynomial.X i) = lineFactor i r := by simp [e, shift, lineFactor, sub_eq_add_neg]
  exact he ▸ (MulEquiv.prime_iff e).mpr MvPolynomial.X_prime

theorem prime_dvd_multiset {R : Type*} [CommRing R] {q : R} (hq : Prime q)
    (s : Multiset R) (h : q ∣ s.prod) : ∃ l ∈ s, q ∣ l := by
  induction s using Multiset.induction_on with
  | empty => exact (hq.not_isUnit (isUnit_of_dvd_one h)).elim
  | cons l s ih =>
    rw [Multiset.prod_cons] at h
    rcases hq.dvd_or_dvd h with hl | hs
    · exact ⟨l, Multiset.mem_cons_self _ _, hl⟩
    · obtain ⟨j, hj, hjd⟩ := ih hs
      exact ⟨j, Multiset.mem_cons_of_mem hj, hjd⟩

noncomputable def liftPoly (i : Fin 2) : k[X] →ₐ[k] Plane k :=
  Polynomial.aeval (MvPolynomial.X i)

omit [IsAlgClosed k] in
theorem lineFactor_dvd_liftPoly {P : k[X]} {r : k} (i : Fin 2) (hr : P.IsRoot r) :
    lineFactor i r ∣ liftPoly i P := by
  have h := map_dvd (liftPoly i) (dvd_iff_isRoot.mpr hr)
  simpa [liftPoly, lineFactor] using h

omit [IsAlgClosed k] in
theorem eval_liftPoly (P : k[X]) (x : Fin 2 → k) (i : Fin 2) :
    MvPolynomial.eval x (liftPoly i P) = P.eval (x i) := by
  change (MvPolynomial.aeval x) (Polynomial.aeval (MvPolynomial.X i) P) = _
  rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  rfl

-- A factor with positive degree must contain a vertical or a horizontal line.
theorem factor_has_line {P : k[X]} (hP : P ≠ 0) {F : Plane k} (hf : F ≠ 0)
    (hnu : ¬ IsUnit F) (hF : F ∣ liftPoly 0 P * liftPoly 1 P) :
    ∃ i r, P.IsRoot r ∧ lineFactor i r ∣ F := by
  obtain ⟨q, hq, hqF⟩ := WfDvdMonoid.exists_irreducible_factor hnu hf
  have hp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq
  have step (i : Fin 2) (hi : q ∣ liftPoly i P) :
      ∃ r, P.IsRoot r ∧ lineFactor i r ∣ F := by
    have he : liftPoly i P = MvPolynomial.C P.leadingCoeff *
        (P.roots.map (lineFactor i)).prod := by
      conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
      simp [liftPoly, lineFactor, map_multiset_prod, Multiset.map_map,
        MvPolynomial.algebraMap_eq, hP]
      rfl
    have hu : IsUnit (MvPolynomial.C (σ := Fin 2) P.leadingCoeff) :=
      (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hP)).map MvPolynomial.C
    rw [he] at hi
    obtain ⟨l, hl, hql⟩ := prime_dvd_multiset hp _
      ((hp.dvd_or_dvd hi).resolve_left (fun h ↦ hp.not_isUnit (isUnit_of_dvd_unit h hu)))
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hl
    exact ⟨r, (mem_roots hP).mp hr,
      (hq.associated_of_dvd (prime_lineFactor i r).irreducible hql).dvd'.trans hqF⟩
  exact (hp.dvd_or_dvd (hqF.trans hF)).elim (fun h ↦ ⟨0, step 0 h⟩) (fun h ↦ ⟨1, step 1 h⟩)

omit [IsAlgClosed k] in
theorem eval_of_lineFactor_dvd (F : Plane k) {i : Fin 2} {r : k}
    (h : lineFactor i r ∣ F) (x : Fin 2 → k) (hx : x i = r) :
    MvPolynomial.eval x F = 0 := by
  obtain ⟨G, rfl⟩ := h
  simp [lineFactor, hx]

theorem grid_intersection {P : k[X]} {F G : Plane k}
    (hF : F ≠ 0) (hG : G ≠ 0) (hf : ¬ IsUnit F) (hg : ¬ IsUnit G)
    (hprod : F * G = liftPoly 0 P * liftPoly 1 P) :
    ∃ a c, P.IsRoot a ∧ P.IsRoot c ∧
      MvPolynomial.eval (pairVars a c) F = 0 ∧ MvPolynomial.eval (pairVars a c) G = 0 := by
  have hP : P ≠ 0 := by
    intro h
    exact mul_ne_zero hF hG (by simp [hprod, h])
  obtain ⟨i, a, ha, hi⟩ := factor_has_line hP hF hf (hprod ▸ dvd_mul_right F G)
  obtain ⟨j, c, hc, hj⟩ := factor_has_line hP hG hg (hprod ▸ dvd_mul_left G F)
  have anyLine (l : Fin 2) (r : k) (hr : P.IsRoot r) :
      lineFactor l r ∣ F ∨ lineFactor l r ∣ G := by
    apply (prime_lineFactor l r).dvd_or_dvd
    rw [hprod]
    fin_cases l
    · exact (lineFactor_dvd_liftPoly 0 hr).trans (dvd_mul_right _ _)
    · exact (lineFactor_dvd_liftPoly 1 hr).trans (dvd_mul_left _ _)
  have cross (a c : k) (ha : P.IsRoot a) (hc : P.IsRoot c)
      (hi : lineFactor 0 a ∣ F) (hj : lineFactor 1 c ∣ G) :
      P.IsRoot a ∧ P.IsRoot c ∧
        MvPolynomial.eval (pairVars a c) F = 0 ∧ MvPolynomial.eval (pairVars a c) G = 0 :=
    ⟨ha, hc, eval_of_lineFactor_dvd _ hi _ rfl, eval_of_lineFactor_dvd _ hj _ rfl⟩
  have cross' (a c : k) (ha : P.IsRoot a) (hc : P.IsRoot c)
      (hi : lineFactor 1 c ∣ F) (hj : lineFactor 0 a ∣ G) :
      P.IsRoot a ∧ P.IsRoot c ∧
        MvPolynomial.eval (pairVars a c) F = 0 ∧ MvPolynomial.eval (pairVars a c) G = 0 :=
    ⟨ha, hc, eval_of_lineFactor_dvd _ hi _ rfl, eval_of_lineFactor_dvd _ hj _ rfl⟩
  fin_cases i <;> fin_cases j
  · rcases anyLine 1 a ha with h | h
    · exact ⟨c, a, cross' c a hc ha h hj⟩
    · exact ⟨a, a, cross a a ha ha hi h⟩
  · exact ⟨a, c, cross a c ha hc hi hj⟩
  · exact ⟨c, a, cross' c a hc ha hi hj⟩
  · rcases anyLine 0 a ha with h | h
    · exact ⟨a, c, cross a c ha hc h hj⟩
    · exact ⟨a, a, cross' a a ha ha hi h⟩

end Grid

end HasseWitt

namespace HasseWitt

open Polynomial

section Algebra

theorem remove_prime_pow {R : Type*} [CommRing R] [IsDomain R] {t : R} (ht : Prime t)
    (e : ℕ) {F G N : R} (h : F * G = t ^ e * N) :
    ∃ m n F' G', F = t ^ m * F' ∧ G = t ^ n * G' ∧ F' * G' = N := by
  induction e generalizing F G with
  | zero => exact ⟨0, 0, F, G, by simp, by simp, by simpa using h⟩
  | succ n ih =>
    have hd : t ∣ F * G := by rw [h, pow_succ', mul_assoc]; exact dvd_mul_right _ _
    rcases ht.dvd_or_dvd hd with ⟨F₀, rfl⟩ | ⟨G₀, rfl⟩
    · have hr : F₀ * G = t ^ n * N := mul_left_cancel₀ ht.ne_zero (by
        simpa only [mul_assoc, pow_succ'] using h)
      obtain ⟨s, u, F', G', hF, hG, hN⟩ := ih hr
      exact ⟨s+1, u, F', G', by rw [hF, pow_succ', mul_assoc], hG, hN⟩
    · have hr : F * G₀ = t ^ n * N := mul_left_cancel₀ ht.ne_zero (by
        simpa only [mul_left_comm F t, mul_assoc, pow_succ'] using h)
      obtain ⟨s, u, F', G', hF, hG, hN⟩ := ih hr
      exact ⟨s, u+1, F', G', hF, by rw [hG, pow_succ', mul_assoc], hN⟩

end Algebra

section Parameters

variable {k R S : Type*} [Field k] [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
variable [Algebra k R] [Algebra k S]

theorem curve_aeval_map (φ : R →ₐ[k] S) (a b c : R) (F : Coef k 2) :
    (MvPolynomial.aeval (fun i : Fin 7 ↦ (curve a b c).coeff i) F).map φ.toRingHom =
      MvPolynomial.aeval (fun i : Fin 7 ↦ (curve (φ a) (φ b) (φ c)).coeff i) F := by
  change Polynomial.mapAlgHom φ (MvPolynomial.aeval _ F) = _
  rw [MvPolynomial.comp_aeval_apply]
  have h : (fun i : Fin 7 ↦ Polynomial.mapAlgHom φ ((curve a b c).coeff i)) =
      (fun i : Fin 7 ↦ (curve (φ a) (φ b) (φ c)).coeff i) := by
    funext i
    change (mapRingHom φ.toRingHom) ((curve a b c).coeff i) = _
    rw [← coeff_map (mapRingHom φ.toRingHom), curve_map]
    rfl
  rw [h]

theorem eval_curve_origin (F : Coef k 2) (h : MvPolynomial.aeval (lineVars (0 : k) 1 0) F = 0) :
    MvPolynomial.aeval (fun i : Fin 7 ↦ (curve (0 : k) 0 0).coeff i) F = 0 := by
  rw [curve_zero]
  have hv : (fun i : Fin 7 ↦ (X ^ 3 : (k[X])[X]).coeff i) =
      (fun i ↦ C (lineVars (0 : k) 1 0 i)) := by
    funext i
    fin_cases i <;> simp [lineVars, coeff_X_pow]
  rw [hv]
  exact (MvPolynomial.comp_aeval_apply (f := lineVars (0 : k) 1 0)
    (CAlgHom : k →ₐ[k] k[X]) F).symm.trans (by rw [h, map_zero])

abbrev Parameter (k : Type*) [Field k] := (Plane k)[X]

noncomputable def specialise (s : k) : Parameter k →ₐ[k] Plane k :=
  (Polynomial.aeval (MvPolynomial.C s)).restrictScalars k

theorem eval_specialise (s : k) (x : Fin 2 → k) (F : Parameter k) :
    MvPolynomial.eval x (specialise s F) = (F.map (MvPolynomial.eval x)).eval s := by
  have h := eval_map_apply (p := F) (MvPolynomial.eval x) (MvPolynomial.C s)
  simpa only [MvPolynomial.eval_C, specialise, AlgHom.restrictScalars_apply,
    Polynomial.coe_aeval_eq_eval] using h.symm

theorem exists_specialise_nonunit [Infinite k] (F G : Parameter k)
    (hf : specialise (0 : k) F ≠ 0) (hg : specialise (0 : k) G ≠ 0)
    (hf₀ : MvPolynomial.eval (fun _ ↦ 0) (specialise (0 : k) F) = 0)
    (hg₀ : MvPolynomial.eval (fun _ ↦ 0) (specialise (0 : k) G) = 0) :
    ∃ s : k, s ≠ 0 ∧ specialise s F ≠ 0 ∧ ¬ IsUnit (specialise s F) ∧
      specialise s G ≠ 0 ∧ ¬ IsUnit (specialise s G) := by
  have hpoint (H : Parameter k) (hn : specialise (0 : k) H ≠ 0) :
      ∃ v : Fin 2 → k, MvPolynomial.eval v (specialise (0 : k) H) ≠ 0 := by
    by_contra! h
    exact hn (MvPolynomial.funext fun v ↦ by simp [h v])
  obtain ⟨v, hv⟩ := hpoint F hf
  obtain ⟨w, hw⟩ := hpoint G hg
  let P := F.map (MvPolynomial.eval v) - F.map (MvPolynomial.eval (fun _ ↦ 0))
  let Q := G.map (MvPolynomial.eval w) - G.map (MvPolynomial.eval (fun _ ↦ 0))
  have hd (H : Parameter k) (y : Fin 2 → k) (s : k) :
      (H.map (MvPolynomial.eval y) - H.map (MvPolynomial.eval (fun _ ↦ 0))).eval s =
      MvPolynomial.eval y (specialise s H) - MvPolynomial.eval (fun _ ↦ 0) (specialise s H) := by
    rw [eval_sub, ← eval_specialise, ← eval_specialise]
  have hp : P ≠ 0 := by
    intro h
    have he := hd F v 0
    change P.eval 0 = _ at he
    rw [h, eval_zero, hf₀, sub_zero] at he
    exact hv he.symm
  have hq : Q ≠ 0 := by
    intro h
    have he := hd G w 0
    change Q.eval 0 = _ at he
    rw [h, eval_zero, hg₀, sub_zero] at he
    exact hw he.symm
  have hs : ∃ s : k, (X * P * Q).eval s ≠ 0 := by
    by_contra! h
    exact mul_ne_zero (mul_ne_zero X_ne_zero hp) hq
      (Polynomial.funext fun s ↦ (h s).trans eval_zero.symm)
  obtain ⟨s, hs⟩ := hs
  rw [eval_mul, eval_mul, eval_X] at hs
  have hnu {A : Plane k} {x : Fin 2 → k}
      (h : MvPolynomial.eval x A - MvPolynomial.eval (fun _ ↦ 0) A ≠ 0) :
      A ≠ 0 ∧ ¬ IsUnit A := by
    refine ⟨fun ha ↦ h (by simp [ha]), fun hu ↦ ?_⟩
    obtain ⟨c, _, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
    exact h (by simp [hc])
  have hf' := hnu (hd F v s ▸ right_ne_zero_of_mul (left_ne_zero_of_mul hs) :
    MvPolynomial.eval v (specialise s F) - MvPolynomial.eval (fun _ ↦ 0) (specialise s F) ≠ 0)
  have hg' := hnu (hd G w s ▸ right_ne_zero_of_mul hs :
    MvPolynomial.eval w (specialise s G) - MvPolynomial.eval (fun _ ↦ 0) (specialise s G) ≠ 0)
  exact ⟨s, left_ne_zero_of_mul (left_ne_zero_of_mul hs), hf'.1, hf'.2, hg'.1, hg'.2⟩

theorem tail_sq_coeff (a s : k) (hs : s ≠ 0) (e j : ℕ) :
    (tail a (s ^ 2) ^ e).coeff j =
      (s ^ 2) ^ e * ((quadratic (a / s)) ^ e).coeff j *
        (s⁻¹) ^ (((quadratic (a / s)) ^ e).natDegree - j) := by
  have hq : quadratic (a / s) = front (a / s) 1 := by simp [quadratic, front]
  have h : tail a (s ^ 2) = C (s ^ 2) * (quadratic (a / s)).scaleRoots s⁻¹ := by
    rw [hq]
    ext n
    rw [coeff_C_mul, coeff_scaleRoots, natDegree_front]
    by_cases hn : n ≤ 2
    · interval_cases n <;>
        simp only [tail, front, coeff_add, coeff_C_mul, coeff_X_pow,
          coeff_one, coeff_C, coeff_X, Nat.reduceEqDiff, if_true, if_false, add_zero,
          zero_add, mul_zero, mul_one, pow_zero, pow_one, Nat.reduceSub]
      all_goals (try field_simp; try ring)
    · have ht : (tail a (s ^ 2)).natDegree ≤ 2 := by unfold tail; compute_degree!
      rw [coeff_eq_zero_of_natDegree_lt (ht.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (by rw [natDegree_front]; omega), zero_mul, mul_zero]
  rw [h, mul_pow, ← Polynomial.pow_scaleRoots_of_isReduced, ← map_pow, coeff_C_mul, coeff_scaleRoots]
  ring

theorem tail_sq_adjacent {p e : ℕ} [CharP k p] (hp : p = 2 * e + 1) (he : 0 < e)
    (a s : k) (hs : s ≠ 0) (hz : (tail a (s ^ 2) ^ e).coeff e = 0) :
    (tail a (s ^ 2) ^ e).coeff (e + 1) ≠ 0 := by
  have h (j : ℕ) : (tail a (s ^ 2) ^ e).coeff j = 0 ↔
      ((quadratic (a / s)) ^ e).coeff j = 0 := by
    rw [tail_sq_coeff a s hs]
    simp [mul_eq_zero, hs]
  exact fun hn ↦ quadratic_middle_adjacent hp he (a / s) ((h e).mp hz) ((h (e+1)).mp hn)

noncomputable def middlePoly (e : ℕ) (b : k) : k[X] :=
  (tail (X : k[X]) (C b) ^ e).coeff e

theorem eval_middlePoly (e : ℕ) (a b : k) :
    (middlePoly e b).eval a = (tail a b ^ e).coeff e := by
  change evalRingHom a (middlePoly e b) = _
  rw [middlePoly, ← coeff_map, Polynomial.map_pow, tail_map]
  simp [evalRingHom]

end Parameters

section GenusTwoIrreducibility

variable {k : Type*} [Field k] [IsAlgClosed k]

theorem map_tail_pow_coeff {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (a b : R) (e j : ℕ) :
    φ ((tail a b ^ e).coeff j) = (tail (φ a) (φ b) ^ e).coeff j := by
  rw [← coeff_map, Polynomial.map_pow, tail_map]

-- The first coefficient in t at a crossing of the two elliptic factors is nonzero.
theorem generic_irreducible_two {p e : ℕ} [CharP k p]
    (hp : p = 2 * e + 1) (he : 0 < e) :
    Irreducible (generic (2 * e + 1) 2 k) := by
  classical
  refine ⟨?_, ?_⟩
  · intro hu
    have hz := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
    rw [generic_totalDegree] at hz
    omega
  intro F G hFG
  by_contra! h
  obtain ⟨hf, hg⟩ := h
  let B := Parameter k
  let a : B := C (MvPolynomial.X 0)
  let b : B := X ^ 2
  let c : B := C (MvPolynomial.X 1)
  let ψ : Coef k 2 →ₐ[k] B[X] :=
    MvPolynomial.aeval fun i : Fin 7 ↦ (curve a b c).coeff i
  obtain ⟨U, W, Z, V, hD, hU, hW, hZ, hV⟩ := determinant_curve he a b c
  have hD' : ψ (generic (2 * e + 1) 2 k) = determinant (2 * e + 1) 2 (curve a b c) := by
    change (MvPolynomial.aeval (fun i : Fin (2 * 2 + 3) ↦ (curve a b c).coeff i))
      (generic (2 * e + 1) 2 k) = _
    rw [generic_aeval, coefficientPolynomial_coeffs _ (curve_degree a b c)]
  have hT : ψ F * ψ G = X ^ e * (U * V - X * W * Z) := by
    rw [← map_mul, ← hFG, hD', hD]
  obtain ⟨m, n, F', G', hF', hG', hN⟩ := remove_prime_pow Polynomial.prime_X e hT
  let f₀ := F'.coeff 0
  let g₀ := G'.coeff 0
  have hC : f₀ * g₀ = (tail a b ^ e).coeff e * (tail c b ^ e).coeff e := by
    have h := congrArg (fun Q : B[X] ↦ Q.coeff 0) hN
    simp only [coeff_sub, mul_coeff_zero, coeff_X_zero, zero_mul, sub_zero] at h
    change f₀ * g₀ = U.coeff 0 * V.coeff 0 at h
    rwa [hU, hV] at h
  have spec_A (s : k) (v : Plane k) : specialise s (C v) = v := by
    simp [specialise]
  have spec_B (s : k) : specialise s b = MvPolynomial.C (s ^ 2) := by
    change Polynomial.eval (MvPolynomial.C s) (X ^ 2 : B) = _
    rw [Polynomial.eval_pow, Polynomial.eval_X, map_pow]
  have spec_C (s : k) :
      specialise s f₀ * specialise s g₀ =
        (tail (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.C (s ^ 2)) ^ e).coeff e *
          (tail (MvPolynomial.X (1 : Fin 2)) (MvPolynomial.C (s ^ 2)) ^ e).coeff e := by
    have h' := congrArg (specialise s).toRingHom hC
    simp only [map_mul, map_tail_pow_coeff] at h'
    change specialise s f₀ * specialise s g₀ =
      (tail (specialise s a) (specialise s b) ^ e).coeff e *
        (tail (specialise s c) (specialise s b) ^ e).coeff e at h'
    simpa only [spec_B, a, c, spec_A] using h'
  have h0 : specialise (0 : k) f₀ * specialise (0 : k) g₀ =
      MvPolynomial.X 0 ^ e * MvPolynomial.X 1 ^ e := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), map_zero, middle_zero] using spec_C 0
  have hn0 : specialise (0 : k) f₀ * specialise (0 : k) g₀ ≠ 0 :=
    h0 ▸ mul_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero _)) (pow_ne_zero _ (MvPolynomial.X_ne_zero _))
  let ev (s : k) (v : Fin 2 → k) : B →ₐ[k] k :=
    (MvPolynomial.aeval v).comp (specialise s)
  have ev_a (s : k) (v : Fin 2 → k) : ev s v a = v 0 := by
    simp [ev, a, spec_A]
  have ev_b (s : k) (v : Fin 2 → k) : ev s v b = s ^ 2 := by
    simp [ev, spec_B]
  have ev_c (s : k) (v : Fin 2 → k) : ev s v c = v 1 := by
    simp [ev, c, spec_A]
  have ev_f {P : Coef k 2} (hP : MvPolynomial.aeval (lineVars (0 : k) 1 0) P = 0)
      {N : B[X]} {l : ℕ} (hPN : ψ P = X ^ l * N) :
      MvPolynomial.eval (fun _ ↦ 0) (specialise (0 : k) (N.coeff 0)) = 0 := by
    let φ := ev (0 : k) (fun _ ↦ 0)
    have h' : (ψ P).map φ.toRingHom = 0 := by
      change (MvPolynomial.aeval (fun i : Fin 7 ↦ (curve a b c).coeff i) P).map φ.toRingHom = _
      rw [curve_aeval_map φ, show φ a = 0 from ev_a _ _, show φ b = 0 by
        simp only [φ, ev_b, zero_pow (by decide : (2 : ℕ) ≠ 0)], show φ c = 0 from ev_c _ _]
      exact eval_curve_origin P hP
    rw [hPN, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X] at h'
    have hn := (mul_eq_zero.mp h').resolve_left (pow_ne_zero _ Polynomial.X_ne_zero)
    have hcoef := congrArg (fun Q : k[X] ↦ Q.coeff 0) hn
    simpa [φ, ev, MvPolynomial.aeval_eq_eval] using hcoef
  have hf0 : MvPolynomial.eval (fun _ ↦ 0) (specialise (0 : k) f₀) = 0 :=
    ev_f (factor_endpoint hFG hf) hF'
  have hg0 : MvPolynomial.eval (fun _ ↦ 0) (specialise (0 : k) g₀) = 0 :=
    ev_f (factor_endpoint (hFG.trans (mul_comm F G)) hg) hG'
  obtain ⟨s, hs, hfs, hfsu, hgs, hgsu⟩ := exists_specialise_nonunit f₀ g₀
    (left_ne_zero_of_mul hn0) (right_ne_zero_of_mul hn0) hf0 hg0
  let P := middlePoly e (s ^ 2)
  have hprod : specialise s f₀ * specialise s g₀ = liftPoly 0 P * liftPoly 1 P := by
    apply MvPolynomial.funext
    intro x
    have h' := congrArg (MvPolynomial.eval x) (spec_C s)
    simpa only [map_mul, eval_liftPoly, P, eval_middlePoly, ← coeff_map,
      Polynomial.map_pow, tail_map, MvPolynomial.eval_X, MvPolynomial.eval_C] using h'
  obtain ⟨u, v, hu, hv, hfu, hgu⟩ := grid_intersection hfs hgs hfsu hgsu hprod
  let x := pairVars u v
  let φ := ev s x
  have hm (j : ℕ) :
      φ ((tail a b ^ e).coeff j) = (tail u (s ^ 2) ^ e).coeff j := by
    change φ.toRingHom ((tail a b ^ e).coeff j) = _
    rw [map_tail_pow_coeff]
    change (tail (ev s x a) (ev s x b) ^ e).coeff j = _
    rw [ev_a, ev_b]
    rfl
  have hm' (j : ℕ) :
      φ ((tail c b ^ e).coeff j) = (tail v (s ^ 2) ^ e).coeff j := by
    change φ.toRingHom ((tail c b ^ e).coeff j) = _
    rw [map_tail_pow_coeff]
    change (tail (ev s x c) (ev s x b) ^ e).coeff j = _
    rw [ev_c, ev_b]
    rfl
  have huz : (tail u (s ^ 2) ^ e).coeff e = 0 := by
    simpa only [IsRoot.def, P, eval_middlePoly] using hu
  have hvz : (tail v (s ^ 2) ^ e).coeff e = 0 := by
    simpa only [IsRoot.def, P, eval_middlePoly] using hv
  have hFu : φ f₀ = 0 := hfu
  have hGu : φ g₀ = 0 := hgu
  have hUz : φ (U.coeff 0) = 0 := by rw [hU, hm, huz]
  have hVz : φ (V.coeff 0) = 0 := by rw [hV, hm', hvz]
  have hWn : φ (W.coeff 0) ≠ 0 := by
    rw [hW, hm]
    exact tail_sq_adjacent hp he u s hs huz
  have hZn : φ (Z.coeff 0) ≠ 0 := by
    rw [hZ, hm']
    exact tail_sq_adjacent hp he v s hs hvz
  have h1 := congrArg (fun Q : B[X] ↦ (Q.map φ.toRingHom).coeff 1) hN
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, coeff_sub,
    mul_coeff_one, coeff_X_one, coeff_X_zero, coeff_X_mul_zero,
    zero_mul, one_mul, zero_add, coeff_map] at h1
  change φ f₀ * φ (G'.coeff 1) + φ (F'.coeff 1) * φ g₀ =
    φ (U.coeff 0) * φ (V.coeff 1) + φ (U.coeff 1) * φ (V.coeff 0) -
      (φ (W.coeff 0) * φ (Z.coeff 0)) at h1
  simp only [hFu, hGu, hUz, hVz, zero_mul, mul_zero, add_zero, zero_sub] at h1
  exact mul_ne_zero hWn hZn (neg_eq_zero.mp h1.symm)

end GenusTwoIrreducibility

end HasseWitt

namespace HasseWitt

open Polynomial

section PolynomialGeometry

variable {k : Type*} [Field k] [IsAlgClosed k]

theorem resultant_derivative_zero_iff (f : k[X]) (hf : f ≠ 0) (n : ℕ)
    (hn : f.derivative.natDegree ≤ n) :
    f.resultant f.derivative f.natDegree n = 0 ↔ ¬ f.Separable := by
  rw [resultant_eq_prod_eval f f.derivative n hn (IsAlgClosed.splits f), mul_eq_zero,
    or_iff_right (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf)), Multiset.prod_eq_zero_iff,
    Multiset.mem_map, separable_def, isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k f f.derivative]
  push Not
  simp only [mem_roots hf, IsRoot.def, Polynomial.coe_aeval_eq_eval]

omit [IsAlgClosed k] in
theorem exists_separable_degree (n : ℕ) (hn : 1 < n) :
    ∃ f : k[X], f.natDegree = n ∧ f.Separable := by
  by_cases h : (n : k) = 0
  · refine ⟨X ^ n + X, ?_, ?_⟩
    · rw [natDegree_add_eq_left_of_natDegree_lt (by simp; omega), natDegree_X_pow]
    · rw [separable_def, derivative_add, derivative_X_pow, derivative_X, h, map_zero,
        zero_mul, zero_add]
      exact isCoprime_one_right
  · refine ⟨X ^ n - C 1, natDegree_X_pow_sub_C, separable_X_pow_sub_C 1 h one_ne_zero⟩

omit [IsAlgClosed k] in
theorem not_separable_square (a : k) (q : k[X]) :
    ¬ ((X - C a) ^ 2 * q).Separable := by
  intro h
  have hu := isUnit_of_self_mul_dvd_separable h (show (X - C a) * (X - C a) ∣ _ by
    rw [← sq]; exact dvd_mul_right _ _)
  exact (prime_X_sub_C a).not_isUnit hu

theorem exists_repeated_root {f : k[X]} (h : ¬ f.Separable) :
    ∃ a q, f = (X - C a) ^ 2 * q := by
  rw [separable_def, isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k f f.derivative] at h
  push Not at h
  obtain ⟨a, ha, hd⟩ := h
  change f.eval a = 0 at ha
  change f.derivative.eval a = 0 at hd
  obtain ⟨q, rfl⟩ := (dvd_iff_isRoot (p := f)).mpr ha
  have hq : q.IsRoot a := by
    simpa [IsRoot.def, derivative_mul] using hd
  obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.mpr hq
  exact ⟨a, Q, by rw [pow_two, mul_assoc]⟩

end PolynomialGeometry

section Discriminant

variable {k S : Type*} [Field k] [CommRing S] [Algebra k S]

theorem coefficientPolynomial_map {R : Type*} [CommRing R] (φ : R →+* S) {n : ℕ}
    (c : Fin n → R) : (coefficientPolynomial c).map φ = coefficientPolynomial (fun i ↦ φ (c i)) := by
  simp [coefficientPolynomial, Polynomial.map_sum, Polynomial.map_mul]

noncomputable def delta (k : Type*) [Field k] (g : ℕ) : Coef k g :=
  (universal k g).resultant (universal k g).derivative (2 * g + 2) (2 * g + 1)

theorem delta_aeval (g : ℕ) (c : Fin (2 * g + 3) → S) :
    MvPolynomial.aeval c (delta k g) =
      (coefficientPolynomial c).resultant (coefficientPolynomial c).derivative
        (2 * g + 2) (2 * g + 1) := by
  change (MvPolynomial.aeval (R := k) c).toRingHom _ = _
  have h : (universal k g).map (MvPolynomial.aeval (R := k) c).toRingHom =
      coefficientPolynomial c := by
    rw [universal, coefficientPolynomial_map]
    simp
  rw [delta, ← resultant_map_map, ← derivative_map, h]

theorem top_nonzero_degree (g : ℕ) (c : Fin (2 * g + 3) → k)
    (hc : c (Fin.last (2 * g + 2)) ≠ 0) :
    (coefficientPolynomial c).natDegree = 2 * g + 2 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (coefficientPolynomial_natDegree_le _)
  rw [coefficientPolynomial_coeff, dif_pos (by omega)]
  exact hc

variable [IsAlgClosed k]

theorem delta_ne_zero (g : ℕ) : delta k g ≠ 0 := by
  obtain ⟨f, hd, hf⟩ := exists_separable_degree (k := k) (2 * g + 2) (by omega)
  let c : Fin (2 * g + 3) → k := fun i ↦ f.coeff i
  have h := delta_aeval (k := k) g c
  rw [coefficientPolynomial_coeffs f hd.le, ← hd] at h
  intro hz
  rw [hz, map_zero] at h
  have hb : f.derivative.natDegree ≤ 2 * g + 1 := (natDegree_derivative_le f).trans (by omega)
  exact ((resultant_derivative_zero_iff f hf.ne_zero _ hb).mp h.symm) hf

theorem delta_zero_iff (g : ℕ) (c : Fin (2 * g + 3) → k)
    (hc : c (Fin.last (2 * g + 2)) ≠ 0) :
    MvPolynomial.aeval c (delta k g) = 0 ↔ ¬ (coefficientPolynomial c).Separable := by
  have h := top_nonzero_degree g c hc
  have hn : coefficientPolynomial c ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at h
    omega
  have hb : (coefficientPolynomial c).derivative.natDegree ≤ 2 * g + 1 :=
    (natDegree_derivative_le _).trans (by omega)
  rw [delta_aeval, ← h]
  exact resultant_derivative_zero_iff _ hn _ hb

end Discriminant

section RepetitionIdeal

variable {k : Type*} [Field k]

noncomputable def repeated (g : ℕ) :
    (MvPolynomial (Option (Fin (2 * g + 3))) k)[X] :=
  (X - C (MvPolynomial.X none)) ^ 2 *
    coefficientPolynomial (fun i ↦ MvPolynomial.X (some i))

noncomputable def repeatVars (g : ℕ) (i : Fin (2 * (g + 1) + 3)) :
    MvPolynomial (Option (Fin (2 * g + 3))) k := (repeated (k := k) g).coeff i

noncomputable def repeatIdeal (k : Type*) [Field k] (g : ℕ) : Ideal (Coef k (g + 1)) :=
  RingHom.ker (MvPolynomial.aeval (repeatVars (k := k) g)).toRingHom

instance (g : ℕ) : (repeatIdeal k g).IsPrime := RingHom.ker_isPrime _

theorem repeat_eval {S : Type*} [CommRing S] [Algebra k S] (g : ℕ)
    (x : Option (Fin (2 * g + 3)) → S) (F : Coef k (g + 1)) :
    MvPolynomial.aeval x (MvPolynomial.aeval (repeatVars (k := k) g) F) =
      MvPolynomial.aeval (fun i : Fin (2 * (g + 1) + 3) ↦
        (((X - C (x none)) ^ 2) * coefficientPolynomial (fun i ↦ x (some i))).coeff i) F := by
  rw [MvPolynomial.comp_aeval_apply]
  have h (i : Fin (2 * (g + 1) + 3)) : (MvPolynomial.aeval (R := k) x) (repeatVars g i) =
      (((X - C (x none)) ^ 2) * coefficientPolynomial (fun i ↦ x (some i))).coeff i := by
    change (MvPolynomial.aeval (R := k) x).toRingHom ((repeated g).coeff i) = _
    rw [← coeff_map, repeated]
    simp [Polynomial.map_mul, Polynomial.map_sub, coefficientPolynomial_map]
  simp only [h]

theorem generic_notMem_repeatIdeal (e g : ℕ) :
    generic (2 * e + 1) (g + 1) k ∉ repeatIdeal k g := by
  intro h
  change MvPolynomial.aeval (repeatVars g) (generic (2 * e + 1) (g + 1) k) = 0 at h
  let x : Option (Fin (2 * g + 3)) → Coef k g := fun i ↦ i.elim 0 MvPolynomial.X
  have he := repeat_eval g x (generic (2 * e + 1) (g + 1) k)
  rw [h, map_zero, generic_aeval] at he
  have hh : ((X - C (x none)) ^ 2) * coefficientPolynomial (fun i ↦ x (some i)) =
      X ^ 2 * universal k g := by simp [x, universal]
  rw [hh, coefficientPolynomial_coeffs, determinant_X_sq_mul e rfl] at he
  · have h₀ : (universal k g).coeff 0 = MvPolynomial.X (0 : Fin (2 * g + 3)) := by
      simp [universal, coefficientPolynomial_coeff]
    rw [h₀] at he
    exact mul_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero _)) (generic_ne_zero k e g) he.symm
  · refine natDegree_mul_le.trans ?_
    have h₂ : (universal k g).natDegree ≤ 2 * g + 2 := coefficientPolynomial_natDegree_le _
    rw [natDegree_X_pow]
    omega

variable [IsAlgClosed k]

theorem delta_mem_repeatIdeal (g : ℕ) : delta k (g + 1) ∈ repeatIdeal k g := by
  change MvPolynomial.aeval (repeatVars g) (delta k (g + 1)) = 0
  apply MvPolynomial.funext
  intro x
  simp only [← MvPolynomial.aeval_eq_eval, map_zero]
  rw [repeat_eval, delta_aeval]
  let f := (X - C (x none)) ^ 2 * coefficientPolynomial (fun i ↦ x (some i))
  have hn : f.natDegree ≤ 2 * (g + 1) + 2 := by
    have h := coefficientPolynomial_natDegree_le (fun i : Fin (2 * g + 3) ↦ x (some i))
    refine natDegree_mul_le.trans ?_
    rw [natDegree_pow, natDegree_X_sub_C]
    omega
  rw [coefficientPolynomial_coeffs f hn]
  have hder := natDegree_derivative_le f
  rcases lt_or_eq_of_le hn with hlt | heq
  · exact resultant_eq_zero_of_lt_lt _ _ _ _ hlt (by omega)
  · have hf : f ≠ 0 := by intro hz; rw [hz, natDegree_zero] at heq; omega
    rw [← heq]
    exact (resultant_derivative_zero_iff f hf _ (by omega)).mpr (not_separable_square _ _)

theorem mem_repeat_open (g : ℕ) (c : Fin (2 * (g + 1) + 3) → k)
    (hc : c (Fin.last (2 * (g + 1) + 2)) ≠ 0) (hbad : ¬ (coefficientPolynomial c).Separable)
    (F : Coef k (g + 1)) (hF : F ∈ repeatIdeal k g) :
    MvPolynomial.aeval c F = 0 := by
  let f := coefficientPolynomial c
  have hd : f.natDegree = 2 * (g + 1) + 2 := top_nonzero_degree (g + 1) c hc
  obtain ⟨a, q, hq⟩ := exists_repeated_root hbad
  change f = (X - C a) ^ 2 * q at hq
  have hqn : q ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hq
    rw [hq, natDegree_zero] at hd
    omega
  have hqdeg : q.natDegree ≤ 2 * g + 2 := by
    rw [hq, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero a)) hqn,
      natDegree_pow, natDegree_X_sub_C] at hd
    omega
  let x : Option (Fin (2 * g + 3)) → k := fun i ↦ i.elim a (fun i ↦ q.coeff i)
  change MvPolynomial.aeval (repeatVars g) F = 0 at hF
  have h := repeat_eval g x F
  rw [hF, map_zero] at h
  have h' : ((X - C (x none)) ^ 2) * coefficientPolynomial (fun i ↦ x (some i)) = f := by
    change ((X - C a) ^ 2) * coefficientPolynomial (fun i : Fin (2 * g + 3) ↦ q.coeff i) = _
    rw [coefficientPolynomial_coeffs q hqdeg]
    exact hq.symm
  rw [h'] at h
  have H (i : Fin (2 * (g + 1) + 3)) : f.coeff i = c i := by
    simp [f, coefficientPolynomial_coeff, i.isLt]
  simpa only [H] using h.symm

end RepetitionIdeal

section VanishingIdeal

variable {k : Type*} [Field k] [IsAlgClosed k]

def smoothDet (g : ℕ) (D : Coef k g) : Set (Fin (2 * g + 3) → k) :=
  {x | 2 * g + 1 ≤ (coefficientPolynomial x).natDegree ∧
    (coefficientPolynomial x).Separable ∧ MvPolynomial.aeval x D = 0}

-- A prime determinant hypersurface cannot be entirely contained in the repeated-root locus.
theorem smoothDet_vanishingIdeal {e g : ℕ} (hdeg : 1 < e * (g + 1))
    (hi : Irreducible (generic (2 * e + 1) (g + 1) k)) :
    (MvPolynomial.vanishingIdeal k (smoothDet (g + 1) (generic (2 * e + 1) (g + 1) k))).IsPrime := by
  classical
  let D := generic (2 * e + 1) (g + 1) k
  let j := Fin.last (2 * (g + 1) + 2)
  let L : Coef k (g + 1) := MvPolynomial.X j
  let δ := delta k (g + 1)
  let J := repeatIdeal k g
  let I : Ideal (Coef k (g + 1)) := Ideal.span {D}
  have hp : Prime D := UniqueFactorizationMonoid.irreducible_iff_prime.mp hi
  let : I.IsPrime := Ideal.isPrime_span_singleton_of_prime hp
  have hdiv (F : Coef k (g + 1))
      (h : ∀ x : Fin (2 * (g + 1) + 3) → k, MvPolynomial.aeval x D = 0 →
        MvPolynomial.aeval x F = 0) : D ∣ F := by
    have hF : F ∈ MvPolynomial.vanishingIdeal k (MvPolynomial.zeroLocus k I) := by
      intro x hx
      exact h x (hx D (Ideal.subset_span (Set.mem_singleton D)))
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := k) I] at hF
    exact Ideal.mem_span_singleton.mp hF
  have hL : ¬ D ∣ L := by
    rintro ⟨F, hF⟩
    have hn : F ≠ 0 := by
      intro hz
      exact MvPolynomial.X_ne_zero j (hF.trans (by rw [hz, mul_zero]))
    have h := MvPolynomial.totalDegree_mul_of_isDomain hp.ne_zero hn
    rw [← hF, show L.totalDegree = 1 from MvPolynomial.totalDegree_X _, show
      D.totalDegree = e * (g + 1) from generic_totalDegree e _] at h
    omega
  have hδ : ¬ D ∣ δ := by
    intro hd
    have step (F : Coef k (g + 1)) (hF : F ∈ J) : D ∣ F := by
      apply (hp.dvd_or_dvd ?_).resolve_left hL
      apply hdiv
      intro x hx
      rw [map_mul, show MvPolynomial.aeval x L = x j from MvPolynomial.aeval_X x j]
      by_cases hl : x j = 0
      · rw [hl, zero_mul]
      · obtain ⟨A, hA⟩ := hd
        have hδx : MvPolynomial.aeval x δ = 0 := by rw [hA, map_mul, hx, zero_mul]
        have hbad := (delta_zero_iff (g + 1) x hl).mp hδx
        rw [mem_repeat_open g x hl hbad F hF, mul_zero]
    have hJ : J ≠ ⊥ := by
      intro h
      have hmem : δ ∈ J := delta_mem_repeatIdeal g
      rw [h, Ideal.mem_bot] at hmem
      exact delta_ne_zero _ hmem
    have hJp : J.IsPrime := inferInstanceAs (repeatIdeal k g).IsPrime
    obtain ⟨P, hP, hPp⟩ := hJp.exists_mem_prime_of_ne_bot hJ
    have ha := hp.irreducible.associated_of_dvd hPp.irreducible (step P hP)
    exact generic_notMem_repeatIdeal e g (Ideal.mem_of_dvd J ha.dvd' hP)
  suffices hEq : MvPolynomial.vanishingIdeal k (smoothDet (g + 1) D) = I by
    rw [hEq]
    infer_instance
  apply le_antisymm
  · intro F hF
    apply Ideal.mem_span_singleton.mpr
    have hAll : D ∣ L * (δ * F) := by
      apply hdiv
      intro x hx
      rw [map_mul, map_mul, show MvPolynomial.aeval x L = x j from MvPolynomial.aeval_X x j]
      by_cases hl : x j = 0
      · rw [hl, zero_mul]
      by_cases hδx : MvPolynomial.aeval x δ = 0
      · rw [hδx, zero_mul, mul_zero]
      have hd := top_nonzero_degree (g + 1) x hl
      have hs : (coefficientPolynomial x).Separable := by
        by_contra hn
        exact hδx ((delta_zero_iff (g + 1) x hl).mpr hn)
      have hmem : x ∈ smoothDet (g + 1) D := ⟨by omega, hs, hx⟩
      rw [MvPolynomial.mem_vanishingIdeal_iff.mp hF x hmem, mul_zero, mul_zero]
    exact (hp.dvd_or_dvd ((hp.dvd_or_dvd hAll).resolve_left hL)).resolve_left hδ
  · intro F hF x hx
    obtain ⟨A, rfl⟩ := Ideal.mem_span_singleton.mp hF
    exact by rw [map_mul, hx.2.2, zero_mul]

end VanishingIdeal

end HasseWitt

namespace HasseWitt

theorem generic_irreducible_from_two {k : Type*} [Field k] [IsAlgClosed k] {p e : ℕ}
    [CharP k p] (hp : p = 2 * e + 1) (he : 0 < e) (n : ℕ) :
    Irreducible (generic (2 * e + 1) (n + 2) k) := by
  induction n with
  | zero => exact generic_irreducible_two hp he
  | succ n ih => exact generic_irreducible_succ he (by omega) ih

end HasseWitt

open HasseWitt OMA.S_arxiv_2506_06457 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_06457.main := by
  intro p pp hp₀ g hg
  let k := AlgebraicClosure (ZMod p)
  obtain ⟨e, ho⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hp : p = 2 * e + 1 := by omega
  have he : 0 < e := by omega
  cases g with
  | zero => omega
  | succ g =>
    have hco : nonOrdinaryLocus p (g + 1) = smoothDet (g + 1) (generic p (g + 1) k) := by
      ext x
      exact mem_nonOrdinaryLocus_iff (by omega) x
    rw [hco]
    have hI : Irreducible (generic (2 * e + 1) (g + 1) k) := by
      rw [show g + 1 = (g - 1) + 2 by omega]
      exact generic_irreducible_from_two hp he _
    have hdeg := Nat.mul_le_mul_right (g + 1) (show 1 ≤ e by omega)
    have h := smoothDet_vanishingIdeal (k := k) (show 1 < e * (g + 1) by omega) hI
    simpa only [hp] using h
