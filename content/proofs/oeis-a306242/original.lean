import OMAStatements.S_oeis_a306242
/- References:
Zhi-Wei Sun, OEIS A306242, 2019, https://oeis.org/A306242
Legendre three-square theorem, proof by N. C. Ankeny, Sums of three squares, Proc. AMS 8 (1957), 316–319, https://www.ams.org/journals/proc/1957-008-02/
Three-square Lean development ported from proofs/oeis-a391613.lean, https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a391613.lean
Large-input fixed-linear-form strategy inspired by proofs/oeis-a306439.lean, https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a306439.lean
-/

/- For large n, apply the three-square theorem to 12n + 10 - s^2 for two positive
values of s. The residue modulo five allows a rotation of two coordinates that
preserves parity and exchanges their roles modulo three. An inverse Hadamard
transform then gives the desired positive square roots. The two values of s
give different coordinate sums. Below 2^17, bitsets track which sums have one
or two witnesses and which sums have a witness with either of the required parities. -/
section
open MeasureTheory
open scoped Matrix

namespace OeisA391613.S2

/-! ### Section 2: Minkowski Determinant-1 Lemma -/

private lemma exists_unit_vec_det1 (G : Matrix (Fin 3) (Fin 3) ℤ)
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hMG : Mᵀ * M = G.map (Int.cast : ℤ → ℝ))
    (hMdet : |M.det| = 1) :
    ∃ v : Fin 3 → ℤ, v ⬝ᵥ G.mulVec v = 1 := by
  have hMdet_ne : M.det ≠ 0 := by intro h; rw [h, abs_zero] at hMdet; norm_num at hMdet
  have hMunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet_ne
  let e : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] (Fin 3 → ℝ) := (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv
  let fM : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    LinearEquiv.ofLinearMap M.toLin' M⁻¹.toLin'
      (by rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv M hMunit, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul M hMunit, Matrix.toLin'_one])
  let T : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    e.trans (fM.trans e.symm)
  let b₀ : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := b₀.map T
  have hb_apply : ∀ i : Fin 3, ∀ j : Fin 3, (b i) j = M j i := by
    intro i j
    simp [b, b₀, T, fM, e, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have hdet_b : b₀.det b = M.det := by
    rw [Module.Basis.det_apply]
    congr 1
    ext j i
    rw [Module.Basis.toMatrix_apply]
    simpa [b₀] using hb_apply i j
  have hvol_b₀ : volume (ZSpan.fundamentalDomain b₀) = 1 := by
    rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped b₀ volume)]
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).volume_parallelepiped
  have hvol_b : volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [ZSpan.measure_fundamentalDomain b volume b₀, hdet_b, hMdet, hvol_b₀, ENNReal.ofReal_one,
      mul_one]
  let L : AddSubgroup (EuclideanSpace ℝ (Fin 3)) :=
    (Submodule.span ℤ (Set.range b)).toAddSubgroup
  have hFD : IsAddFundamentalDomain L (ZSpan.fundamentalDomain b) volume :=
    ZSpan.isAddFundamentalDomain' b volume
  let s : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 (Real.sqrt 2)
  have hsym : ∀ x ∈ s, -x ∈ s := by
    intro x hx
    simp only [s, Metric.mem_ball, dist_zero_right, norm_neg] at hx ⊢
    exact hx
  have hconv : Convex ℝ s := convex_ball 0 (Real.sqrt 2)
  have hvol_lt : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) <
      volume s := by
    rw [hvol_b, one_mul, finrank_euclideanSpace_fin]
    simp only [s, EuclideanSpace.volume_ball_fin_three]
    have h8 : (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 := by norm_num
    rw [h8, ← ENNReal.ofReal_pow (Real.sqrt_nonneg 2), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsq1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsq3 : (2 : ℝ) < Real.sqrt 2 ^ 3 := by
      have : Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
      rw [this, Real.sq_sqrt (by norm_num)]
      linarith
    nlinarith
  have : Countable L := by
    have : Countable (Submodule.span ℤ (Set.range b)) := by
      let f : (Fin 3 → ℤ) → EuclideanSpace ℝ (Fin 3) := fun c => ∑ i, c i • b i
      have hsurj : ∀ x ∈ Submodule.span ℤ (Set.range b), ∃ c : Fin 3 → ℤ, f c = x := by
        intro x hx
        rw [Submodule.mem_span_range_iff_exists_fun] at hx
        rcases hx with ⟨c, rfl⟩
        exact ⟨c, rfl⟩
      exact Set.countable_coe_iff.mpr ((Set.countable_range f).mono fun x hx => hsurj x hx)
    exact this
  obtain ⟨⟨x, hxL⟩, hxne, hxs⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hFD hsym hconv hvol_lt
  have hxne' : x ≠ 0 := by intro h; exact hxne (Subtype.ext h)
  have hxspan : x ∈ Submodule.span ℤ (Set.range b) := hxL
  rw [Submodule.mem_span_range_iff_exists_fun] at hxspan
  rcases hxspan with ⟨v, hv⟩
  have hnorm_sq_lt : ‖x‖ ^ 2 < 2 := by
    simp only [s, Metric.mem_ball, dist_zero_right] at hxs
    have h1 : ‖x‖ ^ 2 < (Real.sqrt 2) ^ 2 := by nlinarith [norm_nonneg x, Real.sqrt_nonneg 2]
    rwa [Real.sq_sqrt (by norm_num)] at h1
  have hnorm_sq_pos : 0 < ‖x‖ ^ 2 := by
    have : 0 < ‖x‖ := norm_pos_iff.mpr hxne'
    positivity
  have hxj : ∀ j : Fin 3, x j = (M.mulVec (fun i => (v i : ℝ))) j := by
    intro j
    rw [← hv]
    have hsum : (∑ i : Fin 3, v i • b i).ofLp j = ∑ i : Fin 3, (v i : ℝ) * (b i).ofLp j := by
      simp [Fin.sum_univ_three]
    rw [hsum]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb_apply i j]
    ring
  have hnorm_eq : ‖x‖ ^ 2 = ((v ⬝ᵥ G.mulVec v : ℤ) : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs, hxj]
    have h1 : ∑ j : Fin 3, M.mulVec (fun i => (v i : ℝ)) j ^ 2 =
        (fun i => (v i : ℝ)) ⬝ᵥ (Mᵀ * M).mulVec (fun i => (v i : ℝ)) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp [dotProduct, sq]
    rw [h1, hMG]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  have hlt2 : (v ⬝ᵥ G.mulVec v : ℤ) < 2 := by exact_mod_cast (hnorm_eq ▸ hnorm_sq_lt)
  have hgt0 : (0 : ℤ) < v ⬝ᵥ G.mulVec v := by exact_mod_cast (hnorm_eq ▸ hnorm_sq_pos)
  exact ⟨v, by omega⟩

private lemma complete_unit_vec_SL3 (v u : Fin 3 → ℤ) (hvu : v ⬝ᵥ u = 1) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ,
      P.col 0 = v ∧ P.col 1 ⬝ᵥ u = 0 ∧ P.col 2 ⬝ᵥ u = 0 ∧ P.det = 1 := by
  have hvu' : v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hvu
  by_cases h01 : u 0 = 0 ∧ u 1 = 0
  · rcases h01 with ⟨hu0, hu1⟩
    let P : Matrix (Fin 3) (Fin 3) ℤ := !![v 0, 1, 0; v 1, 0, u 2; v 2, 0, 0]
    refine ⟨P, ?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> rfl
    · simp [P, Matrix.col, dotProduct, Fin.sum_univ_three, hu0, hu1]
    · simp [P, Matrix.col, dotProduct, Fin.sum_univ_three, hu0, hu1]
    · simp [P, Matrix.det_fin_three]
      rw [hu0, hu1] at hvu'
      linarith
  · let g : ℤ := (Int.gcd (u 0) (u 1) : ℤ)
    have hgpos : g ≠ 0 := by
      simp only [g, ne_eq, Int.natCast_eq_zero, Int.gcd_eq_zero_iff]
      exact h01
    have hgd0 : g ∣ u 0 := Int.gcd_dvd_left (u 0) (u 1)
    have hgd1 : g ∣ u 1 := Int.gcd_dvd_right (u 0) (u 1)
    rcases hgd0 with ⟨a, ha⟩
    rcases hgd1 with ⟨b, hb⟩
    have hbez : g = u 0 * Int.gcdA (u 0) (u 1) + u 1 * Int.gcdB (u 0) (u 1) :=
      Int.gcd_eq_gcd_ab (u 0) (u 1)
    let c : ℤ := Int.gcdA (u 0) (u 1)
    let d : ℤ := Int.gcdB (u 0) (u 1)
    have habcd : a * c + b * d = 1 := by
      have : g * (a * c + b * d) = g * 1 := by
        calc g * (a * c + b * d) = (g * a) * c + (g * b) * d := by ring
          _ = u 0 * c + u 1 * d := by rw [← ha, ← hb]
          _ = g := hbez.symm
          _ = g * 1 := by ring
      exact mul_left_cancel₀ hgpos this
    let P : Matrix (Fin 3) (Fin 3) ℤ := !![v 0, -b, -u 2 * c; v 1, a, -u 2 * d; v 2, 0, g]
    refine ⟨P, ?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> rfl
    · simp only [P, Matrix.col, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [ha, hb]; ring
    · simp only [P, Matrix.col, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [ha, hb]
      calc -u 2 * c * (g * a) + -u 2 * d * (g * b) + g * u 2
          = g * u 2 * (1 - (a * c + b * d)) := by ring
        _ = 0 := by rw [habcd]; ring
    · simp only [P, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have : v 0 * a * g - v 0 * (-u 2 * d) * 0 - -b * v 1 * g + -b * (-u 2 * d) * v 2 +
          -u 2 * c * v 1 * 0 - -u 2 * c * a * v 2
          = v 0 * (g * a) + v 1 * (g * b) + v 2 * u 2 * (a * c + b * d) := by ring
      rw [this, ← ha, ← hb, habcd]
      linarith

private lemma reduce_pos_def_det1_2x2 :
    ∀ s : ℕ, ∀ A B C : ℤ, 0 < A → 0 < C → A * C - B ^ 2 = 1 → (A + C).toNat = s →
      ∃ Q : Matrix (Fin 2) (Fin 2) ℤ,
        Q.det = 1 ∧ Qᵀ * !![A, B; B, C] * Q = 1 := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro A B C hA hC hdet hs
    by_cases hA1 : A = 1
    · subst hA1
      have hCeq : C = B ^ 2 + 1 := by linarith
      refine ⟨!![1, -B; 0, 1], by simp [Matrix.det_fin_two], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [Matrix.mul_apply, Fin.sum_univ_two, hCeq]; try ring)
    by_cases hC1 : C = 1
    · subst hC1
      have hAeq : A = B ^ 2 + 1 := by linarith
      refine ⟨!![0, -1; 1, B], by simp [Matrix.det_fin_two], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [Matrix.mul_apply, Fin.sum_univ_two, hAeq]; try ring)
    have hA2 : 2 ≤ A := by omega
    have hC2 : 2 ≤ C := by omega
    -- Either 2*|B| > A or 2*|B| > C
    have hgt : A < 2 * |B| ∨ C < 2 * |B| := by
      by_contra h
      push Not at h
      have h1 : 4 * B ^ 2 ≤ A * C := by
        have hB2 : (2 * |B|) ^ 2 = 4 * B ^ 2 := by rw [mul_pow, sq_abs]; ring
        nlinarith [abs_nonneg B]
      nlinarith
    rcases hgt with hBA | hBC
    · -- Reduce C using sign of B: e2' = e2 - sgn(B) * e1
      let eps : ℤ := if 0 ≤ B then 1 else -1
      have heps2 : eps ^ 2 = 1 := by dsimp [eps]; split_ifs <;> norm_num
      have hepsB : eps * B = |B| := by
        dsimp [eps]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
      let B' : ℤ := B - eps * A
      let C' : ℤ := A + C - 2 * |B|
      have hdet' : A * C' - B' ^ 2 = 1 := by
        dsimp [B', C']
        have hcalc : A * (A + C - 2 * |B|) - (B - eps * A) ^ 2 =
            A * C - B ^ 2 + (1 - eps ^ 2) * A ^ 2 + 2 * A * (eps * B - |B|) := by ring
        rw [hcalc, hdet, heps2, hepsB]; ring
      have hC'pos : 0 < C' := by nlinarith [sq_nonneg B']
      have hs' : (A + C').toNat < s := by omega
      obtain ⟨Q', hQ'det, hQ'eq⟩ := ih (A + C').toNat hs' A B' C' hA hC'pos hdet' rfl
      let S : Matrix (Fin 2) (Fin 2) ℤ := !![1, -eps; 0, 1]
      have hSdet : S.det = 1 := by simp [S, Matrix.det_fin_two]
      have hSHS : Sᵀ * !![A, B; B, C] * S = !![A, B'; B', C'] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [S, B', C', Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [heps2, hepsB]
      refine ⟨S * Q', by rw [Matrix.det_mul, hSdet, hQ'det, one_mul], ?_⟩
      calc (S * Q')ᵀ * !![A, B; B, C] * (S * Q')
          = Q'ᵀ * (Sᵀ * !![A, B; B, C] * S) * Q' := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = Q'ᵀ * !![A, B'; B', C'] * Q' := by rw [hSHS]
        _ = 1 := hQ'eq
    · -- Reduce A using sign of B: e1' = e1 - sgn(B) * e2
      let eps : ℤ := if 0 ≤ B then 1 else -1
      have heps2 : eps ^ 2 = 1 := by dsimp [eps]; split_ifs <;> norm_num
      have hepsB : eps * B = |B| := by
        dsimp [eps]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
      let B' : ℤ := B - eps * C
      let A' : ℤ := A + C - 2 * |B|
      have hdet' : A' * C - B' ^ 2 = 1 := by
        dsimp [B', A']
        have hcalc : (A + C - 2 * |B|) * C - (B - eps * C) ^ 2 =
            A * C - B ^ 2 + (1 - eps ^ 2) * C ^ 2 + 2 * C * (eps * B - |B|) := by ring
        rw [hcalc, hdet, heps2, hepsB]; ring
      have hA'pos : 0 < A' := by nlinarith [sq_nonneg B']
      have hs' : (A' + C).toNat < s := by omega
      obtain ⟨Q', hQ'det, hQ'eq⟩ := ih (A' + C).toNat hs' A' B' C hA'pos hC hdet' rfl
      let S : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -eps, 1]
      have hSdet : S.det = 1 := by simp [S, Matrix.det_fin_two]
      have hSHS : Sᵀ * !![A, B; B, C] * S = !![A', B'; B', C] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [S, A', B', Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [heps2, hepsB]
      refine ⟨S * Q', by rw [Matrix.det_mul, hSdet, hQ'det, one_mul], ?_⟩
      calc (S * Q')ᵀ * !![A, B; B, C] * (S * Q')
          = Q'ᵀ * (Sᵀ * !![A, B; B, C] * S) * Q' := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = Q'ᵀ * !![A', B'; B', C] * Q' := by rw [hSHS]
        _ = 1 := hQ'eq

theorem det1_orthonormal_basis (G : Matrix (Fin 3) (Fin 3) ℤ) (hGsym : G.IsSymm)
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hMG : Mᵀ * M = G.map (Int.cast : ℤ → ℝ))
    (hMdet : |M.det| = 1) :
    ∃ v1 v2 v3 : Fin 3 → ℤ,
      v1 ⬝ᵥ G.mulVec v1 = 1 ∧ v2 ⬝ᵥ G.mulVec v2 = 1 ∧ v3 ⬝ᵥ G.mulVec v3 = 1 ∧
      ∀ w : Fin 3 → ℤ,
        w ⬝ᵥ G.mulVec w =
          (v1 ⬝ᵥ G.mulVec w) ^ 2 + (v2 ⬝ᵥ G.mulVec w) ^ 2 + (v3 ⬝ᵥ G.mulVec w) ^ 2 := by
  obtain ⟨v1, hv1⟩ := exists_unit_vec_det1 G M hMG hMdet
  have hGdet : G.det = 1 := by
    have h1 : (G.det : ℝ) = (G.map (Int.cast : ℤ → ℝ)).det := by
      simpa using (RingHom.map_det (Int.castRingHom ℝ) G)
    have h2 : (G.map (Int.cast : ℤ → ℝ)).det = M.det ^ 2 := by
      rw [← hMG, Matrix.det_mul, Matrix.det_transpose, sq]
    have h3 : M.det ^ 2 = 1 := by
      have : |M.det| ^ 2 = 1 := by rw [hMdet]; norm_num
      rwa [sq_abs] at this
    exact_mod_cast (h1.trans (h2.trans h3))
  have hGpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < x ⬝ᵥ G.mulVec x := by
    intro x hx
    have hMdet_ne : M.det ≠ 0 := by intro h; rw [h, abs_zero] at hMdet; norm_num at hMdet
    let xr : Fin 3 → ℝ := fun i => (x i : ℝ)
    have hxr_ne : xr ≠ 0 := by
      intro h; apply hx; ext i
      have hi : xr i = 0 := congrFun h i
      dsimp only [xr] at hi
      exact_mod_cast hi
    have hMx_ne : M.mulVec xr ≠ 0 := by
      intro h
      have : M⁻¹.mulVec (M.mulVec xr) = 0 := by rw [h, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hMdet_ne),
        Matrix.one_mulVec] at this
      exact hxr_ne this
    have hpos_r : (0 : ℝ) < ∑ j : Fin 3, (M.mulVec xr j) ^ 2 := by
      obtain ⟨j, hj⟩ : ∃ j, M.mulVec xr j ≠ 0 := Function.ne_iff.mp hMx_ne
      exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩
    have heq_r : ∑ j : Fin 3, (M.mulVec xr j) ^ 2 = ((x ⬝ᵥ G.mulVec x : ℤ) : ℝ) := by
      have h1 : ∑ j : Fin 3, M.mulVec xr j ^ 2 = xr ⬝ᵥ (Mᵀ * M).mulVec xr := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp [dotProduct, sq]
      rw [h1, hMG]
      simp [xr, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    exact_mod_cast (heq_r ▸ hpos_r)
  obtain ⟨P, hP0, hP1, hP2, hPdet⟩ := complete_unit_vec_SL3 v1 (G.mulVec v1) hv1
  let K : Matrix (Fin 3) (Fin 3) ℤ := Pᵀ * G * P
  have hKsym : K.IsSymm := by
    simp [K, Matrix.IsSymm, Matrix.transpose_mul, hGsym.eq, Matrix.mul_assoc]
  have hKdet : K.det = 1 := by
    simp [K, Matrix.det_mul, Matrix.det_transpose, hPdet, hGdet]
  have hK_entry : ∀ i j : Fin 3, K i j = P.col i ⬝ᵥ G.mulVec (P.col j) := by
    intro i j
    simp [K, Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.col, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1; ext a; congr 1; ext b; ring
  have hK00 : K 0 0 = 1 := by rw [hK_entry, hP0, hv1]
  have hK10 : K 1 0 = 0 := by rw [hK_entry, hP0, hP1]
  have hK20 : K 2 0 = 0 := by rw [hK_entry, hP0, hP2]
  have hK01 : K 0 1 = 0 := (hKsym.apply 1 0).trans hK10
  have hK02 : K 0 2 = 0 := (hKsym.apply 2 0).trans hK20
  let A : ℤ := K 1 1
  let B : ℤ := K 1 2
  let C : ℤ := K 2 2
  have hK21 : K 2 1 = B := (hKsym.apply 1 2).trans rfl
  have hAC_det : A * C - B ^ 2 = 1 := by
    have := hKdet
    rw [Matrix.det_fin_three, hK00, hK01, hK02, hK10, hK20, hK21] at this
    dsimp only [A, B, C]
    linarith
  have hPcol_ne : ∀ i : Fin 3, P.col i ≠ 0 := by
    intro i hi
    have : P.det = 0 := Matrix.det_eq_zero_of_column_eq_zero i (fun r => congrFun hi r)
    omega
  have hApos : 0 < A := by rw [show A = K 1 1 from rfl, hK_entry]; exact hGpos _ (hPcol_ne 1)
  have hCpos : 0 < C := by rw [show C = K 2 2 from rfl, hK_entry]; exact hGpos _ (hPcol_ne 2)
  obtain ⟨Q, hQdet, hQeq⟩ := reduce_pos_def_det1_2x2 (A + C).toNat A B C hApos hCpos hAC_det rfl
  let Q3 : Matrix (Fin 3) (Fin 3) ℤ :=
    !![1, 0, 0; 0, Q 0 0, Q 0 1; 0, Q 1 0, Q 1 1]
  let U : Matrix (Fin 3) (Fin 3) ℤ := P * Q3
  have hQ3det : Q3.det = 1 := by
    simp [Q3, Matrix.det_fin_three]
    have := hQdet; rw [Matrix.det_fin_two] at this; linarith
  have hUdet : U.det = 1 := by rw [Matrix.det_mul, hPdet, hQ3det, one_mul]
  have hUGU : Uᵀ * G * U = 1 := by
    have h1 : Uᵀ * G * U = Q3ᵀ * K * Q3 := by
      simp only [U, K, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1]
    have hQ00 : (Qᵀ * !![A, B; B, C] * Q) 0 0 = 1 := by rw [hQeq]; rfl
    have hQ01 : (Qᵀ * !![A, B; B, C] * Q) 0 1 = 0 := by rw [hQeq]; rfl
    have hQ10 : (Qᵀ * !![A, B; B, C] * Q) 1 0 = 0 := by rw [hQeq]; rfl
    have hQ11 : (Qᵀ * !![A, B; B, C] * Q) 1 1 = 1 := by rw [hQeq]; rfl
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hQ00 hQ01 hQ10 hQ11
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q3, Matrix.mul_apply, Fin.sum_univ_three,
        hK00, hK01, hK02, hK10, hK20, hK21] <;>
      dsimp only [A, B, C] at hQ00 hQ01 hQ10 hQ11 ⊢ <;>
      linarith
  have hUGUt : G = (Uᵀ * G)ᵀ * (Uᵀ * G) := by
    have hUinv : U * U.adjugate = 1 := by rw [Matrix.mul_adjugate, hUdet, one_smul]
    have hEq : Uᵀ * G = U.adjugate := by
      calc Uᵀ * G = (Uᵀ * G) * (U * U.adjugate) := by rw [hUinv, Matrix.mul_one]
        _ = ((Uᵀ * G) * U) * U.adjugate := by simp only [Matrix.mul_assoc]
        _ = U.adjugate := by rw [hUGU, Matrix.one_mul]
    have hinv : U * (Uᵀ * G) = 1 := by rw [hEq, hUinv]
    calc G = 1 * G := (Matrix.one_mul G).symm
      _ = (U * (Uᵀ * G))ᵀ * G := by rw [hinv, Matrix.transpose_one]
      _ = (Uᵀ * G)ᵀ * Uᵀ * G := by rw [Matrix.transpose_mul]
      _ = (Uᵀ * G)ᵀ * (Uᵀ * G) := by rw [Matrix.mul_assoc]
  have hU_entry : ∀ i : Fin 3, U.col i ⬝ᵥ G.mulVec (U.col i) = (Uᵀ * G * U) i i := by
    intro i
    simp [Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.col, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1; ext a; congr 1; ext b; ring
  refine ⟨U.col 0, U.col 1, U.col 2, ?_, ?_, ?_, ?_⟩
  · rw [hU_entry, hUGU]; rfl
  · rw [hU_entry, hUGU]; rfl
  · rw [hU_entry, hUGU]; rfl
  · intro w
    have h1 : w ⬝ᵥ G.mulVec w = ((Uᵀ * G).mulVec w) ⬝ᵥ ((Uᵀ * G).mulVec w) := by
      conv_lhs => rw [hUGUt]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [h1]
    have hrow : ∀ i : Fin 3, ((Uᵀ * G).mulVec w) i = U.col i ⬝ᵥ G.mulVec w := by
      intro i
      rw [← Matrix.mulVec_mulVec]
      simp [Matrix.mulVec, dotProduct, Matrix.col, Fin.sum_univ_three]
    conv_lhs => rw [dotProduct, Fin.sum_univ_three, hrow 0, hrow 1, hrow 2]
    ring

end OeisA391613.S2
end

section
open scoped Matrix

namespace OeisA391613.S3

/-! ### Section 3: Legendre's Three-Square Theorem (via Ankeny's t=1 construction) -/

private lemma exists_sq_add_dvd_of_jacobi {m q : ℕ} (hq : q.Prime)
    (hJ : jacobiSym (-(m : ℤ)) q = 1) :
    ∃ b : ℤ, (q : ℤ) ∣ b ^ 2 + (m : ℤ) := by
  have : Fact q.Prime := ⟨hq⟩
  have hsq : IsSquare ((-(m : ℤ) : ℤ) : ZMod q) := ZMod.isSquare_of_jacobiSym_eq_one hJ
  rcases hsq with ⟨r, hr⟩
  refine ⟨(r.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hr ⊢
  rw [ZMod.natCast_zmod_val, sq, ← hr]
  ring

private lemma coprime_of_modEq {a b n : ℕ} (h : a ≡ b [MOD n]) (hb : b.Coprime n) :
    a.Coprime n := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, h, ← Nat.gcd_rec, Nat.gcd_comm]
  exact hb.gcd_eq_one

private lemma coprime_sub_one_self {m : ℕ} (hm : 1 ≤ m) : (m - 1).Coprime m := by
  have h := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (m - 1))
  rwa [show m - 1 + 1 = m by omega] at h

private lemma dvd_add_one_of_modEq_sub_one {q m : ℕ} (hm : 1 ≤ m) (h : q ≡ m - 1 [MOD m]) :
    m ∣ q + 1 := by
  have h1 : q + 1 ≡ m - 1 + 1 [MOD m] := h.add_right 1
  rw [show m - 1 + 1 = m by omega] at h1
  exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h1)

private lemma int_emod_eq_neg_one_of_dvd {a m : ℕ} (h : m ∣ a + 1) :
    (a : ℤ) % (m : ℤ) = (-1 : ℤ) % (m : ℤ) := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  rcases h with ⟨k, hk⟩
  exact Int.emod_eq_zero_of_dvd ⟨(k : ℤ), by omega⟩

private lemma ankeny_params {m : ℕ} (hm0 : 2 ≤ m) (hm4 : m % 4 ≠ 0) (hm8 : m % 8 ≠ 7) :
    ∃ (d : ℕ) (b c k : ℤ), 0 < d ∧ b ^ 2 + (m : ℤ) = c * (d : ℤ) ∧ (d : ℤ) + 1 = k * (m : ℤ) := by
  have hcases : m % 4 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 6 := by omega
  rcases hcases with hm1 | hm2 | hm3 | hm6
  · -- m % 4 = 1 (covers m % 8 = 1 and m % 8 = 5)
    have hcop4m : Nat.Coprime 4 m := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left 2
    let r := (Nat.chineseRemainder hcop4m 1 (m - 1)).1
    have hr4 : r ≡ 1 [MOD 4] := (Nat.chineseRemainder hcop4m 1 (m - 1)).2.1
    have hrm : r ≡ m - 1 [MOD m] := (Nat.chineseRemainder hcop4m 1 (m - 1)).2.2
    have hcop_r4 : r.Coprime 4 := coprime_of_modEq hr4 (by decide)
    have hcop_rm : r.Coprime m := coprime_of_modEq hrm (coprime_sub_one_self (by omega))
    obtain ⟨q, hq2, hqprime, hqmod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq 2 (by omega : 4 * m ≠ 0) (hcop_r4.mul_right hcop_rm)
    have hq4 : q % 4 = 1 := (hqmod.of_mul_right m).trans hr4
    have hqm : q ≡ m - 1 [MOD m] := (hqmod.of_mul_left 4).trans hrm
    have hdvd : m ∣ q + 1 := dvd_add_one_of_modEq_sub_one (by omega) hqm
    have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
    have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
    have hJ : jacobiSym (-(m : ℤ)) q = 1 := by
      rw [show -(m : ℤ) = (-1 : ℤ) * (m : ℤ) by ring, jacobiSym.mul_left,
        jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four hq4, one_mul,
        jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4,
        jacobiSym.mod_left' (int_emod_eq_neg_one_of_dvd hdvd),
        jacobiSym.at_neg_one hmodd, ZMod.χ₄_nat_one_mod_four hm1]
    obtain ⟨b, ⟨c, hc⟩⟩ := exists_sq_add_dvd_of_jacobi hqprime hJ
    rcases hdvd with ⟨k, hk⟩
    exact ⟨q, b, c, (k : ℤ), by omega, by linarith, by rw [mul_comm]; exact_mod_cast hk⟩
  · -- m % 8 = 2: m = 2 * m0, m0 % 4 = 1
    let m0 := m / 2
    have hm_eq : m = 2 * m0 := by omega
    have hm0_mod : m0 % 4 = 1 := by omega
    by_cases hm0_1 : m0 = 1
    · -- m = 2: take d = 1, b = 1, c = 3, k = 1
      have hm2' : m = 2 := by omega
      exact ⟨1, 1, 3, 1, by omega, by omega, by omega⟩
    have hm0_ge2 : 2 ≤ m0 := by omega
    have hcop8m0 : Nat.Coprime 8 m0 := by
      rw [show (8 : ℕ) = 2 ^ 3 from rfl]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left 3
    let r := (Nat.chineseRemainder hcop8m0 1 (m0 - 1)).1
    have hr8 : r ≡ 1 [MOD 8] := (Nat.chineseRemainder hcop8m0 1 (m0 - 1)).2.1
    have hrm0 : r ≡ m0 - 1 [MOD m0] := (Nat.chineseRemainder hcop8m0 1 (m0 - 1)).2.2
    have hcop_r8 : r.Coprime 8 := coprime_of_modEq hr8 (by decide)
    have hcop_rm0 : r.Coprime m0 := coprime_of_modEq hrm0 (coprime_sub_one_self (by omega))
    obtain ⟨q, hq2, hqprime, hqmod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq 2 (by omega : 8 * m0 ≠ 0) (hcop_r8.mul_right hcop_rm0)
    have hq8 : q % 8 = 1 := (hqmod.of_mul_right m0).trans hr8
    have hq2' : q % 2 = 1 := by omega
    have hqm0 : q ≡ m0 - 1 [MOD m0] := (hqmod.of_mul_left 8).trans hrm0
    have hdvd0 : m0 ∣ q + 1 := dvd_add_one_of_modEq_sub_one (by omega) hqm0
    have hqodd : Odd q := Nat.odd_iff.mpr hq2'
    have hm0odd : Odd m0 := Nat.odd_iff.mpr (by omega)
    have hJ : jacobiSym (-(m : ℤ)) q = 1 := by
      have hcast : -(m : ℤ) = (-1 : ℤ) * 2 * (m0 : ℤ) := by omega
      have hchi8 : ZMod.χ₈ q = 1 := by
        rw [ZMod.χ₈_nat_eq_if_mod_eight]
        simp [hq2', hq8]
      rw [hcast, jacobiSym.mul_left, jacobiSym.mul_left,
        jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four (by omega : q % 4 = 1),
        jacobiSym.at_two hqodd, hchi8, one_mul, one_mul,
        jacobiSym.quadratic_reciprocity_one_mod_four' hm0odd (by omega : q % 4 = 1),
        jacobiSym.mod_left' (int_emod_eq_neg_one_of_dvd hdvd0),
        jacobiSym.at_neg_one hm0odd, ZMod.χ₄_nat_one_mod_four hm0_mod]
    obtain ⟨b, ⟨c, hc⟩⟩ := exists_sq_add_dvd_of_jacobi hqprime hJ
    have hdvd : m ∣ q + 1 := by
      have h2 : 2 ∣ q + 1 := by omega
      have hcop2m0 : Nat.Coprime 2 m0 := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      rw [hm_eq]; exact hcop2m0.mul_dvd_of_dvd_of_dvd h2 hdvd0
    rcases hdvd with ⟨k, hk⟩
    exact ⟨q, b, c, (k : ℤ), by omega, by linarith, by rw [mul_comm]; exact_mod_cast hk⟩
  · -- m % 8 = 3: d = 2 * q, q % 4 = 1, 2 * q + 1 ≡ 0 [MOD m]
    have hcop4m : Nat.Coprime 4 m := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left 2
    let inv2 := (m - 1) / 2
    have hinv2 : 2 * inv2 + 1 = m := by omega
    have hcop_inv2 : inv2.Coprime m := by
      rw [← hinv2, Nat.coprime_comm]
      refine coprime_of_modEq ?_ (Nat.coprime_one_left inv2)
      rw [Nat.ModEq, show 2 * inv2 + 1 = 1 + inv2 * 2 by ring, Nat.add_mul_mod_self_left]
    let r := (Nat.chineseRemainder hcop4m 1 inv2).1
    have hr4 : r ≡ 1 [MOD 4] := (Nat.chineseRemainder hcop4m 1 inv2).2.1
    have hrm : r ≡ inv2 [MOD m] := (Nat.chineseRemainder hcop4m 1 inv2).2.2
    have hcop_r4 : r.Coprime 4 := coprime_of_modEq hr4 (by decide)
    have hcop_rm : r.Coprime m := coprime_of_modEq hrm hcop_inv2
    obtain ⟨q, hq2, hqprime, hqmod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq 2 (by omega : 4 * m ≠ 0) (hcop_r4.mul_right hcop_rm)
    have hq4 : q % 4 = 1 := (hqmod.of_mul_right m).trans hr4
    have hqm : q ≡ inv2 [MOD m] := (hqmod.of_mul_left 4).trans hrm
    have hdvd : m ∣ 2 * q + 1 := by
      have h1 : 2 * q + 1 ≡ 2 * inv2 + 1 [MOD m] := (hqm.mul_left 2).add_right 1
      rw [hinv2] at h1
      exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h1)
    have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
    have hm2' : m % 2 = 1 := by omega
    have hmodd : Odd m := Nat.odd_iff.mpr hm2'
    have hJ : jacobiSym (-(m : ℤ)) q = 1 := by
      rw [show -(m : ℤ) = (-1 : ℤ) * (m : ℤ) by ring, jacobiSym.mul_left,
        jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four hq4, one_mul,
        jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4]
      have h2q : jacobiSym (2 * (q : ℤ)) m = -1 := by
        have hqeq : (2 * (q : ℤ)) % (m : ℤ) = (-1 : ℤ) % (m : ℤ) := by
          have := int_emod_eq_neg_one_of_dvd hdvd
          push_cast at this
          exact this
        rw [jacobiSym.mod_left' hqeq, jacobiSym.at_neg_one hmodd,
          ZMod.χ₄_nat_three_mod_four (by omega : m % 4 = 3)]
      have h2m : jacobiSym 2 m = -1 := by
        rw [jacobiSym.at_two hmodd, ZMod.χ₈_nat_eq_if_mod_eight]
        simp [hm2', hm3]
      rw [jacobiSym.mul_left, h2m] at h2q
      linarith
    obtain ⟨b0, hb0⟩ := exists_sq_add_dvd_of_jacobi hqprime hJ
    let b : ℤ := if b0 % 2 = 0 then b0 + (q : ℤ) else b0
    have hbq : (q : ℤ) ∣ b ^ 2 + (m : ℤ) := by
      dsimp only [b]; split_ifs
      · rcases hb0 with ⟨t, ht⟩
        refine ⟨t + 2 * b0 + (q : ℤ), ?_⟩
        linear_combination ht
      · exact hb0
    have hb2 : (2 : ℤ) ∣ b ^ 2 + (m : ℤ) := by
      have hbodd : b % 2 = 1 := by dsimp only [b]; split_ifs <;> omega
      have h1 : (b ^ 2 + (m : ℤ)) % 2 = 0 := by
        have hsq2 : b ^ 2 % 2 = 1 := by
          rw [sq, Int.mul_emod, hbodd]
          norm_num
        omega
      exact Int.dvd_of_emod_eq_zero h1
    have hbd : (2 * (q : ℤ)) ∣ b ^ 2 + (m : ℤ) := by
      have hcop : IsCoprime (2 : ℤ) (q : ℤ) := by
        exact_mod_cast (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ q))
      exact hcop.mul_dvd hb2 hbq
    rcases hbd with ⟨c, hc⟩
    rcases hdvd with ⟨k, hk⟩
    exact ⟨2 * q, b, c, (k : ℤ), by omega, by push_cast; linarith,
      by rw [mul_comm (k : ℤ)]; exact_mod_cast hk⟩
  · -- m % 8 = 6: m = 2 * m0, m0 % 4 = 3, m0 ≥ 3
    let m0 := m / 2
    have hm_eq : m = 2 * m0 := by omega
    have hm0_mod : m0 % 4 = 3 := by omega
    have hm0_ge2 : 2 ≤ m0 := by omega
    have hcop8m0 : Nat.Coprime 8 m0 := by
      rw [show (8 : ℕ) = 2 ^ 3 from rfl]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left 3
    let r := (Nat.chineseRemainder hcop8m0 3 (m0 - 1)).1
    have hr8 : r ≡ 3 [MOD 8] := (Nat.chineseRemainder hcop8m0 3 (m0 - 1)).2.1
    have hrm0 : r ≡ m0 - 1 [MOD m0] := (Nat.chineseRemainder hcop8m0 3 (m0 - 1)).2.2
    have hcop_r8 : r.Coprime 8 := coprime_of_modEq hr8 (by decide)
    have hcop_rm0 : r.Coprime m0 := coprime_of_modEq hrm0 (coprime_sub_one_self (by omega))
    obtain ⟨q, hq2, hqprime, hqmod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq 2 (by omega : 8 * m0 ≠ 0) (hcop_r8.mul_right hcop_rm0)
    have hq8 : q % 8 = 3 := (hqmod.of_mul_right m0).trans hr8
    have hq2' : q % 2 = 1 := by omega
    have hqm0 : q ≡ m0 - 1 [MOD m0] := (hqmod.of_mul_left 8).trans hrm0
    have hdvd0 : m0 ∣ q + 1 := dvd_add_one_of_modEq_sub_one (by omega) hqm0
    have hqodd : Odd q := Nat.odd_iff.mpr hq2'
    have hm0odd : Odd m0 := Nat.odd_iff.mpr (by omega)
    have hJ : jacobiSym (-(m : ℤ)) q = 1 := by
      have hcast : -(m : ℤ) = (-1 : ℤ) * 2 * (m0 : ℤ) := by omega
      have hchi8 : ZMod.χ₈ q = -1 := by
        rw [ZMod.χ₈_nat_eq_if_mod_eight]
        simp [hq2', hq8]
      rw [hcast, jacobiSym.mul_left, jacobiSym.mul_left,
        jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_three_mod_four (by omega : q % 4 = 3),
        jacobiSym.at_two hqodd, hchi8,
        jacobiSym.quadratic_reciprocity_three_mod_four hm0_mod (by omega : q % 4 = 3),
        jacobiSym.mod_left' (int_emod_eq_neg_one_of_dvd hdvd0),
        jacobiSym.at_neg_one hm0odd, ZMod.χ₄_nat_three_mod_four hm0_mod]
      norm_num
    obtain ⟨b, ⟨c, hc⟩⟩ := exists_sq_add_dvd_of_jacobi hqprime hJ
    have hdvd : m ∣ q + 1 := by
      have h2 : 2 ∣ q + 1 := by omega
      have hcop2m0 : Nat.Coprime 2 m0 := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      rw [hm_eq]; exact hcop2m0.mul_dvd_of_dvd_of_dvd h2 hdvd0
    rcases hdvd with ⟨k, hk⟩
    exact ⟨q, b, c, (k : ℤ), by omega, by linarith, by rw [mul_comm]; exact_mod_cast hk⟩

theorem legendre_three_squares
    (hdet1 : ∀ (G : Matrix (Fin 3) (Fin 3) ℤ), G.IsSymm →
      ∀ (M : Matrix (Fin 3) (Fin 3) ℝ), Mᵀ * M = G.map (Int.cast : ℤ → ℝ) → |M.det| = 1 →
        ∃ v1 v2 v3 : Fin 3 → ℤ,
          v1 ⬝ᵥ G.mulVec v1 = 1 ∧ v2 ⬝ᵥ G.mulVec v2 = 1 ∧ v3 ⬝ᵥ G.mulVec v3 = 1 ∧
          ∀ w : Fin 3 → ℤ, w ⬝ᵥ G.mulVec w =
            (v1 ⬝ᵥ G.mulVec w) ^ 2 + (v2 ⬝ᵥ G.mulVec w) ^ 2 + (v3 ⬝ᵥ G.mulVec w) ^ 2)
    {m : ℕ} (hm0 : 1 ≤ m) (hm4 : m % 4 ≠ 0) (hm8 : m % 8 ≠ 7) :
    ∃ a b c : ℕ, m = a ^ 2 + b ^ 2 + c ^ 2 := by
  by_cases hm1 : m = 1
  · exact ⟨1, 0, 0, by omega⟩
  obtain ⟨d, b, c, k, hdpos, hbc, hkm⟩ := ankeny_params (by omega) hm4 hm8
  let G : Matrix (Fin 3) (Fin 3) ℤ :=
    !![k * (d : ℤ), k * b, (d : ℤ);
       k * b, k * c - 1, b;
       (d : ℤ), b, (m : ℤ)]
  have hGsym : G.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hmr_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdr_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hdpos
  have hsm : Real.sqrt (m : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hmr_pos)
  have hsd : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdr_pos)
  have hbc_r : (b : ℝ) ^ 2 + (m : ℝ) = (c : ℝ) * (d : ℝ) := by exact_mod_cast hbc
  have hkm_r : (d : ℝ) + 1 = (k : ℝ) * (m : ℝ) := by exact_mod_cast hkm
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    !![(d : ℝ) / Real.sqrt (m : ℝ), (b : ℝ) / Real.sqrt (m : ℝ), Real.sqrt (m : ℝ);
       Real.sqrt (d : ℝ) / Real.sqrt (m : ℝ), (b : ℝ) / (Real.sqrt (d : ℝ) * Real.sqrt (m : ℝ)), 0;
       0, 1 / Real.sqrt (d : ℝ), 0]
  have hMG : Mᵀ * M = G.map (Int.cast : ℤ → ℝ) := by
    have hsm2 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hmr_pos)
    have hsd2 : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (le_of_lt hdr_pos)
    have hmr_ne : (m : ℝ) ≠ 0 := hmr_pos.ne'
    have hdr_ne : (d : ℝ) ≠ 0 := hdr_pos.ne'
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, G, Matrix.mul_apply, Fin.sum_univ_three]
    · -- (0,0)
      trans ((d : ℝ) ^ 2 + Real.sqrt (d : ℝ) ^ 2) / Real.sqrt (m : ℝ) ^ 2
      · field_simp [hsm]
      · rw [hsd2, hsm2]; field_simp [hmr_ne]; linear_combination hkm_r
    · -- (0,1)
      trans ((d : ℝ) * (b : ℝ) + (b : ℝ)) / Real.sqrt (m : ℝ) ^ 2
      · field_simp [hsm, hsd]
      · rw [hsm2]; field_simp [hmr_ne]; linear_combination (b : ℝ) * hkm_r
    · -- (0,2)
      simp [hsm]
    · -- (1,0)
      trans ((d : ℝ) * (b : ℝ) + (b : ℝ)) / Real.sqrt (m : ℝ) ^ 2
      · field_simp [hsm, hsd]
      · rw [hsm2]; field_simp [hmr_ne]; linear_combination (b : ℝ) * hkm_r
    · -- (1,1)
      trans ((b : ℝ) ^ 2 * Real.sqrt (d : ℝ) ^ 2 + (b : ℝ) ^ 2 + Real.sqrt (m : ℝ) ^ 2) /
          (Real.sqrt (d : ℝ) ^ 2 * Real.sqrt (m : ℝ) ^ 2)
      · field_simp [hsm, hsd]
      · rw [hsd2, hsm2]
        field_simp [hdr_ne, hmr_ne]
        linear_combination ((b : ℝ) ^ 2 + (m : ℝ)) * hkm_r + (k : ℝ) * (m : ℝ) * hbc_r
    · -- (1,2)
      simp [hsm]
    · -- (2,0)
      rw [mul_comm]; simp [hsm]
    · -- (2,1)
      rw [mul_comm]; simp [hsm]
  have hMdet : |M.det| = 1 := by
    have hdet : M.det = 1 := by
      simp only [M, Matrix.det_fin_three, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      field_simp [hsm, hsd]
      ring
    rw [hdet, abs_one]
  obtain ⟨v1, v2, v3, _, _, _, hrep⟩ := hdet1 G hGsym M hMG hMdet
  let e3 : Fin 3 → ℤ := ![0, 0, 1]
  have he3 : e3 ⬝ᵥ G.mulVec e3 = (m : ℤ) := by
    simp [e3, G, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  have hsum := hrep e3
  rw [he3] at hsum
  refine ⟨(v1 ⬝ᵥ G.mulVec e3).natAbs, (v2 ⬝ᵥ G.mulVec e3).natAbs, (v3 ⬝ᵥ G.mulVec e3).natAbs, ?_⟩
  zify
  rw [sq_abs, sq_abs, sq_abs]
  exact hsum

end OeisA391613.S3
end
namespace A306242

private theorem stripFive (k : ℕ) (a b : ℤ) (hk : a.natAbs + b.natAbs = k)
    (hn : a ≠ 0 ∨ b ≠ 0) :
    ∃ (e : ℕ) (c d : ℤ), a = 5 ^ e * c ∧ b = 5 ^ e * d ∧ (c % 5 ≠ 0 ∨ d % 5 ≠ 0) := by
  induction k using Nat.strong_induction_on generalizing a b with
  | h k ih =>
    by_cases hab : 5 ∣ a ∧ 5 ∣ b
    · obtain ⟨⟨c, rfl⟩, ⟨d, rfl⟩⟩ := hab
      simp only [Int.natAbs_mul] at hk
      norm_num at hk
      have hc : c ≠ 0 ∨ d ≠ 0 := by
        rcases hn with h | h
        · exact Or.inl (fun hc => h (by simp [hc]))
        · exact Or.inr (fun hd => h (by simp [hd]))
      have hp : 0 < c.natAbs + d.natAbs := by
        rcases hc with h | h
        · have := Int.natAbs_pos.mpr h
          omega
        · have := Int.natAbs_pos.mpr h
          omega
      obtain ⟨e, s, t, hs, ht, hn⟩ := ih _ (by omega) c d rfl hc
      exact ⟨e + 1, s, t, by rw [hs, pow_succ]; ring, by rw [ht, pow_succ]; ring, hn⟩
    · exact ⟨0, a, b, by simp, by simp, by omega⟩

private theorem rotatePair (a b A B : ℤ) (hA : 5 * A = 3 * a + 4 * b)
    (hB : 5 * B = -4 * a + 3 * b) :
    A ^ 2 + B ^ 2 = a ^ 2 + b ^ 2 ∧ A % 2 = a % 2 ∧ B % 2 = b % 2 ∧
      A % 3 = (-b) % 3 ∧ B % 3 = a % 3 := by
  refine ⟨?_, by omega, by omega, by omega, by omega⟩
  have h : 25 * (A ^ 2 + B ^ 2 - (a ^ 2 + b ^ 2)) = 0 := by
    linear_combination (5 * A + 3 * a + 4 * b) * hA + (5 * B - 4 * a + 3 * b) * hB
  linarith only [h]

private theorem rotatePair' (a b A B : ℤ) (hA : 5 * A = 3 * a - 4 * b)
    (hB : 5 * B = 4 * a + 3 * b) :
    A ^ 2 + B ^ 2 = a ^ 2 + b ^ 2 ∧ A % 2 = a % 2 ∧ B % 2 = b % 2 ∧
      A % 3 = b % 3 ∧ B % 3 = (-a) % 3 := by
  have h := rotatePair a (-b) A (-B) (by omega) (by omega)
  refine ⟨?_, by omega, by omega, by omega, by omega⟩
  simpa using h.1

private theorem unwindFive (e : ℕ) (a b : ℤ) (h : a % 5 ≠ 0 ∨ b % 5 ≠ 0)
    (ha : (5 ^ e * a) % 6 = 3) (hb : (5 ^ e * b) % 6 = 3) :
    ∃ A B : ℤ, A % 6 = 3 ∧ B % 6 = 3 ∧ (A % 5 ≠ 0 ∨ B % 5 ≠ 0) ∧
      A ^ 2 + B ^ 2 = (5 ^ e * a) ^ 2 + (5 ^ e * b) ^ 2 := by
  induction e generalizing a b with
  | zero =>
    simpa using (show ∃ A B : ℤ, A % 6 = 3 ∧ B % 6 = 3 ∧
      (A % 5 ≠ 0 ∨ B % 5 ≠ 0) ∧ A ^ 2 + B ^ 2 = a ^ 2 + b ^ 2 from
        ⟨a, b, by simpa using ha, by simpa using hb, h, rfl⟩)
  | succ e ih =>
    by_cases hplus : (3 * a + 4 * b) % 5 ≠ 0
    · have hrot := rotatePair (5 ^ (e + 1) * a) (5 ^ (e + 1) * b)
          (5 ^ e * (3 * a + 4 * b)) (5 ^ e * (-4 * a + 3 * b))
          (by rw [pow_succ]; ring) (by rw [pow_succ]; ring)
      obtain ⟨A, B, hA, hB, h5, hnorm⟩ :=
        ih (3 * a + 4 * b) (-4 * a + 3 * b) (Or.inl hplus) (by omega) (by omega)
      exact ⟨A, B, hA, hB, h5, hnorm.trans hrot.1⟩
    · have hminus : (3 * a - 4 * b) % 5 ≠ 0 := by omega
      have hrot := rotatePair' (5 ^ (e + 1) * a) (5 ^ (e + 1) * b)
          (5 ^ e * (3 * a - 4 * b)) (5 ^ e * (4 * a + 3 * b))
          (by rw [pow_succ]; ring) (by rw [pow_succ]; ring)
      obtain ⟨A, B, hA, hB, h5, hnorm⟩ :=
        ih (3 * a - 4 * b) (4 * a + 3 * b) (Or.inl hminus) (by omega) (by omega)
      exact ⟨A, B, hA, hB, h5, hnorm.trans hrot.1⟩

private theorem fivePattern : ∀ a b c : ZMod 5,
    a ^ 2 + b ^ 2 + c ^ 2 = 1 ∨ a ^ 2 + b ^ 2 + c ^ 2 = 4 →
    (a ^ 2 + b ^ 2 = 0 ∨ a ^ 2 + c ^ 2 = 0) ∨
      (a ≠ 0 ∧ b = 0 ∧ c = 0) := by decide

private theorem fiveSigns : ∀ a b : ZMod 5, a ^ 2 + b ^ 2 = 0 →
    ((3 * a + 4 * b = 0) ∧ (-4 * a + 3 * b = 0)) ∨
      ((3 * a - 4 * b = 0) ∧ (4 * a + 3 * b = 0)) := by decide

private theorem exchangeParity (a b : ℤ) (ha : a % 2 = 0) (ha3 : a % 3 ≠ 0) (hb : b % 6 = 3)
    (h5 : (a ^ 2 + b ^ 2) % 5 = 0) :
    ∃ U V : ℤ, U % 6 = 0 ∧ V % 2 = 1 ∧ V % 3 ≠ 0 ∧ U ^ 2 + V ^ 2 = a ^ 2 + b ^ 2 := by
  have hf : (↑a : ZMod 5) ^ 2 + (↑b : ZMod 5) ^ 2 = 0 := by
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + b ^ 2) 5).mpr (by omega)
    push_cast at e
    exact e
  rcases fiveSigns _ _ hf with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · have hAd : 5 ∣ 3 * a + 4 * b := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast
      exact hA
    have hBd : 5 ∣ -4 * a + 3 * b := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast
      exact hB
    obtain ⟨A, hA⟩ := hAd
    obtain ⟨B, hB⟩ := hBd
    have hrot := rotatePair a b A B hA.symm hB.symm
    exact ⟨A, B, by omega, by omega, by omega, hrot.1⟩
  · have hAd : 5 ∣ 3 * a - 4 * b := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast
      exact hA
    have hBd : 5 ∣ 4 * a + 3 * b := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast
      exact hB
    obtain ⟨A, hA⟩ := hAd
    obtain ⟨B, hB⟩ := hBd
    have hrot := rotatePair' a b A B hA.symm hB.symm
    exact ⟨A, B, by omega, by omega, by omega, hrot.1⟩

private theorem fiveCase (a b c : ℤ)
    (h : (a ^ 2 + b ^ 2 + c ^ 2) % 5 = 1 ∨ (a ^ 2 + b ^ 2 + c ^ 2) % 5 = 4) :
    ((a ^ 2 + b ^ 2) % 5 = 0 ∨ (a ^ 2 + c ^ 2) % 5 = 0) ∨
      (a % 5 ≠ 0 ∧ b % 5 = 0 ∧ c % 5 = 0) := by
  have hp : (↑a : ZMod 5) ^ 2 + (↑b : ZMod 5) ^ 2 + (↑c : ZMod 5) ^ 2 = 1 ∨
      (↑a : ZMod 5) ^ 2 + (↑b : ZMod 5) ^ 2 + (↑c : ZMod 5) ^ 2 = 4 := by
    rcases h with h | h
    · left
      have e := (ZMod.intCast_eq_intCast_iff (a^2+b^2+c^2) 1 5).mpr (by exact h)
      norm_num at e
      exact e
    · right
      have e := (ZMod.intCast_eq_intCast_iff (a^2+b^2+c^2) 4 5).mpr (by exact h)
      norm_num at e
      exact e
  rcases fivePattern _ _ _ hp with (h | h) | ⟨ha, hb, hc⟩
  · exact Or.inl (Or.inl (by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + b ^ 2) 5).mp (by push_cast; exact h)
      omega))
  · exact Or.inl (Or.inr (by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + c ^ 2) 5).mp (by push_cast; exact h)
      omega))
  · have ha' := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mpr ha
    have hb' := (ZMod.intCast_zmod_eq_zero_iff_dvd b 5).mp hb
    have hc' := (ZMod.intCast_zmod_eq_zero_iff_dvd c 5).mp hc
    exact Or.inr ⟨by omega, by omega, by omega⟩

private theorem repairParity (a b c : ℤ) (ha : a % 2 = 0) (ha3 : a % 3 ≠ 0)
    (hb : b % 6 = 3) (hc : c % 6 = 3)
    (h5 : (a ^ 2 + b ^ 2 + c ^ 2) % 5 = 1 ∨ (a ^ 2 + b ^ 2 + c ^ 2) % 5 = 4) :
    ∃ U V T : ℤ, U % 6 = 0 ∧ V % 6 = 3 ∧ T % 2 = 1 ∧ T % 3 ≠ 0 ∧
      U ^ 2 + V ^ 2 + T ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  suffices h : ∃ B C : ℤ, B % 6 = 3 ∧ C % 6 = 3 ∧ B ^ 2 + C ^ 2 = b ^ 2 + c ^ 2 ∧
      ((a ^ 2 + B ^ 2) % 5 = 0 ∨ (a ^ 2 + C ^ 2) % 5 = 0) by
    obtain ⟨B, C, hB, hC, hBC, h5' | h5'⟩ := h
    · obtain ⟨U, T, hU, hT, ht3, hUT⟩ := exchangeParity a B ha ha3 hB h5'
      exact ⟨U, C, T, hU, hC, hT, ht3, by linarith⟩
    · obtain ⟨U, T, hU, hT, ht3, hUT⟩ := exchangeParity a C ha ha3 hC h5'
      exact ⟨U, B, T, hU, hB, hT, ht3, by linarith⟩
  rcases fiveCase a b c h5 with h | _
  · exact ⟨b, c, hb, hc, rfl, h⟩
  · obtain ⟨e, b', c', hB, hC, hbase⟩ := stripFive _ b c rfl (Or.inl (by omega))
    obtain ⟨B, C, hBr, hCr, h5', hBC⟩ :=
      unwindFive e b' c' hbase (by rwa [← hB]) (by rwa [← hC])
    rw [← hB, ← hC] at hBC
    refine ⟨B, C, hBr, hCr, hBC, ?_⟩
    rcases fiveCase a B C (by rwa [add_assoc, hBC, ← add_assoc]) with h | h
    · exact h
    · omega

end A306242
namespace A306242

open OMA.S_oeis_a306242

private theorem squareModThree (a : ℤ) : a ^ 2 % 3 = if a % 3 = 0 then 0 else 1 := by
  rw [pow_two, Int.mul_emod]
  have hlo : 0 ≤ a % 3 := by omega
  have hhi : a % 3 < 3 := by omega
  interval_cases a % 3 <;> decide

private theorem squareModFour (a : ℤ) : a ^ 2 % 4 = a % 2 := by
  rw [pow_two, Int.mul_emod, ← Int.emod_emod_of_dvd a (show (2 : ℤ) ∣ 4 by decide)]
  have hlo : 0 ≤ a % 4 := by omega
  have hhi : a % 4 < 4 := by omega
  interval_cases a % 4 <;> decide

private theorem squareModEight (a : ℤ) :
    a ^ 2 % 8 = if a % 2 = 1 then 1 else if a % 4 = 0 then 0 else 4 := by
  rw [pow_two, Int.mul_emod, ← Int.emod_emod_of_dvd a (show (2 : ℤ) ∣ 8 by decide),
    ← Int.emod_emod_of_dvd a (show (4 : ℤ) ∣ 8 by decide)]
  have hlo : 0 ≤ a % 8 := by omega
  have hhi : a % 8 < 8 := by omega
  interval_cases a % 8 <;> decide

private theorem evenFirst (x y z : ℤ) (h : (x ^ 2 + y ^ 2 + z ^ 2) % 4 = 2) :
    ∃ a b c : ℤ, a % 2 = 0 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧
      a ^ 2 + b ^ 2 + c ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  have hm : (x ^ 2 % 4 + y ^ 2 % 4 + z ^ 2 % 4) % 4 = 2 := by omega
  simp only [squareModFour] at hm
  have hcase : (x % 2 = 0 ∧ y % 2 = 1 ∧ z % 2 = 1) ∨
      (y % 2 = 0 ∧ x % 2 = 1 ∧ z % 2 = 1) ∨
      (z % 2 = 0 ∧ x % 2 = 1 ∧ y % 2 = 1) := by omega
  rcases hcase with ⟨hx, hy, hz⟩ | ⟨hy, hx, hz⟩ | ⟨hz, hx, hy⟩
  · exact ⟨x, y, z, hx, hy, hz, rfl⟩
  · exact ⟨y, x, z, hy, hx, hz, by ring⟩
  · exact ⟨z, x, y, hz, hx, hy, by ring⟩

private theorem fixResidues (x y z : ℤ) (h4 : (x ^ 2 + y ^ 2 + z ^ 2) % 4 = 2)
    (h3 : (x ^ 2 + y ^ 2 + z ^ 2) % 3 = 1)
    (h5 : (x ^ 2 + y ^ 2 + z ^ 2) % 5 = 1 ∨ (x ^ 2 + y ^ 2 + z ^ 2) % 5 = 4) :
    ∃ u v t : ℤ, u % 6 = 0 ∧ v % 6 = 3 ∧ t % 2 = 1 ∧ t % 3 ≠ 0 ∧
      u ^ 2 + v ^ 2 + t ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  obtain ⟨a, b, c, ha, hb, hc, heq⟩ := evenFirst x y z h4
  have hm : (a ^ 2 % 3 + b ^ 2 % 3 + c ^ 2 % 3) % 3 = 1 := by omega
  simp only [squareModThree] at hm
  by_cases ha3 : a % 3 = 0
  · by_cases hb3 : b % 3 = 0
    · simp [ha3, hb3] at hm
      exact ⟨a, b, c, by omega, by omega, hc, by omega, heq⟩
    · simp [ha3, hb3] at hm
      exact ⟨a, c, b, by omega, by omega, hb, hb3, by linarith⟩
  · have hbc : b % 3 = 0 ∧ c % 3 = 0 := by
      by_cases hb3 : b % 3 = 0 <;> by_cases hc3 : c % 3 = 0 <;>
        simp [ha3, hb3, hc3] at hm ⊢
    obtain ⟨u, v, t, hu, hv, ht, ht3, h⟩ := repairParity a b c ha ha3 (by omega) (by omega) (by rwa [heq])
    exact ⟨u, v, t, hu, hv, ht, ht3, h.trans heq⟩

private theorem sumModEight (n s u v t : ℤ) (hs : s % 12 = 6)
    (hu : u % 6 = 0) (hv : v % 6 = 3) (ht : t % 2 = 1)
    (h : s ^ 2 + u ^ 2 + v ^ 2 + t ^ 2 = 12 * n + 10) :
    (n % 2 = 0 ∧ u % 4 = 2) ∨ (n % 2 = 1 ∧ u % 4 = 0) := by
  have h8 : (s ^ 2 % 8 + u ^ 2 % 8 + v ^ 2 % 8 + t ^ 2 % 8) % 8 = (12 * n + 10) % 8 := by omega
  have hs2 : s % 2 ≠ 1 := by omega
  have hs4 : s % 4 ≠ 0 := by omega
  have hu2 : u % 2 ≠ 1 := by omega
  have hv2 : v % 2 = 1 := by omega
  simp only [squareModEight, hs2, hs4, hu2, hv2, ht, if_true, if_false] at h8
  by_cases h0 : u % 4 = 0 <;> simp only [h0, if_true, if_false] at h8 <;> omega

private theorem signedT (t : ℤ) (ht : t % 2 = 1) (ht3 : t % 3 ≠ 0) :
    ∃ T : ℤ, T % 6 = 5 ∧ T ^ 2 = t ^ 2 := by
  by_cases h : t % 6 = 5
  · exact ⟨t, h, rfl⟩
  · have h2 : (t % 6) % 2 = 1 :=
      (Int.emod_emod_of_dvd t (show (2 : ℤ) ∣ 6 by decide)).trans ht
    have h3 : (t % 6) % 3 ≠ 0 := by
      rwa [Int.emod_emod_of_dvd t (show (3 : ℤ) ∣ 6 by decide)]
    have hres : t % 6 = 1 := by
      have hlo : 0 ≤ t % 6 := by omega
      have hhi : t % 6 < 6 := by omega
      interval_cases t % 6 <;> norm_num at *
    exact ⟨-t, by clear * - hres; omega, by ring⟩

private theorem signedV (s u v t : ℤ) (hs : s % 12 = 6) (hu : u % 6 = 0)
    (hv : v % 6 = 3) (ht : t % 6 = 5) :
    ∃ V : ℤ, V % 6 = 3 ∧ (s + u + V + t) % 4 = 2 ∧ V ^ 2 = v ^ 2 := by
  by_cases h : (s + u + v + t) % 4 = 2
  · exact ⟨v, hv, h, rfl⟩
  · exact ⟨-v, by omega, by omega, by ring⟩

private theorem orient (n s u v t : ℤ) (hs : s % 12 = 6)
    (hu : u % 6 = 0) (hv : v % 6 = 3) (ht : t % 2 = 1) (ht3 : t % 3 ≠ 0)
    (h : s ^ 2 + u ^ 2 + v ^ 2 + t ^ 2 = 12 * n + 10) :
    ∃ U V T : ℤ, U % 6 = 0 ∧ V % 6 = 3 ∧ T % 6 = 5 ∧
      (s + U + V + T) % 4 = 2 ∧ ((s + U + V + T) % 8 = 2 ∨ (s + U) % 4 = 2) ∧
      s ^ 2 + U ^ 2 + V ^ 2 + T ^ 2 = 12 * n + 10 := by
  obtain ⟨T, hT, hT2⟩ := signedT t ht ht3
  obtain ⟨V, hV, hV4, hV2⟩ := signedV s u v T hs hu hv hT
  rcases sumModEight n s u v t hs hu hv ht h with ⟨_, hU4⟩ | ⟨_, hU4⟩
  · by_cases hA : (s + u + V + T) % 8 = 2
    · exact ⟨u, V, T, hu, hV, hT, hV4, Or.inl hA, by rwa [hT2, hV2]⟩
    · refine ⟨-u, V, T, by omega, hV, hT, by omega, Or.inl (by omega), ?_⟩
      rwa [hT2, hV2, neg_sq]
  · exact ⟨u, V, T, hu, hV, hT, hV4, Or.inr (by omega), by rwa [hT2, hV2]⟩

private theorem positiveSum (s a b c : ℤ) (hs : 0 < s)
    (h : 3 * (a ^ 2 + b ^ 2 + c ^ 2) < s ^ 2) : 0 < s + a + b + c := by
  have hbound : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
  by_contra! hbad
  have h1 : 0 ≤ -(a + b + c) - s := by omega
  have h2 : 0 ≤ -(a + b + c) + s := by omega
  nlinarith only [h, hbound, mul_nonneg h1 h2]

private theorem resultParity (x y : ℕ) (A B : ℤ)
    (hx : A = 6 * (x : ℤ) + 1) (hy : B = 6 * (y : ℤ) - 1)
    (hp : A % 4 = 1 ∨ (A + B) % 4 = 2) : Even x ∨ Even y := by
  simp only [Nat.even_iff]
  omega

private theorem fromSquares (n : ℕ) (s u v t : ℤ) (hs0 : 0 < s) (hs : s % 12 = 6)
    (hu : u % 6 = 0) (hv : v % 6 = 3) (ht : t % 6 = 5)
    (hA4 : (s + u + v + t) % 4 = 2)
    (hParity : (s + u + v + t) % 8 = 2 ∨ (s + u) % 4 = 2)
    (hnorm : s ^ 2 + u ^ 2 + v ^ 2 + t ^ 2 = 12 * (n : ℤ) + 10)
    (hnear : 3 * (12 * (n : ℤ) + 10) < 4 * s ^ 2) :
    ∃ x y z w : ℕ, P n x y z w ∧ (Even x ∨ Even y) ∧
      3 * ((x : ℤ) + y + z + w) = s := by
  let A := (s + u + v + t) / 2
  let B := (s + u - v - t) / 2
  let C := (s - u + v - t) / 2
  let D := (s - u - v + t) / 2
  have eA : 2 * A = s + u + v + t := by dsimp [A]; omega
  have eB : 2 * B = s + u - v - t := by dsimp [B]; omega
  have eC : 2 * C = s - u + v - t := by dsimp [C]; omega
  have eD : 2 * D = s - u - v + t := by dsimp [D]; omega
  have hnorm' : 3 * (u ^ 2 + v ^ 2 + t ^ 2) < s ^ 2 := by linarith only [hnorm, hnear]
  have hA0 : 0 < A := by
    have := positiveSum s u v t hs0 hnorm'
    omega
  have hB0 : 0 < B := by
    have := positiveSum s u (-v) (-t) hs0 (by simpa using hnorm')
    omega
  have hC0 : 0 < C := by
    have := positiveSum s (-u) v (-t) hs0 (by simpa using hnorm')
    omega
  have hD0 : 0 < D := by
    have := positiveSum s (-u) (-v) t hs0 (by simpa using hnorm')
    omega
  obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (A - 1) / 6 by omega)
  obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (B + 1) / 6 by omega)
  obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (C - 2) / 6 by omega)
  obtain ⟨w, hw⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (D + 2) / 6 by omega)
  have hA : A = 6 * (x : ℤ) + 1 := by omega
  have hB : B = 6 * (y : ℤ) - 1 := by omega
  have hC : C = 6 * (z : ℤ) + 2 := by omega
  have hD : D = 6 * (w : ℤ) - 2 := by omega
  refine ⟨x, y, z, w, ?_, ?_, by omega⟩
  · have hsq : A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 = 12 * (n : ℤ) + 10 := by
      have h4 : 4 * (A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 - (12 * (n : ℤ) + 10)) = 0 := by
        linear_combination (2 * A + (s + u + v + t)) * eA +
          (2 * B + (s + u - v - t)) * eB + (2 * C + (s - u + v - t)) * eC +
          (2 * D + (s - u - v + t)) * eD + 4 * hnorm
      linarith only [h4]
    rw [hA, hB, hC, hD] at hsq
    have hy' : 1 ≤ 3 * y := by omega
    have hw' : 2 ≤ 3 * w := by omega
    unfold P
    zify [hy', hw']
    linarith only [hsq]
  · apply resultParity x y A B hA hB
    rcases hParity with h | h
    · left
      clear * - eA h
      omega
    · right
      clear * - eA eB h
      omega

private theorem window (n : ℕ) (hn : 2 ^ 17 ≤ n) :
    ∃ i j : ℕ, i < j ∧
      ∀ s : ℕ, (s = i ∨ s = j) →
        s % 12 = 6 ∧ s ^ 2 < 12 * n + 10 ∧ 3 * (12 * n + 10) < 4 * s ^ 2 ∧
        ((12 * n + 10 - s ^ 2) % 5 = 1 ∨ (12 * n + 10 - s ^ 2) % 5 = 4) := by
  let N := 12 * n + 10
  let q := (N - 1).sqrt
  have hq : 1024 ≤ q := Nat.le_sqrt.mpr (by dsimp [N]; omega)
  have hNlo : q * q ≤ N - 1 := Nat.sqrt_le _
  have hNhi : N ≤ (q + 1) * (q + 1) := by
    have := Nat.lt_succ_sqrt (N - 1)
    change N - 1 < (q + 1) * (q + 1) at this
    have : 0 < N := by dsimp [N]; omega
    omega
  let r := if N % 5 = 0 ∨ N % 5 = 2 then 6 else if N % 5 = 3 then 18 else 30
  have hr : r = 6 ∨ r = 18 ∨ r = 30 := by dsimp [r]; split_ifs <;> simp
  let j := q - (q - r) % 60
  let i := j - 60
  have hij : i < j := by dsimp [i, j]; omega
  have hratio : 7 * (q + 1) ≤ 8 * i := by dsimp [i, j]; omega
  refine ⟨i, j, hij, ?_⟩
  intro s hs
  have hslo : i ≤ s := by rcases hs with rfl | rfl <;> omega
  have hshi : s ≤ q := by rcases hs with rfl | rfl <;> dsimp [i, j] <;> omega
  have hres : s % 60 = r := by rcases hs with rfl | rfl <;> dsimp [i, j] <;> omega
  have hsq : s ^ 2 < N := by
    have := Nat.mul_self_le_mul_self hshi
    have hNp : 0 < N := by dsimp [N]; omega
    rw [pow_two]
    omega
  change s % 12 = 6 ∧ s ^ 2 < N ∧ 3 * N < 4 * s ^ 2 ∧
    ((N - s ^ 2) % 5 = 1 ∨ (N - s ^ 2) % 5 = 4)
  refine ⟨by omega, hsq, ?_, ?_⟩
  · have hb := Nat.mul_self_le_mul_self (show 7 * (q + 1) ≤ 8 * s by omega)
    have hp : 0 < (q + 1) * (q + 1) := by positivity
    nlinarith only [hb, hNhi, hp]
  · have hs5 : s % 5 = r % 5 := by omega
    have he : (s ^ 2) % 5 = (r % 5) ^ 2 % 5 := by rw [Nat.pow_mod, hs5]
    dsimp [r] at he
    split_ifs at he <;> norm_num at he <;> omega

private theorem largeOne (n s : ℕ) (hs : s % 12 = 6) (hsq : s ^ 2 < 12 * n + 10)
    (hnear : 3 * (12 * n + 10) < 4 * s ^ 2)
    (h5 : (12 * n + 10 - s ^ 2) % 5 = 1 ∨ (12 * n + 10 - s ^ 2) % 5 = 4) :
    ∃ x y z w : ℕ, P n x y z w ∧ (Even x ∨ Even y) ∧ 3 * ((x : ℤ) + y + z + w) = s := by
  let K := 12 * n + 10 - s ^ 2
  have hk : s ^ 2 + K = 12 * n + 10 := by dsimp [K]; omega
  have hs4 : s ^ 2 % 4 = 0 := by rw [Nat.pow_mod, show s % 4 = 2 by omega]
  have hs3 : s ^ 2 % 3 = 0 := by rw [Nat.pow_mod, show s % 3 = 0 by omega]
  have hk4 : K % 4 = 2 := by omega
  have hk3 : K % 3 = 1 := by omega
  obtain ⟨a, b, c, heq⟩ := OeisA391613.S3.legendre_three_squares
    OeisA391613.S2.det1_orthonormal_basis (m := K) (by omega) (by omega) (by omega)
  have heqZ : (K : ℤ) = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 := by exact_mod_cast heq
  have hk4Z : (K : ℤ) % 4 = 2 := by exact_mod_cast hk4
  have hk3Z : (K : ℤ) % 3 = 1 := by exact_mod_cast hk3
  change K % 5 = 1 ∨ K % 5 = 4 at h5
  have hk5Z : (K : ℤ) % 5 = 1 ∨ (K : ℤ) % 5 = 4 := by exact_mod_cast h5
  obtain ⟨u, v, t, hu, hv, ht, ht3, hsum⟩ := fixResidues a b c
    (by rwa [← heqZ]) (by rwa [← heqZ]) (by rwa [← heqZ])
  have hkn : (s : ℤ) ^ 2 + (K : ℤ) = 12 * (n : ℤ) + 10 := by exact_mod_cast hk
  have hn : (s : ℤ) ^ 2 + u ^ 2 + v ^ 2 + t ^ 2 = 12 * (n : ℤ) + 10 := by
    linarith only [hkn, heqZ, hsum]
  have hsZ : (s : ℤ) % 12 = 6 := by exact_mod_cast hs
  obtain ⟨U, V, T, hU, hV, hT, hA, hP, he⟩ := orient n s u v t hsZ hu hv ht ht3 hn
  exact fromSquares n s U V T (by omega) hsZ hU hV hT hA hP he (by exact_mod_cast hnear)

private theorem large (n : ℕ) (hn : 2 ^ 17 ≤ n) :
    ∃ x y z w x' y' z' w' : ℕ, P n x y z w ∧ P n x' y' z' w' ∧
      (Even x ∨ Even y) ∧ (x, y, z, w) ≠ (x', y', z', w') := by
  obtain ⟨i, j, hij, hwin⟩ := window n hn
  obtain ⟨hi1, hi2, hi3, hi4⟩ := hwin i (Or.inl rfl)
  obtain ⟨hj1, hj2, hj3, hj4⟩ := hwin j (Or.inr rfl)
  obtain ⟨x, y, z, w, hx, hp, hi⟩ := largeOne n i hi1 hi2 hi3 hi4
  obtain ⟨x', y', z', w', hx', _, hj⟩ := largeOne n j hj1 hj2 hj3 hj4
  refine ⟨x, y, z, w, x', y', z', w', hx, hx', hp, ?_⟩
  simp only [ne_eq, Prod.mk.injEq]
  rintro ⟨rfl, rfl, rfl, rfl⟩
  omega

end A306242
namespace A306242

def qx (x : ℕ) := x * (3 * x + 1)
def qy (y : ℕ) := y * (3 * y - 1)
def qz (z : ℕ) := z * (3 * z + 2)
def qw (w : ℕ) := w * (3 * w - 2)

def extend (f : ℕ → ℕ) (allowed : ℕ → Bool) (input : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    let prev := extend f allowed input k
    if allowed k then
      let first := input.1 <<< f k
      let second := input.2 <<< f k
      (prev.1 ||| first, prev.2 ||| second ||| (prev.1 &&& first))
    else prev

def unrestricted (_ : ℕ) : Bool := true
def evenIndex (i : ℕ) : Bool := i % 2 == 0

def masks (bound : ℕ) (xAllowed yAllowed : ℕ → Bool) : ℕ × ℕ :=
  extend qx xAllowed
    (extend qy yAllowed
      (extend qz unrestricted (extend qw unrestricted (1, 0) bound) bound) bound) bound

def parityMask (bound : ℕ) : ℕ :=
  (masks bound evenIndex unrestricted).1 ||| (masks bound unrestricted evenIndex).1

def exceptions : ℕ := (1 <<< 0) ||| (1 <<< 1) ||| (1 <<< 2) ||| (1 <<< 3) ||| (1 <<< 4) |||
  (1 <<< 9) ||| (1 <<< 13)

def rangeMask (cutoff : ℕ) : ℕ := (1 <<< cutoff) - 1

def checkParity (bound cutoff : ℕ) : Bool := (parityMask bound &&& rangeMask cutoff) == rangeMask cutoff

def checkSecond (bound cutoff : ℕ) : Bool :=
  (((masks bound unrestricted unrestricted).2 ||| exceptions) &&& rangeMask cutoff) == rangeMask cutoff


set_option maxRecDepth 4000 in
theorem parityKernel : checkParity 210 (2^17) = true := by
  rfl

set_option maxRecDepth 12000 in
theorem secondKernel : checkSecond 210 (2^17) = true := by
  rfl

end A306242
namespace A306242

open OMA.S_oeis_a306242

private structure Sound {α : Type*} (bits : ℕ × ℕ) (R : ℕ → α → Prop) : Prop where
  one : ∀ n, bits.1.testBit n = true → ∃ t, R n t
  two : ∀ n, bits.2.testBit n = true → ∃ t u, R n t ∧ R n u ∧ t ≠ u

private def Next {α : Type*} (f : ℕ → ℕ) (allowed : ℕ → Bool) (k : ℕ)
    (R : ℕ → α → Prop) (n : ℕ) (p : ℕ × α) : Prop :=
  p.1 < k ∧ allowed p.1 = true ∧ f p.1 ≤ n ∧ R (n - f p.1) p.2

private theorem shiftTrue {b i n : ℕ} (h : (b <<< i).testBit n = true) :
    i ≤ n ∧ b.testBit (n - i) = true := by
  simpa only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] using h

private theorem extendSound {α : Type*} {input : ℕ × ℕ} {R : ℕ → α → Prop}
    (hin : Sound input R) (f : ℕ → ℕ) (allowed : ℕ → Bool) (k : ℕ) :
    Sound (extend f allowed input k) (Next f allowed k R) := by
  induction k with
  | zero =>
    exact ⟨fun n h => by simp [extend] at h, fun n h => by simp [extend] at h⟩
  | succ k ih =>
    have promote {n : ℕ} {p : ℕ × α} (h : Next f allowed k R n p) :
        Next f allowed (k + 1) R n p :=
      ⟨Nat.lt_succ_of_lt h.1, h.2⟩
    by_cases hk : allowed k = true
    · constructor
      · intro n h
        simp only [extend, hk, if_true, Nat.testBit_or, Bool.or_eq_true] at h
        rcases h with h | h
        · obtain ⟨p, hp⟩ := ih.one n h
          exact ⟨p, promote hp⟩
        · obtain ⟨hf, hbit⟩ := shiftTrue h
          obtain ⟨p, hp⟩ := hin.one (n - f k) hbit
          exact ⟨(k, p), Nat.lt_succ_self _, hk, hf, hp⟩
      · intro n h
        simp only [extend, hk, if_true, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true,
          Bool.and_eq_true] at h
        rcases h with (h | h) | ⟨hprev, hnow⟩
        · obtain ⟨p, q, hp, hq, hne⟩ := ih.two n h
          exact ⟨p, q, promote hp, promote hq, hne⟩
        · obtain ⟨hf, hbit⟩ := shiftTrue h
          obtain ⟨p, q, hp, hq, hne⟩ := hin.two (n - f k) hbit
          exact ⟨(k, p), (k, q), ⟨Nat.lt_succ_self _, hk, hf, hp⟩,
            ⟨Nat.lt_succ_self _, hk, hf, hq⟩, fun e => hne (congrArg Prod.snd e)⟩
        · obtain ⟨p, hp⟩ := ih.one n hprev
          obtain ⟨hf, hbit⟩ := shiftTrue hnow
          obtain ⟨q, hq⟩ := hin.one (n - f k) hbit
          exact ⟨p, (k, q), promote hp, ⟨Nat.lt_succ_self _, hk, hf, hq⟩,
            fun e => (Nat.ne_of_lt hp.1) (congrArg Prod.fst e)⟩
    · have hmask : extend f allowed input (k + 1) = extend f allowed input k := by
        simp [extend, hk]
      rw [hmask]
      refine ⟨?_, ?_⟩
      · intro n h
        obtain ⟨p, hp⟩ := ih.one n h
        exact ⟨p, promote hp⟩
      · intro n h
        obtain ⟨p, q, hp, hq, hne⟩ := ih.two n h
        exact ⟨p, q, promote hp, promote hq, hne⟩

private theorem masksSound (bound : ℕ) (xf yf : ℕ → Bool) :
    Sound (masks bound xf yf) (Next qx xf bound (Next qy yf bound
      (Next qz unrestricted bound (Next qw unrestricted bound (fun n (_ : Unit) => n = 0))))) := by
  have hbase : Sound (1, 0) (fun n (_ : Unit) => n = 0) := by
    refine ⟨?_, fun n h => by simp at h⟩
    intro n h
    change (2 ^ 0 : ℕ).testBit n = true at h
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
    exact ⟨(), by omega⟩
  exact extendSound (extendSound (extendSound (extendSound hbase _ _ _) _ _ _) _ _ _) _ _ _

private theorem unpack {n bound x y z w : ℕ} {xf yf : ℕ → Bool} (h :
    Next qx xf bound (Next qy yf bound
      (Next qz unrestricted bound (Next qw unrestricted bound (fun m (_ : Unit) => m = 0))))
      n (x, y, z, w, ())) : P n x y z w ∧ xf x = true ∧ yf y = true := by
  rcases h with ⟨_, hx, hxle, _, hy, hyle, _, _, hzle, _, _, hwle, hw⟩
  change qx x + qy y + qz z + qw w = n ∧ xf x = true ∧ yf y = true
  exact ⟨by dsimp only at hxle hyle hzle hwle hw; omega, hx, hy⟩

private theorem rangeBit {cutoff n : ℕ} (h : n < cutoff) :
    (rangeMask cutoff).testBit n = true := by
  simpa [rangeMask, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one] using h

private theorem smallParity (n : ℕ) (hn : n < 2 ^ 17) :
    ∃ x y z w : ℕ, P n x y z w ∧ (Even x ∨ Even y) := by
  have h := congrArg (fun b : ℕ => b.testBit n) (beq_iff_eq.mp parityKernel)
  simp only [Nat.testBit_and, rangeBit hn, Bool.and_true, parityMask, Nat.testBit_or,
    Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨⟨x, y, z, w, u⟩, hp⟩ := (masksSound 210 evenIndex unrestricted).one n h
    cases u
    obtain ⟨hp, hx, _⟩ := unpack hp
    exact ⟨x, y, z, w, hp, Or.inl (Nat.even_iff.mpr (beq_iff_eq.mp hx))⟩
  · obtain ⟨⟨x, y, z, w, u⟩, hp⟩ := (masksSound 210 unrestricted evenIndex).one n h
    cases u
    obtain ⟨hp, _, hy⟩ := unpack hp
    exact ⟨x, y, z, w, hp, Or.inr (Nat.even_iff.mpr (beq_iff_eq.mp hy))⟩

private theorem smallTwo (n : ℕ) (hn : n < 2 ^ 17)
    (he : n ∉ ({0, 1, 2, 3, 4, 9, 13} : Finset ℕ)) :
    ∃ x y z w x' y' z' w' : ℕ, P n x y z w ∧ P n x' y' z' w' ∧
      (x, y, z, w) ≠ (x', y', z', w') := by
  have h := congrArg (fun b : ℕ => b.testBit n) (beq_iff_eq.mp secondKernel)
  simp only [Nat.testBit_and, rangeBit hn, Bool.and_true, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨⟨x, y, z, w, u⟩, ⟨x', y', z', w', u'⟩, hp, hq, hne⟩ :=
      (masksSound 210 unrestricted unrestricted).two n h
    cases u
    cases u'
    exact ⟨x, y, z, w, x', y', z', w', (unpack hp).1, (unpack hq).1, fun e =>
      hne (by simpa only [Prod.mk.injEq, and_true] using e)⟩
  · exfalso
    apply he
    simp only [exceptions, Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

end A306242
namespace A306242

open OMA.S_oeis_a306242
open Finset

private theorem repFinite (n : ℕ) : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  refine (range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)).finite_toSet.subset ?_
  rintro ⟨x, y, z, w⟩ h
  change x * (3 * x + 1) + y * (3 * y - 1) + z * (3 * z + 2) + w * (3 * w - 2) = n at h
  have hx : x ≤ x * (3 * x + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hy : y ≤ y * (3 * y - 1) := by
    rcases Nat.eq_zero_or_pos y with rfl | h
    · simp
    · exact Nat.le_mul_of_pos_right _ (by omega)
  have hz : z ≤ z * (3 * z + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hw : w ≤ w * (3 * w - 2) := by
    rcases Nat.eq_zero_or_pos w with rfl | h
    · simp
    · exact Nat.le_mul_of_pos_right _ (by omega)
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
  omega

private theorem countOne {n : ℕ} {x y z w : ℕ} (h : P n x y z w) : 0 < a n := by
  unfold a
  exact (Set.ncard_pos (repFinite n)).mpr ⟨(x, y, z, w), h⟩

private theorem countTwo {n : ℕ} (s t : ℕ × ℕ × ℕ × ℕ)
    (hs : P n s.1 s.2.1 s.2.2.1 s.2.2.2) (ht : P n t.1 t.2.1 t.2.2.1 t.2.2.2)
    (hne : s ≠ t) : 2 ≤ a n := by
  rw [a, ← Set.ncard_pair hne]
  refine Set.ncard_le_ncard ?_ (repFinite n)
  intro u hu
  rcases hu with rfl | rfl
  · exact hs
  · exact ht

private theorem parityRep (n : ℕ) : ∃ x y z w : ℕ, P n x y z w ∧ (Even x ∨ Even y) := by
  by_cases hn : n < 2 ^ 17
  · exact smallParity n hn
  · obtain ⟨x, y, z, w, _, _, _, _, hp, _, hpar, _⟩ := large n (by omega)
    exact ⟨x, y, z, w, hp, hpar⟩

private theorem multipleRep (n : ℕ) (he : n ∉ ({0, 1, 2, 3, 4, 9, 13} : Finset ℕ)) :
    2 ≤ a n := by
  by_cases hn : n < 2 ^ 17
  · obtain ⟨x, y, z, w, x', y', z', w', hp, hq, hne⟩ := smallTwo n hn he
    exact countTwo (x, y, z, w) (x', y', z', w') hp hq hne
  · obtain ⟨x, y, z, w, x', y', z', w', hp, hq, _, hne⟩ := large n (by omega)
    exact countTwo (x, y, z, w) (x', y', z', w') hp hq hne

end A306242

open A306242

theorem OMA.solution : type_of% @OMA.S_oeis_a306242.main := by
  constructor
  · intro n
    obtain ⟨x, y, z, w, hp, _⟩ := parityRep n
    refine ⟨countOne hp, ?_⟩
    intro han
    by_contra he
    have := multipleRep n he
    omega
  · intro n
    obtain ⟨x, y, z, w, hp, hpar⟩ := parityRep n
    exact ⟨x, y, z, w, hpar, hp⟩
