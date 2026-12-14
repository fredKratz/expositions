/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @romechenko (upstream commit 04ed409557bbedbdbdc975571c8602edf59f8cad).
Proof from @shubhamphal (PR #186173, commit d8fd71189362a3f455064fb9f5e40fd4d6619317).
Source: https://github.com/shubhamphal/open-math-agents/blob/d8fd71189362a3f455064fb9f5e40fd4d6619317/proofs/mo-254537.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_254537

namespace Mathoverflow254537

open scoped Matrix TensorProduct

/-! ### Section 1: Sesquilinear and Frobenius inner products, unitary matrices, Schur's lemma -/

private abbrev CMat (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ
private abbrev CVec (n : ℕ) := Fin n → ℂ

private def vecIP {n : ℕ} (u v : CVec n) : ℂ :=
  ∑ i : Fin n, star (u i) * v i

private def matIP {m n : ℕ} (X Y : CMat m n) : ℂ :=
  (Xᴴ * Y).trace

private lemma matIP_eq_sum {m n : ℕ} (X Y : CMat m n) :
    matIP X Y = ∑ i : Fin m, ∑ j : Fin n, star (X i j) * Y i j := by
  simp only [matIP, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_comm

private lemma vecIP_add_right {n : ℕ} (u v w : CVec n) :
    vecIP u (v + w) = vecIP u v + vecIP u w := by
  simp only [vecIP, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma vecIP_smul_right {n : ℕ} (c : ℂ) (u v : CVec n) :
    vecIP u (c • v) = c * vecIP u v := by
  simp only [vecIP, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma vecIP_smul_left {n : ℕ} (c : ℂ) (u v : CVec n) :
    vecIP (c • u) v = star c * vecIP u v := by
  simp only [vecIP, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma vecIP_conj_symm {n : ℕ} (u v : CVec n) :
    star (vecIP u v) = vecIP v u := by
  simp only [vecIP, star_sum, star_mul, star_star, mul_comm]

private lemma vecIP_zero_right {n : ℕ} (u : CVec n) : vecIP u 0 = 0 := by
  simp [vecIP]

private lemma vecIP_zero_left {n : ℕ} (v : CVec n) : vecIP 0 v = 0 := by
  simp [vecIP]

private lemma vecIP_mulVec_left {m n : ℕ} (M : CMat m n) (u : CVec m) (v : CVec n) :
    vecIP (Mᴴ *ᵥ u) v = vecIP u (M *ᵥ v) := by
  simp only [vecIP, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul,
    star_star, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma star_mul_self_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj]

private lemma vecIP_self_eq_ofReal {n : ℕ} (u : CVec n) :
    vecIP u u = ((∑ i : Fin n, Complex.normSq (u i) : ℝ) : ℂ) := by
  simp only [vecIP, star_mul_self_eq_normSq, Complex.ofReal_sum]

private lemma vecIP_self_re {n : ℕ} (u : CVec n) :
    (vecIP u u).re = ∑ i : Fin n, Complex.normSq (u i) := by
  rw [vecIP_self_eq_ofReal, Complex.ofReal_re]

private lemma vecIP_self_re_nonneg {n : ℕ} (u : CVec n) : 0 ≤ (vecIP u u).re := by
  rw [vecIP_self_re]
  exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (u i)

private lemma vecIP_self_eq_zero {n : ℕ} {u : CVec n} : vecIP u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hre : ∑ i : Fin n, Complex.normSq (u i) = 0 := by
      rw [← vecIP_self_re, h, Complex.zero_re]
    funext i
    have hi : Complex.normSq (u i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg (u j)).mp hre i
        (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp hi
  · rintro rfl
    exact vecIP_zero_left 0

private lemma vecIP_self_re_pos {n : ℕ} {u : CVec n} (hu : u ≠ 0) : 0 < (vecIP u u).re := by
  rcases lt_or_eq_of_le (vecIP_self_re_nonneg u) with h | h
  · exact h
  · exfalso
    apply hu
    apply vecIP_self_eq_zero.mp
    rw [vecIP_self_eq_ofReal, ← vecIP_self_re, ← h, Complex.ofReal_zero]

private lemma matIP_add_right {m n : ℕ} (X Y Z : CMat m n) :
    matIP X (Y + Z) = matIP X Y + matIP X Z := by
  simp only [matIP, Matrix.mul_add, Matrix.trace_add]

private lemma matIP_add_left {m n : ℕ} (X Y Z : CMat m n) :
    matIP (X + Y) Z = matIP X Z + matIP Y Z := by
  simp only [matIP, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]

private lemma matIP_smul_right {m n : ℕ} (c : ℂ) (X Y : CMat m n) :
    matIP X (c • Y) = c * matIP X Y := by
  simp [matIP, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

private lemma matIP_smul_left {m n : ℕ} (c : ℂ) (X Y : CMat m n) :
    matIP (c • X) Y = star c * matIP X Y := by
  simp [matIP, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

private lemma matIP_zero_right {m n : ℕ} (X : CMat m n) : matIP X 0 = 0 := by
  simp [matIP]

private lemma matIP_zero_left {m n : ℕ} (Y : CMat m n) : matIP 0 Y = 0 := by
  simp [matIP]

private lemma matIP_sub_right {m n : ℕ} (X Y Z : CMat m n) :
    matIP X (Y - Z) = matIP X Y - matIP X Z := by
  simp only [matIP, Matrix.mul_sub, Matrix.trace_sub]

private lemma matIP_conj_symm {m n : ℕ} (X Y : CMat m n) :
    star (matIP X Y) = matIP Y X := by
  simp only [matIP_eq_sum, star_sum, star_mul, star_star, mul_comm]

private lemma matIP_self_eq_ofReal {m n : ℕ} (X : CMat m n) :
    matIP X X = ((∑ i : Fin m, ∑ j : Fin n, Complex.normSq (X i j) : ℝ) : ℂ) := by
  simp only [matIP_eq_sum, star_mul_self_eq_normSq, Complex.ofReal_sum]

private lemma matIP_self_re {m n : ℕ} (X : CMat m n) :
    (matIP X X).re = ∑ i : Fin m, ∑ j : Fin n, Complex.normSq (X i j) := by
  rw [matIP_self_eq_ofReal, Complex.ofReal_re]

private lemma matIP_self_re_nonneg {m n : ℕ} (X : CMat m n) : 0 ≤ (matIP X X).re := by
  rw [matIP_self_re]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (X i j)

private lemma matIP_self_eq_zero {m n : ℕ} {X : CMat m n} : matIP X X = 0 ↔ X = 0 := by
  constructor
  · intro h
    have hre : ∑ i : Fin m, ∑ j : Fin n, Complex.normSq (X i j) = 0 := by
      rw [← matIP_self_re, h, Complex.zero_re]
    ext i j
    have hi : ∑ k : Fin n, Complex.normSq (X i k) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => Complex.normSq_nonneg (X a b)).mp hre i (Finset.mem_univ i)
    have hij : Complex.normSq (X i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => Complex.normSq_nonneg (X i b)).mp hi j
        (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hij
  · rintro rfl
    exact matIP_zero_left 0

private lemma matIP_self_re_pos {m n : ℕ} {X : CMat m n} (hX : X ≠ 0) :
    0 < (matIP X X).re := by
  rcases lt_or_eq_of_le (matIP_self_re_nonneg X) with h | h
  · exact h
  · exfalso
    apply hX
    apply matIP_self_eq_zero.mp
    rw [matIP_self_eq_ofReal, ← matIP_self_re, ← h, Complex.ofReal_zero]

private lemma conjTranspose_mul_self_eq_zero {n : ℕ} {X : CMat n n} :
    Xᴴ * X = 0 ↔ X = 0 := by
  constructor
  · intro h
    apply matIP_self_eq_zero.mp
    simp [matIP, h]
  · rintro rfl
    simp

private lemma unitary_conj_mul {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (U : CMat n n)ᴴ * (U : CMat n n) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2

private lemma unitary_mul_conj {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (U : CMat n n) * (U : CMat n n)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2

private lemma unitary_transpose_mul_map_star {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (U : CMat n n)ᵀ * (U : CMat n n).map star = 1 := by
  have h := congrArg Matrix.transpose (unitary_conj_mul U)
  have hct : ((U : CMat n n)ᴴ)ᵀ = (U : CMat n n).map star := rfl
  rw [Matrix.transpose_mul, hct, Matrix.transpose_one] at h
  exact h

private lemma unitary_map_star_mul_transpose {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (U : CMat n n).map star * (U : CMat n n)ᵀ = 1 := by
  have h := congrArg Matrix.transpose (unitary_mul_conj U)
  have hct : ((U : CMat n n)ᴴ)ᵀ = (U : CMat n n).map star := rfl
  rw [Matrix.transpose_mul, hct, Matrix.transpose_one] at h
  exact h

private lemma conjTranspose_transpose_eq_map_star {m n : ℕ} (M : CMat m n) :
    (Mᵀ)ᴴ = M.map star := by
  ext i j
  rfl

private lemma conjTranspose_map_star_eq_transpose {m n : ℕ} (M : CMat m n) :
    (M.map star)ᴴ = Mᵀ := by
  ext i j
  simp

/-- Action `X |-> U * X * V^T` of a pair of unitary matrices on `m x n` matrices. -/
private def matAct {m n : ℕ} (U : Matrix.unitaryGroup (Fin m) ℂ)
    (V : Matrix.unitaryGroup (Fin n) ℂ) (X : CMat m n) : CMat m n :=
  (U : CMat m m) * X * (V : CMat n n)ᵀ

private lemma matIP_matAct {m n : ℕ} (U : Matrix.unitaryGroup (Fin m) ℂ)
    (V : Matrix.unitaryGroup (Fin n) ℂ) (X Y : CMat m n) :
    matIP (matAct U V X) (matAct U V Y) = matIP X Y := by
  simp only [matIP, matAct, Matrix.conjTranspose_mul, conjTranspose_transpose_eq_map_star]
  have h1 : (V : CMat n n).map star * Xᴴ * (U : CMat m m)ᴴ *
      ((U : CMat m m) * Y * (V : CMat n n)ᵀ) =
      (V : CMat n n).map star * (Xᴴ * Y) * (V : CMat n n)ᵀ := by
    calc (V : CMat n n).map star * Xᴴ * (U : CMat m m)ᴴ *
          ((U : CMat m m) * Y * (V : CMat n n)ᵀ)
        = (V : CMat n n).map star * (Xᴴ * (((U : CMat m m)ᴴ * (U : CMat m m)) * Y)) *
            (V : CMat n n)ᵀ := by simp only [Matrix.mul_assoc]
      _ = (V : CMat n n).map star * (Xᴴ * Y) * (V : CMat n n)ᵀ := by
            rw [unitary_conj_mul U, Matrix.one_mul]
  rw [← Matrix.mul_assoc ((V : CMat n n).map star), h1, Matrix.trace_mul_cycle,
    ← Matrix.mul_assoc, unitary_transpose_mul_map_star V, Matrix.one_mul]

/-- Orthogonal complement in `CVec n` with respect to `vecIP`. -/
private def vecOrth {n : ℕ} (E : Submodule ℂ (CVec n)) : Submodule ℂ (CVec n) where
  carrier := {w | ∀ v ∈ E, vecIP v w = 0}
  zero_mem' := fun v _ => vecIP_zero_right v
  add_mem' := fun ha hb v hv => by rw [vecIP_add_right, ha v hv, hb v hv, add_zero]
  smul_mem' := fun c _ ha v hv => by rw [vecIP_smul_right, ha v hv, mul_zero]

private lemma disjoint_vecOrth {n : ℕ} (E : Submodule ℂ (CVec n)) :
    Disjoint E (vecOrth E) := by
  rw [Submodule.disjoint_def]
  intro v hv hvo
  exact vecIP_self_eq_zero.mp (hvo v hv)

/-- Construct an orthonormal basis of any subspace `E <= CVec n` by induction on `finrank`. -/
private lemma exists_vec_onb {n : ℕ} :
    ∀ (k : ℕ) (E : Submodule ℂ (CVec n)), Module.finrank ℂ E = k →
      ∃ b : Fin k → CVec n, (∀ i, b i ∈ E) ∧
        (∀ i j, vecIP (b i) (b j) = if i = j then 1 else 0) := by
  intro k
  induction k with
  | zero =>
    intro E _
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro E hk
    have hpos : 0 < Module.finrank ℂ E := by omega
    obtain ⟨⟨v, hvE⟩, hvne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    have hv0 : v ≠ 0 := fun h => hvne (Subtype.ext h)
    have hre : 0 < (vecIP v v).re := vecIP_self_re_pos hv0
    let s : ℝ := Real.sqrt (vecIP v v).re
    have hs : 0 < s := Real.sqrt_pos.mpr hre
    let u : CVec n := ((s⁻¹ : ℝ) : ℂ) • v
    have huE : u ∈ E := E.smul_mem _ hvE
    have huu : vecIP u u = 1 := by
      rw [vecIP_smul_left, vecIP_smul_right, Complex.star_def, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, vecIP_self_eq_ofReal, ← vecIP_self_re, ← Complex.ofReal_mul]
      have hss : s⁻¹ * s⁻¹ * (vecIP v v).re = 1 := by
        have hsq : s * s = (vecIP v v).re := Real.mul_self_sqrt (le_of_lt hre)
        field_simp [ne_of_gt hs]
        linarith
      rw [hss, Complex.ofReal_one]
    let φ : E →ₗ[ℂ] ℂ :=
      { toFun := fun x => vecIP u x.1
        map_add' := fun x y => vecIP_add_right u x.1 y.1
        map_smul' := fun c x => by simp [vecIP_smul_right] }
    let E' : Submodule ℂ (CVec n) := (LinearMap.ker φ).map E.subtype
    have hrange : Module.finrank ℂ (LinearMap.range φ) = 1 := by
      have hsurj : LinearMap.range φ = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro c
        refine ⟨c • ⟨u, huE⟩, ?_⟩
        simp [φ, vecIP_smul_right, huu]
      rw [hsurj, finrank_top, Module.finrank_self]
    have hker : Module.finrank ℂ (LinearMap.ker φ) = k := by
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      omega
    have hE' : Module.finrank ℂ E' = k := by
      rw [Submodule.finrank_map_subtype_eq, hker]
    obtain ⟨b', hb'E, hb'o⟩ := ih E' hE'
    refine ⟨Fin.cons u b', ?_, ?_⟩
    · intro i
      refine Fin.cases huE (fun j => ?_) i
      rcases hb'E j with ⟨x, _, hxj⟩
      simp [← hxj]
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp [huu]
        · rcases hb'E j' with ⟨x, hx, hxj⟩
          have hux : vecIP u (b' j') = 0 := by
            rw [← hxj]
            exact hx
          simp [Fin.cons_zero, Fin.cons_succ, hux, Fin.succ_ne_zero, eq_comm]
      · refine Fin.cases ?_ (fun j' => ?_) j
        · rcases hb'E i' with ⟨x, hx, hxi⟩
          have hux : vecIP (b' i') u = 0 := by
            rw [← vecIP_conj_symm, ← hxi]
            have : vecIP u x.1 = 0 := hx
            simp [this]
          simpa [Fin.cons_zero, Fin.cons_succ] using hux
        · simpa [Fin.cons_succ] using hb'o i' j'

private lemma isCompl_vecOrth {n : ℕ} (E : Submodule ℂ (CVec n)) :
    IsCompl E (vecOrth E) := by
  refine ⟨disjoint_vecOrth E, codisjoint_iff.mpr ?_⟩
  rw [eq_top_iff]
  intro w _
  obtain ⟨b, hbE, hbo⟩ := exists_vec_onb (Module.finrank ℂ E) E rfl
  let p : CVec n := ∑ i, vecIP (b i) w • b i
  have hpE : p ∈ E := Submodule.sum_mem E fun i _ => E.smul_mem _ (hbE i)
  have hspan : Submodule.span ℂ (Set.range b) = E := by
    have hle : Submodule.span ℂ (Set.range b) ≤ E := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hbE i
    have hli : LinearIndependent ℂ b := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hi : vecIP (b i) (∑ j, g j • b j) = 0 := by rw [hg, vecIP_zero_right]
      simp only [vecIP, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
      have hi2 : ∑ j, g j * vecIP (b i) (b j) = 0 := by
        rw [← hi]
        simp only [vecIP, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
      simpa [hbo] using hi2
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_eq_card hli, Fintype.card_fin])
  have hwo : w - p ∈ vecOrth E := by
    intro v hv
    rw [← hspan] at hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, rfl⟩
      have h1 : vecIP (b i) (w - p) = vecIP (b i) w - vecIP (b i) p := by
        rw [sub_eq_add_neg, vecIP_add_right]
        have : vecIP (b i) (-p) = -vecIP (b i) p := by
          simpa using vecIP_smul_right (-1 : ℂ) (b i) p
        rw [this, ← sub_eq_add_neg]
      have h2 : vecIP (b i) p = vecIP (b i) w := by
        have hsum : ∀ (s : Finset (Fin (Module.finrank ℂ E))),
            vecIP (b i) (∑ j ∈ s, vecIP (b j) w • b j) =
              ∑ j ∈ s, vecIP (b j) w * vecIP (b i) (b j) := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp [vecIP_zero_right]
          | cons a s has ihs =>
            rw [Finset.sum_cons, Finset.sum_cons, vecIP_add_right, vecIP_smul_right, ihs]
        simpa [p, hbo] using hsum Finset.univ
      rw [h1, h2, sub_self]
    · exact vecIP_zero_left _
    · intro x y _ _ hx hy
      have : vecIP (x + y) (w - p) = vecIP x (w - p) + vecIP y (w - p) := by
        simp only [vecIP, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]
      rw [this, hx, hy, add_zero]
    · intro c x _ hx
      rw [vecIP_smul_left, hx, mul_zero]
  have hw : p + (w - p) = w := add_sub_cancel p w
  rw [← hw]
  exact Submodule.add_mem_sup hpE hwo

/-- Orthogonal complement in `CMat m n` with respect to `matIP`. -/
private def matOrth {m n : ℕ} (S : Submodule ℂ (CMat m n)) : Submodule ℂ (CMat m n) where
  carrier := {Y | ∀ X ∈ S, matIP X Y = 0}
  zero_mem' := fun X _ => matIP_zero_right X
  add_mem' := fun ha hb X hX => by rw [matIP_add_right, ha X hX, hb X hX, add_zero]
  smul_mem' := fun c _ ha X hX => by rw [matIP_smul_right, ha X hX, mul_zero]

private lemma exists_mat_onb {m n : ℕ} :
    ∀ (k : ℕ) (S : Submodule ℂ (CMat m n)), Module.finrank ℂ S = k →
      ∃ B : Fin k → CMat m n, (∀ i, B i ∈ S) ∧
        (∀ i j, matIP (B i) (B j) = if i = j then 1 else 0) := by
  intro k
  induction k with
  | zero =>
    intro S _
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro S hk
    have hpos : 0 < Module.finrank ℂ S := by omega
    obtain ⟨⟨X, hXS⟩, hXne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    have hX0 : X ≠ 0 := fun h => hXne (Subtype.ext h)
    have hre : 0 < (matIP X X).re := matIP_self_re_pos hX0
    let s : ℝ := Real.sqrt (matIP X X).re
    have hs : 0 < s := Real.sqrt_pos.mpr hre
    let A : CMat m n := ((s⁻¹ : ℝ) : ℂ) • X
    have hAS : A ∈ S := S.smul_mem _ hXS
    have hAA : matIP A A = 1 := by
      rw [matIP_smul_left, matIP_smul_right, Complex.star_def, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, matIP_self_eq_ofReal, ← matIP_self_re, ← Complex.ofReal_mul]
      have hss : s⁻¹ * s⁻¹ * (matIP X X).re = 1 := by
        have hsq : s * s = (matIP X X).re := Real.mul_self_sqrt (le_of_lt hre)
        field_simp [ne_of_gt hs]
        linarith
      rw [hss, Complex.ofReal_one]
    let φ : S →ₗ[ℂ] ℂ :=
      { toFun := fun Y => matIP A Y.1
        map_add' := fun Y Z => matIP_add_right A Y.1 Z.1
        map_smul' := fun c Y => by simp [matIP_smul_right] }
    let S' : Submodule ℂ (CMat m n) := (LinearMap.ker φ).map S.subtype
    have hrange : Module.finrank ℂ (LinearMap.range φ) = 1 := by
      have hsurj : LinearMap.range φ = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro c
        refine ⟨c • ⟨A, hAS⟩, ?_⟩
        simp [φ, matIP_smul_right, hAA]
      rw [hsurj, finrank_top, Module.finrank_self]
    have hS' : Module.finrank ℂ S' = k := by
      rw [Submodule.finrank_map_subtype_eq]
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      omega
    obtain ⟨B', hB'S, hB'o⟩ := ih S' hS'
    refine ⟨Fin.cons A B', ?_, ?_⟩
    · intro i
      refine Fin.cases hAS (fun j => ?_) i
      rcases hB'S j with ⟨Y, _, hYj⟩
      simp [← hYj]
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp [hAA]
        · rcases hB'S j' with ⟨Y, hY, hYj⟩
          have hAY : matIP A (B' j') = 0 := by rw [← hYj]; exact hY
          simp [Fin.cons_zero, Fin.cons_succ, hAY, Fin.succ_ne_zero, eq_comm]
      · refine Fin.cases ?_ (fun j' => ?_) j
        · rcases hB'S i' with ⟨Y, hY, hYi⟩
          have hYA : matIP (B' i') A = 0 := by
            rw [← matIP_conj_symm, ← hYi]
            have : matIP A Y.1 = 0 := hY
            simp [this]
          simp [hYA]
        · simpa [Fin.cons_succ] using hB'o i' j'

private lemma matIP_sum_right {m n : ℕ} {ι : Type*} (s : Finset ι) (X : CMat m n)
    (f : ι → CMat m n) :
    matIP X (∑ i ∈ s, f i) = ∑ i ∈ s, matIP X (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matIP_zero_right]
  | insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, matIP_add_right, ih]

private lemma mat_onb_li {m n k : ℕ} {B : Fin k → CMat m n}
    (hbo : ∀ i j, matIP (B i) (B j) = if i = j then 1 else 0) :
    LinearIndependent ℂ B := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hi : matIP (B i) (∑ j, g j • B j) = 0 := by rw [hg, matIP_zero_right]
  rw [matIP_sum_right] at hi
  simp only [matIP_smul_right, hbo, mul_ite, mul_one, mul_zero] at hi
  simpa using hi

private lemma mat_onb_expand {m n k : ℕ} {S : Submodule ℂ (CMat m n)} {B : Fin k → CMat m n}
    (hBS : ∀ i, B i ∈ S) (hbo : ∀ i j, matIP (B i) (B j) = if i = j then 1 else 0)
    (hk : Module.finrank ℂ S = k) {X : CMat m n} (hX : X ∈ S) :
    X = ∑ i : Fin k, matIP (B i) X • B i := by
  have hspan : Submodule.span ℂ (Set.range B) = S := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i, rfl⟩; exact hBS i
    · rw [finrank_span_eq_card (mat_onb_li hbo), Fintype.card_fin, hk]
  rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hX
  rcases hX with ⟨c, rfl⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [matIP_sum_right]
  simp [matIP_smul_right, hbo]

private lemma isCompl_matOrth {m n : ℕ} (S : Submodule ℂ (CMat m n)) :
    IsCompl S (matOrth S) := by
  have hdisj : Disjoint S (matOrth S) := by
    rw [Submodule.disjoint_def]
    intro X hXS hXo
    exact matIP_self_eq_zero.mp (hXo X hXS)
  refine ⟨hdisj, codisjoint_iff.mpr ?_⟩
  rw [eq_top_iff]
  intro Y _
  obtain ⟨B, hBS, hbo⟩ := exists_mat_onb (Module.finrank ℂ S) S rfl
  let P : CMat m n := ∑ i, matIP (B i) Y • B i
  have hPS : P ∈ S := Submodule.sum_mem S fun i _ => S.smul_mem _ (hBS i)
  have hYo : Y - P ∈ matOrth S := by
    intro X hX
    rw [mat_onb_expand hBS hbo rfl hX]
    have hsum : ∀ s : Finset (Fin (Module.finrank ℂ S)),
        matIP (∑ i ∈ s, matIP (B i) X • B i) (Y - P) =
          ∑ i ∈ s, star (matIP (B i) X) * matIP (B i) (Y - P) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp [matIP_zero_left]
      | cons a s has ih =>
        rw [Finset.sum_cons, Finset.sum_cons, matIP_add_left, matIP_smul_left, ih]
    rw [hsum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : matIP (B i) (Y - P) = 0 := by
      rw [matIP_sub_right, matIP_sum_right]
      simp [matIP_smul_right, hbo]
    rw [hi, mul_zero]
  rw [← add_sub_cancel P Y]
  exact Submodule.add_mem_sup hPS hYo

private lemma finrank_add_finrank_matOrth {m n : ℕ} (S : Submodule ℂ (CMat m n)) :
    Module.finrank ℂ S + Module.finrank ℂ (matOrth S) = m * n := by
  rw [Submodule.finrank_add_eq_of_isCompl (isCompl_matOrth S), Module.finrank_matrix,
    Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]

/-- Matrix irreducibility: `n > 0` and no proper nonzero subspace of `CVec n` is preserved. -/
private def IsMatIrred {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ) : Prop :=
  0 < n ∧ ∀ S : Submodule ℂ (CVec n),
    (∀ g : G, ∀ v ∈ S, (ρ g : CMat n n) *ᵥ v ∈ S) → S = ⊥ ∨ S = ⊤

private noncomputable def mapStarHom (n : ℕ) :
    Matrix.unitaryGroup (Fin n) ℂ →* Matrix.unitaryGroup (Fin n) ℂ where
  toFun := Matrix.UnitaryGroup.map_star
  map_one' := by
    ext i j
    simp [Matrix.one_apply]
  map_mul' := fun U V => by
    ext i j
    simp [Matrix.mul_apply]

private lemma isMatIrred_conj {G : Type*} [Group G] {n : ℕ}
    {ρ : G →* Matrix.unitaryGroup (Fin n) ℂ} (hρ : IsMatIrred ρ) :
    IsMatIrred ((mapStarHom n).comp ρ) := by
  refine ⟨hρ.1, fun S hS => ?_⟩
  let S' : Submodule ℂ (CVec n) :=
    { carrier := {v | star v ∈ S}
      zero_mem' := by simp
      add_mem' := fun ha hb => by simpa [star_add] using S.add_mem ha hb
      smul_mem' := fun c v hv => by
        change star (c • v) ∈ S
        have : star (c • v) = star c • star v := by funext i; simp
        rw [this]
        exact S.smul_mem (star c) hv }
  have hS' : ∀ g : G, ∀ v ∈ S', (ρ g : CMat n n) *ᵥ v ∈ S' := by
    intro g v hv
    have heq : star ((ρ g : CMat n n) *ᵥ v) = ((ρ g : CMat n n).map star) *ᵥ star v := by
      funext i
      simp [Matrix.mulVec, dotProduct]
    change star ((ρ g : CMat n n) *ᵥ v) ∈ S
    rw [heq]
    exact hS g (star v) hv
  rcases hρ.2 S' hS' with hbot | htop
  · left
    rw [Submodule.eq_bot_iff]
    intro v hv
    have : star v ∈ S' := by change star (star v) ∈ S; simpa using hv
    rw [hbot, Submodule.mem_bot] at this
    simpa using congrArg star this
  · right
    rw [Submodule.eq_top_iff']
    intro v
    have : star v ∈ S' := by rw [htop]; trivial
    change star (star v) ∈ S at this
    simpa using this

private lemma exists_matrix_eigenvalue {n : ℕ} [NeZero n] (M : CMat n n) :
    ∃ (c : ℂ) (v : CVec n), v ≠ 0 ∧ M *ᵥ v = c • v := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  rw [Module.End.hasEigenvalue_iff] at hc
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv
  exact ⟨c, v, hv0, hv⟩

private lemma exists_matrix_eigenvalue_pos {n : ℕ} (hn : 0 < n) (M : CMat n n) :
    ∃ (c : ℂ) (v : CVec n), v ≠ 0 ∧ M *ᵥ v = c • v :=
  @exists_matrix_eigenvalue n ⟨Nat.ne_of_gt hn⟩ M

/-- Schur's lemma for `IsMatIrred`. -/
private lemma schur_scalar {G : Type*} [Group G] {n : ℕ}
    {ρ : G →* Matrix.unitaryGroup (Fin n) ℂ} (hρ : IsMatIrred ρ) (M : CMat n n)
    (hcomm : ∀ g : G, (ρ g : CMat n n) * M = M * (ρ g : CMat n n)) :
    ∃ c : ℂ, M = c • 1 := by
  obtain ⟨c, v, hv0, hv⟩ := exists_matrix_eigenvalue_pos hρ.1 M
  let E : Submodule ℂ (CVec n) := LinearMap.ker (Matrix.toLin' (M - c • 1))
  have hvE : v ∈ E := by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, hv, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_self]
  have hEne : E ≠ ⊥ := fun h => hv0 ((Submodule.eq_bot_iff E).mp h v hvE)
  have hEinv : ∀ g : G, ∀ w ∈ E, (ρ g : CMat n n) *ᵥ w ∈ E := by
    intro g w hw
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hw ⊢
    have hmw : M *ᵥ w = c • w := sub_eq_zero.mp (by
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hw)
    rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, ← hcomm g, ← Matrix.mulVec_mulVec, hmw,
      Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  have hEtop : E = ⊤ := (hρ.2 E hEinv).resolve_left hEne
  refine ⟨c, sub_eq_zero.mp ?_⟩
  apply Matrix.toLin'.injective
  rw [map_zero]
  apply LinearMap.ext; intro w
  exact show (Matrix.toLin' (M - c • 1)) w = 0 from (show w ∈ E by rw [hEtop]; trivial)

/-! ### Section 2: Commutant dimension bounds for non-scalar unitary matrices -/

private lemma unitary_commutant_bounds {n : ℕ} (hn : 3 ≤ n)
    (T : Matrix.unitaryGroup (Fin n) ℂ) (hns : ∀ c : ℂ, (T : CMat n n) ≠ c • 1) :
    let CT : Submodule ℂ (CMat n n) :=
      { carrier := {X | (T : CMat n n) * X = X * (T : CMat n n)}
        zero_mem' := by simp
        add_mem' := fun {A B} ha hb => by
          change _ * (A + B) = (A + B) * _; rw [mul_add, add_mul, ha, hb]
        smul_mem' := fun c X hX => by
          change _ * (c • X) = (c • X) * _; rw [Matrix.mul_smul, Matrix.smul_mul, hX] }
    3 ≤ Module.finrank ℂ CT ∧ Module.finrank ℂ CT < n ^ 2 - 2 := by
  intro CT
  obtain ⟨c, v0, hv0, hTv0⟩ := exists_matrix_eigenvalue_pos (by omega) (T : CMat n n)
  let E : Submodule ℂ (CVec n) := LinearMap.ker (Matrix.toLin' ((T : CMat n n) - c • 1))
  let F : Submodule ℂ (CVec n) := vecOrth E
  have hEF : IsCompl E F := isCompl_vecOrth E
  have hmemE : ∀ v, v ∈ E ↔ (T : CMat n n) *ᵥ v = c • v := fun v => by
    simp [E, sub_eq_zero]
  have hv0E : v0 ∈ E := (hmemE v0).mpr hTv0
  have hc_norm : star c * c = 1 := by
    have h1 : vecIP ((T : CMat n n) *ᵥ v0) ((T : CMat n n) *ᵥ v0) = vecIP v0 v0 := by
      rw [← vecIP_mulVec_left, Matrix.mulVec_mulVec, unitary_conj_mul T, Matrix.one_mulVec]
    rw [hTv0, vecIP_smul_left, vecIP_smul_right, ← mul_assoc] at h1
    have hpos : vecIP v0 v0 ≠ 0 := vecIP_self_eq_zero.not.mpr hv0
    exact mul_right_cancel₀ hpos (by simpa using h1)
  have hTconjE : ∀ v ∈ E, (T : CMat n n)ᴴ *ᵥ v = star c • v := by
    intro v hv
    have h1 := congrArg ((T : CMat n n)ᴴ *ᵥ ·) ((hmemE v).mp hv)
    rw [Matrix.mulVec_mulVec, unitary_conj_mul T, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    have h2 := congrArg (star c • ·) h1
    rw [smul_smul, hc_norm, one_smul] at h2
    exact h2.symm
  have hTF : ∀ w ∈ F, (T : CMat n n) *ᵥ w ∈ F := by
    intro w hw v hv
    rw [← vecIP_mulVec_left, hTconjE v hv, vecIP_smul_left, star_star, hw v hv, mul_zero]
  let d := Module.finrank ℂ E
  let f := Module.finrank ℂ F
  have hdf : d + f = n := by
    simpa [d, f] using Submodule.finrank_add_eq_of_isCompl hEF
  have hd_pos : 1 ≤ d := by
    have : 0 < d := Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨v0, hv0E⟩, fun h => hv0 (congrArg Subtype.val h)⟩
    omega
  have hf_pos : 1 ≤ f := by
    by_contra hf0
    have hEtop : E = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [Module.finrank_pi, Fintype.card_fin]; omega)
    apply hns c
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro w
    have hw := (hmemE w).mp (by rw [hEtop]; trivial)
    simpa [Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.one_mulVec] using hw
  -- `T - c • 1` restricts to a bijection on `F`
  let S_F : F →ₗ[ℂ] F :=
    { toFun := fun w => ⟨((T : CMat n n) - c • 1) *ᵥ w.1, by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        exact F.sub_mem (hTF w.1 w.2) (F.smul_mem c w.2)⟩
      map_add' := fun w1 w2 => Subtype.ext (Matrix.mulVec_add _ w1.1 w2.1)
      map_smul' := fun a w => Subtype.ext (Matrix.mulVec_smul _ a w.1) }
  have hSF_inj : Function.Injective S_F := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    have hwE : w.1 ∈ E := congrArg Subtype.val hw
    have hw0 : w.1 = 0 := Submodule.disjoint_def.mp hEF.disjoint w.1 hwE w.2
    exact Subtype.ext hw0
  have hSF_surj : Function.Surjective S_F := LinearMap.injective_iff_surjective.mp hSF_inj
  -- Every `X ∈ CT` preserves both `E` and `F`
  have hXE : ∀ X ∈ CT, ∀ v ∈ E, X *ᵥ v ∈ E := by
    intro X hX v hv
    rw [hmemE, Matrix.mulVec_mulVec, hX, ← Matrix.mulVec_mulVec, (hmemE v).mp hv,
      Matrix.mulVec_smul]
  have hXF : ∀ X ∈ CT, ∀ w ∈ F, X *ᵥ w ∈ F := by
    intro X hX w hw v hv
    obtain ⟨u, hu⟩ := hSF_surj ⟨w, hw⟩
    have huw : w = ((T : CMat n n) - c • 1) *ᵥ u.1 := (congrArg Subtype.val hu).symm
    have hcomm : X * ((T : CMat n n) - c • 1) = ((T : CMat n n) - c • 1) * X := by
      rw [mul_sub, sub_mul, hX, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
    rw [huw, Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, ← vecIP_mulVec_left,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.sub_mulVec, hTconjE v hv, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self,
      vecIP_zero_left]
  -- Upper bound via restriction `CT → End(E) × End(F)`
  let res : CT →ₗ[ℂ] Module.End ℂ E × Module.End ℂ F :=
    { toFun := fun X =>
        ({ toFun := fun v => ⟨X.1 *ᵥ v.1, hXE X.1 X.2 v.1 v.2⟩
           map_add' := fun a b => Subtype.ext (Matrix.mulVec_add _ a.1 b.1)
           map_smul' := fun r a => Subtype.ext (Matrix.mulVec_smul _ r a.1) },
         { toFun := fun w => ⟨X.1 *ᵥ w.1, hXF X.1 X.2 w.1 w.2⟩
           map_add' := fun a b => Subtype.ext (Matrix.mulVec_add _ a.1 b.1)
           map_smul' := fun r a => Subtype.ext (Matrix.mulVec_smul _ r a.1) })
      map_add' := fun X Y => by
        apply Prod.ext <;> ext u <;> simp [Matrix.add_mulVec]
      map_smul' := fun r X => by
        apply Prod.ext <;> ext u <;> simp [Matrix.smul_mulVec] }
  have hres_inj : Function.Injective res := by
    refine (injective_iff_map_eq_zero res).mpr ?_
    intro X hX
    apply Subtype.ext
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro u
    have htop : u ∈ E ⊔ F := by rw [hEF.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp htop with ⟨v, hv, w, hw, rfl⟩
    have hv0' : X.1 *ᵥ v = 0 :=
      congrArg Subtype.val (LinearMap.congr_fun (congrArg Prod.fst hX) ⟨v, hv⟩)
    have hw0' : X.1 *ᵥ w = 0 :=
      congrArg Subtype.val (LinearMap.congr_fun (congrArg Prod.snd hX) ⟨w, hw⟩)
    simp [Matrix.toLin'_apply, Matrix.mulVec_add, hv0', hw0']
  have hupper : Module.finrank ℂ CT < n ^ 2 - 2 := by
    have h1 : Module.finrank ℂ CT ≤ d ^ 2 + f ^ 2 := by
      calc Module.finrank ℂ CT
          ≤ Module.finrank ℂ (Module.End ℂ E × Module.End ℂ F) :=
            LinearMap.finrank_le_finrank_of_injective hres_inj
        _ = d * d + f * f := by
            rw [Module.finrank_prod, Module.finrank_linearMap, Module.finrank_linearMap]
        _ = d ^ 2 + f ^ 2 := by ring
    have h2 : d ^ 2 + f ^ 2 + 2 < n ^ 2 := by
      have hsq : n ^ 2 = d ^ 2 + f ^ 2 + 2 * (d * f) := by rw [← hdf]; ring
      have hdf_ge : 2 ≤ d * f := by nlinarith
      nlinarith
    omega
  -- Lower bound `3 ≤ finrank CT`
  have hlower : 3 ≤ Module.finrank ℂ CT := by
    -- Orthogonal projection onto `E` commutes with `T`; in fact every `L ∈ End(E)` extended by 0
    -- on `F` lies in `CT`, and if `d = 1` then `f ≥ 2` admits an eigenvector of `T|_F` giving
    -- three linearly independent elements `P_E`, `P_u`, `1` (or `T`).
    let projEF := E.subtype.comp (E.projectionOnto F hEF)
    have hprojE : ∀ v ∈ E, projEF v = v := fun v hv => by
      simp [projEF, Submodule.projectionOnto_apply_of_mem_left hEF hv]
    have hprojF : ∀ w ∈ F, projEF w = 0 := fun w hw => by
      simp [projEF, Submodule.projectionOnto_apply_of_mem_right hEF hw]
    by_cases hd2 : 2 ≤ d
    · -- Embed `End(E)` into `CT` (dimension `d^2 ≥ 4 ≥ 3`)
      let emb : Module.End ℂ E →ₗ[ℂ] CT :=
        { toFun := fun L =>
            ⟨LinearMap.toMatrix'
                (E.subtype.comp (L.comp (E.projectionOnto F hEF))), by
              change (T : CMat n n) * _ = _ * (T : CMat n n)
              apply Matrix.toLin'.injective
              apply LinearMap.ext; intro u
              have htop : u ∈ E ⊔ F := by rw [hEF.sup_eq_top]; trivial
              rcases Submodule.mem_sup.mp htop with ⟨v, hv, w, hw, rfl⟩
              simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix',
                map_add, Matrix.toLin'_apply]
              have hLv : (L ⟨v, hv⟩).1 ∈ E := (L ⟨v, hv⟩).2
              simp only [Submodule.projectionOnto_apply_of_mem_left hEF hv,
                Submodule.projectionOnto_apply_of_mem_right hEF hw,
                Submodule.projectionOnto_apply_of_mem_right hEF (hTF w hw),
                (hmemE v).mp hv, (hmemE _).mp hLv, map_smul, map_zero,
                Submodule.coe_subtype, Matrix.mulVec_zero, add_zero]⟩
          map_add' := fun L1 L2 => Subtype.ext (by
            apply Matrix.toLin'.injective
            apply LinearMap.ext; intro u; simp)
          map_smul' := fun r L => Subtype.ext (by
            apply Matrix.toLin'.injective
            apply LinearMap.ext; intro u; simp) }
      have hemb_inj : Function.Injective emb := by
        intro L1 L2 h
        apply LinearMap.ext; rintro ⟨v, hv⟩; apply Subtype.ext
        have hv' := LinearMap.congr_fun
          (congrArg Matrix.toLin' (congrArg Subtype.val h)) v
        simpa [emb, Submodule.projectionOnto_apply_of_mem_left hEF hv] using hv'
      have hle : d * d ≤ Module.finrank ℂ CT := by
        simpa [Module.finrank_linearMap] using LinearMap.finrank_le_finrank_of_injective hemb_inj
      nlinarith
    · -- `d = 1`, so `f = n - 1 ≥ 2`. Pick an eigenvalue `c2` of `T|_F`.
      let TF : Module.End ℂ F :=
        { toFun := fun w => ⟨(T : CMat n n) *ᵥ w.1, hTF w.1 w.2⟩
          map_add' := fun a b => Subtype.ext (Matrix.mulVec_add _ a.1 b.1)
          map_smul' := fun r a => Subtype.ext (Matrix.mulVec_smul _ r a.1) }
      have hf2 : 2 ≤ f := by omega
      obtain ⟨c2, hc2⟩ := @Module.End.exists_eigenvalue ℂ F _ _ _ _ _
        (Module.nontrivial_of_finrank_pos (by omega : 0 < f)) TF
      rw [Module.End.hasEigenvalue_iff] at hc2
      obtain ⟨⟨w0, hw0F⟩, hw0eig, hw0ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc2
      have hw0 : w0 ≠ 0 := fun h => hw0ne (Subtype.ext h)
      have hTw0 : (T : CMat n n) *ᵥ w0 = c2 • w0 :=
        congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw0eig)
      have hc2_ne : c2 ≠ c := by
        intro heq
        rw [heq] at hTw0
        exact hw0 (Submodule.disjoint_def.mp hEF.disjoint w0 ((hmemE w0).mpr hTw0) hw0F)
      let E2 : Submodule ℂ (CVec n) := Submodule.span ℂ {w0}
      let R : Submodule ℂ (CVec n) := vecOrth (E ⊔ E2)
      have hER : IsCompl (E ⊔ E2) R := isCompl_vecOrth (E ⊔ E2)
      have hc2_norm : star c2 * c2 = 1 := by
        have h1 : vecIP ((T : CMat n n) *ᵥ w0) ((T : CMat n n) *ᵥ w0) = vecIP w0 w0 := by
          rw [← vecIP_mulVec_left, Matrix.mulVec_mulVec, unitary_conj_mul T, Matrix.one_mulVec]
        rw [hTw0, vecIP_smul_left, vecIP_smul_right, ← mul_assoc] at h1
        exact mul_right_cancel₀ (vecIP_self_eq_zero.not.mpr hw0) (by simpa using h1)
      have hTconj_w0 : (T : CMat n n)ᴴ *ᵥ w0 = star c2 • w0 := by
        have h1 := congrArg ((T : CMat n n)ᴴ *ᵥ ·) hTw0
        rw [Matrix.mulVec_mulVec, unitary_conj_mul T, Matrix.one_mulVec,
          Matrix.mulVec_smul] at h1
        have h2 := congrArg (star c2 • ·) h1
        rw [smul_smul, hc2_norm, one_smul] at h2
        exact h2.symm
      have hTR : ∀ r ∈ R, (T : CMat n n) *ᵥ r ∈ R := by
        intro r hr u hu
        rcases Submodule.mem_sup.mp hu with ⟨v, hv, y, hy, rfl⟩
        rcases Submodule.mem_span_singleton.mp hy with ⟨a, rfl⟩
        have hadd : vecIP (v + a • w0) ((T : CMat n n) *ᵥ r) =
            vecIP v ((T : CMat n n) *ᵥ r) + vecIP (a • w0) ((T : CMat n n) *ᵥ r) := by
          simp only [vecIP, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]
        rw [hadd, ← vecIP_mulVec_left, ← vecIP_mulVec_left, hTconjE v hv, vecIP_smul_left,
          star_star, hr v (Submodule.mem_sup_left hv), mul_zero, zero_add,
          Matrix.mulVec_smul, hTconj_w0, vecIP_smul_left, vecIP_smul_left, star_star,
          hr w0 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w0)),
          mul_zero, mul_zero]
      have hRne : ∃ r0 ∈ R, r0 ≠ 0 := by
        have hfinEE2 : Module.finrank ℂ ↥(E ⊔ E2) ≤ 2 := by
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq E E2
          have h2 : Module.finrank ℂ E2 = 1 := finrank_span_singleton (K := ℂ) hw0
          omega
        have hfinR : 0 < Module.finrank ℂ R := by
          have h1 := Submodule.finrank_add_eq_of_isCompl hER
          rw [Module.finrank_pi, Fintype.card_fin] at h1
          omega
        obtain ⟨⟨r0, hr0⟩, hne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hfinR
        exact ⟨r0, hr0, fun h => hne (Subtype.ext h)⟩
      rcases hRne with ⟨r0, hr0R, hr0⟩
      -- Three matrices in `CT`: `P1` (proj onto `E`), `P2` (proj onto `E2`), `1`
      let P1 : CMat n n := LinearMap.toMatrix' projEF
      have hP1 : P1 ∈ CT := by
        change (T : CMat n n) * P1 = P1 * (T : CMat n n)
        apply Matrix.toLin'.injective
        apply LinearMap.ext; intro u
        rcases Submodule.mem_sup.mp (show u ∈ E ⊔ F by rw [hEF.sup_eq_top]; trivial) with
          ⟨v, hv, w, hw, rfl⟩
        simp only [P1, Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix', map_add,
          Matrix.toLin'_apply, hprojE v hv, hprojF w hw, Matrix.mulVec_zero, add_zero,
          (hmemE v).mp hv, map_smul, hprojF _ (hTF w hw)]
      let E2c := vecOrth E2
      have hE2c : IsCompl E2 E2c := isCompl_vecOrth E2
      have hTE2c : ∀ u ∈ E2c, (T : CMat n n) *ᵥ u ∈ E2c := by
        intro u hu y hy
        rcases Submodule.mem_span_singleton.mp hy with ⟨a, rfl⟩
        rw [vecIP_smul_left, ← vecIP_mulVec_left, hTconj_w0, vecIP_smul_left, star_star,
          hu w0 (Submodule.mem_span_singleton_self w0), mul_zero, mul_zero]
      let proj2 := E2.subtype.comp (E2.projectionOnto E2c hE2c)
      let P2 : CMat n n := LinearMap.toMatrix' proj2
      have hP2 : P2 ∈ CT := by
        change (T : CMat n n) * P2 = P2 * (T : CMat n n)
        apply Matrix.toLin'.injective
        apply LinearMap.ext; intro u
        rcases Submodule.mem_sup.mp (show u ∈ E2 ⊔ E2c by rw [hE2c.sup_eq_top]; trivial) with
          ⟨y, hy, z, hz, rfl⟩
        rcases Submodule.mem_span_singleton.mp hy with ⟨a, rfl⟩
        have hay : a • w0 ∈ E2 := Submodule.mem_span_singleton.mpr ⟨a, rfl⟩
        have hTy : (T : CMat n n) *ᵥ (a • w0) = c2 • (a • w0) := by
          rw [Matrix.mulVec_smul, hTw0, smul_comm]
        have hw0E2 : w0 ∈ E2 := Submodule.mem_span_singleton_self w0
        have h2w0 : proj2 w0 = w0 := by
          simp [proj2, Submodule.projectionOnto_apply_of_mem_left hE2c hw0E2]
        have h2z : proj2 z = 0 := by
          simp [proj2, Submodule.projectionOnto_apply_of_mem_right hE2c hz]
        have h2Tz : proj2 ((T : CMat n n) *ᵥ z) = 0 := by
          simp [proj2, Submodule.projectionOnto_apply_of_mem_right hE2c (hTE2c z hz)]
        simp only [P2, Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix',
          map_add, map_smul, Matrix.toLin'_apply, h2w0, h2z, Matrix.mulVec_zero, add_zero,
          hTw0, h2Tz]
      have h1CT : (1 : CMat n n) ∈ CT := by change (T : CMat n n) * 1 = 1 * _; simp
      have hv0E2c : v0 ∈ E2c := by
        intro y hy
        rcases Submodule.mem_span_singleton.mp hy with ⟨a, rfl⟩
        rw [vecIP_smul_left, ← vecIP_conj_symm, hw0F v0 hv0E, star_zero, mul_zero]
      have hr0F : r0 ∈ F := fun v hv => hr0R v (Submodule.mem_sup_left hv)
      have hr0E2c : r0 ∈ E2c := fun y hy => hr0R y (Submodule.mem_sup_right hy)
      let triple : Fin 3 → CT := ![⟨P1, hP1⟩, ⟨P2, hP2⟩, ⟨1, h1CT⟩]
      have hli : LinearIndependent ℂ triple := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hmat : g 0 • P1 + g 1 • P2 + g 2 • (1 : CMat n n) = 0 := by
          have := congrArg Subtype.val hg
          simpa [Fin.sum_univ_three, triple, add_assoc] using this
        have happ : ∀ u, g 0 • (P1 *ᵥ u) + g 1 • (P2 *ᵥ u) + g 2 • u = 0 := fun u => by
          simpa [Matrix.add_mulVec, Matrix.smul_mulVec] using congrArg (· *ᵥ u) hmat
        have hP1v0 : P1 *ᵥ v0 = v0 := by
          simpa [P1, Matrix.toLin'_apply] using hprojE v0 hv0E
        have hP2v0 : P2 *ᵥ v0 = 0 := by
          simp [P2, proj2, ← Matrix.toLin'_apply,
            Submodule.projectionOnto_apply_of_mem_right hE2c hv0E2c]
        have hP1w0 : P1 *ᵥ w0 = 0 := by
          simpa [P1, Matrix.toLin'_apply] using hprojF w0 hw0F
        have hP2w0 : P2 *ᵥ w0 = w0 := by
          have hw0E2 : w0 ∈ E2 := Submodule.mem_span_singleton_self w0
          simp [P2, proj2, ← Matrix.toLin'_apply,
            Submodule.projectionOnto_apply_of_mem_left hE2c hw0E2]
        have hP1r0 : P1 *ᵥ r0 = 0 := by
          simpa [P1, Matrix.toLin'_apply] using hprojF r0 hr0F
        have hP2r0 : P2 *ᵥ r0 = 0 := by
          simp [P2, proj2, ← Matrix.toLin'_apply,
            Submodule.projectionOnto_apply_of_mem_right hE2c hr0E2c]
        have hg2 : g 2 = 0 := by
          have := happ r0
          rw [hP1r0, hP2r0, smul_zero, smul_zero, zero_add, zero_add] at this
          exact (smul_eq_zero.mp this).resolve_right hr0
        have hg0 : g 0 = 0 := by
          have := happ v0
          rw [hP1v0, hP2v0, hg2, smul_zero, add_zero, zero_smul, add_zero] at this
          exact (smul_eq_zero.mp this).resolve_right hv0
        have hg1 : g 1 = 0 := by
          have := happ w0
          rw [hP1w0, hP2w0, hg2, smul_zero, zero_add, zero_smul, add_zero] at this
          exact (smul_eq_zero.mp this).resolve_right hw0
        intro i
        fin_cases i
        · exact hg0
        · exact hg1
        · exact hg2
      simpa using hli.fintype_card_le_finrank
  exact ⟨hlower, hupper⟩

/-! ### Section 3: Star-subalgebras of `M_n(C)` acting faithfully on a 2D matrix subspace -/

private lemma exists_quadratic_root (a b c : ℂ) (ha : a ≠ 0) :
    ∃ z : ℂ, a * z ^ 2 + b * z + c = 0 := by
  let p : Polynomial ℂ :=
    Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have hdeg : 0 < p.degree := by
    have h1 : (Polynomial.C b * Polynomial.X + Polynomial.C c).degree <
        (Polynomial.C a * Polynomial.X ^ 2).degree := by
      rw [Polynomial.degree_C_mul_X_pow 2 ha]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le b) (by norm_num)
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
    rw [show p = Polynomial.C a * Polynomial.X ^ 2 +
        (Polynomial.C b * Polynomial.X + Polynomial.C c) by ring,
      Polynomial.degree_add_eq_left_of_degree_lt h1, Polynomial.degree_C_mul_X_pow 2 ha]
    norm_num
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p (ne_of_gt hdeg)
  refine ⟨z, ?_⟩
  simpa [p, Polynomial.IsRoot] using hz

private lemma end2_cayley_hamilton {M : CMat 2 2}
    (htr : M 0 0 + M 1 1 = 0) (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0) :
    M * M = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination M 0 0 * htr - hdet
  · linear_combination M 0 1 * htr
  · linear_combination M 1 0 * htr
  · linear_combination M 1 1 * htr - hdet

private lemma nilpotent_star_four_li {n : ℕ} (hn : 0 < n) {Y : CMat n n}
    (hY0 : Y ≠ 0) (hY2 : Y * Y = 0) :
    LinearIndependent ℂ (![1, Y, Yᴴ, Yᴴ * Y - Y * Yᴴ] : Fin 4 → CMat n n) := by
  have hYstar2 : Yᴴ * Yᴴ = 0 := by
    rw [← Matrix.conjTranspose_mul, hY2, Matrix.conjTranspose_zero]
  have hYYH_ne : Yᴴ * Y ≠ 0 := conjTranspose_mul_self_eq_zero.not.mpr hY0
  have hYYH2_ne : (Yᴴ * Y) * (Yᴴ * Y) ≠ 0 := by
    intro h
    apply hYYH_ne
    apply conjTranspose_mul_self_eq_zero.mp
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h
  have hYYY_ne : Y * Yᴴ * Y ≠ 0 := by
    intro h
    apply hYYH2_ne
    have h1 : (Y * Yᴴ * Y)ᴴ * (Y * Yᴴ * Y) = 0 := by rw [h, mul_zero]
    have h2 : Yᴴ * (Y * Yᴴ * Y) = (Yᴴ * Y) * (Yᴴ * Y) := by simp only [Matrix.mul_assoc]
    have h3 : (Yᴴ * Y) * (Yᴴ * Y) = 0 := by rw [← h2, h, mul_zero]
    exact h3
  have hYHY_ne : Yᴴ * Y * Yᴴ ≠ 0 := by
    intro h
    apply hYYY_ne
    have := congrArg Matrix.conjTranspose h
    simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using this
  have htrY : Y.trace = 0 := by
    -- A matrix with `Y^2 = 0` has trace 0: `range Y ≤ ker Y`, pick complementary basis or check
    -- `charpoly` / eigenvalues; directly, for every `v`, `Y` is nilpotent on `CVec n`.
    let K : Submodule ℂ (CVec n) := LinearMap.ker (Matrix.toLin' Y)
    let Kc : Submodule ℂ (CVec n) := vecOrth K
    let dK := Module.finrank ℂ K
    let dKc := Module.finrank ℂ Kc
    have hdsum : dK + dKc = n := by
      simpa [Module.finrank_fin_fun] using
        Submodule.finrank_add_eq_of_isCompl (isCompl_vecOrth K)
    obtain ⟨bK, hbK, hbKo⟩ := exists_vec_onb dK K rfl
    obtain ⟨bKc, hbKc, hbKco⟩ := exists_vec_onb dKc Kc rfl
    let eqv : Fin n ≃ Fin dK ⊕ Fin dKc := (finCongr hdsum.symm).trans finSumFinEquiv.symm
    let b : Fin n → CVec n := fun j => Sum.elim bK bKc (eqv j)
    have hbo : ∀ i j : Fin n, vecIP (b i) (b j) = if i = j then 1 else 0 := fun i j => by
      have heq : (i = j) ↔ (eqv i = eqv j) := eqv.injective.eq_iff.symm
      rw [if_congr heq rfl rfl]
      cases hi : eqv i with
      | inl i1 =>
        cases hj : eqv j with
        | inl j1 => simpa [b, hi, hj] using hbKo i1 j1
        | inr j2 => simpa [b, hi, hj] using hbKc j2 (bK i1) (hbK i1)
      | inr i2 =>
        cases hj : eqv j with
        | inl j1 =>
          have := congrArg star (hbKc i2 (bK j1) (hbK j1))
          rw [vecIP_conj_symm, star_zero] at this
          simpa [b, hi, hj] using this
        | inr j2 => simpa [b, hi, hj] using hbKco i2 j2
    let Q : CMat n n := fun r j => b j r
    have hQHQ : Qᴴ * Q = 1 := by
      ext i j
      change ∑ r : Fin n, star (b i r) * b j r = if i = j then 1 else 0
      exact hbo i j
    have hQQH : Q * Qᴴ = 1 := mul_eq_one_comm.mp hQHQ
    have hdiag : ∀ j : Fin n, vecIP (b j) (Y *ᵥ b j) = 0 := fun j => by
      cases hj : eqv j with
      | inl j1 =>
        have h0 : Y *ᵥ bK j1 = 0 := hbK j1
        simp [b, hj, h0, vecIP_zero_right]
      | inr j2 =>
        have hmem : Y *ᵥ bKc j2 ∈ K := by
          change Y *ᵥ (Y *ᵥ bKc j2) = 0
          rw [Matrix.mulVec_mulVec, hY2, Matrix.zero_mulVec]
        have := congrArg star (hbKc j2 _ hmem)
        rw [vecIP_conj_symm, star_zero] at this
        simpa [b, hj] using this
    calc Y.trace = ((Q * Qᴴ) * Y).trace := by rw [hQQH, Matrix.one_mul]
      _ = (Qᴴ * Y * Q).trace := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm Q, Matrix.mul_assoc]
      _ = ∑ j : Fin n, vecIP (b j) (Y *ᵥ b j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          change ∑ l : Fin n, (∑ r : Fin n, star (b j r) * Y r l) * b j l =
            ∑ r : Fin n, star (b j r) * ∑ l : Fin n, Y r l * b j l
          simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
      _ = 0 := by simp [hdiag]
  have htrYH : Yᴴ.trace = 0 := by rw [Matrix.trace_conjTranspose, htrY, star_zero]
  have htrD : (Yᴴ * Y - Y * Yᴴ).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm Yᴴ Y, sub_self]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : g 0 • (1 : CMat n n) + g 1 • Y + g 2 • Yᴴ + g 3 • (Yᴴ * Y - Y * Yᴴ) = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hg
  have hg0 : g 0 = 0 := by
    have ht := congrArg Matrix.trace hsum
    simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, htrY,
      htrYH, htrD, smul_eq_mul, mul_zero, add_zero, Matrix.trace_zero] at ht
    exact (mul_eq_zero.mp ht).resolve_right (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))
  rw [hg0, zero_smul, zero_add] at hsum
  have hg2 : g 2 = 0 := by
    have h1 := congrArg (fun M => Y * M * Y) hsum
    simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, mul_zero,
      zero_mul] at h1
    have h2 : g 2 • (Y * Yᴴ * Y) = 0 := by
      have ha : Y * Y * Y = 0 := by rw [hY2, zero_mul]
      have hb : Y * (Yᴴ * Y) * Y = 0 := by
        calc Y * (Yᴴ * Y) * Y = Y * Yᴴ * (Y * Y) := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hY2, mul_zero]
      have hc : Y * (Y * Yᴴ) * Y = 0 := by
        calc Y * (Y * Yᴴ) * Y = (Y * Y) * Yᴴ * Y := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hY2, zero_mul, zero_mul]
      rw [ha, hb, hc, sub_zero, smul_zero, smul_zero, zero_add, add_zero] at h1
      exact h1
    exact (smul_eq_zero.mp h2).resolve_right hYYY_ne
  rw [hg2, zero_smul, add_zero] at hsum
  have hg1 : g 1 = 0 := by
    have h1 := congrArg (fun M => Yᴴ * M * Yᴴ) hsum
    simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, mul_zero,
      zero_mul] at h1
    have ha : Yᴴ * (Yᴴ * Y) * Yᴴ = 0 := by
      calc Yᴴ * (Yᴴ * Y) * Yᴴ = (Yᴴ * Yᴴ) * Y * Yᴴ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hYstar2, zero_mul, zero_mul]
    have hb : Yᴴ * (Y * Yᴴ) * Yᴴ = 0 := by
      calc Yᴴ * (Y * Yᴴ) * Yᴴ = Yᴴ * Y * (Yᴴ * Yᴴ) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hYstar2, mul_zero]
    rw [ha, hb, sub_zero, smul_zero, add_zero] at h1
    exact (smul_eq_zero.mp h1).resolve_right hYHY_ne
  rw [hg1, zero_smul, zero_add] at hsum
  have hg3 : g 3 = 0 := by
    have h1 := congrArg (fun M => (Yᴴ * Y) * M) hsum
    simp only [Matrix.mul_smul, mul_sub, mul_zero] at h1
    have ha : (Yᴴ * Y) * (Y * Yᴴ) = 0 := by
      calc (Yᴴ * Y) * (Y * Yᴴ) = Yᴴ * (Y * Y) * Yᴴ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hY2, mul_zero, zero_mul]
    rw [ha, sub_zero] at h1
    exact (smul_eq_zero.mp h1).resolve_right hYYH2_ne
  intro i
  fin_cases i
  · exact hg0
  · exact hg1
  · exact hg2
  · exact hg3

/-- Dimension of `{Y : CMat n n | PL * Y = Y * P}` when `PL^2 = PL` and `P^2 = P`. -/
private lemma finrank_intertwiner_proj {n : ℕ} (PL P : CMat n n)
    (hPL : PL * PL = PL) (hP : P * P = P) :
    let S : Submodule ℂ (CMat n n) :=
      { carrier := {Y | PL * Y = Y * P}
        zero_mem' := by simp
        add_mem' := fun {A B} ha hb => by
          change _ * (A + B) = (A + B) * _; rw [mul_add, add_mul, ha, hb]
        smul_mem' := fun c Y hY => by
          change _ * (c • Y) = (c • Y) * _; rw [Matrix.mul_smul, Matrix.smul_mul, hY] }
    Module.finrank ℂ S =
      Module.finrank ℂ (LinearMap.range (Matrix.toLin' P)) *
        Module.finrank ℂ (LinearMap.range (Matrix.toLin' PL)) +
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' P)) *
        Module.finrank ℂ (LinearMap.ker (Matrix.toLin' PL)) := by
  intro S
  let fP := Matrix.toLin' P
  let fL := Matrix.toLin' PL
  have hfP : IsIdempotentElem fP := by
    change fP.comp fP = fP; rw [← Matrix.toLin'_mul, hP]
  have hfL : IsIdempotentElem fL := by
    change fL.comp fL = fL; rw [← Matrix.toLin'_mul, hPL]
  let RP := LinearMap.range fP
  let KP := LinearMap.ker fP
  let RL := LinearMap.range fL
  let KL := LinearMap.ker fL
  have hP_compl : IsCompl RP KP := by
    refine ⟨?_, codisjoint_iff.mpr ?_⟩
    · rw [Submodule.disjoint_def]
      rintro _ ⟨u, rfl⟩ hker
      have : fP (fP u) = 0 := hker
      rwa [show fP (fP u) = fP u from LinearMap.congr_fun hfP u] at this
    · rw [eq_top_iff]
      intro u _
      have h1 : fP u ∈ RP := ⟨u, rfl⟩
      have h2 : u - fP u ∈ KP := by
        rw [LinearMap.mem_ker, map_sub, show fP (fP u) = fP u from LinearMap.congr_fun hfP u,
          sub_self]
      rw [← add_sub_cancel (fP u) u]
      exact Submodule.add_mem_sup h1 h2
  have hL_compl : ∀ v, v ∈ RL ↔ fL v = v := fun v => by
    constructor
    · rintro ⟨u, rfl⟩; exact LinearMap.congr_fun hfL u
    · intro h; exact ⟨v, h⟩
  have hP_fix : ∀ v, v ∈ RP ↔ fP v = v := fun v => by
    constructor
    · rintro ⟨u, rfl⟩; exact LinearMap.congr_fun hfP u
    · intro h; exact ⟨v, h⟩
  -- Equivalence `S ≃ₗ (RP →ₗ RL) × (KP →ₗ KL)`
  let iso : S ≃ₗ[ℂ] (RP →ₗ[ℂ] RL) × (KP →ₗ[ℂ] KL) :=
    { toFun := fun Y =>
        ({ toFun := fun u => ⟨Y.1 *ᵥ u.1, (hL_compl _).mpr (by
             change PL *ᵥ (Y.1 *ᵥ u.1) = _
             rw [Matrix.mulVec_mulVec, Y.2, ← Matrix.mulVec_mulVec,
               show P *ᵥ u.1 = u.1 from (hP_fix u.1).mp u.2])⟩
           map_add' := fun a b => Subtype.ext (Matrix.mulVec_add _ a.1 b.1)
           map_smul' := fun c a => Subtype.ext (Matrix.mulVec_smul _ c a.1) },
         { toFun := fun w => ⟨Y.1 *ᵥ w.1, by
             rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Y.2,
               ← Matrix.mulVec_mulVec, show P *ᵥ w.1 = 0 from w.2, Matrix.mulVec_zero]⟩
           map_add' := fun a b => Subtype.ext (Matrix.mulVec_add _ a.1 b.1)
           map_smul' := fun c a => Subtype.ext (Matrix.mulVec_smul _ c a.1) })
      map_add' := fun Y Z => by apply Prod.ext <;> ext u <;> simp [Matrix.add_mulVec]
      map_smul' := fun c Y => by apply Prod.ext <;> ext u <;> simp [Matrix.smul_mulVec]
      invFun := fun fg =>
        ⟨LinearMap.toMatrix'
          (RL.subtype.comp (fg.1.comp (RP.projectionOnto KP hP_compl)) +
           KL.subtype.comp (fg.2.comp (KP.projectionOnto RP hP_compl.symm))), by
          change PL * _ = _ * P
          apply Matrix.toLin'.injective
          apply LinearMap.ext; intro u
          rcases Submodule.mem_sup.mp (show u ∈ RP ⊔ KP by rw [hP_compl.sup_eq_top]; trivial) with
            ⟨x, hx, y, hy, rfl⟩
          have hxP : P *ᵥ x = x := (hP_fix x).mp hx
          have hyP : P *ᵥ y = 0 := hy
          have hfx : PL *ᵥ (fg.1 ⟨x, hx⟩).1 = (fg.1 ⟨x, hx⟩).1 :=
            (hL_compl _).mp (fg.1 ⟨x, hx⟩).2
          have hfy : PL *ᵥ (fg.2 ⟨y, hy⟩).1 = 0 := (fg.2 ⟨y, hy⟩).2
          simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix',
            LinearMap.add_apply, map_add, Matrix.toLin'_apply, hxP, hyP, add_zero,
            Submodule.projectionOnto_apply_of_mem_left hP_compl hx,
            Submodule.projectionOnto_apply_of_mem_right hP_compl hy,
            Submodule.projectionOnto_apply_of_mem_left hP_compl.symm hy,
            Submodule.projectionOnto_apply_of_mem_right hP_compl.symm hx,
            map_zero, Submodule.coe_subtype, zero_add, hfx, hfy]⟩
      left_inv := fun Y => Subtype.ext (by
        apply Matrix.toLin'.injective
        apply LinearMap.ext; intro u
        rcases Submodule.mem_sup.mp (show u ∈ RP ⊔ KP by rw [hP_compl.sup_eq_top]; trivial) with
          ⟨x, hx, y, hy, rfl⟩
        simp [Submodule.projectionOnto_apply_of_mem_left hP_compl hx,
          Submodule.projectionOnto_apply_of_mem_right hP_compl hy,
          Submodule.projectionOnto_apply_of_mem_left hP_compl.symm hy,
          Submodule.projectionOnto_apply_of_mem_right hP_compl.symm hx, Matrix.mulVec_add])
      right_inv := fun fg => by
        apply Prod.ext
        · apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
          change (Matrix.toLin' (LinearMap.toMatrix' _)) x = (fg.1 ⟨x, hx⟩).1
          simp [Submodule.projectionOnto_apply_of_mem_left hP_compl hx,
            Submodule.projectionOnto_apply_of_mem_right hP_compl.symm hx]
        · apply LinearMap.ext; rintro ⟨y, hy⟩; apply Subtype.ext
          change (Matrix.toLin' (LinearMap.toMatrix' _)) y = (fg.2 ⟨y, hy⟩).1
          simp [Submodule.projectionOnto_apply_of_mem_right hP_compl hy,
            Submodule.projectionOnto_apply_of_mem_left hP_compl.symm hy] }
  rw [LinearEquiv.finrank_eq iso, Module.finrank_prod, Module.finrank_linearMap,
    Module.finrank_linearMap]

/-! ### Section 4: The universal `(n, n, n^2 - 2)` obstruction for all `n >= 3` -/

/-- Scaled Parseval identities `A^H A + B^H B = 1` and `A A^H + B B^H = 1` on an irreducible 2D
subspace `U <= M_n(C)`. -/
private lemma irred_two_dim_parseval {G : Type*} [Group G] {n : ℕ}
    {ρa ρb : G →* Matrix.unitaryGroup (Fin n) ℂ} (ha : IsMatIrred ρa) (hb : IsMatIrred ρb)
    {U : Submodule ℂ (CMat n n)} (hUinv : ∀ g, ∀ X ∈ U, matAct (ρa g) (ρb g) X ∈ U)
    {B0 : Fin 2 → CMat n n} (hBU : ∀ i, B0 i ∈ U)
    (hBo : ∀ i j, matIP (B0 i) (B0 j) = if i = j then 1 else 0)
    (hU2 : Module.finrank ℂ U = 2) :
    let s : ℂ := ((Real.sqrt ((n : ℝ) / 2) : ℝ) : ℂ)
    let A := s • B0 0
    let B := s • B0 1
    Aᴴ * A + Bᴴ * B = 1 ∧ A * Aᴴ + B * Bᴴ = 1 := by
  intro s A B
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha.1)
  have hss : star s * s = ((n : ℝ) : ℂ) / 2 := by
    have hsq : Real.sqrt ((n : ℝ) / 2) * Real.sqrt ((n : ℝ) / 2) = (n : ℝ) / 2 :=
      Real.mul_self_sqrt (by positivity)
    simp only [s, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, hsq,
      Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  -- Unitary `2 x 2` matrix of `matAct (ρa g) (ρb g)` in the orthonormal basis `B0`
  have hu_unit : ∀ g : G,
      let u : CMat 2 2 := fun k j => matIP (B0 k) (matAct (ρa g) (ρb g) (B0 j))
      (∀ j, matAct (ρa g) (ρb g) (B0 j) = ∑ k : Fin 2, u k j • B0 k) ∧
      u * uᴴ = 1 := by
    intro g u
    have hexp : ∀ j, matAct (ρa g) (ρb g) (B0 j) = ∑ k : Fin 2, u k j • B0 k := fun j =>
      mat_onb_expand hBU hBo hU2 (hUinv g (B0 j) (hBU j))
    have huHu : uᴴ * u = 1 := by
      ext i j
      have h1 : matIP (matAct (ρa g) (ρb g) (B0 i)) (matAct (ρa g) (ρb g) (B0 j)) =
          if i = j then 1 else 0 := by rw [matIP_matAct, hBo]
      rw [hexp i, hexp j] at h1
      simp only [Fin.sum_univ_two, matIP_add_left, matIP_add_right, matIP_smul_left,
        matIP_smul_right, hBo] at h1
      change ∑ k : Fin 2, star (u k i) * u k j = if i = j then 1 else 0
      fin_cases i <;> fin_cases j <;>
        (simp only [Fin.sum_univ_two, u, ↓reduceIte, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add] at h1 ⊢;
         linear_combination h1)
    exact ⟨hexp, mul_eq_one_comm.mp huHu⟩
  -- Right sum `R0 = B0 0^H * B0 0 + B0 1^H * B0 1` commutes with `map_star (ρb g)`
  let R0 : CMat n n := (B0 0)ᴴ * B0 0 + (B0 1)ᴴ * B0 1
  have hR0_comm : ∀ g : G,
      ((ρb g : CMat n n).map star) * R0 = R0 * ((ρb g : CMat n n).map star) := by
    intro g
    obtain ⟨hexp, huuH⟩ := hu_unit g
    let u : CMat 2 2 := fun k j => matIP (B0 k) (matAct (ρa g) (ρb g) (B0 j))
    have hconj : ((ρb g : CMat n n).map star) * R0 * (ρb g : CMat n n)ᵀ = R0 := by
      have hterm : ∀ j : Fin 2,
          ((ρb g : CMat n n).map star) * ((B0 j)ᴴ * B0 j) * (ρb g : CMat n n)ᵀ =
            (matAct (ρa g) (ρb g) (B0 j))ᴴ * (matAct (ρa g) (ρb g) (B0 j)) := fun j => by
        simp only [matAct, Matrix.conjTranspose_mul, conjTranspose_transpose_eq_map_star]
        calc (ρb g : CMat n n).map star * ((B0 j)ᴴ * B0 j) * (ρb g : CMat n n)ᵀ
            = (ρb g : CMat n n).map star * (B0 j)ᴴ *
                ((ρa g : CMat n n)ᴴ * (ρa g : CMat n n)) * B0 j * (ρb g : CMat n n)ᵀ := by
              rw [unitary_conj_mul (ρa g), mul_one]; simp only [Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.mul_assoc]
      have hrow : ∀ k l : Fin 2, ∑ j : Fin 2, star (u k j) * u l j =
          if k = l then 1 else 0 := fun k l => by
        have hlk : (u * uᴴ) l k = (1 : CMat 2 2) l k := congrFun (congrFun huuH l) k
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hlk
        rw [show (if k = l then (1 : ℂ) else 0) = if l = k then 1 else 0 by
          by_cases h : k = l <;> simp [h, eq_comm], ← hlk]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hexp' : ∀ j : Fin 2, matAct (ρa g) (ρb g) (B0 j) =
          u 0 j • B0 0 + u 1 j • B0 1 := fun j => by
        simpa [Fin.sum_univ_two, u] using hexp j
      calc (ρb g : CMat n n).map star * R0 * (ρb g : CMat n n)ᵀ
          = ∑ j : Fin 2, (matAct (ρa g) (ρb g) (B0 j))ᴴ * (matAct (ρa g) (ρb g) (B0 j)) := by
            simp only [R0, Fin.sum_univ_two, mul_add, add_mul, hterm]
        _ = ∑ k : Fin 2, ∑ l : Fin 2,
              (∑ j : Fin 2, star (u k j) * u l j) • ((B0 k)ᴴ * B0 l) := by
            ext i m
            simp only [hexp', Fin.sum_univ_two, Matrix.conjTranspose_add,
              Matrix.conjTranspose_smul, mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            ring
        _ = R0 := by simp only [hrow, Fin.sum_univ_two]; simp [R0]
    calc (ρb g : CMat n n).map star * R0
        = ((ρb g : CMat n n).map star * R0 * (ρb g : CMat n n)ᵀ) *
            (ρb g : CMat n n).map star := by
          rw [Matrix.mul_assoc, unitary_transpose_mul_map_star (ρb g), mul_one]
      _ = R0 * (ρb g : CMat n n).map star := by rw [hconj]
  obtain ⟨cR, hcR⟩ := schur_scalar (isMatIrred_conj hb) R0 hR0_comm
  have hcR_val : cR = 2 / (n : ℂ) := by
    have ht := congrArg Matrix.trace hcR
    have htrR0 : R0.trace = 2 := by
      have h0 : ((B0 0)ᴴ * B0 0).trace = 1 := by simpa [matIP] using hBo 0 0
      have h1 : ((B0 1)ᴴ * B0 1).trace = 1 := by simpa [matIP] using hBo 1 1
      simp only [R0, Matrix.trace_add, h0, h1]; norm_num
    rw [htrR0, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at ht
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha.1)
    field_simp [hnc]
    linear_combination -ht
  -- Left sum `L0 = B0 0 * B0 0^H + B0 1 * B0 1^H` commutes with `ρa g`
  let L0 : CMat n n := B0 0 * (B0 0)ᴴ + B0 1 * (B0 1)ᴴ
  have hL0_comm : ∀ g : G, (ρa g : CMat n n) * L0 = L0 * (ρa g : CMat n n) := by
    intro g
    obtain ⟨hexp, huuH⟩ := hu_unit g
    let u : CMat 2 2 := fun k j => matIP (B0 k) (matAct (ρa g) (ρb g) (B0 j))
    have hconj : (ρa g : CMat n n) * L0 * (ρa g : CMat n n)ᴴ = L0 := by
      have hterm : ∀ j : Fin 2,
          (ρa g : CMat n n) * (B0 j * (B0 j)ᴴ) * (ρa g : CMat n n)ᴴ =
            (matAct (ρa g) (ρb g) (B0 j)) * (matAct (ρa g) (ρb g) (B0 j))ᴴ := fun j => by
        simp only [matAct, Matrix.conjTranspose_mul, conjTranspose_transpose_eq_map_star]
        calc (ρa g : CMat n n) * (B0 j * (B0 j)ᴴ) * (ρa g : CMat n n)ᴴ
            = (ρa g : CMat n n) * B0 j *
                ((ρb g : CMat n n)ᵀ * (ρb g : CMat n n).map star) *
                (B0 j)ᴴ * (ρa g : CMat n n)ᴴ := by
              rw [unitary_transpose_mul_map_star (ρb g), mul_one]; simp only [Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.mul_assoc]
      have hrow : ∀ k l : Fin 2, ∑ j : Fin 2, u k j * star (u l j) =
          if k = l then 1 else 0 := fun k l => by
        have hkl : (u * uᴴ) k l = (1 : CMat 2 2) k l := congrFun (congrFun huuH k) l
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hkl
      have hexp' : ∀ j : Fin 2, matAct (ρa g) (ρb g) (B0 j) =
          u 0 j • B0 0 + u 1 j • B0 1 := fun j => by
        simpa [Fin.sum_univ_two, u] using hexp j
      calc (ρa g : CMat n n) * L0 * (ρa g : CMat n n)ᴴ
          = ∑ j : Fin 2, (matAct (ρa g) (ρb g) (B0 j)) * (matAct (ρa g) (ρb g) (B0 j))ᴴ := by
            simp only [L0, Fin.sum_univ_two, mul_add, add_mul, hterm]
        _ = ∑ k : Fin 2, ∑ l : Fin 2,
              (∑ j : Fin 2, u k j * star (u l j)) • (B0 k * (B0 l)ᴴ) := by
            ext i m
            simp only [hexp', Fin.sum_univ_two, Matrix.conjTranspose_add,
              Matrix.conjTranspose_smul, mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            ring
        _ = L0 := by simp only [hrow, Fin.sum_univ_two]; simp [L0]
    calc (ρa g : CMat n n) * L0
        = ((ρa g : CMat n n) * L0 * (ρa g : CMat n n)ᴴ) * (ρa g : CMat n n) := by
          rw [Matrix.mul_assoc, unitary_conj_mul (ρa g), mul_one]
      _ = L0 * (ρa g : CMat n n) := by rw [hconj]
  obtain ⟨cL, hcL⟩ := schur_scalar ha L0 hL0_comm
  have hcL_val : cL = 2 / (n : ℂ) := by
    have ht := congrArg Matrix.trace hcL
    have htrL0 : L0.trace = 2 := by
      have h0 : (B0 0 * (B0 0)ᴴ).trace = 1 := by
        rw [Matrix.trace_mul_comm]; simpa [matIP] using hBo 0 0
      have h1 : (B0 1 * (B0 1)ᴴ).trace = 1 := by
        rw [Matrix.trace_mul_comm]; simpa [matIP] using hBo 1 1
      simp only [L0, Matrix.trace_add, h0, h1]; norm_num
    rw [htrL0, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at ht
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha.1)
    field_simp [hnc]
    linear_combination -ht
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha.1)
  have hprod : (s * star s) * (2 / (n : ℂ)) = 1 := by
    rw [mul_comm s (star s), hss, Complex.ofReal_natCast,
      div_mul_div_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), div_self hnc]
  have hprod' : (star s * s) * (2 / (n : ℂ)) = 1 := by
    rw [mul_comm (star s) s]; exact hprod
  constructor
  · change (s • B0 0)ᴴ * (s • B0 0) + (s • B0 1)ᴴ * (s • B0 1) = 1
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← smul_add, show (B0 0)ᴴ * B0 0 + (B0 1)ᴴ * B0 1 = R0 from rfl, hcR, hcR_val,
      smul_smul, hprod, one_smul]
  · change (s • B0 0) * (s • B0 0)ᴴ + (s • B0 1) * (s • B0 1)ᴴ = 1
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← smul_add, show B0 0 * (B0 0)ᴴ + B0 1 * (B0 1)ᴴ = L0 from rfl, hcL, hcL_val,
      smul_smul, hprod', one_smul]

private lemma no_codim_two_dim2_proj {G : Type*} [Group G] {n : ℕ} (hn : 3 ≤ n)
    {ρb : G →* Matrix.unitaryGroup (Fin n) ℂ}
    (A0 : Subalgebra ℂ (CMat n n))
    (hA0_star : ∀ Y ∈ A0, Yᴴ ∈ A0)
    (hA0_inv : ∀ g : G, ∀ Y ∈ A0,
      (ρb g : CMat n n).map star * Y * (ρb g : CMat n n)ᵀ ∈ A0)
    (hA0_ne : ∃ Y0 ∈ A0, Y0 ≠ 0 ∧ Y0.trace = 0)
    (hd2 : Module.finrank ℂ A0 = 2) :
    ∃ P ∈ A0, P * P = P ∧ P ≠ 0 ∧ P ≠ 1 ∧ Pᴴ = P ∧
      ∀ g : G, (ρb g : CMat n n).map star * P * (ρb g : CMat n n)ᵀ = P ∨
        (ρb g : CMat n n).map star * P * (ρb g : CMat n n)ᵀ = 1 - P := by
    -- Extract a Hermitian `H ∈ A0` not in `C • 1`
    have hex_herm : ∃ H ∈ A0, Hᴴ = H ∧ ∀ c : ℂ, H ≠ c • 1 := by
      rcases hA0_ne with ⟨Y0, hY0A, hY0ne, hY0tr⟩
      let H1 : CMat n n := ((2⁻¹ : ℂ)) • (Y0 + Y0ᴴ)
      let H2 : CMat n n := ((-Complex.I * 2⁻¹ : ℂ)) • (Y0 - Y0ᴴ)
      have hH1A : H1 ∈ A0 := A0.smul_mem (A0.add_mem hY0A (hA0_star Y0 hY0A)) _
      have hH2A : H2 ∈ A0 := A0.smul_mem (A0.sub_mem hY0A (hA0_star Y0 hY0A)) _
      have hH1s : H1ᴴ = H1 := by
        simp [H1, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, add_comm]
      have hH2s : H2ᴴ = H2 := by
        simp only [H2, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_conjTranspose, star_mul, star_neg, Complex.star_def,
          Complex.conj_I, neg_neg, map_inv₀, Complex.conj_ofNat]
        ext i j; simp [smul_eq_mul]; ring
      have htr1 : H1.trace = 0 := by
        simp [H1, Matrix.trace_add, Matrix.trace_conjTranspose, hY0tr]
      have htr2 : H2.trace = 0 := by
        simp [H2, Matrix.trace_sub, Matrix.trace_conjTranspose, hY0tr]
      have hns_of_ne : ∀ H : CMat n n, H ≠ 0 → H.trace = 0 → ∀ c : ℂ, H ≠ c • 1 := by
        intro H hH htr c hc
        have ht := congrArg Matrix.trace hc
        rw [htr, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at ht
        have hc0 : c = 0 :=
          (mul_eq_zero.mp ht.symm).resolve_right (Nat.cast_ne_zero.mpr (by omega))
        rw [hc0, zero_smul] at hc
        exact hH hc
      by_cases h1 : H1 ≠ 0
      · exact ⟨H1, hH1A, hH1s, hns_of_ne H1 h1 htr1⟩
      · have h2 : H2 ≠ 0 := by
          intro h2z
          apply hY0ne
          have hdecomp : Y0 = H1 + Complex.I • H2 := by
            simp only [H1, H2, smul_smul]
            rw [show Complex.I * (-Complex.I * 2⁻¹) = (2⁻¹ : ℂ) by
              rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]]
            ext i j; simp [smul_eq_mul]; ring
          rw [hdecomp, not_not.mp h1, h2z, smul_zero, add_zero]
        exact ⟨H2, hH2A, hH2s, hns_of_ne H2 h2 htr2⟩
    rcases hex_herm with ⟨H, hHA, hHs, hHns⟩
    have h1H_li : LinearIndependent ℂ (![⟨1, A0.one_mem⟩, ⟨H, hHA⟩] : Fin 2 → A0) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hm : g 0 • (1 : CMat n n) + g 1 • H = 0 := by
        simpa [Fin.sum_univ_two] using congrArg Subtype.val hg
      have hg1 : g 1 = 0 := by
        by_contra h1
        apply hHns (-(g 1)⁻¹ * g 0)
        have := congrArg ((g 1)⁻¹ • ·) hm
        simp only [smul_add, smul_smul, inv_mul_cancel₀ h1, one_smul, smul_zero] at this
        rw [neg_mul, neg_smul]
        exact eq_neg_of_add_eq_zero_right this
      rw [hg1, zero_smul, add_zero] at hm
      have h1ne : (1 : CMat n n) ≠ 0 := fun h => by
        have h00 : (1 : ℂ) = 0 := by
          simpa using congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩
        exact one_ne_zero h00
      have hg0 : g 0 = 0 := (smul_eq_zero.mp hm).resolve_right h1ne
      intro i; fin_cases i <;> assumption
    have hA0_span : Submodule.span ℂ (Set.range (![⟨1, A0.one_mem⟩, ⟨H, hHA⟩] : Fin 2 → A0)) =
        ⊤ := Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card h1H_li, Fintype.card_fin, hd2])
    -- `H^2 = α • 1 + β • H`
    have hH2_mem : (⟨H * H, A0.mul_mem hHA hHA⟩ : A0) ∈
        Submodule.span ℂ (Set.range (![⟨1, A0.one_mem⟩, ⟨H, hHA⟩] : Fin 2 → A0)) := by
      rw [hA0_span]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hH2_mem
    rcases hH2_mem with ⟨ab, hab⟩
    have hH2 : H * H = ab 0 • 1 + ab 1 • H := by
      simpa [Fin.sum_univ_two] using (congrArg Subtype.val hab).symm
    -- Factor `z^2 - ab 1 * z - ab 0 = (z - r1)(z - r2)`
    obtain ⟨r1, hr1⟩ := exists_quadratic_root 1 (-ab 1) (-ab 0) one_ne_zero
    let r2 : ℂ := ab 1 - r1
    have hsum_r : r1 + r2 = ab 1 := by simp [r2]
    have hprod_r : r1 * r2 = -ab 0 := by simp [r2]; linear_combination -hr1
    have hfacH : (H - r1 • 1) * (H - r2 • 1) = 0 := by
      simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul,
        smul_smul, hH2]
      rw [show ab 1 = r1 + r2 from hsum_r.symm,
        show ab 0 = -(r1 * r2) by linear_combination hprod_r]
      ext i j; simp [smul_eq_mul]; ring
    have hherm_real : ∀ r : ℂ, (∃ v : CVec n, v ≠ 0 ∧ H *ᵥ v = r • v) → star r = r := by
      intro r ⟨v, hv0, hHv⟩
      have h1 : vecIP v (H *ᵥ v) = vecIP (H *ᵥ v) v := by
        rw [← vecIP_mulVec_left, hHs]
      rw [hHv, vecIP_smul_right, vecIP_smul_left] at h1
      exact (mul_right_cancel₀ (vecIP_self_eq_zero.not.mpr hv0) h1).symm
    have hr12_ne : r1 ≠ r2 := by
      intro heq
      rw [← heq] at hfacH
      -- Every eigenvalue of `H` equals `r1`, so `r1` is real, hence `(H - r1)^H (H - r1) = 0`
      obtain ⟨r, v, hv0, hHv⟩ := exists_matrix_eigenvalue_pos (by omega) H
      have h0 : ((H - r1 • 1) * (H - r1 • 1)) *ᵥ v = 0 := by rw [hfacH, Matrix.zero_mulVec]
      have h1 : (H - r1 • 1) *ᵥ v = (r - r1) • v := by
        simp [Matrix.sub_mulVec, hHv, Matrix.smul_mulVec, sub_smul]
      rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, h1, smul_smul] at h0
      have hrr1 : r = r1 := sub_eq_zero.mp (mul_self_eq_zero.mp
        ((smul_eq_zero.mp h0).resolve_right hv0))
      have hr1s : star r1 = r1 := hrr1 ▸ hherm_real r ⟨v, hv0, hHv⟩
      have hconj : (H - r1 • 1)ᴴ = H - r1 • 1 := by
        simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hHs, hr1s]
      have hzero : H - r1 • 1 = 0 := conjTranspose_mul_self_eq_zero.mp (by rwa [hconj])
      exact hHns r1 (sub_eq_zero.mp hzero)
    let P : CMat n n := (r1 - r2)⁻¹ • (H - r2 • 1)
    have hPA : P ∈ A0 :=
      A0.smul_mem (A0.sub_mem hHA (A0.smul_mem A0.one_mem r2)) _
    have hsub_ne : r1 - r2 ≠ 0 := sub_ne_zero.mpr hr12_ne
    have hP_idem : P * P = P := by
      have h1 : (H - r2 • 1) * (H - r2 • 1) = (r1 - r2) • (H - r2 • 1) := by
        calc (H - r2 • 1) * (H - r2 • 1)
            = (H - r1 • 1) * (H - r2 • 1) + (r1 - r2) • (H - r2 • 1) := by
              simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
              ext i j; simp [smul_eq_mul]; ring
          _ = (r1 - r2) • (H - r2 • 1) := by rw [hfacH, zero_add]
      simp only [P, Matrix.smul_mul, Matrix.mul_smul, h1, smul_smul]
      rw [inv_mul_cancel₀ hsub_ne, mul_one]
    have hP_ne0 : P ≠ 0 := fun h =>
      hHns r2 (sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (inv_ne_zero hsub_ne)))
    have hP_ne1 : P ≠ 1 := fun h => by
      have h1 := congrArg ((r1 - r2) • ·) h
      simp only [P, smul_smul, mul_inv_cancel₀ hsub_ne, one_smul] at h1
      exact hHns r1 (by
        calc H = (H - r2 • 1) + r2 • 1 := (sub_add_cancel _ _).symm
          _ = r1 • 1 := by rw [h1]; ext i j; simp [smul_eq_mul]; ring)
    have hP_herm : Pᴴ = P := by
      -- Both `r1` and `r2` are eigenvalues of `H` (as `P ≠ 0` and `P ≠ 1`), hence real
      obtain ⟨v1, hv1⟩ : ∃ v1 : CVec n, P *ᵥ v1 ≠ 0 := by
        by_contra hall
        apply hP_ne0; apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
        rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.zero_mulVec]
        exact not_not.mp fun h => hall ⟨v, h⟩
      have hHv1 : H *ᵥ (P *ᵥ v1) = r1 • (P *ᵥ v1) := by
        have : (H - r1 • 1) * P = 0 := by
          simp only [P, Matrix.mul_smul, hfacH, smul_zero]
        have h0 : (H - r1 • 1) *ᵥ (P *ᵥ v1) = 0 := by
          rw [Matrix.mulVec_mulVec, this, Matrix.zero_mulVec]
        have h1 : (r1 • (1 : CMat n n)) *ᵥ (P *ᵥ v1) = r1 • (P *ᵥ v1) := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec]
        rw [Matrix.sub_mulVec, h1] at h0
        exact sub_eq_zero.mp h0
      obtain ⟨v2, hv2⟩ : ∃ v2 : CVec n, (1 - P) *ᵥ v2 ≠ 0 := by
        by_contra hall
        apply hP_ne1; symm; apply sub_eq_zero.mp
        apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
        rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.zero_mulVec]
        exact not_not.mp fun h => hall ⟨v, h⟩
      have hHv2 : H *ᵥ ((1 - P) *ᵥ v2) = r2 • ((1 - P) *ᵥ v2) := by
        have h1P : 1 - P = -(r1 - r2)⁻¹ • (H - r1 • 1) := by
          simp only [P, neg_smul]
          have : (r1 - r2) • (1 - (r1 - r2)⁻¹ • (H - r2 • 1) +
              (r1 - r2)⁻¹ • (H - r1 • 1)) = 0 := by
            rw [smul_add, smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hsub_ne, one_smul,
              one_smul]
            ext i j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
              smul_eq_mul]
            ring
          exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp this).resolve_left hsub_ne)
        have hcomm : (H - r2 • 1) * (H - r1 • 1) = 0 := by
          simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul,
            smul_smul, hH2]
          rw [show ab 1 = r1 + r2 from hsum_r.symm,
        show ab 0 = -(r1 * r2) by linear_combination hprod_r]
          ext i j; simp [smul_eq_mul]; ring
        have : (H - r2 • 1) * (1 - P) = 0 := by
          rw [h1P, Matrix.mul_smul, hcomm, smul_zero]
        have h0 : ((H - r2 • 1) * (1 - P)) *ᵥ v2 = 0 := by rw [this, Matrix.zero_mulVec]
        rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
        exact sub_eq_zero.mp h0
      have hr1s := hherm_real r1 ⟨P *ᵥ v1, hv1, hHv1⟩
      have hr2s := hherm_real r2 ⟨(1 - P) *ᵥ v2, hv2, hHv2⟩
      simp [P, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, hHs, hr1s, hr2s]
    -- `A0 = span {P, 1 - P}` and its only nontrivial idempotents are `P` and `1 - P`
    have hP1P_span : ∀ Q ∈ A0, ∃ a b : ℂ, Q = a • P + b • (1 - P) := by
      intro Q hQ
      have hliP : LinearIndependent ℂ
          (![⟨P, hPA⟩, ⟨1 - P, A0.sub_mem A0.one_mem hPA⟩] : Fin 2 → A0) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hm : g 0 • P + g 1 • (1 - P) = 0 := by
          simpa [Fin.sum_univ_two] using congrArg Subtype.val hg
        have hg0 : g 0 = 0 := by
          have := congrArg (· * P) hm
          simp only [add_mul, Matrix.smul_mul, sub_mul, one_mul, hP_idem, sub_self, smul_zero,
            add_zero, zero_mul] at this
          exact (smul_eq_zero.mp this).resolve_right hP_ne0
        have hg1 : g 1 = 0 := by
          rw [hg0, zero_smul, zero_add] at hm
          exact (smul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hP_ne1.symm)
        intro i; fin_cases i <;> assumption
      have htop : Submodule.span ℂ
          (Set.range (![⟨P, hPA⟩, ⟨1 - P, A0.sub_mem A0.one_mem hPA⟩] : Fin 2 → A0)) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hliP, Fintype.card_fin, hd2])
      have hm : (⟨Q, hQ⟩ : A0) ∈ Submodule.span ℂ
          (Set.range (![⟨P, hPA⟩, ⟨1 - P, A0.sub_mem A0.one_mem hPA⟩] : Fin 2 → A0)) := by
        rw [htop]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hm
      rcases hm with ⟨g, hg⟩
      exact ⟨g 0, g 1, by simpa [Fin.sum_univ_two] using (congrArg Subtype.val hg).symm⟩
    have hP_dich : ∀ g : G,
        let Pg := (ρb g : CMat n n).map star * P * (ρb g : CMat n n)ᵀ
        Pg = P ∨ Pg = 1 - P := by
      intro g Pg
      obtain ⟨a, b, hab⟩ := hP1P_span Pg (hA0_inv g P hPA)
      have hPg2 : Pg * Pg = Pg := by
        calc (ρb g : CMat n n).map star * P * (ρb g : CMat n n)ᵀ *
              ((ρb g : CMat n n).map star * P * (ρb g : CMat n n)ᵀ)
            = (ρb g : CMat n n).map star * P *
              ((ρb g : CMat n n)ᵀ * (ρb g : CMat n n).map star) * P * (ρb g : CMat n n)ᵀ := by
              simp only [Matrix.mul_assoc]
          _ = Pg := by
              rw [unitary_transpose_mul_map_star (ρb g), Matrix.mul_one,
                show (ρb g : CMat n n).map star * P * P =
                  (ρb g : CMat n n).map star * (P * P) from Matrix.mul_assoc _ _ _, hP_idem]
      have ha2 : a * a = a := by
        have h1 : Pg * P = a • P := by
          rw [hab, add_mul, Matrix.smul_mul, hP_idem, Matrix.smul_mul, sub_mul, one_mul, hP_idem,
            sub_self, smul_zero, add_zero]
        have h2 : (Pg * Pg) * P = (a * a) • P := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_smul, h1, smul_smul]
        rw [hPg2, h1] at h2
        have h3 : (a * a - a) • P = 0 := by rw [sub_smul, h2, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hP_ne0)
      have hb2 : b * b = b := by
        have h1P_ne : 1 - P ≠ 0 := sub_ne_zero.mpr hP_ne1.symm
        have h1 : Pg * (1 - P) = b • (1 - P) := by
          rw [hab, add_mul, Matrix.smul_mul, mul_sub, mul_one, hP_idem, sub_self, smul_zero,
            zero_add, Matrix.smul_mul, sub_mul, one_mul, mul_sub, mul_one, hP_idem, sub_self,
            sub_zero]
        have h2 : (Pg * Pg) * (1 - P) = (b * b) • (1 - P) := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_smul, h1, smul_smul]
        rw [hPg2, h1] at h2
        have h3 : (b * b - b) • (1 - P) = 0 := by rw [sub_smul, h2, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right h1P_ne)
      have ha01 : a = 0 ∨ a = 1 := by
        have : a * (a - 1) = 0 := by linear_combination ha2
        exact (mul_eq_zero.mp this).imp_right sub_eq_zero.mp
      have hb01 : b = 0 ∨ b = 1 := by
        have : b * (b - 1) = 0 := by linear_combination hb2
        exact (mul_eq_zero.mp this).imp_right sub_eq_zero.mp
      rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl
      · exfalso; apply hP_ne0
        simp only [zero_smul, add_zero] at hab
        calc P = ((ρb g : CMat n n)ᵀ * (ρb g : CMat n n).map star) * P *
              ((ρb g : CMat n n)ᵀ * (ρb g : CMat n n).map star) := by
              rw [unitary_transpose_mul_map_star (ρb g), Matrix.one_mul, Matrix.mul_one]
          _ = (ρb g : CMat n n)ᵀ * Pg * (ρb g : CMat n n).map star := by
              simp only [Pg, Matrix.mul_assoc]
          _ = 0 := by rw [hab, Matrix.mul_zero, Matrix.zero_mul]
      · right; simpa using hab
      · left; simpa using hab
      · exfalso; apply hP_ne1
        have h1 : Pg = 1 := by rw [hab, one_smul, one_smul, add_sub_cancel]
        calc P = ((ρb g : CMat n n)ᵀ * (ρb g : CMat n n).map star) * P *
              ((ρb g : CMat n n)ᵀ * (ρb g : CMat n n).map star) := by
              rw [unitary_transpose_mul_map_star (ρb g), Matrix.one_mul, Matrix.mul_one]
          _ = (ρb g : CMat n n)ᵀ * Pg * (ρb g : CMat n n).map star := by
              simp only [Pg, Matrix.mul_assoc]
          _ = 1 := by rw [h1, Matrix.mul_one, unitary_transpose_mul_map_star (ρb g)]
    exact ⟨P, hPA, hP_idem, hP_ne0, hP_ne1, hP_herm, hP_dich⟩

private lemma no_codim_two_dim2 {G : Type*} [Group G] {n : ℕ} (hn : 3 ≤ n)
    {ρa ρb : G →* Matrix.unitaryGroup (Fin n) ℂ}
    (ha : IsMatIrred ρa) (hb : IsMatIrred ρb)
    {U : Submodule ℂ (CMat n n)} (hUdim : Module.finrank ℂ U = 2)
    (hUinv : ∀ g : G, ∀ X ∈ U, matAct (ρa g) (ρb g) X ∈ U)
    (hlow : ∀ S : Submodule ℂ (CMat n n),
      (∀ g : G, ∀ Z ∈ S, matAct (ρa g) (ρb g) Z ∈ S) →
      Module.finrank ℂ S < n ^ 2 - 2 → S ≤ U)
    (A0 : Subalgebra ℂ (CMat n n))
    (hA0_U : ∀ Y ∈ A0, ∀ X ∈ U, X * Y ∈ U)
    (hA0_star : ∀ Y ∈ A0, Yᴴ ∈ A0)
    (hA0_inv : ∀ g : G, ∀ Y ∈ A0,
      (ρb g : CMat n n).map star * Y * (ρb g : CMat n n)ᵀ ∈ A0)
    (hA0_ne : ∃ Y0 ∈ A0, Y0 ≠ 0 ∧ Y0.trace = 0)
    (bU : Module.Basis (Fin 2) ℂ U) (φ : A0 →ₐ[ℂ] CMat 2 2)
    (hφ_inj : Function.Injective φ)
    (hφ_def : ∀ (Y : A0) (i j : Fin 2),
      φ Y i j = bU.repr ⟨(bU i).1 * Y.1, hA0_U Y.1 Y.2 (bU i).1 (bU i).2⟩ j)
    (hd2 : Module.finrank ℂ A0 = 2) : False := by
    let s : ℂ := ((Real.sqrt ((n : ℝ) / 2) : ℝ) : ℂ)
    have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr
      (ne_of_gt (Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num))))
    obtain ⟨P, hPA, hP_idem, hP_ne0, hP_ne1, hP_herm, hP_dich⟩ :=
      no_codim_two_dim2_proj hn A0 hA0_star hA0_inv hA0_ne hd2
    -- Some `g0` swaps `P` and `1 - P` (else `P` commutes with `conj(ρb)`, contradiction)
    have hex_swap : ∃ g0 : G, (ρb g0 : CMat n n).map star * P * (ρb g0 : CMat n n)ᵀ = 1 - P := by
      by_contra hall
      have hcomm : ∀ g : G,
          (ρb g : CMat n n).map star * P = P * (ρb g : CMat n n).map star := by
        intro g
        have hfix : (ρb g : CMat n n).map star * P * (ρb g : CMat n n)ᵀ = P :=
          (hP_dich g).resolve_right (fun h => hall ⟨g, h⟩)
        calc (ρb g : CMat n n).map star * P
            = ((ρb g : CMat n n).map star * P * (ρb g : CMat n n)ᵀ) *
                (ρb g : CMat n n).map star := by
              rw [Matrix.mul_assoc, unitary_transpose_mul_map_star (ρb g), Matrix.mul_one]
          _ = P * (ρb g : CMat n n).map star := by rw [hfix]
      obtain ⟨c, hc⟩ := schur_scalar (isMatIrred_conj hb) P hcomm
      have hc2 : c * c = c := by
        have h1 : P * P = P := hP_idem
        rw [hc, Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul] at h1
        have h2 : (c * c - c) • (1 : CMat n n) = 0 := by rw [sub_smul, h1, sub_self]
        have h1ne : (1 : CMat n n) ≠ 0 := fun h => by
          have h00 : (1 : ℂ) = 0 := by
            simpa using congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩
          exact one_ne_zero h00
        exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right h1ne)
      have hc01 : c = 0 ∨ c = 1 :=
        (mul_eq_zero.mp (show c * (c - 1) = 0 by linear_combination hc2)).imp_right sub_eq_zero.mp
      rcases hc01 with rfl | rfl
      · exact hP_ne0 (by simpa using hc)
      · exact hP_ne1 (by simpa using hc)
    rcases hex_swap with ⟨g0, hg0⟩
    -- Hence `rank P = rank (1 - P) = m` with `n = 2 * m` and `m ≥ 2`
    let m := Module.finrank ℂ (LinearMap.range (Matrix.toLin' P))
    have hkerP : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' P)) = m := by
      have hker_eq :
          LinearMap.ker (Matrix.toLin' P) = LinearMap.range (Matrix.toLin' (1 - P)) := by
        ext v
        simp only [LinearMap.mem_ker, LinearMap.mem_range, Matrix.toLin'_apply]
        refine ⟨fun hv => ⟨v, by simp [Matrix.sub_mulVec, hv]⟩, ?_⟩
        rintro ⟨u, rfl⟩
        rw [Matrix.mulVec_mulVec, mul_sub, mul_one, hP_idem, sub_self, Matrix.zero_mulVec]
      rw [hker_eq, ← hg0]
      let U0 := (ρb g0 : CMat n n).map star
      let e1 : LinearMap.range (Matrix.toLin' P) ≃ₗ[ℂ]
          LinearMap.range (Matrix.toLin' (U0 * P * (ρb g0 : CMat n n)ᵀ)) :=
        { toFun := fun v => ⟨U0 *ᵥ v.1, by
            rcases v.2 with ⟨u, hu⟩
            refine ⟨U0 *ᵥ u, ?_⟩
            rw [← hu]
            simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec]
            rw [Matrix.mul_assoc (U0 * P), unitary_transpose_mul_map_star (ρb g0),
              Matrix.mul_one]⟩
          map_add' := fun a b => Subtype.ext (Matrix.mulVec_add _ a.1 b.1)
          map_smul' := fun c a => Subtype.ext (Matrix.mulVec_smul _ c a.1)
          invFun := fun w => ⟨(ρb g0 : CMat n n)ᵀ *ᵥ w.1, by
            rcases w.2 with ⟨u, hu⟩
            refine ⟨(ρb g0 : CMat n n)ᵀ *ᵥ u, ?_⟩
            rw [← hu]
            simp only [U0, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
            rw [← Matrix.mul_assoc ((ρb g0 : CMat n n)ᵀ),
              ← Matrix.mul_assoc ((ρb g0 : CMat n n)ᵀ),
              unitary_transpose_mul_map_star (ρb g0), Matrix.one_mul]⟩
          left_inv := fun v => Subtype.ext (by
            change (ρb g0 : CMat n n)ᵀ *ᵥ (U0 *ᵥ v.1) = v.1
            rw [Matrix.mulVec_mulVec, unitary_transpose_mul_map_star (ρb g0),
              Matrix.one_mulVec])
          right_inv := fun w => Subtype.ext (by
            change U0 *ᵥ ((ρb g0 : CMat n n)ᵀ *ᵥ w.1) = w.1
            rw [Matrix.mulVec_mulVec, unitary_map_star_mul_transpose (ρb g0),
              Matrix.one_mulVec]) }
      exact (LinearEquiv.finrank_eq e1).symm
    have hnm : n = 2 * m := by
      have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' P)
      rw [Module.finrank_pi, Fintype.card_fin, hkerP] at h
      change m + m = n at h; omega
    have hm2 : 2 ≤ m := by omega
    -- Decompose `U = UP ⊕ UQ` where `UP = {X ∈ U | X * P = X}`, `UQ = {X ∈ U | X * P = 0}`
    let rP : Module.End ℂ U :=
      { toFun := fun X => ⟨X.1 * P, hA0_U P hPA X.1 X.2⟩
        map_add' := fun X Y => Subtype.ext (add_mul _ _ _)
        map_smul' := fun c X => Subtype.ext (Matrix.smul_mul _ _ _) }
    have hrP_ne0 : LinearMap.range rP ≠ ⊥ := by
      intro hbot
      apply hP_ne0
      have h : φ ⟨P, hPA⟩ = 0 := by
        ext i j
        have hi : rP (bU i) = 0 := (Submodule.eq_bot_iff _).mp hbot _ ⟨bU i, rfl⟩
        rw [hφ_def]; change bU.repr (rP (bU i)) j = 0
        rw [hi, map_zero, Finsupp.zero_apply]
      exact congrArg Subtype.val (hφ_inj (h.trans (map_zero φ).symm))
    have hrP_ker_ne0 : LinearMap.ker rP ≠ ⊥ := by
      intro hbot
      apply hP_ne1
      have h : φ ⟨1 - P, A0.sub_mem A0.one_mem hPA⟩ = 0 := by
        ext i j
        have hi : rP ⟨(bU i).1 * (1 - P), hA0_U _ (A0.sub_mem A0.one_mem hPA) _ (bU i).2⟩ = 0 :=
          Subtype.ext (by
            change (bU i).1 * (1 - P) * P = 0
            rw [Matrix.mul_assoc, sub_mul, one_mul, hP_idem, sub_self, mul_zero])
        have hz := (Submodule.eq_bot_iff _).mp hbot _ hi
        rw [hφ_def]; change bU.repr _ j = 0; rw [hz, map_zero, Finsupp.zero_apply]
      exact (sub_eq_zero.mp (congrArg Subtype.val (hφ_inj (h.trans (map_zero φ).symm)))).symm
    have hrP_dim : Module.finrank ℂ (LinearMap.range rP) = 1 ∧
        Module.finrank ℂ (LinearMap.ker rP) = 1 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker rP
      have h2 : 0 < Module.finrank ℂ (LinearMap.range rP) :=
        Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hrP_ne0)
      have h3 : 0 < Module.finrank ℂ (LinearMap.ker rP) :=
        Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hrP_ker_ne0)
      omega
    obtain ⟨bP, hbP, hbPo⟩ := exists_mat_onb 1 ((LinearMap.range rP).map U.subtype)
      (by rw [Submodule.finrank_map_subtype_eq, hrP_dim.1])
    obtain ⟨bQ, hbQ, hbQo⟩ := exists_mat_onb 1 ((LinearMap.ker rP).map U.subtype)
      (by rw [Submodule.finrank_map_subtype_eq, hrP_dim.2])
    have hbP_fix : bP 0 * P = bP 0 := by
      rcases hbP 0 with ⟨_, ⟨X, rfl⟩, hXeq⟩
      rw [← hXeq]; change X.1 * P * P = X.1 * P; rw [Matrix.mul_assoc, hP_idem]
    have hbQ_zero : bQ 0 * P = 0 := by
      rcases hbQ 0 with ⟨X, hX, hXeq⟩
      rw [← hXeq]; exact congrArg Subtype.val hX
    have hbPQ_orth : matIP (bP 0) (bQ 0) = 0 := by
      rw [← hbP_fix]
      simp only [matIP, Matrix.conjTranspose_mul, hP_herm]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hbQ_zero, zero_mul, Matrix.trace_zero]
    let B1 : Fin 2 → CMat n n := ![bP 0, bQ 0]
    have hB1U : ∀ i, B1 i ∈ U := fun i => by
      fin_cases i
      · rcases hbP 0 with ⟨X, _, hXeq⟩; simp [B1, ← hXeq]
      · rcases hbQ 0 with ⟨X, _, hXeq⟩; simp [B1, ← hXeq]
    have hB1o : ∀ i j, matIP (B1 i) (B1 j) = if i = j then 1 else 0 := fun i j => by
      fin_cases i <;> fin_cases j
      · simpa [B1] using hbPo 0 0
      · simpa [B1] using hbPQ_orth
      · have := congrArg star hbPQ_orth
        rw [matIP_conj_symm, star_zero] at this
        simpa [B1] using this
      · simpa [B1] using hbQo 0 0
    obtain ⟨hR1, hL1⟩ := irred_two_dim_parseval ha hb hUinv hB1U hB1o hUdim
    let A1 : CMat n n := s • bP 0
    let Q1 : CMat n n := s • bQ 0
    have hA1P : A1 * P = A1 := by simp [A1, hbP_fix]
    have hQ1P : Q1 * P = 0 := by simp [Q1, hbQ_zero]
    have hA1A1 : A1ᴴ * A1 = P := by
      have h1 : (A1ᴴ * A1 + Q1ᴴ * Q1) * P = 1 * P := congrArg (· * P) hR1
      rwa [add_mul, Matrix.mul_assoc, hA1P, Matrix.mul_assoc, hQ1P, mul_zero, add_zero,
        one_mul] at h1
    have hQ1Q1 : Q1ᴴ * Q1 = 1 - P := by
      have : A1ᴴ * A1 + Q1ᴴ * Q1 = 1 := hR1
      rw [hA1A1] at this
      exact eq_sub_of_add_eq' this
    let PL : CMat n n := A1 * A1ᴴ
    have hPL_idem : PL * PL = PL := by
      calc A1 * A1ᴴ * (A1 * A1ᴴ) = A1 * (A1ᴴ * A1) * A1ᴴ := by simp only [Matrix.mul_assoc]
        _ = PL := by rw [hA1A1, hA1P]
    have h1PL : 1 - PL = Q1 * Q1ᴴ := (eq_sub_of_add_eq' hL1).symm
    have hA1ne : A1 ≠ 0 := fun h => by
      rw [h, mul_zero] at hA1A1; exact hP_ne0 hA1A1.symm
    have hQ1ne : Q1 ≠ 0 := fun h => by
      rw [h, mul_zero] at hQ1Q1; exact hP_ne1 (sub_eq_zero.mp hQ1Q1.symm).symm
    have hrkPL : Module.finrank ℂ (LinearMap.range (Matrix.toLin' PL)) = m := by
      -- `A1` restricts to an isomorphism `range P ≃ₗ range PL` (inverse `A1^H`)
      let e : LinearMap.range (Matrix.toLin' P) ≃ₗ[ℂ] LinearMap.range (Matrix.toLin' PL) :=
        { toFun := fun v => ⟨A1 *ᵥ v.1, by
            rcases v.2 with ⟨u, hu⟩; rw [← hu]
            refine ⟨A1 *ᵥ u, ?_⟩
            simp only [PL, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
            rw [Matrix.mul_assoc, hA1A1, hA1P]⟩
          map_add' := fun a b => Subtype.ext (Matrix.mulVec_add _ a.1 b.1)
          map_smul' := fun c a => Subtype.ext (Matrix.mulVec_smul _ c a.1)
          invFun := fun w => ⟨A1ᴴ *ᵥ w.1, by
            rcases w.2 with ⟨u, hu⟩; rw [← hu]
            refine ⟨A1ᴴ *ᵥ u, ?_⟩
            simp only [PL, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
            rw [← Matrix.mul_assoc, hA1A1]⟩
          left_inv := fun v => Subtype.ext (by
            rcases v.2 with ⟨u, hu⟩; dsimp only; rw [← hu]
            simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec]
            rw [← Matrix.mul_assoc, hA1A1, hP_idem])
          right_inv := fun w => Subtype.ext (by
            rcases w.2 with ⟨u, hu⟩; dsimp only; rw [← hu]
            simp only [PL, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
            have : A1 * (A1ᴴ * (A1 * A1ᴴ)) = A1 * A1ᴴ := by
              calc A1 * (A1ᴴ * (A1 * A1ᴴ)) = (A1 * A1ᴴ) * (A1 * A1ᴴ) := by
                    simp only [Matrix.mul_assoc]
                _ = A1 * A1ᴴ := hPL_idem
            rw [this]) }
      exact (LinearEquiv.finrank_eq e).symm
    have hkerPL : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' PL)) = m := by
      have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' PL)
      have hfn : Module.finrank ℂ (CVec n) = n := by rw [Module.finrank_pi, Fintype.card_fin]
      rw [hfn, hrkPL] at h; omega
    have hUP_line : ∀ Z ∈ U, Z * P = Z → ∃ c : ℂ, Z = c • A1 := by
      intro Z hZ hZP
      have hm : Z ∈ (LinearMap.range rP).map U.subtype :=
        ⟨⟨Z, hZ⟩, ⟨⟨Z, hZ⟩, Subtype.ext hZP⟩, rfl⟩
      have hex := mat_onb_expand hbP hbPo
        (by rw [Submodule.finrank_map_subtype_eq, hrP_dim.1]) hm
      simp only [Fin.sum_univ_one] at hex
      exact ⟨matIP (bP 0) Z * s⁻¹, by
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ hs_ne, mul_one]; exact hex⟩
    have hUQ_line : ∀ Z ∈ U, Z * P = 0 → ∃ c : ℂ, Z = c • Q1 := by
      intro Z hZ hZP
      have hm : Z ∈ (LinearMap.ker rP).map U.subtype :=
        ⟨⟨Z, hZ⟩, Subtype.ext hZP, rfl⟩
      have hex := mat_onb_expand hbQ hbQo
        (by rw [Submodule.finrank_map_subtype_eq, hrP_dim.2]) hm
      simp only [Fin.sum_univ_one] at hex
      exact ⟨matIP (bQ 0) Z * s⁻¹, by
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ hs_ne, mul_one]; exact hex⟩
    have hA1_ip : matIP A1 A1 ≠ 0 := matIP_self_eq_zero.not.mpr hA1ne
    have hAQ_ip : matIP Q1 Q1 = matIP A1 A1 := by
      simp [A1, Q1, matIP_smul_left, matIP_smul_right, hbPo, hbQo]
    -- Build the invariant subspace `Sp = {Y | PL * Y = Y * P}` of dimension `2 * m^2`
    let Sp : Submodule ℂ (CMat n n) :=
      { carrier := {Y | PL * Y = Y * P}
        zero_mem' := by simp
        add_mem' := fun {Y1 Y2} h1 h2 => by
          change PL * (Y1 + Y2) = (Y1 + Y2) * P; rw [mul_add, add_mul, h1, h2]
        smul_mem' := fun c Y hY => by
          change PL * (c • Y) = (c • Y) * P; rw [Matrix.mul_smul, Matrix.smul_mul, hY] }
    have hSp_dim : Module.finrank ℂ Sp = 2 * m ^ 2 := by
      have h := finrank_intertwiner_proj PL P hPL_idem hP_idem
      change Module.finrank ℂ Sp = _ at h
      rw [h, hrkPL, hkerP, hkerPL]
      change m * m + m * m = 2 * m ^ 2; ring
    have hSp_inv : ∀ g : G, ∀ Y ∈ Sp, matAct (ρa g) (ρb g) Y ∈ Sp := by
      intro g Y hY
      have hYeq : PL * Y = Y * P := hY
      have hA1_conj : (ρa g : CMat n n) * PL * (ρa g : CMat n n)ᴴ =
          matAct (ρa g) (ρb g) A1 * (matAct (ρa g) (ρb g) A1)ᴴ := by
        simp only [PL, matAct, Matrix.conjTranspose_mul, conjTranspose_transpose_eq_map_star]
        calc (ρa g : CMat n n) * (A1 * A1ᴴ) * (ρa g : CMat n n)ᴴ
            = (ρa g : CMat n n) * A1 *
              ((ρb g : CMat n n)ᵀ * (ρb g : CMat n n).map star) * A1ᴴ * (ρa g : CMat n n)ᴴ := by
              rw [unitary_transpose_mul_map_star (ρb g), mul_one]; simp only [Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.mul_assoc]
      rcases hP_dich g with hfix | hswap
      · have hPr : (ρb g : CMat n n)ᵀ * P = P * (ρb g : CMat n n)ᵀ := by
          have h1 := congrArg ((ρb g : CMat n n)ᵀ * ·) hfix
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, unitary_transpose_mul_map_star (ρb g),
            one_mul] at h1
          exact h1.symm
        obtain ⟨c, hc⟩ := hUP_line (matAct (ρa g) (ρb g) A1) (hUinv g A1 (U.smul_mem s (hB1U 0)))
          (by simp only [matAct, Matrix.mul_assoc, hPr]; rw [← Matrix.mul_assoc A1, hA1P])
        have hc1 : c * star c = 1 := by
          rw [mul_comm]
          have h1 := matIP_matAct (ρa g) (ρb g) A1 A1
          rw [hc, matIP_smul_left, matIP_smul_right, ← mul_assoc] at h1
          exact mul_right_cancel₀ hA1_ip (by simpa using h1)
        have hPLr : PL * (ρa g : CMat n n) = (ρa g : CMat n n) * PL := by
          have h1 : (ρa g : CMat n n) * PL * (ρa g : CMat n n)ᴴ = PL := by
            rw [hA1_conj, hc, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul, hc1, one_smul]
          have := congrArg (· * (ρa g : CMat n n)) h1
          simpa [Matrix.mul_assoc, unitary_conj_mul (ρa g)] using this.symm
        change PL * ((ρa g : CMat n n) * Y * (ρb g : CMat n n)ᵀ) =
          (ρa g : CMat n n) * Y * (ρb g : CMat n n)ᵀ * P
        calc PL * ((ρa g : CMat n n) * Y * (ρb g : CMat n n)ᵀ)
            = (PL * (ρa g : CMat n n)) * Y * (ρb g : CMat n n)ᵀ := by simp only [Matrix.mul_assoc]
          _ = (ρa g : CMat n n) * (PL * Y) * (ρb g : CMat n n)ᵀ := by
              rw [hPLr]; simp only [Matrix.mul_assoc]
          _ = (ρa g : CMat n n) * Y * (ρb g : CMat n n)ᵀ * P := by
              rw [hYeq]; simp only [Matrix.mul_assoc, hPr]
      · have hPr : (ρb g : CMat n n)ᵀ * P = (1 - P) * (ρb g : CMat n n)ᵀ := by
          have h1 := congrArg (· * (ρb g : CMat n n)ᵀ) hswap
          have h2 := congrArg ((ρb g : CMat n n)ᵀ * ·) hswap
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, unitary_transpose_mul_map_star (ρb g),
            one_mul, mul_sub, mul_one] at h2
          have h3 : (ρb g : CMat n n)ᵀ * P = (ρb g : CMat n n)ᵀ - P * (ρb g : CMat n n)ᵀ :=
            eq_sub_of_add_eq' (eq_add_of_sub_eq h2.symm).symm
          rw [h3, sub_mul, one_mul]
        obtain ⟨c, hc⟩ := hUQ_line (matAct (ρa g) (ρb g) A1) (hUinv g A1 (U.smul_mem s (hB1U 0)))
          (by
            simp only [matAct, Matrix.mul_assoc, hPr]
            rw [← Matrix.mul_assoc A1, mul_sub, mul_one, hA1P, sub_self, zero_mul, mul_zero])
        have hc1 : c * star c = 1 := by
          rw [mul_comm]
          have h1 := matIP_matAct (ρa g) (ρb g) A1 A1
          rw [hc, matIP_smul_left, matIP_smul_right, hAQ_ip, ← mul_assoc] at h1
          exact mul_right_cancel₀ hA1_ip (by simpa using h1)
        have hPLr : PL * (ρa g : CMat n n) = (ρa g : CMat n n) * (1 - PL) := by
          have h1 : (ρa g : CMat n n) * PL * (ρa g : CMat n n)ᴴ = 1 - PL := by
            rw [hA1_conj, hc, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul, hc1, one_smul, h1PL]
          have h2 := congrArg (· * (ρa g : CMat n n)) h1
          rw [Matrix.mul_assoc, unitary_conj_mul (ρa g), mul_one] at h2
          have h3 : (ρa g : CMat n n) * PL = (ρa g : CMat n n) - PL * (ρa g : CMat n n) := by
            rw [h2, sub_mul, one_mul]
          have h4 : PL * (ρa g : CMat n n) = (ρa g : CMat n n) - (ρa g : CMat n n) * PL :=
            eq_sub_of_add_eq' (eq_add_of_sub_eq h3.symm).symm
          rw [h4, mul_sub, mul_one]
        change PL * ((ρa g : CMat n n) * Y * (ρb g : CMat n n)ᵀ) =
          (ρa g : CMat n n) * Y * (ρb g : CMat n n)ᵀ * P
        calc PL * ((ρa g : CMat n n) * Y * (ρb g : CMat n n)ᵀ)
            = (PL * (ρa g : CMat n n)) * Y * (ρb g : CMat n n)ᵀ := by simp only [Matrix.mul_assoc]
          _ = (ρa g : CMat n n) * ((1 - PL) * Y) * (ρb g : CMat n n)ᵀ := by
              rw [hPLr]; simp only [Matrix.mul_assoc]
          _ = (ρa g : CMat n n) * (Y * (1 - P)) * (ρb g : CMat n n)ᵀ := by
              congr 2; rw [sub_mul, one_mul, mul_sub, mul_one, hYeq]
          _ = (ρa g : CMat n n) * Y * (ρb g : CMat n n)ᵀ * P := by
              simp only [Matrix.mul_assoc, hPr]
    have hSp_lt : Module.finrank ℂ Sp < n ^ 2 - 2 := by
      rw [hSp_dim, hnm]
      have : 2 * m ^ 2 + 2 < (2 * m) ^ 2 := by nlinarith
      omega
    have hSp_le : Module.finrank ℂ Sp ≤ 2 :=
      hUdim ▸ Submodule.finrank_mono (hlow Sp hSp_inv hSp_lt)
    rw [hSp_dim] at hSp_le
    nlinarith

private noncomputable def rightActionAlgHom {n : ℕ} {U : Submodule ℂ (CMat n n)}
    (A0 : Subalgebra ℂ (CMat n n)) (hA0_U : ∀ Y ∈ A0, ∀ X ∈ U, X * Y ∈ U)
    (bU : Module.Basis (Fin 2) ℂ U) : A0 →ₐ[ℂ] CMat 2 2 where
  toFun Y := Matrix.of fun i j => bU.repr ⟨(bU i).1 * Y.1, hA0_U Y.1 Y.2 (bU i).1 (bU i).2⟩ j
  map_one' := by
    ext i j
    have h1 : (⟨(bU i).1 * (1 : A0).1, hA0_U _ A0.one_mem _ (bU i).2⟩ : U) = bU i :=
      Subtype.ext (mul_one _)
    simp only [Matrix.of_apply, h1, bU.repr_self, Matrix.one_apply, Finsupp.single_apply]
  map_mul' Y1 Y2 := by
    ext i j
    have hi : (bU i).1 * Y1.1 =
        (bU.repr ⟨(bU i).1 * Y1.1, hA0_U Y1.1 Y1.2 (bU i).1 (bU i).2⟩ 0) • (bU 0).1 +
        (bU.repr ⟨(bU i).1 * Y1.1, hA0_U Y1.1 Y1.2 (bU i).1 (bU i).2⟩ 1) • (bU 1).1 := by
      have h := congrArg Subtype.val (bU.sum_repr ⟨(bU i).1 * Y1.1,
        hA0_U Y1.1 Y1.2 (bU i).1 (bU i).2⟩)
      simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul] at h
      exact h.symm
    let c0 := bU.repr ⟨(bU i).1 * Y1.1, hA0_U Y1.1 Y1.2 (bU i).1 (bU i).2⟩ 0
    let c1 := bU.repr ⟨(bU i).1 * Y1.1, hA0_U Y1.1 Y1.2 (bU i).1 (bU i).2⟩ 1
    let u0 : U := ⟨(bU 0).1 * Y2.1, hA0_U Y2.1 Y2.2 (bU 0).1 (bU 0).2⟩
    let u1 : U := ⟨(bU 1).1 * Y2.1, hA0_U Y2.1 Y2.2 (bU 1).1 (bU 1).2⟩
    have h1 : (⟨(bU i).1 * (Y1.1 * Y2.1),
        hA0_U (Y1.1 * Y2.1) (A0.mul_mem Y1.2 Y2.2) (bU i).1 (bU i).2⟩ : U) =
        c0 • u0 + c1 • u1 := Subtype.ext (by
      change (bU i).1 * (Y1.1 * Y2.1) = c0 • ((bU 0).1 * Y2.1) + c1 • ((bU 1).1 * Y2.1)
      rw [← Matrix.mul_assoc, hi, add_mul, Matrix.smul_mul, Matrix.smul_mul])
    simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
    change bU.repr ⟨(bU i).1 * (Y1.1 * Y2.1), _⟩ j = _
    rw [h1, map_add, map_smul, map_smul]
    simp [c0, c1, u0, u1, smul_eq_mul]
  map_zero' := by
    ext i j
    have hz : (⟨(bU i).1 * (0 : A0).1, hA0_U _ A0.zero_mem _ (bU i).2⟩ : U) = 0 :=
      Subtype.ext (mul_zero _)
    simp only [Matrix.of_apply, Matrix.zero_apply]; rw [hz, map_zero]; rfl
  map_add' Y1 Y2 := by
    ext i j
    have ha' : (⟨(bU i).1 * (Y1 + Y2).1, hA0_U _ (Y1 + Y2).2 _ (bU i).2⟩ : U) =
        ⟨(bU i).1 * Y1.1, hA0_U _ Y1.2 _ (bU i).2⟩ +
        ⟨(bU i).1 * Y2.1, hA0_U _ Y2.2 _ (bU i).2⟩ := Subtype.ext (mul_add _ _ _)
    simp only [Matrix.of_apply, Matrix.add_apply]; rw [ha', map_add]; rfl
  commutes' c := by
    ext i j
    have hc' : (⟨(bU i).1 * (algebraMap ℂ A0 c).1,
        hA0_U _ (A0.algebraMap_mem c) _ (bU i).2⟩ : U) = c • bU i :=
      Subtype.ext (by simp [Algebra.algebraMap_eq_smul_one])
    have hrhs : (algebraMap ℂ (CMat 2 2) c) i j = (c • (1 : CMat 2 2)) i j := by
      rw [Algebra.algebraMap_eq_smul_one]
    rw [hrhs]
    change bU.repr ⟨(bU i).1 * (algebraMap ℂ A0 c).1, _⟩ j = (c • (1 : CMat 2 2)) i j
    rw [hc', map_smul, bU.repr_self]
    simp [Matrix.one_apply, Finsupp.single_apply]

private lemma no_codim_two_irred_case2 {G : Type*} [Group G] {n : ℕ} (hn : 3 ≤ n)
    {ρa ρb : G →* Matrix.unitaryGroup (Fin n) ℂ}
    (ha : IsMatIrred ρa) (hb : IsMatIrred ρb)
    {U : Submodule ℂ (CMat n n)} (hUdim : Module.finrank ℂ U = 2)
    (hUinv : ∀ g : G, ∀ X ∈ U, matAct (ρa g) (ρb g) X ∈ U)
    (hlow : ∀ S : Submodule ℂ (CMat n n),
      (∀ g : G, ∀ Z ∈ S, matAct (ρa g) (ρb g) Z ∈ S) →
      Module.finrank ℂ S < n ^ 2 - 2 → S ≤ U) : False := by
  obtain ⟨B0, hBU, hBo⟩ := exists_mat_onb 2 U hUdim
  have hpar := irred_two_dim_parseval ha hb hUinv hBU hBo hUdim
  let s : ℂ := ((Real.sqrt ((n : ℝ) / 2) : ℝ) : ℂ)
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ne_of_gt (Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num))))
  let A : CMat n n := s • B0 0
  let B : CMat n n := s • B0 1
  have hRpar : Aᴴ * A + Bᴴ * B = 1 := hpar.1
  have hLpar : A * Aᴴ + B * Bᴴ = 1 := hpar.2
  have hAU : A ∈ U := U.smul_mem s (hBU 0)
  have hBU' : B ∈ U := U.smul_mem s (hBU 1)
  have hAB_li : LinearIndependent ℂ (![A, B] : Fin 2 → CMat n n) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : (g 0 * s) • B0 0 + (g 1 * s) • B0 1 = 0 := by
      simpa [A, B, Fin.sum_univ_two, smul_smul] using hg
    have hli0 := Fintype.linearIndependent_iff.mp (mat_onb_li hBo) ![g 0 * s, g 1 * s]
      (by simpa [Fin.sum_univ_two] using h0)
    intro i
    fin_cases i
    · exact (mul_eq_zero.mp (hli0 0)).resolve_right hs_ne
    · exact (mul_eq_zero.mp (hli0 1)).resolve_right hs_ne
  have hUspan : Submodule.span ℂ ({A, B} : Set (CMat n n)) = U := by
    have hrng : Set.range (![A, B] : Fin 2 → CMat n n) = {A, B} := by
      ext Z
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [← hrng]
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
    · rw [finrank_span_eq_card hAB_li, Fintype.card_fin, hUdim]
  -- Traceless right subspace `VR = span {A^H A - B^H B, A^H B, B^H A}`
  let R1 : CMat n n := Aᴴ * A - Bᴴ * B
  let R2 : CMat n n := Aᴴ * B
  let R3 : CMat n n := Bᴴ * A
  let VR : Submodule ℂ (CMat n n) := Submodule.span ℂ ({R1, R2, R3} : Set (CMat n n))
  have hVR_inv : ∀ g : G, ∀ Y ∈ VR,
      ((ρb g : CMat n n).map star) * Y * (ρb g : CMat n n)ᵀ ∈ VR := by
    intro g Y hY
    -- Expand `matAct (ρa g) (ρb g)` on `A, B`
    have hAact : ∃ u00 u10 : ℂ, matAct (ρa g) (ρb g) A = u00 • A + u10 • B := by
      have hm : matAct (ρa g) (ρb g) A ∈ Submodule.span ℂ ({A, B} : Set (CMat n n)) := by
        rw [hUspan]; exact hUinv g A hAU
      rcases Submodule.mem_span_pair.mp hm with ⟨a, b, hab⟩
      exact ⟨a, b, hab.symm⟩
    have hBact : ∃ u01 u11 : ℂ, matAct (ρa g) (ρb g) B = u01 • A + u11 • B := by
      have hm : matAct (ρa g) (ρb g) B ∈ Submodule.span ℂ ({A, B} : Set (CMat n n)) := by
        rw [hUspan]; exact hUinv g B hBU'
      rcases Submodule.mem_span_pair.mp hm with ⟨a, b, hab⟩
      exact ⟨a, b, hab.symm⟩
    rcases hAact with ⟨u00, u10, huA⟩
    rcases hBact with ⟨u01, u11, huB⟩
    have hss_pos : star s * s ≠ 0 := mul_ne_zero (star_ne_zero.mpr hs_ne) hs_ne
    have hAA_ip : matIP A A = star s * s := by
      rw [matIP_smul_left, matIP_smul_right, hBo 0 0]; simp
    have hBB_ip : matIP B B = star s * s := by
      rw [matIP_smul_left, matIP_smul_right, hBo 1 1]; simp
    have hAB_ip : matIP A B = 0 := by simp [A, B, matIP_smul_left, matIP_smul_right, hBo]
    have hBA_ip : matIP B A = 0 := by simp [A, B, matIP_smul_left, matIP_smul_right, hBo]
    -- `u` is unitary (`u^H u = 1`)
    have hu00 : star u00 * u00 + star u10 * u10 = 1 := by
      have h1 := matIP_matAct (ρa g) (ρb g) A A
      simp only [huA, matIP_add_left, matIP_add_right, matIP_smul_left, matIP_smul_right,
        hAA_ip, hBB_ip, hAB_ip, hBA_ip] at h1
      apply mul_right_cancel₀ hss_pos
      linear_combination h1
    have hu11 : star u01 * u01 + star u11 * u11 = 1 := by
      have h1 := matIP_matAct (ρa g) (ρb g) B B
      simp only [huB, matIP_add_left, matIP_add_right, matIP_smul_left, matIP_smul_right,
        hAA_ip, hBB_ip, hAB_ip, hBA_ip] at h1
      apply mul_right_cancel₀ hss_pos
      linear_combination h1
    have hu01 : star u00 * u01 + star u10 * u11 = 0 := by
      have h1 := matIP_matAct (ρa g) (ρb g) A B
      simp only [huA, huB, matIP_add_left, matIP_add_right, matIP_smul_left, matIP_smul_right,
        hAA_ip, hBB_ip, hAB_ip, hBA_ip] at h1
      apply mul_right_cancel₀ hss_pos
      linear_combination h1
    let u : CMat 2 2 := ![![u00, u01], ![u10, u11]]
    have huHu : uᴴ * u = 1 := by
      ext i j
      change ∑ k : Fin 2, star (u k i) * u k j = if i = j then 1 else 0
      fin_cases i <;> fin_cases j
      · simpa [u, Fin.sum_univ_two] using hu00
      · simpa [u, Fin.sum_univ_two] using hu01
      · have hst := congrArg star hu01
        simp only [star_add, star_mul, star_star, star_zero] at hst
        simp only [u, Fin.sum_univ_two, Fin.mk_one, Fin.zero_eta, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_ne_zero, ↓reduceIte]
        linear_combination hst
      · simpa [u, Fin.sum_univ_two] using hu11
    have hdiff : star u00 * u00 - star u01 * u01 = star u11 * u11 - star u10 * u10 := by
      linear_combination hu00 - hu11
    have hpair : ∀ X Z : CMat n n,
        ((ρb g : CMat n n).map star) * (Xᴴ * Z) * (ρb g : CMat n n)ᵀ =
          (matAct (ρa g) (ρb g) X)ᴴ * (matAct (ρa g) (ρb g) Z) := fun X Z => by
      simp only [matAct, Matrix.conjTranspose_mul, conjTranspose_transpose_eq_map_star]
      calc (ρb g : CMat n n).map star * (Xᴴ * Z) * (ρb g : CMat n n)ᵀ
          = (ρb g : CMat n n).map star * Xᴴ *
            ((ρa g : CMat n n)ᴴ * (ρa g : CMat n n)) * Z * (ρb g : CMat n n)ᵀ := by
            rw [unitary_conj_mul (ρa g), mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    have hR1m : R1 ∈ VR := Submodule.subset_span (by simp)
    have hR2m : R2 ∈ VR := Submodule.subset_span (by simp)
    have hR3m : R3 ∈ VR := Submodule.subset_span (by simp)
    refine Submodule.span_induction ?_ (by simp)
      (fun P Q _ _ hP hQ => by rw [mul_add, add_mul]; exact VR.add_mem hP hQ)
      (fun c P _ hP => by rw [Matrix.mul_smul, Matrix.smul_mul]; exact VR.smul_mem c hP) hY
    rintro _ (rfl | rfl | rfl)
    · have heq : (ρb g : CMat n n).map star * R1 * (ρb g : CMat n n)ᵀ =
          (star u00 * u00 - star u01 * u01) • R1 +
          (star u00 * u10 - star u01 * u11) • R2 +
          (star u10 * u00 - star u11 * u01) • R3 := by
        simp only [R1, R2, R3, mul_sub, sub_mul, hpair, huA, huB, Matrix.conjTranspose_add,
          Matrix.conjTranspose_smul, mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, smul_sub]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination (Bᴴ * B) i j * hdiff
      rw [heq]
      exact VR.add_mem (VR.add_mem (VR.smul_mem _ hR1m) (VR.smul_mem _ hR2m))
        (VR.smul_mem _ hR3m)
    · have heq : (ρb g : CMat n n).map star * R2 * (ρb g : CMat n n)ᵀ =
          (star u00 * u01) • R1 + (star u00 * u11) • R2 + (star u10 * u01) • R3 := by
        simp only [R1, R2, R3, hpair, huA, huB, Matrix.conjTranspose_add,
          Matrix.conjTranspose_smul, mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, smul_sub]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination (Bᴴ * B) i j * hu01
      rw [heq]
      exact VR.add_mem (VR.add_mem (VR.smul_mem _ hR1m) (VR.smul_mem _ hR2m))
        (VR.smul_mem _ hR3m)
    · have heq : (ρb g : CMat n n).map star * R3 * (ρb g : CMat n n)ᵀ =
          (star u01 * u00) • R1 + (star u01 * u10) • R2 + (star u11 * u00) • R3 := by
        have hu10 : star u01 * u00 + star u11 * u10 = 0 := by
          have hst := congrArg star hu01
          simp only [star_add, star_mul, star_star, star_zero] at hst
          linear_combination hst
        simp only [R1, R2, R3, hpair, huA, huB, Matrix.conjTranspose_add,
          Matrix.conjTranspose_smul, mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, smul_sub]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination (Bᴴ * B) i j * hu10
      rw [heq]
      exact VR.add_mem (VR.add_mem (VR.smul_mem _ hR1m) (VR.smul_mem _ hR2m))
        (VR.smul_mem _ hR3m)
  -- `VR` is nonzero and traceless
  have hVR_ne : ∃ Y0 ∈ VR, Y0 ≠ 0 ∧ Y0.trace = 0 := by
    have hAA_tr : (Aᴴ * A).trace = star s * s := by
      change matIP A A = _; rw [matIP_smul_left, matIP_smul_right, hBo 0 0]; simp
    have hBB_tr : (Bᴴ * B).trace = star s * s := by
      change matIP B B = _; rw [matIP_smul_left, matIP_smul_right, hBo 1 1]; simp
    have htr1 : R1.trace = 0 := by rw [Matrix.trace_sub, hAA_tr, hBB_tr, sub_self]
    have htr2 : R2.trace = 0 := by
      change matIP A B = 0; rw [matIP_smul_left, matIP_smul_right, hBo 0 1]; simp
    by_cases h1 : R1 ≠ 0
    · exact ⟨R1, Submodule.subset_span (by simp), h1, htr1⟩
    · have hR1z : Aᴴ * A = Bᴴ * B := sub_eq_zero.mp (not_not.mp h1)
      have hAAhalf : Aᴴ * ((2 : ℂ) • A) = 1 := by
        rw [Matrix.mul_smul, two_smul, ← hRpar, hR1z]
      have hinv : ((2 : ℂ) • A) * Aᴴ = 1 := mul_eq_one_comm.mp hAAhalf
      have hR2ne : R2 ≠ 0 := by
        intro h2
        have h2' : Aᴴ * B = 0 := h2
        have hB0 : B = 0 := by
          calc B = (((2 : ℂ) • A) * Aᴴ) * B := by rw [hinv, Matrix.one_mul]
            _ = ((2 : ℂ) • A) * (Aᴴ * B) := by rw [Matrix.mul_assoc]
            _ = 0 := by rw [h2', Matrix.mul_zero]
        have htr0 : (Bᴴ * B).trace = 0 := by rw [hB0, Matrix.mul_zero, Matrix.trace_zero]
        exact mul_ne_zero (star_ne_zero.mpr hs_ne) hs_ne (hBB_tr.symm.trans htr0)
      exact ⟨R2, Submodule.subset_span (by simp), hR2ne, htr2⟩
  -- Build `S = span {X * Y : X ∈ {A, B}, Y ∈ {R1, R2, R3}}` of finrank ≤ 6 < 7 ≤ n^2 - 2
  let gen6 : Fin 6 → CMat n n := ![A * R1, A * R2, A * R3, B * R1, B * R2, B * R3]
  let S6 : Submodule ℂ (CMat n n) := Submodule.span ℂ (Set.range gen6)
  have hmul_mem : ∀ X ∈ U, ∀ Y ∈ VR, X * Y ∈ S6 := by
    intro X hX Y hY
    rw [← hUspan] at hX
    rcases Submodule.mem_span_pair.mp hX with ⟨a, b, rfl⟩
    refine Submodule.span_induction ?_ (by simp)
      (fun P Q _ _ hP hQ => by rw [mul_add]; exact S6.add_mem hP hQ)
      (fun c P _ hP => by rw [Matrix.mul_smul]; exact S6.smul_mem c hP) hY
    have hg : ∀ i : Fin 6, gen6 i ∈ S6 := fun i =>
      Submodule.subset_span (Set.mem_range_self i)
    rintro _ (rfl | rfl | rfl)
    · rw [Matrix.add_mul, Matrix.smul_mul a A, Matrix.smul_mul b B]
      exact S6.add_mem (S6.smul_mem a (hg 0)) (S6.smul_mem b (hg 3))
    · rw [Matrix.add_mul, Matrix.smul_mul a A, Matrix.smul_mul b B]
      exact S6.add_mem (S6.smul_mem a (hg 1)) (S6.smul_mem b (hg 4))
    · rw [Matrix.add_mul, Matrix.smul_mul a A, Matrix.smul_mul b B]
      exact S6.add_mem (S6.smul_mem a (hg 2)) (S6.smul_mem b (hg 5))
  have hS6_inv : ∀ g : G, ∀ Z ∈ S6, matAct (ρa g) (ρb g) Z ∈ S6 := by
    intro g Z hZ
    refine Submodule.span_induction ?_ (by simp [matAct])
      (fun P Q _ _ hP hQ => by
        have : matAct (ρa g) (ρb g) (P + Q) =
            matAct (ρa g) (ρb g) P + matAct (ρa g) (ρb g) Q := by simp [matAct, mul_add, add_mul]
        rw [this]; exact S6.add_mem hP hQ)
      (fun c P _ hP => by
        have : matAct (ρa g) (ρb g) (c • P) = c • matAct (ρa g) (ρb g) P := by
          simp [matAct]
        rw [this]; exact S6.smul_mem c hP) hZ
    have hfac : ∀ X ∈ U, ∀ Y ∈ VR, matAct (ρa g) (ρb g) (X * Y) ∈ S6 := by
      intro X hX Y hY
      have heq : matAct (ρa g) (ρb g) (X * Y) =
          matAct (ρa g) (ρb g) X * ((ρb g : CMat n n).map star * Y * (ρb g : CMat n n)ᵀ) := by
        simp only [matAct]
        calc (ρa g : CMat n n) * (X * Y) * (ρb g : CMat n n)ᵀ
            = (ρa g : CMat n n) * X *
              ((ρb g : CMat n n)ᵀ * (ρb g : CMat n n).map star) * Y * (ρb g : CMat n n)ᵀ := by
              rw [unitary_transpose_mul_map_star (ρb g), mul_one]; simp only [Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [heq]
      exact hmul_mem _ (hUinv g X hX) _ (hVR_inv g Y hY)
    have hR1m : R1 ∈ VR := Submodule.subset_span (by simp)
    have hR2m : R2 ∈ VR := Submodule.subset_span (by simp)
    have hR3m : R3 ∈ VR := Submodule.subset_span (by simp)
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hfac A hAU R1 hR1m
    · exact hfac A hAU R2 hR2m
    · exact hfac A hAU R3 hR3m
    · exact hfac B hBU' R1 hR1m
    · exact hfac B hBU' R2 hR2m
    · exact hfac B hBU' R3 hR3m
  have hS6_lt : Module.finrank ℂ S6 < n ^ 2 - 2 := by
    have hle : Module.finrank ℂ S6 ≤ 6 := by
      have hlc : LinearMap.range (Fintype.linearCombination ℂ gen6) = S6 :=
        Fintype.range_linearCombination ℂ gen6
      rw [← hlc]
      simpa [Module.finrank_fin_fun] using
        LinearMap.finrank_range_le (Fintype.linearCombination ℂ gen6)
    have : 9 ≤ n ^ 2 := by nlinarith
    omega
  have hS6_le : S6 ≤ U := hlow S6 hS6_inv hS6_lt
  -- Unital star-subalgebra `A0` preserving `U` on the right and invariant under `conj(ρb)`
  let Astab : Subalgebra ℂ (CMat n n) :=
    { carrier := {Y | (∀ X ∈ U, X * Y ∈ U) ∧ (∀ X ∈ U, X * Yᴴ ∈ U)}
      one_mem' := by simp
      mul_mem' := fun {Y1 Y2} h1 h2 =>
        ⟨fun X hX => by rw [← Matrix.mul_assoc]; exact h2.1 _ (h1.1 X hX),
         fun X hX => by
           rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc]; exact h1.2 _ (h2.2 X hX)⟩
      zero_mem' := by simp
      add_mem' := fun {Y1 Y2} h1 h2 =>
        ⟨fun X hX => by rw [mul_add]; exact U.add_mem (h1.1 X hX) (h2.1 X hX),
         fun X hX => by
           rw [Matrix.conjTranspose_add, mul_add]; exact U.add_mem (h1.2 X hX) (h2.2 X hX)⟩
      algebraMap_mem' := fun c => by
        refine ⟨fun X hX => ?_, fun X hX => ?_⟩
        · rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one]
          exact U.smul_mem c hX
        · rw [Algebra.algebraMap_eq_smul_one, Matrix.conjTranspose_smul,
            Matrix.conjTranspose_one, Matrix.mul_smul, Matrix.mul_one]
          exact U.smul_mem (star c) hX }
  have hAstab_star : ∀ Y ∈ Astab, Yᴴ ∈ Astab := fun Y hY =>
    ⟨hY.2, by simpa using hY.1⟩
  have hVR_star : ∀ Y ∈ VR, Yᴴ ∈ VR := fun Y hY => by
    refine Submodule.span_induction ?_ (by simp)
      (fun P Q _ _ hP hQ => by rw [Matrix.conjTranspose_add]; exact VR.add_mem hP hQ)
      (fun c P _ hP => by rw [Matrix.conjTranspose_smul]; exact VR.smul_mem (star c) hP) hY
    rintro _ (rfl | rfl | rfl)
    · have : R1ᴴ = R1 := by simp [R1, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
      rw [this]; exact Submodule.subset_span (by simp)
    · have : R2ᴴ = R3 := by simp [R2, R3, Matrix.conjTranspose_mul]
      rw [this]; exact Submodule.subset_span (by simp)
    · have : R3ᴴ = R2 := by simp [R2, R3, Matrix.conjTranspose_mul]
      rw [this]; exact Submodule.subset_span (by simp)
  have hVR_le : (VR : Set (CMat n n)) ⊆ Astab := fun Y hY =>
    ⟨fun X hX => hS6_le (hmul_mem X hX Y hY),
     fun X hX => hS6_le (hmul_mem X hX Yᴴ (hVR_star Y hY))⟩
  let A0 : Subalgebra ℂ (CMat n n) := Algebra.adjoin ℂ (VR : Set (CMat n n))
  have hA0_le : A0 ≤ Astab := Algebra.adjoin_le hVR_le
  have hA0_U : ∀ Y ∈ A0, ∀ X ∈ U, X * Y ∈ U := fun Y hY => (hA0_le hY).1
  have hA0_star : ∀ Y ∈ A0, Yᴴ ∈ A0 := by
    intro Y hY
    refine Algebra.adjoin_induction
      (fun Z hZ => Algebra.subset_adjoin (hVR_star Z hZ))
      (fun c => by
        simpa [Algebra.algebraMap_eq_smul_one] using A0.algebraMap_mem (star c))
      (fun P Q _ _ hP hQ => by rw [Matrix.conjTranspose_add]; exact A0.add_mem hP hQ)
      (fun P Q _ _ hP hQ => by rw [Matrix.conjTranspose_mul]; exact A0.mul_mem hQ hP) hY
  have hA0_inv : ∀ g : G, ∀ Y ∈ A0,
      (ρb g : CMat n n).map star * Y * (ρb g : CMat n n)ᵀ ∈ A0 := by
    intro g Y hY
    refine Algebra.adjoin_induction
      (fun Z hZ => Algebra.subset_adjoin (hVR_inv g Z hZ))
      (fun c => by
        have heq : (ρb g : CMat n n).map star * (algebraMap ℂ (CMat n n) c) *
            (ρb g : CMat n n)ᵀ = algebraMap ℂ (CMat n n) c := by
          rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
            unitary_map_star_mul_transpose (ρb g)]
        rw [heq]; exact A0.algebraMap_mem c)
      (fun P Q _ _ hP hQ => by rw [mul_add, add_mul]; exact A0.add_mem hP hQ)
      (fun P Q _ _ hP hQ => by
        have : (ρb g : CMat n n).map star * (P * Q) * (ρb g : CMat n n)ᵀ =
            ((ρb g : CMat n n).map star * P * (ρb g : CMat n n)ᵀ) *
            ((ρb g : CMat n n).map star * Q * (ρb g : CMat n n)ᵀ) := by
          calc (ρb g : CMat n n).map star * (P * Q) * (ρb g : CMat n n)ᵀ
              = (ρb g : CMat n n).map star * P *
                ((ρb g : CMat n n)ᵀ * (ρb g : CMat n n).map star) * Q * (ρb g : CMat n n)ᵀ := by
                rw [unitary_transpose_mul_map_star (ρb g), mul_one]; simp only [Matrix.mul_assoc]
            _ = _ := by simp only [Matrix.mul_assoc]
        rw [this]; exact A0.mul_mem hP hQ) hY
  -- Faithful representation `φ : A0 →ₐ[ℂ] CMat 2 2` via `A * Y = φ(Y)_{00} A + φ(Y)_{01} B`
  let bU : Module.Basis (Fin 2) ℂ U :=
    Module.Basis.mk (v := ![⟨A, hAU⟩, ⟨B, hBU'⟩])
      (by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have := congrArg Subtype.val hg
        exact Fintype.linearIndependent_iff.mp hAB_li g
          (by simpa [Fin.sum_univ_two] using this))
      (by
        rintro ⟨X, hX⟩ _
        rw [← hUspan] at hX
        rcases Submodule.mem_span_pair.mp hX with ⟨a, b, rfl⟩
        refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨![a, b], ?_⟩
        apply Subtype.ext; simp [Fin.sum_univ_two])
  let φ : A0 →ₐ[ℂ] CMat 2 2 := rightActionAlgHom A0 hA0_U bU
  have hφ_apply : ∀ Y : A0,
      A * Y.1 = φ Y 0 0 • A + φ Y 0 1 • B ∧ B * Y.1 = φ Y 1 0 • A + φ Y 1 1 • B := by
    intro Y
    have h0 := congrArg Subtype.val (bU.sum_repr ⟨(bU 0).1 * Y.1, hA0_U Y.1 Y.2 _ (bU 0).2⟩)
    have h1 := congrArg Subtype.val (bU.sum_repr ⟨(bU 1).1 * Y.1, hA0_U Y.1 Y.2 _ (bU 1).2⟩)
    have hbU0 : (bU 0).1 = A := by simp [bU]
    have hbU1 : (bU 1).1 = B := by simp [bU]
    simp only [Fin.sum_univ_two, Submodule.coe_add, SetLike.val_smul] at h0 h1
    constructor
    · calc A * Y.1 = (bU 0).1 * Y.1 := by rw [hbU0]
        _ = φ Y 0 0 • (bU 0).1 + φ Y 0 1 • (bU 1).1 := h0.symm
        _ = φ Y 0 0 • A + φ Y 0 1 • B := by rw [hbU0, hbU1]
    · calc B * Y.1 = (bU 1).1 * Y.1 := by rw [hbU1]
        _ = φ Y 1 0 • (bU 0).1 + φ Y 1 1 • (bU 1).1 := h1.symm
        _ = φ Y 1 0 • A + φ Y 1 1 • B := by rw [hbU0, hbU1]
  have hφ_inj : Function.Injective φ := by
    intro Y1 Y2 h
    have hsub : φ (Y1 - Y2) = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨hA0, hB0⟩ := hφ_apply (Y1 - Y2)
    rw [hsub] at hA0 hB0
    simp only [Matrix.zero_apply, zero_smul, add_zero] at hA0 hB0
    apply Subtype.ext
    apply sub_eq_zero.mp
    calc Y1.1 - Y2.1 = (Aᴴ * A + Bᴴ * B) * (Y1.1 - Y2.1) := by rw [hRpar, one_mul]
      _ = Aᴴ * (A * (Y1.1 - Y2.1)) + Bᴴ * (B * (Y1.1 - Y2.1)) := by
          rw [add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = 0 := by
          have hA0' : A * (Y1.1 - Y2.1) = 0 := hA0
          have hB0' : B * (Y1.1 - Y2.1) = 0 := hB0
          simp [hA0', hB0']
  have hdA0_le : Module.finrank ℂ A0 ≤ 4 := by
    simpa [Module.finrank_matrix] using
      LinearMap.finrank_le_finrank_of_injective (f := φ.toLinearMap) hφ_inj
  have hdA0_ge : 2 ≤ Module.finrank ℂ A0 := by
    rcases hVR_ne with ⟨Y0, hY0VR, hY0ne, hY0tr⟩
    have hli : LinearIndependent ℂ (![⟨1, A0.one_mem⟩, ⟨Y0, Algebra.subset_adjoin hY0VR⟩] :
        Fin 2 → A0) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hm : g 0 • (1 : CMat n n) + g 1 • Y0 = 0 := by
        simpa [Fin.sum_univ_two] using congrArg Subtype.val hg
      have hg0 : g 0 = 0 := by
        have ht := congrArg Matrix.trace hm
        simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
          hY0tr, smul_eq_mul, mul_zero, add_zero, Matrix.trace_zero] at ht
        exact (mul_eq_zero.mp ht).resolve_right (Nat.cast_ne_zero.mpr (by omega))
      rw [hg0, zero_smul, zero_add] at hm
      have hg1 : g 1 = 0 := (smul_eq_zero.mp hm).resolve_right hY0ne
      intro i; fin_cases i <;> assumption
    simpa using hli.fintype_card_le_finrank
  -- Case split on `finrank ℂ A0 ∈ {2, 3, 4}`
  have hcases : Module.finrank ℂ A0 = 4 ∨ Module.finrank ℂ A0 = 3 ∨
      Module.finrank ℂ A0 = 2 := by omega
  rcases hcases with hd4 | hd3 | hd2
  · -- `finrank A0 = 4`: `φ` is an algebra isomorphism `A0 ≅ M_2(ℂ)`
    have hφ_surj : Function.Surjective φ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := φ.toLinearMap) (by simp [hd4, Module.finrank_matrix])).mp hφ_inj
    obtain ⟨e00, he00⟩ := hφ_surj (Matrix.of ![![1, 0], ![0, 0]])
    obtain ⟨e01, he01⟩ := hφ_surj (Matrix.of ![![0, 1], ![0, 0]])
    obtain ⟨e10, he10⟩ := hφ_surj (Matrix.of ![![0, 0], ![1, 0]])
    obtain ⟨e11, he11⟩ := hφ_surj (Matrix.of ![![0, 0], ![0, 1]])
    have hmul_eq : ∀ x y : A0, ∀ M : CMat 2 2, φ x * φ y = M → φ (x * y) = M :=
      fun x y M h => by rw [map_mul, h]
    have h_sum : e00.1 + e11.1 = 1 := by
      have h : φ (e00 + e11) = φ 1 := by
        rw [map_add φ, map_one φ, he00, he11]; ext i j; fin_cases i <;> fin_cases j <;> simp
      exact congrArg Subtype.val (hφ_inj h)
    have h_01_10 : e01.1 * e10.1 = e00.1 := by
      have h : φ (e01 * e10) = φ e00 := by
        rw [map_mul φ, he01, he10, he00]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      exact congrArg Subtype.val (hφ_inj h)
    have h_10_01 : e10.1 * e01.1 = e11.1 := by
      have h : φ (e10 * e01) = φ e11 := by
        rw [map_mul φ, he10, he01, he11]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      exact congrArg Subtype.val (hφ_inj h)
    have h_11_10 : e11.1 * e10.1 = e10.1 := by
      have h : φ (e11 * e10) = φ e10 := by
        rw [map_mul φ, he11, he10]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      exact congrArg Subtype.val (hφ_inj h)
    have h_00_01 : e00.1 * e01.1 = e01.1 := by
      have h : φ (e00 * e01) = φ e01 := by
        rw [map_mul φ, he00, he01]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      exact congrArg Subtype.val (hφ_inj h)
    have hAe00 : A * e00.1 = A := by
      have := (hφ_apply e00).1; rw [he00] at this; simpa using this
    have hAe01 : A * e01.1 = B := by
      have := (hφ_apply e01).1; rw [he01] at this; simpa using this
    have hrk : ∀ P Q : CMat n n,
        Module.finrank ℂ (LinearMap.range (Matrix.toLin' (P * Q))) ≤
          min (Module.finrank ℂ (LinearMap.range (Matrix.toLin' P)))
              (Module.finrank ℂ (LinearMap.range (Matrix.toLin' Q))) := fun P Q => by
      rw [Matrix.toLin'_mul]
      refine le_min (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)) ?_
      rw [LinearMap.range_comp]
      exact Submodule.finrank_map_le _ _
    let r0 := Module.finrank ℂ (LinearMap.range (Matrix.toLin' e00.1))
    let r1 := Module.finrank ℂ (LinearMap.range (Matrix.toLin' e11.1))
    have hr01 : r0 = r1 := le_antisymm
      (calc r0 ≤ Module.finrank ℂ (LinearMap.range (Matrix.toLin' e10.1)) := by
              have := hrk e01.1 e10.1; rw [h_01_10] at this; exact (le_min_iff.mp this).2
        _ ≤ r1 := by
              have := hrk e11.1 e10.1; rw [h_11_10] at this; exact (le_min_iff.mp this).1)
      (calc r1 ≤ Module.finrank ℂ (LinearMap.range (Matrix.toLin' e01.1)) := by
              have := hrk e10.1 e01.1; rw [h_10_01] at this; exact (le_min_iff.mp this).2
        _ ≤ r0 := by
              have := hrk e00.1 e01.1; rw [h_00_01] at this; exact (le_min_iff.mp this).1)
    have hsum_le : n ≤ r0 + r1 := by
      have htop : (⊤ : Submodule ℂ (CVec n)) ≤
          LinearMap.range (Matrix.toLin' e00.1) ⊔ LinearMap.range (Matrix.toLin' e11.1) := by
        intro v _
        have hv : e00.1 *ᵥ v + e11.1 *ᵥ v = v := by
          rw [← Matrix.add_mulVec, h_sum, Matrix.one_mulVec]
        rw [← hv]
        exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
      have h1 : n ≤ Module.finrank ℂ
          ↥(LinearMap.range (Matrix.toLin' e00.1) ⊔ LinearMap.range (Matrix.toLin' e11.1)) := by
        simpa [Module.finrank_pi] using Submodule.finrank_mono htop
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.range (Matrix.toLin' e00.1)) (LinearMap.range (Matrix.toLin' e11.1))
      omega
    have h_00_11 : e00.1 * e11.1 = 0 := by
      have h : φ (e00 * e11) = φ 0 := by
        rw [map_mul φ, map_zero φ, he00, he11]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      exact congrArg Subtype.val (hφ_inj h)
    have hr0_add_r1 : r0 + r1 ≤ n := by
      have hle : LinearMap.range (Matrix.toLin' e11.1) ≤ LinearMap.ker (Matrix.toLin' e00.1) := by
        rintro _ ⟨v, rfl⟩
        simp [LinearMap.mem_ker, Matrix.mulVec_mulVec, h_00_11]
      have h1 := Submodule.finrank_mono hle
      have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' e00.1)
      rw [Module.finrank_pi, Fintype.card_fin] at h2
      omega
    have hAsurj : LinearMap.range (Matrix.toLin' A) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro v
      have hv : v = A *ᵥ (Aᴴ *ᵥ v + e01.1 *ᵥ (Bᴴ *ᵥ v)) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec (Bᴴ *ᵥ v) A e01.1, hAe01,
          Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hLpar, Matrix.one_mulVec]
      exact ⟨_, hv.symm⟩
    have hn_le_r0 : n ≤ r0 := by
      have h := (le_min_iff.mp (hrk A e00.1)).2
      rw [hAe00, hAsurj, finrank_top, Module.finrank_pi, Fintype.card_fin] at h
      exact h
    omega
  · -- `finrank A0 = 3`: find a nonzero `Y ∈ A0` with `Y^2 = 0`, contradicting `finrank ≤ 3`
    let trφ : A0 →ₗ[ℂ] ℂ :=
      { toFun := fun Y => φ Y 0 0 + φ Y 1 1
        map_add' := fun x y => by rw [map_add]; dsimp; ring
        map_smul' := fun c x => by rw [map_smul]; dsimp; ring }
    have hker_dim : 2 ≤ Module.finrank ℂ (LinearMap.ker trφ) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker trφ
      have h2 : Module.finrank ℂ (LinearMap.range trφ) ≤ 1 := by
        simpa using Submodule.finrank_le (LinearMap.range trφ)
      omega
    obtain ⟨bK, hbK, hbKo⟩ := exists_mat_onb (Module.finrank ℂ (LinearMap.ker trφ))
      ((LinearMap.ker trφ).map A0.val.toLinearMap) (by
        exact A0.toSubmodule.finrank_map_subtype_eq (LinearMap.ker trφ))
    let i0 : Fin (Module.finrank ℂ (LinearMap.ker trφ)) := ⟨0, by omega⟩
    let i1 : Fin (Module.finrank ℂ (LinearMap.ker trφ)) := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by intro h; exact absurd (congrArg Fin.val h) (by norm_num)
    rcases hbK i0 with ⟨Y1, hY1k, hY1eq⟩
    rcases hbK i1 with ⟨Y2, hY2k, hY2eq⟩
    have hY12_li : ∀ z : ℂ, z • Y1 + Y2 ≠ 0 := by
      intro z hz
      have hv : matIP (bK i1) (z • Y1.1 + Y2.1) = 0 := by
        rw [show z • Y1.1 + Y2.1 = (z • Y1 + Y2).1 from rfl, hz]; exact matIP_zero_right _
      have h1eq : Y1.1 = bK i0 := hY1eq
      have h2eq : Y2.1 = bK i1 := hY2eq
      rw [matIP_add_right, matIP_smul_right, h1eq, h2eq, hbKo, hbKo,
        if_neg hi01.symm, if_pos rfl, mul_zero, zero_add] at hv
      exact one_ne_zero hv
    let M1 := φ Y1
    let M2 := φ Y2
    let qa : ℂ := M1 0 0 * M1 1 1 - M1 0 1 * M1 1 0
    let qb : ℂ := M1 0 0 * M2 1 1 + M2 0 0 * M1 1 1 - M1 0 1 * M2 1 0 - M2 0 1 * M1 1 0
    let qc : ℂ := M2 0 0 * M2 1 1 - M2 0 1 * M2 1 0
    have hex_nil : ∃ Y : A0, Y ≠ 0 ∧ Y * Y = 0 := by
      by_cases hqa : qa = 0
      · refine ⟨Y1, fun h => ?_, hφ_inj ?_⟩
        · have : matIP (bK i0) (bK i0) = 1 := by simp [hbKo]
          rw [← hY1eq, h] at this; simp [matIP_zero_left] at this
        · rw [map_mul, map_zero]
          exact end2_cayley_hamilton hY1k hqa
      · obtain ⟨z, hz⟩ := exists_quadratic_root qa qb qc hqa
        let Y : A0 := z • Y1 + Y2
        have htrY : φ Y 0 0 + φ Y 1 1 = 0 := LinearMap.mem_ker.mp
          ((LinearMap.ker trφ).add_mem ((LinearMap.ker trφ).smul_mem z hY1k) hY2k)
        have hdetY : φ Y 0 0 * φ Y 1 1 - φ Y 0 1 * φ Y 1 0 = 0 := by
          have hφY : φ Y = z • M1 + M2 := by
            change φ.toLinearMap (z • Y1 + Y2) = _; simp [M1, M2]
          rw [hφY]
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          linear_combination hz
        exact ⟨Y, hY12_li z, hφ_inj (by
          rw [map_mul, map_zero]; exact end2_cayley_hamilton htrY hdetY)⟩
    rcases hex_nil with ⟨Y, hYne, hYsq⟩
    have hli4 := nilpotent_star_four_li (by omega)
      (fun h => hYne (Subtype.ext h)) (congrArg Subtype.val hYsq)
    let f4 : Fin 4 → A0 :=
      ![⟨1, A0.one_mem⟩, Y, ⟨Y.1ᴴ, hA0_star Y.1 Y.2⟩,
        ⟨Y.1ᴴ * Y.1 - Y.1 * Y.1ᴴ,
          A0.sub_mem (A0.mul_mem (hA0_star Y.1 Y.2) Y.2) (A0.mul_mem Y.2 (hA0_star Y.1 Y.2))⟩]
    have hli4' : LinearIndependent ℂ f4 := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      exact Fintype.linearIndependent_iff.mp hli4 g
        (by simpa [f4, Fin.sum_univ_four] using congrArg Subtype.val hg)
    have h4le : 4 ≤ Module.finrank ℂ A0 := by simpa using hli4'.fintype_card_le_finrank
    omega
  · exact no_codim_two_dim2 hn ha hb hUdim hUinv hlow A0 hA0_U hA0_star hA0_inv
      (let ⟨Y0, hY, hne, htr⟩ := hVR_ne; ⟨Y0, Algebra.subset_adjoin hY, hne, htr⟩)
      bU φ hφ_inj (fun _ _ _ => rfl) hd2

/-- Core matrix obstruction: no group `G` has irreducible unitary actions `ρa, ρb` on `C^n`
(`n >= 3`) whose tensor-matrix representation `M_n(C)` contains an irreducible `(n^2 - 2)`-dim
invariant subspace `W`. -/
private theorem no_codim_two_irred_subspace {G : Type*} [Group G] {n : ℕ} (hn : 3 ≤ n)
    {ρa ρb : G →* Matrix.unitaryGroup (Fin n) ℂ} (ha : IsMatIrred ρa) (hb : IsMatIrred ρb)
    (W : Submodule ℂ (CMat n n)) (hWdim : Module.finrank ℂ W = n ^ 2 - 2)
    (hWinv : ∀ g : G, ∀ Y ∈ W, matAct (ρa g) (ρb g) Y ∈ W)
    (hWirr : ∀ W' : Submodule ℂ (CMat n n), W' ≤ W →
      (∀ g : G, ∀ Y ∈ W', matAct (ρa g) (ρb g) Y ∈ W') → W' = ⊥ ∨ W' = W) :
    False := by
  let U : Submodule ℂ (CMat n n) := matOrth W
  have hWU : IsCompl W U := isCompl_matOrth W
  have hUdim : Module.finrank ℂ U = 2 := by
    have h := finrank_add_finrank_matOrth W
    change Module.finrank ℂ W + Module.finrank ℂ U = n * n at h
    have hn2 : 2 ≤ n * n := by nlinarith
    rw [hWdim, sq] at h; omega
  have hUinv : ∀ g : G, ∀ X ∈ U, matAct (ρa g) (ρb g) X ∈ U := by
    intro g X hX Y hY
    have h1 := matIP_matAct (ρa g) (ρb g) (matAct (ρa g⁻¹) (ρb g⁻¹) Y) X
    have hcan : matAct (ρa g) (ρb g) (matAct (ρa g⁻¹) (ρb g⁻¹) Y) = Y := by
      simp only [matAct, map_inv]
      have ha1 : (ρa g : CMat n n) * ((ρa g)⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) = 1 := by
        exact congrArg Subtype.val (mul_inv_cancel (ρa g))
      have hb1 : (((ρb g)⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : CMat n n)ᵀ *
          (ρb g : CMat n n)ᵀ = 1 := by
        rw [← Matrix.transpose_mul]
        have : (ρb g : CMat n n) * ((ρb g)⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) = 1 := by
          exact congrArg Subtype.val (mul_inv_cancel (ρb g))
        rw [this, Matrix.transpose_one]
      calc (ρa g : CMat n n) *
            ((((ρa g)⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : CMat n n) * Y *
              (((ρb g)⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : CMat n n)ᵀ) *
            (ρb g : CMat n n)ᵀ
          = ((ρa g : CMat n n) * ((ρa g)⁻¹ : Matrix.unitaryGroup (Fin n) ℂ)) * Y *
            ((((ρb g)⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : CMat n n)ᵀ * (ρb g : CMat n n)ᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = Y := by rw [ha1, hb1, one_mul, mul_one]
    have h2 : matIP Y (matAct (ρa g) (ρb g) X) = matIP (matAct (ρa g⁻¹) (ρb g⁻¹) Y) X := by
      rw [← h1, hcan]
    rw [h2]
    exact hX _ (hWinv g⁻¹ Y hY)
  -- Key low-dimension lemma: any invariant subspace `S` with `finrank S < n^2 - 2` lies in `U`
  have hlow : ∀ S : Submodule ℂ (CMat n n),
      (∀ g : G, ∀ Z ∈ S, matAct (ρa g) (ρb g) Z ∈ S) →
      Module.finrank ℂ S < n ^ 2 - 2 → S ≤ U := by
    intro S hSinv hSlt
    let pW : CMat n n →ₗ[ℂ] CMat n n := W.subtype.comp (W.projectionOnto U hWU)
    have hpW_eq : ∀ g : G, ∀ Z : CMat n n,
        pW (matAct (ρa g) (ρb g) Z) = matAct (ρa g) (ρb g) (pW Z) := by
      intro g Z
      rcases Submodule.mem_sup.mp (show Z ∈ W ⊔ U by rw [hWU.sup_eq_top]; trivial) with
        ⟨Y, hY, X, hX, rfl⟩
      have hact_add : matAct (ρa g) (ρb g) (Y + X) =
          matAct (ρa g) (ρb g) Y + matAct (ρa g) (ρb g) X := by
        simp [matAct, mul_add, add_mul]
      rw [hact_add]
      simp [pW, map_add, Submodule.projectionOnto_apply_of_mem_left hWU hY,
        Submodule.projectionOnto_apply_of_mem_right hWU hX,
        Submodule.projectionOnto_apply_of_mem_left hWU (hWinv g Y hY),
        Submodule.projectionOnto_apply_of_mem_right hWU (hUinv g X hX)]
    let W' : Submodule ℂ (CMat n n) := S.map pW
    have hW'le : W' ≤ W := by
      rintro _ ⟨Z, _, rfl⟩
      exact (W.projectionOnto U hWU Z).2
    have hW'inv : ∀ g : G, ∀ Y ∈ W', matAct (ρa g) (ρb g) Y ∈ W' := by
      rintro g _ ⟨Z, hZ, rfl⟩
      exact ⟨matAct (ρa g) (ρb g) Z, hSinv g Z hZ, hpW_eq g Z⟩
    have hW'lt : Module.finrank ℂ W' < Module.finrank ℂ W :=
      lt_of_le_of_lt (Submodule.finrank_map_le pW S) (by rwa [hWdim])
    have hW'bot : W' = ⊥ :=
      (hWirr W' hW'le hW'inv).resolve_right (fun h => ne_of_lt hW'lt (by rw [h]))
    intro Z hZ
    rcases Submodule.mem_sup.mp (show Z ∈ W ⊔ U by rw [hWU.sup_eq_top]; trivial) with
      ⟨Y, hY, X, hX, rfl⟩
    have hYpW : Y = pW (Y + X) := by
      simp [pW, map_add, Submodule.projectionOnto_apply_of_mem_left hWU hY,
        Submodule.projectionOnto_apply_of_mem_right hWU hX]
    have hY0 : Y = 0 := (Submodule.eq_bot_iff W').mp hW'bot Y (hYpW ▸ ⟨Y + X, hZ, rfl⟩)
    simpa [hY0] using hX
  -- Split into Case 1 (`U` has a 1D invariant subspace) and Case 2 (`U` is irreducible)
  by_cases hred : ∃ L : Submodule ℂ (CMat n n), L ≤ U ∧ Module.finrank ℂ L = 1 ∧
      ∀ g : G, ∀ X ∈ L, matAct (ρa g) (ρb g) X ∈ L
  · -- CASE 1: `U` is reducible, `U = C A_0 ⊕ C B_0`
    rcases hred with ⟨L1, hL1U, hL1dim, hL1inv⟩
    let L2 : Submodule ℂ (CMat n n) := U ⊓ matOrth L1
    obtain ⟨b1, hb1L, hb1o⟩ := exists_mat_onb 1 L1 hL1dim
    let A0 := b1 0
    have hA0L : A0 ∈ L1 := hb1L 0
    have hA0U : A0 ∈ U := hL1U hA0L
    have hA0A0 : matIP A0 A0 = 1 := by simpa using hb1o 0 0
    have hL2ne : ∃ B0 ∈ L2, B0 ≠ 0 := by
      have h1 := finrank_add_finrank_matOrth L1
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq U (matOrth L1)
      have h3 : Module.finrank ℂ ↥(U ⊔ matOrth L1) ≤ n * n := by
        simpa [Module.finrank_matrix] using Submodule.finrank_le (U ⊔ matOrth L1)
      have hpos : 0 < Module.finrank ℂ L2 := by change 0 < Module.finrank ℂ ↥(U ⊓ _); omega
      obtain ⟨⟨B0, hB0⟩, hne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
      exact ⟨B0, hB0, fun h => hne (Subtype.ext h)⟩
    rcases hL2ne with ⟨B0, hB0L2, hB0ne⟩
    have hL2le : L2 ≤ Submodule.span ℂ {B0} := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq L1 L2
      have hdisj : L1 ⊓ L2 = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro X ⟨hX1, _, hX2⟩
        exact matIP_self_eq_zero.mp (hX2 X hX1)
      have hle : L1 ⊔ L2 ≤ U := sup_le hL1U inf_le_left
      have hsup : Module.finrank ℂ ↥(L1 ⊔ L2) ≤ 2 := hUdim ▸ Submodule.finrank_mono hle
      have hL2dim : Module.finrank ℂ L2 ≤ 1 := by
        rw [hdisj, finrank_bot, add_zero] at h1; omega
      have hsp : Submodule.span ℂ {B0} ≤ L2 := (Submodule.span_singleton_le_iff_mem _ _).mpr hB0L2
      exact (Submodule.eq_of_le_of_finrank_eq hsp (by
        rw [finrank_span_singleton hB0ne]
        have : 1 ≤ Module.finrank ℂ L2 := by
          simpa [finrank_span_singleton hB0ne] using Submodule.finrank_mono hsp
        omega)).symm.le
    have hL2inv : ∀ g : G, matAct (ρa g) (ρb g) B0 ∈ Submodule.span ℂ {B0} := by
      intro g
      apply hL2le
      refine ⟨hUinv g B0 hB0L2.1, fun X hX => ?_⟩
      have hinvX : matAct (ρa g⁻¹) (ρb g⁻¹) X ∈ L1 := hL1inv g⁻¹ X hX
      have h1 := matIP_matAct (ρa g) (ρb g) (matAct (ρa g⁻¹) (ρb g⁻¹) X) B0
      have hcan : matAct (ρa g) (ρb g) (matAct (ρa g⁻¹) (ρb g⁻¹) X) = X := by
        simp only [matAct, map_inv]
        have ha1 : (ρa g : CMat n n) * ((ρa g)⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) = 1 := by
          exact congrArg Subtype.val (mul_inv_cancel (ρa g))
        have hb1 : (((ρb g)⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : CMat n n)ᵀ *
            (ρb g : CMat n n)ᵀ = 1 := by
          rw [← Matrix.transpose_mul]
          have : (ρb g : CMat n n) * ((ρb g)⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) = 1 := by
            exact congrArg Subtype.val (mul_inv_cancel (ρb g))
          rw [this, Matrix.transpose_one]
        calc (ρa g : CMat n n) *
              ((((ρa g)⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : CMat n n) * X *
                (((ρb g)⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : CMat n n)ᵀ) *
              (ρb g : CMat n n)ᵀ
            = ((ρa g : CMat n n) * ((ρa g)⁻¹ : Matrix.unitaryGroup (Fin n) ℂ)) * X *
              ((((ρb g)⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : CMat n n)ᵀ *
                (ρb g : CMat n n)ᵀ) := by simp only [Matrix.mul_assoc]
          _ = X := by rw [ha1, hb1, one_mul, mul_one]
      have h2 : matIP X (matAct (ρa g) (ρb g) B0) = matIP (matAct (ρa g⁻¹) (ρb g⁻¹) X) B0 := by
        rw [← h1, hcan]
      rw [h2]
      exact hB0L2.2 _ hinvX
    have hL1span : L1 = Submodule.span ℂ {A0} :=
      (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hA0L) (by
        rw [finrank_span_singleton (fun h => by simp [h, matIP_zero_left] at hA0A0), hL1dim])).symm
    -- Rescale `A0` and `B0` to unitary matrices `A, B ∈ U(n)` with `trace (A^H * B) = 0`
    have hunit_of_line : ∀ X : CMat n n, X ≠ 0 →
        (∀ g : G, ∃ χ : ℂ, matAct (ρa g) (ρb g) X = χ • X) →
        ∃ (s : ℝ), 0 < s ∧ (((s : ℝ) : ℂ) • X) ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
          ∀ g : G, ∃ χ : ℂ, star χ * χ = 1 ∧
            matAct (ρa g) (ρb g) (((s : ℝ) : ℂ) • X) = χ • (((s : ℝ) : ℂ) • X) := by
      intro X hX0 hline
      have hchi : ∀ g : G, ∃ χ : ℂ, star χ * χ = 1 ∧ matAct (ρa g) (ρb g) X = χ • X := by
        intro g
        obtain ⟨χ, hχ⟩ := hline g
        have h1 := matIP_matAct (ρa g) (ρb g) X X
        rw [hχ, matIP_smul_left, matIP_smul_right, ← mul_assoc] at h1
        have hXne : matIP X X ≠ 0 := matIP_self_eq_zero.not.mpr hX0
        exact ⟨χ, mul_right_cancel₀ hXne (by simpa using h1), hχ⟩
      have hcomm : ∀ g : G,
          ((ρb g : CMat n n).map star) * (Xᴴ * X) = (Xᴴ * X) * ((ρb g : CMat n n).map star) := by
        intro g
        obtain ⟨χ, hχ1, hχ⟩ := hchi g
        have hconj : ((ρb g : CMat n n).map star) * (Xᴴ * X) * (ρb g : CMat n n)ᵀ = Xᴴ * X := by
          calc (ρb g : CMat n n).map star * (Xᴴ * X) * (ρb g : CMat n n)ᵀ
              = (matAct (ρa g) (ρb g) X)ᴴ * (matAct (ρa g) (ρb g) X) := by
                simp only [matAct, Matrix.conjTranspose_mul, conjTranspose_transpose_eq_map_star]
                calc (ρb g : CMat n n).map star * (Xᴴ * X) * (ρb g : CMat n n)ᵀ
                    = (ρb g : CMat n n).map star * Xᴴ *
                        ((ρa g : CMat n n)ᴴ * (ρa g : CMat n n)) * X * (ρb g : CMat n n)ᵀ := by
                      rw [unitary_conj_mul (ρa g), mul_one]; simp only [Matrix.mul_assoc]
                  _ = _ := by simp only [Matrix.mul_assoc]
            _ = (star χ * χ) • (Xᴴ * X) := by
                rw [hχ, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            _ = Xᴴ * X := by rw [hχ1, one_smul]
        calc (ρb g : CMat n n).map star * (Xᴴ * X)
            = ((ρb g : CMat n n).map star * (Xᴴ * X) * (ρb g : CMat n n)ᵀ) *
                (ρb g : CMat n n).map star := by
              rw [Matrix.mul_assoc, unitary_transpose_mul_map_star (ρb g), mul_one]
          _ = (Xᴴ * X) * (ρb g : CMat n n).map star := by rw [hconj]
      obtain ⟨c, hc⟩ := schur_scalar (isMatIrred_conj hb) (Xᴴ * X) hcomm
      have hpos : 0 < (matIP X X).re := matIP_self_re_pos hX0
      have hc_eq : c = (((matIP X X).re / (n : ℝ) : ℝ) : ℂ) := by
        have ht := congrArg Matrix.trace hc
        rw [show (Xᴴ * X).trace = matIP X X from rfl, matIP_self_eq_ofReal, ← matIP_self_re,
          Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at ht
        have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [Complex.ofReal_div, Complex.ofReal_natCast]
        field_simp [hnc]
        linear_combination -ht
      let r : ℝ := (matIP X X).re / (n : ℝ)
      have hr : 0 < r := div_pos hpos (Nat.cast_pos.mpr (by omega))
      let s : ℝ := (Real.sqrt r)⁻¹
      have hs : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hr)
      have hsr : s * s * r = 1 := by
        have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt (le_of_lt hr)
        dsimp only [s]
        rw [← mul_inv, hsq, inv_mul_cancel₀ (ne_of_gt hr)]
      have hU1 : (((s : ℝ) : ℂ) • X)ᴴ * (((s : ℝ) : ℂ) • X) = 1 := by
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, hc_eq,
          smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          ← Complex.ofReal_mul, hsr, Complex.ofReal_one, one_smul]
      refine ⟨s, hs, Matrix.mem_unitaryGroup_iff'.mpr (by
        simpa [Matrix.star_eq_conjTranspose] using hU1), fun g => ?_⟩
      obtain ⟨χ, hχ1, hχ⟩ := hchi g
      refine ⟨χ, hχ1, ?_⟩
      simp only [matAct, Matrix.mul_smul, Matrix.smul_mul]
      rw [show (ρa g : CMat n n) * X * (ρb g : CMat n n)ᵀ = matAct (ρa g) (ρb g) X from rfl,
        hχ, smul_comm]
    have hA0ne : A0 ≠ 0 := fun h => by simp [h, matIP_zero_left] at hA0A0
    obtain ⟨sA, hsA, hAU, hAchi⟩ := hunit_of_line A0 hA0ne (fun g => by
      have hm := hL1inv g A0 hA0L
      rw [hL1span, Submodule.mem_span_singleton] at hm
      rcases hm with ⟨χ, hχ⟩; exact ⟨χ, hχ.symm⟩)
    obtain ⟨sB, hsB, hBU, hBchi⟩ := hunit_of_line B0 hB0ne (fun g => by
      rcases Submodule.mem_span_singleton.mp (hL2inv g) with ⟨χ, hχ⟩
      exact ⟨χ, hχ.symm⟩)
    let A : Matrix.unitaryGroup (Fin n) ℂ := ⟨((sA : ℝ) : ℂ) • A0, hAU⟩
    let B : Matrix.unitaryGroup (Fin n) ℂ := ⟨((sB : ℝ) : ℂ) • B0, hBU⟩
    let T : Matrix.unitaryGroup (Fin n) ℂ := B * A⁻¹
    have hTval : (T : CMat n n) = (B : CMat n n) * (A : CMat n n)ᴴ := rfl
    have hTtr : (T : CMat n n).trace = 0 := by
      rw [hTval, Matrix.trace_mul_comm]
      change matIP (A : CMat n n) (B : CMat n n) = 0
      simp only [A, B, matIP_smul_left, matIP_smul_right, hB0L2.2 A0 hA0L, mul_zero]
    have hTns : ∀ c : ℂ, (T : CMat n n) ≠ c • 1 := by
      intro c hc
      have ht := congrArg Matrix.trace hc
      rw [hTtr, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at ht
      have hc0 : c = 0 :=
        (mul_eq_zero.mp ht.symm).resolve_right (Nat.cast_ne_zero.mpr (by omega))
      rw [hc0, zero_smul] at hc
      have h1 := unitary_mul_conj T
      rw [hc, zero_mul] at h1
      have h00 := congrFun (congrFun h1 ⟨0, by omega⟩) ⟨0, by omega⟩
      simp at h00
    obtain ⟨hCT_ge, hCT_lt⟩ := unitary_commutant_bounds hn T hTns
    let CT : Submodule ℂ (CMat n n) :=
      { carrier := {X | (T : CMat n n) * X = X * (T : CMat n n)}
        zero_mem' := by simp
        add_mem' := fun {X1 X2} h1 h2 => by
          change _ * (X1 + X2) = (X1 + X2) * _; rw [mul_add, add_mul, h1, h2]
        smul_mem' := fun c X hX => by
          change _ * (c • X) = (c • X) * _; rw [Matrix.mul_smul, Matrix.smul_mul, hX] }
    let S0 : Submodule ℂ (CMat n n) :=
      { carrier := {Y | Y * (A : CMat n n)ᴴ ∈ CT}
        zero_mem' := by simp [CT]
        add_mem' := fun {Y1 Y2} h1 h2 => by
          change (Y1 + Y2) * _ ∈ CT; rw [add_mul]; exact CT.add_mem h1 h2
        smul_mem' := fun c Y hY => by
          change (c • Y) * _ ∈ CT; rw [Matrix.smul_mul]; exact CT.smul_mem c hY }
    have hS0_iso : Nonempty (S0 ≃ₗ[ℂ] CT) :=
      ⟨{ toFun := fun Y => ⟨Y.1 * (A : CMat n n)ᴴ, Y.2⟩
         map_add' := fun Y Z => Subtype.ext (add_mul _ _ _)
         map_smul' := fun c Y => Subtype.ext (Matrix.smul_mul _ _ _)
         invFun := fun X => ⟨X.1 * (A : CMat n n), by
           change X.1 * (A : CMat n n) * (A : CMat n n)ᴴ ∈ CT
           rw [Matrix.mul_assoc, unitary_mul_conj A, mul_one]; exact X.2⟩
         left_inv := fun Y => Subtype.ext (by
           simp [Matrix.mul_assoc, unitary_conj_mul A])
         right_inv := fun X => Subtype.ext (by
           simp [Matrix.mul_assoc, unitary_mul_conj A]) }⟩
    have hS0_dim : Module.finrank ℂ S0 = Module.finrank ℂ CT :=
      LinearEquiv.finrank_eq (Classical.choice hS0_iso)
    have hS0_inv : ∀ g : G, ∀ Y ∈ S0, matAct (ρa g) (ρb g) Y ∈ S0 := by
      intro g Y hY
      obtain ⟨χA, hχA1, hχA⟩ := hAchi g
      obtain ⟨χB, hχB1, hχB⟩ := hBchi g
      have hρbA : (ρb g : CMat n n)ᵀ * (A : CMat n n)ᴴ =
          χA • ((A : CMat n n)ᴴ * (ρa g : CMat n n)ᴴ) := by
        have h1 : (A : CMat n n) * (ρb g : CMat n n)ᵀ =
            χA • ((ρa g : CMat n n)ᴴ * (A : CMat n n)) := by
          calc (A : CMat n n) * (ρb g : CMat n n)ᵀ
              = (ρa g : CMat n n)ᴴ * matAct (ρa g) (ρb g) A := by
                simp only [matAct, ← Matrix.mul_assoc, unitary_conj_mul (ρa g), Matrix.one_mul]
            _ = χA • ((ρa g : CMat n n)ᴴ * (A : CMat n n)) := by rw [hχA, Matrix.mul_smul]
        calc (ρb g : CMat n n)ᵀ * (A : CMat n n)ᴴ
            = (A : CMat n n)ᴴ * ((A : CMat n n) * (ρb g : CMat n n)ᵀ) * (A : CMat n n)ᴴ := by
              simp only [← Matrix.mul_assoc, unitary_conj_mul A, Matrix.one_mul]
          _ = χA • ((A : CMat n n)ᴴ * (ρa g : CMat n n)ᴴ) := by
              rw [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
                unitary_mul_conj A, mul_one]
      have hTconj : (ρa g : CMat n n) * (T : CMat n n) * (ρa g : CMat n n)ᴴ =
          (χB * star χA) • (T : CMat n n) := by
        calc (ρa g : CMat n n) * ((B : CMat n n) * (A : CMat n n)ᴴ) * (ρa g : CMat n n)ᴴ
            = (matAct (ρa g) (ρb g) (B : CMat n n)) * (matAct (ρa g) (ρb g) (A : CMat n n))ᴴ := by
              simp only [matAct, Matrix.conjTranspose_mul, conjTranspose_transpose_eq_map_star]
              calc (ρa g : CMat n n) * ((B : CMat n n) * (A : CMat n n)ᴴ) * (ρa g : CMat n n)ᴴ
                  = (ρa g : CMat n n) * (B : CMat n n) *
                    ((ρb g : CMat n n)ᵀ * (ρb g : CMat n n).map star) *
                    (A : CMat n n)ᴴ * (ρa g : CMat n n)ᴴ := by
                    rw [unitary_transpose_mul_map_star (ρb g), mul_one]
                    simp only [Matrix.mul_assoc]
                _ = _ := by simp only [Matrix.mul_assoc]
          _ = (χB * star χA) • (T : CMat n n) := by
              rw [hχB, hχA, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
                smul_smul, hTval]
      let μ : ℂ := χB * star χA
      have hμ_ne : μ ≠ 0 := by
        intro h0
        have : star μ * μ = 1 := by
          calc star (χB * star χA) * (χB * star χA)
              = (star χB * χB) * (star χA * χA) := by simp [star_mul]; ring
            _ = 1 := by rw [hχB1, hχA1, mul_one]
        rw [h0, mul_zero] at this
        exact zero_ne_one this
      have hTpull : (T : CMat n n) * (ρa g : CMat n n) =
          μ⁻¹ • ((ρa g : CMat n n) * (T : CMat n n)) := by
        have h1 := congrArg (· * (ρa g : CMat n n)) hTconj
        simp only [Matrix.mul_assoc, unitary_conj_mul (ρa g), mul_one, Matrix.smul_mul] at h1
        have h2 := congrArg (μ⁻¹ • ·) h1
        rw [smul_smul, inv_mul_cancel₀ hμ_ne, one_smul] at h2
        exact h2.symm
      have hYA : (T : CMat n n) * (Y * (A : CMat n n)ᴴ) =
          (Y * (A : CMat n n)ᴴ) * (T : CMat n n) := hY
      change (T : CMat n n) * (matAct (ρa g) (ρb g) Y * (A : CMat n n)ᴴ) =
        (matAct (ρa g) (ρb g) Y * (A : CMat n n)ᴴ) * (T : CMat n n)
      have hrew : matAct (ρa g) (ρb g) Y * (A : CMat n n)ᴴ =
          χA • ((ρa g : CMat n n) * (Y * (A : CMat n n)ᴴ) * (ρa g : CMat n n)ᴴ) := by
        calc (ρa g : CMat n n) * Y * (ρb g : CMat n n)ᵀ * (A : CMat n n)ᴴ
            = (ρa g : CMat n n) * Y * ((ρb g : CMat n n)ᵀ * (A : CMat n n)ᴴ) := by
              simp only [Matrix.mul_assoc]
          _ = χA • ((ρa g : CMat n n) * (Y * (A : CMat n n)ᴴ) * (ρa g : CMat n n)ᴴ) := by
              rw [hρbA, Matrix.mul_smul]; simp only [Matrix.mul_assoc]
      rw [hrew, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      calc (T : CMat n n) * ((ρa g : CMat n n) * (Y * (A : CMat n n)ᴴ) * (ρa g : CMat n n)ᴴ)
          = ((T : CMat n n) * (ρa g : CMat n n)) * (Y * (A : CMat n n)ᴴ) * (ρa g : CMat n n)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = μ⁻¹ • ((ρa g : CMat n n) * ((T : CMat n n) * (Y * (A : CMat n n)ᴴ)) *
              (ρa g : CMat n n)ᴴ) := by
            rw [hTpull, Matrix.smul_mul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
        _ = μ⁻¹ • ((ρa g : CMat n n) * (Y * (A : CMat n n)ᴴ) *
              ((T : CMat n n) * (ρa g : CMat n n)ᴴ)) := by
            rw [hYA]; simp only [Matrix.mul_assoc]
        _ = (ρa g : CMat n n) * (Y * (A : CMat n n)ᴴ) * (ρa g : CMat n n)ᴴ * (T : CMat n n) := by
            have hTr : μ⁻¹ • ((T : CMat n n) * (ρa g : CMat n n)ᴴ) =
                (ρa g : CMat n n)ᴴ * (T : CMat n n) := by
              calc μ⁻¹ • ((T : CMat n n) * (ρa g : CMat n n)ᴴ)
                  = (ρa g : CMat n n)ᴴ * (μ⁻¹ • ((ρa g : CMat n n) * (T : CMat n n))) *
                      (ρa g : CMat n n)ᴴ := by
                    rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
                      unitary_conj_mul (ρa g), Matrix.one_mul]
                _ = (ρa g : CMat n n)ᴴ * (T : CMat n n) := by
                    rw [← hTpull, Matrix.mul_assoc, Matrix.mul_assoc,
                      unitary_mul_conj (ρa g), mul_one]
            rw [← Matrix.mul_smul, hTr]
            simp only [Matrix.mul_assoc]
    have hS0_le : S0 ≤ U := hlow S0 hS0_inv (hS0_dim ▸ hCT_lt)
    have hle2 : Module.finrank ℂ S0 ≤ 2 := hUdim ▸ Submodule.finrank_mono hS0_le
    change 3 ≤ Module.finrank ℂ CT at hCT_ge
    omega
  · exact no_codim_two_irred_case2 hn ha hb hUdim hUinv hlow

/-! ### Section 5: Bridge to `Representation.tprod` and `Representation.IsIrreducible` -/

private noncomputable def stdRep (n : ℕ) :
    Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) (Fin n → ℂ) :=
  (Units.coeHom (Module.End ℂ (Fin n → ℂ))).comp
    (Matrix.UnitaryGroup.embeddingGL (n := Fin n) (α := ℂ))

private lemma stdRep_apply {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (v : CVec n) :
    stdRep n U v = (U : CMat n n) *ᵥ v := rfl

private lemma isMatIrred_iff_isIrreducible {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ) :
    IsMatIrred ρ ↔ Representation.IsIrreducible ((stdRep n).comp ρ) := by
  let σ : Representation ℂ G (CVec n) := (stdRep n).comp ρ
  constructor
  · rintro ⟨hn, hirr⟩
    refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun sr => ?_ }
    · have h0 : Fin n := ⟨0, hn⟩
      have hm : (fun i : Fin n => if i = h0 then (1 : ℂ) else 0) ∈ (⊥ : Submodule ℂ (CVec n)) := by
        change _ ∈ (⊥ : Subrepresentation σ).toSubmodule
        rw [h]; exact Submodule.mem_top
      have hz : (fun i : Fin n => if i = h0 then (1 : ℂ) else 0) = 0 := (Submodule.mem_bot ℂ).mp hm
      have h10 : (1 : ℂ) = 0 := by simpa using congrFun hz h0
      exact one_ne_zero h10
    · rcases hirr sr.toSubmodule (fun g v hv => sr.apply_mem_toSubmodule g hv) with hb | ht
      · exact Or.inl (Subrepresentation.toSubmodule_injective hb)
      · exact Or.inr (Subrepresentation.toSubmodule_injective ht)
  · intro hirr
    refine ⟨?_, fun S hS => ?_⟩
    · by_contra hn0
      have hz : n = 0 := by omega
      subst hz
      have hbt : (⊥ : Subrepresentation σ) = ⊤ :=
        Subrepresentation.toSubmodule_injective
          (Submodule.ext fun v => by
            have hv : v = 0 := funext fun i => Fin.elim0 i
            rw [hv]
            exact ⟨fun _ => (⊤ : Subrepresentation σ).toSubmodule.zero_mem,
              fun _ => (⊥ : Subrepresentation σ).toSubmodule.zero_mem⟩)
      exact hirr.bot_ne_top hbt
    · let sr : Subrepresentation σ :=
        { toSubmodule := S
          apply_mem_toSubmodule := fun g _ hv => hS g _ hv }
      rcases hirr.eq_bot_or_eq_top sr with hb | ht
      · exact Or.inl (congrArg Subrepresentation.toSubmodule hb)
      · exact Or.inr (congrArg Subrepresentation.toSubmodule ht)

/-- Bilinearly convert a tripartite tensor in `(C^a (x) C^b) (x) C^c` into a linear map
`C^c -> CMat a b` sending `w` to the contraction against `w`. -/
private noncomputable def pairCoord {a b : ℕ} (i : Fin a) (j : Fin b) :
    (CVec a ⊗[ℂ] CVec b) →ₗ[ℂ] ℂ :=
  TensorProduct.lift
    { toFun := fun x =>
        { toFun := fun y => x i * y j
          map_add' := fun y1 y2 => by dsimp; ring
          map_smul' := fun r y => by dsimp; ring }
      map_add' := fun x1 x2 => LinearMap.ext fun y => by dsimp; ring
      map_smul' := fun r x => LinearMap.ext fun y => by dsimp; ring }

private noncomputable def tensorToMat {a b c : ℕ} :
    ((CVec a ⊗[ℂ] CVec b) ⊗[ℂ] CVec c) →ₗ[ℂ] (CVec c → CMat a b) :=
  TensorProduct.lift
    { toFun := fun xy =>
        { toFun := fun z w i j => pairCoord i j xy * ∑ k : Fin c, z k * w k
          map_add' := fun z1 z2 => by
            funext w; ext i j
            change pairCoord i j xy * ∑ k, (z1 k + z2 k) * w k =
              pairCoord i j xy * (∑ k, z1 k * w k) + pairCoord i j xy * ∑ k, z2 k * w k
            simp only [add_mul, Finset.sum_add_distrib, mul_add]
          map_smul' := fun r z => by
            funext w; ext i j
            change pairCoord i j xy * ∑ k, (r * z k) * w k =
              r * (pairCoord i j xy * ∑ k, z k * w k)
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring }
      map_add' := fun xy1 xy2 => LinearMap.ext fun z => by
        funext w; ext i j; simp only [map_add, add_mul]; rfl
      map_smul' := fun r xy => LinearMap.ext fun z => by
        funext w; ext i j; simp only [map_smul, smul_eq_mul, mul_assoc]; rfl }

private lemma tensorToMat_tmul {a b c : ℕ} (x : CVec a) (y : CVec b) (z w : CVec c)
    (i : Fin a) (j : Fin b) :
    tensorToMat ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) w i j = x i * y j * ∑ k : Fin c, z k * w k := rfl

private lemma tensorToMat_injective {a b c : ℕ} :
    Function.Injective (tensorToMat (a := a) (b := b) (c := c)) := by
  -- Construct a left inverse expanding `v` in the standard basis `(e_i (x) e_j) (x) e_k`
  let invMap : (CVec c → CMat a b) → ((CVec a ⊗[ℂ] CVec b) ⊗[ℂ] CVec c) := fun F =>
    ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c,
      (F (Pi.single k 1) i j) • ((Pi.single i (1 : ℂ) ⊗ₜ[ℂ] Pi.single j (1 : ℂ)) ⊗ₜ[ℂ]
        Pi.single k (1 : ℂ))
  have hleft : ∀ v : (CVec a ⊗[ℂ] CVec b) ⊗[ℂ] CVec c, invMap (tensorToMat v) = v := by
    have hadd : ∀ u1 u2, invMap (tensorToMat u1) = u1 → invMap (tensorToMat u2) = u2 →
        invMap (tensorToMat (u1 + u2)) = u1 + u2 := fun u1 u2 h1 h2 => by
      simp only [invMap, map_add, Pi.add_apply, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) h1 h2
    intro v
    induction v using TensorProduct.induction_on with
    | zero => simp [invMap]
    | add u1 u2 h1 h2 => exact hadd u1 u2 h1 h2
    | tmul xy z =>
      induction xy using TensorProduct.induction_on with
      | zero => simp [invMap]
      | add p1 p2 h1 h2 => rw [TensorProduct.add_tmul]; exact hadd _ _ h1 h2
      | tmul x y =>
        have hx : x = ∑ i : Fin a, x i • Pi.single i (1 : ℂ) := by
          funext i; simp [Pi.single_apply]
        have hy : y = ∑ j : Fin b, y j • Pi.single j (1 : ℂ) := by
          funext j; simp [Pi.single_apply]
        have hz : z = ∑ k : Fin c, z k • Pi.single k (1 : ℂ) := by
          funext k; simp [Pi.single_apply]
        simp only [invMap, tensorToMat_tmul, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        conv_rhs => rw [hx, hy, hz]
        let term : Fin a → Fin b → Fin c →
            TensorProduct ℂ (TensorProduct ℂ (CVec a) (CVec b)) (CVec c) :=
          fun i j k => (((x i * y j * z k) • (Pi.single i (1 : ℂ) : CVec a)) ⊗ₜ[ℂ]
            (Pi.single j (1 : ℂ) : CVec b)) ⊗ₜ[ℂ] (Pi.single k (1 : ℂ) : CVec c)
        have hsum3 : (∑ k : Fin c, ∑ j : Fin b, ∑ i : Fin a,
              (((z k * (y j * x i)) • (Pi.single i (1 : ℂ) : CVec a)) ⊗ₜ[ℂ]
                (Pi.single j (1 : ℂ) : CVec b)) ⊗ₜ[ℂ] (Pi.single k (1 : ℂ) : CVec c)) =
            ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, term i j k := by
          have h1 : (∑ k : Fin c, ∑ j : Fin b, ∑ i : Fin a,
                (((z k * (y j * x i)) • (Pi.single i (1 : ℂ) : CVec a)) ⊗ₜ[ℂ]
                  (Pi.single j (1 : ℂ) : CVec b)) ⊗ₜ[ℂ] (Pi.single k (1 : ℂ) : CVec c)) =
              ∑ k : Fin c, ∑ j : Fin b, ∑ i : Fin a, term i j k :=
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun i _ => by
                dsimp only [term]; rw [show z k * (y j * x i) = x i * y j * z k by ring]
          rw [h1, Finset.sum_comm]
          calc (∑ j : Fin b, ∑ k : Fin c, ∑ i : Fin a, term i j k)
              = ∑ j : Fin b, ∑ i : Fin a, ∑ k : Fin c, term i j k :=
                Finset.sum_congr rfl fun j _ => Finset.sum_comm
            _ = ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, term i j k := Finset.sum_comm
        simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul',
          TensorProduct.tmul_smul, smul_smul, Finset.smul_sum]
        exact hsum3.symm
  exact Function.LeftInverse.injective hleft

private lemma tensorToMat_tprod {a b c : ℕ} (Ua : Matrix.unitaryGroup (Fin a) ℂ)
    (Ub : Matrix.unitaryGroup (Fin b) ℂ) (Uc : Matrix.unitaryGroup (Fin c) ℂ)
    (v : (CVec a ⊗[ℂ] CVec b) ⊗[ℂ] CVec c) (w : CVec c) :
    tensorToMat (TensorProduct.map (TensorProduct.map (stdRep a Ua) (stdRep b Ub))
      (stdRep c Uc) v) w = matAct Ua Ub (tensorToMat v ((Uc : CMat c c)ᵀ *ᵥ w)) := by
  induction v using TensorProduct.induction_on with
  | zero => simp [matAct]
  | add u1 u2 h1 h2 =>
    simp only [map_add, Pi.add_apply, h1, h2, matAct, Matrix.mul_add, Matrix.add_mul]
  | tmul xy z =>
    induction xy using TensorProduct.induction_on with
    | zero => simp [matAct]
    | add p1 p2 h1 h2 =>
      simp only [TensorProduct.add_tmul, map_add, Pi.add_apply, h1, h2, matAct,
        Matrix.mul_add, Matrix.add_mul]
    | tmul x y =>
      ext i j
      simp only [TensorProduct.map_tmul, tensorToMat_tmul, stdRep_apply, matAct, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.mulVec, dotProduct]
      have hz : ∑ k : Fin c, (∑ l : Fin c, (Uc : CMat c c) k l * z l) * w k =
          ∑ l : Fin c, z l * ∑ k : Fin c, (Uc : CMat c c) k l * w k := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hz]
      let sZ : ℂ := ∑ l : Fin c, z l * ∑ k : Fin c, (Uc : CMat c c) k l * w k
      change (∑ p : Fin a, (Ua : CMat a a) i p * x p) *
          (∑ q : Fin b, (Ub : CMat b b) j q * y q) * sZ =
          ∑ q : Fin b, (∑ p : Fin a, (Ua : CMat a a) i p * (x p * y q * sZ)) *
            (Ub : CMat b b) j q
      have hstep : (∑ p : Fin a, (Ua : CMat a a) i p * x p) *
              (∑ q : Fin b, (Ub : CMat b b) j q * y q) * sZ =
            ∑ p : Fin a, ∑ q : Fin b,
              (Ua : CMat a a) i p * (x p * y q * sZ) * (Ub : CMat b b) j q := by
        have hinner : ∀ p : Fin a,
            (∑ q : Fin b, (Ua : CMat a a) i p * x p * ((Ub : CMat b b) j q * y q) * sZ) =
            ∑ q : Fin b, (Ua : CMat a a) i p * (x p * y q * sZ) * (Ub : CMat b b) j q :=
          fun p => Finset.sum_congr rfl fun q _ => by ring
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => hinner p
      calc (∑ p : Fin a, (Ua : CMat a a) i p * x p) *
              (∑ q : Fin b, (Ub : CMat b b) j q * y q) * sZ
          = ∑ p : Fin a, ∑ q : Fin b,
              (Ua : CMat a a) i p * (x p * y q * sZ) * (Ub : CMat b b) j q := hstep
        _ = ∑ q : Fin b, (∑ p : Fin a, (Ua : CMat a a) i p * (x p * y q * sZ)) *
              (Ub : CMat b b) j q := by
            rw [Finset.sum_comm]
            simp only [Finset.sum_mul]

private theorem no_invariant_tensor_matrix {G : Type*} [Group G] {n : ℕ} (hn : 3 ≤ n)
    (ρa ρb : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (ρc : G →* Matrix.unitaryGroup (Fin (n ^ 2 - 2)) ℂ)
    (ha : Representation.IsIrreducible ((stdRep n).comp ρa))
    (hb : Representation.IsIrreducible ((stdRep n).comp ρb))
    (hc : Representation.IsIrreducible ((stdRep (n ^ 2 - 2)).comp ρc))
    (v : (CVec n ⊗[ℂ] CVec n) ⊗[ℂ] CVec (n ^ 2 - 2)) (hv0 : v ≠ 0)
    (hinv : ∀ g : G,
      Representation.tprod (Representation.tprod ((stdRep n).comp ρa) ((stdRep n).comp ρb))
        ((stdRep (n ^ 2 - 2)).comp ρc) g v = v) :
    False := by
  have ha' : IsMatIrred ρa := (isMatIrred_iff_isIrreducible ρa).mpr ha
  have hb' : IsMatIrred ρb := (isMatIrred_iff_isIrreducible ρb).mpr hb
  have hc' : IsMatIrred ((mapStarHom (n ^ 2 - 2)).comp ρc) :=
    isMatIrred_conj ((isMatIrred_iff_isIrreducible ρc).mpr hc)
  let Φ : CVec (n ^ 2 - 2) →ₗ[ℂ] CMat n n :=
    { toFun := fun w => tensorToMat v w
      map_add' := fun w1 w2 => by
        have hlin : ∀ u : (CVec n ⊗[ℂ] CVec n) ⊗[ℂ] CVec (n ^ 2 - 2),
            tensorToMat u (w1 + w2) = tensorToMat u w1 + tensorToMat u w2 := fun u => by
          induction u using TensorProduct.induction_on with
          | zero => simp
          | add u1 u2 h1 h2 =>
            simp only [map_add, Pi.add_apply, h1, h2]
            ext i j; simp only [Matrix.add_apply]; ring
          | tmul xy z =>
            induction xy using TensorProduct.induction_on with
            | zero => simp
            | add p1 p2 h1 h2 =>
              simp only [TensorProduct.add_tmul, map_add, Pi.add_apply, h1, h2]
              ext i j; simp only [Matrix.add_apply]; ring
            | tmul x y =>
              ext i j; simp [tensorToMat_tmul, mul_add, Finset.sum_add_distrib]
        exact hlin v
      map_smul' := fun r w => by
        have hlin : ∀ u : (CVec n ⊗[ℂ] CVec n) ⊗[ℂ] CVec (n ^ 2 - 2),
            tensorToMat u (r • w) = r • tensorToMat u w := fun u => by
          induction u using TensorProduct.induction_on with
          | zero => simp
          | add u1 u2 h1 h2 => simp only [map_add, Pi.add_apply, h1, h2, smul_add]
          | tmul xy z =>
            induction xy using TensorProduct.induction_on with
            | zero => simp
            | add p1 p2 h1 h2 =>
              simp only [TensorProduct.add_tmul, map_add, Pi.add_apply, h1, h2, smul_add]
            | tmul x y =>
              ext i j; simp [tensorToMat_tmul, mul_left_comm, Finset.mul_sum]
        exact hlin v }
  have hΦ_eq : ∀ g : G, ∀ w : CVec (n ^ 2 - 2),
      matAct (ρa g) (ρb g) (Φ w) = Φ ((ρc g : CMat (n ^ 2 - 2) (n ^ 2 - 2)).map star *ᵥ w) := by
    intro g w
    have h1 := tensorToMat_tprod (ρa g) (ρb g) (ρc g) v
      ((ρc g : CMat (n ^ 2 - 2) (n ^ 2 - 2)).map star *ᵥ w)
    have h2 : Representation.tprod
        (Representation.tprod ((stdRep n).comp ρa) ((stdRep n).comp ρb))
        ((stdRep (n ^ 2 - 2)).comp ρc) g v =
        TensorProduct.map (TensorProduct.map (stdRep n (ρa g)) (stdRep n (ρb g)))
          (stdRep (n ^ 2 - 2) (ρc g)) v := rfl
    rw [← h2, hinv g, Matrix.mulVec_mulVec, unitary_transpose_mul_map_star (ρc g),
      Matrix.one_mulVec] at h1
    exact h1.symm
  have hΦ_ne : LinearMap.ker Φ ≠ ⊤ := by
    intro htop
    apply hv0
    apply tensorToMat_injective
    rw [map_zero]
    funext w
    exact (LinearMap.mem_ker.mp (by rw [htop]; trivial))
  have hker_inv : ∀ g : G, ∀ w ∈ LinearMap.ker Φ,
      (((mapStarHom (n ^ 2 - 2)).comp ρc) g : CMat (n ^ 2 - 2) (n ^ 2 - 2)) *ᵥ w ∈
        LinearMap.ker Φ := by
    intro g w hw
    change Φ ((ρc g : CMat (n ^ 2 - 2) (n ^ 2 - 2)).map star *ᵥ w) = 0
    rw [← hΦ_eq g w, LinearMap.mem_ker.mp hw]
    simp [matAct]
  have hΦ_inj : Function.Injective Φ := LinearMap.ker_eq_bot.mp
    ((hc'.2 _ hker_inv).resolve_right hΦ_ne)
  let W : Submodule ℂ (CMat n n) := LinearMap.range Φ
  have hWdim : Module.finrank ℂ W = n ^ 2 - 2 := by
    rw [LinearMap.finrank_range_of_inj hΦ_inj, Module.finrank_pi, Fintype.card_fin]
  have hWinv : ∀ g : G, ∀ Y ∈ W, matAct (ρa g) (ρb g) Y ∈ W := by
    rintro g _ ⟨w, rfl⟩
    exact ⟨_, (hΦ_eq g w).symm⟩
  have hWirr : ∀ W' : Submodule ℂ (CMat n n), W' ≤ W →
      (∀ g : G, ∀ Y ∈ W', matAct (ρa g) (ρb g) Y ∈ W') → W' = ⊥ ∨ W' = W := by
    intro W' hW'le hW'inv
    let S : Submodule ℂ (CVec (n ^ 2 - 2)) := W'.comap Φ
    have hSinv : ∀ g : G, ∀ w ∈ S,
        (((mapStarHom (n ^ 2 - 2)).comp ρc) g : CMat (n ^ 2 - 2) (n ^ 2 - 2)) *ᵥ w ∈ S := by
      intro g w hw
      change Φ ((ρc g : CMat (n ^ 2 - 2) (n ^ 2 - 2)).map star *ᵥ w) ∈ W'
      rw [← hΦ_eq g w]
      exact hW'inv g (Φ w) hw
    rcases hc'.2 S hSinv with hbot | htop
    · left
      rw [Submodule.eq_bot_iff]
      intro Y hY
      obtain ⟨w, rfl⟩ := hW'le hY
      have hw : w = 0 := (Submodule.eq_bot_iff S).mp hbot w hY
      rw [hw, map_zero]
    · right
      refine le_antisymm hW'le ?_
      rintro _ ⟨w, rfl⟩
      exact show w ∈ S by rw [htop]; trivial
  exact no_codim_two_irred_subspace hn ha' hb' W hWdim hWinv hWirr

/-! ### Section 6: Arithmetic of the squared and unsquared dimension criteria -/

private lemma gcd_sq_sub_two (n : ℕ) (hn : 2 ≤ n) :
    Nat.gcd n (n ^ 2 - 2) = Nat.gcd n 2 := by
  have h1 : n ^ 2 - 2 + 2 = n * n := by
    have h4 : 4 ≤ n * n := by nlinarith
    rw [sq]; omega
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    have hd1 : Nat.gcd n (n ^ 2 - 2) ∣ n * n :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) n
    have hd2 : Nat.gcd n (n ^ 2 - 2) ∣ n ^ 2 - 2 := Nat.gcd_dvd_right _ _
    rwa [← h1, Nat.dvd_add_right hd2] at hd1
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    have hd1 : Nat.gcd n 2 ∣ n * n := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) n
    have hd2 : Nat.gcd n 2 ∣ 2 := Nat.gcd_dvd_right _ _
    rwa [← h1, Nat.dvd_add_left hd2] at hd1

private lemma strict_dimensionCriterion_codim_two (n : ℕ) (hn : 3 ≤ n) :
    n ^ 2 + n ^ 2 + (n ^ 2 - 2) ^ 2 + (Nat.gcd (Nat.gcd n n) (n ^ 2 - 2)) ^ 2 <
      n * n * (n ^ 2 - 2) + (Nat.gcd n n) ^ 2 +
        (Nat.gcd n (n ^ 2 - 2)) ^ 2 + (Nat.gcd n (n ^ 2 - 2)) ^ 2 := by
  rw [Nat.gcd_self, gcd_sq_sub_two n (by omega)]
  let g := Nat.gcd n 2
  have hg : 1 ≤ g := Nat.gcd_pos_of_pos_right n (by norm_num)
  have h1 : 2 ≤ n ^ 2 := by nlinarith
  zify [h1]
  nlinarith

/-! ### Section 7: Disproof of sufficiency of the LME dimension criterion -/

abbrev Unitary (n : ℕ) := ↥(Matrix.unitaryGroup (Fin n) ℂ)

noncomputable def standardRepresentation (n : ℕ) :
    Representation ℂ (Unitary n) (Fin n → ℂ) :=
  (Units.coeHom (Module.End ℂ (Fin n → ℂ))).comp
    (Matrix.UnitaryGroup.embeddingGL (n := Fin n) (α := ℂ))

def dimensionCriterion (a b c : ℕ) : Prop :=
  a ^ 2 + b ^ 2 + c ^ 2 + (Nat.gcd (Nat.gcd a b) c) ^ 2 ≤
    a * b * c + (Nat.gcd a b) ^ 2 + (Nat.gcd a c) ^ 2 + (Nat.gcd b c) ^ 2

theorem not_realizable_codim_two (n : ℕ) (hn : 3 ≤ n) :
    ¬ ∃ H : Subgroup (Unitary n × Unitary n × Unitary (n ^ 2 - 2)),
      let left : H →* Unitary n := (MonoidHom.fst _ _).comp H.subtype
      let right : H →* (Unitary n × Unitary (n ^ 2 - 2)) := (MonoidHom.snd _ _).comp H.subtype
      let ρa := (standardRepresentation n).comp left
      let ρb := (standardRepresentation n).comp ((MonoidHom.fst _ _).comp right)
      let ρc := (standardRepresentation (n ^ 2 - 2)).comp ((MonoidHom.snd _ _).comp right)
      Representation.IsIrreducible ρa ∧ Representation.IsIrreducible ρb ∧
        Representation.IsIrreducible ρc ∧
        ∃ v, v ≠ 0 ∧ ∀ h : H,
          Representation.tprod (Representation.tprod ρa ρb) ρc h v = v := by
  rintro ⟨H, ha, hb, hc, v, hv0, hinv⟩
  exact no_invariant_tensor_matrix hn
    ((MonoidHom.fst _ _).comp H.subtype)
    ((MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp H.subtype))
    ((MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp H.subtype))
    ha hb hc v hv0 hinv

theorem mathoverflow_254537 :
    ¬ ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      dimensionCriterion a b c →
      ∃ H : Subgroup (Unitary a × Unitary b × Unitary c),
        IsClosed (H : Set (Unitary a × Unitary b × Unitary c)) ∧
        let left : H →* Unitary a := (MonoidHom.fst _ _).comp H.subtype
        let right : H →* (Unitary b × Unitary c) := (MonoidHom.snd _ _).comp H.subtype
        let ρa := (standardRepresentation a).comp left
        let ρb := (standardRepresentation b).comp ((MonoidHom.fst _ _).comp right)
        let ρc := (standardRepresentation c).comp ((MonoidHom.snd _ _).comp right)
        Representation.IsIrreducible ρa ∧ Representation.IsIrreducible ρb ∧
          Representation.IsIrreducible ρc ∧
          ∃ v, v ≠ 0 ∧ ∀ h : H,
            Representation.tprod (Representation.tprod ρa ρb) ρc h v = v := by
  intro hall
  rcases hall 3 3 7 (by norm_num) (by norm_num) (by norm_num)
    (le_of_lt (strict_dimensionCriterion_codim_two 3 (by norm_num))) with ⟨H, _, hrest⟩
  exact not_realizable_codim_two 3 (by norm_num) ⟨H, hrest⟩

end Mathoverflow254537

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_254537.main) :=
  Mathoverflow254537.mathoverflow_254537
