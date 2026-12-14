import OMAStatements.S_arxiv_2402_09813
import Mathlib

namespace OMA.S_arxiv_2402_09813

open Matrix
open scoped Matrix

private def vel_ce : Fin (1 + 1 + 0) → Fin 1 → ℝ := ![ ![1], ![-1] ]

private def hess_ce : Fin (1 + 1 + 0) → Matrix (Fin 1) (Fin 1) ℝ := ![ !![2], !![-1] ]

private def P_ce : Matrix (KineticIndex 2 1) (KineticIndex 2 1) ℝ :=
  fun a b =>
    if a.1 = 0 ∧ b.1 = 0 then 2
    else if a.1 = 1 ∧ b.1 = 1 then 5
    else 3

private lemma hasMomentBasis_ce : HasMomentBasis vel_ce hess_ce := by
  refine ⟨!![1, 1; 1, -1], ?_, ?_, ?_, ?_⟩
  · have hdet : (!![(1 : ℝ), 1; 1, -1]).det = -2 := by simp [Matrix.det_fin_two]; norm_num
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  · intro k; fin_cases k <;> simp
  · intro i k; fin_cases i; fin_cases k <;> simp [vel_ce]
  · intro j hj; omega

private lemma sum_hess_ce : ∑ k : Fin (1 + 1 + 0), hess_ce k = !![1] := by
  ext i j
  fin_cases i; fin_cases j
  simp [hess_ce, Fin.sum_univ_two]
  norm_num

private lemma posSymm_sum_ce : PositiveSymmetric (∑ k : Fin (1 + 1 + 0), hess_ce k) := by
  rw [sum_hess_ce]
  refine ⟨by ext i j; fin_cases i; fin_cases j; simp, ?_⟩
  intro x hx
  have hx0 : x 0 ≠ 0 := by
    intro h
    apply hx
    ext i
    fin_cases i
    exact h
  have hdot : x ⬝ᵥ (!![(1 : ℝ)] *ᵥ x) = x 0 ^ 2 := by
    simp [dotProduct, Matrix.mulVec]
    ring
  rw [hdot]
  exact sq_pos_of_ne_zero hx0

private lemma equivMat_ce_val (a b : KineticIndex 2 1) :
    equivalentMatrix vel_ce hess_ce 2 0 a b =
      if a.1 = 0 ∧ b.1 = 0 then 9
      else if a.1 = 0 ∧ b.1 = 1 then 12
      else if a.1 = 1 ∧ b.1 = 0 then -6
      else -9 := by
  have hsum : ∑ k : Fin 2, hess_ce k = 1 := by
    rw [sum_hess_ce]
    ext i j; fin_cases i; fin_cases j; simp
  have hinv : (∑ k : Fin 2, hess_ce k)⁻¹ = 1 := by rw [hsum, inv_one]
  have hrel : ∀ x y : KineticIndex 2 1,
      relaxation (equilibriumProjection hess_ce) (1 - (2 : ℝ)) x y =
        if x.1 = 0 ∧ y.1 = 0 then 3
        else if x.1 = 0 ∧ y.1 = 1 then 4
        else if x.1 = 1 ∧ y.1 = 0 then -2
        else -3 := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩
    unfold relaxation
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply]
    unfold equilibriumProjection
    rw [hinv]
    fin_cases x1 <;> fin_cases x2 <;> fin_cases y1 <;> fin_cases y2 <;>
      simp [hess_ce] <;> norm_num
  have hinv_r : (1 - (2 : ℝ))⁻¹ = 1 - (2 : ℝ) := by norm_num
  unfold equivalentMatrix splitCoefficient
  rw [hinv_r]
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [vel_ce, Matrix.mul_apply, Matrix.diagonal, hrel, Fintype.sum_prod_type,
      Fin.sum_univ_two] <;> norm_num

private lemma hyperbolic_ce : Hyperbolic (equivalentMatrix vel_ce hess_ce 2) := by
  refine ⟨P_ce, ⟨?_, ?_⟩, ?_⟩
  · ext a b
    rcases a with ⟨a1, a2⟩
    rcases b with ⟨b1, b2⟩
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> simp [P_ce]
  · intro x hx
    have hdot : x ⬝ᵥ (P_ce *ᵥ x) =
        2 * x (0, 0) ^ 2 + 6 * x (0, 0) * x (1, 0) + 5 * x (1, 0) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, P_ce, Fintype.sum_prod_type, Fin.sum_univ_two]
      ring
    rw [hdot]
    have hne : x (0, 0) ≠ 0 ∨ x (1, 0) ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j
      · exact h.1
      · exact h.2
    have hsq : 2 * x (0, 0) ^ 2 + 6 * x (0, 0) * x (1, 0) + 5 * x (1, 0) ^ 2 =
        2 * (x (0, 0) + (3 / 2 : ℝ) * x (1, 0)) ^ 2 + (1 / 2 : ℝ) * x (1, 0) ^ 2 := by ring
    rw [hsq]
    rcases hne with h0 | h1
    · by_cases hy : x (1, 0) = 0
      · rw [hy]; nlinarith [sq_pos_of_ne_zero h0]
      · nlinarith [sq_nonneg (x (0, 0) + (3 / 2 : ℝ) * x (1, 0)), sq_pos_of_ne_zero hy]
    · nlinarith [sq_nonneg (x (0, 0) + (3 / 2 : ℝ) * x (1, 0)), sq_pos_of_ne_zero h1]
  · intro i
    fin_cases i
    ext a b
    rcases a with ⟨a1, a2⟩
    rcases b with ⟨b1, b2⟩
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
      simp [Matrix.mul_apply, P_ce, equivMat_ce_val, Fintype.sum_prod_type,
        Fin.sum_univ_two] <;> norm_num

end OMA.S_arxiv_2402_09813

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2402_09813.main) := by
  open OMA.S_arxiv_2402_09813 in
  intro H
  have hiff := H 1 1 0 (by omega) (by omega) vel_ce hess_ce hasMomentBasis_ce
    (fun k => by fin_cases k <;> (ext i j; fin_cases i; fin_cases j; simp [hess_ce]))
    posSymm_sum_ce 2 (by norm_num) (by norm_num)
  have hall := hiff.mp hyperbolic_ce
  have h1 := (hall 1).2 ![1] (by intro h; have := congr_fun h 0; norm_num at this)
  simp [hess_ce, dotProduct, Matrix.mulVec] at h1
  norm_num at h1
