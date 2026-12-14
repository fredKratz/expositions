import OMAStatements.S_arxiv_2403_02079
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #188699 by xor2k.

open OMA.S_arxiv_2403_02079
open scoped BigOperators Matrix.Norms.Frobenius

private abbrev CollisionIndex := Fin 2 ⊕ Fin 1

private noncomputable def collisionSign (b : Bool) : ℝ :=
  if b then -(5 / 13) else 5 / 13

private noncomputable def collisionA : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -(3 * Real.pi / 26); 3 * Real.pi / 26, 0]

private noncomputable def collisionB (b : Bool) : Matrix (Fin 1) (Fin 2) ℝ :=
  !![0, (2 * Real.pi) * collisionSign b]

private noncomputable def collisionBlock (b : Bool) :
    Matrix CollisionIndex CollisionIndex ℝ :=
  Matrix.fromBlocks ((2 * (8 : ℝ)) • collisionA) (-(collisionB b).transpose)
    (collisionB b) 0

private noncomputable def collisionRepresentation (b : Bool) (x : ℂ × ℝ) :
    Matrix CollisionIndex CollisionIndex ℝ :=
  let a : ℝ := 12 / 13
  let c := collisionSign b
  let u := x.1.re
  let v := x.1.im
  let t := x.2
  Matrix.fromBlocks
    !![a ^ 2 * u + c ^ 2 * t, -a * v; a * v, u]
    !![a * c * (t - u); -c * v]
    !![a * c * (t - u), c * v]
    !![c ^ 2 * u + a ^ 2 * t]

set_option maxHeartbeats 2000000 in
private noncomputable def collisionHom (b : Bool) :
    (ℂ × ℝ) →+* Matrix CollisionIndex CollisionIndex ℝ where
  toFun := collisionRepresentation b
  map_one' := by
    change collisionRepresentation b (1, 1) = 1
    apply Matrix.ext
    rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> cases b <;>
      norm_num [collisionRepresentation, collisionSign, Matrix.one_apply]
    all_goals
      intro h
      cases h
  map_mul' := by
    rintro ⟨z, t⟩ ⟨w, s⟩
    change collisionRepresentation b (z * w, t * s) =
      collisionRepresentation b (z, t) * collisionRepresentation b (w, s)
    apply Matrix.ext
    rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> cases b <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        collisionRepresentation, collisionSign, Complex.mul_re, Complex.mul_im] <;> ring
  map_zero' := by
    change collisionRepresentation b (0, 0) = 0
    apply Matrix.ext
    rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [collisionRepresentation]
  map_add' := by
    rintro ⟨z, t⟩ ⟨w, s⟩
    change collisionRepresentation b (z + w, t + s) =
      collisionRepresentation b (z, t) + collisionRepresentation b (w, s)
    apply Matrix.ext
    rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [collisionRepresentation, Complex.add_re, Complex.add_im] <;> ring

private lemma collisionHom_continuous (b : Bool) : Continuous (collisionHom b) := by
  change Continuous (collisionRepresentation b)
  apply continuous_matrix
  rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [collisionRepresentation] <;> fun_prop

private noncomputable def fullTurn : ℂ × ℝ :=
  ((↑(2 * Real.pi) : ℂ) * Complex.I, 0)

private lemma fullTurn_exp : NormedSpace.exp fullTurn = 1 := by
  apply Prod.ext
  · rw [Prod.fst_exp, ← Complex.exp_eq_exp_ℂ]
    change Complex.exp ((↑(2 * Real.pi) : ℂ) * Complex.I) = 1
    push_cast
    exact Complex.exp_two_pi_mul_I
  · rw [Prod.snd_exp]
    exact NormedSpace.exp_zero

set_option maxHeartbeats 1000000 in
private lemma collisionBlock_eq (b : Bool) :
    collisionBlock b = collisionHom b fullTurn := by
  change collisionBlock b = collisionRepresentation b fullTurn
  apply Matrix.ext
  rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> cases b <;>
    norm_num [collisionBlock, collisionRepresentation, collisionA, collisionB, collisionSign,
      fullTurn, Complex.mul_re, Complex.mul_im, smul_eq_mul] <;> ring

set_option maxHeartbeats 1000000 in
private lemma collisionBlock_exp (b : Bool) :
    NormedSpace.exp (collisionBlock b) = 1 := by
  rw [collisionBlock_eq]
  calc
    NormedSpace.exp (collisionHom b fullTurn) =
        collisionHom b (NormedSpace.exp fullTurn) := by
      symm
      first
      | exact NormedSpace.map_exp (collisionHom b) (collisionHom_continuous b) fullTurn
      | rw [NormedSpace.exp_eq_tsum (𝔸 := ℂ × ℝ) ℚ,
            NormedSpace.exp_eq_tsum (𝔸 := Matrix CollisionIndex CollisionIndex ℝ) ℚ]
        refine ((NormedSpace.expSeries_summable' (𝕂 := ℚ) fullTurn).hasSum.map
          (collisionHom b) (collisionHom_continuous b)).tsum_eq.symm.trans ?_
        dsimp only [Function.comp_def]
        simp_rw [map_inv_natCast_smul (collisionHom b) ℚ ℚ, map_pow]
    _ = 1 := by rw [fullTurn_exp, map_one]

private lemma collision_frames (X : Matrix CollisionIndex (Fin 2) ℝ) :
    NormedSpace.exp (collisionBlock false) * X *
        NormedSpace.exp ((1 - 2 * (8 : ℝ)) • collisionA) =
      NormedSpace.exp (collisionBlock true) * X *
        NormedSpace.exp ((1 - 2 * (8 : ℝ)) • collisionA) := by
  rw [collisionBlock_exp false, collisionBlock_exp true]

private lemma collision_skew : collisionA.transpose = -collisionA := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [collisionA]

private lemma collision_speed (b : Bool) :
    Real.sqrt
        (8 * (∑ i : Fin 2, ∑ j : Fin 2, (collisionA i j) ^ 2) +
          (∑ i : Fin 1, ∑ j : Fin 2, (collisionB b i j) ^ 2)) <
      12 * Real.pi / 13 := by
  rw [Real.sqrt_lt' (by positivity : 0 < 12 * Real.pi / 13)]
  have hpi : 0 < Real.pi ^ 2 := by positivity
  cases b <;>
    simp [collisionA, collisionB, collisionSign, Fin.sum_univ_two] <;>
    nlinarith

private lemma collision_ne : (collisionA, collisionB false) ≠ (collisionA, collisionB true) := by
  intro h
  have he := congrArg
    (fun v : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 1) (Fin 2) ℝ => v.2 0 1) h
  simp [collisionB, collisionSign] at he
  linarith [Real.pi_pos]

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2403_02079.main) := by
  intro h
  have hRadius := (h 2 (by norm_num) 8 (by norm_num)).1
  have hBound : min (Real.sqrt (2 * (8 : ℝ)) * Real.pi) Real.pi ≤ 12 * Real.pi / 13 := by
    rw [← hRadius]
    with_unfolding_all refine Real.sSup_le ?_ (by positivity)
    intro r hr
    refine le_of_not_gt ?_
    intro hlt
    have hinj := hr.2.1
    apply collision_ne
    apply hinj
    · exact ⟨collision_skew, (collision_speed false).trans hlt⟩
    · exact ⟨collision_skew, (collision_speed true).trans hlt⟩
    · exact collision_frames _
  have hsqrt : Real.sqrt (2 * (8 : ℝ)) = 4 := by
    rw [show (2 * (8 : ℝ)) = (4 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  rw [hsqrt, min_eq_right (by linarith [Real.pi_pos] : Real.pi ≤ 4 * Real.pi)] at hBound
  linarith [Real.pi_pos]
