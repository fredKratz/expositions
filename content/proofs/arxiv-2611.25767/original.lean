/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Marcus Buffett (upstream commit 8c342b30bb66c66227d4541bd843f91dc3d17307).
Proof from @marcusbuffett (PR #131642, commit 85c1de9698c25aed8e2751b47a092f39362b7bac).
Source: https://github.com/lefttosolve2/open-math-agents/blob/85c1de9698c25aed8e2751b47a092f39362b7bac/proofs/arxiv-2611.25767.lean
Changes: added source attribution, normalized line endings, and cleaned up Lean linter warnings.
-/

import OMAStatements.S_arxiv_2611_25767

open MvPolynomial Filter
open scoped Topology

namespace OMA.S_arxiv_2611_25767
noncomputable section

private abbrev x : Form := X 0
private abbrev y : Form := X 1
private abbrev z : Form := X 2

private def q : Form := x*y+x*z+y*z

private def conic (i : Fin 3) : Form := q - C 3 * (X i)^2

private def curve : Form := (conic 0) * (conic 1) * (conic 2)

private def syzygy (i : Fin 3) : Form := q - (X i)^2

private lemma homConic (i : Fin 3) : (conic i).IsHomogeneous 2 := by
  unfold conic q
  apply IsHomogeneous.sub
  · apply IsHomogeneous.add
    · apply IsHomogeneous.add <;> exact (isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)
    · exact (isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)
  · have h := (isHomogeneous_C (σ := Fin 3) (3 : ℂ)).mul ((isHomogeneous_X (R := ℂ) i).pow 2)
    simpa using h

private lemma homCurve : curve.IsHomogeneous 6 :=
  ((homConic 0).mul (homConic 1)).mul (homConic 2)

private lemma homSyzygy (i : Fin 3) : (syzygy i).IsHomogeneous 2 := by
  unfold syzygy q
  apply IsHomogeneous.sub
  · apply IsHomogeneous.add
    · apply IsHomogeneous.add <;> exact (isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)
    · exact (isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)
  · simpa using (isHomogeneous_X (R := ℂ) i).pow 2

private lemma evalConic (a : CubicAmbient) (i : Fin 3) :
    eval a (conic i) = a 0 * a 1 + a 0 * a 2 + a 1 * a 2 - 3 * (a i)^2 := by
  simp [conic, q]

private lemma gradConic (a : CubicAmbient) (i j : Fin 3) :
    eval a (pderiv j (conic i)) =
      (![a 1 + a 2, a 0 + a 2, a 0 + a 1] : Fin 3 → ℂ) j - if i = j then 6 * a i else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [conic, q, map_sub, map_add, Derivation.leibniz, pderiv_X,
      Pi.single_apply, Fin.isValue, Fin.ext_iff, Matrix.cons_val_two] <;>
    ring

private lemma gradCurve (a : CubicAmbient) (j : Fin 3) :
    eval a (pderiv j curve) =
      eval a (pderiv j (conic 0)) * eval a (conic 1) * eval a (conic 2) +
      eval a (conic 0) * eval a (pderiv j (conic 1)) * eval a (conic 2) +
      eval a (conic 0) * eval a (conic 1) * eval a (pderiv j (conic 2)) := by
  simp only [curve, Derivation.leibniz, map_mul, map_add, smul_eq_mul]
  ring

private lemma sumThree {R : Type*} [AddCommMonoid R] (v : Fin 3 → R) :
    ∑ i, v i = v 0 + v 1 + v 2 := by
  rw [Fin.sum_univ_three]

set_option maxHeartbeats 2000000 in
private lemma actualSyzygy : contract syzygy curve = 0 := by
  unfold contract
  rw [sumThree]
  change syzygy 0 * pderiv 0 curve + syzygy 1 * pderiv 1 curve +
    syzygy 2 * pderiv 2 curve = 0
  simp only [syzygy, curve, conic, q, pderiv_mul, pderiv_pow,
    map_add, map_sub, pderiv_X]
  norm_num [Pi.single_apply, Fin.ext_iff, Fin.isValue]
  rw [show (C (3 : ℂ) : Form) = 3 from map_ofNat C 3]
  ring

private lemma nonzeroSyzygy : syzygy ≠ 0 := by
  intro h
  have he := congrArg (eval (![1, 0, 0] : CubicAmbient)) (congrFun h 0)
  norm_num [syzygy, q, Fin.isValue, Matrix.cons_val_two] at he

private lemma nonzeroCurve : curve ≠ 0 := by
  intro h
  have he := congrArg (eval (![1, 2, 3] : CubicAmbient)) h
  norm_num [curve, conic, q, Fin.isValue, Matrix.cons_val_two] at he

private def exp3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

private lemma exp3_inj (a b c A B D : ℕ) :
    exp3 a b c = exp3 A B D ↔ a=A ∧ b=B ∧ c=D := by
  constructor
  · intro h
    exact ⟨by simpa [exp3] using DFunLike.congr_fun h 0,
      by simpa [exp3] using DFunLike.congr_fun h 1,
      by simpa [exp3] using DFunLike.congr_fun h 2⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

private lemma monomial_exp3 (a b c : ℕ) (A : ℂ) :
    monomial (exp3 a b c) A = C A * x^a * y^b * z^c := by
  rw [exp3, add_assoc, monomial_single_add, monomial_single_add]
  rw [show Finsupp.single (2 : Fin 3) c = Finsupp.single 2 c + 0 by simp,
    monomial_single_add]
  simp
  ring

private lemma exp3_degree (a b c : ℕ) : (exp3 a b c).degree = a + b + c := by
  rw [Finsupp.degree_eq_sum]
  simp [exp3, Fin.sum_univ_succ, Fin.isValue, add_assoc]

private lemma expand0 {f : Form} (hf : f.IsHomogeneous 0) :
    ∃ A : ℂ, f = C A := by
  refine ⟨coeff 0 f, ?_⟩
  ext d
  by_cases hd : d = 0
  · simp [hd]
  · have hh : d.degree ≠ 0 := by
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
      intro h
      apply hd
      ext i
      fin_cases i <;> simp at * <;> omega
    simp [coeff_C, Ne.symm hd, hf.coeff_eq_zero hh]

private lemma expand1 {f : Form} (hf : f.IsHomogeneous 1) :
    ∃ A B D : ℂ, f = C A * x + C B * y + C D * z := by
  refine ⟨coeff (exp3 1 0 0) f, coeff (exp3 0 1 0) f, coeff (exp3 0 0 1) f, ?_⟩
  ext e
  have he : e = exp3 (e 0) (e 1) (e 2) := by
    ext i
    fin_cases i <;> simp [exp3, Fin.isValue]
  rw [he]
  generalize e 0 = a, e 1 = b, e 2 = c
  by_cases h : a+b+c=1
  · have hh : (a=1 ∧ b=0 ∧ c=0) ∨ (a=0 ∧ b=1 ∧ c=0) ∨ (a=0 ∧ b=0 ∧ c=1) := by omega
    have hx (t : ℂ) : C t * x = monomial (exp3 1 0 0) t := by simp [monomial_exp3]
    have hy (t : ℂ) : C t * y = monomial (exp3 0 1 0) t := by simp [monomial_exp3]
    have hz (t : ℂ) : C t * z = monomial (exp3 0 0 1) t := by simp [monomial_exp3]
    rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      simp [hx, hy, hz, coeff_monomial, exp3_inj]
  · rw [hf.coeff_eq_zero (by simpa [exp3_degree] using h)]
    symm
    apply IsHomogeneous.coeff_eq_zero _ (by simpa [exp3_degree] using h)
    apply IsHomogeneous.add
    · apply IsHomogeneous.add <;> exact (isHomogeneous_C (σ := Fin 3) (_ : ℂ)).mul (isHomogeneous_X ℂ _)
    · exact (isHomogeneous_C (σ := Fin 3) (_ : ℂ)).mul (isHomogeneous_X ℂ _)

private lemma expand2 {f : Form} (hf : f.IsHomogeneous 2) :
    ∃ A B D E F G : ℂ,
      f = C A * x^2 + C B * y^2 + C D * z^2 + C E * x*y + C F * x*z + C G * y*z := by
  refine ⟨coeff (exp3 2 0 0) f, coeff (exp3 0 2 0) f, coeff (exp3 0 0 2) f,
    coeff (exp3 1 1 0) f, coeff (exp3 1 0 1) f, coeff (exp3 0 1 1) f, ?_⟩
  ext e
  have he : e = exp3 (e 0) (e 1) (e 2) := by
    ext i
    fin_cases i <;> simp [exp3, Fin.isValue]
  rw [he]
  generalize e 0 = a, e 1 = b, e 2 = c
  by_cases h : a+b+c=2
  · have hh : (a=2 ∧ b=0 ∧ c=0) ∨ (a=0 ∧ b=2 ∧ c=0) ∨ (a=0 ∧ b=0 ∧ c=2) ∨
        (a=1 ∧ b=1 ∧ c=0) ∨ (a=1 ∧ b=0 ∧ c=1) ∨ (a=0 ∧ b=1 ∧ c=1) := by omega
    have hx (t : ℂ) : C t * x^2 = monomial (exp3 2 0 0) t := by simp [monomial_exp3]
    have hy (t : ℂ) : C t * y^2 = monomial (exp3 0 2 0) t := by simp [monomial_exp3]
    have hz (t : ℂ) : C t * z^2 = monomial (exp3 0 0 2) t := by simp [monomial_exp3]
    have hxy (t : ℂ) : C t * x*y = monomial (exp3 1 1 0) t := by simp [monomial_exp3]
    have hxz (t : ℂ) : C t * x*z = monomial (exp3 1 0 1) t := by simp [monomial_exp3]
    have hyz (t : ℂ) : C t * y*z = monomial (exp3 0 1 1) t := by simp [monomial_exp3]
    rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      simp [hx, hy, hz, hxy, hxz, hyz, coeff_monomial, exp3_inj]
  · rw [hf.coeff_eq_zero (by simpa [exp3_degree] using h)]
    symm
    apply IsHomogeneous.coeff_eq_zero _ (by simpa [exp3_degree] using h)
    repeat apply IsHomogeneous.add
    · simpa using (isHomogeneous_C (σ := Fin 3) (_ : ℂ)).mul ((isHomogeneous_X ℂ _).pow 2)
    · simpa using (isHomogeneous_C (σ := Fin 3) (_ : ℂ)).mul ((isHomogeneous_X ℂ _).pow 2)
    · simpa using (isHomogeneous_C (σ := Fin 3) (_ : ℂ)).mul ((isHomogeneous_X ℂ _).pow 2)
    · exact ((isHomogeneous_C (σ := Fin 3) (_ : ℂ)).mul (isHomogeneous_X ℂ _)).mul (isHomogeneous_X ℂ _)
    · exact ((isHomogeneous_C (σ := Fin 3) (_ : ℂ)).mul (isHomogeneous_X ℂ _)).mul (isHomogeneous_X ℂ _)
    · exact ((isHomogeneous_C (σ := Fin 3) (_ : ℂ)).mul (isHomogeneous_X ℂ _)).mul (isHomogeneous_X ℂ _)

private lemma evalContract {s : DerivationVector} {f : Form} (u : CubicAmbient)
    (h : contract s f = 0) :
    eval u (s 0) * eval u (pderiv 0 f) + eval u (s 1) * eval u (pderiv 1 f) +
      eval u (s 2) * eval u (pderiv 2 f) = 0 := by
  have he := congrArg (eval u) h
  simpa [contract, Fin.sum_univ_succ, add_assoc, Fin.isValue, Fin.reduceAdd] using he


private lemma syzygyDegree0 (s : DerivationVector) (h : ∀ i, (s i).IsHomogeneous 0)
    (hs : contract s curve = 0) : s = 0 := by
  obtain ⟨A0, hp0⟩ := expand0 (h 0)
  obtain ⟨A1, hp1⟩ := expand0 (h 1)
  obtain ⟨A2, hp2⟩ := expand0 (h 2)
  have hp : s = ![s 0, s 1, s 2] := by
    funext j
    fin_cases j <;> rfl
  have e0 := evalContract (![0 ,1 ,-1] : CubicAmbient) hs
  have e1 := evalContract (![0 ,1 ,1] : CubicAmbient) hs
  have e2 := evalContract (![1 ,-1 ,0] : CubicAmbient) hs
  norm_num [hp0, hp1, hp2, gradCurve, gradConic, evalConic,
    Fin.isValue, Fin.ext_iff, Fin.reduceAdd, Matrix.cons_val_two] at e0 e1 e2
  have h0 : A0 = 0 := by
    linear_combination (1/96 : ℂ) * ((-1) * e0 + (4) * e1 + (-2) * e2)
  have h1 : A1 = 0 := by
    linear_combination (1/96 : ℂ) * ((-1) * e0 + (4) * e1)
  have h2 : A2 = 0 := by
    linear_combination (1/96 : ℂ) * (e0 + (4) * e1)
  -- All coefficients vanish.
  rw [hp, hp0, hp1, hp2]
  funext i
  fin_cases i <;> simp [Fin.isValue, Matrix.cons_val_two, h0, h1, h2]

private lemma syzygyDegree1 (s : DerivationVector) (h : ∀ i, (s i).IsHomogeneous 1)
    (hs : contract s curve = 0) : s = 0 := by
  obtain ⟨A0, A1, A2, hp0⟩ := expand1 (h 0)
  obtain ⟨A3, A4, A5, hp1⟩ := expand1 (h 1)
  obtain ⟨A6, A7, A8, hp2⟩ := expand1 (h 2)
  have hp : s = ![s 0, s 1, s 2] := by
    funext j
    fin_cases j <;> rfl
  have e0 := evalContract (![0 ,1 ,-1] : CubicAmbient) hs
  have e1 := evalContract (![0 ,1 ,1] : CubicAmbient) hs
  have e2 := evalContract (![1 ,-1 ,0] : CubicAmbient) hs
  have e3 := evalContract (![1 ,0 ,-1] : CubicAmbient) hs
  have e4 := evalContract (![1 ,0 ,1] : CubicAmbient) hs
  have e5 := evalContract (![1 ,1 ,0] : CubicAmbient) hs
  have e6 := evalContract (![1 ,-1 ,-1] : CubicAmbient) hs
  have e7 := evalContract (![1 ,-1 ,1] : CubicAmbient) hs
  have e8 := evalContract (![0 ,1 ,-2] : CubicAmbient) hs
  norm_num [hp0, hp1, hp2, gradCurve, gradConic, evalConic,
    Fin.isValue, Fin.ext_iff, Fin.reduceAdd, Matrix.cons_val_two] at e0 e1 e2 e3 e4 e5 e6 e7 e8
  have h0 : A0 = 0 := by
    linear_combination (1/192 : ℂ) * (e0 + (-4) * e1 + (-1) * e2 + (-1) * e3 + (4) * e4 + (4) * e5)
  have h1 : A1 = 0 := by
    linear_combination (1/1728 : ℂ) * ((18) * e0 + (-8) * e1 + (174) * e2 + (-12) * e3 + (-168) * e4 + (168) * e5 + (-18) * e6 + (-45) * e7 + (8) * e8)
  have h2 : A2 = 0 := by
    linear_combination (1/1728 : ℂ) * ((80) * e1 + (-210) * e2 + (-24) * e3 + (168) * e4 + (-168) * e5 + (36) * e6 + (45) * e7 + (-8) * e8)
  have h3 : A3 = 0 := by
    linear_combination (1/1728 : ℂ) * ((-18) * e0 + (8) * e1 + (-156) * e2 + (12) * e3 + (168) * e4 + (-96) * e5 + (18) * e6 + (45) * e7 + (-8) * e8)
  have h4 : A4 = 0 := by
    linear_combination (1/192 : ℂ) * ((-1) * e0 + (4) * e1 + (-1) * e2 + e3 + (-4) * e4 + (4) * e5)
  have h5 : A5 = 0 := by
    linear_combination (1/1728 : ℂ) * ((-18) * e0 + (-8) * e1 + (120) * e2 + (6) * e3 + (-96) * e4 + (96) * e5 + (-18) * e6 + (-27) * e7 + (8) * e8)
  have h6 : A6 = 0 := by
    linear_combination (1/1728 : ℂ) * ((-80) * e1 + (210) * e2 + (42) * e3 + (-96) * e4 + (168) * e5 + (-36) * e6 + (-45) * e7 + (8) * e8)
  have h7 : A7 = 0 := by
    linear_combination (1/1728 : ℂ) * ((36) * e0 + (80) * e1 + (-120) * e2 + (-6) * e3 + (96) * e4 + (-96) * e5 + (18) * e6 + (27) * e7 + (-8) * e8)
  have h8 : A8 = 0 := by
    linear_combination (1/192 : ℂ) * ((-1) * e0 + (4) * e1 + e2 + (-1) * e3 + (4) * e4 + (-4) * e5)
  -- All coefficients vanish.
  rw [hp, hp0, hp1, hp2]
  funext i
  fin_cases i <;> simp [Fin.isValue, Matrix.cons_val_two, h0, h1, h2, h3, h4, h5, h6, h7, h8]

private lemma syzygyDegree2 (s : DerivationVector) (h : ∀ i, (s i).IsHomogeneous 2)
    (hs : contract s curve = 0) : ∃ k : ℂ, s = fun i => C k * syzygy i := by
  obtain ⟨A0, A1, A2, A3, A4, A5, hp0⟩ := expand2 (h 0)
  obtain ⟨A6, A7, A8, A9, A10, A11, hp1⟩ := expand2 (h 1)
  obtain ⟨A12, A13, A14, A15, A16, A17, hp2⟩ := expand2 (h 2)
  have hp : s = ![s 0, s 1, s 2] := by
    funext j
    fin_cases j <;> rfl
  have e0 := evalContract (![0 ,1 ,-1] : CubicAmbient) hs
  have e1 := evalContract (![0 ,1 ,1] : CubicAmbient) hs
  have e2 := evalContract (![1 ,-1 ,0] : CubicAmbient) hs
  have e3 := evalContract (![1 ,0 ,-1] : CubicAmbient) hs
  have e4 := evalContract (![1 ,0 ,1] : CubicAmbient) hs
  have e5 := evalContract (![1 ,1 ,0] : CubicAmbient) hs
  have e6 := evalContract (![1 ,-1 ,-1] : CubicAmbient) hs
  have e7 := evalContract (![1 ,-1 ,1] : CubicAmbient) hs
  have e8 := evalContract (![1 ,1 ,-1] : CubicAmbient) hs
  have e9 := evalContract (![0 ,1 ,-2] : CubicAmbient) hs
  have e10 := evalContract (![0 ,1 ,2] : CubicAmbient) hs
  have e11 := evalContract (![0 ,2 ,-1] : CubicAmbient) hs
  have e12 := evalContract (![0 ,2 ,1] : CubicAmbient) hs
  have e13 := evalContract (![1 ,-2 ,0] : CubicAmbient) hs
  have e14 := evalContract (![1 ,0 ,-2] : CubicAmbient) hs
  have e15 := evalContract (![1 ,-2 ,-1] : CubicAmbient) hs
  have e16 := evalContract (![1 ,-1 ,-2] : CubicAmbient) hs
  norm_num [hp0, hp1, hp2, gradCurve, gradConic, evalConic,
    Fin.isValue, Fin.ext_iff, Fin.reduceAdd, Matrix.cons_val_two] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16
  have h1 : A1 = 0 := by
    linear_combination (1/3421440 : ℂ) * ((-130240) * e0 + (200640) * e1 + (-18000) * e2 + (31500) * e3 + (21120) * e4 + (-29040) * e5 + (-6075) * e6 + (4665) * e7 + (-2595) * e8 + (4848) * e9 + (-6688) * e10 + (5976) * e11 + (-14696) * e12 + (-120) * e13 + (-2760) * e14 + (660) * e15 + (1320) * e16)
  have h2 : A2 = 0 := by
    linear_combination (1/3421440 : ℂ) * ((130240) * e0 + (200640) * e1 + (31500) * e2 + (-18000) * e3 + (-29040) * e4 + (21120) * e5 + (-6075) * e6 + (-2595) * e7 + (4665) * e8 + (-5976) * e9 + (-14696) * e10 + (-4848) * e11 + (-6688) * e12 + (-2760) * e13 + (-120) * e14 + (1320) * e15 + (660) * e16)
  have h3 : A3 = -A0 := by
    linear_combination (1/3421440 : ℂ) * ((-391600) * e0 + (-126720) * e1 + (-270720) * e2 + (52020) * e3 + (211200) * e4 + (-44880) * e5 + (44955) * e6 + (27255) * e7 + (-15645) * e8 + (18192) * e9 + (12320) * e10 + (19560) * e11 + (-9944) * e12 + (13560) * e13 + (-4920) * e14 + (-3300) * e15 + (-2640) * e16)
  have h4 : A4 = -A0 := by
    linear_combination (1/3421440 : ℂ) * ((391600) * e0 + (-126720) * e1 + (52020) * e2 + (-270720) * e3 + (-44880) * e4 + (211200) * e5 + (44955) * e6 + (-15645) * e7 + (27255) * e8 + (-19560) * e9 + (-9944) * e10 + (-18192) * e11 + (12320) * e12 + (-4920) * e13 + (13560) * e14 + (-2640) * e15 + (-3300) * e16)
  have h5 : A5 = -A0 := by
    linear_combination (1/285120 : ℂ) * ((-47960) * e1 + (-10710) * e2 + (-10710) * e3 + (6600) * e4 + (6600) * e5 + (6075) * e6 + (120) * e7 + (120) * e8 + (-8) * e9 + (2376) * e10 + (8) * e11 + (2376) * e12 + (780) * e13 + (780) * e14 + (-660) * e15 + (-660) * e16)
  have h6 : A6 = 0 := by
    linear_combination (1/1710720 : ℂ) * ((172700) * e0 + (-95040) * e1 + (68670) * e2 + (-36270) * e3 + (-38280) * e4 + (85800) * e5 + (-1215) * e6 + (-4875) * e7 + (5685) * e8 + (-6396) * e9 + (-748) * e10 + (-8124) * e11 + (10252) * e12 + (-3720) * e13 + (1560) * e14 + (-330) * e15 + (330) * e16)
  have h7 : A7 = A0 := by
    linear_combination (1/1140480 : ℂ) * ((15400) * e0 + (105600) * e1 + (56340) * e2 + (6840) * e3 + (-44880) * e4 + (5280) * e5 + (-14175) * e6 + (-5835) * e7 + (1425) * e8 + (-1800) * e9 + (-3608) * e10 + (-1104) * e11 + (-3520) * e12 + (-2040) * e13 + (600) * e14 + (1320) * e15 + (660) * e16)
  have h8 : A8 = 0 := by
    linear_combination (1/684288 : ℂ) * ((-704) * e0 + (-14784) * e1 + (-6300) * e2 + (3600) * e3 + (5808) * e4 + (-4224) * e5 + (1215) * e6 + (519) * e7 + (-933) * e8 + (-72) * e9 + (1672) * e10 + (336) * e11 + (704) * e12 + (552) * e13 + (24) * e14 + (-264) * e15 + (-132) * e16)
  have h9 : A9 = -A0 := by
    linear_combination (1/3421440 : ℂ) * ((130240) * e0 + (-200640) * e1 + (-17640) * e2 + (-31500) * e3 + (-21120) * e4 + (171600) * e5 + (6075) * e6 + (-4665) * e7 + (2595) * e8 + (-4848) * e9 + (6688) * e10 + (-5976) * e11 + (14696) * e12 + (120) * e13 + (2760) * e14 + (-660) * e15 + (-1320) * e16)
  have h10 : A10 = -A0 := by
    linear_combination (1/1140480 : ℂ) * ((-5280) * e0 + (24640) * e1 + (-10620) * e2 + (-20520) * e3 + (29040) * e4 + (15840) * e5 + (945) * e6 + (4305) * e7 + (2325) * e8 + (472) * e9 + (264) * e10 + (-208) * e11 + (-4224) * e12 + (-1800) * e13 + (840) * e14 + (1320) * e15 + (-660) * e16)
  have h11 : A11 = -A0 := by
    linear_combination (1/1710720 : ℂ) * ((39160) * e0 + (-50160) * e1 + (-19260) * e2 + (-68760) * e3 + (2640) * e4 + (52800) * e5 + (18225) * e6 + (195) * e7 + (7455) * e8 + (-816) * e9 + (3520) * e10 + (-2880) * e11 + (1232) * e12 + (-960) * e13 + (1680) * e14 + (-660) * e15 + (-1320) * e16)
  have h12 : A12 = 0 := by
    linear_combination (1/1710720 : ℂ) * ((-172700) * e0 + (-95040) * e1 + (-36270) * e2 + (68670) * e3 + (85800) * e4 + (-38280) * e5 + (-1215) * e6 + (5685) * e7 + (-4875) * e8 + (8124) * e9 + (10252) * e10 + (6396) * e11 + (-748) * e12 + (1560) * e13 + (-3720) * e14 + (330) * e15 + (-330) * e16)
  have h13 : A13 = 0 := by
    linear_combination (1/684288 : ℂ) * ((704) * e0 + (-14784) * e1 + (3600) * e2 + (-6300) * e3 + (-4224) * e4 + (5808) * e5 + (1215) * e6 + (-933) * e7 + (519) * e8 + (-336) * e9 + (704) * e10 + (72) * e11 + (1672) * e12 + (24) * e13 + (552) * e14 + (-132) * e15 + (-264) * e16)
  have h14 : A14 = A0 := by
    linear_combination (1/1140480 : ℂ) * ((-15400) * e0 + (105600) * e1 + (6840) * e2 + (56340) * e3 + (5280) * e4 + (-44880) * e5 + (-14175) * e6 + (1425) * e7 + (-5835) * e8 + (1104) * e9 + (-3520) * e10 + (1800) * e11 + (-3608) * e12 + (600) * e13 + (-2040) * e14 + (660) * e15 + (1320) * e16)
  have h15 : A15 = -A0 := by
    linear_combination (1/1140480 : ℂ) * ((5280) * e0 + (24640) * e1 + (-20520) * e2 + (-10620) * e3 + (15840) * e4 + (29040) * e5 + (945) * e6 + (2325) * e7 + (4305) * e8 + (208) * e9 + (-4224) * e10 + (-472) * e11 + (264) * e12 + (840) * e13 + (-1800) * e14 + (-660) * e15 + (1320) * e16)
  have h16 : A16 = -A0 := by
    linear_combination (1/3421440 : ℂ) * ((-130240) * e0 + (-200640) * e1 + (-31500) * e2 + (-17640) * e3 + (171600) * e4 + (-21120) * e5 + (6075) * e6 + (2595) * e7 + (-4665) * e8 + (5976) * e9 + (14696) * e10 + (4848) * e11 + (6688) * e12 + (2760) * e13 + (120) * e14 + (-1320) * e15 + (-660) * e16)
  have h17 : A17 = -A0 := by
    linear_combination (1/1710720 : ℂ) * ((-39160) * e0 + (-50160) * e1 + (-68760) * e2 + (-19260) * e3 + (52800) * e4 + (2640) * e5 + (18225) * e6 + (7455) * e7 + (195) * e8 + (2880) * e9 + (1232) * e10 + (816) * e11 + (3520) * e12 + (1680) * e13 + (-960) * e14 + (-1320) * e15 + (-660) * e16)
  refine ⟨-A0, ?_⟩
  rw [hp, hp0, hp1, hp2]
  funext i
  fin_cases i <;> simp [Fin.isValue, Matrix.cons_val_two, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    syzygy, q, map_neg] <;> ring

private lemma firstIntegral1 (g : Form) (h : g.IsHomogeneous 1)
    (hg : contract syzygy g = 0) : g = 0 := by
  obtain ⟨A0, A1, A2, hp⟩ := expand1 h
  have e0 := evalContract (![1 ,0 ,0] : CubicAmbient) hg
  have e1 := evalContract (![0 ,1 ,0] : CubicAmbient) hg
  have e2 := evalContract (![0 ,0 ,1] : CubicAmbient) hg
  norm_num [hp, syzygy, q, pderiv_X, pderiv_pow, pderiv_C_mul,
    Derivation.leibniz, map_add, Pi.single_apply, Fin.isValue, Fin.ext_iff, Matrix.cons_val_two] at e0 e1 e2
  have h0 : A0 = 0 := e0
  have h1 : A1 = 0 := e1
  have h2 : A2 = 0 := e2
  simp [hp,h0, h1, h2]

private lemma firstIntegral2 (g : Form) (h : g.IsHomogeneous 2)
    (hg : contract syzygy g = 0) : g = 0 := by
  obtain ⟨A0, A1, A2, A3, A4, A5, hp⟩ := expand2 h
  have e0 := evalContract (![1 ,0 ,0] : CubicAmbient) hg
  have e1 := evalContract (![0 ,1 ,0] : CubicAmbient) hg
  have e2 := evalContract (![0 ,0 ,1] : CubicAmbient) hg
  have e3 := evalContract (![1 ,1 ,1] : CubicAmbient) hg
  have e4 := evalContract (![-3 ,-3 ,1] : CubicAmbient) hg
  have e5 := evalContract (![-3 ,1 ,-3] : CubicAmbient) hg
  norm_num [hp, syzygy, q, pderiv_X, pderiv_pow, pderiv_C_mul,
    Derivation.leibniz, map_add, Pi.single_apply, Fin.isValue, Fin.ext_iff, Matrix.cons_val_two] at e0 e1 e2 e3 e4 e5
  have h0 : A0 = 0 := e0
  have h1 : A1 = 0 := e1
  have h2 : A2 = 0 := e2
  rw [h0,h1,h2] at e3 e4 e5
  have h3 : A3 = 0 := by
    linear_combination (1/48 : ℂ) * ((3) * e3 + e4)
  have h4 : A4 = 0 := by
    linear_combination (1/48 : ℂ) * ((3) * e3 + e5)
  have h5 : A5 = 0 := by
    linear_combination (1/48 : ℂ) * ((6) * e3 + (-1) * e4 + (-1) * e5)
  simp [hp,h0, h1, h2, h3, h4, h5]

private def common (p : ℂ × ℂ) : ℂ := p.1 + p.2 + p.1 * p.2

private def c0 (p : ℂ × ℂ) : ℂ := common p - 3
private def c1 (p : ℂ × ℂ) : ℂ := common p - 3 * p.1^2
private def c2 (p : ℂ × ℂ) : ℂ := common p - 3 * p.2^2

private lemma chartValues (i : Fin 3) (p : ℂ × ℂ) :
    affineChart i p i = 1 ∧ affineChart i p (i+1) = p.1 ∧ affineChart i p (i+2) = p.2 := by
  fin_cases i <;> simp [affineChart, Fin.ext_iff, Fin.isValue]

private lemma chartCurve (i : Fin 3) (p : ℂ × ℂ) :
    eval (affineChart i p) curve = c0 p * c1 p * c2 p := by
  fin_cases i <;>
    simp [curve, evalConic, affineChart, c0, c1, c2, common,
      Fin.ext_iff, Fin.isValue] <;> ring

private lemma conicGradientNonzero (i : Fin 3) (w : CubicAmbient)
    (h : ∀ j, eval w (pderiv j (conic i)) = 0) : w = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  fin_cases i <;>
    norm_num [gradConic, Fin.ext_iff, Fin.isValue, Matrix.cons_val_two] at h0 h1 h2
  all_goals
    ext j
    fin_cases j
  all_goals
    try rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl] at h2
  · change w 0 = 0
    linear_combination (-1/8 : ℂ) * (h0-h1-h2)
  · change w 1 = 0
    linear_combination (1/8 : ℂ) * (h0-h1+7*h2)
  · change w 2 = 0
    linear_combination (1/8 : ℂ) * (h0+7*h1-h2)
  · change w 0 = 0
    linear_combination (1/8 : ℂ) * (7*h2-h0+h1)
  · change w 1 = 0
    linear_combination (-1/8 : ℂ) * (h1-h0-h2)
  · change w 2 = 0
    linear_combination (1/8 : ℂ) * (7*h0+h1-h2)
  · change w 0 = 0
    linear_combination (1/8 : ℂ) * (-h0+7*h1+h2)
  · change w 1 = 0
    linear_combination (1/8 : ℂ) * (7*h0-h1+h2)
  · change w 2 = 0
    linear_combination (-1/8 : ℂ) * (h2-h0-h1)

private lemma singularPair (w : CubicAmbient) (hw : w ≠ 0) (hz : eval w curve = 0)
    (hg : ∀ j, eval w (pderiv j curve) = 0) :
    ∃ i j : Fin 3, i ≠ j ∧ eval w (conic i) = 0 ∧ eval w (conic j) = 0 := by
  have hor : (eval w (conic 0) = 0 ∨ eval w (conic 1) = 0) ∨ eval w (conic 2) = 0 := by
    simpa only [curve, map_mul, mul_eq_zero] using hz
  by_contra! hn
  rcases hor with (h0 | h1) | h2
  · have n1 := hn 0 1 (by decide) h0
    have n2 := hn 0 2 (by decide) h0
    apply hw (conicGradientNonzero 0 w ?_)
    intro j
    have h := hg j
    simp [gradCurve, h0, mul_eq_zero, n1, n2] at h
    exact h
  · have n0 := hn 1 0 (by decide) h1
    have n2 := hn 1 2 (by decide) h1
    apply hw (conicGradientNonzero 1 w ?_)
    intro j
    have h := hg j
    simp [gradCurve, h1, mul_eq_zero, n0, n2] at h
    exact h
  · have n0 := hn 2 0 (by decide) h2
    have n1 := hn 2 1 (by decide) h2
    apply hw (conicGradientNonzero 2 w ?_)
    intro j
    have h := hg j
    simp [gradCurve, h2, mul_eq_zero, n0, n1] at h
    exact h

private lemma twoConicsAt {a b c : ℂ}
    (h : a*b + a*c + b*c - 3*b^2 = 0) (h' : a*b + a*c + b*c - 3*c^2 = 0) :
    (b = 0 ∧ c = 0) ∨ (a = b ∧ b = c) := by
  have hh : (b-c)*(b+c)=0 := by linear_combination (h'-h)/3
  rcases mul_eq_zero.mp hh with eq | neg
  · have hc : c=b := by linear_combination -eq
    subst c
    have ht : b*(a-b)=0 := by linear_combination h/2
    rcases mul_eq_zero.mp ht with hz | he
    · exact Or.inl ⟨hz,hz⟩
    · exact Or.inr ⟨sub_eq_zero.mp he,rfl⟩
  · have hc : c= -b := by linear_combination neg
    subst c
    have hz : b*b=0 := by linear_combination -h/4
    have hb := (mul_eq_zero.mp hz).elim id id
    exact Or.inl ⟨hb, by simp [hb]⟩

private lemma pairShape (w : CubicAmbient) (i j : Fin 3) (hne : i ≠ j)
    (hi : eval w (conic i) = 0) (hj : eval w (conic j) = 0) :
    (∃ k : Fin 3, ∀ l ≠ k, w l = 0) ∨ (∀ k l : Fin 3, w k = w l) := by
  fin_cases i <;> fin_cases j <;> simp [Fin.ext_iff, Fin.isValue] at hne
  · change eval w (conic 0) = 0 at hi
    change eval w (conic 1) = 0 at hj
    simp only [evalConic] at hi hj
    have h := twoConicsAt (a := w 2) (b := w 0) (c := w 1)
      (by linear_combination hi) (by linear_combination hj)
    rcases h with hz | he
    · left
      refine ⟨2, ?_⟩
      intro l hl
      fin_cases l <;> simp_all [Fin.ext_iff, Fin.isValue]
    · right
      intro k l
      fin_cases k <;> fin_cases l <;> grind
  · change eval w (conic 0) = 0 at hi
    change eval w (conic 2) = 0 at hj
    simp only [evalConic] at hi hj
    have h := twoConicsAt (a := w 1) (b := w 0) (c := w 2)
      (by linear_combination hi) (by linear_combination hj)
    rcases h with hz | he
    · left
      refine ⟨1, ?_⟩
      intro l hl
      fin_cases l <;> simp_all [Fin.ext_iff, Fin.isValue]
    · right
      intro k l
      fin_cases k <;> fin_cases l <;> grind
  · change eval w (conic 1) = 0 at hi
    change eval w (conic 0) = 0 at hj
    simp only [evalConic] at hi hj
    have h := twoConicsAt (a := w 2) (b := w 1) (c := w 0)
      (by linear_combination hi) (by linear_combination hj)
    rcases h with hz | he
    · left
      refine ⟨2, ?_⟩
      intro l hl
      fin_cases l <;> simp_all [Fin.ext_iff, Fin.isValue]
    · right
      intro k l
      fin_cases k <;> fin_cases l <;> grind
  · change eval w (conic 1) = 0 at hi
    change eval w (conic 2) = 0 at hj
    simp only [evalConic] at hi hj
    have h := twoConicsAt (a := w 0) (b := w 1) (c := w 2)
      (by linear_combination hi) (by linear_combination hj)
    rcases h with hz | he
    · left
      refine ⟨0, ?_⟩
      intro l hl
      fin_cases l <;> simp_all [Fin.ext_iff, Fin.isValue]
    · right
      intro k l
      fin_cases k <;> fin_cases l <;> grind
  · change eval w (conic 2) = 0 at hi
    change eval w (conic 0) = 0 at hj
    simp only [evalConic] at hi hj
    have h := twoConicsAt (a := w 1) (b := w 2) (c := w 0)
      (by linear_combination hi) (by linear_combination hj)
    rcases h with hz | he
    · left
      refine ⟨1, ?_⟩
      intro l hl
      fin_cases l <;> simp_all [Fin.ext_iff, Fin.isValue]
    · right
      intro k l
      fin_cases k <;> fin_cases l <;> grind
  · change eval w (conic 2) = 0 at hi
    change eval w (conic 1) = 0 at hj
    simp only [evalConic] at hi hj
    have h := twoConicsAt (a := w 0) (b := w 2) (c := w 1)
      (by linear_combination hi) (by linear_combination hj)
    rcases h with hz | he
    · left
      refine ⟨0, ?_⟩
      intro l hl
      fin_cases l <;> simp_all [Fin.ext_iff, Fin.isValue]
    · right
      intro k l
      fin_cases k <;> fin_cases l <;> grind

private lemma singularLocations (i : Fin 3) (p : ℂ × ℂ)
    (h : SingularInChart curve i p) : p = (0,0) ∨ p = (1,1) := by
  obtain ⟨h0,h1,h2⟩ := chartValues i p
  have hn : affineChart i p ≠ 0 := by
    intro hh
    simp [hh] at h0
  obtain ⟨j,k,hjk,hj,hk⟩ := singularPair _ hn h.1 h.2
  rcases pairShape _ j k hjk hj hk with ⟨l, hl⟩ | hconst
  · left
    have hl' : i = l := by by_contra hh; rw [hl i hh] at h0; norm_num at h0
    subst l
    have hne1 : i + 1 ≠ i := by fin_cases i <;> decide
    have hne2 : i + 2 ≠ i := by fin_cases i <;> decide
    exact Prod.ext (h1.symm.trans (hl _ hne1)) (h2.symm.trans (hl _ hne2))
  · right
    exact Prod.ext (h1.symm.trans ((hconst _ i).trans h0))
      (h2.symm.trans ((hconst _ i).trans h0))

private lemma singularAtOrigin : SingularInChart curve 0 (0,0) := by
  refine ⟨by simp [chartCurve, c0, c1, c2, common], ?_⟩
  intro j
  simp [gradCurve, evalConic, affineChart, Fin.ext_iff, Fin.isValue]

private lemma irreducibleConicForm (i j k : Fin 3) (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) :
    Irreducible (((X i + X k) * X j + (X i * X k - C 3 * X i ^ 2)) : Form) := by
  let L : Form := X i + X k
  let Q : Form := X i * X k - C 3 * X i ^ 2
  have hL : L ≠ 0 := by
    intro hz
    have he := congrArg (eval (Pi.single i (1 : ℂ))) hz
    simp [L, Ne.symm hik] at he
  have hhom : L.IsHomogeneous 1 := (isHomogeneous_X ℂ i).add (isHomogeneous_X ℂ k)
  have hir : Irreducible L :=
    irreducible_of_totalDegree_eq_one (hhom.totalDegree hL)
      (fun a _ => by
        by_cases ha : a = 0
        · subst a
          have hf : L.coeff (Finsupp.single i 1) ≠ 0 := by
            simp [L, coeff_X, Ne.symm hik, Finsupp.single_left_inj]
          exact False.elim (hf (by simpa using (‹∀ l, (0 : ℂ) ∣ L.coeff l›
            (Finsupp.single i 1))))
        · exact isUnit_iff_ne_zero.mpr ha)
  change Irreducible (L * X j + Q)
  apply irreducible_mul_X_add _ _ _ hL
  · intro h
    have hm := vars_add_subset (X i : Form) (X k) h
    simp [Ne.symm hij, hjk] at hm
  · intro h
    have hs : j ∈ ((X i * X k : Form) - C 3 * X i ^ 2).vars := h
    have hsub : ((X i * X k : Form) - C 3 * X i ^ 2).vars ⊆
        (X i * X k : Form).vars ∪ (C 3 * X i ^ 2 : Form).vars :=
      by simpa only [sub_eq_add_neg, vars_neg] using
        (vars_add_subset (X i * X k : Form) (-(C 3 * X i ^ 2 : Form)))
    have hm := hsub hs
    rcases Finset.mem_union.mp hm with h1 | h2
    · have hm := vars_mul (X i : Form) (X k) h1
      simp [Ne.symm hij, hjk] at hm
    · have hm := vars_mul (C 3 : Form) (X i ^ 2) h2
      have hp : j ∈ (X i ^ 2 : Form).vars := by simpa using hm
      have hx := vars_pow (X i : Form) 2 hp
      simp [Ne.symm hij] at hx
  · apply hir.isRelPrime_iff_not_dvd.mpr
    rintro ⟨s, hs⟩
    let w : CubicAmbient := fun n => if n = i then 1 else if n = k then -1 else 0
    have hLi : eval w L = 0 := by simp [L, w, Ne.symm hik]
    have hQi : eval w Q = -4 := by norm_num [Q, w, hik, Ne.symm hik]
    rw [hs, map_mul, hLi, zero_mul] at hQi
    norm_num at hQi

private lemma irreducibleConic (i : Fin 3) : Irreducible (conic i) := by
  fin_cases i
  · convert irreducibleConicForm 0 1 2 (by decide) (by decide) (by decide) using 1
    simp only [conic, q]
    change x*y+x*z+y*z - C 3 * x^2 = (x+z)*y + (x*z - C 3*x^2)
    ring
  · convert irreducibleConicForm 1 2 0 (by decide) (by decide) (by decide) using 1
    simp only [conic, q]
    change x*y+x*z+y*z - C 3 * y^2 = (y+x)*z + (y*x - C 3*y^2)
    ring
  · convert irreducibleConicForm 2 0 1 (by decide) (by decide) (by decide) using 1
    simp only [conic, q]
    change x*y+x*z+y*z - C 3 * z^2 = (z+y)*x + (z*y - C 3*z^2)
    ring

private lemma distinctConics (i j : Fin 3) (h : i ≠ j) :
    IsRelPrime (conic i) (conic j) := by
  apply (irreducibleConic i).isRelPrime_iff_not_dvd.mpr
  rintro ⟨g, hg⟩
  let w : CubicAmbient := Pi.single j 1
  have he : eval w (conic i) = 0 := by
    fin_cases i <;> fin_cases j <;> simp [Fin.ext_iff, Fin.isValue] at h
    all_goals norm_num [evalConic, w, Pi.single_apply, Fin.ext_iff, Fin.isValue]
  have he' : eval w (conic j) = -3 := by
    fin_cases j <;> norm_num [evalConic, w, Pi.single_apply, Fin.ext_iff, Fin.isValue]
  rw [hg, map_mul, he, zero_mul] at he'
  norm_num at he'

private lemma reducedCurve : Squarefree curve := by
  apply squarefree_mul_iff.mpr
  refine ⟨(distinctConics 0 2 (by decide)).mul_left (distinctConics 1 2 (by decide)), ?_,
    (irreducibleConic 2).squarefree⟩
  exact squarefree_mul_iff.mpr ⟨distinctConics 0 1 (by decide),
    (irreducibleConic 0).squarefree, (irreducibleConic 1).squarefree⟩

private abbrev Plane := ℂ × ℂ
private abbrev fstL := ContinuousLinearMap.fst ℂ ℂ ℂ
private abbrev sndL := ContinuousLinearMap.snd ℂ ℂ ℂ

private lemma analyticFst (p : Plane) : AnalyticAt ℂ (fun w : Plane => w.1) p :=
  analyticAt_fst

private lemma analyticSnd (p : Plane) : AnalyticAt ℂ (fun w : Plane => w.2) p :=
  analyticAt_snd

private lemma analytic_near {f : Plane → ℂ} {p : Plane}
    (hf : AnalyticAt ℂ f p) (h : f p ≠ 0) : ∀ᶠ w in 𝓝 p, f w ≠ 0 :=
  hf.continuousAt.eventually_ne h

private lemma multiplyVanishing {f g : Plane → ℂ} {p : Plane} {L : Plane →L[ℂ] ℂ}
    (hf : AnalyticAt ℂ f p) (hg : HasFDerivAt g L p) (h : g p = 0) :
    HasFDerivAt (fun w => f w * g w) (f p • L) p := by
  have hd := hf.differentiableAt.hasFDerivAt.mul hg
  let D := fderiv ℂ f p
  change HasFDerivAt (fun w => f w * g w) (f p • L + g p • D) p at hd
  have he : f p • L + g p • D = f p • L := by
    apply ContinuousLinearMap.ext
    intro w
    change f p * L w + g p * D w = f p * L w
    simp [h]
  exact he ▸ hd

private lemma zeroDerivativeProduct {f g : Plane → ℂ} {p : Plane}
    {L M : Plane →L[ℂ] ℂ} (hf : HasFDerivAt f L p) (hg : HasFDerivAt g M p)
    (hfp : f p = 0) (hgp : g p = 0) :
    HasFDerivAt (fun w => f w * g w) (0 : Plane →L[ℂ] ℂ) p := by
  have hd := hf.mul hg
  change HasFDerivAt (fun w => f w * g w) (f p • M + g p • L) p at hd
  have he : f p • M + g p • L = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    change f p * M w + g p * L w = 0
    simp [hfp, hgp]
  exact he ▸ hd

private lemma scaleZeroDerivative {a f : Plane → ℂ} {p : Plane}
    (ha : AnalyticAt ℂ a p) (hf : HasFDerivAt f (0 : Plane →L[ℂ] ℂ) p) (hz : f p = 0) :
    HasFDerivAt (fun w => a w * f w) (0 : Plane →L[ℂ] ℂ) p := by
  have hd := multiplyVanishing ha hf hz
  have hmap : a p • (0 : Plane →L[ℂ] ℂ) = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    change a p * 0 = 0
    exact mul_zero _
  exact hmap ▸ hd

private lemma injectivePairDerivative {u v : Plane → ℂ} {p : Plane}
    {L M : Plane →L[ℂ] ℂ} (hu : HasFDerivAt u L p) (hv : HasFDerivAt v M p)
    (h : ∀ a, L a = 0 → M a = 0 → a = 0) :
    Function.Injective (fderiv ℂ (fun w => (u w, v w)) p) := by
  rw [(hu.prodMk hv).fderiv]
  intro a b he
  have hL := congrArg Prod.fst he
  have hM := congrArg Prod.snd he
  change L a = L b at hL
  change M a = M b at hM
  apply sub_eq_zero.mp
  exact h (a-b) (by simp [map_sub, hL]) (by simp [map_sub, hM])

private def nodeModel : BinaryForm := X 0 * X 1 * (X 0 + X 1)

private lemma nodeHom : nodeModel.IsWeightedHomogeneous ![1,1] 3 := by
  have hx : (X 0 : BinaryForm).IsWeightedHomogeneous ![1,1] 1 :=
    isWeightedHomogeneous_X ℂ ![1,1] 0
  have hy : (X 1 : BinaryForm).IsWeightedHomogeneous ![1,1] 1 :=
    isWeightedHomogeneous_X ℂ ![1,1] 1
  exact (hx.mul hy).mul (hx.add hy)

private lemma nodeIsolated (w : Fin 2 → ℂ) (h : eval w nodeModel = 0)
    (hd : ∀ i, eval w (pderiv i nodeModel) = 0) : w = 0 := by
  have h0 := hd 0
  have h1 := hd 1
  simp [nodeModel, pderiv_X] at h h0 h1
  rcases h with (hz | hz) | hz
  · rw [hz] at h0
    simp at h0
    have hz1 : w 1 = 0 := h0
    ext j
    fin_cases j <;> assumption
  · rw [hz] at h1
    simp at h1
    have hz0 : w 0 = 0 := h1
    ext j
    fin_cases j <;> assumption
  · rw [hz, zero_mul, add_zero, mul_eq_zero] at h0
    have hz0 : w 0 = 0 := by
      rcases h0 with h | h
      · exact h
      · linear_combination hz - h
    have hz1 : w 1 = 0 := by linear_combination hz - hz0
    ext j
    fin_cases j <;> assumption

set_option maxHeartbeats 3000000 in
private lemma tripleModel (i : Fin 3) : LocalWeightedModel curve i (1,1) (2/3) := by
  let x' (w : Plane) := w.1 - 1
  let y' (w : Plane) := w.2 - 1
  let total (w : Plane) := (-4 - 3 * y' w) / 2
  let denom (w : Plane) := -6 - 3 * x' w
  let B (w : Plane) := (2 + y' w) * (1 - total w) / denom w
  let A (w : Plane) := total w - B w
  let U (w : Plane) := A w * c0 w
  let V (w : Plane) := B w * c1 w
  let W (w : Plane) := (A w * B w)⁻¹
  have ax : AnalyticAt ℂ (fun w : Plane => w.1) (1,1) := analyticFst _
  have ay : AnalyticAt ℂ (fun w : Plane => w.2) (1,1) := analyticSnd _
  have hp : denom (1,1) ≠ 0 := by norm_num [denom, x']
  have hd : AnalyticAt ℂ denom (1,1) := by dsimp [denom,x']; fun_prop
  have hB : AnalyticAt ℂ B (1,1) := by
    apply AnalyticAt.div _ hd hp
    dsimp [total,y']
    fun_prop
  have hA : AnalyticAt ℂ A (1,1) := by
    apply AnalyticAt.sub _ hB
    dsimp [total,y']
    fun_prop
  have hB0 : B (1,1) = -1 := by norm_num [B, total, denom, x', y']
  have hA0 : A (1,1) = -1 := by norm_num [A, total, y', hB0]
  have hc0 : AnalyticAt ℂ c0 (1,1) := by unfold c0 common; fun_prop
  have hc1 : AnalyticAt ℂ c1 (1,1) := by unfold c1 common; fun_prop
  have hU : AnalyticAt ℂ U (1,1) := hA.mul hc0
  have hV : AnalyticAt ℂ V (1,1) := hB.mul hc1
  have hW : AnalyticAt ℂ W (1,1) := (hA.mul hB).inv (by norm_num [hA0,hB0])
  refine ⟨1,1,3,nodeModel,U,V,W,by decide,by decide,by decide,by decide,by decide,by norm_num,nodeHom,nodeIsolated,
    hU,hV,hW,by norm_num [U,c0,common],by norm_num [V,c1,common],by norm_num [W,hA0,hB0],?_,?_⟩
  · have dx : HasFDerivAt x' fstL (1,1) := hasFDerivAt_fst.sub_const 1
    have dy : HasFDerivAt y' sndL (1,1) := hasFDerivAt_snd.sub_const 1
    have hx0 : x' (1,1) = 0 := by simp [x']
    have hy0 : y' (1,1) = 0 := by simp [y']
    have dxy := zeroDerivativeProduct dx dy hx0 hy0
    have dxx := zeroDerivativeProduct dx dx hx0 hx0
    have D0 : HasFDerivAt c0 ((2 : ℂ) • fstL + (2 : ℂ) • sndL) (1,1) := by
      have hh := ((dx.const_smul (2 : ℂ)).add (dy.const_smul (2 : ℂ))).add dxy
      have hfun : c0 = fun w => 2*x' w + 2*y' w + x' w*y' w := by
        funext w
        simp [c0, common, x', y']
        ring
      rw [hfun]
      change HasFDerivAt (fun w => 2*x' w + 2*y' w + x' w*y' w)
        ((2 : ℂ) • fstL + (2 : ℂ) • sndL + 0) (1,1) at hh
      rwa [add_zero] at hh
    have D1 : HasFDerivAt c1 ((-4 : ℂ) • fstL + (2 : ℂ) • sndL) (1,1) := by
      have hh := (((dx.const_smul (-4 : ℂ)).add (dy.const_smul (2 : ℂ))).add dxy).sub
        (dxx.const_smul (3 : ℂ))
      have hfun : c1 = fun w => -4*x' w + 2*y' w + x' w*y' w - 3*(x' w*x' w) := by
        funext w
        simp [c1, common, x', y']
        ring
      rw [hfun]
      have hm : (-4 : ℂ) • fstL + (2 : ℂ) • sndL + 0 - (3 : ℂ) • 0 =
          (-4 : ℂ) • fstL + (2 : ℂ) • sndL := by
        apply ContinuousLinearMap.ext
        intro w
        change -4*w.1 + 2*w.2 + 0 - 3*0 = -4*w.1+2*w.2
        ring
      change HasFDerivAt (fun w => -4*x' w + 2*y' w + x' w*y' w - 3*(x' w*x' w))
        ((-4 : ℂ) • fstL + (2 : ℂ) • sndL + 0 - (3 : ℂ) • 0) (1,1) at hh
      exact hm ▸ hh
    apply injectivePairDerivative (multiplyVanishing hA D0 (by norm_num [c0,common]))
      (multiplyVanishing hB D1 (by norm_num [c1,common]))
    intro w e0 e1
    simp [hA0,hB0,smul_eq_mul] at e0 e1
    apply Prod.ext
    · change w.1 = 0
      linear_combination (e1-e0)/6
    · change w.2 = 0
      linear_combination -(2*e0+e1)/6
  · filter_upwards [analytic_near hd hp, analytic_near hA (by rw [hA0]; norm_num),
      analytic_near hB (by rw [hB0]; norm_num)] with w hden ha hb
    rw [chartCurve]
    simp only [nodeModel, map_mul, map_add, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, U,V,W]
    have hc : c2 w = A w * c0 w + B w * c1 w := by
      dsimp [A, B, total, denom, c0, c1, c2, common, x', y'] at *
      field_simp
      ring
    rw [← hc]
    field_simp

private def tacModel : BinaryForm := X 0 ^ 2 - X 1 ^ 6

private lemma tacHom : tacModel.IsWeightedHomogeneous ![3,1] 6 := by
  have hx : (X 0 : BinaryForm).IsWeightedHomogeneous ![3,1] 3 :=
    isWeightedHomogeneous_X ℂ ![3,1] 0
  have hy : (X 1 : BinaryForm).IsWeightedHomogeneous ![3,1] 1 :=
    isWeightedHomogeneous_X ℂ ![3,1] 1
  exact (hx.pow 2).sub (hy.pow 6)

private lemma tacIsolated (w : Fin 2 → ℂ) (_ : eval w tacModel = 0)
    (h : ∀ i, eval w (pderiv i tacModel) = 0) : w = 0 := by
  have h0 := h 0
  have h1 := h 1
  norm_num [tacModel, pderiv_pow, pderiv_X, Pi.single_apply, map_sub] at h0 h1
  ext i
  fin_cases i <;> assumption

/-- The coordinate computation is done using a local square root at 1. -/
private def localSqrt (z : ℂ) := Complex.exp (Complex.log z / 2)

private lemma localSqrt_sq {z : ℂ} (hz : z ≠ 0) : localSqrt z ^ 2 = z := by
  rw [localSqrt, pow_two, ← Complex.exp_add]
  convert Complex.exp_log hz using 2
  ring

set_option maxHeartbeats 3000000 in
private lemma tacnodeModel (i : Fin 3) : LocalWeightedModel curve i (0,0) (2/3) := by
  let t (w : Plane) := w.1 + w.2
  let s (w : Plane) := w.1 - w.2
  let cp (w : Plane) := 1 - (3/2 : ℂ) * s w
  let cm (w : Plane) := 1 + (3/2 : ℂ) * s w
  let dp (w : Plane) := cp w ^ 2 - 2 * s w ^ 2
  let dm (w : Plane) := cm w ^ 2 - 2 * s w ^ 2
  let ap (w : Plane) := cp w + localSqrt (dp w)
  let am (w : Plane) := cm w + localSqrt (dm w)
  let rp (w : Plane) := 2 * s w ^ 2 / ap w
  let rm (w : Plane) := 2 * s w ^ 2 / am w
  let den (w : Plane) := am w * (rp w + rm w - 2 * cp w)
  let H (w : Plane) := -6 / den w
  let U (w : Plane) := (t w - (rp w + rm w) / 2) / H w
  let W (w : Plane) := c0 w * (t w - 2 * cp w + rp w) * (t w - 2 * cm w + rm w) * H w ^ 2 / 4
  have ax : AnalyticAt ℂ (fun w : Plane => w.1) (0,0) := analyticFst _
  have ay : AnalyticAt ℂ (fun w : Plane => w.2) (0,0) := analyticSnd _
  have ht : AnalyticAt ℂ t (0,0) := by dsimp [t]; fun_prop
  have hs : AnalyticAt ℂ s (0,0) := by dsimp [s]; fun_prop
  have hcp : AnalyticAt ℂ cp (0,0) := by dsimp [cp,s]; fun_prop
  have hcm : AnalyticAt ℂ cm (0,0) := by dsimp [cm,s]; fun_prop
  have hdp : AnalyticAt ℂ dp (0,0) := by dsimp [dp,cp,s]; fun_prop
  have hdm : AnalyticAt ℂ dm (0,0) := by dsimp [dm,cm,s]; fun_prop
  have hdp0 : dp (0,0) = 1 := by norm_num [dp,cp,s]
  have hdm0 : dm (0,0) = 1 := by norm_num [dm,cm,s]
  have hasqrt : AnalyticAt ℂ localSqrt 1 :=
    ((analyticAt_clog (by simp)).div_const).cexp
  have hap : AnalyticAt ℂ ap (0,0) := hcp.add ((hdp0.symm ▸ hasqrt).comp hdp)
  have ham : AnalyticAt ℂ am (0,0) := hcm.add ((hdm0.symm ▸ hasqrt).comp hdm)
  have hap0 : ap (0,0) = 2 := by norm_num [ap, hdp0, localSqrt, cp, s]
  have ham0 : am (0,0) = 2 := by norm_num [am, hdm0, localSqrt, cm, s]
  have hnum : AnalyticAt ℂ (fun w => 2 * s w ^ 2) (0,0) :=
    analyticAt_const.mul (hs.pow 2)
  have hrp : AnalyticAt ℂ rp (0,0) := hnum.div hap (by rw [hap0]; norm_num)
  have hrm : AnalyticAt ℂ rm (0,0) := hnum.div ham (by rw [ham0]; norm_num)
  have hrp0 : rp (0,0) = 0 := by norm_num [rp,s]
  have hrm0 : rm (0,0) = 0 := by norm_num [rm,s]
  have hden : AnalyticAt ℂ den (0,0) :=
    ham.mul ((hrp.add hrm).sub (analyticAt_const.mul hcp))
  have hden0 : den (0,0) = -4 := by norm_num [den, ham0, hrp0, hrm0, cp, s]
  have hH : AnalyticAt ℂ H (0,0) := analyticAt_const.div hden (by rw [hden0]; norm_num)
  have hH0 : H (0,0) = 3/2 := by norm_num [H,hden0]
  have hu : AnalyticAt ℂ U (0,0) :=
    (ht.sub ((hrp.add hrm).div_const)).div hH (by rw [hH0]; norm_num)
  have hc0 : AnalyticAt ℂ c0 (0,0) := by unfold c0 common; fun_prop
  have hwp : AnalyticAt ℂ (fun w => t w - 2 * cp w + rp w) (0,0) := (ht.sub (analyticAt_const.mul hcp)).add hrp
  have hwm : AnalyticAt ℂ (fun w => t w - 2 * cm w + rm w) (0,0) := (ht.sub (analyticAt_const.mul hcm)).add hrm
  have hw : AnalyticAt ℂ W (0,0) := (((hc0.mul hwp).mul hwm).mul (hH.pow 2)).div_const
  refine ⟨3,1,6,tacModel,U,s,W,by decide,by decide,by decide,by decide,by decide,by norm_num,tacHom,tacIsolated,
    hu,hs,hw,by norm_num [U,t,hrp0,hrm0],by norm_num [s],
      by norm_num [W,c0,common,t,cp,cm,s,hrp0,hrm0,hH0],?_,?_⟩
  · have dt : HasFDerivAt t (fstL + sndL) (0,0) := hasFDerivAt_fst.add hasFDerivAt_snd
    have dS : HasFDerivAt s (fstL - sndL) (0,0) := hasFDerivAt_fst.sub hasFDerivAt_snd
    have dsq : HasFDerivAt (fun w => s w ^ 2) (0 : Plane →L[ℂ] ℂ) (0,0) := by
      simpa only [pow_two] using zeroDerivativeProduct dS dS (by simp [s]) (by simp [s])
    have hsq0 : s (0,0)^2 = 0 := by norm_num [s]
    have dP : HasFDerivAt rp (0 : Plane →L[ℂ] ℂ) (0,0) := by
      have ha : AnalyticAt ℂ (fun w => 2 / ap w) (0,0) :=
        analyticAt_const.div hap (by rw [hap0]; norm_num)
      have hf : rp = fun w => (2 / ap w) * s w ^ 2 := by
        funext w
        unfold rp
        exact (div_mul_eq_mul_div _ _ _).symm
      rw [hf]
      exact scaleZeroDerivative ha dsq hsq0
    have dM : HasFDerivAt rm (0 : Plane →L[ℂ] ℂ) (0,0) := by
      have ha : AnalyticAt ℂ (fun w => 2 / am w) (0,0) :=
        analyticAt_const.div ham (by rw [ham0]; norm_num)
      have hf : rm = fun w => (2 / am w) * s w ^ 2 := by
        funext w
        unfold rm
        exact (div_mul_eq_mul_div _ _ _).symm
      rw [hf]
      exact scaleZeroDerivative ha dsq hsq0
    have dsum : HasFDerivAt (fun w => rp w + rm w) (0 : Plane →L[ℂ] ℂ) (0,0) := by
      have hd := dP.add dM
      change HasFDerivAt (fun w => rp w + rm w) ((0 : Plane →L[ℂ] ℂ) + 0) (0,0) at hd
      rwa [zero_add] at hd
    have dmid : HasFDerivAt (fun w => (rp w + rm w) / 2) (0 : Plane →L[ℂ] ℂ) (0,0) := by
      have hm : (fun w => (rp w + rm w) / 2) = fun w => (2 : ℂ)⁻¹ * (rp w + rm w) := by
        funext w
        exact div_eq_inv_mul _ _
      rw [hm]
      exact scaleZeroDerivative (f := fun w => rp w + rm w) analyticAt_const dsum
        (by rw [hrp0, hrm0, add_zero])
    have dsub : HasFDerivAt (fun w => t w - (rp w + rm w) / 2)
        (fstL + sndL) (0,0) := by
      have hd := dt.sub dmid
      change HasFDerivAt (fun w => t w - (rp w + rm w) / 2)
        (fstL + sndL - 0) (0,0) at hd
      rwa [sub_zero] at hd
    have dU : HasFDerivAt U ((H (0,0))⁻¹ • (fstL + sndL)) (0,0) := by
      have hf : U = fun w => (H w)⁻¹ * (t w - (rp w + rm w) / 2) := by
        funext w
        exact div_eq_inv_mul _ _
      rw [hf]
      exact multiplyVanishing (hH.inv (by rw [hH0]; norm_num)) dsub
        (by norm_num [t,hrp0,hrm0])
    apply injectivePairDerivative dU dS
    intro w e0 e1
    change (H (0,0))⁻¹ * (w.1 + w.2) = 0 at e0
    change w.1 - w.2 = 0 at e1
    rw [hH0] at e0
    apply Prod.ext
    · change w.1 = 0
      linear_combination (3*e0+2*e1)/4
    · change w.2 = 0
      linear_combination (3*e0-2*e1)/4
  · filter_upwards [analytic_near hdp (by rw [hdp0]; norm_num),
      analytic_near hdm (by rw [hdm0]; norm_num),
      analytic_near hap (by rw [hap0]; norm_num), analytic_near ham (by rw [ham0]; norm_num),
      analytic_near hden (by rw [hden0]; norm_num), analytic_near hH (by rw [hH0]; norm_num)]
      with w dpne dmne apne amne denne Hne
    have pr : rp w ^ 2 - 2 * cp w * rp w + 2 * s w ^ 2 = 0 := by
      have hsq := localSqrt_sq dpne
      dsimp only [dp] at hsq
      have hr : rp w = cp w - localSqrt (dp w) := by
        dsimp only [rp]
        rw [div_eq_iff apne]
        change _ = _ * (cp w + localSqrt (dp w))
        linear_combination hsq
      rw [hr]
      linear_combination hsq
    have mr : rm w ^ 2 - 2 * cm w * rm w + 2 * s w ^ 2 = 0 := by
      have hsq := localSqrt_sq dmne
      dsimp only [dm] at hsq
      have hr : rm w = cm w - localSqrt (dm w) := by
        dsimp only [rm]
        rw [div_eq_iff amne]
        change _ = _ * (cm w + localSqrt (dm w))
        linear_combination hsq
      rw [hr]
      linear_combination hsq
    have hdiff : (rp w - rm w)/2 = H w * s w^3 := by
      have hh : (rp w - rm w) * (rp w + rm w - 2 * cp w) = -6 * s w * rm w := by
        dsimp only [cp, cm] at *
        linear_combination pr - mr
      have hh' : (rp w - rm w) * den w = -12 * s w^3 := by
        calc
          _ = ((rp w - rm w) * (rp w + rm w - 2 * cp w)) * am w := by
            dsimp only [den]
            ring
          _ = _ := by rw [hh]; dsimp only [rm]; field_simp; ring
      unfold H
      field_simp
      linear_combination hh'
    have hc1 : c1 w = -(t w - rp w) * (t w - 2 * cp w + rp w) / 2 := by
      dsimp [c1,common,t,cp,s] at *
      linear_combination -pr/2
    have hc2 : c2 w = -(t w - rm w) * (t w - 2 * cm w + rm w) / 2 := by
      dsimp [c2,common,t,cm,s] at *
      linear_combination -mr/2
    rw [chartCurve, hc1, hc2]
    simp only [tacModel, map_sub, map_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, U,W]
    have hsub : rp w = rm w + 2 * H w * s w ^ 3 := by linear_combination 2 * hdiff
    rw [hsub]
    field_simp
    ring

private lemma minimalCurve : MinimalSyzygy curve 2 := by
  refine ⟨⟨syzygy, nonzeroSyzygy, homSyzygy, actualSyzygy⟩, ?_⟩
  rintro t ht ⟨s, hne, hhom, hcs⟩
  have h : t=0 ∨ t=1 := by omega
  rcases h with rfl | rfl
  · exact hne (syzygyDegree0 s hhom hcs)
  · exact hne (syzygyDegree1 s hhom hcs)

private lemma crossLeft (g h : Form) : contract (crossGradient g h) g = 0 := by
  unfold contract
  rw [sumThree]
  simp [crossGradient, Matrix.cons_val_two]
  ring

private lemma crossRight (g h : Form) : contract (crossGradient g h) h = 0 := by
  unfold contract
  rw [sumThree]
  simp [crossGradient, Matrix.cons_val_two]
  ring

private lemma noPencil : ¬ Pencil curve 6 2 := by
  rintro ⟨a,b,g,h,φ,ha,hb,hab,hg,hh,_,_,_,_,_,hne,hhom,hcross⟩
  obtain ⟨k,hk⟩ := syzygyDegree2 _ hhom hcross
  have hck : (C k : Form) ≠ 0 := by
    intro hz
    apply hne
    rw [hk]
    funext i
    simp [hz]
  have hcontract (f : Form) : contract (crossGradient g h) f = C k * contract syzygy f := by
    rw [hk]
    simp only [contract, Finset.mul_sum, mul_assoc]
  have hleft : contract syzygy g = 0 :=
    (mul_eq_zero.mp ((hcontract g).symm.trans (crossLeft g h))).resolve_left hck
  have hright : contract syzygy h = 0 :=
    (mul_eq_zero.mp ((hcontract h).symm.trans (crossRight g h))).resolve_left hck
  have hs : a = 1 ∨ a = 2 ∨ b = 1 := by omega
  rcases hs with rfl | rfl | rfl
  · have hz := firstIntegral1 g hg hleft
    exact hne (by simp [hz, crossGradient])
  · have hz := firstIntegral2 g hg hleft
    exact hne (by simp [hz, crossGradient])
  · have hz := firstIntegral1 h hh hright
    exact hne (by simp [hz, crossGradient])

private lemma extremalCurve : DSExtremal curve 6 2 := by
  refine ⟨nonzeroCurve, reducedCurve, homCurve, minimalCurve, 2/3, by norm_num, ?_, ?_⟩
  · intro i p hp
    refine ⟨2/3, le_rfl, ?_⟩
    rcases singularLocations i p hp with rfl | rfl
    · exact tacnodeModel i
    · exact tripleModel i
  · exact ⟨0,(0,0),singularAtOrigin,tacnodeModel 0⟩

theorem refute : ¬ Conjecture := fun h =>
  noPencil (h curve 6 2 extremalCurve)

end
end OMA.S_arxiv_2611_25767


theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2611_25767.main) :=
  OMA.S_arxiv_2611_25767.refute
