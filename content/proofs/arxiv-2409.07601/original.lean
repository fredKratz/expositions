/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Marcus Buffett (upstream commit 251da2d2882dc877afb0c3f3788e63e452ef553d).
Proof from @marcusbuffett (PR #124490, commit 5f4de21fe44a7d8afa2f3c4d6ce6d6b4b7bcaf2b).
Source: https://github.com/lefttosolve2/open-math-agents/blob/5f4de21fe44a7d8afa2f3c4d6ce6d6b4b7bcaf2b/proofs/arxiv-2409.07601.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_arxiv_2409_07601


open scoped BigOperators
open OMA.S_arxiv_2409_07601

private def datum : BlockData 3 6 3 :=
  ⟨![0, 0, 1, 1, 2, 2], ![![0, 1, 0], ![1, -1, 0], ![0, 0, 1],
    ![1, 0, -1], ![-1, 0, 0], ![-1, 0, 0]]⟩

private theorem spanDatum : Function.Surjective (latticeImage datum) := by
  intro x
  refine ⟨![x 1, 0, x 2, 0, -x 0, 0], ?_⟩
  funext i
  fin_cases i <;> simp [latticeImage, datum, List.finRange, List.ofFn_succ]

private theorem smallBox : Metric.ball (0 : Fin 3 → ℝ) (1 / 16) ⊆ polytope datum := by
  intro x hx
  have h : ∀ i, |x i| < (1 / 16 : ℝ) := by
    have hn : ‖x‖ < (1 / 16 : ℝ) := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    simpa [Real.norm_eq_abs] using (pi_norm_lt_iff (by norm_num)).1 hn
  have h0 := abs_lt.mp (h 0)
  have h1 := abs_lt.mp (h 1)
  have h2 := abs_lt.mp (h 2)
  refine ⟨![(1 / 4 : ℝ) + x 1, 1 / 4, 1 / 4 + x 2, 1 / 4, 1 / 4 - x 0, 1 / 4], ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp <;> linarith
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_succ, datum] <;> linarith
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_succ, datum]

private theorem strictBound {s : Set (Fin 3 → ℝ)} {x : Fin 3 → ℝ} {b : ℝ}
    (hx : x ∈ interior s) (f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (v : Fin 3 → ℝ)
    (hv : 0 < f v) (h : ∀ y ∈ s, f y ≤ b) : f x < b := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let t := ε / (2 * (‖v‖ + 1))
  have ht : 0 < t := by dsimp [t]; positivity
  have hy : x + t • v ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    dsimp [t]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  have hb := h _ (hball hy)
  rw [map_add, map_smul, smul_eq_mul] at hb
  linarith [mul_pos ht hv]

private theorem bounds (x : Fin 3 → ℝ) (hx : x ∈ polytope datum) :
    x 1 ≤ 1 ∧ -x 1 ≤ 1 ∧ x 2 ≤ 1 ∧ -x 2 ≤ 1 ∧
      2 * x 0 + x 1 + x 2 ≤ 2 ∧ -x 0 ≤ 1 := by
  obtain ⟨w, hw, hb, he⟩ := hx
  have b0 := hb 0
  have b1 := hb 1
  have b2 := hb 2
  have e0 := he 0
  have e1 := he 1
  have e2 := he 2
  simp [Fin.sum_univ_succ, datum] at b0 b1 b2 e0 e1 e2
  have w0 := hw 0
  have w1 := hw 1
  have w2 := hw 2
  have w3 := hw 3
  have w4 := hw 4
  have w5 := hw 5
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem datumFano : Fano datum := by
  refine ⟨spanDatum, mem_interior_iff_mem_nhds.mpr
    (Metric.mem_nhds_iff.mpr ⟨1 / 16, by norm_num, smallBox⟩), ?_⟩
  intro z hz
  let e (i : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  have h1 := strictBound hz (e 1) ![0, 1, 0] (by norm_num [e])
    (fun y hy => (bounds y hy).1)
  have h1' := strictBound hz (-e 1) ![0, -1, 0] (by norm_num [e])
    (fun y hy => (bounds y hy).2.1)
  have h2 := strictBound hz (e 2) (fun i => if i = 2 then 1 else 0) (by norm_num [e])
    (fun y hy => (bounds y hy).2.2.1)
  have h2' := strictBound hz (-e 2) (fun i => if i = 2 then -1 else 0) (by norm_num [e])
    (fun y hy => (bounds y hy).2.2.2.1)
  have ha := strictBound (b := 2) hz (2 • e 0 + e 1 + e 2) (fun i => if i = 0 then 1 else 0)
    (by norm_num [e, two_nsmul, show (2 : Fin 3) ≠ 0 by decide])
    (fun y hy => by
      have h := (bounds y hy).2.2.2.2.1
      simp [e, two_nsmul]
      linarith)
  have hb := strictBound hz (-e 0) ![-1, 0, 0] (by norm_num [e])
    (fun y hy => (bounds y hy).2.2.2.2.2)
  simp [e, two_nsmul] at h1 h1' h2 h2' ha hb
  have coordZero (m : ℤ) (hUp : (m : ℝ) < 1) (hDown : -(m : ℝ) < 1) : m = 0 := by
    have hi : m < (1 : ℤ) := by exact_mod_cast hUp
    have lo : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith)
    omega
  have z1 := coordZero _ h1 h1'
  have z2 := coordZero _ h2 h2'

  simp [z1, z2] at ha
  have z0 := coordZero (z 0) (by linarith) hb
  funext i
  fin_cases i <;> change _ = (0 : ℤ) <;> assumption

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem negativeCoefficient :
    exponential (fun _ => 1) (mirrorLog datum 4 false (fun _ => 1)) = -4 := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2409_07601.main) := by
  intro h
  have hNonneg := ((h 3 6 3 datum datumFano 4).1 (fun _ => 1)).2.2
  rw [negativeCoefficient] at hNonneg
  norm_num at hNonneg
