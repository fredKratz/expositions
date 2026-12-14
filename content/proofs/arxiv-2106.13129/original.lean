/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @romechenko (upstream commit 8bbe9160eb745f114abe5b97432e5dc67b4d5fc1).
Proof from @csjune (PR #223492, commit b48d2289ce0b4fd6df9af8a5de5ab6e2c244ef7b).
Source: https://github.com/csjune/open-math-agents/blob/b48d2289ce0b4fd6df9af8a5de5ab6e2c244ef7b/proofs/arxiv-2106.13129.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_arxiv_2106_13129

namespace OMA.Arxiv210613129Proof

open scoped BigOperators Matrix

private def shiftedEdge (edges : List (ℕ × ℕ)) (start u v : ℕ) : Prop :=
  ∃ e ∈ edges, u = start + e.1 ∧ v = start + e.2

private def delta (k : ℕ) : SimpleGraph (Fin (4 * k + 10)) :=
  SimpleGraph.fromRel fun u v =>
    let cap : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (3, 4)]
    let diamond : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)]
    shiftedEdge cap 0 u.val v.val ∨
    shiftedEdge cap 0 (4 * k + 9 - u.val) (4 * k + 9 - v.val) ∨
    (∃ i : Fin k, shiftedEdge diamond (5 + 4 * i.val) u.val v.val) ∨
    (∃ i : Fin (k + 1), u.val = 4 + 4 * i.val ∧ v.val = 5 + 4 * i.val)

private def gamma (k : ℕ) : SimpleGraph (Fin (5 * k + 11)) :=
  SimpleGraph.fromRel fun u v =>
    let cap : List (ℕ × ℕ) :=
      [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 5), (4, 5)]
    let middle : List (ℕ × ℕ) :=
      [(0, 1), (0, 2), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5)]
    shiftedEdge cap 0 u.val v.val ∨
    shiftedEdge cap 0 (5 * k + 10 - u.val) (5 * k + 10 - v.val) ∨
    (∃ i : Fin k, shiftedEdge middle (5 + 5 * i.val) u.val v.val)

private def IsGap {order : ℕ → ℕ} (G : (k : ℕ) → SimpleGraph (Fin (order k)))
    (interval : Set ℝ) : Prop := by
  classical
  exact Set.OrdConnected interval ∧
    ∀ k : ℕ, Disjoint interval (spectrum ℝ ((G k).adjMatrix ℝ))

private def revDelta (k : ℕ) (u : Fin (4 * k + 10)) : Fin (4 * k + 10) :=
  ⟨4 * k + 9 - u.val, by omega⟩

private def revGamma (k : ℕ) (u : Fin (5 * k + 11)) : Fin (5 * k + 11) :=
  ⟨5 * k + 10 - u.val, by omega⟩

private def altSign (i : ℕ) : ℝ :=
  if i % 2 = 0 then 1 else -1

private def deltaEigOneVec (u : Fin 10) : ℝ :=
  match u.val with
  | 0 | 1 | 8 | 9 => 1
  | 4 | 5 => -2
  | _ => 0

private noncomputable def deltaBulkVec (k : ℕ) (u : Fin (4 * k + 10)) : ℝ :=
  if 5 ≤ u.val ∧ u.val < 4 * k + 5 then
    let i := (u.val - 5) / 4
    let r := (u.val - 5) % 4
    let s := altSign i
    if r = 0 ∨ r = 3 then -s else -s * ((Real.sqrt 5 + 1) / 2)
  else 0

private def gammaBulkThreeVec (k : ℕ) (u : Fin (5 * k + 11)) : ℝ :=
  if 5 ≤ u.val ∧ u.val < 5 * k + 5 then
    let i := (u.val - 5) / 5
    let r := (u.val - 5) % 5
    if r = 0 then 0 else altSign i
  else 0

private noncomputable def gammaLo : ℝ := (-1 + Real.sqrt 17) / 2

private noncomputable def gammaBulkLoVec (k : ℕ) (u : Fin (5 * k + 11)) : ℝ :=
  if 5 ≤ u.val ∧ u.val ≤ 5 * k + 5 then
    let i := (u.val - 5) / 5
    let r := (u.val - 5) % 5
    let s := altSign i
    if r = 0 then s * (3 - gammaLo)
    else if r ≤ 2 then s * (gammaLo - 1)
    else -s * (gammaLo - 1)
  else 0

private def deltaRawRel (k a b : ℕ) : Prop :=
  shiftedEdge [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (3, 4)] 0 a b ∨
  shiftedEdge [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (3, 4)] 0
    (4 * k + 9 - a) (4 * k + 9 - b) ∨
  (∃ i : ℕ, i < k ∧
    shiftedEdge [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)] (5 + 4 * i) a b) ∨
  (∃ i : ℕ, i < k + 1 ∧ a = 4 + 4 * i ∧ b = 5 + 4 * i)

private def gammaRawRel (k a b : ℕ) : Prop :=
  shiftedEdge [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 5), (4, 5)]
    0 a b ∨
  shiftedEdge [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 5), (4, 5)]
    0 (5 * k + 10 - a) (5 * k + 10 - b) ∨
  (∃ i : ℕ, i < k ∧
    shiftedEdge [(0, 1), (0, 2), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5)]
      (5 + 5 * i) a b)

/-! ### Generic spectral and adjacency helpers -/

private lemma mem_spectrum_iff_exists_eigenvector {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (lam : ℝ) :
    lam ∈ spectrum ℝ A ↔ ∃ v : Fin m → ℝ, v ≠ 0 ∧ A.mulVec v = lam • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv, hmv⟩
    refine ⟨v, hv, ?_⟩
    have h1 : (algebraMap ℝ (Matrix (Fin m) (Fin m) ℝ) lam - A).mulVec v =
        lam • v - A.mulVec v := by
      rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h1, sub_eq_zero] at hmv
    exact hmv.symm
  · rintro ⟨v, hv, hmv⟩
    refine ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      hmv, sub_self]

private lemma isHermitian_of_isSymm {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsSymm) : A.IsHermitian := by
  ext i j
  simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA i) j

private lemma exists_spectrum_sq_le {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsSymm) (lam0 r : ℝ) (v : Fin m → ℝ)
    (hv : 0 < ∑ t : Fin m, (v t) ^ 2)
    (hres : ∑ t : Fin m, (A.mulVec v t - lam0 * v t) ^ 2 ≤ r * ∑ t : Fin m, (v t) ^ 2) :
    ∃ mu ∈ spectrum ℝ A, (mu - lam0) ^ 2 ≤ r := by
  have hH : A.IsHermitian := isHermitian_of_isSymm hA
  let b := hH.eigenvectorBasis
  let mu := hH.eigenvalues
  let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v
  let y : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun t => A.mulVec v t - lam0 * v t)
  have hx_norm : ‖x‖ ^ 2 = ∑ t : Fin m, (v t) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x, Real.norm_eq_abs, sq_abs]
  have hy_norm : ‖y‖ ^ 2 = ∑ t : Fin m, (A.mulVec v t - lam0 * v t) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [y, Real.norm_eq_abs, sq_abs]
  have hinner (j : Fin m) : inner ℝ (b j) y = (mu j - lam0) * inner ℝ (b j) x := by
    have hbj : A.mulVec (b j).ofLp = mu j • (b j).ofLp := hH.mulVec_eigenvectorBasis j
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, x, y]
    have hsym : ∑ t : Fin m, (A.mulVec v t) * (b j).ofLp t =
        mu j * ∑ s : Fin m, v s * (b j).ofLp s := by
      calc ∑ t : Fin m, (A.mulVec v t) * (b j).ofLp t
          = ∑ t : Fin m, (∑ s : Fin m, A t s * v s) * (b j).ofLp t := by
              simp only [Matrix.mulVec, dotProduct]
        _ = ∑ t : Fin m, ∑ s : Fin m, A t s * v s * (b j).ofLp t := by
              congr 1; ext t; rw [Finset.sum_mul]
        _ = ∑ s : Fin m, ∑ t : Fin m, A s t * (b j).ofLp t * v s := by
              rw [Finset.sum_comm]
              congr 1; ext s; congr 1; ext t
              have hij : A t s = A s t := congrFun (congrFun hA s) t
              rw [hij]; ring
        _ = ∑ s : Fin m, (A.mulVec (b j).ofLp s) * v s := by
              congr 1; ext s; rw [← Finset.sum_mul]; rfl
        _ = ∑ s : Fin m, (mu j * (b j).ofLp s) * v s := by
              congr 1; ext s; rw [hbj]; simp
        _ = mu j * ∑ s : Fin m, v s * (b j).ofLp s := by
              rw [Finset.mul_sum]; congr 1; ext s; ring
    have hsplit : ∑ t : Fin m, (A.mulVec v t - lam0 * v t) * (b j).ofLp t =
        (∑ t : Fin m, A.mulVec v t * (b j).ofLp t) -
          lam0 * ∑ t : Fin m, v t * (b j).ofLp t := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1; ext t; ring
    rw [hsplit, hsym]
    ring
  have hsum_x : ∑ j : Fin m, (inner ℝ (b j) x) ^ 2 = ∑ t : Fin m, (v t) ^ 2 := by
    have h := b.sum_sq_norm_inner_right x
    simpa only [Real.norm_eq_abs, sq_abs, hx_norm] using h
  have hsum_y : ∑ j : Fin m, (mu j - lam0) ^ 2 * (inner ℝ (b j) x) ^ 2 =
      ∑ t : Fin m, (A.mulVec v t - lam0 * v t) ^ 2 := by
    have h := b.sum_sq_norm_inner_right y
    simp only [Real.norm_eq_abs, sq_abs, hy_norm, hinner, mul_pow] at h
    exact h
  by_contra hnone
  push Not at hnone
  have hgt : ∀ j : Fin m, r < (mu j - lam0) ^ 2 := by
    intro j
    apply hnone (mu j)
    rw [mem_spectrum_iff_exists_eigenvector]
    refine ⟨(b j).ofLp, ?_, hH.mulVec_eigenvectorBasis j⟩
    intro h0
    have hn : ‖b j‖ = 1 := b.orthonormal.1 j
    have hz : b j = 0 := by
      ext t
      exact congrFun h0 t
    rw [hz, norm_zero] at hn
    norm_num at hn
  have hpos_exists : ∃ j : Fin m, 0 < (inner ℝ (b j) x) ^ 2 := by
    by_contra hall
    push Not at hall
    have hle0 : ∑ j : Fin m, (inner ℝ (b j) x) ^ 2 ≤ 0 :=
      Finset.sum_nonpos (fun j _ => hall j)
    linarith
  obtain ⟨j0, hj0⟩ := hpos_exists
  have hstrict : ∑ j : Fin m, r * (inner ℝ (b j) x) ^ 2 <
      ∑ j : Fin m, (mu j - lam0) ^ 2 * (inner ℝ (b j) x) ^ 2 := by
    apply Finset.sum_lt_sum
    · intro j _
      exact mul_le_mul_of_nonneg_right (le_of_lt (hgt j)) (sq_nonneg _)
    · exact ⟨j0, Finset.mem_univ j0, mul_lt_mul_of_pos_right (hgt j0) hj0⟩
  rw [← Finset.mul_sum, hsum_x, hsum_y] at hstrict
  linarith

private lemma mulVec_adj_eq_sum {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (f : Fin N → ℝ) (u : Fin N) :
    (G.adjMatrix ℝ).mulVec f u = ∑ v : Fin N, if G.Adj u v then f v else 0 := by
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply]
  congr 1; ext v; split_ifs <;> ring

private lemma mulVec_adj_of_three {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (f : Fin N → ℝ) (u a b c : Fin N)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ v : Fin N, G.Adj u v ↔ v = a ∨ v = b ∨ v = c) :
    (G.adjMatrix ℝ).mulVec f u = f a + f b + f c := by
  rw [mulVec_adj_eq_sum]
  have hs : ∑ v : Fin N, (if G.Adj u v then f v else 0) =
      ∑ v ∈ ({a, b, c} : Finset (Fin N)), f v := by
    rw [← Finset.sum_filter]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, Finset.mem_insert,
      Finset.mem_singleton]
  rw [hs, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton, add_assoc]

private lemma mulVec_adj_of_four {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (f : Fin N → ℝ) (u a b c d : Fin N)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h : ∀ v : Fin N, G.Adj u v ↔ v = a ∨ v = b ∨ v = c ∨ v = d) :
    (G.adjMatrix ℝ).mulVec f u = f a + f b + f c + f d := by
  rw [mulVec_adj_eq_sum]
  have hs : ∑ v : Fin N, (if G.Adj u v then f v else 0) =
      ∑ v ∈ ({a, b, c, d} : Finset (Fin N)), f v := by
    rw [← Finset.sum_filter]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, Finset.mem_insert,
      Finset.mem_singleton]
  rw [hs, Finset.sum_insert (by simp [hab, hac, had]),
    Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_insert (by simp [hcd]),
    Finset.sum_singleton]
  ring

private lemma altSign_sq (i : ℕ) : (altSign i) ^ 2 = 1 := by
  unfold altSign
  split_ifs <;> norm_num

private lemma altSign_succ (i : ℕ) : altSign (i + 1) = -altSign i := by
  unfold altSign
  by_cases hi : i % 2 = 0
  · have h1 : (i + 1) % 2 ≠ 0 := by omega
    simp [hi, h1]
  · have h1 : (i + 1) % 2 = 0 := by omega
    simp [hi, h1]

/-! ### Part 1: Delta graphs -/

private lemma delta_adj_iff (k : ℕ) (u v : Fin (4 * k + 10)) :
    (delta k).Adj u v ↔ u.val ≠ v.val ∧ (deltaRawRel k u.val v.val ∨ deltaRawRel k v.val u.val) := by
  unfold delta deltaRawRel
  rw [SimpleGraph.fromRel_adj]
  simp only [ne_eq, Fin.ext_iff, Fin.exists_iff, exists_prop]

private lemma revDelta_invol (k : ℕ) (u : Fin (4 * k + 10)) :
    revDelta k (revDelta k u) = u := by
  ext; dsimp [revDelta]; have := u.isLt; omega

private lemma deltaCap_mem {a b : ℕ} :
    shiftedEdge [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (3, 4)] 0 a b ↔
      (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
      (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 4) ∨ (a = 3 ∧ b = 4) := by
  simp [shiftedEdge]

private lemma deltaDiam_mem {s a b : ℕ} :
    shiftedEdge [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)] s a b ↔
      (a = s ∧ b = s + 1) ∨ (a = s ∧ b = s + 2) ∨ (a = s + 1 ∧ b = s + 2) ∨
      (a = s + 1 ∧ b = s + 3) ∨ (a = s + 2 ∧ b = s + 3) := by
  simp [shiftedEdge]

private lemma deltaRawRel_rev {k a b : ℕ} (ha : a < 4 * k + 10) (hb : b < 4 * k + 10)
    (h : deltaRawRel k a b) :
    deltaRawRel k (4 * k + 9 - a) (4 * k + 9 - b) ∨
      deltaRawRel k (4 * k + 9 - b) (4 * k + 9 - a) := by
  rcases h with h | h | ⟨i, hi, h⟩ | ⟨i, hi, hae, hbe⟩
  · left; right; left
    rwa [show 4 * k + 9 - (4 * k + 9 - a) = a by omega,
         show 4 * k + 9 - (4 * k + 9 - b) = b by omega]
  · left; left; exact h
  · right; right; right; left
    refine ⟨k - 1 - i, by omega, ?_⟩
    rw [deltaDiam_mem] at h ⊢
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right; right; right; right; omega
    · right; right; right; left; omega
    · right; right; left; omega
    · right; left; omega
    · left; omega
  · right; right; right; right
    exact ⟨k - i, by omega, by omega, by omega⟩

private lemma delta_adj_rev (k : ℕ) (u v : Fin (4 * k + 10)) :
    (delta k).Adj (revDelta k u) (revDelta k v) ↔ (delta k).Adj u v := by
  have hdir : ∀ a b : Fin (4 * k + 10), (delta k).Adj a b →
      (delta k).Adj (revDelta k a) (revDelta k b) := by
    intro a b hab
    rw [delta_adj_iff] at hab ⊢
    have ha := a.isLt; have hb := b.isLt
    refine ⟨by dsimp [revDelta]; omega, ?_⟩
    rcases hab.2 with h | h
    · exact deltaRawRel_rev ha hb h
    · exact (deltaRawRel_rev hb ha h).symm
  constructor
  · intro h
    simpa only [revDelta_invol] using hdir (revDelta k u) (revDelta k v) h
  · exact hdir u v

private lemma delta_mulVec_rev (k : ℕ) [DecidableRel (delta k).Adj]
    (f : Fin (4 * k + 10) → ℝ) (u : Fin (4 * k + 10)) :
    ((delta k).adjMatrix ℝ).mulVec (fun w => f (revDelta k w)) u =
      ((delta k).adjMatrix ℝ).mulVec f (revDelta k u) := by
  rw [mulVec_adj_eq_sum, mulVec_adj_eq_sum]
  let e : Fin (4 * k + 10) ≃ Fin (4 * k + 10) :=
    { toFun := revDelta k
      invFun := revDelta k
      left_inv := revDelta_invol k
      right_inv := revDelta_invol k }
  rw [← Equiv.sum_comp e]
  congr 1; ext v
  have hadj : (delta k).Adj u (revDelta k v) ↔ (delta k).Adj (revDelta k u) v := by
    have h := delta_adj_rev k u (revDelta k v)
    rw [revDelta_invol] at h
    exact h.symm
  simp only [e, Equiv.coe_fn_mk, revDelta_invol, hadj]

private lemma deltaCap_bounds {a b : ℕ}
    (h : shiftedEdge [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (3, 4)] 0 a b) :
    a ≤ 3 ∧ b ≤ 4 := by
  rw [deltaCap_mem] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private lemma deltaDiam_bounds {s a b : ℕ}
    (h : shiftedEdge [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)] s a b) :
    s ≤ a ∧ a ≤ s + 2 ∧ s + 1 ≤ b ∧ b ≤ s + 3 := by
  rw [deltaDiam_mem] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private lemma deltaRawRel_of_le4_left {k a b : ℕ} (ha : a ≤ 4) (h : deltaRawRel k a b) :
    shiftedEdge [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (3, 4)] 0 a b ∨
      (a = 4 ∧ b = 5) := by
  rcases h with h | h | ⟨i, _, h⟩ | ⟨i, _, hae, hbe⟩
  · exact Or.inl h
  · have := deltaCap_bounds h; omega
  · have := deltaDiam_bounds h; omega
  · right; omega

private lemma deltaRawRel_of_le4_right {k a b : ℕ} (hb : b ≤ 4) (h : deltaRawRel k a b) :
    shiftedEdge [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (3, 4)] 0 a b := by
  rcases h with h | h | ⟨i, _, h⟩ | ⟨i, _, _, hbe⟩
  · exact h
  · have := deltaCap_bounds h; omega
  · have := deltaDiam_bounds h; omega
  · omega

private lemma deltaRawRel_of_diam_left {k i a b : ℕ} (hi : i < k)
    (ha1 : 5 + 4 * i ≤ a) (ha2 : a ≤ 8 + 4 * i) (h : deltaRawRel k a b) :
    shiftedEdge [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)] (5 + 4 * i) a b ∨
      (a = 8 + 4 * i ∧ b = 9 + 4 * i) := by
  rcases h with h | h | ⟨j, _, h⟩ | ⟨j, _, hae, hbe⟩
  · have := deltaCap_bounds h; omega
  · have := deltaCap_bounds h; omega
  · have := deltaDiam_bounds h
    have hji : j = i := by omega
    subst hji; exact Or.inl h
  · right; omega

private lemma deltaRawRel_of_diam_right {k i a b : ℕ} (hi : i < k)
    (hb1 : 5 + 4 * i ≤ b) (hb2 : b ≤ 8 + 4 * i) (h : deltaRawRel k a b) :
    shiftedEdge [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)] (5 + 4 * i) a b ∨
      (b = 5 + 4 * i ∧ a = 4 + 4 * i) := by
  rcases h with h | h | ⟨j, _, h⟩ | ⟨j, _, hae, hbe⟩
  · have := deltaCap_bounds h; omega
  · have := deltaCap_bounds h; omega
  · have := deltaDiam_bounds h
    have hji : j = i := by omega
    subst hji; exact Or.inl h
  · right; omega

private lemma delta_adj_ge_4k6 {k : ℕ} {u v : Fin (4 * k + 10)}
    (hu : 4 * k + 6 ≤ u.val) (hadj : (delta k).Adj u v) : 4 * k + 5 ≤ v.val := by
  rw [delta_adj_iff] at hadj
  have hult := u.isLt; have hvlt := v.isLt
  rcases hadj.2 with (h | h | ⟨i, hi, h⟩ | ⟨i, hi, hae, hbe⟩) |
    (h | h | ⟨i, hi, h⟩ | ⟨i, hi, hae, hbe⟩)
  · have := deltaCap_bounds h; omega
  · have := deltaCap_bounds h; omega
  · have := deltaDiam_bounds h; omega
  · omega
  · have := deltaCap_bounds h; omega
  · have := deltaCap_bounds h; omega
  · have := deltaDiam_bounds h; omega
  · omega

private lemma delta_mulVec_0 (k : ℕ) [DecidableRel (delta k).Adj] (f : Fin (4 * k + 10) → ℝ) :
    ((delta k).adjMatrix ℝ).mulVec f ⟨0, by omega⟩ =
      f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
  apply mulVec_adj_of_three _ _ _ _ _ _ (by simp) (by simp) (by simp)
  intro v; rw [delta_adj_iff]
  simp only [Fin.ext_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases deltaRawRel_of_le4_left (by omega) h with h | h
      · rw [deltaCap_mem] at h
        rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · omega
    · have hc := deltaRawRel_of_le4_right (by omega) h
      rw [deltaCap_mem] at hc
      rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rintro (h | h | h)
    · exact ⟨by omega, Or.inl (Or.inl (deltaCap_mem.mpr (by left; omega)))⟩
    · exact ⟨by omega, Or.inl (Or.inl (deltaCap_mem.mpr (by right; left; omega)))⟩
    · exact ⟨by omega, Or.inl (Or.inl (deltaCap_mem.mpr (by (iterate 2 right); left; omega)))⟩

private lemma delta_mulVec_1 (k : ℕ) [DecidableRel (delta k).Adj] (f : Fin (4 * k + 10) → ℝ) :
    ((delta k).adjMatrix ℝ).mulVec f ⟨1, by omega⟩ =
      f ⟨0, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
  apply mulVec_adj_of_three _ _ _ _ _ _ (by simp) (by simp) (by simp)
  intro v; rw [delta_adj_iff]
  simp only [Fin.ext_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases deltaRawRel_of_le4_left (by omega) h with h | h
      · rw [deltaCap_mem] at h
        rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · omega
    · have hc := deltaRawRel_of_le4_right (by omega) h
      rw [deltaCap_mem] at hc
      rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rintro (h | h | h)
    · exact ⟨by omega, Or.inr (Or.inl (deltaCap_mem.mpr (by left; omega)))⟩
    · exact ⟨by omega, Or.inl (Or.inl (deltaCap_mem.mpr (by (iterate 3 right); left; omega)))⟩
    · exact ⟨by omega, Or.inl (Or.inl (deltaCap_mem.mpr (by (iterate 4 right); left; omega)))⟩

private lemma delta_mulVec_2 (k : ℕ) [DecidableRel (delta k).Adj] (f : Fin (4 * k + 10) → ℝ) :
    ((delta k).adjMatrix ℝ).mulVec f ⟨2, by omega⟩ =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨4, by omega⟩ := by
  apply mulVec_adj_of_three _ _ _ _ _ _ (by simp) (by simp) (by simp)
  intro v; rw [delta_adj_iff]
  simp only [Fin.ext_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases deltaRawRel_of_le4_left (by omega) h with h | h
      · rw [deltaCap_mem] at h
        rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · omega
    · have hc := deltaRawRel_of_le4_right (by omega) h
      rw [deltaCap_mem] at hc
      rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rintro (h | h | h)
    · exact ⟨by omega, Or.inr (Or.inl (deltaCap_mem.mpr (by right; left; omega)))⟩
    · exact ⟨by omega, Or.inr (Or.inl (deltaCap_mem.mpr (by (iterate 3 right); left; omega)))⟩
    · exact ⟨by omega, Or.inl (Or.inl (deltaCap_mem.mpr (by (iterate 5 right); left; omega)))⟩

private lemma delta_mulVec_3 (k : ℕ) [DecidableRel (delta k).Adj] (f : Fin (4 * k + 10) → ℝ) :
    ((delta k).adjMatrix ℝ).mulVec f ⟨3, by omega⟩ =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨4, by omega⟩ := by
  apply mulVec_adj_of_three _ _ _ _ _ _ (by simp) (by simp) (by simp)
  intro v; rw [delta_adj_iff]
  simp only [Fin.ext_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases deltaRawRel_of_le4_left (by omega) h with h | h
      · rw [deltaCap_mem] at h
        rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · omega
    · have hc := deltaRawRel_of_le4_right (by omega) h
      rw [deltaCap_mem] at hc
      rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rintro (h | h | h)
    · exact ⟨by omega, Or.inr (Or.inl (deltaCap_mem.mpr (by (iterate 2 right); left; omega)))⟩
    · exact ⟨by omega, Or.inr (Or.inl (deltaCap_mem.mpr (by (iterate 4 right); left; omega)))⟩
    · exact ⟨by omega, Or.inl (Or.inl (deltaCap_mem.mpr (by (iterate 6 right); omega)))⟩

private lemma delta_mulVec_4 (k : ℕ) [DecidableRel (delta k).Adj] (f : Fin (4 * k + 10) → ℝ) :
    ((delta k).adjMatrix ℝ).mulVec f ⟨4, by omega⟩ =
      f ⟨2, by omega⟩ + f ⟨3, by omega⟩ + f ⟨5, by omega⟩ := by
  apply mulVec_adj_of_three _ _ _ _ _ _ (by simp) (by simp) (by simp)
  intro v; rw [delta_adj_iff]
  simp only [Fin.ext_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases deltaRawRel_of_le4_left (by omega) h with h | h
      · rw [deltaCap_mem] at h
        rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · omega
    · have hc := deltaRawRel_of_le4_right (by omega) h
      rw [deltaCap_mem] at hc
      rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rintro (h | h | h)
    · exact ⟨by omega, Or.inr (Or.inl (deltaCap_mem.mpr (by (iterate 5 right); left; omega)))⟩
    · exact ⟨by omega, Or.inr (Or.inl (deltaCap_mem.mpr (by (iterate 6 right); omega)))⟩
    · exact ⟨by omega, Or.inl (Or.inr (Or.inr (Or.inr ⟨0, by omega, by omega, by omega⟩)))⟩

private lemma delta_mulVec_diam0 (k i : ℕ) (hi : i < k) [DecidableRel (delta k).Adj]
    (f : Fin (4 * k + 10) → ℝ) :
    ((delta k).adjMatrix ℝ).mulVec f ⟨5 + 4 * i, by omega⟩ =
      f ⟨4 + 4 * i, by omega⟩ + f ⟨6 + 4 * i, by omega⟩ + f ⟨7 + 4 * i, by omega⟩ := by
  apply mulVec_adj_of_three _ _ _ _ _ _ (by simp) (by simp) (by simp)
  intro v; rw [delta_adj_iff]
  simp only [Fin.ext_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases deltaRawRel_of_diam_left hi (by omega) (by omega) h with h | h
      · rw [deltaDiam_mem] at h
        rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · omega
    · rcases deltaRawRel_of_diam_right hi (by omega) (by omega) h with h | h
      · rw [deltaDiam_mem] at h
        rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · omega
  · rintro (h | h | h)
    · exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr ⟨i, by omega, by omega, by omega⟩)))⟩
    · exact ⟨by omega, Or.inl (Or.inr (Or.inr (Or.inl ⟨i, hi, deltaDiam_mem.mpr (by left; omega)⟩)))⟩
    · exact ⟨by omega, Or.inl (Or.inr (Or.inr (Or.inl ⟨i, hi, deltaDiam_mem.mpr (by right; left; omega)⟩)))⟩

private lemma delta_mulVec_diam1 (k i : ℕ) (hi : i < k) [DecidableRel (delta k).Adj]
    (f : Fin (4 * k + 10) → ℝ) :
    ((delta k).adjMatrix ℝ).mulVec f ⟨6 + 4 * i, by omega⟩ =
      f ⟨5 + 4 * i, by omega⟩ + f ⟨7 + 4 * i, by omega⟩ + f ⟨8 + 4 * i, by omega⟩ := by
  apply mulVec_adj_of_three _ _ _ _ _ _ (by simp) (by simp) (by simp)
  intro v; rw [delta_adj_iff]
  simp only [Fin.ext_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases deltaRawRel_of_diam_left hi (by omega) (by omega) h with h | h
      · rw [deltaDiam_mem] at h
        rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · omega
    · rcases deltaRawRel_of_diam_right hi (by omega) (by omega) h with h | h
      · rw [deltaDiam_mem] at h
        rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · omega
  · rintro (h | h | h)
    · exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, deltaDiam_mem.mpr (by left; omega)⟩)))⟩
    · exact ⟨by omega, Or.inl (Or.inr (Or.inr (Or.inl ⟨i, hi, deltaDiam_mem.mpr (by (iterate 2 right); left; omega)⟩)))⟩
    · exact ⟨by omega, Or.inl (Or.inr (Or.inr (Or.inl ⟨i, hi, deltaDiam_mem.mpr (by (iterate 3 right); left; omega)⟩)))⟩

private lemma delta_mulVec_diam2 (k i : ℕ) (hi : i < k) [DecidableRel (delta k).Adj]
    (f : Fin (4 * k + 10) → ℝ) :
    ((delta k).adjMatrix ℝ).mulVec f ⟨7 + 4 * i, by omega⟩ =
      f ⟨5 + 4 * i, by omega⟩ + f ⟨6 + 4 * i, by omega⟩ + f ⟨8 + 4 * i, by omega⟩ := by
  apply mulVec_adj_of_three _ _ _ _ _ _ (by simp) (by simp) (by simp)
  intro v; rw [delta_adj_iff]
  simp only [Fin.ext_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases deltaRawRel_of_diam_left hi (by omega) (by omega) h with h | h
      · rw [deltaDiam_mem] at h
        rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · omega
    · rcases deltaRawRel_of_diam_right hi (by omega) (by omega) h with h | h
      · rw [deltaDiam_mem] at h
        rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · omega
  · rintro (h | h | h)
    · exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, deltaDiam_mem.mpr (by right; left; omega)⟩)))⟩
    · exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, deltaDiam_mem.mpr (by (iterate 2 right); left; omega)⟩)))⟩
    · exact ⟨by omega, Or.inl (Or.inr (Or.inr (Or.inl ⟨i, hi, deltaDiam_mem.mpr (by (iterate 4 right); omega)⟩)))⟩

private lemma delta_mulVec_diam3 (k i : ℕ) (hi : i < k) [DecidableRel (delta k).Adj]
    (f : Fin (4 * k + 10) → ℝ) :
    ((delta k).adjMatrix ℝ).mulVec f ⟨8 + 4 * i, by omega⟩ =
      f ⟨6 + 4 * i, by omega⟩ + f ⟨7 + 4 * i, by omega⟩ + f ⟨9 + 4 * i, by omega⟩ := by
  apply mulVec_adj_of_three _ _ _ _ _ _ (by simp) (by simp) (by simp)
  intro v; rw [delta_adj_iff]
  simp only [Fin.ext_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases deltaRawRel_of_diam_left hi (by omega) (by omega) h with h | h
      · rw [deltaDiam_mem] at h
        rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · omega
    · rcases deltaRawRel_of_diam_right hi (by omega) (by omega) h with h | h
      · rw [deltaDiam_mem] at h
        rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · omega
  · rintro (h | h | h)
    · exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, deltaDiam_mem.mpr (by (iterate 3 right); left; omega)⟩)))⟩
    · exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, deltaDiam_mem.mpr (by (iterate 4 right); omega)⟩)))⟩
    · exact ⟨by omega, Or.inl (Or.inr (Or.inr (Or.inr ⟨i + 1, by omega, by omega, by omega⟩)))⟩

private lemma delta_left_cap_eqs {k : ℕ} [DecidableRel (delta k).Adj]
    {lam : ℝ} (hlam : 1 < lam) {f : Fin (4 * k + 10) → ℝ}
    (hf : ((delta k).adjMatrix ℝ).mulVec f = lam • f) :
    f ⟨0, by omega⟩ = f ⟨1, by omega⟩ ∧
    f ⟨2, by omega⟩ = f ⟨3, by omega⟩ ∧
    (lam - 1) * f ⟨0, by omega⟩ = 2 * f ⟨2, by omega⟩ ∧
    (lam - 1) * f ⟨4, by omega⟩ = (lam ^ 2 - lam - 4) * f ⟨2, by omega⟩ ∧
    (lam - 1) * f ⟨5, by omega⟩ = (lam ^ 3 - lam ^ 2 - 6 * lam + 2) * f ⟨2, by omega⟩ := by
  have h0 := congrFun hf ⟨0, by omega⟩
  have h1 := congrFun hf ⟨1, by omega⟩
  have h2 := congrFun hf ⟨2, by omega⟩
  have h3 := congrFun hf ⟨3, by omega⟩
  have h4 := congrFun hf ⟨4, by omega⟩
  simp only [Pi.smul_apply, smul_eq_mul] at h0 h1 h2 h3 h4
  rw [delta_mulVec_0] at h0
  rw [delta_mulVec_1] at h1
  rw [delta_mulVec_2] at h2
  rw [delta_mulVec_3] at h3
  rw [delta_mulVec_4] at h4
  have h01 : f ⟨0, by omega⟩ = f ⟨1, by omega⟩ := by nlinarith
  have h23 : f ⟨2, by omega⟩ = f ⟨3, by omega⟩ := by nlinarith
  have hu0 : (lam - 1) * f ⟨0, by omega⟩ = 2 * f ⟨2, by omega⟩ := by linarith
  have hx0 : (lam - 1) * f ⟨4, by omega⟩ = (lam ^ 2 - lam - 4) * f ⟨2, by omega⟩ := by
    nlinarith
  have hy0 : (lam - 1) * f ⟨5, by omega⟩ = (lam ^ 3 - lam ^ 2 - 6 * lam + 2) * f ⟨2, by omega⟩ := by
    nlinarith
  exact ⟨h01, h23, hu0, hx0, hy0⟩

private lemma delta_diamond_step {k i : ℕ} (hi : i < k) [DecidableRel (delta k).Adj]
    {lam : ℝ} (hlam : 1 < lam) {f : Fin (4 * k + 10) → ℝ}
    (hf : ((delta k).adjMatrix ℝ).mulVec f = lam • f) :
    f ⟨6 + 4 * i, by omega⟩ = f ⟨7 + 4 * i, by omega⟩ ∧
    2 * f ⟨8 + 4 * i, by omega⟩ =
      -(lam - 1) * f ⟨4 + 4 * i, by omega⟩ + (lam ^ 2 - lam - 2) * f ⟨5 + 4 * i, by omega⟩ ∧
    2 * f ⟨9 + 4 * i, by omega⟩ =
      -(lam ^ 2 - lam - 2) * f ⟨4 + 4 * i, by omega⟩ +
        (lam ^ 3 - lam ^ 2 - 4 * lam) * f ⟨5 + 4 * i, by omega⟩ := by
  have hd0 := congrFun hf ⟨5 + 4 * i, by omega⟩
  have hd1 := congrFun hf ⟨6 + 4 * i, by omega⟩
  have hd2 := congrFun hf ⟨7 + 4 * i, by omega⟩
  have hd3 := congrFun hf ⟨8 + 4 * i, by omega⟩
  simp only [Pi.smul_apply, smul_eq_mul] at hd0 hd1 hd2 hd3
  rw [delta_mulVec_diam0 k i hi] at hd0
  rw [delta_mulVec_diam1 k i hi] at hd1
  rw [delta_mulVec_diam2 k i hi] at hd2
  rw [delta_mulVec_diam3 k i hi] at hd3
  have hm : f ⟨6 + 4 * i, by omega⟩ = f ⟨7 + 4 * i, by omega⟩ := by nlinarith
  have hx : 2 * f ⟨8 + 4 * i, by omega⟩ =
      -(lam - 1) * f ⟨4 + 4 * i, by omega⟩ + (lam ^ 2 - lam - 2) * f ⟨5 + 4 * i, by omega⟩ := by
    nlinarith
  have hy : 2 * f ⟨9 + 4 * i, by omega⟩ =
      -(lam ^ 2 - lam - 2) * f ⟨4 + 4 * i, by omega⟩ +
        (lam ^ 3 - lam ^ 2 - 4 * lam) * f ⟨5 + 4 * i, by omega⟩ := by
    nlinarith
  exact ⟨hm, hx, hy⟩

private lemma delta_cone_step {lam x y x1 y1 : ℝ}
    (h1 : 1 < lam) (h2 : lam ^ 2 ≤ 5)
    (hsub : 0 < y - x) (hadd : 0 < y + x)
    (hx1 : 2 * x1 = (lam - 1) * x - (lam ^ 2 - lam - 2) * y)
    (hy1 : 2 * y1 = (lam ^ 2 - lam - 2) * x - (lam ^ 3 - lam ^ 2 - 4 * lam) * y) :
    0 < y1 - x1 ∧ 0 < y1 + x1 := by
  have hlt3 : lam < 3 := by nlinarith
  have hc1 : 0 < (3 - lam) * (lam ^ 2 - 1) := by nlinarith
  have hc2 : 0 < lam * (5 - lam ^ 2) + (lam ^ 2 - 1) := by nlinarith
  have hc3 : 0 ≤ (lam + 1) * (5 - lam ^ 2) := by nlinarith
  have heq1 : 4 * (y1 - x1) =
      (3 - lam) * (lam ^ 2 - 1) * (y + x) + (lam * (5 - lam ^ 2) + (lam ^ 2 - 1)) * (y - x) := by
    linarith
  have heq2 : 4 * (y1 + x1) =
      (lam * (5 - lam ^ 2) + (lam ^ 2 - 1)) * (y + x) + (lam + 1) * (5 - lam ^ 2) * (y - x) := by
    linarith
  exact ⟨by nlinarith, by nlinarith⟩

private lemma delta_gap (k : ℕ) [DecidableRel (delta k).Adj] :
    Disjoint (Set.Ioc 1 (Real.sqrt 5)) (spectrum ℝ ((delta k).adjMatrix ℝ)) := by
  rw [Set.disjoint_left]
  intro lam hlam hspec
  rcases hlam with ⟨h1, hle5⟩
  have hsq5 : lam ^ 2 ≤ 5 := by
    have h := mul_le_mul hle5 hle5 (by linarith) (Real.sqrt_nonneg 5)
    simpa only [← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] using h
  rw [mem_spectrum_iff_exists_eigenvector] at hspec
  obtain ⟨f, hfnz, hf⟩ := hspec
  have hcapL := delta_left_cap_eqs h1 hf
  have hrev_eig : ((delta k).adjMatrix ℝ).mulVec (fun w => f (revDelta k w)) =
      lam • (fun w => f (revDelta k w)) := by
    ext u
    rw [delta_mulVec_rev, congrFun hf (revDelta k u)]
    rfl
  have hcapR := delta_left_cap_eqs h1 hrev_eig
  have hu2_ne : f ⟨2, by omega⟩ ≠ 0 := by
    intro hu2
    have h0 : f ⟨0, by omega⟩ = 0 := by
      have := hcapL.2.2.1; rw [hu2, mul_zero] at this
      exact (mul_eq_zero.mp this).resolve_left (by linarith only [h1])
    have h1v : f ⟨1, by omega⟩ = 0 := by linarith only [hcapL.1, h0]
    have h3 : f ⟨3, by omega⟩ = 0 := by linarith only [hcapL.2.1, hu2]
    have h4 : f ⟨4, by omega⟩ = 0 := by
      have := hcapL.2.2.2.1; rw [hu2, mul_zero] at this
      exact (mul_eq_zero.mp this).resolve_left (by linarith only [h1])
    have h5 : f ⟨5, by omega⟩ = 0 := by
      have := hcapL.2.2.2.2; rw [hu2, mul_zero] at this
      exact (mul_eq_zero.mp this).resolve_left (by linarith only [h1])
    have hchain : ∀ i (hi : i ≤ k),
        f ⟨4 + 4 * i, by omega⟩ = 0 ∧ f ⟨5 + 4 * i, by omega⟩ = 0 := by
      intro i
      induction i with
      | zero => intro _; exact ⟨h4, h5⟩
      | succ i ih =>
        intro hik
        have hprev := ih (by omega)
        have hst := delta_diamond_step (show i < k by omega) h1 hf
        have h8 : f ⟨8 + 4 * i, by omega⟩ = 0 := by
          have := hst.2.1; rw [hprev.1, hprev.2] at this; linarith only [this]
        have h9 : f ⟨9 + 4 * i, by omega⟩ = 0 := by
          have := hst.2.2; rw [hprev.1, hprev.2] at this; linarith only [this]
        have he8 : (⟨4 + 4 * (i + 1), by omega⟩ : Fin (4 * k + 10)) = ⟨8 + 4 * i, by omega⟩ := by
          ext; dsimp; omega
        have he9 : (⟨5 + 4 * (i + 1), by omega⟩ : Fin (4 * k + 10)) = ⟨9 + 4 * i, by omega⟩ := by
          ext; dsimp; omega
        rw [he8, he9]
        exact ⟨h8, h9⟩
    have hfk := hchain k (le_refl k)
    have hrv2 : f (revDelta k ⟨2, by omega⟩) = 0 := by
      have hR4 : (lam - 1) * f (revDelta k ⟨4, by omega⟩) =
          (lam ^ 2 - lam - 4) * f (revDelta k ⟨2, by omega⟩) := hcapR.2.2.2.1
      have hr4 : revDelta k ⟨4, by omega⟩ = ⟨5 + 4 * k, by omega⟩ := by
        ext; dsimp [revDelta]; omega
      rw [hr4, hfk.2, mul_zero] at hR4
      have hneg : lam ^ 2 - lam - 4 < 0 := by nlinarith only [h1, hsq5]
      exact (mul_eq_zero.mp hR4.symm).resolve_left (ne_of_lt hneg)
    have hR0 : f (revDelta k ⟨0, by omega⟩) = 0 := by
      have := hcapR.2.2.1; rw [hrv2, mul_zero] at this
      exact (mul_eq_zero.mp this).resolve_left (by linarith only [h1])
    have hR1 : f (revDelta k ⟨1, by omega⟩) = 0 := by linarith only [hcapR.1, hR0]
    have hR3 : f (revDelta k ⟨3, by omega⟩) = 0 := by linarith only [hcapR.2.1, hrv2]
    apply hfnz
    ext u
    have hu := u.isLt
    by_cases hlt5 : u.val < 5
    · have : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 := by omega
      rcases this with h | h | h | h | h
      · rw [show u = ⟨0, by omega⟩ from Fin.ext h]; exact h0
      · rw [show u = ⟨1, by omega⟩ from Fin.ext h]; exact h1v
      · rw [show u = ⟨2, by omega⟩ from Fin.ext h]; exact hu2
      · rw [show u = ⟨3, by omega⟩ from Fin.ext h]; exact h3
      · rw [show u = ⟨4, by omega⟩ from Fin.ext h]; exact h4
    · by_cases hltmid : u.val < 4 * k + 5
      · let i := (u.val - 5) / 4
        have hi : i < k := by omega
        have hrem : u.val = 5 + 4 * i ∨ u.val = 6 + 4 * i ∨ u.val = 7 + 4 * i ∨
            u.val = 8 + 4 * i := by omega
        have hpi := hchain i (by omega)
        have hpi1 := hchain (i + 1) (by omega)
        have hst := delta_diamond_step hi h1 hf
        have hd0 := congrFun hf ⟨5 + 4 * i, by omega⟩
        simp only [Pi.smul_apply, smul_eq_mul] at hd0
        rw [delta_mulVec_diam0 k i hi, hpi.1, hpi.2, hst.1] at hd0
        have hm0 : f ⟨7 + 4 * i, by omega⟩ = 0 := by linarith
        have hm1 : f ⟨6 + 4 * i, by omega⟩ = 0 := by linarith [hst.1]
        rcases hrem with h | h | h | h
        · rw [show u = ⟨5 + 4 * i, by omega⟩ from Fin.ext h]; exact hpi.2
        · rw [show u = ⟨6 + 4 * i, by omega⟩ from Fin.ext h]; exact hm1
        · rw [show u = ⟨7 + 4 * i, by omega⟩ from Fin.ext h]; exact hm0
        · rw [show u = ⟨4 + 4 * (i + 1), by omega⟩ from Fin.ext (by dsimp; omega)]; exact hpi1.1
      · have : u.val = 4 * k + 5 ∨ u.val = 4 * k + 6 ∨ u.val = 4 * k + 7 ∨
            u.val = 4 * k + 8 ∨ u.val = 4 * k + 9 := by omega
        rcases this with h | h | h | h | h
        · rw [show u = ⟨5 + 4 * k, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hfk.2
        · rw [show u = revDelta k ⟨3, by omega⟩ from Fin.ext (by dsimp [revDelta]; omega)]; exact hR3
        · rw [show u = revDelta k ⟨2, by omega⟩ from Fin.ext (by dsimp [revDelta]; omega)]; exact hrv2
        · rw [show u = revDelta k ⟨1, by omega⟩ from Fin.ext (by change u.val = 4 * k + 9 - 1; omega)]; exact hR1
        · rw [show u = revDelta k ⟨0, by omega⟩ from Fin.ext (by change u.val = 4 * k + 9 - 0; omega)]; exact hR0
  let g : Fin (4 * k + 10) → ℝ := if 0 < f ⟨2, by omega⟩ then f else -f
  have hg : ((delta k).adjMatrix ℝ).mulVec g = lam • g := by
    dsimp [g]; split_ifs
    · exact hf
    · rw [Matrix.mulVec_neg, hf, smul_neg]
  have hg2 : 0 < g ⟨2, by omega⟩ := by
    dsimp [g]; split_ifs with hpos
    · exact hpos
    · simp only [Pi.neg_apply]; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hu2_ne)
  have hgL := delta_left_cap_eqs h1 hg
  have hg_rev : ((delta k).adjMatrix ℝ).mulVec (fun w => g (revDelta k w)) =
      lam • (fun w => g (revDelta k w)) := by
    ext u; rw [delta_mulVec_rev, congrFun hg (revDelta k u)]; rfl
  have hgR := delta_left_cap_eqs h1 hg_rev
  have hcone : ∀ i (hi : i ≤ k),
      0 < altSign (i + 1) * g ⟨5 + 4 * i, by omega⟩ - altSign (i + 1) * g ⟨4 + 4 * i, by omega⟩ ∧
      0 < altSign (i + 1) * g ⟨5 + 4 * i, by omega⟩ + altSign (i + 1) * g ⟨4 + 4 * i, by omega⟩ := by
    intro i
    induction i with
    | zero =>
      intro _
      have hs1 : altSign 1 = -1 := by simp [altSign]
      rw [hs1]
      have hx0 : (lam - 1) * g ⟨4, by omega⟩ = (lam ^ 2 - lam - 4) * g ⟨2, by omega⟩ := hgL.2.2.2.1
      have hy0 : (lam - 1) * g ⟨5, by omega⟩ =
          (lam ^ 3 - lam ^ 2 - 6 * lam + 2) * g ⟨2, by omega⟩ := hgL.2.2.2.2
      have hdiff : (lam - 1) * (-g ⟨5, by omega⟩ - -g ⟨4, by omega⟩) =
          (lam - 1) * (3 - lam) * (lam + 2) * g ⟨2, by omega⟩ := by
        linear_combination hx0 - hy0
      have hsum : (lam - 1) * (-g ⟨5, by omega⟩ + -g ⟨4, by omega⟩) =
          (lam * (5 - lam ^ 2) + 2 * lam + 2) * g ⟨2, by omega⟩ := by
        linear_combination -hx0 - hy0
      have hlt3 : lam < 3 := by nlinarith only [h1, hsq5]
      have hdpos : 0 < (lam - 1) * (3 - lam) * (lam + 2) * g ⟨2, by omega⟩ := by
        have : 0 < lam - 1 := by linarith only [h1]
        have : 0 < 3 - lam := by linarith only [hlt3]
        have : 0 < lam + 2 := by linarith only [h1]
        positivity
      have hspos : 0 < (lam * (5 - lam ^ 2) + 2 * lam + 2) * g ⟨2, by omega⟩ := by
        have : 0 < lam * (5 - lam ^ 2) + 2 * lam + 2 := by nlinarith only [h1, hsq5]
        exact mul_pos this hg2
      exact ⟨by nlinarith only [h1, hdiff, hdpos], by nlinarith only [h1, hsum, hspos]⟩
    | succ i ih =>
      intro hik
      have hprev := ih (by omega)
      have hst := delta_diamond_step (show i < k by omega) h1 hg
      have hs : altSign (i + 2) = -altSign (i + 1) := altSign_succ (i + 1)
      have hx1 : 2 * (altSign (i + 2) * g ⟨8 + 4 * i, by omega⟩) =
          (lam - 1) * (altSign (i + 1) * g ⟨4 + 4 * i, by omega⟩) -
            (lam ^ 2 - lam - 2) * (altSign (i + 1) * g ⟨5 + 4 * i, by omega⟩) := by
        rw [hs]
        have := congrArg (fun t => -altSign (i + 1) * t) hst.2.1
        linarith
      have hy1 : 2 * (altSign (i + 2) * g ⟨9 + 4 * i, by omega⟩) =
          (lam ^ 2 - lam - 2) * (altSign (i + 1) * g ⟨4 + 4 * i, by omega⟩) -
            (lam ^ 3 - lam ^ 2 - 4 * lam) * (altSign (i + 1) * g ⟨5 + 4 * i, by omega⟩) := by
        rw [hs]
        have := congrArg (fun t => -altSign (i + 1) * t) hst.2.2
        linarith
      have hres := delta_cone_step h1 hsq5 hprev.1 hprev.2 hx1 hy1
      have he8 : (⟨4 + 4 * (i + 1), by omega⟩ : Fin (4 * k + 10)) = ⟨8 + 4 * i, by omega⟩ := by
        ext; dsimp; omega
      have he9 : (⟨5 + 4 * (i + 1), by omega⟩ : Fin (4 * k + 10)) = ⟨9 + 4 * i, by omega⟩ := by
        ext; dsimp; omega
      rw [he8, he9]
      exact hres
  have hck := hcone k (le_refl k)
  have hsq_lt : (g ⟨4 + 4 * k, by omega⟩) ^ 2 < (g ⟨5 + 4 * k, by omega⟩) ^ 2 := by
    have hprod : 0 < (altSign (k + 1) * g ⟨5 + 4 * k, by omega⟩ -
          altSign (k + 1) * g ⟨4 + 4 * k, by omega⟩) *
        (altSign (k + 1) * g ⟨5 + 4 * k, by omega⟩ +
          altSign (k + 1) * g ⟨4 + 4 * k, by omega⟩) := mul_pos hck.1 hck.2
    have hsq := altSign_sq (k + 1)
    have hid : (altSign (k + 1) * g ⟨5 + 4 * k, by omega⟩ -
          altSign (k + 1) * g ⟨4 + 4 * k, by omega⟩) *
        (altSign (k + 1) * g ⟨5 + 4 * k, by omega⟩ +
          altSign (k + 1) * g ⟨4 + 4 * k, by omega⟩) =
        (altSign (k + 1)) ^ 2 *
          ((g ⟨5 + 4 * k, by omega⟩) ^ 2 - (g ⟨4 + 4 * k, by omega⟩) ^ 2) := by ring
    rw [hid, hsq, one_mul] at hprod
    linarith only [hprod]
  have hr4 : revDelta k ⟨4, by omega⟩ = ⟨5 + 4 * k, by omega⟩ := by ext; dsimp [revDelta]; omega
  have hr5 : revDelta k ⟨5, by omega⟩ = ⟨4 + 4 * k, by omega⟩ := by ext; dsimp [revDelta]; omega
  have hR4 : (lam - 1) * g ⟨5 + 4 * k, by omega⟩ =
      (lam ^ 2 - lam - 4) * g (revDelta k ⟨2, by omega⟩) := by
    simpa only [hr4] using hgR.2.2.2.1
  have hR5 : (lam - 1) * g ⟨4 + 4 * k, by omega⟩ =
      (lam ^ 3 - lam ^ 2 - 6 * lam + 2) * g (revDelta k ⟨2, by omega⟩) := by
    simpa only [hr5] using hgR.2.2.2.2
  have hlt3 : lam < 3 := by nlinarith only [h1, hsq5]
  have hcoeff : (lam ^ 2 - lam - 4) ^ 2 < (lam ^ 3 - lam ^ 2 - 6 * lam + 2) ^ 2 := by
    have h1p : 0 < (lam - 1) * (3 - lam) * (lam + 2) := by
      have : 0 < lam - 1 := by linarith only [h1]
      have : 0 < 3 - lam := by linarith only [hlt3]
      have : 0 < lam + 2 := by linarith only [h1]
      positivity
    have h2p : 0 < lam * (5 - lam ^ 2) + 2 * lam + 2 := by nlinarith only [h1, hsq5]
    have hprod : 0 < ((lam - 1) * (3 - lam) * (lam + 2)) * (lam * (5 - lam ^ 2) + 2 * lam + 2) :=
      mul_pos h1p h2p
    have hid : (lam ^ 3 - lam ^ 2 - 6 * lam + 2) ^ 2 - (lam ^ 2 - lam - 4) ^ 2 =
        ((lam - 1) * (3 - lam) * (lam + 2)) * (lam * (5 - lam ^ 2) + 2 * lam + 2) := by ring
    linarith only [hid, hprod]
  have hR_le : (lam - 1) ^ 2 * (g ⟨5 + 4 * k, by omega⟩) ^ 2 ≤
      (lam - 1) ^ 2 * (g ⟨4 + 4 * k, by omega⟩) ^ 2 := by
    have hsq1 : (lam - 1) ^ 2 * (g ⟨5 + 4 * k, by omega⟩) ^ 2 =
        (lam ^ 2 - lam - 4) ^ 2 * (g (revDelta k ⟨2, by omega⟩)) ^ 2 := by
      calc (lam - 1) ^ 2 * (g ⟨5 + 4 * k, by omega⟩) ^ 2
          = ((lam - 1) * g ⟨5 + 4 * k, by omega⟩) ^ 2 := by ring
        _ = ((lam ^ 2 - lam - 4) * g (revDelta k ⟨2, by omega⟩)) ^ 2 := by rw [hR4]
        _ = _ := by ring
    have hsq2 : (lam - 1) ^ 2 * (g ⟨4 + 4 * k, by omega⟩) ^ 2 =
        (lam ^ 3 - lam ^ 2 - 6 * lam + 2) ^ 2 * (g (revDelta k ⟨2, by omega⟩)) ^ 2 := by
      calc (lam - 1) ^ 2 * (g ⟨4 + 4 * k, by omega⟩) ^ 2
          = ((lam - 1) * g ⟨4 + 4 * k, by omega⟩) ^ 2 := by ring
        _ = ((lam ^ 3 - lam ^ 2 - 6 * lam + 2) * g (revDelta k ⟨2, by omega⟩)) ^ 2 := by rw [hR5]
        _ = _ := by ring
    rw [hsq1, hsq2]
    exact mul_le_mul_of_nonneg_right (le_of_lt hcoeff) (sq_nonneg _)
  have hlam1sq : 0 < (lam - 1) ^ 2 := sq_pos_of_pos (by linarith only [h1])
  nlinarith only [hsq_lt, hR_le, hlam1sq]

private lemma delta_one_mem_spectrum [DecidableRel (delta 0).Adj] :
    (1 : ℝ) ∈ spectrum ℝ ((delta 0).adjMatrix ℝ) := by
  rw [mem_spectrum_iff_exists_eigenvector]
  refine ⟨deltaEigOneVec, ?_, ?_⟩
  · intro h
    have h0 := congrFun h ⟨0, by omega⟩
    simp [deltaEigOneVec] at h0
  · ext u
    simp only [Pi.smul_apply, smul_eq_mul, one_mul]
    have hu : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 ∨ u.val = 6 ∨ u.val = 7 ∨ u.val = 8 ∨ u.val = 9 := by omega
    have hrev_eq : ∀ w : Fin 10, deltaEigOneVec (revDelta 0 w) = deltaEigOneVec w := by
      intro w; fin_cases w <;> rfl
    rcases hu with h | h | h | h | h | h | h | h | h | h
    · rw [show u = ⟨0, by omega⟩ from Fin.ext h, delta_mulVec_0]; norm_num [deltaEigOneVec]
    · rw [show u = ⟨1, by omega⟩ from Fin.ext h, delta_mulVec_1]; norm_num [deltaEigOneVec]
    · rw [show u = ⟨2, by omega⟩ from Fin.ext h, delta_mulVec_2]; norm_num [deltaEigOneVec]
    · rw [show u = ⟨3, by omega⟩ from Fin.ext h, delta_mulVec_3]; norm_num [deltaEigOneVec]
    · rw [show u = ⟨4, by omega⟩ from Fin.ext h, delta_mulVec_4]; norm_num [deltaEigOneVec]
    · rw [show u = revDelta 0 ⟨4, by omega⟩ from Fin.ext (by dsimp [revDelta]; omega),
        ← delta_mulVec_rev]
      simp only [hrev_eq]
      rw [delta_mulVec_4]; norm_num [deltaEigOneVec]
    · rw [show u = revDelta 0 ⟨3, by omega⟩ from Fin.ext (by dsimp [revDelta]; omega),
        ← delta_mulVec_rev]
      simp only [hrev_eq]
      rw [delta_mulVec_3]; norm_num [deltaEigOneVec]
    · rw [show u = revDelta 0 ⟨2, by omega⟩ from Fin.ext (by dsimp [revDelta]; omega),
        ← delta_mulVec_rev]
      simp only [hrev_eq]
      rw [delta_mulVec_2]; norm_num [deltaEigOneVec]
    · rw [show u = revDelta 0 ⟨1, by omega⟩ from Fin.ext (by dsimp [revDelta]; omega),
        ← delta_mulVec_rev]
      simp only [hrev_eq]
      rw [delta_mulVec_1]; norm_num [deltaEigOneVec]
    · rw [show u = revDelta 0 ⟨0, by omega⟩ from Fin.ext (by dsimp [revDelta]; omega),
        ← delta_mulVec_rev]
      simp only [hrev_eq]
      rw [delta_mulVec_0]; norm_num [deltaEigOneVec]

private lemma deltaBulkVec_val_diam0 (k i : ℕ) (hi : i < k) :
    deltaBulkVec k ⟨5 + 4 * i, by omega⟩ = -altSign i := by
  unfold deltaBulkVec
  have hc : 5 ≤ 5 + 4 * i ∧ 5 + 4 * i < 4 * k + 5 := by omega
  simp [hc]

private lemma deltaBulkVec_val_diam1 (k i : ℕ) (hi : i < k) :
    deltaBulkVec k ⟨6 + 4 * i, by omega⟩ = -altSign i * ((Real.sqrt 5 + 1) / 2) := by
  unfold deltaBulkVec
  have hc : 5 ≤ 6 + 4 * i ∧ 6 + 4 * i < 4 * k + 5 := by omega
  have hdiv : (6 + 4 * i - 5) / 4 = i := by omega
  have hmod : (6 + 4 * i - 5) % 4 = 1 := by omega
  simp [hc, hdiv, hmod]

private lemma deltaBulkVec_val_diam2 (k i : ℕ) (hi : i < k) :
    deltaBulkVec k ⟨7 + 4 * i, by omega⟩ = -altSign i * ((Real.sqrt 5 + 1) / 2) := by
  unfold deltaBulkVec
  have hc : 5 ≤ 7 + 4 * i ∧ 7 + 4 * i < 4 * k + 5 := by omega
  have hdiv : (7 + 4 * i - 5) / 4 = i := by omega
  have hmod : (7 + 4 * i - 5) % 4 = 2 := by omega
  simp [hc, hdiv, hmod]

private lemma deltaBulkVec_val_diam3 (k i : ℕ) (hi : i < k) :
    deltaBulkVec k ⟨8 + 4 * i, by omega⟩ = -altSign i := by
  unfold deltaBulkVec
  have hc : 5 ≤ 8 + 4 * i ∧ 8 + 4 * i < 4 * k + 5 := by omega
  have hdiv : (8 + 4 * i - 5) / 4 = i := by omega
  have hmod : (8 + 4 * i - 5) % 4 = 3 := by omega
  simp [hc, hdiv, hmod]

private lemma deltaBulkVec_val_zero (k : ℕ) (u : Fin (4 * k + 10))
    (hu : u.val < 5 ∨ 4 * k + 5 ≤ u.val) : deltaBulkVec k u = 0 := by
  unfold deltaBulkVec
  have hc : ¬ (5 ≤ u.val ∧ u.val < 4 * k + 5) := by omega
  simp [hc]

private lemma deltaBulkVec_residual_sq (k : ℕ) (hk : 1 ≤ k) [DecidableRel (delta k).Adj] :
    (∑ u : Fin (4 * k + 10),
      (((delta k).adjMatrix ℝ).mulVec (deltaBulkVec k) u - Real.sqrt 5 * deltaBulkVec k u) ^ 2) ≤ 4 := by
  have hsq5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  let B : Finset (Fin (4 * k + 10)) :=
    {⟨4, by omega⟩, ⟨5, by omega⟩, ⟨4 * k + 4, by omega⟩, ⟨4 * k + 5, by omega⟩}
  have hzero : ∀ u : Fin (4 * k + 10), u ∉ B →
      (((delta k).adjMatrix ℝ).mulVec (deltaBulkVec k) u - Real.sqrt 5 * deltaBulkVec k u) ^ 2 = 0 := by
    intro u huB
    have hnot : u.val ≠ 4 ∧ u.val ≠ 5 ∧ u.val ≠ 4 * k + 4 ∧ u.val ≠ 4 * k + 5 := by
      simp only [B, Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at huB
      exact ⟨huB.1, huB.2.1, huB.2.2.1, huB.2.2.2⟩
    have hu := u.isLt
    by_cases hlt4 : u.val < 4
    · have : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 := by omega
      rcases this with h | h | h | h
      · rw [show u = ⟨0, by omega⟩ from Fin.ext h, delta_mulVec_0]
        simp [deltaBulkVec_val_zero]
      · rw [show u = ⟨1, by omega⟩ from Fin.ext h, delta_mulVec_1]
        simp [deltaBulkVec_val_zero]
      · rw [show u = ⟨2, by omega⟩ from Fin.ext h, delta_mulVec_2]
        simp [deltaBulkVec_val_zero]
      · rw [show u = ⟨3, by omega⟩ from Fin.ext h, delta_mulVec_3]
        simp [deltaBulkVec_val_zero]
    · by_cases hltmid : u.val < 4 * k + 5
      · let i := (u.val - 5) / 4
        have hi : i < k := by omega
        have hrem : u.val = 5 + 4 * i ∨ u.val = 6 + 4 * i ∨ u.val = 7 + 4 * i ∨
            u.val = 8 + 4 * i := by omega
        rcases hrem with h | h | h | h
        · have hi0 : 1 ≤ i := by omega
          rw [show u = ⟨5 + 4 * i, by omega⟩ from Fin.ext h, delta_mulVec_diam0 k i hi]
          have hprev : (⟨4 + 4 * i, by omega⟩ : Fin (4 * k + 10)) =
              ⟨8 + 4 * (i - 1), by omega⟩ := by ext; dsimp; omega
          rw [hprev, deltaBulkVec_val_diam3 k (i - 1) (by omega),
            deltaBulkVec_val_diam1 k i hi, deltaBulkVec_val_diam2 k i hi,
            deltaBulkVec_val_diam0 k i hi]
          have hs : altSign i = -altSign (i - 1) := by
            have := altSign_succ (i - 1)
            rwa [show i - 1 + 1 = i by omega] at this
          rw [hs]; ring
        · rw [show u = ⟨6 + 4 * i, by omega⟩ from Fin.ext h,
            delta_mulVec_diam1 k i hi, deltaBulkVec_val_diam0 k i hi,
            deltaBulkVec_val_diam1 k i hi, deltaBulkVec_val_diam2 k i hi,
            deltaBulkVec_val_diam3 k i hi]
          have : -altSign i + -altSign i * ((Real.sqrt 5 + 1) / 2) + -altSign i -
              Real.sqrt 5 * (-altSign i * ((Real.sqrt 5 + 1) / 2)) =
              altSign i * ((Real.sqrt 5 * Real.sqrt 5 - 5) / 2) := by ring
          rw [this, hsq5]; ring
        · rw [show u = ⟨7 + 4 * i, by omega⟩ from Fin.ext h,
            delta_mulVec_diam2 k i hi, deltaBulkVec_val_diam0 k i hi,
            deltaBulkVec_val_diam1 k i hi, deltaBulkVec_val_diam2 k i hi,
            deltaBulkVec_val_diam3 k i hi]
          have : -altSign i + -altSign i * ((Real.sqrt 5 + 1) / 2) + -altSign i -
              Real.sqrt 5 * (-altSign i * ((Real.sqrt 5 + 1) / 2)) =
              altSign i * ((Real.sqrt 5 * Real.sqrt 5 - 5) / 2) := by ring
          rw [this, hsq5]; ring
        · have hik1 : i + 1 < k := by omega
          rw [show u = ⟨8 + 4 * i, by omega⟩ from Fin.ext h, delta_mulVec_diam3 k i hi]
          have hnext : (⟨9 + 4 * i, by omega⟩ : Fin (4 * k + 10)) =
              ⟨5 + 4 * (i + 1), by omega⟩ := by ext; dsimp; omega
          rw [hnext, deltaBulkVec_val_diam1 k i hi, deltaBulkVec_val_diam2 k i hi,
            deltaBulkVec_val_diam0 k (i + 1) hik1, deltaBulkVec_val_diam3 k i hi,
            altSign_succ]
          ring
      · have hgt : 4 * k + 6 ≤ u.val := by omega
        have hres0 : ((delta k).adjMatrix ℝ).mulVec (deltaBulkVec k) u = 0 := by
          rw [mulVec_adj_eq_sum]
          apply Finset.sum_eq_zero
          intro v _
          split_ifs with hadj
          · exact deltaBulkVec_val_zero k v (Or.inr (delta_adj_ge_4k6 hgt hadj))
          · rfl
        rw [hres0, deltaBulkVec_val_zero k u (Or.inr (by omega))]
        ring
  have hle1 : ∀ u ∈ B,
      (((delta k).adjMatrix ℝ).mulVec (deltaBulkVec k) u - Real.sqrt 5 * deltaBulkVec k u) ^ 2 ≤ 1 := by
    intro u huB
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at huB
    rcases huB with rfl | rfl | rfl | rfl
    · rw [delta_mulVec_4,
        deltaBulkVec_val_zero k ⟨2, by omega⟩ (Or.inl (by dsimp; omega)),
        deltaBulkVec_val_zero k ⟨3, by omega⟩ (Or.inl (by dsimp; omega)),
        deltaBulkVec_val_zero k ⟨4, by omega⟩ (Or.inl (by dsimp; omega))]
      have h5 : (⟨5, by omega⟩ : Fin (4 * k + 10)) = ⟨5 + 4 * 0, by omega⟩ := by ext; dsimp
      rw [h5, deltaBulkVec_val_diam0 k 0 (by omega)]
      have hsq := altSign_sq 0
      nlinarith
    · have h5 : (⟨5, by omega⟩ : Fin (4 * k + 10)) = ⟨5 + 4 * 0, by omega⟩ := by ext; dsimp
      rw [h5, delta_mulVec_diam0 k 0 (by omega),
        deltaBulkVec_val_zero k ⟨4 + 4 * 0, by omega⟩ (Or.inl (by dsimp; omega)),
        deltaBulkVec_val_diam1 k 0 (by omega), deltaBulkVec_val_diam2 k 0 (by omega),
        deltaBulkVec_val_diam0 k 0 (by omega)]
      have hsq := altSign_sq 0
      have : (0 + -altSign 0 * ((Real.sqrt 5 + 1) / 2) + -altSign 0 * ((Real.sqrt 5 + 1) / 2) -
          Real.sqrt 5 * -altSign 0) ^ 2 = (altSign 0) ^ 2 := by ring
      rw [this, hsq]
    · have h4k4 : (⟨4 * k + 4, by omega⟩ : Fin (4 * k + 10)) =
          ⟨8 + 4 * (k - 1), by omega⟩ := by ext; dsimp; omega
      rw [h4k4, delta_mulVec_diam3 k (k - 1) (by omega),
        deltaBulkVec_val_diam1 k (k - 1) (by omega), deltaBulkVec_val_diam2 k (k - 1) (by omega),
        deltaBulkVec_val_diam3 k (k - 1) (by omega),
        deltaBulkVec_val_zero k ⟨9 + 4 * (k - 1), by omega⟩ (Or.inr (by dsimp; omega))]
      have hsq := altSign_sq (k - 1)
      have : (-altSign (k - 1) * ((Real.sqrt 5 + 1) / 2) + -altSign (k - 1) * ((Real.sqrt 5 + 1) / 2) + 0 -
          Real.sqrt 5 * -altSign (k - 1)) ^ 2 = (altSign (k - 1)) ^ 2 := by ring
      rw [this, hsq]
    · have hrev : (⟨4 * k + 5, by omega⟩ : Fin (4 * k + 10)) = revDelta k ⟨4, by omega⟩ := by
        ext; dsimp [revDelta]; omega
      rw [hrev, ← delta_mulVec_rev, delta_mulVec_4]
      have r2 : revDelta k ⟨2, by omega⟩ = ⟨4 * k + 7, by omega⟩ := by ext; dsimp [revDelta]; omega
      have r3 : revDelta k ⟨3, by omega⟩ = ⟨4 * k + 6, by omega⟩ := by ext; dsimp [revDelta]; omega
      have r4 : revDelta k ⟨4, by omega⟩ = ⟨4 * k + 5, by omega⟩ := by ext; dsimp [revDelta]; omega
      have r5 : revDelta k ⟨5, by omega⟩ = ⟨8 + 4 * (k - 1), by omega⟩ := by ext; dsimp [revDelta]; omega
      rw [r2, r3, r4, r5,
        deltaBulkVec_val_zero k ⟨4 * k + 7, by omega⟩ (Or.inr (by dsimp; omega)),
        deltaBulkVec_val_zero k ⟨4 * k + 6, by omega⟩ (Or.inr (by dsimp; omega)),
        deltaBulkVec_val_zero k ⟨4 * k + 5, by omega⟩ (Or.inr (by dsimp; omega)),
        deltaBulkVec_val_diam3 k (k - 1) (by omega)]
      have hsq := altSign_sq (k - 1)
      nlinarith
  calc ∑ u : Fin (4 * k + 10),
        (((delta k).adjMatrix ℝ).mulVec (deltaBulkVec k) u - Real.sqrt 5 * deltaBulkVec k u) ^ 2
      = ∑ u ∈ B,
        (((delta k).adjMatrix ℝ).mulVec (deltaBulkVec k) u - Real.sqrt 5 * deltaBulkVec k u) ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ B)]
        intro u _ huB; exact hzero u huB
    _ ≤ ∑ _u ∈ B, (1 : ℝ) := Finset.sum_le_sum hle1
    _ = (B.card : ℝ) := by simp
    _ ≤ 4 := by
        have hcard : B.card ≤ 4 := by
          dsimp [B]
          refine (Finset.card_insert_le _ _).trans ?_
          refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
          refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
          simp
        exact_mod_cast hcard

private lemma deltaBulkVec_norm_sq_ge (k : ℕ) :
    (k : ℝ) ≤ ∑ u : Fin (4 * k + 10), (deltaBulkVec k u) ^ 2 := by
  let S : Finset (Fin (4 * k + 10)) :=
    (Finset.range k).attach.image fun i => ⟨5 + 4 * i.val, by have := Finset.mem_range.mp i.2; omega⟩
  have hle : ∑ u ∈ S, (deltaBulkVec k u) ^ 2 ≤ ∑ u : Fin (4 * k + 10), (deltaBulkVec k u) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
  have hsumS : ∑ u ∈ S, (deltaBulkVec k u) ^ 2 = (k : ℝ) := by
    rw [Finset.sum_image]
    · have hterm : ∀ i ∈ (Finset.range k).attach,
          (deltaBulkVec k ⟨5 + 4 * i.val, by have := Finset.mem_range.mp i.2; omega⟩) ^ 2 = 1 := by
        intro i _
        have hi : i.val < k := Finset.mem_range.mp i.2
        rw [deltaBulkVec_val_diam0 k i.val hi, neg_sq, altSign_sq]
      rw [Finset.sum_congr rfl hterm]
      simp
    · intro a _ b _ hab
      ext
      have := congrArg Fin.val hab
      dsimp at this
      omega
  linarith

private lemma maximal_delta :
    Maximal (IsGap delta) (Set.Ioc 1 (Real.sqrt 5)) := by
  classical
  refine ⟨⟨Set.ordConnected_Ioc, fun k => delta_gap k⟩, ?_⟩
  intro J hJ hsub x hxJ
  have hsq5_gt1 : (1 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have hmem : (1 : ℝ) ∈ J := by
      have hb : Real.sqrt 5 ∈ J := hsub ⟨hsq5_gt1, le_refl _⟩
      exact hJ.1.out hxJ hb ⟨hle, le_of_lt hsq5_gt1⟩
    exact Set.disjoint_left.mp (hJ.2 0) hmem delta_one_mem_spectrum
  · by_contra hgt
    push Not at hgt
    let eps := min (x - Real.sqrt 5) (Real.sqrt 5 - 1)
    have heps : 0 < eps := lt_min (by linarith) (by linarith)
    obtain ⟨k, hk⟩ := exists_nat_gt (4 / eps ^ 2)
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, Nat.cast_zero] at hk
      have : 0 < 4 / eps ^ 2 := by positivity
      linarith
    have hnorm : 0 < ∑ u : Fin (4 * k + 10), (deltaBulkVec k u) ^ 2 := by
      have hge := deltaBulkVec_norm_sq_ge k
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      linarith
    have hres : ∑ u : Fin (4 * k + 10),
        (((delta k).adjMatrix ℝ).mulVec (deltaBulkVec k) u - Real.sqrt 5 * deltaBulkVec k u) ^ 2 ≤
        (4 / (k : ℝ)) * ∑ u : Fin (4 * k + 10), (deltaBulkVec k u) ^ 2 := by
      have h1 := deltaBulkVec_residual_sq k hk1
      have h2 := deltaBulkVec_norm_sq_ge k
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hmul : (4 : ℝ) = (4 / (k : ℝ)) * (k : ℝ) := by field_simp
      calc _ ≤ (4 : ℝ) := h1
        _ = (4 / (k : ℝ)) * (k : ℝ) := hmul
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    obtain ⟨mu, hmu_spec, hmu_dist⟩ :=
      exists_spectrum_sq_le ((delta k).isSymm_adjMatrix (α := ℝ)) (Real.sqrt 5) (4 / (k : ℝ))
        (deltaBulkVec k) hnorm hres
    have hdist_lt : (mu - Real.sqrt 5) ^ 2 < eps ^ 2 := by
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have h4 : 4 / (k : ℝ) < eps ^ 2 := (div_lt_iff₀ hkpos).mpr (by
        have := (div_lt_iff₀ (sq_pos_of_pos heps)).mp hk
        linarith)
      linarith
    have habs : |mu - Real.sqrt 5| < eps := by
      have h := sq_lt_sq.mp hdist_lt
      rwa [abs_of_pos heps] at h
    have hlo : 1 < mu := by
      have h1 : Real.sqrt 5 - eps < mu := by linarith [(abs_lt.mp habs).1]
      have h2 : eps ≤ Real.sqrt 5 - 1 := min_le_right _ _
      linarith
    have hhi : mu < x := by
      have h1 : mu < Real.sqrt 5 + eps := by linarith [(abs_lt.mp habs).2]
      have h2 : eps ≤ x - Real.sqrt 5 := min_le_left _ _
      linarith
    have hmu_gt : Real.sqrt 5 < mu := by
      by_contra hmu_le
      push Not at hmu_le
      exact Set.disjoint_left.mp (delta_gap k) ⟨hlo, hmu_le⟩ hmu_spec
    have hmem : mu ∈ J :=
      hJ.1.out (hsub ⟨hsq5_gt1, le_refl _⟩) hxJ ⟨le_of_lt hmu_gt, le_of_lt hhi⟩
    exact Set.disjoint_left.mp (hJ.2 k) hmem hmu_spec

/-! ### Part 2: Gamma graphs -/

private lemma gamma_adj_iff (k : ℕ) (u v : Fin (5 * k + 11)) :
    (gamma k).Adj u v ↔ u.val ≠ v.val ∧ (gammaRawRel k u.val v.val ∨ gammaRawRel k v.val u.val) := by
  unfold gamma gammaRawRel
  rw [SimpleGraph.fromRel_adj]
  simp only [ne_eq, Fin.ext_iff, Fin.exists_iff, exists_prop]

private lemma revGamma_invol (k : ℕ) (u : Fin (5 * k + 11)) :
    revGamma k (revGamma k u) = u := by
  ext; dsimp [revGamma]; have := u.isLt; omega

private lemma gammaCap_mem {a b : ℕ} :
    shiftedEdge [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4),
      (2, 3), (2, 4), (3, 5), (4, 5)] 0 a b ↔
      (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨ (a = 0 ∧ b = 4) ∨
      (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 1 ∧ b = 4) ∨
      (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 4) ∨ (a = 3 ∧ b = 5) ∨ (a = 4 ∧ b = 5) := by
  simp [shiftedEdge]

private lemma gammaMid_mem {s a b : ℕ} :
    shiftedEdge [(0, 1), (0, 2), (1, 2), (1, 3), (1, 4),
      (2, 3), (2, 4), (3, 4), (3, 5), (4, 5)] s a b ↔
      (a = s ∧ b = s + 1) ∨ (a = s ∧ b = s + 2) ∨ (a = s + 1 ∧ b = s + 2) ∨
      (a = s + 1 ∧ b = s + 3) ∨ (a = s + 1 ∧ b = s + 4) ∨ (a = s + 2 ∧ b = s + 3) ∨
      (a = s + 2 ∧ b = s + 4) ∨ (a = s + 3 ∧ b = s + 4) ∨ (a = s + 3 ∧ b = s + 5) ∨
      (a = s + 4 ∧ b = s + 5) := by
  simp [shiftedEdge]

private lemma gammaRawRel_rev {k a b : ℕ} (ha : a < 5 * k + 11) (hb : b < 5 * k + 11)
    (h : gammaRawRel k a b) :
    gammaRawRel k (5 * k + 10 - a) (5 * k + 10 - b) ∨
      gammaRawRel k (5 * k + 10 - b) (5 * k + 10 - a) := by
  rcases h with h | h | ⟨i, hi, h⟩
  · left; right; left
    rwa [show 5 * k + 10 - (5 * k + 10 - a) = a by omega,
         show 5 * k + 10 - (5 * k + 10 - b) = b by omega]
  · left; left; exact h
  · right; right; right
    refine ⟨k - 1 - i, by omega, ?_⟩
    rw [gammaMid_mem] at h ⊢
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right; right; right; right; right; right; right; right; right; omega
    · right; right; right; right; right; right; right; right; left; omega
    · right; right; right; right; right; right; right; left; omega
    · right; right; right; right; right; right; left; omega
    · right; right; right; right; left; omega
    · right; right; right; right; right; left; omega
    · right; right; right; left; omega
    · right; right; left; omega
    · right; left; omega
    · left; omega

private lemma gamma_adj_rev (k : ℕ) (u v : Fin (5 * k + 11)) :
    (gamma k).Adj (revGamma k u) (revGamma k v) ↔ (gamma k).Adj u v := by
  have hdir : ∀ a b : Fin (5 * k + 11), (gamma k).Adj a b →
      (gamma k).Adj (revGamma k a) (revGamma k b) := by
    intro a b hab
    rw [gamma_adj_iff] at hab ⊢
    have ha := a.isLt; have hb := b.isLt
    refine ⟨by dsimp [revGamma]; omega, ?_⟩
    rcases hab.2 with h | h
    · exact gammaRawRel_rev ha hb h
    · exact (gammaRawRel_rev hb ha h).symm
  constructor
  · intro h
    simpa only [revGamma_invol] using hdir (revGamma k u) (revGamma k v) h
  · exact hdir u v

private lemma gamma_mulVec_rev (k : ℕ) [DecidableRel (gamma k).Adj]
    (f : Fin (5 * k + 11) → ℝ) (u : Fin (5 * k + 11)) :
    ((gamma k).adjMatrix ℝ).mulVec (fun w => f (revGamma k w)) u =
      ((gamma k).adjMatrix ℝ).mulVec f (revGamma k u) := by
  rw [mulVec_adj_eq_sum, mulVec_adj_eq_sum]
  let e : Fin (5 * k + 11) ≃ Fin (5 * k + 11) :=
    { toFun := revGamma k
      invFun := revGamma k
      left_inv := revGamma_invol k
      right_inv := revGamma_invol k }
  rw [← Equiv.sum_comp e]
  congr 1; ext v
  have hadj : (gamma k).Adj u (revGamma k v) ↔ (gamma k).Adj (revGamma k u) v := by
    have h := gamma_adj_rev k u (revGamma k v)
    rw [revGamma_invol] at h
    exact h.symm
  simp only [e, Equiv.coe_fn_mk, revGamma_invol, hadj]

private lemma gammaCap_bounds {a b : ℕ}
    (h : shiftedEdge [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4),
      (2, 3), (2, 4), (3, 5), (4, 5)] 0 a b) :
    a ≤ 4 ∧ b ≤ 5 ∧ (a ≤ 2 → b ≤ 4) := by
  rw [gammaCap_mem] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private lemma gammaMid_bounds {s a b : ℕ}
    (h : shiftedEdge [(0, 1), (0, 2), (1, 2), (1, 3), (1, 4),
      (2, 3), (2, 4), (3, 4), (3, 5), (4, 5)] s a b) :
    s ≤ a ∧ a ≤ s + 4 ∧ s + 1 ≤ b ∧ b ≤ s + 5 := by
  rw [gammaMid_mem] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private lemma gammaRawRel_of_le4_left {k a b : ℕ} (ha : a ≤ 4) (h : gammaRawRel k a b) :
    shiftedEdge [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4),
      (2, 3), (2, 4), (3, 5), (4, 5)] 0 a b := by
  rcases h with h | h | ⟨i, _, h⟩
  · exact h
  · have := gammaCap_bounds h; omega
  · have := gammaMid_bounds h; omega

private lemma gammaRawRel_of_le4_right {k a b : ℕ} (hb : b ≤ 4) (h : gammaRawRel k a b) :
    shiftedEdge [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4),
      (2, 3), (2, 4), (3, 5), (4, 5)] 0 a b := by
  rcases h with h | h | ⟨i, _, h⟩
  · exact h
  · have := gammaCap_bounds h; omega
  · have := gammaMid_bounds h; omega

private lemma gammaRawRel_of_mid_left {k i a b : ℕ} (hi : i < k)
    (ha1 : 6 + 5 * i ≤ a) (ha2 : a ≤ 9 + 5 * i) (h : gammaRawRel k a b) :
    shiftedEdge [(0, 1), (0, 2), (1, 2), (1, 3), (1, 4),
      (2, 3), (2, 4), (3, 4), (3, 5), (4, 5)] (5 + 5 * i) a b := by
  rcases h with h | h | ⟨j, _, h⟩
  · have := gammaCap_bounds h; omega
  · have := gammaCap_bounds h; omega
  · have := gammaMid_bounds h
    have hji : j = i := by omega
    subst hji; exact h

private lemma gammaRawRel_of_mid_right {k i a b : ℕ} (hi : i < k)
    (hb1 : 6 + 5 * i ≤ b) (hb2 : b ≤ 9 + 5 * i) (h : gammaRawRel k a b) :
    shiftedEdge [(0, 1), (0, 2), (1, 2), (1, 3), (1, 4),
      (2, 3), (2, 4), (3, 4), (3, 5), (4, 5)] (5 + 5 * i) a b := by
  rcases h with h | h | ⟨j, _, h⟩
  · have := gammaCap_bounds h; omega
  · have := gammaCap_bounds h; omega
  · have := gammaMid_bounds h
    have hji : j = i := by omega
    subst hji; exact h

private lemma gamma_adj_ge_5k6 {k : ℕ} {u v : Fin (5 * k + 11)}
    (hu : 5 * k + 6 ≤ u.val) (hadj : (gamma k).Adj u v) : 5 * k + 5 ≤ v.val := by
  rw [gamma_adj_iff] at hadj
  have hult := u.isLt; have hvlt := v.isLt
  rcases hadj.2 with (h | h | ⟨i, hi, h⟩) | (h | h | ⟨i, hi, h⟩)
  · have := gammaCap_bounds h; omega
  · have := gammaCap_bounds h; omega
  · have := gammaMid_bounds h; omega
  · have := gammaCap_bounds h; omega
  · have := gammaCap_bounds h; omega
  · have := gammaMid_bounds h; omega

private lemma gamma_adj_ge_5k8 {k : ℕ} {u v : Fin (5 * k + 11)}
    (hu : 5 * k + 8 ≤ u.val) (hadj : (gamma k).Adj u v) : 5 * k + 6 ≤ v.val := by
  rw [gamma_adj_iff] at hadj
  have hult := u.isLt; have hvlt := v.isLt
  rcases hadj.2 with (h | h | ⟨i, hi, h⟩) | (h | h | ⟨i, hi, h⟩)
  · have := gammaCap_bounds h; omega
  · have := gammaCap_bounds h; omega
  · have := gammaMid_bounds h; omega
  · have := gammaCap_bounds h; omega
  · have := gammaCap_bounds h; omega
  · have := gammaMid_bounds h; omega

private lemma gamma_mulVec_0 (k : ℕ) [DecidableRel (gamma k).Adj] (f : Fin (5 * k + 11) → ℝ) :
    ((gamma k).adjMatrix ℝ).mulVec f ⟨0, by omega⟩ =
      f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ + f ⟨4, by omega⟩ := by
  apply mulVec_adj_of_four _ _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  intro v; rw [gamma_adj_iff]
  simp only [Fin.ext_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · have hc := gammaRawRel_of_le4_left (by omega) h
      rw [gammaCap_mem] at hc
      rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
        ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · have hc := gammaRawRel_of_le4_right (by omega) h
      rw [gammaCap_mem] at hc
      rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
        ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rintro (h | h | h | h)
    · exact ⟨by omega, Or.inl (Or.inl (gammaCap_mem.mpr (by left; omega)))⟩
    · exact ⟨by omega, Or.inl (Or.inl (gammaCap_mem.mpr (by right; left; omega)))⟩
    · exact ⟨by omega, Or.inl (Or.inl (gammaCap_mem.mpr (by (iterate 2 right); left; omega)))⟩
    · exact ⟨by omega, Or.inl (Or.inl (gammaCap_mem.mpr (by (iterate 3 right); left; omega)))⟩

private lemma gamma_mulVec_1 (k : ℕ) [DecidableRel (gamma k).Adj] (f : Fin (5 * k + 11) → ℝ) :
    ((gamma k).adjMatrix ℝ).mulVec f ⟨1, by omega⟩ =
      f ⟨0, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ + f ⟨4, by omega⟩ := by
  apply mulVec_adj_of_four _ _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  intro v; rw [gamma_adj_iff]
  simp only [Fin.ext_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · have hc := gammaRawRel_of_le4_left (by omega) h
      rw [gammaCap_mem] at hc
      rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
        ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · have hc := gammaRawRel_of_le4_right (by omega) h
      rw [gammaCap_mem] at hc
      rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
        ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rintro (h | h | h | h)
    · exact ⟨by omega, Or.inr (Or.inl (gammaCap_mem.mpr (by left; omega)))⟩
    · exact ⟨by omega, Or.inl (Or.inl (gammaCap_mem.mpr (by (iterate 4 right); left; omega)))⟩
    · exact ⟨by omega, Or.inl (Or.inl (gammaCap_mem.mpr (by (iterate 5 right); left; omega)))⟩
    · exact ⟨by omega, Or.inl (Or.inl (gammaCap_mem.mpr (by (iterate 6 right); left; omega)))⟩

private lemma gamma_mulVec_2 (k : ℕ) [DecidableRel (gamma k).Adj] (f : Fin (5 * k + 11) → ℝ) :
    ((gamma k).adjMatrix ℝ).mulVec f ⟨2, by omega⟩ =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨3, by omega⟩ + f ⟨4, by omega⟩ := by
  apply mulVec_adj_of_four _ _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  intro v; rw [gamma_adj_iff]
  simp only [Fin.ext_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · have hc := gammaRawRel_of_le4_left (by omega) h
      rw [gammaCap_mem] at hc
      rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
        ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · have hc := gammaRawRel_of_le4_right (by omega) h
      rw [gammaCap_mem] at hc
      rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
        ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rintro (h | h | h | h)
    · exact ⟨by omega, Or.inr (Or.inl (gammaCap_mem.mpr (by right; left; omega)))⟩
    · exact ⟨by omega, Or.inr (Or.inl (gammaCap_mem.mpr (by (iterate 4 right); left; omega)))⟩
    · exact ⟨by omega, Or.inl (Or.inl (gammaCap_mem.mpr (by (iterate 7 right); left; omega)))⟩
    · exact ⟨by omega, Or.inl (Or.inl (gammaCap_mem.mpr (by (iterate 8 right); left; omega)))⟩

private lemma gamma_mulVec_3 (k : ℕ) [DecidableRel (gamma k).Adj] (f : Fin (5 * k + 11) → ℝ) :
    ((gamma k).adjMatrix ℝ).mulVec f ⟨3, by omega⟩ =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨5, by omega⟩ := by
  apply mulVec_adj_of_four _ _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  intro v; rw [gamma_adj_iff]
  simp only [Fin.ext_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · have hc := gammaRawRel_of_le4_left (by omega) h
      rw [gammaCap_mem] at hc
      rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
        ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · have hc := gammaRawRel_of_le4_right (by omega) h
      rw [gammaCap_mem] at hc
      rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
        ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rintro (h | h | h | h)
    · exact ⟨by omega, Or.inr (Or.inl (gammaCap_mem.mpr (by (iterate 2 right); left; omega)))⟩
    · exact ⟨by omega, Or.inr (Or.inl (gammaCap_mem.mpr (by (iterate 5 right); left; omega)))⟩
    · exact ⟨by omega, Or.inr (Or.inl (gammaCap_mem.mpr (by (iterate 7 right); left; omega)))⟩
    · exact ⟨by omega, Or.inl (Or.inl (gammaCap_mem.mpr (by (iterate 9 right); left; omega)))⟩

private lemma gamma_mulVec_4 (k : ℕ) [DecidableRel (gamma k).Adj] (f : Fin (5 * k + 11) → ℝ) :
    ((gamma k).adjMatrix ℝ).mulVec f ⟨4, by omega⟩ =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨5, by omega⟩ := by
  apply mulVec_adj_of_four _ _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  intro v; rw [gamma_adj_iff]
  simp only [Fin.ext_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · have hc := gammaRawRel_of_le4_left (by omega) h
      rw [gammaCap_mem] at hc
      rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
        ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · have hc := gammaRawRel_of_le4_right (by omega) h
      rw [gammaCap_mem] at hc
      rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
        ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rintro (h | h | h | h)
    · exact ⟨by omega, Or.inr (Or.inl (gammaCap_mem.mpr (by (iterate 3 right); left; omega)))⟩
    · exact ⟨by omega, Or.inr (Or.inl (gammaCap_mem.mpr (by (iterate 6 right); left; omega)))⟩
    · exact ⟨by omega, Or.inr (Or.inl (gammaCap_mem.mpr (by (iterate 8 right); left; omega)))⟩
    · exact ⟨by omega, Or.inl (Or.inl (gammaCap_mem.mpr (by (iterate 10 right); omega)))⟩

private lemma gamma_mulVec_term (k i : ℕ) (hi : i ≤ k) [DecidableRel (gamma k).Adj]
    (f : Fin (5 * k + 11) → ℝ) :
    ((gamma k).adjMatrix ℝ).mulVec f ⟨5 + 5 * i, by omega⟩ =
      f ⟨3 + 5 * i, by omega⟩ + f ⟨4 + 5 * i, by omega⟩ +
        f ⟨6 + 5 * i, by omega⟩ + f ⟨7 + 5 * i, by omega⟩ := by
  apply mulVec_adj_of_four _ _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  intro v; rw [gamma_adj_iff]
  have hv := v.isLt; simp only [Fin.ext_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases h with h | h | ⟨j, _, h⟩
      · have := gammaCap_bounds h; omega
      · have := gammaCap_bounds h; omega
      · have := gammaMid_bounds h
        have hji : j = i := by omega
        subst hji
        rw [gammaMid_mem] at h
        rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
          ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rcases h with h | h | ⟨j, _, h⟩
      · have := gammaCap_bounds h
        rw [gammaCap_mem] at h
        rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
          ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · have := gammaCap_bounds h
        rw [gammaCap_mem] at h
        rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
          ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · have := gammaMid_bounds h
        rw [gammaMid_mem] at h
        rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
          ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rintro (h | h | h | h)
    · by_cases hi0 : i = 0
      · exact ⟨by omega, Or.inr (Or.inl (gammaCap_mem.mpr (by (iterate 9 right); left; omega)))⟩
      · exact ⟨by omega, Or.inr (Or.inr (Or.inr ⟨i - 1, by omega, gammaMid_mem.mpr (by (iterate 8 right); left; omega)⟩))⟩
    · by_cases hi0 : i = 0
      · exact ⟨by omega, Or.inr (Or.inl (gammaCap_mem.mpr (by (iterate 10 right); omega)))⟩
      · exact ⟨by omega, Or.inr (Or.inr (Or.inr ⟨i - 1, by omega, gammaMid_mem.mpr (by (iterate 9 right); omega)⟩))⟩
    · by_cases hik : i = k
      · exact ⟨by omega, Or.inr (Or.inr (Or.inl (gammaCap_mem.mpr (by (iterate 10 right); omega))))⟩
      · exact ⟨by omega, Or.inl (Or.inr (Or.inr ⟨i, by omega, gammaMid_mem.mpr (by left; omega)⟩))⟩
    · by_cases hik : i = k
      · exact ⟨by omega, Or.inr (Or.inr (Or.inl (gammaCap_mem.mpr (by (iterate 9 right); left; omega))))⟩
      · exact ⟨by omega, Or.inl (Or.inr (Or.inr ⟨i, by omega, gammaMid_mem.mpr (by right; left; omega)⟩))⟩

private lemma gamma_mulVec_mid1 (k i : ℕ) (hi : i < k) [DecidableRel (gamma k).Adj]
    (f : Fin (5 * k + 11) → ℝ) :
    ((gamma k).adjMatrix ℝ).mulVec f ⟨6 + 5 * i, by omega⟩ =
      f ⟨5 + 5 * i, by omega⟩ + f ⟨7 + 5 * i, by omega⟩ +
        f ⟨8 + 5 * i, by omega⟩ + f ⟨9 + 5 * i, by omega⟩ := by
  apply mulVec_adj_of_four _ _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  intro v; rw [gamma_adj_iff]
  simp only [Fin.ext_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · have hm := gammaRawRel_of_mid_left hi (by omega) (by omega) h
      rw [gammaMid_mem] at hm
      rcases hm with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
        ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · have hm := gammaRawRel_of_mid_right hi (by omega) (by omega) h
      rw [gammaMid_mem] at hm
      rcases hm with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
        ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rintro (h | h | h | h)
    · exact ⟨by omega, Or.inr (Or.inr (Or.inr ⟨i, hi, gammaMid_mem.mpr (by left; omega)⟩))⟩
    · exact ⟨by omega, Or.inl (Or.inr (Or.inr ⟨i, hi, gammaMid_mem.mpr (by (iterate 2 right); left; omega)⟩))⟩
    · exact ⟨by omega, Or.inl (Or.inr (Or.inr ⟨i, hi, gammaMid_mem.mpr (by (iterate 3 right); left; omega)⟩))⟩
    · exact ⟨by omega, Or.inl (Or.inr (Or.inr ⟨i, hi, gammaMid_mem.mpr (by (iterate 4 right); left; omega)⟩))⟩

private lemma gamma_mulVec_mid2 (k i : ℕ) (hi : i < k) [DecidableRel (gamma k).Adj]
    (f : Fin (5 * k + 11) → ℝ) :
    ((gamma k).adjMatrix ℝ).mulVec f ⟨7 + 5 * i, by omega⟩ =
      f ⟨5 + 5 * i, by omega⟩ + f ⟨6 + 5 * i, by omega⟩ +
        f ⟨8 + 5 * i, by omega⟩ + f ⟨9 + 5 * i, by omega⟩ := by
  apply mulVec_adj_of_four _ _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  intro v; rw [gamma_adj_iff]
  simp only [Fin.ext_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · have hm := gammaRawRel_of_mid_left hi (by omega) (by omega) h
      rw [gammaMid_mem] at hm
      rcases hm with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
        ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · have hm := gammaRawRel_of_mid_right hi (by omega) (by omega) h
      rw [gammaMid_mem] at hm
      rcases hm with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
        ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rintro (h | h | h | h)
    · exact ⟨by omega, Or.inr (Or.inr (Or.inr ⟨i, hi, gammaMid_mem.mpr (by right; left; omega)⟩))⟩
    · exact ⟨by omega, Or.inr (Or.inr (Or.inr ⟨i, hi, gammaMid_mem.mpr (by (iterate 2 right); left; omega)⟩))⟩
    · exact ⟨by omega, Or.inl (Or.inr (Or.inr ⟨i, hi, gammaMid_mem.mpr (by (iterate 5 right); left; omega)⟩))⟩
    · exact ⟨by omega, Or.inl (Or.inr (Or.inr ⟨i, hi, gammaMid_mem.mpr (by (iterate 6 right); left; omega)⟩))⟩

private lemma gamma_mulVec_mid3 (k i : ℕ) (hi : i < k) [DecidableRel (gamma k).Adj]
    (f : Fin (5 * k + 11) → ℝ) :
    ((gamma k).adjMatrix ℝ).mulVec f ⟨8 + 5 * i, by omega⟩ =
      f ⟨6 + 5 * i, by omega⟩ + f ⟨7 + 5 * i, by omega⟩ +
        f ⟨9 + 5 * i, by omega⟩ + f ⟨10 + 5 * i, by omega⟩ := by
  apply mulVec_adj_of_four _ _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  intro v; rw [gamma_adj_iff]
  simp only [Fin.ext_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · have hm := gammaRawRel_of_mid_left hi (by omega) (by omega) h
      rw [gammaMid_mem] at hm
      rcases hm with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
        ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · have hm := gammaRawRel_of_mid_right hi (by omega) (by omega) h
      rw [gammaMid_mem] at hm
      rcases hm with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
        ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rintro (h | h | h | h)
    · exact ⟨by omega, Or.inr (Or.inr (Or.inr ⟨i, hi, gammaMid_mem.mpr (by (iterate 3 right); left; omega)⟩))⟩
    · exact ⟨by omega, Or.inr (Or.inr (Or.inr ⟨i, hi, gammaMid_mem.mpr (by (iterate 5 right); left; omega)⟩))⟩
    · exact ⟨by omega, Or.inl (Or.inr (Or.inr ⟨i, hi, gammaMid_mem.mpr (by (iterate 7 right); left; omega)⟩))⟩
    · exact ⟨by omega, Or.inl (Or.inr (Or.inr ⟨i, hi, gammaMid_mem.mpr (by (iterate 8 right); left; omega)⟩))⟩

private lemma gamma_mulVec_mid4 (k i : ℕ) (hi : i < k) [DecidableRel (gamma k).Adj]
    (f : Fin (5 * k + 11) → ℝ) :
    ((gamma k).adjMatrix ℝ).mulVec f ⟨9 + 5 * i, by omega⟩ =
      f ⟨6 + 5 * i, by omega⟩ + f ⟨7 + 5 * i, by omega⟩ +
        f ⟨8 + 5 * i, by omega⟩ + f ⟨10 + 5 * i, by omega⟩ := by
  apply mulVec_adj_of_four _ _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  intro v; rw [gamma_adj_iff]
  simp only [Fin.ext_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · have hm := gammaRawRel_of_mid_left hi (by omega) (by omega) h
      rw [gammaMid_mem] at hm
      rcases hm with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
        ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · have hm := gammaRawRel_of_mid_right hi (by omega) (by omega) h
      rw [gammaMid_mem] at hm
      rcases hm with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
        ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rintro (h | h | h | h)
    · exact ⟨by omega, Or.inr (Or.inr (Or.inr ⟨i, hi, gammaMid_mem.mpr (by (iterate 4 right); left; omega)⟩))⟩
    · exact ⟨by omega, Or.inr (Or.inr (Or.inr ⟨i, hi, gammaMid_mem.mpr (by (iterate 6 right); left; omega)⟩))⟩
    · exact ⟨by omega, Or.inr (Or.inr (Or.inr ⟨i, hi, gammaMid_mem.mpr (by (iterate 7 right); left; omega)⟩))⟩
    · exact ⟨by omega, Or.inl (Or.inr (Or.inr ⟨i, hi, gammaMid_mem.mpr (by (iterate 9 right); omega)⟩))⟩

private lemma gamma_left_cap_eqs {k : ℕ} [DecidableRel (gamma k).Adj]
    {lam : ℝ} (hlam : 1 < lam) {f : Fin (5 * k + 11) → ℝ}
    (hf : ((gamma k).adjMatrix ℝ).mulVec f = lam • f) :
    f ⟨0, by omega⟩ = f ⟨1, by omega⟩ ∧
    f ⟨0, by omega⟩ = f ⟨2, by omega⟩ ∧
    f ⟨3, by omega⟩ = f ⟨4, by omega⟩ ∧
    (lam - 2) * f ⟨0, by omega⟩ = 2 * f ⟨3, by omega⟩ ∧
    2 * (lam - 2) * f ⟨5, by omega⟩ = (lam ^ 2 - 2 * lam - 6) * (2 * f ⟨3, by omega⟩) := by
  have h0 := congrFun hf ⟨0, by omega⟩
  have h1 := congrFun hf ⟨1, by omega⟩
  have h2 := congrFun hf ⟨2, by omega⟩
  have h3 := congrFun hf ⟨3, by omega⟩
  have h4 := congrFun hf ⟨4, by omega⟩
  simp only [Pi.smul_apply, smul_eq_mul] at h0 h1 h2 h3 h4
  rw [gamma_mulVec_0] at h0
  rw [gamma_mulVec_1] at h1
  rw [gamma_mulVec_2] at h2
  rw [gamma_mulVec_3] at h3
  rw [gamma_mulVec_4] at h4
  have h01 : f ⟨0, by omega⟩ = f ⟨1, by omega⟩ := by nlinarith only [hlam, h0, h1]
  have h02 : f ⟨0, by omega⟩ = f ⟨2, by omega⟩ := by nlinarith only [hlam, h0, h2]
  have h34 : f ⟨3, by omega⟩ = f ⟨4, by omega⟩ := by nlinarith only [hlam, h3, h4]
  have hu0 : (lam - 2) * f ⟨0, by omega⟩ = 2 * f ⟨3, by omega⟩ := by linarith only [h0, h01, h02, h34]
  have hx0 : 2 * (lam - 2) * f ⟨5, by omega⟩ = (lam ^ 2 - 2 * lam - 6) * (2 * f ⟨3, by omega⟩) := by
    linear_combination 2 * (lam - 2) * h3 - 6 * hu0 + 2 * (lam - 2) * h01 + 2 * (lam - 2) * h02
  exact ⟨h01, h02, h34, hu0, hx0⟩

private lemma gamma_mid_step {k i : ℕ} (hi : i < k) [DecidableRel (gamma k).Adj]
    {lam : ℝ} (hlam : 1 < lam) {f : Fin (5 * k + 11) → ℝ}
    (hf : ((gamma k).adjMatrix ℝ).mulVec f = lam • f)
    (hprev : f ⟨3 + 5 * i, by omega⟩ = f ⟨4 + 5 * i, by omega⟩) :
    f ⟨6 + 5 * i, by omega⟩ = f ⟨7 + 5 * i, by omega⟩ ∧
    f ⟨8 + 5 * i, by omega⟩ = f ⟨9 + 5 * i, by omega⟩ ∧
    4 * f ⟨10 + 5 * i, by omega⟩ =
      (lam ^ 3 - 2 * lam ^ 2 - 5 * lam + 2) * f ⟨5 + 5 * i, by omega⟩ +
        (4 - (lam - 1) ^ 2) * (2 * f ⟨3 + 5 * i, by omega⟩) ∧
    2 * (2 * f ⟨8 + 5 * i, by omega⟩) =
      (lam ^ 2 - lam - 2) * f ⟨5 + 5 * i, by omega⟩ -
        (lam - 1) * (2 * f ⟨3 + 5 * i, by omega⟩) := by
  have ht := congrFun hf ⟨5 + 5 * i, by omega⟩
  have h1 := congrFun hf ⟨6 + 5 * i, by omega⟩
  have h2 := congrFun hf ⟨7 + 5 * i, by omega⟩
  have h3 := congrFun hf ⟨8 + 5 * i, by omega⟩
  have h4 := congrFun hf ⟨9 + 5 * i, by omega⟩
  simp only [Pi.smul_apply, smul_eq_mul] at ht h1 h2 h3 h4
  rw [gamma_mulVec_term k i (by omega)] at ht
  rw [gamma_mulVec_mid1 k i hi] at h1
  rw [gamma_mulVec_mid2 k i hi] at h2
  rw [gamma_mulVec_mid3 k i hi] at h3
  rw [gamma_mulVec_mid4 k i hi] at h4
  have ha : f ⟨6 + 5 * i, by omega⟩ = f ⟨7 + 5 * i, by omega⟩ := by nlinarith
  have hb : f ⟨8 + 5 * i, by omega⟩ = f ⟨9 + 5 * i, by omega⟩ := by nlinarith
  have hy1 : 2 * (2 * f ⟨8 + 5 * i, by omega⟩) =
      (lam ^ 2 - lam - 2) * f ⟨5 + 5 * i, by omega⟩ -
        (lam - 1) * (2 * f ⟨3 + 5 * i, by omega⟩) := by nlinarith
  have hx1 : 4 * f ⟨10 + 5 * i, by omega⟩ =
      (lam ^ 3 - 2 * lam ^ 2 - 5 * lam + 2) * f ⟨5 + 5 * i, by omega⟩ +
        (4 - (lam - 1) ^ 2) * (2 * f ⟨3 + 5 * i, by omega⟩) := by nlinarith
  exact ⟨ha, hb, hx1, hy1⟩

private lemma gamma_cone_step {lam x y x1 y1 : ℝ}
    (h1 : 1 < lam) (hquad : 0 ≤ lam ^ 2 + lam - 4) (h3 : lam ≤ 3)
    (hx : 0 < x) (hw : 0 < lam * x - 2 * y)
    (hx1 : 4 * x1 = (-lam ^ 3 + 2 * lam ^ 2 + 5 * lam - 2) * x + (lam ^ 2 - 2 * lam - 3) * y)
    (hy1 : 2 * y1 = (-lam ^ 2 + lam + 2) * x + (lam - 1) * y) :
    0 < x1 ∧ 0 < lam * x1 - 2 * y1 := by
  have hcA : 8 ≤ 8 + (3 - lam) * (lam ^ 2 + lam - 4) := by nlinarith
  have hcB : 0 ≤ (3 - lam) * (lam + 1) := by nlinarith
  have hcC : 0 ≤ (lam ^ 2 + lam - 4) * (4 - lam) * (lam + 1) := by nlinarith
  have heq1 : 8 * x1 =
      (8 + (3 - lam) * (lam ^ 2 + lam - 4)) * x + (3 - lam) * (lam + 1) * (lam * x - 2 * y) := by
    linarith
  have heq2 : 8 * (lam * x1 - 2 * y1) =
      (lam ^ 2 + lam - 4) * (4 - lam) * (lam + 1) * x +
        (8 + (3 - lam) * (lam ^ 2 + lam - 4)) * (lam * x - 2 * y) := by
    nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

private lemma gammaLo_sq : gammaLo ^ 2 + gammaLo - 4 = 0 := by
  unfold gammaLo
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma gammaLo_bounds : (3 : ℝ) / 2 < gammaLo ∧ gammaLo < 2 := by
  unfold gammaLo
  have hlo : (4 : ℝ) < Real.sqrt 17 := by
    rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 17 < 5 := by
    rw [show (5 : ℝ) = Real.sqrt 25 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

private lemma gamma_gap (k : ℕ) [DecidableRel (gamma k).Adj] :
    Disjoint (Set.Icc gammaLo 3) (spectrum ℝ ((gamma k).adjMatrix ℝ)) := by
  rw [Set.disjoint_left]
  intro lam hlam hspec
  rcases hlam with ⟨hge, hle3⟩
  have hgb := gammaLo_bounds
  have h1 : 1 < lam := by linarith
  have hquad : 0 ≤ lam ^ 2 + lam - 4 := by
    have hsq := gammaLo_sq
    nlinarith
  rw [mem_spectrum_iff_exists_eigenvector] at hspec
  obtain ⟨f, hfnz, hf⟩ := hspec
  have hcapL := gamma_left_cap_eqs h1 hf
  have hrev_eig : ((gamma k).adjMatrix ℝ).mulVec (fun w => f (revGamma k w)) =
      lam • (fun w => f (revGamma k w)) := by
    ext u; rw [gamma_mulVec_rev, congrFun hf (revGamma k u)]; rfl
  have hcapR := gamma_left_cap_eqs h1 hrev_eig
  have hx5_ne : f ⟨5, by omega⟩ ≠ 0 := by
    intro hx5
    have h3 : f ⟨3, by omega⟩ = 0 := by
      have := hcapL.2.2.2.2
      rw [hx5, mul_zero] at this
      have hneg : lam ^ 2 - 2 * lam - 6 < 0 := by nlinarith only [h1, hle3]
      nlinarith only [this, hneg]
    have h4 : f ⟨4, by omega⟩ = 0 := by linarith only [hcapL.2.2.1, h3]
    have h0 : f ⟨0, by omega⟩ = 0 := by
      by_cases h2 : lam = 2
      · have he3 := congrFun hf ⟨3, by omega⟩
        simp only [Pi.smul_apply, smul_eq_mul] at he3
        rw [gamma_mulVec_3, h3, hx5, ← hcapL.1, ← hcapL.2.1] at he3
        linarith only [he3]
      · have := hcapL.2.2.2.1
        rw [h3, mul_zero] at this
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h2)
    have h1v : f ⟨1, by omega⟩ = 0 := by linarith only [hcapL.1, h0]
    have h2v : f ⟨2, by omega⟩ = 0 := by linarith only [hcapL.2.1, h0]
    have hchain : ∀ i (hi : i ≤ k),
        f ⟨3 + 5 * i, by omega⟩ = 0 ∧ f ⟨4 + 5 * i, by omega⟩ = 0 ∧ f ⟨5 + 5 * i, by omega⟩ = 0 := by
      intro i
      induction i with
      | zero => intro _; exact ⟨h3, h4, hx5⟩
      | succ i ih =>
        intro hik
        have hp := ih (by omega)
        have hst := gamma_mid_step (show i < k by omega) h1 hf (by linarith only [hp.1, hp.2.1])
        have h8 : f ⟨8 + 5 * i, by omega⟩ = 0 := by
          have := hst.2.2.2; rw [hp.1, hp.2.2] at this; linarith only [this]
        have h9 : f ⟨9 + 5 * i, by omega⟩ = 0 := by linarith only [hst.2.1, h8]
        have h10 : f ⟨10 + 5 * i, by omega⟩ = 0 := by
          have := hst.2.2.1; rw [hp.1, hp.2.2] at this; linarith only [this]
        have he8 : (⟨3 + 5 * (i + 1), by omega⟩ : Fin (5 * k + 11)) = ⟨8 + 5 * i, by omega⟩ := by
          ext; dsimp; omega
        have he9 : (⟨4 + 5 * (i + 1), by omega⟩ : Fin (5 * k + 11)) = ⟨9 + 5 * i, by omega⟩ := by
          ext; dsimp; omega
        have he10 : (⟨5 + 5 * (i + 1), by omega⟩ : Fin (5 * k + 11)) = ⟨10 + 5 * i, by omega⟩ := by
          ext; dsimp; omega
        rw [he8, he9, he10]
        exact ⟨h8, h9, h10⟩
    have hfk := hchain k (le_refl k)
    have hr5 : revGamma k ⟨5, by omega⟩ = ⟨5 + 5 * k, by omega⟩ := by ext; dsimp [revGamma]; omega
    have hR5 : f (revGamma k ⟨5, by omega⟩) = 0 := by rw [hr5]; exact hfk.2.2
    have hR3 : f (revGamma k ⟨3, by omega⟩) = 0 := by
      have := hcapR.2.2.2.2
      rw [hR5, mul_zero] at this
      have hneg : lam ^ 2 - 2 * lam - 6 < 0 := by nlinarith only [h1, hle3]
      nlinarith only [this, hneg]
    have hR4 : f (revGamma k ⟨4, by omega⟩) = 0 := by linarith only [hcapR.2.2.1, hR3]
    have hR0 : f (revGamma k ⟨0, by omega⟩) = 0 := by
      by_cases h2 : lam = 2
      · have he3 := congrFun hrev_eig ⟨3, by omega⟩
        simp only [Pi.smul_apply, smul_eq_mul] at he3
        rw [gamma_mulVec_3, hR3, hR5, ← hcapR.1, ← hcapR.2.1] at he3
        linarith only [he3]
      · have := hcapR.2.2.2.1
        rw [hR3, mul_zero] at this
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h2)
    have hR1 : f (revGamma k ⟨1, by omega⟩) = 0 := by linarith only [hcapR.1, hR0]
    have hR2 : f (revGamma k ⟨2, by omega⟩) = 0 := by linarith only [hcapR.2.1, hR0]
    apply hfnz
    ext u
    have hu := u.isLt
    by_cases hlt5 : u.val < 5
    · have : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 := by omega
      rcases this with h | h | h | h | h
      · rw [show u = ⟨0, by omega⟩ from Fin.ext h]; exact h0
      · rw [show u = ⟨1, by omega⟩ from Fin.ext h]; exact h1v
      · rw [show u = ⟨2, by omega⟩ from Fin.ext h]; exact h2v
      · rw [show u = ⟨3, by omega⟩ from Fin.ext h]; exact h3
      · rw [show u = ⟨4, by omega⟩ from Fin.ext h]; exact h4
    · by_cases hltmid : u.val < 5 * k + 5
      · let i := (u.val - 5) / 5
        have hi : i < k := by omega
        have hrem : u.val = 5 + 5 * i ∨ u.val = 6 + 5 * i ∨ u.val = 7 + 5 * i ∨
            u.val = 8 + 5 * i ∨ u.val = 9 + 5 * i := by omega
        have hp := hchain i (by omega)
        have hp1 := hchain (i + 1) (by omega)
        have hst := gamma_mid_step hi h1 hf (by linarith [hp.1, hp.2.1])
        have ht := congrFun hf ⟨5 + 5 * i, by omega⟩
        simp only [Pi.smul_apply, smul_eq_mul] at ht
        rw [gamma_mulVec_term k i (by omega), hp.1, hp.2.1, hp.2.2, hst.1] at ht
        have ha7 : f ⟨7 + 5 * i, by omega⟩ = 0 := by linarith
        have ha6 : f ⟨6 + 5 * i, by omega⟩ = 0 := by linarith [hst.1]
        rcases hrem with h | h | h | h | h
        · rw [show u = ⟨5 + 5 * i, by omega⟩ from Fin.ext h]; exact hp.2.2
        · rw [show u = ⟨6 + 5 * i, by omega⟩ from Fin.ext h]; exact ha6
        · rw [show u = ⟨7 + 5 * i, by omega⟩ from Fin.ext h]; exact ha7
        · rw [show u = ⟨3 + 5 * (i + 1), by omega⟩ from Fin.ext (by dsimp; omega)]; exact hp1.1
        · rw [show u = ⟨4 + 5 * (i + 1), by omega⟩ from Fin.ext (by dsimp; omega)]; exact hp1.2.1
      · have : u.val = 5 * k + 5 ∨ u.val = 5 * k + 6 ∨ u.val = 5 * k + 7 ∨
            u.val = 5 * k + 8 ∨ u.val = 5 * k + 9 ∨ u.val = 5 * k + 10 := by omega
        rcases this with h | h | h | h | h | h
        · rw [show u = ⟨5 + 5 * k, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hfk.2.2
        · rw [show u = revGamma k ⟨4, by omega⟩ from Fin.ext (by dsimp [revGamma]; omega)]; exact hR4
        · rw [show u = revGamma k ⟨3, by omega⟩ from Fin.ext (by dsimp [revGamma]; omega)]; exact hR3
        · rw [show u = revGamma k ⟨2, by omega⟩ from Fin.ext (by dsimp [revGamma]; omega)]; exact hR2
        · rw [show u = revGamma k ⟨1, by omega⟩ from Fin.ext (by change u.val = 5 * k + 10 - 1; omega)]; exact hR1
        · rw [show u = revGamma k ⟨0, by omega⟩ from Fin.ext (by change u.val = 5 * k + 10 - 0; omega)]; exact hR0
  let g : Fin (5 * k + 11) → ℝ := if 0 < f ⟨5, by omega⟩ then f else -f
  have hg : ((gamma k).adjMatrix ℝ).mulVec g = lam • g := by
    dsimp [g]; split_ifs
    · exact hf
    · rw [Matrix.mulVec_neg, hf, smul_neg]
  have hg5 : 0 < g ⟨5, by omega⟩ := by
    dsimp [g]; split_ifs with hpos
    · exact hpos
    · simp only [Pi.neg_apply]; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hx5_ne)
  have hgL := gamma_left_cap_eqs h1 hg
  have hg_rev : ((gamma k).adjMatrix ℝ).mulVec (fun w => g (revGamma k w)) =
      lam • (fun w => g (revGamma k w)) := by
    ext u; rw [gamma_mulVec_rev, congrFun hg (revGamma k u)]; rfl
  have hgR := gamma_left_cap_eqs h1 hg_rev
  have hcone : ∀ i (hi : i ≤ k),
      g ⟨3 + 5 * i, by omega⟩ = g ⟨4 + 5 * i, by omega⟩ ∧
      0 < altSign i * g ⟨5 + 5 * i, by omega⟩ ∧
      0 < lam * (altSign i * g ⟨5 + 5 * i, by omega⟩) -
        2 * (altSign i * (2 * g ⟨3 + 5 * i, by omega⟩)) := by
    intro i
    induction i with
    | zero =>
      intro _
      have hs0 : altSign 0 = 1 := by simp [altSign]
      rw [hs0]
      refine ⟨hgL.2.2.1, by simpa using hg5, ?_⟩
      have hcap := hgL.2.2.2.2
      have hmul : (6 + 2 * lam - lam ^ 2) * (lam * g ⟨5, by omega⟩ - 4 * g ⟨3, by omega⟩) =
          (lam * (6 + 2 * lam - lam ^ 2) + 4 * (lam - 2)) * g ⟨5, by omega⟩ := by
        linear_combination -2 * hcap
      have h32 : (3 : ℝ) / 2 < lam := by linarith only [hgb.1, hge]
      have h3l : 0 ≤ (3 - lam) * (lam + 1) := by nlinarith only [h1, hle3]
      have hpos1 : 0 < 6 + 2 * lam - lam ^ 2 := by nlinarith only [h3l]
      have hpos2 : 0 < lam * (6 + 2 * lam - lam ^ 2) + 4 * (lam - 2) := by
        have : lam * (6 + 2 * lam - lam ^ 2) + 4 * (lam - 2) =
            lam * ((3 - lam) * (lam + 1)) + 7 * lam - 8 := by ring
        nlinarith only [this, h32, h3l]
      have hprod : 0 < (6 + 2 * lam - lam ^ 2) * (lam * g ⟨5, by omega⟩ - 4 * g ⟨3, by omega⟩) := by
        rw [hmul]; exact mul_pos hpos2 hg5
      nlinarith only [hpos1, hprod]
    | succ i ih =>
      intro hik
      have hp := ih (by omega)
      have hst := gamma_mid_step (show i < k by omega) h1 hg hp.1
      have hs : altSign (i + 1) = -altSign i := altSign_succ i
      have hx1 : 4 * (altSign (i + 1) * g ⟨10 + 5 * i, by omega⟩) =
          (-lam ^ 3 + 2 * lam ^ 2 + 5 * lam - 2) * (altSign i * g ⟨5 + 5 * i, by omega⟩) +
            (lam ^ 2 - 2 * lam - 3) * (altSign i * (2 * g ⟨3 + 5 * i, by omega⟩)) := by
        rw [hs]
        have := congrArg (fun t => -altSign i * t) hst.2.2.1
        linarith
      have hy1 : 2 * (altSign (i + 1) * (2 * g ⟨8 + 5 * i, by omega⟩)) =
          (-lam ^ 2 + lam + 2) * (altSign i * g ⟨5 + 5 * i, by omega⟩) +
            (lam - 1) * (altSign i * (2 * g ⟨3 + 5 * i, by omega⟩)) := by
        rw [hs]
        have := congrArg (fun t => -altSign i * t) hst.2.2.2
        linarith
      have hres := gamma_cone_step h1 hquad hle3 hp.2.1 hp.2.2 hx1 hy1
      have he8 : (⟨3 + 5 * (i + 1), by omega⟩ : Fin (5 * k + 11)) = ⟨8 + 5 * i, by omega⟩ := by
        ext; dsimp; omega
      have he9 : (⟨4 + 5 * (i + 1), by omega⟩ : Fin (5 * k + 11)) = ⟨9 + 5 * i, by omega⟩ := by
        ext; dsimp; omega
      have he10 : (⟨5 + 5 * (i + 1), by omega⟩ : Fin (5 * k + 11)) = ⟨10 + 5 * i, by omega⟩ := by
        ext; dsimp; omega
      rw [he8, he9, he10]
      exact ⟨hst.2.1, hres.1, hres.2⟩
  have hck := hcone k (le_refl k)
  have hr3 : revGamma k ⟨3, by omega⟩ = ⟨7 + 5 * k, by omega⟩ := by ext; dsimp [revGamma]; omega
  have hr4 : revGamma k ⟨4, by omega⟩ = ⟨6 + 5 * k, by omega⟩ := by ext; dsimp [revGamma]; omega
  have hr5 : revGamma k ⟨5, by omega⟩ = ⟨5 + 5 * k, by omega⟩ := by ext; dsimp [revGamma]; omega
  have h67 : g ⟨6 + 5 * k, by omega⟩ = g ⟨7 + 5 * k, by omega⟩ := by
    simpa only [hr3, hr4] using hgR.2.2.1.symm
  have hRcap : 2 * (lam - 2) * g ⟨5 + 5 * k, by omega⟩ =
      (lam ^ 2 - 2 * lam - 6) * (2 * g ⟨7 + 5 * k, by omega⟩) := by
    simpa only [hr3, hr5] using hgR.2.2.2.2
  have hRcone : 0 < lam * (altSign k * g ⟨5 + 5 * k, by omega⟩) -
      2 * (altSign k * (2 * g ⟨7 + 5 * k, by omega⟩)) := by
    have hmul : (6 + 2 * lam - lam ^ 2) *
        (lam * (altSign k * g ⟨5 + 5 * k, by omega⟩) -
          2 * (altSign k * (2 * g ⟨7 + 5 * k, by omega⟩))) =
        (lam * (6 + 2 * lam - lam ^ 2) + 4 * (lam - 2)) * (altSign k * g ⟨5 + 5 * k, by omega⟩) := by
      linear_combination -2 * altSign k * hRcap
    have h32 : (3 : ℝ) / 2 < lam := by linarith only [hgb.1, hge]
    have h3l : 0 ≤ (3 - lam) * (lam + 1) := by nlinarith only [h1, hle3]
    have hpos1 : 0 < 6 + 2 * lam - lam ^ 2 := by nlinarith only [h3l]
    have hpos2 : 0 < lam * (6 + 2 * lam - lam ^ 2) + 4 * (lam - 2) := by
      have : lam * (6 + 2 * lam - lam ^ 2) + 4 * (lam - 2) =
          lam * ((3 - lam) * (lam + 1)) + 7 * lam - 8 := by ring
      nlinarith only [this, h32, h3l]
    have hprod : 0 < (6 + 2 * lam - lam ^ 2) *
        (lam * (altSign k * g ⟨5 + 5 * k, by omega⟩) -
          2 * (altSign k * (2 * g ⟨7 + 5 * k, by omega⟩))) := by
      rw [hmul]; exact mul_pos hpos2 hck.2.1
    nlinarith only [hpos1, hprod]
  have htk := congrFun hg ⟨5 + 5 * k, by omega⟩
  simp only [Pi.smul_apply, smul_eq_mul] at htk
  rw [gamma_mulVec_term k k (le_refl k), ← hck.1, h67] at htk
  have htk' := congrArg (fun t => altSign k * t) htk
  linarith [hck.2.2, hRcone]

private lemma gammaBulkThreeVec_val_term (k i : ℕ) (hi : i ≤ k) :
    gammaBulkThreeVec k ⟨5 + 5 * i, by omega⟩ = 0 := by
  unfold gammaBulkThreeVec
  by_cases hik : i < k
  · have hc : 5 ≤ 5 + 5 * i ∧ 5 + 5 * i < 5 * k + 5 := by omega
    simp [hc]
  · have hc : ¬ (5 ≤ 5 + 5 * i ∧ 5 + 5 * i < 5 * k + 5) := by omega
    rw [if_neg hc]

private lemma gammaBulkThreeVec_val_mid (k i r : ℕ) (hi : i < k) (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :
    gammaBulkThreeVec k ⟨5 + 5 * i + r, by omega⟩ = altSign i := by
  unfold gammaBulkThreeVec
  have hc : 5 ≤ 5 + 5 * i + r ∧ 5 + 5 * i + r < 5 * k + 5 := by omega
  have hdiv : (5 + 5 * i + r - 5) / 5 = i := by omega
  have hmod : (5 + 5 * i + r - 5) % 5 = r := by omega
  have hr0 : r ≠ 0 := by omega
  simp [hc, hdiv, hmod, hr0]

private lemma gammaBulkThreeVec_val_zero (k : ℕ) (u : Fin (5 * k + 11))
    (hu : u.val < 5 ∨ 5 * k + 5 ≤ u.val) : gammaBulkThreeVec k u = 0 := by
  unfold gammaBulkThreeVec
  have hc : ¬ (5 ≤ u.val ∧ u.val < 5 * k + 5) := by omega
  simp [hc]

private lemma gammaBulkThreeVec_residual_sq (k : ℕ) (hk : 1 ≤ k) [DecidableRel (gamma k).Adj] :
    (∑ u : Fin (5 * k + 11),
      (((gamma k).adjMatrix ℝ).mulVec (gammaBulkThreeVec k) u -
        3 * gammaBulkThreeVec k u) ^ 2) ≤ 8 := by
  let B : Finset (Fin (5 * k + 11)) := {⟨5, by omega⟩, ⟨5 * k + 5, by omega⟩}
  have hzero : ∀ u : Fin (5 * k + 11), u ∉ B →
      (((gamma k).adjMatrix ℝ).mulVec (gammaBulkThreeVec k) u -
        3 * gammaBulkThreeVec k u) ^ 2 = 0 := by
    intro u huB
    have hnot : u.val ≠ 5 ∧ u.val ≠ 5 * k + 5 := by
      simp only [B, Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at huB
      exact huB
    have hu := u.isLt
    by_cases hlt5 : u.val < 5
    · have : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 := by omega
      rcases this with h | h | h | h | h
      · rw [show u = ⟨0, by omega⟩ from Fin.ext h, gamma_mulVec_0]
        simp [gammaBulkThreeVec_val_zero]
      · rw [show u = ⟨1, by omega⟩ from Fin.ext h, gamma_mulVec_1]
        simp [gammaBulkThreeVec_val_zero]
      · rw [show u = ⟨2, by omega⟩ from Fin.ext h, gamma_mulVec_2]
        simp [gammaBulkThreeVec_val_zero]
      · rw [show u = ⟨3, by omega⟩ from Fin.ext h, gamma_mulVec_3,
          gammaBulkThreeVec_val_zero k ⟨0, by omega⟩ (Or.inl (by rw [Fin.val_mk]; decide)),
          gammaBulkThreeVec_val_zero k ⟨1, by omega⟩ (Or.inl (by rw [Fin.val_mk]; decide)),
          gammaBulkThreeVec_val_zero k ⟨2, by omega⟩ (Or.inl (by rw [Fin.val_mk]; decide)),
          gammaBulkThreeVec_val_zero k ⟨3, by omega⟩ (Or.inl (by rw [Fin.val_mk]; decide))]
        have h5 := gammaBulkThreeVec_val_term k 0 (by omega)
        rw [show (⟨5, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * 0, by omega⟩ by ext; dsimp, h5]
        ring
      · rw [show u = ⟨4, by omega⟩ from Fin.ext h, gamma_mulVec_4,
          gammaBulkThreeVec_val_zero k ⟨0, by omega⟩ (Or.inl (by rw [Fin.val_mk]; decide)),
          gammaBulkThreeVec_val_zero k ⟨1, by omega⟩ (Or.inl (by rw [Fin.val_mk]; decide)),
          gammaBulkThreeVec_val_zero k ⟨2, by omega⟩ (Or.inl (by rw [Fin.val_mk]; decide)),
          gammaBulkThreeVec_val_zero k ⟨4, by omega⟩ (Or.inl (by rw [Fin.val_mk]; decide))]
        have h5 := gammaBulkThreeVec_val_term k 0 (by omega)
        rw [show (⟨5, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * 0, by omega⟩ by ext; dsimp, h5]
        ring
    · by_cases hltmid : u.val < 5 * k + 5
      · let i := (u.val - 5) / 5
        have hi : i < k := by omega
        have hrem : u.val = 5 + 5 * i ∨ u.val = 6 + 5 * i ∨ u.val = 7 + 5 * i ∨
            u.val = 8 + 5 * i ∨ u.val = 9 + 5 * i := by omega
        rcases hrem with h | h | h | h | h
        · have hi1 : 1 ≤ i := by omega
          rw [show u = ⟨5 + 5 * i, by omega⟩ from Fin.ext h,
            gamma_mulVec_term k i (by omega), gammaBulkThreeVec_val_term k i (by omega)]
          rw [show (⟨3 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * (i - 1) + 3, by omega⟩ by ext; dsimp; omega,
            show (⟨4 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * (i - 1) + 4, by omega⟩ by ext; dsimp; omega,
            show (⟨6 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 1, by omega⟩ by ext; dsimp; omega,
            show (⟨7 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 2, by omega⟩ by ext; dsimp; omega,
            gammaBulkThreeVec_val_mid k (i - 1) 3 (by omega) (by omega) (by omega),
            gammaBulkThreeVec_val_mid k (i - 1) 4 (by omega) (by omega) (by omega),
            gammaBulkThreeVec_val_mid k i 1 hi (by omega) (by omega),
            gammaBulkThreeVec_val_mid k i 2 hi (by omega) (by omega)]
          have hs : altSign i = -altSign (i - 1) := by
            have := altSign_succ (i - 1)
            rwa [show i - 1 + 1 = i by omega] at this
          rw [hs]; ring
        · rw [show u = ⟨6 + 5 * i, by omega⟩ from Fin.ext h,
            gamma_mulVec_mid1 k i hi, gammaBulkThreeVec_val_term k i (by omega)]
          rw [show (⟨6 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 1, by omega⟩ by ext; dsimp; omega,
            show (⟨7 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 2, by omega⟩ by ext; dsimp; omega,
            show (⟨8 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 3, by omega⟩ by ext; dsimp; omega,
            show (⟨9 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 4, by omega⟩ by ext; dsimp; omega,
            gammaBulkThreeVec_val_mid k i 1 hi (by omega) (by omega),
            gammaBulkThreeVec_val_mid k i 2 hi (by omega) (by omega),
            gammaBulkThreeVec_val_mid k i 3 hi (by omega) (by omega),
            gammaBulkThreeVec_val_mid k i 4 hi (by omega) (by omega)]
          ring
        · rw [show u = ⟨7 + 5 * i, by omega⟩ from Fin.ext h,
            gamma_mulVec_mid2 k i hi, gammaBulkThreeVec_val_term k i (by omega)]
          rw [show (⟨6 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 1, by omega⟩ by ext; dsimp; omega,
            show (⟨7 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 2, by omega⟩ by ext; dsimp; omega,
            show (⟨8 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 3, by omega⟩ by ext; dsimp; omega,
            show (⟨9 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 4, by omega⟩ by ext; dsimp; omega,
            gammaBulkThreeVec_val_mid k i 1 hi (by omega) (by omega),
            gammaBulkThreeVec_val_mid k i 2 hi (by omega) (by omega),
            gammaBulkThreeVec_val_mid k i 3 hi (by omega) (by omega),
            gammaBulkThreeVec_val_mid k i 4 hi (by omega) (by omega)]
          ring
        · rw [show u = ⟨8 + 5 * i, by omega⟩ from Fin.ext h, gamma_mulVec_mid3 k i hi]
          rw [show (⟨10 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * (i + 1), by omega⟩ by ext; dsimp; omega,
            gammaBulkThreeVec_val_term k (i + 1) (by omega),
            show (⟨6 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 1, by omega⟩ by ext; dsimp; omega,
            show (⟨7 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 2, by omega⟩ by ext; dsimp; omega,
            show (⟨8 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 3, by omega⟩ by ext; dsimp; omega,
            show (⟨9 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 4, by omega⟩ by ext; dsimp; omega,
            gammaBulkThreeVec_val_mid k i 1 hi (by omega) (by omega),
            gammaBulkThreeVec_val_mid k i 2 hi (by omega) (by omega),
            gammaBulkThreeVec_val_mid k i 3 hi (by omega) (by omega),
            gammaBulkThreeVec_val_mid k i 4 hi (by omega) (by omega)]
          ring
        · rw [show u = ⟨9 + 5 * i, by omega⟩ from Fin.ext h, gamma_mulVec_mid4 k i hi]
          rw [show (⟨10 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * (i + 1), by omega⟩ by ext; dsimp; omega,
            gammaBulkThreeVec_val_term k (i + 1) (by omega),
            show (⟨6 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 1, by omega⟩ by ext; dsimp; omega,
            show (⟨7 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 2, by omega⟩ by ext; dsimp; omega,
            show (⟨8 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 3, by omega⟩ by ext; dsimp; omega,
            show (⟨9 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 4, by omega⟩ by ext; dsimp; omega,
            gammaBulkThreeVec_val_mid k i 1 hi (by omega) (by omega),
            gammaBulkThreeVec_val_mid k i 2 hi (by omega) (by omega),
            gammaBulkThreeVec_val_mid k i 3 hi (by omega) (by omega),
            gammaBulkThreeVec_val_mid k i 4 hi (by omega) (by omega)]
          ring
      · have hgt : 5 * k + 6 ≤ u.val := by omega
        have hres0 : ((gamma k).adjMatrix ℝ).mulVec (gammaBulkThreeVec k) u = 0 := by
          rw [mulVec_adj_eq_sum]
          apply Finset.sum_eq_zero
          intro v _
          split_ifs with hadj
          · exact gammaBulkThreeVec_val_zero k v (Or.inr (gamma_adj_ge_5k6 hgt hadj))
          · rfl
        rw [hres0, gammaBulkThreeVec_val_zero k u (Or.inr (by omega))]
        ring
  have hle4 : ∀ u ∈ B,
      (((gamma k).adjMatrix ℝ).mulVec (gammaBulkThreeVec k) u -
        3 * gammaBulkThreeVec k u) ^ 2 ≤ 4 := by
    intro u huB
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at huB
    rcases huB with rfl | rfl
    · have h5 : (⟨5, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * 0, by omega⟩ := by ext; dsimp
      rw [h5, gamma_mulVec_term k 0 (by omega), gammaBulkThreeVec_val_term k 0 (by omega),
        gammaBulkThreeVec_val_zero k ⟨3 + 5 * 0, by omega⟩ (Or.inl (by dsimp; omega)),
        gammaBulkThreeVec_val_zero k ⟨4 + 5 * 0, by omega⟩ (Or.inl (by dsimp; omega)),
        show (⟨6 + 5 * 0, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * 0 + 1, by omega⟩ by ext; dsimp,
        show (⟨7 + 5 * 0, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * 0 + 2, by omega⟩ by ext; dsimp,
        gammaBulkThreeVec_val_mid k 0 1 (by omega) (by omega) (by omega),
        gammaBulkThreeVec_val_mid k 0 2 (by omega) (by omega) (by omega)]
      have hsq := altSign_sq 0
      nlinarith
    · have h5k : (⟨5 * k + 5, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * k, by omega⟩ := by
        ext; dsimp; omega
      rw [h5k, gamma_mulVec_term k k (le_refl k), gammaBulkThreeVec_val_term k k (le_refl k),
        gammaBulkThreeVec_val_zero k ⟨6 + 5 * k, by omega⟩ (Or.inr (by dsimp; omega)),
        gammaBulkThreeVec_val_zero k ⟨7 + 5 * k, by omega⟩ (Or.inr (by dsimp; omega)),
        show (⟨3 + 5 * k, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * (k - 1) + 3, by omega⟩ by ext; dsimp; omega,
        show (⟨4 + 5 * k, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * (k - 1) + 4, by omega⟩ by ext; dsimp; omega,
        gammaBulkThreeVec_val_mid k (k - 1) 3 (by omega) (by omega) (by omega),
        gammaBulkThreeVec_val_mid k (k - 1) 4 (by omega) (by omega) (by omega)]
      have hsq := altSign_sq (k - 1)
      nlinarith
  calc ∑ u : Fin (5 * k + 11),
        (((gamma k).adjMatrix ℝ).mulVec (gammaBulkThreeVec k) u -
          3 * gammaBulkThreeVec k u) ^ 2
      = ∑ u ∈ B,
        (((gamma k).adjMatrix ℝ).mulVec (gammaBulkThreeVec k) u -
          3 * gammaBulkThreeVec k u) ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ B)]
        intro u _ huB; exact hzero u huB
    _ ≤ ∑ _u ∈ B, (4 : ℝ) := Finset.sum_le_sum hle4
    _ = (B.card : ℝ) * 4 := by simp
    _ ≤ 8 := by
        have hcard : B.card ≤ 2 := by
          dsimp [B]
          exact (Finset.card_insert_le _ _).trans (by simp)
        have hcard' : (B.card : ℝ) ≤ 2 := by exact_mod_cast hcard
        linarith

private lemma gammaBulkThreeVec_norm_sq_ge (k : ℕ) :
    (k : ℝ) ≤ ∑ u : Fin (5 * k + 11), (gammaBulkThreeVec k u) ^ 2 := by
  let S : Finset (Fin (5 * k + 11)) :=
    (Finset.range k).attach.image fun i => ⟨5 + 5 * i.val + 1, by have := Finset.mem_range.mp i.2; omega⟩
  have hle : ∑ u ∈ S, (gammaBulkThreeVec k u) ^ 2 ≤
      ∑ u : Fin (5 * k + 11), (gammaBulkThreeVec k u) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
  have hsumS : ∑ u ∈ S, (gammaBulkThreeVec k u) ^ 2 = (k : ℝ) := by
    rw [Finset.sum_image]
    · have hterm : ∀ i ∈ (Finset.range k).attach,
          (gammaBulkThreeVec k ⟨5 + 5 * i.val + 1, by have := Finset.mem_range.mp i.2; omega⟩) ^ 2 = 1 := by
        intro i _
        have hi : i.val < k := Finset.mem_range.mp i.2
        rw [gammaBulkThreeVec_val_mid k i.val 1 hi (by omega) (by omega), altSign_sq]
      rw [Finset.sum_congr rfl hterm]
      simp
    · intro a _ b _ hab
      ext; have := congrArg Fin.val hab; dsimp at this; omega
  linarith

private lemma gammaBulkLoVec_val_term (k i : ℕ) (hi : i ≤ k) :
    gammaBulkLoVec k ⟨5 + 5 * i, by omega⟩ = altSign i * (3 - gammaLo) := by
  unfold gammaBulkLoVec
  have hc : 5 ≤ 5 + 5 * i ∧ 5 + 5 * i ≤ 5 * k + 5 := by omega
  simp [hc]

private lemma gammaBulkLoVec_val_midL (k i r : ℕ) (hi : i < k) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    gammaBulkLoVec k ⟨5 + 5 * i + r, by omega⟩ = altSign i * (gammaLo - 1) := by
  unfold gammaBulkLoVec
  have hc : 5 ≤ 5 + 5 * i + r ∧ 5 + 5 * i + r ≤ 5 * k + 5 := by omega
  have hdiv : (5 + 5 * i + r - 5) / 5 = i := by omega
  have hmod : (5 + 5 * i + r - 5) % 5 = r := by omega
  have hr0 : r ≠ 0 := by omega
  simp [hc, hdiv, hmod, hr0, hr2]

private lemma gammaBulkLoVec_val_midR (k i r : ℕ) (hi : i < k) (hr3 : 3 ≤ r) (hr4 : r ≤ 4) :
    gammaBulkLoVec k ⟨5 + 5 * i + r, by omega⟩ = -altSign i * (gammaLo - 1) := by
  unfold gammaBulkLoVec
  have hc : 5 ≤ 5 + 5 * i + r ∧ 5 + 5 * i + r ≤ 5 * k + 5 := by omega
  have hdiv : (5 + 5 * i + r - 5) / 5 = i := by omega
  have hmod : (5 + 5 * i + r - 5) % 5 = r := by omega
  have hr0 : r ≠ 0 := by omega
  have hr2 : ¬ (r ≤ 2) := by omega
  simp [hc, hdiv, hmod, hr0, hr2]

private lemma gammaBulkLoVec_val_zero (k : ℕ) (u : Fin (5 * k + 11))
    (hu : u.val < 5 ∨ 5 * k + 6 ≤ u.val) : gammaBulkLoVec k u = 0 := by
  unfold gammaBulkLoVec
  have hc : ¬ (5 ≤ u.val ∧ u.val ≤ 5 * k + 5) := by omega
  simp [hc]

private lemma gammaBulkLoVec_residual_sq (k : ℕ) (hk : 1 ≤ k) [DecidableRel (gamma k).Adj] :
    (∑ u : Fin (5 * k + 11),
      (((gamma k).adjMatrix ℝ).mulVec (gammaBulkLoVec k) u -
        gammaLo * gammaBulkLoVec k u) ^ 2) ≤ 36 := by
  have hsq := gammaLo_sq
  have hgb := gammaLo_bounds
  let B : Finset (Fin (5 * k + 11)) :=
    {⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩,
     ⟨5 * k + 5, by omega⟩, ⟨5 * k + 6, by omega⟩, ⟨5 * k + 7, by omega⟩}
  have hzero : ∀ u : Fin (5 * k + 11), u ∉ B →
      (((gamma k).adjMatrix ℝ).mulVec (gammaBulkLoVec k) u -
        gammaLo * gammaBulkLoVec k u) ^ 2 = 0 := by
    intro u huB
    have hnot : u.val ≠ 3 ∧ u.val ≠ 4 ∧ u.val ≠ 5 ∧
        u.val ≠ 5 * k + 5 ∧ u.val ≠ 5 * k + 6 ∧ u.val ≠ 5 * k + 7 := by
      simp only [B, Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at huB
      exact ⟨huB.1, huB.2.1, huB.2.2.1, huB.2.2.2.1, huB.2.2.2.2.1, huB.2.2.2.2.2⟩
    have hu := u.isLt
    by_cases hlt3 : u.val < 3
    · have : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 := by omega
      rcases this with h | h | h
      · rw [show u = ⟨0, by omega⟩ from Fin.ext h, gamma_mulVec_0]
        simp [gammaBulkLoVec_val_zero]
      · rw [show u = ⟨1, by omega⟩ from Fin.ext h, gamma_mulVec_1]
        simp [gammaBulkLoVec_val_zero]
      · rw [show u = ⟨2, by omega⟩ from Fin.ext h, gamma_mulVec_2]
        simp [gammaBulkLoVec_val_zero]
    · by_cases hltmid : u.val < 5 * k + 5
      · let i := (u.val - 5) / 5
        have hi : i < k := by omega
        have hrem : u.val = 5 + 5 * i ∨ u.val = 6 + 5 * i ∨ u.val = 7 + 5 * i ∨
            u.val = 8 + 5 * i ∨ u.val = 9 + 5 * i := by omega
        rcases hrem with h | h | h | h | h
        · have hi1 : 1 ≤ i := by omega
          rw [show u = ⟨5 + 5 * i, by omega⟩ from Fin.ext h,
            gamma_mulVec_term k i (by omega), gammaBulkLoVec_val_term k i (by omega)]
          rw [show (⟨3 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * (i - 1) + 3, by omega⟩ by ext; dsimp; omega,
            show (⟨4 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * (i - 1) + 4, by omega⟩ by ext; dsimp; omega,
            show (⟨6 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 1, by omega⟩ by ext; dsimp; omega,
            show (⟨7 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 2, by omega⟩ by ext; dsimp; omega,
            gammaBulkLoVec_val_midR k (i - 1) 3 (by omega) (by omega) (by omega),
            gammaBulkLoVec_val_midR k (i - 1) 4 (by omega) (by omega) (by omega),
            gammaBulkLoVec_val_midL k i 1 hi (by omega) (by omega),
            gammaBulkLoVec_val_midL k i 2 hi (by omega) (by omega)]
          have hs : altSign i = -altSign (i - 1) := by
            have := altSign_succ (i - 1); rwa [show i - 1 + 1 = i by omega] at this
          rw [hs]
          have : -altSign (i - 1) * (gammaLo - 1) + -altSign (i - 1) * (gammaLo - 1) +
              -altSign (i - 1) * (gammaLo - 1) + -altSign (i - 1) * (gammaLo - 1) -
              gammaLo * (-altSign (i - 1) * (3 - gammaLo)) =
              -altSign (i - 1) * (gammaLo ^ 2 + gammaLo - 4) := by ring
          rw [this, hsq]; ring
        · rw [show u = ⟨6 + 5 * i, by omega⟩ from Fin.ext h,
            gamma_mulVec_mid1 k i hi, gammaBulkLoVec_val_term k i (by omega)]
          rw [show (⟨6 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 1, by omega⟩ by ext; dsimp; omega,
            show (⟨7 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 2, by omega⟩ by ext; dsimp; omega,
            show (⟨8 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 3, by omega⟩ by ext; dsimp; omega,
            show (⟨9 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 4, by omega⟩ by ext; dsimp; omega,
            gammaBulkLoVec_val_midL k i 1 hi (by omega) (by omega),
            gammaBulkLoVec_val_midL k i 2 hi (by omega) (by omega),
            gammaBulkLoVec_val_midR k i 3 hi (by omega) (by omega),
            gammaBulkLoVec_val_midR k i 4 hi (by omega) (by omega)]
          have : altSign i * (3 - gammaLo) + altSign i * (gammaLo - 1) +
              -altSign i * (gammaLo - 1) + -altSign i * (gammaLo - 1) -
              gammaLo * (altSign i * (gammaLo - 1)) =
              -altSign i * (gammaLo ^ 2 + gammaLo - 4) := by ring
          rw [this, hsq]; ring
        · rw [show u = ⟨7 + 5 * i, by omega⟩ from Fin.ext h,
            gamma_mulVec_mid2 k i hi, gammaBulkLoVec_val_term k i (by omega)]
          rw [show (⟨6 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 1, by omega⟩ by ext; dsimp; omega,
            show (⟨7 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 2, by omega⟩ by ext; dsimp; omega,
            show (⟨8 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 3, by omega⟩ by ext; dsimp; omega,
            show (⟨9 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 4, by omega⟩ by ext; dsimp; omega,
            gammaBulkLoVec_val_midL k i 1 hi (by omega) (by omega),
            gammaBulkLoVec_val_midL k i 2 hi (by omega) (by omega),
            gammaBulkLoVec_val_midR k i 3 hi (by omega) (by omega),
            gammaBulkLoVec_val_midR k i 4 hi (by omega) (by omega)]
          have : altSign i * (3 - gammaLo) + altSign i * (gammaLo - 1) +
              -altSign i * (gammaLo - 1) + -altSign i * (gammaLo - 1) -
              gammaLo * (altSign i * (gammaLo - 1)) =
              -altSign i * (gammaLo ^ 2 + gammaLo - 4) := by ring
          rw [this, hsq]; ring
        · rw [show u = ⟨8 + 5 * i, by omega⟩ from Fin.ext h, gamma_mulVec_mid3 k i hi]
          rw [show (⟨10 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * (i + 1), by omega⟩ by ext; dsimp; omega,
            gammaBulkLoVec_val_term k (i + 1) (by omega), altSign_succ]
          rw [show (⟨6 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 1, by omega⟩ by ext; dsimp; omega,
            show (⟨7 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 2, by omega⟩ by ext; dsimp; omega,
            show (⟨8 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 3, by omega⟩ by ext; dsimp; omega,
            show (⟨9 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 4, by omega⟩ by ext; dsimp; omega,
            gammaBulkLoVec_val_midL k i 1 hi (by omega) (by omega),
            gammaBulkLoVec_val_midL k i 2 hi (by omega) (by omega),
            gammaBulkLoVec_val_midR k i 3 hi (by omega) (by omega),
            gammaBulkLoVec_val_midR k i 4 hi (by omega) (by omega)]
          have : altSign i * (gammaLo - 1) + altSign i * (gammaLo - 1) +
              -altSign i * (gammaLo - 1) + -altSign i * (3 - gammaLo) -
              gammaLo * (-altSign i * (gammaLo - 1)) =
              altSign i * (gammaLo ^ 2 + gammaLo - 4) := by ring
          rw [this, hsq]; ring
        · rw [show u = ⟨9 + 5 * i, by omega⟩ from Fin.ext h, gamma_mulVec_mid4 k i hi]
          rw [show (⟨10 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * (i + 1), by omega⟩ by ext; dsimp; omega,
            gammaBulkLoVec_val_term k (i + 1) (by omega), altSign_succ]
          rw [show (⟨6 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 1, by omega⟩ by ext; dsimp; omega,
            show (⟨7 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 2, by omega⟩ by ext; dsimp; omega,
            show (⟨8 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 3, by omega⟩ by ext; dsimp; omega,
            show (⟨9 + 5 * i, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * i + 4, by omega⟩ by ext; dsimp; omega,
            gammaBulkLoVec_val_midL k i 1 hi (by omega) (by omega),
            gammaBulkLoVec_val_midL k i 2 hi (by omega) (by omega),
            gammaBulkLoVec_val_midR k i 3 hi (by omega) (by omega),
            gammaBulkLoVec_val_midR k i 4 hi (by omega) (by omega)]
          have : altSign i * (gammaLo - 1) + altSign i * (gammaLo - 1) +
              -altSign i * (gammaLo - 1) + -altSign i * (3 - gammaLo) -
              gammaLo * (-altSign i * (gammaLo - 1)) =
              altSign i * (gammaLo ^ 2 + gammaLo - 4) := by ring
          rw [this, hsq]; ring
      · have hgt : 5 * k + 8 ≤ u.val := by omega
        have hres0 : ((gamma k).adjMatrix ℝ).mulVec (gammaBulkLoVec k) u = 0 := by
          rw [mulVec_adj_eq_sum]
          apply Finset.sum_eq_zero
          intro v _
          split_ifs with hadj
          · exact gammaBulkLoVec_val_zero k v (Or.inr (gamma_adj_ge_5k8 hgt hadj))
          · rfl
        rw [hres0, gammaBulkLoVec_val_zero k u (Or.inr (by omega))]
        ring
  have hle6 : ∀ u ∈ B,
      (((gamma k).adjMatrix ℝ).mulVec (gammaBulkLoVec k) u -
        gammaLo * gammaBulkLoVec k u) ^ 2 ≤ 6 := by
    intro u huB
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at huB
    rcases huB with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [gamma_mulVec_3,
        gammaBulkLoVec_val_zero k ⟨0, by omega⟩ (Or.inl (by rw [Fin.val_mk]; decide)),
        gammaBulkLoVec_val_zero k ⟨1, by omega⟩ (Or.inl (by rw [Fin.val_mk]; decide)),
        gammaBulkLoVec_val_zero k ⟨2, by omega⟩ (Or.inl (by rw [Fin.val_mk]; decide)),
        gammaBulkLoVec_val_zero k ⟨3, by omega⟩ (Or.inl (by rw [Fin.val_mk]; decide)),
        show (⟨5, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * 0, by omega⟩ by ext; dsimp,
        gammaBulkLoVec_val_term k 0 (by omega)]
      have hsq0 := altSign_sq 0
      nlinarith
    · rw [gamma_mulVec_4,
        gammaBulkLoVec_val_zero k ⟨0, by omega⟩ (Or.inl (by rw [Fin.val_mk]; decide)),
        gammaBulkLoVec_val_zero k ⟨1, by omega⟩ (Or.inl (by rw [Fin.val_mk]; decide)),
        gammaBulkLoVec_val_zero k ⟨2, by omega⟩ (Or.inl (by rw [Fin.val_mk]; decide)),
        gammaBulkLoVec_val_zero k ⟨4, by omega⟩ (Or.inl (by rw [Fin.val_mk]; decide)),
        show (⟨5, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * 0, by omega⟩ by ext; dsimp,
        gammaBulkLoVec_val_term k 0 (by omega)]
      have hsq0 := altSign_sq 0
      nlinarith
    · rw [show (⟨5, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * 0, by omega⟩ by ext; dsimp,
        gamma_mulVec_term k 0 (by omega),
        gammaBulkLoVec_val_zero k ⟨3 + 5 * 0, by omega⟩ (Or.inl (by dsimp; omega)),
        gammaBulkLoVec_val_zero k ⟨4 + 5 * 0, by omega⟩ (Or.inl (by dsimp; omega)),
        show (⟨6 + 5 * 0, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * 0 + 1, by omega⟩ by ext; dsimp,
        show (⟨7 + 5 * 0, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * 0 + 2, by omega⟩ by ext; dsimp,
        gammaBulkLoVec_val_midL k 0 1 (by omega) (by omega) (by omega),
        gammaBulkLoVec_val_midL k 0 2 (by omega) (by omega) (by omega),
        gammaBulkLoVec_val_term k 0 (by omega)]
      have hsq0 := altSign_sq 0
      have hrew : (0 + 0 + altSign 0 * (gammaLo - 1) + altSign 0 * (gammaLo - 1) -
          gammaLo * (altSign 0 * (3 - gammaLo))) ^ 2 =
          (altSign 0) ^ 2 * (2 * (1 - gammaLo)) ^ 2 := by
        have h1 : 0 + 0 + altSign 0 * (gammaLo - 1) + altSign 0 * (gammaLo - 1) -
            gammaLo * (altSign 0 * (3 - gammaLo)) =
            altSign 0 * ((gammaLo ^ 2 + gammaLo - 4) + 2 * (1 - gammaLo)) := by ring
        rw [h1, hsq]; ring
      rw [hrew, hsq0]; nlinarith
    · rw [show (⟨5 * k + 5, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * k, by omega⟩ by ext; dsimp; omega,
        gamma_mulVec_term k k (le_refl k),
        gammaBulkLoVec_val_zero k ⟨6 + 5 * k, by omega⟩ (Or.inr (by dsimp; omega)),
        gammaBulkLoVec_val_zero k ⟨7 + 5 * k, by omega⟩ (Or.inr (by dsimp; omega)),
        show (⟨3 + 5 * k, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * (k - 1) + 3, by omega⟩ by ext; dsimp; omega,
        show (⟨4 + 5 * k, by omega⟩ : Fin (5 * k + 11)) = ⟨5 + 5 * (k - 1) + 4, by omega⟩ by ext; dsimp; omega,
        gammaBulkLoVec_val_midR k (k - 1) 3 (by omega) (by omega) (by omega),
        gammaBulkLoVec_val_midR k (k - 1) 4 (by omega) (by omega) (by omega),
        gammaBulkLoVec_val_term k k (le_refl k)]
      have hs : altSign k = -altSign (k - 1) := by
        have := altSign_succ (k - 1); rwa [show k - 1 + 1 = k by omega] at this
      have hsqk := altSign_sq (k - 1)
      rw [hs]
      have hrew : (-altSign (k - 1) * (gammaLo - 1) + -altSign (k - 1) * (gammaLo - 1) + 0 + 0 -
          gammaLo * (-altSign (k - 1) * (3 - gammaLo))) ^ 2 =
          (altSign (k - 1)) ^ 2 * (2 * (gammaLo - 1)) ^ 2 := by
        have h1 : -altSign (k - 1) * (gammaLo - 1) + -altSign (k - 1) * (gammaLo - 1) + 0 + 0 -
            gammaLo * (-altSign (k - 1) * (3 - gammaLo)) =
            altSign (k - 1) * (-(gammaLo ^ 2 + gammaLo - 4) + 2 * (gammaLo - 1)) := by ring
        rw [h1, hsq]; ring
      rw [hrew, hsqk]; nlinarith
    · have hrev : (⟨5 * k + 6, by omega⟩ : Fin (5 * k + 11)) = revGamma k ⟨4, by omega⟩ := by
        ext; dsimp [revGamma]; omega
      rw [hrev, ← gamma_mulVec_rev, gamma_mulVec_4]
      have r0 : revGamma k ⟨0, by omega⟩ = ⟨5 * k + 10, by omega⟩ := by
        ext; change 5 * k + 10 - 0 = 5 * k + 10; omega
      have r1 : revGamma k ⟨1, by omega⟩ = ⟨5 * k + 9, by omega⟩ := by
        ext; change 5 * k + 10 - 1 = 5 * k + 9; omega
      have r2 : revGamma k ⟨2, by omega⟩ = ⟨5 * k + 8, by omega⟩ := by
        ext; change 5 * k + 10 - 2 = 5 * k + 8; omega
      have r4 : revGamma k ⟨4, by omega⟩ = ⟨5 * k + 6, by omega⟩ := by
        ext; change 5 * k + 10 - 4 = 5 * k + 6; omega
      have r5 : revGamma k ⟨5, by omega⟩ = ⟨5 + 5 * k, by omega⟩ := by
        ext; change 5 * k + 10 - 5 = 5 + 5 * k; omega
      rw [r0, r1, r2, r4, r5,
        gammaBulkLoVec_val_zero k ⟨5 * k + 10, by omega⟩ (Or.inr (by dsimp; omega)),
        gammaBulkLoVec_val_zero k ⟨5 * k + 9, by omega⟩ (Or.inr (by dsimp; omega)),
        gammaBulkLoVec_val_zero k ⟨5 * k + 8, by omega⟩ (Or.inr (by dsimp; omega)),
        gammaBulkLoVec_val_zero k ⟨5 * k + 6, by omega⟩ (Or.inr (by dsimp; omega)),
        gammaBulkLoVec_val_term k k (le_refl k)]
      have hsqk := altSign_sq k
      nlinarith
    · have hrev : (⟨5 * k + 7, by omega⟩ : Fin (5 * k + 11)) = revGamma k ⟨3, by omega⟩ := by
        ext; dsimp [revGamma]; omega
      rw [hrev, ← gamma_mulVec_rev, gamma_mulVec_3]
      have r0 : revGamma k ⟨0, by omega⟩ = ⟨5 * k + 10, by omega⟩ := by
        ext; change 5 * k + 10 - 0 = 5 * k + 10; omega
      have r1 : revGamma k ⟨1, by omega⟩ = ⟨5 * k + 9, by omega⟩ := by
        ext; change 5 * k + 10 - 1 = 5 * k + 9; omega
      have r2 : revGamma k ⟨2, by omega⟩ = ⟨5 * k + 8, by omega⟩ := by
        ext; change 5 * k + 10 - 2 = 5 * k + 8; omega
      have r3 : revGamma k ⟨3, by omega⟩ = ⟨5 * k + 7, by omega⟩ := by
        ext; change 5 * k + 10 - 3 = 5 * k + 7; omega
      have r5 : revGamma k ⟨5, by omega⟩ = ⟨5 + 5 * k, by omega⟩ := by
        ext; change 5 * k + 10 - 5 = 5 + 5 * k; omega
      rw [r0, r1, r2, r3, r5,
        gammaBulkLoVec_val_zero k ⟨5 * k + 10, by omega⟩ (Or.inr (by dsimp; omega)),
        gammaBulkLoVec_val_zero k ⟨5 * k + 9, by omega⟩ (Or.inr (by dsimp; omega)),
        gammaBulkLoVec_val_zero k ⟨5 * k + 8, by omega⟩ (Or.inr (by dsimp; omega)),
        gammaBulkLoVec_val_zero k ⟨5 * k + 7, by omega⟩ (Or.inr (by dsimp; omega)),
        gammaBulkLoVec_val_term k k (le_refl k)]
      have hsqk := altSign_sq k
      nlinarith
  calc ∑ u : Fin (5 * k + 11),
        (((gamma k).adjMatrix ℝ).mulVec (gammaBulkLoVec k) u -
          gammaLo * gammaBulkLoVec k u) ^ 2
      = ∑ u ∈ B,
        (((gamma k).adjMatrix ℝ).mulVec (gammaBulkLoVec k) u -
          gammaLo * gammaBulkLoVec k u) ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ B)]
        intro u _ huB; exact hzero u huB
    _ ≤ ∑ _u ∈ B, (6 : ℝ) := Finset.sum_le_sum hle6
    _ = (B.card : ℝ) * 6 := by simp
    _ ≤ 36 := by
        have hcard : B.card ≤ 6 := by
          dsimp [B]
          refine (Finset.card_insert_le _ _).trans ?_
          refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
          refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
          refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
          refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
          simp
        have hcard' : (B.card : ℝ) ≤ 6 := by exact_mod_cast hcard
        linarith

private lemma gammaBulkLoVec_norm_sq_ge (k : ℕ) :
    (k : ℝ) ≤ ∑ u : Fin (5 * k + 11), (gammaBulkLoVec k u) ^ 2 := by
  have hgb := gammaLo_bounds
  let S : Finset (Fin (5 * k + 11)) :=
    (Finset.range k).attach.image fun i => ⟨5 + 5 * i.val, by have := Finset.mem_range.mp i.2; omega⟩
  have hle : ∑ u ∈ S, (gammaBulkLoVec k u) ^ 2 ≤
      ∑ u : Fin (5 * k + 11), (gammaBulkLoVec k u) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
  have hsumS : (k : ℝ) ≤ ∑ u ∈ S, (gammaBulkLoVec k u) ^ 2 := by
    rw [Finset.sum_image]
    · have hterm : ∀ i ∈ (Finset.range k).attach,
          (1 : ℝ) ≤ (gammaBulkLoVec k ⟨5 + 5 * i.val, by have := Finset.mem_range.mp i.2; omega⟩) ^ 2 := by
        intro i _
        have hi : i.val < k := Finset.mem_range.mp i.2
        rw [gammaBulkLoVec_val_term k i.val (by omega), mul_pow, altSign_sq, one_mul]
        nlinarith
      calc (k : ℝ) = ∑ _i ∈ (Finset.range k).attach, (1 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum hterm
    · intro a _ b _ hab
      ext; have := congrArg Fin.val hab; dsimp at this; omega
  linarith

private lemma maximal_gamma :
    Maximal (IsGap gamma) (Set.Icc gammaLo 3) := by
  classical
  have hgb := gammaLo_bounds
  refine ⟨⟨Set.ordConnected_Icc, fun k => gamma_gap k⟩, ?_⟩
  intro J hJ hsub x hxJ
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    let eps := min (gammaLo - x) (3 - gammaLo)
    have heps : 0 < eps := lt_min (by linarith) (by linarith)
    obtain ⟨k, hk⟩ := exists_nat_gt (36 / eps ^ 2)
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, Nat.cast_zero] at hk
      have : 0 < 36 / eps ^ 2 := by positivity
      linarith
    have hnorm : 0 < ∑ u : Fin (5 * k + 11), (gammaBulkLoVec k u) ^ 2 := by
      have hge := gammaBulkLoVec_norm_sq_ge k
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      linarith
    have hres : ∑ u : Fin (5 * k + 11),
        (((gamma k).adjMatrix ℝ).mulVec (gammaBulkLoVec k) u -
          gammaLo * gammaBulkLoVec k u) ^ 2 ≤
        (36 / (k : ℝ)) * ∑ u : Fin (5 * k + 11), (gammaBulkLoVec k u) ^ 2 := by
      have h1 := gammaBulkLoVec_residual_sq k hk1
      have h2 := gammaBulkLoVec_norm_sq_ge k
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hmul : (36 : ℝ) = (36 / (k : ℝ)) * (k : ℝ) := by field_simp
      calc _ ≤ (36 : ℝ) := h1
        _ = (36 / (k : ℝ)) * (k : ℝ) := hmul
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    obtain ⟨mu, hmu_spec, hmu_dist⟩ :=
      exists_spectrum_sq_le ((gamma k).isSymm_adjMatrix (α := ℝ)) gammaLo (36 / (k : ℝ))
        (gammaBulkLoVec k) hnorm hres
    have hdist_lt : (mu - gammaLo) ^ 2 < eps ^ 2 := by
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have h36 : 36 / (k : ℝ) < eps ^ 2 := (div_lt_iff₀ hkpos).mpr (by
        have := (div_lt_iff₀ (sq_pos_of_pos heps)).mp hk
        linarith)
      linarith
    have habs : |mu - gammaLo| < eps := by
      have h := sq_lt_sq.mp hdist_lt
      rwa [abs_of_pos heps] at h
    have hlo : x < mu := by
      have h1 : gammaLo - eps < mu := by linarith [(abs_lt.mp habs).1]
      have h2 : eps ≤ gammaLo - x := min_le_left _ _
      linarith
    have hhi : mu < 3 := by
      have h1 : mu < gammaLo + eps := by linarith [(abs_lt.mp habs).2]
      have h2 : eps ≤ 3 - gammaLo := min_le_right _ _
      linarith
    have hmu_lt : mu < gammaLo := by
      by_contra hmu_ge
      push Not at hmu_ge
      exact Set.disjoint_left.mp (gamma_gap k) ⟨hmu_ge, le_of_lt hhi⟩ hmu_spec
    have hmem : mu ∈ J :=
      hJ.1.out hxJ (hsub ⟨le_refl _, by linarith⟩) ⟨le_of_lt hlo, le_of_lt hmu_lt⟩
    exact Set.disjoint_left.mp (hJ.2 k) hmem hmu_spec
  · by_contra hgt
    push Not at hgt
    let eps := min (x - 3) (3 - gammaLo)
    have heps : 0 < eps := lt_min (by linarith) (by linarith)
    obtain ⟨k, hk⟩ := exists_nat_gt (8 / eps ^ 2)
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, Nat.cast_zero] at hk
      have : 0 < 8 / eps ^ 2 := by positivity
      linarith
    have hnorm : 0 < ∑ u : Fin (5 * k + 11), (gammaBulkThreeVec k u) ^ 2 := by
      have hge := gammaBulkThreeVec_norm_sq_ge k
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      linarith
    have hres : ∑ u : Fin (5 * k + 11),
        (((gamma k).adjMatrix ℝ).mulVec (gammaBulkThreeVec k) u -
          3 * gammaBulkThreeVec k u) ^ 2 ≤
        (8 / (k : ℝ)) * ∑ u : Fin (5 * k + 11), (gammaBulkThreeVec k u) ^ 2 := by
      have h1 := gammaBulkThreeVec_residual_sq k hk1
      have h2 := gammaBulkThreeVec_norm_sq_ge k
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hmul : (8 : ℝ) = (8 / (k : ℝ)) * (k : ℝ) := by field_simp
      calc _ ≤ (8 : ℝ) := h1
        _ = (8 / (k : ℝ)) * (k : ℝ) := hmul
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    obtain ⟨mu, hmu_spec, hmu_dist⟩ :=
      exists_spectrum_sq_le ((gamma k).isSymm_adjMatrix (α := ℝ)) 3 (8 / (k : ℝ))
        (gammaBulkThreeVec k) hnorm hres
    have hdist_lt : (mu - 3) ^ 2 < eps ^ 2 := by
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have h8 : 8 / (k : ℝ) < eps ^ 2 := (div_lt_iff₀ hkpos).mpr (by
        have := (div_lt_iff₀ (sq_pos_of_pos heps)).mp hk
        linarith)
      linarith
    have habs : |mu - 3| < eps := by
      have h := sq_lt_sq.mp hdist_lt
      rwa [abs_of_pos heps] at h
    have hlo : gammaLo < mu := by
      have h1 : 3 - eps < mu := by linarith [(abs_lt.mp habs).1]
      have h2 : eps ≤ 3 - gammaLo := min_le_right _ _
      linarith
    have hhi : mu < x := by
      have h1 : mu < 3 + eps := by linarith [(abs_lt.mp habs).2]
      have h2 : eps ≤ x - 3 := min_le_left _ _
      linarith
    have hmu_gt : 3 < mu := by
      by_contra hmu_le
      push Not at hmu_le
      exact Set.disjoint_left.mp (gamma_gap k) ⟨le_of_lt hlo, hmu_le⟩ hmu_spec
    have hmem : mu ∈ J :=
      hJ.1.out (hsub ⟨by linarith, le_refl _⟩) hxJ ⟨le_of_lt hmu_gt, le_of_lt hhi⟩
    exact Set.disjoint_left.mp (hJ.2 k) hmem hmu_spec

end OMA.Arxiv210613129Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_13129.main := by
  exact ⟨OMA.Arxiv210613129Proof.maximal_delta, OMA.Arxiv210613129Proof.maximal_gamma⟩
