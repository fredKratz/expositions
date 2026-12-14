import OMAStatements.S_arxiv_2601_18071
import Mathlib

/-!
Disproof of the part of Knill's conjecture (arXiv 2601.18071) that L dominates g = L^-1 in
the weak Loewner order.

The complex: the 2-skeleton of the complete graph K5 with the edge 01 removed, that is the
5 vertices, the 9 edges other than 01 and the 7 triangles not containing both 0 and 1:
n = 21 sets. The inverse g of its connection matrix L is the explicit integer matrix `gz`
(checked by `lz * gz = 1`). At k = n the spectral sums are traces: S_21(L) = tr L = 21,
while S_21(g) = tr g = 27. (Numerically S_k(g) > S_k(L) already for every k from 2 to 21.)
-/

namespace OMA.Knill2601Disproof

open OMA.S_arxiv_2601_18071 Matrix

/-- The 21 sets of the complex. -/
def cs : Fin 21 → Finset ℕ := ![{0}, {1}, {2}, {3}, {4}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}, {0, 2, 3}, {0, 2, 4}, {0, 3, 4}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4}, {2, 3, 4}]

/-- The connection matrix of the complex, over the integers. -/
def lz : Matrix (Fin 21) (Fin 21) ℤ := Matrix.of fun i j => if (cs i ∩ cs j).Nonempty then 1 else 0

/-- Its inverse. -/
def gz : Matrix (Fin 21) (Fin 21) ℤ := Matrix.of ![
    ![1, 0, 1, 1, 1, -1, -1, -1, 0, 0, 0, -1, -1, -1, 1, 1, 1, 0, 0, 0, 0],
    ![0, 1, 1, 1, 1, 0, 0, 0, -1, -1, -1, -1, -1, -1, 0, 0, 0, 1, 1, 1, 0],
    ![1, 1, 2, 2, 2, -1, -1, -1, -1, -1, -1, -2, -2, -1, 1, 1, 0, 1, 1, 0, 1],
    ![1, 1, 2, 2, 2, -1, -1, -1, -1, -1, -1, -2, -1, -2, 1, 0, 1, 1, 0, 1, 1],
    ![1, 1, 2, 2, 2, -1, -1, -1, -1, -1, -1, -1, -2, -2, 0, 1, 1, 0, 1, 1, 1],
    ![-1, 0, -1, -1, -1, 1, 1, 1, 0, 0, 0, 1, 1, 0, -1, -1, 0, 0, 0, 0, 0],
    ![-1, 0, -1, -1, -1, 1, 1, 1, 0, 0, 0, 1, 0, 1, -1, 0, -1, 0, 0, 0, 0],
    ![-1, 0, -1, -1, -1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0, 0, 0, 0],
    ![0, -1, -1, -1, -1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, -1, -1, 0, 0],
    ![0, -1, -1, -1, -1, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, -1, 0, -1, 0],
    ![0, -1, -1, -1, -1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, -1, -1, 0],
    ![-1, -1, -2, -2, -1, 1, 1, 0, 1, 1, 0, 2, 1, 1, -1, 0, 0, -1, 0, 0, -1],
    ![-1, -1, -2, -1, -2, 1, 0, 1, 1, 0, 1, 1, 2, 1, 0, -1, 0, 0, -1, 0, -1],
    ![-1, -1, -1, -2, -2, 0, 1, 1, 0, 1, 1, 1, 1, 2, 0, 0, -1, 0, 0, -1, -1],
    ![1, 0, 1, 1, 0, -1, -1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![1, 0, 1, 0, 1, -1, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0],
    ![1, 0, 0, 1, 1, 0, -1, -1, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0],
    ![0, 1, 1, 1, 0, 0, 0, 0, -1, -1, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 1, 1, 0, 1, 0, 0, 0, -1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 1, 0, 1, 1, 0, 0, 0, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 1]]

theorem lz_gz : lz * gz = 1 := by
  decide +kernel

theorem gz_symm : gzᵀ = gz := by
  decide +kernel

theorem gz_trace : gz.trace = 27 := by
  decide +kernel

theorem cs_inj : Function.Injective cs := by
  decide +kernel

theorem cs_complex : IsComplex (Finset.univ.image cs) := by
  have h1 : ∀ x ∈ Finset.univ.image cs, x.Nonempty := by decide +kernel
  have h2 : ∀ x ∈ Finset.univ.image cs, ∀ y ∈ x.powerset, y.Nonempty →
      y ∈ Finset.univ.image cs := by decide +kernel
  exact ⟨h1, fun x hx y hy hyx => h2 x hx y (Finset.mem_powerset.2 hyx) hy⟩

theorem conn_eq : conn cs = lz.map (Int.castRingHom ℝ) := by
  ext i j
  simp only [conn, lz, Matrix.of_apply, Matrix.map_apply]
  split_ifs <;> simp

theorem conn_inv : (conn cs)⁻¹ = gz.map (Int.castRingHom ℝ) := by
  apply Matrix.inv_eq_right_inv
  rw [conn_eq, ← Matrix.map_mul, lz_gz, Matrix.map_one] <;> simp

/-- At k = n the spectral sum of a symmetric matrix is its trace. -/
theorem specSum_top {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    specSum A n = A.trace := by
  classical
  rw [hA.trace_eq_sum_eigenvalues]
  unfold specSum
  rw [dif_pos hA]
  have hj : ∀ j : Fin (Fintype.card (Fin n)), (j : ℕ) < n := fun j => by
    simpa using j.is_lt
  simp only [hj, if_true]
  unfold Matrix.IsHermitian.eigenvalues
  exact (Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _).symm

theorem conn_herm : (conn cs).IsHermitian := by
  rw [conn_eq]
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial, lz, Matrix.of_apply,
    Finset.inter_comm]

theorem inv_herm : (conn cs)⁻¹.IsHermitian := by
  rw [conn_inv]
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial]
  rw [show gz j i = gz i j from congrFun (congrFun gz_symm i) j]

theorem trace_conn : (conn cs).trace = 21 := by
  rw [conn_eq, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.map_apply]
  rw [← map_sum]
  have : (∑ i, lz i i) = 21 := by decide +kernel
  rw [this]; norm_num

theorem trace_inv : ((conn cs)⁻¹).trace = 27 := by
  rw [conn_inv, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.map_apply]
  rw [← map_sum]
  have : (∑ i, gz i i) = 27 := gz_trace
  rw [this]; norm_num

end OMA.Knill2601Disproof

open OMA.Knill2601Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2601_18071.main) := by
  intro h
  have := h 21 cs cs_inj cs_complex 21 (by norm_num) le_rfl
  rw [specSum_top _ inv_herm, specSum_top _ conn_herm, trace_inv, trace_conn] at this
  norm_num at this
