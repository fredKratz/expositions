import Mathlib

/-!
# Knill: the connection matrix dominates its inverse in the weak Loewner order

Source: Oliver Knill, *Remarks about Connection and Dirac matrices*,
https://arxiv.org/abs/2601.18071 (v2, 29 July 2026).

Abstract: "We conjecture that L always dominates both D and g = L^{-1} in a weak Loewner
sense." Section 1.6: "We suspect that L ≥ D in a weak Loewner sense, meaning that the
eigenvalues λ_j of L and the eigenvalues μ_j of D satisfy Σ_{j=1}^k λ_j ≥ Σ_{j=1}^k μ_j for
all k. We also see that L weakly Loewner dominates its inverse g. These are open questions."
Section 10, Question A: "Is it true that L ≥ D or L ≥ g in the weak Loewner order?"

This file states the part about g = L^{-1}: for every finite abstract simplicial complex G,
S_k(g) ≤ S_k(L) for all 1 ≤ k ≤ n. (The part about D is Conjecture 1 of the paper and is
not stated here.)

Formalization notes.
* Section 1.1: G is a finite abstract simplicial complex with n sets, that is a finite set
  of non-empty finite sets closed under taking non-empty subsets (`IsComplex`). Vertices
  are natural numbers; every finite complex is isomorphic to one of these.
* The n sets of G are listed without repetition as `c 0, ..., c (n-1)` (`c` injective with
  image G), and matrices are indexed by `Fin n` in that order. Spectra do not depend on
  the order.
* Section 1.1: the connection matrix is L(x,y) = 1 if x ∩ y is non-empty and 0 else
  (`conn c`), a real symmetric matrix; g is its matrix inverse `(conn c)⁻¹` (L is
  unimodular, as the paper recalls, so this is the genuine inverse).
* Section 5.1: for a self-adjoint A with eigenvalues λ_1 ≥ ... ≥ λ_n, S_k(A) = λ_1 + ... + λ_k,
  and A ≤ B in the weak Loewner order means S_k(A) ≤ S_k(B) for all 1 ≤ k ≤ n. In Mathlib,
  `IsHermitian.eigenvalues₀` lists the eigenvalues in decreasing order (it is antitone), so
  `specSum A k` is S_k(A). The value 0 for a non-Hermitian matrix is never used, since L and
  g are symmetric.
-/

namespace OMA.S_arxiv_2601_18071

open Matrix

/-- A finite abstract simplicial complex: non-empty sets, closed under non-empty subsets. -/
def IsComplex (G : Finset (Finset ℕ)) : Prop :=
  (∀ x ∈ G, x.Nonempty) ∧ ∀ x ∈ G, ∀ y : Finset ℕ, y.Nonempty → y ⊆ x → y ∈ G

/-- The connection matrix L(x,y) = 1 if x ∩ y ≠ ∅, else 0, for the sets listed by `c`. -/
noncomputable def conn {n : ℕ} (c : Fin n → Finset ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if (c i ∩ c j).Nonempty then 1 else 0

open scoped Classical in
/-- S_k(A): the sum of the k largest eigenvalues of a real symmetric matrix A. -/
noncomputable def specSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  if h : A.IsHermitian then
    ∑ j : Fin (Fintype.card (Fin n)), if (j : ℕ) < k then h.eigenvalues₀ j else 0
  else 0

/-- L dominates g = L⁻¹ in the weak Loewner order, for every finite simplicial complex. -/
theorem main : ∀ (n : ℕ) (c : Fin n → Finset ℕ), Function.Injective c →
    IsComplex (Finset.univ.image c) →
    ∀ k : ℕ, 1 ≤ k → k ≤ n → specSum (conn c)⁻¹ k ≤ specSum (conn c) k := by
  sorry

end OMA.S_arxiv_2601_18071
