import Mathlib

/-!
# Local relations for the S-polynomial at positive integer squares

Source: https://arxiv.org/abs/1805.00575, the existence assertion of Conjecture 6.27.
Credit: @marcusbuffett

A tangle with no internal edges is encoded by the permutation of its
boundary sites given by the cyclic order at each vertex. Vertices of degree
one vanish, so the basis is given by permutations with no fixed points
by Lemma 6.11.
The pairing below uses the trace-preserving Brauer evaluation of Theorem
6.6 at loop value n, hence S-polynomial parameter n². A double strand
carries the matrix space, and the edge projector is
E_ab ↦ E_ab - δ_ab I/n. The trace tensor joins the two matrix indices
around each cyclic vertex. The factor from the vertex and edge conventions
is n to the power d minus the total number of cycles of the two
permutations. At positive n this is a nonzero rescaling of the pairing
and its rows and columns, so it preserves degeneracy.
-/

open scoped BigOperators

noncomputable section

namespace OMA.S_arxiv_1805_00575

abbrev Tangle (d : ℕ) := {σ : Equiv.Perm (Fin d) // ∀ i, σ i ≠ i}

def edgeMatrix (n : ℕ) (a b : Fin n) : Matrix (Fin n) (Fin n) ℝ := fun u v =>
  (if u = a ∧ v = b then 1 else 0) -
    (if a = b ∧ u = v then (n : ℝ)⁻¹ else 0)

def vertexTensor {d n : ℕ} (σ : Equiv.Perm (Fin d))
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ x : Fin d → Fin n, ∏ i, B i (x i) (x (σ i))

def tensorPairing {d : ℕ} (n : ℕ) (σ τ : Tangle d) : ℝ :=
  ∑ a : Fin d → Fin n, ∑ b : Fin d → Fin n,
    vertexTensor σ.val (fun i => edgeMatrix n (a i) (b i)) *
      vertexTensor τ.val (fun i => edgeMatrix n (a i) (b i))

def vertexScale {d : ℕ} (n : ℕ) (σ : Tangle d) : ℝ :=
  ((n : ℝ) ^ σ.val.cycleFactorsFinset.card)⁻¹

def pairing {d : ℕ} (n : ℕ) (σ τ : Tangle d) : ℝ :=
  (n : ℝ) ^ d * vertexScale n σ * vertexScale n τ * tensorPairing n σ τ

/-- At Q = n² there is an additional local relation on n+1 boundary edges. -/
theorem main : ∀ n : ℕ, 0 < n →
    ∃ c : Tangle (n + 1) → ℝ, c ≠ 0 ∧
      ∀ τ : Tangle (n + 1), ∑ σ, c σ * pairing n σ τ = 0 := by sorry

end OMA.S_arxiv_1805_00575
