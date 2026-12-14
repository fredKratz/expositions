import Mathlib

namespace OMA.S_arxiv_2608_09183

/-- A nontrivial partition of the ambient dimension by block multiplicities. -/
def BlockType (n : ℕ) (b : ℕ → ℕ) : Prop :=
  2 ≤ n ∧ b 0 = 0 ∧ (∀ i, n ≤ i → b i = 0) ∧
    ∑ i ∈ Finset.range n, i * b i = n

/-- Gaussian factorial, in the variable for one Schubert inversion. -/
noncomputable def qFact (n : ℕ) : Polynomial ℚ :=
  ∏ d ∈ Finset.Icc 2 n, Polynomial.cyclotomic d ℚ ^ (n / d)

/-- Denominator of the Gaussian multinomial giving the graded Betti numbers. -/
noncomputable def denominator (n : ℕ) (b : ℕ → ℕ) : Polynomial ℚ :=
  ∏ i ∈ Finset.range n, qFact i ^ b i

/-- Orthogonal summands are represented by their Hermitian projection matrices. -/
def Flag (F : Type) [Ring F] [StarRing F] (n : ℕ) (b : ℕ → ℕ) :=
  let I := (k : Fin n) × Fin (b k)
  {P : I → Matrix (Fin n) (Fin n) F //
    (∀ j, (P j).conjTranspose = P j ∧ P j * P j = P j ∧
      (P j).trace = ((j.1.val : ℕ) : F)) ∧
    (∀ j k, j ≠ k → P j * P k = 0) ∧ ∑ j, P j = 1}

instance flagTopology (F : Type) [Ring F] [StarRing F] [TopologicalSpace F]
    (n : ℕ) (b : ℕ → ℕ) : TopologicalSpace (Flag F n b) := by
  unfold Flag
  infer_instance

theorem main : ∀ (n m : ℕ) (b c : ℕ → ℕ), BlockType n b → BlockType m c →
    qFact n * denominator m c = qFact m * denominator n b →
    Nonempty (Flag ℂ n b ≃ₜ Flag ℂ m c) ∧
    Nonempty (Flag (Quaternion ℝ) n b ≃ₜ Flag (Quaternion ℝ) m c) := by
  sorry

end OMA.S_arxiv_2608_09183
