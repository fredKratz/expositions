import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2606_15159

noncomputable def primeAt (i : ℕ) : ℕ := Nat.nth Nat.Prime i

noncomputable def primorial (N : ℕ) : ℕ :=
  ∏ i : Fin N, primeAt i.val

noncomputable def semiprimeAtoms (N : ℕ) : Finset ℕ :=
  ((Finset.univ : Finset (Fin N × Fin N)).filter fun ij => ij.1 < ij.2).image
    (fun ij => primorial N / (primeAt ij.1.val * primeAt ij.2.val))

def IsSubsetSum (A : Finset ℕ) (z : ℤ) : Prop :=
  ∃ S : Finset ℕ, S ⊆ A ∧ z = ((∑ a ∈ S, a : ℕ) : ℤ)

noncomputable def gapFreeFloor (N : ℕ) : ℝ :=
  let P : ℝ := primorial N
  let A := semiprimeAtoms N
  let total : ℝ := ((∑ a ∈ A, a : ℕ) : ℝ)
  sInf {γ : ℝ | ∀ z : ℤ, γ * P ≤ (z : ℝ) → (z : ℝ) ≤ total - γ * P →
    IsSubsetSum A z}

/-- Conjecture 9.1, the normalized gap-free floor tends to zero. -/
theorem main :
    Filter.Tendsto gapFreeFloor Filter.atTop (nhds (0 : ℝ)) := by
  sorry

end OMA.S_arxiv_2606_15159
