import Mathlib

/-!
# OEIS A370237: number of genus 3 partitions of the n-set

Source: https://oeis.org/A370237
Credit: Sudharsan Rajendiran

A370237(n) (offset 8) is the number of genus 3 partitions of an `n`-element set (Coquereaux and Zuber,
Counting partitions by genus). The entry conjectures the closed form
`a(n) = (1/(2^13 3^4 5 7)) (35n^6 - 819n^5 + 7589n^4 - 36009n^3 + 93464n^2 - 129060n + 95040) /
((2n-11)(2n-9)(2n-7)(2n-5)(2n-3)(2n-1)) (1/(n-8)!) (2n)!/n!`, for `n ≥ 8`, stated here as an identity
in `ℚ`. (The conjectured e.g.f. in the entry is derived from this formula and is not stated separately.)

Conventions: a partition `P` of `{0, ..., n-1}` is a `Finpartition` of `Finset.univ : Finset (Fin n)`.
Its genus `g` is defined by `#blocks(P) + #cycles(α⁻¹ γ) = n + 1 - 2g`, where `α` is the permutation
whose cycles are the blocks of `P`, each traversed in increasing order, and `γ` is the cycle
`i ↦ i + 1 mod n` (`finRotate n`). Here `α⁻¹ j` is the previous element of the block of `j`
(the largest smaller element, or the largest element of the block if `j` is its minimum). The cycles of
the bijection `f = α⁻¹ ∘ γ` are counted by their minimal elements: the `i` with `i ≤ f^[k] i` for all `k`.
-/

namespace OMA.S_oeis_a370237

/-- The cyclic predecessor of `j` in the block `B`: the largest element of `B` smaller than `j`,
or the largest element of `B` if there is none. -/
def prevIn {n : ℕ} (B : Finset (Fin n)) (j : Fin n) : Fin n :=
  if h : (B.filter (· < j)).Nonempty then (B.filter (· < j)).max' h
  else if h' : B.Nonempty then B.max' h' else j

/-- The map `α⁻¹ ∘ γ` for the partition `P`. -/
def f {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) (i : Fin n) : Fin n :=
  prevIn (P.part (finRotate n i)) (finRotate n i)

open Classical in
/-- The number of cycles of `α⁻¹ ∘ γ`, counted by their minimal elements. -/
noncomputable def numCycles {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) : ℕ :=
  (Finset.univ.filter fun i : Fin n => ∀ k : ℕ, i ≤ (f P)^[k] i).card

/-- A370237(n): the number of partitions of `Fin n` of genus 3, i.e. with
`#blocks + #cycles(α⁻¹ γ) + 2 * 3 = n + 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  {P : Finpartition (Finset.univ : Finset (Fin n)) | P.parts.card + numCycles P + 2 * 3 = n + 1}.ncard

theorem main :
    ∀ n : ℕ, 8 ≤ n →
      (a n : ℚ) =
        (1 / (2 ^ 13 * 3 ^ 4 * 5 * 7)) *
          ((35 * (n : ℚ) ^ 6 - 819 * n ^ 5 + 7589 * n ^ 4 - 36009 * n ^ 3 + 93464 * n ^ 2
              - 129060 * n + 95040) /
            ((2 * n - 11) * (2 * n - 9) * (2 * n - 7) * (2 * n - 5) * (2 * n - 3) * (2 * n - 1))) *
          (1 / ((n - 8).factorial : ℚ)) * (((2 * n).factorial : ℚ) / (n.factorial : ℚ)) := by
  sorry

end OMA.S_oeis_a370237
