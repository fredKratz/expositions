import Mathlib

/-!
# Positivity for the homology representation of subword order

Sheila Sundaram, *The reflection representation in the homology of subword
order*, Algebraic Combinatorics 4 (2021), Conjectures 1.1 and 1.2
(Conjectures 1 and 2 in arXiv:2006.13367).

The formulas below use the character computation of §5. For a permutation
fixing m letters, the reflection character has value m - 1. The permutation
character on ordered r-tuples of distinct letters has value m falling r and
Frobenius characteristic h_(n-r) h_1^r, with h_0 = 1.

Source: https://arxiv.org/pdf/2006.13367
Journal: https://doi.org/10.5802/alco.184
-/

namespace OMA.S_arxiv_2006_13367

/-- At x = m - 1 this counts the length-j words containing a prescribed
length-i word as a subsequence on an alphabet of m letters. -/
def step (x : ℤ) (i j : ℕ) : ℤ :=
  if i ≤ j then ∑ a ∈ Finset.range (j - i + 1), (j.choose a : ℤ) * x ^ a else 0

/-- Character polynomial evaluated at x for chains extending a given word
of length i through the listed ranks, in increasing order. -/
def chains (x : ℤ) (i : ℕ) : List ℕ → ℤ
  | [] => 1
  | j :: rest => step x i j * chains x j rest

/-- The reduced top homology character, from rank selection by the signed
sum of chain characters. Its argument is the number of fixed letters minus one. -/
def homologyCharacter (T : Finset ℕ) (x : ℤ) : ℤ :=
  ∑ S ∈ T.powerset, (-1 : ℤ) ^ (T.card - S.card) * chains x 0 (S.sort (· ≤ ·))

/-- Both positivity conjectures for all finite nonempty sets of positive
ranks. The first character decomposes into positive tensor powers of the
reflection representation. After the prescribed sign correction, the second
decomposes into the permutation characters indexed by the indicated hooks. -/
theorem main :
    ∀ (n : ℕ), 2 ≤ n → ∀ T : Finset ℕ, T.Nonempty → (∀ t ∈ T, 0 < t) →
      ∃ (D : ℕ) (c b : ℕ → ℕ), ∀ σ : Equiv.Perm (Fin n),
        let m := (Finset.univ.filter (fun i : Fin n => σ i = i)).card
        let x := (m : ℤ) - 1
        homologyCharacter T x = ∑ j ∈ Finset.Icc 1 D, (c j : ℤ) * x ^ j ∧
        homologyCharacter T x + (-1 : ℤ) ^ T.card * x =
          ∑ r ∈ Finset.Icc 2 n, (b r : ℤ) * (m.descFactorial r : ℤ) := by
  sorry

end OMA.S_arxiv_2006_13367
