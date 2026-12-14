import Mathlib

/-!
# Real-rootedness of stack-sorting descent polynomials

Source: https://arxiv.org/abs/2102.11836
Credit: Sudharsan Rajendiran

West's stack-sorting map `s` is defined on words of distinct numbers by `s(empty) = empty` and
`s(L m R) = s(L) s(R) m`, where `m` is the largest entry. For a permutation `π`, consider the
descent polynomial of its stack-sorting preimages, the sum of `x^(des(σ) + 1)` over all
permutations `σ` with `s(σ) = π`. Conjecture 1.1 of the paper (Defant; restated and reformulated in
terms of nestohedra in Fertilitopes, 2021): for each permutation `π` this polynomial has only real
roots.

Conventions: a permutation of size `n` is `σ : Equiv.Perm (Fin n)`, written as the word
`σ(0) σ(1) ... σ(n-1)` of natural numbers; `s` is computed by structural recursion with fuel equal to
the length of the word, which suffices since both parts `L` and `R` are shorter. `des(σ)` is the
number of `i < n - 1` with `σ(i) > σ(i+1)`. The polynomial is in `ℝ[X]`; we require it to be nonzero
(i.e. `π` has at least one preimage, otherwise the sum is empty), and real-rooted means that every
complex root has imaginary part zero.
-/

namespace OMA.S_arxiv_2102_11836

/-- West's stack-sorting map with fuel: `s(L m R) = s(L) s(R) m` with `m` the maximum entry. -/
def stackSort : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, x :: t =>
    let m := (x :: t).foldr max 0
    stackSort f ((x :: t).takeWhile (fun y => y != m)) ++
      stackSort f (((x :: t).dropWhile (fun y => y != m)).drop 1) ++ [m]

/-- The one-line word of a permutation. -/
def word {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn (fun i => (σ i : ℕ))

/-- The number of descents of a permutation. -/
def des {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.range (n - 1)).filter (fun i => (word σ).getD (i + 1) 0 < (word σ).getD i 0)).card

/-- The descent polynomial of the stack-sorting preimages of `π`. -/
noncomputable def fertPoly (n : ℕ) (π : Equiv.Perm (Fin n)) : Polynomial ℝ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => stackSort n (word σ) = word π),
    Polynomial.X ^ (des σ + 1)

theorem main :
    ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), fertPoly n π ≠ 0 →
      ∀ z : ℂ, Polynomial.aeval z (fertPoly n π) = 0 → z.im = 0 := by
  sorry

end OMA.S_arxiv_2102_11836
