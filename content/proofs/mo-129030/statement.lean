import Mathlib

/-!
# How do we recognize a Markov partition?

Source: https://mathoverflow.net/questions/129030
Credit: @lucataco

The question (asked by Jim Belk) fixes the following definitions. Let `φ : ℝ^m → ℝ^m` be a `C^1`
map, let `J ⊆ ℝ^m` be compact, and suppose `φ(J) = J`. The map `φ` is expanding on `J` if there
is an `n ∈ ℕ` with `‖D[φ^n]_x(v)‖ > ‖v‖` for all `x ∈ J` and all nonzero `v`. A topological
partition of `J` is a finite collection `U_1, …, U_k` of (relatively) open, disjoint subsets of
`J` whose closures cover `J`. It is a Markov partition if

  (1) for each `i` and `j`, either `φ(U_i) ∩ U_j = ∅` or `U_j ⊆ φ(U_i)`;
  (2) for every sequence `i_0, i_1, i_2, …` the intersection of the sets
      `φ^{-k}(closure of U_{i_k})`, `k ≥ 0`, contains at most one point.

The question asks, in general, for theorems that show that a given topological partition is
Markov, and then precisely: suppose that a partition satisfies condition (1), and that `φ` is
expanding on `J` and one-to-one on the closure of each `U_i`. Does it follow that
`U_1, …, U_k` satisfies condition (2)? If not, what extra hypotheses are required?

Status on the page: there are two answers, neither accepted. Anthony Quas (answer 129049) gives a
sufficient criterion (a uniform local expansion estimate together with cylinder sets of small
diameter) and observes that the smallness of the cylinder sets is also necessary. Jörg
Neunhäuserer (answer 129987) says that one usually proves that the local inverse maps are
contractions on the elements of the partition. Neither answer says whether the implication asked
about holds, and the page contains no counterexample. The argument submitted with this statement
is ours, and it shows that the implication fails.

What `main` states: the implication asked about, in the affirmative reading, for all `m`, `φ`,
`J`, `k` and `U_1, …, U_k`.

Conventions and encoding.
* `ℝ^m` is `EuclideanSpace ℝ (Fin m)` with the Euclidean norm, `C^1` is `ContDiff ℝ 1`, and
  `φ(J) = J` is `φ '' J = J`.
* `Expanding φ J` is the definition of the question, with `D[φ^n]_x` the Fréchet derivative
  `fderiv ℝ (φ^[n]) x` of the `n`-th iterate (the question writes `v ∈ ℝ^n`, a slip for `ℝ^m`).
  Here `n` ranges over all natural numbers; `n = 0` can never satisfy the inequality, so it does
  not matter whether `ℕ` is taken to contain `0`.
* `IsTopPartition J U`: each `U i` is of the form `O ∩ J` with `O` open (a relatively open subset
  of `J`), distinct pieces are disjoint, and `J` is contained in the union of the closures. As
  in the question, nothing else is required of the pieces.
* Condition (1) is stated verbatim; one-to-one on the closure is `Set.InjOn φ (closure (U i))`.
* Condition (2): for every sequence `s : ℕ → Fin k` the set `⋂ n, (φ^n)⁻¹(closure (U (s n)))`
  has at most one point (`Set.Subsingleton`). As in the question the sequence is arbitrary, the
  closures are closures in `ℝ^m` (the same as closures in `J`, since `J` is closed), and the
  preimages are taken in `ℝ^m` (the term `n = 0` confines the intersection to `J` anyway).

Not stated here: the open-ended parts of the question (which theorems can be cited, and which
extra hypotheses would make the implication true), and the special case mentioned at the end
(`J` the connected Julia set of a hyperbolic rational map and each `U_i` connected), which the
question offers only as optional extra information.
-/

namespace OMA.S_mo_129030

/-- `ℝ^m` with its Euclidean norm. -/
abbrev E (m : ℕ) : Type := EuclideanSpace ℝ (Fin m)

/-- `φ` is expanding on `J`: there is an `n` such that `‖D[φ^n]_x (v)‖ > ‖v‖` for all `x ∈ J`
and all nonzero `v`. -/
def Expanding {m : ℕ} (φ : E m → E m) (J : Set (E m)) : Prop :=
  ∃ n : ℕ, ∀ x ∈ J, ∀ v : E m, v ≠ 0 → ‖v‖ < ‖fderiv ℝ (φ^[n]) x v‖

/-- `U_1, …, U_k` is a topological partition of `J`: relatively open, pairwise disjoint subsets
of `J` whose closures cover `J`. -/
def IsTopPartition {m k : ℕ} (J : Set (E m)) (U : Fin k → Set (E m)) : Prop :=
  (∀ i, ∃ O : Set (E m), IsOpen O ∧ U i = O ∩ J) ∧
    (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
      J ⊆ ⋃ i, closure (U i)

theorem main :
    ∀ (m : ℕ) (φ : E m → E m) (J : Set (E m)) (k : ℕ) (U : Fin k → Set (E m)),
      ContDiff ℝ 1 φ → IsCompact J → φ '' J = J → Expanding φ J → IsTopPartition J U →
      (∀ i j, φ '' U i ∩ U j = ∅ ∨ U j ⊆ φ '' U i) →
      (∀ i, Set.InjOn φ (closure (U i))) →
        ∀ s : ℕ → Fin k, (⋂ n, φ^[n] ⁻¹' closure (U (s n))).Subsingleton := by
  sorry

end OMA.S_mo_129030
