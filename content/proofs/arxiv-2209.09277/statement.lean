import Mathlib

/-!
# Box-ball systems and RSK recording tableaux

Source: https://arxiv.org/abs/2209.09277
Credit: @faddat

The abstract speaks of the conjecture that every permutation on n objects reaches steady
state after at most n - 3 BBS moves. In the paper this is attributed to
the earlier paper cited there as [DGGRS23] (its Conjecture 1.1, quoted as
Conjecture 7.2), where it is stated for n at least 5: the steady-state time of a permutation
in S_n is at most n - 3. (For n = 3 the bound n - 3 = 0 fails, namely for 1 3 2 and 2 3 1, so the
hypothesis n >= 5 of the source is kept; by brute force the bound also holds for n = 4.)

Definitions, following Section 2 of the paper.

* A box-ball configuration has boxes indexed by the integers and balls 1, ..., n, each in its
  own box. We record it by the injective map `pos : Fin n → ℤ` sending a ball to its box
  (ball number b of the paper is `b - 1 : Fin n`; only the order of the labels matters).
* The configuration of a permutation w in one-line form w(1) ... w(n) has ball w(i) in
  box i, so ball b sits in box w⁻¹(b): this is `initial w`.
* One BBS move: the balls take turns, beginning with the smallest-numbered ball, each jumping
  to the first empty box to its right. `jump pos i` moves ball i to the least box strictly to
  the right of its box that contains no ball (this set of integers is nonempty and bounded
  below, so `sInf` is a genuine minimum), and `move` performs the jumps for i = 0, 1, ..., n-1
  in this order.
* An increasing run of a configuration is a maximal contiguous (no empty box in between)
  increasing sequence of balls. A soliton is an increasing run that is preserved by all
  subsequent BBS moves, and a configuration is in steady state if every ball is contained in a
  soliton, i.e. if the increasing runs of the configuration are increasing runs of every later
  configuration. Two configurations have the same increasing runs iff they have the same
  relation `Link`, where `Link pos a b` says that b sits in the box immediately to the right
  of a and a < b (the runs are exactly the maximal chains of this relation). Hence
  `SteadyState pos` says that `Link` is the same after any number of moves. By construction,
  once a configuration is in steady state it stays in steady state.
* The steady-state time of w is the least t such that the configuration after t moves is in
  steady state. So the steady-state time is at most n - 3 iff the configuration after n - 3
  moves is in steady state, which is the statement below.

Sanity check (brute force over all permutations): the maximum steady-state time is
2, 3, 4, 5 for n = 5, 6, 7, 8, attained by 5, 16, 35, 64 permutations, in agreement with the
paper (its result 7.1: exactly the permutations whose recording tableau is a specific tableau of
shape (n-3, 2, 1)).
-/

namespace OMA.S_arxiv_2209_09277

/-- Ball `i` jumps to the first empty box to the right of its current box. -/
noncomputable def jump {n : ℕ} (pos : Fin n → ℤ) (i : Fin n) : Fin n → ℤ :=
  Function.update pos i (sInf {z : ℤ | pos i < z ∧ ∀ j, pos j ≠ z})

/-- One BBS move: balls `0, 1, ..., n-1` jump in this order. -/
noncomputable def move {n : ℕ} (pos : Fin n → ℤ) : Fin n → ℤ :=
  (List.finRange n).foldl jump pos

/-- The configuration of the permutation `w`: ball `w i` sits in box `i`. -/
def initial {n : ℕ} (w : Equiv.Perm (Fin n)) : Fin n → ℤ :=
  fun b => ((w.symm b : ℕ) : ℤ)

/-- Ball `b` is immediately to the right of ball `a` and larger: consecutive in a run. -/
def Link {n : ℕ} (pos : Fin n → ℤ) (a b : Fin n) : Prop :=
  a < b ∧ pos b = pos a + 1

/-- Steady state: the increasing runs are preserved by all subsequent moves. -/
def SteadyState {n : ℕ} (pos : Fin n → ℤ) : Prop :=
  ∀ (s : ℕ) (a b : Fin n), Link (move^[s] pos) a b ↔ Link pos a b

/-- Every permutation of n >= 5 objects reaches steady state after at most n - 3 BBS moves. -/
theorem main :
    ∀ (n : ℕ) (hn : 5 ≤ n) (w : Equiv.Perm (Fin n)),
   
    SteadyState (move^[n - 3] (initial w)) := by
  sorry

end OMA.S_arxiv_2209_09277
