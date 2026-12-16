import Mathlib

/-!
# Asymptotics of Sums

Source: https://math.stackexchange.com/questions/2003625/asymptotics-of-sums
Credit: @marcusbuffett

The question: let a_1 < a_2 < ... be an increasing sequence of integers and let g be an
increasing function such that, as x tends to infinity,

  sum over the n with a_n <= x of g(x / a_n)  ~  x * (sum over the n with a_n <= x of 1 / a_n).

Must g(x) = O(x)? (The asker asks whether the converse they argue for the case a_n = n holds for
every such sequence.) The asker's edit fixes the meaning of f1 ~ f2: f1(x) / f2(x) tends to 1,
which is Mathlib's `IsEquivalent` here, since the right-hand side is positive for x >= a_1.

Conventions used in this translation:
* the sequence is indexed from 0, so it is `a 0 < a 1 < ...`; its terms are positive integers
  (needed for x / a_n), stated as `0 < a 0`;
* g is a real function on the reals and increasing is read as strictly increasing (`StrictMono`);
  the non-strict reading has a weaker hypothesis, so it is the stronger claim;
* the asymptotics are taken as the real variable x tends to +infinity, and O(x) is
  `g =O[atTop] (fun x => x)`;
* for a strictly increasing sequence of positive integers a_n >= n + 1, so every index n with
  a_n <= x satisfies n <= floor x; `idx a x` is therefore exactly the finite set of n with a_n <= x.
-/

open Filter Asymptotics

namespace OMA.S_mse_2003625

/-- The indices `n` with `a n ≤ x` (all of them lie below `⌊x⌋₊ + 1` when `a` is a strictly
increasing sequence of positive integers). -/
noncomputable def idx (a : ℕ → ℕ) (x : ℝ) : Finset ℕ :=
  (Finset.range (⌊x⌋₊ + 1)).filter (fun n => (a n : ℝ) ≤ x)

/-- If `g` is increasing and `∑_{a_n ≤ x} g(x / a_n) ~ x ∑_{a_n ≤ x} 1 / a_n` as `x → ∞`,
then `g(x) = O(x)`, for every increasing sequence of positive integers `a`. -/
theorem main :
    ∀ a : ℕ → ℕ, StrictMono a → 0 < a 0 →
    ∀ g : ℝ → ℝ, StrictMono g →
      ((fun x : ℝ => ∑ n ∈ idx a x, g (x / (a n : ℝ))) ~[atTop]
        (fun x : ℝ => x * ∑ n ∈ idx a x, 1 / (a n : ℝ))) →
      g =O[atTop] (fun x : ℝ => x) := by
  sorry

end OMA.S_mse_2003625
