import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Logic.Function.Iterate

/-!
# The critical exponent function (MathOverflow 376516), Q2

Source: Alessandro Della Corte, [MathOverflow question 376516](https://mathoverflow.net/questions/376516/the-critical-exponent-function).
See also Corona and Della Corte, [*The critical exponent functions*](https://doi.org/10.5802/crmath.286),
Definition 43 and §6.
-/

namespace OMA.S_mo_376516

/-- The fractional base-`b` digits, with indexing starting at zero and the terminating
expansion chosen where available. At `x = 1` this gives all zero fractional digits;
using all `b-1` digits instead gives the same reciprocal critical exponent (zero). -/
noncomputable def digit (b : ℕ) (x : ℝ) (i : ℕ) : ℤ :=
  (⌊x * (b : ℝ) ^ (i + 1)⌋ : ℤ) % (b : ℤ)

/-- The length-`len` factor at position `start` has period `p`. A word of
length `len` with period `p` is a `len/p`-power of its prefix of length `p`. -/
def HasPeriod {A : Type*} (w : ℕ → A) (start len p : ℕ) : Prop :=
  0 < p ∧ p ≤ len ∧ ∀ i : ℕ, i + p < len → w (start + i) = w (start + i + p)

/-- The reciprocal of the critical exponent of the base-`b` digit sequence:
take the infimum of the reciprocal exponents `p/len`. Unbounded exponents
give infimum zero. -/
noncomputable def kappaBase (b : ℕ) (x : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ start len p : ℕ, HasPeriod (digit b x) start len p ∧
    r = (p : ℝ) / (len : ℝ)}

/-- The pointwise supremum of the base-specific functions, over all bases at least 2.
Only its values on the unit interval are used in the questions. -/
noncomputable def kappa (x : ℝ) : ℝ :=
  ⨆ b : ℕ, kappaBase (b + 2) x

/-- Q2 (fixed point): is there a nonzero fixed point in the unit interval? -/
theorem main : ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ kappa x = x := by
  sorry

/-- Q2 (periodic point): is there a nonzero periodic point in the unit interval?
Period one is allowed. -/
def HasNonzeroPeriodicPoint : Prop :=
  ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ ∃ m : ℕ, 0 < m ∧ (kappa^[m]) x = x

end OMA.S_mo_376516
