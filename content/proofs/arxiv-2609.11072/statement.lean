import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace OMA.S_arxiv_2609_11072

noncomputable section

open scoped BigOperators

/-- Recursively sum over strictly decreasing positive indices
below the given bound. The empty product has weight one. -/
def nestedSum : List ℕ → ℕ → ℚ
  | [], _ => 1
  | k :: ks, bound =>
    ∑ t ∈ (Finset.range bound).erase 0, nestedSum ks t / (t : ℚ) ^ k

def polylogCoeff (weights : List ℕ) (n : ℕ) : ℚ :=
  match weights with
  | [] => 0
  | k :: ks => if n = 0 then 0 else nestedSum ks n / (n : ℚ) ^ k

/-- Dividing the depth-d polylogarithm by X^d shifts its coefficients. -/
def normalizedPolylog (weights : List ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => polylogCoeff weights (n + weights.length))

def cauchyCoeff (j : ℕ) (weights : List ℕ) (ell n : ℕ) : ℚ :=
  PowerSeries.coeff n
    (((1 - PowerSeries.X : PowerSeries ℚ) ^ j)⁻¹ *
      ((normalizedPolylog weights)⁻¹) ^ ell)

def multipleZeta (weights : List ℕ) : ℝ :=
  ∑' n : ℕ, (polylogCoeff weights n : ℝ)

/-- Conjecture 1.3 on the eventual signs and zeta lower bound for the
trivariate Cauchy numbers defined by equation (8). -/
theorem main :
    ∀ (k : ℕ) (ks : List ℕ) (j ell : ℕ),
      0 < k → (∀ e ∈ ks, 0 < e) → 0 < j → 0 < ell →
      (∃ N : ℕ, ∀ n ≥ N,
        cauchyCoeff 0 (k :: ks) ell n < 0 ∧ 0 < cauchyCoeff j (k :: ks) ell n) ∧
      (1 < k → ∃ N : ℕ, ∀ n ≥ N,
        (Nat.choose (n + j - 1) n : ℝ) / multipleZeta (k :: ks) ^ ell <
          (cauchyCoeff j (k :: ks) ell n : ℝ)) := by
  sorry

end

end OMA.S_arxiv_2609_11072
