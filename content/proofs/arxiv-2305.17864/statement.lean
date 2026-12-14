import Mathlib.Data.Nat.Choose.Basic

/-!
# Broken k-diamond partition inequalities

Source: https://arxiv.org/abs/2305.17864
Credit: @marcusbuffett

Conjectures 6.2 and 6.1 respectively assert a nonnegative discrete Laguerre
expression above the proposed thresholds and a positive quartic Jensen
invariant for every shift at least 14. We state their refutations.
-/

namespace OMA.S_arxiv_2305_17864

/-- Multiply a truncated coefficient list by `1 + q^step`. -/
def mulOnePlus (step : ℕ) (coeffs : List ℕ) : List ℕ :=
  coeffs.zipWith (· + ·) (List.replicate step 0 ++ coeffs)

/-- For positive `step`, multiply by `(1 - q^step)⁻¹` to the same precision.
For each input coefficient `a_j` the output is `b_j = a_j + b_(j-step)`.
The two lists hold the last `step` output coefficients in queue order. -/
def mulGeometric (step : ℕ) (coeffs : List ℕ) : List ℕ :=
  collect coeffs (List.replicate step 0) []
where
  collect (coeffs lag pending : List ℕ) : List ℕ :=
    match coeffs with
    | [] => []
    | a :: rest =>
      let b := a + lag.headD 0
      let pending := b :: pending
      match lag.drop 1 with
      | [] => b :: collect rest pending.reverse []
      | next :: lag => b :: collect rest (next :: lag) pending

/-- Coefficients through degree `bound` of the paper's Euler product.
Cancel `1 - q^(2*i)` against one denominator factor `1 - q^i`,
and `1 - q^((2*k+1)*i)` against `1 - q^(2*(2*k+1)*i)`.
The remaining factors are `(1 - q^i)⁻²` at every positive `i`
and `1 + q^i` at the indices not divisible by `2*k+1`. -/
def brokenDiamondCoeffs (k bound : ℕ) : List ℕ :=
  (List.range bound).foldl (fun coeffs i =>
    let step := i + 1
    let coeffs := mulGeometric step (mulGeometric step coeffs)
    if step % (2 * k + 1) = 0 then coeffs else mulOnePlus step coeffs)
    (1 :: List.replicate bound 0)

/-- Twice the Laguerre expression in equation (1.2), using exact integers. -/
def twiceLaguerre (k m n : ℕ) : ℤ :=
  let values := brokenDiamondCoeffs k (n + 2 * m)
  ((List.range (2 * m + 1)).map fun i =>
    (-1 : ℤ) ^ (m + i) * (Nat.choose (2 * m) i : ℤ) *
      (values[n + i]?.getD 0 : ℤ) * (values[n + 2 * m - i]?.getD 0 : ℤ)).sum

/-- The table in Conjecture 6.2, indexed by `m - 1`. -/
def laguerreThreshold (k m : ℕ) : ℕ :=
  let values : List ℕ :=
    if k = 1 then [1, 12, 53, 132, 251, 420, 639, 912, 1245, 1636, 2091, 2612, 3201, 3858]
    else [1, 10, 45, 106, 211, 354, 539, 774, 1059, 1398, 1781, 2240, 2749, 3318]
  values[m - 1]?.getD 0

def Conjecture62 : Prop :=
  ∀ k m n : ℕ, (k = 1 ∨ k = 2) → 1 ≤ m → m ≤ 14 →
    laguerreThreshold k m ≤ n → 0 ≤ twiceLaguerre k m n

/-- The expression `A^3 - 27*B^2` in Conjecture 6.1. -/
def quarticInvariant (k n : ℕ) : ℤ :=
  let values := brokenDiamondCoeffs k (n + 4)
  let a (i : ℕ) : ℤ := values[n + i]?.getD 0
  let A := a 0 * a 4 - 4 * a 1 * a 3 + 3 * (a 2)^2
  let B := -a 0 * a 2 * a 4 + (a 2)^3 + a 0 * (a 3)^2 +
    (a 1)^2 * a 4 - 2 * a 1 * a 2 * a 3
  A^3 - 27 * B^2

def Conjecture61 : Prop :=
  ∀ k n : ℕ, (k = 1 ∨ k = 2) → 14 ≤ n → 0 < quarticInvariant k n

theorem main : ¬ Conjecture62 ∧ ¬ Conjecture61 := by
  sorry

end OMA.S_arxiv_2305_17864
