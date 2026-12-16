import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Nat.Nth

/-!
# OEIS A319371: wheel orders whose characteristic polynomial has exactly one zero coefficient

Source: https://oeis.org/A319371, revision 37 (September 22, 2025), Pierandrea Formusa, with
https://oeis.org/A004772, revision 93 (March 4, 2025). The wheel graph on k nodes is the graph
built by graphs.WheelGraph(k) of SageMath, the construction in the entry's program: vertex 0 is
joined to every other vertex and the vertices 1, ..., k-1 are joined in a cycle, so k = 1, 2, 3
give the complete graphs K1, K2, K3. The number k is a term when exactly one of the coefficients
of x^0, ..., x^k of the characteristic polynomial det(xI - A) of its adjacency matrix A is zero.
a(n) is the n-th term, from n = 1, and A004772(n) is the n-th number not congruent to 1 mod 4,
from A004772(1) = 0. The claim is the three conjectures of the entry together: a(n) = A004772(n)
for n > 1; the ordinary generating function of a(1), a(2), ... is
x(1+x+x^2+x^4)/((1-x)^2(1+x+x^2)); and a(n) = a(n-1) + a(n-3) - a(n-4) for n > 5.
Credit: Sarkis Avetisyan, Vynet (@vynet-ai). Mathematics with GPT-6.2 Sol and other OpenAI models, formalized and checked with Claude.
-/

namespace OMA.S_oeis_a319371

/-- SageMath's graphs.WheelGraph(k) on the vertices 0, ..., k-1: vertex 0 is joined to every
other vertex and the vertices 1, ..., k-1 are joined in a cycle by add_cycle. Loops and repeated
edges are dropped, so k = 1, 2, 3 give K1, K2, K3. -/
abbrev wheel (k : ℕ) : SimpleGraph (Fin k) :=
  SimpleGraph.fromRel fun i j => i.val = 0 ∨ i.val + 1 = j.val ∨ (i.val = 1 ∧ j.val + 1 = k)

/-- The characteristic polynomial det(x I - A) of the adjacency matrix of the wheel. -/
noncomputable def charPoly (k : ℕ) : Polynomial ℤ := ((wheel k).adjMatrix ℤ).charpoly

/-- The number of zero coefficients among those of x^0, ..., x^k. -/
noncomputable def zeroCount (k : ℕ) : ℕ :=
  ((Finset.range (k + 1)).filter fun d => (charPoly k).coeff d = 0).card

/-- k is a term when exactly one of those coefficients is zero. -/
def IsTerm (k : ℕ) : Prop := zeroCount k = 1

/-- a(n), n >= 1: the n-th term. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsTerm (n - 1)

/-- A004772(n), n >= 1: the n-th number not congruent to 1 mod 4, starting from 0. -/
noncomputable def A004772 (n : ℕ) : ℕ := Nat.nth (fun j => j % 4 ≠ 1) (n - 1)

theorem main :
    (∀ n : ℕ, 1 < n → a n = A004772 n) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) =
      PowerSeries.X * (1 + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 4) *
        ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2))⁻¹ ∧
    (∀ n : ℕ, 5 < n → (a n : ℤ) = a (n - 1) + a (n - 3) - a (n - 4)) := by
  sorry

end OMA.S_oeis_a319371
