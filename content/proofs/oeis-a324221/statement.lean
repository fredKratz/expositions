import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Relation
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.SetTheory.Cardinal.Finite

/-!
# OEIS A324221: Barker's generating function and recurrence, and Mathar's formula

Source: https://oeis.org/A324221, revision 23 (June 2, 2025), Natan Arie Consigli.
The term a(n), for n >= 0 (offset 0), is the number of connected 2n-regular loopless
multigraphs with five nodes, counted up to isomorphism; a(0) = 0. A multigraph on the nodes
Fin 5 is a symmetric matrix of edge multiplicities with zero diagonal. It is 2n-regular when every row sums to 2n, and
connected when the pairs of positive multiplicity join every two nodes. Two such graphs are
isomorphic when a relabeling of the nodes carries one multiplicity matrix onto the other.
The entry states three conjectures: Colin Barker's generating function, Barker's order 12
recurrence for n > 11, and R. J. Mathar's formula with A056594 (period 4: 1, 0, -1, 0),
A049347 (period 3: 1, -1, 0) and A181983 (k-th term (-1)^(k+1) k), each with offset 0.
Credit: Sarkis Avetisyan, Vynet (@vynet-ai). Mathematics with GPT-6.2 Sol and other OpenAI models, formalized and checked with Claude.
-/

namespace OMA.S_oeis_a324221

open PowerSeries

/-- A connected `2n`-regular loopless multigraph on the labeled nodes `Fin 5`,
given by its matrix of edge multiplicities. -/
structure Graph5 (n : ℕ) where
  mult : Fin 5 → Fin 5 → ℕ
  symm : ∀ i j, mult i j = mult j i
  loopless : ∀ i, mult i i = 0
  regular : ∀ i, ∑ j, mult i j = 2 * n
  connected : ∀ i j, Relation.ReflTransGen (fun a b => 0 < mult a b) i j

/-- Two labeled graphs are isomorphic when a relabeling of the nodes carries one onto the other. -/
def Iso {n : ℕ} (G H : Graph5 n) : Prop :=
  ∃ σ : Equiv.Perm (Fin 5), ∀ i j, G.mult i j = H.mult (σ i) (σ j)

/-- The term a(n) of A324221: the number of isomorphism classes. -/
noncomputable def a324221 (n : ℕ) : ℕ := Nat.card (Quot (@Iso n))

/-- A056594, offset 0: period 4, repeat 1, 0, -1, 0. -/
def A056594 (k : ℕ) : ℤ := if k % 4 = 0 then 1 else if k % 4 = 2 then -1 else 0

/-- A049347, offset 0: period 3, repeat 1, -1, 0. -/
def A049347 (k : ℕ) : ℤ := if k % 3 = 0 then 1 else if k % 3 = 1 then -1 else 0

/-- A181983, offset 0: the k-th term is (-1)^(k+1) k. -/
def A181983 (k : ℕ) : ℤ := (-1) ^ (k + 1) * (k : ℤ)

/-- The numerator of Barker's generating function. -/
noncomputable def gfNumerator : PowerSeries ℚ :=
  X * (1 + 3 * X - X ^ 2 + 4 * X ^ 3 - X ^ 4 + 6 * X ^ 5 + 4 * X ^ 7 - X ^ 8 - X ^ 9 + X ^ 10)

/-- The denominator of Barker's generating function. -/
noncomputable def gfDenominator : PowerSeries ℚ :=
  (1 - X) ^ 6 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2)

theorem main :
    PowerSeries.mk (fun n => (a324221 n : ℚ)) = gfNumerator * gfDenominator⁻¹ ∧
    (∀ n : ℕ, n > 11 →
      (a324221 n : ℤ) = 3 * a324221 (n - 1) - 2 * a324221 (n - 2) - a324221 (n - 3) +
        a324221 (n - 4) - 2 * a324221 (n - 5) + 4 * a324221 (n - 6) - 2 * a324221 (n - 7) +
        a324221 (n - 8) - a324221 (n - 9) - 2 * a324221 (n - 10) + 3 * a324221 (n - 11) -
        a324221 (n - 12)) ∧
    (∀ n : ℕ, 1152 * (a324221 n : ℤ) = 6 * (n : ℤ) ^ 5 + 30 * (n : ℤ) ^ 4 + 220 * (n : ℤ) ^ 3 +
      540 * (n : ℤ) ^ 2 + 1143 * (n : ℤ) - 353 + 72 * A056594 n + 128 * A049347 n +
      153 * A181983 (n + 1)) := by
  sorry

end OMA.S_oeis_a324221
