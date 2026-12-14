import Mathlib

/-!
# The generating function for OEIS A289587

In the 3 by 3 grid determined by an increasing pair, a cell (i,j) has
index 3i+j. A mesh occurrence requires every shaded cell to be empty.
The two masks in A289587 are 174 and 234. Thomas Scheuerle conjectured
the generating function on December 23, 2025. The common square root is
specified by its square and its constant coefficient.

Sources: https://oeis.org/A289587 and Murray Tannock, *Equivalence
classes of mesh patterns with a dominating pattern*, Appendix B2 (2016).
-/
namespace OMA.S_oeis_a289587

def avoids321 {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ¬ ∃ i j k, i<j ∧ j<k ∧ p k<p j ∧ p j<p i

def cell {n : ℕ} (a b z : Fin n) : ℕ := if z<a then 0 else if z<b then 1 else 2

def occurs {n : ℕ} (mask : ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
  ∃ i j, i<j ∧ p i<p j ∧ ∀ z, z≠i → z≠j →
    mask.testBit (3*cell i j z+cell (p i) (p j) (p z))=false

noncomputable def a (mask n : ℕ) : ℕ :=
  Nat.card {p : Equiv.Perm (Fin n) // avoids321 p ∧ ¬occurs mask p}

open PowerSeries
theorem main : ∃ S : PowerSeries ℚ,
    coeff 0 S=1 ∧ S^2=X^4-2*X^3-5*X^2-2*X+1 ∧
    ∀ m ∈ ({174,234} : Finset ℕ),
      8*X*(1+X)^2*mk (fun n => (a m n : ℚ)) =
        X^4+4*X^3+11*X^2+10*X+3-(X^2+5*X+3)*S := by
  sorry

end OMA.S_oeis_a289587
