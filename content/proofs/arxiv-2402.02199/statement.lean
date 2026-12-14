import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Lattice.Nat

namespace OMA.S_arxiv_2402_02199

/-- The binary alphabet with a joker represented by none. -/
abbrev Word (d : ℕ) := Fin d → Option Bool

def distance {d : ℕ} (u v : Word d) : ℕ :=
  (Finset.univ.filter fun i =>
    (u i = some false ∧ v i = some true) ∨
    (u i = some true ∧ v i = some false)).card

def codeSizes (d : ℕ) : Set ℕ :=
  {m | ∃ S : Finset (Word d), S.card = m ∧
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ distance u v ∧ distance u v ≤ 2}

/-- The number of terms at most m in the increasing sequence beginning
2, 3, 3, 4, 5, 6, 6, with every 3 times a power of two repeated. -/
def termsThrough (m : ℕ) : ℕ :=
  (m - 1) + ((Finset.range (m + 1)).filter (fun r => 3 * 2 ^ r ≤ m)).card

/-- The j-th term of that sequence, indexed from zero. -/
noncomputable def entry (j : ℕ) : ℕ :=
  sInf {m : ℕ | 2 ≤ m ∧ j + 1 ≤ termsThrough m}

noncomputable def proposedMaximum (d : ℕ) : ℕ :=
  4 + ∑ j ∈ Finset.range (d - 2), entry j

/-- Conjecture 3 on the maximum size of a pairwise 2-neighborly box family,
using the equivalent normalized-box encoding of Section 1.2. -/
theorem main :
    ∀ d : ℕ, 2 ≤ d → IsGreatest (codeSizes d) (proposedMaximum d) := by
  sorry

end OMA.S_arxiv_2402_02199
