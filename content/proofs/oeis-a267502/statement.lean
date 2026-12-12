import Mathlib

/-!
# A267502: period-three points of the finite-base digit inventory map

Sources: https://oeis.org/A267502 and its defining map in A267491--A267498.
Formalization: 7fff-zip with Codex (gpt-6-astra).

A numeral is a list of base-b digits in most-significant-first order.
For each occurring digit d, in increasing order, the inventory map writes
its positive multiplicity in base b, followed by d. Absent digits are omitted.
Mathlib's digits are least-significant-first, hence the reversal in encode.
The predicate below requires every digit to be less than b and the first
digit to be nonzero. In particular it excludes the empty list. Such lists
are precisely the usual base-b representations of positive integers.

The source's numerical convention counts POINTS of exact period three,
not orbits: its base-three example has one orbit and sequence value three.
The conjecture is therefore 3*choose(b-5,2), equivalently
(3/2)*b^2-(33/2)*b+45, for every b>=5. The source's base-ten example and
data omit the value 30; A267498/A267500 confirm ten orbits (thirty points).
This statement uses the conjectured formula, not those transcription errors.

Since three is prime, T^3(w)=w and T(w)!=w mean exact period three.
Finiteness is included explicitly, so Set.ncard is an ordinary finite count.
No classification, size bound or conjectured family is assumed in the map.
-/

namespace OMA.S_oeis_a267502

def encode (b : ℕ) (s : Multiset ℕ) : List ℕ :=
  (s.toFinset.sort (· ≤ ·)).flatMap (fun d => (Nat.digits b (s.count d)).reverse ++ [d])

def wordNext (b : ℕ) (w : List ℕ) : List ℕ := encode b (w : Multiset ℕ)

def WordPeriodic (b : ℕ) (w : List ℕ) : Prop :=
  (∀ v ∈ w, v < b) ∧ Function.IsPeriodicPt (wordNext b) 3 w ∧ wordNext b w ≠ w

def numeralPoints (b : ℕ) : Set (List ℕ) :=
  {w | w.headD 0 ≠ 0 ∧ WordPeriodic b w}

theorem main : ∀ b : ℕ, 5 ≤ b →
    (numeralPoints b).Finite ∧ (numeralPoints b).ncard = 3 * (b-5).choose 2 := by
  sorry

end OMA.S_oeis_a267502
