import Mathlib.Data.Nat.Factors

/-!
# A324863. A conjectured maximum over divisors

Source: https://oeis.org/A324863 and its PARI definitions.

The encoding A156552 places a bit for each prime factor in ascending
order with multiplicity. Its zero-based bit position is the zero-based
prime index plus the number of preceding factors. A324866 takes the
bitwise OR with the sum of the encoding's proper divisors.
-/

namespace OMA.S_oeis_a324863

def primeIndex (p : Nat) : Nat :=
  ((List.range p).filter fun k => decide k.Prime).length

def encodeFactors : List Nat → Nat
  | [] => 0
  | p :: ps => 2 ^ primeIndex p + 2 * encodeFactors ps

/-- Submultisets of the prime factorization give all positive divisors. -/
def factorProducts : List Nat → List Nat
  | [] => [1]
  | p :: ps => let ds := factorProducts ps; ds ++ ds.map (p * ·)

def divisorList (n : Nat) : List Nat :=
  (factorProducts n.primeFactorsList).eraseDups

def mask (n : Nat) : Nat :=
  let k := encodeFactors n.primeFactorsList
  let properSum := ((List.range k).filter fun d => d != 0 && k % d == 0).sum
  k ||| properSum

/-- A324876 is the XOR over those divisors with squarefree quotient. -/
def transform (n : Nat) : Nat :=
  ((divisorList n).filter fun d => decide (n / d).primeFactorsList.Nodup).foldl
    (fun acc d => acc ^^^ mask d) 0

def bitLength (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

theorem main : ∀ n : Nat, 0 < n →
    bitLength (mask n) =
      ((divisorList n).map fun d => bitLength (transform d)).foldl max 0 := by
  sorry

end OMA.S_oeis_a324863
