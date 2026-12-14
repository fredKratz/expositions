import Mathlib

namespace OMA.S_oeis_a351040

/-- Odd prime factors, listed with multiplicity. -/
def primes (n : ℕ) := n.primeFactorsList.filter (fun p => p ≠ 2)

/-- The positive exponents in descending order. -/
def exponents (L : List ℕ) :=
  (L.dedup.map (fun p => L.count p)).insertionSort (· ≥ ·)

/-- Canonical number for a prime signature, as in A046523: the largest
exponent belongs to 2, the next to 3, and so on. -/
noncomputable def sigCode (s : List ℕ) :=
  (s.zipIdx.map (fun ei => (Nat.nth Nat.Prime ei.2)^ei.1)).prod

def oddSigma (L : List ℕ) :=
  (L.dedup.map (fun p => ∑ i ∈ Finset.range (L.count p+1), p^i)).prod

def plusProduct (L : List ℕ) := (L.dedup.map (fun p => p+1)).prod
def powerPart (L : List ℕ) := (L.dedup.map (fun p => p^(L.count p-1))).prod
def fullProduct (L : List ℕ) := (L.map (fun p => (primes (p+1)).prod)).prod

noncomputable def current (n : ℕ) : ℕ × ℕ × ℕ :=
  let L := primes n
  (sigCode (exponents L), plusProduct L, powerPart L)

noncomputable def original (n : ℕ) : ℕ × ℕ × ℕ :=
  let L := primes n
  (oddSigma L, sigCode (exponents L), fullProduct L)

/-- The first occurrence, using zero-based input positions internally. -/
noncomputable def first {α : Type} [DecidableEq α] (f : ℕ → α) (n : ℕ) :=
  Nat.find (show ∃ k, f k = f n from ⟨n,rfl⟩)

/-- One-based restricted-growth transform. Each previously unseen triple gets
the next unused positive label, in order of first occurrence. -/
noncomputable def rgs {α : Type} [DecidableEq α] (f : ℕ → α) (n : ℕ) : ℕ :=
  let g := fun k => f (k+1)
  ((Finset.range (first g (n-1)+1)).image g).card

/-- Karttunen's conjectured equality between the current and original
restricted-growth transforms on all their positive indices. -/
theorem main : ∀ n : ℕ, 1 ≤ n → rgs current n = rgs original n := by
  sorry

end OMA.S_oeis_a351040
