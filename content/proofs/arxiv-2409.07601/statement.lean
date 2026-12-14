import Mathlib

/-!
Bleau and Sheridan, "On the positivity and integrality of coefficients of mirror maps"
(https://arxiv.org/abs/2409.07601), Conjectures A and B.

We index the columns by a single finite type with a block map. The Minkowski sum
of the block convex hulls is written using nonnegative barycentric coordinates,
with the slack in each block assigned to the origin.
-/

open scoped BigOperators

namespace OMA.S_arxiv_2409_07601

structure BlockData (p n d : ℕ) where
  block : Fin n → Fin p
  column : Fin n → Fin d → ℤ

def latticeImage {p n d : ℕ} (D : BlockData p n d) (k : Fin n → ℤ) : Fin d → ℤ :=
  fun i => ((List.finRange n).map fun j => k j * D.column j i).sum

def polytope {p n d : ℕ} (D : BlockData p n d) : Set (Fin d → ℝ) :=
  {x | ∃ w : Fin n → ℝ,
    (∀ j, 0 ≤ w j) ∧
    (∀ i, (∑ j, if D.block j = i then w j else 0) ≤ 1) ∧
    ∀ i, x i = ∑ j, w j * (D.column j i : ℝ)}

def Fano {p n d : ℕ} (D : BlockData p n d) : Prop :=
  Function.Surjective (latticeImage D) ∧
    (0 : Fin d → ℝ) ∈ interior (polytope D) ∧
    ∀ x : Fin d → ℤ, (fun i => (x i : ℝ)) ∈ interior (polytope D) → x = 0

abbrev Exponent (n : ℕ) := Fin n → ℕ
abbrev Terms (n : ℕ) := List (Exponent n × ℚ)

def harmonic (n : ℕ) : ℚ :=
  ((List.range n).map fun j => (1 : ℚ) / (j + 1)).sum

def blockSum {p n d : ℕ} (D : BlockData p n d) (k : Fin n → ℤ) (i : Fin p) : ℤ :=
  ((List.finRange n).map fun j => if D.block j = i then k j else 0).sum

def multinomial {p n d : ℕ} (D : BlockData p n d) (k : Fin n → ℤ) (i : Fin p) : ℚ :=
  ((blockSum D k i).toNat.factorial : ℚ) /
    (((List.finRange n).map fun j =>
      if D.block j = i then (k j).toNat.factorial else 1).prod : ℚ)

def periodWeight {p n d : ℕ} (D : BlockData p n d) (k : Fin n → ℤ) : ℚ :=
  ((List.finRange p).map (multinomial D k)).prod

def exponentsUpTo {n : ℕ} (k : Exponent n) : List (Exponent n) :=
  (List.finRange n).foldr (fun i xs =>
    (List.range (k i + 1)).flatMap fun a => xs.map fun x => Function.update x i a) [0]

def coefficient {n : ℕ} (k : Exponent n) (f : Terms n) : ℚ :=
  (f.map fun (a, c) => if (∀ i, a i = k i) then c else 0).sum

def multiply {n : ℕ} (k : Exponent n) (f g : Terms n) : Terms n :=
  f.flatMap fun (a, c) => g.filterMap fun (b, e) =>
    if (∀ i, a i + b i ≤ k i) then some (a + b, c * e) else none

def scale {n : ℕ} (q : ℚ) (f : Terms n) : Terms n :=
  f.map fun (a, c) => (a, q * c)

def powers {n : ℕ} (k : Exponent n) (f : Terms n) : ℕ → List (Terms n)
  | 0 => [[(0, 1)]]
  | m + 1 =>
    let fs := powers k f m
    multiply k f (fs.headD []) :: fs

def degree {n : ℕ} (k : Exponent n) : ℕ := ((List.finRange n).map k).sum

/-- For the coefficient at k it suffices to truncate every product at k and
use powers through total degree k, since the numerator has zero constant term
and the period has constant coefficient one. -/
def logarithm {n : ℕ} (k : Exponent n) (periodTail numerator : Terms n) : Terms n :=
  multiply k numerator ((powers k (scale (-1) periodTail) (degree k)).flatten)

def exponential {n : ℕ} (k : Exponent n) (f : Terms n) : ℚ :=
  coefficient k (((powers k f (degree k)).reverse.zipIdx).flatMap fun (g, m) =>
    scale ((1 : ℚ) / m.factorial) g)

/-- For the true component at j, replace the j-th exponent by the sum of
exponents within its block. All exponents are then nonnegative on both
sectors K₀ and Kᵢⱼ. This change of exponent coordinates is additive and
injective, with the inverse given by subtracting the other block exponents. -/
def undoShear {p n d : ℕ} (D : BlockData p n d)
    (j : Fin n) (a : Exponent n) : Fin n → ℤ :=
  Function.update (fun i => (a i : ℤ)) j
    ((a j : ℤ) - ((List.finRange n).map fun i =>
      if i ≠ j ∧ D.block i = D.block j then (a i : ℤ) else 0).sum)

def termLists {p n d : ℕ} (D : BlockData p n d) (j : Fin n) (trueMap : Bool)
    (k : Exponent n) : Terms n × Terms n :=
  let nonconstant := (exponentsUpTo k).filter fun a => decide (degree a ≠ 0)
  let kernelTerms := nonconstant.filterMap fun a =>
    let b : Fin n → ℤ := if trueMap then undoShear D j a else fun i => a i
    if (∀ i, latticeImage D b i = 0) then some (a, b, periodWeight D b) else none
  let periodTail := kernelTerms.filterMap fun (a, b, c) =>
    if 0 ≤ b j then some (a, c) else none
  let numerator := kernelTerms.map fun (a, b, c) =>
    if 0 ≤ b j then
      (a, c * (harmonic (blockSum D b (D.block j)).toNat - harmonic (b j).toNat))
    else
      (a, c * (-1 : ℚ) ^ (1 - b j).toNat * ((-b j - 1).toNat.factorial : ℚ))
  (periodTail, numerator)

def mirrorLog {p n d : ℕ} (D : BlockData p n d) (j : Fin n) (trueMap : Bool)
    (k : Exponent n) : Terms n :=
  let (periodTail, numerator) := termLists D j trueMap k
  logarithm k periodTail numerator

def IsInteger (c : ℚ) : Prop := ∃ m : ℤ, (m : ℚ) = c

def Conjecture : Prop :=
  ∀ (p n d : ℕ) (D : BlockData p n d), Fano D →
    ∀ j : Fin n,
      (∀ k : Exponent n, IsInteger (exponential k (mirrorLog D j false k)) ∧
        0 ≤ coefficient k (mirrorLog D j false k) ∧
        0 ≤ exponential k (mirrorLog D j false k)) ∧
      (D.column j ≠ 0 → ∀ k : Exponent n, IsInteger (exponential k (mirrorLog D j true k)))

theorem main : Conjecture := by sorry

end OMA.S_arxiv_2409_07601
