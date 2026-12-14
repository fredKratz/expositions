import Mathlib

namespace OMA.S_arxiv_2411_10276

open scoped Pointwise
open Set

abbrev Step := ℕ × ℕ
abbrev Monomial := ℕ →₀ ℕ
abbrev ChartPolynomial := MvPolynomial ℕ ℂ

/-- A word is listed in the order in which its factors act. The simple
reflection of index `i` swaps `i` and `i+1`, using zero-based indices. -/
def wordPermutation (n : ℕ) (s : List ℕ) : List ℕ :=
  s.foldl (fun w i => w.map fun j => if j = i then i+1 else if j = i+1 then i else j)
    (List.range n)

/-- The Coxeter length in the symmetric group. -/
def inversions : List ℕ → ℕ
  | [] => 0
  | i :: w => (w.filter (· < i)).length + inversions w

/-- Minimal representative of the longest coset for the `a,b` flag variety.
The values of the longest permutation are sorted within each parabolic block. -/
def flagLongest (n a b : ℕ) : List ℕ :=
  ((List.range a).map (n-a + ·)) ++
    ((List.range (b-a)).map (n-b + ·)) ++ List.range (n-b)

/-- The analogous representative for the `k`-plane Grassmannian. -/
def grassLongest (n k : ℕ) : List ℕ :=
  ((List.range k).map (n-k + ·)) ++ List.range (n-k)

def reducedWord (n : ℕ) (w s : List ℕ) : Bool :=
  s.all (fun i => i+1 < n) && decide (wordPermutation n s = w) &&
    decide (s.length = inversions w)

/-- All reduced subwords for the fundamental flag, retaining the positions
of the variables of the containing word. -/
def fundamentalSubwords (n k : ℕ) (s : List ℕ) : List (List Step) :=
  s.zipIdx.sublists.filter (fun w => reducedWord n (grassLongest n k) (w.map Prod.fst))

/-- Expands the product of simple lower transvections on a wedge vector.
Each simple lowering either leaves the wedge unchanged or moves one row
down by one, with the latter term carrying the corresponding chart variable.
There is no sign because the move crosses no occupied row. -/
def wedgeTerms : List Step → List ℕ → List (List ℕ × List ℕ)
  | [], rows => [(rows, [])]
  | (i,j) :: w, rows =>
    wedgeTerms w rows ++
      if rows.contains i && !(rows.contains (i+1)) then
        (wedgeTerms w (rows.map fun x => if x = i then i+1 else x)).map
          (fun (r,e) => (r,j::e))
      else []

noncomputable def exponent (indices : List ℕ) : Monomial :=
  (indices.map (fun j => Finsupp.single j 1)).sum

/-- A Plücker coordinate restricted to the lower-transvection chart. -/
noncomputable def plucker (k : ℕ) (w : List Step) (r : List ℕ) : ChartPolynomial :=
  (((wedgeTerms w (List.range k)).filter fun re => re.1 = r).map fun re =>
    MvPolynomial.monomial (exponent re.2) (1 : ℂ)).sum

/-- Degree-reverse-lexicographic comparison, with the first acting chart
variable last in the variable ordering. -/
def grevLess (e f : Monomial) : Prop :=
  (e.sum fun _ x => x) < (f.sum fun _ x => x) ∨
    (e.sum fun _ x => x) = (f.sum fun _ x => x) ∧
      ∃ j : ℕ, f j < e j ∧ ∀ i < j, e i = f i

def lowest (e : Monomial) (p : ChartPolynomial) : Prop :=
  MvPolynomial.coeff e p ≠ 0 ∧
    ∀ f, MvPolynomial.coeff f p ≠ 0 → f = e ∨ grevLess e f

noncomputable def exponentsOf (polynomials : Submodule ℂ ChartPolynomial) : Set (ℕ → ℝ) :=
  {v | ∃ p ∈ polynomials, ∃ e : Monomial, lowest e p ∧ v = fun j => (e j : ℝ)}

noncomputable def fundamentalSpace (k : ℕ) (w : List Step) : Submodule ℂ ChartPolynomial :=
  Submodule.span ℂ (Set.range (plucker k w))

/-- Degree-one restricted coordinates in the embedding of the two-step
flag variety of highest weight `ω_a + ω_b`, given by the Segre products
of its two Plücker coordinate systems. -/
noncomputable def flagSpace (a b : ℕ) (w : List Step) : Submodule ℂ ChartPolynomial :=
  Submodule.span ℂ {p | ∃ r t, p = plucker a w r * plucker b w t}

def fundamentalPolytope (k : ℕ) (w : List Step) : Set (ℕ → ℝ) :=
  convexHull ℝ (exponentsOf (fundamentalSpace k w))

def flagPolytope (a b : ℕ) (w : List Step) : Set (ℕ → ℝ) :=
  convexHull ℝ (exponentsOf (flagSpace a b w))

/-- The negative answer to Conjecture 5.4 of Spacek and Wang,
arXiv:2411.10276, in the form of a counterexample from a two-step
`SL_n` flag with weight `ω_a + ω_b`. Both fundamental polytopes are
placed in the original chart using the subword positions, as in Conjecture
5.4. A flag of this form is one of the homogeneous spaces quantified over
in the conjecture. -/
theorem main : ∃ (n a b : ℕ) (s : List ℕ), 0 < a ∧ a < b ∧ b < n ∧
    reducedWord n (flagLongest n a b) s = true ∧
    (∃ u, u ∈ fundamentalSubwords n a s) ∧
    (∃ v, v ∈ fundamentalSubwords n b s) ∧
    (∀ u ∈ fundamentalSubwords n a s, ∀ v ∈ fundamentalSubwords n b s,
      flagPolytope a b s.zipIdx ≠ fundamentalPolytope a u + fundamentalPolytope b v) := by sorry

end OMA.S_arxiv_2411_10276
