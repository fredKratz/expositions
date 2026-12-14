import Mathlib

/-!
# Schur log-concavity and the quantum Pascal triangle

Source: Álvaro Gutiérrez and Christian Krattenthaler, *Schur log-concavity and the
quantum Pascal triangle*, https://arxiv.org/abs/2509.22648, Conjecture 1.
-/

namespace OMA.S_arxiv_2509_22648

/-- A partition is a weakly decreasing list of positive parts. -/
def IsPartition (p : List Nat) : Prop :=
  p.Pairwise (· ≥ ·) ∧ ∀ x ∈ p, 0 < x

def grow (p b : List Nat) (a : List Int) (n : Nat) : List Int :=
  let l := (p ++ (List.replicate n b).flatten).mergeSort (· ≥ ·)
  (l ++ List.replicate (a.length-l.length) 0).mapIdx
    fun j (x : Nat) => Int.ofNat x + Int.ofNat n * a[j]?.getD 0

def asPartition (p : List Int) : Option (List Nat) :=
  if p.Pairwise (· ≥ ·) ∧ ∀ x ∈ p, 0 ≤ x then
    some ((p.map Int.toNat).filter (0 < ·))
  else none

/-- Complement in the rectangle of height `h` and width `w`. -/
def complement (h w : Nat) (p : List Nat) : List Nat :=
  ((p ++ List.replicate (h - p.length) 0).reverse).map (w - ·)

def frontSum (l : List Nat) (j : Nat) : Nat := (l.take j).sum

/-- A lower bound on the number of copies of label `i` in nonempty row `i`.
In the LR rule (with indices starting from zero), no label greater than `i`
occurs in the first `i+1` rows. -/
def forcedDiagonal (sizes content : List Nat) : Nat :=
  ((sizes.mapIdx fun i _ => frontSum sizes (i + 1) - frontSum content i).foldl min
    (sizes.headD 0))

/-- A missing entry indicates disjoint columns. Otherwise use the difference
in starting columns. -/
def rowGaps (rows : List (Nat × Nat)) : List (Option Nat) :=
  (rows.zip rows.tail).map fun (up, down) =>
    if down.1 ≤ up.2 then none else some (up.2 - down.2)

/-- All vectors of given length and sum, capped coordinatewise by the given limits. -/
def choices : List Nat → Nat → List (List Nat)
  | [], s => if s = 0 then [[]] else []
  | x :: xs, s => (List.range (min s x + 1)).flatMap fun k =>
      (choices xs (s - k)).map (k :: ·)

/-- Count LR row-count matrices by placing the rows in reading order. Prefix
counts of labels test the lattice condition. The upper and lower row counts
test strict growth in overlapping columns. -/
def countRows (content : List Nat) :
    List Nat → List (Option Nat) → Nat → List Nat → List Nat → Nat
  | [], _, _, used, _ => if used = content then 1 else 0
  | s :: sizes, gaps, i, used, prev =>
      let bounds := content.mapIdx fun j cap =>
        if i < j then 0 else
        if j = 0 then cap - used[j]?.getD 0
        else min (cap - used[j]?.getD 0) (used[j-1]?.getD 0 - used[j]?.getD 0)
      ((choices bounds s).filter fun row =>
        match gaps.head? with
        | some (some gap) =>
            (List.range content.length).all fun j => frontSum row (j+1) ≤ gap + frontSum prev j
        | _ => true).map (fun row =>
          countRows content sizes gaps.tail (i+1) (used.zipWith (· + ·) row) row) |>.sum

/-- LR coefficient calculated from a skew tableau count. Uniformly subtracting
a common forced count of label `i` from row `i` preserves the lattice and
adjacent-row inequalities, since the same diagonal contribution occurs on
both sides. Empty rows can be dropped from a skew diagram. -/
def countDiagram (rawRows : List (Nat × Nat)) (rawContent : List Nat) : Nat :=
  let content := rawContent.filter (0 < ·)
  let rows := rawRows.filter (fun p => p.2 < p.1)
  let sizes := rows.map fun p => p.1-p.2
  let d := if sizes.length = content.length then
    min (forcedDiagonal sizes content)
      (min (content.foldl min (content.headD 0)) (sizes.foldl min (sizes.headD 0)))
    else 0
  if rawRows.any (fun (x,y) => x < y) then 0
  else countRows (content.map (· - d)) (sizes.map (· - d)) (none :: rowGaps rows) 0
      (List.replicate content.length 0) []

def tableauCount (h : Nat) (outer inner rawContent : List Nat) : Nat :=
  countDiagram (outer.zip (inner ++ List.replicate (h-inner.length) 0)) rawContent

/-- The Littlewood–Richardson coefficient, using the complementary form of the
rule `c(μ,ν;γ) = c(μ,γᵛ;νᵛ)` in a rectangle containing all three partitions. -/
def lr (h w : Nat) (mu nu ga : List Nat) : Nat :=
  tableauCount h (complement h w nu) mu (complement h w ga)

def coefficient (h w : Nat) (p q : Option (List Nat)) (ga : List Nat) : Nat :=
  match p, q with
  | some mu, some nu => lr h w mu nu ga
  | _, _ => 0

def Fits (h w : Nat) (p : List Nat) : Prop :=
  p.length ≤ h ∧ ∀ x ∈ p, x ≤ w

def OptionFits (h w : Nat) (p : Option (List Nat)) : Prop :=
  ∀ mu, p = some mu → Fits h w mu

/-- Interpret the two size conditions as eventual bounds for fixed growth data.
Strong Schur log-concavity is coefficientwise comparison at every partition. -/
theorem main : ∀ (a : List Int) (b : List Nat), IsPartition b →
    ∃ L W : Nat, ∀ p : List Nat, IsPartition p → L ≤ p.length → W ≤ p.getLastD 0 →
      ∀ n i h w : Nat, 0 < n → ∀ g : List Nat, IsPartition g → Fits h w g →
        let F := fun k => asPartition (grow p b a k)
        OptionFits h w (F (n-1)) → OptionFits h w (F n) →
        OptionFits h w (F (n+i)) → OptionFits h w (F (n+i+1)) →
        coefficient h w (F (n-1)) (F (n+i+1)) g ≤ coefficient h w (F n) (F (n+i)) g := by
  sorry

end OMA.S_arxiv_2509_22648
