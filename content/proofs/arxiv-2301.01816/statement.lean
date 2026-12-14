import Mathlib

/-!
# Towards a classification of multi-faced independences: a combinatorial approach

Source: https://arxiv.org/abs/2301.01816
Authors: Malte Gerhold, Philipp Varšo

This formalizes the positivity question in Section 8 for the four exceptional
two-faced combinatorial universal products of Definition 6.9. States are
specified by their moments on words in finitely many self-adjoint generators.
Positivity of the unitized functional is exactly positivity of the matrices
of moments of products of reversed words and words.
-/

open scoped BigOperators

namespace OMA.S_arxiv_2301_01816

inductive Kind
  | noncrossingArbitrary | arbitraryNoncrossing | pureNoncrossing | pureCrossing

abbrev Block := List ℕ
abbrev Partition := List Block

def insertLeg (i : ℕ) : Partition → List Partition
  | [] => []
  | b :: p => ((i :: b) :: p) :: (insertLeg i p).map (b :: ·)

/-- Each unordered partition occurs once, with legs increasing within blocks. -/
def partitions : List ℕ → List Partition
  | [] => [[]]
  | i :: is => (partitions is).flatMap (fun p => ([i] :: p) :: insertLeg i p)

def crossOneWay (b c : Block) : Bool :=
  b.any fun i => c.any fun j => b.any fun k => c.any fun l =>
    i < j && j < k && k < l

def crosses (b c : Block) : Bool :=
  b != c && (crossOneWay b c || crossOneWay c b)

def inner (p : Partition) (b : Block) (k : ℕ) : Bool :=
  p.any fun c => c != b && c.any (· < k) && c.any (k < ·)

/-- Reachability in the crossing graph of blocks for Definition 6.1. -/
def connected (p : Partition) : ℕ → Block → Block → Bool
  | 0, b, c => b == c
  | n + 1, b, c => b == c || p.any (fun d => crosses b d && connected p n d c)

def oneFaceNoncrossing (face : ℕ → Bool) (p : Partition) (color : Bool) : Bool :=
  p.all fun b => p.all fun c => b == c ||
    c.all (fun i => c.all (fun l => b.all (fun k =>
      !(i < k && k < l && face k == color) ||
        b.all (fun j => i < j && j < l && face j == color))))

def allowed (kind : Kind) (face : ℕ → Bool) (p : Partition) : Bool :=
  match kind with
  | .noncrossingArbitrary => oneFaceNoncrossing face p false
  | .arbitraryNoncrossing => oneFaceNoncrossing face p true
  | .pureNoncrossing =>
    p.all (fun b => p.all (fun c => !crosses b c)) &&
      p.all (fun b => !(b.any (inner p b)) ||
        b.all (fun j => b.all (fun k => face j == face k)))
  | .pureCrossing =>
    p.all (fun b => p.all (fun c => !(connected p p.length b c) ||
      b.all (fun j => c.all (fun k => !(inner p b j && inner p c k) || face j == face k))))

def subword {A : Type} (w : List A) (b : Block) : List A :=
  b.filterMap (fun j => w[j]?)

abbrev Letter (k : ℕ) := Bool × Fin k
abbrev ProductLetter (k : ℕ) := Bool × Letter k

def faceOf {k : ℕ} (w : List (Letter k)) (i : ℕ) : Bool :=
  ((w[i]?).map Prod.fst).getD false

def partyOf {k : ℕ} (w : List (ProductLetter k)) (i : ℕ) : Bool :=
  ((w[i]?).map Prod.fst).getD false

/-- Equation (7), solved recursively for the single-block term. Fuel equal to
the word length suffices because every proper block is strictly shorter. -/
def cumulant {R : Type} [CommRing R] {k : ℕ} (kind : Kind)
    (moment : List (Letter k) → R) : ℕ → List (Letter k) → R
  | 0, w => moment w
  | n + 1, w => moment w -
    (((partitions (List.range w.length)).filter
      (fun p => 1 < p.length && allowed kind (faceOf w) p)).map
      (fun p => (p.map (fun b => cumulant kind moment n (subword w b))).prod)).sum

/-- Definition 7.4 and the direct sum in Theorem 7.8. Mixed-party blocks
have zero cumulant. The empty word has moment one by unitization. -/
def mixedMoment {R : Type} [CommRing R] {k : ℕ} (kind : Kind)
    (moment : Bool → List (Letter k) → R) (w : List (ProductLetter k)) : R :=
  let faces := faceOf (w.map Prod.snd)
  let parts := (partitions (List.range w.length)).filter (fun p =>
    allowed kind faces p && p.all (fun b =>
      b.all (fun j => partyOf w j == partyOf w (b.headD 0))))
  (parts.map (fun p => (p.map (fun b =>
    let s := (subword w b).map Prod.snd
    cumulant kind (moment (partyOf w (b.headD 0))) s.length s)).prod)).sum

def quadratic {A : Type} (moment : List A → ℂ) {n : ℕ}
    (w : Fin n → List A) (c : Fin n → ℂ) : ℂ :=
  ∑ i, ∑ j, star (c i) * c j * moment ((w i).reverse ++ w j)

def Positive {A : Type} (moment : List A → ℂ) : Prop :=
  moment [] = 1 ∧ ∀ (n : ℕ) (w : Fin n → List A) (c : Fin n → ℂ),
    0 ≤ (quadratic moment w c).re ∧ (quadratic moment w c).im = 0

theorem main : ∀ (kind : Kind) (k : ℕ) (moment : Bool → List (Letter k) → ℂ),
    (∀ b, Positive (moment b)) → Positive (mixedMoment kind moment) := by
  sorry

end OMA.S_arxiv_2301_01816
