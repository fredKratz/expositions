import Mathlib

/-! Maria Gillespie and Kyle Salois, *Inequality of a class of near-ribbon skew
Schur Q-functions*, arXiv:2107.14212, Conjecture 1.5. -/

namespace OMA.S_arxiv_2107_14212

/-- English coordinates, with row numbers increasing downwards. -/
abbrev Cell := ℤ × ℤ

/-- Row lengths of a partition, strictly decreasing for shifted diagrams. -/
def partitionRows (shifted : Bool) (rows : List ℕ) : Prop :=
  (∀ n ∈ rows, 0 < n) ∧
    rows.Pairwise (fun a b => if shifted then b < a else b ≤ a)

/-- Row r starts at column r in a shifted partition and at 0 in an ordinary one. -/
def diagram (shifted : Bool) (rows : List ℕ) : Finset Cell :=
  (Finset.range rows.length).biUnion fun r =>
    (Finset.range (rows.getD r 0)).image fun j : ℕ =>
      ((r : ℤ), ((if shifted then r else 0 : ℕ) : ℤ) + (j : ℤ))

/-- The difference of two nested partition diagrams with the same origin. -/
def skewShape (shifted : Bool) (D : Finset Cell) : Prop :=
  ∃ outer inner : List ℕ, partitionRows shifted outer ∧ partitionRows shifted inner ∧
    diagram shifted inner ⊆ diagram shifted outer ∧
    D = diagram shifted outer \ diagram shifted inner

/-- Equality of shapes up to translation of the whole diagram. -/
def sameShape (D E : Finset Cell) : Prop :=
  ∃ a b : ℤ, D = E.image (fun x => (x.1 + a, x.2 + b))

/-- All intermediate cells of an edge path belong to the diagram. -/
def edgeConnected (D : Finset Cell) : Prop :=
  D.Nonempty ∧ ∀ x y : D, Relation.ReflTransGen (fun u v : D =>
    (u.val.1 - v.val.1).natAbs + (u.val.2 - v.val.2).natAbs = 1) x y

/-- An ordinary skew shape which is edge-connected and contains no 2 by 2 square. -/
def ribbon (D : Finset Cell) : Prop :=
  (∃ E, skewShape false E ∧ sameShape D E) ∧ edgeConnected D ∧
    ¬ ∃ r c : ℤ, (r, c) ∈ D ∧ (r + 1, c) ∈ D ∧
      (r, c + 1) ∈ D ∧ (r + 1, c + 1) ∈ D

/-- Definitions 1.2 and 1.4. An indexed shifted shape has staircase cells
at row = column. Deleting a single cell must give an ordinary ribbon. -/
def frayed (D : Finset Cell) : Prop :=
  skewShape true D ∧ edgeConnected D ∧ ¬ ribbon D ∧
    (∃ x ∈ D, ribbon (D.erase x)) ∧ 2 ≤ (D.filter (fun x => x.1 = x.2)).card

/-- Reflection across the northeast–southwest diagonal through the origin. -/
def antipode (D : Finset Cell) : Finset Cell :=
  D.image (fun x => (-x.2, -x.1))

/-- The alphabet is 1', 1, 2', 2, ... . Even codes are primed.
Rows and columns increase weakly. Equal letters in a row must be unprimed,
and equal letters in a column must be primed. Both marks are allowed on the staircase. -/
def semistandard {D : Finset Cell} {m : ℕ} (T : D → Fin (2 * m)) : Prop :=
  (∀ x y : D, x.val.1 = y.val.1 → x.val.2 < y.val.2 →
    T x ≤ T y ∧ (T x = T y → (T x).val % 2 = 1)) ∧
  (∀ x y : D, x.val.2 = y.val.2 → x.val.1 < y.val.1 →
    T x ≤ T y ∧ (T x = T y → (T x).val % 2 = 0))

/-- Coefficient of the monomial with exponent vector w in the first m variables.
The primed and unprimed versions contribute to the same exponent. -/
noncomputable def qCoefficient (D : Finset Cell) (m : ℕ) (w : Fin m → ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun T : D → Fin (2 * m) =>
    semistandard T ∧ ∀ i : Fin m,
      (Finset.univ.filter (fun x : D => (T x).val / 2 = i.val)).card = w i)).card

/-- Two frayed ribbons with the same Schur Q-function have the same shape
up to antipodal reflection. Equality in every finite alphabet tests all monomials. -/
theorem main :
    ∀ D E : Finset Cell, frayed D → frayed E →
      (∀ (m : ℕ) (w : Fin m → ℕ), qCoefficient D m w = qCoefficient E m w) →
      sameShape D E ∨ sameShape D (antipode E) := by
  sorry

end OMA.S_arxiv_2107_14212
