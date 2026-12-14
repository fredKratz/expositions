import Mathlib

/-! Jieon Kim and Sam Nelson, Entropic Niebrzydowski Tribrackets.
https://arxiv.org/abs/2308.11005 -/

namespace OMA.S_arxiv_2308_11005

/-- A finite horizontal tribracket, with the two crossing divisions made explicit. -/
structure Table (k : ℕ) where
  op : Fin k → Fin k → Fin k → Fin k
  forward : Fin k → Fin k → Fin k → Fin k
  backward : Fin k → Fin k → Fin k → Fin k
  latin₁ : ∀ b c, Function.Bijective (fun a => op a b c)
  forward_spec : ∀ a b c d, forward a b d = c ↔ op a b c = d
  backward_spec : ∀ a b c d, backward a c d = b ↔ op a b c = d
  reidemeister : ∀ a b c d,
    op b (op a b c) (op a b d) = op c (op a b c) (op a c d) ∧
    op c (op a b c) (op a c d) = op d (op a b d) (op a c d)
  entropic : ∀ a b c d e f g h i,
    op (op a b c) (op d e f) (op g h i) = op (op a d g) (op b e h) (op c f i)

/-- A braid with n+1 downward oriented strands has n adjacent crossing positions. -/
abbrev Word (n : ℕ) := List (Fin n × Bool)
abbrev Row (k n : ℕ) := Fin (n + 2) → Fin k

def cross {k n : ℕ} (T : Table k) (r : Row k n) (letter : Fin n × Bool) : Row k n :=
  let left : Fin (n + 2) := ⟨letter.1.val, by omega⟩
  let middle : Fin (n + 2) := ⟨letter.1.val + 1, by omega⟩
  let right : Fin (n + 2) := ⟨letter.1.val + 2, by omega⟩
  let next := if letter.2 then T.forward (r left) (r middle) (r right)
    else T.backward (r left) (r middle) (r right)
  Function.update r middle next

/-- Closing the braid identifies each bottom region with its top region. -/
def colorings {k n : ℕ} (T : Table k) (w : Word n) : Finset (Row k n) :=
  Finset.univ.filter fun r => w.foldl (cross T) r = r

def graph {k n : ℕ} (T : Table k) (a b c d : Row k n) : Prop :=
  ∀ j, T.op (a j) (b j) (c j) = d j

/-- A tribracket isomorphism on the two homsets preserves the pointwise operation. -/
def isomorphic {k n m : ℕ} (T : Table k) (v : Word n) (w : Word m) : Prop :=
  ∃ e : ↥(colorings T v) ≃ ↥(colorings T w), ∀ a b c d,
    graph T a.val b.val c.val d.val ↔ graph T (e a).val (e b).val (e c).val (e d).val

theorem main : ∃ (k : ℕ) (T : Table k) (n m : ℕ) (v : Word n) (w : Word m),
    (colorings T v).card = (colorings T w).card ∧ ¬ isomorphic T v w := by
  sorry

end OMA.S_arxiv_2308_11005
