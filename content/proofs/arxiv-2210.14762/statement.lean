import Mathlib

/-!
# Word-representability of simplified de Bruijn graphs

Source: https://arxiv.org/abs/2210.14762
Credit: Sudharsan Rajendiran

A. V. Petyuk (2022) defines the simplified de Bruijn graph `S(n,k)`: its vertices are the words of
length `n` over the alphabet `{0, ..., k-1}`, and two distinct words `x_1 ... x_n` and `y_1 ... y_n`
are adjacent iff one is obtained from the other by the de Bruijn shift, i.e.
`x_2 ... x_n = y_1 ... y_(n-1)` or `y_2 ... y_n = x_1 ... x_(n-1)` (orientations, loops and multiple
edges of the de Bruijn graph `B(n,k)` are removed). A graph is word-representable if there is a word
`w` over the vertex set such that two distinct letters `x`, `y` alternate in `w` (deleting all other
letters leaves `xyxy...` or `yxyx...`) iff `x` and `y` are adjacent. Petyuk proves that `S(n,2)` is
word-representable and that `S(2,k)`, `S(3,k)` are not for `k >= 3`, and conjectures that `S(n,k)` is
non-word-representable for all `n >= 4` and `k >= 3`.

Conventions: words of length `n` are `Fin n → Fin k`; following the standard definition (Kitaev),
the representing word must contain every vertex at least once. Alternation of `x` and `y` in `w` is
expressed as: the sublist of `w` consisting of the occurrences of `x` and `y` has no two equal
consecutive entries.
-/

namespace OMA.S_arxiv_2210_14762

/-- The de Bruijn shift relation: `v` is obtained from `u = x_1 ... x_n` as `x_2 ... x_n x_(n+1)`,
i.e. `u (i+1) = v i` for all valid `i`. -/
def Shift (n k : ℕ) (u v : Fin n → Fin k) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 → u j = v i

/-- The simplified de Bruijn graph `S(n,k)`: the undirected, loopless version of the de Bruijn
graph `B(n,k)` on words of length `n` over a `k`-letter alphabet. -/
def S (n k : ℕ) : SimpleGraph (Fin n → Fin k) :=
  SimpleGraph.fromRel (Shift n k)

/-- Letters `x` and `y` alternate in `w`: after deleting all other letters, no two consecutive
letters are equal. -/
def Alternate {V : Type*} [DecidableEq V] (w : List V) (x y : V) : Prop :=
  let l := w.filter (fun z => z = x ∨ z = y)
  ∀ i : ℕ, i + 1 < l.length → l.getD i x ≠ l.getD (i + 1) x

/-- A graph is word-representable if some word containing every vertex has the property that
distinct `x`, `y` alternate in it iff they are adjacent. -/
def WordRepresentable {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ w : List V, (∀ v : V, v ∈ w) ∧ ∀ x y : V, x ≠ y → (G.Adj x y ↔ Alternate w x y)

theorem main : ∀ n k : ℕ, 4 ≤ n → 3 ≤ k → ¬ WordRepresentable (S n k) := by
  sorry

end OMA.S_arxiv_2210_14762
