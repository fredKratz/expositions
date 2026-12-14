import Mathlib

/-!
# Definability in the substructure ordering of finite directed graphs

Source: https://arxiv.org/abs/1806.09209
Credit: @lightsmite

Á. Kunos (arXiv 1806.09209, 2018; v3 2021), Conjecture 4: "The automorphism group of the partial
order (D; ⊑) is isomorphic to (Z₂⁴ × S₄) ⋊_α Z₂", where α(0) = id and, for p, q, r, s ∈ {0, 1} and
π ∈ S₄ (the symmetric group on {A, B, C, D}),
  α(1) : (p, q, r, s, π) ↦ (q, p, s, r, (BC) π (BC)).
(Theorem 3 of the paper proves only that the automorphism group is finite.)

Definitions, following the paper:
* A digraph is a pair `(V, E)` with `V` a nonempty set and `E ⊆ V²` (loops allowed). Every finite
  one is isomorphic to a Mathlib `Digraph (Fin (n + 1))`; `FinDigraph` is the type of these.
* `D` is the set of isomorphism types of finite digraphs: the quotient of `FinDigraph` by
  isomorphism (a bijection of vertex sets preserving and reflecting edges).
* `G ⊑ G'` (substructure) iff `G` is isomorphic to an induced substructure of `G'`, i.e. there is an
  injective map of vertices preserving and reflecting edges (loops included). On `D` it is stated
  through representatives: `x ⊑ y` iff some representatives of `x` and `y` are in this relation
  (the relation is isomorphism-invariant, so this is the paper's relation).
* The automorphism group of `(D; ⊑)` is the group `SubLE ≃r SubLE` of bijections `φ : D → D` with
  `x ⊑ y ↔ φ x ⊑ φ y`, under composition.
* The target group: `Z₂⁴` is `Fin 4 → Multiplicative (ZMod 2)` with coordinates `0, 1, 2, 3` for
  `p, q, r, s`; `S₄` is `Equiv.Perm (Fin 4)` with `A, B, C, D` labelled `0, 1, 2, 3`, so
  `(BC) = Equiv.swap 1 2`; `Z₂` is `Multiplicative (ZMod 2)`. `alphaOne` is the automorphism
  `(p, q, r, s, π) ↦ (q, p, s, r, (BC) π (BC))` and `alpha` sends `0 ↦ id`, `1 ↦ alphaOne`.
  The group has 768 elements, as the paper notes (checked with `Nat.card` in a scratch file).
-/

namespace OMA.S_arxiv_1806_09209

/-- Finite digraphs (loops allowed) on a nonempty vertex set `Fin (n + 1)`. -/
def FinDigraph : Type := Σ n : ℕ, Digraph (Fin (n + 1))

/-- Isomorphism of finite digraphs. -/
def IsIsoRel (G H : FinDigraph) : Prop :=
  ∃ e : Fin (G.1 + 1) ≃ Fin (H.1 + 1), ∀ a b, G.2.Adj a b ↔ H.2.Adj (e a) (e b)

/-- `G` is isomorphic to an induced substructure of `H`. -/
def IsSubstructure (G H : FinDigraph) : Prop :=
  ∃ f : Fin (G.1 + 1) → Fin (H.1 + 1), Function.Injective f ∧
    ∀ a b, G.2.Adj a b ↔ H.2.Adj (f a) (f b)

/-- `D`: isomorphism types of finite digraphs. -/
def D : Type := Quot IsIsoRel

/-- The substructure ordering `⊑` on `D`. -/
def SubLE (x y : D) : Prop :=
  ∃ G H : FinDigraph, Quot.mk _ G = x ∧ Quot.mk _ H = y ∧ IsSubstructure G H

/-- `Z₂⁴ × S₄`. -/
abbrev N : Type := (Fin 4 → Multiplicative (ZMod 2)) × Equiv.Perm (Fin 4)

/-- The coordinate permutation `p ↔ q`, `r ↔ s`. -/
def coordSwap : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

/-- `α(1) : (p, q, r, s, π) ↦ (q, p, s, r, (BC) π (BC))`. -/
def alphaOne : N ≃* N where
  toFun x := (fun i => x.1 (coordSwap i), Equiv.swap 1 2 * x.2 * Equiv.swap 1 2)
  invFun x := (fun i => x.1 (coordSwap i), Equiv.swap 1 2 * x.2 * Equiv.swap 1 2)
  left_inv x := Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (by ext k; simp [Equiv.Perm.mul_apply])
  right_inv x := Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (by ext k; simp [Equiv.Perm.mul_apply])
  map_mul' x y := Prod.ext rfl (by ext k; simp [Equiv.Perm.mul_apply])

/-- `α : Z₂ → Aut(Z₂⁴ × S₄)`, `α(0) = id`, `α(1) = alphaOne`. -/
def alpha : Multiplicative (ZMod 2) →* MulAut N where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else alphaOne
  map_one' := by simp
  map_mul' g h := by
    have hsq : alphaOne * alphaOne = 1 :=
      MulEquiv.ext fun x => Prod.ext (funext fun i => by fin_cases i <;> rfl)
        (by ext k; simp [alphaOne, Equiv.Perm.mul_apply])
    have key : ∀ a b : ZMod 2, (if a + b = 0 then (1 : MulAut N) else alphaOne) =
        (if a = 0 then 1 else alphaOne) * (if b = 0 then 1 else alphaOne) := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [hsq] <;> rfl
    exact key (Multiplicative.toAdd g) (Multiplicative.toAdd h)

theorem main : Nonempty ((SubLE ≃r SubLE) ≃* (N ⋊[alpha] Multiplicative (ZMod 2))) := by
  sorry

end OMA.S_arxiv_1806_09209
