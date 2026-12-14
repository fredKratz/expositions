import Mathlib

/-!
# Finite quotients of surface braid groups

Source: https://mathoverflow.net/questions/350050
Credit: @bufoproover

Let Σ_b be a closed connected orientable surface of genus b ≥ 2. Let
P₂(Σ_b) be its pure braid group on two strands, and let A₁₂ be the image
of the standard two-strand pure braid in an embedded disk. How can one
construct finite quotients π : P₂(Σ_b) → G in which π(A₁₂) is nontrivial?
Are there examples beyond the finite Heisenberg and other extraspecial
examples mentioned in the post? Can these quotients be classified, and
what is the smallest possible order of G as a function of b?

A finite quotient means a surjective group homomorphism to a finite
group. There is no restriction on the order of π(A₁₂) except that it
exceed one. The minimum-order clause states the proposed answer in
Question 6.3 of Polizzi and Sabatino, arXiv:2512.18817v2: for each b ≥ 2,
the order 2^(2b+1) is attained and no smaller order is attained. For the
different-examples clause, the Heisenberg groups from Causin and Polizzi
are included among the extraspecial groups. A finite group is
extraspecial if it is a p-group for a prime p and its center, derived
subgroup and Frattini subgroup coincide and have order p.

For construction and classification at each positive order n, assign
permutations of Fin n to the generators. Retain the tuples satisfying
the relators for which the permutation assigned to A₁₂ is nonidentity
and the generated subgroup acts regularly: for each pair of points
there is exactly one group element sending the first to the second.
The quotient map sends each generator to its assigned permutation.
Every quotient map is obtained this way after identifying its target
with a generated subgroup. For the classification of target groups,
two retained tuples at the same order give isomorphic groups exactly
when their generated subgroups are conjugate in the symmetric group.

The presentation below is the Reidemeister–Schreier rewrite of
Bellingeri, Theorem 1.2, for two strands, using coset representatives
1 and σ⁻¹, where σ is the disk half-twist. The label `none` represents
z = σ² = A₁₂. The other labels record the copy and the handle-generator
kind as two Booleans: `false` denotes the original copy and kind a,
and `true` denotes the σ⁻¹-conjugate copy and kind b, respectively.
The index i : Fin b represents handle i + 1. The two surface products
are in increasing handle order. Commutators are xyx⁻¹y⁻¹, and an
equation L = R contributes the relator LR⁻¹.
-/

namespace OMA.S_mo_350050

open scoped commutatorElement

abbrev Generator (b : ℕ) := Option (Bool × Bool × Fin b)

def pureRelators (b : ℕ) : Set (FreeGroup (Generator b)) :=
  let z : FreeGroup (Generator b) := FreeGroup.of none
  let u (copy kind : Bool) (i : Fin b) : FreeGroup (Generator b) :=
    FreeGroup.of (some (copy, kind, i))
  let x := u false
  let y := u true
  {w |
    (∃ (i : Fin b) (c : Bool),
      w = y c i * z⁻¹ * x c i * (x c i * y c i * z⁻¹)⁻¹ ∨
      w = z⁻¹ * x c i * y c i * (y c i * z⁻¹ * x c i)⁻¹) ∨
    (∃ (i j : Fin b) (c d : Bool), i < j ∧
      (w = y c i * x d j * (x d j * y c i)⁻¹ ∨
       w = z⁻¹ * x c i * z * y d j * (y d j * z⁻¹ * x c i * z)⁻¹)) ∨
    (∃ i : Fin b,
      w = y false i * z⁻¹ * x true i * (x true i * y false i)⁻¹ ∨
      w = z⁻¹ * x false i * y true i * (y true i * z⁻¹ * x false i * z)⁻¹) ∨
    (∃ s : Bool,
      w = (List.ofFn fun i : Fin b => ⁅u s false i, (u s true i)⁻¹⁆).prod * z⁻¹)}

abbrev PureBraidGroup (b : ℕ) := PresentedGroup (pureRelators b)

noncomputable def braidGenerator (b : ℕ) (s : Generator b) : PureBraidGroup b :=
  PresentedGroup.of (rels := pureRelators b) s

noncomputable def a12 (b : ℕ) : PureBraidGroup b :=
  braidGenerator b none

def IsAdmissible (b : ℕ) {G : Type*} [Group G] (π : PureBraidGroup b →* G) : Prop :=
  Function.Surjective π ∧ π (a12 b) ≠ 1

def quotientOrders (b : ℕ) : Set ℕ :=
  {n | ∃ (G : Type) (g : Group G),
    letI : Group G := g
    Finite G ∧ Nat.card G = n ∧ ∃ π : PureBraidGroup b →* G, IsAdmissible b π}

def IsExtraspecial (G : Type*) [Group G] : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ IsPGroup p G ∧
    Nat.card (↥(Subgroup.center G)) = p ∧
    commutator G = Subgroup.center G ∧ frattini G = Subgroup.center G

def permutationGroup {b n : ℕ} (f : Generator b → Equiv.Perm (Fin n)) :
    Subgroup (Equiv.Perm (Fin n)) :=
  Subgroup.closure (Set.range f)

def IsQuotientTuple {b n : ℕ} (f : Generator b → Equiv.Perm (Fin n)) : Prop :=
  0 < n ∧ f none ≠ 1 ∧
    (∀ w ∈ pureRelators b, FreeGroup.lift f w = 1) ∧
    (∀ x y : Fin n, ∃! h : ↥(permutationGroup f), (h : Equiv.Perm (Fin n)) x = y)

theorem main : ∀ b : ℕ, 2 ≤ b →
    IsLeast (quotientOrders b) (2 ^ (2 * b + 1)) ∧
    (∃ (G : Type) (g : Group G),
      letI : Group G := g
      Finite G ∧ ¬ IsExtraspecial G ∧
        ∃ π : PureBraidGroup b →* G, IsAdmissible b π) ∧
    (∀ (n : ℕ) (f : Generator b → Equiv.Perm (Fin n)), IsQuotientTuple f →
      Nat.card (↥(permutationGroup f)) = n ∧
        ∃ π : PureBraidGroup b →* ↥(permutationGroup f),
          IsAdmissible b π ∧
            ∀ s : Generator b, (π (braidGenerator b s) : Equiv.Perm (Fin n)) = f s) ∧
    (∀ (G : Type*) [Group G] [Finite G] (π : PureBraidGroup b →* G),
      IsAdmissible b π →
        ∃ f : Generator b → Equiv.Perm (Fin (Nat.card G)),
          IsQuotientTuple f ∧
            ∃ e : G ≃* ↥(permutationGroup f),
              ∀ s : Generator b,
                (e (π (braidGenerator b s)) : Equiv.Perm (Fin (Nat.card G))) = f s) ∧
    (∀ (n : ℕ) (f₁ f₂ : Generator b → Equiv.Perm (Fin n)),
      IsQuotientTuple f₁ → IsQuotientTuple f₂ →
        (Nonempty (↥(permutationGroup f₁) ≃* ↥(permutationGroup f₂)) ↔
          ∃ τ : Equiv.Perm (Fin n), ∀ p : Equiv.Perm (Fin n),
            p ∈ permutationGroup f₁ ↔ τ * p * τ⁻¹ ∈ permutationGroup f₂)) := by
  sorry

end OMA.S_mo_350050
