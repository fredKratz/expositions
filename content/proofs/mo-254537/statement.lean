import Mathlib

/-!
# Dimensions of three unitary irreducibles with an invariant tensor

Source: https://mathoverflow.net/questions/254537/possible-dimensions-for-triples-of-unitary-irreducible-representations-whose-ten
Credit: @romechenko

We ask whether the dimension criterion for locally maximally entangled
states is sufficient for realization by three irreducible unitary
representations. The source post omits the squares on the gcd terms.
We use the criterion in Theorem 1.1 and (1.5)–(1.6) of the paper linked
in that post, https://arxiv.org/abs/1801.03508. This gives the
non-strict inequality, including the boundary case of zero.

One can take the acting group to be a closed subgroup of the product
of the three unitary groups: pass to the closure of the joint image.
Invariant subspaces and invariant tensors are preserved in this passage.
-/

namespace OMA.S_mo_254537

abbrev Unitary (n : ℕ) := ↥(Matrix.unitaryGroup (Fin n) ℂ)

noncomputable def standardRepresentation (n : ℕ) :
    Representation ℂ (Unitary n) (Fin n → ℂ) :=
  (Units.coeHom (Module.End ℂ (Fin n → ℂ))).comp (Matrix.UnitaryGroup.embeddingGL (n := Fin n) (α := ℂ))

def dimensionCriterion (a b c : ℕ) : Prop :=
  a ^ 2 + b ^ 2 + c ^ 2 + (Nat.gcd (Nat.gcd a b) c) ^ 2 ≤
    a * b * c + (Nat.gcd a b) ^ 2 + (Nat.gcd a c) ^ 2 + (Nat.gcd b c) ^ 2

theorem main :
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      dimensionCriterion a b c →
      ∃ H : Subgroup (Unitary a × Unitary b × Unitary c),
        IsClosed (H : Set (Unitary a × Unitary b × Unitary c)) ∧
        let left : H →* Unitary a := (MonoidHom.fst _ _).comp H.subtype
        let right : H →* (Unitary b × Unitary c) := (MonoidHom.snd _ _).comp H.subtype
        let ρa := (standardRepresentation a).comp left
        let ρb := (standardRepresentation b).comp ((MonoidHom.fst _ _).comp right)
        let ρc := (standardRepresentation c).comp ((MonoidHom.snd _ _).comp right)
        Representation.IsIrreducible ρa ∧ Representation.IsIrreducible ρb ∧
          Representation.IsIrreducible ρc ∧
          ∃ v, v ≠ 0 ∧ ∀ h : H,
            Representation.tprod (Representation.tprod ρa ρb) ρc h v = v := by
  sorry

end OMA.S_mo_254537
