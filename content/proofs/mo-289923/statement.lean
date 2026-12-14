import Mathlib

/-!
# Representations theory of Groups with compact quotient

Source: https://mathoverflow.net/questions/289923
Credit: @bufoproover

Let G be a locally profinite group and H a closed normal subgroup such that
G/H is profinite. For an irreducible smooth representation ρ of G, is the
restriction of ρ to H completely reducible, as in Clifford theory? The
statement below is the affirmative answer to this question.

Locally profinite means Hausdorff, locally compact, and totally disconnected.
The quotient G/H has the quotient topology, and profinite means compact,
Hausdorff, and totally disconnected. The coefficient field is arbitrary,
and there is no dimension restriction. Smoothness means that every vector
has an open stabilizer in G. Irreducibility means that the space is nonzero
and has no proper nonzero invariant subspace. Restriction uses the same
vector space and the action along the inclusion H → G. Complete reducibility
means being an algebraic direct sum of irreducible subrepresentations, with
no finiteness requirement on the sum. Equivalently, every invariant subspace
has an invariant complement.
-/

namespace OMA.S_mo_289923

theorem main :
    ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
      (H : Subgroup G) [H.Normal] (_ : IsClosed (H : Set G))
      [CompactSpace (G ⧸ H)] [T2Space (G ⧸ H)] [TotallyDisconnectedSpace (G ⧸ H)]
      (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V]
      (ρ : Representation k G V),
      Representation.IsIrreducible ρ →
      (∀ v : V, IsOpen {g : G | ρ g v = v}) →
      Representation.IsSemisimpleRepresentation
        (MonoidHom.comp ρ H.subtype : Representation k H V) := by
  sorry

end OMA.S_mo_289923
