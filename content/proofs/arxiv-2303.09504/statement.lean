import Mathlib

namespace OMA.S_arxiv_2303_09504

/-- The Artin braid relations in the free group. An off-diagonal
Coxeter entry of zero denotes an infinite label and contributes no relation. -/
private def braidRelations {n : ℕ} (M : CoxeterMatrix (Fin n)) :
    Set (FreeGroup (Fin n)) :=
  {r | ∃ i j : Fin n, i ≠ j ∧ 0 < M i j ∧
    r = ((CoxeterSystem.alternatingWord i j (M i j)).map FreeGroup.of).prod *
      (((CoxeterSystem.alternatingWord j i (M i j)).map FreeGroup.of).prod)⁻¹}

/-- Positive words in the Artin generators form the monoid used as the
Cayley generating set, by the embedding theorem cited in Section 1. -/
private def monoidCayley {n : ℕ} (M : CoxeterMatrix (Fin n)) :
    SimpleGraph (PresentedGroup (braidRelations M)) :=
  SimpleGraph.mulCayley
    (Submonoid.closure (Set.range (PresentedGroup.of (rels := braidRelations M))))

/-- Boyd, Charney, Morris-Wright and Rees, Section 1.
Infinite type means that the associated Coxeter group is infinite. The
Cayley graph is connected since its generating set includes the Artin generators. -/
theorem main :
    ∀ (n : ℕ) (M : CoxeterMatrix (Fin n)), Infinite M.Group →
      ∀ R : ℕ, ∃ g : PresentedGroup (braidRelations M), R < (monoidCayley M).dist 1 g := by
  sorry

end OMA.S_arxiv_2303_09504
