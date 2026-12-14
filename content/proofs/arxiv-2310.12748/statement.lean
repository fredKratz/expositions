import Mathlib

/-!
# Selfextensions of indecomposable modules over group algebras

Source: https://arxiv.org/abs/2310.12748
Credit: Sudharsan Rajendiran

B. Böhmler, K. Erdmann, V. Klász and R. Marczinzik, Selfextensions of modules over group algebras (arXiv 2310.12748).
Question posed in the abstract: let `KG` be the group algebra of a finite group `G` over a field
`K` and `M` an indecomposable `KG`-module. Does `Ext^1_{KG}(M, M) ≠ 0` imply
`Ext^i_{KG}(M, M) ≠ 0` for all `i ≥ 1`? The authors give a positive answer in several special
cases (periodic groups, Nakayama algebras, simple modules in tame blocks) and computer evidence,
so we state the positive answer.

Conventions: `KG` is `MonoidAlgebra K G`; modules are finitely generated (equivalently finite
dimensional over `K`, as in the paper), taken as objects of `ModuleCat (MonoidAlgebra K G)`;
indecomposable is `CategoryTheory.Indecomposable` (nonzero and not a nontrivial biproduct);
`Ext^i(M, M)` is Mathlib's `CategoryTheory.Abelian.Ext M M i` (with the standard `HasExt`
instance) and `≠ 0` is expressed as `Nontrivial`.
-/

namespace OMA.S_arxiv_2310_12748

open CategoryTheory

theorem main :
    ∀ (G : Type) [Group G] [Finite G] (K : Type) [Field K]
      (M : ModuleCat.{0} (MonoidAlgebra K G)),
      Module.Finite (MonoidAlgebra K G) M → Indecomposable M →
      letI : HasExt.{1} (ModuleCat.{0} (MonoidAlgebra K G)) := HasExt.standard _
      Nontrivial (Abelian.Ext M M 1) →
        ∀ i : ℕ, 1 ≤ i → Nontrivial (Abelian.Ext M M i) := by
  sorry

end OMA.S_arxiv_2310_12748
