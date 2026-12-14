import Mathlib

/-!
# On the irreducible submodules of adjoint representations

Source: https://mathoverflow.net/questions/466554
Credit: @Aryan-Poonacha

For every irreducible $k[H]$-module $A⊂\mathrm{ad}^{0}$, is there
an element $x∈A$ and a nontrivial element $g∈H$ such that $x$ is
$g$ invariant?

I take the fixed vector to be nonzero, as the question about freeness
and Kenta Suzuki's comment indicate. The statement includes the case
$n≥3$ asked about at the end. There are no further asks.
The question had no accepted answer on 2026-11-29. The answer and proof
here are this submission's own.
-/

namespace OMA.S_mo_466554

theorem main : ∀ (k : Type*) [Field k] [Fintype k] (p n : ℕ)
    [Fact p.Prime] [CharP k p] (hn : 2 ≤ n)
    (H : Subgroup (Matrix (Fin n) (Fin n) k)ˣ)
    (hcop : Nat.Coprime (Nat.card H) p)
    (hirr : ∀ W : Submodule (AlgebraicClosure k) (Fin n → AlgebraicClosure k),
      (∀ (g : H) (v : Fin n → AlgebraicClosure k), v ∈ W →
        (g.val.val.map (algebraMap k (AlgebraicClosure k))).mulVec v ∈ W) →
      W = ⊥ ∨ W = ⊤),
    let conjH := fun (g : H) (x : Matrix (Fin n) (Fin n) k) =>
      g.val.val * x * (g.val⁻¹).val
    let stable := fun B : Submodule k (Matrix (Fin n) (Fin n) k) =>
      ∀ (g : H) (x : Matrix (Fin n) (Fin n) k), x ∈ B → conjH g x ∈ B
    ∀ A : Submodule k (Matrix (Fin n) (Fin n) k),
      (∀ x ∈ A, Matrix.trace x = 0) → stable A → A ≠ ⊥ →
      (∀ B : Submodule k (Matrix (Fin n) (Fin n) k),
        B ≤ A → stable B → B = ⊥ ∨ B = A) →
      ∃ x ∈ A, x ≠ 0 ∧ ∃ g : H, g ≠ 1 ∧ conjH g x = x := by
  sorry

end OMA.S_mo_466554
