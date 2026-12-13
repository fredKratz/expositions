import Mathlib

/-!
# Global rock-salt optimality

Laurent Bétermin, Markus Faulhuber, Hans Knüpfer,
*On the optimality of the rock-salt structure among lattices with charge distributions*,
https://arxiv.org/abs/2004.04553, Conjecture 2.7.

An invertible matrix gives a lattice basis by its columns. The integer
coordinates identify the lattice with `Fin d → ℤ`; the period cell
consists of the coordinates from zero to the period minus one.
-/

namespace OMA.S_arxiv_2004_04553

open Matrix
open scoped BigOperators

abbrev Coordinates (d : ℕ) := Fin d → ℤ
abbrev BasisMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

noncomputable def sqDistance {d : ℕ} (B : BasisMatrix d) (z : Coordinates d) : ℝ :=
  ∑ i, (B.mulVec (fun i => (z i : ℝ)) i) ^ 2

noncomputable def representative {d N : ℕ} (a : Fin d → Fin N) : Coordinates d :=
  fun i => (a i).val

def Admissible {d : ℕ} (N : ℕ) (charge : Coordinates d → ℝ) : Prop :=
  0 < N ∧ 0 < charge 0 ∧
    (∀ x i, charge (x + Pi.single i (N : ℤ)) = charge x) ∧
    ∑ a : Fin d → Fin N, charge (representative a) ^ 2 = (N : ℝ) ^ d

noncomputable def correlation {d : ℕ} (N : ℕ) (charge : Coordinates d → ℝ)
    (z : Coordinates d) : ℝ :=
  (∑ a : Fin d → Fin N, charge (representative a) * charge (representative a + z)) /
    (N : ℝ) ^ d

noncomputable def energy {d : ℕ} (B : BasisMatrix d) (N : ℕ)
    (charge : Coordinates d → ℝ) (f g : ℝ → ℝ) : ℝ :=
  ∑' z : Coordinates d, if z = 0 then 0 else
    f (sqDistance B z) + correlation N charge z * g (sqDistance B z)

noncomputable def alternate {d : ℕ} (z : Coordinates d) : ℝ :=
  if (∑ i, z i) % 2 = 0 then 1 else -1

def GloballyMinimal {d : ℕ} (f g : ℝ → ℝ) (B : BasisMatrix d)
    (N : ℕ) (charge : Coordinates d → ℝ) : Prop :=
  B.det ≠ 0 ∧ Admissible N charge ∧
    ∀ (C : BasisMatrix d) (M : ℕ) (ψ : Coordinates d → ℝ),
      C.det ≠ 0 → Admissible M ψ → energy B N charge f g ≤ energy C M ψ f g

noncomputable def inversePower (p r : ℝ) : ℝ := r ^ (-p)
noncomputable def gaussian (α r : ℝ) : ℝ := Real.exp (-Real.pi * α * r)

noncomputable def zeta {d : ℕ} (charge : Coordinates d → ℝ) (p : ℝ) : ℝ :=
  ∑' z : Coordinates d, if z = 0 then 0 else charge z * inversePower p (sqDistance 1 z)

noncomputable def optimalVolume (d : ℕ) (p q : ℝ) : ℝ :=
  ((p * zeta (fun _ : Coordinates d => 1) p) /
      (-q * zeta (@alternate d) q)) ^ ((d : ℝ) / (2 * (p - q)))

/-- Conjecture 2.7, with the cube edge length used to parametrize its volume. -/
theorem main : ∀ d : ℕ, 1 ≤ d → ∃ δ₀ δ₁ : ℝ, 0 < δ₀ ∧ 0 < δ₁ ∧
    (∀ p q : ℝ, (d : ℝ) / 2 < p → (d : ℝ) / 2 < q → δ₀ < p - q →
      ∃ s : ℝ, 0 < s ∧ s ^ d = optimalVolume d p q ∧
        GloballyMinimal (inversePower p) (inversePower q) (s • (1 : BasisMatrix d))
          2 alternate) ∧
    (∀ α β : ℝ, 0 < α → α < β → δ₁ < β - α →
      ∃ s : ℝ, 0 < s ∧
        GloballyMinimal (gaussian β) (gaussian α) (s • (1 : BasisMatrix d))
          2 alternate) := by
  sorry

end OMA.S_arxiv_2004_04553
