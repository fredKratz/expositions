import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic

/-!
Source: https://mathoverflow.net/questions/176479

Joint invexity is stated using the interpolation inequality in the question,
with λ in [0, 1]. The dimension restriction is kept as written in the source.
-/
namespace OMA.S_mo_176479

abbrev Factors (p r : ℕ) := Matrix (Fin p) (Fin r) ℝ × (Fin r → ℝ)

def loss {n p r : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (u : Factors p r) : ℝ :=
  ∑ i, (y i - ((X * u.1).mulVec u.2) i) ^ 2

theorem main : ∀ n p q r : ℕ, r ≤ min p q →
    ∀ (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ),
      ∃ η : Factors p r → Factors p r → Factors p r,
        ∀ (u v : Factors p r) (t : ℝ), 0 ≤ t → t ≤ 1 →
          loss X y (u + t • η u v) ≤ t * loss X y v + (1 - t) * loss X y u := by sorry

end OMA.S_mo_176479
