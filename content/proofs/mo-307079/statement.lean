import Mathlib

/-! # Do the absolute roots restricting to a given root form a Galois orbit?
https://mathoverflow.net/questions/307079

Root-datum formulation for the inner real form of type A3 (the reduced-norm-one
quaternionic group). The basis is ordered by the two quaternionic lines.
Characters of the split torus are integers, using diag(t, t, t⁻¹, t⁻¹).
-/
namespace OMA.S_mo_307079

abbrev AbsoluteRoot := {p : Fin 4 × Fin 4 // p.1 ≠ p.2}

def splitWeight (i : Fin 4) : ℤ := if i.val < 2 then 1 else -1

def restrictRoot (r : AbsoluteRoot) : ℤ := splitWeight r.val.1 - splitWeight r.val.2

/-- Ordinary complex conjugation on the diagonal character coordinates. -/
def conjugation : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

/-- The Weyl correction in the anisotropic kernel of the minimal parabolic. -/
def correction : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

def star (g : Bool) (r : AbsoluteRoot) : AbsoluteRoot :=
  let p := if g then correction * conjugation else 1
  ⟨(p r.val.1, p r.val.2), fun h => r.property (p.injective h)⟩

theorem main : ∀ a : ℤ, a ≠ 0 → (∃ r : AbsoluteRoot, restrictRoot r = a) →
    ∀ r s : AbsoluteRoot, restrictRoot r = a → restrictRoot s = a →
      ∃ g : Bool, star g r = s := by sorry

end OMA.S_mo_307079
