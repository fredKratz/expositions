import Mathlib
/-! Level n-structure as defined by Mumford in GIT
https://mathoverflow.net/questions/90729

Affine sections of the constant elliptic curve y²=x³−x omit the identity at infinity.
In characteristic zero a pair of affine points is a basis of E[2] exactly when both equal their inverses and are distinct: E[2] is a two-dimensional F₂-space. Inversion is (x,y) ↦ (x,-y).
-/
namespace OMA.S_mo_90729
abbrev D := DualNumber ℂ
def OnCurve (P : D × D) : Prop := P.2 ^ 2 = P.1 ^ 3 - P.1
def FiberBasis (P Q : D × D) : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (f : D →+* K), f P.2 = 0 ∧ f Q.2 = 0 ∧ f P.1 ≠ f Q.1
theorem main : ∀ P Q : D × D, OnCurve P → OnCurve Q → FiberBasis P Q → P.2 = -P.2 ∧ Q.2 = -Q.2 := by sorry
end OMA.S_mo_90729
