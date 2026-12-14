import Mathlib

namespace OMA.S_arxiv_2609_25016

universe u

/-- The two relators of Section 3, equation (3.1) of Nielsen–Soelberg. -/
noncomputable def relatorsOne : Set (FreeGroup Bool) :=
  let x := FreeGroup.of false
  let y := FreeGroup.of true
  {y * x⁻¹ * y⁻¹ * x * y ^ 2 * x⁻¹ * (y⁻¹) ^ 2 * x⁻¹ * y * x * y⁻¹ * x,
    y * x⁻¹ * y * x * y⁻¹ * x⁻¹ * y * x⁻¹ * y * x⁻¹ * y⁻¹ * x}

inductive GenTwo where
  | a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8
  deriving DecidableEq

open GenTwo in
/-- The ten quadruples in equation (3.5), read as equal products. -/
noncomputable def relatorsTwo : Set (FreeGroup GenTwo) :=
  let a := FreeGroup.of (α := GenTwo)
  let r := fun i j k l => (a i * a j) * (a k * a l)⁻¹
  {r a1 a1 a2 a2, r a1 a2 a3 a3, r a1 a3 a4 a2, r a1 a4 a3 a2, r a1 a5 a3 a6,
    r a1 a7 a3 a8, r a2 a1 a5 a8, r a2 a3 a8 a7, r a2 a4 a5 a6, r a2 a5 a5 a1}

/-- The two-generator presentation following equation (4.2). -/
noncomputable def relatorsThree : Set (FreeGroup Bool) :=
  let x := FreeGroup.of false
  let y := FreeGroup.of true
  {(y * x) ^ 2 * (x * y) ^ 2, (x * y⁻¹) ^ 2 * (x * y) ^ 2}

abbrev G1 := PresentedGroup relatorsOne
abbrev G2 := PresentedGroup relatorsTwo
abbrev G3 := PresentedGroup relatorsThree

/-- Question 3.1 of https://arxiv.org/html/2609.25016. -/
theorem main :
    ∀ (R : Type u) [Ring R] [IsDomain R],
      IsDomain (MonoidAlgebra R G1) ∧ IsDomain (MonoidAlgebra R G2) ∧
        IsDomain (MonoidAlgebra R G3) := by
  sorry

end OMA.S_arxiv_2609_25016
