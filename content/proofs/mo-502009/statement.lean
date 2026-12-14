import Mathlib

/-!
# Are there spaces without a Fan-Gottesman compactification?

Source: https://mathoverflow.net/questions/502009
Credit: @huddster2000

Definitions from the question (Jakobian). A Fan-Gottesman base on a space `X` is an open base
`𝓑` such that
1. `∅, X ∈ 𝓑`;
2. `U ∈ 𝓑` implies `X \ closure U ∈ 𝓑`;
3. `U, V ∈ 𝓑` implies `U ∩ V ∈ 𝓑`;
4. if `closure V ⊆ U` with `V ∈ 𝓑` and `U` open, then `closure V ⊆ R ⊆ closure R ⊆ U` for some
   `R ∈ 𝓑`.
For a `T₃` space with a Fan-Gottesman base `𝓑`, the space `b_𝓑 X` of maximal binding families is a
compactification of `X` (Proposition 1 of the question, the classical Fan-Gottesman
construction), and a compactification is called Fan-Gottesman if it is equivalent to `b_𝓑 X` for
some Fan-Gottesman base `𝓑`.

Question 1 of the post: does every `T_{3.5}` space have a Fan-Gottesman compactification?

Conventions and reduction:
* By Definition 5 a space has a Fan-Gottesman compactification exactly when it has a
  Fan-Gottesman base (one direction is the definition, the other is Proposition 1, since every
  `T_{3.5}` space is `T₃`). So Question 1 is stated as: every `T_{3.5}` space has a
  Fan-Gottesman base.
* `T_{3.5}` is Mathlib `T35Space` (completely regular and `T₁`); an open base is
  `TopologicalSpace.IsTopologicalBasis`.
* Questions 2-4 of the post are not stated here.
* `main` states the affirmative answer to Question 1; a disproof (a `T_{3.5}` space with no
  Fan-Gottesman base) answers the title question yes.
-/

namespace OMA.S_mo_502009

open Set

/-- A Fan-Gottesman base on `X`. -/
def IsFanGottesmanBase {X : Type} [TopologicalSpace X] (B : Set (Set X)) : Prop :=
  TopologicalSpace.IsTopologicalBasis B ∧ ∅ ∈ B ∧ univ ∈ B ∧
    (∀ U ∈ B, (closure U)ᶜ ∈ B) ∧
    (∀ U ∈ B, ∀ V ∈ B, U ∩ V ∈ B) ∧
    (∀ V ∈ B, ∀ U : Set X, IsOpen U → closure V ⊆ U →
      ∃ R ∈ B, closure V ⊆ R ∧ closure R ⊆ U)

/-- Every `T_{3.5}` space has a Fan-Gottesman base, hence a Fan-Gottesman compactification. -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T35Space X],
      ∃ B : Set (Set X), IsFanGottesmanBase B := by
  sorry

end OMA.S_mo_502009
