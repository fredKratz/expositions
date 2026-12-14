import Mathlib

/-!
# Equivalence of covers in Quine's prime-implicant chart

Source: https://mathoverflow.net/questions/426988
Credit: @futurum-dev

Given a disjunctive normal form, select any collection of rows of its
prime-implicant chart whose crosses cover all its columns. Is the disjunction
of those rows equivalent to the original formula? The answer is yes for every
such cover. A cross means that the literals of the row are contained in the
column's conjunction of literals.
-/

namespace OMA.S_mo_426988

abbrev Term (n : ℕ) := Finset (Fin n × Bool)
abbrev DNF (n : ℕ) := Finset (Term n)

def Holds {n : ℕ} (assignment : Fin n → Bool) (t : Term n) : Prop :=
  ∀ lit ∈ t, assignment lit.1 = lit.2

def Satisfies {n : ℕ} (assignment : Fin n → Bool) (φ : DNF n) : Prop :=
  ∃ t ∈ φ, Holds assignment t

def Implicant {n : ℕ} (φ : DNF n) (t : Term n) : Prop :=
  ∀ assignment, Holds assignment t → Satisfies assignment φ

def PrimeImplicant {n : ℕ} (φ : DNF n) (t : Term n) : Prop :=
  (∃ assignment, Holds assignment t) ∧ Implicant φ t ∧
  ∀ s : Term n, s ⊂ t → ¬ Implicant φ s

theorem main : ∀ (n : ℕ) (φ rows : DNF n),
    (∀ row ∈ rows, PrimeImplicant φ row) →
    (∀ column ∈ φ, ∃ row ∈ rows, row ⊆ column) →
    ∀ assignment, Satisfies assignment rows ↔ Satisfies assignment φ := by
  sorry

end OMA.S_mo_426988
