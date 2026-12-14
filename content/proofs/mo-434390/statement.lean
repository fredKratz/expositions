import Mathlib

/-! Source: Taras Banakh, https://mathoverflow.net/questions/434390 (CC BY-SA).
The finite union is indexed by Fin n. Taking n = 1 gives the second question. -/

namespace OMA.S_mo_434390

theorem main : ∀ (S : Type*) [Semigroup S] (n : ℕ) (a : Fin n → S) (b : S),
    (∀ x : S, ∃ (i : Fin n) (s : S), b = a i * x * s * x * a i) →
    ∃ e : S, e * e = e := by sorry

end OMA.S_mo_434390
