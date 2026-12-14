import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_1806_00968

/-- Models K₁ through K₅, then G₁ through G₄, in the order of Tables 3 and 4. -/
private def models : Fin 9 → Finset (ℤ × ℤ) :=
  ![{(-2, -1), (-1, -2), (0, 1), (1, 0)},
    {(-2, 0), (-1, -1), (0, -2), (1, 1)},
    {(-2, -1), (-1, -2), (-1, -1), (0, 1), (1, 0)},
    {(-2, 0), (-1, -1), (-1, 0), (0, -2), (0, -1), (1, 1)},
    {(-2, -1), (-2, 0), (-1, -2), (-1, -1), (0, -2), (0, 1), (1, 0), (1, 1)},
    {(-2, -1), (-1, 0), (0, 1), (1, 0)},
    {(-2, -1), (-1, 1), (0, -1), (1, 1)},
    {(-2, -1), (-1, 0), (-1, 1), (0, -1), (1, 1)},
    {(-2, -1), (-2, 0), (1, 0), (1, 1)}]

private def position {S : Finset (ℤ × ℤ)} {n : ℕ}
    (steps : Fin n → ↥S) (j : ℕ) : ℤ × ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < j), (steps i).val

private noncomputable def series (S : Finset (ℤ × ℤ))
    (terminal : ℤ × ℤ → Prop) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    (Nat.card {steps : Fin n → ↥S //
      (∀ j ≤ n, 0 ≤ (position steps j).1 ∧ 0 ≤ (position steps j).2) ∧
      terminal (position steps n)} : ℚ)

private def IsDFinite (f : PowerSeries ℚ) : Prop :=
  ∃ r : ℕ, ∃ c : Fin (r + 1) → Polynomial ℚ,
    (∃ j, c j ≠ 0) ∧
    (∑ j : Fin (r + 1), (c j : PowerSeries ℚ) *
      ((PowerSeries.derivative ℚ)^[j.val]) f) = 0

/-- The D-finiteness predictions of Bostan, Bousquet-Mélou and Melczer,
Section 8.4, for the excursion and all-walk specializations Q(0,0;t) and
Q(1,1;t). Bonnet and Hardouin (arXiv:2405.03508, Section 2.2) proved
algebraicity for the G₂ and G₃ excursion series. -/
theorem main :
    ∀ i : Fin 9,
      let excursions := series (models i) (· = (0, 0))
      let walks := series (models i) (fun _ => True)
      IsDFinite excursions ∧ IsDFinite walks := by
  sorry

end OMA.S_arxiv_1806_00968
