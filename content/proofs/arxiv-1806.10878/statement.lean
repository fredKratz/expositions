import Mathlib

/-!
Dostert and Vallentin, New dense superball packings in three dimensions,
Section 5, question (1). The family is determined by system (4) in Section 4.
The lattice basis has rows (-x,y,z), (z,-x,y), (y,z,-x). Lemma 2.2 of the
paper gives the packing property from the ordered solution of (4).

Source: https://arxiv.org/abs/1806.10878
Credit: @marcusbuffett
-/

namespace OMA.S_arxiv_1806_10878

theorem main : ∀ p : ℝ, 1.58 < p → p ≤ Real.logb 2 3 →
    ∃ x y z : ℝ, 0 ≤ y ∧ y ≤ x ∧ x ≤ z ∧
      x ^ p + y ^ p + z ^ p = 1 ∧
      (x - y) ^ p + (z - x) ^ p + (y + z) ^ p = 1 ∧
      3 * (-x + y + z) ^ p = 1 := by sorry

end OMA.S_arxiv_1806_10878
