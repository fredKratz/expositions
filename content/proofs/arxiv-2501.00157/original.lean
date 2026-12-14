import OMAStatements.S_arxiv_2501_00157
import Mathlib

open MvPolynomial OMA.S_arxiv_2501_00157

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2501_00157.main) := by
  intro h
  let H : Fin 3 → Finset (Fin 3) := fun _ => Finset.univ
  let a : Fin 3 → Fin 3 → ZMod 3 := fun _ v => if v = 2 then -1 else 1
  obtain ⟨d, hd, hb⟩ := h (ZMod 3) 3 3 H a (fun _ => by simp [H]) (fun _ i _ => by fin_cases i <;> decide)
  have hed : edgeDensity H ≤ 1 := Finset.sup'_le _ _ fun S _ => by
    by_cases hU : S = Finset.univ
    · subst hU; norm_num [edgesIn, H]
    · simp [edgesIn, H, show ¬ Finset.univ ⊆ S from fun h => hU (Finset.univ_subset_iff.mp h)]
  have hc : ⌈edgeDensity H⌉₊ ≤ 1 := Nat.ceil_le.2 hed
  have hp : hypergraphPoly H a = X 0 ^ 3 + X 1 ^ 3 - X 2 ^ 3 := by
    rw [show hypergraphPoly H a = (X 0 + X 1 - X 2) ^ 3 by
      simp [hypergraphPoly, H, a, Fin.sum_univ_three]; ring, sub_pow_char, add_pow_char]
  have hs (i : Fin 3) : Finsupp.single i 3 ≠ d := fun he => by
    have := hb i; rw [← he, Finsupp.single_eq_same] at this; omega
  simp [hp, coeff_X_pow, hs] at hd

