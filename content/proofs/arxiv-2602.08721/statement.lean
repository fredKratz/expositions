import Mathlib

/-!
# Hilbert series of the Wilf–Zeilberger summand in Example III

Conjecture 3.5, highlighted as Conjecture 1.3 in the introduction of Kam
Cheong Au, arXiv:2602.08721v4.

Write (a,b,c,d,e) for the five parameters in the author's Example III
notebook at https://sites.google.com/view/kc-au/2602-08721 . The corresponding
paper coordinates are (a+e,b+e,c+e,d+e,e). We use the five denominator shifts
as coordinates (e,a-b+e,a-c+e,a-d+e,a-b-c-d). Both changes are invertible
rational linear maps and preserve the coefficient span in every degree.

In the denominator coordinates, the ten numerator shifts are half the sum
of all five coordinates minus the coordinates of an unordered pair. The
polynomial factor in the notebook has 55 terms when written in the five
elementary symmetric polynomials and n. The ten linear factors in the
notebook's denominator cancel the last factors in its numerator rising
factorials, giving the paper's index n−1.

The coefficients are rational. Their dimension over ℚ in ℕ → ℚ agrees with
their dimension over ℚ in ℕ → ℂ. We reindex positive integers by n+1.
-/

namespace OMA.S_arxiv_2602_08721

open scoped BigOperators

abbrev ParamSeries := MvPowerSeries (Fin 5) ℚ

noncomputable def elementary (k : ℕ) : ParamSeries :=
  ∑ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard k, ∏ i ∈ S, MvPowerSeries.X i

/-- Coefficients and exponents in the order e₁, e₂, e₃, e₄, e₅, n. -/
def polynomialTerms : List (ℚ × (Fin 6 → ℕ)) := [
  (1, ![0, 0, 0, 0, 1, 0]),
  (-1, ![0, 0, 1, 1, 0, 0]),
  (1, ![0, 1, 0, 0, 1, 0]),
  ((-1 / 2), ![1, 0, 0, 0, 1, 0]),
  ((1 / 2), ![1, 0, 2, 0, 0, 0]),
  ((1 / 2), ![1, 1, 0, 1, 0, 0]),
  ((-1 / 4), ![2, 0, 0, 0, 1, 0]),
  ((-1 / 2), ![2, 1, 1, 0, 0, 0]),
  ((-1 / 8), ![3, 0, 0, 1, 0, 0]),
  ((1 / 8), ![3, 2, 0, 0, 0, 0]),
  ((1 / 8), ![4, 0, 1, 0, 0, 0]),
  ((-1 / 16), ![5, 1, 0, 0, 0, 0]),
  ((1 / 128), ![7, 0, 0, 0, 0, 0]),
  (-5, ![0, 0, 0, 0, 1, 1]),
  (2, ![0, 0, 0, 1, 0, 1]),
  (1, ![0, 0, 2, 0, 0, 1]),
  (1, ![0, 1, 0, 1, 0, 1]),
  (3, ![1, 0, 0, 0, 1, 1]),
  (-1, ![1, 0, 0, 1, 0, 1]),
  (-2, ![1, 1, 1, 0, 0, 1]),
  ((-1 / 4), ![2, 0, 0, 1, 0, 1]),
  ((3 / 4), ![2, 2, 0, 0, 0, 1]),
  ((1 / 2), ![3, 0, 1, 0, 0, 1]),
  ((-3 / 8), ![4, 1, 0, 0, 0, 1]),
  ((3 / 64), ![6, 0, 0, 0, 0, 1]),
  (15, ![0, 0, 0, 0, 1, 2]),
  (-10, ![0, 0, 0, 1, 0, 2]),
  (4, ![0, 0, 1, 0, 0, 2]),
  (-2, ![0, 1, 1, 0, 0, 2]),
  ((9 / 2), ![1, 0, 0, 1, 0, 2]),
  (-2, ![1, 0, 1, 0, 0, 2]),
  ((3 / 2), ![1, 2, 0, 0, 0, 2]),
  (-1, ![2, 0, 1, 0, 0, 2]),
  ((-3 / 32), ![5, 0, 0, 0, 0, 2]),
  (25, ![0, 0, 0, 1, 0, 3]),
  (-20, ![0, 0, 1, 0, 0, 3]),
  (8, ![0, 1, 0, 0, 0, 3]),
  (1, ![0, 2, 0, 0, 0, 3]),
  (-6, ![1, 0, 1, 0, 0, 3]),
  (-4, ![1, 1, 0, 0, 0, 3]),
  (6, ![2, 1, 0, 0, 0, 3]),
  ((-25 / 16), ![4, 0, 0, 0, 0, 3]),
  (10, ![0, 0, 1, 0, 0, 4]),
  (-40, ![0, 1, 0, 0, 0, 4]),
  (16, ![1, 0, 0, 0, 0, 4]),
  (25, ![1, 1, 0, 0, 0, 4]),
  (-8, ![2, 0, 0, 0, 0, 4]),
  ((-29 / 8), ![3, 0, 0, 0, 0, 4]),
  (32, ![0, 0, 0, 0, 0, 5]),
  (62, ![0, 1, 0, 0, 0, 5]),
  (-96, ![1, 0, 0, 0, 0, 5]),
  ((73 / 4), ![2, 0, 0, 0, 0, 5]),
  (-160, ![0, 0, 0, 0, 0, 6]),
  ((287 / 2), ![1, 0, 0, 0, 0, 6]),
  (205, ![0, 0, 0, 0, 0, 7])
]

noncomputable def factorPolynomial (n : ℕ) : ParamSeries :=
  (polynomialTerms.map fun (c, powers) =>
    MvPowerSeries.C c * (n : ParamSeries) ^ powers 5 *
      ∏ i : Fin 5, elementary (i.val + 1) ^ powers i.castSucc).sum

noncomputable def rising (z : ParamSeries) (n : ℕ) : ParamSeries :=
  Polynomial.eval₂ MvPowerSeries.C z (ascPochhammer ℚ n)

def pairs : Finset (Fin 5 × Fin 5) :=
  (Finset.univ.product Finset.univ).filter (fun ij => ij.1 < ij.2)

/-- The Example III summand as its formal expansion at zero parameters. -/
noncomputable def summand (n : ℕ) : ParamSeries :=
  let mean : ParamSeries := MvPowerSeries.C (1/2 : ℚ) * elementary 1
  (-1 : ParamSeries) ^ (n - 1) * factorPolynomial n *
    (∏ ij ∈ pairs, rising (1 + mean - MvPowerSeries.X ij.1 - MvPowerSeries.X ij.2) (n - 1)) *
    (∏ i : Fin 5, rising (1 + MvPowerSeries.X i) (2 * n))⁻¹

noncomputable def coefficientSpace (degree : ℕ) : Submodule ℚ (ℕ → ℚ) :=
  Submodule.span ℚ {f | ∃ powers : Fin 5 →₀ ℕ, powers.degree = degree ∧
    f = fun n => MvPowerSeries.coeff powers (summand (n + 1))}

noncomputable def dimensionSeries : PowerSeries ℚ :=
  PowerSeries.mk fun degree => (Module.finrank ℚ (coefficientSpace degree) : ℚ)

theorem main : dimensionSeries =
    (∏ k ∈ Finset.Icc 1 5, (1 - PowerSeries.X ^ k : PowerSeries ℚ))⁻¹ := by
  sorry

end OMA.S_arxiv_2602_08721
