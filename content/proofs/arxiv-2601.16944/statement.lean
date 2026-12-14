import Mathlib

/-!
# Reciprocity of the partial Hasse polynomials of the double cover of W₁₇

Source: https://arxiv.org/abs/2601.16944
Authors: Gabriele Bogo and Yingkun Li
Credit: @marcusbuffett

The conjecture at the end of the introduction, with the family and the degrees
from §5.3. The reduction of α = (1 + √17)/2 satisfies α² = α + 4.
We write the coefficientwise form over each residue field, one for each
choice of the image of α. Together these give the tuple of polynomials in
equation (5).

The homogeneous quintic below is the right side of (34), with t represented
by t/s. In the real-multiplication eigenbasis dx/y, x dx/y of Bouw and Möller
(arXiv:0710.5277, §8), the partial Hasse invariant is the corresponding
Cartier–Manin entry. Thus for p split the two exponents of X in the
(p−1)/2 power are p−1 and 2p−2; for p inert they are 2p−1 and p−2,
respectively. This uses the Frobenius permutation of the two eigenlines.

In the reciprocal coordinate J = 1/t, the exponent of s in the coefficient
of the homogeneous power is the exponent of J. The degree of the entry is
at most 5(p−1)/2 minus the exponent of X. These bounds are exactly the
partial Hasse polynomial degrees in §5.3. The entries vanish at every point
in the corresponding partial Hasse divisor. Since those polynomials are
monic products over distinct points, the degree equality identifies them
with the monic normalizations of these entries.
-/

open scoped BigOperators

namespace OMA.S_arxiv_2601_16944

open MvPolynomial

noncomputable def homogeneousQuintic {K : Type} [Field K] (α : K) : MvPolynomial (Fin 3) K :=
  let x : MvPolynomial (Fin 3) K := X 0
  let s : MvPolynomial (Fin 3) K := X 1
  let t : MvPolynomial (Fin 3) K := X 2
  let a := C (5 * (2 + α))
  let b := C (-2 * (5 + 3 * α))
  let c := C (3 + α)
  let d := C (-(827 + 529 * α) / 4)
  let e := C (2 ^ 4 * 17 * (3 + 2 * α))
  let f := C (-(4597 + 2943 * α) / 2)
  let g := C (2 * 17 * (271 + 173 * α))
  (x + a * t + b * s) * (x + b * t + a * s) *
    (x ^ 3 + c * (t + s) * x ^ 2 + (d * (t + s) ^ 2 + e * t * s) * x +
      f * (t + s) ^ 3 + g * t * s * (t + s))

noncomputable def cartierExponent (p : ℕ) (j : Fin 2) : ℕ := by
  classical
  exact if ∃ a : ZMod p, a ^ 2 = a + 4 then
    (if j = 0 then p - 1 else 2 * p - 2)
  else
    (if j = 0 then 2 * p - 1 else p - 2)

noncomputable def hasseDegree (p : ℕ) (j : Fin 2) : ℕ :=
  5 * ((p - 1) / 2) - cartierExponent p j

noncomputable def monomialExponents (r s t : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 r + Finsupp.single 1 s + Finsupp.single 2 t

noncomputable def entryCoeff {K : Type} [Field K] (p : ℕ) (α : K) (j : Fin 2)
    (k : ℕ) : K :=
  ((homogeneousQuintic α) ^ ((p - 1) / 2)).coeff
    (monomialExponents (cartierExponent p j) k (hasseDegree p j - k))

noncomputable def partialHasse {K : Type} [Field K] (p : ℕ) (α : K)
    (j : Fin 2) : Polynomial K :=
  ∑ k ∈ Finset.range (hasseDegree p j + 1),
    Polynomial.monomial k (entryCoeff p α j k / entryCoeff p α j (hasseDegree p j))

theorem main : ∀ (p : ℕ), p.Prime → p ≠ 2 → p ≠ 17 →
    ∀ (K : Type) [Field K] [CharP K p] (α : K), α ^ 2 = α + 4 →
      ∀ j : Fin 2, (partialHasse p α j).reflect (hasseDegree p j) =
        partialHasse p α j := by sorry

end OMA.S_arxiv_2601_16944
