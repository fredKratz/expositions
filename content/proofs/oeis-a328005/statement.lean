import Mathlib

/-!
# A328005: Distinct coefficients of a composed polynomial.

Source: https://oeis.org/A328005
Name: Number of distinct coefficients in functional composition of
`1 + x + ... + x^(n-1)` with itself.

Definition.  Let `p_n(x) = 1 + x + ... + x^(n-1)` and let `q_n = p_n ∘ p_n`
be the composition of `p_n` with itself.  Then `a(n)` is the number of
distinct (nonzero) coefficients of `q_n`.

Conjecture (FORMULA): the ordinary generating function is

    Sum_{n >= 0} a(n) * x^n
      = (x^7 - x^6 - x^5 + 2*x^3 + 1) * x / ((x + 1) * (1 - x)^3),

equivalently, multiplying through,

    (Sum_{n >= 0} a(n) * x^n) * ((x + 1) * (1 - x)^3)
      = x^8 - x^7 - x^6 + 2*x^4 + x.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

The coefficient sequence produced by this definition was computed
independently for `0 <= n <= 20` (`0, 1, 2, 4, 8, 13, ...`) and agrees with
the listed terms; expanding the conjectured rational function as a formal
power series reproduces the same terms.  The body stays `sorry`; a person reviews the translation before merging.
-/

noncomputable section

namespace OMA.S_oeis_a328005

/-- The polynomial `p_n(x) = 1 + x + ... + x^(n-1)`. -/
def poly (n : ℕ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range n, (Polynomial.X ^ (i : ℕ) : Polynomial ℚ)

/-- The composition `p_n ∘ p_n`. -/
def compPoly (n : ℕ) : Polynomial ℚ := (poly n).comp (poly n)

/-- `a(n)`: the number of distinct nonzero coefficients of `p_n ∘ p_n`. -/
def a328005 (n : ℕ) : ℕ :=
  ((compPoly n).support.image fun e => (compPoly n).coeff e).card

/-- The ordinary generating function `Sum a(n) * x^n`, as a formal power series. -/
def genSeries : PowerSeries ℚ := PowerSeries.mk (fun n => a328005 n)

/-- Numerator `x^8 - x^7 - x^6 + 2*x^4 + x` of the conjectured g.f. -/
def numPoly : Polynomial ℚ :=
  Polynomial.X ^ 8 - Polynomial.X ^ 7 - Polynomial.X ^ 6 +
    2 * Polynomial.X ^ 4 + Polynomial.X

/-- Denominator `(x + 1) * (1 - x)^3` of the conjectured g.f. -/
def denPoly : Polynomial ℚ := (Polynomial.X + 1) * (1 - Polynomial.X) ^ 3

def numSeries : PowerSeries ℚ := PowerSeries.mk (fun n => (numPoly).coeff n)

def denSeries : PowerSeries ℚ := PowerSeries.mk (fun n => (denPoly).coeff n)

theorem main :
    genSeries * denSeries = numSeries := by
  sorry

end OMA.S_oeis_a328005
