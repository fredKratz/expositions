import Mathlib

/-!
# Peakless Motzkin prefixes and shifted Chebyshev polynomials

Source: https://oeis.org/A097724.

The endpoint list enumerates every sequence of n allowed steps from
height h, retaining multiplicities. A horizontal step is always available.
An upstep sets the flag. A downstep requires positive starting height and
is forbidden immediately after an upstep, since that would make a peak.
Every prefix admitted this way extends to a full peakless Motzkin path:
one may append a horizontal step and then descend to zero.

The scaled Chebyshev polynomials of the second kind u(n,x)=U_n(x/2)
have initial polynomials 1,x and recurrence u(n+2,x)=x*u(n+1,x)-u(n,x).
In the source's row-reversed display the basis runs from u(n,x) down
to u(0,x). Equivalently T(n,k) multiplies u(k,x) when summing in
increasing order of k. The identity below is an identity of integral
polynomials, so it gives all the connection coefficients at once.
-/

namespace OMA.S_oeis_a097724

def ends : ℕ → ℕ → Bool → List ℕ
  | 0,h,_ => [h]
  | n+1,h,b => ends n h false ++ ends n (h+1) true ++
      match h,b with
      | j+1,false => ends n j false
      | _,_ => []

def T (n k : ℕ) : ℕ := (ends n 0 false).count k

noncomputable def u : ℕ → Polynomial ℤ → Polynomial ℤ
  | 0,_ => 1
  | 1,x => x
  | n+2,x => x*u (n+1) x - u n x

open Polynomial in
theorem main : ∀ n : ℕ, u n (X+1) =
    ∑ k ∈ Finset.range (n+1), (T n k : Polynomial ℤ) * u k X := by
  sorry

end OMA.S_oeis_a097724

