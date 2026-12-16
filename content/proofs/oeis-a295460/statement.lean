import Mathlib

/-!
# OEIS A295460: Peter Bala's fractional-index integrality conjecture

Source: https://oeis.org/A295460 (OEIS Foundation, CC BY-SA 4.0).

Entry A295460, offset 0: a(n) = (30*n)!*(3*n)!*(2*n)!/((15*n)!*(10*n)!*(6*n)!*(4*n)!).
Data: 1,38818159380,11536562100925275834420,3989159479106945583885404912116080,1465906104045866242659659916354251554712039220,556781461408491354853035878570347481762539032055736771880,215922525116262430363343223480137348951795607610774441624359247484400

The conjecture of the entry, as the site states the problem:
Conjecture: for n >= 0, both a(n/2) = (15*n)!*(3*n/2)!*(n)! / ((15*n/2)!*(5*n)!*(3*n)!*(2*n)!)
and a(n/4) = (15*n/2)!*(3*n/4)!*(n/2)! / ((15*n/4)!*(5*n/2)!*(3*n/2)!*n!) are integers, where
fractional factorials are defined using the Gamma function - for example, (3*n/2)! := Gamma(3*n/2
+ 1). - Peter Bala, Jul 29 2026

Formalization notes:
* The fractional factorial is `ffact x = Real.Gamma (x + 1)`, which is the entry's convention
  x! := Gamma(x + 1); for a natural number m, `ffact m = m!` (`Real.Gamma_nat_eq_factorial`).
* Each conjectured quantity is written exactly as in the comment, with n a natural number cast to
  the reals and the arguments such as 7*n/2 computed in the reals (no rounding). Integrality is
  stated as equality with the cast of some integer z, for every n >= 0.
* The entry states two integrality claims (both are conjectures); `main` is their
  conjunction, in the order of the comment.
* For n divisible by the denominator of the fractional arguments the quantity is the entry's own
  term a(m) = (30*m)!(3*m)!(2*m)!/((15*m)!(10*m)!(6*m)!(4*m)!), so only the remaining residues are new. With
  this reading the sequence a(m) for m = 0, 1, ... reproduces all 7 listed terms (checked with
  exact rational arithmetic), and the conjectured quantities are integers for every n < 200
  (checked the same way: each Gamma value at a non-integer point cancels against one with the
  same fractional part).
-/

namespace OMA.S_oeis_a295460

/-- The fractional factorial x! := Gamma(x + 1). -/
noncomputable def ffact (x : ℝ) : ℝ := Real.Gamma (x + 1)

/-- Peter Bala's conjecture for OEIS A295460. -/
theorem main :
    (∀ n : ℕ, ∃ z : ℤ, ffact (15 * (n : ℝ)) * ffact (3 * (n : ℝ) / 2) * ffact ((n : ℝ)) / (ffact (15 * (n : ℝ) / 2) * ffact (5 * (n : ℝ)) * ffact (3 * (n : ℝ)) * ffact (2 * (n : ℝ))) = z) ∧
    (∀ n : ℕ, ∃ z : ℤ, ffact (15 * (n : ℝ) / 2) * ffact (3 * (n : ℝ) / 4) * ffact ((n : ℝ) / 2) / (ffact (15 * (n : ℝ) / 4) * ffact (5 * (n : ℝ) / 2) * ffact (3 * (n : ℝ) / 2) * ffact ((n : ℝ))) = z) := by
  sorry

end OMA.S_oeis_a295460
