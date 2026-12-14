import Mathlib

/-!
# Sharpness of the asymptotic balanced repetition bound

Source: https://arxiv.org/html/2211.11877, Section 6(2) and Theorem 12.
The alphabet has exactly 2δ letters. A repetition has a base block of
length p and a total length l, so its exponent is l / p. The nested
infimum and supremum implement the limsup as the base length grows.
-/

namespace OMA.S_arxiv_2211_11877

open scoped ENNReal

def countLetter {d : ℕ} (w : ℕ → Fin d) (start len : ℕ) (a : Fin d) : ℕ :=
  ((Finset.range len).filter (fun k => w (start + k) = a)).card

def Balanced {d : ℕ} (w : ℕ → Fin d) : Prop :=
  ∀ i j len a, countLetter w i len a ≤ countLetter w j len a + 1

def PeriodOn {d : ℕ} (w : ℕ → Fin d) (i len p : ℕ) : Prop :=
  0 < p ∧ ∀ j : ℕ, j + p < len → w (i + j) = w (i + j + p)

def exponents {d : ℕ} (w : ℕ → Fin d) (N : ℕ) : Set ℝ≥0∞ :=
  {x | ∃ i len p : ℕ, N ≤ p ∧ PeriodOn w i len p ∧ x = (len : ℝ≥0∞) / p}

noncomputable def asymptoticExponent {d : ℕ} (w : ℕ → Fin d) : ℝ≥0∞ := by
  classical
  exact if sSup (exponents w 0) = ⊤ then ⊤ else ⨅ N : ℕ, sSup (exponents w N)

noncomputable def threshold (d : ℕ) : ℝ≥0∞ :=
  sInf {x | ∃ w : ℕ → Fin d, Function.Surjective w ∧ Balanced w ∧
    x = asymptoticExponent w}

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

theorem main :
    ∀ D : ℕ, ∃ δ : ℕ, D ≤ δ ∧ 1 ≤ δ ∧
      ∃ N₀ : ℤ, phi ^ (N₀ + 1) ≤ (2 : ℝ) ^ (δ - 1) ∧
        (2 : ℝ) ^ (δ - 1) < phi ^ (N₀ + 2) ∧
        threshold (2 * δ) =
          ENNReal.ofReal (1 + 1 / ((2 : ℝ) ^ (δ - 1) * phi ^ (N₀ - 1))) := by
  sorry

end OMA.S_arxiv_2211_11877
