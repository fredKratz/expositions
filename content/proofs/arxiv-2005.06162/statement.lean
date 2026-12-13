import Mathlib

/-!
# Characteristic variety of the Weyl closure of the Muirhead ideal

Source: https://arxiv.org/html/2005.06162
Credit: @romechenko

Conjecture 6.2 with the hypergeometric parameter convention (4.1).
A differential operator is represented in normal form, with polynomial
coefficients to the left of the partial derivatives. Membership in the
Weyl closure is expressed by clearing a common nonzero left denominator
in the rational-coefficient differential-operator ideal. The reduced
characteristic variety is the common zero set of the order symbols.
-/

namespace OMA.S_arxiv_2005_06162

noncomputable section

open BigOperators

abbrev Coefficients (m : ℕ) := MvPolynomial (Fin m) ℂ
abbrev Operator (m : ℕ) := (Fin m → ℕ) →₀ Coefficients m

def differentiate {m : ℕ} (i : Fin m) (f : Coefficients m) : Coefficients m :=
  MvPolynomial.pderiv i f

def applyOperator {m : ℕ} (P : Operator m) (f : Coefficients m) :
    Coefficients m :=
  P.sum fun α coefficient =>
    coefficient * (List.finRange m).foldl (fun g i => ((differentiate i)^[α i]) g) f

def muirhead {m : ℕ} (a c : ℂ) (i : Fin m) (f : Coefficients m) :
    Coefficients m :=
  let x : Fin m → Coefficients m := MvPolynomial.X
  let others := Finset.univ.erase i
  let denom := ∏ j ∈ others, (x i - x j)
  denom * (x i * differentiate i (differentiate i f) + (MvPolynomial.C c - x i) * differentiate i f
    - MvPolynomial.C a * f) +
    MvPolynomial.C (1 / 2 : ℂ) *
      ∑ j ∈ others,
        (∏ k ∈ others.erase j, (x i - x k)) * x j * (differentiate i f - differentiate j f)

def InWeylClosure {m : ℕ} (a c : ℂ) (P : Operator m) : Prop :=
  ∃ (h : Coefficients m) (Q : Fin m → Operator m), h ≠ 0 ∧
    ∀ f : Coefficients m,
      h * applyOperator P f = ∑ i, applyOperator (Q i) (muirhead a c i f)

def order {m : ℕ} (P : Operator m) : ℕ :=
  P.support.sup fun α => ∑ i, α i

def symbolValue {m : ℕ} (P : Operator m) (x ξ : Fin m → ℂ) : ℂ :=
  ∑ α ∈ P.support.filter (fun α => (∑ i, α i) = order P),
    MvPolynomial.eval x (P α) * ∏ i, ξ i ^ α i

/-- Label zero denotes the distinguished block. Unused labels are allowed. -/
def InPartitionConormal {m : ℕ} (x ξ : Fin m → ℂ) : Prop :=
  ∃ b : Fin m → Fin (m + 1),
    (∀ i, b i = 0 → x i = 0) ∧
    (∀ i j, b i = b j → x i = x j) ∧
    ∀ t : Fin (m + 1), t ≠ 0 → ∑ i ∈ Finset.univ.filter (fun i => b i = t), ξ i = 0

def Admissible (m : ℕ) (c : ℂ) : Prop :=
  if m = 1 then ∀ n : ℕ, c ≠ -(n : ℂ)
  else ∀ k : ℤ, k ≤ (m : ℤ) - 1 → c ≠ (k : ℂ) / 2

theorem main :
    ∀ (m : ℕ), 0 < m → ∀ a c : ℂ, Admissible m c →
      ∀ x ξ : Fin m → ℂ,
        (∀ P : Operator m, InWeylClosure a c P → symbolValue P x ξ = 0) ↔
          InPartitionConormal x ξ := by
  sorry

end

end OMA.S_arxiv_2005_06162
