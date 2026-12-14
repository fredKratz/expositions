import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Ideal.Operations

namespace OMA.S_arxiv_2509_11977

abbrev Exponent (n : ℕ) := Fin n →₀ ℕ
abbrev Support (n : ℕ) := Finset (Fin n)

def IsPolymatroidalSet {n : ℕ} (U : Finset (Exponent n)) : Prop :=
  (∃ d : ℕ, ∀ a ∈ U, (∑ j : Fin n, a j) = d) ∧
  ∀ a ∈ U, ∀ b ∈ U, ∀ i : Fin n, b i < a i →
    ∃ j : Fin n, a j < b j ∧ a - Finsupp.single i 1 + Finsupp.single j 1 ∈ U

noncomputable def generatedIdeal {n : ℕ} (K : Type) [Field K]
    (U : Finset (Exponent n)) : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span {f | ∃ a ∈ U, f = MvPolynomial.monomial a (1 : K)}

def KoszulFace {n : ℕ} {K : Type} [Field K]
    (J : Ideal (MvPolynomial (Fin n) K)) (a : Exponent n) (S : Support n) : Prop :=
  (∀ j ∈ S, 0 < a j) ∧
    MvPolynomial.monomial (a - ∑ j ∈ S, Finsupp.single j 1) (1 : K) ∈ J

def IsKoszulChain {n : ℕ} {K : Type} [Field K]
    (J : Ideal (MvPolynomial (Fin n) K)) (a : Exponent n) (i : ℕ)
    (z : Support n → K) : Prop :=
  ∀ S, z S ≠ 0 → S.card = i ∧ KoszulFace J a S

def boundary {n : ℕ} {K : Type} [Field K] (z : Support n → K) (S : Support n) : K :=
  ∑ j ∈ Finset.univ.filter (fun j => j ∉ S),
    (-1 : K) ^ (S.filter (fun v => v < j)).card * z (insert j S)

def HasKoszulHomology {n : ℕ} {K : Type} [Field K]
    (J : Ideal (MvPolynomial (Fin n) K)) (a : Exponent n) (i : ℕ) : Prop :=
  ∃ z : Support n → K, IsKoszulChain J a i z ∧ (∀ S, boundary z S = 0) ∧
    ¬ ∃ w : Support n → K, IsKoszulChain J a (i + 1) w ∧ (∀ S, boundary w S = z S)

noncomputable def shiftIdeal {n : ℕ} {K : Type} [Field K]
    (J : Ideal (MvPolynomial (Fin n) K)) (i : ℕ) : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span {f | ∃ a : Exponent n, HasKoszulHomology J a i ∧
    f = MvPolynomial.monomial a (1 : K)}

/-- Generation in degrees at most i for polymatroidal homological shift modules. -/
theorem main :
    ∀ (n : ℕ) (K : Type) [Field K] (U : Finset (Exponent n)),
      IsPolymatroidalSet U →
      let I := generatedIdeal K U
      ∀ (i s : ℕ), 0 < i → i ≤ s →
        shiftIdeal (I ^ s) i = I ^ (s - i) * shiftIdeal (I ^ i) i := by
  sorry

end OMA.S_arxiv_2509_11977
