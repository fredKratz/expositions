import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.OfFn

namespace OMA.S_arxiv_2611_13676

open scoped ENNReal

def factor {α : Type} (w : ℕ → α) (start len : ℕ) : List α :=
  List.ofFn (fun j : Fin len => w (start + j.val))

/-- Palindromes are counted as distinct words, with the empty word included. -/
def palindromicFactors {α : Type} [DecidableEq α] (w : List α) : Finset (List α) :=
  ((Finset.range (w.length + 1)).biUnion (fun i =>
    (Finset.range (w.length - i + 1)).image (fun k => (w.drop i).take k))).filter
      (fun p => p.reverse = p)

def IsRich {α : Type} [DecidableEq α] (w : ℕ → α) : Prop :=
  ∀ i n : ℕ, (palindromicFactors (factor w i n)).card = n + 1

/-- n is a period of the nonempty factor precisely when the two shifted
blocks agree wherever both positions belong to that factor. -/
def Exponents {α : Type} (w : ℕ → α) (minPeriod : ℕ) : Set ℝ≥0∞ :=
  {e | ∃ i len n : ℕ, 0 < len ∧ 0 < n ∧ minPeriod ≤ n ∧
    (∀ j : ℕ, j + n < len → w (i + j) = w (i + j + n)) ∧
    e = (len : ℝ≥0∞) / (n : ℝ≥0∞)}

noncomputable def criticalExponent {α : Type} (w : ℕ → α) : ℝ≥0∞ :=
  sSup (Exponents w 0)

noncomputable def asymptoticExponent {α : Type} (w : ℕ → α) : ℝ≥0∞ :=
  if criticalExponent w = ⊤ then ⊤
  else ⨅ N : ℕ, sSup (Exponents w N)

noncomputable def repetitionThreshold (d : ℕ) : ℝ≥0∞ :=
  sInf {a | ∃ w : ℕ → Fin d, IsRich w ∧ a = criticalExponent w}

def substitution (d i : ℕ) : List ℕ :=
  if i + 1 < d then [0, i + 1] else [0, d - 1, d - 1]

def iterateFromZero (d : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => (iterateFromZero d k).flatMap (substitution d)

def IsSubstitutionWord (d : ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ k, factor w 0 (iterateFromZero d k).length = iterateFromZero d k

/-- Conjecture 1.1 on the repetition threshold of infinite rich words. -/
theorem main :
    ∀ d : ℕ, 2 ≤ d → ∃ u : ℕ → ℕ, IsSubstitutionWord (2 * d - 1) u ∧
      repetitionThreshold d = asymptoticExponent u := by
  sorry

end OMA.S_arxiv_2611_13676
