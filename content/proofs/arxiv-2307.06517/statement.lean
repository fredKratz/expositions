import Mathlib

namespace OMA.S_arxiv_2307_06517

open scoped BigOperators

/-- Box coordinates are zero-based, in French orientation. -/
private def readingBefore (a b : ℕ × ℕ) : Prop :=
  b.2 < a.2 ∨ (a.2 = b.2 ∧ a.1 < b.1)

private def south (a : ℕ × ℕ) : ℕ × ℕ := (a.1, a.2 - 1)

private abbrev Root (l : ℕ) := {ij : Fin l × Fin l // ij.1 < ij.2}

private def rootEntry {l : ℕ} (ij : Root l) (i : Fin l) : ℤ :=
  (if i = ij.val.1 then 1 else 0) - (if i = ij.val.2 then 1 else 0)

private def leg (l : ℕ) (rows : ℕ → ℕ) (a : ℕ × ℕ) : ℕ :=
  ((Finset.range l).filter (fun j => a.2 < j ∧ a.1 < rows j)).card

private def numeratorQ {l : ℕ} (rows : ℕ → ℕ) (box : Fin l → ℕ × ℕ)
    (ij : Root l) : ℕ :=
  let a := box ij.val.1
  if south a = box ij.val.2 then rows a.2 - a.1 else 1

private def numeratorT {l : ℕ} (rows : ℕ → ℕ) (box : Fin l → ℕ × ℕ)
    (ij : Root l) : ℤ :=
  let a := box ij.val.1
  if south a = box ij.val.2 then -(leg l rows a : ℤ) else 1

/-- Extract the coefficient at `q^a t^b` and at dominant weight `ν` in
(13). A chosen subset of the numerator factors records their nonconstant
terms. The two root multiplicities expand the denominator factors.
After the numerator degree is subtracted, no positive denominator
multiplicity can exceed the remaining degree. The Weyl sign comes from
permuting `ν + ρ`, where `ρ` is the decreasing staircase. -/
private noncomputable def coefficient {l : ℕ} (rows : ℕ → ℕ) (box : Fin l → ℕ × ℕ)
    (ν : Fin l → ℤ) (a : ℕ) (b : ℤ) : ℤ := by
  classical
  let roots := (Finset.univ : Finset (Root l)).filter fun ij =>
    let x := box ij.val.1
    let y := box ij.val.2
    0 < x.2 ∧ (south x = y ∨ readingBefore (south x) y)
  let ρ (i : Fin l) : ℤ := (l : ℤ) - 1 - (i.val : ℤ)
  exact ∑ chosen ∈ roots.powerset,
    let qNumerator := ∑ ij ∈ chosen, numeratorQ rows box ij
    let tNumerator := ∑ ij ∈ chosen, numeratorT rows box ij
    ∑ q : Root l → Fin (a + 1),
      ∑ t : ↥roots → Fin ((b - tNumerator).toNat + 1),
        if qNumerator + (∑ ij, (q ij).val) = a ∧
            tNumerator + (∑ ij, ((t ij).val : ℤ)) = b then
          let weight (i : Fin l) :=
            (∑ ij ∈ chosen, rootEntry ij i) +
              (∑ ij, ((q ij).val : ℤ) * rootEntry ij i) +
              (∑ ij : ↥roots, ((t ij).val : ℤ) * rootEntry ij.val i)
          (-1 : ℤ) ^ chosen.card *
            ∑ σ : Equiv.Perm (Fin l),
              if ∀ i, weight i + ρ i = ν (σ i) + ρ (σ i) then
                ((Equiv.Perm.sign σ : ℤˣ) : ℤ)
              else 0
        else 0

/-- Blasiak, Haiman, Morse, Pun and Seelinger, arXiv:2307.06517,
Conjectures 3.4.1 and 5.2.2 (https://arxiv.org/html/2307.06517).
In the equivalent character form, every coefficient of the Macdonald
series is a polynomial in `q` and `t` with nonnegative integral
coefficients. For each dominant weight only finitely many root sums can
contribute: every positive root increases the pairing with `ρ`, and only
finitely many shifted permutations of the target weight are possible. -/
theorem main :
    ∀ (l : ℕ) (rows : ℕ → ℕ) (box : Fin l → ℕ × ℕ),
      Antitone rows → (∀ j, l ≤ j → rows j = 0) →
      Function.Injective box → Set.range box = {x | x.1 < rows x.2} →
      (∀ i j, i < j → readingBefore (box i) (box j)) →
      ∀ ν : Fin l → ℤ, Antitone ν → ∀ (a : ℕ) (b : ℤ),
        0 ≤ coefficient rows box ν a b ∧
          (b < 0 → coefficient rows box ν a b = 0) := by
  sorry

end OMA.S_arxiv_2307_06517
