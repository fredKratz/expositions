import Mathlib

/-!
The asymptotic Brunn-Minkowski question of arXiv:2410.14962, Section 6.
The starting point is encoded by the equivalent support-function condition of
Theorem 5(i). The polar boundary may include the origin, where the condition is
automatic. The nonnegative integral allows the infinite covolumes in Theorem 2.
-/

open Set MeasureTheory
open scoped Pointwise ENNReal

namespace OMA.S_arxiv_2410_14962

abbrev Vec (n : ℕ) := Fin n → ℝ

def PointedCone {n : ℕ} (C : Set (Vec n)) : Prop :=
  IsClosed C ∧ (interior C).Nonempty ∧ Convex ℝ C ∧ 0 ∈ C ∧
    (∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C) ∧
    (∀ x ∈ C, -x ∈ C → x = 0)

def PseudoCone {n : ℕ} (C E : Set (Vec n)) : Prop :=
  E.Nonempty ∧ IsClosed E ∧ Convex ℝ E ∧ 0 ∉ E ∧ E ⊆ C ∧
    (∀ x ∈ E, ∀ t : ℝ, 1 ≤ t → t • x ∈ E) ∧
    C = {v | ∀ x ∈ E, v + x ∈ E}

def polar {n : ℕ} (C : Set (Vec n)) : Set (Vec n) :=
  {v | ∀ x ∈ C, x ⬝ᵥ v ≤ 0}

def StartsAt {n : ℕ} (C E : Set (Vec n)) (z : Vec n) : Prop :=
  z ∈ C ∧ ∀ v ∈ frontier (polar C),
    IsLUB ((fun x => x ⬝ᵥ v) '' E) (z ⬝ᵥ v)

def Weight {n : ℕ} (C : Set (Vec n)) (q : ℝ) (θ : Vec n → ℝ) : Prop :=
  ContinuousOn θ (C \ {0}) ∧ (∀ x ∈ C \ {0}, 0 < θ x) ∧
    (∀ x ∈ C \ {0}, ∀ t : ℝ, 0 < t → θ (t • x) = t ^ (-q) * θ x)

noncomputable def covolume {n : ℕ} (C E : Set (Vec n)) (z : Vec n) (θ : Vec n → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in (fun y => z + y) '' C \ E, ENNReal.ofReal (θ x)

theorem main :
    ∀ (n : ℕ) (C E₁ E₂ : Set (Vec n)) (z₁ z₂ : Vec n) (θ : Vec n → ℝ) (q l : ℝ),
    PointedCone C → PseudoCone C E₁ → PseudoCone C E₂ →
    StartsAt C E₁ z₁ → StartsAt C E₂ z₂ → z₁ ≠ 0 → z₂ ≠ 0 →
    0 ≤ q → q ≠ (n : ℝ) → Weight C q θ → 0 < l → l < 1 →
    let p := 1 / ((n : ℝ) - q)
    (covolume C (l • E₁ + (1 - l) • E₂) (l • z₁ + (1 - l) • z₂) θ) ^ p ≤
      ENNReal.ofReal l * (covolume C E₁ z₁ θ) ^ p +
        ENNReal.ofReal (1 - l) * (covolume C E₂ z₂ θ) ^ p := by
  sorry

end OMA.S_arxiv_2410_14962
