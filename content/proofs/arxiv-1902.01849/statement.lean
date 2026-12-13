import Mathlib

/-! The very-heavy-tail coexistence conjecture of
Deijfen, Hirscher and Lopes, arXiv:1902.01849, Section 1.3.
The tail hypothesis is the hypothesis of their Theorem 1.3. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace OMA.S_arxiv_1902_01849

abbrev Site (d : ℕ) := Fin d → ℤ
abbrev Step (d : ℕ) := Option (Bool × Fin d)
instance (d : ℕ) : MeasurableSpace (Step d) := ⊤
instance (d : ℕ) : MeasurableSingletonClass (Step d) := ⟨fun _ => trivial⟩
abbrev WalkData (d : ℕ) := Bool → ℕ → ℕ → Step d

def seed {d : ℕ} (z : Site d) (i : Bool) : Site d :=
  if i then z else 0

def delta {d : ℕ} (s : Step d) : Site d :=
  match s with
  | none => 0
  | some (plus, j) => fun k => if k = j then (if plus then 1 else -1) else 0

def distance {d : ℕ} (x y : Site d) : ℕ :=
  ∑ j : Fin d, (y j - x j).natAbs

def position {d : ℕ} (walk : Site d → WalkData d)
    (x : Site d) (i : Bool) (j n : ℕ) : Site d :=
  x + ∑ k ∈ Finset.range n, delta (walk x i j k)

/-- The discovery time and type of a site. Empty sites can be discovered, but
have no particles to move. The conditions allow arbitrary tie resolution. -/
def ValidHistory {d : ℕ} (z : Site d) (count : Site d → ℕ)
    (walk : Site d → WalkData d) (birth : Site d → Option (ℕ × Bool)) : Prop :=
  (∀ i, birth (seed z i) = some (0, i)) ∧
  (∀ x t i, birth x = some (t, i) → (t = 0 ∧ x = seed z i) ∨
    ∃ y u j, birth y = some (u, i) ∧ j < count y ∧
      u < t ∧ position walk y i j (t - u) = x) ∧
  (∀ x t i, birth x = some (t, i) → ∀ j < count x, ∀ n,
    ∃ u l, birth (position walk x i j n) = some (u, l) ∧ u ≤ t + n)

def Coexists {d : ℕ} (count : Site d → ℕ)
    (birth : Site d → Option (ℕ × Bool)) : Prop :=
  ∀ i : Bool, Set.Infinite {x | 0 < count x ∧ ∃ t, birth x = some (t, i)}

def HeavyTail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℕ) (d : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ < d ∧ ∃ n₀ : ℕ,
    ∀ n ≥ n₀, ENNReal.ofReal ((Real.log n) ^ (-δ)) ≤ μ {ω | n ≤ N ω}

/-- Each possible signed coordinate jump has probability pᵢ/(2d). The
remaining mass is the probability of waiting. Coordinates within a
site's walk data are independent, and data at distinct sites are independent. -/
def WalkLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (W : Site d → Ω → WalkData d) (p : Bool → ℝ) : Prop :=
  (∀ x, Measurable (W x)) ∧ iIndepFun W μ ∧
  (∀ x i, iIndepFun (fun j : ℕ => fun ω => W x ω i j) μ) ∧
  (∀ x i j, iIndepFun (fun n : ℕ => fun ω => W x ω i j n) μ) ∧
  (∀ (x : Site d) (i : Bool) (j n : ℕ) (s : Bool) (k : Fin d),
    μ {ω | W x ω i j n = some (s, k)} = ENNReal.ofReal (p i / (2 * d)))

def Conjecture : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (z : Site d), z ≠ 0 →
    ∀ (p : Bool → ℝ), (∀ i, 0 < p i ∧ p i ≤ 1) →
    ∀ (ΩC ΩW : Type) [MeasurableSpace ΩC] [MeasurableSpace ΩW]
      (μC : Measure ΩC) (μW : Measure ΩW)
      [IsProbabilityMeasure μC] [IsProbabilityMeasure μW]
      (N : Site d → ΩC → ℕ) (W : Site d → ΩW → WalkData d),
      (∀ x, Measurable (N x)) → iIndepFun N μC →
      (∀ x, IdentDistrib (N x) (N 0) μC μC) → HeavyTail μC (N 0) d →
      WalkLaw μW W p →
      ∀ H : ΩC × ΩW → Site d → Option (ℕ × Bool),
        (∀ ω, ValidHistory z (fun x => N x ω.1) (fun x => W x ω.2) (H ω)) →
        0 < (μC.prod μW) {ω | Coexists (fun x => N x ω.1) (H ω)}

theorem main : Conjecture := by sorry

end OMA.S_arxiv_1902_01849
