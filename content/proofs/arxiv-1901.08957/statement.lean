import Mathlib

/-!
# Minimizing lattice structures for Morse potential energy in two and three dimensions

Source: https://arxiv.org/abs/1901.08957
Author: Laurent Bétermin
Credit: @marcusbuffett

Conjecture 1.8. The Morse energy is minimized, with unrestricted covolume,
by BCC, FCC, and HCP periodic configurations in the stated parameter regimes.
-/

open scoped BigOperators

namespace OMA.S_arxiv_1901_08957

abbrev Point := Fin 3 → ℝ
abbrev Index := ℤ × ℤ × ℤ
abbrev LatticeBasis := Point ≃ₗ[ℝ] Point

def integerPoint (n : Index) : Point := ![(n.1 : ℝ), (n.2.1 : ℝ), (n.2.2 : ℝ)]

noncomputable def euclideanNorm (x : Point) : ℝ :=
  Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)

/-- A Bravais period lattice and a nonempty motif with one site per coset. -/
structure Periodic where
  basis : LatticeBasis
  extraSites : ℕ
  site : Fin (extraSites + 1) → Point
  distinctCosets : ∀ i j, (∃ n, site i = site j + basis (integerPoint n)) → i = j

def sites (C : Periodic) : Set Point :=
  {x | ∃ i : Fin (C.extraSites + 1), ∃ n, x = C.site i + C.basis (integerPoint n)}

noncomputable def potential (α r₀ distance : ℝ) : ℝ :=
  Real.exp (α * r₀) * Real.exp (-(2 * α * distance)) - 2 * Real.exp (-(α * distance))

/-- Morse energy per site, normalized as in (1.1), including the constant
zero-displacement term in each per-site sum. -/
noncomputable def energy (α r₀ : ℝ) (C : Periodic) : ℝ :=
  (∑ i : Fin (C.extraSites + 1), ∑ j : Fin (C.extraSites + 1), ∑' n : Index,
    potential α r₀ (euclideanNorm
      (C.basis (integerPoint n) + C.site j - C.site i))) / (C.extraSites + 1 : ℕ)

noncomputable def latticeEnergy (α r₀ : ℝ) (B : LatticeBasis) : ℝ :=
  ∑' n : Index, potential α r₀ (euclideanNorm (B (integerPoint n)))

def latticeSites (B : LatticeBasis) : Set Point := Set.range (B ∘ integerPoint)

def bravais (u v w : Point) : Set Point :=
  {x | ∃ a b c : ℤ, x = (a : ℝ) • u + (b : ℝ) • v + (c : ℝ) • w}

def bcc : Set Point :=
  bravais ![1, 0, 0] ![0, 1, 0] ![1/2, 1/2, 1/2]

def fcc : Set Point :=
  bravais ![1, 0, 1] ![0, 1, 1] ![1, 1, 0]

noncomputable def hcp : Set Point :=
  let L := bravais ![1, 0, 0] ![1/2, Real.sqrt 3 / 2, 0] ![0, 0, Real.sqrt (8/3)]
  L ∪ (fun x : Point => x + ![1/2, 1 / Real.sqrt 12, Real.sqrt (2/3)]) '' L

def RigidImage (S T : Set Point) (a : ℝ) : Prop :=
  ∃ (U : LatticeBasis) (t : Point),
    (∀ x, euclideanNorm (U x) = euclideanNorm x) ∧
    S = (fun x => t + a • U x) '' T

def shape (S T : Set Point) : Prop := ∃ a > 0, RigidImage S T a

def MinPeriodic (α r₀ : ℝ) (C : Periodic) : Prop :=
  ∀ D : Periodic, energy α r₀ C ≤ energy α r₀ D

def MinLattice (α r₀ : ℝ) (B : LatticeBasis) : Prop :=
  ∀ D : LatticeBasis, latticeEnergy α r₀ B ≤ latticeEnergy α r₀ D

theorem main :
    ∀ r₀ : ℝ, 0 < r₀ → ∃ α₀ α₁ : ℝ, ∀ α : ℝ, 0 < α →
      (α < α₀ → ∃ C : Periodic, MinPeriodic α r₀ C ∧ shape (sites C) bcc) ∧
      (α₁ < α →
        (∃ B : LatticeBasis, MinLattice α r₀ B ∧ shape (latticeSites B) fcc) ∧
        (∃ C : Periodic, MinPeriodic α r₀ C ∧ shape (sites C) hcp)) ∧
      (α₀ < α → α < α₁ → ∃ C : Periodic,
        MinPeriodic α r₀ C ∧ shape (sites C) fcc ∧
        ∀ D : Periodic, MinPeriodic α r₀ D → RigidImage (sites D) (sites C) 1) := by
  sorry

end OMA.S_arxiv_1901_08957
