import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2610_29950

abbrev Box (n : ℕ) := Fin n × ℕ

def diagramFrom {n : ℕ} (μ : Fin n → ℕ) (firstRow : ℕ) : Finset (Box n) :=
  Finset.univ.biUnion fun i => (Finset.Icc firstRow (μ i)).image fun j => (i, j)

abbrev Filling {n : ℕ} (μ : Fin n → ℕ) :=
  {u : Box n // u ∈ diagramFrom μ 1} → Fin n

def label {n : ℕ} {μ : Fin n → ℕ} (σ : Filling μ) (u : Box n) : Fin n :=
  if h : u ∈ diagramFrom μ 1 then σ ⟨u, h⟩ else u.1

def below {n : ℕ} (u : Box n) : Box n := (u.1, u.2 - 1)

def above {n : ℕ} (u : Box n) : Box n := (u.1, u.2 + 1)

def Attacks {n : ℕ} (u v : Box n) : Prop :=
  u ≠ v ∧ (u.2 = v.2 ∨ (v.2 + 1 = u.2 ∧ u.1 < v.1) ∨
    (u.2 + 1 = v.2 ∧ v.1 < u.1))

noncomputable def arm {n : ℕ} (μ : Fin n → ℕ) (u : Box n) : Finset (Box n) := by
  classical
  exact (diagramFrom μ 0).filter fun v =>
    (v.2 = u.2 ∧ v.1 < u.1 ∧ μ v.1 ≤ μ u.1) ∨
    (v.2 + 1 = u.2 ∧ u.1 < v.1 ∧ μ v.1 < μ u.1)

noncomputable def hittingBoxes {n : ℕ} (μ : Fin n → ℕ) (u : Box n) :
    Finset (Box n) := by
  classical
  exact (diagramFrom μ 0).filter fun v =>
    v.2 + 1 = u.2 ∧ v.1 < u.1 ∧ μ v.1 = μ u.1 ∧
      ∀ i : Fin n, v.1 < i → i < u.1 → μ i = μ u.1 ∨ μ i < u.2 - 1

def Allowed {n : ℕ} (μ : Fin n → ℕ) (σ : Filling μ) (restricted : Bool) : Prop :=
  (∀ u ∈ diagramFrom μ 0, ∀ v ∈ diagramFrom μ 0, Attacks u v → label σ u ≠ label σ v) ∧
  (restricted = true → ∀ u ∈ diagramFrom μ 1, ∀ v ∈ hittingBoxes μ u, label σ u ≠ label σ v)

def Coinversion {n : ℕ} {μ : Fin n → ℕ} (σ : Filling μ) (u v : Box n) : Prop :=
  let a := label σ u
  let b := label σ v
  let c := label σ (below u)
  (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)

abbrev Weights := FractionRing (MvPolynomial (Fin 2) ℚ)

noncomputable def parameter (i : Fin 2) : Weights :=
  algebraMap (MvPolynomial (Fin 2) ℚ) Weights (MvPolynomial.X i)

noncomputable def boxWeight {n : ℕ} (μ : Fin n → ℕ) (σ : Filling μ)
    (restricted : Bool) (u : Box n) : Weights := by
  classical
  let q := parameter 0
  let t := parameter 1
  let legPlusOne := μ u.1 - u.2 + 1
  let armBoxes := arm μ u
  let c := (armBoxes.filter (Coinversion σ u)).card
  let trivialHits :=
    if restricted then
      (hittingBoxes μ u).filter fun v => label σ (above v) = label σ v
    else ∅
  let removedCoinversions := (trivialHits.filter fun v => Coinversion σ u (above v)).card
  let descent := if label σ (below u) < label σ u then legPlusOne else 0
  exact if label σ u = label σ (below u) then 1 else
    q ^ descent * t ^ (c - removedCoinversions) * (1 - t) /
      (1 - q ^ legPlusOne * t ^ (armBoxes.card + 1 - trivialHits.card))

noncomputable def fillingSum {n : ℕ} (μ : Fin n → ℕ) (restricted : Bool) :
    MvPolynomial (Fin n) Weights := by
  classical
  exact ∑ σ ∈ (Finset.univ.filter fun σ : Filling μ => Allowed μ σ restricted),
    MvPolynomial.C (∏ u ∈ diagramFrom μ 1, boxWeight μ σ restricted u) *
      (∏ u ∈ diagramFrom μ 1, MvPolynomial.X (label σ u))

/-- Conjecture 1.1, with the nonsymmetric Macdonald polynomial given by the HHL sum. -/
theorem main :
    ∀ (n : ℕ) (μ : Fin n → ℕ), fillingSum μ false = fillingSum μ true := by
  sorry

end OMA.S_arxiv_2610_29950
