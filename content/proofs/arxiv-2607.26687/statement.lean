import Mathlib

/-!
# A Banach space with the Radon–Nikodým property and weak sequential completeness but no graphon representation

Source: https://arxiv.org/html/2607.26687v1#S4.SS3
Credit: Motoki Otsuka

Remark 4.6 asks whether such a real Banach space exists. Graphon representation below
is Definition 2.2, with a separate moment bound for every finite real exponent.
Theorems 3.2 and 3.3 give the equivalent operator test for the Radon–Nikodým
property used here. Target graphs are nonempty, complete and completely looped.
Each undirected test edge is listed once, with its smaller endpoint first.
-/

namespace OMA.S_arxiv_2607_26687

open MeasureTheory Filter
open scoped Topology ENNReal

structure Target (X : Type) where
  sizePred : ℕ
  label : Fin (sizePred + 1) → Fin (sizePred + 1) → X
  symm : ∀ i j, label i j = label j i

structure Test (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  size : ℕ
  edges : Finset (Fin size × Fin size)
  ordered : ∀ e ∈ edges, e.1 < e.2
  label : Fin size × Fin size → X →L[ℝ] ℝ

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

noncomputable def density (F : Test X) (G : Target X) : ℝ :=
  (∑ φ : Fin F.size → Fin (G.sizePred + 1),
    ∏ e ∈ F.edges, F.label e (G.label (φ e.1) (φ e.2))) /
    ((G.sizePred + 1 : ℕ) : ℝ) ^ F.size

noncomputable def moment (p : ℝ) (G : Target X) : ℝ :=
  (∑ i, ∑ j, ‖G.label i j‖ ^ p) / ((G.sizePred + 1 : ℕ) : ℝ) ^ 2

noncomputable def graphonDensity (F : Test X) (W : unitInterval × unitInterval → X) : ℝ :=
  ∫ x : Fin F.size → unitInterval, ∏ e ∈ F.edges, F.label e (W (x e.1, x e.2))

def IsGraphon (W : unitInterval × unitInterval → X) : Prop :=
  AEStronglyMeasurable W volume ∧
    (∀ᵐ z ∂volume, W z = W (z.2,z.1)) ∧
    ∀ p : ℝ, 1 ≤ p → MemLp W (ENNReal.ofReal p) volume

def Represents (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ G : ℕ → Target X,
    (∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, ∀ n, moment p (G n) ≤ C) →
    (∀ F : Test X, ∃ a : ℝ, Tendsto (fun n => density F (G n)) atTop (𝓝 a)) →
    ∃ W : unitInterval × unitInterval → X, IsGraphon W ∧
      ∀ F : Test X, Tendsto (fun n => density F (G n)) atTop (𝓝 (graphonDensity F W))

def WeaklySeqComplete (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ x : ℕ → X, (∀ f : X →L[ℝ] ℝ, CauchySeq (fun n => f (x n))) →
    ∃ x₀ : X, ∀ f : X →L[ℝ] ℝ, Tendsto (fun n => f (x n)) atTop (𝓝 (f x₀))

def HasRNP (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ T : Lp ℝ 1 (volume : Measure unitInterval) →L[ℝ] X,
    ∃ g : unitInterval → X, MemLp g ⊤ volume ∧
      ∀ f : Lp ℝ 1 (volume : Measure unitInterval), T f = ∫ x, f x • g x

theorem main :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X),
      WeaklySeqComplete X ∧ HasRNP X ∧ ¬ Represents X := by
  sorry

end OMA.S_arxiv_2607_26687
