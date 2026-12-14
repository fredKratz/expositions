import Mathlib

/-!
# Graphon testing by signed stars, triangles, and 4-cycles

Kiril Bangachev and Guy Bresler, *Graph Quasirandomness for Hypothesis Testing
of Stochastic Block Models*, Conjecture 1 and its graphon extension in
Section 1.1. https://arxiv.org/abs/2504.17202

A signed monomial for an edge set is the product of the corresponding
edge signs. Its mean under a graphon is the corresponding graphon density
of the signed kernel. The product of two signed monomials is the monomial
for their symmetric difference. These identities give the mean and variance
of a test directly from the moments. The polynomial degree and separation
criterion are those of Definition 2, using the signed Boolean basis.
-/

namespace OMA.S_arxiv_2504_17202

open Finset Filter MeasureTheory
open scoped symmDiff

abbrev Edge (n : ℕ) := { e : Fin n × Fin n // e.1 < e.2 }
abbrev Edges (n : ℕ) := Finset (Edge n)
abbrev Moments := (n : ℕ) → Edges n → ℝ
abbrev Statistic := (n : ℕ) → Edges n → ℝ

noncomputable def graphonMoment (Q : ℝ → ℝ → ℝ) (n : ℕ) (E : Edges n) : ℝ :=
  ∫ x : Fin n → ℝ, ∏ e ∈ E, Q (x e.1.1) (x e.1.2)
    ∂Measure.pi (fun _ => (volume : Measure ℝ).restrict (Set.Icc 0 1))

noncomputable def stepMoment {m : ℕ} (p : Fin m → ℝ) (Q : Fin m → Fin m → ℝ)
    (n : ℕ) (E : Edges n) : ℝ :=
  ∑ x : Fin n → Fin m, (∏ i, p (x i)) * ∏ e ∈ E, Q (x e.1.1) (x e.1.2)

/-- A finite stochastic block kernel is a graphon constant on rectangles
formed by intervals of lengths given by the probabilities. -/
def FromGraphons (P : Moments) : Prop :=
  ∀ n, (∃ Q : ℝ → ℝ → ℝ,
      Measurable (fun xy : ℝ × ℝ => Q xy.1 xy.2) ∧
      (∀ x y, Q x y = Q y x) ∧ (∀ x y, |Q x y| ≤ 1) ∧
      ∀ E, P n E = graphonMoment Q n E) ∨
    (∃ (m : ℕ) (p : Fin m → ℝ) (Q : Fin m → Fin m → ℝ),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      (∀ i j, Q i j = Q j i) ∧ (∀ i j, |Q i j| ≤ 1) ∧
      ∀ E, P n E = stepMoment p Q n E)

noncomputable def nullMoments : Moments :=
  fun _ E => if E = ∅ then 1 else 0

noncomputable def mean (P : Moments) (f : Statistic) (n : ℕ) : ℝ :=
  ∑ E, f n E * P n E

noncomputable def variance (P : Moments) (f : Statistic) (n : ℕ) : ℝ :=
  (∑ E, ∑ F, f n E * f n F * P n (E ∆ F)) - (mean P f n)^2

/-- An unbounded ratio of the positive mean shift to the larger standard
deviation. The squared formulation includes the case of zero variance. -/
def Distinguishes (P : Moments) (f : Statistic) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ᶠ n : ℕ in atTop,
    0 < mean P f n - mean nullMoments f n ∧
    C * max (variance P f n) (variance nullMoments f n) <
      (mean P f n - mean nullMoments f n)^2

def PolynomialDistinguishes (P : Moments) : Prop :=
  ∃ (D : ℕ) (f : Statistic),
    (∀ n E, D < E.card → f n E = 0) ∧ Distinguishes P f

def edgeOf {n : ℕ} (i j : Fin n) (h : i ≠ j) : Edge n :=
  ⟨(min i j, max i j), by
    rcases lt_or_gt_of_ne h with hij | hji
    · simpa [min_eq_left hij.le, max_eq_right hij.le] using hij
    · simpa [min_eq_right hji.le, max_eq_left hji.le] using hji⟩

def imageEdges {v n : ℕ} (f : Fin v ↪ Fin n) (H : Edges v) : Edges n :=
  H.image (fun e => edgeOf (f e.1.1) (f e.1.2) (f.injective.ne e.2.ne))

noncomputable def signedCount {v : ℕ} (H : Edges v) : Statistic := by
  classical
  exact fun n E => if ∃ f : Fin v ↪ Fin n, imageEdges f H = E then 1 else 0

def star (t : ℕ) : Edges (t + 1) :=
  univ.filter (fun e => e.1.1.val = 0)

def triangle : Edges 3 := univ

def square : Edges 4 :=
  univ.filter (fun e => e.1.1.val + 1 = e.1.2.val ∨
    (e.1.1.val = 0 ∧ e.1.2.val = 3))

theorem main :
    ∀ P : Moments, FromGraphons P →
      (PolynomialDistinguishes P ↔
        (∃ t : ℕ, 0 < t ∧ Distinguishes P (signedCount (star t))) ∨
        Distinguishes P (signedCount triangle) ∨
        Distinguishes P (signedCount square)) := by
  sorry

end OMA.S_arxiv_2504_17202
