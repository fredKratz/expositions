import Mathlib

namespace OMA.S_arxiv_2405_16179

open Polynomial

abbrev Cpx (n : ℕ) := Fin n → ℕ
abbrev Edge (n : ℕ) := Cpx n × Cpx n

def intermediate {n : ℕ} (s : Fin n) : Cpx n := fun i => if i = s then 1 else 0

def balance {n : ℕ} (g : List (Edge n)) (v : Edge n → ℝ) (i : Fin n) : ℝ :=
  (g.map fun e => ((e.2 i : ℝ) - e.1 i) * v e).sum

def stoichiometry {n : ℕ} (g : List (Edge n)) : Matrix (Fin n) (Fin g.length) ℝ :=
  fun i j => ((g.get j).2 i : ℝ) - (g.get j).1 i

-- At equilibrium, v is the reaction flux and h is the reciprocal concentration.
def charValue {n : ℕ} {K : Type*} [CommRing K] (g : List (Edge n))
    (v : Edge n → K) (h : Fin n → K) (z : K) : K :=
  Matrix.det (fun i j : Fin n => (if i = j then z else 0) -
    (g.map fun e => ((e.2 i : K) - e.1 i) * v e * (e.1 j : K)).sum * h j)

-- The coefficient of t in the characteristic equation determines the velocity
-- of a simple eigenvalue along a tangent to the positive equilibrium family.
def simpleHopf {n : ℕ} (g : List (Edge n)) : Prop :=
  ∃ (v dv : Edge n → ℝ) (h dh : Fin n → ℝ) (ω : ℝ) (velocity : ℂ) (q : ℂ[X]),
    (∀ e ∈ g, 0 < v e) ∧ (∀ i, 0 < h i) ∧
    (∀ i, balance g v i = 0) ∧ (∀ i, balance g dv i = 0) ∧
    0 < ω ∧ velocity.re ≠ 0 ∧
    (∀ z : ℂ, charValue g (fun e => (v e : ℂ)) (fun i => (h i : ℂ)) z =
      (z ^ 2 + (ω : ℂ) ^ 2) * q.eval z) ∧
    (∀ b : ℝ, q.eval ((b : ℂ) * Complex.I) = 0 → b = 0) ∧
    (q.eval 0 ≠ 0 ∨ q.rootMultiplicity 0 = n - (stoichiometry g).rank) ∧
    (charValue g (fun e => C (v e : ℂ) + X * C (dv e : ℂ))
      (fun i => C (h i : ℂ) + X * C (dh i : ℂ))
      (C ((ω : ℂ) * Complex.I) + X * C velocity)).coeff 1 = 0

theorem main : ∀ (n : ℕ) (g : List (Edge n)) (s : Fin n) (y y' : Cpx n),
    g.Nodup → (∀ e ∈ g, e.1 ≠ e.2) → y s = 0 → y' s = 0 → y ≠ y' →
    (y, intermediate s) ∈ g → (intermediate s, y) ∈ g → (intermediate s, y') ∈ g →
    (∀ e ∈ g, (e.1 s = 0 ∨ e.1 = intermediate s) ∧
      (e.2 s = 0 ∨ e.2 = intermediate s)) →
    (simpleHopf g ↔ simpleHopf (g.erase (intermediate s, y))) := by sorry

end OMA.S_arxiv_2405_16179
