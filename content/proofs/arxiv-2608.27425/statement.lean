import Mathlib

/-!
# Strand reversals for webs

Source: https://arxiv.org/abs/2608.27425
Authors: Michael Bo, Madelyn Burns, Junyang Chen, Blaise Marsho, Jacob Martin,
Jade Mawn, Bella Mohren, Heather M. Russell, Caitlin Sales, and Lance Wong
Credit: @marcusbuffett

The question preceding Definition 1 and repeated in Section 5.2 asks whether any
two strandings of a web are joined by strand reversals (Definition 13).
We use the equivalent binary labelings of Definition 8 and Theorem 10.

Half-plane embeddability is expressed in its signed abstract-dual form.
Identifying the boundary vertices with one vertex gives the capped graph.
A half-plane embedding caps to a plane embedding, and removing a small disk
about the cap vertex from a spherical drawing gives a disk drawing with
boundary. An integer flow is a circulation in the capped graph exactly when
it has zero divergence at the interior vertices.

In a plane drawing, every integer circulation is the difference of its integer
face potentials, unique after fixing the exterior potential. Conversely, the
minimal nonempty supports of these circulations are the cycles of the capped
graph, and the minimal nonempty supports of the dual gradients are the bonds
of the dual. Thus Whitney's abstract duality gives the converse planarity
criterion. A vertexless circle is a loop in the capped graph. A based loop
cannot occur at a trivalent vertex of a web: its weight cancels in the
congruence and would force the third incident weight to be zero modulo n.
Validity and reversal depend only on the edge and vertex incidences.
-/

namespace OMA.S_arxiv_2608_27425

open Finset

/-- An oriented multigraph whose edges have two ends, except for vertexless circles. -/
structure Diagram (vertices edges : ℕ) where
  tail : Fin edges → Option (Fin vertices)
  head : Fin edges → Option (Fin vertices)
  interior : Fin vertices → Bool
  bothEnds : ∀ e, tail e = none ↔ head e = none
  noBasedLoop : ∀ e v, tail e = some v → head e ≠ some v
  degree : ∀ v,
    (univ.filter fun e => tail e = some v ∨ head e = some v).card =
      if interior v then 3 else 1

def Diagram.sign {v e : ℕ} (D : Diagram v e) (x : Fin v) (a : Fin e) : ℤ :=
  (if D.head a = some x then 1 else 0) - (if D.tail a = some x then 1 else 0)

def Diagram.boundary {v e : ℕ} (D : Diagram v e) (f : Fin e → ℤ) (x : Fin v) : ℤ :=
  ∑ a, D.sign x a * f a

def Diagram.Circulation {v e : ℕ} (D : Diagram v e) (f : Fin e → ℤ) : Prop :=
  ∀ x, D.interior x = true → D.boundary f x = 0

/-- The signed integer cut lattice of a dual, with potentials normalized at one face. -/
structure HalfPlaneDual {v e : ℕ} (D : Diagram v e) (f : ℕ) where
  exterior : Fin f
  left : Fin e → Fin f
  right : Fin e → Fin f
  gradients :
    ∀ c : Fin e → ℤ, D.Circulation c ↔
      ∃! p : {p : Fin f → ℤ // p exterior = 0},
        ∀ a, c a = p.val (right a) - p.val (left a)

def Diagram.HalfPlane {v e : ℕ} (D : Diagram v e) : Prop :=
  ∃ f, Nonempty (HalfPlaneDual D f)

def Diagram.WebWeights {v e : ℕ} (D : Diagram v e) (n : ℕ) (w : Fin e → ℕ) : Prop :=
  (∀ a, 0 < w a ∧ w a < n) ∧
    ∀ x, D.interior x = true → (n : ℤ) ∣ D.boundary (fun a => w a) x

def Diagram.Valid {v e n : ℕ} (D : Diagram v e) (w : Fin e → ℕ)
    (b : Fin n → Fin e → ℤ) : Prop :=
  (∀ i a, 0 ≤ b i a ∧ b i a ≤ 1) ∧
  (∀ a, ∑ i, b i a = w a) ∧
  ∀ i j, D.Circulation (fun a => b i a - b j a)

abbrev Diagram.Stranding {v e : ℕ} (D : Diagram v e) (n : ℕ) (w : Fin e → ℕ) :=
  {b : Fin n → Fin e → ℤ // D.Valid w b}

def Diagram.Adjacent {v e : ℕ} (D : Diagram v e) (a b : Fin e) : Prop :=
  ∃ x, D.interior x = true ∧ D.sign x a ≠ 0 ∧ D.sign x b ≠ 0

def Diagram.StrandComponent {v e n : ℕ} (D : Diagram v e) (s : Fin n → Fin e → ℤ)
    (i j : Fin n) (a b : Fin e) : Prop :=
  Relation.ReflTransGen
    (fun r t => D.Adjacent r t ∧ s i r ≠ s j r ∧ s i t ≠ s j t) a b

/-- Reverse one connected component of the edges carrying exactly one of two colors. -/
noncomputable def Reversal {v e n : ℕ} {D : Diagram v e} {w : Fin e → ℕ}
    (s t : D.Stranding n w) : Prop := by
  classical
  exact ∃ (i j : Fin n) (a : Fin e), i < j ∧ s.val i a ≠ s.val j a ∧
    ∀ k b, t.val k b =
      if D.StrandComponent s.val i j a b then
        s.val ((Equiv.swap i j) k) b
      else s.val k b

theorem main :
    ∀ (n v e : ℕ), 2 ≤ n → ∀ (D : Diagram v e) (w : Fin e → ℕ),
      D.HalfPlane → D.WebWeights n w →
      ∀ s t : D.Stranding n w, Relation.ReflTransGen Reversal s t := by
  sorry

end OMA.S_arxiv_2608_27425
