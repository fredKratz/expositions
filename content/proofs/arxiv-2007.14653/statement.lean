import Mathlib

/-!
# Guignard qualification under absolute-value slack reformulation

The open direction after Theorem 2.16 of arXiv:2007.14653 asks whether GKQ for
the inequality-constrained abs-normal NLP implies GKQ after adding absolute-value slacks.
The objective plays no role in either qualification. All constraints are at least C¹ on
their open domains. In the slack space we group the original and added variables separately.
-/

open Filter Set
open scoped Topology

namespace OMA.S_arxiv_2007_14653

abbrev Vec (n : ℕ) := Fin n → ℝ

def absVec {n : ℕ} (z : Vec n) : Vec n := fun i => |z i|

noncomputable def absDir {n : ℕ} (z v : Vec n) : Vec n :=
  fun i => if z i = 0 then |v i| else if 0 < z i then v i else -v i

structure Problem (n s e m : ℕ) where
  decisionDomain : Set (Vec n)
  switchDomain : Set (Vec s)
  decisionOpen : IsOpen decisionDomain
  switchOpen : IsOpen switchDomain
  switchSymmetric : ∀ z ∈ switchDomain, ∀ σ : Vec s,
    (∀ i, σ i = 1 ∨ σ i = -1) → (fun i => σ i * z i) ∈ switchDomain
  eqs : Vec n × Vec s → Vec e
  ineqs : Vec n × Vec s → Vec m
  switches : Vec n × Vec s → Vec s
  eqsSmooth : ContDiffOn ℝ 1 eqs (decisionDomain ×ˢ switchDomain)
  ineqsSmooth : ContDiffOn ℝ 1 ineqs (decisionDomain ×ˢ switchDomain)
  switchesSmooth : ContDiffOn ℝ 1 switches (decisionDomain ×ˢ switchDomain)
  triangular : ∀ a ∈ decisionDomain ×ˢ switchDomain, ∀ i j : Fin s, i ≤ j →
    fderiv ℝ switches a (0, Pi.single j 1) i = 0

def Problem.feasible {n s e m : ℕ} (P : Problem n s e m) : Set (Vec n × Vec s) :=
  {p | p.1 ∈ P.decisionDomain ∧ absVec p.2 ∈ P.switchDomain ∧
    P.eqs (p.1, absVec p.2) = 0 ∧ (∀ i, 0 ≤ P.ineqs (p.1, absVec p.2) i) ∧
    P.switches (p.1, absVec p.2) = p.2}

def Problem.slackFeasible {n s e m : ℕ} (P : Problem n s e m) :
    Set ((Vec n × Vec s) × (Vec m × Vec m)) :=
  {p | p.1 ∈ P.feasible ∧ P.ineqs (p.1.1, absVec p.1.2) = absVec p.2.2 ∧ p.2.1 = p.2.2}

def tangent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (p : E) : Set E :=
  {v | ∃ (τ : ℕ → ℝ) (q : ℕ → E), (∀ k, 0 < τ k) ∧ StrictAnti τ ∧
    Tendsto τ atTop (𝓝 0) ∧ (∀ k, q k ∈ S) ∧ Tendsto q atTop (𝓝 p) ∧
    Tendsto (fun k => (τ k)⁻¹ • (q k - p)) atTop (𝓝 v)}

def Problem.linearized {n s e m : ℕ} (P : Problem n s e m) (p : Vec n × Vec s) :
    Set (Vec n × Vec s) :=
  {v | let a := (p.1, absVec p.2)
       let d := (v.1, absDir p.2 v.2)
       fderiv ℝ P.eqs a d = 0 ∧
       (∀ i, P.ineqs a i = 0 → 0 ≤ fderiv ℝ P.ineqs a d i) ∧
       fderiv ℝ P.switches a d = v.2}

def Problem.slackLinearized {n s e m : ℕ} (P : Problem n s e m)
    (p : (Vec n × Vec s) × (Vec m × Vec m)) : Set ((Vec n × Vec s) × (Vec m × Vec m)) :=
  {v | v.1 ∈ P.linearized p.1 ∧ v.2.1 = v.2.2 ∧
    fderiv ℝ P.ineqs (p.1.1, absVec p.1.2) (v.1.1, absDir p.1.2 v.1.2) =
      absDir p.2.2 v.2.2}

def positiveDual {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Set E) : Set (E →ₗ[ℝ] ℝ) :=
  {f | ∀ v ∈ S, 0 ≤ f v}

theorem main : ∀ (n s e m : ℕ) (P : Problem n s e m)
    (p : (Vec n × Vec s) × (Vec m × Vec m)), p ∈ P.slackFeasible →
    positiveDual (tangent P.feasible p.1) = positiveDual (P.linearized p.1) →
    positiveDual (tangent P.slackFeasible p) = positiveDual (P.slackLinearized p) := by
  sorry

end OMA.S_arxiv_2007_14653
