import Mathlib

/-!
# Symbol sequences at bifurcations of three-dimensional quadratic maps

Hampton and Meiss, Conjecture 3, https://arxiv.org/abs/2107.09776.
The continuation uses equation (11) of the paper, with the normalization
a + b + c = 1. An anti-integrable symbol records the sign of 2 a ξᵢ + b ξᵢ₋₁
at ε = 0, distinguishing the two roots in equation (14).

The bifurcations are local quadratic meetings with a simple critical
multiplier. At a flip, a period-n parent persists on both sides and its
multiplier crosses −1 transversely. The two signs of the quadratic
parametrization give the two phases of the same period-2n child.
The continuation paths use a separate path parameter, so ε may turn
along a branch. The comparison repeats the parent word at a flip and
allows cyclic alignment of the two codes.
-/

open Set

namespace OMA.S_arxiv_2107_09776

abbrev State := ℤ → ℝ

structure Parameters where
  a : ℝ
  b : ℝ
  c : ℝ
  sigma : ℝ
  delta : ℝ

def Period (n : ℕ) (x : State) : Prop :=
  ∀ i, x (i + n) = x i

def LeastPeriod (n : ℕ) (x : State) : Prop :=
  0 < n ∧ Period n x ∧ ∀ m : ℕ, 0 < m → m < n → ¬ Period m x

def Orbit (P : Parameters) (e : ℝ) (n : ℕ) (x : State) : Prop :=
  Period n x ∧ ∀ i,
    P.a * x i ^ 2 + P.b * x i * x (i - 1) + P.c * x (i - 1) ^ 2 - 1 =
      e * (x (i + 1) + P.sigma * x (i - 1) - P.delta * x (i - 2))

def BranchSeparator (P : Parameters) (x : State) (i : ℤ) : ℝ :=
  2 * P.a * x i + P.b * x (i - 1)

structure Continuation (P : Parameters) (n : ℕ) (e : ℝ) where
  parameter : ℝ → ℝ
  state : ℝ → State
  continuousParameter : ContinuousOn parameter (Icc 0 1)
  continuousState : ∀ i, ContinuousOn (fun t => state t i) (Icc 0 1)
  startParameter : parameter 0 = 0
  endParameter : parameter 1 = e
  positiveParameter : ∀ t ∈ Ioc 0 1, 0 < parameter t
  orbit : ∀ t ∈ Icc 0 1, Orbit P (parameter t) n (state t)
  leastPeriod : ∀ t ∈ Ico 0 1, LeastPeriod n (state t)
  distinctRoots : ∀ i, BranchSeparator P (state 0) i ≠ 0

noncomputable def linearization (P : Parameters) (e : ℝ) (x y : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![(2 * P.a * x + P.b * y) / e, -P.sigma + (P.b * x + 2 * P.c * y) / e, P.delta;
     1, 0, 0;
     0, 1, 0]

noncomputable def monodromy (P : Parameters) (e : ℝ) (x : State) :
    ℕ → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => 1
  | n + 1 => linearization P e (x n) (x ((n : ℤ) - 1)) * monodromy P e x n

noncomputable def characteristic (M : Matrix (Fin 3) (Fin 3) ℝ) (z : ℂ) : ℂ :=
  (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - M.map (fun r : ℝ => (r : ℂ))).det

def SimpleCriticalMultiplier (M : Matrix (Fin 3) (Fin 3) ℝ) (z : ℂ) : Prop :=
  (∃ q : Polynomial ℂ, q.eval z ≠ 0 ∧
    ∀ w, characteristic M w = (w - z) * q.eval w) ∧
  ∀ w : ℂ, ‖w‖ = 1 → characteristic M w = 0 → w = z

def TailAgreement {P : Parameters} {n : ℕ} {e : ℝ} (p : Continuation P n e)
    (r : ℝ) (u : ℝ → ℝ) (x : ℝ → State) : Prop :=
  ∃ reparam : ℝ → ℝ, ContinuousAt reparam 0 ∧ reparam 0 = 1 ∧
    ∀ t ∈ Ioo 0 r, reparam t ∈ Ioo 0 1 ∧
      p.parameter (reparam t) = u t ∧ p.state (reparam t) = x t

def QuadraticArc (P : Parameters) (e : ℝ) (n : ℕ) (x : State)
    (r direction : ℝ) (arc : ℝ → State) : Prop :=
  0 < r ∧ direction ≠ 0 ∧ arc 0 = x ∧
  (∀ i, ContDiffOn ℝ 2 (fun t => arc t i) (Ioo (-r) r)) ∧
  (∃ i d, d ≠ 0 ∧ HasDerivAt (fun t => arc t i) d 0) ∧
  (∀ t ∈ Ioo (-r) r, Orbit P (e + direction * t ^ 2) n (arc t)) ∧
  ∀ t ∈ Ioo (-r) r, t ≠ 0 → LeastPeriod n (arc t)

/-- The parameter derivative of the periodic residual is transverse to
the range of its linearization in the state variables. -/
def FoldTransverse (P : Parameters) (n : ℕ) (e : ℝ) (x : State) : Prop :=
  ∃ w : ℕ → ℝ,
    (∀ v : State, Period n v →
      (∑ i ∈ Finset.range n,
        w i * ((2 * P.a * x i + P.b * x ((i : ℤ) - 1)) * v i +
          (P.b * x i + 2 * P.c * x ((i : ℤ) - 1)) * v ((i : ℤ) - 1) -
          e * (v ((i : ℤ) + 1) + P.sigma * v ((i : ℤ) - 1) -
            P.delta * v ((i : ℤ) - 2)))) = 0) ∧
    (∑ i ∈ Finset.range n,
      w i * (x ((i : ℤ) + 1) + P.sigma * x ((i : ℤ) - 1) -
        P.delta * x ((i : ℤ) - 2))) ≠ 0

def SaddleNode {P : Parameters} {n : ℕ} {e : ℝ} (p q : Continuation P n e) : Prop :=
  0 < e ∧ p.state 1 = q.state 1 ∧
  SimpleCriticalMultiplier (monodromy P e (p.state 1) n) 1 ∧
  FoldTransverse P n e (p.state 1) ∧
  ∃ r direction arc,
    QuadraticArc P e n (p.state 1) r direction arc ∧
    TailAgreement p r (fun t => e + direction * t ^ 2) arc ∧
    TailAgreement q r (fun t => e + direction * t ^ 2) (fun t => arc (-t)) ∧
    ∀ t ∈ Ioo 0 r, ∀ k : ℤ, ∃ i, arc t i ≠ arc (-t) (i + k)

def PeriodDoubling {P : Parameters} {n : ℕ} {e : ℝ}
    (p : Continuation P n e) (q : Continuation P (2 * n) e) : Prop :=
  0 < e ∧ LeastPeriod n (p.state 1) ∧ p.state 1 = q.state 1 ∧
  SimpleCriticalMultiplier (monodromy P e (p.state 1) n) (-1) ∧
  ∃ (r direction : ℝ) (arc parent : ℝ → State) (slope : ℝ),
    QuadraticArc P e (2 * n) (p.state 1) r direction arc ∧
    parent e = p.state 1 ∧
    (∀ i, ContDiffOn ℝ 2 (fun u => parent u i) (Ioo (e - r ^ 2) (e + r ^ 2))) ∧
    (∀ u ∈ Ioo (e - r ^ 2) (e + r ^ 2), Orbit P u n (parent u) ∧ LeastPeriod n (parent u)) ∧
    slope ≠ 0 ∧
    HasDerivAt (fun u => (characteristic (monodromy P u (parent u) n) (-1)).re) slope e ∧
    TailAgreement p r (fun t => e + direction * t ^ 2)
      (fun t => parent (e + direction * t ^ 2)) ∧
    TailAgreement q r (fun t => e + direction * t ^ 2) arc ∧
    ∀ t ∈ Ioo 0 r, ∀ i, arc (-t) i = arc t (i + n)

noncomputable def DifferenceCount (P : Parameters) (n : ℕ)
    (x y : State) (shift : ℤ) : ℕ := by
  classical
  exact ((Finset.range n).filter fun (i : ℕ) =>
    (0 < BranchSeparator P x i) ≠ (0 < BranchSeparator P y ((i : ℤ) + shift))).card

theorem main :
    ∀ P : Parameters, P.a ≠ 0 → P.a + P.b + P.c = 1 →
    ∀ (n : ℕ) (e : ℝ) (p : Continuation P n e),
      (∀ q : Continuation P n e, SaddleNode p q →
        ∃ shift : ℤ, DifferenceCount P n (p.state 0) (q.state 0) shift = 1) ∧
      (∀ q : Continuation P (2 * n) e, PeriodDoubling p q →
        ∃ shift : ℤ, DifferenceCount P (2 * n) (p.state 0) (q.state 0) shift = 1) := by
  sorry

end OMA.S_arxiv_2107_09776
