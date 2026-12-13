import Mathlib

/-!
# Geometric description of C-vectors and real Lösungen

Source: https://arxiv.org/abs/1904.05752
Authors: Kyu-Hwan Lee, Kyungyong Lee, and Matthew R. Mills
Credit: @marcusbuffett

The seed-dependence and curve conjectures are Conjectures 1.6 and 1.5,
respectively. The order is represented by its rank permutation.
-/

namespace OMA.S_arxiv_1904_05752

abbrev Index (n : ℕ) := Fin n
abbrev Exchange (n : ℕ) := Matrix (Index n) (Index n) ℤ
abbrev Word (n : ℕ) := List (Index n)

/-- An exchange matrix is right-skew-symmetrizable by positive integers. -/
def SkewSymmetrizable {n : ℕ} (B : Exchange n) : Prop :=
  ∃ d : Index n → ℕ, (∀ i, 0 < d i) ∧
    ∀ i j, B i j * (d j : ℤ) = -(B j i * (d i : ℤ))

def posPart (x : ℤ) : ℤ := max x 0

/-- Row rule for mutation of the extended matrix `[B | C]`. -/
def mutateEntry {n : ℕ} (B : Exchange n) (k i : Index n) (a b : ℤ)
    (mutatedColumn : Bool) : ℤ :=
  if i = k ∨ mutatedColumn = true then -a
  else a + posPart (B i k) * posPart b - posPart (-B i k) * posPart (-b)

structure Seed (n : ℕ) where
  B : Exchange n
  C : Exchange n
  conjugators : Index n → Word n

def Seed.initial {n : ℕ} (B : Exchange n) : Seed n :=
  ⟨B, fun i j => if i = j then 1 else 0, fun _ => []⟩

/-- A positive row is nonzero and componentwise nonnegative. -/
def positiveRow {n : ℕ} (C : Exchange n) (k : Index n) : Bool :=
  decide (∀ j, 0 ≤ C k j) && decide (∃ j, 0 < C k j)

def reflectionWord {n : ℕ} (i : Index n) (g : Word n) : Word n := g ++ [i] ++ g.reverse

/-- The conjugator of `r_i` gains the word for `r_k` precisely when
`b_ik c_k` is positive, as in Equation (1.3). -/
def Seed.mutate {n : ℕ} (S : Seed n) (k : Index n) : Seed n :=
  ⟨fun i j => mutateEntry S.B k i (S.B i j) (S.B k j) (decide (j = k)),
   fun i j => mutateEntry S.B k i (S.C i j) (S.C k j) false,
   fun i => if (0 < S.B i k ∧ positiveRow S.C k = true) ∨
                (S.B i k < 0 ∧ positiveRow (fun i j => -S.C i j) k = true)
            then reflectionWord k (S.conjugators k) ++ S.conjugators i
            else S.conjugators i⟩

def seed {n : ℕ} (B : Exchange n) (w : Word n) : Seed n :=
  w.foldl Seed.mutate (Seed.initial B)

def intersectionMatrix {n : ℕ} (B : Exchange n) (rank : Equiv.Perm (Index n)) :
    Exchange n :=
  fun i j => if i = j then 2 else if rank i < rank j then B i j else -B i j

/-- Sparse sums of the simple Lösungen `α_i`. Repeated indices contribute additively. -/
abbrev SparseVector (n : ℕ) := List (Index n × ℤ)

def simpleReflection {n : ℕ} (A : Exchange n) (k : Index n) (x : SparseVector n) :
    SparseVector n :=
  (k, -(x.map (fun t => A t.1 k * t.2)).sum) :: x

def evalWord {n : ℕ} (A : Exchange n) (w : Word n) (j i : Index n) : ℤ :=
  ((w.foldr (simpleReflection A) [(j, 1)]).map
    (fun t => if t.1 = i then t.2 else 0)).sum

/-- Conjecture 1.6. Equality of the C-matrices of two mutation sequences
implies equality of their associated represented reflections, for one
choice of the ordering used to construct the intersection matrix. -/
def SeedDeterminesReflections : Prop :=
  ∀ n : ℕ, ∀ B : Exchange n, SkewSymmetrizable B →
    ∃ rank : Equiv.Perm (Index n), ∀ w v : Word n, (seed B w).C = (seed B v).C →
      ∀ i : Index n,
        evalWord (intersectionMatrix B rank) (reflectionWord i ((seed B w).conjugators i)) =
        evalWord (intersectionMatrix B rank) (reflectionWord i ((seed B v).conjugators i))

noncomputable section

/-- Each regular polygon is represented by a closed disk with successive
unit-circle arcs as edges. The boundary parametrization preserves edge
order and turns the designated center-to-vertex segment into a radius. -/
abbrev Disk := Metric.closedBall (0 : ℂ) 1

abbrev PanelPoint := Bool × Disk
abbrev Time := Set.Icc (0 : ℝ) 1

def phase (n : ℕ) (s : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * s / n : ℝ) : ℂ) * Complex.I)

def boundaryPoint (n : ℕ) (s : ℝ) : Disk :=
  ⟨phase n s, by
    rw [Metric.mem_closedBall, dist_zero_right]
    simp [phase, Complex.norm_exp]⟩

/-- Glue equal edges, preserving the counterclockwise orientation on the
first polygon and the clockwise orientation on the second. -/
def Glue (n : ℕ) (p q : PanelPoint) : Prop :=
  ∃ e : Index n, ∃ t : Time,
    p = (false, boundaryPoint n (e.val + t.val)) ∧
    q = (true, boundaryPoint n (e.val + (1 - t.val)))

def surfaceSetoid (n : ℕ) : Setoid PanelPoint :=
  ⟨Relation.EqvGen (Glue n), ⟨Relation.EqvGen.refl, (fun h => Relation.EqvGen.symm _ _ h),
    fun h₁ h₂ => Relation.EqvGen.trans _ _ _ h₁ h₂⟩⟩

abbrev Surface (n : ℕ) := Quotient (surfaceSetoid n)

def surfacePoint (n : ℕ) (p : PanelPoint) : Surface n :=
  Quotient.mk (surfaceSetoid n) p

def surfaceVertices (n : ℕ) : Set (Surface n) :=
  {p | ∃ (b : Bool) (e : Index n),
    p = surfacePoint n (b, boundaryPoint n e.val)}

def edgeInterior {n : ℕ} (e : Index n) : Set (Surface n) :=
  {p | ∃ t ∈ Set.Ioo (0 : ℝ) 1,
    p = surfacePoint n (false, boundaryPoint n (e.val + t))}

def panelInterior (n : ℕ) (b : Bool) : Set (Surface n) :=
  {p | ∃ d : Disk, ‖d.val‖ < 1 ∧ p = surfacePoint n (b, d)}

def radialSegment (n : ℕ) (b : Bool) : Set (Surface n) :=
  {p | ∃ d : Disk, ∃ t : Time,
    d.val = (t.val : ℂ) * phase n 1 ∧ p = surfacePoint n (b, d)}

/-- The word read from crossings belongs to a reflection conjugacy class in
the free product of the order-two groups. The stack gives its reduced word
in reverse order. -/
def reducedStack {n : ℕ} (w : Word n) : Word n :=
  w.foldl (fun acc i => match acc with
    | [] => [i]
    | j :: tail => if i = j then tail else i :: j :: tail) []

def IsReflectionWord {n : ℕ} (w : Word n) : Prop :=
  ∃ (i : Index n) (g : Word n), reducedStack w = reducedStack (reflectionWord i g)

/-- Definitions 2.1 and 2.3. At a transversal crossing the two local
pieces of the curve lie in opposite open panels. Coincident initial
and final vertices are allowed. -/
def SimpleAdmissibleCurve {n : ℕ} (σ : Equiv.Perm (Index n)) (w : Word n) : Prop :=
  ∃ (η : Time → Surface n) (crossings : Fin w.length → Time),
    Continuous η ∧ StrictMono crossings ∧
    (∀ t, η t ∈ surfaceVertices n ↔ t.val = 0 ∨ t.val = 1) ∧
    (∃ ε : ℝ, 0 < ε ∧
      (∀ t, t.val ≤ ε → η t ∈ radialSegment n false) ∧
      (∀ t, 1 - ε ≤ t.val → η t ∈ radialSegment n true)) ∧
    (∀ j, η (crossings j) ∈ edgeInterior (σ.symm w[j])) ∧
    (∀ t, (∃ e, η t ∈ edgeInterior e) ↔ ∃ j, t = crossings j) ∧
    (∀ j, ∃ ε : ℝ, 0 < ε ∧ ∃ b : Bool,
      (∀ t, (crossings j).val - ε < t.val → t < crossings j →
        η t ∈ panelInterior n b) ∧
      (∀ t, crossings j < t → t.val < (crossings j).val + ε →
        η t ∈ panelInterior n (!b))) ∧
    (∀ s t, η s = η t → s = t ∨
      (s.val = 0 ∧ t.val = 1) ∨ (s.val = 1 ∧ t.val = 0)) ∧
    IsReflectionWord w

/-- Conjectures 1.5 and 2.4. For an ordering and mutation sequence there
is a common edge labeling on the surface for the family of curves. -/
def ReflectionsHaveSimpleCurves : Prop :=
  ∀ n : ℕ, ∀ B : Exchange n, SkewSymmetrizable B →
    ∀ (rank : Equiv.Perm (Index n)) (w : Word n),
      ∃ σ : Equiv.Perm (Index n), ∀ i : Index n, ∃ v : Word n,
        SimpleAdmissibleCurve σ v ∧
          evalWord (intersectionMatrix B rank) v =
          evalWord (intersectionMatrix B rank)
            (reflectionWord i ((seed B w).conjugators i))

end

/-- The two conjectures about the L-matrix and the associated curves. -/
theorem main : SeedDeterminesReflections ∧ ReflectionsHaveSimpleCurves := by
  sorry

end OMA.S_arxiv_1904_05752
