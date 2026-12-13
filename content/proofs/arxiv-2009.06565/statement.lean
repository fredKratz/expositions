import Mathlib

/-!
# Linkless score sequences of tournaments

Source: https://arxiv.org/html/2009.06565#S5
Credit: @romechenko

Fleming and Foisy's Section 5 limit conjecture. A score sequence is a
multiset of out-degrees, which determines the sorted sequence uniquely.
Spatial embeddings are modeled by polygonal arcs in three-space. For
finite tame spatial graphs one may remove a point of the three-sphere
outside the graph, and a split two-component link can be separated by
a ball in three-space, with either component on the inside.
-/

namespace OMA.S_arxiv_2009_06565

open Filter Set
open scoped unitInterval

abbrev Space := EuclideanSpace ℝ (Fin 3)

structure Tournament (n : ℕ) where
  arc : Fin n → Fin n → Prop
  loopless : ∀ i, ¬ arc i i
  orientation : ∀ i j, i ≠ j → (arc i j ↔ ¬ arc j i)

abbrev Edge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

/-- An edge path with a finite subdivision into straight segments. -/
def IsPolygonal {x y : Space} (p : Path x y) : Prop :=
  ∃ (m : ℕ) (breaks : Fin (m + 1) → I),
    StrictMono breaks ∧ breaks 0 = 0 ∧ breaks (Fin.last m) = 1 ∧
      ∀ (j : Fin m) (t : I), t ∈ Icc (breaks j.castSucc) (breaks j.succ) →
        p t ∈ segment ℝ (p (breaks j.castSucc)) (p (breaks j.succ))

/-- A polygonal embedding of the underlying complete graph. Two distinct
edges may meet only at a common endpoint, and no edge may pass through
an unrelated vertex. -/
structure SpatialEmbedding (n : ℕ) where
  vertex : Fin n → Space
  path : ∀ e : Edge n, Path (vertex e.val.1) (vertex e.val.2)
  vertex_injective : Function.Injective vertex
  path_injective : ∀ e, Function.Injective (path e)
  polygonal : ∀ e, IsPolygonal (path e)
  vertex_on_edge : ∀ (e : Edge n) (i : Fin n), vertex i ∈ range (path e) →
    i = e.val.1 ∨ i = e.val.2
  edges_meet : ∀ e f : Edge n, e ≠ f → ∀ z ∈ range (path e) ∩ range (path f),
    ∃ i : Fin n, (i = e.val.1 ∨ i = e.val.2) ∧
      (i = f.val.1 ∨ i = f.val.2) ∧ z = vertex i

def edgeImage {n : ℕ} (g : SpatialEmbedding n) (i j : Fin n) : Set Space :=
  if h : i < j then range (g.path ⟨(i, j), h⟩)
  else if h : j < i then range (g.path ⟨(j, i), h⟩)
  else {g.vertex i}

/-- An injectively listed, consistently oriented cycle of length `k + 3`. -/
def IsDirectedCycle {n k : ℕ} (T : Tournament n) (c : Fin (k + 3) ↪ Fin n) : Prop :=
  ∀ i, T.arc (c i) (c (i + 1))

def cycleImage {n k : ℕ} (g : SpatialEmbedding n) (c : Fin (k + 3) ↪ Fin n) : Set Space :=
  ⋃ i : Fin (k + 3), edgeImage g (c i) (c (i + 1))

def BallSeparates (A B : Set Space) : Prop :=
  ∃ f : (Metric.closedBall (0 : Space) 1 : Set Space) → Space,
    Topology.IsEmbedding f ∧ A ⊆ interior (range f) ∧ Disjoint B (range f)

/-- Any pair of disjoint directed cycles is split in this embedding. -/
def IsLinkless {n : ℕ} (T : Tournament n) : Prop :=
  ∃ g : SpatialEmbedding n,
    ∀ (k l : ℕ) (c : Fin (k + 3) ↪ Fin n) (d : Fin (l + 3) ↪ Fin n),
      IsDirectedCycle T c → IsDirectedCycle T d →
      Disjoint (range c) (range d) →
        BallSeparates (cycleImage g c) (cycleImage g d) ∨
          BallSeparates (cycleImage g d) (cycleImage g c)

noncomputable def score {n : ℕ} (T : Tournament n) : Multiset ℕ := by
  classical
  exact (Finset.univ : Finset (Fin n)).val.map
    (fun i => (Finset.univ.filter (T.arc i)).card)

def linklessScores (n : ℕ) : Set (Multiset ℕ) :=
  {s ∈ range (score (n := n)) | ∀ T : Tournament n, score T = s → IsLinkless T}

theorem main :
    Tendsto (fun n : ℕ =>
      ((linklessScores n).ncard : ℝ) / ((range (score (n := n))).ncard : ℝ))
      atTop (nhds 0) := by
  sorry

end OMA.S_arxiv_2009_06565
