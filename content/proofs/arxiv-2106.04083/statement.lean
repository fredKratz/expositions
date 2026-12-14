import Mathlib

/-!
# Optimal minimally connected graphs

Source: https://arxiv.org/abs/2106.04083, Conjecture 1.2.
Credit: @marcusbuffett

This states both the vertex and edge versions of Conjecture 1.2. We sum
over ordered distinct vertex pairs. At a fixed order this is a constant
multiple of the average over unordered pairs. Simplicity and pairwise
internal disjointness of paths ensure distinct first and last neighbors,
including when one path is the direct edge. In the edge version, the
local connectivity is the minimum size of a cut separating the pair,
by the edge form of Menger's theorem.
-/

open scoped BigOperators

namespace OMA.S_arxiv_2106_04083

def degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) : ℕ :=
  (Finset.univ.filter (G.Adj u)).card

def DegreePartitioned {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  (∀ u, k ≤ degree G u) ∧
    ∀ u v, G.Adj u v →
      (degree G u = k ∧ k < degree G v) ∨ (k < degree G u ∧ degree G v = k)

def IsPath {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n)
    (internal : List (Fin n)) : Prop :=
  (u :: internal ++ [v]).Nodup ∧ G.Adj u (internal.headD v) ∧
    G.Adj (internal.getLastD u) v ∧ internal.IsChain G.Adj

def VertexPacking {n k : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n)
    (p : Fin k → List (Fin n)) : Prop :=
  (∀ i, IsPath G u v (p i)) ∧
    (∀ i j, i ≠ j → List.Disjoint (p i) (p j)) ∧
    Function.Injective (fun i => (p i).headD v) ∧
    Function.Injective (fun i => (p i).getLastD u)

def VertexConnected {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∀ u v, u ≠ v → ∃ p : Fin k → List (Fin n), VertexPacking G u v p

def IsMinimallyVertexConnected {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  VertexConnected G k ∧ ¬ VertexConnected G (k + 1) ∧
    ∀ u v, G.Adj u v → ¬ VertexConnected (G.deleteEdges {s(u, v)}) k

noncomputable def localVertex {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : ℕ := by
  classical
  exact Nat.findGreatest (fun k => ∃ p : Fin k → List (Fin n), VertexPacking G u v p) n

noncomputable def vertexScore {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  ∑ u, ∑ v, if u = v then 0 else localVertex G u v

def cutSize {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s : Finset (Fin n)) : ℕ :=
  ∑ u ∈ s, (Finset.univ.filter fun v => v ∉ s ∧ G.Adj u v).card

def EdgeConnected {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∀ s : Finset (Fin n), s.Nonempty → s ≠ Finset.univ → k ≤ cutSize G s

def IsMinimallyEdgeConnected {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) : Prop :=
  EdgeConnected G k ∧ ¬ EdgeConnected G (k + 1) ∧
    ∀ u v, G.Adj u v → ∃ s : Finset (Fin n), (u ∈ s) ≠ (v ∈ s) ∧ cutSize G s = k

def localEdge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) : ℕ :=
  let sizes := ((Finset.univ : Finset (Fin n)).powerset.filter
    (fun s => (u ∈ s) ≠ (v ∈ s))).image (cutSize G)
  (insert n sizes).min' (Finset.insert_nonempty n sizes)

def edgeScore {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  ∑ u, ∑ v, if u = v then 0 else localEdge G u v

theorem main :
    ∀ (k n : ℕ), 3 ≤ k → 2 * k + 1 ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        ((IsMinimallyVertexConnected G k →
          (∀ H : SimpleGraph (Fin n), IsMinimallyVertexConnected H k →
            vertexScore H ≤ vertexScore G) → DegreePartitioned G k) ∧
        (IsMinimallyEdgeConnected G k →
          (∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], IsMinimallyEdgeConnected H k →
            edgeScore H ≤ edgeScore G) → DegreePartitioned G k)) := by sorry

end OMA.S_arxiv_2106_04083
