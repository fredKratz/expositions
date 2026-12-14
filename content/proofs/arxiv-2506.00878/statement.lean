import Mathlib

/-!
# The minimum size of maximal bipartite IC-plane graphs with given connectivity

Source: https://arxiv.org/abs/2506.00878
Authors: Guiping Wang, Yuanqiu Huang, Zhangdong Ouyang, Licheng Zhang
Credit: @marcusbuffett

Conjecture 25. A maximal bipartite IC-plane graph of vertex connectivity four has
at least `13n/6 - 14/3` edges. Maximality is for additions to the fixed drawing.

We specify a connected plane drawing by the rotation system of its planarization,
including its face walks. The original vertices come first, followed by the
crossing vertices. Opposite half-edges at a crossing belong to the same edge.
-/

namespace OMA.S_arxiv_2506_00878

structure Drawing where
  rotation : List (List ℕ)
  faces : List (List ℕ)
  colors : List Bool

def Drawing.order (D : Drawing) : ℕ := D.colors.length

def Drawing.around (D : Drawing) (u : ℕ) : List ℕ := D.rotation[u]?.getD []

def faceDarts (face : List ℕ) : List (ℕ × ℕ) :=
  face.zip (face.drop 1 ++ face.take 1)

def Drawing.darts (D : Drawing) : List (ℕ × ℕ) :=
  (List.range D.rotation.length).flatMap fun u => (D.around u).map fun v => (u, v)

def Drawing.previous (D : Drawing) (a b : ℕ) : Option ℕ :=
  let around := D.around b
  around[(around.idxOf a + around.length - 1) % around.length]?

def Drawing.crossingVertex (D : Drawing) (v : ℕ) : Bool :=
  (D.around v).any (D.order ≤ ·)

def Drawing.neighbors (D : Drawing) (u : ℕ) : List ℕ :=
  (D.around u).filterMap fun v =>
    if v < D.order then some v else
      let around := D.around v
      around[(around.idxOf u + 2) % 4]?

def Drawing.bipartiteIC (D : Drawing) : Bool := Id.run do
  let vertices := List.range D.rotation.length
  let original := List.range D.order
  let darts := D.darts
  let faceEdges := D.faces.flatMap faceDarts
  if D.order > D.rotation.length then return false
  unless vertices.all (fun u =>
    let neighbors := D.around u
    decide neighbors.Nodup && neighbors.all (fun v =>
      v != u && v < D.rotation.length && (D.around v).contains u)) do return false
  unless vertices.all (fun u =>
    let neighbors := D.around u
    if u < D.order then (neighbors.filter (D.order ≤ ·)).length ≤ 1
    else neighbors.length == 4 && neighbors.all (· < D.order)) do return false
  unless original.all (fun u =>
    let neighbors := D.neighbors u
    decide neighbors.Nodup && neighbors.all (fun v =>
      v != u && v < D.order && D.colors[u]? != D.colors[v]?)) do return false
  unless D.faces.all (fun face =>
    !face.isEmpty && ((faceDarts face).zip (face.drop 2 ++ face.take 2)).all
      (fun ((a,b),c) => D.previous a b == some c)) do return false
  unless decide faceEdges.Nodup && faceEdges.length == darts.length &&
    faceEdges.all darts.contains do return false
  return D.rotation.length + D.faces.length == darts.length / 2 + 2

def Drawing.canJoin (D : Drawing) (u v : ℕ) : Bool :=
  u < D.order && v < D.order && D.colors[u]? != D.colors[v]? &&
    !(D.neighbors u).contains v

def Drawing.faceAt (D : Drawing) (u v : ℕ) : List ℕ :=
  (D.faces.find? fun f => (faceDarts f).contains (u, v)).getD []

/-- An extra edge is entirely in a face, or it crosses one previously uncrossed edge.
In the latter case the two ends of each edge are distinct from all previous crossing
ends, and lie on the two sides of the crossed edge. -/
def Drawing.maximal (D : Drawing) : Bool :=
  !(D.faces.any fun f => f.any fun u => f.any (D.canJoin u)) &&
  !(D.darts.any fun (a,b) =>
    a < D.order && b < D.order && !D.crossingVertex a && !D.crossingVertex b &&
    (D.faceAt a b).any fun u =>
      u != a && u != b && !D.crossingVertex u &&
      (D.faceAt b a).any fun v =>
        v != a && v != b && !D.crossingVertex v && D.canJoin u v)

def Drawing.size (D : Drawing) : ℕ :=
  ((List.range D.order).map fun u => (D.neighbors u).length).sum / 2

/-- An induced graph is connected exactly when no two-coloring of its vertices
is constant on every edge and uses both colors. -/
def Drawing.connectedAfter (D : Drawing) (removed : List ℕ) : Prop :=
  ∀ side : Fin D.order → Bool,
    (∀ u v : Fin D.order, u.val ∉ removed → v.val ∉ removed →
      v.val ∈ D.neighbors u → side u = side v) →
    ∀ u v : Fin D.order, u.val ∉ removed → v.val ∉ removed → side u = side v

/-- Exact vertex connectivity four. For the lower bound it suffices to delete
exactly three vertices, since any smaller separating set can be extended to
three without deleting representatives of both components. -/
def Drawing.connectivityFour (D : Drawing) : Prop :=
  5 ≤ D.order ∧
  (∀ a b c : Fin D.order, a < b → b < c → D.connectedAfter [a, b, c]) ∧
  (∃ a b c d : Fin D.order, a < b ∧ b < c ∧ c < d ∧
    ¬ D.connectedAfter [a, b, c, d])

theorem main : ∀ (D : Drawing), D.bipartiteIC = true → D.maximal = true →
    D.connectivityFour → 13 * D.order ≤ 6 * D.size + 28 := by
  sorry

end OMA.S_arxiv_2506_00878
