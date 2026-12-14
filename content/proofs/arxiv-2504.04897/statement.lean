import Mathlib

/-!
# Minimum Eternal Vertex Cover on series-parallel graphs

Tiziana Calamoneri, Federico Corò and Giacomo Paesani, arXiv:2504.04897,
Section 4 (conjecture), Definitions 2 and 3 (game and graph class).
https://arxiv.org/pdf/2504.04897
-/

namespace OMA.S_arxiv_2504_04897

/-- A two-terminal network assembled inside a labelled vertex type. The active
vertex set records the vertices available at each stage. Vertices outside it
have no edges at that stage. -/
inductive Builds {V : Type*} : Set V → SimpleGraph V → V → V → Prop where
  | edge (s t : V) (distinct : s ≠ t) :
      Builds {s, t} (SimpleGraph.edge s t) s t
  | series {U W : Set V} {G H : SimpleGraph V} {s m t : V}
      (left : Builds U G s m) (right : Builds W H m t)
      (intersection : U ∩ W = {m}) :
      Builds (U ∪ W) (G ⊔ H) s t
  | parallel {U W : Set V} {G H : SimpleGraph V} {s t : V}
      (left : Builds U G s t) (right : Builds W H s t)
      (intersection : U ∩ W = {s, t}) :
      Builds (U ∪ W) (G ⊔ H) s t

/-- Definition 3 of Calamoneri, Corò and Paesani. The whole labelled graph is
obtainable from single edges by series and parallel composition for some
choice of its two terminals. -/
def IsTTSP {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ s t : V, Builds Set.univ G s t

/-- The same guards occupy two configurations before and after a move. A
bijection allows guards to exchange places but never to share a destination. -/
def defense {V : Type} (G : SimpleGraph V) (U U' : Finset V) (x y : V) : Prop :=
  ∃ move : U ≃ U',
    (∀ v : U, (move v).val = v.val ∨ G.Adj v.val (move v).val) ∧
    ∃ v : U, (v.val = x ∧ (move v).val = y) ∨ (v.val = y ∧ (move v).val = x)

/-- Definition 2 in threshold form. A nonempty family of covers with a common
size at most k must admit a defense inside the family for every attacked edge. -/
def canGuard {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ m ≤ k, ∃ family : Set (Finset V), family.Nonempty ∧
    ∀ U ∈ family, U.card = m ∧ G.IsVertexCover (U : Set V) ∧
      ∀ x y : V, G.Adj x y → ∃ U' ∈ family, defense G U U' x y

/-- A finite labelled graph and a guard budget. -/
structure CoverInstance where
  vertexCount : ℕ
  graph : SimpleGraph (Fin vertexCount)
  guardBudget : ℕ

/-- Unary vertex count followed by a zero, the row-major adjacency matrix,
and the binary guard budget (least significant bit first). -/
noncomputable def encodeInstance (I : CoverInstance) : List Bool := by
  classical
  exact List.replicate I.vertexCount true ++ [false] ++
    (List.finRange I.vertexCount).flatMap (fun v =>
      (List.finRange I.vertexCount).map (fun w => decide (I.graph.Adj v w))) ++ I.guardBudget.bits

/-- Input bits are prefixed with true. A single false marks the end of the input,
and the remaining bits give the certificate. -/
def encodePair (input : List Bool × List Bool) : List Bool :=
  input.1.flatMap (fun bit => [true, bit]) ++ (false :: input.2)

/-- A finite-alphabet deterministic multistack Turing machine computes the
specified encoded output within a polynomial in the encoded input length. -/
def Polytime {α β : Type} (encodeInput : α → List Bool)
    (encodeOutput : β → List Bool) (f : α → β) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime encodeInput encodeOutput f,
    ∀ k : machine.tm.K, Finite (machine.tm.Γ k)

/-- A binary language has a total polynomial-time verifier and polynomially
bounded binary certificates. -/
def InNP (language : List Bool → Prop) : Prop :=
  ∃ (verify : (List Bool × List Bool) → Bool) (bound : Polynomial ℕ),
    Polytime encodePair (fun answer : Bool => [answer]) verify ∧
    ∀ input, language input ↔
      ∃ certificate : List Bool,
        certificate.length ≤ bound.eval input.length ∧ verify (input, certificate) = true

/-- Every NP language admits a polynomial-time many-one reduction to the
specified decision problem, with every output satisfying the instance restriction. -/
def NPHardOn {α : Type} (encode : α → List Bool) (valid yes : α → Prop) : Prop :=
  ∀ language : List Bool → Prop, InNP language →
    ∃ f : List Bool → α, Polytime id encode f ∧
      ∀ input, valid (f input) ∧ (language input ↔ yes (f input))

/-- Section 4 conjecture in decision form. The question on an output graph
and budget is whether its minimum eternal vertex cover number is at most the budget. -/
theorem main :
    NPHardOn encodeInstance
      (fun I => IsTTSP I.graph)
      (fun I => canGuard I.graph I.guardBudget) := by
  sorry

end OMA.S_arxiv_2504_04897
