import Mathlib

/-!
# Koszul self-duality of the operads of short directed polytopes

Sergey Arkhipov and Daria Poliakova, From polytopes to operads and back,
Conjecture 5.2, https://arxiv.org/abs/2112.13743.

A face precedes another when its sink reaches the other's source. This is
the relation used in the proof of Theorem 2.1.6 and stated by Poliakova at
https://mathoverflow.net/questions/392697. In Definition 2.1.2 the two
endpoints are transposed.

We use the characteristic-two convention of Section 5. Each admissible
input list gives a one-dimensional operation space. In the reduced bar
construction, vertices of planar trees carry nonidentity operations, and
the differential contracts one internal edge. Homological degree counts
the vertices carrying operations, with the fixed internal degree of each
profile suppressed.

For the joint Koszul and self-dual assertion, the weight grading of a
quadratic presentation gives positive additive weights. The Koszul dual
cooperad is the diagonal part of the reduced bar complex, which embeds
in it by cycles. Self-duality identifies that cooperad, with the usual
suspension, with the linear dual of the original operad. Thus one chooses
a diagonal cycle for each admissible profile. These cycles generate
homology independently in each profile, preserve the identity, and are
compatible with cooperad decomposition, checked on grafted trees.
-/
open scoped BigOperators

namespace OMA.S_arxiv_2112_13743

inductive BarTree (C : Type) where
  | leaf : C → BarTree C
  | node : C → List (BarTree C) → BarTree C

variable {C : Type}

def BarTree.output : BarTree C → C
  | .leaf c => c
  | .node c _ => c

def BarTree.inputs : BarTree C → List C
  | .leaf c => [c]
  | .node _ ts => ts.attach.flatMap fun t => t.val.inputs
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem t.property
  simp_wf
  omega

def BarTree.grade : BarTree C → ℕ
  | .leaf _ => 0
  | .node _ ts => 1 + (ts.attach.map fun t => t.val.grade).sum
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem t.property
  simp_wf
  omega

def BarTree.children : BarTree C → List (BarTree C)
  | .leaf c => [.leaf c]
  | .node _ ts => ts

def BarTree.isNode : BarTree C → Bool
  | .leaf _ => false
  | .node _ _ => true

def replaceOne {α β : Type} (keep : α → β) (replace : α → List (List β)) :
    List α → List (List β)
  | [] => []
  | a :: as => ((replace a).map fun bs => bs ++ as.map keep) ++
      (replaceOne keep replace as).map (keep a :: ·)

def BarTree.contract : BarTree C → List (BarTree C)
  | .leaf _ => []
  | .node c ts =>
    let direct := replaceOne id (fun t => if t.isNode then [t.children] else []) ts
    let shifted := replaceOne Subtype.val (fun (t : {x // x ∈ ts}) =>
      t.val.contract.map fun r => [r]) ts.attach
    (direct ++ shifted).map (.node c)
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem t.property
  simp_wf
  omega

structure DirectedPolytope (V C : Type) where
  vertices : C → Finset V
  dim : C → ℕ
  arc : V → V → Bool
  reaches : V → V → Bool
  source : C → V
  sink : C → V

variable {V : Type} [DecidableEq V] [DecidableEq C] [Fintype V] [Fintype C]

def DirectedPolytope.Proper (P : DirectedPolytope V C) (a b : C) : Prop :=
  P.vertices a ⊂ P.vertices b

def DirectedPolytope.Covers (P : DirectedPolytope V C) (a b : C) : Prop :=
  P.Proper a b ∧ ¬ ∃ c, P.Proper a c ∧ P.Proper c b

def score {d : ℕ} (coords : V → Fin d → ℝ) (u : Fin d → ℝ) (v : V) : ℝ :=
  ∑ i, coords v i * u i

def DirectedPolytope.Geometric (P : DirectedPolytope V C) : Prop :=
  Function.Injective P.vertices ∧
  (∀ v, ∃ f, P.vertices f = {v}) ∧
  (∀ f, (P.vertices f).Nonempty ∧ (P.dim f = 0 ↔ (P.vertices f).card = 1)) ∧
  (∀ a b, P.Covers a b → P.dim b = P.dim a + 1) ∧
  ∃ (d : ℕ) (coords : V → Fin d → ℝ), Function.Injective coords ∧
    ∀ s : Finset V, s.Nonempty →
      ((∃ f, P.vertices f = s) ↔
      ∃ (u : Fin d → ℝ) (m : ℝ),
        (∀ v ∈ s, score coords u v = m) ∧ (∀ v ∉ s, score coords u v < m))

def DirectedPolytope.Directed (P : DirectedPolytope V C) : Prop :=
  (∀ a b, P.arc a b = true → a ≠ b) ∧
  (∀ a b, a ≠ b →
    ((P.arc a b = true ∨ P.arc b a = true) ↔
     ∃ f, P.dim f = 1 ∧ P.vertices f = {a, b}) ∧
    ¬ (P.arc a b = true ∧ P.arc b a = true)) ∧
  (∀ a b, P.reaches a b = true ↔ Relation.ReflTransGen (fun a b => P.arc a b = true) a b) ∧
  (∀ a b, P.reaches a b = true → P.reaches b a = true → a = b) ∧
  ∀ f, P.source f ∈ P.vertices f ∧ P.sink f ∈ P.vertices f ∧
    (∀ v ∈ P.vertices f, v = P.source f ↔
      ∀ w ∈ P.vertices f, P.arc w v = false) ∧
    (∀ v ∈ P.vertices f, v = P.sink f ↔
      ∀ w ∈ P.vertices f, P.arc v w = false)

def DirectedPolytope.precedes (P : DirectedPolytope V C) (a b : C) : Prop :=
  P.reaches (P.sink a) (P.source b) = true

def DirectedPolytope.Operation (P : DirectedPolytope V C) (xs : List C) (c : C) : Prop :=
  xs ≠ [] ∧ (∀ a ∈ xs, P.vertices a ⊆ P.vertices c) ∧ xs.Pairwise P.precedes

instance (P : DirectedPolytope V C) (a b : C) : Decidable (P.precedes a b) :=
  inferInstanceAs (Decidable (P.reaches (P.sink a) (P.source b) = true))

instance (P : DirectedPolytope V C) (xs : List C) (c : C) :
    Decidable (P.Operation xs c) := by
  unfold DirectedPolytope.Operation
  infer_instance

def DirectedPolytope.excess (P : DirectedPolytope V C) (xs : List C) (c : C) : ℤ :=
  ((P.dim c : ℤ) - 1) - (xs.map fun a => (P.dim a : ℤ) - 1).sum

def DirectedPolytope.Short (P : DirectedPolytope V C) : Prop :=
  ∀ xs c, P.Operation xs c → xs ≠ [c] → 0 < P.excess xs c

def BarTree.Valid (P : DirectedPolytope V C) : BarTree C → Bool
  | .leaf _ => true
  | .node c ts =>
    decide (P.Operation (ts.map BarTree.output) c ∧ ts.map BarTree.output ≠ [c]) &&
      ts.attach.all (fun t => t.val.Valid P)
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem t.property
  simp_wf
  omega

abbrev Coeff := ZMod 2
abbrev Chain (C : Type) := C →₀ Coeff

noncomputable def boundary (C : Type) : Chain (BarTree C) →ₗ[Coeff] Chain (BarTree C) := by
  classical
  exact Finsupp.lsum Coeff fun t => (LinearMap.id.smulRight
    ((t.contract.map fun s => Finsupp.single s (1 : Coeff)).sum))

def SupportedIn (P : DirectedPolytope V C) (xs : List C) (c : C) (n : ℕ)
    (z : Chain (BarTree C)) : Prop :=
  ∀ t ∈ z.support, t.Valid P = true ∧ t.inputs = xs ∧ t.output = c ∧ t.grade = n

def BarTree.graft : BarTree C → List (BarTree C) → BarTree C
  | .leaf c, rs => rs.headD (.leaf c)
  | .node c ts, rs =>
    let (gs, _) := ts.attach.foldl (fun (gs, rest) t =>
      let k := t.val.inputs.length
      (t.val.graft (rest.take k) :: gs, rest.drop k)) ([], rs)
    .node c gs.reverse
termination_by t _ => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem t.property
  simp_wf
  omega

def DirectedPolytope.Weight (P : DirectedPolytope V C)
    (w : List C → C → ℕ) : Prop :=
  (∀ xs c, P.Operation xs c → (w xs c = 0 ↔ xs = [c])) ∧
  ∀ pre post ys a c, P.Operation (pre ++ a :: post) c → P.Operation ys a →
    w (pre ++ ys ++ post) c = w (pre ++ a :: post) c + w ys a

/-- A diagonal cooperad inclusion inducing an isomorphism on bar homology. -/
def DirectedPolytope.KoszulSelfDual (P : DirectedPolytope V C) : Prop :=
  ∃ (w : List C → C → ℕ) (z : List C → C → Chain (BarTree C)),
    P.Weight w ∧
    (∀ xs c, P.Operation xs c →
      SupportedIn P xs c (w xs c) (z xs c) ∧ boundary C (z xs c) = 0 ∧
      ¬ ∃ y, SupportedIn P xs c (w xs c + 1) y ∧ boundary C y = z xs c) ∧
    (∀ xs c n x, SupportedIn P xs c n x → boundary C x = 0 →
      ∃ (y : Chain (BarTree C)) (a : Coeff), SupportedIn P xs c (n + 1) y ∧
        (a ≠ 0 → n = w xs c ∧ P.Operation xs c) ∧
        x = boundary C y + a • z xs c) ∧
    (∀ c, z [c] c = Finsupp.single (.leaf c) 1) ∧
    ∀ (t : BarTree C) (rs : List (BarTree C)),
      rs.map BarTree.output = t.inputs →
      t.Valid P = true → (∀ r ∈ rs, r.Valid P = true) →
      z (rs.flatMap BarTree.inputs) t.output (t.graft rs) =
        z t.inputs t.output t * (rs.map fun r => z r.inputs r.output r).prod

theorem main : ∀ (V C : Type) [DecidableEq V] [DecidableEq C] [Fintype V] [Fintype C],
    ∀ P : DirectedPolytope V C, P.Geometric → P.Directed → P.Short →
      P.KoszulSelfDual := by sorry

end OMA.S_arxiv_2112_13743
