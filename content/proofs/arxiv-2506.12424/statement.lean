import Mathlib

namespace OMA.S_arxiv_2506_12424

/-- Independence numbers of induced subgraphs are bounded by bounding
the size of every independent subset. -/
def IndependenceAtMost {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Set (Fin n)) (k : ℕ) : Prop :=
  ∀ A : Set (Fin n), A ⊆ S → G.IsIndepSet A → A.ncard ≤ k

/-- A tree decomposition of the induced subgraph on `S`, with
independence number at most `k` in every bag. -/
def TreeIndependenceAtMost {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Set (Fin n)) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (bag : Fin m → Set (Fin n)),
    T.IsTree ∧
    (∀ t, bag t ⊆ S ∧ IndependenceAtMost G (bag t) k) ∧
    (∀ v ∈ S, ∃ t, v ∈ bag t) ∧
    (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t) ∧
    ∀ v ∈ S, (T.induce {t | v ∈ bag t}).Preconnected

/-- The index of a cover element records its multiplicity. Each vertex
is covered by a fraction at least `1 - 1/r` of the indexed elements. -/
def FractionallyTreeIndependenceFragile (C : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) :
    Prop :=
  ∃ f : ℕ → ℕ, ∀ r : ℕ, 0 < r → ∀ n (G : SimpleGraph (Fin n)), C n G →
    ∃ (m : ℕ) (cover : Fin m → Set (Fin n)), 0 < m ∧
      (∀ v : Fin n, (r - 1) * m ≤ r * {i : Fin m | v ∈ cover i}.ncard) ∧
      ∀ i, TreeIndependenceAtMost G (cover i) (f r)

def IndependenceDegeneracyAtMost {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∀ S : Set (Fin n), S.Nonempty → ∃ v ∈ S,
    IndependenceAtMost G (S ∩ G.neighborSet v) k

/-- Conjecture 1.4, for a class of finite graphs presented on labeled
vertex sets. The constant in the conclusion is uniform over the class.
Source: https://arxiv.org/html/2506.12424 -/
theorem main :
    ∀ C : ∀ n : ℕ, SimpleGraph (Fin n) → Prop,
      FractionallyTreeIndependenceFragile C →
        ∃ k : ℕ, ∀ n (G : SimpleGraph (Fin n)), C n G →
          IndependenceDegeneracyAtMost G k := by
  sorry

end OMA.S_arxiv_2506_12424
