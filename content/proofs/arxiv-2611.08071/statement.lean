import Mathlib

namespace OMA.S_arxiv_2611_08071

abbrev Layers (m N : ℕ) := Fin (N + 1) → Finset (Finset (Fin m))

def Seen {m N : ℕ} (L : Layers m N) (S : Finset (Fin m))
    (i : Fin (N + 1)) : Prop :=
  ∃ F ∈ L i, S ⊆ F

/-- The layers partition an r-uniform family, and the layers meeting
the star of any nonempty set form an interval. -/
def IsOneLayered {m N : ℕ} (r : ℕ) (L : Layers m N) : Prop :=
  (∀ i, (L i).Nonempty) ∧
  (∀ i F, F ∈ L i → F.card = r) ∧
  Pairwise (fun i j => Disjoint (L i) (L j)) ∧
  ∀ S : Finset (Fin m), S.Nonempty →
    ∀ i j k, i ≤ j → j ≤ k → Seen L S i → Seen L S k → Seen L S j

/-- Flagness here means that no member of the uniform family lies in
an (r+1)-clique of its co-occurrence graph. -/
def IsFlagFamily {m N : ℕ} (r : ℕ) (L : Layers m N) : Prop :=
  ∀ i F, F ∈ L i → ∀ C : Finset (Fin m), C.card = r + 1 → F ⊆ C →
    ¬ (∀ x ∈ C, ∀ y ∈ C, x ≠ y →
      ∃ j G, G ∈ L j ∧ x ∈ G ∧ y ∈ G)

/-- Conjecture 7.1. A flag one-layered family has at most m-r+1 layers. -/
theorem main :
    ∀ m r N : ℕ, 1 ≤ r → r ≤ m → ∀ L : Layers m N,
      IsOneLayered r L → IsFlagFamily r L → N + 1 ≤ m - r + 1 := by
  sorry

end OMA.S_arxiv_2611_08071
