import Mathlib

namespace OMA.S_arxiv_2310_00580

open Finset
open scoped symmDiff

abbrev Vertex := Option (Finset ℕ)
abbrev Config := Vertex → ℕ

def pile (v : Vertex) (n : ℕ) : Config := fun u => if u = v then n else 0

def cubeVertex (r x : Finset ℕ) : Vertex := some (r ∆ x)

def Edge (D r : Finset ℕ) (u v : Vertex) : Prop :=
  (u = none ∧ v = some r) ∨ (v = none ∧ u = some r) ∨
  ∃ x ⊆ D, ∃ i ∈ D, i ∉ x ∧
    ((u = cubeVertex r x ∧ v = cubeVertex r (insert i x)) ∨
     (v = cubeVertex r x ∧ u = cubeVertex r (insert i x)))

inductive Can (D r : Finset ℕ) : Config → Config → Prop
  | keep {a b : Config} (h : b ≤ a) : Can D r a b
  | move {u v : Vertex} (h : Edge D r u v) : Can D r (pile u 2) (pile v 1)
  | add {a b c d} : Can D r a b → Can D r c d → Can D r (a+c) (b+d)
  | trans {a b c} : Can D r a b → Can D r b c → Can D r a c

def face (D : Finset ℕ) (f : Finset ℕ → Vertex) (c : Finset ℕ → ℕ) : Config :=
  ∑ x ∈ D.powerset, pile (f x) (c x)

def weight (D : Finset ℕ) (c : Finset ℕ → ℕ) : ℚ :=
  ∑ x ∈ D.powerset, (c x : ℚ) / (x.card + 1)

theorem main : ∀ n : ℕ, 3 ≤ n → ∀ r ⊆ range (n-1),
    ∀ (c : Finset ℕ → ℕ) (m : ℕ),
    ¬ Can (range (n-1)) r
      (face (range (n-1)) (cubeVertex r) c + pile none m) (pile none 1) →
    weight (range (n-1)) c ≤ weight (range (n-1)) (fun _ => 1) := by
  sorry

end OMA.S_arxiv_2310_00580
