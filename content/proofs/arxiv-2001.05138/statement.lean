import Mathlib

/-!
# Local antimagic colors of a tree with pendant vertices

Source: https://arxiv.org/abs/2001.05138, Conjecture 3.1.

Every finite tree can be rooted and its vertices numbered with each parent
before its children. Edge i joins vertex i+1 to its parent. Thus a permutation
of the edge indices, with one added, gives exactly the required edge labels.
The conjecture does not list which caterpillars, spiders and lobsters are
exceptional. It asserts that every failure belongs to one of these classes.
On a tree, pruning leaves once characterizes caterpillars by a path or empty
remainder, and pruning twice gives the corresponding test for lobsters.
-/

namespace OMA.S_arxiv_2001_05138

abbrev Parent (n : ℕ) := Fin n → Fin (n+1)

def incident {n : ℕ} (p : Parent n) (v : Fin (n+1)) : Finset (Fin n) :=
  Finset.univ.filter fun e => p e = v ∨ e.succ = v

def weight {n : ℕ} (p : Parent n) (f : Equiv.Perm (Fin n)) (v : Fin (n+1)) : ℕ :=
  ∑ e ∈ incident p v, ((f e).val + 1)

def admissible {n : ℕ} (p : Parent n) (f : Equiv.Perm (Fin n)) : Prop :=
  ∀ e, weight p f (p e) ≠ weight p f e.succ

def colors {n : ℕ} (p : Parent n) (f : Equiv.Perm (Fin n)) : Finset ℕ :=
  Finset.univ.image (weight p f)

def leaves {n : ℕ} (p : Parent n) : Finset (Fin (n+1)) :=
  Finset.univ.filter fun v => (incident p v).card = 1

def neighbors {n : ℕ} (p : Parent n) (v : Fin (n+1)) : Finset (Fin (n+1)) :=
  (incident p v).image fun e => if p e = v then e.succ else p e

def prune {n : ℕ} (p : Parent n) (V : Finset (Fin (n+1))) : Finset (Fin (n+1)) :=
  V.filter fun v => ((neighbors p v) ∩ V).card ≥ 2

def exceptionalShape {n : ℕ} (p : Parent n) : Prop :=
  let V := prune p Finset.univ
  let W := prune p V
  (Finset.univ.filter fun v => (incident p v).card ≥ 3).card ≤ 1 ∨
    (∀ v ∈ V, ((neighbors p v) ∩ V).card ≤ 2) ∨
    (∀ v ∈ W, ((neighbors p v) ∩ W).card ≤ 2)

theorem main : ∀ (n : ℕ) (p : Parent n), (∀ e, (p e).val ≤ e.val) →
    1 ≤ (leaves p).card →
    exceptionalShape p ∨
    (∃ f, admissible p f ∧ (colors p f).card = (leaves p).card + 1 ∧
      ∀ g, admissible p g → (leaves p).card + 1 ≤ (colors p g).card) := by sorry

end OMA.S_arxiv_2001_05138
