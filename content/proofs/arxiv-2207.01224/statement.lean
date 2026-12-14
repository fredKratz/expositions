import Mathlib

/-! Benjamini, Helman Tov and Zhukovskii, arXiv:2207.01224, Sections 1 and 7.
At each synchronous step every vertex independently refreshes to a fair bit
with probability ε, and otherwise copies a uniformly chosen neighbor. -/
namespace OMA.S_arxiv_2207_01224

open Filter
open scoped Topology BigOperators
noncomputable section
open scoped Classical

abbrev Config (n : ℕ) := Fin n → Bool

def row {n} (G : SimpleGraph (Fin n)) (ε : ℝ) (a : Config n) (i : Fin n) (v : Bool) : ℝ :=
  ε/2 + (1-ε) * (∑ j, if G.Adj i j ∧ a j = v then (1:ℝ) else 0) /
    (∑ j, if G.Adj i j then (1:ℝ) else 0)

def kernel {n} (G : SimpleGraph (Fin n)) (ε : ℝ) (a b : Config n) : ℝ :=
  ∏ i, row G ε a i (b i)

/-- Probability of a given observation word conditional on the present configuration. -/
def observe {n} (G : SimpleGraph (Fin n)) (u : Fin n) (ε : ℝ) : List Bool → Config n → ℝ
  | [], _ => 1
  | b::s, a => if a u = b then ∑ c, kernel G ε a c * observe G u ε s c else 0

/-- Probability that the binary test accepts, averaging over independent fair initial bits. -/
def accept {n T} (G : SimpleGraph (Fin n)) (u : Fin n) (ε : ℝ)
    (test : Config T → Bool) : ℝ :=
  ∑ w : Config T, if test w then (∑ a, observe G u ε (List.ofFn w) a) / 2^n else 0

def Star {n} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ c : Fin n, ∀ i j, G.Adj i j ↔ i ≠ j ∧ (i = c ∨ j = c)

/-- A binary test is the indicator of the first decision region of a distinguishing
statistic; the disjoint second region has asymptotically vanishing acceptance. -/
theorem main : ∀ n m : ℕ, 2 ≤ n → 2 ≤ m → ∀ (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    (u : Fin n) (v : Fin m), G.Connected → H.Connected →
    (¬ ∃ e : G ≃g H, e u = v) → ¬ (Star G ∧ Star H) → ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ test : (T : ℕ) → Config T → Bool,
      Tendsto (fun T => accept G u ε (test T)) atTop (𝓝 1) ∧
      Tendsto (fun T => accept H v ε (test T)) atTop (𝓝 0) := by sorry

end
end OMA.S_arxiv_2207_01224
