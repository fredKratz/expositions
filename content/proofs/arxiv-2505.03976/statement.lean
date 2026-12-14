import Mathlib

/-!
# A generalized character related to the local structure of a finite group

Source: https://arxiv.org/abs/2505.03976
Credit: Sudharsan Rajendiran

For a finite group G and a prime p, the generalized character Ψ_{1,p,G} vanishes on all
p-singular elements of G, and its value at each p-regular element y is the number of
p-elements of the centralizer C_G(y). The abstract (arXiv 2505.03976) conjectures that
Ψ_{1,p,G} is always a character (and moreover may be afforded by a projective RG-module).
This file states the first part only: Ψ_{1,p,G} is a genuine character, i.e. it is the
character of some finite-dimensional complex representation of G.

Conventions: an element is p-singular if p divides its order, p-regular otherwise; a
p-element is an element whose order is a power of p (the identity included); the
centralizer of y is the set of x commuting with y.
-/

namespace OMA.S_arxiv_2505_03976

/-- The class function Ψ_{1,p,G}: zero on p-singular elements, and at a p-regular element y
the number of p-elements of G commuting with y. -/
noncomputable def psi (G : Type) [Group G] [Finite G] (p : ℕ) (y : G) : ℂ :=
  if p ∣ orderOf y then 0
  else (Nat.card {x : G // Commute x y ∧ ∃ k : ℕ, orderOf x = p ^ k} : ℂ)

theorem main :
    ∀ (G : Type) [Group G] [Fintype G] (p : ℕ), p.Prime →
      ∃ V : FDRep ℂ G, ∀ y : G, V.character y = psi G p y := by
  sorry

end OMA.S_arxiv_2505_03976
