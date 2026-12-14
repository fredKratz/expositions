import Mathlib

/-!
# Does the multiset functor on sets admit a comonad structure?

Source: Ben Sprott, MathOverflow 460930, https://mathoverflow.net/questions/460930
(CC BY-SA 4.0). The explicit conjecture concerns the finite-multiset functor on
Set, including the empty multiset. The author's discussion of factorization
motivates this conjecture; no particular candidate comultiplication is imposed.
We ask for a comonad whose underlying endofunctor is this functor (up to natural
isomorphism), so that the answer is independent of its chosen representation.
-/

namespace OMA.S_mo_460930

open CategoryTheory

theorem main : ∃ G : Comonad (Type), Nonempty (G.toFunctor ≅ ofTypeFunctor Multiset) := by
  sorry

end OMA.S_mo_460930
