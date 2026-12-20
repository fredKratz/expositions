-- tools/extract/fixture/Enrich.lean: cases for Enrich.lean (core Lean only, no Mathlib).
import Lean
namespace Fix
def P (_ : Nat) : Prop := True
-- P only in the type: the value is `trivial : True`, accepted by unfolding P.
theorem tonly (n : Nat) : P n := trivial
theorem two_pos' : 0 < 2 := by decide
-- A local lemma only in the value.
theorem vonly : 0 < 2 := two_pos'
-- P in the type and (as And.intro's implicit argument) in the value; tonly only in the value.
theorem both (n : Nat) : P n ∧ True := ⟨tonly n, trivial⟩
private theorem hidden : P 1 := trivial
theorem usesHidden : P 1 := hidden
-- No value: an axiom, and an inductive with its constructors.
axiom ax : P 0
inductive Color | red | blue
-- A match: the value reaches Nat's eliminator only through the generated Fix.sw.match_1.
def sw (n : Nat) : Nat := match n with | 0 => 1 | _ + 1 => 2
-- Shared dependencies: P, tonly and ax are used by several nodes.
theorem shared : P 0 ∧ P 2 := ⟨ax, tonly 2⟩
end Fix
theorem OMA.solution : Fix.P 0 ∧ Fix.P 2 := Fix.shared
