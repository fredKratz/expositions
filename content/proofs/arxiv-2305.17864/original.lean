import OMAStatements.S_arxiv_2305_17864
import Mathlib.Data.Nat.Choose.Basic

/-!
The fourth-order Laguerre threshold for broken 2-diamonds is listed as
106, but the inequality fails at 109. The quartic invariant for broken
1-diamonds is negative already at the first claimed shift, 14.
-/

open OMA.S_arxiv_2305_17864

set_option maxHeartbeats 1000000 in
theorem fourthOrderCounterexample :
    twiceLaguerre 2 4 109 = -27611267240214101330 := by
  decide +kernel

theorem quarticCounterexample :
    quarticInvariant 1 14 = -6141492076867308 := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_17864.main := by
  open OMA.S_arxiv_2305_17864 in
  constructor
  · intro h
    have h := h 2 4 109 (Or.inr rfl) (by decide) (by decide) (by decide)
    rw [fourthOrderCounterexample] at h
    omega
  · intro h
    have h := h 1 14 (Or.inl rfl) (by decide)
    rw [quarticCounterexample] at h
    omega

