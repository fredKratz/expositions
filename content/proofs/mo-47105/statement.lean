import Mathlib

/-!
# Nonexpansive multi-valued maps in ℓ²

Source: https://mathoverflow.net/questions/47105
Credit: ＠StanislavHronek94
Problem by TCL (MathOverflow; CC BY-SA 3.0).

The question: *Let C be a nonempty bounded closed convex subset, say the unit ball, of ℓ²(ℕ).
Let T : C → 2^C be a map such that T(x) is nonempty closed for each x, and that
D(Tx, Ty) ≤ ‖x − y‖ for all x, y ∈ C, where D is the Hausdorff metric ... The question is
whether T has a fixed point, i.e. a point x ∈ C such that x ∈ Tx.* This file states the
affirmative answer.

Conventions: ℓ²(ℕ) is Mathlib's real `lp (fun _ : ℕ => ℝ) 2` (complex ℓ²(ℕ), viewed as a real
Hilbert space, is isometrically isomorphic to it, and the hypotheses only use the real affine
structure and the metric). `C` is any nonempty, bounded, closed, convex set (the source's
general setting; the unit ball is only an example). `T` is a function to sets with
`T x` nonempty, closed and contained in `C` for `x ∈ C` (values off `C` are irrelevant). The
source's `D` is the Hausdorff distance; since all the sets involved lie in `C`, taking the
neighbourhoods `N_r` inside `C` does not change it, and it is Mathlib's
`Metric.hausdorffEDist` (finite here, as the sets are bounded). Nonexpansive means
`hausdorffEDist (T x) (T y) ≤ edist x y` for `x, y ∈ C`.
-/

namespace OMA.S_mo_47105

theorem main : ∀ (C : Set (lp (fun _ : ℕ => ℝ) 2)) (T : lp (fun _ : ℕ => ℝ) 2 → Set (lp (fun _ : ℕ => ℝ) 2)),
    C.Nonempty → Bornology.IsBounded C → IsClosed C → Convex ℝ C →
    (∀ x ∈ C, (T x).Nonempty ∧ IsClosed (T x) ∧ T x ⊆ C) →
    (∀ x ∈ C, ∀ y ∈ C, Metric.hausdorffEDist (T x) (T y) ≤ edist x y) →
    ∃ x ∈ C, x ∈ T x := by
  sorry

end OMA.S_mo_47105
