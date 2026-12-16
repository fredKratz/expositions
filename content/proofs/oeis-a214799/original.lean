import OMAStatements.S_oeis_a214799

/-!
Robert Israel's conjecture for OEIS A214799 was first disproved by xor2k in
PR #45414, using 52 point-line incidences. Here a direct search among smooth
integers gives a smaller witness. We certify all unordered pairs at once:
their gcd image has the same cardinality as their domain.
-/

namespace A214799
open OMA.S_oeis_a214799

private def S : Finset ℕ := {1760, 1800, 2400, 2673, 2772, 2800, 2835, 2970, 3402, 3696, 3780}

private def pairs := (S ×ˢ S).filter (fun e => e.1 < e.2)
private def gcdPair (e : ℕ × ℕ) := e.1.gcd e.2

private theorem good : Good S := by
  have inj : Set.InjOn gcdPair pairs := Finset.card_image_iff.mp (by decide +kernel)
  refine ⟨by decide +kernel, ?_⟩
  intro a ha b hb c hc d hd hab hcd he
  have mem {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (h : x < y) : (x, y) ∈ pairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, h⟩
  exact Prod.mk.inj (inj (mem ha hb hab) (mem hc hd hcd) he)

end A214799

open A214799 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a214799.main) := by
  intro h
  have bound : 15 * 2 ^ (11 - 3) ≤ (3780 : ℕ) :=
    (h 11 (by decide)).2 ⟨S, by decide +kernel, good, by decide +kernel, by decide +kernel⟩
  exact (by decide : ¬ 15 * 2 ^ (11 - 3) ≤ (3780 : ℕ)) bound
