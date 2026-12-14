import Mathlib

/-!
# The Giant spider conjecture

Source: https://arxiv.org/abs/2504.20616, Conjecture 1.7 (both parts).
The sink is `none`. Each branch contains `k` other vertices, indexed
from the leaf towards the sink. The embedding only requires its given arcs.
In the oriented case, doubling the out-degree expresses the paper's
threshold without rounding down an odd product `k * ell`.
-/

namespace OMA.S_arxiv_2504_20616

def outDegree {n : ℕ} (arc : Fin n → Fin n → Bool) (u : Fin n) : ℕ :=
  (Finset.univ.filter fun v => arc u v = true).card

def ContainsSpider {n : ℕ} (arc : Fin n → Fin n → Bool) (k ell : ℕ) : Prop :=
  ∃ embed : Option (Fin ell × Fin k) ↪ Fin n,
    (∀ (i : Fin ell) (j t : Fin k), j.val + 1 = t.val →
      arc (embed (some (i, j))) (embed (some (i, t))) = true) ∧
    ∀ (i : Fin ell) (j : Fin k), j.val + 1 = k →
      arc (embed (some (i, j))) (embed none) = true

theorem main :
    ∀ (n k ell : ℕ) (arc : Fin n → Fin n → Bool),
      0 < n → 2 ≤ k → 1 ≤ ell → (∀ u, arc u u = false) →
      ((∀ u, k * ell ≤ outDegree arc u) → ContainsSpider arc k ell) ∧
      ((∀ u v, arc u v = true → arc v u = false) →
        (∀ u, k * ell ≤ 2 * outDegree arc u) → ContainsSpider arc k ell) := by
  sorry

end OMA.S_arxiv_2504_20616
