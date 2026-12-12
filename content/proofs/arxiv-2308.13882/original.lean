import OMAStatements.S_arxiv_2308_13882
import Mathlib

private def W8 : Fin (2 * 4) → Fin 3 := ![0, 0, 0, 1, 1, 0, 2, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma no_sim : ∀ u : Fin 4 → Fin (2 * 4), StrictMono u →
    ∀ v : Fin 4 → Fin (2 * 4), StrictMono v → (∀ i j, u i ≠ v j) → ∀ c : Fin 4,
      (¬ ∀ i, W8 (u i) = W8 (v (c + i))) ∧ ¬ ∀ i, W8 (u i) = W8 (v (c - i)) := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2308_13882.main) := by
  intro h
  obtain ⟨γ, ⟨c, hc⟩, f, g, hf, hg, hfg, heq⟩ := h 4 (by decide) W8 (by decide)
  have key {u v : Fin 4 → Fin (2 * 4)} (hu : StrictMono u) (hv : StrictMono v)
      (hd : ∀ i j, u i ≠ v j) (he : W8 ∘ u = W8 ∘ v ∘ γ) : False := by
    rcases hc with hc | hc
    · exact (no_sim u hu v hv hd c).1 fun i => by simpa [Function.comp, hc i] using congrFun he i
    · exact (no_sim u hu v hv hd c).2 fun i => by simpa [Function.comp, hc i] using congrFun he i
  exact heq.elim (key hf hg hfg) (key hg hf fun i j => (hfg j i).symm)
