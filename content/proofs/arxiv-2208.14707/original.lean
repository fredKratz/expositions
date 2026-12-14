import OMAStatements.S_arxiv_2208_14707
import Mathlib

/-!
Counterexample: `G = K₄`, `H = K₂`, `k = 1` (the shortest odd cycle of `K₄` is a triangle).
Then `G[H] = K₈`, every local antimagic labeling of `K₈` has 8 distinct vertex sums, and `K₈` has
one (table below), so `χ_la(G[H]) = 8 = χ(G)χ(H)`, while `2χ(H) + ⌈χ(H)/1⌉ = 6 ≠ 8`.
-/

namespace Arxiv220814707

open SimpleGraph Finset OMA.S_arxiv_2208_14707

abbrev P := Fin 4 × Fin 2

def idx (p : P) : ℕ := 2 * p.1.val + p.2.val

def tbl : List (List ℕ) :=
  [[0, 3, 2, 12, 26, 20, 10, 19], [3, 0, 5, 16, 11, 23, 6, 4], [2, 5, 0, 9, 25, 15, 8, 17],
   [12, 16, 9, 0, 24, 14, 7, 22], [26, 11, 25, 24, 0, 13, 27, 18], [20, 23, 15, 14, 13, 0, 21, 28],
   [10, 6, 8, 7, 27, 21, 0, 1], [19, 4, 17, 22, 18, 28, 1, 0]]

def T (p q : P) : ℕ := (tbl.getD (idx p) []).getD (idx q) 0

lemma T_symm : ∀ p q : P, T p q = T q p := by decide

def f₀ : Sym2 P → ℕ := Sym2.lift ⟨T, T_symm⟩

abbrev Γ : SimpleGraph P := lex (⊤ : SimpleGraph (Fin 4)) (⊤ : SimpleGraph (Fin 2))

lemma adj_iff : ∀ p q : P, Γ.Adj p q ↔ p ≠ q := by decide

lemma T_inj : ∀ a b c d : P, a ≠ b → c ≠ d → T a b = T c d → s(a, b) = s(c, d) := by decide

lemma T_range : ∀ a b : P, a ≠ b → 1 ≤ T a b ∧ T a b ≤ 28 := by decide

lemma card_edges : Γ.edgeFinset.card = 28 := by decide

lemma sums_ne : ∀ u v : P, Γ.Adj u v → vertexSum Γ f₀ u ≠ vertexSum Γ f₀ v := by decide

lemma f₀_good : IsLocalAntimagic Γ f₀ := by
  refine ⟨?_, ?_, sums_ne⟩
  · intro e₁ h₁ e₂ h₂ he
    induction e₁ using Sym2.ind with | h a b => ?_
    induction e₂ using Sym2.ind with | h c d => ?_
    rw [mem_edgeSet, adj_iff] at h₁ h₂
    exact T_inj a b c d h₁ h₂ he
  · intro e he
    induction e using Sym2.ind with | h a b => ?_
    rw [mem_edgeSet, adj_iff] at he
    rw [card_edges]
    exact T_range a b he

lemma colors_eq (f : Sym2 P → ℕ) (hf : IsLocalAntimagic Γ f) : colors Γ f = 8 := by
  unfold colors
  rw [card_image_of_injective]
  · rfl
  · intro u v huv
    by_contra hne
    exact hf.2.2 u v ((adj_iff u v).2 hne) huv

lemma chiLa_eq : chiLa Γ = 8 := by
  have hmem : 8 ∈ {c | ∃ f, IsLocalAntimagic Γ f ∧ colors Γ f = c} :=
    ⟨f₀, f₀_good, colors_eq f₀ f₀_good⟩
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨8, hmem⟩ ?_)
  rintro c ⟨f, hf, rfl⟩
  exact (colors_eq f hf).ge

lemma chi_top (n : ℕ) : chi (⊤ : SimpleGraph (Fin n)) = n := by
  simp [chi, chromaticNumber_top]

lemma tri : ShortestOddCycle (⊤ : SimpleGraph (Fin 4)) 3 := by
  refine ⟨⟨0, Walk.cons (show (⊤ : SimpleGraph (Fin 4)).Adj 0 1 by decide)
      (Walk.cons (show (⊤ : SimpleGraph (Fin 4)).Adj 1 2 by decide)
        (Walk.cons (show (⊤ : SimpleGraph (Fin 4)).Adj 2 0 by decide) Walk.nil)), ?_, rfl⟩, ?_⟩
  · rw [Walk.cons_isCycle_iff]
    refine ⟨?_, by decide⟩
    rw [Walk.isPath_def]
    decide
  · intro v p hp _
    exact hp.three_le_length

end Arxiv220814707

open Arxiv220814707 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2208_14707.main) := by
  intro h
  have key := h (Fin 4) (Fin 2) ⊤ ⊤ 1 le_rfl SimpleGraph.connected_top
    ⟨s(0, 1), by decide⟩ tri ⟨f₀, f₀_good⟩
  rw [chiLa_eq, chi_top, chi_top] at key
  exact absurd (key.1 rfl) (by decide)
