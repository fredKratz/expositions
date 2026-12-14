import Mathlib

open Filter

namespace OMA.S_arxiv_2609_30098

abbrev AttachmentChoices (n : ℕ) := (i : Fin (n - 1)) → Fin (i.val + 1)

def ChildOf {n : ℕ} (parents : AttachmentChoices n) (a b : Fin n) : Prop :=
  ∃ i : Fin (n - 1), a.val = i.val + 1 ∧ b.val = (parents i).val

def Adjacent {n : ℕ} (parents : AttachmentChoices n) (a b : Fin n) : Prop :=
  ChildOf parents a b ∨ ChildOf parents b a

def HasCommonSubtree {n : ℕ} (a b : AttachmentChoices n) (size : ℕ) : Prop :=
  ∃ T : SimpleGraph (Fin size), T.Connected ∧ T.IsAcyclic ∧
    ∃ left right : Fin size ↪ Fin n,
      (∀ i j, T.Adj i j ↔ Adjacent a (left i) (left j)) ∧
      (∀ i j, T.Adj i j ↔ Adjacent b (right i) (right j))

noncomputable def probabilityOfLargeSubtree (n : ℕ) (exponent : ℝ) : ℝ := by
  classical
  let favorable := Finset.univ.filter fun choices : AttachmentChoices n × AttachmentChoices n =>
    ∃ size : ℕ, (n : ℝ) ^ exponent ≤ (size : ℝ) ∧ HasCommonSubtree choices.1 choices.2 size
  exact (favorable.card : ℝ) / (Fintype.card (AttachmentChoices n × AttachmentChoices n) : ℝ)

/-- Conjecture 1.1 on near-linear common subtrees of independent uniform attachment trees. -/
theorem main :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧
      Tendsto (fun n : ℕ => probabilityOfLargeSubtree n (1 - ε n)) atTop (nhds 1) := by
  sorry

end OMA.S_arxiv_2609_30098
