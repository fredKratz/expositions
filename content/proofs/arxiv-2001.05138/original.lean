import OMAStatements.S_arxiv_2001_05138

/-!
The tree has fourteen edges, eight leaves, and two adjacent vertices of degree
five. Each of the two incident sums is at least 1+2+3+4+5 = 15. Admissibility
makes these two sums distinct, while the eight pendant labels are distinct and
at most 14. Three arms of length at least three survive two rounds of pruning
at their common center, so the tree is not a lobster. It has two branching
vertices, ruling out a spider as well.
-/
namespace OMA.P_arxiv_2001_05138
open OMA.S_arxiv_2001_05138

def tree : Parent 14 := ![0,0,0,0,0,1,1,1,1,2,10,3,12,6]
def tips : Finset (Fin 14) := {3,4,6,7,8,10,12,13}

theorem treeFacts : (∀ e, (tree e).val ≤ e.val) ∧ (leaves tree).card = 8 ∧
    ¬ exceptionalShape tree ∧ tips.card = 8 ∧
    (∀ e ∈ tips, incident tree e.succ = {e}) ∧
    (∀ v ∈ ({0,1} : Finset (Fin 15)), (incident tree v).card = 5) := by
  unfold exceptionalShape
  decide +kernel

theorem five (S : Finset (Fin 14)) (h : S.card = 5) :
    15 ≤ ∑ e ∈ S, (e.val + 1) := by
  let emb := S.orderEmbOfFin h
  have low (i : Fin 5) : i.val ≤ (emb i).val := by
    induction i using Fin.induction with
    | zero => simp
    | succ j hj =>
      have lt := emb.strictMono (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
      change (emb j.castSucc).val < (emb j.succ).val at lt
      change j.val ≤ (emb j.castSucc).val at hj
      change j.val + 1 ≤ (emb j.succ).val
      omega
  have b := Finset.sum_le_sum (s := Finset.univ)
    (f := fun i : Fin 5 => i.val + 1) (g := fun i => (emb i).val + 1)
    (fun i _ => Nat.add_le_add_right (low i) 1)
  have enum : Finset.univ.image emb = S := by
    ext e
    simp [emb]
  rw [← enum, Finset.sum_image (fun a _ b _ hab => emb.injective hab)]
  exact le_trans (by decide : 15 ≤ ∑ i : Fin 5, (i.val + 1)) b

theorem heavy (f : Equiv.Perm (Fin 14)) (v : Fin 15) (hv : v ∈ ({0,1} : Finset (Fin 15))) :
    15 ≤ weight tree f v := by
  let E := incident tree v
  have c : (E.image f).card = 5 :=
    (Finset.card_image_of_injective _ f.injective).trans (treeFacts.2.2.2.2.2 v hv)
  have b := five (E.image f) c
  rw [Finset.sum_image (fun a _ b _ hab => f.injective hab)] at b
  exact b

theorem colorBound (f : Equiv.Perm (Fin 14)) (ok : admissible tree f) :
    10 ≤ (colors tree f).card := by
  let label (e : Fin 14) := (f e).val + 1
  let L := tips.image label
  have small (z : ℕ) (hz : z ∈ L) : z ≤ 14 := by
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hz
    dsimp [label]
    have := (f e).isLt
    omega
  have size : L.card = 8 := by
    rw [Finset.card_image_of_injective]
    · exact treeFacts.2.2.2.1
    · intro x y he
      exact f.injective (Fin.ext (Nat.add_right_cancel he))
  have contained : L ⊆ colors tree f := by
    intro z hz
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz
    apply Finset.mem_image.mpr
    refine ⟨e.succ, Finset.mem_univ _, ?_⟩
    simp [weight, treeFacts.2.2.2.2.1 e he, label]
  let a := weight tree f 0
  let b := weight tree f 1
  have ab : a ≠ b := ok 0
  have ha := heavy f 0 (by decide)
  have hb := heavy f 1 (by decide)
  change 15 ≤ a at ha
  change 15 ≤ b at hb
  have outa : a ∉ L := fun h => by have := small a h; omega
  have outb : b ∉ L := fun h => by have := small b h; omega
  have count := Finset.card_le_card (show insert a (insert b L) ⊆ colors tree f by
    refine Finset.insert_subset (Finset.mem_image_of_mem _ (Finset.mem_univ 0)) ?_
    exact Finset.insert_subset (Finset.mem_image_of_mem _ (Finset.mem_univ 1)) contained)
  simpa [Finset.card_insert_of_notMem, ab, outa, outb, size] using count

end OMA.P_arxiv_2001_05138

open OMA.P_arxiv_2001_05138 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2001_05138.main) := by
  intro h
  have a := h 14 tree treeFacts.1 (by rw [treeFacts.2.1]; decide)
  obtain ⟨f, hf, hc, _⟩ := a.resolve_left treeFacts.2.2.1
  rw [treeFacts.2.1] at hc
  have := colorBound f hf
  omega
