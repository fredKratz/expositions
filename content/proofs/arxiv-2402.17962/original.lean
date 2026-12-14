import OMAStatements.S_arxiv_2402_17962
import Mathlib

open OMA.S_arxiv_2402_17962 List

def ord : List ℕ := [
  73,13,19,37,25,67,131,70,41,69,133,11,22,35,21,7,137,38,134,14,28,76,74,42,26,140,138,49,
  161,97,44,50,162,98,56,168,104,100,145,81,146,224,82,52,176,164,193,152,88,200,148,208,84,196,194,112]

def spans : Array (ℕ × ℕ) :=
  Array.ofFn fun v : Fin 256 =>
    let idx := ((sets 8 3).filter (contains v.1)).map ord.idxOf
    (idx.foldl min 56, idx.foldl max 0)

def iv (v : ℕ) := spans.getD v (0, 0)
def bags (j v : ℕ) : Bool := decide ((iv v).1 ≤ j ∧ j ≤ (iv v).2)

set_option maxRecDepth 100000 in
theorem facts :
    (sets 8 4).all (fun v => decide ((iv v).1 ≤ (iv v).2 ∧ (iv v).2 < 56)) = true ∧
    (sets 8 3).all (fun f => decide (ord.idxOf f < 56) &&
      (sets 8 4).all (fun v => !(contains v f) || bags (ord.idxOf f) v)) = true ∧
    (range 56).all (fun j => decide (load 8 4 (bags j) ≤ 42)) = true ∧
    load 8 4 (paperBag 8 4 74) = 44 := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2402_17962.main) := by
  intro h
  have val : decomposition 8 4 56 (· - 1) bags := by
    refine ⟨by decide, fun j hj _ => by dsimp; omega, fun v hv => ?_, fun u hu v hv _ f hf hfu hfv => ?_⟩
    · have b := of_decide_eq_true (all_eq_true.mp facts.1 v hv)
      refine ⟨(iv v).1, by omega, by simp [bags, b.1], fun j _ hj hne => ?_⟩
      have hj' := of_decide_eq_true hj
      exact ⟨by omega, decide_eq_true (show (iv v).1 ≤ j - 1 ∧ j - 1 ≤ (iv v).2 by omega)⟩
    · have d := Bool.and_eq_true_iff.mp (all_eq_true.mp facts.2.1 f hf)
      exact ⟨ord.idxOf f, of_decide_eq_true d.1,
        by simpa [hfu] using all_eq_true.mp d.2 u hu,
        by simpa [hfv] using all_eq_true.mp d.2 v hv⟩
  obtain ⟨j, hj, _⟩ := h 8 4 (by decide) (by decide) 74 (by decide +kernel) (by decide)
    56 (· - 1) bags val
  have sm := of_decide_eq_true (all_eq_true.mp facts.2.2.1 j (mem_range.mpr hj))
  have := facts.2.2.2
  omega
