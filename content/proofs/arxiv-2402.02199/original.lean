/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @AkiRA-COM-FP (upstream commit 6c6f56031bc8ecc418e43843c2feaaa99ee590f5).
Proof from @MattGaiser (PR #187177, commit dbe0a2279dbf9676bf627bdeba08ddf4de74bc3d).
Source: https://github.com/MattGaiser/open-math-agents/blob/dbe0a2279dbf9676bf627bdeba08ddf4de74bc3d/proofs/arxiv-2402.02199.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_arxiv_2402_02199
import Mathlib.Algebra.BigOperators.Fin

/-!
A finite counterexample to Grytczuk--Kisielewicz--Przeslawski, Conjecture3:
103pairwise2-neighborly words in dimension16, exceeding the proposed102.
Source: J.Grytczuk, A.P.Kisielewicz, K.Przeslawski, Neighborly boxes and
bipartite coverings; constructions and conjectures, European Journal of
Combinatorics133(2026)104319, DOI10.1016/j.ejc.2025.104319 (refereed),
https://arxiv.org/abs/2402.02199.
The published construction supplies the initial search seed, not this proof.
The new90word code in dimension15 has a13word1-neighborly subset; splitting
it along a fresh coordinate gives this103word certificate. Local-clique and
splitting ideas also appear in @i-kacba's30Nov2026 09:50sitehandoff.
Statement by @AkiRA-COM-FP, PR52335; @kenja-b's statement audit is credited.
All certificate data and Lean proofs below were generated/written here.
No external same-target proof is used. SAT/native code is not a premise:
all pair distances and cardinality facts are checked by the Lean kernel.
-/

namespace OMA.S_arxiv_2402_02199

/-- Infrastructure only: no whole-root witness is asserted. -/
theorem distance_self (d : ℕ) (w : Word d) : distance w w = 0 := by
  simp [distance]
  intro i
  constructor <;> intro ha hb <;> simp [ha] at hb

theorem certificate_injective {d n : ℕ} (rows : Fin n → Word d)
    (h : ∀ i j, i ≠ j → 1 ≤ distance (rows i) (rows j)) :
    Function.Injective rows := by
  intro i j heq
  by_contra hij
  have hh := h i j hij
  rw [heq, distance_self] at hh
  omega

theorem certificate_code {d n : ℕ} (rows : Fin n → Word d)
    (h : ∀ i j, i ≠ j →
      1 ≤ distance (rows i) (rows j) ∧ distance (rows i) (rows j) ≤ 2) :
    n ∈ codeSizes d := by
  classical
  refine ⟨Finset.univ.image rows, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (certificate_injective rows
        (fun i j hij => (h i j hij).1))]
    simp
  · intro u hu v hv huv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact h i j (fun hij => huv (congrArg rows hij))

theorem refute_from_rows {d n : ℕ} (rows : Fin n → Word d)
    (hd : 2 ≤ d)
    (h : ∀ i j, i ≠ j →
      1 ≤ distance (rows i) (rows j) ∧ distance (rows i) (rows j) ≤ 2)
    (hb : proposedMaximum d < n) :
    ¬ (∀ d : ℕ, 2 ≤ d → IsGreatest (codeSizes d) (proposedMaximum d)) := by
  intro hall
  have hn := (hall d hd).2 (certificate_code rows h)
  omega


/-- Efficient ternary decoding and distance. Infrastructure only. -/
def digit (n : ℕ) : Option Bool :=
  match n % 3 with
  | 1 => some false
  | 2 => some true
  | _ => none

def decoded (d n : ℕ) : Word d := fun h => digit (n / 3 ^ h.val)

def opposite (u v : Option Bool) : Prop :=
  (u = some false ∧ v = some true) ∨ (u = some true ∧ v = some false)

instance oppositeDecidable (u v : Option Bool) : Decidable (opposite u v) := by
  unfold opposite
  infer_instance

def fastDist : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | d + 1, m, n =>
    (if opposite (digit m) (digit n) then 1 else 0) + fastDist d (m / 3) (n / 3)

theorem distance_eq_sum {d : ℕ} (u v : Word d) :
    distance u v = ∑ h : Fin d, if opposite (u h) (v h) then 1 else 0 := by
  unfold distance opposite
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

theorem decoded_head (d n : ℕ) : decoded (d + 1) n 0 = digit n := by
  simp [decoded]

theorem decoded_tail (d n : ℕ) (h : Fin d) :
    decoded (d + 1) n h.succ = decoded d (n / 3) h := by
  change digit (n / 3 ^ (h.val + 1)) = digit ((n / 3) / 3 ^ h.val)
  rw [Nat.div_div_eq_div_mul, pow_succ']

theorem distance_decoded (d m n : ℕ) :
    distance (decoded d m) (decoded d n) = fastDist d m n := by
  induction d generalizing m n with
  | zero => simp [distance, fastDist]
  | succ d ih =>
    rw [distance_eq_sum, Fin.sum_univ_succ]
    simp only [decoded_head, decoded_tail]
    rw [← distance_eq_sum, ih]
    rfl



/-- Ternary integers: digit0is joker,1is false,2is true. -/
def counterCodes : Array ℕ := #[1713395, 1066, 3982, 1712632, 945758, 9599317, 10510891, 6205, 7141, 1719470, 11042332, 4018, 4836097, 1514864, 9573073, 1102, 243245, 1716311, 1532360, 4045, 33385, 997760, 6232, 4836070, 1534547, 9569914, 1129, 9572101, 6259363, 1488620, 1476463, 1765397, 4784029, 951833, 1718498, 950861, 948674, 1712659, 9802303, 11278528, 6169, 4789132, 4836034, 5019334, 1486433, 4790104, 236407, 1529444, 1483517, 237170, 9619003, 4786945, 1476436, 944995, 9566998, 289172, 1509761, 1771645, 3011674, 242273, 6495559, 9619039, 5727922, 7204, 9619066, 2480233, 7177, 1512677, 4816348, 33421, 1745714, 33448, 978077, 269489, 240086, 945022, 236434, 27221758, 41570665, 17659541, 32008448, 17662700, 32011607, 17656625, 32005532, 17708627, 32057534, 17688944, 32037851, 18954904, 33303811, 18423463, 32772370, 17714875, 32063782, 17655862, 32004769, 17661728, 32010635, 17655889, 32004796, 22438789, 36787696]
def counterRows (i : Fin 103) : Word 16 := decoded 16 counterCodes[i.val]!

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem counterTable : ∀ i j : Fin 103, i ≠ j →
    1 ≤ fastDist 16 counterCodes[i.val]! counterCodes[j.val]! ∧
    fastDist 16 counterCodes[i.val]! counterCodes[j.val]! ≤ 2 := by
  decide

theorem counterPairwise : ∀ i j : Fin 103, i ≠ j →
    1 ≤ distance (counterRows i) (counterRows j) ∧
    distance (counterRows i) (counterRows j) ≤ 2 := by
  intro i j hij
  simpa only [counterRows, distance_decoded] using counterTable i j hij

theorem proposedMaximum_sixteen_le : proposedMaximum 16 ≤ 102 := by
  have h0 : entry 0 ≤ 2 := Nat.sInf_le (by decide)
  have h1 : entry 1 ≤ 3 := Nat.sInf_le (by decide)
  have h2 : entry 2 ≤ 3 := Nat.sInf_le (by decide)
  have h3 : entry 3 ≤ 4 := Nat.sInf_le (by decide)
  have h4 : entry 4 ≤ 5 := Nat.sInf_le (by decide)
  have h5 : entry 5 ≤ 6 := Nat.sInf_le (by decide)
  have h6 : entry 6 ≤ 6 := Nat.sInf_le (by decide)
  have h7 : entry 7 ≤ 7 := Nat.sInf_le (by decide)
  have h8 : entry 8 ≤ 8 := Nat.sInf_le (by decide)
  have h9 : entry 9 ≤ 9 := Nat.sInf_le (by decide)
  have h10 : entry 10 ≤ 10 := Nat.sInf_le (by decide)
  have h11 : entry 11 ≤ 11 := Nat.sInf_le (by decide)
  have h12 : entry 12 ≤ 12 := Nat.sInf_le (by decide)
  have h13 : entry 13 ≤ 12 := Nat.sInf_le (by decide)
  simp only [proposedMaximum, show 16 - 2 = 14 by decide,
    Finset.sum_range_succ, Finset.sum_range_zero]
  omega

end OMA.S_arxiv_2402_02199

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2402_02199.main) := by
  apply OMA.S_arxiv_2402_02199.refute_from_rows
    OMA.S_arxiv_2402_02199.counterRows (by decide)
    OMA.S_arxiv_2402_02199.counterPairwise
  have h := OMA.S_arxiv_2402_02199.proposedMaximum_sixteen_le
  omega

