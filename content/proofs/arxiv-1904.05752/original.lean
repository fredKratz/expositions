/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Marcus Buffett (upstream commit 84a7f289cb74fa44f5a6ad85de1496b11ebcb1fc).
Proof from @marcusbuffett (PR #105705, commit 43996b96146ae08b87536e87be720c47ca535ba4).
Source: https://github.com/lefttosolve2/open-math-agents/blob/43996b96146ae08b87536e87be720c47ca535ba4/proofs/arxiv-1904.05752.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_arxiv_1904_05752

open OMA.S_arxiv_1904_05752

namespace CVectorsProof

private def B : Exchange 9 := !![0, -1, -2, 1, 1, -2, 2, -2, -2;
  1, 0, -1, 2, -2, 2, 2, -1, -1;
  2, 1, 0, -2, -1, -2, -1, 2, 1;
  -1, -2, 2, 0, 1, -1, 2, -1, 2;
  -1, 2, 1, -1, 0, 2, 2, -1, -2;
  2, -2, 2, 1, -2, 0, -1, 2, -2;
  -2, -2, 1, -2, -2, 1, 0, 1, 1;
  2, 1, -2, 1, 1, -2, -1, 0, 1;
  2, 1, -1, -2, 2, 2, -1, -1, 0]

private theorem B_skew : SkewSymmetrizable B := by
  refine ⟨fun _ => 1, by simp, ?_⟩
  intro i j
  simp only [Nat.cast_one, mul_one]
  fin_cases i <;> fin_cases j <;> decide

private theorem fold_congr {n : ℕ} (A D : Exchange n) (u : Finset (Index n))
    (hA : ∀ i ∈ u, ∀ j ∈ u, A i j = D i j) (w : Word n) (j : Index n)
    (hw : ∀ i ∈ w, i ∈ u) (hj : j ∈ u) :
    w.foldr (simpleReflection A) [(j, 1)] = w.foldr (simpleReflection D) [(j, 1)] ∧
    (∀ p ∈ w.foldr (simpleReflection D) [(j, 1)], p.1 ∈ u) := by
  induction w with
  | nil =>
    simp [hj]
  | cons k w ih =>
    have hk : k ∈ u := hw k (by simp)
    obtain ⟨he, hs⟩ := ih (fun i hi => hw i (by simp [hi]))
    rw [List.foldr_cons, List.foldr_cons, he]
    constructor
    · unfold simpleReflection
      congr 4
      apply List.map_congr_left
      intro p hp
      rw [hA p.1 (hs p hp) k hk]
    · intro p hp
      simp only [simpleReflection, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hk
      · exact hs p hp

private def localMatrix (B : Exchange 9) (x y z : Index 9) : Exchange 9 :=
  fun i j => if i = j then 2 else
    if ([x, y, z] : List (Index 9)).idxOf i < ([x, y, z] : List (Index 9)).idxOf j
    then B i j else -B i j

private theorem matrix_agree (B : Exchange 9) (r : Equiv.Perm (Index 9))
    (x y z : Index 9) (hxy : r x < r y) (hyz : r y < r z) :
    ∀ i ∈ ({x, y, z} : Finset (Index 9)), ∀ j ∈ ({x, y, z} : Finset (Index 9)),
      intersectionMatrix B r i j = localMatrix B x y z i j := by
  have hxz := lt_trans hxy hyz
  have hxyn : ¬ r y < r x := not_lt_of_ge hxy.le
  have hyzn : ¬ r z < r y := not_lt_of_ge hyz.le
  have hxzn : ¬ r z < r x := not_lt_of_ge hxz.le
  have exy : x ≠ y := fun e => hxy.ne (congrArg r e)
  have eyz : y ≠ z := fun e => hyz.ne (congrArg r e)
  have exz : x ≠ z := fun e => hxz.ne (congrArg r e)
  intro i hi j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    simp [intersectionMatrix, localMatrix, exy, eyz, exz, Ne.symm exy,
      Ne.symm eyz, Ne.symm exz, hxy, hyz, hxz, hxyn, hyzn, hxzn]

private theorem different_entry (r : Equiv.Perm (Index 9)) (x y z : Index 9)
    (hxy : r x < r y) (hyz : r y < r z) (g h : Word 9) (i j : Index 9)
    (hi : i ∈ ({x,y,z} : Finset (Index 9)))
    (hg : ∀ a ∈ g, a ∈ ({x,y,z} : Finset (Index 9)))
    (hh : ∀ a ∈ h, a ∈ ({x,y,z} : Finset (Index 9)))
    (hne : evalWord (localMatrix B x y z) g i j ≠ evalWord (localMatrix B x y z) h i j) :
    evalWord (intersectionMatrix B r) g ≠ evalWord (intersectionMatrix B r) h := by
  have he := matrix_agree B r x y z hxy hyz
  have hg' := (fold_congr _ _ _ he _ _ hg hi).1
  have hh' := (fold_congr _ _ _ he _ _ hh hi).1
  intro eq
  apply hne
  have eqAt := congrFun (congrFun eq i) j
  unfold evalWord at eqAt ⊢
  rw [hg', hh'] at eqAt
  exact eqAt

private def Cyclic (r : Index 9 → ℕ) (a b c : Index 9) : Prop :=
  (r a < r b ∧ r b < r c) ∨ (r b < r c ∧ r c < r a) ∨ (r c < r a ∧ r a < r b)

private theorem ordering_obstruction (r : Index 9 → ℕ) (hr : Function.Injective r)
    (h0 : ¬ Cyclic r 0 4 2)
    (h1 : ¬ Cyclic r 0 6 2)
    (h2 : ¬ Cyclic r 0 3 8)
    (h3 : ¬ Cyclic r 0 6 5)
    (h4 : ¬ Cyclic r 1 3 2)
    (h5 : ¬ Cyclic r 1 5 2)
    (h6 : ¬ Cyclic r 1 5 7)
    (h7 : ¬ Cyclic r 1 6 7)
    (h8 : ¬ Cyclic r 1 6 8)
    (h9 : ¬ Cyclic r 2 7 3)
    (h10 : ¬ Cyclic r 2 7 4)
    (h11 : ¬ Cyclic r 2 8 4)
    (h12 : ¬ Cyclic r 2 8 5)
    (h13 : ¬ Cyclic r 3 8 5)
    (h14 : ¬ Cyclic r 3 6 7)
    (h15 : ¬ Cyclic r 4 5 7)
    (h16 : ¬ Cyclic r 4 6 7)
    (h17 : ¬ Cyclic r 4 6 8)
    : False := by
  have ne02 : r 0 ≠ r 2 := fun h => (by decide : (0 : Index 9) ≠ 2) (hr h)
  have ne03 : r 0 ≠ r 3 := fun h => (by decide : (0 : Index 9) ≠ 3) (hr h)
  have ne04 : r 0 ≠ r 4 := fun h => (by decide : (0 : Index 9) ≠ 4) (hr h)
  have ne05 : r 0 ≠ r 5 := fun h => (by decide : (0 : Index 9) ≠ 5) (hr h)
  have ne06 : r 0 ≠ r 6 := fun h => (by decide : (0 : Index 9) ≠ 6) (hr h)
  have ne08 : r 0 ≠ r 8 := fun h => (by decide : (0 : Index 9) ≠ 8) (hr h)
  have ne12 : r 1 ≠ r 2 := fun h => (by decide : (1 : Index 9) ≠ 2) (hr h)
  have ne13 : r 1 ≠ r 3 := fun h => (by decide : (1 : Index 9) ≠ 3) (hr h)
  have ne15 : r 1 ≠ r 5 := fun h => (by decide : (1 : Index 9) ≠ 5) (hr h)
  have ne16 : r 1 ≠ r 6 := fun h => (by decide : (1 : Index 9) ≠ 6) (hr h)
  have ne17 : r 1 ≠ r 7 := fun h => (by decide : (1 : Index 9) ≠ 7) (hr h)
  have ne18 : r 1 ≠ r 8 := fun h => (by decide : (1 : Index 9) ≠ 8) (hr h)
  have ne23 : r 2 ≠ r 3 := fun h => (by decide : (2 : Index 9) ≠ 3) (hr h)
  have ne24 : r 2 ≠ r 4 := fun h => (by decide : (2 : Index 9) ≠ 4) (hr h)
  have ne25 : r 2 ≠ r 5 := fun h => (by decide : (2 : Index 9) ≠ 5) (hr h)
  have ne26 : r 2 ≠ r 6 := fun h => (by decide : (2 : Index 9) ≠ 6) (hr h)
  have ne27 : r 2 ≠ r 7 := fun h => (by decide : (2 : Index 9) ≠ 7) (hr h)
  have ne28 : r 2 ≠ r 8 := fun h => (by decide : (2 : Index 9) ≠ 8) (hr h)
  have ne35 : r 3 ≠ r 5 := fun h => (by decide : (3 : Index 9) ≠ 5) (hr h)
  have ne36 : r 3 ≠ r 6 := fun h => (by decide : (3 : Index 9) ≠ 6) (hr h)
  have ne37 : r 3 ≠ r 7 := fun h => (by decide : (3 : Index 9) ≠ 7) (hr h)
  have ne38 : r 3 ≠ r 8 := fun h => (by decide : (3 : Index 9) ≠ 8) (hr h)
  have ne45 : r 4 ≠ r 5 := fun h => (by decide : (4 : Index 9) ≠ 5) (hr h)
  have ne46 : r 4 ≠ r 6 := fun h => (by decide : (4 : Index 9) ≠ 6) (hr h)
  have ne47 : r 4 ≠ r 7 := fun h => (by decide : (4 : Index 9) ≠ 7) (hr h)
  have ne48 : r 4 ≠ r 8 := fun h => (by decide : (4 : Index 9) ≠ 8) (hr h)
  have ne56 : r 5 ≠ r 6 := fun h => (by decide : (5 : Index 9) ≠ 6) (hr h)
  have ne57 : r 5 ≠ r 7 := fun h => (by decide : (5 : Index 9) ≠ 7) (hr h)
  have ne58 : r 5 ≠ r 8 := fun h => (by decide : (5 : Index 9) ≠ 8) (hr h)
  have ne67 : r 6 ≠ r 7 := fun h => (by decide : (6 : Index 9) ≠ 7) (hr h)
  have ne68 : r 6 ≠ r 8 := fun h => (by decide : (6 : Index 9) ≠ 8) (hr h)
  simp only [Cyclic, not_or] at *
  grind (splits := 35)

private theorem contradict_seed : ¬ SeedDeterminesReflections := by
  intro H
  obtain ⟨r, H⟩ := H 9 B B_skew
  let rNat : Index 9 → ℕ := fun i => (r i).val
  have hinj : Function.Injective rNat := Fin.val_injective.comp r.injective
  apply ordering_obstruction rNat hinj
  · have hs : (seed B [0, 4, 0, 2, 4]).C = (seed B [2, 4, 0, 2, 0]).C := by decide +kernel
    have hrefl := H [0, 4, 0, 2, 4] [2, 4, 0, 2, 0] hs 2
    intro hcyc
    rcases hcyc with ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩
    · exact different_entry r 0 4 2 hxy hyz
        (reflectionWord 2 ((seed B [0, 4, 0, 2, 4]).conjugators 2))
        (reflectionWord 2 ((seed B [2, 4, 0, 2, 0]).conjugators 2)) 0 0
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 4 2 0 hxy hyz
        (reflectionWord 2 ((seed B [0, 4, 0, 2, 4]).conjugators 2))
        (reflectionWord 2 ((seed B [2, 4, 0, 2, 0]).conjugators 2)) 4 4
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 2 0 4 hxy hyz
        (reflectionWord 2 ((seed B [0, 4, 0, 2, 4]).conjugators 2))
        (reflectionWord 2 ((seed B [2, 4, 0, 2, 0]).conjugators 2)) 2 2
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
  · have hs : (seed B [6, 0, 6, 0, 2]).C = (seed B [6, 0, 6, 2, 0]).C := by decide +kernel
    have hrefl := H [6, 0, 6, 0, 2] [6, 0, 6, 2, 0] hs 6
    intro hcyc
    rcases hcyc with ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩
    · exact different_entry r 0 6 2 hxy hyz
        (reflectionWord 6 ((seed B [6, 0, 6, 0, 2]).conjugators 6))
        (reflectionWord 6 ((seed B [6, 0, 6, 2, 0]).conjugators 6)) 0 0
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 6 2 0 hxy hyz
        (reflectionWord 6 ((seed B [6, 0, 6, 0, 2]).conjugators 6))
        (reflectionWord 6 ((seed B [6, 0, 6, 2, 0]).conjugators 6)) 6 6
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 2 0 6 hxy hyz
        (reflectionWord 6 ((seed B [6, 0, 6, 0, 2]).conjugators 6))
        (reflectionWord 6 ((seed B [6, 0, 6, 2, 0]).conjugators 6)) 2 2
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
  · have hs : (seed B [0, 8, 0, 3, 8]).C = (seed B [0, 8, 0, 8, 3]).C := by decide +kernel
    have hrefl := H [0, 8, 0, 3, 8] [0, 8, 0, 8, 3] hs 0
    intro hcyc
    rcases hcyc with ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩
    · exact different_entry r 0 3 8 hxy hyz
        (reflectionWord 0 ((seed B [0, 8, 0, 3, 8]).conjugators 0))
        (reflectionWord 0 ((seed B [0, 8, 0, 8, 3]).conjugators 0)) 0 0
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 3 8 0 hxy hyz
        (reflectionWord 0 ((seed B [0, 8, 0, 3, 8]).conjugators 0))
        (reflectionWord 0 ((seed B [0, 8, 0, 8, 3]).conjugators 0)) 3 3
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 8 0 3 hxy hyz
        (reflectionWord 0 ((seed B [0, 8, 0, 3, 8]).conjugators 0))
        (reflectionWord 0 ((seed B [0, 8, 0, 8, 3]).conjugators 0)) 8 8
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
  · have hs : (seed B [6, 0, 6, 0, 5]).C = (seed B [6, 0, 6, 5, 0]).C := by decide +kernel
    have hrefl := H [6, 0, 6, 0, 5] [6, 0, 6, 5, 0] hs 6
    intro hcyc
    rcases hcyc with ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩
    · exact different_entry r 0 6 5 hxy hyz
        (reflectionWord 6 ((seed B [6, 0, 6, 0, 5]).conjugators 6))
        (reflectionWord 6 ((seed B [6, 0, 6, 5, 0]).conjugators 6)) 0 0
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 6 5 0 hxy hyz
        (reflectionWord 6 ((seed B [6, 0, 6, 0, 5]).conjugators 6))
        (reflectionWord 6 ((seed B [6, 0, 6, 5, 0]).conjugators 6)) 6 6
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 5 0 6 hxy hyz
        (reflectionWord 6 ((seed B [6, 0, 6, 0, 5]).conjugators 6))
        (reflectionWord 6 ((seed B [6, 0, 6, 5, 0]).conjugators 6)) 5 5
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
  · have hs : (seed B [1, 2, 1, 3, 1]).C = (seed B [2, 3, 2, 1, 2]).C := by decide +kernel
    have hrefl := H [1, 2, 1, 3, 1] [2, 3, 2, 1, 2] hs 1
    intro hcyc
    rcases hcyc with ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩
    · exact different_entry r 1 3 2 hxy hyz
        (reflectionWord 1 ((seed B [1, 2, 1, 3, 1]).conjugators 1))
        (reflectionWord 1 ((seed B [2, 3, 2, 1, 2]).conjugators 1)) 1 1
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 3 2 1 hxy hyz
        (reflectionWord 1 ((seed B [1, 2, 1, 3, 1]).conjugators 1))
        (reflectionWord 1 ((seed B [2, 3, 2, 1, 2]).conjugators 1)) 3 3
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 2 1 3 hxy hyz
        (reflectionWord 1 ((seed B [1, 2, 1, 3, 1]).conjugators 1))
        (reflectionWord 1 ((seed B [2, 3, 2, 1, 2]).conjugators 1)) 2 2
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
  · have hs : (seed B [1, 2, 1, 5, 1]).C = (seed B [2, 5, 2, 1, 2]).C := by decide +kernel
    have hrefl := H [1, 2, 1, 5, 1] [2, 5, 2, 1, 2] hs 1
    intro hcyc
    rcases hcyc with ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩
    · exact different_entry r 1 5 2 hxy hyz
        (reflectionWord 1 ((seed B [1, 2, 1, 5, 1]).conjugators 1))
        (reflectionWord 1 ((seed B [2, 5, 2, 1, 2]).conjugators 1)) 1 1
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 5 2 1 hxy hyz
        (reflectionWord 1 ((seed B [1, 2, 1, 5, 1]).conjugators 1))
        (reflectionWord 1 ((seed B [2, 5, 2, 1, 2]).conjugators 1)) 5 5
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 2 1 5 hxy hyz
        (reflectionWord 1 ((seed B [1, 2, 1, 5, 1]).conjugators 1))
        (reflectionWord 1 ((seed B [2, 5, 2, 1, 2]).conjugators 1)) 2 2
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
  · have hs : (seed B [1, 7, 1, 5, 1]).C = (seed B [7, 5, 7, 1, 7]).C := by decide +kernel
    have hrefl := H [1, 7, 1, 5, 1] [7, 5, 7, 1, 7] hs 1
    intro hcyc
    rcases hcyc with ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩
    · exact different_entry r 1 5 7 hxy hyz
        (reflectionWord 1 ((seed B [1, 7, 1, 5, 1]).conjugators 1))
        (reflectionWord 1 ((seed B [7, 5, 7, 1, 7]).conjugators 1)) 1 1
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 5 7 1 hxy hyz
        (reflectionWord 1 ((seed B [1, 7, 1, 5, 1]).conjugators 1))
        (reflectionWord 1 ((seed B [7, 5, 7, 1, 7]).conjugators 1)) 5 5
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 7 1 5 hxy hyz
        (reflectionWord 1 ((seed B [1, 7, 1, 5, 1]).conjugators 1))
        (reflectionWord 1 ((seed B [7, 5, 7, 1, 7]).conjugators 1)) 7 7
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
  · have hs : (seed B [1, 7, 1, 6, 7]).C = (seed B [6, 7, 1, 6, 1]).C := by decide +kernel
    have hrefl := H [1, 7, 1, 6, 7] [6, 7, 1, 6, 1] hs 6
    intro hcyc
    rcases hcyc with ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩
    · exact different_entry r 1 6 7 hxy hyz
        (reflectionWord 6 ((seed B [1, 7, 1, 6, 7]).conjugators 6))
        (reflectionWord 6 ((seed B [6, 7, 1, 6, 1]).conjugators 6)) 1 1
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 6 7 1 hxy hyz
        (reflectionWord 6 ((seed B [1, 7, 1, 6, 7]).conjugators 6))
        (reflectionWord 6 ((seed B [6, 7, 1, 6, 1]).conjugators 6)) 6 6
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 7 1 6 hxy hyz
        (reflectionWord 6 ((seed B [1, 7, 1, 6, 7]).conjugators 6))
        (reflectionWord 6 ((seed B [6, 7, 1, 6, 1]).conjugators 6)) 7 7
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
  · have hs : (seed B [1, 8, 1, 6, 8]).C = (seed B [6, 8, 1, 6, 1]).C := by decide +kernel
    have hrefl := H [1, 8, 1, 6, 8] [6, 8, 1, 6, 1] hs 6
    intro hcyc
    rcases hcyc with ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩
    · exact different_entry r 1 6 8 hxy hyz
        (reflectionWord 6 ((seed B [1, 8, 1, 6, 8]).conjugators 6))
        (reflectionWord 6 ((seed B [6, 8, 1, 6, 1]).conjugators 6)) 1 1
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 6 8 1 hxy hyz
        (reflectionWord 6 ((seed B [1, 8, 1, 6, 8]).conjugators 6))
        (reflectionWord 6 ((seed B [6, 8, 1, 6, 1]).conjugators 6)) 6 6
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 8 1 6 hxy hyz
        (reflectionWord 6 ((seed B [1, 8, 1, 6, 8]).conjugators 6))
        (reflectionWord 6 ((seed B [6, 8, 1, 6, 1]).conjugators 6)) 8 8
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
  · have hs : (seed B [7, 2, 7, 2, 3]).C = (seed B [7, 2, 7, 3, 2]).C := by decide +kernel
    have hrefl := H [7, 2, 7, 2, 3] [7, 2, 7, 3, 2] hs 7
    intro hcyc
    rcases hcyc with ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩
    · exact different_entry r 2 7 3 hxy hyz
        (reflectionWord 7 ((seed B [7, 2, 7, 2, 3]).conjugators 7))
        (reflectionWord 7 ((seed B [7, 2, 7, 3, 2]).conjugators 7)) 2 2
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 7 3 2 hxy hyz
        (reflectionWord 7 ((seed B [7, 2, 7, 2, 3]).conjugators 7))
        (reflectionWord 7 ((seed B [7, 2, 7, 3, 2]).conjugators 7)) 7 7
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 3 2 7 hxy hyz
        (reflectionWord 7 ((seed B [7, 2, 7, 2, 3]).conjugators 7))
        (reflectionWord 7 ((seed B [7, 2, 7, 3, 2]).conjugators 7)) 3 3
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
  · have hs : (seed B [2, 7, 4, 2, 7]).C = (seed B [4, 2, 7, 4, 2]).C := by decide +kernel
    have hrefl := H [2, 7, 4, 2, 7] [4, 2, 7, 4, 2] hs 4
    intro hcyc
    rcases hcyc with ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩
    · exact different_entry r 2 7 4 hxy hyz
        (reflectionWord 4 ((seed B [2, 7, 4, 2, 7]).conjugators 4))
        (reflectionWord 4 ((seed B [4, 2, 7, 4, 2]).conjugators 4)) 2 2
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 7 4 2 hxy hyz
        (reflectionWord 4 ((seed B [2, 7, 4, 2, 7]).conjugators 4))
        (reflectionWord 4 ((seed B [4, 2, 7, 4, 2]).conjugators 4)) 7 7
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 4 2 7 hxy hyz
        (reflectionWord 4 ((seed B [2, 7, 4, 2, 7]).conjugators 4))
        (reflectionWord 4 ((seed B [4, 2, 7, 4, 2]).conjugators 4)) 4 4
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
  · have hs : (seed B [2, 4, 8, 2, 4]).C = (seed B [4, 8, 2, 4, 8]).C := by decide +kernel
    have hrefl := H [2, 4, 8, 2, 4] [4, 8, 2, 4, 8] hs 2
    intro hcyc
    rcases hcyc with ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩
    · exact different_entry r 2 8 4 hxy hyz
        (reflectionWord 2 ((seed B [2, 4, 8, 2, 4]).conjugators 2))
        (reflectionWord 2 ((seed B [4, 8, 2, 4, 8]).conjugators 2)) 2 2
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 8 4 2 hxy hyz
        (reflectionWord 2 ((seed B [2, 4, 8, 2, 4]).conjugators 2))
        (reflectionWord 2 ((seed B [4, 8, 2, 4, 8]).conjugators 2)) 8 8
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 4 2 8 hxy hyz
        (reflectionWord 2 ((seed B [2, 4, 8, 2, 4]).conjugators 2))
        (reflectionWord 2 ((seed B [4, 8, 2, 4, 8]).conjugators 2)) 4 4
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
  · have hs : (seed B [2, 5, 2, 5, 8]).C = (seed B [2, 5, 2, 8, 5]).C := by decide +kernel
    have hrefl := H [2, 5, 2, 5, 8] [2, 5, 2, 8, 5] hs 2
    intro hcyc
    rcases hcyc with ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩
    · exact different_entry r 2 8 5 hxy hyz
        (reflectionWord 2 ((seed B [2, 5, 2, 5, 8]).conjugators 2))
        (reflectionWord 2 ((seed B [2, 5, 2, 8, 5]).conjugators 2)) 2 2
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 8 5 2 hxy hyz
        (reflectionWord 2 ((seed B [2, 5, 2, 5, 8]).conjugators 2))
        (reflectionWord 2 ((seed B [2, 5, 2, 8, 5]).conjugators 2)) 8 8
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 5 2 8 hxy hyz
        (reflectionWord 2 ((seed B [2, 5, 2, 5, 8]).conjugators 2))
        (reflectionWord 2 ((seed B [2, 5, 2, 8, 5]).conjugators 2)) 5 5
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
  · have hs : (seed B [3, 5, 3, 8, 3]).C = (seed B [5, 8, 5, 3, 5]).C := by decide +kernel
    have hrefl := H [3, 5, 3, 8, 3] [5, 8, 5, 3, 5] hs 3
    intro hcyc
    rcases hcyc with ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩
    · exact different_entry r 3 8 5 hxy hyz
        (reflectionWord 3 ((seed B [3, 5, 3, 8, 3]).conjugators 3))
        (reflectionWord 3 ((seed B [5, 8, 5, 3, 5]).conjugators 3)) 3 3
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 8 5 3 hxy hyz
        (reflectionWord 3 ((seed B [3, 5, 3, 8, 3]).conjugators 3))
        (reflectionWord 3 ((seed B [5, 8, 5, 3, 5]).conjugators 3)) 8 8
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 5 3 8 hxy hyz
        (reflectionWord 3 ((seed B [3, 5, 3, 8, 3]).conjugators 3))
        (reflectionWord 3 ((seed B [5, 8, 5, 3, 5]).conjugators 3)) 5 5
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
  · have hs : (seed B [3, 7, 3, 6, 7]).C = (seed B [6, 7, 3, 6, 3]).C := by decide +kernel
    have hrefl := H [3, 7, 3, 6, 7] [6, 7, 3, 6, 3] hs 6
    intro hcyc
    rcases hcyc with ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩
    · exact different_entry r 3 6 7 hxy hyz
        (reflectionWord 6 ((seed B [3, 7, 3, 6, 7]).conjugators 6))
        (reflectionWord 6 ((seed B [6, 7, 3, 6, 3]).conjugators 6)) 3 3
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 6 7 3 hxy hyz
        (reflectionWord 6 ((seed B [3, 7, 3, 6, 7]).conjugators 6))
        (reflectionWord 6 ((seed B [6, 7, 3, 6, 3]).conjugators 6)) 6 6
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 7 3 6 hxy hyz
        (reflectionWord 6 ((seed B [3, 7, 3, 6, 7]).conjugators 6))
        (reflectionWord 6 ((seed B [6, 7, 3, 6, 3]).conjugators 6)) 7 7
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
  · have hs : (seed B [4, 7, 4, 5, 4]).C = (seed B [7, 5, 7, 4, 7]).C := by decide +kernel
    have hrefl := H [4, 7, 4, 5, 4] [7, 5, 7, 4, 7] hs 4
    intro hcyc
    rcases hcyc with ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩
    · exact different_entry r 4 5 7 hxy hyz
        (reflectionWord 4 ((seed B [4, 7, 4, 5, 4]).conjugators 4))
        (reflectionWord 4 ((seed B [7, 5, 7, 4, 7]).conjugators 4)) 4 4
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 5 7 4 hxy hyz
        (reflectionWord 4 ((seed B [4, 7, 4, 5, 4]).conjugators 4))
        (reflectionWord 4 ((seed B [7, 5, 7, 4, 7]).conjugators 4)) 5 5
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 7 4 5 hxy hyz
        (reflectionWord 4 ((seed B [4, 7, 4, 5, 4]).conjugators 4))
        (reflectionWord 4 ((seed B [7, 5, 7, 4, 7]).conjugators 4)) 7 7
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
  · have hs : (seed B [4, 7, 4, 6, 7]).C = (seed B [6, 7, 4, 6, 4]).C := by decide +kernel
    have hrefl := H [4, 7, 4, 6, 7] [6, 7, 4, 6, 4] hs 6
    intro hcyc
    rcases hcyc with ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩
    · exact different_entry r 4 6 7 hxy hyz
        (reflectionWord 6 ((seed B [4, 7, 4, 6, 7]).conjugators 6))
        (reflectionWord 6 ((seed B [6, 7, 4, 6, 4]).conjugators 6)) 4 4
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 6 7 4 hxy hyz
        (reflectionWord 6 ((seed B [4, 7, 4, 6, 7]).conjugators 6))
        (reflectionWord 6 ((seed B [6, 7, 4, 6, 4]).conjugators 6)) 6 6
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 7 4 6 hxy hyz
        (reflectionWord 6 ((seed B [4, 7, 4, 6, 7]).conjugators 6))
        (reflectionWord 6 ((seed B [6, 7, 4, 6, 4]).conjugators 6)) 7 7
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
  · have hs : (seed B [6, 4, 6, 4, 8]).C = (seed B [6, 4, 6, 8, 4]).C := by decide +kernel
    have hrefl := H [6, 4, 6, 4, 8] [6, 4, 6, 8, 4] hs 6
    intro hcyc
    rcases hcyc with ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩
    · exact different_entry r 4 6 8 hxy hyz
        (reflectionWord 6 ((seed B [6, 4, 6, 4, 8]).conjugators 6))
        (reflectionWord 6 ((seed B [6, 4, 6, 8, 4]).conjugators 6)) 4 4
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 6 8 4 hxy hyz
        (reflectionWord 6 ((seed B [6, 4, 6, 4, 8]).conjugators 6))
        (reflectionWord 6 ((seed B [6, 4, 6, 8, 4]).conjugators 6)) 6 6
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl
    · exact different_entry r 8 4 6 hxy hyz
        (reflectionWord 6 ((seed B [6, 4, 6, 4, 8]).conjugators 6))
        (reflectionWord 6 ((seed B [6, 4, 6, 8, 4]).conjugators 6)) 8 8
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrefl

end CVectorsProof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1904_05752.main) :=
  fun h => CVectorsProof.contradict_seed h.1
