/-
SPDX-License-Identifier: Apache-2.0
Formal statement by ishaanzee (upstream commit badc94f4bf405f731749a1999b9337555ff8cc78).
Proof from @bufoproover (PR #198341, commit 21d149fdf350e51c0fbdea25abb9bc3c73dba3bc).
Source: https://github.com/lefttosolve2/open-math-agents/blob/21d149fdf350e51c0fbdea25abb9bc3c73dba3bc/proofs/opg-a-generalization-of-vizings-theorem.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_opg_a_generalization_of_vizings_theorem

namespace OMA.Grid
open Finset
section
variable {X : Type*} [DecidableEq X]

def prune (pick : Finset X → X) (drop : X → Finset X → Finset X)
    (M : ℕ) (F : Finset X) : ℕ → Finset X → Finset X
  | 0, A => A
  | t+1, A => if A.card ≤ M then A else
      prune pick drop M F t (if pick A ∈ F then drop (pick A) A else A.erase (pick A))

theorem prune_congr (pick : Finset X → X) (drop : X → Finset X → Finset X)
    (M : ℕ) (F G : Finset X)
    (hd : ∀ x A, drop x A ⊆ A)
    (hp : ∀ A, M < A.card → pick A ∈ A) (t : ℕ) (A : Finset X)
    (hf : ∀ x ∈ A, x ∈ F ↔ x ∈ G) :
    prune pick drop M F t A = prune pick drop M G t A := by
  induction t generalizing A with
  | zero => rfl
  | succ t ih =>
    by_cases hm : A.card ≤ M
    · simp [prune, hm]
    · have hx := hf (pick A) (hp A (by omega))
      by_cases h : pick A ∈ F
      · simpa only [prune, if_neg hm, if_pos h, if_pos (hx.mp h)] using
          (ih _ fun x hx' => hf x (hd _ _ hx'))
      · simpa only [prune, if_neg hm, if_neg h, if_neg (mt hx.mpr h)] using
          (ih _ fun x hx' => hf x (erase_subset _ _ hx'))

theorem prune_spec (pick : Finset X → X) (drop : X → Finset X → Finset X)
    (M b : ℕ) (cost : ℕ → ℕ) (hcost : Monotone cost)
    (hd : ∀ x A, drop x A ⊆ A)
    (hp : ∀ A, M < A.card → pick A ∈ A ∧ pick A ∉ drop (pick A) A ∧
      cost (drop (pick A) A).card + b ≤ cost A.card)
    (rel : X → X → Prop)
    (hr : ∀ x A, ∀ y ∈ A, ¬ rel x y → y ∈ drop x A)
    (S A : Finset X) (hs : S ⊆ A)
    (hi : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ rel x y)
    (t : ℕ) (ht : A.card ≤ t) :
    ∃ F ⊆ S, F.card * b ≤ cost A.card ∧ (prune pick drop M F t A).card ≤ M ∧
      S ⊆ F ∪ prune pick drop M F t A := by
  induction t generalizing A S with
  | zero =>
    have hA : A = ∅ := card_eq_zero.mp (by omega)
    subst A
    exact ⟨∅, empty_subset _, by simp, by simp [prune], by simpa [prune] using hs⟩
  | succ t ih =>
    by_cases hm : A.card ≤ M
    · exact ⟨∅, empty_subset _, by simp, by simp [prune, hm], by simpa [prune, hm] using hs⟩
    let x := pick A
    obtain ⟨hx, hxd, hdb⟩ := hp A (by omega)
    change x ∈ A at hx
    change x ∉ drop x A at hxd
    change cost (drop x A).card + b ≤ cost A.card at hdb
    by_cases hxs : x ∈ S
    · let B := drop x A
      have hsb : S.erase x ⊆ B := fun z hz =>
        hr x A z (hs (mem_erase.mp hz).2) (hi x hxs z (mem_erase.mp hz).2 (mem_erase.mp hz).1.symm)
      have hsub : B ⊆ A.erase x := fun z hz =>
        mem_erase.mpr ⟨fun eq => by subst z; exact hxd hz, hd _ _ hz⟩
      have hBt : B.card ≤ t := by
        have hcard := card_le_card hsub
        rw [card_erase_of_mem hx] at hcard
        omega
      obtain ⟨F, hF, hfb, hfm, hcov⟩ := ih (S.erase x) B hsb
        (fun y hy z hz => hi y (mem_erase.mp hy).2 z (mem_erase.mp hz).2) hBt
      have hpr : prune pick drop M (insert x F) t B = prune pick drop M F t B :=
        prune_congr pick drop M _ _ hd (fun D hD => (hp D hD).1) t B fun y hy => by
          have hne : y ≠ x := fun eq => by subst y; exact hxd hy
          simp [hne]
      have hxF : x ∉ F := fun hh => (mem_erase.mp (hF hh)).1 rfl
      have hstep : prune pick drop M (insert x F) (t+1) A = prune pick drop M F t B := by
        rw [prune, if_neg hm]
        change prune pick drop M (insert x F) t (if x ∈ insert x F then B else A.erase x) = _
        rw [if_pos (mem_insert_self _ _), hpr]
      rw [← hstep] at hfm
      refine ⟨insert x F, insert_subset hxs (hF.trans (erase_subset _ _)), ?_, hfm, ?_⟩
      · rw [card_insert_of_notMem hxF, Nat.add_mul, Nat.one_mul]
        change F.card*b ≤ cost (drop x A).card at hfb
        omega
      · rw [hstep]
        intro z hz
        by_cases e : z = x
        · simp [e]
        · rcases mem_union.mp (hcov (mem_erase.mpr ⟨e, hz⟩)) with hh | hh
          · exact mem_union_left _ (mem_insert_of_mem hh)
          · exact mem_union_right _ hh
    · have hsub : S ⊆ A.erase x := fun z hz => mem_erase.mpr ⟨fun e => hxs (e ▸ hz), hs hz⟩
      obtain ⟨F, hF, hfb, hfm, hcov⟩ := ih S (A.erase x) hsub hi (by rw [card_erase_of_mem hx]; omega)
      have hnap : x ∉ F := fun h => hxs (hF h)
      have heq : prune pick drop M F (t+1) A = prune pick drop M F t (A.erase x) := by
        rw [prune, if_neg hm]
        change prune pick drop M F t (if x ∈ F then drop x A else A.erase x) = _
        rw [if_neg hnap]
      rw [← heq] at hfm hcov
      exact ⟨F, hF, hfb.trans (hcost (card_le_card (erase_subset _ _))), hfm, hcov⟩

theorem coin_sum (U C : Finset X) (z : ℝ) :
    ∑ E ∈ U.powerset, z ^ (E ∩ C).card = (1+z) ^ (U ∩ C).card * 2 ^ (U \ C).card := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_powerset_insert ha]
    have heq : (∑ E ∈ s.powerset, z ^ (insert a E ∩ C).card) =
        ∑ E ∈ s.powerset, z ^ (E ∩ C).card * (if a ∈ C then z else 1) := by
      apply sum_congr rfl
      intro E hE
      have hE' := mem_powerset.mp hE
      by_cases hc : a ∈ C
      · have hna : a ∉ E ∩ C := fun hm => ha (hE' (mem_inter.mp hm).1)
        rw [insert_inter_of_mem hc, card_insert_of_notMem hna, if_pos hc, pow_succ]
      · simp [insert_inter_of_notMem hc, hc]
    rw [heq, ← sum_mul, ih]
    by_cases hc : a ∈ C
    · rw [if_pos hc, insert_inter_of_mem hc,
        card_insert_of_notMem (fun hm => ha ((mem_inter.mp hm).1)),
        insert_sdiff_of_mem s hc, pow_succ]
      ring
    · rw [if_neg hc, insert_inter_of_notMem hc, insert_sdiff_of_notMem s hc,
        card_insert_of_notMem (fun hm => ha ((mem_sdiff.mp hm).1)), pow_succ]
      ring

theorem tail_count (U C : Finset X) (hC : C ⊆ U) (z : ℝ) (hz : 1 ≤ z) (a : ℕ) :
    ((U.powerset.filter (fun E => a ≤ (E ∩ C).card)).card : ℝ) ≤
      (2:ℝ)^U.card * (((1+z)/2)^C.card / z^a) := by
  have hzp : 0 < z := by linarith
  have hp : 0 < z^a := pow_pos hzp _
  have hs := calc
    ((U.powerset.filter (fun E => a ≤ (E ∩ C).card)).card : ℝ)*z^a
      = ∑ E ∈ U.powerset.filter (fun E => a ≤ (E ∩ C).card), z^a := by simp
    _ ≤ ∑ E ∈ U.powerset.filter (fun E => a ≤ (E ∩ C).card), z^(E ∩ C).card :=
      sum_le_sum fun E he => pow_le_pow_right₀ hz (mem_filter.mp he).2
    _ ≤ ∑ E ∈ U.powerset, z^(E ∩ C).card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  rw [coin_sum, inter_eq_right.mpr hC, card_sdiff_of_subset hC] at hs
  rw [← mul_div_assoc, le_div_iff₀ hp]
  calc
    _ ≤ (1+z)^C.card * (2:ℝ)^(U.card-C.card) := hs
    _ = _ := by
      have he : (2:ℝ)^U.card = 2^(U.card-C.card)*2^C.card := by
        rw [← pow_add, Nat.sub_add_cancel (card_le_card hC)]
      rw [div_pow, he]
      field_simp

omit [DecidableEq X] in
theorem small_count (U : Finset X) (w a : ℕ) :
    ((U.powerset.filter (fun F => a*F.card ≤ w)).card : ℝ) ≤
      (2:ℝ)^w * (1+(1/2:ℝ)^a)^U.card := by
  let z : ℝ := (1/2)^a
  have hs := calc
    ((U.powerset.filter (fun F => a*F.card ≤ w)).card : ℝ)*(1/2:ℝ)^w
      = ∑ F ∈ U.powerset.filter (fun F => a*F.card ≤ w), (1/2:ℝ)^w := by simp
    _ ≤ ∑ F ∈ U.powerset.filter (fun F => a*F.card ≤ w), z^F.card := by
      apply sum_le_sum
      intro F hF
      dsimp [z]
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.mp hF).2
    _ ≤ ∑ F ∈ U.powerset, z^F.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by dsimp [z]; positivity
  have hg : ∑ F ∈ U.powerset, z^F.card = (1+z)^U.card := by
    simpa [add_comm] using (sum_pow_mul_eq_add_pow z 1 U)
  rw [hg] at hs
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hs
  simpa [z, mul_comm] using hs

theorem union_count {Y : Type*} (I : Finset Y) (B : Y → Finset X) (b : ℝ)
    (h : ∀ y ∈ I, ((B y).card : ℝ) ≤ b) : ((I.biUnion B).card : ℝ) ≤ I.card * b := by
  have ha : ((I.biUnion B).card : ℝ) ≤ ∑ y ∈ I, ((B y).card : ℝ) := by
    exact_mod_cast card_biUnion_le (s := I) (t := B)
  exact ha.trans (by simpa using sum_le_sum (s := I) h)

theorem pair_avoid (A : Finset X) (B : Finset (Finset X)) (hb : (B.card : ℝ) < A.powerset.card / 2) :
    ∃ E ⊆ A, E ∉ B ∧ A.card ≤ 2*E.card := by
  let evil := B ∪ B.image (fun E => A \ E)
  have hc : evil.card ≤ B.card + B.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have hc' : evil.card < A.powerset.card := by
    have ha : (evil.card : ℝ) ≤ (B.card : ℝ) + B.card := by exact_mod_cast hc
    exact_mod_cast (show (evil.card : ℝ) < A.powerset.card by linarith)
  obtain ⟨E, hE, hEb⟩ := exists_mem_notMem_of_card_lt_card hc'
  have hEA : E ⊆ A := mem_powerset.mp hE
  have h1 : E ∉ B := fun he => hEb (mem_union_left _ he)
  have h2 : A \ E ∉ B := fun he => hEb (mem_union_right _ (mem_image.mpr ⟨_, he, Finset.sdiff_sdiff_eq_self hEA⟩))
  by_cases he : A.card ≤ 2*E.card
  · exact ⟨E,hEA,h1,he⟩
  · refine ⟨A \ E, sdiff_subset, h2, ?_⟩
    rw [card_sdiff_of_subset hEA]
    omega

set_option maxHeartbeats 4000000 in
theorem select_half {Y : Type*} (U : Finset X) (v w : ℕ) (hw : 0 < w)
    (I : Finset Y) (C : Finset X → Finset X) (G : Y → Finset X)
    (hc : ∀ F, C F ⊆ U ∧ (C F).card ≤ 1056*w)
    (hg : ∀ i ∈ I, G i ⊆ U ∧ (G i).card ≤ 8*v)
    (hI : I.card ≤ 2^(v-3)) (hv : 3 ≤ v)
    (hsmall : (1+(1/2:ℝ)^384)^U.card ≤ 2^w) :
    ∃ E ⊆ U, U.card ≤ 2*E.card ∧
      (∀ i ∈ I, (E ∩ G i).card < 6*v) ∧
      ∀ F ⊆ U, 384*F.card ≤ w → (E ∩ C F).card < 576*w := by
  let Fs := U.powerset.filter (fun F => 384*F.card ≤ w)
  let badC := fun F => U.powerset.filter (fun E => 576*w ≤ (E ∩ C F).card)
  let badG := fun i => U.powerset.filter (fun E => 6*v ≤ (E ∩ G i).card)
  let BC := Fs.biUnion badC
  let BG := I.biUnion badG
  let N : ℝ := 2^U.card
  have hN : 0 < N := by dsimp [N]; positivity
  have hc' (F : Finset X) : ((badC F).card : ℝ) ≤ N * (9/10:ℝ)^(32*w) := by
    apply (tail_count U (C F) (hc F).1 (5/4) (by norm_num) (576*w)).trans
    change N * (((1+5/4)/2)^((C F).card)/(5/4)^ (576*w)) ≤ _
    apply mul_le_mul_of_nonneg_left _ hN.le
    have hh : ((1+5/4)/2:ℝ)^((C F).card) ≤ (9/8:ℝ)^(1056*w) := by
      rw [show ((1+5/4)/2:ℝ) = 9/8 by norm_num]
      exact pow_le_pow_right₀ (by norm_num) (hc F).2
    apply (div_le_div_of_nonneg_right hh (by positivity)).trans
    rw [show 1056*w = 33*(32*w) by omega, show 576*w = 18*(32*w) by omega,
      pow_mul (9/8:ℝ), pow_mul (5/4:ℝ), ← div_pow]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have hf : (Fs.card : ℝ) ≤ 4^w := by
    refine (small_count U w 384).trans ?_
    calc
      _ ≤ (2:ℝ)^w * 2^w := mul_le_mul_of_nonneg_left hsmall (pow_nonneg (by norm_num) _)
      _ = _ := by rw [← mul_pow]; norm_num
  have hBC : (BC.card : ℝ) ≤ N / 4 := by
    have ht : (BC.card : ℝ) ≤ Fs.card * (N * (9/10:ℝ)^(32*w)) :=
      union_count Fs badC _ (fun F _ => hc' F)
    apply ht.trans
    apply (mul_le_mul_of_nonneg_right hf (mul_nonneg hN.le (pow_nonneg (by norm_num) _))).trans
    have hq : (4:ℝ)^w*(9/10:ℝ)^(32*w) ≤ 1/4 := by
      rw [pow_mul (9/10:ℝ) 32 w, ← mul_pow]
      have ha : ((4:ℝ)*(9/10)^32)^w ≤ (1/4:ℝ)^w :=
        pow_le_pow_left₀ (by positivity) (by norm_num) _
      exact ha.trans (by
        simpa using pow_le_pow_of_le_one (a := (1/4:ℝ)) (by norm_num) (by norm_num) (by omega : 1 ≤ w))
    calc
      _ = N * ((4:ℝ)^w*(9/10:ℝ)^(32*w)) := by ring
      _ ≤ _ := by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hq hN.le
  have hg' (i : Y) (hi : i ∈ I) : ((badG i).card : ℝ) ≤ N * (1/2:ℝ)^v := by
    apply (tail_count U _ (hg i hi).1 2 (by norm_num) _).trans
    change N * (((1+2)/2)^((G i).card)/2^(6*v)) ≤ _
    apply mul_le_mul_of_nonneg_left _ hN.le
    have hh : ((1+2)/2:ℝ)^((G i).card) ≤ (3/2:ℝ)^(8*v) := by
      rw [show ((1+2)/2:ℝ) = 3/2 by norm_num]
      exact pow_le_pow_right₀ (by norm_num) (hg i hi).2
    apply (div_le_div_of_nonneg_right hh (by positivity)).trans
    rw [pow_mul (3/2:ℝ), pow_mul (2:ℝ), ← div_pow]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have hBG : (BG.card : ℝ) ≤ N / 8 := by
    have ht : (BG.card : ℝ) ≤ I.card * (N * (1/2:ℝ)^v) := union_count I badG _ hg'
    have hi : (I.card : ℝ) ≤ (2:ℝ)^(v-3) := by exact_mod_cast hI
    apply ht.trans
    apply (mul_le_mul_of_nonneg_right hi (mul_nonneg hN.le (pow_nonneg (by norm_num) _))).trans
    have he : (2:ℝ)^(v-3)*(1/2:ℝ)^v = 1/8 := by
      have he' : (1/2:ℝ)^v = (1/2:ℝ)^(v-3)*(1/2:ℝ)^3 := by
        rw [← pow_add, Nat.sub_add_cancel hv]
      rw [he', ← mul_assoc, ← mul_pow]
      norm_num
    apply le_of_eq
    calc
      _ = N * ((2:ℝ)^(v-3)*(1/2:ℝ)^v) := by ring
      _ = N / 8 := by rw [he]; ring
  have hb' : ((BC ∪ BG).card : ℝ) ≤ (BC.card : ℝ) + BG.card := by
    exact_mod_cast card_union_le BC BG
  obtain ⟨E,hE,hbad,hsize⟩ := pair_avoid U (BC ∪ BG) (by
    have he : (U.powerset.card : ℝ) = N := by simp [N]
    rw [he]
    linarith)
  refine ⟨E,hE,hsize,?_,?_⟩
  · intro i hi
    by_contra! h
    exact hbad (mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_powerset.mpr hE,h⟩⟩))
  · intro F hF hh
    by_contra! h
    exact hbad (mem_union_left _ (mem_biUnion.mpr
      ⟨F,mem_filter.mpr ⟨mem_powerset.mpr hF,hh⟩,mem_filter.mpr ⟨mem_powerset.mpr hE,h⟩⟩))
end

abbrev W (D n : ℕ) := Fin (D+1) → Fin n
abbrev L (D n : ℕ) := Fin D → Fin n

def proj {D n : ℕ} (i : Fin (D+1)) (x : W D n) : L D n := fun j => x (i.succAbove j)

theorem off {D n : ℕ} {i : Fin (D+1)} {x y : W D n} (h : proj i x = proj i y)
    {j : Fin (D+1)} (hj : j ≠ i) : x j = y j := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
  exact congrFun h k

def rel {D n : ℕ} (x y : W D n) := ∃ i, proj i x = proj i y

instance {D n : ℕ} : DecidableRel (@rel D n) := by
  intro x y
  unfold rel
  infer_instance

def line {D n : ℕ} (A : Finset (W D n)) (i : Fin (D+1)) (l : L D n) : Finset (W D n) :=
  A.filter (fun x => proj i x = l)

theorem line_card {D n : ℕ} (A : Finset (W D n)) (i : Fin (D+1)) (l : L D n) :
    (line A i l).card ≤ n := by
  have h : (line A i l).card ≤ (univ : Finset (Fin n)).card := by
    apply card_le_card_of_injOn (fun x : W D n => x i) (fun _ _ => mem_univ _)
    intro x hx y hy he
    have heq : proj i x = proj i y := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    funext j
    by_cases h : j = i
    · simpa [h] using he
    · exact off heq h
  simpa using h

theorem square_fiber {D n : ℕ} (A : Finset (W D n)) (i : Fin (D+1)) :
    A.card ^ 2 ≤ n^D * ∑ x ∈ A, (line A i (proj i x)).card := by
  let c := fun l : L D n => (line A i l).card
  have h1 : ∑ l, c l = A.card := by
    simpa [c, line] using
      (sum_fiberwise_of_maps_to (s := A) (t := univ) (g := proj i) (fun _ _ => mem_univ _) (fun _ => (1:ℕ)))
  have h2 : ∑ l, c l ^ 2 = ∑ x ∈ A, c (proj i x) := by
    have he := sum_fiberwise_of_maps_to (s := A) (t := univ) (g := proj i)
      (fun _ _ => mem_univ _) (fun x => c (proj i x))
    rw [← he]
    apply sum_congr rfl
    intro l hl
    change c l ^ 2 = ∑ x ∈ line A i l, c (proj i x)
    calc
      _ = ∑ _x ∈ line A i l, c l := by simp [pow_two, c]
      _ = _ := sum_congr rfl (fun x hx => (congrArg c (mem_filter.mp hx).2).symm)
  simpa [h1, h2, L, mul_comm] using
    (sum_mul_sq_le_sq_mul_sq (univ : Finset (L D n)) (fun l => c l) (fun _ => (1:ℕ)))

theorem near_averaging {D n : ℕ} (A : Finset (W D n)) (M b : ℕ)
    (hM : M < A.card) (hb : n^D * (b+(D+1)) ≤ (D+1) * M) :
    ∃ x ∈ A, b ≤ (A.filter (rel x)).card := by
  by_contra! h
  have hsum (x : W D n) (hx : x ∈ A) :
      ∑ i, (line A i (proj i x)).card ≤ b+(D+1) := by
    let g := fun i : Fin (D+1) => (line A i (proj i x)).erase x
    have hdis : (↑(univ : Finset (Fin (D+1))) : Set _).PairwiseDisjoint g := by
      intro i _ j _ hij
      apply disjoint_left.mpr
      intro y hyi hyj
      have hyx := (mem_erase.mp hyi).1
      have hi := (mem_filter.mp (mem_erase.mp hyi).2).2
      have hj := (mem_filter.mp (mem_erase.mp hyj).2).2
      apply hyx
      funext k
      by_cases hek : k = i
      · exact off hj (hek ▸ hij)
      · exact off hi hek
    have hsub : univ.biUnion g ⊆ A.filter (rel x) := by
      intro y hy
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hy
      have hmem := mem_filter.mp (mem_erase.mp hi).2
      exact mem_filter.mpr ⟨hmem.1, i, hmem.2.symm⟩
    have hcard := (card_le_card hsub).trans (h x hx).le
    rw [card_biUnion hdis] at hcard
    have heq (i : Fin (D+1)) : (line A i (proj i x)).card = (g i).card + 1 := by
      have hx' : x ∈ line A i (proj i x) := mem_filter.mpr ⟨hx, rfl⟩
      rw [show (g i).card = (line A i (proj i x)).card - 1 from card_erase_of_mem hx']
      have := card_pos.mpr ⟨x, hx'⟩
      omega
    simp only [heq, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    exact Nat.add_le_add_right hcard _
  have hlow : (D+1)*A.card^2 ≤ n^D * ∑ i : Fin (D+1), ∑ x ∈ A, (line A i (proj i x)).card := by
    rw [mul_sum, ← show (∑ _i : Fin (D+1), A.card^2) = (D+1)*A.card^2 by simp]
    exact sum_le_sum fun i _ => square_fiber A i
  have hhigh : (∑ i : Fin (D+1), ∑ x ∈ A, (line A i (proj i x)).card) ≤ A.card*(b+(D+1)) := by
    rw [sum_comm, ← show (∑ _x ∈ A, (b+(D+1))) = A.card*(b+(D+1)) by simp]
    exact sum_le_sum fun x hx => hsum x hx
  have ht := hlow.trans (Nat.mul_le_mul_left (n^D) hhigh)
  have ht' : ((D+1)*A.card)*A.card ≤ (n^D*(b+(D+1)))*A.card := by
    simpa only [pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using ht
  have hh := Nat.le_of_mul_le_mul_right ht' (by omega : 0 < A.card)
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left hM (by omega))) (hh.trans hb)

theorem word_card (D n : ℕ) : (univ : Finset (W D n)).card = n*n^D := by
  simp [W, pow_succ, mul_comm]

set_option maxHeartbeats 1000000 in
theorem certificates {D n w M1 b1 b2 : ℕ} (hn : 0 < n) (hb : 0 < b1*b2)
    (h1 : n^D*(b1+(D+1)) ≤ (D+1)*M1)
    (h2 : n^D*(b2+(D+1)) ≤ (D+1)*(1056*w))
    (hbudget : 384*(b2*(n*n^D)+b1*M1) ≤ w*(b1*b2)) :
    ∃ C : Finset (W D n) → Finset (W D n),
      (∀ F, (C F).card ≤ 1056*w) ∧
      ∀ S : Finset (W D n), (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ rel x y) →
        ∃ F ⊆ S, 384*F.card ≤ w ∧ S ⊆ F ∪ C F := by
  let U : Finset (W D n) := univ
  let M := 1056*w
  let drop := fun (x : W D n) (A : Finset (W D n)) => A.filter (fun y => ¬ rel x y)
  let cost := fun s : ℕ => b2*s + b1*min s M1
  have hmono : Monotone cost := fun _ _ h =>
    Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ (min_le_min h le_rfl))
  have hd (x : W D n) (A : Finset (W D n)) : drop x A ⊆ A := filter_subset _ _
  have hav (A : Finset (W D n)) (ha : M < A.card) :
      ∃ x ∈ A, (if A.card ≤ M1 then b2 else b1) ≤ (A.filter (rel x)).card := by
    by_cases hh : A.card ≤ M1
    · rw [if_pos hh]
      exact near_averaging A M b2 ha h2
    · rw [if_neg hh]
      exact near_averaging A M1 b1 (by omega) h1
  let pick := fun A : Finset (W D n) => if h : M < A.card then (hav A h).choose else fun _ => ⟨0,hn⟩
  have hp (A : Finset (W D n)) (ha : M < A.card) :
      pick A ∈ A ∧ pick A ∉ drop (pick A) A ∧ cost (drop (pick A) A).card + b1*b2 ≤ cost A.card := by
    have hspec : pick A ∈ A ∧ (if A.card ≤ M1 then b2 else b1) ≤ (A.filter (rel (pick A))).card := by
      simpa only [pick, dif_pos ha] using (hav A ha).choose_spec
    let B := drop (pick A) A
    have hBA := card_le_card (hd (pick A) A)
    change B.card ≤ A.card at hBA
    have hs : B.card + (A.filter (rel (pick A))).card = A.card := by
      have he : B = A \ A.filter (rel (pick A)) := by ext y; simp [B,drop]; aesop
      rw [he,card_sdiff_of_subset (filter_subset _ _)]
      exact Nat.sub_add_cancel (card_le_card (filter_subset _ _))
    refine ⟨hspec.1, ?_, ?_⟩
    · intro hx
      exact (mem_filter.mp hx).2 ⟨0,rfl⟩
    · change b2*B.card+b1*min B.card M1+b1*b2 ≤ b2*A.card+b1*min A.card M1
      by_cases hh : A.card ≤ M1
      · rw [if_pos hh] at hspec
        rw [min_eq_left (hBA.trans hh), min_eq_left hh]
        have he := Nat.mul_le_mul_left b1 (show B.card+b2 ≤ A.card by omega)
        rw [Nat.mul_add] at he
        have hg := Nat.mul_le_mul_left b2 hBA
        omega
      · rw [if_neg hh] at hspec
        have he := Nat.mul_le_mul_left b2 (show B.card+b1 ≤ A.card by omega)
        rw [Nat.mul_add, Nat.mul_comm b2 b1] at he
        have hg := Nat.mul_le_mul_left b1 (min_le_min hBA (le_refl M1))
        omega
  let K := fun (F : Finset (W D n)) => prune pick drop M F U.card U
  let C := fun F => if (K F).card ≤ M then K F else ∅
  refine ⟨C, ?_, ?_⟩
  · intro F
    dsimp [C]
    split_ifs with h
    · exact h
    · simp
  · intro S hS
    obtain ⟨F,hF,hfc,hk,hcov⟩ := prune_spec pick drop M (b1*b2) cost hmono hd hp rel
      (fun _ _ _ hy he => mem_filter.mpr ⟨hy,he⟩) S U (subset_univ _) hS U.card le_rfl
    have hcost : cost U.card ≤ b2*(n*n^D)+b1*M1 := by
      change b2*U.card+b1*min U.card M1 ≤ _
      rw [show U.card = n*n^D from word_card D n]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (min_le_right _ _)) _
    have hF' := Nat.mul_le_mul_left 384 (hfc.trans hcost)
    rw [← Nat.mul_assoc] at hF'
    exact ⟨F,hF,Nat.le_of_mul_le_mul_right (hF'.trans hbudget) hb,by simpa only [C, if_pos (show (K F).card ≤ M from hk)] using hcov⟩

abbrev Vertex (D n : ℕ) := Fin (D+1) × Fin n

def edge {D n : ℕ} (x : W D n) : Finset (Vertex D n) := univ.image (fun i => (i,x i))

def facet {D n : ℕ} (x : W D n) (i : Fin (D+1)) : Finset (Vertex D n) :=
  univ.image (fun j : Fin D => (i.succAbove j,x (i.succAbove j)))

theorem mem_edge {D n : ℕ} (x : W D n) (p : Vertex D n) : p ∈ edge x ↔ x p.1 = p.2 := by
  rcases p with ⟨i,a⟩
  simp [edge, Prod.mk.injEq]

@[simp] theorem edge_card {D n : ℕ} (x : W D n) : (edge x).card = D+1 := by
  have hi : Function.Injective (fun i => (i,x i)) := fun _ _ h => congrArg Prod.fst h
  simp [edge, card_image_of_injective _ hi]

@[simp] theorem facet_card {D n : ℕ} (x : W D n) (i : Fin (D+1)) : (facet x i).card = D := by
  have hi : Function.Injective (fun j : Fin D => (i.succAbove j,x (i.succAbove j))) :=
    fun _ _ h => Fin.succAbove_right_injective (congrArg Prod.fst h)
  simp [facet, card_image_of_injective _ hi]

theorem mem_facet {D n : ℕ} (x : W D n) (i : Fin (D+1)) (p : Vertex D n) :
    p ∈ facet x i ↔ p.1 ≠ i ∧ p ∈ edge x := by
  simp only [facet, edge, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨Fin.succAbove_ne _ _, ⟨_, rfl⟩⟩
  · rintro ⟨hh, ⟨j, rfl⟩⟩
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hh
    exact ⟨k, congrArg (fun j => (j,x j)) hk⟩

theorem edge_inj {D n : ℕ} : Function.Injective (@edge D n) := by
  intro x y h
  funext i
  have hx : (i,x i) ∈ edge x := (mem_edge _ _).mpr rfl
  rw [h, mem_edge] at hx
  exact hx.symm

theorem edges_inter {D n : ℕ} {x y : W D n} (hne : x ≠ y) {i : Fin (D+1)}
    (hi : proj i x = proj i y) : edge x ∩ edge y = facet x i := by
  have hd : x i ≠ y i := fun hh => hne (funext fun j => by
    by_cases h : j = i
    · simpa [h] using hh
    · exact off hi h)
  ext p
  simp only [mem_inter, mem_facet, mem_edge]
  constructor
  · intro ⟨hx,hy⟩
    refine ⟨fun he => hd ?_, hx⟩
    simpa [he] using hx.trans hy.symm
  · intro ⟨he,hx⟩
    exact ⟨hx,(off hi he).symm.trans hx⟩

theorem extend_codegree {D n : ℕ} (A : Finset (W D n)) (r : ℕ)
    (hr : ∀ i l, (line A i l).card ≤ r) (s : Finset (Vertex D n)) (hs : s.card = D) :
    ((A.image edge).filter (fun e => s ⊆ e)).card ≤ r := by
  classical
  by_cases h : ∃ x ∈ A, s ⊆ edge x
  · obtain ⟨x,hx,hsx⟩ := h
    have hh : s.card < (edge x).card := by simp [hs]
    obtain ⟨p,hp,hnp⟩ := exists_mem_notMem_of_card_lt_card hh
    let i := p.1
    have hpi : p = (i, x i) := Prod.ext rfl ((mem_edge _ _).mp hp).symm
    have hsf : s ⊆ facet x i := by
      intro b hb
      have hbx := hsx hb
      exact (mem_facet _ _ _).mpr ⟨fun hbi => hnp (by
        have heq : b = p := by
          rw [hpi]
          exact Prod.ext hbi ((hbi ▸ (mem_edge _ _).mp hbx).symm)
        rwa [← heq]), hbx⟩
    have hef : s = facet x i := eq_of_subset_of_card_le hsf (by rw [facet_card, hs])
    have hsub : (A.image edge).filter (fun e => s ⊆ e) ⊆ (line A i (proj i x)).image edge := by
      intro e he
      obtain ⟨he,hse⟩ := mem_filter.mp he
      obtain ⟨y,hy,rfl⟩ := mem_image.mp he
      refine mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, ?_⟩, rfl⟩
      funext j
      exact (mem_edge y (i.succAbove j,x (i.succAbove j))).mp (hse (by rw [hef]; exact mem_image.mpr ⟨j,mem_univ _,rfl⟩))
    exact (card_le_card hsub).trans (card_image_le.trans (hr _ _))
  · have hh : (A.image edge).filter (fun e => s ⊆ e) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨he,hse⟩ := mem_filter.mp he
      obtain ⟨y,hy,rfl⟩ := mem_image.mp he
      exact h ⟨y,hy,hse⟩
    simp [hh]

theorem transfer {D n r m : ℕ} (A : Finset (W D n)) (hD : 0 < D)
    (hr : ∀ i l, (line A i l).card ≤ r)
    (hI : ∀ S ⊆ A, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ rel x y) → S.card ≤ m)
    (hbig : (r+(D+1)-1)*m < A.card)
    (h : ∀ (V : Type) [Fintype V] [DecidableEq V] (d r : ℕ) (E : Finset (Finset V)),
      2 ≤ d → (∀ e ∈ E, e.card = d) →
      (∀ T : Finset V, T.card = d - 1 → (E.filter fun e => T ⊆ e).card ≤ r) →
      ∃ c : Finset V → Fin (r + d - 1), ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → (e ∩ e').card = d - 1 →
        c e ≠ c e') : False := by
  classical
  let E := A.image edge
  obtain ⟨c,hc⟩ := h (Vertex D n) (D+1) r E (by omega)
    (by intro e he; obtain ⟨x,_,rfl⟩ := mem_image.mp he; exact edge_card x)
    (fun s hs => extend_codegree A r hr s (by simpa using hs))
  let col : W D n → Fin (r+(D+1)-1) := fun x => c (edge x)
  have hcard (k : Fin (r+(D+1)-1)) : (A.filter (fun x => col x = k)).card ≤ m := by
    apply hI _ (filter_subset _ _)
    intro x hx y hy hne hh
    obtain ⟨i,hi⟩ := hh
    have hx' := mem_filter.mp hx
    have hy' := mem_filter.mp hy
    exact hc _ (mem_image_of_mem edge hx'.1) _ (mem_image_of_mem edge hy'.1)
      (edge_inj.ne hne) (by rw [edges_inter hne hi, facet_card]; simp) (hx'.2.trans hy'.2.symm)
  have hA : ∑ k, (A.filter (fun x => col x = k)).card = A.card := by
    simpa using (sum_fiberwise_of_maps_to (s := A) (t := univ) (g := col)
      (fun _ _ => mem_univ _) (fun _ => (1:ℕ)))
  have hh := sum_le_sum (s := univ) (fun k _ => hcard k)
  rw [hA] at hh
  have hb : A.card ≤ (r+(D+1)-1)*m := by simpa using hh
  omega

set_option maxHeartbeats 1000000 in
theorem exp_bound {n : ℕ} (hn : n = 2^192) : (1+(1/2:ℝ)^384)^(1024*n) ≤ 2 := by
  have hs : Real.exp (1/2:ℝ) ≤ 2 := by
    have h : (Real.exp (1/2:ℝ))^2 < (2:ℝ)^2 := by
      rw [← Real.exp_nat_mul, show (↑(2:ℕ):ℝ)*(1/2) = 1 by norm_num]
      exact Real.exp_one_lt_d9.trans (by norm_num)
    by_contra! hh
    exact (not_lt_of_ge (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hh.le 2)) h
  have hc : (↑(1024*n):ℝ) = (2:ℝ)^202 := by
    rw [hn, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
      show (1024:ℝ) = 2^10 by norm_num, ← pow_add]
  calc
    _ ≤ (Real.exp ((1/2:ℝ)^384))^(1024*n) :=
      pow_le_pow_left₀ (by positivity) (by simpa only [add_comm] using Real.add_one_le_exp ((1/2:ℝ)^384)) _
    _ = Real.exp ((↑(1024*n) : ℝ) * (1/2)^384) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (1/2:ℝ) := by
      apply Real.exp_le_exp.mpr
      rw [hc]
      calc
        _ ≤ (2:ℝ)^202 * (1/2:ℝ)^203 := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)) (by positivity)
        _ = _ := by
          rw [show (203:ℕ) = 202+1 by decide, pow_succ (1/2:ℝ) 202, ← mul_assoc, ← mul_pow]
          norm_num
    _ ≤ _ := hs

set_option maxHeartbeats 2000000 in
theorem grid_exists : ∃ D n r m, ∃ A : Finset (W D n), 0 < D ∧
    (∀ i l, (line A i l).card ≤ r) ∧
    (∀ S ⊆ A, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ rel x y) → S.card ≤ m) ∧
    (r+(D+1)-1)*m < A.card := by
  obtain ⟨D,hD⟩ : ∃ D : ℕ, D+1 = 2^128 := ⟨2^128-1, by norm_num⟩
  obtain ⟨n,hn⟩ : ∃ n : ℕ, n = 2^192 := ⟨_,rfl⟩
  obtain ⟨v,hv⟩ : ∃ v : ℕ, v = 2^189 := ⟨_,rfl⟩
  have hn' : 0 < n := by rw [hn]; positivity
  have hv' : 3 ≤ v := by rw [hv]; norm_num
  have hnv : n = 8*v := by rw [hn,hv]; norm_num
  have hD' : D = 2^128-1 := by omega
  let w := 2^(192*D-10)
  have hw : 0 < w := by dsimp [w]; positivity
  have hD10 : 10 ≤ 192*D := by rw [hD']; norm_num
  have hT : n^D = 1024*w := by
    rw [hn, ← pow_mul, show (1024:ℕ) = 2^10 by decide]
    change (2:ℕ)^(192*D) = 2^10*2^(192*D-10)
    rw [← pow_add, Nat.add_sub_of_le hD10]
  let U : Finset (W D n) := univ
  have hU : U.card = (1024*n)*w := by
    change (univ : Finset (W D n)).card = _
    rw [word_card, hT]
    ring
  let b1 : ℕ := 2^223
  let b2 : ℕ := 2^123
  let M1 := 2^96*n^D
  have h1 : n^D*(b1+(D+1)) ≤ (D+1)*M1 := by
    calc
      _ ≤ n^D*((D+1)*2^96) := Nat.mul_le_mul_left _ (by rw [hD]; norm_num [b1])
      _ = _ := by dsimp [M1]; ring
  have h2 : n^D*(b2+(D+1)) ≤ (D+1)*(1056*w) := by
    rw [hT]
    calc
      _ = (1024*(b2+(D+1)))*w := by ring
      _ ≤ ((D+1)*1056)*w := Nat.mul_le_mul_right _ (by rw [hD]; norm_num [b2])
      _ = _ := by ring
  have hbudget : 384*(b2*(n*n^D)+b1*M1) ≤ w*(b1*b2) := by
    dsimp [M1]
    rw [hT]
    calc
      _ = (384*(b2*(n*1024)+b1*(2^96*1024)))*w := by ring
      _ ≤ (b1*b2)*w := Nat.mul_le_mul_right _ (by rw [hn]; norm_num [b1,b2])
      _ = _ := Nat.mul_comm _ _
  obtain ⟨C,hC,hcover⟩ := certificates hn' (show 0 < b1*b2 by positivity) h1 h2 hbudget
  let I : Finset (Fin (D+1) × L D n) := univ
  let G := fun i : Fin (D+1) × L D n => line U i.1 i.2
  have hIc : I.card = (D+1)*n^D := by simp [I,L,Fintype.card_prod]
  have hI : I.card ≤ 2^(v-3) := by
    rw [hIc,hD,hn,← pow_mul, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [hD',hv]
    norm_num
  have hs : (1+(1/2:ℝ)^384)^U.card ≤ 2^w := by
    rw [hU,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (exp_bound hn) _
  obtain ⟨A,hA,hsize,hG,hCut⟩ := select_half U v w hw I C G
    (fun F => ⟨subset_univ _,hC F⟩)
    (fun i _ => ⟨filter_subset _ _, (line_card U i.1 i.2).trans_eq hnv⟩) hI hv' hs
  refine ⟨D,n,6*v,608*w,A,by rw [hD']; norm_num,?_,?_,?_⟩
  · intro i l
    have hh := hG (i,l) (mem_univ _)
    have he : A ∩ G (i,l) = line A i l := by ext x; simp [G,U,line]
    rw [he] at hh
    exact hh.le
  · intro S hS hInd
    obtain ⟨F,hF,hfc,hcov⟩ := hcover S hInd
    have hcc := hCut F (subset_univ _) hfc
    have hsub : S ⊆ F ∪ (A ∩ C F) := by
      intro x hx
      rcases mem_union.mp (hcov hx) with hm | hm
      · exact mem_union_left _ hm
      · exact mem_union_right _ (mem_inter.mpr ⟨hS hx,hm⟩)
    have hh := (card_le_card hsub).trans (card_union_le _ _)
    omega
  · have hcap : (6*v+(D+1)-1)*608 < 512*n := by rw [hD,hv,hn]; norm_num
    have hh := Nat.mul_lt_mul_of_pos_right hcap hw
    rw [Nat.mul_assoc, Nat.mul_assoc] at hh
    have hhalf : (512*n)*w ≤ A.card := by
      rw [hU] at hsize
      have he : (1024*n)*w = 2*((512*n)*w) := by ring
      omega
    exact hh.trans_le (by simpa only [Nat.mul_assoc] using hhalf)
end OMA.Grid

theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_a_generalization_of_vizings_theorem.main) := by
  intro h
  obtain ⟨D,n,r,m,A,hD,hr,hI,hbig⟩ := OMA.Grid.grid_exists
  exact OMA.Grid.transfer A hD hr hI hbig (fun V => @h V)