import OMAStatements.S_oeis_a184547
import Mathlib

-- Proof of the formulas of OEIS A184547 for the (n+2) X 10 arrays.
-- The conditions involve three consecutive rows only, so the arrays are walks on pairs of consecutive rows
-- (transfer matrix). Only 91 pairs of rows have a successor row at all; this is checked column by column
-- (colS: the search over three rows is cut as soon as a window of three columns fails). The live pairs fall
-- into 27 classes such that the number of successors in each class depends only on the class, so the class
-- counts V n c satisfy an explicit linear system; the recurrence follows by linear algebra, and the g.f. and
-- the polynomial formula follow from the recurrence and the first 11 values.

namespace A184547Transfer

open OMA.S_oeis_a184547

/-- The rows of the array. -/
abbrev R := Fin 10 → Fin 2

instance (a b c a' b' c' : Fin 2) : Decidable (Lex3 a b c a' b' c') := by unfold Lex3; infer_instance

/-- Quantifier-free form of `TriOK`: the condition for each of the 8 windows of three columns. -/
def TriFast (u v w : R) : Prop :=
  (Lex3 (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) ∧ Lex3 (v 0) (v 1) (v 2) (w 0) (w 1) (w 2) ∧ Lex3 (u 0) (v 0) (w 0) (u 1) (v 1) (w 1) ∧ Lex3 (u 1) (v 1) (w 1) (u 2) (v 2) (w 2)) ∧
  (Lex3 (u 1) (u 2) (u 3) (v 1) (v 2) (v 3) ∧ Lex3 (v 1) (v 2) (v 3) (w 1) (w 2) (w 3) ∧ Lex3 (u 1) (v 1) (w 1) (u 2) (v 2) (w 2) ∧ Lex3 (u 2) (v 2) (w 2) (u 3) (v 3) (w 3)) ∧
  (Lex3 (u 2) (u 3) (u 4) (v 2) (v 3) (v 4) ∧ Lex3 (v 2) (v 3) (v 4) (w 2) (w 3) (w 4) ∧ Lex3 (u 2) (v 2) (w 2) (u 3) (v 3) (w 3) ∧ Lex3 (u 3) (v 3) (w 3) (u 4) (v 4) (w 4)) ∧
  (Lex3 (u 3) (u 4) (u 5) (v 3) (v 4) (v 5) ∧ Lex3 (v 3) (v 4) (v 5) (w 3) (w 4) (w 5) ∧ Lex3 (u 3) (v 3) (w 3) (u 4) (v 4) (w 4) ∧ Lex3 (u 4) (v 4) (w 4) (u 5) (v 5) (w 5)) ∧
  (Lex3 (u 4) (u 5) (u 6) (v 4) (v 5) (v 6) ∧ Lex3 (v 4) (v 5) (v 6) (w 4) (w 5) (w 6) ∧ Lex3 (u 4) (v 4) (w 4) (u 5) (v 5) (w 5) ∧ Lex3 (u 5) (v 5) (w 5) (u 6) (v 6) (w 6)) ∧
  (Lex3 (u 5) (u 6) (u 7) (v 5) (v 6) (v 7) ∧ Lex3 (v 5) (v 6) (v 7) (w 5) (w 6) (w 7) ∧ Lex3 (u 5) (v 5) (w 5) (u 6) (v 6) (w 6) ∧ Lex3 (u 6) (v 6) (w 6) (u 7) (v 7) (w 7)) ∧
  (Lex3 (u 6) (u 7) (u 8) (v 6) (v 7) (v 8) ∧ Lex3 (v 6) (v 7) (v 8) (w 6) (w 7) (w 8) ∧ Lex3 (u 6) (v 6) (w 6) (u 7) (v 7) (w 7) ∧ Lex3 (u 7) (v 7) (w 7) (u 8) (v 8) (w 8)) ∧
  (Lex3 (u 7) (u 8) (u 9) (v 7) (v 8) (v 9) ∧ Lex3 (v 7) (v 8) (v 9) (w 7) (w 8) (w 9) ∧ Lex3 (u 7) (v 7) (w 7) (u 8) (v 8) (w 8) ∧ Lex3 (u 8) (v 8) (w 8) (u 9) (v 9) (w 9))

instance (u v w : R) : Decidable (TriFast u v w) := by unfold TriFast; infer_instance

theorem tri_iff (u v w : R) : TriOK u v w ↔ TriFast u v w := by
  unfold TriOK TriFast
  constructor
  · intro h
    exact ⟨h 0 1 2 (by decide) (by decide), h 1 2 3 (by decide) (by decide), h 2 3 4 (by decide) (by decide), h 3 4 5 (by decide) (by decide), h 4 5 6 (by decide) (by decide), h 5 6 7 (by decide) (by decide), h 6 7 8 (by decide) (by decide), h 7 8 9 (by decide) (by decide)⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ j j' j'' e1 e2
    have hj : (j : ℕ) < 8 := by have := j''.isLt; omega
    have hj1 : (j : ℕ) + 1 < 10 := by omega
    have hj2 : (j : ℕ) + 2 < 10 := by omega
    have e1' : j' = ⟨j + 1, hj1⟩ := Fin.ext e1
    have e2' : j'' = ⟨j + 2, hj2⟩ := Fin.ext (show (j'' : ℕ) = j + 2 by omega)
    subst e1' e2'
    obtain ⟨jv, hjv⟩ := j
    have hj' : jv < 8 := hj
    interval_cases jv
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7

abbrev tri (r s t : R) : Prop := TriFast r s t

abbrev compat (_r _s : R) : Prop := True

abbrev ok (_r : R) : Prop := True

abbrev ini (_r : R) : Prop := True

abbrev Walk2 {n : ℕ} (x : Fin (n + 2) → R) : Prop :=
  (∀ i, ok (x i)) ∧ (∀ i : Fin (n + 1), compat (x i.castSucc) (x i.succ)) ∧
    ∀ i : Fin n, tri (x i.castSucc.castSucc) (x i.succ.castSucc) (x i.succ.succ)

theorem walk2_cons (n : ℕ) (r : R) (y : Fin (n + 2) → R) :
    Walk2 (Fin.cons r y : Fin (n + 3) → R) ↔ ok r ∧ compat r (y 0) ∧ tri r (y 0) (y 1) ∧ Walk2 y := by
  have e0 : (Fin.cons r y : Fin (n + 3) → R) 0 = r := Fin.cons_zero _ _
  have es : ∀ i : Fin (n + 2), (Fin.cons r y : Fin (n + 3) → R) i.succ = y i :=
    fun i => Fin.cons_succ _ _ i
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
    · simpa only [e0] using h1 0
    · simpa only [Fin.castSucc_zero, e0, es] using h2 0
    · have a3 := h3 0
      simp only [Fin.castSucc_zero, e0, es, ← Fin.succ_castSucc] at a3
      rw [Fin.succ_zero_eq_one] at a3
      exact a3
    · simpa only [es] using h1 i.succ
    · simpa only [← Fin.succ_castSucc, es] using h2 i.succ
    · simpa only [← Fin.succ_castSucc, es] using h3 i.succ
  · rintro ⟨h1, h2, h3, g1, g2, g3⟩
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
    · induction i using Fin.cases with
      | zero => simpa only [e0] using h1
      | succ j => simpa only [es] using g1 j
    · induction i using Fin.cases with
      | zero => simpa only [Fin.castSucc_zero, e0, es] using h2
      | succ j => simpa only [← Fin.succ_castSucc, es] using g2 j
    · induction i using Fin.cases with
      | zero =>
        simp only [Fin.castSucc_zero, e0, es, ← Fin.succ_castSucc]
        rw [Fin.succ_zero_eq_one]
        exact h3
      | succ j => simpa only [← Fin.succ_castSucc, es] using g3 j

theorem walk2_zero (y : Fin 2 → R) : Walk2 y ↔ (ok (y 0) ∧ ok (y 1)) ∧ compat (y 0) (y 1) := by
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨⟨h1 0, h1 1⟩, h2 0⟩
  · rintro ⟨⟨a0, a1⟩, c⟩
    refine ⟨Fin.forall_fin_two.mpr ⟨a0, a1⟩, fun i => ?_, fun i => i.elim0⟩
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    exact c

/-- F2(n, s, t): the number of sequences of n + 2 lines satisfying the conditions, starting with s, t. -/
def F2 (n : ℕ) (s t : R) : ℕ :=
  ∑ y : Fin (n + 2) → R, if Walk2 y ∧ y 0 = s ∧ y 1 = t then 1 else 0

theorem F2_zero (s t : R) : F2 0 s t = if (ok s ∧ ok t) ∧ compat s t then 1 else 0 := by
  unfold F2
  have h : ∀ y : Fin 2 → R, (if Walk2 y ∧ y 0 = s ∧ y 1 = t then 1 else 0) =
      if y = ![s, t] then (if (ok s ∧ ok t) ∧ compat s t then 1 else 0) else 0 := by
    intro y
    by_cases hy : y = ![s, t]
    · have h0 : y 0 = s := by rw [hy]; rfl
      have h1 : y 1 = t := by rw [hy]; rfl
      rw [if_pos hy]
      refine if_congr ⟨fun hh => ?_, fun hh => ⟨?_, h0, h1⟩⟩ rfl rfl
      · have := (walk2_zero y).mp hh.1
        rw [h0, h1] at this
        exact this
      · rw [walk2_zero, h0, h1]
        exact hh
    · rw [if_neg hy, if_neg]
      rintro ⟨-, h0, h1⟩
      apply hy
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [h0]; rfl
      · rw [Subsingleton.elim j 0]
        exact h1
  rw [Finset.sum_congr rfl (fun y _ => h y), Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

theorem F2_succ (n : ℕ) (s t : R) :
    F2 (n + 1) s t = ∑ u : R, if ok s ∧ compat s t ∧ tri s t u then F2 n t u else 0 := by
  have lhs : F2 (n + 1) s t = ∑ y : Fin (n + 2) → R,
      if (ok s ∧ compat s t ∧ tri s t (y 1)) ∧ (Walk2 y ∧ y 0 = t) then 1 else 0 := by
    unfold F2
    rw [← (Fin.consEquiv (fun _ : Fin (n + 3) => R)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    have h : ∀ r : R, (if Walk2 ((Fin.consEquiv (fun _ : Fin (n + 3) => R)) (r, y)) ∧
        (Fin.consEquiv (fun _ : Fin (n + 3) => R)) (r, y) 0 = s ∧
        (Fin.consEquiv (fun _ : Fin (n + 3) => R)) (r, y) 1 = t then 1 else 0) =
        if r = s then (if (ok s ∧ compat s t ∧ tri s t (y 1)) ∧ (Walk2 y ∧ y 0 = t) then 1 else 0)
          else 0 := by
      intro r
      have e1 : (Fin.cons r y : Fin (n + 3) → R) 1 = y 0 := by
        rw [← Fin.succ_zero_eq_one, Fin.cons_succ]
      rw [show (Fin.consEquiv (fun _ : Fin (n + 3) => R)) (r, y) = (Fin.cons r y : Fin (n + 3) → R)
        from rfl]
      simp only [walk2_cons, Fin.cons_zero, e1]
      by_cases hr : r = s
      · subst hr
        rw [if_pos rfl]
        refine if_congr ⟨fun hh => ?_, fun hh => ?_⟩ rfl rfl
        · obtain ⟨⟨k1, k2, k3, k4⟩, -, k5⟩ := hh
          rw [k5] at k2 k3
          exact ⟨⟨k1, k2, k3⟩, k4, k5⟩
        · obtain ⟨⟨k1, k2, k3⟩, k4, k5⟩ := hh
          refine ⟨⟨k1, ?_, ?_, k4⟩, rfl, k5⟩
          · rw [k5]; exact k2
          · rw [k5]; exact k3
      · rw [if_neg hr, if_neg (fun hh => hr hh.2.1)]
    rw [Finset.sum_congr rfl (fun r _ => h r), Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  rw [lhs]
  unfold F2
  have h2 : ∀ u : R, (if ok s ∧ compat s t ∧ tri s t u then
      ∑ y : Fin (n + 2) → R, (if Walk2 y ∧ y 0 = t ∧ y 1 = u then 1 else 0) else 0) =
      ∑ y : Fin (n + 2) → R, if y 1 = u then
        (if (ok s ∧ compat s t ∧ tri s t (y 1)) ∧ (Walk2 y ∧ y 0 = t) then 1 else 0) else 0 := by
    intro u
    split_ifs with hu
    · apply Finset.sum_congr rfl
      intro y _
      by_cases hy : y 1 = u
      · rw [if_pos hy]
        refine if_congr ⟨fun hh => ⟨?_, hh.1, hh.2.1⟩, fun hh => ⟨hh.2.1, hh.2.2, hy⟩⟩ rfl rfl
        rw [hy]; exact hu
      · rw [if_neg hy, if_neg (fun hh => hy hh.2.2)]
    · symm
      apply Finset.sum_eq_zero
      intro y _
      by_cases hy : y 1 = u
      · rw [if_pos hy, if_neg]
        intro hh
        apply hu
        rw [← hy]; exact hh.1
      · rw [if_neg hy]
  rw [Finset.sum_congr rfl (fun u _ => h2 u), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

theorem good2_iff (n : ℕ) (x : Fin (n + 2) → R) : Good x ↔ Walk2 x ∧ ini (x 0) := by
  unfold Good
  constructor
  · intro h3
    exact ⟨⟨fun _ => trivial, fun _ => trivial,
      fun i => (tri_iff _ _ _).mp (h3 i.castSucc.castSucc i.succ.castSucc i.succ.succ (by simp) (by simp))⟩, trivial⟩
  · rintro ⟨⟨-, -, h3⟩, -⟩
    intro i j l hij hjl
    have hi : (i : ℕ) < n := by have := l.isLt; omega
    have e1 : (⟨i, hi⟩ : Fin n).castSucc.castSucc = i := Fin.ext rfl
    have e2 : (⟨i, hi⟩ : Fin n).succ.castSucc = j := Fin.ext (by simp [hij])
    have e3 : (⟨i, hi⟩ : Fin n).succ.succ = l := Fin.ext (by simp [hjl, hij])
    have := h3 ⟨i, hi⟩
    rw [e1, e2, e3] at this
    exact (tri_iff _ _ _).mpr this

theorem card_eq (n : ℕ) : a n = ∑ s : R, ∑ t : R, if ini s then F2 n s t else 0 := by
  unfold a
  rw [Nat.card_congr (Equiv.subtypeEquivRight (good2_iff n)), Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter]
  have h1 : (∑ x : Fin (n + 2) → R, if Walk2 x ∧ ini (x 0) then 1 else 0) =
      ∑ s : R, ∑ t : R, if ini s then F2 n s t else 0 := by
    unfold F2
    have h2 : ∀ s t : R, (if ini s then ∑ y : Fin (n + 2) → R,
        (if Walk2 y ∧ y 0 = s ∧ y 1 = t then 1 else 0) else 0) =
        ∑ y : Fin (n + 2) → R, if y 0 = s ∧ y 1 = t then (if Walk2 y ∧ ini (y 0) then 1 else 0)
          else 0 := by
      intro s t
      split_ifs with hs
      · apply Finset.sum_congr rfl
        intro y _
        by_cases hy : y 0 = s ∧ y 1 = t
        · rw [if_pos hy]
          refine if_congr ⟨fun hh => ⟨hh.1, ?_⟩, fun hh => ⟨hh.1, hy⟩⟩ rfl rfl
          rw [hy.1]; exact hs
        · rw [if_neg hy, if_neg (fun hh => hy hh.2)]
      · symm
        apply Finset.sum_eq_zero
        intro y _
        by_cases hy : y 0 = s ∧ y 1 = t
        · rw [if_pos hy, if_neg]
          intro hh
          apply hs
          rw [← hy.1]; exact hh.2
        · rw [if_neg hy]
    have inner : ∀ (y : Fin (n + 2) → R) (c : ℕ) (s : R),
        (∑ t : R, if y 0 = s ∧ y 1 = t then c else 0) = if y 0 = s then c else 0 := by
      intro y c s
      by_cases h : y 0 = s
      · simp [h]
      · simp [h]
    rw [Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => h2 s t)),
      Finset.sum_congr rfl (fun s _ => Finset.sum_comm), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_congr rfl (fun s _ => inner y _ s), Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  rw [h1]

/-- The code of a row: its entries as base-2 digits. -/
def rcode (s : R) : ℕ := (s 0 : ℕ) + 2 * (s 1 : ℕ) + 4 * (s 2 : ℕ) + 8 * (s 3 : ℕ) + 16 * (s 4 : ℕ) + 32 * (s 5 : ℕ) + 64 * (s 6 : ℕ) + 128 * (s 7 : ℕ) + 256 * (s 8 : ℕ) + 512 * (s 9 : ℕ)

/-- The row with code x. -/
def dec (x : ℕ) : R := fun i => ⟨x / 2 ^ (i : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩

theorem rcode_lt (s : R) : rcode s < 1024 := by
  unfold rcode
  have h0 := (s 0).isLt
  have h1 := (s 1).isLt
  have h2 := (s 2).isLt
  have h3 := (s 3).isLt
  have h4 := (s 4).isLt
  have h5 := (s 5).isLt
  have h6 := (s 6).isLt
  have h7 := (s 7).isLt
  have h8 := (s 8).isLt
  have h9 := (s 9).isLt
  omega

theorem dec_rcode : ∀ s : R, dec (rcode s) = s := by decide +kernel

theorem pc_div (s t : R) : (rcode s * 1024 + rcode t) / 1024 = rcode s := by
  have := rcode_lt t
  omega

theorem pc_mod (s t : R) : (rcode s * 1024 + rcode t) % 1024 = rcode t := by
  have := rcode_lt t
  omega

/-- Lookup in a table keyed by codes, with a default. -/
def look {β : Type} (d : β) : List (ℕ × β) → ℕ → β
  | [], _ => d
  | e :: l, p => if p = e.1 then e.2 else look d l p

theorem look_not_mem {β : Type} (d : β) : ∀ (l : List (ℕ × β)) (p : ℕ), p ∉ l.map Prod.fst → look d l p = d
  | [], _, _ => rfl
  | e :: l, p, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    show (if p = e.1 then e.2 else look d l p) = d
    rw [if_neg h.1]
    exact look_not_mem d l p h.2

/-- The pairs of consecutive rows (s, t) that have a successor row, keyed by rcode s * 1024 + rcode t: the class
of the pair and the codes of its successor rows. -/
def T1 : List (ℕ × (ℕ × List ℕ)) :=
  [(0, (25, [0, 512, 768, 896, 960, 992, 1008, 1016, 1020, 1022, 1023])),
   (512, (26, [256, 384, 448, 480, 496, 504, 508, 510, 511, 512, 768, 896, 960, 992, 1008, 1016, 1020, 1022, 1023])),
   (768, (27, [128, 192, 224, 240, 248, 252, 254, 255, 640, 704, 736, 752, 760, 764, 766, 767, 768, 896, 960, 992, 1008, 1016, 1020, 1022, 1023])),
   (896, (24, [896, 960, 992, 1008, 1016, 1020, 1022, 1023])),
   (960, (23, [960, 992, 1008, 1016, 1020, 1022, 1023])),
   (992, (22, [992, 1008, 1016, 1020, 1022, 1023])),
   (1008, (21, [1008, 1016, 1020, 1022, 1023])),
   (1016, (20, [1016, 1020, 1022, 1023])),
   (1020, (19, [1020, 1022, 1023])),
   (1022, (18, [1022, 1023])),
   (1023, (17, [1023])),
   (524544, (16, [128, 192, 224, 240, 248, 252, 254, 255, 256, 384, 448, 480, 496, 504, 508, 510, 511, 640, 704, 736, 752, 760, 764, 766, 767, 768, 896, 960, 992, 1008, 1016, 1020, 1022, 1023])),
   (524672, (12, [384, 448, 480, 496, 504, 508, 510, 511, 896, 960, 992, 1008, 1016, 1020, 1022, 1023])),
   (524736, (10, [448, 480, 496, 504, 508, 510, 511, 960, 992, 1008, 1016, 1020, 1022, 1023])),
   (524768, (9, [480, 496, 504, 508, 510, 511, 992, 1008, 1016, 1020, 1022, 1023])),
   (524784, (8, [496, 504, 508, 510, 511, 1008, 1016, 1020, 1022, 1023])),
   (524792, (5, [504, 508, 510, 511, 1016, 1020, 1022, 1023])),
   (524796, (4, [508, 510, 511, 1020, 1022, 1023])),
   (524798, (3, [510, 511, 1022, 1023])),
   (524799, (1, [511, 1023])),
   (524800, (26, [256, 384, 448, 480, 496, 504, 508, 510, 511, 512, 768, 896, 960, 992, 1008, 1016, 1020, 1022, 1023])),
   (525056, (6, [128, 192, 224, 240, 248, 252, 254, 255, 384, 448, 480, 496, 504, 508, 510, 511, 640, 704, 736, 752, 760, 764, 766, 767, 768, 896, 960, 992, 1008, 1016, 1020, 1022, 1023])),
   (525184, (24, [896, 960, 992, 1008, 1016, 1020, 1022, 1023])),
   (525248, (23, [960, 992, 1008, 1016, 1020, 1022, 1023])),
   (525280, (22, [992, 1008, 1016, 1020, 1022, 1023])),
   (525296, (21, [1008, 1016, 1020, 1022, 1023])),
   (525304, (20, [1016, 1020, 1022, 1023])),
   (525308, (19, [1020, 1022, 1023])),
   (525310, (18, [1022, 1023])),
   (525311, (17, [1023])),
   (786560, (15, [128, 192, 224, 240, 248, 252, 254, 255, 640, 704, 736, 752, 760, 764, 766, 767, 896, 960, 992, 1008, 1016, 1020, 1022, 1023])),
   (786624, (14, [192, 224, 240, 248, 252, 254, 255, 704, 736, 752, 760, 764, 766, 767, 960, 992, 1008, 1016, 1020, 1022, 1023])),
   (786656, (13, [224, 240, 248, 252, 254, 255, 736, 752, 760, 764, 766, 767, 992, 1008, 1016, 1020, 1022, 1023])),
   (786672, (11, [240, 248, 252, 254, 255, 752, 760, 764, 766, 767, 1008, 1016, 1020, 1022, 1023])),
   (786680, (9, [248, 252, 254, 255, 760, 764, 766, 767, 1016, 1020, 1022, 1023])),
   (786684, (7, [252, 254, 255, 764, 766, 767, 1020, 1022, 1023])),
   (786686, (4, [254, 255, 766, 767, 1022, 1023])),
   (786687, (2, [255, 767, 1023])),
   (787072, (15, [384, 448, 480, 496, 504, 508, 510, 511, 640, 704, 736, 752, 760, 764, 766, 767, 896, 960, 992, 1008, 1016, 1020, 1022, 1023])),
   (787136, (14, [448, 480, 496, 504, 508, 510, 511, 704, 736, 752, 760, 764, 766, 767, 960, 992, 1008, 1016, 1020, 1022, 1023])),
   (787168, (13, [480, 496, 504, 508, 510, 511, 736, 752, 760, 764, 766, 767, 992, 1008, 1016, 1020, 1022, 1023])),
   (787184, (11, [496, 504, 508, 510, 511, 752, 760, 764, 766, 767, 1008, 1016, 1020, 1022, 1023])),
   (787192, (9, [504, 508, 510, 511, 760, 764, 766, 767, 1016, 1020, 1022, 1023])),
   (787196, (7, [508, 510, 511, 764, 766, 767, 1020, 1022, 1023])),
   (787198, (4, [510, 511, 766, 767, 1022, 1023])),
   (787199, (2, [511, 767, 1023])),
   (787200, (27, [128, 192, 224, 240, 248, 252, 254, 255, 640, 704, 736, 752, 760, 764, 766, 767, 768, 896, 960, 992, 1008, 1016, 1020, 1022, 1023])),
   (787328, (24, [896, 960, 992, 1008, 1016, 1020, 1022, 1023])),
   (787392, (23, [960, 992, 1008, 1016, 1020, 1022, 1023])),
   (787424, (22, [992, 1008, 1016, 1020, 1022, 1023])),
   (787440, (21, [1008, 1016, 1020, 1022, 1023])),
   (787448, (20, [1016, 1020, 1022, 1023])),
   (787452, (19, [1020, 1022, 1023])),
   (787454, (18, [1022, 1023])),
   (787455, (17, [1023])),
   (918400, (24, [896, 960, 992, 1008, 1016, 1020, 1022, 1023])),
   (918464, (23, [960, 992, 1008, 1016, 1020, 1022, 1023])),
   (918496, (22, [992, 1008, 1016, 1020, 1022, 1023])),
   (918512, (21, [1008, 1016, 1020, 1022, 1023])),
   (918520, (20, [1016, 1020, 1022, 1023])),
   (918524, (19, [1020, 1022, 1023])),
   (918526, (18, [1022, 1023])),
   (918527, (17, [1023])),
   (984000, (23, [960, 992, 1008, 1016, 1020, 1022, 1023])),
   (984032, (22, [992, 1008, 1016, 1020, 1022, 1023])),
   (984048, (21, [1008, 1016, 1020, 1022, 1023])),
   (984056, (20, [1016, 1020, 1022, 1023])),
   (984060, (19, [1020, 1022, 1023])),
   (984062, (18, [1022, 1023])),
   (984063, (17, [1023])),
   (1016800, (22, [992, 1008, 1016, 1020, 1022, 1023])),
   (1016816, (21, [1008, 1016, 1020, 1022, 1023])),
   (1016824, (20, [1016, 1020, 1022, 1023])),
   (1016828, (19, [1020, 1022, 1023])),
   (1016830, (18, [1022, 1023])),
   (1016831, (17, [1023])),
   (1033200, (21, [1008, 1016, 1020, 1022, 1023])),
   (1033208, (20, [1016, 1020, 1022, 1023])),
   (1033212, (19, [1020, 1022, 1023])),
   (1033214, (18, [1022, 1023])),
   (1033215, (17, [1023])),
   (1041400, (20, [1016, 1020, 1022, 1023])),
   (1041404, (19, [1020, 1022, 1023])),
   (1041406, (18, [1022, 1023])),
   (1041407, (17, [1023])),
   (1045500, (19, [1020, 1022, 1023])),
   (1045502, (18, [1022, 1023])),
   (1045503, (17, [1023])),
   (1047550, (18, [1022, 1023])),
   (1047551, (17, [1023])),
   (1048575, (17, [1023]))]

def dflt : ℕ × List ℕ := (0, [])

/-- The codes of the pairs that have a successor. -/
def PL : List ℕ := T1.map Prod.fst

/-- The class of a pair (0: no successor). -/
def clsN (p : ℕ) : ℕ := (look dflt T1 p).1

/-- The codes of the successor rows of a pair. -/
def succL (p : ℕ) : List ℕ := (look dflt T1 p).2

/-- Mt i j: the number of successors in class j of a pair of class i. -/
def Mt (i j : ℕ) : ℕ :=
  (([[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [8, 0, 2, 0, 2, 0, 0, 2, 0, 2, 0, 2, 0, 2, 2, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1],
    [9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [34, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0],
    [0, 0, 2, 0, 2, 0, 0, 2, 0, 2, 0, 2, 0, 2, 2, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1]] : List (List ℕ)).getD i []).getD j 0

/-- W c: the number of pairs of class c that have a successor. -/
def W (c : ℕ) : ℕ := ([0, 1, 2, 1, 3, 1, 1, 2, 1, 3, 1, 2, 1, 2, 2, 2, 1, 11, 10, 9, 8, 7, 6, 5, 4, 1, 2, 2] : List ℕ).getD c 0

/-- Left-nested sum f 0 + f 1 + ... + f (k-1), unfolding definitionally. -/
def sumTo : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, f => sumTo k f + f k

theorem sum_range_sumTo (f : ℕ → ℕ) (k : ℕ) : (∑ c ∈ Finset.range k, f c) = sumTo k f := by
  induction k with
  | zero => simp [sumTo]
  | succ k ih => simp [sumTo, Finset.sum_range_succ, ih]

/-- V n c: the number of walks of n + 2 rows starting with a given pair of rows of class c. -/
def V : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, i => sumTo 28 (fun c => Mt i c * V n c)

theorem V_zero (c : ℕ) : V 0 c = 1 := rfl

theorem V_succ (n i : ℕ) : V (n + 1) i = sumTo 28 (fun c => Mt i c * V n c) := rfl

theorem V_s0 (n : ℕ) : V (n + 1) 0 = 0 := by
  have h : V (n + 1) 0 = 0 + 0 * V n 0 + 0 * V n 1 + 0 * V n 2 + 0 * V n 3 + 0 * V n 4 + 0 * V n 5 + 0 * V n 6 + 0 * V n 7 + 0 * V n 8 + 0 * V n 9 + 0 * V n 10 + 0 * V n 11 + 0 * V n 12 + 0 * V n 13 + 0 * V n 14 + 0 * V n 15 + 0 * V n 16 + 0 * V n 17 + 0 * V n 18 + 0 * V n 19 + 0 * V n 20 + 0 * V n 21 + 0 * V n 22 + 0 * V n 23 + 0 * V n 24 + 0 * V n 25 + 0 * V n 26 + 0 * V n 27 := rfl
  rw [h]
  ring

theorem V_s1 (n : ℕ) : V (n + 1) 1 = 2 * V n 0 := by
  have h : V (n + 1) 1 = 0 + 2 * V n 0 + 0 * V n 1 + 0 * V n 2 + 0 * V n 3 + 0 * V n 4 + 0 * V n 5 + 0 * V n 6 + 0 * V n 7 + 0 * V n 8 + 0 * V n 9 + 0 * V n 10 + 0 * V n 11 + 0 * V n 12 + 0 * V n 13 + 0 * V n 14 + 0 * V n 15 + 0 * V n 16 + 0 * V n 17 + 0 * V n 18 + 0 * V n 19 + 0 * V n 20 + 0 * V n 21 + 0 * V n 22 + 0 * V n 23 + 0 * V n 24 + 0 * V n 25 + 0 * V n 26 + 0 * V n 27 := rfl
  rw [h]
  ring

theorem V_s2 (n : ℕ) : V (n + 1) 2 = 3 * V n 0 := by
  have h : V (n + 1) 2 = 0 + 3 * V n 0 + 0 * V n 1 + 0 * V n 2 + 0 * V n 3 + 0 * V n 4 + 0 * V n 5 + 0 * V n 6 + 0 * V n 7 + 0 * V n 8 + 0 * V n 9 + 0 * V n 10 + 0 * V n 11 + 0 * V n 12 + 0 * V n 13 + 0 * V n 14 + 0 * V n 15 + 0 * V n 16 + 0 * V n 17 + 0 * V n 18 + 0 * V n 19 + 0 * V n 20 + 0 * V n 21 + 0 * V n 22 + 0 * V n 23 + 0 * V n 24 + 0 * V n 25 + 0 * V n 26 + 0 * V n 27 := rfl
  rw [h]
  ring

theorem V_s3 (n : ℕ) : V (n + 1) 3 = 4 * V n 0 := by
  have h : V (n + 1) 3 = 0 + 4 * V n 0 + 0 * V n 1 + 0 * V n 2 + 0 * V n 3 + 0 * V n 4 + 0 * V n 5 + 0 * V n 6 + 0 * V n 7 + 0 * V n 8 + 0 * V n 9 + 0 * V n 10 + 0 * V n 11 + 0 * V n 12 + 0 * V n 13 + 0 * V n 14 + 0 * V n 15 + 0 * V n 16 + 0 * V n 17 + 0 * V n 18 + 0 * V n 19 + 0 * V n 20 + 0 * V n 21 + 0 * V n 22 + 0 * V n 23 + 0 * V n 24 + 0 * V n 25 + 0 * V n 26 + 0 * V n 27 := rfl
  rw [h]
  ring

theorem V_s4 (n : ℕ) : V (n + 1) 4 = 6 * V n 0 := by
  have h : V (n + 1) 4 = 0 + 6 * V n 0 + 0 * V n 1 + 0 * V n 2 + 0 * V n 3 + 0 * V n 4 + 0 * V n 5 + 0 * V n 6 + 0 * V n 7 + 0 * V n 8 + 0 * V n 9 + 0 * V n 10 + 0 * V n 11 + 0 * V n 12 + 0 * V n 13 + 0 * V n 14 + 0 * V n 15 + 0 * V n 16 + 0 * V n 17 + 0 * V n 18 + 0 * V n 19 + 0 * V n 20 + 0 * V n 21 + 0 * V n 22 + 0 * V n 23 + 0 * V n 24 + 0 * V n 25 + 0 * V n 26 + 0 * V n 27 := rfl
  rw [h]
  ring

theorem V_s5 (n : ℕ) : V (n + 1) 5 = 8 * V n 0 := by
  have h : V (n + 1) 5 = 0 + 8 * V n 0 + 0 * V n 1 + 0 * V n 2 + 0 * V n 3 + 0 * V n 4 + 0 * V n 5 + 0 * V n 6 + 0 * V n 7 + 0 * V n 8 + 0 * V n 9 + 0 * V n 10 + 0 * V n 11 + 0 * V n 12 + 0 * V n 13 + 0 * V n 14 + 0 * V n 15 + 0 * V n 16 + 0 * V n 17 + 0 * V n 18 + 0 * V n 19 + 0 * V n 20 + 0 * V n 21 + 0 * V n 22 + 0 * V n 23 + 0 * V n 24 + 0 * V n 25 + 0 * V n 26 + 0 * V n 27 := rfl
  rw [h]
  ring

theorem V_s6 (n : ℕ) : V (n + 1) 6 = 8 * V n 0 + 2 * V n 2 + 2 * V n 4 + 2 * V n 7 + 2 * V n 9 + 2 * V n 11 + 2 * V n 13 + 2 * V n 14 + 2 * V n 15 + V n 17 + V n 18 + V n 19 + V n 20 + V n 21 + V n 22 + V n 23 + V n 24 + V n 27 := by
  have h : V (n + 1) 6 = 0 + 8 * V n 0 + 0 * V n 1 + 2 * V n 2 + 0 * V n 3 + 2 * V n 4 + 0 * V n 5 + 0 * V n 6 + 2 * V n 7 + 0 * V n 8 + 2 * V n 9 + 0 * V n 10 + 2 * V n 11 + 0 * V n 12 + 2 * V n 13 + 2 * V n 14 + 2 * V n 15 + 0 * V n 16 + 1 * V n 17 + 1 * V n 18 + 1 * V n 19 + 1 * V n 20 + 1 * V n 21 + 1 * V n 22 + 1 * V n 23 + 1 * V n 24 + 0 * V n 25 + 0 * V n 26 + 1 * V n 27 := rfl
  rw [h]
  ring

theorem V_s7 (n : ℕ) : V (n + 1) 7 = 9 * V n 0 := by
  have h : V (n + 1) 7 = 0 + 9 * V n 0 + 0 * V n 1 + 0 * V n 2 + 0 * V n 3 + 0 * V n 4 + 0 * V n 5 + 0 * V n 6 + 0 * V n 7 + 0 * V n 8 + 0 * V n 9 + 0 * V n 10 + 0 * V n 11 + 0 * V n 12 + 0 * V n 13 + 0 * V n 14 + 0 * V n 15 + 0 * V n 16 + 0 * V n 17 + 0 * V n 18 + 0 * V n 19 + 0 * V n 20 + 0 * V n 21 + 0 * V n 22 + 0 * V n 23 + 0 * V n 24 + 0 * V n 25 + 0 * V n 26 + 0 * V n 27 := rfl
  rw [h]
  ring

theorem V_s8 (n : ℕ) : V (n + 1) 8 = 10 * V n 0 := by
  have h : V (n + 1) 8 = 0 + 10 * V n 0 + 0 * V n 1 + 0 * V n 2 + 0 * V n 3 + 0 * V n 4 + 0 * V n 5 + 0 * V n 6 + 0 * V n 7 + 0 * V n 8 + 0 * V n 9 + 0 * V n 10 + 0 * V n 11 + 0 * V n 12 + 0 * V n 13 + 0 * V n 14 + 0 * V n 15 + 0 * V n 16 + 0 * V n 17 + 0 * V n 18 + 0 * V n 19 + 0 * V n 20 + 0 * V n 21 + 0 * V n 22 + 0 * V n 23 + 0 * V n 24 + 0 * V n 25 + 0 * V n 26 + 0 * V n 27 := rfl
  rw [h]
  ring

theorem V_s9 (n : ℕ) : V (n + 1) 9 = 12 * V n 0 := by
  have h : V (n + 1) 9 = 0 + 12 * V n 0 + 0 * V n 1 + 0 * V n 2 + 0 * V n 3 + 0 * V n 4 + 0 * V n 5 + 0 * V n 6 + 0 * V n 7 + 0 * V n 8 + 0 * V n 9 + 0 * V n 10 + 0 * V n 11 + 0 * V n 12 + 0 * V n 13 + 0 * V n 14 + 0 * V n 15 + 0 * V n 16 + 0 * V n 17 + 0 * V n 18 + 0 * V n 19 + 0 * V n 20 + 0 * V n 21 + 0 * V n 22 + 0 * V n 23 + 0 * V n 24 + 0 * V n 25 + 0 * V n 26 + 0 * V n 27 := rfl
  rw [h]
  ring

theorem V_s10 (n : ℕ) : V (n + 1) 10 = 14 * V n 0 := by
  have h : V (n + 1) 10 = 0 + 14 * V n 0 + 0 * V n 1 + 0 * V n 2 + 0 * V n 3 + 0 * V n 4 + 0 * V n 5 + 0 * V n 6 + 0 * V n 7 + 0 * V n 8 + 0 * V n 9 + 0 * V n 10 + 0 * V n 11 + 0 * V n 12 + 0 * V n 13 + 0 * V n 14 + 0 * V n 15 + 0 * V n 16 + 0 * V n 17 + 0 * V n 18 + 0 * V n 19 + 0 * V n 20 + 0 * V n 21 + 0 * V n 22 + 0 * V n 23 + 0 * V n 24 + 0 * V n 25 + 0 * V n 26 + 0 * V n 27 := rfl
  rw [h]
  ring

theorem V_s11 (n : ℕ) : V (n + 1) 11 = 15 * V n 0 := by
  have h : V (n + 1) 11 = 0 + 15 * V n 0 + 0 * V n 1 + 0 * V n 2 + 0 * V n 3 + 0 * V n 4 + 0 * V n 5 + 0 * V n 6 + 0 * V n 7 + 0 * V n 8 + 0 * V n 9 + 0 * V n 10 + 0 * V n 11 + 0 * V n 12 + 0 * V n 13 + 0 * V n 14 + 0 * V n 15 + 0 * V n 16 + 0 * V n 17 + 0 * V n 18 + 0 * V n 19 + 0 * V n 20 + 0 * V n 21 + 0 * V n 22 + 0 * V n 23 + 0 * V n 24 + 0 * V n 25 + 0 * V n 26 + 0 * V n 27 := rfl
  rw [h]
  ring

theorem V_s12 (n : ℕ) : V (n + 1) 12 = 16 * V n 0 := by
  have h : V (n + 1) 12 = 0 + 16 * V n 0 + 0 * V n 1 + 0 * V n 2 + 0 * V n 3 + 0 * V n 4 + 0 * V n 5 + 0 * V n 6 + 0 * V n 7 + 0 * V n 8 + 0 * V n 9 + 0 * V n 10 + 0 * V n 11 + 0 * V n 12 + 0 * V n 13 + 0 * V n 14 + 0 * V n 15 + 0 * V n 16 + 0 * V n 17 + 0 * V n 18 + 0 * V n 19 + 0 * V n 20 + 0 * V n 21 + 0 * V n 22 + 0 * V n 23 + 0 * V n 24 + 0 * V n 25 + 0 * V n 26 + 0 * V n 27 := rfl
  rw [h]
  ring

theorem V_s13 (n : ℕ) : V (n + 1) 13 = 18 * V n 0 := by
  have h : V (n + 1) 13 = 0 + 18 * V n 0 + 0 * V n 1 + 0 * V n 2 + 0 * V n 3 + 0 * V n 4 + 0 * V n 5 + 0 * V n 6 + 0 * V n 7 + 0 * V n 8 + 0 * V n 9 + 0 * V n 10 + 0 * V n 11 + 0 * V n 12 + 0 * V n 13 + 0 * V n 14 + 0 * V n 15 + 0 * V n 16 + 0 * V n 17 + 0 * V n 18 + 0 * V n 19 + 0 * V n 20 + 0 * V n 21 + 0 * V n 22 + 0 * V n 23 + 0 * V n 24 + 0 * V n 25 + 0 * V n 26 + 0 * V n 27 := rfl
  rw [h]
  ring

theorem V_s14 (n : ℕ) : V (n + 1) 14 = 21 * V n 0 := by
  have h : V (n + 1) 14 = 0 + 21 * V n 0 + 0 * V n 1 + 0 * V n 2 + 0 * V n 3 + 0 * V n 4 + 0 * V n 5 + 0 * V n 6 + 0 * V n 7 + 0 * V n 8 + 0 * V n 9 + 0 * V n 10 + 0 * V n 11 + 0 * V n 12 + 0 * V n 13 + 0 * V n 14 + 0 * V n 15 + 0 * V n 16 + 0 * V n 17 + 0 * V n 18 + 0 * V n 19 + 0 * V n 20 + 0 * V n 21 + 0 * V n 22 + 0 * V n 23 + 0 * V n 24 + 0 * V n 25 + 0 * V n 26 + 0 * V n 27 := rfl
  rw [h]
  ring

theorem V_s15 (n : ℕ) : V (n + 1) 15 = 24 * V n 0 := by
  have h : V (n + 1) 15 = 0 + 24 * V n 0 + 0 * V n 1 + 0 * V n 2 + 0 * V n 3 + 0 * V n 4 + 0 * V n 5 + 0 * V n 6 + 0 * V n 7 + 0 * V n 8 + 0 * V n 9 + 0 * V n 10 + 0 * V n 11 + 0 * V n 12 + 0 * V n 13 + 0 * V n 14 + 0 * V n 15 + 0 * V n 16 + 0 * V n 17 + 0 * V n 18 + 0 * V n 19 + 0 * V n 20 + 0 * V n 21 + 0 * V n 22 + 0 * V n 23 + 0 * V n 24 + 0 * V n 25 + 0 * V n 26 + 0 * V n 27 := rfl
  rw [h]
  ring

theorem V_s16 (n : ℕ) : V (n + 1) 16 = 34 * V n 0 := by
  have h : V (n + 1) 16 = 0 + 34 * V n 0 + 0 * V n 1 + 0 * V n 2 + 0 * V n 3 + 0 * V n 4 + 0 * V n 5 + 0 * V n 6 + 0 * V n 7 + 0 * V n 8 + 0 * V n 9 + 0 * V n 10 + 0 * V n 11 + 0 * V n 12 + 0 * V n 13 + 0 * V n 14 + 0 * V n 15 + 0 * V n 16 + 0 * V n 17 + 0 * V n 18 + 0 * V n 19 + 0 * V n 20 + 0 * V n 21 + 0 * V n 22 + 0 * V n 23 + 0 * V n 24 + 0 * V n 25 + 0 * V n 26 + 0 * V n 27 := rfl
  rw [h]
  ring

theorem V_s17 (n : ℕ) : V (n + 1) 17 = V n 17 := by
  have h : V (n + 1) 17 = 0 + 0 * V n 0 + 0 * V n 1 + 0 * V n 2 + 0 * V n 3 + 0 * V n 4 + 0 * V n 5 + 0 * V n 6 + 0 * V n 7 + 0 * V n 8 + 0 * V n 9 + 0 * V n 10 + 0 * V n 11 + 0 * V n 12 + 0 * V n 13 + 0 * V n 14 + 0 * V n 15 + 0 * V n 16 + 1 * V n 17 + 0 * V n 18 + 0 * V n 19 + 0 * V n 20 + 0 * V n 21 + 0 * V n 22 + 0 * V n 23 + 0 * V n 24 + 0 * V n 25 + 0 * V n 26 + 0 * V n 27 := rfl
  rw [h]
  ring

theorem V_s18 (n : ℕ) : V (n + 1) 18 = V n 17 + V n 18 := by
  have h : V (n + 1) 18 = 0 + 0 * V n 0 + 0 * V n 1 + 0 * V n 2 + 0 * V n 3 + 0 * V n 4 + 0 * V n 5 + 0 * V n 6 + 0 * V n 7 + 0 * V n 8 + 0 * V n 9 + 0 * V n 10 + 0 * V n 11 + 0 * V n 12 + 0 * V n 13 + 0 * V n 14 + 0 * V n 15 + 0 * V n 16 + 1 * V n 17 + 1 * V n 18 + 0 * V n 19 + 0 * V n 20 + 0 * V n 21 + 0 * V n 22 + 0 * V n 23 + 0 * V n 24 + 0 * V n 25 + 0 * V n 26 + 0 * V n 27 := rfl
  rw [h]
  ring

theorem V_s19 (n : ℕ) : V (n + 1) 19 = V n 17 + V n 18 + V n 19 := by
  have h : V (n + 1) 19 = 0 + 0 * V n 0 + 0 * V n 1 + 0 * V n 2 + 0 * V n 3 + 0 * V n 4 + 0 * V n 5 + 0 * V n 6 + 0 * V n 7 + 0 * V n 8 + 0 * V n 9 + 0 * V n 10 + 0 * V n 11 + 0 * V n 12 + 0 * V n 13 + 0 * V n 14 + 0 * V n 15 + 0 * V n 16 + 1 * V n 17 + 1 * V n 18 + 1 * V n 19 + 0 * V n 20 + 0 * V n 21 + 0 * V n 22 + 0 * V n 23 + 0 * V n 24 + 0 * V n 25 + 0 * V n 26 + 0 * V n 27 := rfl
  rw [h]
  ring

theorem V_s20 (n : ℕ) : V (n + 1) 20 = V n 17 + V n 18 + V n 19 + V n 20 := by
  have h : V (n + 1) 20 = 0 + 0 * V n 0 + 0 * V n 1 + 0 * V n 2 + 0 * V n 3 + 0 * V n 4 + 0 * V n 5 + 0 * V n 6 + 0 * V n 7 + 0 * V n 8 + 0 * V n 9 + 0 * V n 10 + 0 * V n 11 + 0 * V n 12 + 0 * V n 13 + 0 * V n 14 + 0 * V n 15 + 0 * V n 16 + 1 * V n 17 + 1 * V n 18 + 1 * V n 19 + 1 * V n 20 + 0 * V n 21 + 0 * V n 22 + 0 * V n 23 + 0 * V n 24 + 0 * V n 25 + 0 * V n 26 + 0 * V n 27 := rfl
  rw [h]
  ring

theorem V_s21 (n : ℕ) : V (n + 1) 21 = V n 17 + V n 18 + V n 19 + V n 20 + V n 21 := by
  have h : V (n + 1) 21 = 0 + 0 * V n 0 + 0 * V n 1 + 0 * V n 2 + 0 * V n 3 + 0 * V n 4 + 0 * V n 5 + 0 * V n 6 + 0 * V n 7 + 0 * V n 8 + 0 * V n 9 + 0 * V n 10 + 0 * V n 11 + 0 * V n 12 + 0 * V n 13 + 0 * V n 14 + 0 * V n 15 + 0 * V n 16 + 1 * V n 17 + 1 * V n 18 + 1 * V n 19 + 1 * V n 20 + 1 * V n 21 + 0 * V n 22 + 0 * V n 23 + 0 * V n 24 + 0 * V n 25 + 0 * V n 26 + 0 * V n 27 := rfl
  rw [h]
  ring

theorem V_s22 (n : ℕ) : V (n + 1) 22 = V n 17 + V n 18 + V n 19 + V n 20 + V n 21 + V n 22 := by
  have h : V (n + 1) 22 = 0 + 0 * V n 0 + 0 * V n 1 + 0 * V n 2 + 0 * V n 3 + 0 * V n 4 + 0 * V n 5 + 0 * V n 6 + 0 * V n 7 + 0 * V n 8 + 0 * V n 9 + 0 * V n 10 + 0 * V n 11 + 0 * V n 12 + 0 * V n 13 + 0 * V n 14 + 0 * V n 15 + 0 * V n 16 + 1 * V n 17 + 1 * V n 18 + 1 * V n 19 + 1 * V n 20 + 1 * V n 21 + 1 * V n 22 + 0 * V n 23 + 0 * V n 24 + 0 * V n 25 + 0 * V n 26 + 0 * V n 27 := rfl
  rw [h]
  ring

theorem V_s23 (n : ℕ) : V (n + 1) 23 = V n 17 + V n 18 + V n 19 + V n 20 + V n 21 + V n 22 + V n 23 := by
  have h : V (n + 1) 23 = 0 + 0 * V n 0 + 0 * V n 1 + 0 * V n 2 + 0 * V n 3 + 0 * V n 4 + 0 * V n 5 + 0 * V n 6 + 0 * V n 7 + 0 * V n 8 + 0 * V n 9 + 0 * V n 10 + 0 * V n 11 + 0 * V n 12 + 0 * V n 13 + 0 * V n 14 + 0 * V n 15 + 0 * V n 16 + 1 * V n 17 + 1 * V n 18 + 1 * V n 19 + 1 * V n 20 + 1 * V n 21 + 1 * V n 22 + 1 * V n 23 + 0 * V n 24 + 0 * V n 25 + 0 * V n 26 + 0 * V n 27 := rfl
  rw [h]
  ring

theorem V_s24 (n : ℕ) : V (n + 1) 24 = V n 17 + V n 18 + V n 19 + V n 20 + V n 21 + V n 22 + V n 23 + V n 24 := by
  have h : V (n + 1) 24 = 0 + 0 * V n 0 + 0 * V n 1 + 0 * V n 2 + 0 * V n 3 + 0 * V n 4 + 0 * V n 5 + 0 * V n 6 + 0 * V n 7 + 0 * V n 8 + 0 * V n 9 + 0 * V n 10 + 0 * V n 11 + 0 * V n 12 + 0 * V n 13 + 0 * V n 14 + 0 * V n 15 + 0 * V n 16 + 1 * V n 17 + 1 * V n 18 + 1 * V n 19 + 1 * V n 20 + 1 * V n 21 + 1 * V n 22 + 1 * V n 23 + 1 * V n 24 + 0 * V n 25 + 0 * V n 26 + 0 * V n 27 := rfl
  rw [h]
  ring

theorem V_s25 (n : ℕ) : V (n + 1) 25 = V n 17 + V n 18 + V n 19 + V n 20 + V n 21 + V n 22 + V n 23 + V n 24 + V n 25 + V n 26 + V n 27 := by
  have h : V (n + 1) 25 = 0 + 0 * V n 0 + 0 * V n 1 + 0 * V n 2 + 0 * V n 3 + 0 * V n 4 + 0 * V n 5 + 0 * V n 6 + 0 * V n 7 + 0 * V n 8 + 0 * V n 9 + 0 * V n 10 + 0 * V n 11 + 0 * V n 12 + 0 * V n 13 + 0 * V n 14 + 0 * V n 15 + 0 * V n 16 + 1 * V n 17 + 1 * V n 18 + 1 * V n 19 + 1 * V n 20 + 1 * V n 21 + 1 * V n 22 + 1 * V n 23 + 1 * V n 24 + 1 * V n 25 + 1 * V n 26 + 1 * V n 27 := rfl
  rw [h]
  ring

theorem V_s26 (n : ℕ) : V (n + 1) 26 = V n 1 + V n 3 + V n 4 + V n 5 + V n 6 + V n 8 + V n 9 + V n 10 + V n 12 + V n 16 + V n 17 + V n 18 + V n 19 + V n 20 + V n 21 + V n 22 + V n 23 + V n 24 + V n 26 := by
  have h : V (n + 1) 26 = 0 + 0 * V n 0 + 1 * V n 1 + 0 * V n 2 + 1 * V n 3 + 1 * V n 4 + 1 * V n 5 + 1 * V n 6 + 0 * V n 7 + 1 * V n 8 + 1 * V n 9 + 1 * V n 10 + 0 * V n 11 + 1 * V n 12 + 0 * V n 13 + 0 * V n 14 + 0 * V n 15 + 1 * V n 16 + 1 * V n 17 + 1 * V n 18 + 1 * V n 19 + 1 * V n 20 + 1 * V n 21 + 1 * V n 22 + 1 * V n 23 + 1 * V n 24 + 0 * V n 25 + 1 * V n 26 + 0 * V n 27 := rfl
  rw [h]
  ring

theorem V_s27 (n : ℕ) : V (n + 1) 27 = 2 * V n 2 + 2 * V n 4 + 2 * V n 7 + 2 * V n 9 + 2 * V n 11 + 2 * V n 13 + 2 * V n 14 + 2 * V n 15 + V n 17 + V n 18 + V n 19 + V n 20 + V n 21 + V n 22 + V n 23 + V n 24 + V n 27 := by
  have h : V (n + 1) 27 = 0 + 0 * V n 0 + 0 * V n 1 + 2 * V n 2 + 0 * V n 3 + 2 * V n 4 + 0 * V n 5 + 0 * V n 6 + 2 * V n 7 + 0 * V n 8 + 2 * V n 9 + 0 * V n 10 + 2 * V n 11 + 0 * V n 12 + 2 * V n 13 + 2 * V n 14 + 2 * V n 15 + 0 * V n 16 + 1 * V n 17 + 1 * V n 18 + 1 * V n 19 + 1 * V n 20 + 1 * V n 21 + 1 * V n 22 + 1 * V n 23 + 1 * V n 24 + 0 * V n 25 + 0 * V n 26 + 1 * V n 27 := rfl
  rw [h]
  ring

/-- U n: the number of arrays with n + 2 rows (for n ≥ 1). -/
def U (n : ℕ) : ℕ := sumTo 28 (fun c => W c * V n c)

theorem up0 (n : ℕ) : U n = V n 1 + 2 * V n 2 + V n 3 + 3 * V n 4 + V n 5 + V n 6 + 2 * V n 7 + V n 8 + 3 * V n 9 + V n 10 + 2 * V n 11 + V n 12 + 2 * V n 13 + 2 * V n 14 + 2 * V n 15 + V n 16 + 11 * V n 17 + 10 * V n 18 + 9 * V n 19 + 8 * V n 20 + 7 * V n 21 + 6 * V n 22 + 5 * V n 23 + 4 * V n 24 + V n 25 + 2 * V n 26 + 2 * V n 27 := by
  have h : U n = 0 + 0 * V n 0 + 1 * V n 1 + 2 * V n 2 + 1 * V n 3 + 3 * V n 4 + 1 * V n 5 + 1 * V n 6 + 2 * V n 7 + 1 * V n 8 + 3 * V n 9 + 1 * V n 10 + 2 * V n 11 + 1 * V n 12 + 2 * V n 13 + 2 * V n 14 + 2 * V n 15 + 1 * V n 16 + 11 * V n 17 + 10 * V n 18 + 9 * V n 19 + 8 * V n 20 + 7 * V n 21 + 6 * V n 22 + 5 * V n 23 + 4 * V n 24 + 1 * V n 25 + 2 * V n 26 + 2 * V n 27 := rfl
  rw [h]
  ring

theorem up1 (n : ℕ) : U (n + 1) = 330 * V n 0 + 2 * V n 1 + 6 * V n 2 + 2 * V n 3 + 8 * V n 4 + 2 * V n 5 + 2 * V n 6 + 6 * V n 7 + 2 * V n 8 + 8 * V n 9 + 2 * V n 10 + 6 * V n 11 + 2 * V n 12 + 6 * V n 13 + 6 * V n 14 + 6 * V n 15 + 2 * V n 16 + 66 * V n 17 + 55 * V n 18 + 45 * V n 19 + 36 * V n 20 + 28 * V n 21 + 21 * V n 22 + 15 * V n 23 + 10 * V n 24 + V n 25 + 3 * V n 26 + 4 * V n 27 := by
  rw [up0 (n + 1)]
  simp only [V_s1, V_s2, V_s3, V_s4, V_s5, V_s6, V_s7, V_s8, V_s9, V_s10, V_s11, V_s12, V_s13, V_s14, V_s15, V_s16, V_s17, V_s18, V_s19, V_s20, V_s21, V_s22, V_s23, V_s24, V_s25, V_s26, V_s27]
  ring

theorem up2 (n : ℕ) : U (n + 2) = 876 * V n 0 + 3 * V n 1 + 12 * V n 2 + 3 * V n 3 + 15 * V n 4 + 3 * V n 5 + 3 * V n 6 + 12 * V n 7 + 3 * V n 8 + 15 * V n 9 + 3 * V n 10 + 12 * V n 11 + 3 * V n 12 + 12 * V n 13 + 12 * V n 14 + 12 * V n 15 + 3 * V n 16 + 286 * V n 17 + 220 * V n 18 + 165 * V n 19 + 120 * V n 20 + 84 * V n 21 + 56 * V n 22 + 35 * V n 23 + 20 * V n 24 + V n 25 + 4 * V n 26 + 7 * V n 27 := by
  rw [show n + 2 = (n + 1) + 1 by omega, up1 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s4, V_s5, V_s6, V_s7, V_s8, V_s9, V_s10, V_s11, V_s12, V_s13, V_s14, V_s15, V_s16, V_s17, V_s18, V_s19, V_s20, V_s21, V_s22, V_s23, V_s24, V_s25, V_s26, V_s27]
  ring

theorem up3 (n : ℕ) : U (n + 3) = 1638 * V n 0 + 4 * V n 1 + 20 * V n 2 + 4 * V n 3 + 24 * V n 4 + 4 * V n 5 + 4 * V n 6 + 20 * V n 7 + 4 * V n 8 + 24 * V n 9 + 4 * V n 10 + 20 * V n 11 + 4 * V n 12 + 20 * V n 13 + 20 * V n 14 + 20 * V n 15 + 4 * V n 16 + 1001 * V n 17 + 715 * V n 18 + 495 * V n 19 + 330 * V n 20 + 210 * V n 21 + 126 * V n 22 + 70 * V n 23 + 35 * V n 24 + V n 25 + 5 * V n 26 + 11 * V n 27 := by
  rw [show n + 3 = (n + 1) + 2 by omega, up2 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s4, V_s5, V_s6, V_s7, V_s8, V_s9, V_s10, V_s11, V_s12, V_s13, V_s14, V_s15, V_s16, V_s17, V_s18, V_s19, V_s20, V_s21, V_s22, V_s23, V_s24, V_s25, V_s26, V_s27]
  ring

theorem up4 (n : ℕ) : U (n + 4) = 2616 * V n 0 + 5 * V n 1 + 30 * V n 2 + 5 * V n 3 + 35 * V n 4 + 5 * V n 5 + 5 * V n 6 + 30 * V n 7 + 5 * V n 8 + 35 * V n 9 + 5 * V n 10 + 30 * V n 11 + 5 * V n 12 + 30 * V n 13 + 30 * V n 14 + 30 * V n 15 + 5 * V n 16 + 3003 * V n 17 + 2002 * V n 18 + 1287 * V n 19 + 792 * V n 20 + 462 * V n 21 + 252 * V n 22 + 126 * V n 23 + 56 * V n 24 + V n 25 + 6 * V n 26 + 16 * V n 27 := by
  rw [show n + 4 = (n + 1) + 3 by omega, up3 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s4, V_s5, V_s6, V_s7, V_s8, V_s9, V_s10, V_s11, V_s12, V_s13, V_s14, V_s15, V_s16, V_s17, V_s18, V_s19, V_s20, V_s21, V_s22, V_s23, V_s24, V_s25, V_s26, V_s27]
  ring

theorem up5 (n : ℕ) : U (n + 5) = 3810 * V n 0 + 6 * V n 1 + 42 * V n 2 + 6 * V n 3 + 48 * V n 4 + 6 * V n 5 + 6 * V n 6 + 42 * V n 7 + 6 * V n 8 + 48 * V n 9 + 6 * V n 10 + 42 * V n 11 + 6 * V n 12 + 42 * V n 13 + 42 * V n 14 + 42 * V n 15 + 6 * V n 16 + 8008 * V n 17 + 5005 * V n 18 + 3003 * V n 19 + 1716 * V n 20 + 924 * V n 21 + 462 * V n 22 + 210 * V n 23 + 84 * V n 24 + V n 25 + 7 * V n 26 + 22 * V n 27 := by
  rw [show n + 5 = (n + 1) + 4 by omega, up4 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s4, V_s5, V_s6, V_s7, V_s8, V_s9, V_s10, V_s11, V_s12, V_s13, V_s14, V_s15, V_s16, V_s17, V_s18, V_s19, V_s20, V_s21, V_s22, V_s23, V_s24, V_s25, V_s26, V_s27]
  ring

theorem up6 (n : ℕ) : U (n + 6) = 5220 * V n 0 + 7 * V n 1 + 56 * V n 2 + 7 * V n 3 + 63 * V n 4 + 7 * V n 5 + 7 * V n 6 + 56 * V n 7 + 7 * V n 8 + 63 * V n 9 + 7 * V n 10 + 56 * V n 11 + 7 * V n 12 + 56 * V n 13 + 56 * V n 14 + 56 * V n 15 + 7 * V n 16 + 19448 * V n 17 + 11440 * V n 18 + 6435 * V n 19 + 3432 * V n 20 + 1716 * V n 21 + 792 * V n 22 + 330 * V n 23 + 120 * V n 24 + V n 25 + 8 * V n 26 + 29 * V n 27 := by
  rw [show n + 6 = (n + 1) + 5 by omega, up5 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s4, V_s5, V_s6, V_s7, V_s8, V_s9, V_s10, V_s11, V_s12, V_s13, V_s14, V_s15, V_s16, V_s17, V_s18, V_s19, V_s20, V_s21, V_s22, V_s23, V_s24, V_s25, V_s26, V_s27]
  ring

theorem up7 (n : ℕ) : U (n + 7) = 6846 * V n 0 + 8 * V n 1 + 72 * V n 2 + 8 * V n 3 + 80 * V n 4 + 8 * V n 5 + 8 * V n 6 + 72 * V n 7 + 8 * V n 8 + 80 * V n 9 + 8 * V n 10 + 72 * V n 11 + 8 * V n 12 + 72 * V n 13 + 72 * V n 14 + 72 * V n 15 + 8 * V n 16 + 43758 * V n 17 + 24310 * V n 18 + 12870 * V n 19 + 6435 * V n 20 + 3003 * V n 21 + 1287 * V n 22 + 495 * V n 23 + 165 * V n 24 + V n 25 + 9 * V n 26 + 37 * V n 27 := by
  rw [show n + 7 = (n + 1) + 6 by omega, up6 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s4, V_s5, V_s6, V_s7, V_s8, V_s9, V_s10, V_s11, V_s12, V_s13, V_s14, V_s15, V_s16, V_s17, V_s18, V_s19, V_s20, V_s21, V_s22, V_s23, V_s24, V_s25, V_s26, V_s27]
  ring

theorem up8 (n : ℕ) : U (n + 8) = 8688 * V n 0 + 9 * V n 1 + 90 * V n 2 + 9 * V n 3 + 99 * V n 4 + 9 * V n 5 + 9 * V n 6 + 90 * V n 7 + 9 * V n 8 + 99 * V n 9 + 9 * V n 10 + 90 * V n 11 + 9 * V n 12 + 90 * V n 13 + 90 * V n 14 + 90 * V n 15 + 9 * V n 16 + 92378 * V n 17 + 48620 * V n 18 + 24310 * V n 19 + 11440 * V n 20 + 5005 * V n 21 + 2002 * V n 22 + 715 * V n 23 + 220 * V n 24 + V n 25 + 10 * V n 26 + 46 * V n 27 := by
  rw [show n + 8 = (n + 1) + 7 by omega, up7 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s4, V_s5, V_s6, V_s7, V_s8, V_s9, V_s10, V_s11, V_s12, V_s13, V_s14, V_s15, V_s16, V_s17, V_s18, V_s19, V_s20, V_s21, V_s22, V_s23, V_s24, V_s25, V_s26, V_s27]
  ring

theorem up9 (n : ℕ) : U (n + 9) = 10746 * V n 0 + 10 * V n 1 + 110 * V n 2 + 10 * V n 3 + 120 * V n 4 + 10 * V n 5 + 10 * V n 6 + 110 * V n 7 + 10 * V n 8 + 120 * V n 9 + 10 * V n 10 + 110 * V n 11 + 10 * V n 12 + 110 * V n 13 + 110 * V n 14 + 110 * V n 15 + 10 * V n 16 + 184756 * V n 17 + 92378 * V n 18 + 43758 * V n 19 + 19448 * V n 20 + 8008 * V n 21 + 3003 * V n 22 + 1001 * V n 23 + 286 * V n 24 + V n 25 + 11 * V n 26 + 56 * V n 27 := by
  rw [show n + 9 = (n + 1) + 8 by omega, up8 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s4, V_s5, V_s6, V_s7, V_s8, V_s9, V_s10, V_s11, V_s12, V_s13, V_s14, V_s15, V_s16, V_s17, V_s18, V_s19, V_s20, V_s21, V_s22, V_s23, V_s24, V_s25, V_s26, V_s27]
  ring

theorem up10 (n : ℕ) : U (n + 10) = 13020 * V n 0 + 11 * V n 1 + 132 * V n 2 + 11 * V n 3 + 143 * V n 4 + 11 * V n 5 + 11 * V n 6 + 132 * V n 7 + 11 * V n 8 + 143 * V n 9 + 11 * V n 10 + 132 * V n 11 + 11 * V n 12 + 132 * V n 13 + 132 * V n 14 + 132 * V n 15 + 11 * V n 16 + 352716 * V n 17 + 167960 * V n 18 + 75582 * V n 19 + 31824 * V n 20 + 12376 * V n 21 + 4368 * V n 22 + 1365 * V n 23 + 364 * V n 24 + V n 25 + 12 * V n 26 + 67 * V n 27 := by
  rw [show n + 10 = (n + 1) + 9 by omega, up9 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s4, V_s5, V_s6, V_s7, V_s8, V_s9, V_s10, V_s11, V_s12, V_s13, V_s14, V_s15, V_s16, V_s17, V_s18, V_s19, V_s20, V_s21, V_s22, V_s23, V_s24, V_s25, V_s26, V_s27]
  ring

theorem up11 (n : ℕ) : U (n + 11) = 15510 * V n 0 + 12 * V n 1 + 156 * V n 2 + 12 * V n 3 + 168 * V n 4 + 12 * V n 5 + 12 * V n 6 + 156 * V n 7 + 12 * V n 8 + 168 * V n 9 + 12 * V n 10 + 156 * V n 11 + 12 * V n 12 + 156 * V n 13 + 156 * V n 14 + 156 * V n 15 + 12 * V n 16 + 646646 * V n 17 + 293930 * V n 18 + 125970 * V n 19 + 50388 * V n 20 + 18564 * V n 21 + 6188 * V n 22 + 1820 * V n 23 + 455 * V n 24 + V n 25 + 13 * V n 26 + 79 * V n 27 := by
  rw [show n + 11 = (n + 1) + 10 by omega, up10 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s4, V_s5, V_s6, V_s7, V_s8, V_s9, V_s10, V_s11, V_s12, V_s13, V_s14, V_s15, V_s16, V_s17, V_s18, V_s19, V_s20, V_s21, V_s22, V_s23, V_s24, V_s25, V_s26, V_s27]
  ring

theorem up12 (n : ℕ) : U (n + 12) = 18216 * V n 0 + 13 * V n 1 + 182 * V n 2 + 13 * V n 3 + 195 * V n 4 + 13 * V n 5 + 13 * V n 6 + 182 * V n 7 + 13 * V n 8 + 195 * V n 9 + 13 * V n 10 + 182 * V n 11 + 13 * V n 12 + 182 * V n 13 + 182 * V n 14 + 182 * V n 15 + 13 * V n 16 + 1144066 * V n 17 + 497420 * V n 18 + 203490 * V n 19 + 77520 * V n 20 + 27132 * V n 21 + 8568 * V n 22 + 2380 * V n 23 + 560 * V n 24 + V n 25 + 14 * V n 26 + 92 * V n 27 := by
  rw [show n + 12 = (n + 1) + 11 by omega, up11 (n + 1)]
  simp only [V_s0, V_s1, V_s2, V_s3, V_s4, V_s5, V_s6, V_s7, V_s8, V_s9, V_s10, V_s11, V_s12, V_s13, V_s14, V_s15, V_s16, V_s17, V_s18, V_s19, V_s20, V_s21, V_s22, V_s23, V_s24, V_s25, V_s26, V_s27]
  ring

theorem list_regroup (C : ℕ) (f g : ℕ → ℕ) : ∀ L : List ℕ, (∀ x ∈ L, f x < C) →
    (L.map (fun x => g (f x))).sum = ∑ c ∈ Finset.range C, L.countP (fun x => decide (f x = c)) * g c
  | [], _ => by simp
  | x :: L, h => by
    have ih := list_regroup C f g L (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx : f x < C := h x (by simp)
    have e : ∀ c, (x :: L).countP (fun x => decide (f x = c)) =
        L.countP (fun x => decide (f x = c)) + if f x = c then 1 else 0 := by
      intro c
      simp [List.countP_cons]
    have e2 : (∑ c ∈ Finset.range C, (if f x = c then 1 else 0) * g c) = g (f x) := by simp [hx]
    rw [List.map_cons, List.sum_cons, ih]
    simp only [e, add_mul, Finset.sum_add_distrib]
    rw [e2]
    ring

theorem sum_via_code {α : Type} [Fintype α] [DecidableEq α] (code : α → ℕ) (dc : ℕ → α)
    (hd : ∀ u, dc (code u) = u) (P : α → Prop) [DecidablePred P] (L : List ℕ) (hn : L.Nodup)
    (h1 : ∀ u, P u → code u ∈ L) (h2 : ∀ x ∈ L, P (dc x) ∧ code (dc x) = x) (g : ℕ → ℕ) :
    (∑ u : α, if P u then g (code u) else 0) = (L.map g).sum := by
  rw [← List.sum_toFinset g hn, ← Finset.sum_filter]
  refine Finset.sum_nbij' code dc ?_ ?_ ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu
    exact List.mem_toFinset.mpr (h1 u hu.2)
  · intro x hx
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (h2 x (List.mem_toFinset.mp hx)).1⟩
  · intro u _
    exact hd u
  · intro x hx
    exact (h2 x (List.mem_toFinset.mp hx)).2
  · intro u _
    rfl

/-- The last columns of the column search: given columns 5 and 6 and the codes ra, rb, rc of the first seven
entries of the three rows, every choice of columns 7, 8, 9 that passes its windows gives a third row in the table. -/
def Tail0 (a5 b5 c5 a6 b6 c6 : Fin 2) (ra rb rc : ℕ) : Prop :=
    ∀ a7 b7 c7 : Fin 2, (Lex3 a5 a6 a7 b5 b6 b7 ∧ Lex3 b5 b6 b7 c5 c6 c7 ∧ Lex3 a5 b5 c5 a6 b6 c6 ∧ Lex3 a6 b6 c6 a7 b7 c7) →
    ∀ a8 b8 c8 : Fin 2, (Lex3 a6 a7 a8 b6 b7 b8 ∧ Lex3 b6 b7 b8 c6 c7 c8 ∧ Lex3 a6 b6 c6 a7 b7 c7 ∧ Lex3 a7 b7 c7 a8 b8 c8) →
    ∀ a9 b9 c9 : Fin 2, (Lex3 a7 a8 a9 b7 b8 b9 ∧ Lex3 b7 b8 b9 c7 c8 c9 ∧ Lex3 a7 b7 c7 a8 b8 c8 ∧ Lex3 a8 b8 c8 a9 b9 c9) →
    (rc + 128 * (c7 : ℕ) + 256 * (c8 : ℕ) + 512 * (c9 : ℕ)) ∈ succL ((ra + 128 * (a7 : ℕ) + 256 * (a8 : ℕ) + 512 * (a9 : ℕ)) * 1024 + (rb + 128 * (b7 : ℕ) + 256 * (b8 : ℕ) + 512 * (b9 : ℕ)))

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
instance (a5 b5 c5 a6 b6 c6 : Fin 2) (ra rb rc : ℕ) : Decidable (Tail0 a5 b5 c5 a6 b6 c6 ra rb rc) := by
  unfold Tail0; infer_instance

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The search for all triples of consecutive rows, column by column: a third row that fits is in the table. -/
theorem colS :∀ a0 b0 c0 a1 b1 c1 a2 b2 c2 : Fin 2, (Lex3 a0 a1 a2 b0 b1 b2 ∧ Lex3 b0 b1 b2 c0 c1 c2 ∧ Lex3 a0 b0 c0 a1 b1 c1 ∧ Lex3 a1 b1 c1 a2 b2 c2) →
    ∀ a3 b3 c3 : Fin 2, (Lex3 a1 a2 a3 b1 b2 b3 ∧ Lex3 b1 b2 b3 c1 c2 c3 ∧ Lex3 a1 b1 c1 a2 b2 c2 ∧ Lex3 a2 b2 c2 a3 b3 c3) →
    ∀ a4 b4 c4 : Fin 2, (Lex3 a2 a3 a4 b2 b3 b4 ∧ Lex3 b2 b3 b4 c2 c3 c4 ∧ Lex3 a2 b2 c2 a3 b3 c3 ∧ Lex3 a3 b3 c3 a4 b4 c4) →
    ∀ a5 b5 c5 : Fin 2, (Lex3 a3 a4 a5 b3 b4 b5 ∧ Lex3 b3 b4 b5 c3 c4 c5 ∧ Lex3 a3 b3 c3 a4 b4 c4 ∧ Lex3 a4 b4 c4 a5 b5 c5) →
    ∀ a6 b6 c6 : Fin 2, (Lex3 a4 a5 a6 b4 b5 b6 ∧ Lex3 b4 b5 b6 c4 c5 c6 ∧ Lex3 a4 b4 c4 a5 b5 c5 ∧ Lex3 a5 b5 c5 a6 b6 c6) →
    Tail0 a5 b5 c5 a6 b6 c6 ((a0 : ℕ) + 2 * (a1 : ℕ) + 4 * (a2 : ℕ) + 8 * (a3 : ℕ) + 16 * (a4 : ℕ) + 32 * (a5 : ℕ) + 64 * (a6 : ℕ)) ((b0 : ℕ) + 2 * (b1 : ℕ) + 4 * (b2 : ℕ) + 8 * (b3 : ℕ) + 16 * (b4 : ℕ) + 32 * (b5 : ℕ) + 64 * (b6 : ℕ)) ((c0 : ℕ) + 2 * (c1 : ℕ) + 4 * (c2 : ℕ) + 8 * (c3 : ℕ) + 16 * (c4 : ℕ) + 32 * (c5 : ℕ) + 64 * (c6 : ℕ)) := by
  decide +kernel

theorem triS (s t u : R) (h : TriFast s t u) : rcode u ∈ succL (rcode s * 1024 + rcode t) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact colS (s 0) (t 0) (u 0) (s 1) (t 1) (u 1) (s 2) (t 2) (u 2) h0 (s 3) (t 3) (u 3) h1 (s 4) (t 4) (u 4) h2 (s 5) (t 5) (u 5) h3 (s 6) (t 6) (u 6) h4 (s 7) (t 7) (u 7) h5 (s 8) (t 8) (u 8) h6 (s 9) (t 9) (u 9) h7

/-- What is checked for each pair (row a, row b) with code p that has a successor. -/
def Q (a b p : ℕ) : Prop :=
  (succL p).Nodup ∧ (∀ x ∈ succL p, TriFast (dec a) (dec b) (dec x) ∧ rcode (dec x) = x) ∧
  (∀ x ∈ succL p, clsN (b * 1024 + x) < 28) ∧
  (∀ c < 28, (succL p).countP (fun x => decide (clsN (b * 1024 + x) = c)) = Mt (clsN p) c)

instance (a b p : ℕ) : Decidable (Q a b p) := by unfold Q; infer_instance

theorem live : ∀ p ∈ PL, Q (p / 1024) (p % 1024) p := by decide +kernel

theorem PL_nodup : PL.Nodup := by decide +kernel

theorem PL_code : ∀ p ∈ PL, rcode (dec (p / 1024)) * 1024 + rcode (dec (p % 1024)) = p ∧ clsN p < 28 := by
  decide +kernel

theorem wcnt : ∀ c < 28, PL.countP (fun p => decide (clsN p = c)) = W c := by decide +kernel

theorem F2_eq (n : ℕ) : ∀ s t : R, F2 n s t = V n (clsN (rcode s * 1024 + rcode t)) := by
  induction n with
  | zero =>
    intro s t
    rw [F2_zero, V_zero]
    exact if_pos ⟨⟨trivial, trivial⟩, trivial⟩
  | succ n ih =>
    intro s t
    rw [F2_succ]
    simp only [ih]
    by_cases hp : rcode s * 1024 + rcode t ∈ PL
    · have hq := live (rcode s * 1024 + rcode t) hp
      unfold Q at hq
      simp only [pc_div, pc_mod, dec_rcode] at hq
      obtain ⟨q1, q2, q3, q4⟩ := hq
      refine Eq.trans (sum_via_code rcode dec dec_rcode (fun u => ok s ∧ compat s t ∧ tri s t u)
        (succL (rcode s * 1024 + rcode t)) q1 (fun u hu => triS s t u hu.2.2)
        (fun x hx => ⟨⟨trivial, trivial, (q2 x hx).1⟩, (q2 x hx).2⟩)
        (fun x => V n (clsN (rcode t * 1024 + x)))) ?_
      refine Eq.trans (list_regroup 28 (fun x => clsN (rcode t * 1024 + x)) (V n)
        (succL (rcode s * 1024 + rcode t)) q3) ?_
      rw [V_succ, ← sum_range_sumTo]
      exact Finset.sum_congr rfl (fun c hc => congrArg (fun z => z * V n c) (q4 c (Finset.mem_range.mp hc)))
    · have hc : clsN (rcode s * 1024 + rcode t) = 0 := congrArg Prod.fst (look_not_mem dflt T1 _ hp)
      have hs : succL (rcode s * 1024 + rcode t) = [] := congrArg Prod.snd (look_not_mem dflt T1 _ hp)
      rw [hc, V_s0]
      apply Finset.sum_eq_zero
      intro u _
      rw [if_neg]
      intro hh
      have hm := triS s t u hh.2.2
      rw [hs] at hm
      simp at hm

theorem a_eq (m : ℕ) (hm : 1 ≤ m) : a m = U m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [card_eq]
  simp only [F2_eq]
  have e : ∀ s t : R, (if ini s then V (n + 1) (clsN (rcode s * 1024 + rcode t)) else 0) =
      if rcode s * 1024 + rcode t ∈ PL then V (n + 1) (clsN (rcode s * 1024 + rcode t)) else 0 := by
    intro s t
    by_cases hp : rcode s * 1024 + rcode t ∈ PL
    · exact (if_pos trivial).trans (if_pos hp).symm
    · have hc : clsN (rcode s * 1024 + rcode t) = 0 := congrArg Prod.fst (look_not_mem dflt T1 _ hp)
      have hz : V (n + 1) (clsN (rcode s * 1024 + rcode t)) = 0 := by rw [hc, V_s0]
      exact (if_pos trivial).trans (hz.trans (if_neg hp).symm)
  have e2 := Fintype.sum_prod_type (fun st : R × R => if rcode st.1 * 1024 + rcode st.2 ∈ PL then
    V (n + 1) (clsN (rcode st.1 * 1024 + rcode st.2)) else 0)
  refine Eq.trans (Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => e s t))) ?_
  refine Eq.trans e2.symm ?_
  refine Eq.trans (sum_via_code (fun st : R × R => rcode st.1 * 1024 + rcode st.2)
    (fun p => (dec (p / 1024), dec (p % 1024))) ?_ (fun st => rcode st.1 * 1024 + rcode st.2 ∈ PL) PL PL_nodup
    (fun _ h => h) (fun p hp => ?_) (fun p => V (n + 1) (clsN p))) ?_
  · rintro ⟨s, t⟩
    show (dec ((rcode s * 1024 + rcode t) / 1024), dec ((rcode s * 1024 + rcode t) % 1024)) = (s, t)
    rw [pc_div, pc_mod, dec_rcode, dec_rcode]
  · have h := (PL_code p hp).1
    refine ⟨?_, h⟩
    show rcode (dec (p / 1024)) * 1024 + rcode (dec (p % 1024)) ∈ PL
    rw [h]
    exact hp
  · refine Eq.trans (list_regroup 28 clsN (V (n + 1)) PL (fun p hp => (PL_code p hp).2)) ?_
    unfold U
    rw [← sum_range_sumTo]
    exact Finset.sum_congr rfl (fun c hc => congrArg (fun z => z * V (n + 1) c) (wcnt c (Finset.mem_range.mp hc)))

theorem a_v1 : a 1 = 682 := by
  exact (a_eq 1 (by norm_num)).trans ((up1 0).trans (by norm_num [V_zero]))

theorem a_v2 : a 2 = 2000 := by
  exact (a_eq 2 (by norm_num)).trans ((up2 0).trans (by norm_num [V_zero]))

theorem a_v3 : a 3 = 4837 := by
  exact (a_eq 3 (by norm_num)).trans ((up3 0).trans (by norm_num [V_zero]))

theorem a_v4 : a 4 = 10909 := by
  exact (a_eq 4 (by norm_num)).trans ((up4 0).trans (by norm_num [V_zero]))

theorem a_v5 : a 5 = 23648 := by
  exact (a_eq 5 (by norm_num)).trans ((up5 0).trans (by norm_num [V_zero]))

theorem a_v6 : a 6 = 49489 := by
  exact (a_eq 6 (by norm_num)).trans ((up6 0).trans (by norm_num [V_zero]))

theorem a_v7 : a 7 = 99872 := by
  exact (a_eq 7 (by norm_num)).trans ((up7 0).trans (by norm_num [V_zero]))

theorem a_v8 : a 8 = 194245 := by
  exact (a_eq 8 (by norm_num)).trans ((up8 0).trans (by norm_num [V_zero]))

theorem a_v9 : a 9 = 364432 := by
  exact (a_eq 9 (by norm_num)).trans ((up9 0).trans (by norm_num [V_zero]))

theorem a_v10 : a 10 = 660821 := by
  exact (a_eq 10 (by norm_num)).trans ((up10 0).trans (by norm_num [V_zero]))

theorem a_v11 : a 11 = 1160932 := by
  exact (a_eq 11 (by norm_num)).trans ((up11 0).trans (by norm_num [V_zero]))

theorem a_rec : ∀ m : ℕ, 12 ≤ m → (a m : ℤ) = 11 * (a (m - 1) : ℤ) - 55 * (a (m - 2) : ℤ) + 165 * (a (m - 3) : ℤ) - 330 * (a (m - 4) : ℤ) + 462 * (a (m - 5) : ℤ) - 462 * (a (m - 6) : ℤ) + 330 * (a (m - 7) : ℤ) - 165 * (a (m - 8) : ℤ) + 55 * (a (m - 9) : ℤ) - 11 * (a (m - 10) : ℤ) + (a (m - 11) : ℤ) := by
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 12 := ⟨m - 12, by omega⟩
  rw [show k + 12 - 1 = k + 11 by omega, show k + 12 - 2 = k + 10 by omega, show k + 12 - 3 = k + 9 by omega, show k + 12 - 4 = k + 8 by omega, show k + 12 - 5 = k + 7 by omega, show k + 12 - 6 = k + 6 by omega, show k + 12 - 7 = k + 5 by omega, show k + 12 - 8 = k + 4 by omega, show k + 12 - 9 = k + 3 by omega, show k + 12 - 10 = k + 2 by omega, show k + 12 - 11 = k + 1 by omega]
  rw [a_eq (k + 12) (by omega), a_eq (k + 11) (by omega), a_eq (k + 10) (by omega), a_eq (k + 9) (by omega), a_eq (k + 8) (by omega), a_eq (k + 7) (by omega), a_eq (k + 6) (by omega), a_eq (k + 5) (by omega), a_eq (k + 4) (by omega), a_eq (k + 3) (by omega), a_eq (k + 2) (by omega), a_eq (k + 1) (by omega)]
  rw [up12 k, up11 k, up10 k, up9 k, up8 k, up7 k, up6 k, up5 k, up4 k, up3 k, up2 k, up1 k]
  push_cast
  ring

theorem gf_eq : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  rw [G, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  set F' := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
  have e1 : F' * ((1 - PowerSeries.X) ^ 11) = F' - PowerSeries.C (11 : ℚ) * (PowerSeries.X ^ 1 * F') + PowerSeries.C (55 : ℚ) * (PowerSeries.X ^ 2 * F') - PowerSeries.C (165 : ℚ) * (PowerSeries.X ^ 3 * F') + PowerSeries.C (330 : ℚ) * (PowerSeries.X ^ 4 * F') - PowerSeries.C (462 : ℚ) * (PowerSeries.X ^ 5 * F') + PowerSeries.C (462 : ℚ) * (PowerSeries.X ^ 6 * F') - PowerSeries.C (330 : ℚ) * (PowerSeries.X ^ 7 * F') + PowerSeries.C (165 : ℚ) * (PowerSeries.X ^ 8 * F') - PowerSeries.C (55 : ℚ) * (PowerSeries.X ^ 9 * F') + PowerSeries.C (11 : ℚ) * (PowerSeries.X ^ 10 * F') - PowerSeries.X ^ 11 * F' := by
    simp only [map_ofNat]
    ring
  have e2 : (PowerSeries.X * (682 - 5502 * PowerSeries.X + 20347 * PowerSeries.X ^ 2 - 44828 * PowerSeries.X ^ 3 + 64744 * PowerSeries.X ^ 4 - 63833 * PowerSeries.X ^ 5 + 43442 * PowerSeries.X ^ 6 - 20156 * PowerSeries.X ^ 7 + 6118 * PowerSeries.X ^ 8 - 1104 * PowerSeries.X ^ 9 + 91 * PowerSeries.X ^ 10) : PowerSeries ℚ) = PowerSeries.C (682 : ℚ) * PowerSeries.X ^ 1 - PowerSeries.C (5502 : ℚ) * PowerSeries.X ^ 2 + PowerSeries.C (20347 : ℚ) * PowerSeries.X ^ 3 - PowerSeries.C (44828 : ℚ) * PowerSeries.X ^ 4 + PowerSeries.C (64744 : ℚ) * PowerSeries.X ^ 5 - PowerSeries.C (63833 : ℚ) * PowerSeries.X ^ 6 + PowerSeries.C (43442 : ℚ) * PowerSeries.X ^ 7 - PowerSeries.C (20156 : ℚ) * PowerSeries.X ^ 8 + PowerSeries.C (6118 : ℚ) * PowerSeries.X ^ 9 - PowerSeries.C (1104 : ℚ) * PowerSeries.X ^ 10 + PowerSeries.C (91 : ℚ) * PowerSeries.X ^ 11 := by
    simp only [map_ofNat]
    ring
  rw [e1, e2]
  ext n
  simp only [F', map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow]
  by_cases hn : n ≤ 11
  · interval_cases n <;> norm_num [a_v1, a_v2, a_v3, a_v4, a_v5, a_v6, a_v7, a_v8, a_v9, a_v10, a_v11]
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 12 := ⟨n - 12, by omega⟩
    have h := a_rec (j + 12) (by omega)
    rw [show j + 12 - 1 = j + 11 by omega, show j + 12 - 2 = j + 10 by omega, show j + 12 - 3 = j + 9 by omega, show j + 12 - 4 = j + 8 by omega, show j + 12 - 5 = j + 7 by omega, show j + 12 - 6 = j + 6 by omega, show j + 12 - 7 = j + 5 by omega, show j + 12 - 8 = j + 4 by omega, show j + 12 - 9 = j + 3 by omega, show j + 12 - 10 = j + 2 by omega, show j + 12 - 11 = j + 1 by omega] at h
    have q : (a (j + 12) : ℚ) = 11 * (a (j + 11) : ℚ) - 55 * (a (j + 10) : ℚ) + 165 * (a (j + 9) : ℚ) - 330 * (a (j + 8) : ℚ) + 462 * (a (j + 7) : ℚ) - 462 * (a (j + 6) : ℚ) + 330 * (a (j + 5) : ℚ) - 165 * (a (j + 4) : ℚ) + 55 * (a (j + 3) : ℚ) - 11 * (a (j + 2) : ℚ) + (a (j + 1) : ℚ) := by exact_mod_cast h
    simp
    linear_combination q

theorem closed0 : ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = (1/3628800) * (n : ℚ) ^ 10 + (1/48384) * (n : ℚ) ^ 9 + (83/120960) * (n : ℚ) ^ 8 + (107/8064) * (n : ℚ) ^ 7 + (28573/172800) * (n : ℚ) ^ 6 + (5323/3840) * (n : ℚ) ^ 5 + (1434973/181440) * (n : ℚ) ^ 4 + (366371/12096) * (n : ℚ) ^ 3 + (2399357/12600) * (n : ℚ) ^ 2 + (151541/420) * (n : ℚ) + 91 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hlt : n < 12
    · interval_cases n <;> norm_num [a_v1, a_v2, a_v3, a_v4, a_v5, a_v6, a_v7, a_v8, a_v9, a_v10, a_v11]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 12 := ⟨n - 12, by omega⟩
      have h1 := ih (k + 11) (by omega) (by omega)
      have h2 := ih (k + 10) (by omega) (by omega)
      have h3 := ih (k + 9) (by omega) (by omega)
      have h4 := ih (k + 8) (by omega) (by omega)
      have h5 := ih (k + 7) (by omega) (by omega)
      have h6 := ih (k + 6) (by omega) (by omega)
      have h7 := ih (k + 5) (by omega) (by omega)
      have h8 := ih (k + 4) (by omega) (by omega)
      have h9 := ih (k + 3) (by omega) (by omega)
      have h10 := ih (k + 2) (by omega) (by omega)
      have h11 := ih (k + 1) (by omega) (by omega)
      have hr := a_rec (k + 12) (by omega)
      rw [show k + 12 - 1 = k + 11 by omega, show k + 12 - 2 = k + 10 by omega, show k + 12 - 3 = k + 9 by omega, show k + 12 - 4 = k + 8 by omega, show k + 12 - 5 = k + 7 by omega, show k + 12 - 6 = k + 6 by omega, show k + 12 - 7 = k + 5 by omega, show k + 12 - 8 = k + 4 by omega, show k + 12 - 9 = k + 3 by omega, show k + 12 - 10 = k + 2 by omega, show k + 12 - 11 = k + 1 by omega] at hr
      have q : (a (k + 12) : ℚ) = 11 * (a (k + 11) : ℚ) - 55 * (a (k + 10) : ℚ) + 165 * (a (k + 9) : ℚ) - 330 * (a (k + 8) : ℚ) + 462 * (a (k + 7) : ℚ) - 462 * (a (k + 6) : ℚ) + 330 * (a (k + 5) : ℚ) - 165 * (a (k + 4) : ℚ) + 55 * (a (k + 3) : ℚ) - 11 * (a (k + 2) : ℚ) + (a (k + 1) : ℚ) := by exact_mod_cast hr
      rw [q, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
      push_cast
      ring

end A184547Transfer

open OMA.S_oeis_a184547 A184547Transfer

theorem OMA.solution : type_of% @OMA.S_oeis_a184547.main :=
  ⟨a_rec, gf_eq, closed0⟩
