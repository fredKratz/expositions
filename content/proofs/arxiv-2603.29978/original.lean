import OMAStatements.S_arxiv_2603_29978
import Mathlib

namespace OMA.P_arxiv_2603_29978

namespace EvenPart

open Finset Matrix
open OMA.S_arxiv_2603_29978

/-! ### 1. Matrix rank helpers -/

lemma rank_eq_min_of_mulVec_inj {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α β ℚ) (h : ∀ z : β → ℚ, M.mulVec z = 0 → z = 0) :
    M.rank = min (Fintype.card β) (Fintype.card α) := by
  have hinj : Function.Injective M.mulVecLin :=
    LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr h)
  have hr : M.rank = Fintype.card β := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]
  have hle : Fintype.card β ≤ Fintype.card α := hr ▸ M.rank_le_card_height
  rw [hr, min_eq_left hle]

lemma rank_eq_min_of_transpose_mulVec_inj {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (M : Matrix α β ℚ) (h : ∀ v : α → ℚ, Mᵀ.mulVec v = 0 → v = 0) :
    M.rank = min (Fintype.card β) (Fintype.card α) := by
  have hT := rank_eq_min_of_mulVec_inj Mᵀ h
  rw [Matrix.rank_transpose, min_comm] at hT
  exact hT

lemma rank_lt_min_of_exists_mulVec_zero {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α β ℚ) (hcard : Fintype.card β ≤ Fintype.card α)
    (z : β → ℚ) (hz0 : z ≠ 0) (hz : M.mulVec z = 0) :
    M.rank < min (Fintype.card β) (Fintype.card α) := by
  have hnt : Nontrivial (LinearMap.ker M.mulVecLin) :=
    ⟨⟨⟨z, hz⟩, 0, fun h => hz0 (congrArg Subtype.val h)⟩⟩
  have hker : 0 < Module.finrank ℚ (LinearMap.ker M.mulVecLin) :=
    Module.finrank_pos_iff.mpr hnt
  have hsum := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hsum
  change M.rank + Module.finrank ℚ (LinearMap.ker M.mulVecLin) = Fintype.card β at hsum
  rw [min_eq_left hcard]
  omega

lemma rank_lt_min_of_exists_transpose_mulVec_zero {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] (M : Matrix α β ℚ) (hcard : Fintype.card α ≤ Fintype.card β)
    (v : α → ℚ) (hv0 : v ≠ 0) (hv : Mᵀ.mulVec v = 0) :
    M.rank < min (Fintype.card β) (Fintype.card α) := by
  have hT := rank_lt_min_of_exists_mulVec_zero Mᵀ hcard v hv0 hv
  rw [Matrix.rank_transpose, min_comm] at hT
  exact hT

/-! ### 2. Boolean lattice sum-of-squares identity -/

lemma card_filter_superset_succ {α : Type*} [DecidableEq α] (F S : Finset α)
    (hSF : S ⊆ F) {s : ℕ} (hS : S.card = s) :
    ((F.powersetCard (s + 1)).filter (fun T => S ⊆ T)).card = F.card - s := by
  have himg : (F.powersetCard (s + 1)).filter (fun T => S ⊆ T) =
      (F \ S).image (fun x => insert x S) := by
    ext T
    simp only [mem_filter, mem_powersetCard, mem_image, mem_sdiff]
    constructor
    · rintro ⟨⟨hTF, hTcard⟩, hST⟩
      have hdiff : (T \ S).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset hST, hTcard, hS]
        omega
      rcases hdiff with ⟨x, hx⟩
      rw [mem_sdiff] at hx
      refine ⟨x, ⟨hTF hx.1, hx.2⟩, ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        rcases mem_insert.mp hy with rfl | hyS
        · exact hx.1
        · exact hST hyS
      · rw [card_insert_of_notMem hx.2, hS, hTcard]
    · rintro ⟨x, ⟨hxF, hxS⟩, rfl⟩
      refine ⟨⟨insert_subset hxF hSF, ?_⟩, subset_insert x S⟩
      rw [card_insert_of_notMem hxS, hS]
  rw [himg, card_image_of_injOn]
  · rw [card_sdiff_of_subset hSF, hS]
  · intro x hx y hy hxy
    rw [mem_coe, mem_sdiff] at hx hy
    have hx' : x ∈ insert y S := by
      dsimp only at hxy
      rw [← hxy]
      exact mem_insert_self x S
    rcases mem_insert.mp hx' with rfl | hxS
    · rfl
    · exact absurd hxS hx.2

lemma boolean_lattice_identity {α : Type*} [DecidableEq α] (F : Finset α) {s : ℕ} (hs : 1 ≤ s)
    (z : Finset α → ℚ) :
    (∑ T ∈ F.powersetCard (s + 1), (∑ S ∈ T.powersetCard s, z S) ^ 2) -
      (∑ R ∈ F.powersetCard (s - 1),
        (∑ S ∈ (F.powersetCard s).filter (fun S => R ⊆ S), z S) ^ 2) =
    ((F.card : ℚ) - 2 * s) * ∑ S ∈ F.powersetCard s, (z S) ^ 2 := by
  have hup :
      (∑ T ∈ F.powersetCard (s + 1), (∑ S ∈ T.powersetCard s, z S) ^ 2) =
      ∑ S ∈ F.powersetCard s, ∑ S' ∈ F.powersetCard s,
        z S * z S' * ((F.powersetCard (s + 1)).filter (fun T => S ⊆ T ∧ S' ⊆ T)).card := by
    calc
      ∑ T ∈ F.powersetCard (s + 1), (∑ S ∈ T.powersetCard s, z S) ^ 2
        = ∑ T ∈ F.powersetCard (s + 1),
            (∑ S ∈ (F.powersetCard s).filter (fun S => S ⊆ T), z S) ^ 2 := by
          refine sum_congr rfl fun T hT => ?_
          have hTF : T ⊆ F := (mem_powersetCard.mp hT).1
          congr 1
          refine sum_congr ?_ fun _ _ => rfl
          ext S
          simp only [mem_powersetCard, mem_filter]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1.trans hTF, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
      _ = ∑ T ∈ F.powersetCard (s + 1), ∑ S ∈ F.powersetCard s, ∑ S' ∈ F.powersetCard s,
            if S ⊆ T ∧ S' ⊆ T then z S * z S' else 0 := by
          refine sum_congr rfl fun T _ => ?_
          simp_rw [sq, sum_mul_sum, sum_filter]
          refine sum_congr rfl fun S _ => ?_
          by_cases hST : S ⊆ T
          · simp only [hST, ↓reduceIte, true_and, mul_sum]
          · simp [hST]
      _ = ∑ S ∈ F.powersetCard s, ∑ S' ∈ F.powersetCard s,
            ∑ T ∈ F.powersetCard (s + 1), if S ⊆ T ∧ S' ⊆ T then z S * z S' else 0 := by
          rw [sum_comm]
          refine sum_congr rfl fun S _ => sum_comm
      _ = ∑ S ∈ F.powersetCard s, ∑ S' ∈ F.powersetCard s,
            z S * z S' * ((F.powersetCard (s + 1)).filter (fun T => S ⊆ T ∧ S' ⊆ T)).card := by
          refine sum_congr rfl fun S _ => sum_congr rfl fun S' _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hdown :
      (∑ R ∈ F.powersetCard (s - 1),
        (∑ S ∈ (F.powersetCard s).filter (fun S => R ⊆ S), z S) ^ 2) =
      ∑ S ∈ F.powersetCard s, ∑ S' ∈ F.powersetCard s,
        z S * z S' * ((F.powersetCard (s - 1)).filter (fun R => R ⊆ S ∧ R ⊆ S')).card := by
    calc
      ∑ R ∈ F.powersetCard (s - 1),
          (∑ S ∈ (F.powersetCard s).filter (fun S => R ⊆ S), z S) ^ 2
        = ∑ R ∈ F.powersetCard (s - 1), ∑ S ∈ F.powersetCard s, ∑ S' ∈ F.powersetCard s,
            if R ⊆ S ∧ R ⊆ S' then z S * z S' else 0 := by
          refine sum_congr rfl fun R _ => ?_
          simp_rw [sq, sum_mul_sum, sum_filter]
          refine sum_congr rfl fun S _ => ?_
          by_cases hRS : R ⊆ S
          · simp only [hRS, ↓reduceIte, true_and, mul_sum]
          · simp [hRS]
      _ = ∑ S ∈ F.powersetCard s, ∑ S' ∈ F.powersetCard s,
            ∑ R ∈ F.powersetCard (s - 1), if R ⊆ S ∧ R ⊆ S' then z S * z S' else 0 := by
          rw [sum_comm]
          refine sum_congr rfl fun S _ => sum_comm
      _ = ∑ S ∈ F.powersetCard s, ∑ S' ∈ F.powersetCard s,
            z S * z S' * ((F.powersetCard (s - 1)).filter (fun R => R ⊆ S ∧ R ⊆ S')).card := by
          refine sum_congr rfl fun S _ => sum_congr rfl fun S' _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [hup, hdown, ← sum_sub_distrib]
  have hrhs : ((F.card : ℚ) - 2 * s) * ∑ S ∈ F.powersetCard s, (z S) ^ 2 =
      ∑ S ∈ F.powersetCard s, ∑ S' ∈ F.powersetCard s,
        if S = S' then z S * z S' * ((F.card : ℚ) - 2 * s) else 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun S hS => ?_
    rw [Finset.sum_ite_eq, if_pos hS]
    ring
  rw [hrhs]
  refine sum_congr rfl fun S hS => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun S' hS' => ?_
  rcases mem_powersetCard.mp hS with ⟨hSF, hScard⟩
  rcases mem_powersetCard.mp hS' with ⟨hS'F, hS'card⟩
  by_cases hEq : S = S'
  · subst hEq
    rw [if_pos rfl]
    have hA : ((F.powersetCard (s + 1)).filter (fun T => S ⊆ T ∧ S ⊆ T)).card = F.card - s := by
      have : (F.powersetCard (s + 1)).filter (fun T => S ⊆ T ∧ S ⊆ T) =
          (F.powersetCard (s + 1)).filter (fun T => S ⊆ T) := by
        ext T; simp [and_self]
      rw [this]
      exact card_filter_superset_succ F S hSF hScard
    have hB : ((F.powersetCard (s - 1)).filter (fun R => R ⊆ S ∧ R ⊆ S)).card = s := by
      have : (F.powersetCard (s - 1)).filter (fun R => R ⊆ S ∧ R ⊆ S) = S.powersetCard (s - 1) := by
        ext R
        simp only [mem_filter, mem_powersetCard, and_self]
        exact ⟨fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1.trans hSF, h2⟩, h1⟩⟩
      rw [this, card_powersetCard, hScard]
      cases s with
      | zero => omega
      | succ t => simp [Nat.choose_succ_self_right]
    rw [hA, hB]
    have hsF : s ≤ F.card := hScard ▸ card_le_card hSF
    rw [Nat.cast_sub hsF]
    ring
  · rw [if_neg hEq]
    have hcard_sum : (S ∪ S').card + (S ∩ S').card = 2 * s := by
      rw [card_union_add_card_inter, hScard, hS'card, two_mul]
    have hgt : s < (S ∪ S').card := by
      have hssub : S ⊂ S ∪ S' := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨subset_union_left, fun h => hEq ?_⟩
        exact (Finset.eq_of_subset_of_card_le (subset_union_right.trans h.symm.subset)
          (by rw [hScard, hS'card])).symm
      simpa [hScard] using card_lt_card hssub
    by_cases hU : (S ∪ S').card = s + 1
    · have hI : (S ∩ S').card = s - 1 := by omega
      have hA : (F.powersetCard (s + 1)).filter (fun T => S ⊆ T ∧ S' ⊆ T) = {S ∪ S'} := by
        ext T
        simp only [mem_filter, mem_powersetCard, mem_singleton]
        constructor
        · rintro ⟨⟨_, hT⟩, h1, h2⟩
          exact (Finset.eq_of_subset_of_card_le (union_subset h1 h2) (by omega)).symm
        · rintro rfl
          exact ⟨⟨union_subset hSF hS'F, hU⟩, subset_union_left, subset_union_right⟩
      have hB : (F.powersetCard (s - 1)).filter (fun R => R ⊆ S ∧ R ⊆ S') = {S ∩ S'} := by
        ext R
        simp only [mem_filter, mem_powersetCard, mem_singleton]
        constructor
        · rintro ⟨⟨_, hR⟩, h1, h2⟩
          exact Finset.eq_of_subset_of_card_le (subset_inter h1 h2) (by omega)
        · rintro rfl
          exact ⟨⟨inter_subset_left.trans hSF, hI⟩, inter_subset_left, inter_subset_right⟩
      rw [hA, hB, card_singleton, card_singleton]
      ring
    · have hA : (F.powersetCard (s + 1)).filter (fun T => S ⊆ T ∧ S' ⊆ T) = ∅ := by
        rw [filter_eq_empty_iff]
        intro T hT ⟨h1, h2⟩
        have hTc := (mem_powersetCard.mp hT).2
        have hle := card_le_card (union_subset h1 h2)
        omega
      have hB : (F.powersetCard (s - 1)).filter (fun R => R ⊆ S ∧ R ⊆ S') = ∅ := by
        rw [filter_eq_empty_iff]
        intro R hR ⟨h1, h2⟩
        have hRc := (mem_powersetCard.mp hR).2
        have hle := card_le_card (subset_inter h1 h2)
        omega
      simp [hA, hB]

lemma boolean_inj_up {α : Type*} [DecidableEq α] (F : Finset α) (s : ℕ) (hs : 2 * s < F.card)
    (z : Finset α → ℚ)
    (hz : ∀ T ∈ F.powersetCard (s + 1), ∑ S ∈ T.powersetCard s, z S = 0) :
    ∀ S ∈ F.powersetCard s, z S = 0 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · intro S hS
    rw [mem_powersetCard] at hS
    have hSE : S = ∅ := card_eq_zero.mp hS.2
    subst hSE
    have hFne : F.Nonempty := card_pos.mp (by omega)
    rcases hFne with ⟨x, hxF⟩
    have hT : ({x} : Finset α) ∈ F.powersetCard 1 :=
      mem_powersetCard.mpr ⟨singleton_subset_iff.mpr hxF, card_singleton x⟩
    simpa using hz {x} hT
  · have hid := boolean_lattice_identity F hs_pos z
    have hup0 : (∑ T ∈ F.powersetCard (s + 1), (∑ S ∈ T.powersetCard s, z S) ^ 2) = 0 :=
      sum_eq_zero fun T hT => by rw [hz T hT]; ring
    rw [hup0, zero_sub] at hid
    have hnonneg_down : 0 ≤ ∑ R ∈ F.powersetCard (s - 1),
        (∑ S ∈ (F.powersetCard s).filter (fun S => R ⊆ S), z S) ^ 2 :=
      sum_nonneg fun R _ => sq_nonneg _
    have hcoeff : (0 : ℚ) < (F.card : ℚ) - 2 * s := by
      have : (2 * s : ℚ) < F.card := by exact_mod_cast hs
      linarith
    have hsum0 : ∑ S ∈ F.powersetCard s, (z S) ^ 2 ≤ 0 := by nlinarith
    have hsum_eq0 : ∑ S ∈ F.powersetCard s, (z S) ^ 2 = 0 :=
      le_antisymm hsum0 (sum_nonneg fun S _ => sq_nonneg _)
    rw [sum_eq_zero_iff_of_nonneg fun S _ => sq_nonneg _] at hsum_eq0
    intro S hS
    exact sq_eq_zero_iff.mp (hsum_eq0 S hS)

lemma boolean_inj_down {α : Type*} [DecidableEq α] (F : Finset α) (s : ℕ) (hs : F.card < 2 * s)
    (w : Finset α → ℚ)
    (hw : ∀ R ∈ F.powersetCard (s - 1),
      ∑ S ∈ (F.powersetCard s).filter (fun S => R ⊆ S), w S = 0) :
    ∀ S ∈ F.powersetCard s, w S = 0 := by
  have hs_pos : 1 ≤ s := by omega
  have hid := boolean_lattice_identity F hs_pos w
  have hdown0 : (∑ R ∈ F.powersetCard (s - 1),
      (∑ S ∈ (F.powersetCard s).filter (fun S => R ⊆ S), w S) ^ 2) = 0 :=
    sum_eq_zero fun R hR => by rw [hw R hR]; ring
  rw [hdown0, sub_zero] at hid
  have hnonneg_up : 0 ≤ ∑ T ∈ F.powersetCard (s + 1), (∑ S ∈ T.powersetCard s, w S) ^ 2 :=
    sum_nonneg fun T _ => sq_nonneg _
  have hcoeff : (0 : ℚ) < 2 * s - (F.card : ℚ) := by
    have : (F.card : ℚ) < 2 * s := by exact_mod_cast hs
    linarith
  have hsum0 : ∑ S ∈ F.powersetCard s, (w S) ^ 2 ≤ 0 := by nlinarith
  have hsum_eq0 : ∑ S ∈ F.powersetCard s, (w S) ^ 2 = 0 :=
    le_antisymm hsum0 (sum_nonneg fun S _ => sq_nonneg _)
  rw [sum_eq_zero_iff_of_nonneg fun S _ => sq_nonneg _] at hsum_eq0
  intro S hS
  exact sq_eq_zero_iff.mp (hsum_eq0 S hS)

/-! ### 3. Progression face helpers and `faceGcd` -/

lemma card_le_of_isProgressionFace {n k : ℕ} {F : Finset (Fin n)}
    (hF : IsProgressionFace k F) : F.card ≤ k + 1 := by
  rcases hF with ⟨a, d, hd, -, hmem⟩
  have hinj : Set.InjOn (fun v : Fin n => (v.val - a) / d) (F : Set (Fin n)) := by
    intro v₁ hv₁ v₂ hv₂ heq
    rcases hmem v₁ hv₁ with ⟨j₁, hj₁⟩
    rcases hmem v₂ hv₂ with ⟨j₂, hj₂⟩
    have h1 : (v₁.val - a) / d = j₁.val := by
      rw [hj₁, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hd]
    have h2 : (v₂.val - a) / d = j₂.val := by
      rw [hj₂, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hd]
    dsimp only at heq
    ext
    rw [hj₁, hj₂, ← h1, ← h2, heq]
  have hsub : F.image (fun v : Fin n => (v.val - a) / d) ⊆ Finset.range (k + 1) := by
    intro x hx
    rw [mem_image] at hx
    rcases hx with ⟨v, hv, rfl⟩
    rcases hmem v hv with ⟨j, hj⟩
    rw [hj, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hd, mem_range]
    exact j.isLt
  rw [← card_image_of_injOn hinj]
  exact (card_le_card hsub).trans_eq (card_range _)

lemma faces_eq_empty_of_gt {n k q : ℕ} (hq : k + 1 < q) : faces n k q = ∅ := by
  classical
  rw [faces, filter_eq_empty_iff]
  intro F hF hprog
  have hc := (mem_powersetCard.mp hF).2
  have hle := card_le_of_isProgressionFace hprog
  omega

lemma isProgressionFace_mono {n k : ℕ} {S T : Finset (Fin n)} (hST : S ⊆ T)
    (hT : IsProgressionFace k T) : IsProgressionFace k S := by
  rcases hT with ⟨a, d, hd, hlt, hmem⟩
  exact ⟨a, d, hd, hlt, fun v hv => hmem v (hST hv)⟩

lemma mem_faces_iff {n k q : ℕ} {F : Finset (Fin n)} :
    F ∈ faces n k q ↔ F.card = q ∧ IsProgressionFace k F := by
  classical
  simp [faces, mem_filter, mem_powersetCard]

noncomputable def progSet {n : ℕ} (k a d : ℕ) (h : a + k * d < n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin (k + 1))).image
    (fun j => ⟨a + j.val * d, by nlinarith [j.isLt, Nat.zero_le d]⟩)

lemma progSet_card {n : ℕ} (k a d : ℕ) (hd : 0 < d) (h : a + k * d < n) :
    (progSet k a d h).card = k + 1 := by
  rw [progSet, card_image_of_injOn]
  · simp
  · intro j₁ _ j₂ _ heq
    have hv := congrArg Fin.val heq
    dsimp only at hv
    have hmul : j₁.val * d = j₂.val * d := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd hmul)

lemma subset_progSet_of_witness {n : ℕ} {k a d : ℕ} (h : a + k * d < n)
    {S : Finset (Fin n)} (hmem : ∀ v ∈ S, ∃ j : Fin (k + 1), v.val = a + j.val * d) :
    S ⊆ progSet k a d h := by
  intro v hv
  rcases hmem v hv with ⟨j, hj⟩
  rw [progSet, mem_image]
  refine ⟨j, mem_univ j, ?_⟩
  ext
  exact hj.symm

lemma isProgressionFace_of_subset_progSet {n : ℕ} {k a d : ℕ} (hd : 0 < d) (h : a + k * d < n)
    {S : Finset (Fin n)} (hS : S ⊆ progSet k a d h) :
    IsProgressionFace k S := by
  refine ⟨a, d, hd, h, fun v hv => ?_⟩
  have hv' := hS hv
  rw [progSet, mem_image] at hv'
  rcases hv' with ⟨j, -, hj⟩
  exact ⟨j, by rw [← hj]⟩

lemma mulVec_multiplicationMatrix_apply {n k q : ℕ}
    (z : ↥(faces n k q) → ℚ) (B : ↥(faces n k (q + 1))) :
    (multiplicationMatrix n k q).mulVec z B =
      ∑ A : ↥(faces n k q), if A.val ⊆ B.val then z A else 0 := by
  simp [multiplicationMatrix, Matrix.mulVec, dotProduct]

lemma transpose_mulVec_multiplicationMatrix_apply {n k q : ℕ}
    (v : ↥(faces n k (q + 1)) → ℚ) (A : ↥(faces n k q)) :
    (multiplicationMatrix n k q)ᵀ.mulVec v A =
      ∑ B : ↥(faces n k (q + 1)), if A.val ⊆ B.val then v B else 0 := by
  simp [multiplicationMatrix, Matrix.mulVec, dotProduct]

noncomputable def faceGcd {n : ℕ} (F : Finset (Fin n)) : ℕ :=
  if h : F.Nonempty then F.gcd (fun v => v.val - (F.min' h).val) else 0

lemma faceGcd_pos {n : ℕ} {F : Finset (Fin n)} (hcard : 2 ≤ F.card) : 0 < faceGcd F := by
  have hne : F.Nonempty := card_pos.mp (by omega)
  rw [faceGcd, dif_pos hne]
  rw [Nat.pos_iff_ne_zero]
  intro h0
  rw [Finset.gcd_eq_zero_iff] at h0
  have hdiff : (F \ {F.min' hne}).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (singleton_subset_iff.mpr (min'_mem F hne)), card_singleton]
    omega
  rcases hdiff with ⟨v, hv⟩
  rw [mem_sdiff, mem_singleton] at hv
  have hlt : F.min' hne < v := lt_of_le_of_ne (min'_le F v hv.1) (Ne.symm hv.2)
  have hzero := h0 v hv.1
  have : (F.min' hne).val < v.val := hlt
  omega

lemma dvd_faceGcd_of_witness {n k a d : ℕ} {F : Finset (Fin n)} (hne : F.Nonempty)
    (hmem : ∀ v ∈ F, ∃ j : Fin (k + 1), v.val = a + j.val * d) :
    d ∣ faceGcd F := by
  rw [faceGcd, dif_pos hne]
  apply Finset.dvd_gcd
  intro v hv
  rcases hmem v hv with ⟨j, hj⟩
  rcases hmem (F.min' hne) (min'_mem F hne) with ⟨j₀, hj₀⟩
  have hle : (F.min' hne).val ≤ v.val := min'_le F v hv
  have hsub : v.val - (F.min' hne).val = (j.val - j₀.val) * d := by
    rw [hj, hj₀]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hjle : j₀.val ≤ j.val := by nlinarith
      rw [Nat.sub_mul]
      omega
  rw [hsub]
  exact dvd_mul_left d _

lemma card_sub_one_mul_faceGcd_le_span {n : ℕ} {F : Finset (Fin n)} (hcard : 2 ≤ F.card) :
    (F.card - 1) * faceGcd F ≤ (F.max' (card_pos.mp (by omega))).val -
      (F.min' (card_pos.mp (by omega))).val := by
  have hne : F.Nonempty := card_pos.mp (by omega)
  set a₁ := (F.min' hne).val
  set b₁ := (F.max' hne).val
  set g := faceGcd F
  have hgpos : 0 < g := faceGcd_pos hcard
  have hg_dvd : ∀ v ∈ F, g ∣ (v.val - a₁) := by
    intro v hv
    change g ∣ (fun x : Fin n => x.val - (F.min' hne).val) v
    rw [show g = F.gcd (fun x : Fin n => x.val - (F.min' hne).val) from by simp [g, faceGcd, hne]]
    exact Finset.gcd_dvd hv
  have hinj : Set.InjOn (fun v : Fin n => (v.val - a₁) / g) (F : Set (Fin n)) := by
    intro v₁ hv₁ v₂ hv₂ heq
    dsimp only at heq
    have h1 : a₁ ≤ v₁.val := min'_le F v₁ hv₁
    have h2 : a₁ ≤ v₂.val := min'_le F v₂ hv₂
    have hd1 : (v₁.val - a₁) / g * g = v₁.val - a₁ := Nat.div_mul_cancel (hg_dvd v₁ hv₁)
    have hd2 : (v₂.val - a₁) / g * g = v₂.val - a₁ := Nat.div_mul_cancel (hg_dvd v₂ hv₂)
    ext
    have hmul : (v₁.val - a₁) / g * g = (v₂.val - a₁) / g * g := congrArg (· * g) heq
    omega
  have himg : F.image (fun v : Fin n => (v.val - a₁) / g) ⊆ Finset.range ((b₁ - a₁) / g + 1) := by
    intro x hx
    rw [mem_image] at hx
    rcases hx with ⟨v, hv, rfl⟩
    rw [mem_range, Nat.lt_succ_iff]
    exact Nat.div_le_div_right (Nat.sub_le_sub_right (le_max' F v hv) a₁)
  have hle : F.card ≤ (b₁ - a₁) / g + 1 := by
    rw [← card_image_of_injOn hinj]
    exact (card_le_card himg).trans_eq (card_range _)
  calc
    (F.card - 1) * g ≤ ((b₁ - a₁) / g) * g := Nat.mul_le_mul_right g (by omega)
    _ ≤ b₁ - a₁ := Nat.div_mul_le_self _ _

lemma span_le_mul_of_witness {n k a d : ℕ} {F : Finset (Fin n)} (hne : F.Nonempty)
    (hmem : ∀ v ∈ F, ∃ j : Fin (k + 1), v.val = a + j.val * d) :
    (F.max' hne).val - (F.min' hne).val ≤ k * d := by
  rcases hmem (F.max' hne) (max'_mem F hne) with ⟨jmax, hjmax⟩
  rcases hmem (F.min' hne) (min'_mem F hne) with ⟨jmin, hjmin⟩
  have h1 : jmax.val ≤ k := Nat.lt_succ_iff.mp jmax.isLt
  have h2 : jmax.val * d ≤ k * d := Nat.mul_le_mul_right d h1
  omega

lemma faceGcd_eq_jump {n m a d : ℕ} (hm : 1 ≤ m) {F : Finset (Fin n)}
    (hcard : m + 2 ≤ F.card) (hmem : ∀ v ∈ F, ∃ j : Fin (2 * m + 1), v.val = a + j.val * d)
    (hd : 0 < d) :
    faceGcd F = d := by
  have h2 : 2 ≤ F.card := by omega
  have hne : F.Nonempty := card_pos.mp (by omega)
  have hdvd : d ∣ faceGcd F := dvd_faceGcd_of_witness hne hmem
  have hgpos : 0 < faceGcd F := faceGcd_pos h2
  rcases hdvd with ⟨q, hq⟩
  have hqpos : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | hqp
    · simp at hq; omega
    · exact hqp
  have hlow : (m + 1) * (d * q) ≤ (F.card - 1) * (d * q) :=
    Nat.mul_le_mul_right _ (by omega)
  have hmid := card_sub_one_mul_faceGcd_le_span h2
  rw [hq] at hmid
  have hup := span_le_mul_of_witness hne hmem
  have hmul : (m + 1) * (d * q) ≤ (2 * m) * d := hlow.trans (hmid.trans hup)
  have hqle : (m + 1) * q ≤ 2 * m := by nlinarith
  have hq1 : q = 1 := by nlinarith
  rw [hq, hq1, mul_one]

/-! ### 4. Even `k` proof -/

lemma even_lower_half {n m q : ℕ} (hq : q ≤ m) :
    (multiplicationMatrix n (2 * m) q).rank =
      min (faces n (2 * m) q).card (faces n (2 * m) (q + 1)).card := by
  rw [← Fintype.card_coe (faces n (2 * m) q), ← Fintype.card_coe (faces n (2 * m) (q + 1))]
  apply rank_eq_min_of_mulVec_inj
  intro z hz
  ext S₀
  rcases mem_faces_iff.mp S₀.2 with ⟨hS₀card, a, d, hd, hlt, hmem⟩
  let F := progSet (2 * m) a d hlt
  have hFcard : F.card = 2 * m + 1 := progSet_card (2 * m) a d hd hlt
  have hS₀F : S₀.val ∈ F.powersetCard q :=
    mem_powersetCard.mpr ⟨subset_progSet_of_witness hlt hmem, hS₀card⟩
  let zext : Finset (Fin n) → ℚ := fun S =>
    if hS : S ∈ faces n (2 * m) q then z ⟨S, hS⟩ else 0
  have hzext : ∀ T ∈ F.powersetCard (q + 1), ∑ S ∈ T.powersetCard q, zext S = 0 := by
    intro T hT
    rcases mem_powersetCard.mp hT with ⟨hTF, hTcard⟩
    have hTface : T ∈ faces n (2 * m) (q + 1) :=
      mem_faces_iff.mpr ⟨hTcard, isProgressionFace_of_subset_progSet hd hlt hTF⟩
    have hrow := congrFun hz ⟨T, hTface⟩
    rw [mulVec_multiplicationMatrix_apply] at hrow
    simp only [Pi.zero_apply] at hrow
    have heq : (∑ S ∈ T.powersetCard q, zext S) =
        ∑ A : ↥(faces n (2 * m) q), if A.val ⊆ T then z A else 0 := by
      have hcoe : (∑ A : ↥(faces n (2 * m) q), if A.val ⊆ T then z A else 0) =
          ∑ S ∈ faces n (2 * m) q, if S ⊆ T then zext S else 0 := by
        have h1 : (∑ A : ↥(faces n (2 * m) q), if A.val ⊆ T then z A else 0) =
            ∑ A : ↥(faces n (2 * m) q), if A.val ⊆ T then zext A.val else 0 :=
          sum_congr rfl fun A _ => by by_cases hAT : A.val ⊆ T <;> simp [zext, A.2, hAT]
        rw [h1, Finset.sum_coe_sort (faces n (2 * m) q) (fun S => if S ⊆ T then zext S else 0)]
      rw [hcoe]
      have hsub : T.powersetCard q = (faces n (2 * m) q).filter (fun S => S ⊆ T) := by
        ext S
        simp only [mem_powersetCard, mem_faces_iff, mem_filter]
        constructor
        · rintro ⟨hST, hSc⟩
          exact ⟨⟨hSc, isProgressionFace_of_subset_progSet hd hlt (hST.trans hTF)⟩, hST⟩
        · rintro ⟨⟨hSc, -⟩, hST⟩
          exact ⟨hST, hSc⟩
      rw [hsub, sum_filter]
    rw [heq]
    exact hrow
  have h0 := boolean_inj_up F q (by omega) zext hzext S₀.val hS₀F
  simpa [zext, S₀.2] using h0

private lemma even_upper_half_claim {n m q : ℕ} (hm : 1 ≤ m) (hq_low : m + 1 ≤ q)
    (v : ↥(faces n (2 * m) (q + 1)) → ℚ)
    (d_max a b L : ℕ) (hd_max : 0 < d_max) (hb_eq : b = a + L * d_max)
    (hL_ge : q ≤ L) (hL_le : L ≤ 2 * m) (_hb_lt_n : b < n)
    (hd_le : ∀ X : ↥(faces n (2 * m) (q + 1)), v X ≠ 0 → faceGcd X.val ≤ d_max)
    (hspan_le : ∀ X : ↥(faces n (2 * m) (q + 1)), v X ≠ 0 → faceGcd X.val = d_max →
      ∀ hX : X.val.Nonempty, (X.val.max' hX).val - (X.val.min' hX).val ≤ b - a)
    (I : Finset (Fin n)) (hmem_I_iff : ∀ v : Fin n, v ∈ I ↔ ∃ t ≤ L, v.val = a + t * d_max)
    (fa fb : Fin n) (hfa : fa.val = a) (hfb : fb.val = b)
    (hfa_I : fa ∈ I) (hfb_I : fb ∈ I) (hfa_lt_fb : fa < fb)
    (hI_mem_bounds : ∀ x ∈ I, fa ≤ x ∧ x ≤ fb)
    (Icirc : Finset (Fin n)) (hIcirc_eq : Icirc = (I.erase fb).erase fa)
    (Scirc : Finset (Fin n)) (hSc : Scirc ∈ Icirc.powersetCard (q - 2))
    (T : ↥(faces n (2 * m) (q + 1))) (hTv : v T ≠ 0)
    (hST : insert fa (insert fb Scirc) ⊆ T.val) : T.val ⊆ I := by
  have hSc_sub : Scirc ⊆ I := by
    intro x hx
    have hx' := (mem_powersetCard.mp hSc).1 hx
    rw [hIcirc_eq] at hx'
    exact (erase_subset _ _).trans (erase_subset _ _) hx'
  have hSc_card : Scirc.card = q - 2 := (mem_powersetCard.mp hSc).2
  have hS_sub_I : insert fa (insert fb Scirc) ⊆ I := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hfa_I
    · rcases mem_insert.mp hx with rfl | hx
      · exact hfb_I
      · exact hSc_sub hx
  have hfa_nmem : fa ∉ Scirc := by
    intro h
    have h' := (mem_powersetCard.mp hSc).1 h
    rw [hIcirc_eq] at h'
    exact (notMem_erase fa _) h'
  have hfb_nmem : fb ∉ Scirc := by
    intro h
    have h' := (mem_powersetCard.mp hSc).1 h
    rw [hIcirc_eq] at h'
    exact (notMem_erase fb _) ((erase_subset _ _) h')
  have hS_card : (insert fa (insert fb Scirc)).card = q := by
    rw [card_insert_of_notMem, card_insert_of_notMem hfb_nmem, hSc_card]
    · omega
    · intro h
      rcases mem_insert.mp h with h1 | h2
      · exact absurd h1 (ne_of_lt hfa_lt_fb)
      · exact hfa_nmem h2
  rcases mem_faces_iff.mp T.2 with ⟨hTcard, a', d', hd', hlt', hmem'⟩
  have hTne : T.val.Nonempty := card_pos.mp (by omega)
  have hgT_eq : faceGcd T.val = d' := faceGcd_eq_jump hm (by omega) hmem' hd'
  have hd'_le : d' ≤ d_max := hgT_eq ▸ hd_le T hTv
  have hT_span_ub : (T.val.max' hTne).val - (T.val.min' hTne).val ≤ (2 * m) * d' :=
    span_le_mul_of_witness hTne hmem'
  have hfa_T : fa ∈ T.val := hST (mem_insert_self _ _)
  have hfb_T : fb ∈ T.val := hST (mem_insert_of_mem (mem_insert_self _ _))
  have hT_span_lb : b - a ≤ (T.val.max' hTne).val - (T.val.min' hTne).val := by
    have h1 : (T.val.min' hTne).val ≤ a := hfa ▸ min'_le T.val fa hfa_T
    have h2 : b ≤ (T.val.max' hTne).val := hfb ▸ le_max' T.val fb hfb_T
    omega
  have hd'_eq : d' = d_max := by
    by_cases hL2m : L = 2 * m
    · rw [hb_eq, hL2m, Nat.add_sub_cancel_left] at hT_span_lb
      have h1 : (2 * m) * d_max ≤ (2 * m) * d' := hT_span_lb.trans hT_span_ub
      have h2 : d_max ≤ d' := Nat.le_of_mul_le_mul_left h1 (by omega)
      omega
    · have hL_lt : L ≤ 2 * m - 1 := by omega
      set S := insert fa (insert fb Scirc)
      have hSne : S.Nonempty := ⟨fa, mem_insert_self _ _⟩
      have hSmin : S.min' hSne = fa := by
        apply le_antisymm (min'_le S fa (mem_insert_self _ _))
        apply le_min'
        intro x hx
        exact (hI_mem_bounds x (hS_sub_I hx)).1
      have hSmax : S.max' hSne = fb := by
        apply le_antisymm _ (le_max' S fb (mem_insert_of_mem (mem_insert_self _ _)))
        apply max'_le
        intro x hx
        exact (hI_mem_bounds x (hS_sub_I hx)).2
      have hd0_dvd_gS : d_max ∣ faceGcd S := by
        rw [faceGcd, dif_pos hSne, hSmin, hfa]
        apply Finset.dvd_gcd
        intro x hx
        have hxI := hS_sub_I hx
        rw [hmem_I_iff] at hxI
        rcases hxI with ⟨t, -, hxt⟩
        change d_max ∣ x.val - a
        rw [hxt, Nat.add_sub_cancel_left]
        exact dvd_mul_left d_max t
      rcases hd0_dvd_gS with ⟨qS, hqS⟩
      have hgS_pos : 0 < faceGcd S := faceGcd_pos (by omega)
      have hqS_pos : 1 ≤ qS := by
        rcases Nat.eq_zero_or_pos qS with rfl | hp
        · simp at hqS; omega
        · exact hp
      have hS_bound := card_sub_one_mul_faceGcd_le_span (n := n) (F := S) (by omega)
      simp only [hS_card, hSmin, hSmax, hfa, hfb] at hS_bound
      change (q - 1) * faceGcd S ≤ b - a at hS_bound
      rw [hqS, hb_eq, Nat.add_sub_cancel_left] at hS_bound
      have hqS1 : qS = 1 := by
        have h1 : m * (d_max * qS) ≤ (q - 1) * (d_max * qS) := Nat.mul_le_mul_right _ (by omega)
        have h2 : L * d_max ≤ (2 * m - 1) * d_max := Nat.mul_le_mul_right d_max hL_lt
        have h3 : (m * qS) * d_max ≤ (2 * m - 1) * d_max := by
          have h3' := h1.trans (hS_bound.trans h2)
          linarith
        have h4 : m * qS ≤ 2 * m - 1 := Nat.le_of_mul_le_mul_right h3 hd_max
        rcases Nat.lt_or_ge qS 2 with hq2 | hq2
        · omega
        · have h5 : m * 2 ≤ m * qS := Nat.mul_le_mul_left m hq2
          omega
      have hgS_eq : faceGcd S = d_max := by rw [hqS, hqS1, mul_one]
      have hd'_dvd_gS : d' ∣ faceGcd S :=
        dvd_faceGcd_of_witness hSne (fun v hv => hmem' v (hST hv))
      rw [hgS_eq] at hd'_dvd_gS
      by_contra hne_d
      have hlt_d : d' < d_max := lt_of_le_of_ne hd'_le hne_d
      rcases hd'_dvd_gS with ⟨r, hr⟩
      have hr2 : 2 ≤ r := by
        rcases Nat.lt_trichotomy r 1 with hr0 | rfl | hr1
        · have : r = 0 := by omega
          subst this; simp at hr; omega
        · simp at hr; omega
        · exact hr1
      have h2d' : 2 * d' ≤ d_max := by
        have : r * d' ≥ 2 * d' := Nat.mul_le_mul_right d' hr2
        linarith
      have hbot : m * d_max + d_max ≤ b - a := by
        have hsum : m * d_max + d_max = (m + 1) * d_max := by ring
        rw [hsum, hb_eq, Nat.add_sub_cancel_left]
        exact Nat.mul_le_mul_right d_max (by omega)
      have htop : (2 * m) * d' ≤ m * d_max := by
        have : m * (2 * d') ≤ m * d_max := Nat.mul_le_mul_left m h2d'
        linarith
      omega
  have hT_span_le : (T.val.max' hTne).val - (T.val.min' hTne).val ≤ b - a :=
    hspan_le T hTv (hgT_eq.trans hd'_eq) hTne
  have hmin_eq : (T.val.min' hTne).val = a := by
    have h1 : (T.val.min' hTne).val ≤ a := hfa ▸ min'_le T.val fa hfa_T
    have h2 : b ≤ (T.val.max' hTne).val := hfb ▸ le_max' T.val fb hfb_T
    omega
  have hmax_eq : (T.val.max' hTne).val = b := by
    have h1 : (T.val.min' hTne).val ≤ a := hfa ▸ min'_le T.val fa hfa_T
    have h2 : b ≤ (T.val.max' hTne).val := hfb ▸ le_max' T.val fb hfb_T
    omega
  intro v hv
  have hgT : faceGcd T.val = d_max := hgT_eq.trans hd'_eq
  have hdvd_v : d_max ∣ (v.val - a) := by
    rw [← hgT, ← hmin_eq, faceGcd, dif_pos hTne]
    exact Finset.gcd_dvd hv
  rcases hdvd_v with ⟨t, ht⟩
  have hv_ge : a ≤ v.val := by rw [← hmin_eq]; exact min'_le T.val v hv
  have hv_le : v.val ≤ b := by rw [← hmax_eq]; exact le_max' T.val v hv
  have ht_le : t ≤ L := by
    have hmul : t * d_max ≤ L * d_max := by
      have : d_max * t = v.val - a := ht.symm
      rw [mul_comm t d_max, this]
      omega
    exact Nat.le_of_mul_le_mul_right hmul hd_max
  rw [hmem_I_iff]
  exact ⟨t, ht_le, by rw [mul_comm t d_max, ← ht]; omega⟩

private lemma even_upper_half_finish {n m q : ℕ} (hm : 1 ≤ m) (hq_low : m + 1 ≤ q)
    (hq_high : q ≤ 2 * m) (v : ↥(faces n (2 * m) (q + 1)) → ℚ)
    (hv : (multiplicationMatrix n (2 * m) q)ᵀ.mulVec v = 0)
    (I Icirc : Finset (Fin n)) (fa fb : Fin n) (hI_prog : IsProgressionFace (2 * m) I)
    (hIcirc_eq : Icirc = (I.erase fb).erase fa) (hIcirc_card : Icirc.card < 2 * (q - 1))
    (hfa_I : fa ∈ I) (hfb_I : fb ∈ I) (hfa_lt_fb : fa < fb)
    (hclaim : ∀ Scirc ∈ Icirc.powersetCard (q - 2),
      ∀ T : ↥(faces n (2 * m) (q + 1)), v T ≠ 0 →
      insert fa (insert fb Scirc) ⊆ T.val → T.val ⊆ I)
    (T₀ : ↥(faces n (2 * m) (q + 1))) (hT₀_card : T₀.val.card = q + 1)
    (hT₀_sub_I : T₀.val ⊆ I) (hfa_T₀ : fa ∈ T₀.val) (hfb_T₀ : fb ∈ T₀.val) :
    v T₀ = 0 := by
  classical
  let w : Finset (Fin n) → ℚ := fun Tcirc =>
    if h : insert fa (insert fb Tcirc) ∈ faces n (2 * m) (q + 1)
    then v ⟨insert fa (insert fb Tcirc), h⟩
    else 0
  have hw : ∀ Scirc ∈ Icirc.powersetCard (q - 2),
      ∑ Tcirc ∈ (Icirc.powersetCard (q - 1)).filter (fun Tcirc => Scirc ⊆ Tcirc), w Tcirc = 0 := by
    intro Scirc hSc
    have hSc_sub : Scirc ⊆ Icirc := (mem_powersetCard.mp hSc).1
    have hSc_card : Scirc.card = q - 2 := (mem_powersetCard.mp hSc).2
    have hfa_nmem : fa ∉ Scirc := by
      intro h; have h' := hSc_sub h; rw [hIcirc_eq] at h'; exact (notMem_erase fa _) h'
    have hfb_nmem : fb ∉ Scirc := by
      intro h; have h' := hSc_sub h; rw [hIcirc_eq] at h'
      exact (notMem_erase fb _) ((erase_subset _ _) h')
    let S := insert fa (insert fb Scirc)
    have hS_sub_I : S ⊆ I := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hfa_I
      · rcases mem_insert.mp hx with rfl | hx
        · exact hfb_I
        · have h' := hSc_sub hx; rw [hIcirc_eq] at h'
          exact (erase_subset _ _).trans (erase_subset _ _) h'
    have hS_card : S.card = q := by
      dsimp only [S]
      rw [card_insert_of_notMem, card_insert_of_notMem hfb_nmem, hSc_card]
      · omega
      · intro h
        rcases mem_insert.mp h with h1 | h2
        · exact absurd h1 (ne_of_lt hfa_lt_fb)
        · exact hfa_nmem h2
    have hS_face : S ∈ faces n (2 * m) q :=
      mem_faces_iff.mpr ⟨hS_card, isProgressionFace_mono hS_sub_I hI_prog⟩
    have hcol := congrFun hv ⟨S, hS_face⟩
    rw [transpose_mulVec_multiplicationMatrix_apply] at hcol
    simp only [Pi.zero_apply] at hcol
    have hcol' : ∑ T ∈ faces n (2 * m) (q + 1),
        (if S ⊆ T then if hT : T ∈ faces n (2 * m) (q + 1) then v ⟨T, hT⟩ else 0 else 0) = 0 := by
      have h1 : (∑ T : ↥(faces n (2 * m) (q + 1)), if S ⊆ T.val then v T else 0) =
          ∑ T : ↥(faces n (2 * m) (q + 1)),
            if S ⊆ T.val then if hT : T.val ∈ faces n (2 * m) (q + 1) then v ⟨T.val, hT⟩ else 0 else 0 :=
        sum_congr rfl fun T _ => by by_cases hST : S ⊆ T.val <;> simp [T.2, hST]
      rw [h1, Finset.sum_coe_sort (faces n (2 * m) (q + 1))
        (fun T => if S ⊆ T then if hT : T ∈ faces n (2 * m) (q + 1) then v ⟨T, hT⟩ else 0 else 0)] at hcol
      exact hcol
    have hsum_eq :
        ∑ T ∈ (faces n (2 * m) (q + 1)),
          (if S ⊆ T then if hT : T ∈ faces n (2 * m) (q + 1) then v ⟨T, hT⟩ else 0 else 0) =
        ∑ Tcirc ∈ (Icirc.powersetCard (q - 1)).filter (fun Tcirc => Scirc ⊆ Tcirc), w Tcirc := by
      have hcol_filter :
          (∑ T ∈ faces n (2 * m) (q + 1),
            if S ⊆ T then if hT : T ∈ faces n (2 * m) (q + 1) then v ⟨T, hT⟩ else 0 else 0) =
          ∑ T ∈ (I.powersetCard (q + 1)).filter (fun T => S ⊆ T),
            if hT : T ∈ faces n (2 * m) (q + 1) then v ⟨T, hT⟩ else 0 := by
        rw [← sum_filter]
        symm
        refine sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
        · intro T hT
          rw [mem_filter] at hT ⊢
          rcases mem_powersetCard.mp hT.1 with ⟨hTI, hTc⟩
          exact ⟨mem_faces_iff.mpr ⟨hTc, isProgressionFace_mono hTI hI_prog⟩, hT.2⟩
        · intro T hT
          rw [mem_sdiff, mem_filter] at hT
          rcases hT with ⟨⟨hTf, hST⟩, hnot⟩
          rw [dif_pos hTf]
          by_contra hvT
          have hTI := hclaim Scirc hSc ⟨T, hTf⟩ hvT hST
          have hTc := (mem_faces_iff.mp hTf).1
          exact hnot (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hTI, hTc⟩, hST⟩)
      rw [hcol_filter]
      refine sum_bij (fun T _ => (T.erase fb).erase fa) ?_ ?_ ?_ ?_
      · intro T hT
        rw [mem_filter] at hT
        rcases mem_powersetCard.mp hT.1 with ⟨hTI, hTc⟩
        have hST := hT.2
        have hfaT : fa ∈ T := hST (mem_insert_self _ _)
        have hfbT : fb ∈ T := hST (mem_insert_of_mem (mem_insert_self _ _))
        have hfa_er : fa ∈ T.erase fb := mem_erase.mpr ⟨ne_of_lt hfa_lt_fb, hfaT⟩
        rw [mem_filter, mem_powersetCard]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro x hx
          rw [mem_erase] at hx
          rcases hx with ⟨hxfa, hx'⟩
          rw [mem_erase] at hx'
          rw [hIcirc_eq]
          exact mem_erase.mpr ⟨hxfa, mem_erase.mpr ⟨hx'.1, hTI hx'.2⟩⟩
        · rw [card_erase_of_mem hfa_er, card_erase_of_mem hfbT, hTc]
          omega
        · intro x hx
          have hxS : x ∈ S := mem_insert_of_mem (mem_insert_of_mem hx)
          exact mem_erase.mpr ⟨fun h => hfa_nmem (h ▸ hx),
            mem_erase.mpr ⟨fun h => hfb_nmem (h ▸ hx), hST hxS⟩⟩
      · intro T₁ hT₁ T₂ hT₂ heq
        rw [mem_filter] at hT₁ hT₂
        have hfa₁ : fa ∈ T₁ := hT₁.2 (mem_insert_self _ _)
        have hfb₁ : fb ∈ T₁ := hT₁.2 (mem_insert_of_mem (mem_insert_self _ _))
        have hfa₂ : fa ∈ T₂ := hT₂.2 (mem_insert_self _ _)
        have hfb₂ : fb ∈ T₂ := hT₂.2 (mem_insert_of_mem (mem_insert_self _ _))
        ext x
        by_cases hxfa : x = fa
        · subst hxfa; simp [hfa₁, hfa₂]
        · by_cases hxfb : x = fb
          · subst hxfb; simp [hfb₁, hfb₂]
          · have h1 : x ∈ (T₁.erase fb).erase fa ↔ x ∈ T₁ := by
              simp [mem_erase, hxfa, hxfb]
            have h2 : x ∈ (T₂.erase fb).erase fa ↔ x ∈ T₂ := by
              simp [mem_erase, hxfa, hxfb]
            rw [← h1, ← h2, heq]
      · intro Tcirc hTc
        rw [mem_filter, mem_powersetCard] at hTc
        rcases hTc with ⟨⟨hTI, hTc_card⟩, hScTc⟩
        have hfa_nc : fa ∉ Tcirc := by
          intro h; have h' := hTI h; rw [hIcirc_eq] at h'; exact (notMem_erase fa _) h'
        have hfb_nc : fb ∉ Tcirc := by
          intro h; have h' := hTI h; rw [hIcirc_eq] at h'
          exact (notMem_erase fb _) ((erase_subset _ _) h')
        refine ⟨insert fa (insert fb Tcirc), ?_, ?_⟩
        · rw [mem_filter, mem_powersetCard]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · intro x hx
            rcases mem_insert.mp hx with rfl | hx
            · exact hfa_I
            · rcases mem_insert.mp hx with rfl | hx
              · exact hfb_I
              · have h' := hTI hx; rw [hIcirc_eq] at h'
                exact (erase_subset _ _).trans (erase_subset _ _) h'
          · rw [card_insert_of_notMem, card_insert_of_notMem hfb_nc, hTc_card]
            · omega
            · intro h
              rcases mem_insert.mp h with h1 | h2
              · exact absurd h1 (ne_of_lt hfa_lt_fb)
              · exact hfa_nc h2
          · exact insert_subset_insert _ (insert_subset_insert _ hScTc)
        · ext x
          simp only [mem_erase, mem_insert]
          constructor
          · rintro ⟨hxfa, hxfb, rfl | rfl | hx⟩ <;> tauto
          · intro hx
            exact ⟨fun h => hfa_nc (h ▸ hx), fun h => hfb_nc (h ▸ hx), Or.inr (Or.inr hx)⟩
      · intro T hT
        rw [mem_filter] at hT
        have hfaT : fa ∈ T := hT.2 (mem_insert_self _ _)
        have hfbT : fb ∈ T := hT.2 (mem_insert_of_mem (mem_insert_self _ _))
        have hTeq : insert fa (insert fb ((T.erase fb).erase fa)) = T := by
          ext x
          simp only [mem_insert, mem_erase]
          constructor
          · rintro (rfl | rfl | ⟨-, -, hx⟩) <;> assumption
          · intro hx
            by_cases hxfa : x = fa
            · exact Or.inl hxfa
            · by_cases hxfb : x = fb
              · exact Or.inr (Or.inl hxfb)
              · exact Or.inr (Or.inr ⟨hxfa, hxfb, hx⟩)
        dsimp only [w]
        rw [hTeq]
    rw [← hsum_eq, hcol']
  have hw0 := boolean_inj_down Icirc (q - 1) hIcirc_card w (by
    have : q - 1 - 1 = q - 2 := by omega
    rw [this]
    exact hw)
  have hT₀_circ : (T₀.val.erase fb).erase fa ∈ Icirc.powersetCard (q - 1) := by
    have hfa_er : fa ∈ T₀.val.erase fb := mem_erase.mpr ⟨ne_of_lt hfa_lt_fb, hfa_T₀⟩
    rw [mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [mem_erase] at hx
      rcases hx with ⟨hxfa, hx'⟩
      rw [mem_erase] at hx'
      rw [hIcirc_eq]
      exact mem_erase.mpr ⟨hxfa, mem_erase.mpr ⟨hx'.1, hT₀_sub_I hx'.2⟩⟩
    · rw [card_erase_of_mem hfa_er, card_erase_of_mem hfb_T₀, hT₀_card]
      omega
  have h0 := hw0 ((T₀.val.erase fb).erase fa) hT₀_circ
  have hT₀_eq : insert fa (insert fb ((T₀.val.erase fb).erase fa)) = T₀.val := by
    ext x
    simp only [mem_insert, mem_erase]
    constructor
    · rintro (rfl | rfl | ⟨-, -, hx⟩) <;> assumption
    · intro hx
      by_cases hxfa : x = fa
      · exact Or.inl hxfa
      · by_cases hxfb : x = fb
        · exact Or.inr (Or.inl hxfb)
        · exact Or.inr (Or.inr ⟨hxfa, hxfb, hx⟩)
  dsimp only [w] at h0
  rw [hT₀_eq, dif_pos T₀.2] at h0
  exact h0

lemma even_upper_half {n m q : ℕ} (hm : 1 ≤ m) (hq_low : m + 1 ≤ q) (hq_high : q ≤ 2 * m) :
    (multiplicationMatrix n (2 * m) q).rank =
      min (faces n (2 * m) q).card (faces n (2 * m) (q + 1)).card := by
  classical
  rw [← Fintype.card_coe (faces n (2 * m) q), ← Fintype.card_coe (faces n (2 * m) (q + 1))]
  apply rank_eq_min_of_transpose_mulVec_inj
  intro v hv
  by_contra hv0
  have hsupp_ne : (Finset.univ.filter (fun T : ↥(faces n (2 * m) (q + 1)) => v T ≠ 0)).Nonempty := by
    rw [Finset.filter_nonempty_iff]
    by_contra h
    push Not at h
    exact hv0 (funext fun T => h T (mem_univ T))
  let supp := Finset.univ.filter (fun T : ↥(faces n (2 * m) (q + 1)) => v T ≠ 0)
  let d_max := supp.sup (fun T => faceGcd T.val)
  obtain ⟨Td, hTd_supp, hTd_gcd_symm⟩ :=
    Finset.exists_mem_eq_sup supp hsupp_ne (fun T => faceGcd T.val)
  have hTd_gcd : faceGcd Td.val = d_max := hTd_gcd_symm.symm
  have hTd_card : Td.val.card = q + 1 := (mem_faces_iff.mp Td.2).1
  have hd_max_pos : 0 < d_max := by
    rw [← hTd_gcd]
    exact faceGcd_pos (by omega)
  let supp_d := supp.filter (fun T => faceGcd T.val = d_max)
  have hsupp_d_ne : supp_d.Nonempty := ⟨Td, mem_filter.mpr ⟨hTd_supp, hTd_gcd⟩⟩
  let spanOf : ↥(faces n (2 * m) (q + 1)) → ℕ := fun T =>
    if h : T.val.Nonempty then (T.val.max' h).val - (T.val.min' h).val else 0
  obtain ⟨T₀, hT₀_mem, hT₀_max⟩ := Finset.exists_mem_eq_sup supp_d hsupp_d_ne spanOf
  have hT₀_supp : T₀ ∈ supp := (mem_filter.mp hT₀_mem).1
  have hT₀_gcd : faceGcd T₀.val = d_max := (mem_filter.mp hT₀_mem).2
  have hT₀_v : v T₀ ≠ 0 := (mem_filter.mp hT₀_supp).2
  rcases mem_faces_iff.mp T₀.2 with ⟨hT₀_card, a₀, d₀_orig, hd₀_orig, hlt₀_orig, hmem₀_orig⟩
  have hT₀_ne : T₀.val.Nonempty := card_pos.mp (by omega)
  have hd₀_eq : d₀_orig = d_max := by
    rw [← hT₀_gcd]
    exact (faceGcd_eq_jump hm (by omega) hmem₀_orig hd₀_orig).symm
  have hd₀ : 0 < d_max := hd₀_eq ▸ hd₀_orig
  have hlt₀ : a₀ + 2 * m * d_max < n := hd₀_eq ▸ hlt₀_orig
  have hmem₀ : ∀ v ∈ T₀.val, ∃ j : Fin (2 * m + 1), v.val = a₀ + j.val * d_max :=
    hd₀_eq ▸ hmem₀_orig
  let a := (T₀.val.min' hT₀_ne).val
  let b := (T₀.val.max' hT₀_ne).val
  have hhd_le : ∀ X : ↥(faces n (2 * m) (q + 1)), v X ≠ 0 → faceGcd X.val ≤ d_max := by
    intro X hXv
    exact Finset.le_sup (f := fun Y : ↥(faces n (2 * m) (q + 1)) => faceGcd Y.val)
      (mem_filter.mpr ⟨mem_univ X, hXv⟩)
  have hhspan_le : ∀ X : ↥(faces n (2 * m) (q + 1)), v X ≠ 0 → faceGcd X.val = d_max →
      ∀ hX : X.val.Nonempty, (X.val.max' hX).val - (X.val.min' hX).val ≤ b - a := by
    intro X hXv hXgcd hX
    have hX_mem : X ∈ supp_d := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ X, hXv⟩, hXgcd⟩
    have hsup := Finset.le_sup (f := spanOf) hX_mem
    rw [hT₀_max] at hsup
    simpa only [spanOf, dif_pos hX, dif_pos hT₀_ne] using hsup
  rcases hmem₀ (T₀.val.min' hT₀_ne) (min'_mem T₀.val hT₀_ne) with ⟨ja, hja⟩
  rcases hmem₀ (T₀.val.max' hT₀_ne) (max'_mem T₀.val hT₀_ne) with ⟨jb, hjb⟩
  have hja_le_jb : ja.val ≤ jb.val := by
    have : a ≤ b := min'_le T₀.val (T₀.val.max' hT₀_ne) (max'_mem T₀.val hT₀_ne)
    nlinarith
  let L := jb.val - ja.val
  have hb_eq : b = a + L * d_max := by
    change (T₀.val.max' hT₀_ne).val = (T₀.val.min' hT₀_ne).val + (jb.val - ja.val) * d_max
    rw [hja, hjb, Nat.sub_mul]
    have : ja.val * d_max ≤ jb.val * d_max := Nat.mul_le_mul_right d_max hja_le_jb
    omega
  have hL_le : L ≤ 2 * m := by
    have : jb.val ≤ 2 * m := Nat.lt_succ_iff.mp jb.isLt
    omega
  have hL_ge : q ≤ L := by
    have h1 := card_sub_one_mul_faceGcd_le_span (n := n) (F := T₀.val) (by omega)
    simp only [hT₀_card, hT₀_gcd] at h1
    change q * d_max ≤ b - a at h1
    rw [hb_eq, Nat.add_sub_cancel_left] at h1
    exact Nat.le_of_mul_le_mul_right h1 hd₀
  have hb_lt_n : b < n := (T₀.val.max' hT₀_ne).isLt
  let I : Finset (Fin n) := (Finset.range (L + 1)).attach.image
    (fun t => ⟨a + t.1 * d_max, by
      have ht : t.1 ≤ L := Nat.lt_succ_iff.mp (mem_range.mp t.2)
      have : a + t.1 * d_max ≤ a + L * d_max := Nat.add_le_add_left (Nat.mul_le_mul_right d_max ht) a
      omega⟩)
  have hmem_I_iff : ∀ x : Fin n, x ∈ I ↔ ∃ t ≤ L, x.val = a + t * d_max := by
    intro x
    simp only [I, mem_image, mem_attach, true_and, Subtype.exists, mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨t, ht, hxt⟩
      exact ⟨t, ht, by rw [← hxt]⟩
    · rintro ⟨t, ht, hxt⟩
      exact ⟨t, ht, Fin.ext hxt.symm⟩
  have hI_card : I.card = L + 1 := by
    rw [card_image_of_injOn]
    · rw [card_attach, card_range]
    · intro t₁ _ t₂ _ heq
      have hv := congrArg Fin.val heq
      dsimp only at hv
      exact Subtype.ext (Nat.eq_of_mul_eq_mul_right hd₀ (by omega))
  have hI_prog : IsProgressionFace (2 * m) I := by
    refine ⟨a₀, d_max, hd₀, hlt₀, fun x hx => ?_⟩
    rw [hmem_I_iff] at hx
    rcases hx with ⟨t, ht, hxt⟩
    refine ⟨⟨ja.val + t, by omega⟩, ?_⟩
    change x.val = a₀ + (ja.val + t) * d_max
    change a = a₀ + ja.val * d_max at hja
    rw [hxt, hja]
    ring
  have hT₀_sub_I : T₀.val ⊆ I := by
    intro x hx
    rcases hmem₀ x hx with ⟨jv, hjv⟩
    have hx_ge : a ≤ x.val := min'_le T₀.val x hx
    have hx_le : x.val ≤ b := le_max' T₀.val x hx
    have hjv_ge : ja.val ≤ jv.val := by nlinarith
    have hjv_le : jv.val ≤ jb.val := by nlinarith
    rw [hmem_I_iff]
    refine ⟨jv.val - ja.val, by omega, ?_⟩
    change a = a₀ + ja.val * d_max at hja
    rw [hjv, hja, Nat.sub_mul]
    have : ja.val * d_max ≤ jv.val * d_max := Nat.mul_le_mul_right d_max hjv_ge
    omega
  let fa : Fin n := ⟨a, by omega⟩
  let fb : Fin n := ⟨b, hb_lt_n⟩
  have hfa_I : fa ∈ I := (hmem_I_iff fa).mpr ⟨0, by omega, by simp [fa]⟩
  have hfb_I : fb ∈ I := (hmem_I_iff fb).mpr ⟨L, le_rfl, by simp [fb, hb_eq]⟩
  have hfa_lt_fb : fa < fb := by
    change a < b
    rw [hb_eq]
    have : 0 < L * d_max := Nat.mul_pos (by omega) hd₀
    omega
  have hfa_T₀ : fa ∈ T₀.val := min'_mem T₀.val hT₀_ne
  have hfb_T₀ : fb ∈ T₀.val := max'_mem T₀.val hT₀_ne
  let Icirc : Finset (Fin n) := (I.erase fb).erase fa
  have hIcirc_card : Icirc.card = L - 1 := by
    have hfb_ne_fa : fa ∈ I.erase fb := mem_erase.mpr ⟨ne_of_lt hfa_lt_fb, hfa_I⟩
    rw [card_erase_of_mem hfb_ne_fa, card_erase_of_mem hfb_I, hI_card]
    omega
  have hI_mem_bounds : ∀ x ∈ I, fa ≤ x ∧ x ≤ fb := by
    intro x hx
    rw [hmem_I_iff] at hx
    rcases hx with ⟨t, ht, hxt⟩
    change a ≤ x.val ∧ x.val ≤ b
    have : t * d_max ≤ L * d_max := Nat.mul_le_mul_right d_max ht
    omega
  have hclaim : ∀ Scirc ∈ Icirc.powersetCard (q - 2),
      ∀ T : ↥(faces n (2 * m) (q + 1)), v T ≠ 0 →
      insert fa (insert fb Scirc) ⊆ T.val → T.val ⊆ I :=
    fun Scirc hSc T hTv hST =>
      even_upper_half_claim hm hq_low v d_max a b L hd_max_pos hb_eq hL_ge hL_le hb_lt_n
        hhd_le hhspan_le I hmem_I_iff fa fb rfl rfl hfa_I hfb_I hfa_lt_fb hI_mem_bounds
        Icirc rfl Scirc hSc T hTv hST
  exact hT₀_v (even_upper_half_finish hm hq_low hq_high v hv I Icirc fa fb hI_prog rfl
    (by rw [hIcirc_card]; omega) hfa_I hfb_I hfa_lt_fb hclaim T₀ hT₀_card hT₀_sub_I
    hfa_T₀ hfb_T₀)

theorem hasWeakLefschetz_even {k n : ℕ} (hk3 : 3 ≤ k) (hk : Even k) (_hn : k < n) :
    HasWeakLefschetz n k := by
  rcases hk with ⟨m, hm⟩
  have hk_eq : k = 2 * m := by omega
  subst hk_eq
  have hm1 : 1 ≤ m := by omega
  intro q
  by_cases hq1 : q ≤ m
  · exact even_lower_half hq1
  · by_cases hq2 : q ≤ 2 * m
    · exact even_upper_half hm1 (by omega) hq2
    · have hempty : faces n (2 * m) (q + 1) = ∅ := faces_eq_empty_of_gt (by omega)
      have hcard0 : (faces n (2 * m) (q + 1)).card = 0 := by rw [hempty, card_empty]
      have hrank0 : (multiplicationMatrix n (2 * m) q).rank ≤ 0 := by
        calc
          (multiplicationMatrix n (2 * m) q).rank
            ≤ Fintype.card ↥(faces n (2 * m) (q + 1)) := Matrix.rank_le_card_height _
          _ = (faces n (2 * m) (q + 1)).card := Fintype.card_coe _
          _ = 0 := hcard0
      rw [hcard0, min_eq_right (Nat.zero_le _)]
      omega

end EvenPart

namespace OddK3

open Finset Matrix
open OMA.S_arxiv_2603_29978

lemma rank_lt_min_of_exists_mulVec_zero {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α β ℚ) (hcard : Fintype.card β ≤ Fintype.card α)
    (z : β → ℚ) (hz0 : z ≠ 0) (hz : M.mulVec z = 0) :
    M.rank < min (Fintype.card β) (Fintype.card α) := by
  have hnt : Nontrivial (LinearMap.ker M.mulVecLin) :=
    ⟨⟨⟨z, hz⟩, 0, fun h => hz0 (congrArg Subtype.val h)⟩⟩
  have hker : 0 < Module.finrank ℚ (LinearMap.ker M.mulVecLin) :=
    Module.finrank_pos_iff.mpr hnt
  have hsum := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hsum
  change M.rank + Module.finrank ℚ (LinearMap.ker M.mulVecLin) = Fintype.card β at hsum
  rw [min_eq_left hcard]
  omega

lemma rank_lt_min_of_exists_transpose_mulVec_zero {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] (M : Matrix α β ℚ) (hcard : Fintype.card α ≤ Fintype.card β)
    (v : α → ℚ) (hv0 : v ≠ 0) (hv : Mᵀ.mulVec v = 0) :
    M.rank < min (Fintype.card β) (Fintype.card α) := by
  have hT := rank_lt_min_of_exists_mulVec_zero Mᵀ hcard v hv0 hv
  rw [Matrix.rank_transpose, min_comm] at hT
  exact hT

lemma mem_faces_iff {n k q : ℕ} {F : Finset (Fin n)} :
    F ∈ faces n k q ↔ F.card = q ∧ IsProgressionFace k F := by
  classical
  simp [faces, mem_filter, mem_powersetCard]

lemma mulVec_multiplicationMatrix_apply {n k q : ℕ}
    (z : ↥(faces n k q) → ℚ) (B : ↥(faces n k (q + 1))) :
    (multiplicationMatrix n k q).mulVec z B =
      ∑ A : ↥(faces n k q), if A.val ⊆ B.val then z A else 0 := by
  simp [multiplicationMatrix, Matrix.mulVec, dotProduct]

lemma transpose_mulVec_multiplicationMatrix_apply {n k q : ℕ}
    (v : ↥(faces n k (q + 1)) → ℚ) (A : ↥(faces n k q)) :
    (multiplicationMatrix n k q)ᵀ.mulVec v A =
      ∑ B : ↥(faces n k (q + 1)), if A.val ⊆ B.val then v B else 0 := by
  simp [multiplicationMatrix, Matrix.mulVec, dotProduct]

/-! ### Part 3.1: `k = 3` -/

lemma powersetCard_two_triple {α : Type*} [DecidableEq α] {x y z : α}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ({x, y, z} : Finset α).powersetCard 2 = {{x, y}, {y, z}, {x, z}} := by
  ext S
  simp only [mem_powersetCard, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hS, hcard⟩
    by_cases hx : x ∈ S
    · by_cases hy : y ∈ S
      · left
        exact (Finset.eq_of_subset_of_card_le
          (insert_subset hx (singleton_subset_iff.mpr hy))
          (by rw [hcard, card_pair hxy])).symm
      · right; right
        have hz : z ∈ S := by
          have : (S.erase x).Nonempty := by
            rw [← card_pos, card_erase_of_mem hx, hcard]; omega
          rcases this with ⟨w, hw⟩
          rw [mem_erase] at hw
          have hmem := hS hw.2
          simp only [mem_insert, mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact absurd rfl hw.1
          · exact absurd hw.2 hy
          · exact hw.2
        exact (Finset.eq_of_subset_of_card_le
          (insert_subset hx (singleton_subset_iff.mpr hz))
          (by rw [hcard, card_pair hxz])).symm
    · right; left
      have hS' : S ⊆ {y, z} := by
        intro w hw
        have hmem := hS hw
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact absurd hw hx
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_singleton_self _)
      exact Finset.eq_of_subset_of_card_le hS' (by rw [hcard, card_pair hyz])
  · rintro (rfl | rfl | rfl)
    · exact ⟨fun w hw => by simp only [mem_insert, mem_singleton] at hw ⊢; tauto, card_pair hxy⟩
    · exact ⟨fun w hw => by simp only [mem_insert, mem_singleton] at hw ⊢; tauto, card_pair hyz⟩
    · exact ⟨fun w hw => by simp only [mem_insert, mem_singleton] at hw ⊢; tauto, card_pair hxz⟩

lemma pair_span_val {n : ℕ} {x y : Fin n} (h : x < y) :
    (({x, y} : Finset (Fin n)).max' (by simp)).val -
      (({x, y} : Finset (Fin n)).min' (by simp)).val = y.val - x.val := by
  have hmax : ({x, y} : Finset (Fin n)).max' (by simp) = y := by
    apply le_antisymm
    · apply max'_le
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact h.le
      · rw [mem_singleton.mp hw]
    · exact le_max' _ _ (mem_insert_of_mem (mem_singleton_self _))
  have hmin : ({x, y} : Finset (Fin n)).min' (by simp) = x := by
    apply le_antisymm
    · exact min'_le _ _ (mem_insert_self _ _)
    · apply le_min'
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact le_rfl
      · rw [mem_singleton.mp hw]; exact h.le
  rw [hmax, hmin]

lemma padicVal_two_mul {d : ℕ} (hd : 0 < d) :
    padicValNat 2 (2 * d) = padicValNat 2 d + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValNat.mul (by omega) (by omega), padicValNat_self, add_comm]

lemma padicVal_three_mul {d : ℕ} (hd : 0 < d) :
    padicValNat 2 (3 * d) = padicValNat 2 d := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValNat.mul (by omega) (by omega),
    padicValNat.eq_zero_of_not_dvd (by decide), zero_add]

lemma k3_ker_exists {n : ℕ} (hn : 4 ≤ n) :
    ∃ z : ↥(faces n 3 2) → ℚ, z ≠ 0 ∧ (multiplicationMatrix n 3 2).mulVec z = 0 := by
  classical
  let z : ↥(faces n 3 2) → ℚ := fun S =>
    if h : S.val.Nonempty then
      (-2 : ℚ) ^ padicValNat 2 ((S.val.max' h).val - (S.val.min' h).val)
    else 0
  refine ⟨z, ?_, ?_⟩
  · intro hz0
    let p0 : Fin n := ⟨0, by omega⟩
    let p1 : Fin n := ⟨1, by omega⟩
    have hS0 : ({p0, p1} : Finset (Fin n)) ∈ faces n 3 2 := by
      rw [mem_faces_iff]
      refine ⟨card_pair (by simp [Fin.ext_iff, p0, p1]), 0, 1, by omega, by omega, ?_⟩
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact ⟨0, by simp [p0]⟩
      · rw [mem_singleton.mp hv]; exact ⟨1, by simp [p1]⟩
    have hval := congrFun hz0 ⟨{p0, p1}, hS0⟩
    simp only [z, Pi.zero_apply, dif_pos (Finset.insert_nonempty _ _)] at hval
    rw [pair_span_val (show p0 < p1 by simp [Fin.lt_def, p0, p1])] at hval
    simp [p0, p1] at hval
  · ext B
    rw [mulVec_multiplicationMatrix_apply]
    simp only [Pi.zero_apply]
    rcases mem_faces_iff.mp B.2 with ⟨hBcard, a, d, hd, hlt, hmem⟩
    let mkPt : Fin 4 → Fin n := fun j => ⟨a + j.val * d, by nlinarith [j.isLt]⟩
    have hmk_inj : Function.Injective mkPt := by
      intro j₁ j₂ heq
      have hv := congrArg Fin.val heq
      dsimp only [mkPt] at hv
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd (by omega))
    have hmk_lt : ∀ {j₁ j₂ : Fin 4}, j₁ < j₂ → mkPt j₁ < mkPt j₂ := by
      intro j₁ j₂ h
      change a + j₁.val * d < a + j₂.val * d
      have : j₁.val < j₂.val := h
      nlinarith
    let P : Finset (Fin n) := (Finset.univ : Finset (Fin 4)).image mkPt
    have hBP : B.val ⊆ P := by
      intro v hv
      rcases hmem v hv with ⟨j, hj⟩
      rw [mem_image]
      exact ⟨j, mem_univ j, Fin.ext hj.symm⟩
    have hPcard : P.card = 4 := by
      rw [card_image_of_injective _ hmk_inj, card_fin]
    have hdiff_card : (P \ B.val).card = 1 := by
      rw [card_sdiff_of_subset hBP, hPcard, hBcard]
    rcases card_eq_one.mp hdiff_card with ⟨w, hw⟩
    have hwP : w ∈ P := (mem_sdiff.mp (hw ▸ mem_singleton_self w)).1
    rw [mem_image] at hwP
    rcases hwP with ⟨jmiss, -, rfl⟩
    have hB_eq : B.val = ((Finset.univ : Finset (Fin 4)).erase jmiss).image mkPt := by
      ext v
      simp only [mem_image, mem_erase, mem_univ, and_true]
      constructor
      · intro hv
        rcases hmem v hv with ⟨j, hj⟩
        have hv_eq : mkPt j = v := Fin.ext hj.symm
        refine ⟨j, fun heq => ?_, hv_eq⟩
        have h1 : mkPt jmiss ∈ P \ B.val := by rw [hw]; exact mem_singleton_self _
        rw [mem_sdiff] at h1
        exact h1.2 (heq ▸ hv_eq ▸ hv)
      · rintro ⟨j, hne, rfl⟩
        by_contra hvB
        have hmem_diff : mkPt j ∈ P \ B.val := mem_sdiff.mpr ⟨mem_image.mpr ⟨j, mem_univ j, rfl⟩, hvB⟩
        rw [hw, mem_singleton] at hmem_diff
        exact hne (hmk_inj hmem_diff)
    -- Rewrite sum over A : faces n 3 2 with A ⊆ B to sum over B.val.powersetCard 2
    let zext : Finset (Fin n) → ℚ := fun S =>
      if h : S.Nonempty then (-2 : ℚ) ^ padicValNat 2 ((S.max' h).val - (S.min' h).val) else 0
    have hsum_eq : (∑ A : ↥(faces n 3 2), if A.val ⊆ B.val then z A else 0) =
        ∑ S ∈ B.val.powersetCard 2, zext S := by
      have hcoe : (∑ A : ↥(faces n 3 2), if A.val ⊆ B.val then z A else 0) =
          ∑ S ∈ faces n 3 2, if S ⊆ B.val then zext S else 0 := by
        have h1 : (∑ A : ↥(faces n 3 2), if A.val ⊆ B.val then z A else 0) =
            ∑ A : ↥(faces n 3 2), if A.val ⊆ B.val then zext A.val else 0 :=
          sum_congr rfl fun A _ => by by_cases hAB : A.val ⊆ B.val <;> simp [z, zext, hAB]
        rw [h1, Finset.sum_coe_sort (faces n 3 2) (fun S => if S ⊆ B.val then zext S else 0)]
      rw [hcoe, ← sum_filter]
      have hflt : (faces n 3 2).filter (fun S => S ⊆ B.val) = B.val.powersetCard 2 := by
        ext S
        simp only [mem_filter, mem_faces_iff, mem_powersetCard]
        constructor
        · rintro ⟨⟨hSc, -⟩, hSB⟩; exact ⟨hSB, hSc⟩
        · rintro ⟨hSB, hSc⟩
          exact ⟨⟨hSc, a, d, hd, hlt, fun v hv => hmem v (hSB hv)⟩, hSB⟩
      rw [hflt]
    rw [hsum_eq]
    have htriple_sum : ∀ {x y z0 : Fin n}, x < y → y < z0 → B.val = {x, y, z0} →
        ((y.val - x.val = d ∧ z0.val - y.val = d ∧ z0.val - x.val = 2 * d) ∨
         (y.val - x.val = 2 * d ∧ z0.val - y.val = d ∧ z0.val - x.val = 3 * d) ∨
         (y.val - x.val = d ∧ z0.val - y.val = 2 * d ∧ z0.val - x.val = 3 * d)) →
        ∑ S ∈ B.val.powersetCard 2, zext S = 0 := by
      intro x y z0 hxy hyz hBeq hdiffs
      have hxz : x < z0 := lt_trans hxy hyz
      rw [hBeq, powersetCard_two_triple (ne_of_lt hxy) (ne_of_lt hyz) (ne_of_lt hxz)]
      have h12 : ({x, y} : Finset (Fin n)) ≠ {y, z0} := by
        intro h; have : x ∈ ({y, z0} : Finset (Fin n)) := h ▸ mem_insert_self _ _
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl
        · exact ne_of_lt hxy rfl
        · exact ne_of_lt hxz rfl
      have h13 : ({x, y} : Finset (Fin n)) ≠ {x, z0} := by
        intro h; have : y ∈ ({x, z0} : Finset (Fin n)) := h ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl
        · exact ne_of_lt hxy rfl
        · exact ne_of_lt hyz rfl
      have h23 : ({y, z0} : Finset (Fin n)) ≠ {x, z0} := by
        intro h; have : y ∈ ({x, z0} : Finset (Fin n)) := h ▸ mem_insert_self _ _
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl
        · exact ne_of_lt hxy rfl
        · exact ne_of_lt hyz rfl
      rw [sum_insert (by simp [h12, h13]), sum_insert (by simp [h23]), sum_singleton]
      simp only [zext, dif_pos (Finset.insert_nonempty _ _),
        pair_span_val hxy, pair_span_val hyz, pair_span_val hxz]
      rcases hdiffs with ⟨d1, d2, d3⟩ | ⟨d1, d2, d3⟩ | ⟨d1, d2, d3⟩
      · rw [d1, d2, d3, padicVal_two_mul hd, pow_succ]; ring
      · rw [d1, d2, d3, padicVal_two_mul hd, padicVal_three_mul hd, pow_succ]; ring
      · rw [d1, d2, d3, padicVal_two_mul hd, padicVal_three_mul hd, pow_succ]; ring
    fin_cases jmiss
    · refine htriple_sum (x := mkPt 1) (y := mkPt 2) (z0 := mkPt 3)
        (hmk_lt (by decide)) (hmk_lt (by decide)) ?_ (Or.inl ?_)
      · have h_er : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
        dsimp only at hB_eq
        rw [show (⟨0, by decide⟩ : Fin 4) = 0 from Fin.ext rfl] at hB_eq
        rw [hB_eq, h_er, image_insert, image_insert, image_singleton]
      · simp [mkPt]; omega
    · refine htriple_sum (x := mkPt 0) (y := mkPt 2) (z0 := mkPt 3)
        (hmk_lt (by decide)) (hmk_lt (by decide)) ?_ (Or.inr (Or.inl ?_))
      · have h_er : (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
        dsimp only at hB_eq
        rw [show (⟨1, by decide⟩ : Fin 4) = 1 from Fin.ext rfl] at hB_eq
        rw [hB_eq, h_er, image_insert, image_insert, image_singleton]
      · simp [mkPt]; omega
    · refine htriple_sum (x := mkPt 0) (y := mkPt 1) (z0 := mkPt 3)
        (hmk_lt (by decide)) (hmk_lt (by decide)) ?_ (Or.inr (Or.inr ?_))
      · have h_er : (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
        dsimp only at hB_eq
        rw [show (⟨2, by decide⟩ : Fin 4) = 2 from Fin.ext rfl] at hB_eq
        rw [hB_eq, h_er, image_insert, image_insert, image_singleton]
      · simp [mkPt]; omega
    · refine htriple_sum (x := mkPt 0) (y := mkPt 1) (z0 := mkPt 2)
        (hmk_lt (by decide)) (hmk_lt (by decide)) ?_ (Or.inl ?_)
      · have h_er : (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
        dsimp only at hB_eq
        rw [show (⟨3, by decide⟩ : Fin 4) = 3 from Fin.ext rfl] at hB_eq
        rw [hB_eq, h_er, image_insert, image_insert, image_singleton]
      · simp [mkPt]; omega

lemma triple_eq_iff {α : Type*} [DecidableEq α] [LinearOrder α] {x₁ y₁ z₁ x₂ y₂ z₂ : α}
    (h1 : x₁ < y₁) (h1' : y₁ < z₁) (h2 : x₂ < y₂) (h2' : y₂ < z₂) :
    ({x₁, y₁, z₁} : Finset α) = {x₂, y₂, z₂} ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  constructor
  · intro h
    have hx₁ : x₁ ∈ ({x₂, y₂, z₂} : Finset α) := h ▸ mem_insert_self _ _
    have hy₁ : y₁ ∈ ({x₂, y₂, z₂} : Finset α) := h ▸ mem_insert_of_mem (mem_insert_self _ _)
    have hz₁ : z₁ ∈ ({x₂, y₂, z₂} : Finset α) := h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    have hx₂ : x₂ ∈ ({x₁, y₁, z₁} : Finset α) := h.symm ▸ mem_insert_self _ _
    have hy₂ : y₂ ∈ ({x₁, y₁, z₁} : Finset α) := h.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
    have hz₂ : z₂ ∈ ({x₁, y₁, z₁} : Finset α) := h.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    simp only [mem_insert, mem_singleton] at hx₁ hy₁ hz₁ hx₂ hy₂ hz₂
    have hxz₁ : x₁ < z₁ := lt_trans h1 h1'
    have hxz₂ : x₂ < z₂ := lt_trans h2 h2'
    have hx : x₁ = x₂ := by
      rcases hx₁ with rfl | rfl | rfl
      · rfl
      · rcases hx₂ with rfl | rfl | rfl <;> order
      · rcases hx₂ with rfl | rfl | rfl <;> order
    have hz : z₁ = z₂ := by
      rcases hz₁ with rfl | rfl | rfl
      · rcases hz₂ with rfl | rfl | rfl <;> order
      · rcases hz₂ with rfl | rfl | rfl <;> order
      · rfl
    subst hx; subst hz
    have hy : y₁ = y₂ := by
      rcases hy₁ with rfl | rfl | rfl
      · order
      · rfl
      · order
    exact ⟨rfl, hy, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

lemma sum_Icc_one_mul_two (M : ℕ) : 2 * (∑ g ∈ Icc 1 M, g) = M * (M + 1) := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [← Ico_insert_right (by omega : 1 ≤ k + 1), sum_insert (by simp),
      Ico_add_one_right_eq_Icc, mul_add, ih]
    ring

private lemma k3_arith_ineq (n g1 g2 : ℕ) (hn : 40 ≤ n)
    (hg1a : 4 * g1 ≤ n) (hg1b : n ≤ 4 * g1 + 3)
    (hg2a : 3 * g2 ≤ n - 1) (hg2b : n - 1 ≤ 3 * g2 + 2) :
    (n : ℤ) * ((n : ℤ) - 1) ≤
      (8 * (g2 : ℤ) - 2 * g1) * n - 12 * g2 * (g2 + 1) + 4 * g1 * (g1 + 1) := by
  have hn_int : (40 : ℤ) ≤ n := by exact_mod_cast hn
  have hz1 : 4 * (g1 : ℤ) ≤ n ∧ (n : ℤ) ≤ 4 * g1 + 3 :=
    ⟨by exact_mod_cast hg1a, by exact_mod_cast hg1b⟩
  have hz2 : 3 * (g2 : ℤ) ≤ (n : ℤ) - 1 ∧ (n : ℤ) - 1 ≤ 3 * g2 + 2 := by omega
  have hsq1 : (0 : ℤ) ≤ (4 * (g1 : ℤ) - n) ^ 2 := sq_nonneg _
  have hsq2 : ((n : ℤ) - 3 * g2) ^ 2 ≤ 9 := by
    have h1 : (1 : ℤ) ≤ (n : ℤ) - 3 * g2 := by linarith
    have h2 : (n : ℤ) - 3 * g2 ≤ 3 := by linarith
    nlinarith
  have hid : 12 * ((8 * (g2 : ℤ) - 2 * g1) * n - 12 * g2 * (g2 + 1) + 4 * g1 * (g1 + 1) -
      (n : ℤ) * ((n : ℤ) - 1)) =
      ((n : ℤ) ^ 2 - 36 * n - 144) + 16 * (9 - ((n : ℤ) - 3 * g2) ^ 2) +
        48 * ((n : ℤ) - 3 * g2) + 3 * (4 * (g1 : ℤ) - n) ^ 2 + 12 * (4 * g1) := by
    ring
  have hquad : (0 : ℤ) ≤ (n : ℤ) ^ 2 - 36 * n - 144 := by nlinarith
  have hg1_nn : (0 : ℤ) ≤ g1 := Int.natCast_nonneg g1
  linarith

lemma k3_card_le {n : ℕ} (hn : 40 ≤ n) : (faces n 3 2).card ≤ (faces n 3 3).card := by
  classical
  have h2_le : 2 * (faces n 3 2).card ≤ n * (n - 1) := by
    have hsub : faces n 3 2 ⊆ (Finset.univ : Finset (Fin n)).powersetCard 2 := filter_subset _ _
    have hcard : (faces n 3 2).card ≤ n.choose 2 :=
      (card_le_card hsub).trans_eq (by simp [card_powersetCard, Fintype.card_fin])
    have hch : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    omega
  set g1 := n / 4
  set g2 := (n - 1) / 3
  have hg1_le_g2 : g1 ≤ g2 := by omega
  let D0a : Finset (ℕ × ℕ × ℕ) :=
    (Icc 1 g1).biUnion fun g => (range (n - 2 * g)).image fun a1 => (0, g, a1)
  let D0b : Finset (ℕ × ℕ × ℕ) :=
    (Icc (g1 + 1) g2).biUnion fun g => (range (n - 3 * g)).image fun a1 => (0, g, a1)
  let D3 : Finset (ℕ × ℕ × ℕ) :=
    (Icc (g1 + 1) g2).biUnion fun g => (range (n - 3 * g)).image fun a1 => (3, g, a1)
  let D1 : Finset (ℕ × ℕ × ℕ) :=
    (Icc 1 g2).biUnion fun g => (range (n - 3 * g)).image fun a1 => (1, g, a1)
  let D2 : Finset (ℕ × ℕ × ℕ) :=
    (Icc 1 g2).biUnion fun g => (range (n - 3 * g)).image fun a1 => (2, g, a1)
  let D : Finset (ℕ × ℕ × ℕ) := D0a ∪ D0b ∪ D3 ∪ D1 ∪ D2
  have hD_card : D.card =
      (∑ g ∈ Icc 1 g1, (n - 2 * g)) +
      (∑ g ∈ Icc (g1 + 1) g2, (n - 3 * g)) +
      (∑ g ∈ Icc (g1 + 1) g2, (n - 3 * g)) +
      (∑ g ∈ Icc 1 g2, (n - 3 * g)) +
      (∑ g ∈ Icc 1 g2, (n - 3 * g)) := by
    have hdisj_bi : ∀ (s : Finset ℕ) (sh : ℕ) (f : ℕ → ℕ),
        ((s.biUnion fun g => (range (f g)).image fun a1 => (sh, g, a1))).card =
        ∑ g ∈ s, f g := by
      intro s sh f
      rw [card_biUnion]
      · refine sum_congr rfl fun g _ => ?_
        rw [card_image_of_injOn, card_range]
        intro x _ y _ hxy
        exact (Prod.mk.inj (Prod.mk.inj hxy).2).2
      · intro g₁ _ g₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        rintro ⟨s', g', a'⟩ h1 h2
        rw [mem_image] at h1 h2
        rcases h1 with ⟨_, _, h1'⟩
        rcases h2 with ⟨_, _, h2'⟩
        have hg1 : g₁ = g' := by injection h1' with _ h1''; injection h1''
        have hg2 : g₂ = g' := by injection h2' with _ h2''; injection h2''
        exact hne (hg1.trans hg2.symm)
    have hdisj_0a_0b : Disjoint D0a D0b := by
      rw [Finset.disjoint_left]
      rintro ⟨sh, g, a1⟩ h1 h2
      simp only [D0a, D0b, mem_biUnion, mem_image, mem_Icc, mem_range] at h1 h2
      rcases h1 with ⟨g', ⟨_, hg'⟩, _, _, h1'⟩
      rcases h2 with ⟨g'', ⟨hg'', _⟩, _, _, h2'⟩
      have : g' = g'' := by
        have e1 : g' = g := by injection h1' with _ h1''; injection h1''
        have e2 : g'' = g := by injection h2' with _ h2''; injection h2''
        exact e1.trans e2.symm
      omega
    have hdisj_sh : ∀ {s₁ s₂ : Finset (ℕ × ℕ × ℕ)} {k₁ k₂ : ℕ}, k₁ ≠ k₂ →
        (∀ x ∈ s₁, x.1 = k₁) → (∀ x ∈ s₂, x.1 = k₂) → Disjoint s₁ s₂ := by
      intro s₁ s₂ k₁ k₂ hne hs1 hs2
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((hs1 x hx1).symm.trans (hs2 x hx2))
    have h0a_sh : ∀ x ∈ D0a, x.1 = 0 := by
      intro x hx; simp only [D0a, mem_biUnion, mem_image] at hx
      rcases hx with ⟨_, _, _, _, rfl⟩; rfl
    have h0b_sh : ∀ x ∈ D0b, x.1 = 0 := by
      intro x hx; simp only [D0b, mem_biUnion, mem_image] at hx
      rcases hx with ⟨_, _, _, _, rfl⟩; rfl
    have h3_sh : ∀ x ∈ D3, x.1 = 3 := by
      intro x hx; simp only [D3, mem_biUnion, mem_image] at hx
      rcases hx with ⟨_, _, _, _, rfl⟩; rfl
    have h1_sh : ∀ x ∈ D1, x.1 = 1 := by
      intro x hx; simp only [D1, mem_biUnion, mem_image] at hx
      rcases hx with ⟨_, _, _, _, rfl⟩; rfl
    have h2_sh : ∀ x ∈ D2, x.1 = 2 := by
      intro x hx; simp only [D2, mem_biUnion, mem_image] at hx
      rcases hx with ⟨_, _, _, _, rfl⟩; rfl
    have h01 : Disjoint (D0a ∪ D0b) D3 := by
      rw [disjoint_union_left]
      exact ⟨hdisj_sh (by decide) h0a_sh h3_sh, hdisj_sh (by decide) h0b_sh h3_sh⟩
    have h012 : Disjoint (D0a ∪ D0b ∪ D3) D1 := by
      rw [disjoint_union_left, disjoint_union_left]
      exact ⟨⟨hdisj_sh (by decide) h0a_sh h1_sh, hdisj_sh (by decide) h0b_sh h1_sh⟩,
        hdisj_sh (by decide) h3_sh h1_sh⟩
    have h0123 : Disjoint (D0a ∪ D0b ∪ D3 ∪ D1) D2 := by
      rw [disjoint_union_left, disjoint_union_left, disjoint_union_left]
      exact ⟨⟨⟨hdisj_sh (by decide) h0a_sh h2_sh, hdisj_sh (by decide) h0b_sh h2_sh⟩,
        hdisj_sh (by decide) h3_sh h2_sh⟩, hdisj_sh (by decide) h1_sh h2_sh⟩
    dsimp only [D]
    rw [card_union_of_disjoint h0123, card_union_of_disjoint h012,
      card_union_of_disjoint h01, card_union_of_disjoint hdisj_0a_0b]
    rw [hdisj_bi _ 0 (fun g => n - 2 * g), hdisj_bi _ 0 (fun g => n - 3 * g),
      hdisj_bi _ 3 (fun g => n - 3 * g), hdisj_bi _ 1 (fun g => n - 3 * g),
      hdisj_bi _ 2 (fun g => n - 3 * g)]
  let mapTriple : ℕ × ℕ × ℕ → Finset (Fin n) := fun ⟨sh, g, a1⟩ =>
    if h : sh = 0 ∧ a1 + 2 * g < n then
      {⟨a1, by omega⟩, ⟨a1 + g, by omega⟩, ⟨a1 + 2 * g, h.2⟩}
    else if h : sh = 1 ∧ a1 + 3 * g < n then
      {⟨a1, by omega⟩, ⟨a1 + g, by omega⟩, ⟨a1 + 3 * g, h.2⟩}
    else if h : sh = 2 ∧ a1 + 3 * g < n then
      {⟨a1, by omega⟩, ⟨a1 + 2 * g, by omega⟩, ⟨a1 + 3 * g, h.2⟩}
    else if h : sh = 3 ∧ a1 + 3 * g < n then
      {⟨a1 + g, by omega⟩, ⟨a1 + 2 * g, by omega⟩, ⟨a1 + 3 * g, h.2⟩}
    else ∅
  have hD_mem : ∀ p ∈ D, mapTriple p ∈ faces n 3 3 := by
    intro ⟨sh, g, a1⟩ hp
    have hmk3 : ∀ (x y z : ℕ) (hx : x < n) (hy : y < n) (hz : z < n),
        x < y → y < z →
        ({⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩} : Finset (Fin n)).card = 3 := by
      intro x y z hx hy hz hxy hyz
      have h1 : (⟨x, hx⟩ : Fin n) ≠ ⟨y, hy⟩ := by simp [Fin.ext_iff]; omega
      have h2 : (⟨x, hx⟩ : Fin n) ≠ ⟨z, hz⟩ := by simp [Fin.ext_iff]; omega
      have h3 : (⟨y, hy⟩ : Fin n) ≠ ⟨z, hz⟩ := by simp [Fin.ext_iff]; omega
      rw [card_insert_of_notMem (by simp [h1, h2]), card_pair h3]
    simp only [D, D0a, D0b, D3, D1, D2, mem_union, mem_biUnion, mem_image, mem_Icc, mem_range] at hp
    rcases hp with (((⟨g', ⟨hg1, hg2⟩, a', ha', heq⟩ | ⟨g', ⟨hg1, hg2⟩, a', ha', heq⟩) |
        ⟨g', ⟨hg1, hg2⟩, a', ha', heq⟩) | ⟨g', ⟨hg1, hg2⟩, a', ha', heq⟩) |
        ⟨g', ⟨hg1, hg2⟩, a', ha', heq⟩
    · obtain ⟨rfl, rfl, rfl⟩ := heq
      have hlt2 : a1 + 2 * g < n := by omega
      have h0 : mapTriple (0, g, a1) = {⟨a1, by omega⟩, ⟨a1 + g, by omega⟩, ⟨a1 + 2 * g, hlt2⟩} := by
        dsimp only [mapTriple]; rw [dif_pos ⟨rfl, hlt2⟩]
      rw [h0, mem_faces_iff]
      refine ⟨hmk3 _ _ _ _ _ _ (by omega) (by omega), ?_⟩
      by_cases hlt3 : a1 + 3 * g < n
      · refine ⟨a1, g, by omega, hlt3, fun v hv => ?_⟩
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · exact ⟨2, by simp⟩
      · have ha1_ge : g ≤ a1 := by omega
        refine ⟨a1 - g, g, by omega, by omega, fun v hv => ?_⟩
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨1, by dsimp; omega⟩
        · exact ⟨2, by dsimp; omega⟩
        · exact ⟨3, by dsimp; omega⟩
    · obtain ⟨rfl, rfl, rfl⟩ := heq
      have hlt2 : a1 + 2 * g < n := by omega
      have h0 : mapTriple (0, g, a1) = {⟨a1, by omega⟩, ⟨a1 + g, by omega⟩, ⟨a1 + 2 * g, hlt2⟩} := by
        dsimp only [mapTriple]; rw [dif_pos ⟨rfl, hlt2⟩]
      rw [h0, mem_faces_iff]
      refine ⟨hmk3 _ _ _ _ _ _ (by omega) (by omega), a1, g, by omega, by omega, fun v hv => ?_⟩
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨2, by simp⟩
    · obtain ⟨rfl, rfl, rfl⟩ := heq
      have hlt3 : a1 + 3 * g < n := by omega
      have h0 : mapTriple (3, g, a1) = {⟨a1 + g, by omega⟩, ⟨a1 + 2 * g, by omega⟩, ⟨a1 + 3 * g, hlt3⟩} := by
        dsimp only [mapTriple]
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos ⟨rfl, hlt3⟩]
      rw [h0, mem_faces_iff]
      refine ⟨hmk3 _ _ _ _ _ _ (by omega) (by omega), a1, g, by omega, hlt3, fun v hv => ?_⟩
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨1, by simp⟩
      · exact ⟨2, by simp⟩
      · exact ⟨3, by simp⟩
    · obtain ⟨rfl, rfl, rfl⟩ := heq
      have hlt3 : a1 + 3 * g < n := by omega
      have h0 : mapTriple (1, g, a1) = {⟨a1, by omega⟩, ⟨a1 + g, by omega⟩, ⟨a1 + 3 * g, hlt3⟩} := by
        dsimp only [mapTriple]
        rw [dif_neg (by omega), dif_pos ⟨rfl, hlt3⟩]
      rw [h0, mem_faces_iff]
      refine ⟨hmk3 _ _ _ _ _ _ (by omega) (by omega), a1, g, by omega, hlt3, fun v hv => ?_⟩
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨3, by simp⟩
    · obtain ⟨rfl, rfl, rfl⟩ := heq
      have hlt3 : a1 + 3 * g < n := by omega
      have h0 : mapTriple (2, g, a1) = {⟨a1, by omega⟩, ⟨a1 + 2 * g, by omega⟩, ⟨a1 + 3 * g, hlt3⟩} := by
        dsimp only [mapTriple]
        rw [dif_neg (by omega), dif_neg (by omega), dif_pos ⟨rfl, hlt3⟩]
      rw [h0, mem_faces_iff]
      refine ⟨hmk3 _ _ _ _ _ _ (by omega) (by omega), a1, g, by omega, hlt3, fun v hv => ?_⟩
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨2, by simp⟩
      · exact ⟨3, by simp⟩
  -- Canonical ordered representation (x, y, z) for every p in D
  have hD_inj : Set.InjOn mapTriple (D : Set (ℕ × ℕ × ℕ)) := by
    have hcanon : ∀ sh g a1, (sh, g, a1) ∈ D →
        ∃ x y z : Fin n, x < y ∧ y < z ∧ mapTriple (sh, g, a1) = {x, y, z} ∧
          ((sh = 0 ∧ (x.val = a1 ∧ y.val = a1 + g ∧ z.val = a1 + 2 * g ∧
              (g ≤ g1 ∨ a1 + 3 * g < n))) ∨
           (sh = 3 ∧ (x.val = a1 + g ∧ y.val = a1 + 2 * g ∧ z.val = a1 + 3 * g ∧
              g1 < g ∧ a1 + 3 * g < n)) ∨
           (sh = 1 ∧ (x.val = a1 ∧ y.val = a1 + g ∧ z.val = a1 + 3 * g ∧ 1 ≤ g)) ∨
           (sh = 2 ∧ (x.val = a1 ∧ y.val = a1 + 2 * g ∧ z.val = a1 + 3 * g ∧ 1 ≤ g))) := by
      intro sh g a1 hp
      simp only [D, D0a, D0b, D3, D1, D2, mem_union, mem_biUnion, mem_image, mem_Icc, mem_range] at hp
      rcases hp with (((⟨g', ⟨hg1, hg2⟩, a', ha', heq⟩ | ⟨g', ⟨hg1, hg2⟩, a', ha', heq⟩) |
          ⟨g', ⟨hg1, hg2⟩, a', ha', heq⟩) | ⟨g', ⟨hg1, hg2⟩, a', ha', heq⟩) |
          ⟨g', ⟨hg1, hg2⟩, a', ha', heq⟩
      · obtain ⟨rfl, rfl, rfl⟩ := heq
        have hlt2 : a1 + 2 * g < n := by omega
        refine ⟨⟨a1, by omega⟩, ⟨a1 + g, by omega⟩, ⟨a1 + 2 * g, hlt2⟩,
          by simp [Fin.lt_def]; omega, by simp [Fin.lt_def]; omega,
          by dsimp only [mapTriple]; rw [dif_pos ⟨rfl, hlt2⟩], ?_⟩
        left; exact ⟨rfl, rfl, rfl, rfl, Or.inl hg2⟩
      · obtain ⟨rfl, rfl, rfl⟩ := heq
        have hlt2 : a1 + 2 * g < n := by omega
        refine ⟨⟨a1, by omega⟩, ⟨a1 + g, by omega⟩, ⟨a1 + 2 * g, hlt2⟩,
          by simp [Fin.lt_def]; omega, by simp [Fin.lt_def]; omega,
          by dsimp only [mapTriple]; rw [dif_pos ⟨rfl, hlt2⟩], ?_⟩
        left; exact ⟨rfl, rfl, rfl, rfl, Or.inr (by omega)⟩
      · obtain ⟨rfl, rfl, rfl⟩ := heq
        have hlt3 : a1 + 3 * g < n := by omega
        refine ⟨⟨a1 + g, by omega⟩, ⟨a1 + 2 * g, by omega⟩, ⟨a1 + 3 * g, hlt3⟩,
          by simp [Fin.lt_def]; omega, by simp [Fin.lt_def]; omega,
          by dsimp only [mapTriple]
             rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos ⟨rfl, hlt3⟩], ?_⟩
        right; left; exact ⟨rfl, rfl, rfl, rfl, hg1, by omega⟩
      · obtain ⟨rfl, rfl, rfl⟩ := heq
        have hlt3 : a1 + 3 * g < n := by omega
        refine ⟨⟨a1, by omega⟩, ⟨a1 + g, by omega⟩, ⟨a1 + 3 * g, hlt3⟩,
          by simp [Fin.lt_def]; omega, by simp [Fin.lt_def]; omega,
          by dsimp only [mapTriple]; rw [dif_neg (by omega), dif_pos ⟨rfl, hlt3⟩], ?_⟩
        right; right; left; exact ⟨rfl, rfl, rfl, rfl, hg1⟩
      · obtain ⟨rfl, rfl, rfl⟩ := heq
        have hlt3 : a1 + 3 * g < n := by omega
        refine ⟨⟨a1, by omega⟩, ⟨a1 + 2 * g, by omega⟩, ⟨a1 + 3 * g, hlt3⟩,
          by simp [Fin.lt_def]; omega, by simp [Fin.lt_def]; omega,
          by dsimp only [mapTriple]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos ⟨rfl, hlt3⟩], ?_⟩
        right; right; right; exact ⟨rfl, rfl, rfl, rfl, hg1⟩
    rintro ⟨sh1, g_1, a_1⟩ hp1 ⟨sh2, g_2, a_2⟩ hp2 heq
    rcases hcanon sh1 g_1 a_1 hp1 with ⟨x1, y1, z1, h1a, h1b, hm1, hc1⟩
    rcases hcanon sh2 g_2 a_2 hp2 with ⟨x2, y2, z2, h2a, h2b, hm2, hc2⟩
    have hset : ({x1, y1, z1} : Finset (Fin n)) = {x2, y2, z2} := by rw [← hm1, ← hm2, heq]
    rcases (triple_eq_iff h1a h1b h2a h2b).mp hset with ⟨hx, hy, hz⟩
    have hxv : x1.val = x2.val := congrArg Fin.val hx
    have hyv : y1.val = y2.val := congrArg Fin.val hy
    have hzv : z1.val = z2.val := congrArg Fin.val hz
    rcases hc1 with ⟨rfl, hx1, hy1, hz1, hor1⟩ | ⟨rfl, hx1, hy1, hz1, hg1_gt, hlt1⟩ |
        ⟨rfl, hx1, hy1, hz1, hg1⟩ | ⟨rfl, hx1, hy1, hz1, hg1⟩ <;>
    rcases hc2 with ⟨rfl, hx2, hy2, hz2, hor2⟩ | ⟨rfl, hx2, hy2, hz2, hg2_gt, hlt2⟩ |
        ⟨rfl, hx2, hy2, hz2, hg2⟩ | ⟨rfl, hx2, hy2, hz2, hg2⟩
    · have : g_1 = g_2 ∧ a_1 = a_2 := by omega
      simp [this]
    · have hg : g_1 = g_2 := by omega
      subst hg
      rcases hor1 with hle | hlt1
      · omega
      · have : x1.val < n - 3 * g_1 := by omega
        omega
    · omega
    · omega
    · have hg : g_1 = g_2 := by omega
      subst hg
      rcases hor2 with hle | hlt2
      · omega
      · omega
    · have : g_1 = g_2 ∧ a_1 = a_2 := by omega
      simp [this]
    · omega
    · omega
    · omega
    · omega
    · have : g_1 = g_2 ∧ a_1 = a_2 := by omega
      simp [this]
    · omega
    · omega
    · omega
    · omega
    · have : g_1 = g_2 ∧ a_1 = a_2 := by omega
      simp [this]
  have hD_le : D.card ≤ (faces n 3 3).card :=
    card_le_card_of_injOn mapTriple hD_mem hD_inj
  -- Now evaluate the exact integer lower bound on 2 * D.card
  have hsum_Icc_sub : ∀ (A B M : ℕ), (∀ g ∈ Icc 1 M, B * g ≤ A) →
      (2 * ∑ g ∈ Icc 1 M, (A - B * g) : ℤ) = 2 * (M : ℤ) * A - B * M * (M + 1) := by
    intro A B M hle
    have hnat : ∑ g ∈ Icc 1 M, (A - B * g) + B * ∑ g ∈ Icc 1 M, g = M * A := by
      rw [mul_sum, ← sum_add_distrib]
      calc
        ∑ g ∈ Icc 1 M, ((A - B * g) + B * g) = ∑ g ∈ Icc 1 M, A := by
          refine sum_congr rfl fun g hg => Nat.sub_add_cancel (hle g hg)
        _ = M * A := by simp [sum_const]
    have h1 : (2 * ∑ g ∈ Icc 1 M, (A - B * g) : ℤ) + (B : ℤ) * (2 * ∑ g ∈ Icc 1 M, (g : ℤ)) =
        2 * (M : ℤ) * A := by
      have h0 := congrArg (fun x : ℕ => (2 * x : ℤ)) hnat
      push_cast at h0 ⊢
      linarith
    have h2 : 2 * ∑ g ∈ Icc 1 M, (g : ℤ) = (M : ℤ) * (M + 1) := by
      have h0 := congrArg (fun x : ℕ => (x : ℤ)) (sum_Icc_one_mul_two M)
      push_cast at h0
      linarith
    rw [h2] at h1
    linarith
  have hsplit_sum : ∀ f : ℕ → ℕ,
      ∑ g ∈ Icc 1 g2, f g = (∑ g ∈ Icc 1 g1, f g) + ∑ g ∈ Icc (g1 + 1) g2, f g := by
    intro f
    have hIcc : Icc 1 g2 = Icc 1 g1 ∪ Icc (g1 + 1) g2 := by
      ext g; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 1 g1) (Icc (g1 + 1) g2) := by
      rw [Finset.disjoint_left]; intro g h1 h2; simp only [mem_Icc] at h1 h2; omega
    rw [hIcc, sum_union hdisj]
  have hsum1 : (2 * ∑ g ∈ Icc 1 g1, (n - 2 * g) : ℤ) = 2 * g1 * n - 2 * g1 * (g1 + 1) :=
    hsum_Icc_sub n 2 g1 (fun g hg => by simp only [mem_Icc] at hg; omega)
  have hsum2 : (2 * ∑ g ∈ Icc 1 g2, (n - 3 * g) : ℤ) = 2 * g2 * n - 3 * g2 * (g2 + 1) :=
    hsum_Icc_sub n 3 g2 (fun g hg => by simp only [mem_Icc] at hg; omega)
  have hsum3 : (2 * ∑ g ∈ Icc 1 g1, (n - 3 * g) : ℤ) = 2 * g1 * n - 3 * g1 * (g1 + 1) :=
    hsum_Icc_sub n 3 g1 (fun g hg => by simp only [mem_Icc] at hg; omega)
  have hD_int : (2 * D.card : ℤ) =
      (8 * (g2 : ℤ) - 2 * g1) * n - 12 * g2 * (g2 + 1) + 4 * g1 * (g1 + 1) := by
    have h0 : (D.card : ℤ) = (∑ g ∈ Icc 1 g1, (n - 2 * g) : ℕ) +
        4 * (∑ g ∈ Icc 1 g2, (n - 3 * g) : ℕ) - 2 * (∑ g ∈ Icc 1 g1, (n - 3 * g) : ℕ) := by
      have hs := hsplit_sum (fun g => n - 3 * g)
      omega
    linarith
  have hfinal : (n : ℤ) * ((n : ℤ) - 1) ≤ 2 * D.card := by
    rw [hD_int]
    exact k3_arith_ineq n g1 g2 hn (by omega) (by omega) (by omega) (by omega)
  have h2_int : ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    have : 1 ≤ n := by omega
    rw [Nat.cast_mul, Nat.cast_sub this, Nat.cast_one]
  have hfinal_nat : n * (n - 1) ≤ 2 * D.card := by
    rw [← h2_int] at hfinal
    exact_mod_cast hfinal
  omega

lemma odd_k3_fail {n : ℕ} (hn : 40 ≤ n) : ¬ HasWeakLefschetz n 3 := by
  intro hW
  have h2 := hW 2
  rcases k3_ker_exists (n := n) (by omega) with ⟨z, hz0, hz⟩
  have hcard := k3_card_le hn
  rw [← Fintype.card_coe (faces n 3 2), ← Fintype.card_coe (faces n 3 3)] at hcard
  have hlt := rank_lt_min_of_exists_mulVec_zero (multiplicationMatrix n 3 2) hcard z hz0 hz
  rw [Fintype.card_coe, Fintype.card_coe] at hlt
  rw [h2] at hlt
  exact absurd rfl (ne_of_lt hlt)


end OddK3

namespace Prop7

open Finset Matrix
open OMA.S_arxiv_2603_29978

lemma isProgressionFace_mono {n k : ℕ} {S T : Finset (Fin n)} (hST : S ⊆ T)
    (hT : IsProgressionFace k T) : IsProgressionFace k S := by
  rcases hT with ⟨a, d, hd, hlt, hmem⟩
  exact ⟨a, d, hd, hlt, fun v hv => hmem v (hST hv)⟩

lemma mem_faces_iff {n k q : ℕ} {F : Finset (Fin n)} :
    F ∈ faces n k q ↔ F.card = q ∧ IsProgressionFace k F := by
  classical
  simp [faces, mem_filter, mem_powersetCard]

lemma transpose_mulVec_multiplicationMatrix_apply {n k q : ℕ}
    (v : ↥(faces n k (q + 1)) → ℚ) (A : ↥(faces n k q)) :
    (multiplicationMatrix n k q)ᵀ.mulVec v A =
      ∑ B : ↥(faces n k (q + 1)), if A.val ⊆ B.val then v B else 0 := by
  simp [multiplicationMatrix, Matrix.mulVec, dotProduct]

/-! ### Part 3.2A: Proposition 7 (4-facet kernel vector) -/

def setA (m n : ℕ) : Finset (Fin n) := Finset.univ.filter fun x : Fin n => x.val < 2 * m ∧ Even x.val
def setB (m n : ℕ) : Finset (Fin n) := Finset.univ.filter fun x : Fin n => x.val < 2 * m ∧ Odd x.val
def setC (m n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n => 2 * m ≤ x.val ∧ x.val < 4 * m ∧ Even x.val
def setD (m n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n => 2 * m ≤ x.val ∧ x.val < 4 * m ∧ Odd x.val

def fac1 (m n : ℕ) : Finset (Fin n) := Finset.univ.filter fun x : Fin n => x.val < 2 * m
def fac2 (m n : ℕ) : Finset (Fin n) := Finset.univ.filter fun x : Fin n => 2 * m ≤ x.val ∧ x.val < 4 * m
def facOdd (m n : ℕ) : Finset (Fin n) := Finset.univ.filter fun x : Fin n => x.val < 4 * m ∧ Even x.val
def facEven (m n : ℕ) : Finset (Fin n) := Finset.univ.filter fun x : Fin n => x.val < 4 * m ∧ Odd x.val

lemma card_filter_lt_even (k n : ℕ) (hk : 2 * k ≤ n) :
    (Finset.univ.filter fun x : Fin n => x.val < 2 * k ∧ Even x.val).card = k := by
  have himg : Finset.univ.filter (fun x : Fin n => x.val < 2 * k ∧ Even x.val) =
      (Finset.range k).attach.image (fun i => ⟨2 * i.1, by have := mem_range.mp i.2; omega⟩) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists, mem_range]
    constructor
    · rintro ⟨hx, ⟨t, ht⟩⟩
      refine ⟨t, by omega, Fin.ext ?_⟩
      change 2 * t = x.val
      omega
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by change 2 * t < 2 * k; omega, ⟨t, by dsimp; ring⟩⟩
  rw [himg, card_image_of_injOn]
  · rw [card_attach, card_range]
  · intro i _ j _ hij
    exact Subtype.ext (by have := congrArg Fin.val hij; dsimp at this; omega)

lemma card_filter_lt_odd (k n : ℕ) (hk : 2 * k ≤ n) :
    (Finset.univ.filter fun x : Fin n => x.val < 2 * k ∧ Odd x.val).card = k := by
  have himg : Finset.univ.filter (fun x : Fin n => x.val < 2 * k ∧ Odd x.val) =
      (Finset.range k).attach.image (fun i => ⟨2 * i.1 + 1, by have := mem_range.mp i.2; omega⟩) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists, mem_range]
    constructor
    · rintro ⟨hx, ⟨t, ht⟩⟩
      refine ⟨t, by omega, Fin.ext ?_⟩
      change 2 * t + 1 = x.val
      omega
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by change 2 * t + 1 < 2 * k; omega, ⟨t, by dsimp⟩⟩
  rw [himg, card_image_of_injOn]
  · rw [card_attach, card_range]
  · intro i _ j _ hij
    exact Subtype.ext (by have := congrArg Fin.val hij; dsimp at this; omega)

lemma setA_card {m n : ℕ} (hn : 4 * m ≤ n) : (setA m n).card = m :=
  card_filter_lt_even m n (by omega)

lemma setB_card {m n : ℕ} (hn : 4 * m ≤ n) : (setB m n).card = m :=
  card_filter_lt_odd m n (by omega)

lemma setC_card {m n : ℕ} (hn : 4 * m ≤ n) : (setC m n).card = m := by
  have hdisj : Disjoint (setA m n) (setC m n) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp [setA, setC] at h1 h2; omega
  have hun : setA m n ∪ setC m n = facOdd m n := by
    ext x
    simp only [mem_union, setA, setC, facOdd, mem_filter, mem_univ, true_and]
    by_cases hx : x.val < 2 * m
    · have hx4 : x.val < 4 * m := by omega
      simp only [hx, hx4, true_and, and_true]
      exact ⟨fun h => h.elim id (fun ⟨_, h'⟩ => h'), Or.inl⟩
    · simp only [hx, false_and, false_or, not_lt.mp hx, true_and]
  have h1 := card_filter_lt_even (2 * m) n (by omega)
  have h2 := setA_card hn
  have h3 := card_union_of_disjoint hdisj
  rw [hun] at h3
  have h1' : (facOdd m n).card = 2 * m := by
    convert h1 using 2
    ext x; simp [facOdd]; omega
  rw [h1', h2] at h3
  omega

lemma setD_card {m n : ℕ} (hn : 4 * m ≤ n) : (setD m n).card = m := by
  have hdisj : Disjoint (setB m n) (setD m n) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp [setB, setD] at h1 h2; omega
  have hun : setB m n ∪ setD m n = facEven m n := by
    ext x
    simp only [mem_union, setB, setD, facEven, mem_filter, mem_univ, true_and]
    by_cases hx : x.val < 2 * m
    · have hx4 : x.val < 4 * m := by omega
      simp only [hx, hx4, true_and, and_true]
      exact ⟨fun h => h.elim id (fun ⟨_, h'⟩ => h'), Or.inl⟩
    · simp only [hx, false_and, false_or, not_lt.mp hx, true_and]
  have h1 := card_filter_lt_odd (2 * m) n (by omega)
  have h2 := setB_card hn
  have h3 := card_union_of_disjoint hdisj
  rw [hun] at h3
  have h1' : (facEven m n).card = 2 * m := by
    convert h1 using 2
    ext x; simp [facEven]; omega
  rw [h1', h2] at h3
  omega

lemma fac_prog {m n : ℕ} (hm : 2 ≤ m) (hn : 4 * m ≤ n) :
    IsProgressionFace (2 * m - 1) (fac1 m n) ∧
    IsProgressionFace (2 * m - 1) (fac2 m n) ∧
    IsProgressionFace (2 * m - 1) (facOdd m n) ∧
    IsProgressionFace (2 * m - 1) (facEven m n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨0, 1, by omega, by omega, fun v hv => ?_⟩
    simp only [fac1, mem_filter, mem_univ, true_and] at hv
    exact ⟨⟨v.val, by omega⟩, by simp⟩
  · refine ⟨2 * m, 1, by omega, by omega, fun v hv => ?_⟩
    simp only [fac2, mem_filter, mem_univ, true_and] at hv
    exact ⟨⟨v.val - 2 * m, by omega⟩, by dsimp; omega⟩
  · refine ⟨0, 2, by omega, by omega, fun v hv => ?_⟩
    simp only [facOdd, mem_filter, mem_univ, true_and] at hv
    rcases hv.2 with ⟨t, ht⟩
    exact ⟨⟨t, by omega⟩, by dsimp; omega⟩
  · refine ⟨1, 2, by omega, by omega, fun v hv => ?_⟩
    simp only [facEven, mem_filter, mem_univ, true_and] at hv
    rcases hv.2 with ⟨t, ht⟩
    exact ⟨⟨t, by omega⟩, by dsimp; omega⟩

noncomputable def prop7W (m a : ℕ) : ℚ :=
  (-1 : ℚ) ^ a / ((m - 1).choose (a - 1) : ℚ)

lemma prop7W_rel {m j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m - 1) :
    ((m - j : ℕ) : ℚ) * prop7W m (j + 1) + (j : ℚ) * prop7W m j = 0 := by
  have hc1 : 0 < (m - 1).choose j := Nat.choose_pos (by omega)
  have hc0 : 0 < (m - 1).choose (j - 1) := Nat.choose_pos (by omega)
  have hmul : j * (m - 1).choose j = (m - j) * (m - 1).choose (j - 1) := by
    have h := Nat.choose_succ_right_eq (m - 1) (j - 1)
    have h1 : j - 1 + 1 = j := by omega
    have h2 : m - 1 - (j - 1) = m - j := by omega
    rw [h1, h2] at h
    nlinarith
  have hmulQ : (j : ℚ) * ((m - 1).choose j : ℚ) = ((m - j : ℕ) : ℚ) * ((m - 1).choose (j - 1) : ℚ) := by
    exact_mod_cast hmul
  simp only [prop7W, Nat.add_sub_cancel]
  have hne1 : ((m - 1).choose j : ℚ) ≠ 0 := by exact_mod_cast hc1.ne'
  have hne0 : ((m - 1).choose (j - 1) : ℚ) ≠ 0 := by exact_mod_cast hc0.ne'
  field_simp [hne1, hne0]
  rw [pow_succ]
  linear_combination ((-1 : ℚ) ^ j) * hmulQ

lemma sum_facet_extensions {n m : ℕ} (hm : 2 ≤ m)
    (X Y : Finset (Fin n)) (hXY : Disjoint X Y) (hXc : X.card = m) (hYc : Y.card = m)
    (hprog : IsProgressionFace (2 * m - 1) (X ∪ Y))
    (S : Finset (Fin n)) (hScard : S.card = m) (hSsub : S ⊆ X ∪ Y) (hSX : S ≠ X) (hSY : S ≠ Y)
    (sgn : ℚ) :
    ∑ T ∈ (faces n (2 * m - 1) (m + 1)).filter (fun T => S ⊆ T ∧ T ⊆ X ∪ Y),
      sgn * prop7W m (T ∩ X).card = 0 := by
  have hflt : (faces n (2 * m - 1) (m + 1)).filter (fun T => S ⊆ T ∧ T ⊆ X ∪ Y) =
      (X \ S).image (fun x => insert x S) ∪ (Y \ S).image (fun y => insert y S) := by
    ext T
    simp only [mem_filter, mem_faces_iff, mem_union, mem_image, mem_sdiff]
    constructor
    · rintro ⟨⟨hTc, -⟩, hST, hTXY⟩
      have hdiff : (T \ S).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset hST, hTc, hScard]; omega
      rcases hdiff with ⟨z, hz⟩
      rw [mem_sdiff] at hz
      have hTeq : insert z S = T := by
        apply Finset.eq_of_subset_of_card_le
        · exact insert_subset hz.1 hST
        · rw [card_insert_of_notMem hz.2, hScard, hTc]
      rcases mem_union.mp (hTXY hz.1) with hzX | hzY
      · left; exact ⟨z, ⟨hzX, hz.2⟩, hTeq⟩
      · right; exact ⟨z, ⟨hzY, hz.2⟩, hTeq⟩
    · rintro (⟨x, ⟨hxX, hxS⟩, rfl⟩ | ⟨y, ⟨hyY, hyS⟩, rfl⟩)
      · have hsub : insert x S ⊆ X ∪ Y := insert_subset (mem_union_left Y hxX) hSsub
        exact ⟨⟨by rw [card_insert_of_notMem hxS, hScard],
          isProgressionFace_mono hsub hprog⟩, subset_insert x S, hsub⟩
      · have hsub : insert y S ⊆ X ∪ Y := insert_subset (mem_union_right X hyY) hSsub
        exact ⟨⟨by rw [card_insert_of_notMem hyS, hScard],
          isProgressionFace_mono hsub hprog⟩, subset_insert y S, hsub⟩
  have hdisj_im : Disjoint ((X \ S).image (fun x => insert x S)) ((Y \ S).image (fun y => insert y S)) := by
    rw [Finset.disjoint_left]
    rintro T hx hy
    rw [mem_image] at hx hy
    rcases hx with ⟨x, hx, rfl⟩
    rcases hy with ⟨y, hy, heq⟩
    rw [mem_sdiff] at hx hy
    have hxmem : x ∈ insert y S := heq ▸ mem_insert_self x S
    rcases mem_insert.mp hxmem with rfl | hxS
    · exact (Finset.disjoint_left.mp hXY hx.1) hy.1
    · exact hx.2 hxS
  rw [hflt, sum_union hdisj_im]
  have hinjX : Set.InjOn (fun x => insert x S) ↑(X \ S) := by
    intro x₁ hx₁ x₂ hx₂ heq
    rw [mem_coe, mem_sdiff] at hx₁ hx₂
    dsimp only at heq
    have h1 : x₁ ∈ insert x₂ S := by rw [← heq]; exact mem_insert_self _ _
    rcases mem_insert.mp h1 with rfl | h1S
    · rfl
    · exact absurd h1S hx₁.2
  have hinjY : Set.InjOn (fun y => insert y S) ↑(Y \ S) := by
    intro y₁ hy₁ y₂ hy₂ heq
    rw [mem_coe, mem_sdiff] at hy₁ hy₂
    dsimp only at heq
    have h1 : y₁ ∈ insert y₂ S := by rw [← heq]; exact mem_insert_self _ _
    rcases mem_insert.mp h1 with rfl | h1S
    · rfl
    · exact absurd h1S hy₁.2
  rw [sum_image hinjX, sum_image hinjY]
  set j := (S ∩ X).card
  have hj_le : j ≤ m := by
    have := card_le_card (inter_subset_left : S ∩ X ⊆ S)
    omega
  have hj_ge1 : 1 ≤ j := by
    by_contra hj0
    have hjz : S ∩ X = ∅ := card_eq_zero.mp (by omega)
    have hSY_sub : S ⊆ Y := by
      intro z hz
      rcases mem_union.mp (hSsub hz) with hzX | hzY
      · exact absurd (mem_inter.mpr ⟨hz, hzX⟩) (by rw [hjz]; simp)
      · exact hzY
    exact hSY (Finset.eq_of_subset_of_card_le hSY_sub (by rw [hYc, hScard]))
  have hj_lt : j ≤ m - 1 := by
    by_contra hjm
    have hjeq : j = m := by omega
    have hSX_sub : S ⊆ X := by
      have h1 : S ∩ X = S := Finset.eq_of_subset_of_card_le inter_subset_left (by omega)
      intro z hz; rw [← h1] at hz; exact (mem_inter.mp hz).2
    exact hSX (Finset.eq_of_subset_of_card_le hSX_sub (by rw [hXc, hScard]))
  have hXdiff : (X \ S).card = m - j := by
    rw [card_sdiff, hXc]
  have hYdiff : (Y \ S).card = j := by
    have hS_split : (S ∩ X).card + (S ∩ Y).card = S.card := by
      have hun : S ∩ X ∪ S ∩ Y = S := by
        ext z; simp only [mem_union, mem_inter]
        exact ⟨fun h => h.elim And.left And.left, fun hz => by
          rcases mem_union.mp (hSsub hz) with hzX | hzY
          · exact Or.inl ⟨hz, hzX⟩
          · exact Or.inr ⟨hz, hzY⟩⟩
      have hd : Disjoint (S ∩ X) (S ∩ Y) :=
        Finset.disjoint_left.mpr fun z h1 h2 =>
          (Finset.disjoint_left.mp hXY (mem_inter.mp h1).2) (mem_inter.mp h2).2
      rw [← card_union_of_disjoint hd, hun]
    rw [card_sdiff, hYc]
    omega
  have hsumX : (∑ x ∈ X \ S, sgn * prop7W m (insert x S ∩ X).card) =
      ((m - j : ℕ) : ℚ) * (sgn * prop7W m (j + 1)) := by
    have hconst : ∀ x ∈ X \ S, sgn * prop7W m (insert x S ∩ X).card = sgn * prop7W m (j + 1) := by
      intro x hx
      rw [mem_sdiff] at hx
      have hinter : insert x S ∩ X = insert x (S ∩ X) := by
        ext z; simp only [mem_inter, mem_insert]
        constructor
        · rintro ⟨rfl | hzS, hzX⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hzS, hzX⟩
        · rintro (rfl | ⟨hzS, hzX⟩)
          · exact ⟨Or.inl rfl, hx.1⟩
          · exact ⟨Or.inr hzS, hzX⟩
      have hx_ni : x ∉ S ∩ X := fun h => hx.2 (mem_inter.mp h).1
      rw [hinter, card_insert_of_notMem hx_ni]
    rw [sum_congr rfl hconst, sum_const, hXdiff, nsmul_eq_mul]
  have hsumY : (∑ y ∈ Y \ S, sgn * prop7W m (insert y S ∩ X).card) =
      (j : ℚ) * (sgn * prop7W m j) := by
    have hconst : ∀ y ∈ Y \ S, sgn * prop7W m (insert y S ∩ X).card = sgn * prop7W m j := by
      intro y hy
      rw [mem_sdiff] at hy
      have hyX : y ∉ X := fun h => (Finset.disjoint_left.mp hXY h) hy.1
      have hinter : insert y S ∩ X = S ∩ X := by
        ext z; simp only [mem_inter, mem_insert]
        constructor
        · rintro ⟨rfl | hzS, hzX⟩
          · exact absurd hzX hyX
          · exact ⟨hzS, hzX⟩
        · rintro ⟨hzS, hzX⟩
          exact ⟨Or.inr hzS, hzX⟩
      rw [hinter]
    rw [sum_congr rfl hconst, sum_const, hYdiff, nsmul_eq_mul]
  rw [hsumX, hsumY]
  have hrel := prop7W_rel hj_ge1 hj_lt
  linear_combination sgn * hrel

lemma sum_facet_extensions_eq_X {n m : ℕ} (hm : 2 ≤ m)
    (X Y : Finset (Fin n)) (hXY : Disjoint X Y) (hXc : X.card = m) (hYc : Y.card = m)
    (hprog : IsProgressionFace (2 * m - 1) (X ∪ Y)) (sgn : ℚ) :
    ∑ T ∈ (faces n (2 * m - 1) (m + 1)).filter (fun T => X ⊆ T ∧ T ⊆ X ∪ Y),
      sgn * prop7W m (T ∩ X).card = (m : ℚ) * (sgn * prop7W m m) := by
  have hflt : (faces n (2 * m - 1) (m + 1)).filter (fun T => X ⊆ T ∧ T ⊆ X ∪ Y) =
      Y.image (fun y => insert y X) := by
    ext T
    simp only [mem_filter, mem_faces_iff, mem_image]
    constructor
    · rintro ⟨⟨hTc, -⟩, hXT, hTXY⟩
      have hdiff : (T \ X).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset hXT, hTc, hXc]; omega
      rcases hdiff with ⟨y, hy⟩
      rw [mem_sdiff] at hy
      have hyY : y ∈ Y := (mem_union.mp (hTXY hy.1)).resolve_left hy.2
      refine ⟨y, hyY, ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · exact insert_subset hy.1 hXT
      · rw [card_insert_of_notMem hy.2, hXc, hTc]
    · rintro ⟨y, hyY, rfl⟩
      have hyX : y ∉ X := fun h => (Finset.disjoint_left.mp hXY h) hyY
      have hsub : insert y X ⊆ X ∪ Y := insert_subset (mem_union_right X hyY) subset_union_left
      exact ⟨⟨by rw [card_insert_of_notMem hyX, hXc], isProgressionFace_mono hsub hprog⟩,
        subset_insert y X, hsub⟩
  have hinj : Set.InjOn (fun y => insert y X) (Y : Set (Fin n)) := by
    intro y₁ hy₁ y₂ hy₂ heq
    dsimp only at heq
    have hy₁X : y₁ ∉ X := fun h => (Finset.disjoint_left.mp hXY h) hy₁
    have h1 : y₁ ∈ insert y₂ X := by rw [← heq]; exact mem_insert_self _ _
    exact (mem_insert.mp h1).resolve_right hy₁X
  rw [hflt, sum_image hinj]
  have hconst : ∀ y ∈ Y, sgn * prop7W m (insert y X ∩ X).card = sgn * prop7W m m := by
    intro y hy
    have hyX : y ∉ X := fun h => (Finset.disjoint_left.mp hXY h) hy
    have hinter : insert y X ∩ X = X := by
      ext z; simp only [mem_inter, mem_insert]
      exact ⟨fun ⟨hz, hzX⟩ => hzX, fun hzX => ⟨Or.inr hzX, hzX⟩⟩
    rw [hinter, hXc]
  rw [sum_congr rfl hconst, sum_const, hYc, nsmul_eq_mul]

lemma sum_facet_extensions_eq_Y {n m : ℕ} (hm : 2 ≤ m)
    (X Y : Finset (Fin n)) (hXY : Disjoint X Y) (hXc : X.card = m) (hYc : Y.card = m)
    (hprog : IsProgressionFace (2 * m - 1) (X ∪ Y)) (sgn : ℚ) :
    ∑ T ∈ (faces n (2 * m - 1) (m + 1)).filter (fun T => Y ⊆ T ∧ T ⊆ X ∪ Y),
      sgn * prop7W m (T ∩ X).card = (m : ℚ) * (sgn * prop7W m 1) := by
  have hflt : (faces n (2 * m - 1) (m + 1)).filter (fun T => Y ⊆ T ∧ T ⊆ X ∪ Y) =
      X.image (fun x => insert x Y) := by
    ext T
    simp only [mem_filter, mem_faces_iff, mem_image]
    constructor
    · rintro ⟨⟨hTc, -⟩, hYT, hTXY⟩
      have hdiff : (T \ Y).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset hYT, hTc, hYc]; omega
      rcases hdiff with ⟨x, hx⟩
      rw [mem_sdiff] at hx
      have hxX : x ∈ X := (mem_union.mp (hTXY hx.1)).resolve_right hx.2
      refine ⟨x, hxX, ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · exact insert_subset hx.1 hYT
      · rw [card_insert_of_notMem hx.2, hYc, hTc]
    · rintro ⟨x, hxX, rfl⟩
      have hxY : x ∉ Y := Finset.disjoint_left.mp hXY hxX
      have hsub : insert x Y ⊆ X ∪ Y := insert_subset (mem_union_left Y hxX) subset_union_right
      exact ⟨⟨by rw [card_insert_of_notMem hxY, hYc], isProgressionFace_mono hsub hprog⟩,
        subset_insert x Y, hsub⟩
  have hinj : Set.InjOn (fun x => insert x Y) (X : Set (Fin n)) := by
    intro x₁ hx₁ x₂ hx₂ heq
    dsimp only at heq
    have hx₁Y : x₁ ∉ Y := Finset.disjoint_left.mp hXY hx₁
    have h1 : x₁ ∈ insert x₂ Y := by rw [← heq]; exact mem_insert_self _ _
    exact (mem_insert.mp h1).resolve_right hx₁Y
  rw [hflt, sum_image hinj]
  have hconst : ∀ x ∈ X, sgn * prop7W m (insert x Y ∩ X).card = sgn * prop7W m 1 := by
    intro x hx
    have hinter : insert x Y ∩ X = {x} := by
      ext z; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | hzY, hzX⟩
        · rfl
        · exact absurd hzY (Finset.disjoint_left.mp hXY hzX)
      · rintro rfl
        exact ⟨Or.inl rfl, hx⟩
    rw [hinter, card_singleton]
  rw [sum_congr rfl hconst, sum_const, hXc, nsmul_eq_mul]

lemma prop7_ker_exists {m n : ℕ} (hm : 3 ≤ m) (hn : 4 * m ≤ n) :
    ∃ v : ↥(faces n (2 * m - 1) (m + 1)) → ℚ, v ≠ 0 ∧
      (multiplicationMatrix n (2 * m - 1) m)ᵀ.mulVec v = 0 := by
  classical
  have hm2 : 2 ≤ m := by omega
  obtain ⟨hp1, hp2, hpOdd, hpEven⟩ := fac_prog hm2 hn
  have hAc := setA_card hn
  have hBc := setB_card hn
  have hCc := setC_card hn
  have hDc := setD_card hn
  have hAB_disj : Disjoint (setA m n) (setB m n) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [setA, setB, mem_filter, mem_univ, true_and] at h1 h2
    exact (Nat.not_odd_iff_even.mpr h1.2) h2.2
  have hDC_disj : Disjoint (setD m n) (setC m n) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [setD, setC, mem_filter, mem_univ, true_and] at h1 h2
    exact (Nat.not_odd_iff_even.mpr h2.2.2) h1.2.2
  have hAC_disj : Disjoint (setA m n) (setC m n) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [setA, setC, mem_filter, mem_univ, true_and] at h1 h2; omega
  have hDB_disj : Disjoint (setD m n) (setB m n) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [setD, setB, mem_filter, mem_univ, true_and] at h1 h2; omega
  have hfac1 : fac1 m n = setA m n ∪ setB m n := by
    ext x; simp only [fac1, setA, setB, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · intro hx; exact (Nat.even_or_odd x.val).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hfac2 : fac2 m n = setD m n ∪ setC m n := by
    ext x; simp only [fac2, setD, setC, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact (Nat.even_or_odd x.val).symm.imp (fun h => ⟨h1, h2, h⟩) (fun h => ⟨h1, h2, h⟩)
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
  have hfacOdd : facOdd m n = setA m n ∪ setC m n := by
    ext x; simp only [facOdd, setA, setC, mem_union, mem_filter, mem_univ, true_and]
    by_cases hx : x.val < 2 * m
    · have hx4 : x.val < 4 * m := by omega
      simp only [hx, hx4, true_and]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨h1, _⟩)
        · exact h
        · omega
    · simp only [hx, false_and, false_or, not_lt.mp hx, true_and]
  have hfacEven : facEven m n = setD m n ∪ setB m n := by
    ext x; simp only [facEven, setD, setB, mem_union, mem_filter, mem_univ, true_and]
    by_cases hx : x.val < 2 * m
    · have hx4 : x.val < 4 * m := by omega
      simp only [hx, hx4, true_and]
      constructor
      · intro h; exact Or.inr h
      · rintro (⟨h1, _⟩ | h)
        · omega
        · exact h
    · simp only [hx, false_and, or_false, not_lt.mp hx, true_and]
  have hp1' : IsProgressionFace (2 * m - 1) (setA m n ∪ setB m n) := hfac1 ▸ hp1
  have hp2' : IsProgressionFace (2 * m - 1) (setD m n ∪ setC m n) := hfac2 ▸ hp2
  have hpOdd' : IsProgressionFace (2 * m - 1) (setA m n ∪ setC m n) := hfacOdd ▸ hpOdd
  have hpEven' : IsProgressionFace (2 * m - 1) (setD m n ∪ setB m n) := hfacEven ▸ hpEven
  let vext : Finset (Fin n) → ℚ := fun T =>
    (if T ⊆ fac1 m n then prop7W m (T ∩ setA m n).card else 0) +
    (if T ⊆ fac2 m n then prop7W m (T ∩ setD m n).card else 0) +
    (if T ⊆ facOdd m n then (-1 : ℚ) * prop7W m (T ∩ setA m n).card else 0) +
    (if T ⊆ facEven m n then (-1 : ℚ) * prop7W m (T ∩ setD m n).card else 0)
  let v : ↥(faces n (2 * m - 1) (m + 1)) → ℚ := fun T => vext T.val
  refine ⟨v, ?_, ?_⟩
  · intro hv0
    let p1 : Fin n := ⟨1, by omega⟩
    have hp1_B : p1 ∈ setB m n := by
      simp only [setB, mem_filter, mem_univ, true_and]
      exact ⟨by change 1 < 2 * m; omega, ⟨0, rfl⟩⟩
    have hp1_nA : p1 ∉ setA m n := fun h => (Finset.disjoint_left.mp hAB_disj h) hp1_B
    let T₀ := insert p1 (setA m n)
    have hT₀_sub1 : T₀ ⊆ fac1 m n := by
      rw [hfac1]; exact insert_subset (mem_union_right _ hp1_B) subset_union_left
    have hT₀_face : T₀ ∈ faces n (2 * m - 1) (m + 1) := by
      rw [mem_faces_iff]
      exact ⟨by rw [card_insert_of_notMem hp1_nA, hAc], isProgressionFace_mono hT₀_sub1 hp1⟩
    have hval := congrFun hv0 ⟨T₀, hT₀_face⟩
    have hn2 : ¬ T₀ ⊆ fac2 m n := by
      intro h
      have hp0_A : (⟨0, by omega⟩ : Fin n) ∈ setA m n := by
        simp only [setA, mem_filter, mem_univ, true_and]
        exact ⟨by change 0 < 2 * m; omega, ⟨0, rfl⟩⟩
      have h02 := h (mem_insert_of_mem hp0_A)
      simp only [fac2, mem_filter, mem_univ, true_and] at h02
      change 2 * m ≤ 0 ∧ _ at h02
      omega
    have hnOdd : ¬ T₀ ⊆ facOdd m n := by
      intro h
      have h1O := h (mem_insert_self p1 (setA m n))
      simp only [facOdd, mem_filter, mem_univ, true_and] at h1O
      have : Odd (1 : ℕ) := ⟨0, rfl⟩
      exact (Nat.not_odd_iff_even.mpr h1O.2) this
    have hnEven : ¬ T₀ ⊆ facEven m n := by
      intro h
      have hp0_A : (⟨0, by omega⟩ : Fin n) ∈ setA m n := by
        simp only [setA, mem_filter, mem_univ, true_and]
        exact ⟨by change 0 < 2 * m; omega, ⟨0, rfl⟩⟩
      have h0E := h (mem_insert_of_mem hp0_A)
      simp only [facEven, mem_filter, mem_univ, true_and] at h0E
      have : Even (0 : ℕ) := ⟨0, rfl⟩
      exact (Nat.not_odd_iff_even.mpr this) h0E.2
    have hinter : T₀ ∩ setA m n = setA m n := by
      ext x; simp only [T₀, mem_inter, mem_insert]
      exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨Or.inr hx, hx⟩⟩
    simp only [v, vext, Pi.zero_apply, if_pos hT₀_sub1, if_neg hn2, if_neg hnOdd, if_neg hnEven,
      add_zero, hinter, hAc] at hval
    have hw_ne : prop7W m m ≠ 0 := by
      simp only [prop7W, Nat.choose_self, Nat.cast_one, div_one]
      exact pow_ne_zero m (by norm_num)
    exact hw_ne hval
  · ext S
    rw [transpose_mulVec_multiplicationMatrix_apply]
    simp only [Pi.zero_apply]
    have hcoe : (∑ T : ↥(faces n (2 * m - 1) (m + 1)), if S.val ⊆ T.val then v T else 0) =
        ∑ T ∈ faces n (2 * m - 1) (m + 1), if S.val ⊆ T then vext T else 0 := by
      have h1 : (∑ T : ↥(faces n (2 * m - 1) (m + 1)), if S.val ⊆ T.val then v T else 0) =
          ∑ T : ↥(faces n (2 * m - 1) (m + 1)), if S.val ⊆ T.val then vext T.val else 0 :=
        rfl
      rw [h1, Finset.sum_coe_sort (faces n (2 * m - 1) (m + 1)) (fun T => if S.val ⊆ T then vext T else 0)]
    rw [hcoe, ← sum_filter]
    have hsplit_sum :
        (∑ T ∈ (faces n (2 * m - 1) (m + 1)).filter (fun T => S.val ⊆ T), vext T) =
        (∑ T ∈ (faces n (2 * m - 1) (m + 1)).filter (fun T => S.val ⊆ T ∧ T ⊆ setA m n ∪ setB m n),
          (1 : ℚ) * prop7W m (T ∩ setA m n).card) +
        (∑ T ∈ (faces n (2 * m - 1) (m + 1)).filter (fun T => S.val ⊆ T ∧ T ⊆ setD m n ∪ setC m n),
          (1 : ℚ) * prop7W m (T ∩ setD m n).card) +
        (∑ T ∈ (faces n (2 * m - 1) (m + 1)).filter (fun T => S.val ⊆ T ∧ T ⊆ setA m n ∪ setC m n),
          (-1 : ℚ) * prop7W m (T ∩ setA m n).card) +
        (∑ T ∈ (faces n (2 * m - 1) (m + 1)).filter (fun T => S.val ⊆ T ∧ T ⊆ setD m n ∪ setB m n),
          (-1 : ℚ) * prop7W m (T ∩ setD m n).card) := by
      simp only [vext, sum_add_distrib]
      congr 1; congr 1; congr 1
      · rw [← sum_filter, filter_filter]; refine sum_congr ?_ fun T _ => by simp
        ext T; simp only [mem_filter, hfac1]
      · rw [← sum_filter, filter_filter]; refine sum_congr ?_ fun T _ => by simp
        ext T; simp only [mem_filter, hfac2]
      · rw [← sum_filter, filter_filter]; refine sum_congr ?_ fun T _ => by simp
        ext T; simp only [mem_filter, hfacOdd]
      · rw [← sum_filter, filter_filter]; refine sum_congr ?_ fun T _ => by simp
        ext T; simp only [mem_filter, hfacEven]
    rw [hsplit_sum]
    have hScard : S.val.card = m := (mem_faces_iff.mp S.2).1
    have hzero_if_not_sub : ∀ (S₀ X Y : Finset (Fin n)) (sgn : ℚ), ¬ S₀ ⊆ X ∪ Y →
        ∑ T ∈ (faces n (2 * m - 1) (m + 1)).filter (fun T => S₀ ⊆ T ∧ T ⊆ X ∪ Y),
          sgn * prop7W m (T ∩ X).card = 0 := by
      intro S₀ X Y sgn hnsub
      have hemp : (faces n (2 * m - 1) (m + 1)).filter (fun T => S₀ ⊆ T ∧ T ⊆ X ∪ Y) = ∅ := by
        rw [filter_eq_empty_iff]; intro T _ ⟨hST, hTXY⟩; exact hnsub (hST.trans hTXY)
      rw [hemp, sum_empty]
    have hp0_A : (⟨0, by omega⟩ : Fin n) ∈ setA m n := by
      simp only [setA, mem_filter, mem_univ, true_and]; exact ⟨by change 0 < 2 * m; omega, ⟨0, rfl⟩⟩
    have hp1_B : (⟨1, by omega⟩ : Fin n) ∈ setB m n := by
      simp only [setB, mem_filter, mem_univ, true_and]; exact ⟨by change 1 < 2 * m; omega, ⟨0, rfl⟩⟩
    have hp2m_C : (⟨2 * m, by omega⟩ : Fin n) ∈ setC m n := by
      simp only [setC, mem_filter, mem_univ, true_and]; exact ⟨by omega, by omega, ⟨m, by ring⟩⟩
    have hp2m1_D : (⟨2 * m + 1, by omega⟩ : Fin n) ∈ setD m n := by
      simp only [setD, mem_filter, mem_univ, true_and]; exact ⟨by omega, by omega, ⟨m, by ring⟩⟩
    by_cases hSA : S.val = setA m n
    · rw [hSA]
      have h1 := sum_facet_extensions_eq_X hm2 (setA m n) (setB m n) hAB_disj hAc hBc hp1' 1
      have h3 := sum_facet_extensions_eq_X hm2 (setA m n) (setC m n) hAC_disj hAc hCc hpOdd' (-1)
      have hn2 : ¬ setA m n ⊆ setD m n ∪ setC m n := by
        intro h; have h0 := h hp0_A; simp only [setD, setC, mem_union, mem_filter, mem_univ, true_and] at h0
        change 2 * m ≤ 0 ∧ _ ∨ 2 * m ≤ 0 ∧ _ at h0; omega
      have hn4 : ¬ setA m n ⊆ setD m n ∪ setB m n := by
        intro h; have h0 := h hp0_A; simp only [setD, setB, mem_union, mem_filter, mem_univ, true_and] at h0
        rcases h0 with ⟨h2m, _⟩ | ⟨_, hodd⟩
        · change 2 * m ≤ 0 at h2m; omega
        · exact (Nat.not_odd_iff_even.mpr ⟨0, rfl⟩) hodd
      rw [h1, hzero_if_not_sub (setA m n) (setD m n) (setC m n) 1 hn2, h3,
        hzero_if_not_sub (setA m n) (setD m n) (setB m n) (-1) hn4]
      ring
    · by_cases hSB : S.val = setB m n
      · rw [hSB]
        have h1 := sum_facet_extensions_eq_Y hm2 (setA m n) (setB m n) hAB_disj hAc hBc hp1' 1
        have h4 := sum_facet_extensions_eq_Y hm2 (setD m n) (setB m n) hDB_disj hDc hBc hpEven' (-1)
        have hn2 : ¬ setB m n ⊆ setD m n ∪ setC m n := by
          intro h; have h0 := h hp1_B; simp only [setD, setC, mem_union, mem_filter, mem_univ, true_and] at h0
          change 2 * m ≤ 1 ∧ _ ∨ 2 * m ≤ 1 ∧ _ at h0; omega
        have hn3 : ¬ setB m n ⊆ setA m n ∪ setC m n := by
          intro h; have h0 := h hp1_B; simp only [setA, setC, mem_union, mem_filter, mem_univ, true_and] at h0
          have hev : Even (1 : ℕ) := by rcases h0 with ⟨_, hev⟩ | ⟨_, _, hev⟩ <;> exact hev
          exact (Nat.not_odd_iff_even.mpr hev) ⟨0, rfl⟩
        rw [h1, hzero_if_not_sub (setB m n) (setD m n) (setC m n) 1 hn2,
          hzero_if_not_sub (setB m n) (setA m n) (setC m n) (-1) hn3, h4]
        ring
      · by_cases hSC : S.val = setC m n
        · rw [hSC]
          have h2 := sum_facet_extensions_eq_Y hm2 (setD m n) (setC m n) hDC_disj hDc hCc hp2' 1
          have h3 := sum_facet_extensions_eq_Y hm2 (setA m n) (setC m n) hAC_disj hAc hCc hpOdd' (-1)
          have hn1 : ¬ setC m n ⊆ setA m n ∪ setB m n := by
            intro h; have h0 := h hp2m_C; simp only [setA, setB, mem_union, mem_filter, mem_univ, true_and] at h0
            change 2 * m < 2 * m ∧ _ ∨ 2 * m < 2 * m ∧ _ at h0; omega
          have hn4 : ¬ setC m n ⊆ setD m n ∪ setB m n := by
            intro h; have h0 := h hp2m_C; simp only [setD, setB, mem_union, mem_filter, mem_univ, true_and] at h0
            have hodd : Odd (2 * m) := by rcases h0 with ⟨_, _, hodd⟩ | ⟨_, hodd⟩ <;> exact hodd
            exact (Nat.not_odd_iff_even.mpr ⟨m, by ring⟩) hodd
          rw [hzero_if_not_sub (setC m n) (setA m n) (setB m n) 1 hn1, h2, h3,
            hzero_if_not_sub (setC m n) (setD m n) (setB m n) (-1) hn4]
          ring
        · by_cases hSD : S.val = setD m n
          · rw [hSD]
            have h2 := sum_facet_extensions_eq_X hm2 (setD m n) (setC m n) hDC_disj hDc hCc hp2' 1
            have h4 := sum_facet_extensions_eq_X hm2 (setD m n) (setB m n) hDB_disj hDc hBc hpEven' (-1)
            have hn1 : ¬ setD m n ⊆ setA m n ∪ setB m n := by
              intro h; have h0 := h hp2m1_D; simp only [setA, setB, mem_union, mem_filter, mem_univ, true_and] at h0
              change 2 * m + 1 < 2 * m ∧ _ ∨ 2 * m + 1 < 2 * m ∧ _ at h0; omega
            have hn3 : ¬ setD m n ⊆ setA m n ∪ setC m n := by
              intro h; have h0 := h hp2m1_D; simp only [setA, setC, mem_union, mem_filter, mem_univ, true_and] at h0
              have hev : Even (2 * m + 1) := by rcases h0 with ⟨_, hev⟩ | ⟨_, _, hev⟩ <;> exact hev
              exact (Nat.not_odd_iff_even.mpr hev) ⟨m, rfl⟩
            rw [hzero_if_not_sub (setD m n) (setA m n) (setB m n) 1 hn1, h2,
              hzero_if_not_sub (setD m n) (setA m n) (setC m n) (-1) hn3, h4]
            ring
          · have hsum_one : ∀ (X Y : Finset (Fin n)) (hXY : Disjoint X Y)
                (hXc : X.card = m) (hYc : Y.card = m) (hp : IsProgressionFace (2 * m - 1) (X ∪ Y))
                (hSX : S.val ≠ X) (hSY : S.val ≠ Y) (sgn : ℚ),
                ∑ T ∈ (faces n (2 * m - 1) (m + 1)).filter (fun T => S.val ⊆ T ∧ T ⊆ X ∪ Y),
                  sgn * prop7W m (T ∩ X).card = 0 := by
              intro X Y hXY hXc hYc hp hSX hSY sgn
              by_cases hsub : S.val ⊆ X ∪ Y
              · exact sum_facet_extensions hm2 X Y hXY hXc hYc hp S.val hScard hsub hSX hSY sgn
              · exact hzero_if_not_sub S.val X Y sgn hsub
            rw [hsum_one (setA m n) (setB m n) hAB_disj hAc hBc hp1' hSA hSB 1,
                hsum_one (setD m n) (setC m n) hDC_disj hDc hCc hp2' hSD hSC 1,
                hsum_one (setA m n) (setC m n) hAC_disj hAc hCc hpOdd' hSA hSC (-1),
                hsum_one (setD m n) (setB m n) hDB_disj hDc hBc hpEven' hSD hSB (-1)]
            ring

end Prop7

namespace Prop8

open Finset
open OMA.S_arxiv_2603_29978

/-! ### Part 8A: `validStarts` and `N1` -/

def validStarts (n k L g : ℕ) : Finset ℕ :=
  (Finset.range (k - L + 1)).biUnion fun t => Finset.Ico (t * g) (n - (k - t) * g)

lemma mem_validStarts_iff {n k L g a1 : ℕ} :
    a1 ∈ validStarts n k L g ↔ ∃ t ≤ k - L, t * g ≤ a1 ∧ a1 + (k - t) * g < n := by
  simp only [validStarts, mem_biUnion, mem_range, Nat.lt_succ_iff, mem_Ico]
  constructor
  · rintro ⟨t, ht, h1, h2⟩
    refine ⟨t, ht, h1, ?_⟩
    omega
  · rintro ⟨t, ht, h1, h2⟩
    exact ⟨t, ht, h1, by omega⟩

lemma validStarts_card_le {n k L g : ℕ} (hL1 : 1 ≤ L) (hLk : L ≤ k) (hg : 0 < g)
    (hsub : (k + 1) * g ≤ n) :
    (validStarts n k L g).card = n - L * g := by
  have heq : validStarts n k L g = Finset.range (n - L * g) := by
    ext a1
    rw [mem_validStarts_iff, mem_range]
    constructor
    · rintro ⟨t, ht, -, h2⟩
      have hL_le : L * g ≤ (k - t) * g := Nat.mul_le_mul_right g (by omega)
      omega
    · intro ha1
      let t := min (k - L) (a1 / g)
      refine ⟨t, min_le_left _ _, ?_, ?_⟩
      · calc
          t * g ≤ (a1 / g) * g := Nat.mul_le_mul_right g (min_le_right _ _)
          _ ≤ a1 := Nat.div_mul_le_self a1 g
      · by_cases hcase : k - L ≤ a1 / g
        · have ht : t = k - L := min_eq_left hcase
          rw [ht, show k - (k - L) = L by omega]
          omega
        · have ht : t = a1 / g := min_eq_right (le_of_not_ge hcase)
          have hlt_div : a1 < (t + 1) * g := by
            rw [ht, Nat.add_mul, one_mul]
            exact Nat.lt_div_mul_add hg
          have htk : t ≤ k := by omega
          have hsum : (t + 1) * g + (k - t) * g = (k + 1) * g := by
            rw [← Nat.add_mul]
            congr 1
            omega
          omega
  rw [heq, card_range]

lemma validStarts_card_gt {n k L g : ℕ} (hLk : L ≤ k) (_hg : 0 < g)
    (hgt : n < (k + 1) * g) (hlt : k * g < n) :
    (validStarts n k L g).card = (k - L + 1) * (n - k * g) := by
  rw [validStarts, card_biUnion]
  · have hconst : ∀ t ∈ Finset.range (k - L + 1),
        (Finset.Ico (t * g) (n - (k - t) * g)).card = n - k * g := by
      intro t ht
      rw [mem_range, Nat.lt_succ_iff] at ht
      rw [Nat.card_Ico]
      have h1 : t * g + (k - t) * g = k * g := by rw [← Nat.add_mul]; congr 1; omega
      omega
    rw [sum_congr rfl hconst, sum_const, card_range, smul_eq_mul]
  · intro t1 ht1 t2 ht2 hne
    rw [mem_coe, mem_range, Nat.lt_succ_iff] at ht1 ht2
    change Disjoint (Ico (t1 * g) (n - (k - t1) * g)) (Ico (t2 * g) (n - (k - t2) * g))
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_Ico] at hx1 hx2
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have hstep : (t1 + 1) * g ≤ t2 * g := Nat.mul_le_mul_right g (by omega)
      have hsum : (t1 + 1) * g + (k - t1) * g = (k + 1) * g := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    · have hstep : (t2 + 1) * g ≤ t1 * g := Nat.mul_le_mul_right g (by omega)
      have hsum : (t2 + 1) * g + (k - t2) * g = (k + 1) * g := by
        rw [← Nat.add_mul]; congr 1; omega
      omega

def N1 (L n k : ℕ) : ℕ :=
  (∑ g ∈ Icc 1 (n / (k + 1)), (n - L * g)) +
  (k - L + 1) * ∑ g ∈ Icc (n / (k + 1) + 1) ((n - 1) / k), (n - k * g)

def N1even (L n k : ℕ) : ℕ :=
  (∑ g ∈ (Icc 1 (n / (k + 1))).filter Even, (n - L * g)) +
  (k - L + 1) * ∑ g ∈ (Icc (n / (k + 1) + 1) ((n - 1) / k)).filter Even, (n - k * g)

private lemma icc_split_union {a b : ℕ} (hab : a ≤ b) :
    Icc 1 b = Icc 1 a ∪ Icc (a + 1) b := by
  ext g; simp only [mem_Icc, mem_union]; omega

lemma sum_validStarts_eq_N1 {n k L : ℕ} (hk : 1 ≤ k) (hL1 : 1 ≤ L) (hLk : L ≤ k) :
    ∑ g ∈ Icc 1 ((n - 1) / k), (validStarts n k L g).card = N1 L n k := by
  let g1 := n / (k + 1)
  let g2 := (n - 1) / k
  have hg1_le_g2 : g1 ≤ g2 := by
    rcases Nat.eq_zero_or_pos g1 with hg0 | hgp
    · rw [hg0]; exact Nat.zero_le _
    · have h1 : g1 * (k + 1) ≤ n := Nat.div_mul_le_self n (k + 1)
      have h2 : g1 * k + 1 ≤ n := by nlinarith
      have h3 : g1 * k ≤ n - 1 := Nat.le_sub_of_add_le h2
      exact (Nat.le_div_iff_mul_le hk).mpr h3
  have hIcc : Icc 1 g2 = Icc 1 g1 ∪ Icc (g1 + 1) g2 := icc_split_union hg1_le_g2
  have hdisj : Disjoint (Icc 1 g1) (Icc (g1 + 1) g2) := by
    rw [Finset.disjoint_left]; intro g h1 h2; simp only [mem_Icc] at h1 h2; omega
  change ∑ g ∈ Icc 1 g2, (validStarts n k L g).card = N1 L n k
  rw [hIcc, sum_union hdisj, N1]
  congr 1
  · refine sum_congr rfl fun g hg => ?_
    rw [mem_Icc] at hg
    have hsub : (k + 1) * g ≤ n := by
      have hg' : g ≤ g1 := hg.2
      have hmul1 : g * (k + 1) ≤ g1 * (k + 1) := Nat.mul_le_mul_right _ hg'
      have hmul2 : g1 * (k + 1) ≤ n := Nat.div_mul_le_self n (k + 1)
      linarith
    exact validStarts_card_le hL1 hLk hg.1 hsub
  · rw [mul_sum]
    refine sum_congr rfl fun g hg => ?_
    rw [mem_Icc] at hg
    have hg_lo : g1 + 1 ≤ g := hg.1
    have hg_hi : g ≤ g2 := hg.2
    have hgt : n < (k + 1) * g := by
      have h1 : n < (g1 + 1) * (k + 1) := by
        rw [Nat.add_mul, one_mul]
        exact Nat.lt_div_mul_add (Nat.succ_pos k)
      have h2 : (g1 + 1) * (k + 1) ≤ g * (k + 1) := Nat.mul_le_mul_right _ hg_lo
      linarith
    have hlt : k * g < n := by
      have h1 : g * k ≤ g2 * k := Nat.mul_le_mul_right k hg_hi
      have h2 : g2 * k ≤ n - 1 := Nat.div_mul_le_self (n - 1) k
      have hn1 : 1 ≤ n := by
        rcases Nat.eq_zero_or_pos n with rfl | hp
        · exfalso
          have hg2z : g2 = 0 := by simp [g2]
          have : g ≤ 0 := hg_hi.trans_eq hg2z
          linarith [hg.1]
        · exact hp
      have h3 : g * k ≤ n - 1 := h1.trans h2
      have h4 : k * g + 1 ≤ (n - 1) + 1 := by linarith
      linarith [Nat.sub_add_cancel hn1]
    exact validStarts_card_gt hLk (by linarith [hg.1]) hgt hlt

lemma sum_validStarts_even_eq_N1even {n k L : ℕ} (hk : 1 ≤ k) (hL1 : 1 ≤ L) (hLk : L ≤ k) :
    ∑ g ∈ (Icc 1 ((n - 1) / k)).filter Even, (validStarts n k L g).card = N1even L n k := by
  let g1 := n / (k + 1)
  let g2 := (n - 1) / k
  have hg1_le_g2 : g1 ≤ g2 := by
    rcases Nat.eq_zero_or_pos g1 with hg0 | hgp
    · rw [hg0]; exact Nat.zero_le _
    · have h1 : g1 * (k + 1) ≤ n := Nat.div_mul_le_self n (k + 1)
      have h2 : g1 * k + 1 ≤ n := by nlinarith
      have h3 : g1 * k ≤ n - 1 := Nat.le_sub_of_add_le h2
      exact (Nat.le_div_iff_mul_le hk).mpr h3
  have hIcc : (Icc 1 g2).filter Even = (Icc 1 g1).filter Even ∪ (Icc (g1 + 1) g2).filter Even := by
    rw [icc_split_union hg1_le_g2, filter_union]
  have hdisj : Disjoint ((Icc 1 g1).filter Even) ((Icc (g1 + 1) g2).filter Even) := by
    rw [Finset.disjoint_left]; intro g h1 h2; simp only [mem_filter, mem_Icc] at h1 h2; omega
  change ∑ g ∈ (Icc 1 g2).filter Even, (validStarts n k L g).card = N1even L n k
  rw [hIcc, sum_union hdisj, N1even]
  congr 1
  · refine sum_congr rfl fun g hg => ?_
    rw [mem_filter, mem_Icc] at hg
    have hsub : (k + 1) * g ≤ n := by
      have hg' : g ≤ g1 := hg.1.2
      have hmul1 : g * (k + 1) ≤ g1 * (k + 1) := Nat.mul_le_mul_right _ hg'
      have hmul2 : g1 * (k + 1) ≤ n := Nat.div_mul_le_self n (k + 1)
      linarith
    exact validStarts_card_le hL1 hLk hg.1.1 hsub
  · rw [mul_sum]
    refine sum_congr rfl fun g hg => ?_
    rw [mem_filter, mem_Icc] at hg
    have hg_lo : g1 + 1 ≤ g := hg.1.1
    have hg_hi : g ≤ g2 := hg.1.2
    have hgt : n < (k + 1) * g := by
      have h1 : n < (g1 + 1) * (k + 1) := by
        rw [Nat.add_mul, one_mul]
        exact Nat.lt_div_mul_add (Nat.succ_pos k)
      have h2 : (g1 + 1) * (k + 1) ≤ g * (k + 1) := Nat.mul_le_mul_right _ hg_lo
      linarith
    have hlt : k * g < n := by
      have h1 : g * k ≤ g2 * k := Nat.mul_le_mul_right k hg_hi
      have h2 : g2 * k ≤ n - 1 := Nat.div_mul_le_self (n - 1) k
      have hn1 : 1 ≤ n := by
        rcases Nat.eq_zero_or_pos n with rfl | hp
        · exfalso
          have hg2z : g2 = 0 := by simp [g2]
          have : g ≤ 0 := hg_hi.trans_eq hg2z
          linarith [hg.1.1]
        · exact hp
      have h3 : g * k ≤ n - 1 := h1.trans h2
      have h4 : k * g + 1 ≤ (n - 1) + 1 := by linarith
      linarith [Nat.sub_add_cancel hn1]
    exact validStarts_card_gt hLk (by linarith [hg.1.1]) hgt hlt

/-! ### Part 8C: Hockey-stick + Catalan arithmetic inequality -/

def catalanDiff (m : ℕ) : ℕ :=
  (2 * m).choose m - (2 * m).choose (m + 1)

lemma mul_catalanDiff (m : ℕ) : (m + 1) * catalanDiff m = (2 * m).choose m := by
  have h1 := Nat.choose_succ_right_eq (2 * m) m
  have hm : (m + 1) * (2 * m).choose (m + 1) = m * (2 * m).choose m := by
    rw [mul_comm (m + 1), h1, show 2 * m - m = m by omega, mul_comm]
  have hle : (2 * m).choose (m + 1) ≤ (2 * m).choose m := by nlinarith
  rw [catalanDiff, Nat.mul_sub_left_distrib, hm, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]

lemma catalanDiff_three : catalanDiff 3 = 5 := by decide

lemma catalanDiff_step {m : ℕ} (hm : 1 ≤ m) : 2 * catalanDiff m ≤ catalanDiff (m + 1) := by
  have h0 := mul_catalanDiff m
  have h1 := mul_catalanDiff (m + 1)
  have ha := Nat.add_one_mul_choose_eq (2 * m) m
  have hb := Nat.choose_mul_succ_eq (2 * m + 1) m
  have hc : (2 * m + 2) * (2 * m + 1) * (2 * m).choose m =
      (m + 1) * (m + 1) * (2 * m + 2).choose (m + 1) := by
    have ha' : (2 * m + 1) * (2 * m).choose m = (2 * m + 1).choose (m + 1) * (m + 1) := ha
    have hb' : (2 * m + 1).choose m * (2 * m + 2) = (2 * m + 2).choose m * (m + 2) := by
      rw [show 2 * m + 2 = 2 * m + 1 + 1 by ring, show m + 2 = 2 * m + 1 + 1 - m by omega]
      exact hb
    have hd : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := Nat.choose_symm_half m
    have he := Nat.choose_succ_right_eq (2 * m + 2) m
    rw [show 2 * m + 2 - m = m + 2 by omega] at he
    nlinarith
  have hd : 2 * (2 * m + 1) * catalanDiff m = (m + 2) * catalanDiff (m + 1) := by
    have : 2 * (m + 1) * (2 * m + 1) * (m + 1) * catalanDiff m =
        (m + 1) * (m + 1) * (m + 2) * catalanDiff (m + 1) := by
      calc
        2 * (m + 1) * (2 * m + 1) * (m + 1) * catalanDiff m
          = (2 * m + 2) * (2 * m + 1) * ((m + 1) * catalanDiff m) := by ring
        _ = (2 * m + 2) * (2 * m + 1) * (2 * m).choose m := by rw [h0]
        _ = (m + 1) * (m + 1) * (2 * m + 2).choose (m + 1) := hc
        _ = (m + 1) * (m + 1) * (2 * (m + 1)).choose (m + 1) := by
          rw [show 2 * m + 2 = 2 * (m + 1) by ring]
        _ = (m + 1) * (m + 1) * ((m + 2) * catalanDiff (m + 1)) := by
          rw [← h1]
        _ = (m + 1) * (m + 1) * (m + 2) * catalanDiff (m + 1) := by ring
    have hpos : 0 < (m + 1) * (m + 1) := by positivity
    exact Nat.eq_of_mul_eq_mul_left hpos (by linarith)
  have hge : 2 * (m + 2) ≤ 2 * (2 * m + 1) := by omega
  have hmul : (m + 2) * (2 * catalanDiff m) ≤ (m + 2) * catalanDiff (m + 1) := by
    have hmul0 : 2 * (m + 2) * catalanDiff m ≤ (m + 2) * catalanDiff (m + 1) := by
      rw [← hd]
      exact Nat.mul_le_mul_right _ hge
    nlinarith [hmul0]
  exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos (m + 1))

lemma catalanDiff_bounds {m : ℕ} (hm : 3 ≤ m) :
    m + 2 ≤ catalanDiff m ∧ 3 * m + 1 ≤ 2 * catalanDiff m := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [catalanDiff_three]
    omega
  | succ m hm' ih =>
    have hstep := catalanDiff_step (m := m) (by linarith)
    omega

lemma N1_linear {n k L : ℕ} (hLk : L ≤ k) :
    (N1 L n k : ℤ) =
      ((∑ _g ∈ Icc 1 (n / (k + 1)), n) + (k + 1) * ∑ g ∈ Icc (n / (k + 1) + 1) ((n - 1) / k), (n - k * g) : ℕ) -
      (L : ℤ) * ((∑ g ∈ Icc 1 (n / (k + 1)), g) + ∑ g ∈ Icc (n / (k + 1) + 1) ((n - 1) / k), (n - k * g) : ℕ) := by
  let g1 := n / (k + 1)
  let g2 := (n - 1) / k
  have hsub1 : (∑ g ∈ Icc 1 g1, ((n - L * g : ℕ) : ℤ)) =
      (∑ g ∈ Icc 1 g1, (n : ℤ)) - (L : ℤ) * ∑ g ∈ Icc 1 g1, (g : ℤ) := by
    have h1 : ∀ g ∈ Icc 1 g1, L * g ≤ n := by
      intro g hg
      rw [mem_Icc] at hg
      have hkg : g * (k + 1) ≤ g1 * (k + 1) := Nat.mul_le_mul_right _ hg.2
      have hmul : g1 * (k + 1) ≤ n := Nat.div_mul_le_self n (k + 1)
      nlinarith
    have hsub_z : ∀ g ∈ Icc 1 g1, ((n - L * g : ℕ) : ℤ) = (n : ℤ) - (L : ℤ) * g := by
      intro g hg; rw [Nat.cast_sub (h1 g hg)]; push_cast; rfl
    rw [sum_congr rfl hsub_z, sum_sub_distrib, ← mul_sum]
  have hk_cast : ((k - L + 1 : ℕ) : ℤ) = (k : ℤ) + 1 - L := by omega
  dsimp only [N1]
  push_cast
  change (∑ g ∈ Icc 1 g1, ((n - L * g : ℕ) : ℤ)) +
      ((k - L + 1 : ℕ) : ℤ) * ∑ g ∈ Icc (g1 + 1) g2, ((n - k * g : ℕ) : ℤ) =
    (∑ g ∈ Icc 1 g1, (n : ℤ)) + ((k : ℤ) + 1) * ∑ g ∈ Icc (g1 + 1) g2, ((n - k * g : ℕ) : ℤ) -
      (L : ℤ) * ((∑ g ∈ Icc 1 g1, (g : ℤ)) + ∑ g ∈ Icc (g1 + 1) g2, ((n - k * g : ℕ) : ℤ))
  rw [hsub1, hk_cast]
  ring

lemma hockey_stick_sum_diff (m : ℕ) (hm : 3 ≤ m) :
    (∑ L ∈ Icc (m - 1) (2 * m - 1), (L - 1).choose (m - 2) : ℤ) =
      (∑ L ∈ Icc m (2 * m - 1), (L - 1).choose (m - 1) : ℤ) ∧
    (∑ L ∈ Icc m (2 * m - 1), L * (L - 1).choose (m - 1) : ℤ) -
      (∑ L ∈ Icc (m - 1) (2 * m - 1), L * (L - 1).choose (m - 2) : ℤ) =
      catalanDiff m := by
  have hcard1 : ∑ L ∈ Icc m (2 * m - 1), (L - 1).choose (m - 1) = (2 * m - 1).choose m := by
    have hbij : ∑ L ∈ Icc m (2 * m - 1), (L - 1).choose (m - 1) =
        ∑ i ∈ Icc (m - 1) (2 * m - 2), i.choose (m - 1) := by
      refine sum_bij (fun L _ => L - 1) ?_ ?_ ?_ ?_
      · intro L hL; rw [mem_Icc] at hL ⊢; omega
      · intro L₁ hL₁ L₂ hL₂ heq; rw [mem_Icc] at hL₁ hL₂; omega
      · intro i hi; rw [mem_Icc] at hi; exact ⟨i + 1, mem_Icc.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hbij, Nat.sum_Icc_choose]
    congr 1 <;> omega
  have hcard2 : ∑ L ∈ Icc (m - 1) (2 * m - 1), (L - 1).choose (m - 2) = (2 * m - 1).choose m := by
    have hbij : ∑ L ∈ Icc (m - 1) (2 * m - 1), (L - 1).choose (m - 2) =
        ∑ i ∈ Icc (m - 2) (2 * m - 2), i.choose (m - 2) := by
      refine sum_bij (fun L _ => L - 1) ?_ ?_ ?_ ?_
      · intro L hL; rw [mem_Icc] at hL ⊢; omega
      · intro L₁ hL₁ L₂ hL₂ heq; rw [mem_Icc] at hL₁ hL₂; omega
      · intro i hi; rw [mem_Icc] at hi; exact ⟨i + 1, mem_Icc.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hbij, Nat.sum_Icc_choose, show 2 * m - 2 + 1 = 2 * m - 1 by omega,
      show m - 2 + 1 = m - 1 by omega, ← Nat.choose_symm (by omega : m - 1 ≤ 2 * m - 1),
      show 2 * m - 1 - (m - 1) = m by omega]
  have hL1 : ∑ L ∈ Icc m (2 * m - 1), L * (L - 1).choose (m - 1) = m * (2 * m).choose (m + 1) := by
    have hterm : ∀ L ∈ Icc m (2 * m - 1), L * (L - 1).choose (m - 1) = m * L.choose m := by
      intro L hL
      rw [mem_Icc] at hL
      have h := Nat.add_one_mul_choose_eq (L - 1) (m - 1)
      rw [show L - 1 + 1 = L by omega, show m - 1 + 1 = m by omega] at h
      linarith
    rw [sum_congr rfl hterm, ← mul_sum, Nat.sum_Icc_choose, show 2 * m - 1 + 1 = 2 * m by omega]
  have hL2 : ∑ L ∈ Icc (m - 1) (2 * m - 1), L * (L - 1).choose (m - 2) =
      (m - 1) * (2 * m).choose m := by
    have hterm : ∀ L ∈ Icc (m - 1) (2 * m - 1),
        L * (L - 1).choose (m - 2) = (m - 1) * L.choose (m - 1) := by
      intro L hL
      rw [mem_Icc] at hL
      have h := Nat.add_one_mul_choose_eq (L - 1) (m - 2)
      rw [show L - 1 + 1 = L by omega, show m - 2 + 1 = m - 1 by omega] at h
      linarith
    rw [sum_congr rfl hterm, ← mul_sum, Nat.sum_Icc_choose,
      show 2 * m - 1 + 1 = 2 * m by omega, show m - 1 + 1 = m by omega]
  refine ⟨by exact_mod_cast hcard2.trans hcard1.symm, ?_⟩
  have hL1z : (∑ L ∈ Icc m (2 * m - 1), (L : ℤ) * ((L - 1).choose (m - 1) : ℤ)) =
      (m * (2 * m).choose (m + 1) : ℕ) := by exact_mod_cast hL1
  have hL2z : (∑ L ∈ Icc (m - 1) (2 * m - 1), (L : ℤ) * ((L - 1).choose (m - 2) : ℤ)) =
      ((m - 1) * (2 * m).choose m : ℕ) := by exact_mod_cast hL2
  rw [hL1z, hL2z]
  have hc := mul_catalanDiff m
  have hmul : (m + 1) * (2 * m).choose (m + 1) = m * (2 * m).choose m := by
    have h := Nat.choose_succ_right_eq (2 * m) m
    rw [show 2 * m - m = m by omega] at h
    linarith
  have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  have hcz : (m + 1 : ℤ) * catalanDiff m = (2 * m).choose m := by exact_mod_cast hc
  have hmz : (m + 1 : ℤ) * (2 * m).choose (m + 1) = (m : ℤ) * (2 * m).choose m := by
    exact_mod_cast hmul
  push_cast
  rw [hm1]
  have hmul_eq : ((m : ℤ) + 1) * ((m : ℤ) * ((2 * m).choose (m + 1) : ℤ) -
      ((m : ℤ) - 1) * ((2 * m).choose m : ℤ)) = ((m : ℤ) + 1) * (catalanDiff m : ℤ) := by
    calc
      ((m : ℤ) + 1) * ((m : ℤ) * ((2 * m).choose (m + 1) : ℤ) -
          ((m : ℤ) - 1) * ((2 * m).choose m : ℤ))
        = (m : ℤ) * (((m : ℤ) + 1) * ((2 * m).choose (m + 1) : ℤ)) -
          ((m : ℤ) + 1) * ((m : ℤ) - 1) * ((2 * m).choose m : ℤ) := by ring
      _ = (m : ℤ) * ((m : ℤ) * ((2 * m).choose m : ℤ)) -
          ((m : ℤ) + 1) * ((m : ℤ) - 1) * ((2 * m).choose m : ℤ) := by rw [hmz]
      _ = ((2 * m).choose m : ℤ) := by ring
      _ = ((m : ℤ) + 1) * (catalanDiff m : ℤ) := hcz.symm
  exact mul_left_cancel₀ (by positivity) hmul_eq

lemma sum_Icc_even_retract (g1 n c : ℕ) (hc : ∀ g ∈ (Icc 1 g1).filter Even, c * g ≤ n) :
    (∑ g ∈ (Icc 1 g1).filter Even, ((n - c * g : ℕ) : ℤ)) =
      ((g1 / 2 : ℕ) : ℤ) * n - (c : ℤ) * ((g1 / 2 : ℕ) : ℤ) * ((g1 / 2 : ℕ) + 1) := by
  let h := g1 / 2
  have himg : (Icc 1 g1).filter Even = (Icc 1 h).image (2 * ·) := by
    ext g
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hg1, hg2⟩, ⟨t, ht⟩⟩
      refine ⟨t, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, ⟨t, by ring⟩⟩
  rw [himg, sum_image (fun x _ y _ hxy => by omega)]
  have hsub : ∀ j ∈ Icc 1 h, c * (2 * j) ≤ n := by
    intro j hj
    have hj_mem : 2 * j ∈ (Icc 1 g1).filter Even := by
      rw [himg]; exact mem_image.mpr ⟨j, hj, rfl⟩
    exact hc (2 * j) hj_mem
  have hsub_z : ∀ j ∈ Icc 1 h, ((n - c * (2 * j) : ℕ) : ℤ) = (n : ℤ) - (2 * c : ℤ) * j := by
    intro j hj; rw [Nat.cast_sub (hsub j hj)]; push_cast; ring
  have hsumj : 2 * ∑ j ∈ Icc 1 h, j = h * (h + 1) := by
    induction h with
    | zero => simp
    | succ k ih =>
      rw [← Ico_insert_right (by omega : 1 ≤ k + 1), sum_insert (by simp),
        Ico_add_one_right_eq_Icc, mul_add, ih]
      ring
  have hsumjz : (2 : ℤ) * ∑ j ∈ Icc 1 h, (j : ℤ) = (h : ℤ) * (h + 1) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hsumj
    push_cast at this; exact this
  rw [sum_congr rfl hsub_z, sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, ← mul_sum]
  rw [show h + 1 - 1 = h by omega]
  linear_combination -(c : ℤ) * hsumjz

private lemma prop8_part1_arith (C m n g1 : ℕ) (hm : 3 ≤ m) (hC1 : m + 2 ≤ C)
    (hC2 : 3 * m + 1 ≤ 2 * C) (hg1 : 2 ≤ g1) (hn : n ≤ 2 * m * (g1 + 1) - 1) :
    2 * (((g1 / 2 : ℕ) : ℤ) * n - ((m : ℤ) - 1) * ((g1 / 2 : ℕ) : ℤ) * (((g1 / 2 : ℕ) : ℤ) + 1)) <
      (C : ℤ) * (g1 : ℤ) * ((g1 : ℤ) + 1) := by
  let h := g1 / 2
  have hh_ge : 1 ≤ h := by omega
  have hpos : 0 < 2 * m * (g1 + 1) := by positivity
  have hn' : (n : ℤ) + 1 ≤ ((2 * m * (g1 + 1) : ℕ) : ℤ) := by
    exact_mod_cast (by omega : n + 1 ≤ 2 * m * (g1 + 1))
  push_cast at hn'
  have hnz : (n : ℤ) ≤ 2 * (m : ℤ) * (g1 + 1) - 1 := by linarith
  have hm3z : (3 : ℤ) ≤ m := by exact_mod_cast hm
  have hCz1 : (m : ℤ) + 2 ≤ C := by exact_mod_cast hC1
  have hCz2 : 3 * (m : ℤ) + 1 ≤ 2 * C := by exact_mod_cast hC2
  have hhz : (1 : ℤ) ≤ h := by exact_mod_cast hh_ge
  rcases Nat.even_or_odd' g1 with ⟨h', hh' | hh'⟩
  · have hg1z : (g1 : ℤ) = 2 * h := by exact_mod_cast (by omega : g1 = 2 * h)
    have hlhs : 2 * ((h : ℤ) * n - ((m : ℤ) - 1) * h * (h + 1)) ≤
        2 * ((3 * (m : ℤ) + 1) * (h : ℤ) ^ 2 + m * h) := by
      have h1 : (h : ℤ) * n ≤ (h : ℤ) * (2 * (m : ℤ) * (2 * h + 1) - 1) := by
        rw [hg1z] at hnz
        exact mul_le_mul_of_nonneg_left hnz (by positivity)
      linarith [show 2 * ((h : ℤ) * (2 * (m : ℤ) * (2 * h + 1) - 1) - ((m : ℤ) - 1) * h * (h + 1)) =
        2 * ((3 * (m : ℤ) + 1) * (h : ℤ) ^ 2 + m * h) by ring]
    have hdiff_h : (3 * (m : ℤ) + 1) * (h : ℤ) ^ 2 + m * h <
        (C : ℤ) * h * (2 * h + 1) := by
      have hid : (C : ℤ) * h * (2 * h + 1) - ((3 * (m : ℤ) + 1) * (h : ℤ) ^ 2 + m * h) =
          (2 * (C : ℤ) - (3 * m + 1)) * (h : ℤ) ^ 2 + ((C : ℤ) - m) * h := by ring
      have ht1 : 0 ≤ (2 * (C : ℤ) - (3 * m + 1)) * (h : ℤ) ^ 2 := by positivity
      have ht2 : 0 < ((C : ℤ) - m) * h := by nlinarith
      linarith
    rw [hg1z]
    have hrhs : (C : ℤ) * (2 * (h : ℤ)) * (2 * h + 1) = 2 * ((C : ℤ) * h * (2 * h + 1)) := by ring
    linarith
  · have hg1z : (g1 : ℤ) = 2 * h + 1 := by exact_mod_cast (by omega : g1 = 2 * h + 1)
    have hlhs : 2 * ((h : ℤ) * n - ((m : ℤ) - 1) * h * (h + 1)) ≤
        2 * ((3 * (m : ℤ) + 1) * (h : ℤ) ^ 2 + 3 * m * h) := by
      have h1 : (h : ℤ) * n ≤ (h : ℤ) * (2 * (m : ℤ) * (2 * h + 2) - 1) := by
        rw [hg1z] at hnz
        exact mul_le_mul_of_nonneg_left hnz (by positivity)
      linarith [show 2 * ((h : ℤ) * (2 * (m : ℤ) * (2 * h + 2) - 1) - ((m : ℤ) - 1) * h * (h + 1)) =
        2 * ((3 * (m : ℤ) + 1) * (h : ℤ) ^ 2 + 3 * m * h) by ring]
    have hdiff_h : (3 * (m : ℤ) + 1) * (h : ℤ) ^ 2 + 3 * m * h <
        (C : ℤ) * (2 * h + 1) * (h + 1) := by
      have hid : (C : ℤ) * (2 * h + 1) * (h + 1) -
          ((3 * (m : ℤ) + 1) * (h : ℤ) ^ 2 + 3 * m * h) =
          (2 * (C : ℤ) - (3 * m + 1)) * (h : ℤ) ^ 2 +
          3 * ((C : ℤ) - m) * h + C := by ring
      have ht1 : 0 ≤ (2 * (C : ℤ) - (3 * m + 1)) * (h : ℤ) ^ 2 := by positivity
      have ht2 : 0 ≤ 3 * ((C : ℤ) - m) * h := by nlinarith
      linarith
    rw [hg1z]
    have hrhs : (C : ℤ) * (2 * (h : ℤ) + 1) * (2 * h + 1 + 1) =
        2 * ((C : ℤ) * (2 * h + 1) * (h + 1)) := by ring
    linarith

lemma prop8_arith_ineq {m n : ℕ} (hm : 3 ≤ m) (hn : 4 * m ≤ n) :
    (∑ L ∈ Icc m (2 * m - 1), (L - 1).choose (m - 1) * N1 L n (2 * m - 1)) <
      (∑ L ∈ Icc (m - 1) (2 * m - 1), (L - 1).choose (m - 2) * N1 L n (2 * m - 1)) -
        N1even (m - 1) n (2 * m - 1) := by
  let k := 2 * m - 1
  let g1 := n / (2 * m)
  let g2 := (n - 1) / k
  have hk_add1 : k + 1 = 2 * m := by omega
  have hN1even_le : N1even (m - 1) n k ≤
      (∑ L ∈ Icc (m - 1) (2 * m - 1), (L - 1).choose (m - 2) * N1 L n k) := by
    have hm1_mem : m - 1 ∈ Icc (m - 1) (2 * m - 1) := mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hterm : N1 (m - 1) n k ≤ (m - 1 - 1).choose (m - 2) * N1 (m - 1) n k := by
      have : m - 1 - 1 = m - 2 := by omega
      rw [this, Nat.choose_self, one_mul]
    have hle_sum : (m - 1 - 1).choose (m - 2) * N1 (m - 1) n k ≤
        ∑ L ∈ Icc (m - 1) (2 * m - 1), (L - 1).choose (m - 2) * N1 L n k :=
      single_le_sum (f := fun L => (L - 1).choose (m - 2) * N1 L n k)
        (fun _ _ => Nat.zero_le _) hm1_mem
    have heven_le : N1even (m - 1) n k ≤ N1 (m - 1) n k := by
      simp only [N1even, N1]
      exact Nat.add_le_add
        (sum_le_sum_of_subset (filter_subset _ _))
        (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _)))
    omega
  rw [← Int.ofNat_lt, Nat.cast_sub hN1even_le]
  let A : ℤ := (((∑ g ∈ Icc 1 g1, n) + (k + 1) * ∑ g ∈ Icc (g1 + 1) g2, (n - k * g) : ℕ) : ℤ)
  let B : ℤ := (((∑ g ∈ Icc 1 g1, g) + ∑ g ∈ Icc (g1 + 1) g2, (n - k * g) : ℕ) : ℤ)
  have hS1 : (∑ L ∈ Icc m (2 * m - 1), ((L - 1).choose (m - 1) * N1 L n k : ℕ) : ℤ) =
      A * (∑ L ∈ Icc m (2 * m - 1), ((L - 1).choose (m - 1) : ℤ)) -
      B * (∑ L ∈ Icc m (2 * m - 1), (L : ℤ) * ((L - 1).choose (m - 1) : ℤ)) := by
    push_cast
    calc
      ∑ L ∈ Icc m (2 * m - 1), ((L - 1).choose (m - 1) : ℤ) * (N1 L n k : ℤ)
        = ∑ L ∈ Icc m (2 * m - 1), ((L - 1).choose (m - 1) : ℤ) * (A - (L : ℤ) * B) := by
          refine sum_congr rfl fun L hL => ?_
          rw [mem_Icc] at hL
          have hlin := N1_linear (n := n) (k := k) (L := L) (by omega)
          have hlin' : (N1 L n k : ℤ) = A - (L : ℤ) * B := by
            rw [hlin]
            dsimp only [A, B, g1, g2]
            rw [hk_add1]
          rw [hlin']
      _ = ∑ L ∈ Icc m (2 * m - 1), (A * ((L - 1).choose (m - 1) : ℤ) -
            B * ((L : ℤ) * ((L - 1).choose (m - 1) : ℤ))) := by
          refine sum_congr rfl fun L _ => ?_; ring
      _ = A * (∑ L ∈ Icc m (2 * m - 1), ((L - 1).choose (m - 1) : ℤ)) -
          B * (∑ L ∈ Icc m (2 * m - 1), (L : ℤ) * ((L - 1).choose (m - 1) : ℤ)) := by
          rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  have hS2 : (∑ L ∈ Icc (m - 1) (2 * m - 1), ((L - 1).choose (m - 2) * N1 L n k : ℕ) : ℤ) =
      A * (∑ L ∈ Icc (m - 1) (2 * m - 1), ((L - 1).choose (m - 2) : ℤ)) -
      B * (∑ L ∈ Icc (m - 1) (2 * m - 1), (L : ℤ) * ((L - 1).choose (m - 2) : ℤ)) := by
    push_cast
    calc
      ∑ L ∈ Icc (m - 1) (2 * m - 1), ((L - 1).choose (m - 2) : ℤ) * (N1 L n k : ℤ)
        = ∑ L ∈ Icc (m - 1) (2 * m - 1), ((L - 1).choose (m - 2) : ℤ) * (A - (L : ℤ) * B) := by
          refine sum_congr rfl fun L hL => ?_
          rw [mem_Icc] at hL
          have hlin := N1_linear (n := n) (k := k) (L := L) (by omega)
          have hlin' : (N1 L n k : ℤ) = A - (L : ℤ) * B := by
            rw [hlin]
            dsimp only [A, B, g1, g2]
            rw [hk_add1]
          rw [hlin']
      _ = ∑ L ∈ Icc (m - 1) (2 * m - 1), (A * ((L - 1).choose (m - 2) : ℤ) -
            B * ((L : ℤ) * ((L - 1).choose (m - 2) : ℤ))) := by
          refine sum_congr rfl fun L _ => ?_; ring
      _ = A * (∑ L ∈ Icc (m - 1) (2 * m - 1), ((L - 1).choose (m - 2) : ℤ)) -
          B * (∑ L ∈ Icc (m - 1) (2 * m - 1), (L : ℤ) * ((L - 1).choose (m - 2) : ℤ)) := by
          rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  obtain ⟨hhs1, hhs2⟩ := hockey_stick_sum_diff m hm
  have hdiff : (∑ L ∈ Icc (m - 1) (2 * m - 1), ((L - 1).choose (m - 2) * N1 L n k : ℕ) : ℤ) -
      (∑ L ∈ Icc m (2 * m - 1), ((L - 1).choose (m - 1) * N1 L n k : ℕ) : ℤ) =
      (catalanDiff m : ℤ) * B := by
    rw [hS2, hS1, hhs1]
    linear_combination B * hhs2
  have hgoal : (0 : ℤ) < (catalanDiff m : ℤ) * B - (N1even (m - 1) n k : ℤ) := by
    have hB_def : B = (∑ g ∈ Icc 1 g1, (g : ℤ)) + ∑ g ∈ Icc (g1 + 1) g2, ((n - k * g : ℕ) : ℤ) := by
      dsimp only [B]; push_cast; rfl
    have hEv_def : (N1even (m - 1) n k : ℤ) =
        (∑ g ∈ (Icc 1 g1).filter Even, ((n - (m - 1) * g : ℕ) : ℤ)) +
        ((m + 1 : ℕ) : ℤ) * ∑ g ∈ (Icc (g1 + 1) g2).filter Even, ((n - k * g : ℕ) : ℤ) := by
      dsimp only [N1even, g1, g2]
      rw [hk_add1, show k - (m - 1) + 1 = m + 1 by omega]
      push_cast; rfl
    obtain ⟨hC_ge, h2C_ge⟩ := catalanDiff_bounds hm
    have hpart2 : ((m + 1 : ℕ) : ℤ) * ∑ g ∈ (Icc (g1 + 1) g2).filter Even, ((n - k * g : ℕ) : ℤ) ≤
        (catalanDiff m : ℤ) * ∑ g ∈ Icc (g1 + 1) g2, ((n - k * g : ℕ) : ℤ) := by
      have hs : ∑ g ∈ (Icc (g1 + 1) g2).filter Even, ((n - k * g : ℕ) : ℤ) ≤
          ∑ g ∈ Icc (g1 + 1) g2, ((n - k * g : ℕ) : ℤ) := by
        exact_mod_cast sum_le_sum_of_subset (filter_subset _ _)
      have hnn : (0 : ℤ) ≤ ∑ g ∈ Icc (g1 + 1) g2, ((n - k * g : ℕ) : ℤ) := by
        exact_mod_cast Nat.zero_le _
      have hCz : ((m + 1 : ℕ) : ℤ) ≤ catalanDiff m := by exact_mod_cast (by omega : m + 1 ≤ catalanDiff m)
      nlinarith
    have hpart1 : (∑ g ∈ (Icc 1 g1).filter Even, ((n - (m - 1) * g : ℕ) : ℤ)) <
        (catalanDiff m : ℤ) * ∑ g ∈ Icc 1 g1, (g : ℤ) := by
      have hc : ∀ g ∈ (Icc 1 g1).filter Even, (m - 1) * g ≤ n := by
        intro g hg
        rw [mem_filter, mem_Icc] at hg
        have hg_le : g ≤ g1 := hg.1.2
        have hkg : g * (2 * m) ≤ g1 * (2 * m) := Nat.mul_le_mul_right _ hg_le
        have hmul : g1 * (2 * m) ≤ n := Nat.div_mul_le_self n (2 * m)
        have hm_le : (m - 1) * g ≤ (2 * m) * g := Nat.mul_le_mul_right g (by omega)
        linarith
      have hEv_sum := sum_Icc_even_retract g1 n (m - 1) hc
      have hsumg : 2 * ∑ g ∈ Icc 1 g1, g = g1 * (g1 + 1) := by
        induction g1 with
        | zero => simp
        | succ t ih =>
          rw [← Ico_insert_right (by omega : 1 ≤ t + 1), sum_insert (by simp),
            Ico_add_one_right_eq_Icc, mul_add, ih]
          ring
      have hsumgz : 2 * ∑ g ∈ Icc 1 g1, (g : ℤ) = (g1 : ℤ) * (g1 + 1) := by
        have := congrArg (fun x : ℕ => (x : ℤ)) hsumg
        push_cast at this; exact this
      have hg1_ge : 2 ≤ g1 := by
        have : 2 * (2 * m) ≤ n := by omega
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
      have hn_ub : n ≤ 2 * m * (g1 + 1) - 1 := by
        have hdiv : n < (g1 + 1) * (2 * m) := by
          rw [Nat.add_mul, one_mul]
          exact Nat.lt_div_mul_add (by omega : 0 < 2 * m)
        exact Nat.le_sub_one_of_lt (by linarith [hdiv])
      have hm1z : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
      have harith := prop8_part1_arith (catalanDiff m) m n g1 hm hC_ge h2C_ge hg1_ge hn_ub
      rw [hEv_sum, hm1z]
      have hrhs : 2 * ((catalanDiff m : ℤ) * ∑ g ∈ Icc 1 g1, (g : ℤ)) =
          (catalanDiff m : ℤ) * (g1 : ℤ) * ((g1 : ℤ) + 1) := by
        rw [mul_left_comm 2, hsumgz]; ring
      linarith
    rw [hB_def, mul_add, hEv_def]
    linarith
  have hlt : (∑ L ∈ Icc m (2 * m - 1), ((L - 1).choose (m - 1) * N1 L n k : ℕ) : ℤ) <
      (∑ L ∈ Icc (m - 1) (2 * m - 1), ((L - 1).choose (m - 2) * N1 L n k : ℕ) : ℤ) -
        (N1even (m - 1) n k : ℤ) := by
    linarith
  simpa only [Nat.cast_sum] using hlt

/-! ### Part 8B: Shape decomposition for `faces n (2 * m - 1) (m + 1)` and `faces n (2 * m - 1) m` -/

lemma mem_faces_iff {n k q : ℕ} {F : Finset (Fin n)} :
    F ∈ faces n k q ↔ F.card = q ∧ IsProgressionFace k F := by
  classical
  simp [faces, mem_filter, mem_powersetCard]

noncomputable def faceGcd {n : ℕ} (F : Finset (Fin n)) : ℕ :=
  if h : F.Nonempty then F.gcd (fun v => v.val - (F.min' h).val) else 0

lemma faceGcd_pos {n : ℕ} {F : Finset (Fin n)} (hcard : 2 ≤ F.card) : 0 < faceGcd F := by
  have hne : F.Nonempty := card_pos.mp (by omega)
  rw [faceGcd, dif_pos hne, Nat.pos_iff_ne_zero]
  intro h0
  rw [Finset.gcd_eq_zero_iff] at h0
  have hdiff : (F \ {F.min' hne}).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (singleton_subset_iff.mpr (min'_mem F hne)), card_singleton]
    omega
  rcases hdiff with ⟨v, hv⟩
  rw [mem_sdiff, mem_singleton] at hv
  have hlt : F.min' hne < v := lt_of_le_of_ne (min'_le F v hv.1) (Ne.symm hv.2)
  have hzero := h0 v hv.1
  have : (F.min' hne).val < v.val := hlt
  omega

lemma dvd_faceGcd_of_witness {n k a d : ℕ} {F : Finset (Fin n)} (hne : F.Nonempty)
    (hmem : ∀ v ∈ F, ∃ j : Fin (k + 1), v.val = a + j.val * d) :
    d ∣ faceGcd F := by
  rw [faceGcd, dif_pos hne]
  apply Finset.dvd_gcd
  intro v hv
  rcases hmem v hv with ⟨j, hj⟩
  rcases hmem (F.min' hne) (min'_mem F hne) with ⟨j₀, hj₀⟩
  have hle : (F.min' hne).val ≤ v.val := min'_le F v hv
  have hsub : v.val - (F.min' hne).val = (j.val - j₀.val) * d := by
    rw [hj, hj₀]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hjle : j₀.val ≤ j.val := by nlinarith
      rw [Nat.sub_mul]
      omega
  rw [hsub]
  exact dvd_mul_left d _

lemma card_sub_one_mul_faceGcd_le_span {n : ℕ} {F : Finset (Fin n)} (hcard : 2 ≤ F.card) :
    (F.card - 1) * faceGcd F ≤ (F.max' (card_pos.mp (by omega))).val -
      (F.min' (card_pos.mp (by omega))).val := by
  have hne : F.Nonempty := card_pos.mp (by omega)
  set a₁ := (F.min' hne).val
  set b₁ := (F.max' hne).val
  set g := faceGcd F
  have hgpos : 0 < g := faceGcd_pos hcard
  have hg_dvd : ∀ v ∈ F, g ∣ (v.val - a₁) := by
    intro v hv
    change g ∣ (fun x : Fin n => x.val - (F.min' hne).val) v
    rw [show g = F.gcd (fun x : Fin n => x.val - (F.min' hne).val) from by simp [g, faceGcd, hne]]
    exact Finset.gcd_dvd hv
  have hinj : Set.InjOn (fun v : Fin n => (v.val - a₁) / g) (F : Set (Fin n)) := by
    intro v₁ hv₁ v₂ hv₂ heq
    dsimp only at heq
    have h1 : a₁ ≤ v₁.val := min'_le F v₁ hv₁
    have h2 : a₁ ≤ v₂.val := min'_le F v₂ hv₂
    have hd1 : (v₁.val - a₁) / g * g = v₁.val - a₁ := Nat.div_mul_cancel (hg_dvd v₁ hv₁)
    have hd2 : (v₂.val - a₁) / g * g = v₂.val - a₁ := Nat.div_mul_cancel (hg_dvd v₂ hv₂)
    ext
    have hmul : (v₁.val - a₁) / g * g = (v₂.val - a₁) / g * g := congrArg (· * g) heq
    omega
  have himg : F.image (fun v : Fin n => (v.val - a₁) / g) ⊆ Finset.range ((b₁ - a₁) / g + 1) := by
    intro x hx
    rw [mem_image] at hx
    rcases hx with ⟨v, hv, rfl⟩
    rw [mem_range, Nat.lt_succ_iff]
    exact Nat.div_le_div_right (Nat.sub_le_sub_right (le_max' F v hv) a₁)
  have hle : F.card ≤ (b₁ - a₁) / g + 1 := by
    rw [← card_image_of_injOn hinj]
    exact (card_le_card himg).trans_eq (card_range _)
  calc
    (F.card - 1) * g ≤ ((b₁ - a₁) / g) * g := Nat.mul_le_mul_right g (by omega)
    _ ≤ b₁ - a₁ := Nat.div_mul_le_self _ _

lemma span_le_mul_of_witness {n k a d : ℕ} {F : Finset (Fin n)} (hne : F.Nonempty)
    (hmem : ∀ v ∈ F, ∃ j : Fin (k + 1), v.val = a + j.val * d) :
    (F.max' hne).val - (F.min' hne).val ≤ k * d := by
  rcases hmem (F.max' hne) (max'_mem F hne) with ⟨jmax, hjmax⟩
  rcases hmem (F.min' hne) (min'_mem F hne) with ⟨jmin, hjmin⟩
  have h1 : jmax.val ≤ k := Nat.lt_succ_iff.mp jmax.isLt
  have h2 : jmax.val * d ≤ k * d := Nat.mul_le_mul_right d h1
  omega

lemma faceGcd_eq_jump_odd {n m a d : ℕ} (hm : 2 ≤ m) {T : Finset (Fin n)}
    (hcard : m + 1 ≤ T.card) (hmem : ∀ v ∈ T, ∃ j : Fin (2 * m), v.val = a + j.val * d)
    (hd : 0 < d) :
    faceGcd T = d := by
  have h2 : 2 ≤ T.card := by omega
  have hne : T.Nonempty := card_pos.mp (by omega)
  have hmem' : ∀ v ∈ T, ∃ j : Fin ((2 * m - 1) + 1), v.val = a + j.val * d := by
    intro v hv
    rcases hmem v hv with ⟨j, hj⟩
    exact ⟨⟨j.val, by omega⟩, hj⟩
  have hdvd : d ∣ faceGcd T := dvd_faceGcd_of_witness hne hmem'
  have hgpos : 0 < faceGcd T := faceGcd_pos h2
  rcases hdvd with ⟨q, hq⟩
  have hqpos : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | hqp
    · simp at hq; omega
    · exact hqp
  have hlow : m * (d * q) ≤ (T.card - 1) * (d * q) :=
    Nat.mul_le_mul_right _ (by omega)
  have hmid := card_sub_one_mul_faceGcd_le_span h2
  rw [hq] at hmid
  have hup := span_le_mul_of_witness hne hmem'
  have hmul : m * (d * q) ≤ (2 * m - 1) * d := hlow.trans (hmid.trans hup)
  have hqle : m * q ≤ 2 * m - 1 := by nlinarith
  have hq1 : q = 1 := by
    rcases (by omega : q = 1 ∨ 2 ≤ q) with rfl | hq2
    · rfl
    · have : 2 * m ≤ m * q := by nlinarith
      omega
  rw [hq, hq1, mul_one]

noncomputable def minNat {n : ℕ} (F : Finset (Fin n)) : ℕ :=
  if h : F.Nonempty then (F.min' h).val else 0

lemma minNat_mem {n : ℕ} {F : Finset (Fin n)} (h : F.Nonempty) :
    F.min' h ∈ F ∧ (F.min' h).val = minNat F := by
  exact ⟨F.min'_mem h, by simp [minNat, h]⟩

lemma minNat_le {n : ℕ} {F : Finset (Fin n)} {v : Fin n} (hv : v ∈ F) :
    minNat F ≤ v.val := by
  have h : F.Nonempty := ⟨v, hv⟩
  simp only [minNat, dif_pos h]
  exact Fin.val_le_of_le (F.min'_le v hv)

lemma minNat_eq_of_mem_of_le {n : ℕ} {F : Finset (Fin n)} {v₀ : Fin n} (hv₀ : v₀ ∈ F)
    (hle : ∀ v ∈ F, v₀.val ≤ v.val) : minNat F = v₀.val := by
  have h : F.Nonempty := ⟨v₀, hv₀⟩
  simp only [minNat, dif_pos h]
  exact le_antisymm (Fin.val_le_of_le (F.min'_le v₀ hv₀)) (hle (F.min' h) (F.min'_mem h))

def maxNat (P : Finset ℕ) : ℕ :=
  if h : P.Nonempty then P.max' h else 0

lemma maxNat_mem {P : Finset ℕ} (h : P.Nonempty) : maxNat P ∈ P := by
  simp only [maxNat, dif_pos h]
  exact P.max'_mem h

lemma le_maxNat {P : Finset ℕ} {x : ℕ} (hx : x ∈ P) : x ≤ maxNat P := by
  have h : P.Nonempty := ⟨x, hx⟩
  simp only [maxNat, dif_pos h]
  exact P.le_max' x hx

lemma maxNat_eq_of_mem_of_le {P : Finset ℕ} {L : ℕ} (hL : L ∈ P) (hle : ∀ x ∈ P, x ≤ L) :
    maxNat P = L := by
  have h : P.Nonempty := ⟨L, hL⟩
  simp only [maxNat, dif_pos h]
  exact le_antisymm (P.max'_le h L hle) (P.le_max' L hL)

noncomputable def shapeOf {n : ℕ} (F : Finset (Fin n)) : Finset ℕ :=
  F.image (fun v => (v.val - minNat F) / faceGcd F)

def Shapes (m r : ℕ) : Finset (Finset ℕ) :=
  ((Finset.range (2 * m)).powersetCard r).filter (fun P => 0 ∈ P)

lemma mem_Shapes_iff {m r : ℕ} {P : Finset ℕ} :
    P ∈ Shapes m r ↔ P ⊆ Finset.range (2 * m) ∧ P.card = r ∧ 0 ∈ P := by
  simp [Shapes, mem_filter, mem_powersetCard, and_assoc]

lemma Shapes_filter_card {m r L : ℕ} (hm : 1 ≤ m) (hr2 : 2 ≤ r)
    (hL1 : 1 ≤ L) (hL2 : L ≤ 2 * m - 1) :
    ((Shapes m r).filter (fun P => maxNat P = L)).card = (L - 1).choose (r - 2) := by
  have hbij : ((Shapes m r).filter (fun P => maxNat P = L)).card =
      ((Finset.Ioo 0 L).powersetCard (r - 2)).card := by
    refine Finset.card_bij (fun P _ => (P.erase L).erase 0) ?_ ?_ ?_
    · intro P hP
      simp only [mem_filter, mem_Shapes_iff] at hP
      rcases hP with ⟨⟨hPr, hPcard, h0⟩, hmax⟩
      have hPne : P.Nonempty := card_pos.mp (by omega)
      have hLP : L ∈ P := hmax ▸ maxNat_mem hPne
      rw [mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [mem_erase, mem_erase] at hx
        rcases hx with ⟨hx0, hxL, hxP⟩
        have hxmax : x ≤ L := hmax ▸ le_maxNat hxP
        rw [mem_Ioo]
        omega
      · rw [card_erase_of_mem, card_erase_of_mem hLP, hPcard]
        · omega
        · rw [mem_erase]
          exact ⟨by omega, h0⟩
    · intro P₁ hP₁ P₂ hP₂ heq
      simp only [mem_filter, mem_Shapes_iff] at hP₁ hP₂
      have hne1 : P₁.Nonempty := card_pos.mp (by omega)
      have hne2 : P₂.Nonempty := card_pos.mp (by omega)
      have hL1' : L ∈ P₁ := hP₁.2 ▸ maxNat_mem hne1
      have hL2' : L ∈ P₂ := hP₂.2 ▸ maxNat_mem hne2
      have h01' : 0 ∈ P₁.erase L := mem_erase.mpr ⟨by omega, hP₁.1.2.2⟩
      have h02' : 0 ∈ P₂.erase L := mem_erase.mpr ⟨by omega, hP₂.1.2.2⟩
      have hrec1 : P₁ = insert 0 (insert L ((P₁.erase L).erase 0)) := by
        rw [insert_comm 0 L, insert_erase h01', insert_erase hL1']
      have hrec2 : P₂ = insert 0 (insert L ((P₂.erase L).erase 0)) := by
        rw [insert_comm 0 L, insert_erase h02', insert_erase hL2']
      rw [hrec1, hrec2, heq]
    · intro Q hQ
      rw [mem_powersetCard] at hQ
      rcases hQ with ⟨hQIoo, hQcard⟩
      refine ⟨insert 0 (insert L Q), ?_, ?_⟩
      · simp only [mem_filter, mem_Shapes_iff]
        have hL_not : L ∉ Q := fun h => by
          have := hQIoo h; rw [mem_Ioo] at this; omega
        have h0_not : 0 ∉ insert L Q := by
          rw [mem_insert]
          rintro (rfl | h0Q)
          · omega
          · have := hQIoo h0Q; rw [mem_Ioo] at this; omega
        refine ⟨⟨?_, ?_, mem_insert_self 0 _⟩, ?_⟩
        · intro x hx
          rcases mem_insert.mp hx with rfl | hx'
          · rw [mem_range]; omega
          · rcases mem_insert.mp hx' with rfl | hxQ
            · rw [mem_range]; omega
            · have := hQIoo hxQ; rw [mem_Ioo] at this; rw [mem_range]; omega
        · rw [card_insert_of_notMem h0_not, card_insert_of_notMem hL_not, hQcard]
          omega
        · apply maxNat_eq_of_mem_of_le (mem_insert_of_mem (mem_insert_self L Q))
          intro x hx
          rcases mem_insert.mp hx with rfl | hx'
          · omega
          · rcases mem_insert.mp hx' with rfl | hxQ
            · rfl
            · have := hQIoo hxQ; rw [mem_Ioo] at this; omega
      · ext x
        simp only [mem_erase, mem_insert]
        constructor
        · rintro ⟨hx0, hxL, rfl | rfl | hxQ⟩
          · exact False.elim (hx0 rfl)
          · exact False.elim (hxL rfl)
          · exact hxQ
        · intro hxQ
          have := hQIoo hxQ; rw [mem_Ioo] at this
          exact ⟨by omega, by omega, Or.inr (Or.inr hxQ)⟩
  rw [hbij, card_powersetCard, Nat.card_Ioo]
  simp

lemma face_inj_of_shapeOf_faceGcd_minNat {n : ℕ} {F₁ F₂ : Finset (Fin n)}
    (h1 : 2 ≤ F₁.card) (h2 : 2 ≤ F₂.card)
    (hs : shapeOf F₁ = shapeOf F₂) (hg : faceGcd F₁ = faceGcd F₂)
    (hm : minNat F₁ = minNat F₂) : F₁ = F₂ := by
  have hdvd : ∀ {F : Finset (Fin n)}, 2 ≤ F.card → ∀ v ∈ F,
      v.val = minNat F + ((v.val - minNat F) / faceGcd F) * faceGcd F := by
    intro F hF v hv
    have hne : F.Nonempty := card_pos.mp (by omega)
    have hle : minNat F ≤ v.val := minNat_le hv
    have hd : faceGcd F ∣ (v.val - minNat F) := by
      rw [minNat, dif_pos hne]
      change faceGcd F ∣ (fun x : Fin n => x.val - (F.min' hne).val) v
      rw [show faceGcd F = F.gcd (fun x : Fin n => x.val - (F.min' hne).val) from by simp [faceGcd, hne]]
      exact Finset.gcd_dvd hv
    have hmul := Nat.div_mul_cancel hd
    omega
  ext v
  constructor
  · intro hv
    have hx : (v.val - minNat F₁) / faceGcd F₁ ∈ shapeOf F₂ := by
      rw [← hs]
      exact mem_image_of_mem _ hv
    rw [shapeOf, mem_image] at hx
    rcases hx with ⟨w, hw, hweq⟩
    have hv' := hdvd h1 v hv
    have hw' := hdvd h2 w hw
    have hval : v.val = w.val := by rw [hv', hw', hweq, hm, hg]
    exact Fin.ext hval ▸ hw
  · intro hv
    have hx : (v.val - minNat F₂) / faceGcd F₂ ∈ shapeOf F₁ := by
      rw [hs]
      exact mem_image_of_mem _ hv
    rw [shapeOf, mem_image] at hx
    rcases hx with ⟨w, hw, hweq⟩
    have hv' := hdvd h2 v hv
    have hw' := hdvd h1 w hw
    have hval : v.val = w.val := by rw [hv', hw', hweq, ← hm, ← hg]
    exact Fin.ext hval ▸ hw

noncomputable def upperTriples (n m : ℕ) : Finset (Finset ℕ × ℕ × ℕ) :=
  (Icc m (2 * m - 1)).biUnion fun L =>
    ((Shapes m (m + 1)).filter (fun P => maxNat P = L)).biUnion fun P =>
      (Icc 1 ((n - 1) / (2 * m - 1))).biUnion fun g =>
        (validStarts n (2 * m - 1) L g).image fun a1 => (P, g, a1)

lemma upperTriples_card_le (n m : ℕ) (hm : 3 ≤ m) :
    (upperTriples n m).card ≤
      ∑ L ∈ Icc m (2 * m - 1), (L - 1).choose (m - 1) * N1 L n (2 * m - 1) := by
  let k := 2 * m - 1
  have hk1 : 1 ≤ k := by omega
  calc
    (upperTriples n m).card
      ≤ ∑ L ∈ Icc m (2 * m - 1),
          (((Shapes m (m + 1)).filter (fun P => maxNat P = L)).biUnion fun P =>
            (Icc 1 ((n - 1) / k)).biUnion fun g =>
              (validStarts n k L g).image fun a1 => (P, g, a1)).card := card_biUnion_le
    _ ≤ ∑ L ∈ Icc m (2 * m - 1),
          ∑ P ∈ (Shapes m (m + 1)).filter (fun P => maxNat P = L),
            ((Icc 1 ((n - 1) / k)).biUnion fun g =>
              (validStarts n k L g).image fun a1 => (P, g, a1)).card :=
        sum_le_sum fun _ _ => card_biUnion_le
    _ ≤ ∑ L ∈ Icc m (2 * m - 1),
          ∑ _P ∈ (Shapes m (m + 1)).filter (fun P => maxNat P = L),
            ∑ g ∈ Icc 1 ((n - 1) / k),
              ((validStarts n k L g).image fun a1 => (_P, g, a1)).card :=
        sum_le_sum fun _ _ => sum_le_sum fun _ _ => card_biUnion_le
    _ ≤ ∑ L ∈ Icc m (2 * m - 1),
          ∑ _P ∈ (Shapes m (m + 1)).filter (fun P => maxNat P = L),
            ∑ g ∈ Icc 1 ((n - 1) / k), (validStarts n k L g).card :=
        sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => card_image_le
    _ = ∑ L ∈ Icc m (2 * m - 1), (L - 1).choose (m - 1) * N1 L n k := by
        refine sum_congr rfl fun L hL => ?_
        rw [mem_Icc] at hL
        rw [sum_const, smul_eq_mul, sum_validStarts_eq_N1 hk1 (by omega) (by omega),
          Shapes_filter_card (by omega) (by omega) (by omega) hL.2]
        congr 1

lemma faces_succ_card_le {n m : ℕ} (hm : 3 ≤ m) :
    (faces n (2 * m - 1) (m + 1)).card ≤
      ∑ L ∈ Icc m (2 * m - 1), (L - 1).choose (m - 1) * N1 L n (2 * m - 1) := by
  let k := 2 * m - 1
  have hinj : (faces n k (m + 1)).card ≤ (upperTriples n m).card := by
    refine Finset.card_le_card_of_injOn (fun T => (shapeOf T, faceGcd T, minNat T)) ?_ ?_
    · intro T hT
      rw [mem_coe, mem_faces_iff] at hT
      rcases hT with ⟨hTcard, a, d, hd, hlt, hmem⟩
      have hmem' : ∀ v ∈ T, ∃ j : Fin (2 * m), v.val = a + j.val * d := by
        intro v hv
        rcases hmem v hv with ⟨j, hj⟩
        exact ⟨⟨j.val, by omega⟩, hj⟩
      have h2 : 2 ≤ T.card := by omega
      have hne : T.Nonempty := card_pos.mp (by omega)
      have hg_eq : faceGcd T = d := faceGcd_eq_jump_odd (by omega) (by omega) hmem' hd
      set g := faceGcd T
      have hg_pos : 0 < g := by rw [hg_eq]; exact hd
      have hn1 : 1 ≤ n := by omega
      have hg_le : g ≤ (n - 1) / k := by
        refine (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr ?_
        dsimp only [k]
        rw [hg_eq, mul_comm d (2 * m - 1)]
        have hlt' : (2 * m - 1) * d < n := by dsimp only [k] at hlt; omega
        exact Nat.le_sub_one_of_lt hlt'
      set a1 := minNat T
      let v₀ := T.min' hne
      have hv₀ : v₀ ∈ T := T.min'_mem hne
      have hv₀_val : v₀.val = a1 := by simp [a1, minNat, hne, v₀]
      rcases hmem' v₀ hv₀ with ⟨j₀, hj₀⟩
      have ha1_eq : a1 = a + j₀.val * g := by rw [← hv₀_val, hj₀, hg_eq]
      have hP_inj : Set.InjOn (fun v : Fin n => (v.val - a1) / g) (T : Set (Fin n)) := by
        intro v₁ hv₁ v₂ hv₂ heq
        dsimp only at heq
        have hle1 : a1 ≤ v₁.val := minNat_le hv₁
        have hle2 : a1 ≤ v₂.val := minNat_le hv₂
        have hd1 : g ∣ (v₁.val - a1) := by
          rw [← hv₀_val]
          change faceGcd T ∣ (fun x : Fin n => x.val - (T.min' hne).val) v₁
          rw [show faceGcd T = T.gcd (fun x : Fin n => x.val - (T.min' hne).val) from by simp [faceGcd, hne]]
          exact Finset.gcd_dvd hv₁
        have hd2 : g ∣ (v₂.val - a1) := by
          rw [← hv₀_val]
          change faceGcd T ∣ (fun x : Fin n => x.val - (T.min' hne).val) v₂
          rw [show faceGcd T = T.gcd (fun x : Fin n => x.val - (T.min' hne).val) from by simp [faceGcd, hne]]
          exact Finset.gcd_dvd hv₂
        have hm1 := Nat.div_mul_cancel hd1
        have hm2 := Nat.div_mul_cancel hd2
        ext
        have : (v₁.val - a1) / g * g = (v₂.val - a1) / g * g := congrArg (· * g) heq
        omega
      have hP_sub : shapeOf T ⊆ Finset.range (2 * m) := by
        intro x hx
        rw [shapeOf, mem_image] at hx
        rcases hx with ⟨v, hv, rfl⟩
        rcases hmem' v hv with ⟨j, hj⟩
        have hle : a1 ≤ v.val := minNat_le hv
        have hj_ge : j₀.val ≤ j.val := by nlinarith
        have hdiv : (v.val - a1) / g = j.val - j₀.val := by
          have : v.val - a1 = (j.val - j₀.val) * g := by
            rw [hj, ha1_eq, hg_eq, Nat.sub_mul]
            omega
          rw [this, Nat.mul_div_cancel _ hg_pos]
        rw [hdiv, mem_range]
        omega
      have hP_card : (shapeOf T).card = m + 1 := by
        rw [shapeOf, card_image_of_injOn hP_inj, hTcard]
      have hP_zero : 0 ∈ shapeOf T := by
        rw [shapeOf, mem_image]
        refine ⟨v₀, hv₀, ?_⟩
        rw [hv₀_val, Nat.sub_self, Nat.zero_div]
      have hP_mem : shapeOf T ∈ Shapes m (m + 1) :=
        mem_Shapes_iff.mpr ⟨hP_sub, hP_card, hP_zero⟩
      set L := maxNat (shapeOf T)
      have hP_ne : (shapeOf T).Nonempty := ⟨0, hP_zero⟩
      have hLP : L ∈ shapeOf T := maxNat_mem hP_ne
      have hL_lt : L < 2 * m := mem_range.mp (hP_sub hLP)
      have hL_ge : m ≤ L := by
        have hsub : shapeOf T ⊆ Icc 0 L := fun x hx => mem_Icc.mpr ⟨Nat.zero_le _, le_maxNat hx⟩
        have hle := card_le_card hsub
        rw [hP_card, Nat.card_Icc] at hle
        omega
      have ha1_valid : a1 ∈ validStarts n k L g := by
        rw [shapeOf, mem_image] at hLP
        rcases hLP with ⟨vL, hvL, hvL_eq⟩
        rcases hmem' vL hvL with ⟨jL, hjL⟩
        have hle : a1 ≤ vL.val := minNat_le hvL
        have hj_ge : j₀.val ≤ jL.val := by nlinarith
        have hL_diff : L = jL.val - j₀.val := by
          have : vL.val - a1 = (jL.val - j₀.val) * g := by
            rw [hjL, ha1_eq, hg_eq, Nat.sub_mul]
            omega
          rw [← hvL_eq, this, Nat.mul_div_cancel _ hg_pos]
        rw [mem_validStarts_iff]
        refine ⟨j₀.val, by omega, ?_, ?_⟩
        · rw [ha1_eq]; omega
        · have : a1 + (k - j₀.val) * g = a + k * d := by
            rw [ha1_eq, hg_eq, Nat.sub_mul]
            have : j₀.val ≤ k := by omega
            have : j₀.val * d ≤ k * d := Nat.mul_le_mul_right d this
            omega
          rw [this]
          exact hlt
      rw [mem_coe, upperTriples, mem_biUnion]
      refine ⟨L, mem_Icc.mpr ⟨hL_ge, by omega⟩, mem_biUnion.mpr ?_⟩
      refine ⟨shapeOf T, mem_filter.mpr ⟨hP_mem, rfl⟩, mem_biUnion.mpr ?_⟩
      refine ⟨g, mem_Icc.mpr ⟨hg_pos, hg_le⟩, mem_image.mpr ⟨a1, ha1_valid, rfl⟩⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      rw [mem_coe, mem_faces_iff] at hT₁ hT₂
      have hs : shapeOf T₁ = shapeOf T₂ := congrArg Prod.fst heq
      have hg : faceGcd T₁ = faceGcd T₂ := congrArg (fun p => p.2.1) heq
      have hm_eq : minNat T₁ = minNat T₂ := congrArg (fun p => p.2.2) heq
      exact face_inj_of_shapeOf_faceGcd_minNat (by omega) (by omega) hs hg hm_eq
  exact hinj.trans (upperTriples_card_le n m hm)

private lemma finset_gcd_mul_right (g : ℕ) (P : Finset ℕ) :
    P.gcd (fun x => x * g) = g * P.gcd id := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.gcd_insert, ih, id_eq]
    rw [mul_comm a g, _root_.gcd_mul_left, normalize_eq]

def P0 (m : ℕ) : Finset ℕ := Finset.range m

def Peven (m : ℕ) : Finset ℕ := (Finset.range m).image (2 * ·)

lemma P0_mem_Shapes {m : ℕ} (hm : 3 ≤ m) : P0 m ∈ Shapes m m := by
  rw [mem_Shapes_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx; rw [P0, mem_range] at hx; rw [mem_range]; omega
  · rw [P0, card_range]
  · rw [P0, mem_range]; omega

lemma Peven_mem_Shapes {m : ℕ} (hm : 3 ≤ m) : Peven m ∈ Shapes m m := by
  rw [mem_Shapes_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [Peven, mem_image] at hx
    rcases hx with ⟨j, hj, rfl⟩
    rw [mem_range] at hj ⊢; omega
  · rw [Peven, card_image_of_injOn (fun x _ y _ hxy => by omega), card_range]
  · rw [Peven, mem_image]
    exact ⟨0, mem_range.mpr (by omega), rfl⟩

lemma P0_ne_Peven {m : ℕ} (hm : 3 ≤ m) : P0 m ≠ Peven m := by
  intro h
  have h1 : 1 ∈ P0 m := by rw [P0, mem_range]; omega
  rw [h, Peven, mem_image] at h1
  rcases h1 with ⟨j, _, hj⟩
  omega

lemma maxNat_P0 {m : ℕ} (hm : 3 ≤ m) : maxNat (P0 m) = m - 1 := by
  apply maxNat_eq_of_mem_of_le
  · rw [P0, mem_range]; omega
  · intro x hx; rw [P0, mem_range] at hx; omega

lemma maxNat_Peven {m : ℕ} (hm : 3 ≤ m) : maxNat (Peven m) = 2 * m - 2 := by
  apply maxNat_eq_of_mem_of_le
  · rw [Peven, mem_image]; exact ⟨m - 1, mem_range.mpr (by omega), by omega⟩
  · intro x hx; rw [Peven, mem_image] at hx; rcases hx with ⟨j, hj, rfl⟩; rw [mem_range] at hj; omega

lemma gcd_id_P0 {m : ℕ} (hm : 3 ≤ m) : (P0 m).gcd id = 1 := by
  apply Nat.dvd_one.mp
  have h1 : 1 ∈ P0 m := by rw [P0, mem_range]; omega
  exact Finset.gcd_dvd (s := P0 m) (f := id) h1

lemma gcd_id_Peven {m : ℕ} (hm : 3 ≤ m) : (Peven m).gcd id = 2 := by
  apply Nat.dvd_antisymm
  · have h2 : 2 ∈ Peven m := by
      rw [Peven, mem_image]
      exact ⟨1, mem_range.mpr (by omega), by ring⟩
    exact Finset.gcd_dvd (s := Peven m) (f := id) h2
  · apply Finset.dvd_gcd
    intro x hx
    rw [Peven, mem_image] at hx
    rcases hx with ⟨j, -, rfl⟩
    exact dvd_mul_right 2 j

lemma gcd_id_eq_one_of_ne_Peven {m : ℕ} (hm : 3 ≤ m) {P : Finset ℕ}
    (hP : P ∈ Shapes m m) (hne : P ≠ Peven m) : P.gcd id = 1 := by
  rw [mem_Shapes_iff] at hP
  rcases hP with ⟨hPr, hPcard, h0⟩
  set q := P.gcd id
  have hq_pos : 0 < q := by
    rw [Nat.pos_iff_ne_zero]
    intro h0q
    have hdiff : (P \ {0}).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset (singleton_subset_iff.mpr h0), card_singleton]
      omega
    rcases hdiff with ⟨x, hx⟩
    rw [mem_sdiff, mem_singleton] at hx
    have hgcd : q ∣ x := Finset.gcd_dvd (s := P) (f := id) hx.1
    rw [h0q, zero_dvd_iff] at hgcd
    exact hx.2 hgcd
  have hq_dvd : ∀ x ∈ P, q ∣ x := fun x hx => Finset.gcd_dvd (s := P) (f := id) hx
  have hinj : Set.InjOn (fun x => x / q) (P : Set ℕ) := by
    intro x hx y hy heq
    dsimp only at heq
    have h1 := Nat.div_mul_cancel (hq_dvd x hx)
    have h2 := Nat.div_mul_cancel (hq_dvd y hy)
    have : x / q * q = y / q * q := congrArg (· * q) heq
    omega
  have himg : P.image (· / q) ⊆ Finset.range ((2 * m - 1) / q + 1) := by
    intro y hy
    rw [mem_image] at hy
    rcases hy with ⟨x, hx, rfl⟩
    rw [mem_range, Nat.lt_succ_iff]
    have hxlt : x ≤ 2 * m - 1 := by have := mem_range.mp (hPr hx); omega
    exact Nat.div_le_div_right hxlt
  have hcard_le : m ≤ (2 * m - 1) / q + 1 := by
    calc
      m = P.card := hPcard.symm
      _ = (P.image (· / q)).card := (card_image_of_injOn hinj).symm
      _ ≤ (Finset.range ((2 * m - 1) / q + 1)).card := card_le_card himg
      _ = (2 * m - 1) / q + 1 := card_range _
  have hmul_le : (m - 1) * q ≤ 2 * m - 1 := by
    have h1 : m - 1 ≤ (2 * m - 1) / q := by omega
    calc
      (m - 1) * q ≤ ((2 * m - 1) / q) * q := Nat.mul_le_mul_right q h1
      _ ≤ 2 * m - 1 := Nat.div_mul_le_self _ _
  have hq_le2 : q ≤ 2 := by
    by_contra hgt
    have h3 : 3 ≤ q := by omega
    have : (m - 1) * 3 ≤ (m - 1) * q := Nat.mul_le_mul_left _ h3
    omega
  rcases Nat.lt_or_eq_of_le hq_le2 with hlt2 | hq2
  · omega
  · exfalso
    apply hne
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j, hj⟩ := hq_dvd x hx
      rw [hq2] at hj
      have hxlt : x < 2 * m := mem_range.mp (hPr hx)
      rw [Peven, mem_image]
      exact ⟨j, mem_range.mpr (by omega), hj.symm⟩
    · rw [hPcard, Peven, card_image_of_injOn (fun x _ y _ hxy => by omega), card_range]

noncomputable def mkFace (n : ℕ) (P : Finset ℕ) (g a1 : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v : Fin n => ∃ x ∈ P, v.val = a1 + x * g)

lemma mkFace_mem_faces {n m : ℕ} (hm : 3 ≤ m) {P : Finset ℕ} (hP : P ∈ Shapes m m)
    {g a1 : ℕ} (hg : 0 < g) (ha1 : a1 ∈ validStarts n (2 * m - 1) (maxNat P) g) :
    mkFace n P g a1 ∈ faces n (2 * m - 1) m := by
  let k := 2 * m - 1
  rw [mem_Shapes_iff] at hP
  rcases hP with ⟨hPr, hPcard, h0⟩
  rw [mem_validStarts_iff] at ha1
  rcases ha1 with ⟨t, ht, htg, halt⟩
  have hPne : P.Nonempty := ⟨0, h0⟩
  have hL_lt : maxNat P < 2 * m := mem_range.mp (hPr (maxNat_mem hPne))
  have hbound : ∀ x ∈ P, a1 + x * g < n := by
    intro x hx
    have hxL : x ≤ maxNat P := le_maxNat hx
    have hLkt : maxNat P ≤ k - t := by omega
    have hmul : x * g ≤ (k - t) * g := Nat.mul_le_mul_right g (hxL.trans hLkt)
    linarith [halt]
  have hinj : Set.InjOn (fun x : ℕ => a1 + x * g) (P : Set ℕ) := by
    intro x₁ _ x₂ _ heq
    dsimp only at heq
    have : x₁ * g = x₂ * g := by omega
    exact Nat.eq_of_mul_eq_mul_right hg this
  have hcard_eq : (mkFace n P g a1).card = m := by
    have himg : mkFace n P g a1 = P.attach.image
        (fun x => ⟨a1 + x.1 * g, hbound x.1 x.2⟩) := by
      ext v
      simp only [mkFace, mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists]
      constructor
      · rintro ⟨x, hx, hval⟩
        exact ⟨x, hx, Fin.ext hval.symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
    rw [himg, card_image_of_injOn]
    · rw [card_attach, hPcard]
    · intro x _ y _ hxy
      have := congrArg Fin.val hxy
      dsimp only at this
      exact Subtype.ext (hinj x.2 y.2 this)
  rw [mem_faces_iff]
  refine ⟨hcard_eq, a1 - t * g, g, hg, ?_, ?_⟩
  · have hadd : (a1 - t * g) + k * g = a1 + (k - t) * g := by
      have htk : t ≤ k := by omega
      have hsub : (k - t) * g = k * g - t * g := Nat.sub_mul k t g
      have hle1 : t * g ≤ k * g := Nat.mul_le_mul_right g htk
      rw [hsub]
      omega
    rw [hadd]
    exact halt
  · intro v hv
    rw [mkFace, mem_filter] at hv
    rcases hv.2 with ⟨x, hxP, hval⟩
    have hxL : x ≤ maxNat P := le_maxNat hxP
    have htx : t + x ≤ k := by omega
    refine ⟨⟨t + x, by omega⟩, ?_⟩
    have hmul : (t + x) * g = t * g + x * g := Nat.add_mul t x g
    dsimp only
    rw [hmul]
    omega

lemma mkFace_invariants {n m : ℕ} (hm : 3 ≤ m) {P : Finset ℕ} (hP : P ∈ Shapes m m)
    {g a1 : ℕ} (hg : 0 < g) (ha1 : a1 ∈ validStarts n (2 * m - 1) (maxNat P) g) :
    minNat (mkFace n P g a1) = a1 ∧
    faceGcd (mkFace n P g a1) = g * P.gcd id ∧
    (P.gcd id = 1 → shapeOf (mkFace n P g a1) = P) ∧
    (P = Peven m → shapeOf (mkFace n P g a1) = P0 m) := by
  let k := 2 * m - 1
  have hPr := (mem_Shapes_iff.mp hP).1
  have h0 : 0 ∈ P := (mem_Shapes_iff.mp hP).2.2
  have ha1' := mem_validStarts_iff.mp ha1
  rcases ha1' with ⟨t, ht, htg, halt⟩
  have hL_lt : maxNat P < 2 * m := mem_range.mp (hPr (maxNat_mem ⟨0, h0⟩))
  have hbound : ∀ x ∈ P, a1 + x * g < n := by
    intro x hx
    have hxL : x ≤ maxNat P := le_maxNat hx
    have hLkt : maxNat P ≤ k - t := by omega
    have hmul : x * g ≤ (k - t) * g := Nat.mul_le_mul_right g (hxL.trans hLkt)
    linarith [halt]
  have ha1_lt : a1 < n := by simpa using hbound 0 h0
  let v₀ : Fin n := ⟨a1, ha1_lt⟩
  have hv₀_mem : v₀ ∈ mkFace n P g a1 := by
    rw [mkFace, mem_filter]
    exact ⟨mem_univ _, 0, h0, by simp [v₀]⟩
  have hmin : minNat (mkFace n P g a1) = a1 := by
    apply minNat_eq_of_mem_of_le hv₀_mem
    intro v hv
    rw [mkFace, mem_filter] at hv
    rcases hv.2 with ⟨x, _, hval⟩
    change a1 ≤ v.val
    omega
  have hne : (mkFace n P g a1).Nonempty := ⟨v₀, hv₀_mem⟩
  have hgcd : faceGcd (mkFace n P g a1) = g * P.gcd id := by
    rw [faceGcd, dif_pos hne]
    have hmin_eq : ((mkFace n P g a1).min' hne).val = a1 := by
      simpa [minNat, hne] using hmin
    rw [← finset_gcd_mul_right g P]
    apply Nat.dvd_antisymm
    · apply Finset.dvd_gcd
      intro x hx
      let vx : Fin n := ⟨a1 + x * g, hbound x hx⟩
      have hvx : vx ∈ mkFace n P g a1 := by
        rw [mkFace, mem_filter]
        exact ⟨mem_univ _, x, hx, rfl⟩
      have hd : faceGcd (mkFace n P g a1) ∣
          (vx.val - ((mkFace n P g a1).min' hne).val) := by
        rw [faceGcd, dif_pos hne]
        exact Finset.gcd_dvd (s := mkFace n P g a1)
          (f := fun v : Fin n => v.val - ((mkFace n P g a1).min' hne).val) hvx
      rw [faceGcd, dif_pos hne] at hd
      have hsub : vx.val - ((mkFace n P g a1).min' hne).val = x * g := by
        rw [hmin_eq]; dsimp [vx]; omega
      rwa [hsub] at hd
    · apply Finset.dvd_gcd
      intro v hv
      rw [mkFace, mem_filter] at hv
      rcases hv.2 with ⟨x, hx, hval⟩
      have hd := Finset.gcd_dvd hx (f := fun y => y * g)
      have hsub : v.val - ((mkFace n P g a1).min' hne).val = x * g := by
        rw [hmin_eq, hval]; omega
      rwa [hsub]
  refine ⟨hmin, hgcd, ?_, ?_⟩
  · intro hgcd1
    have hg_eq : faceGcd (mkFace n P g a1) = g := by rw [hgcd, hgcd1, mul_one]
    rw [shapeOf, hmin, hg_eq]
    ext x
    rw [mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [mkFace, mem_filter] at hv
      rcases hv.2 with ⟨y, hy, hval⟩
      rw [show v.val - a1 = y * g by omega, Nat.mul_div_cancel _ hg]
      exact hy
    · intro hx
      refine ⟨⟨a1 + x * g, hbound x hx⟩, ?_, ?_⟩
      · rw [mkFace, mem_filter]
        exact ⟨mem_univ _, x, hx, rfl⟩
      · dsimp only
        rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hg]
  · intro hPeven
    subst hPeven
    have hg_eq : faceGcd (mkFace n (Peven m) g a1) = 2 * g := by
      rw [hgcd, gcd_id_Peven hm, mul_comm]
    rw [shapeOf, hmin, hg_eq]
    ext y
    rw [mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [mkFace, mem_filter] at hv
      rcases hv.2 with ⟨x, hx, hval⟩
      rw [Peven, mem_image] at hx
      rcases hx with ⟨j, hj, rfl⟩
      have hmul : v.val - a1 = j * (2 * g) := by rw [hval]; ring_nf; omega
      rw [hmul, Nat.mul_div_cancel _ (by omega : 0 < 2 * g), P0]
      exact hj
    · intro hy
      rw [P0, mem_range] at hy
      have hx : 2 * y ∈ Peven m := by rw [Peven, mem_image]; exact ⟨y, mem_range.mpr hy, rfl⟩
      refine ⟨⟨a1 + (2 * y) * g, hbound (2 * y) hx⟩, ?_, ?_⟩
      · rw [mkFace, mem_filter]
        exact ⟨mem_univ _, 2 * y, hx, rfl⟩
      · dsimp only
        have hmul : a1 + (2 * y) * g - a1 = y * (2 * g) := by ring_nf; omega
        rw [hmul, Nat.mul_div_cancel _ (by omega : 0 < 2 * g)]

noncomputable def lowerT1 (n m : ℕ) : Finset (Finset ℕ × ℕ × ℕ) :=
  ((Shapes m m).filter (fun P => P ≠ P0 m ∧ P ≠ Peven m)).biUnion fun P =>
    (Icc 1 ((n - 1) / (2 * m - 1))).biUnion fun g =>
      (validStarts n (2 * m - 1) (maxNat P) g).image fun a1 => (P, g, a1)

noncomputable def lowerT2 (n m : ℕ) : Finset (Finset ℕ × ℕ × ℕ) :=
  (Icc 1 ((n - 1) / (2 * m - 1))).biUnion fun g =>
    (validStarts n (2 * m - 1) (2 * m - 2) g).image fun a1 => (Peven m, g, a1)

noncomputable def lowerT3 (n m : ℕ) : Finset (Finset ℕ × ℕ × ℕ) :=
  ((Icc 1 ((n - 1) / (2 * m - 1))).filter Odd).biUnion fun g =>
    (validStarts n (2 * m - 1) (m - 1) g).image fun a1 => (P0 m, g, a1)

noncomputable def lowerTriples (n m : ℕ) : Finset (Finset ℕ × ℕ × ℕ) :=
  lowerT1 n m ∪ (lowerT2 n m ∪ lowerT3 n m)

private lemma card_biUnion_triples_g {n k L : ℕ} (P : Finset ℕ) (S : Finset ℕ) :
    (S.biUnion fun g => (validStarts n k L g).image fun a1 => (P, g, a1)).card =
      ∑ g ∈ S, (validStarts n k L g).card := by
  rw [card_biUnion]
  · refine sum_congr rfl fun g _ => ?_
    rw [card_image_of_injOn]
    intro a₁ _ a₂ _ heq
    exact congrArg (fun p : Finset ℕ × ℕ × ℕ => p.2.2) heq
  · intro g₁ _ g₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rw [mem_image] at ht1 ht2
    rcases ht1 with ⟨a₁, _, rfl⟩
    rcases ht2 with ⟨a₂, _, heq⟩
    exact hne (congrArg (fun p : Finset ℕ × ℕ × ℕ => p.2.1) heq.symm)

lemma lowerTriples_card_add (n m : ℕ) (hm : 3 ≤ m) :
    (lowerTriples n m).card + N1even (m - 1) n (2 * m - 1) =
      ∑ L ∈ Icc (m - 1) (2 * m - 1), (L - 1).choose (m - 2) * N1 L n (2 * m - 1) := by
  let k := 2 * m - 1
  let g2 := (n - 1) / k
  have hk1 : 1 ≤ k := by omega
  have hdisj23 : Disjoint (lowerT2 n m) (lowerT3 n m) := by
    rw [Finset.disjoint_left]
    intro t ht2 ht3
    simp only [lowerT2, lowerT3, mem_biUnion, mem_image] at ht2 ht3
    rcases ht2 with ⟨_, _, _, _, rfl⟩
    rcases ht3 with ⟨_, _, _, _, heq⟩
    exact P0_ne_Peven hm (congrArg Prod.fst heq)
  have hdisj1 : Disjoint (lowerT1 n m) (lowerT2 n m ∪ lowerT3 n m) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht23
    simp only [lowerT1, mem_biUnion, mem_filter, mem_image] at ht1
    rcases ht1 with ⟨P, hP, _, _, _, _, rfl⟩
    rcases mem_union.mp ht23 with ht2 | ht3
    · simp only [lowerT2, mem_biUnion, mem_image] at ht2
      rcases ht2 with ⟨_, _, _, _, heq⟩
      exact hP.2.2 (congrArg Prod.fst heq).symm
    · simp only [lowerT3, mem_biUnion, mem_image] at ht3
      rcases ht3 with ⟨_, _, _, _, heq⟩
      exact hP.2.1 (congrArg Prod.fst heq).symm
  have hT1 : (lowerT1 n m).card =
      ∑ P ∈ (Shapes m m).filter (fun P => P ≠ P0 m ∧ P ≠ Peven m), N1 (maxNat P) n k := by
    rw [lowerT1, card_biUnion]
    · refine sum_congr rfl fun P hP => ?_
      rw [card_biUnion_triples_g]
      rw [mem_filter, mem_Shapes_iff] at hP
      have hL1 : 1 ≤ maxNat P := by
        have hPne : P.Nonempty := ⟨0, hP.1.2.2⟩
        have hsub : P ⊆ Icc 0 (maxNat P) := fun x hx => mem_Icc.mpr ⟨Nat.zero_le _, le_maxNat hx⟩
        have hle := card_le_card hsub
        rw [hP.1.2.1, Nat.card_Icc] at hle
        omega
      have hLk : maxNat P ≤ k := by
        have := mem_range.mp (hP.1.1 (maxNat_mem ⟨0, hP.1.2.2⟩))
        omega
      exact sum_validStarts_eq_N1 hk1 hL1 hLk
    · intro P₁ _ P₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [mem_biUnion, mem_image] at ht1 ht2
      rcases ht1 with ⟨_, _, _, _, rfl⟩
      rcases ht2 with ⟨_, _, _, _, heq⟩
      exact hne (congrArg Prod.fst heq.symm)
  have hT2 : (lowerT2 n m).card = N1 (maxNat (Peven m)) n k := by
    rw [lowerT2, card_biUnion_triples_g, maxNat_Peven hm]
    exact sum_validStarts_eq_N1 hk1 (by omega) (by omega)
  have hT3 : (lowerT3 n m).card + N1even (m - 1) n k = N1 (maxNat (P0 m)) n k := by
    rw [lowerT3, card_biUnion_triples_g, maxNat_P0 hm]
    rw [← sum_validStarts_even_eq_N1even hk1 (by omega : 1 ≤ m - 1) (by omega : m - 1 ≤ k)]
    rw [← sum_validStarts_eq_N1 hk1 (by omega : 1 ≤ m - 1) (by omega : m - 1 ≤ k)]
    have hsplit : Icc 1 g2 = (Icc 1 g2).filter Odd ∪ (Icc 1 g2).filter Even := by
      ext g
      simp only [mem_union, mem_filter, mem_Icc]
      rcases Nat.even_or_odd g with hev | hod
      · exact ⟨fun hg => Or.inr ⟨hg, hev⟩, fun h => h.elim And.left And.left⟩
      · exact ⟨fun hg => Or.inl ⟨hg, hod⟩, fun h => h.elim And.left And.left⟩
    have hdisj_oe : Disjoint ((Icc 1 g2).filter Odd) ((Icc 1 g2).filter Even) := by
      rw [Finset.disjoint_left]
      intro g h1 h2
      rw [mem_filter] at h1 h2
      exact Nat.not_even_iff_odd.mpr h1.2 h2.2
    conv_rhs => rw [hsplit, sum_union hdisj_oe]
  have hShapes_sum : (∑ P ∈ Shapes m m, N1 (maxNat P) n k) =
      (∑ P ∈ (Shapes m m).filter (fun P => P ≠ P0 m ∧ P ≠ Peven m), N1 (maxNat P) n k) +
        N1 (maxNat (Peven m)) n k + N1 (maxNat (P0 m)) n k := by
    have hsplit : Shapes m m = (Shapes m m).filter (fun P => P ≠ P0 m ∧ P ≠ Peven m) ∪
        {Peven m, P0 m} := by
      ext P
      simp only [mem_union, mem_filter, mem_insert, mem_singleton]
      constructor
      · intro hP
        by_cases h1 : P = P0 m
        · exact Or.inr (Or.inr h1)
        · by_cases h2 : P = Peven m
          · exact Or.inr (Or.inl h2)
          · exact Or.inl ⟨hP, h1, h2⟩
      · rintro (⟨hP, _⟩ | rfl | rfl)
        · exact hP
        · exact Peven_mem_Shapes hm
        · exact P0_mem_Shapes hm
    have hdisj_P : Disjoint ((Shapes m m).filter (fun P => P ≠ P0 m ∧ P ≠ Peven m))
        {Peven m, P0 m} := by
      rw [Finset.disjoint_left]
      intro P h1 h2
      simp only [mem_filter, mem_insert, mem_singleton] at h1 h2
      rcases h2 with rfl | rfl
      · exact h1.2.2 rfl
      · exact h1.2.1 rfl
    conv_lhs => rw [hsplit]
    rw [sum_union hdisj_P, sum_pair (Ne.symm (P0_ne_Peven hm))]
    ring
  have hfib : (∑ P ∈ Shapes m m, N1 (maxNat P) n k) =
      ∑ L ∈ Icc (m - 1) (2 * m - 1), (L - 1).choose (m - 2) * N1 L n k := by
    have hmaps : ∀ P ∈ Shapes m m, maxNat P ∈ Icc (m - 1) (2 * m - 1) := by
      intro P hP
      rw [mem_Shapes_iff] at hP
      have hne : P.Nonempty := ⟨0, hP.2.2⟩
      have hsub : P ⊆ Icc 0 (maxNat P) := fun x hx => mem_Icc.mpr ⟨Nat.zero_le _, le_maxNat hx⟩
      have hcard := card_le_card hsub
      rw [hP.2.1, Nat.card_Icc] at hcard
      have hlt := mem_range.mp (hP.1 (maxNat_mem hne))
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun L hL => ?_
    rw [mem_Icc] at hL
    have hconst : ∑ P ∈ (Shapes m m).filter (fun P => maxNat P = L), N1 (maxNat P) n k =
        ∑ _P ∈ (Shapes m m).filter (fun P => maxNat P = L), N1 L n k :=
      sum_congr rfl fun P hP => by rw [(mem_filter.mp hP).2]
    rw [hconst, sum_const, smul_eq_mul,
      Shapes_filter_card (by omega) (by omega) (by omega) hL.2]
  change (lowerTriples n m).card + N1even (m - 1) n k =
    ∑ L ∈ Icc (m - 1) (2 * m - 1), (L - 1).choose (m - 2) * N1 L n k
  rw [lowerTriples, card_union_of_disjoint hdisj1, card_union_of_disjoint hdisj23]
  omega

lemma faces_m_card_ge {n m : ℕ} (hm : 3 ≤ m) :
    (∑ L ∈ Icc (m - 1) (2 * m - 1), (L - 1).choose (m - 2) * N1 L n (2 * m - 1)) -
      N1even (m - 1) n (2 * m - 1) ≤ (faces n (2 * m - 1) m).card := by
  let k := 2 * m - 1
  have hcard_eq : (lowerTriples n m).card + N1even (m - 1) n k =
      ∑ L ∈ Icc (m - 1) (2 * m - 1), (L - 1).choose (m - 2) * N1 L n k :=
    lowerTriples_card_add n m hm
  suffices hinj : (lowerTriples n m).card ≤ (faces n k m).card by
    change (∑ L ∈ Icc (m - 1) (2 * m - 1), (L - 1).choose (m - 2) * N1 L n k) -
      N1even (m - 1) n k ≤ (faces n k m).card
    omega
  refine Finset.card_le_card_of_injOn (fun t => mkFace n t.1 t.2.1 t.2.2) ?_ ?_
  · rintro ⟨P, g, a1⟩ ht
    rw [mem_coe] at ht
    simp only [lowerTriples, mem_union, lowerT1, lowerT2, lowerT3, mem_biUnion, mem_filter,
      mem_Icc, mem_image] at ht
    rcases ht with ⟨Q, hQ, g', hg', a', ha', heq⟩ | ⟨⟨g', hg', a', ha', heq⟩ | ⟨g', hg', a', ha', heq⟩⟩
    · simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      exact mkFace_mem_faces hm hQ.1 hg'.1 ha'
    · simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      rw [← maxNat_Peven hm] at ha'
      exact mkFace_mem_faces hm (Peven_mem_Shapes hm) hg'.1 ha'
    · simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      rw [← maxNat_P0 hm] at ha'
      exact mkFace_mem_faces hm (P0_mem_Shapes hm) hg'.1.1 ha'
  · rintro ⟨P₁, g₁, a₁⟩ ht₁ ⟨P₂, g₂, a₂⟩ ht₂ heq
    dsimp only at heq
    have hmem_info : ∀ {P g a}, (P, g, a) ∈ lowerTriples n m →
        P ∈ Shapes m m ∧ 0 < g ∧ a ∈ validStarts n k (maxNat P) g ∧
        ((P ∈ (Shapes m m).filter (fun Q => Q ≠ P0 m ∧ Q ≠ Peven m)) ∨
          (P = Peven m) ∨ (P = P0 m ∧ Odd g)) := by
      intro P g a ht
      simp only [lowerTriples, mem_union, lowerT1, lowerT2, lowerT3, mem_biUnion, mem_filter,
        mem_Icc, mem_image] at ht
      rcases ht with ⟨Q, hQ, g', hg', a', ha', hp⟩ | ⟨⟨g', hg', a', ha', hp⟩ | ⟨g', hg', a', ha', hp⟩⟩
      · simp only [Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl, rfl⟩
        exact ⟨hQ.1, hg'.1, ha', Or.inl (mem_filter.mpr hQ)⟩
      · simp only [Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl, rfl⟩
        rw [← maxNat_Peven hm] at ha'
        exact ⟨Peven_mem_Shapes hm, hg'.1, ha', Or.inr (Or.inl rfl)⟩
      · simp only [Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl, rfl⟩
        rw [← maxNat_P0 hm] at ha'
        exact ⟨P0_mem_Shapes hm, hg'.1.1, ha', Or.inr (Or.inr ⟨rfl, hg'.2⟩)⟩
    obtain ⟨hP1, hg1, ha1, hkind1⟩ := hmem_info (mem_coe.mp ht₁)
    obtain ⟨hP2, hg2, ha2, hkind2⟩ := hmem_info (mem_coe.mp ht₂)
    obtain ⟨hmin1, hgcd1, hsh1_1, hsh1_ev⟩ := mkFace_invariants hm hP1 hg1 ha1
    obtain ⟨hmin2, hgcd2, hsh2_1, hsh2_ev⟩ := mkFace_invariants hm hP2 hg2 ha2
    have hmin_eq : a₁ = a₂ := by
      rw [← hmin1, ← hmin2, heq]
    have hsh_eq : shapeOf (mkFace n P₁ g₁ a₁) = shapeOf (mkFace n P₂ g₂ a₂) := by rw [heq]
    have hgcd_eq : faceGcd (mkFace n P₁ g₁ a₁) = faceGcd (mkFace n P₂ g₂ a₂) := by rw [heq]
    have hkind_props : ∀ {P g a}, P ∈ Shapes m m → 0 < g → a ∈ validStarts n k (maxNat P) g →
        (P ∈ (Shapes m m).filter (fun Q => Q ≠ P0 m ∧ Q ≠ Peven m) ∨ P = Peven m ∨ P = P0 m ∧ Odd g) →
        (P ≠ P0 m ∧ P ≠ Peven m → shapeOf (mkFace n P g a) = P ∧ faceGcd (mkFace n P g a) = g) ∧
        (P = Peven m → shapeOf (mkFace n P g a) = P0 m ∧ faceGcd (mkFace n P g a) = 2 * g ∧
          Even (faceGcd (mkFace n P g a))) ∧
        (P = P0 m ∧ Odd g → shapeOf (mkFace n P g a) = P0 m ∧ faceGcd (mkFace n P g a) = g ∧
          Odd (faceGcd (mkFace n P g a))) := by
      intro P g a hP hg ha hk
      obtain ⟨_, hgcd, hsh1, hshev⟩ := mkFace_invariants hm hP hg ha
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨hnp0, hnpev⟩
        have hg1' := gcd_id_eq_one_of_ne_Peven hm hP hnpev
        exact ⟨hsh1 hg1', by rw [hgcd, hg1', mul_one]⟩
      · rintro rfl
        have h2 : (Peven m).gcd id = 2 := gcd_id_Peven hm
        exact ⟨hshev rfl, by rw [hgcd, h2, mul_comm], ⟨g, by rw [hgcd, h2, mul_comm]; ring⟩⟩
      · rintro ⟨rfl, hodd⟩
        have h1 : (P0 m).gcd id = 1 := gcd_id_P0 hm
        exact ⟨hsh1 h1, by rw [hgcd, h1, mul_one], by rw [hgcd, h1, mul_one]; exact hodd⟩
    rcases hkind1 with hT1_1 | hT1_2 | hT1_3
    · have hnp1 := (mem_filter.mp hT1_1).2
      have hinv1 := (hkind_props hP1 hg1 ha1 (Or.inl hT1_1)).1 hnp1
      rcases hkind2 with hT2_1 | hT2_2 | hT2_3
      · have hnp2 := (mem_filter.mp hT2_1).2
        have hinv2 := (hkind_props hP2 hg2 ha2 (Or.inl hT2_1)).1 hnp2
        have hPeq : P₁ = P₂ := by rw [← hinv1.1, ← hinv2.1, hsh_eq]
        have hgeq : g₁ = g₂ := by rw [← hinv1.2, ← hinv2.2, hgcd_eq]
        subst hPeq; subst hgeq; subst hmin_eq; rfl
      · have hinv2 := (hkind_props hP2 hg2 ha2 (Or.inr (Or.inl hT2_2))).2.1 hT2_2
        exfalso; exact hnp1.1 (by rw [← hinv1.1, hsh_eq, hinv2.1])
      · have hinv2 := (hkind_props hP2 hg2 ha2 (Or.inr (Or.inr hT2_3))).2.2 hT2_3
        exfalso; exact hnp1.1 (by rw [← hinv1.1, hsh_eq, hinv2.1])
    · have hinv1 := (hkind_props hP1 hg1 ha1 (Or.inr (Or.inl hT1_2))).2.1 hT1_2
      rcases hkind2 with hT2_1 | hT2_2 | hT2_3
      · have hnp2 := (mem_filter.mp hT2_1).2
        have hinv2 := (hkind_props hP2 hg2 ha2 (Or.inl hT2_1)).1 hnp2
        exfalso; exact hnp2.1 (by rw [← hinv2.1, ← hsh_eq, hinv1.1])
      · have hinv2 := (hkind_props hP2 hg2 ha2 (Or.inr (Or.inl hT2_2))).2.1 hT2_2
        have hgeq : g₁ = g₂ := by
          have : 2 * g₁ = 2 * g₂ := by rw [← hinv1.2.1, ← hinv2.2.1, hgcd_eq]
          omega
        rw [hT1_2, hT2_2, hgeq, hmin_eq]
      · have hinv2 := (hkind_props hP2 hg2 ha2 (Or.inr (Or.inr hT2_3))).2.2 hT2_3
        exfalso
        have hev : Even (faceGcd (mkFace n P₁ g₁ a₁)) := hinv1.2.2
        rw [hgcd_eq] at hev
        exact Nat.not_odd_iff_even.mpr hev hinv2.2.2
    · have hinv1 := (hkind_props hP1 hg1 ha1 (Or.inr (Or.inr hT1_3))).2.2 hT1_3
      rcases hkind2 with hT2_1 | hT2_2 | hT2_3
      · have hnp2 := (mem_filter.mp hT2_1).2
        have hinv2 := (hkind_props hP2 hg2 ha2 (Or.inl hT2_1)).1 hnp2
        exfalso; exact hnp2.1 (by rw [← hinv2.1, ← hsh_eq, hinv1.1])
      · have hinv2 := (hkind_props hP2 hg2 ha2 (Or.inr (Or.inl hT2_2))).2.1 hT2_2
        exfalso
        exact Nat.not_even_iff_odd.mpr hinv1.2.2 (by rw [hgcd_eq]; exact hinv2.2.2)
      · have hinv2 := (hkind_props hP2 hg2 ha2 (Or.inr (Or.inr hT2_3))).2.2 hT2_3
        have hgeq : g₁ = g₂ := by rw [← hinv1.2.1, ← hinv2.2.1, hgcd_eq]
        rw [hT1_3.1, hT2_3.1, hgeq, hmin_eq]

lemma faces_succ_le_faces_m {n m : ℕ} (hm : 3 ≤ m) (hn : 4 * m ≤ n) :
    (faces n (2 * m - 1) (m + 1)).card ≤ (faces n (2 * m - 1) m).card := by
  have h1 := faces_succ_card_le (n := n) hm
  have h2 := prop8_arith_ineq hm hn
  have h3 := faces_m_card_ge (n := n) hm
  omega

end Prop8

open Finset Matrix OMA.S_arxiv_2603_29978

theorem weak_lefschetz_vdw :
    ∀ k : ℕ, 3 ≤ k →
      (Odd k → ∃ N : ℕ, k < N ∧ ∀ n ≥ N, ¬ HasWeakLefschetz n k) ∧
      (Even k → ∀ n : ℕ, k < n → HasWeakLefschetz n k) := by
  intro k hk3
  refine ⟨?_, ?_⟩
  · intro hkodd
    rcases hkodd with ⟨t, rfl⟩
    by_cases ht1 : t = 1
    · subst ht1
      refine ⟨40, by omega, fun n hn => OddK3.odd_k3_fail hn⟩
    · have ht2 : 2 ≤ t := by omega
      let m : ℕ := t + 1
      have hm3 : 3 ≤ m := by omega
      have hk_eq : 2 * t + 1 = 2 * m - 1 := by omega
      rw [hk_eq]
      refine ⟨4 * m, by omega, fun n hn => ?_⟩
      intro hW
      have hm_eq := hW m
      rcases Prop7.prop7_ker_exists hm3 hn with ⟨v, hv0, hv⟩
      have hcard : (faces n (2 * m - 1) (m + 1)).card ≤ (faces n (2 * m - 1) m).card :=
        Prop8.faces_succ_le_faces_m hm3 hn
      rw [← Fintype.card_coe (faces n (2 * m - 1) (m + 1)),
        ← Fintype.card_coe (faces n (2 * m - 1) m)] at hcard
      have hlt := EvenPart.rank_lt_min_of_exists_transpose_mulVec_zero
        (multiplicationMatrix n (2 * m - 1) m) hcard v hv0 hv
      rw [Fintype.card_coe, Fintype.card_coe] at hlt
      rw [hm_eq] at hlt
      exact absurd rfl (ne_of_lt hlt)
  · intro hkeven n hn
    exact EvenPart.hasWeakLefschetz_even hk3 hkeven hn

end OMA.P_arxiv_2603_29978

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_29978.main :=
  OMA.P_arxiv_2603_29978.weak_lefschetz_vdw
